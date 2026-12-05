module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22524.BinarySize
public import Papers.arxiv_2607_22524.SignMagnitude
public import Papers.arxiv_2607_22524.Bezout
public import Papers.arxiv_2607_22524.MatrixExec
public import Papers.arxiv_2607_22524.HermiteKernel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal Hermite Normal Form and Prepared Principal Hermite Reduction

Formalizes principal Hermite normal form (`principalHnfPure`, `principalHnfExec`) under
`HasNonzeroLeadingMinors` and prepared principal HNF (`preparedPrincipalHnfPure`,
`preparedPrincipalHnfExec`) for arbitrary nonsingular square integer matrices in Junye Ji,
*Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form in Lean 4*
(`arXiv:2607.22524`), Sections 3.2, 6.2, 7.2, and Appendix A.2--A.3.

## Main definitions

* `principalHnfPure`, `principalHnfExec`: pure and covered-execution principal HNF on matrices
  with nonzero leading principal minors.
* `preparedPrincipalHnfPure`, `preparedPrincipalHnfExec`: pure and instrumented prepared
  principal HNF composing `prepareExec`, `principalHnfExec`, and two dense certificate products.

## Main results

* `principalHnfExec_val`, `principalHnfExec_spec`: alignment, `IsRowHermiteNormalForm`,
  width bounds (`P`, `U_P`, `I_P`), and trace cost bound `PHNF(n, b)` (`eq:phnf`).
* `preparedPrincipalHnfExec_val`, `preparedPrincipalHnfExec_spec`: alignment,
  `IsRowHermiteNormalForm`, determinant entry width `≤ δ`, pass multiplier bounds
  (`P_M`, `P_I`), and trace cost bound `Prepared(n, b)` (`eq:preparedprincipal`).

## References

* Junye Ji, *Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form
  in Lean 4*, `arXiv:2607.22524`, Sections 3.2, 6.2, 7.2, Appendix A.2--A.3.
-/

public section

namespace Papers.arxiv_2607_22524

/-! ### Block-prefix invariants and minor-tracking helpers -/

/-- Prefix block-diagonal invariant for an `HnfState` after stages `0, ..., t - 1`:
rows `≥ t` are untouched in `mat`, `mul`, and `inv`, and columns `≥ t` in rows `< t` of
`mul` and `inv` are zero. -/
private structure PrefixBlockInv {n : ℕ} (t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (st : HnfState n) : Prop where
  mat_ge : ∀ (i c : Fin n), t ≤ i.val → st.mat i c = A i c
  mul_ge : ∀ (i c : Fin n), t ≤ i.val → st.mul i c = if i = c then 1 else 0
  mul_lt_ge : ∀ (i c : Fin n), i.val < t → t ≤ c.val → st.mul i c = 0
  inv_ge : ∀ (i c : Fin n), t ≤ i.val → st.inv i c = if i = c then 1 else 0
  inv_lt_ge : ∀ (i c : Fin n), i.val < t → t ≤ c.val → st.inv i c = 0

private theorem PrefixBlockInv.init {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    PrefixBlockInv 0 A (HnfState.init A) where
  mat_ge _ _ _ := by simp
  mul_ge i c _ := by simp [Matrix.one_apply]
  mul_lt_ge _ _ h := by omega
  inv_ge i c _ := by simp [Matrix.one_apply]
  inv_lt_ge _ _ h := by omega

private theorem PrefixBlockInv.mono {n : ℕ} {t : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {st : HnfState n} (h : PrefixBlockInv t A st) :
    PrefixBlockInv (t + 1) A st where
  mat_ge i c hi := h.mat_ge i c (by omega)
  mul_ge i c hi := h.mul_ge i c (by omega)
  mul_lt_ge i c hi hc := by
    by_cases hit : i.val < t
    · exact h.mul_lt_ge i c hit (by omega)
    · rw [h.mul_ge i c (by omega)]
      have hne : i ≠ c := by intro heq; subst heq; omega
      simp [hne]
  inv_ge i c hi := h.inv_ge i c (by omega)
  inv_lt_ge i c hi hc := by
    by_cases hit : i.val < t
    · exact h.inv_lt_ge i c hit (by omega)
    · rw [h.inv_ge i c (by omega)]
      have hne : i ≠ c := by intro heq; subst heq; omega
      simp [hne]

/-- Any `ReversibleStep n` whose forward matrix is block-diagonal `diag(F_m, I_{n-m})`
automatically has block-diagonal inverse and preserves `PrefixBlockInv m A`. -/
private theorem PrefixBlockInv.applyStep {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {st : HnfState n} (h : PrefixBlockInv m A st) (s : ReversibleStep n)
    (hfwd_ge : ∀ i c : Fin n, m ≤ i.val → s.fwd i c = if i = c then 1 else 0)
    (hfwd_lt : ∀ i c : Fin n, i.val < m → m ≤ c.val → s.fwd i c = 0) :
    PrefixBlockInv m A (applyStepPure st s) := by
  have hinv_ge : ∀ i c : Fin n, m ≤ i.val → s.inv i c = if i = c then 1 else 0 := by
    intro i c hi
    have h1 := congr_fun (congr_fun s.mul_inv i) c
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · simpa [hfwd_ge i i hi, Matrix.one_apply] using h1
    · intro k _ hki; rw [hfwd_ge i k hi]; simp [Ne.symm hki]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hinv_lt : ∀ i c : Fin n, i.val < m → m ≤ c.val → s.inv i c = 0 := by
    intro i c hi hc
    have h1 := congr_fun (congr_fun s.inv_mul i) c
    rw [Matrix.mul_apply, Finset.sum_eq_single c] at h1
    · have hne : i ≠ c := by intro heq; subst heq; omega
      simpa [hfwd_ge c c hc, Matrix.one_apply, hne] using h1
    · intro k _ hkc
      by_cases hkm : k.val < m
      · rw [hfwd_lt k c hkm hc, mul_zero]
      · rw [hfwd_ge k c (by omega)]; simp [hkc]
    · intro hc'; exact absurd (Finset.mem_univ c) hc'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c hi
    rw [applyStepPure_mat, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hfwd_ge i i hi, h.mat_ge i c hi]
    · intro k _ hki; rw [hfwd_ge i k hi]; simp [Ne.symm hki]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · intro i c hi
    rw [applyStepPure_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hfwd_ge i i hi, h.mul_ge i c hi]
    · intro k _ hki; rw [hfwd_ge i k hi]; simp [Ne.symm hki]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · intro i c hi hc
    rw [applyStepPure_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.val < m
    · rw [h.mul_lt_ge k c hk hc, mul_zero]
    · rw [hfwd_lt i k hi (by omega), zero_mul]
  · intro i c hi
    rw [applyStepPure_inv, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [h.inv_ge i i hi, hinv_ge i c hi]
    · intro k _ hki; rw [h.inv_ge i k hi]; simp [Ne.symm hki]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · intro i c hi hc
    rw [applyStepPure_inv, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.val < m
    · rw [hinv_lt k c hk hc, mul_zero]
    · rw [h.inv_lt_ge i k hi (by omega), zero_mul]

/-- Restrict a sum over `Fin n` whose terms vanish at `k.val ≥ m` to `Fin m`. -/
private theorem sum_fin_eq_castLE {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℤ)
    (hzero : ∀ k : Fin n, ¬ k.val < m → f k = 0) :
    ∑ k : Fin n, f k = ∑ r : Fin m, f (Fin.castLE hm r) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.val < m)]
  have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.val < m), f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_filter.mp hk).2
  rw [hz, add_zero]
  symm
  refine Finset.sum_nbij (Fin.castLE hm) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Leading `m × m` submatrix of `st.mul * A = st.mat` under `PrefixBlockInv m A st`. -/
private theorem prefixBlock_submatrix_mul {n m : ℕ} (hm : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℤ} {st : HnfState n}
    (hv : HnfStateValid A st) (hb : PrefixBlockInv m A st) :
    let U := st.mul.submatrix (Fin.castLE hm) (Fin.castLE hm)
    let Ui := st.inv.submatrix (Fin.castLE hm) (Fin.castLE hm)
    U * (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) =
      st.mat.submatrix (Fin.castLE hm) (Fin.castLE hm) ∧
    U * Ui = 1 ∧
    ∀ (c : Fin n) (i : Fin m),
      U.mulVec (fun r : Fin m ↦ A (Fin.castLE hm r) c) i = st.mat (Fin.castLE hm i) c := by
  intro U Ui
  have hcol : ∀ (c : Fin n) (i : Fin m),
      U.mulVec (fun r : Fin m ↦ A (Fin.castLE hm r) c) i = st.mat (Fin.castLE hm i) c := by
    intro c i
    rw [← hv.mul_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, U, Matrix.submatrix_apply]
    exact (sum_fin_eq_castLE hm (fun k ↦ st.mul (Fin.castLE hm i) k * A k c) fun k hk ↦ by
      rw [hb.mul_lt_ge (Fin.castLE hm i) k i.isLt (by omega), zero_mul]).symm
  refine ⟨?_, ?_, hcol⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol (Fin.castLE hm j) i
  · ext i j
    have h1 := congr_fun (congr_fun hv.mul_inv (Fin.castLE hm i)) (Fin.castLE hm j)
    simp only [Matrix.mul_apply, Matrix.one_apply, U, Ui, Matrix.submatrix_apply] at h1 ⊢
    rw [sum_fin_eq_castLE hm _ fun k hk ↦ by
      rw [hb.mul_lt_ge (Fin.castLE hm i) k i.isLt (by omega), zero_mul]] at h1
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Fin.castLE hm i ≠ Fin.castLE hm j := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [hij, hne, ↓reduceIte]

/-- Incoming matrix width at entry to stage `t`: under `IsPrefixRowHNF t`,
`PrefixBlockInv t A st`, `HasNonzeroLeadingMinors A`, and `matrixBitLength A ≤ b`, every entry
of `st.mat` has bit length `≤ principalStageBoundary t b = g(t, b)`. -/
private theorem stage_entry_matrixBitLength_le {n t b : ℕ} (ht : t < n)
    {A : Matrix (Fin n) (Fin n) ℤ} {st : HnfState n}
    (hlead : HasNonzeroLeadingMinors A) (hA : matrixBitLength A ≤ b)
    (hv : HnfStateValid A st) (hblk : PrefixBlockInv t A st) (hpref : IsPrefixRowHNF t st.mat) :
    matrixBitLength st.mat ≤ principalStageBoundary t b := by
  rw [matrixBitLength_le_iff]
  intro i c
  by_cases hit : i.val < t
  · have htn : t ≤ n := Nat.le_of_lt ht
    have hsub := prefixBlock_submatrix_mul htn hv hblk
    set U := st.mul.submatrix (Fin.castLE htn) (Fin.castLE htn)
    set At := A.submatrix (Fin.castLE htn) (Fin.castLE htn)
    set Ht := st.mat.submatrix (Fin.castLE htn) (Fin.castLE htn)
    have hAt_det : At.det ≠ 0 := hlead t htn
    have hAt_bl : matrixBitLength At ≤ b := le_trans (matrixBitLength_submatrix_le A _ _) hA
    have hHt_low : ∀ r d : Fin t, d < r → Ht r d = 0 := fun r d hdr ↦
      hpref.lower_zero r.isLt (Fin.lt_def.mpr (Fin.lt_def.mp hdr))
    have hHt_det : Ht.det = ∏ r : Fin t, Ht r r := det_of_lower_zero hHt_low
    have hU_det : U.det.natAbs = 1 := by
      have h1 : U.det * (st.inv.submatrix (Fin.castLE htn) (Fin.castLE htn)).det = 1 := by
        rw [← Matrix.det_mul, hsub.2.1, Matrix.det_one]
      have h2 : U.det.natAbs *
          (st.inv.submatrix (Fin.castLE htn) (Fin.castLE htn)).det.natAbs = 1 := by
        rw [← Int.natAbs_mul, h1]; rfl
      exact Nat.eq_one_of_mul_eq_one_right h2
    have hdet_eq : Ht.det.natAbs = At.det.natAbs := by
      rw [← hsub.1, Matrix.det_mul, Int.natAbs_mul, hU_det, one_mul]
    have hHt_pos : 0 < Ht.det := by
      rw [hHt_det]; exact Finset.prod_pos fun r _ ↦ hpref.diag_pos r.isLt
    have hHt_bound : ∀ r d : Fin t, (Ht r d).natAbs ≤ At.det.natAbs := by
      intro r d
      rw [← hdet_eq]
      have hdd_le : (Ht d d).natAbs ≤ Ht.det.natAbs := by
        have hdvd : Ht d d ∣ Ht.det := by
          rw [hHt_det]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ d)
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt hHt_pos))
          (Int.natAbs_dvd_natAbs.mpr hdvd)
      rcases lt_trichotomy r d with hrd | rfl | hdr
      · have hrd' : Fin.castLE htn r < Fin.castLE htn d := Fin.lt_def.mpr (Fin.lt_def.mp hrd)
        have hnn : 0 ≤ Ht r d := hpref.above_nonneg r.isLt d.isLt hrd'
        have hlt : Ht r d < Ht d d := hpref.above_lt r.isLt d.isLt hrd'
        have hp : 0 < Ht d d := hpref.diag_pos d.isLt
        exact le_trans (by omega) hdd_le
      · exact hdd_le
      · rw [hHt_low r d hdr]; simp
    have hv_bl : ∀ r : Fin t, integerBitLength (A (Fin.castLE htn r) c) ≤ b := fun r ↦
      le_trans (integerBitLength_entry_le_matrixBitLength A _ _) hA
    have hcram := integerBitLength_hnf_col_cramer hAt_det hsub.1 hHt_bound hAt_bl hv_bl ⟨i.val, hit⟩
    have hveq : U.mulVec (fun r : Fin t ↦ A (Fin.castLE htn r) c) ⟨i.val, hit⟩ = st.mat i c := by
      simpa using hsub.2.2 c ⟨i.val, hit⟩
    rw [hveq] at hcram
    exact hcram
  · rw [hblk.mat_ge i c (by omega)]
    exact le_trans (le_trans (integerBitLength_entry_le_matrixBitLength A i c) hA)
      (le_principalStageBoundary t b)

/-- Index map selecting rows `{0, ..., j - 1, t}` for the `(j + 1) × (j + 1)` minor invariant. -/
private def elimRowMap {n t : ℕ} (ht : t < n) (j : ℕ) (hj : j ≤ t) : Fin (j + 1) → Fin n :=
  fun a ↦ if h : a.val < j then ⟨a.val, by omega⟩ else ⟨t, ht⟩

/-- Unimodular `(j + 1) × (j + 1)` minor-tracking predicate: rows `{0, ..., j - 1, t}` of `B`
equal `W * B₀[{0, ..., j - 1, t}, :]` for some `W` with `|det W| = 1`. -/
private def HasUnimodularRowRel {n t : ℕ} (ht : t < n) (j : ℕ) (hj : j ≤ t)
    (B₀ B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ W : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ,
    W.det.natAbs = 1 ∧
    ∀ (a : Fin (j + 1)) (c : Fin n),
      B (elimRowMap ht j hj a) c = ∑ r : Fin (j + 1), W a r * B₀ (elimRowMap ht j hj r) c

private theorem hasUnimodularRowRel_zero {n t : ℕ} (ht : t < n)
    (B₀ : Matrix (Fin n) (Fin n) ℤ) :
    HasUnimodularRowRel ht 0 (Nat.zero_le t) B₀ B₀ := by
  refine ⟨1, by simp, ?_⟩
  intro a c
  rw [Finset.sum_eq_single a]
  · simp
  · intro r _ hra; exact absurd (Fin.ext (by omega)) hra
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Lift a `(j + 1) × (j + 1)` unimodular matrix on `{0, ..., j - 1, t}` to `{0, ..., j, t}`
by inserting an identity row/column at index `j`, then multiply on the left by `bezoutRowStepOfRun`
on `(j, j + 1)`. -/
private theorem hasUnimodularRowRel_succ {n t j : ℕ} (ht : t < n) (hj : j < t)
    {B₀ B B' : Matrix (Fin n) (Fin n) ℤ}
    (hrel : HasUnimodularRowRel ht j (Nat.le_of_lt hj) B₀ B)
    (hrowj : ∀ c : Fin n, B ⟨j, by omega⟩ c = B₀ ⟨j, by omega⟩ c)
    (bz : BoundedBezoutResult) (hf : bz.fwdMat * bz.invMat = 1) (hi : bz.invMat * bz.fwdMat = 1)
    (hB' : ∀ a c : Fin n,
      B' a c =
        if a = ⟨j, by omega⟩ then bz.fwdMat 0 0 * B ⟨j, by omega⟩ c + bz.fwdMat 0 1 * B ⟨t, ht⟩ c
        else if a = ⟨t, ht⟩ then bz.fwdMat 1 0 * B ⟨j, by omega⟩ c + bz.fwdMat 1 1 * B ⟨t, ht⟩ c
        else B a c) :
    HasUnimodularRowRel ht (j + 1) hj B₀ B' := by
  obtain ⟨W, hWdet, hWeq⟩ := hrel
  let idxJ : Fin (j + 2) := ⟨j, by omega⟩
  let idxT : Fin (j + 2) := Fin.last (j + 1)
  have hJT : idxJ ≠ idxT := by
    intro h; have := congrArg Fin.val h; simp [idxJ, idxT] at this
  have hmap_succAbove : ∀ x : Fin (j + 1),
      (if h : (idxJ.succAbove x).val < j then (⟨(idxJ.succAbove x).val, by omega⟩ : Fin (j + 1))
        else Fin.last j) = x := by
    intro x
    by_cases hx : x.val < j
    · have hlt : x.castSucc < idxJ := by simpa [Fin.lt_def, idxJ] using hx
      have hv : (idxJ.succAbove x).val = x.val := by simp [Fin.succAbove, hlt]
      simp only [hv, hx, ↓reduceDIte]
    · have hle : idxJ ≤ x.castSucc := by simp [Fin.le_def, idxJ]; omega
      have hv : (idxJ.succAbove x).val = x.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc idxJ x hle]; rfl
      have hnot : ¬ (idxJ.succAbove x).val < j := by omega
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext (by simp; omega)
  let Wlift : Matrix (Fin (j + 2)) (Fin (j + 2)) ℤ := Matrix.of fun a r ↦
    if _ : a = idxJ then
      if r = idxJ then 1 else 0
    else if _ : r = idxJ then
      0
    else
      W (if h1 : a.val < j then ⟨a.val, by omega⟩ else Fin.last j)
        (if h2 : r.val < j then ⟨r.val, by omega⟩ else Fin.last j)
  have hWlift_sub : Wlift.submatrix idxJ.succAbove idxJ.succAbove = W := by
    ext a r
    simp only [Matrix.submatrix_apply, Wlift, Matrix.of_apply, Fin.succAbove_ne idxJ a,
      Fin.succAbove_ne idxJ r, ↓reduceDIte, hmap_succAbove]
  have hWlift_det : Wlift.det.natAbs = 1 := by
    rw [Matrix.det_succ_row Wlift idxJ, Finset.sum_eq_single idxJ]
    · have hdiag : Wlift idxJ idxJ = 1 := by simp [Wlift]
      rw [hdiag, hWlift_sub, mul_one, Int.natAbs_mul, hWdet, mul_one, Int.natAbs_pow]
      norm_num
    · intro r _ hr; simp [Wlift, hr]
    · intro h; exact absurd (Finset.mem_univ idxJ) h
  have hWlift_mul : ∀ (a : Fin (j + 2)) (c : Fin n),
      B (elimRowMap ht (j + 1) hj a) c =
        ∑ r : Fin (j + 2), Wlift a r * B₀ (elimRowMap ht (j + 1) hj r) c := by
    intro a c
    by_cases ha : a = idxJ
    · subst ha
      rw [Finset.sum_eq_single idxJ]
      · simp only [Wlift, Matrix.of_apply, ↓reduceDIte, ↓reduceIte, one_mul]
        have hmap : elimRowMap ht (j + 1) hj idxJ = ⟨j, by omega⟩ := by simp [elimRowMap, idxJ]
        rw [hmap, hrowj c]
      · intro r _ hr; simp [Wlift, hr]
      · intro h; exact absurd (Finset.mem_univ idxJ) h
    · let a' : Fin (j + 1) := if h1 : a.val < j then ⟨a.val, by omega⟩ else Fin.last j
      have ha_map : elimRowMap ht (j + 1) hj a = elimRowMap ht j (Nat.le_of_lt hj) a' := by
        have hne_val : a.val ≠ j := fun h ↦ ha (Fin.ext h)
        by_cases h1 : a.val < j
        · simp [elimRowMap, a', h1, show a.val < j + 1 by omega]
        · have hnot : ¬ a.val < j + 1 := by omega
          simp [elimRowMap, a', h1, hnot]
      rw [ha_map, hWeq a' c]
      symm
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ idxJ)]
      have hzero_j : Wlift a idxJ * B₀ (elimRowMap ht (j + 1) hj idxJ) c = 0 := by simp [Wlift, ha]
      rw [hzero_j, add_zero]
      symm
      refine Finset.sum_nbij idxJ.succAbove ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne idxJ r, Finset.mem_univ _⟩
      · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
      · intro r hr
        obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hr).1
        exact ⟨r', Finset.mem_univ _, rfl⟩
      · intro r _
        have hrmap : elimRowMap ht (j + 1) hj (idxJ.succAbove r) =
            elimRowMap ht j (Nat.le_of_lt hj) r := by
          by_cases h : r.val < j
          · have hlt : r.castSucc < idxJ := by simpa [Fin.lt_def, idxJ] using h
            have hv : (idxJ.succAbove r).val = r.val := by simp [Fin.succAbove, hlt]
            simp [elimRowMap, h, hv, show r.val < j + 1 by omega]
          · have hle : idxJ ≤ r.castSucc := by simp [Fin.le_def, idxJ]; omega
            have hv : (idxJ.succAbove r).val = r.val + 1 := by
              rw [Fin.succAbove_of_le_castSucc idxJ r hle]; rfl
            have hnot : ¬ (idxJ.succAbove r).val < j + 1 := by omega
            simp [elimRowMap, h, hnot]
        simp only [Wlift, Matrix.of_apply, ha, Fin.succAbove_ne idxJ r, ↓reduceDIte,
          hmap_succAbove, hrmap]
        rfl
  let EStep : ReversibleStep (j + 2) := bezoutRowStepOfRun idxJ idxT hJT bz hf hi
  refine ⟨EStep.fwd * Wlift, ?_, ?_⟩
  · rw [Matrix.det_mul, Int.natAbs_mul, EStep.natAbs_det_fwd, hWlift_det, one_mul]
  · intro a c
    -- Let `colMat` have column `0` equal to `B (elimRowMap ... r) c`.
    let colMat : Matrix (Fin (j + 2)) (Fin (j + 2)) ℤ :=
      Matrix.of fun k _ ↦ B (elimRowMap ht (j + 1) hj k) c
    have hsum_eq : ∑ r : Fin (j + 2),
        (EStep.fwd * Wlift) a r * B₀ (elimRowMap ht (j + 1) hj r) c =
        (EStep.fwd * colMat) a 0 := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, ← hWlift_mul k c]
      rfl
    rw [hsum_eq, bezoutRowStepOfRun_mul_apply, hB']
    have hmapJ : elimRowMap ht (j + 1) hj idxJ = ⟨j, by omega⟩ := by simp [elimRowMap, idxJ]
    have hmapT : elimRowMap ht (j + 1) hj idxT = ⟨t, ht⟩ := by simp [elimRowMap, idxT]
    by_cases haJ : a = idxJ
    · subst haJ; simp [colMat, hmapJ, hmapT]
    · by_cases haT : a = idxT
      · subst haT
        have hjt_ne : (⟨t, ht⟩ : Fin n) ≠ ⟨j, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [colMat, haJ, hjt_ne, hmapJ, hmapT]
      · have hav : a.val < j := by
          have h1 : a.val ≠ j := fun h ↦ haJ (Fin.ext h)
          have h2 : a.val ≠ j + 1 := fun h ↦ haT (Fin.ext h)
          omega
        have hneJ : elimRowMap ht (j + 1) hj a ≠ ⟨j, by omega⟩ := by
          simp only [elimRowMap, show a.val < j + 1 by omega, ↓reduceDIte]
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hneT : elimRowMap ht (j + 1) hj a ≠ ⟨t, ht⟩ := by
          simp only [elimRowMap, show a.val < j + 1 by omega, ↓reduceDIte]
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [colMat, haJ, haT, hneJ, hneT]

/-- Determinant minor bound on row `t` during the Bezout elimination loop of stage `t`:
every entry `B ⟨t, ht⟩ c` has bit length `≤ principalMinorWidth t b₀ = m(t, b₀)`. -/
private theorem elim_rowT_bitLength_le {n t j b₀ : ℕ} (ht : t < n) (hj : j ≤ t)
    {B₀ B : Matrix (Fin n) (Fin n) ℤ}
    (hB₀ : matrixBitLength B₀ ≤ b₀)
    (hrel : HasUnimodularRowRel ht j hj B₀ B)
    (hlow : ∀ (i d : Fin n), i.val < j → d < i → B i d = 0)
    (hdiag : ∀ (i : Fin n), i.val < j → 0 < B i i)
    (hrowT_zero : ∀ (d : Fin n), d.val < j → B ⟨t, ht⟩ d = 0)
    (c : Fin n) :
    integerBitLength (B ⟨t, ht⟩ c) ≤ principalMinorWidth t b₀ := by
  obtain ⟨W, hWdet, hWeq⟩ := hrel
  let colMap : Fin (j + 1) → Fin n := fun d ↦ if h : d.val < j then ⟨d.val, by omega⟩ else c
  let M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ := B.submatrix (elimRowMap ht j hj) colMap
  let M₀ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ := B₀.submatrix (elimRowMap ht j hj) colMap
  have hM_eq : M = W * M₀ := by
    ext a d
    simpa [M, M₀, Matrix.submatrix_apply, Matrix.mul_apply] using hWeq a (colMap d)
  have hM_low : ∀ ⦃a d : Fin (j + 1)⦄, d < a → M a d = 0 := by
    intro a d hda
    have hdj : d.val < j := by omega
    have hcd : colMap d = ⟨d.val, by omega⟩ := by simp [colMap, hdj]
    simp only [M, Matrix.submatrix_apply, hcd]
    by_cases haj : a.val < j
    · have har : elimRowMap ht j hj a = ⟨a.val, by omega⟩ := by simp [elimRowMap, haj]
      rw [har]
      exact hlow ⟨a.val, by omega⟩ ⟨d.val, by omega⟩ haj (Fin.lt_def.mpr (Fin.lt_def.mp hda))
    · have har : elimRowMap ht j hj a = ⟨t, ht⟩ := by simp [elimRowMap, haj]
      rw [har]
      exact hrowT_zero ⟨d.val, by omega⟩ hdj
  have hM_det : M.det = (∏ a : Fin (j + 1), M a a) := det_of_lower_zero hM_low
  have hprod_split : (∏ a : Fin (j + 1), M a a) =
      (∏ a : Fin j, M a.castSucc a.castSucc) * M (Fin.last j) (Fin.last j) :=
    Fin.prod_univ_castSucc fun a ↦ M a a
  have hlast : M (Fin.last j) (Fin.last j) = B ⟨t, ht⟩ c := by
    simp only [M, Matrix.submatrix_apply, elimRowMap, colMap, Fin.val_last, lt_irrefl, ↓reduceDIte]
  have hpref_pos : 0 < ∏ a : Fin j, M a.castSucc a.castSucc := by
    refine Finset.prod_pos fun a _ ↦ ?_
    have ha : a.castSucc.val < j := a.isLt
    simp only [M, Matrix.submatrix_apply, elimRowMap, colMap, ha, ↓reduceDIte]
    exact hdiag ⟨a.val, by omega⟩ a.isLt
  have hle_det : (B ⟨t, ht⟩ c).natAbs ≤ M₀.det.natAbs := by
    have h1 : M.det.natAbs = M₀.det.natAbs := by
      rw [hM_eq, Matrix.det_mul, Int.natAbs_mul, hWdet, one_mul]
    rw [← h1, hM_det, hprod_split, hlast, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt hpref_pos))
  have hM₀_bl : matrixBitLength M₀ ≤ b₀ := le_trans (matrixBitLength_submatrix_le B₀ _ _) hB₀
  have hdet_bl : integerBitLength M₀.det ≤ detWidthBound (j + 1) b₀ :=
    integerBitLength_det_le_detWidthBound hM₀_bl
  exact le_trans (Nat.size_le_size hle_det)
    (le_trans hdet_bl (detWidthBound_le_principalMinorWidth hj))

/-! ### Principal HNF: stage sub-loops (pure and instrumented) -/

/-- Pure Bezout elimination loop in stage `t` clearing columns `0, ..., j - 1` of row `t`. -/
private def principalElimLoopPure {n : ℕ} (t : ℕ) (ht : t < n) :
    HnfState n → (j : ℕ) → j ≤ t → HnfState n
  | st, 0, _ => st
  | st, j + 1, hj =>
      let prev := principalElimLoopPure t ht st j (Nat.le_of_succ_le hj)
      let rowJ : Fin n := ⟨j, by omega⟩
      let rowT : Fin n := ⟨t, ht⟩
      let hne : rowJ ≠ rowT := by
        intro h; have := congrArg Fin.val h; simp [rowJ, rowT] at this; omega
      applyStepPure prev (bezoutRowStep rowJ rowT hne (prev.mat rowJ rowJ) (prev.mat rowT rowJ))

/-- Instrumented Bezout elimination loop in stage `t`. -/
private def principalElimLoopExec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (t : ℕ) (ht : t < n) :
    HnfCoveredExec A → (j : ℕ) → j ≤ t → HnfCoveredExec A
  | ex, 0, _ => ex
  | ex, j + 1, hj =>
      let prev := principalElimLoopExec t ht ex j (Nat.le_of_succ_le hj)
      let rowJ : Fin n := ⟨j, by omega⟩
      let rowT : Fin n := ⟨t, ht⟩
      let hne : rowJ ≠ rowT := by
        intro h; have := congrArg Fin.val h; simp [rowJ, rowT] at this; omega
      let x := prev.state.mat rowJ rowJ
      let y := prev.state.mat rowT rowJ
      prev.step (.bezout rowJ rowT hne x y (boundedBezoutRun x y) rfl)

/-- Pure inner loop reducing entries `0, ..., i - 1` above pivot `(k, k)`. -/
private def principalReduceColPure {n : ℕ} (k : ℕ) (hk : k < n) :
    HnfState n → (i : ℕ) → i ≤ k → HnfState n
  | st, 0, _ => st
  | st, i + 1, hi =>
      let prev := principalReduceColPure k hk st i (Nat.le_of_succ_le hi)
      let rowI : Fin n := ⟨i, by omega⟩
      let rowK : Fin n := ⟨k, hk⟩
      let hne : rowI ≠ rowK := by
        intro h; have := congrArg Fin.val h; simp [rowI, rowK] at this; omega
      let q := (signMagnitudeDivModRun (prev.mat rowI rowK) (prev.mat rowK rowK)).quot
      applyStepPure prev (rowAddStep rowI rowK hne (-q))

/-- Instrumented inner loop reducing entries `0, ..., i - 1` above pivot `(k, k)`. -/
private def principalReduceColExec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (k : ℕ) (hk : k < n) :
    HnfCoveredExec A → (i : ℕ) → i ≤ k → HnfCoveredExec A
  | ex, 0, _ => ex
  | ex, i + 1, hi =>
      let prev := principalReduceColExec k hk ex i (Nat.le_of_succ_le hi)
      let rowI : Fin n := ⟨i, by omega⟩
      let rowK : Fin n := ⟨k, hk⟩
      let hne : rowI ≠ rowK := by
        intro h; have := congrArg Fin.val h; simp [rowI, rowK] at this; omega
      let a := prev.state.mat rowI rowK
      let b := prev.state.mat rowK rowK
      prev.step (.reduceAbove rowI rowK hne a b (signMagnitudeDivModRun a b) rfl)

/-- Pure outer reduction-above loop reducing columns `1, ..., m` above their diagonal pivots. -/
private def principalReduceAllPure {n : ℕ} : HnfState n → (m : ℕ) → m < n → HnfState n
  | st, 0, _ => st
  | st, k + 1, hk =>
      let prev := principalReduceAllPure st k (by omega)
      principalReduceColPure (k + 1) hk prev (k + 1) (le_refl (k + 1))

/-- Instrumented outer reduction-above loop reducing columns `1, ..., m`. -/
private def principalReduceAllExec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} :
    HnfCoveredExec A → (m : ℕ) → m < n → HnfCoveredExec A
  | ex, 0, _ => ex
  | ex, k + 1, hk =>
      let prev := principalReduceAllExec ex k (by omega)
      principalReduceColExec (k + 1) hk prev (k + 1) (le_refl (k + 1))

/-- Pure stage `t` of principal HNF: Bezout elimination, row-`t` normalization, and reduction
above pivots `1..t`. -/
private def principalStagePure {n : ℕ} (t : ℕ) (ht : t < n) (st : HnfState n) : HnfState n :=
  let st1 := principalElimLoopPure t ht st t (le_refl t)
  let rowT : Fin n := ⟨t, ht⟩
  let st2 := applyStepPure st1
    (rowScaleStep rowT (normUnitVal (st1.mat rowT rowT)) (normUnitVal_mul_self _))
  principalReduceAllPure st2 t ht

/-- Instrumented stage `t` of principal HNF. -/
private def principalStageExec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : ℕ) (ht : t < n) (ex : HnfCoveredExec A) : HnfCoveredExec A :=
  let ex1 := principalElimLoopExec t ht ex t (le_refl t)
  let rowT : Fin n := ⟨t, ht⟩
  let ex2 := ex1.step (.normalize rowT (ex1.state.mat rowT rowT))
  principalReduceAllExec ex2 t ht

/-- Pure stage loop executing stages `0, ..., m - 1`. -/
private def principalLoopPure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (m : ℕ) → m ≤ n → HnfState n
  | 0, _ => HnfState.init A
  | t + 1, ht => principalStagePure t ht (principalLoopPure A t (Nat.le_of_succ_le ht))

/-- Instrumented stage loop executing stages `0, ..., m - 1`. -/
private def principalLoopExec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (m : ℕ) → m ≤ n → HnfCoveredExec A
  | 0, _ => HnfCoveredExec.init A
  | t + 1, ht => principalStageExec t ht (principalLoopExec A t (Nat.le_of_succ_le ht))

/-- Pure principal HNF algorithm on an `n × n` integer matrix (Section 3.2). -/
def principalHnfPure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : HnfState n :=
  principalLoopPure A n (le_refl n)

/-- Instrumented principal HNF algorithm returning a covered execution (`HnfCoveredExec A`). -/
def principalHnfExec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : HnfCoveredExec A :=
  principalLoopExec A n (le_refl n)

/-! ### Alignment proofs for principal HNF -/

private theorem principalElimLoopExec_val {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (t : ℕ) (ht : t < n) (ex : HnfCoveredExec A) :
    ∀ (j : ℕ) (hj : j ≤ t),
      (principalElimLoopExec t ht ex j hj).state = principalElimLoopPure t ht ex.state j hj := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [principalElimLoopExec, principalElimLoopPure]
    rw [HnfCoveredExec.step_state, HnfScalarStep.step_bezout, ih (Nat.le_of_succ_le hj)]

private theorem principalReduceColExec_val {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (k : ℕ) (hk : k < n) (ex : HnfCoveredExec A) :
    ∀ (i : ℕ) (hi : i ≤ k),
      (principalReduceColExec k hk ex i hi).state = principalReduceColPure k hk ex.state i hi := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    simp only [principalReduceColExec, principalReduceColPure]
    rw [HnfCoveredExec.step_state, HnfScalarStep.step_reduceAbove, ih (Nat.le_of_succ_le hi)]

private theorem principalReduceAllExec_val {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (ex : HnfCoveredExec A) :
    ∀ (m : ℕ) (hm : m < n),
      (principalReduceAllExec ex m hm).state = principalReduceAllPure ex.state m hm := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [principalReduceAllExec, principalReduceAllPure]
    rw [principalReduceColExec_val, ih (by omega)]

/-- Alignment: `principalHnfExec` computes the exact same state as `principalHnfPure`. -/
theorem principalHnfExec_val {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (principalHnfExec A).state = principalHnfPure A := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ n),
      (principalLoopExec A m hm).state = principalLoopPure A m hm from h n (le_refl n)
  intro m
  induction m with
  | zero =>
    intro _
    simp [principalLoopExec, principalLoopPure]
  | succ t ih =>
    intro ht
    simp only [principalLoopExec, principalLoopPure, principalStageExec, principalStagePure]
    rw [principalReduceAllExec_val, HnfCoveredExec.step_state, HnfScalarStep.step_normalize,
      principalElimLoopExec_val, ih (Nat.le_of_succ_le ht)]

/-! ### Stage-by-stage correctness, transition counts, and width proofs -/

/-- Support lemma for `.bezout` on rows `i, j < m`: preserves `PrefixBlockInv m`. -/
private theorem prefixBlock_bezout {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {st : HnfState n}
    (h : PrefixBlockInv m A st) (i j : Fin n) (hij : i ≠ j) (hi : i.val < m) (hj : j.val < m)
    (x y : ℤ) (run : BoundedBezoutResult) (hrun : run = boundedBezoutRun x y) :
    PrefixBlockInv m A (applyStepPure st (HnfScalarStep.bezout i j hij x y run hrun).step) := by
  refine h.applyStep _ ?_ ?_
  · intro a c ha
    have hai : a ≠ i := by intro heq; subst heq; omega
    have haj : a ≠ j := by intro heq; subst heq; omega
    have hmul := HnfScalarStep.step_bezout_mul_apply i j hij x y run hrun 1 a c
    simpa [hai, haj, Matrix.one_apply] using hmul
  · intro a c _ hc
    have hci : i ≠ c := by intro heq; subst heq; omega
    have hcj : j ≠ c := by intro heq; subst heq; omega
    have hac : a ≠ c := by intro heq; subst heq; omega
    have hmul := HnfScalarStep.step_bezout_mul_apply i j hij x y run hrun 1 a c
    rw [Matrix.mul_one] at hmul; rw [hmul]
    split_ifs <;> simp [hci, hcj, hac]

/-- Support lemma for `.reduceAbove` on rows `i, j < m`. -/
private theorem prefixBlock_reduceAbove {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {st : HnfState n}
    (h : PrefixBlockInv m A st) (i j : Fin n) (hij : i ≠ j) (hi : i.val < m) (hj : j.val < m)
    (a b : ℤ) (run : DivModResult) (hrun : run = signMagnitudeDivModRun a b) :
    PrefixBlockInv m A
      (applyStepPure st (HnfScalarStep.reduceAbove i j hij a b run hrun).step) := by
  rw [HnfScalarStep.step_reduceAbove]
  refine h.applyStep _ ?_ ?_
  · intro r c hr
    have hri : r ≠ i := by intro heq; subst heq; omega
    simpa [hri, Matrix.one_apply] using rowAddStep_mul_apply i j hij (-run.quot) 1 r c
  · intro r c _ hc
    have hci : i ≠ c := by intro heq; subst heq; omega
    have hcj : j ≠ c := by intro heq; subst heq; omega
    have hrc : r ≠ c := by intro heq; subst heq; omega
    have hmul := rowAddStep_mul_apply i j hij (-run.quot) 1 r c
    rw [Matrix.mul_one] at hmul; rw [hmul]
    split_ifs <;> simp [hci, hcj, hrc]

/-- Support lemma for `.normalize` on row `i < m`. -/
private theorem prefixBlock_normalize {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {st : HnfState n}
    (h : PrefixBlockInv m A st) (i : Fin n) (hi : i.val < m) (x : ℤ) :
    PrefixBlockInv m A (applyStepPure st (HnfScalarStep.normalize i x).step) := by
  rw [HnfScalarStep.step_normalize]
  refine h.applyStep _ ?_ ?_
  · intro r c hr
    have hri : r ≠ i := by intro heq; subst heq; omega
    simpa [hri, Matrix.one_apply] using
      rowScaleStep_mul_apply i (normUnitVal x) (normUnitVal_mul_self x) 1 r c
  · intro r c _ hc
    have hci : i ≠ c := by intro heq; subst heq; omega
    have hrc : r ≠ c := by intro heq; subst heq; omega
    have hmul := rowScaleStep_mul_apply i (normUnitVal x) (normUnitVal_mul_self x) 1 r c
    rw [Matrix.mul_one] at hmul; rw [hmul]
    split_ifs <;> simp [hci, hrc]

/-- Stage `t`, Sub-phase 1 specification (`principalElimLoopExec`). -/
private theorem principalElimLoopExec_spec {n t b₀ : ℕ} (ht : t < n)
    {A : Matrix (Fin n) (Fin n) ℤ} {ex₀ : HnfCoveredExec A}
    (hB₀ : matrixBitLength ex₀.state.mat ≤ b₀)
    (hblk₀ : PrefixBlockInv (t + 1) A ex₀.state)
    (hpref₀ : IsPrefixRowHNF t ex₀.state.mat)
    (W : ℕ) (hW_ge : principalElimRowWidth t b₀ ≤ W)
    (htr₀ : ∀ tr ∈ ex₀.transitions,
      tr.scalar.OperandBound W ∧ matrixBitLength tr.src.mat ≤ W ∧ matrixBitLength tr.dst.mat ≤ W) :
    ∀ (j : ℕ) (hj : j ≤ t),
      let ex := principalElimLoopExec t ht ex₀ j hj
      PrefixBlockInv (t + 1) A ex.state ∧
      HasUnimodularRowRel ht j hj ex₀.state.mat ex.state.mat ∧
      (∀ (i d : Fin n), i.val < t → d < i → ex.state.mat i d = 0) ∧
      (∀ (i : Fin n), i.val < t → 0 < ex.state.mat i i) ∧
      (∀ (d : Fin n), d.val < j → ex.state.mat ⟨t, ht⟩ d = 0) ∧
      (∀ (i c : Fin n), i ≠ ⟨t, ht⟩ → j ≤ i.val → ex.state.mat i c = ex₀.state.mat i c) ∧
      matrixBitLength ex.state.mat ≤ principalElimRowWidth t b₀ ∧
      ex.transitions.length = ex₀.transitions.length + j ∧
      (∀ tr ∈ ex.transitions,
        tr.scalar.OperandBound W ∧ matrixBitLength tr.src.mat ≤ W ∧
          matrixBitLength tr.dst.mat ≤ W) := by
  intro j
  have hm_le_o : principalMinorWidth t b₀ ≤ principalElimRowWidth t b₀ :=
    principalMinorWidth_le_elimRow t b₀
  have hb₀_le_o : b₀ ≤ principalElimRowWidth t b₀ :=
    le_principalElimRowWidth t b₀
  induction j with
  | zero =>
    intro hj
    dsimp only [principalElimLoopExec]
    exact ⟨hblk₀, hasUnimodularRowRel_zero ht ex₀.state.mat,
      fun i d hi hdi ↦ hpref₀.lower_zero hi hdi,
      fun i hi ↦ hpref₀.diag_pos hi,
      fun _ hd ↦ by omega,
      fun _ _ _ _ ↦ rfl,
      le_trans hB₀ hb₀_le_o,
      by omega,
      htr₀⟩
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    set prev := principalElimLoopExec t ht ex₀ j (Nat.le_of_succ_le hj)
    set rowJ : Fin n := ⟨j, by omega⟩
    set rowT : Fin n := ⟨t, ht⟩
    have hne : rowJ ≠ rowT := by
      intro h; have := congrArg Fin.val h; simp [rowJ, rowT] at this; omega
    set x := prev.state.mat rowJ rowJ
    set y := prev.state.mat rowT rowJ
    set bz := boundedBezoutRun x y
    have hbz := boundedBezoutRun_spec x y
    set sc : HnfScalarStep n := .bezout rowJ rowT hne x y bz rfl
    set tr := execHnfTransition prev.state sc
    have hnext_st : (prev.step sc).state = tr.dst := prev.step_state_eq_dst sc
    have htr_dst : tr.dst = applyStepPure prev.state sc.step := by simpa [tr] using tr.dst_eq_pure
    have htr_mat : ∀ a c : Fin n,
        tr.dst.mat a c =
          if a = rowJ then
            bz.fwdMat 0 0 * prev.state.mat rowJ c + bz.fwdMat 0 1 * prev.state.mat rowT c
          else if a = rowT then
            bz.fwdMat 1 0 * prev.state.mat rowJ c + bz.fwdMat 1 1 * prev.state.mat rowT c
          else prev.state.mat a c := by
      intro a c
      rw [htr_dst, applyStepPure_mat]
      exact HnfScalarStep.step_bezout_mul_apply rowJ rowT hne x y bz rfl prev.state.mat a c
    have hrowJ_eq : ∀ c : Fin n, prev.state.mat rowJ c = ex₀.state.mat rowJ c :=
      fun c ↦ hprev.2.2.2.2.2.1 rowJ c hne (le_refl j)
    have hx_pos : 0 < x := hprev.2.2.2.1 rowJ hj
    have hx_bl : integerBitLength x ≤ b₀ := by
      change integerBitLength (prev.state.mat rowJ rowJ) ≤ b₀
      rw [hrowJ_eq rowJ]
      exact le_trans (integerBitLength_entry_le_matrixBitLength ex₀.state.mat rowJ rowJ) hB₀
    have hrowT_prev_bl : ∀ c : Fin n,
        integerBitLength (prev.state.mat rowT c) ≤ principalMinorWidth t b₀ :=
      fun c ↦ elim_rowT_bitLength_le ht (Nat.le_of_succ_le hj) hB₀ hprev.2.1
        (fun i d hi hdi ↦ hprev.2.2.1 i d (by omega) hdi)
        (fun i hi ↦ hprev.2.2.2.1 i (by omega))
        hprev.2.2.2.2.1 c
    have hy_bl : integerBitLength y ≤ principalMinorWidth t b₀ := hrowT_prev_bl rowJ
    have hrel_new : HasUnimodularRowRel ht (j + 1) hj ex₀.state.mat tr.dst.mat :=
      hasUnimodularRowRel_succ ht hj hprev.2.1 hrowJ_eq bz hbz.2.2.2.2.1 hbz.2.2.2.2.2.1 htr_mat
    have hlow_new : ∀ (i d : Fin n), i.val < t → d < i → tr.dst.mat i d = 0 := by
      intro i d hi hdi
      have hiT : i ≠ rowT := by intro h; subst h; simp [rowT] at hi
      rw [htr_mat i d]
      by_cases hiJ : i = rowJ
      · subst hiJ; simp only [↓reduceIte]
        have hdj : d.val < j := by simpa [Fin.lt_def, rowJ] using hdi
        rw [hprev.2.2.1 rowJ d hj hdi, hprev.2.2.2.2.1 d hdj]
        ring
      · simp only [hiJ, hiT, ↓reduceIte]
        exact hprev.2.2.1 i d hi hdi
    have hdiag_new : ∀ (i : Fin n), i.val < t → 0 < tr.dst.mat i i := by
      intro i hi
      have hiT : i ≠ rowT := by intro h; subst h; simp [rowT] at hi
      rw [htr_mat i i]
      by_cases hiJ : i = rowJ
      · subst hiJ; simp only [↓reduceIte]
        change bz.fwdMat 0 0 * x + bz.fwdMat 0 1 * y > 0
        rw [hbz.2.2.2.2.2.2.1]
        exact hbz.2.2.2.1 (Or.inl (ne_of_gt hx_pos))
      · simp only [hiJ, hiT, ↓reduceIte]
        exact hprev.2.2.2.1 i hi
    have hrowT_zero_new : ∀ (d : Fin n), d.val < j + 1 → tr.dst.mat rowT d = 0 := by
      intro d hd
      rw [htr_mat rowT d]; simp only [Ne.symm hne, ↓reduceIte]
      by_cases hdj : d.val < j
      · rw [hprev.2.2.1 rowJ d hj (by simpa [Fin.lt_def, rowJ] using hdj),
          hprev.2.2.2.2.1 d hdj]
        ring
      · have hdeq : d = rowJ := by ext; change d.val = j; omega
        subst hdeq
        exact hbz.2.2.2.2.2.2.2.1
    have hrowJ_new_bl : ∀ c : Fin n,
        integerBitLength (tr.dst.mat rowJ c) ≤ principalElimRowWidth t b₀ := by
      intro c
      rw [htr_mat rowJ c]; simp only [↓reduceIte]
      have hs_bl : integerBitLength (bz.fwdMat 0 0) ≤ principalMinorWidth t b₀ := by
        have h1 := hbz.2.2.2.2.2.2.2.2.2.2.1
        rcases le_total 1 y.natAbs with h1y | h1y
        · rw [max_eq_right h1y] at h1
          exact le_trans (Nat.size_le_size h1) hy_bl
        · rw [max_eq_left h1y] at h1
          exact le_trans (Nat.size_le_size h1) (one_le_principalMinorWidth t b₀)
      have ht_bl : integerBitLength (bz.fwdMat 0 1) ≤ b₀ := by
        have h1 := hbz.2.2.2.2.2.2.2.2.2.2.2.1
        have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr (ne_of_gt hx_pos)
        rw [max_eq_right hx1] at h1
        exact le_trans (Nat.size_le_size h1) hx_bl
      have hJc_bl : integerBitLength (prev.state.mat rowJ c) ≤ b₀ := by
        rw [hrowJ_eq c]
        exact le_trans (integerBitLength_entry_le_matrixBitLength ex₀.state.mat rowJ c) hB₀
      have hTc_bl : integerBitLength (prev.state.mat rowT c) ≤ principalMinorWidth t b₀ :=
        hrowT_prev_bl c
      have ht1 := le_trans (integerBitLength_mul_le _ _) (Nat.add_le_add hs_bl hJc_bl)
      have ht2 := le_trans (integerBitLength_mul_le _ _) (Nat.add_le_add ht_bl hTc_bl)
      have hadd := integerBitLength_add_le
        (bz.fwdMat 0 0 * prev.state.mat rowJ c) (bz.fwdMat 0 1 * prev.state.mat rowT c)
      have hmax : max (integerBitLength (bz.fwdMat 0 0 * prev.state.mat rowJ c))
          (integerBitLength (bz.fwdMat 0 1 * prev.state.mat rowT c)) ≤
          b₀ + principalMinorWidth t b₀ := by
        apply max_le <;> omega
      have ho := add_minor_succ_le_elimRow t b₀
      omega
    have hrowT_new_bl : ∀ c : Fin n,
        integerBitLength (tr.dst.mat rowT c) ≤ principalMinorWidth t b₀ :=
      fun c ↦ elim_rowT_bitLength_le ht hj hB₀ hrel_new
        (fun i d hi hdi ↦ hlow_new i d (by omega) hdi)
        (fun i hi ↦ hdiag_new i (by omega))
        hrowT_zero_new c
    have hdst_bl : matrixBitLength tr.dst.mat ≤ principalElimRowWidth t b₀ := by
      rw [matrixBitLength_le_iff]
      intro a c
      by_cases haJ : a = rowJ
      · subst haJ; exact hrowJ_new_bl c
      · by_cases haT : a = rowT
        · subst haT; exact le_trans (hrowT_new_bl c) hm_le_o
        · rw [htr_mat a c]; simp only [haJ, haT, ↓reduceIte]
          exact le_trans (integerBitLength_entry_le_matrixBitLength _ a c)
            hprev.2.2.2.2.2.2.1
    dsimp only [principalElimLoopExec]
    change PrefixBlockInv (t + 1) A (prev.step sc).state ∧ _
    rw [hnext_st]
    refine ⟨?_, hrel_new, hlow_new, hdiag_new, hrowT_zero_new, ?_, hdst_bl, ?_, ?_⟩
    · rw [htr_dst]
      exact prefixBlock_bezout hprev.1 rowJ rowT hne (by simp [rowJ]; omega)
        (by simp [rowT]) x y bz rfl
    · intro i c hiT hij
      have hiJ : i ≠ rowJ := by intro h; subst h; simp [rowJ] at hij
      rw [htr_mat i c]; simp only [hiJ, hiT, ↓reduceIte]
      exact hprev.2.2.2.2.2.1 i c hiT (by omega)
    · rw [HnfCoveredExec.step_transitions, List.length_append, List.length_singleton]
      have hlp : prev.transitions.length = ex₀.transitions.length + j :=
        hprev.2.2.2.2.2.2.2.1
      change prev.transitions.length + 1 = ex₀.transitions.length + (j + 1)
      omega
    · intro s hmem
      rw [HnfCoveredExec.step_transitions] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem_prev | rfl
      · exact hprev.2.2.2.2.2.2.2.2 s hmem_prev
      · simp only [execHnfTransition_src, execHnfTransition_scalar]
        exact ⟨HnfScalarStep.operandBound_bezout _ _ _ _ _ _ _
            (le_trans hx_bl (le_trans hb₀_le_o hW_ge))
            (le_trans hy_bl (le_trans hm_le_o hW_ge)),
          le_trans hprev.2.2.2.2.2.2.1 hW_ge,
          le_trans hdst_bl hW_ge⟩

/-- Stage `t`, Sub-phase 3 inner loop specification (`principalReduceColExec`). -/
private theorem principalReduceColExec_spec {n t k b₀ M : ℕ}
    (hk : k < n) (hkt : k ≤ t) (ht : t < n)
    {A : Matrix (Fin n) (Fin n) ℤ} {ex₀ : HnfCoveredExec A}
    (hblk₀ : PrefixBlockInv (t + 1) A ex₀.state)
    (hlow₀ : ∀ (i d : Fin n), i.val ≤ t → d < i → ex₀.state.mat i d = 0)
    (hdiag₀ : ∀ (i : Fin n), i.val ≤ t → 0 < ex₀.state.mat i i)
    (hrowK_bl : ∀ c : Fin n,
      integerBitLength (ex₀.state.mat ⟨k, hk⟩ c) ≤ principalElimRowWidth t b₀)
    (hM_init : matrixBitLength ex₀.state.mat ≤ M)
    (ho_le_M : principalElimRowWidth t b₀ ≤ M)
    (W : ℕ) (hW_ge : M + (principalElimRowWidth t b₀ + 1) ≤ W)
    (htr₀ : ∀ tr ∈ ex₀.transitions,
      tr.scalar.OperandBound W ∧ matrixBitLength tr.src.mat ≤ W ∧ matrixBitLength tr.dst.mat ≤ W) :
    ∀ (i : ℕ) (hi : i ≤ k),
      let ex := principalReduceColExec k hk ex₀ i hi
      PrefixBlockInv (t + 1) A ex.state ∧
      (∀ (r d : Fin n), r.val ≤ t → d < r → ex.state.mat r d = 0) ∧
      (∀ (r : Fin n), r.val ≤ t → ex.state.mat r r = ex₀.state.mat r r) ∧
      (∀ (r d : Fin n), r.val ≤ t → d.val < k → r < d →
        ex.state.mat r d = ex₀.state.mat r d) ∧
      (∀ (r : Fin n), r.val < i → 0 ≤ ex.state.mat r ⟨k, hk⟩ ∧
        ex.state.mat r ⟨k, hk⟩ < ex.state.mat ⟨k, hk⟩ ⟨k, hk⟩) ∧
      (∀ (r c : Fin n), i ≤ r.val → ex.state.mat r c = ex₀.state.mat r c) ∧
      matrixBitLength ex.state.mat ≤ M + (principalElimRowWidth t b₀ + 1) ∧
      ex.transitions.length = ex₀.transitions.length + i ∧
      (∀ tr ∈ ex.transitions,
        tr.scalar.OperandBound W ∧ matrixBitLength tr.src.mat ≤ W ∧
          matrixBitLength tr.dst.mat ≤ W) := by
  intro i
  induction i with
  | zero =>
    intro hi
    dsimp only [principalReduceColExec]
    exact ⟨hblk₀, hlow₀, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
      fun _ hr ↦ by omega, fun _ _ _ ↦ rfl,
      le_trans hM_init (by omega), by omega, htr₀⟩
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    set prev := principalReduceColExec k hk ex₀ i (Nat.le_of_succ_le hi)
    set rowI : Fin n := ⟨i, by omega⟩
    set rowK : Fin n := ⟨k, hk⟩
    have hne : rowI ≠ rowK := by
      intro h; have := congrArg Fin.val h; simp [rowI, rowK] at this; omega
    set a := prev.state.mat rowI rowK
    set b := prev.state.mat rowK rowK
    set dm := signMagnitudeDivModRun a b
    have hdm := signMagnitudeDivModRun_val a b
    set sc : HnfScalarStep n := .reduceAbove rowI rowK hne a b dm rfl
    set tr := execHnfTransition prev.state sc
    have hnext_st : (prev.step sc).state = tr.dst := prev.step_state_eq_dst sc
    have htr_dst : tr.dst = applyStepPure prev.state sc.step := by simpa [tr] using tr.dst_eq_pure
    have htr_mat : ∀ r c : Fin n,
        tr.dst.mat r c =
          if r = rowI then prev.state.mat rowI c + (-dm.quot) * prev.state.mat rowK c
          else prev.state.mat r c := by
      intro r c
      rw [htr_dst, applyStepPure_mat, HnfScalarStep.step_reduceAbove]
      exact rowAddStep_mul_apply rowI rowK hne (-dm.quot) prev.state.mat r c
    have hrowI_prev : ∀ c : Fin n, prev.state.mat rowI c = ex₀.state.mat rowI c :=
      fun c ↦ hprev.2.2.2.2.2.1 rowI c (le_refl i)
    have hrowK_prev : ∀ c : Fin n, prev.state.mat rowK c = ex₀.state.mat rowK c :=
      fun c ↦ hprev.2.2.2.2.2.1 rowK c (by simp [rowK]; omega)
    have hb_pos : 0 < b := by
      change 0 < prev.state.mat rowK rowK
      rw [hrowK_prev rowK]
      exact hdiag₀ rowK hkt
    have ha_bl : integerBitLength a ≤ M := by
      change integerBitLength (prev.state.mat rowI rowK) ≤ M
      rw [hrowI_prev rowK]
      exact le_trans (integerBitLength_entry_le_matrixBitLength ex₀.state.mat rowI rowK) hM_init
    have hb_bl : integerBitLength b ≤ principalElimRowWidth t b₀ := by
      change integerBitLength (prev.state.mat rowK rowK) ≤ principalElimRowWidth t b₀
      rw [hrowK_prev rowK]
      exact hrowK_bl rowK
    have hq_bl : integerBitLength (-dm.quot) ≤ M := by
      rw [integerBitLength_neg, hdm.1]
      exact le_trans (Nat.size_le_size (natAbs_ediv_le a b)) ha_bl
    have hrowI_new_bl : ∀ c : Fin n,
        integerBitLength (tr.dst.mat rowI c) ≤ M + (principalElimRowWidth t b₀ + 1) := by
      intro c
      rw [htr_mat rowI c]; simp only [↓reduceIte]
      have hic : integerBitLength (prev.state.mat rowI c) ≤ M := by
        rw [hrowI_prev c]
        exact le_trans (integerBitLength_entry_le_matrixBitLength ex₀.state.mat rowI c) hM_init
      have hkc : integerBitLength (prev.state.mat rowK c) ≤ principalElimRowWidth t b₀ := by
        rw [hrowK_prev c]; exact hrowK_bl c
      have hprod := le_trans (integerBitLength_mul_le _ _) (Nat.add_le_add hq_bl hkc)
      have hadd := integerBitLength_add_le
        (prev.state.mat rowI c) ((-dm.quot) * prev.state.mat rowK c)
      have hmax : max (integerBitLength (prev.state.mat rowI c))
          (integerBitLength ((-dm.quot) * prev.state.mat rowK c)) ≤
          M + principalElimRowWidth t b₀ := by
        apply max_le <;> omega
      omega
    have hdst_bl : matrixBitLength tr.dst.mat ≤ M + (principalElimRowWidth t b₀ + 1) := by
      rw [matrixBitLength_le_iff]
      intro r c
      by_cases hrI : r = rowI
      · subst hrI; exact hrowI_new_bl c
      · rw [htr_mat r c]; simp only [hrI, ↓reduceIte]
        exact le_trans (integerBitLength_entry_le_matrixBitLength _ r c) hprev.2.2.2.2.2.2.1
    have hrowK_low : ∀ d : Fin n, d.val < k → prev.state.mat rowK d = 0 := fun d hd ↦
      hprev.2.1 rowK d hkt (by simpa [Fin.lt_def, rowK] using hd)
    have hrem : tr.dst.mat rowI rowK = a % b := by
      have hq : dm.quot = a / b := hdm.1
      rw [htr_mat rowI rowK]; simp only [↓reduceIte]
      change a + -dm.quot * b = a % b
      rw [hq]
      have hdiv := Int.emod_add_mul_ediv a b
      linarith
    dsimp only [principalReduceColExec]
    change PrefixBlockInv (t + 1) A (prev.step sc).state ∧ _
    rw [hnext_st]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdst_bl, ?_, ?_⟩
    · rw [htr_dst]
      exact prefixBlock_reduceAbove hprev.1 rowI rowK hne
        (by simp [rowI]; omega) (by simp [rowK]; omega) a b dm rfl
    · intro r d hr hdr
      rw [htr_mat r d]
      by_cases hrI : r = rowI
      · subst hrI; simp only [↓reduceIte]
        have hdk : d.val < k := by
          have : d.val < i := by simpa [Fin.lt_def, rowI] using hdr
          omega
        rw [hprev.2.1 rowI d hr hdr, hrowK_low d hdk]
        ring
      · simp only [hrI, ↓reduceIte]
        exact hprev.2.1 r d hr hdr
    · intro r hr
      rw [htr_mat r r]
      by_cases hrI : r = rowI
      · subst hrI; simp only [↓reduceIte]
        rw [hrowK_low rowI (by simp [rowI]; omega), mul_zero, add_zero]
        exact hprev.2.2.1 rowI hr
      · simp only [hrI, ↓reduceIte]
        exact hprev.2.2.1 r hr
    · intro r d hr hd hrd
      rw [htr_mat r d]
      by_cases hrI : r = rowI
      · subst hrI; simp only [↓reduceIte]
        rw [hrowK_low d hd, mul_zero, add_zero]
        exact hprev.2.2.2.1 rowI d hr hd hrd
      · simp only [hrI, ↓reduceIte]
        exact hprev.2.2.2.1 r d hr hd hrd
    · intro r hr
      have hkk : tr.dst.mat rowK rowK = b := by
        rw [htr_mat rowK rowK]; simp [Ne.symm hne, b]
      rw [hkk]
      by_cases hri : r.val < i
      · have hrI : r ≠ rowI := by intro h; subst h; simp [rowI] at hri
        rw [htr_mat r rowK]; simp only [hrI, ↓reduceIte]
        exact hprev.2.2.2.2.1 r hri
      · have hreq : r = rowI := by ext; change r.val = i; omega
        subst hreq
        rw [hrem]
        exact ⟨Int.emod_nonneg a (ne_of_gt hb_pos), Int.emod_lt_of_pos a hb_pos⟩
    · intro r c hr
      have hrI : r ≠ rowI := by intro h; subst h; simp [rowI] at hr
      rw [htr_mat r c]; simp only [hrI, ↓reduceIte]
      exact hprev.2.2.2.2.2.1 r c (by omega)
    · rw [HnfCoveredExec.step_transitions, List.length_append, List.length_singleton]
      have hlp : prev.transitions.length = ex₀.transitions.length + i :=
        hprev.2.2.2.2.2.2.2.1
      change prev.transitions.length + 1 = ex₀.transitions.length + (i + 1)
      omega
    · intro s hmem
      rw [HnfCoveredExec.step_transitions] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem_prev | rfl
      · exact hprev.2.2.2.2.2.2.2.2 s hmem_prev
      · simp only [execHnfTransition_src, execHnfTransition_scalar]
        exact ⟨HnfScalarStep.operandBound_reduceAbove _ _ _ _ _ _ _
            (le_trans ha_bl (by omega)) (le_trans hb_bl (by omega)),
          le_trans hprev.2.2.2.2.2.2.1 hW_ge,
          le_trans hdst_bl hW_ge⟩

/-- Stage `t`, Sub-phase 3 outer loop specification (`principalReduceAllExec`). -/
private theorem principalReduceAllExec_spec {n t b₀ : ℕ} (ht : t < n)
    {A : Matrix (Fin n) (Fin n) ℤ} {ex₀ : HnfCoveredExec A}
    (hblk₀ : PrefixBlockInv (t + 1) A ex₀.state)
    (hlow₀ : ∀ (i d : Fin n), i.val ≤ t → d < i → ex₀.state.mat i d = 0)
    (hdiag₀ : ∀ (i : Fin n), i.val ≤ t → 0 < ex₀.state.mat i i)
    (hbl₀ : matrixBitLength ex₀.state.mat ≤ principalElimRowWidth t b₀)
    (W : ℕ) (hW_ge : principalElimRowWidth t b₀ + t * (principalElimRowWidth t b₀ + 1) ≤ W)
    (htr₀ : ∀ tr ∈ ex₀.transitions,
      tr.scalar.OperandBound W ∧ matrixBitLength tr.src.mat ≤ W ∧ matrixBitLength tr.dst.mat ≤ W) :
    ∀ (m : ℕ) (hm : m ≤ t),
      let ex := principalReduceAllExec ex₀ m (by omega)
      PrefixBlockInv (t + 1) A ex.state ∧
      (∀ (r d : Fin n), r.val ≤ t → d < r → ex.state.mat r d = 0) ∧
      (∀ (r : Fin n), r.val ≤ t → ex.state.mat r r = ex₀.state.mat r r) ∧
      (∀ (r d : Fin n), r.val ≤ t → d.val ≤ m → r < d →
        0 ≤ ex.state.mat r d ∧ ex.state.mat r d < ex.state.mat d d) ∧
      (∀ (r c : Fin n), m < r.val → ex.state.mat r c = ex₀.state.mat r c) ∧
      matrixBitLength ex.state.mat ≤
        principalElimRowWidth t b₀ + m * (principalElimRowWidth t b₀ + 1) ∧
      2 * ex.transitions.length = 2 * ex₀.transitions.length + m * (m + 1) ∧
      (∀ tr ∈ ex.transitions,
        tr.scalar.OperandBound W ∧ matrixBitLength tr.src.mat ≤ W ∧
          matrixBitLength tr.dst.mat ≤ W) := by
  intro m
  induction m with
  | zero =>
    intro hm
    dsimp only [principalReduceAllExec]
    refine ⟨hblk₀, hlow₀, fun _ _ ↦ rfl, ?_, fun _ _ _ ↦ rfl, by simpa using hbl₀, by omega, htr₀⟩
    intro r d _ hd hrd
    have : r.val < d.val := Fin.lt_def.mp hrd
    omega
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    set prev := principalReduceAllExec ex₀ k (by omega)
    set M := principalElimRowWidth t b₀ + k * (principalElimRowWidth t b₀ + 1)
    have hrowK_bl : ∀ c : Fin n,
        integerBitLength (prev.state.mat ⟨k + 1, by omega⟩ c) ≤ principalElimRowWidth t b₀ := by
      intro c
      rw [hprev.2.2.2.2.1 ⟨k + 1, by omega⟩ c (by simp)]
      exact le_trans (integerBitLength_entry_le_matrixBitLength ex₀.state.mat _ c) hbl₀
    have hW_step : M + (principalElimRowWidth t b₀ + 1) ≤ W := by
      have h1 : M + (principalElimRowWidth t b₀ + 1) =
          principalElimRowWidth t b₀ + (k + 1) * (principalElimRowWidth t b₀ + 1) := by
        simp only [M]; ring
      have h2 := Nat.mul_le_mul_right (principalElimRowWidth t b₀ + 1) hk
      omega
    have hcol := principalReduceColExec_spec (k := k + 1) (t := t) (b₀ := b₀) (M := M)
      (by omega) hk ht hprev.1 hprev.2.1
      (fun i hi ↦ by rw [hprev.2.2.1 i hi]; exact hdiag₀ i hi)
      hrowK_bl hprev.2.2.2.2.2.1 (by simp only [M]; omega) W hW_step
      hprev.2.2.2.2.2.2.2 (k + 1) (le_refl (k + 1))
    dsimp only [principalReduceAllExec]
    refine ⟨hcol.1, hcol.2.1, ?_, ?_, ?_, ?_, ?_, hcol.2.2.2.2.2.2.2.2⟩
    · intro r hr
      rw [hcol.2.2.1 r hr, hprev.2.2.1 r hr]
    · intro r d hr hd hrd
      by_cases hdk : d.val ≤ k
      · rw [hcol.2.2.2.1 r d hr (by omega) hrd, hcol.2.2.1 d (by omega)]
        exact hprev.2.2.2.1 r d hr hdk hrd
      · have hdeq : d = ⟨k + 1, by omega⟩ := by ext; change d.val = k + 1; omega
        rw [hdeq]
        exact hcol.2.2.2.2.1 r (by have := Fin.lt_def.mp hrd; omega)
    · intro r c hr
      rw [hcol.2.2.2.2.2.1 r c (by omega), hprev.2.2.2.2.1 r c (by omega)]
    · have hbl_eq : M + (principalElimRowWidth t b₀ + 1) =
          principalElimRowWidth t b₀ + (k + 1) * (principalElimRowWidth t b₀ + 1) := by
        simp only [M]; ring
      rw [← hbl_eq]
      exact hcol.2.2.2.2.2.2.1
    · have hl1 :
          (principalReduceColExec (k + 1) (by omega) prev (k + 1) (le_refl _)).transitions.length =
          prev.transitions.length + (k + 1) := hcol.2.2.2.2.2.2.2.1
      have hl2 : 2 * prev.transitions.length = 2 * ex₀.transitions.length + k * (k + 1) :=
        hprev.2.2.2.2.2.2.1
      have hring : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
      change 2 * (principalReduceColExec (k + 1) (by omega) prev (k + 1)
          (le_refl _)).transitions.length = 2 * ex₀.transitions.length + (k + 1) * (k + 1 + 1)
      omega

/-- Inductive specification of `principalLoopExec A m hm` across stages `0, ..., m - 1`. -/
private theorem principalLoopExec_spec {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hlead : HasNonzeroLeadingMinors A) (hA : matrixBitLength A ≤ b) :
    ∀ (m : ℕ) (hm : m ≤ n),
      let ex := principalLoopExec A m hm
      PrefixBlockInv m A ex.state ∧
      IsPrefixRowHNF m ex.state.mat ∧
      6 * ex.transitions.length = m * (m + 1) * (m + 2) ∧
      (∀ tr ∈ ex.transitions,
        tr.scalar.OperandBound (principalMatrixWidth n b) ∧
        matrixBitLength tr.src.mat ≤ principalMatrixWidth n b ∧
        matrixBitLength tr.dst.mat ≤ principalMatrixWidth n b) := by
  intro m
  induction m with
  | zero =>
    intro hm
    dsimp only [principalLoopExec]
    refine ⟨?_, ⟨fun _ _ h ↦ by omega, fun _ h ↦ by omega,
      fun _ _ h ↦ by omega, fun _ _ h ↦ by omega⟩, by simp, fun _ h ↦ by simp at h⟩
    rw [HnfCoveredExec.init_state]
    exact PrefixBlockInv.init A
  | succ t ih =>
    intro ht
    have hprev := ih (Nat.le_of_succ_le ht)
    set ex₀ := principalLoopExec A t (Nat.le_of_succ_le ht)
    set b₀ := principalStageBoundary t b
    set W := principalMatrixWidth n b
    have hB₀ : matrixBitLength ex₀.state.mat ≤ b₀ :=
      stage_entry_matrixBitLength_le ht hlead hA ex₀.valid hprev.1 hprev.2.1
    have hW_stage : principalStageWidth t b₀ ≤ W :=
      principalStageWidth_le_principalMatrixWidth (Nat.le_of_lt ht)
    have hW_red : principalElimRowWidth t b₀ + t * (principalElimRowWidth t b₀ + 1) ≤ W :=
      le_trans (elim_plus_red_le_principalStageWidth t b₀) hW_stage
    have hW_o : principalElimRowWidth t b₀ ≤ W := le_trans (by omega) hW_red
    have helim := principalElimLoopExec_spec ht hB₀ hprev.1.mono hprev.2.1 W hW_o
      hprev.2.2.2 t (le_refl t)
    set ex1 := principalElimLoopExec t ht ex₀ t (le_refl t)
    set rowT : Fin n := ⟨t, ht⟩
    have hdiagT_ne : ex1.state.mat rowT rowT ≠ 0 := by
      obtain ⟨Wu, hWudet, hWueq⟩ := helim.2.1
      have hsub := prefixBlock_submatrix_mul ht ex₀.valid hprev.1.mono
      set U0 := ex₀.state.mul.submatrix (Fin.castLE ht) (Fin.castLE ht)
      set B0 := ex₀.state.mat.submatrix (Fin.castLE ht) (Fin.castLE ht)
      set B1 := ex1.state.mat.submatrix (Fin.castLE ht) (Fin.castLE ht)
      have hmap_eq : elimRowMap ht t (le_refl t) = Fin.castLE ht := by
        ext a
        by_cases ha : a.val < t
        · simp [elimRowMap, ha]
        · have : a.val = t := by omega
          simp [elimRowMap, this]
      have hB1_eq : B1 = Wu * B0 := by
        ext a d
        have := hWueq a (Fin.castLE ht d)
        simpa [B1, B0, hmap_eq, Matrix.submatrix_apply, Matrix.mul_apply] using this
      have hU0_det : U0.det.natAbs = 1 := by
        have h1 : U0.det * (ex₀.state.inv.submatrix (Fin.castLE ht) (Fin.castLE ht)).det = 1 := by
          rw [← Matrix.det_mul, hsub.2.1, Matrix.det_one]
        have h2 : U0.det.natAbs *
            (ex₀.state.inv.submatrix (Fin.castLE ht) (Fin.castLE ht)).det.natAbs = 1 := by
          rw [← Int.natAbs_mul, h1]; rfl
        exact Nat.eq_one_of_mul_eq_one_right h2
      have hB1_det_ne : B1.det ≠ 0 := by
        rw [hB1_eq, ← hsub.1, Matrix.det_mul, Matrix.det_mul]
        have h1 : Wu.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
        have h2 : U0.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
        exact mul_ne_zero h1 (mul_ne_zero h2 (hlead (t + 1) ht))
      have hB1_low : ∀ ⦃a d : Fin (t + 1)⦄, d < a → B1 a d = 0 := by
        intro a d hda
        simp only [B1, Matrix.submatrix_apply]
        by_cases hat : a.val < t
        · exact helim.2.2.1 (Fin.castLE ht a) (Fin.castLE ht d) hat
            (Fin.lt_def.mpr (Fin.lt_def.mp hda))
        · have haeq : Fin.castLE ht a = rowT := by ext; change a.val = t; omega
          rw [haeq]
          exact helim.2.2.2.2.1 (Fin.castLE ht d)
            (by change d.val < t; have := Fin.lt_def.mp hda; omega)
      have hB1_det : B1.det = ∏ a : Fin (t + 1), B1 a a := det_of_lower_zero hB1_low
      intro h0
      apply hB1_det_ne
      rw [hB1_det]
      have hlast : Fin.castLE ht (Fin.last t) = rowT := Fin.ext rfl
      exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last t))
        (by simp only [B1, Matrix.submatrix_apply, hlast]; exact h0)
    -- Sub-phase 2: normalize row `t`.
    set ex2 := ex1.step (.normalize rowT (ex1.state.mat rowT rowT))
    have hex2_eq : ex2.state = applyStepPure ex1.state
        (HnfScalarStep.normalize rowT (ex1.state.mat rowT rowT)).step :=
      ex1.step_state _
    have hex2_mat : ∀ a c : Fin n,
        ex2.state.mat a c =
          if a = rowT then normUnitVal (ex1.state.mat rowT rowT) * ex1.state.mat rowT c
          else ex1.state.mat a c := by
      intro a c
      rw [hex2_eq, applyStepPure_mat, HnfScalarStep.step_normalize]
      exact rowScaleStep_mul_apply rowT _ _ ex1.state.mat a c
    have hex2_blk : PrefixBlockInv (t + 1) A ex2.state := by
      rw [hex2_eq]
      exact prefixBlock_normalize helim.1 rowT (by simp [rowT]) _
    have hex2_low : ∀ (i d : Fin n), i.val ≤ t → d < i → ex2.state.mat i d = 0 := by
      intro i d hi hdi
      rw [hex2_mat i d]
      by_cases hiT : i = rowT
      · subst hiT; simp only [↓reduceIte]
        rw [helim.2.2.2.2.1 d (by simpa [Fin.lt_def, rowT] using hdi), mul_zero]
      · simp only [hiT, ↓reduceIte]
        exact helim.2.2.1 i d (by have : i.val ≠ t := fun h ↦ hiT (Fin.ext h); omega) hdi
    have hex2_diag : ∀ (i : Fin n), i.val ≤ t → 0 < ex2.state.mat i i := by
      intro i hi
      rw [hex2_mat i i]
      by_cases hiT : i = rowT
      · subst hiT; simp only [↓reduceIte, normUnitVal_mul]
        exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr hdiagT_ne)
      · simp only [hiT, ↓reduceIte]
        exact helim.2.2.2.1 i (by have : i.val ≠ t := fun h ↦ hiT (Fin.ext h); omega)
    have hex2_bl : matrixBitLength ex2.state.mat ≤ principalElimRowWidth t b₀ := by
      rw [matrixBitLength_le_iff]
      intro a c
      rw [hex2_mat a c]
      split_ifs
      · have hu_abs : (normUnitVal (ex1.state.mat rowT rowT)).natAbs = 1 := by
          have h1 : (normUnitVal (ex1.state.mat rowT rowT)).natAbs *
              (normUnitVal (ex1.state.mat rowT rowT)).natAbs = 1 := by
            rw [← Int.natAbs_mul, normUnitVal_mul_self]; rfl
          exact Nat.eq_one_of_mul_eq_one_right h1
        have h1 : (normUnitVal (ex1.state.mat rowT rowT) * ex1.state.mat rowT c).natAbs =
            (ex1.state.mat rowT c).natAbs := by
          rw [Int.natAbs_mul, hu_abs, one_mul]
        change (normUnitVal (ex1.state.mat rowT rowT) * ex1.state.mat rowT c).natAbs.size ≤ _
        rw [h1]
        exact le_trans (integerBitLength_entry_le_matrixBitLength _ rowT c) helim.2.2.2.2.2.2.1
      · exact le_trans (integerBitLength_entry_le_matrixBitLength _ a c) helim.2.2.2.2.2.2.1
    have hex2_tr : ∀ tr ∈ ex2.transitions,
        tr.scalar.OperandBound W ∧ matrixBitLength tr.src.mat ≤ W ∧
          matrixBitLength tr.dst.mat ≤ W := by
      intro tr hmem
      rw [HnfCoveredExec.step_transitions] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem1 | rfl
      · exact helim.2.2.2.2.2.2.2.2 tr hmem1
      · simp only [execHnfTransition_src, execHnfTransition_scalar]
        refine ⟨HnfScalarStep.operandBound_normalize _ _
            (le_trans (integerBitLength_entry_le_matrixBitLength _ rowT rowT)
              (le_trans helim.2.2.2.2.2.2.1 hW_o)),
          le_trans helim.2.2.2.2.2.2.1 hW_o,
          le_trans (by rwa [← ex1.step_state_eq_dst]) hW_o⟩
    have hred := principalReduceAllExec_spec ht hex2_blk hex2_low hex2_diag hex2_bl W hW_red
      hex2_tr t (le_refl t)
    dsimp only [principalLoopExec, principalStageExec]
    refine ⟨hred.1, ?_, ?_, hred.2.2.2.2.2.2.2⟩
    · refine ⟨fun i d hi hdi ↦ hred.2.1 i d (by omega) hdi,
        fun i hi ↦ by rw [hred.2.2.1 i (by omega)]; exact hex2_diag i (by omega),
        fun i d hi hd hid ↦ (hred.2.2.2.1 i d (by omega) (by omega) hid).1,
        fun i d hi hd hid ↦ (hred.2.2.2.1 i d (by omega) (by omega) hid).2⟩
    · have hl_red : 2 * (principalReduceAllExec ex2 t ht).transitions.length =
          2 * ex2.transitions.length + t * (t + 1) := hred.2.2.2.2.2.2.1
      have hl_ex2 : ex2.transitions.length = ex1.transitions.length + 1 := by simp [ex2]
      have hl_ex1 : ex1.transitions.length = ex₀.transitions.length + t := helim.2.2.2.2.2.2.2.1
      have hl_ex0 : 6 * ex₀.transitions.length = t * (t + 1) * (t + 2) := hprev.2.2.1
      have hring : t * (t + 1) * (t + 2) + 6 * (t + 1) + 3 * (t * (t + 1)) =
          (t + 1) * (t + 1 + 1) * (t + 1 + 2) := by ring
      change 6 * (principalReduceAllExec ex2 t ht).transitions.length =
        (t + 1) * (t + 1 + 1) * (t + 1 + 2)
      omega

/-- Full specification of `principalHnfExec` on any matrix `A` with nonzero leading principal
minors and `matrixBitLength A ≤ b`: `HnfStateValid A`, `IsRowHermiteNormalForm`, multiplier
width bounds `U_P(n, b)`, `I_P(n, b)`, and trace cost bound `PHNF(n, b)` (`eq:phnf`). -/
theorem principalHnfExec_spec {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hlead : HasNonzeroLeadingMinors A) (hb : matrixBitLength A ≤ b) :
    let ex := principalHnfExec A
    HnfStateValid A ex.state ∧
    IsRowHermiteNormalForm ex.state.mat ∧
    matrixBitLength ex.state.mul ≤ principalMulWidth n b ∧
    matrixBitLength ex.state.inv ≤ principalInvWidth n b ∧
    traceCost ex.trace ≤ phnfBound n b := by
  have hloop := principalLoopExec_spec hlead hb n (le_refl n)
  set ex := principalHnfExec A
  have hval : HnfStateValid A ex.state := ex.valid
  have hhnf : IsRowHermiteNormalForm ex.state.mat := isRowHermiteNormalForm_of_prefix hloop.2.1
  have hA_det : A.det ≠ 0 := by
    have hsub : A.submatrix (Fin.castLE (le_refl n)) (Fin.castLE (le_refl n)) = A := by
      ext i j; simp
    simpa [hsub] using hlead n (le_refl n)
  cases n with
  | zero =>
    refine ⟨hval, hhnf,
      matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i,
      matrixBitLength_le_iff.mpr fun i ↦ Fin.elim0 i, ?_⟩
    have hlen0 : ex.transitions.length = 0 := by
      have : 6 * ex.transitions.length = 0 := hloop.2.2.1
      omega
    have htr0 : ex.transitions = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [ex.htrace, htr0]
    simp
  | succ k =>
    have hmat_bl : matrixBitLength ex.state.mat ≤ principalMatrixWidth (k + 1) b := by
      have hdet_bl : integerBitLength ex.state.mat.det ≤ detWidthBound (k + 1) b := by
        have habs : ex.state.mat.det.natAbs = A.det.natAbs := hval.natAbs_det_eq
        change ex.state.mat.det.natAbs.size ≤ detWidthBound (k + 1) b
        rw [habs]
        exact integerBitLength_det_le_detWidthBound hb
      exact le_trans (le_trans (matrixBitLength_le_of_isRowHermiteNormalForm hhnf) hdet_bl)
        (detWidthBound_le_principalMatrixWidth k b)
    have hmul_bl : matrixBitLength ex.state.mul ≤ principalMulWidth (k + 1) b := by
      rw [principalMulWidth_succ]
      exact matrixBitLength_of_mul_eq_coarse hA_det hval.mul_eq hb hmat_bl
    have hinv_bl : matrixBitLength ex.state.inv ≤ principalInvWidth (k + 1) b := by
      rw [principalInvWidth_succ]
      exact matrixBitLength_of_mul_eq_coarse (hval.det_ne_zero hA_det) hval.inv_eq hmat_bl hb
    have hlen_le : ex.transitions.length ≤ (k + 1) ^ 3 := by
      have h6 : 6 * ex.transitions.length = (k + 1) * (k + 2) * (k + 3) := hloop.2.2.1
      have hmul : (k + 1) * (k + 2) * (k + 3) ≤ 6 * (k + 1) ^ 3 := by
        calc (k + 1) * (k + 2) * (k + 3)
            ≤ (k + 1) * (2 * (k + 1)) * (3 * (k + 1)) := by gcongr <;> omega
          _ = 6 * (k + 1) ^ 3 := by ring
      omega
    have hcost : traceCost ex.trace ≤ phnfBound (k + 1) b := by
      have hchain_val := (ex.chain.valid_of_mem (HnfStateValid.init A)).2
      refine ex.cost_le hlen_le ?_
      intro tr hmem
      have htr := hloop.2.2.2 tr hmem
      have hv_src := (hchain_val tr hmem).1
      have hv_dst := (hchain_val tr hmem).2
      refine ⟨htr.1, htr.2.1, ?_, ?_, ?_, ?_⟩
      · rw [principalMulWidth_succ]
        exact matrixBitLength_of_mul_eq_coarse hA_det hv_src.mul_eq hb htr.2.1
      · rw [principalInvWidth_succ]
        exact matrixBitLength_of_mul_eq_coarse (hv_src.det_ne_zero hA_det) hv_src.inv_eq htr.2.1 hb
      · rw [principalMulWidth_succ]
        exact matrixBitLength_of_mul_eq_coarse hA_det hv_dst.mul_eq hb htr.2.2
      · rw [principalInvWidth_succ]
        exact matrixBitLength_of_mul_eq_coarse (hv_dst.det_ne_zero hA_det) hv_dst.inv_eq htr.2.2 hb
    exact ⟨hval, hhnf, hmul_bl, hinv_bl, hcost⟩

/-! ### Prepared principal HNF (Sections 3.2, 7.2, Appendix A.3) -/

/-- Pure prepared principal HNF for any nonsingular `A`: permutes rows via `preparePure`,
computes `principalHnfPure`, and composes the left multiplier with the permutation. -/
def preparedPrincipalHnfPure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    HnfState n :=
  let σ := preparePure A hA
  let P := permRowStep σ
  let st := principalHnfPure (P.fwd * A)
  ⟨st.mat, st.mul * P.fwd, P.inv * st.inv⟩

/-- Instrumented prepared principal HNF returning `(state, trace)` (Sections 3.2, 7.2):
executes `prepareExec`, `principalHnfExec` on the row-permuted matrix, and two dense products
`U' = U * P_σ` and `U'⁻¹ = P_{σ⁻¹} * U⁻¹`. -/
def preparedPrincipalHnfExec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    HnfState n × List ArithCharge :=
  let prep := prepareExec A hA
  let P := permRowStep prep.1
  let phnf := principalHnfExec (P.fwd * A)
  let uProd := matMulExec phnf.state.mul P.fwd
  let iProd := matMulExec P.inv phnf.state.inv
  (⟨phnf.state.mat, uProd.1, iProd.1⟩, prep.2 ++ phnf.trace ++ uProd.2 ++ iProd.2)

/-- Alignment: `preparedPrincipalHnfExec` computes the exact same state as
`preparedPrincipalHnfPure`. -/
theorem preparedPrincipalHnfExec_val {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    (preparedPrincipalHnfExec A hA).1 = preparedPrincipalHnfPure A hA := by
  unfold preparedPrincipalHnfExec preparedPrincipalHnfPure
  dsimp only
  rw [prepareExec_val A hA, matMulExec_val, matMulExec_val, principalHnfExec_val]

/-- Full specification of `preparedPrincipalHnfExec` for any nonsingular matrix `A` with
`matrixBitLength A ≤ b` and `integerBitLength A.det ≤ δ`:
`HnfStateValid A`, `IsRowHermiteNormalForm`, output entry width `≤ δ`, pass multiplier bounds
`P_M` and `P_I` (Appendix A.3), and trace cost bound `Prepared(n, b)` (`eq:preparedprincipal`). -/
theorem preparedPrincipalHnfExec_spec {n b δ : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0) (hb : matrixBitLength A ≤ b) (hδ : integerBitLength A.det ≤ δ) :
    let res := preparedPrincipalHnfExec A hA
    HnfStateValid A res.1 ∧
    IsRowHermiteNormalForm res.1.mat ∧
    matrixBitLength res.1.mat ≤ δ ∧
    (∀ k, (hk : n = k + 1) →
      matrixBitLength res.1.mul ≤ passMulWidth k b δ ∧
      matrixBitLength res.1.inv ≤ passInvWidth k b δ) ∧
    traceCost res.2 ≤ preparedBound n b := by
  set prep := prepareExec A hA
  set σ := prep.1
  have hσ : σ = preparePure A hA := prepareExec_val A hA
  set P := permRowStep σ
  have hlead : HasNonzeroLeadingMinors (P.fwd * A) := by
    rw [show P = permRowStep (preparePure A hA) by rw [← hσ]]
    exact preparePure_spec A hA
  have hPA_bl : matrixBitLength (P.fwd * A) ≤ b := by
    rw [matrixBitLength_le_iff]
    intro i j
    rw [permRowStep_mul_apply]
    exact le_trans (integerBitLength_entry_le_matrixBitLength A (σ i) j) hb
  have hphnf := principalHnfExec_spec hlead hPA_bl
  set phnf := principalHnfExec (P.fwd * A)
  set uProd := matMulExec phnf.state.mul P.fwd
  set iProd := matMulExec P.inv phnf.state.inv
  have hval : HnfStateValid A ⟨phnf.state.mat, uProd.1, iProd.1⟩ := by
    have hu : uProd.1 = phnf.state.mul * P.fwd := matMulExec_val _ _
    have hi : iProd.1 = P.inv * phnf.state.inv := matMulExec_val _ _
    refine ⟨by dsimp only; rw [hu, Matrix.mul_assoc, hphnf.1.mul_eq],
      by dsimp only; rw [hi, Matrix.mul_assoc, hphnf.1.inv_eq, ← Matrix.mul_assoc, P.inv_mul,
          Matrix.one_mul],
      by dsimp only; rw [hi, hu, Matrix.mul_assoc, ← Matrix.mul_assoc phnf.state.inv,
          hphnf.1.inv_mul, Matrix.one_mul, P.inv_mul],
      by dsimp only; rw [hu, hi, Matrix.mul_assoc, ← Matrix.mul_assoc P.fwd, P.mul_inv,
          Matrix.one_mul, hphnf.1.mul_inv]⟩
  have hmat_bl : matrixBitLength phnf.state.mat ≤ δ := by
    have h1 := matrixBitLength_le_of_isRowHermiteNormalForm hphnf.2.1
    have h2 : integerBitLength phnf.state.mat.det = integerBitLength A.det := by
      change phnf.state.mat.det.natAbs.size = A.det.natAbs.size
      rw [hval.natAbs_det_eq]
    exact le_trans (h2 ▸ h1) hδ
  have hcost : traceCost (prep.2 ++ phnf.trace ++ uProd.2 ++ iProd.2) ≤ preparedBound n b := by
    have hp_cost : traceCost prep.2 ≤ prepBound n b := prepareExec_cost_le hA hb
    have hph_cost : traceCost phnf.trace ≤ phnfBound n b := hphnf.2.2.2.2
    have hP_bl := permRowStep_bitLength_le σ
    have hu_cost : traceCost uProd.2 ≤ matMulBound n (principalMulWidth n b) 1 :=
      matMulExec_cost_le hphnf.2.2.1 hP_bl.1
    have hi_cost : traceCost iProd.2 ≤ matMulBound n 1 (principalInvWidth n b) :=
      matMulExec_cost_le hP_bl.2 hphnf.2.2.2.1
    simp only [traceCost_append]
    exact sum_le_preparedBound hp_cost hph_cost hu_cost hi_cost
  refine ⟨hval, hphnf.2.1, hmat_bl, ?_, hcost⟩
  intro k hk
  subst hk
  exact ⟨matrixBitLength_of_mul_eq hA hval.mul_eq hb hmat_bl,
    matrixBitLength_of_mul_eq (hval.det_ne_zero hA) hval.inv_eq hmat_bl hb⟩

end Papers.arxiv_2607_22524
