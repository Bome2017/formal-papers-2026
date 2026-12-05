module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Lie and Jordan
   Isomorphisms of Algebras of Triangular Matrices over Associative Rings", arXiv:2607.06418,
   https://arxiv.org/abs/2607.06418v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06418.StandardMaps

import Mathlib.Tactic.NoncommRing

/-!
# Matrix Reduction Helpers for Triangular Lie and Jordan Isomorphisms
(`arXiv:2607.06418`, §§3–4)

Provides shared matrix entry calculations, upper-unitriangular row-clearing conjugations, and
orthogonal-idempotent gluing for $UT(n, S)$ and $\mathrm{Diag}(S^\times)$ used in the
proofs of Lemmas 1–6 and Theorems 1–2.

## Main declarations

- `Papers.arxiv_2607_06418.lie_strictUnit_entry`,
  `Papers.arxiv_2607_06418.antiComm_strictUnit_entry`,
  `Papers.arxiv_2607_06418.triple_strictUnit_entry`: superdiagonal entry formulas for adjoint,
  anticommutator, and Jordan triple actions on $e_{ij}(b)$.
- `Papers.arxiv_2607_06418.exists_ut_clear_row`: existence of $x \in UT(n, S)$ zeroing out
  strictly upper entries in row $k$ of a block matrix with diagonal $h \cdot e_{kk}$.
- `Papers.arxiv_2607_06418.glueUT`, `Papers.arxiv_2607_06418.glueDiagUnits`,
  `Papers.arxiv_2607_06418.conj_glue_orth`: orthogonal Peirce gluing of conjugations by
  $UT(n, S)$ and $\mathrm{Diag}(S^\times)$.

## Source correspondence

Corresponds to shared matrix reduction steps in
`Lie_and_Jordan_triang_matrices.tex` (`arXiv:2607.06418`),
Sections 3 and 4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

section MatrixReductions

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {S : Type*} [Ring S] [Algebra Φ S]

/-! ### Superdiagonal Entry Formulas -/

/-- Entry formula for `⁅M, strictUnit i j hij b⁆` at `(i, j)` and on lower-or-equal
superdiagonals. -/
theorem lie_strictUnit_entry (M : upperTriangularAlg Φ n S)
    (i j : Fin n) (hij : i < j) (b : S) :
    ((⁅M, strictUnit (Φ := Φ) i j hij b⁆ : upperTriangularAlg Φ n S) :
      Matrix (Fin n) (Fin n) S) i j = diagScalar M i • b - diagScalar M j • b ∧
    ∀ p q : Fin n, q.1 - p.1 ≤ j.1 - i.1 → (p, q) ≠ (i, j) →
      ((⁅M, strictUnit (Φ := Φ) i j hij b⁆ : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) p q = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, strictUnit_mul_apply,
      mul_strictUnit_apply, ↓reduceIte, ← algebraMap_diagScalar, Algebra.smul_def]
    rw [Algebra.commutes (diagScalar M j) b]
  · intro p q hdiff hne
    have hij' : i.1 < j.1 := hij
    simp only [Ring.lie_def, Subalgebra.coe_sub, Matrix.sub_apply, mul_strictUnit_apply,
      strictUnit_mul_apply]
    have h1 : (if q = j then (M : Matrix (Fin n) (Fin n) S) p i * b else 0) = 0 := by
      split_ifs with hqj
      · subst hqj
        by_cases hpi : i < p
        · rw [isUpperTriangular_of_mem M hpi, zero_mul]
        · have hpi' : p.1 ≤ i.1 := not_lt.mp hpi
          have hip : p = i := Fin.ext (by omega)
          subst hip
          exact absurd rfl hne
      · rfl
    have h2 : (if p = i then b * (M : Matrix (Fin n) (Fin n) S) j q else 0) = 0 := by
      split_ifs with hpi
      · subst hpi
        by_cases hjq : q < j
        · rw [isUpperTriangular_of_mem M hjq, mul_zero]
        · have hjq' : j.1 ≤ q.1 := not_lt.mp hjq
          have hqj : q = j := Fin.ext (by omega)
          subst hqj
          exact absurd rfl hne
      · rfl
    rw [h1, h2, sub_zero]

/-- Entry formula for `M * strictUnit i j hij b + strictUnit i j hij b * M`. -/
theorem antiComm_strictUnit_entry (M : upperTriangularAlg Φ n S)
    (i j : Fin n) (hij : i < j) (b : S) :
    ((M * strictUnit (Φ := Φ) i j hij b + strictUnit (Φ := Φ) i j hij b * M :
      upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j =
      diagScalar M i • b + diagScalar M j • b ∧
    ∀ p q : Fin n, q.1 - p.1 ≤ j.1 - i.1 → (p, q) ≠ (i, j) →
      ((M * strictUnit (Φ := Φ) i j hij b + strictUnit (Φ := Φ) i j hij b * M :
        upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) p q = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [Subalgebra.coe_add, Matrix.add_apply, strictUnit_mul_apply, mul_strictUnit_apply,
      ↓reduceIte, ← algebraMap_diagScalar, Algebra.smul_def]
    rw [Algebra.commutes (diagScalar M j) b]
  · intro p q hdiff hne
    have hij' : i.1 < j.1 := hij
    simp only [Subalgebra.coe_add, Matrix.add_apply, mul_strictUnit_apply, strictUnit_mul_apply]
    have h1 : (if q = j then (M : Matrix (Fin n) (Fin n) S) p i * b else 0) = 0 := by
      split_ifs with hqj
      · subst hqj
        by_cases hpi : i < p
        · rw [isUpperTriangular_of_mem M hpi, zero_mul]
        · have hpi' : p.1 ≤ i.1 := not_lt.mp hpi
          have hip : p = i := Fin.ext (by omega)
          subst hip
          exact absurd rfl hne
      · rfl
    have h2 : (if p = i then b * (M : Matrix (Fin n) (Fin n) S) j q else 0) = 0 := by
      split_ifs with hpi
      · subst hpi
        by_cases hjq : q < j
        · rw [isUpperTriangular_of_mem M hjq, mul_zero]
        · have hjq' : j.1 ≤ q.1 := not_lt.mp hjq
          have hqj : q = j := Fin.ext (by omega)
          subst hqj
          exact absurd rfl hne
      · rfl
    rw [h1, h2, add_zero]

/-- Entry formula for the Jordan triple product `M * strictUnit i j hij b * M`. -/
theorem triple_strictUnit_entry (M : upperTriangularAlg Φ n S)
    (i j : Fin n) (hij : i < j) (b : S) :
    ((M * strictUnit (Φ := Φ) i j hij b * M : upperTriangularAlg Φ n S) :
      Matrix (Fin n) (Fin n) S) i j =
      (diagScalar M i * diagScalar M j) • b ∧
    ∀ p q : Fin n, q.1 - p.1 ≤ j.1 - i.1 → (p, q) ≠ (i, j) →
      ((M * strictUnit (Φ := Φ) i j hij b * M : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) p q = 0 := by
  have hentry (p q : Fin n) :
      ((M * strictUnit (Φ := Φ) i j hij b * M : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) p q =
        (M : Matrix (Fin n) (Fin n) S) p i * b * (M : Matrix (Fin n) (Fin n) S) j q := by
    rw [Subalgebra.coe_mul, Matrix.mul_apply, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hlj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨?_, ?_⟩
  · rw [hentry, ← algebraMap_diagScalar M i, ← algebraMap_diagScalar M j,
      mul_assoc (algebraMap Φ S (diagScalar M i)), ← Algebra.commutes (diagScalar M j) b,
      ← mul_assoc, ← map_mul, Algebra.smul_def]
  · intro p q hdiff hne
    rw [hentry]
    by_cases hpi : i < p
    · rw [isUpperTriangular_of_mem M hpi, zero_mul, zero_mul]
    · by_cases hjq : q < j
      · rw [isUpperTriangular_of_mem M hjq, mul_zero]
      · have hpi' : p.1 ≤ i.1 := not_lt.mp hpi
        have hjq' : j.1 ≤ q.1 := not_lt.mp hjq
        have hij' : i.1 ≤ j.1 := le_of_lt hij
        have hip : p = i := Fin.ext (by omega)
        have hqj : q = j := Fin.ext (by omega)
        exact absurd (Prod.ext hip hqj) hne

/-! ### Upper-Unitriangular Row-Clearing Conjugation -/

private def rowClearVec (M : upperTriangularAlg Φ n S) (k : Fin n) : ℕ → S
  | 0 => 0
  | m + 1 =>
    if hm : m < n then
      if k.1 < m then
        (M : Matrix (Fin n) (Fin n) S) k ⟨m, hm⟩ +
          ∑ l ∈ (Finset.range m).attach,
            if k.1 < l.1 then
              rowClearVec M k (l.1 + 1) *
                (M : Matrix (Fin n) (Fin n) S) ⟨l.1, Nat.lt_trans (Finset.mem_range.mp l.2) hm⟩
                  ⟨m, hm⟩
            else 0
      else 0
    else 0
termination_by m => m
decreasing_by
  have := Finset.mem_range.mp l.2
  omega

private lemma rowClearVec_le (M : upperTriangularAlg Φ n S) (k : Fin n) (m : ℕ)
    (hm : m ≤ k.1) : rowClearVec M k (m + 1) = 0 := by
  rw [rowClearVec]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

private lemma rowClearVec_h_invar (h : Φ) (M : upperTriangularAlg Φ n S) (k : Fin n)
    (hrow : ∀ j : Fin n, k < j → algebraMap Φ S h * (M : Matrix (Fin n) (Fin n) S) k j =
      (M : Matrix (Fin n) (Fin n) S) k j) :
    ∀ m : ℕ, algebraMap Φ S h * rowClearVec M k m = rowClearVec M k m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp [rowClearVec]
    · rw [rowClearVec]
      split_ifs with hm hkm
      · rw [mul_add, hrow ⟨m, hm⟩ hkm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs with hkl
        · rw [← mul_assoc, ih (l.1 + 1) (by have := Finset.mem_range.mp l.2; omega)]
        · simp
      · simp
      · simp

private lemma rowClearVec_spec (M : upperTriangularAlg Φ n S) (k : Fin n)
    (hdiag0 : ∀ r : Fin n, r ≠ k → (M : Matrix (Fin n) (Fin n) S) r r = 0)
    (j : Fin n) (hkj : k < j) :
    rowClearVec M k (j.1 + 1) =
      (M : Matrix (Fin n) (Fin n) S) k j +
        ∑ l : Fin n, if k < l then
          rowClearVec M k (l.1 + 1) * (M : Matrix (Fin n) (Fin n) S) l j else 0 := by
  have h1 : rowClearVec M k (j.1 + 1) =
      (M : Matrix (Fin n) (Fin n) S) k j +
        ∑ l ∈ (Finset.range j.1).attach,
          if k.1 < l.1 then
            rowClearVec M k (l.1 + 1) *
              (M : Matrix (Fin n) (Fin n) S)
                ⟨l.1, Nat.lt_trans (Finset.mem_range.mp l.2) j.2⟩ j
          else 0 := by
    rw [rowClearVec]
    simp only [j.2, ↓reduceDIte, Fin.lt_def.mp hkj, ↓reduceIte, Fin.eta]
  rw [h1]
  congr 1
  have hattach :
      (∑ l ∈ (Finset.range j.1).attach,
        if k.1 < l.1 then
          rowClearVec M k (l.1 + 1) *
            (M : Matrix (Fin n) (Fin n) S)
              ⟨l.1, Nat.lt_trans (Finset.mem_range.mp l.2) j.2⟩ j
        else 0) =
      ∑ l ∈ Finset.range j.1,
        if hlj : l < j.1 then
          if k.1 < l then
            rowClearVec M k (l + 1) *
              (M : Matrix (Fin n) (Fin n) S) ⟨l, Nat.lt_trans hlj j.2⟩ j
          else 0
        else 0 := by
    rw [← Finset.sum_attach (Finset.range j.1)
      (fun l ↦
        if hlj : l < j.1 then
          if k.1 < l then
            rowClearVec M k (l + 1) *
              (M : Matrix (Fin n) (Fin n) S) ⟨l, Nat.lt_trans hlj j.2⟩ j
          else 0
        else 0)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Finset.mem_range.mp l.2, ↓reduceDIte]
  have hrange :
      (∑ l : Fin j.1,
        if hlj : l.1 < j.1 then
          if k.1 < l.1 then
            rowClearVec M k (l.1 + 1) *
              (M : Matrix (Fin n) (Fin n) S) ⟨l.1, Nat.lt_trans hlj j.2⟩ j
          else 0
        else 0) =
      ∑ l ∈ Finset.range j.1,
        if hlj : l < j.1 then
          if k.1 < l then
            rowClearVec M k (l + 1) *
              (M : Matrix (Fin n) (Fin n) S) ⟨l, Nat.lt_trans hlj j.2⟩ j
          else 0
        else 0 :=
    Fin.sum_univ_eq_sum_range
      (fun l ↦
        if hlj : l < j.1 then
          if k.1 < l then
            rowClearVec M k (l + 1) *
              (M : Matrix (Fin n) (Fin n) S) ⟨l, Nat.lt_trans hlj j.2⟩ j
          else 0
        else 0) j.1
  have huniv :
      (∑ l : Fin j.1,
        if hlj : l.1 < j.1 then
          if k.1 < l.1 then
            rowClearVec M k (l.1 + 1) *
              (M : Matrix (Fin n) (Fin n) S) ⟨l.1, Nat.lt_trans hlj j.2⟩ j
          else 0
        else 0) =
      ∑ l : Fin n,
        if k < l then
          rowClearVec M k (l.1 + 1) * (M : Matrix (Fin n) (Fin n) S) l j
        else 0 := by
    have hsub :
        (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < j),
          if k < l then
            rowClearVec M k (l.1 + 1) * (M : Matrix (Fin n) (Fin n) S) l j
          else 0) =
        ∑ l : Fin n,
          if k < l then
            rowClearVec M k (l.1 + 1) * (M : Matrix (Fin n) (Fin n) S) l j
          else 0 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot ↦ ?_
      have hnlj : ¬ l < j := by
        simpa [Finset.mem_filter] using hnot
      have hzero : (M : Matrix (Fin n) (Fin n) S) l j = 0 := by
        rcases eq_or_lt_of_le (not_lt.mp hnlj) with hlj_eq | hjl
        · rw [← hlj_eq]
          exact hdiag0 j hkj.ne'
        · exact isUpperTriangular_of_mem M hjl
      simp [hzero]
    rw [← hsub]
    refine Finset.sum_bij (fun l _ ↦ (⟨l.1, Nat.lt_trans l.2 j.2⟩ : Fin n))
      (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
      (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
      (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun l _ ↦ ?_)
    simp only [l.2, ↓reduceDIte]
    by_cases hkl : k.1 < l.1
    · have hkl' : k < ⟨l.1, Nat.lt_trans l.2 j.2⟩ := hkl
      simp only [hkl, hkl', ↓reduceIte]
    · have hkl' : ¬ k < ⟨l.1, Nat.lt_trans l.2 j.2⟩ := hkl
      simp only [hkl, hkl', ↓reduceIte]
  rw [hattach, ← hrange, huniv]

/-- Given `M : upperTriangularAlg Φ n S` whose `(k, k)` entry is `algebraMap Φ S h`, whose other
diagonal entries vanish, whose entries `(r, s)` with `r ≠ k` and `s ≤ k` vanish, and whose
row-`k` strictly upper entries lie in `hS`, there exists `x ∈ UT(n, S)` such that:
1. `conjUnitriangular x M` has `(k, k)` entry `algebraMap Φ S h`, vanishes elsewhere in row `k`,
   and agrees with `M` in every row `r ≠ k`;
2. For any `N : upperTriangularAlg Φ n S` whose column `k` vanishes (`∀ r, N r k = 0`),
   `conjUnitriangular x N` agrees with `N` in every row `r ≠ k` and still has vanishing
   column `k`. -/
theorem exists_ut_clear_row {h : Φ} (M : upperTriangularAlg Φ n S) (k : Fin n)
    (hkk : (M : Matrix (Fin n) (Fin n) S) k k = algebraMap Φ S h)
    (hdiag0 : ∀ r : Fin n, r ≠ k → (M : Matrix (Fin n) (Fin n) S) r r = 0)
    (hcol : ∀ r s : Fin n, r ≠ k → s ≤ k → (M : Matrix (Fin n) (Fin n) S) r s = 0)
    (hrow : ∀ j : Fin n, k < j → algebraMap Φ S h * (M : Matrix (Fin n) (Fin n) S) k j =
      (M : Matrix (Fin n) (Fin n) S) k j) :
    ∃ x : TauCeti.upperUnitriangularGroup (Fin n) S,
      (∀ s : Fin n, ((conjUnitriangular (Φ := Φ) x M : upperTriangularAlg Φ n S) :
          Matrix (Fin n) (Fin n) S) k s = if s = k then algebraMap Φ S h else 0) ∧
      (∀ r s : Fin n, r ≠ k → ((conjUnitriangular (Φ := Φ) x M : upperTriangularAlg Φ n S) :
          Matrix (Fin n) (Fin n) S) r s = (M : Matrix (Fin n) (Fin n) S) r s) ∧
      (∀ N : upperTriangularAlg Φ n S, (∀ r : Fin n, (N : Matrix (Fin n) (Fin n) S) r k = 0) →
        (∀ r s : Fin n, r ≠ k → ((conjUnitriangular (Φ := Φ) x N : upperTriangularAlg Φ n S) :
            Matrix (Fin n) (Fin n) S) r s = (N : Matrix (Fin n) (Fin n) S) r s) ∧
        (∀ r : Fin n, ((conjUnitriangular (Φ := Φ) x N : upperTriangularAlg Φ n S) :
            Matrix (Fin n) (Fin n) S) r k = 0)) := by
  let b : Fin n → S := fun j ↦ rowClearVec M k (j.1 + 1)
  have hb_h : ∀ j : Fin n, algebraMap Φ S h * b j = b j :=
    fun j ↦ rowClearVec_h_invar h M k hrow (j.1 + 1)
  let E : Matrix (Fin n) (Fin n) S :=
    Matrix.of fun r' s' ↦ if r' = k ∧ k < s' then b s' else 0
  let X : Matrix (Fin n) (Fin n) S := 1 + E
  let Y : Matrix (Fin n) (Fin n) S := 1 - E
  have hE_sq : E * E = 0 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro m _
    simp only [E, Matrix.of_apply]
    split_ifs with h1 h2
    · exact absurd h2.1 h1.2.ne'
    · simp
    · simp
    · simp
  have hX_tri : X.IsUpperTriangular := by
    refine Matrix.blockTriangular_one.add fun r s hrs ↦ ?_
    simp only [E, Matrix.of_apply, ite_eq_right_iff, and_imp]
    rintro rfl hks
    exact absurd (hks.trans hrs) (lt_irrefl _)
  have hX_unit : Matrix.IsUpperUnitriangular X :=
    (Matrix.isUpperUnitriangular_def _).mpr
      ⟨hX_tri, fun r ↦ by
        simp only [X, E, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
        split_ifs with h1
        · rcases h1 with ⟨hrk_eq, hkr⟩
          subst hrk_eq
          exact absurd hkr (lt_irrefl _)
        · exact add_zero 1⟩
  have hXY : X * Y = 1 := by
    calc
      (1 + E) * (1 - E) = 1 - E * E := by noncomm_ring
      _ = 1 := by rw [hE_sq, sub_zero]
  have hYX : Y * X = 1 := by
    calc
      (1 - E) * (1 + E) = 1 - E * E := by noncomm_ring
      _ = 1 := by rw [hE_sq, sub_zero]
  let x : TauCeti.upperUnitriangularGroup (Fin n) S :=
    ⟨hX_unit.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hX_unit⟩
  have hx_val : ((x : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = X :=
    Matrix.IsUpperUnitriangular.coe_toGL hX_unit
  have hx_inv_val :
      (((x⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) S) : GL (Fin n) S) :
        Matrix (Fin n) (Fin n) S) = Y := by
    have hinv_eq : (x : GL (Fin n) S)⁻¹ = ⟨X, Y, hXY, hYX⟩⁻¹ := by
      congr 1
      apply Units.ext
      exact hx_val
    rw [Subgroup.coe_inv, hinv_eq]
    rfl
  let Mtilde : Matrix (Fin n) (Fin n) S :=
    Matrix.of fun r' s' ↦
      if r' = k then (if s' = k then algebraMap Φ S h else 0)
      else (M : Matrix (Fin n) (Fin n) S) r' s'
  have hXM : X * (M : Matrix (Fin n) (Fin n) S) = Mtilde * X := by
    ext r s
    simp only [X, Mtilde, add_mul, mul_add, one_mul, mul_one, Matrix.add_apply]
    by_cases hrk : r = k
    · rw [hrk]
      have hlhs_off :
          (E * (M : Matrix (Fin n) (Fin n) S)) k s =
            ∑ l : Fin n, if k < l then b l * (M : Matrix (Fin n) (Fin n) S) l s else 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [E, Matrix.of_apply, true_and]
        split_ifs <;> simp
      have hrhs_off :
          ((Matrix.of fun r' s' ↦ if r' = k then if s' = k then algebraMap Φ S h else 0
              else (M : Matrix (Fin n) (Fin n) S) r' s') * E) k s =
            if k < s then b s else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · simp only [E, Matrix.of_apply, ↓reduceIte, true_and]
          split_ifs with hks
          · exact hb_h s
          · simp
        · intro l _ hlk
          simp [Matrix.of_apply, hlk]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hlhs_off, hrhs_off]
      simp only [Matrix.of_apply, ↓reduceIte]
      rcases lt_trichotomy s k with hsk | rfl | hks
      · have hMks : (M : Matrix (Fin n) (Fin n) S) k s = 0 := isUpperTriangular_of_mem M hsk
        have hsum0 :
            (∑ l : Fin n, if k < l then b l * (M : Matrix (Fin n) (Fin n) S) l s else 0) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by
            split_ifs with hkl
            · rw [isUpperTriangular_of_mem M (hsk.trans hkl), mul_zero]
            · rfl
        simp [hMks, hsum0, hsk.ne, not_lt.mpr (le_of_lt hsk)]
      · have hsum0 :
            (∑ l : Fin n, if s < l then b l * (M : Matrix (Fin n) (Fin n) S) l s else 0) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by
            split_ifs with hkl
            · rw [isUpperTriangular_of_mem M hkl, mul_zero]
            · rfl
        simp [hkk, hsum0]
      · simp only [hks.ne', ↓reduceIte, hks, zero_add]
        exact (rowClearVec_spec M k hdiag0 s hks).symm
    · have hlhs0 : (E * (M : Matrix (Fin n) (Fin n) S)) r s = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [E, Matrix.of_apply, hrk]
      have hrhs0 :
          ((Matrix.of fun r' s' ↦ if r' = k then if s' = k then algebraMap Φ S h else 0
              else (M : Matrix (Fin n) (Fin n) S) r' s') * E) r s = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp only [E, Matrix.of_apply, hrk, ↓reduceIte]
        split_ifs with h1
        · rcases h1 with ⟨hlk_eq, _⟩
          rw [hlk_eq, hcol r k hrk le_rfl, zero_mul]
        · rw [mul_zero]
      simp [Matrix.of_apply, hrk, hlhs0, hrhs0]
  have hconjM :
      ((conjUnitriangular (Φ := Φ) x M : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) = Mtilde := by
    rw [conjUnitriangular_apply, hx_val, hx_inv_val, hXM, mul_assoc, hXY, mul_one]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro s
    rw [hconjM]
    simp [Mtilde]
  · intro r s hrk
    rw [hconjM]
    simp [Mtilde, hrk]
  · intro N hNcol
    have hmul_row (r s : Fin n) (hrk : r ≠ k) :
        (X * (N : Matrix (Fin n) (Fin n) S) * Y) r s = (N : Matrix (Fin n) (Fin n) S) r s := by
      have hXN : (X * (N : Matrix (Fin n) (Fin n) S)) r = (N : Matrix (Fin n) (Fin n) S) r := by
        ext m
        simp only [X, add_mul, one_mul, Matrix.add_apply]
        have h0 : (E * (N : Matrix (Fin n) (Fin n) S)) r m = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun l _ ↦ by simp [E, Matrix.of_apply, hrk]
        rw [h0, add_zero]
      have hrow_eq (l : Fin n) :
          (X * (N : Matrix (Fin n) (Fin n) S)) r l = (N : Matrix (Fin n) (Fin n) S) r l :=
        congrFun hXN l
      have hXY_eq : X * (N : Matrix (Fin n) (Fin n) S) * Y =
          X * (N : Matrix (Fin n) (Fin n) S) - X * (N : Matrix (Fin n) (Fin n) S) * E := by
        simp only [Y, mul_sub, mul_one]
      rw [hXY_eq, Matrix.sub_apply, hrow_eq s]
      have h0 : (X * (N : Matrix (Fin n) (Fin n) S) * E) r s = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [hrow_eq l]
        simp only [E, Matrix.of_apply]
        split_ifs with h1
        · rcases h1 with ⟨rfl, _⟩
          rw [hNcol r, zero_mul]
        · rw [mul_zero]
      rw [h0, sub_zero]
    refine ⟨?_, ?_⟩
    · intro r s hrk
      rw [conjUnitriangular_apply, hx_val, hx_inv_val]
      exact hmul_row r s hrk
    · intro r
      rw [conjUnitriangular_apply, hx_val, hx_inv_val, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hY : Y l k = if l = k then 1 else 0 := by
        simp [Y, E, Matrix.of_apply, Matrix.one_apply]
      rw [hY]
      split_ifs with hlk
      · subst hlk
        rw [mul_one, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [hNcol m, mul_zero]
      · rw [mul_zero]

/-! ### Orthogonal-Idempotent Gluing in $UT(n, S)$ and $\mathrm{Diag}(S^\times)$ -/

/-- Glue two upper-unitriangular matrices along complementary orthogonal central idempotents
`h` and `1 - h`. -/
noncomputable def glueUT {h : Φ} (_hh : IsIdempotentElem h)
    (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin n) S) :
    TauCeti.upperUnitriangularGroup (Fin n) S :=
  let M : Matrix (Fin n) (Fin n) S :=
    algebraMap Φ S h • (g₁.1 : Matrix (Fin n) (Fin n) S) +
      algebraMap Φ S (1 - h) • (g₂.1 : Matrix (Fin n) (Fin n) S)
  have hM_unit : Matrix.IsUpperUnitriangular M :=
    (Matrix.isUpperUnitriangular_def _).mpr
      ⟨fun i j hij ↦ by
        simp [M, (UpperUnitriangularGroup.isUpperTriangular g₁) hij,
          (UpperUnitriangularGroup.isUpperTriangular g₂) hij],
       fun i ↦ by
        simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          (UpperUnitriangularGroup.isUpperUnitriangular g₁).apply_diag i,
          (UpperUnitriangularGroup.isUpperUnitriangular g₂).apply_diag i,
          mul_one, ← map_add, add_sub_cancel, map_one]⟩
  ⟨hM_unit.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM_unit⟩

@[simp]
theorem coe_glueUT {h : Φ} (hh : IsIdempotentElem h)
    (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin n) S) :
    ((glueUT hh g₁ g₂).1 : Matrix (Fin n) (Fin n) S) =
      algebraMap Φ S h • (g₁.1 : Matrix (Fin n) (Fin n) S) +
        algebraMap Φ S (1 - h) • (g₂.1 : Matrix (Fin n) (Fin n) S) :=
  Matrix.IsUpperUnitriangular.coe_toGL _

private lemma idem_orth_left {h : Φ} (hh : IsIdempotentElem h) :
    algebraMap Φ S h * algebraMap Φ S (1 - h) = 0 := by
  rw [← map_mul, mul_sub, mul_one, hh.eq, sub_self, map_zero]

private lemma idem_orth_right {h : Φ} (hh : IsIdempotentElem h) :
    algebraMap Φ S (1 - h) * algebraMap Φ S h = 0 := by
  rw [← map_mul, sub_mul, one_mul, hh.eq, sub_self, map_zero]

private lemma idem_sq {h : Φ} (hh : IsIdempotentElem h) :
    algebraMap Φ S h * algebraMap Φ S h = algebraMap Φ S h := by
  rw [← map_mul, hh.eq]

private lemma idem_one_sub_sq {h : Φ} (hh : IsIdempotentElem h) :
    algebraMap Φ S (1 - h) * algebraMap Φ S (1 - h) = algebraMap Φ S (1 - h) := by
  rw [← map_mul, hh.one_sub.eq]

private lemma idem_comb_mul {h : Φ} (hh : IsIdempotentElem h) (a₁ a₂ b₁ b₂ : S) :
    (algebraMap Φ S h * a₁ + algebraMap Φ S (1 - h) * a₂) *
      (algebraMap Φ S h * b₁ + algebraMap Φ S (1 - h) * b₂) =
      algebraMap Φ S h * (a₁ * b₁) + algebraMap Φ S (1 - h) * (a₂ * b₂) := by
  have hc1 : a₁ * algebraMap Φ S h = algebraMap Φ S h * a₁ := (Algebra.commutes h a₁).symm
  have hc2 : a₁ * algebraMap Φ S (1 - h) = algebraMap Φ S (1 - h) * a₁ :=
    (Algebra.commutes (1 - h) a₁).symm
  have hc3 : a₂ * algebraMap Φ S h = algebraMap Φ S h * a₂ := (Algebra.commutes h a₂).symm
  have hc4 : a₂ * algebraMap Φ S (1 - h) = algebraMap Φ S (1 - h) * a₂ :=
    (Algebra.commutes (1 - h) a₂).symm
  calc
    (algebraMap Φ S h * a₁ + algebraMap Φ S (1 - h) * a₂) *
        (algebraMap Φ S h * b₁ + algebraMap Φ S (1 - h) * b₂)
        = algebraMap Φ S h * (a₁ * algebraMap Φ S h) * b₁ +
          algebraMap Φ S h * (a₁ * algebraMap Φ S (1 - h)) * b₂ +
          algebraMap Φ S (1 - h) * (a₂ * algebraMap Φ S h) * b₁ +
          algebraMap Φ S (1 - h) * (a₂ * algebraMap Φ S (1 - h)) * b₂ := by noncomm_ring
    _ = (algebraMap Φ S h * algebraMap Φ S h) * (a₁ * b₁) +
          (algebraMap Φ S h * algebraMap Φ S (1 - h)) * (a₁ * b₂) +
          (algebraMap Φ S (1 - h) * algebraMap Φ S h) * (a₂ * b₁) +
          (algebraMap Φ S (1 - h) * algebraMap Φ S (1 - h)) * (a₂ * b₂) := by
          rw [hc1, hc2, hc3, hc4]; noncomm_ring
    _ = algebraMap Φ S h * (a₁ * b₁) + algebraMap Φ S (1 - h) * (a₂ * b₂) := by
          rw [idem_sq hh, idem_one_sub_sq hh, idem_orth_left hh, idem_orth_right hh]
          simp

/-- Glue two diagonal unit tuples along complementary orthogonal central idempotents
`h` and `1 - h`. -/
def glueDiagUnits {h : Φ} (hh : IsIdempotentElem h)
    (u₁ u₂ : Fin n → Sˣ) : Fin n → Sˣ := fun i ↦
  { val := algebraMap Φ S h * (u₁ i : S) + algebraMap Φ S (1 - h) * (u₂ i : S)
    inv :=
      algebraMap Φ S h * (((u₁ i)⁻¹ : Sˣ) : S) + algebraMap Φ S (1 - h) * (((u₂ i)⁻¹ : Sˣ) : S)
    val_inv := by
      have hv1 : (u₁ i : S) * (((u₁ i)⁻¹ : Sˣ) : S) = 1 :=
        congrArg Units.val (mul_inv_cancel (u₁ i))
      have hv2 : (u₂ i : S) * (((u₂ i)⁻¹ : Sˣ) : S) = 1 :=
        congrArg Units.val (mul_inv_cancel (u₂ i))
      rw [idem_comb_mul hh, hv1, hv2, mul_one, mul_one, ← map_add, add_sub_cancel, map_one]
    inv_val := by
      have hv1 : (((u₁ i)⁻¹ : Sˣ) : S) * (u₁ i : S) = 1 :=
        congrArg Units.val (inv_mul_cancel (u₁ i))
      have hv2 : (((u₂ i)⁻¹ : Sˣ) : S) * (u₂ i : S) = 1 :=
        congrArg Units.val (inv_mul_cancel (u₂ i))
      rw [idem_comb_mul hh, hv1, hv2, mul_one, mul_one, ← map_add, add_sub_cancel, map_one] }

private theorem smul_idempotent_matrix_mul {h : Φ} (hh : IsIdempotentElem h)
    (A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) S) :
    (algebraMap Φ S h • A₁ + algebraMap Φ S (1 - h) • A₂) *
      (algebraMap Φ S h • B₁ + algebraMap Φ S (1 - h) • B₂) =
      algebraMap Φ S h • (A₁ * B₁) + algebraMap Φ S (1 - h) • (A₂ * B₂) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact idem_comb_mul hh (A₁ i k) (A₂ i k) (B₁ k j) (B₂ k j)

/-- Inverse of `glueUT hh g₁ g₂` is `glueUT hh g₁⁻¹ g₂⁻¹`. -/
theorem glueUT_inv {h : Φ} (hh : IsIdempotentElem h)
    (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin n) S) :
    (glueUT hh g₁ g₂)⁻¹ = glueUT hh g₁⁻¹ g₂⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_inv]
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul, Units.val_one]
  change ((glueUT hh g₁ g₂).1 : Matrix (Fin n) (Fin n) S) *
    ((glueUT hh g₁⁻¹ g₂⁻¹).1 : Matrix (Fin n) (Fin n) S) = 1
  rw [coe_glueUT, coe_glueUT, smul_idempotent_matrix_mul hh]
  have h1 : (g₁.1 : Matrix (Fin n) (Fin n) S) * ((g₁⁻¹).1 : Matrix (Fin n) (Fin n) S) = 1 := by
    rw [Subgroup.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (g₂.1 : Matrix (Fin n) (Fin n) S) * ((g₂⁻¹).1 : Matrix (Fin n) (Fin n) S) = 1 := by
    rw [Subgroup.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [h1, h2]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, ← map_add, add_sub_cancel, map_one]
  · simp [hij]

/-- Orthogonal Peirce decomposition for `conjUnitriangular (glueUT hh g₁ g₂)`. -/
theorem conjUnitriangular_glueUT {h : Φ} (hh : IsIdempotentElem h)
    (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin n) S)
    (A B : upperTriangularAlg Φ n S)
    (hA : ∀ i j : Fin n, algebraMap Φ S h * (A : Matrix (Fin n) (Fin n) S) i j =
      (A : Matrix (Fin n) (Fin n) S) i j)
    (hB : ∀ i j : Fin n, algebraMap Φ S (1 - h) * (B : Matrix (Fin n) (Fin n) S) i j =
      (B : Matrix (Fin n) (Fin n) S) i j) :
    conjUnitriangular (Φ := Φ) (glueUT hh g₁ g₂) (A + B) =
      conjUnitriangular g₁ A + conjUnitriangular g₂ B := by
  ext i j
  have hAB : (A : Matrix (Fin n) (Fin n) S) + (B : Matrix (Fin n) (Fin n) S) =
      algebraMap Φ S h • (A : Matrix (Fin n) (Fin n) S) +
        algebraMap Φ S (1 - h) • (B : Matrix (Fin n) (Fin n) S) := by
    ext r s
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA r s, hB r s]
  have hconj :
      ((conjUnitriangular (Φ := Φ) (glueUT hh g₁ g₂) (A + B) : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) =
        algebraMap Φ S h • ((conjUnitriangular (Φ := Φ) g₁ A : upperTriangularAlg Φ n S) :
          Matrix (Fin n) (Fin n) S) +
        algebraMap Φ S (1 - h) • ((conjUnitriangular (Φ := Φ) g₂ B : upperTriangularAlg Φ n S) :
          Matrix (Fin n) (Fin n) S) := by
    rw [conjUnitriangular_apply, glueUT_inv, coe_glueUT, coe_glueUT, Subalgebra.coe_add, hAB,
      smul_idempotent_matrix_mul hh, smul_idempotent_matrix_mul hh]
    rfl
  rw [congrFun (congrFun hconj i) j]
  have hA' : algebraMap Φ S h *
      ((conjUnitriangular (Φ := Φ) g₁ A : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) i j =
      ((conjUnitriangular (Φ := Φ) g₁ A : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) i j := by
    simp only [conjUnitriangular_apply, Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : algebraMap Φ S h * ((g₁ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i k =
        ((g₁ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i k * algebraMap Φ S h :=
      Algebra.commutes h _
    rw [← mul_assoc, ← mul_assoc, hc,
      mul_assoc (((g₁ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i k), hA k l, mul_assoc]
  have hB' : algebraMap Φ S (1 - h) *
      ((conjUnitriangular (Φ := Φ) g₂ B : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) i j =
      ((conjUnitriangular (Φ := Φ) g₂ B : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) i j := by
    simp only [conjUnitriangular_apply, Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : algebraMap Φ S (1 - h) * ((g₂ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i k =
        ((g₂ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i k * algebraMap Φ S (1 - h) :=
      Algebra.commutes (1 - h) _
    rw [← mul_assoc, ← mul_assoc, hc,
      mul_assoc (((g₂ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i k), hB k l, mul_assoc]
  simp only [Subalgebra.coe_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA', hB']

/-- Orthogonal Peirce decomposition for `conjDiagUnits (glueDiagUnits hh u₁ u₂)`. -/
theorem conjDiagUnits_glueDiagUnits {h : Φ} (hh : IsIdempotentElem h)
    (u₁ u₂ : Fin n → Sˣ)
    (A B : upperTriangularAlg Φ n S)
    (hA : ∀ i j : Fin n, algebraMap Φ S h * (A : Matrix (Fin n) (Fin n) S) i j =
      (A : Matrix (Fin n) (Fin n) S) i j)
    (hB : ∀ i j : Fin n, algebraMap Φ S (1 - h) * (B : Matrix (Fin n) (Fin n) S) i j =
      (B : Matrix (Fin n) (Fin n) S) i j) :
    conjDiagUnits (Φ := Φ) (glueDiagUnits hh u₁ u₂) (A + B) =
      conjDiagUnits u₁ A + conjDiagUnits u₂ B := by
  ext i j
  simp only [conjDiagUnits_apply, Subalgebra.coe_add, Matrix.add_apply]
  have hAB : (A : Matrix (Fin n) (Fin n) S) i j + (B : Matrix (Fin n) (Fin n) S) i j =
      algebraMap Φ S h * (A : Matrix (Fin n) (Fin n) S) i j +
        algebraMap Φ S (1 - h) * (B : Matrix (Fin n) (Fin n) S) i j := by
    rw [hA i j, hB i j]
  have hval : ((glueDiagUnits hh u₁ u₂ i : Sˣ) : S) =
      algebraMap Φ S h * (u₁ i : S) + algebraMap Φ S (1 - h) * (u₂ i : S) := rfl
  have hinv : (((glueDiagUnits hh u₁ u₂ j)⁻¹ : Sˣ) : S) =
      algebraMap Φ S h * (((u₁ j)⁻¹ : Sˣ) : S) +
        algebraMap Φ S (1 - h) * (((u₂ j)⁻¹ : Sˣ) : S) :=
    rfl
  rw [hAB, hval, hinv, idem_comb_mul hh, idem_comb_mul hh]
  have hc1 :
      algebraMap Φ S h *
          ((u₁ i : S) * (A : Matrix (Fin n) (Fin n) S) i j * (((u₁ j)⁻¹ : Sˣ) : S)) =
        (u₁ i : S) * (A : Matrix (Fin n) (Fin n) S) i j * (((u₁ j)⁻¹ : Sˣ) : S) := by
    rw [← mul_assoc, ← mul_assoc, Algebra.commutes h (u₁ i : S), mul_assoc (u₁ i : S), hA i j]
  have hc2 :
      algebraMap Φ S (1 - h) *
          ((u₂ i : S) * (B : Matrix (Fin n) (Fin n) S) i j * (((u₂ j)⁻¹ : Sˣ) : S)) =
        (u₂ i : S) * (B : Matrix (Fin n) (Fin n) S) i j * (((u₂ j)⁻¹ : Sˣ) : S) := by
    rw [← mul_assoc, ← mul_assoc, Algebra.commutes (1 - h) (u₂ i : S), mul_assoc (u₂ i : S),
      hB i j]
  rw [hc1, hc2]

/-- Combined orthogonal-idempotent gluing for `conjUnitriangular` composed with
`conjDiagUnits`. -/
theorem conj_glue_orth {h : Φ} (hh : IsIdempotentElem h)
    (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin n) S)
    (u₁ u₂ : Fin n → Sˣ)
    (A B : upperTriangularAlg Φ n S)
    (hA : ∀ i j : Fin n, algebraMap Φ S h * (A : Matrix (Fin n) (Fin n) S) i j =
      (A : Matrix (Fin n) (Fin n) S) i j)
    (hB : ∀ i j : Fin n, algebraMap Φ S (1 - h) * (B : Matrix (Fin n) (Fin n) S) i j =
      (B : Matrix (Fin n) (Fin n) S) i j) :
    conjUnitriangular (Φ := Φ) (glueUT hh g₁ g₂)
        (conjDiagUnits (glueDiagUnits hh u₁ u₂) (A + B)) =
      conjUnitriangular g₁ (conjDiagUnits u₁ A) +
        conjUnitriangular g₂ (conjDiagUnits u₂ B) := by
  rw [conjDiagUnits_glueDiagUnits hh u₁ u₂ A B hA hB, conjUnitriangular_glueUT hh g₁ g₂]
  · intro i j
    simp only [conjDiagUnits_apply]
    rw [← mul_assoc, ← mul_assoc, Algebra.commutes h (u₁ i : S), mul_assoc (u₁ i : S), hA i j]
  · intro i j
    simp only [conjDiagUnits_apply]
    rw [← mul_assoc, ← mul_assoc, Algebra.commutes (1 - h) (u₂ i : S), mul_assoc (u₂ i : S),
      hB i j]

end MatrixReductions

end Papers.arxiv_2607_06418
