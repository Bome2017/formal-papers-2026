module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Sundar Vishwanathan,
   "Degree Lower Bounds for Torus Polynomials and $MAJORITY$ vs $ACC^0$", arXiv:2607.12346 (v1),
   https://arxiv.org/abs/2607.12346. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.IntegralLattice.ShortVector
public import Papers.arxiv_2607_12346.AndLowerBound
public import Papers.arxiv_2607_12346.MajorityPlan
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Symmetric Torus Polynomial Lower Bounds (`arXiv:2607.12346`, §5)

This module formalizes the lattice-theoretic symmetric torus polynomial degree lower bounds of
Section 5 (`sym_lb.tex:1–156`), including Theorem 1.2 (`thm:bhrushlb`), Theorem 1.4
(`thm:andsymlb`), Corollary 1 (`corr:symsep`), and Theorem 5.4 (`thm:linfvec`, Bombieri–Vaaler)
with the clarified-exponent counterexamples documented in `README.md` `## Formalization Notes`:

* Lemma 5.5 (`lem:latticebasis`, `sym_lb.tex:100`): `symMatBInt`, `symMatB` (`B̂(n, d)`),
  `linearIndependent_col_symMatBInt`, `symMatBBasis`, and `mem_int_ker_symMatM_iff`
  (`B̂(n, d) ℤ^{n-d} = ker M̂(n, d) ∩ ℤ^{n+1}`).
* Lemma 5.6 (`lem:symdet`, `sym_lb.tex:111`): `det_symMatB_gram_le`
  (`det(B̂ᵀ B̂) ≤ 2^{c d² log₂ n}`).
* Lemma 5.7 (`lem:rotation`, `sym_lb.tex:122`): `shiftVec` and `symMatM_mulVec_shiftVec`.
* Theorem 5.4 (`thm:linfvec`, `sym_lb.tex:87`, Bombieri–Vaaler 1983): `bombieri_vaaler_colSpan`,
  `bombieri_vaaler_colLattice`, and counterexample `linfvec_literal_exponent_counterexample`.
* Claim 5.3 (`clm:shortvec`, `sym_lb.tex:49`): `exists_unit_linf_symNullVec`.
* Theorem 1.4 (`thm:andsymlb`, `intro.tex:174`, `sym_lb.tex:41`): `symTdeg_andFn_omega`.
* Theorem 1.2 (`thm:bhrushlb`, `intro.tex:117`, Bhrushundi–Hosseini–Lovett–Rao 2019, Cor. 23):
  `symTdeg_andFn_le_symTdeg_majorityFn` and `symTdeg_majorityFn_omega`.
* Corollary 1 (`corr:symsep`, `sym_lb.tex:72`): `sym_vs_asym_torus_separation`.
-/

public section

namespace Papers.arxiv_2607_12346

open Finset Cslib Cslib.BitString PaperLib PaperLib.TorusPolynomial
open scoped _root_.Matrix

/-! ### Integer binomial matrix `M̂_ℤ(n, d)` and nullspace basis `B̂(n, d)` (`lem:latticebasis`) -/

/-- Integer form of the `(d + 1) × (n + 1)` binomial matrix `M̂(n, d)`. -/
def symMatMInt (n d : ℕ) : Matrix (Fin (d + 1)) (Fin (n + 1)) ℤ :=
  fun j i ↦ ((i : ℕ).choose (j : ℕ) : ℤ)

@[simp]
theorem symMatMInt_map_real (n d : ℕ) :
    (symMatMInt n d).map ((↑) : ℤ → ℝ) = symMatM n d := by
  ext j i
  exact Int.cast_natCast ((i : ℕ).choose (j : ℕ))

/-- Determinant commutes with `Int.cast` into any commutative ring `R`. -/
theorem det_map_intCast (R : Type*) [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℤ) :
    (A.map ((↑) : ℤ → R)).det = (A.det : R) := by
  have h : A.map ((↑) : ℤ → R) = (Int.castRingHom R).mapMatrix A := by ext; rfl
  rw [h, ← RingHom.map_det]; rfl

/-- Integer matrix `B̂(n, d)` of size `(n + 1) × (n - d)` from **Lemma 5.5**
(`lem:latticebasis`, `sym_lb.tex:100`):
`B̂(n, d)_{i, k} = (-1)^{i - k} · C(d + 1, i - k)` (with `C(d + 1, neg) = 0` for `i < k`). -/
def symMatBInt (n d : ℕ) : Matrix (Fin (n + 1)) (Fin (n - d)) ℤ :=
  fun i k ↦
    if (k : ℕ) ≤ (i : ℕ) then (-1 : ℤ) ^ ((i : ℕ) - (k : ℕ)) * ((d +
      1).choose ((i : ℕ) - (k : ℕ)) : ℤ)
    else 0

/-- Real matrix `B̂(n, d)` from **Lemma 5.5** (`lem:latticebasis`, `sym_lb.tex:100`). -/
@[expose]
def symMatB (n d : ℕ) : Matrix (Fin (n + 1)) (Fin (n - d)) ℝ :=
  (symMatBInt n d).map ((↑) : ℤ → ℝ)

/-- `M̂(n, d) * B̂(n, d) = 0` over `ℝ` for `d < n`. -/
public theorem symMatM_mul_symMatB {n d : ℕ} (hd : d < n) :
    symMatM n d * symMatB n d = 0 := by
  ext j k
  rw [binomialMatrix_mul_apply, Matrix.zero_apply]
  simp only [symMatB, symMatBInt, Matrix.map_apply]
  have hk_lt : (k : ℕ) < n - d := k.2
  have hkd_le : (k : ℕ) + (d + 1) ≤ n := by omega
  -- Rewrite as `∑ u ∈ range (d + 2), (-1)^u * C(d + 1, u) * C(k + u, j) = 0`.
  have hsum : (∑ i : Fin (n + 1),
      ((i : ℕ).choose (j : ℕ) : ℝ) *
        ↑(if (k : ℕ) ≤ (i : ℕ) then
            (-1 : ℤ) ^ ((i : ℕ) - (k : ℕ)) * ((d + 1).choose ((i : ℕ) - (k : ℕ)) : ℤ)
          else 0)) =
      ∑ u ∈ range (d + 1 + 1),
        (-1 : ℝ) ^ u * ((d + 1).choose u : ℝ) * (((k : ℕ) + u).choose (j : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      (i.choose (j : ℕ) : ℝ) *
        ↑(if (k : ℕ) ≤
          i then (-1 : ℤ) ^ (i - (k : ℕ)) * ((d + 1).choose (i - (k : ℕ)) : ℤ) else 0))]
    have hfilt : ∑ i ∈ range (n + 1),
        (i.choose (j : ℕ) : ℝ) *
          ↑(if (k : ℕ) ≤
            i then (-1 : ℤ) ^ (i - (k : ℕ)) * ((d + 1).choose (i - (k : ℕ)) : ℤ) else 0) =
        ∑ i ∈ Icc (k : ℕ) ((k : ℕ) + (d + 1)),
          (i.choose (j : ℕ) : ℝ) *
            ((-1 : ℝ) ^ (i - (k : ℕ)) * ((d + 1).choose (i - (k : ℕ)) : ℝ)) := by
      have hinc : Icc (k : ℕ) ((k : ℕ) + (d + 1)) ⊆ range (n + 1) :=
        fun i hi ↦ mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
      rw [← Finset.sum_subset hinc]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hki := (mem_Icc.mp hi).1
        simp [hki]
      · intro i hi hnot
        by_cases hki : (k : ℕ) ≤ i
        · have hgt : d + 1 < i - (k : ℕ) := by rw [mem_Icc] at hnot; omega
          simp [hki, Nat.choose_eq_zero_of_lt hgt]
        · simp [hki]
    rw [hfilt]
    refine Finset.sum_bij (fun i _ ↦ i - (k : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi; have := mem_Icc.mp hi; rw [mem_range]; omega
    · intro a ha b hb h; have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hb).1; omega
    · intro u hu; have := mem_range.mp hu
      exact ⟨(k : ℕ) + u, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hki := (mem_Icc.mp hi).1
      rw [show (k : ℕ) + (i - (k : ℕ)) = i by omega]; ring
  rw [hsum]
  -- `u ↦ C(k + u, j)` is a polynomial in `u` of degree `≤ j < d + 1`.
  have hdesc_poly : ∀ m a : ℕ, ∃ q : Polynomial ℝ,
      q.natDegree ≤ m ∧ ∀ u : ℕ, q.eval (u : ℝ) = (((a + u).descFactorial m : ℕ) : ℝ) := by
    intro m a
    induction m with
    | zero => exact ⟨1, by simp, fun _ ↦ by simp⟩
    | succ m ih =>
        obtain ⟨q, hq_deg, hq_ev⟩ := ih
        refine ⟨q * (Polynomial.X - Polynomial.C ((m : ℝ) - (a : ℝ))), ?_, fun u ↦ ?_⟩
        · exact Polynomial.natDegree_mul_le.trans
            (by have := Polynomial.natDegree_X_sub_C_le ((m : ℝ) - (a : ℝ)); omega)
        · simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, hq_ev u, Nat.descFactorial_succ]
          rcases lt_or_ge (a + u) m with hlt | hge
          · simp [Nat.descFactorial_of_lt hlt]
          · push_cast [Nat.cast_sub hge]; ring
  obtain ⟨q, hq_deg, hq_ev⟩ := hdesc_poly (j : ℕ) (k : ℕ)
  let p : Polynomial ℝ := Polynomial.C (((j : ℕ).factorial : ℝ)⁻¹) * q
  have hp_ev : ∀ u : ℕ, p.eval (u : ℝ) = (((k : ℕ) + u).choose (j : ℕ) : ℝ) := by
    intro u
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, hq_ev u,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hfac : (((j : ℕ).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    push_cast; field_simp
  have hp_deg : p.natDegree < d + 1 :=
    ((Polynomial.natDegree_C_mul_le _ _).trans hq_deg).trans_lt j.2
  simp_rw [← hp_ev]
  exact alternating_choose_eval_eq_zero hp_deg

/-- Over `ℤ`, `symMatMInt n d * symMatBInt n d = 0` when `d < n`. -/
public theorem symMatMInt_mul_symMatBInt {n d : ℕ} (hd : d < n) :
    symMatMInt n d * symMatBInt n d = 0 := by
  ext j k
  have hr := congrFun (congrFun (symMatM_mul_symMatB hd) j) k
  rw [binomialMatrix_mul_apply, Matrix.zero_apply] at hr
  simp only [symMatB, Matrix.map_apply] at hr
  have hcast : (((symMatMInt n d * symMatBInt n d) j k : ℤ) : ℝ) = 0 := by
    simpa [symMatMInt, Matrix.mul_apply] using hr
  exact_mod_cast hcast

/-- The top `(n - d) × (n - d)` submatrix of `B̂(n, d)` has determinant `1` (`sym_lb.tex:141`). -/
public theorem det_top_submatrix_symMatBInt {n d : ℕ} (hd : d < n) :
    ((symMatBInt n d).submatrix (fun k : Fin (n - d) ↦ (⟨k.1, by omega⟩ : Fin (n + 1))) id).det =
      1 := by
  refine (Matrix.det_of_isLowerTriangular _ ?_).trans ?_
  · intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp [symMatBInt, show ¬((j : ℕ) ≤ (i : ℕ)) by omega]
  · refine Finset.prod_eq_one fun k _ ↦ ?_
    simp [symMatBInt]

/-- The leftmost `(d + 1) × (d + 1)` submatrix of `M̂(n, d)` has determinant `1`. -/
public theorem det_left_submatrix_symMatMInt {n d : ℕ} (hd : d < n) :
    ((symMatMInt n d).submatrix id (fun j : Fin (d + 1) ↦ (⟨j.1, by omega⟩ : Fin (n + 1)))).det =
      1 := by
  refine (Matrix.det_of_isUpperTriangular ?_).trans ?_
  · intro j i hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp [symMatMInt, Nat.choose_eq_zero_of_lt hlt]
  · exact Finset.prod_eq_one fun j _ ↦ by simp [symMatMInt]

/-- Maximal-minor GCD of `B̂(n, d)ᵀ` equals `1` (`D = 1` in `sym_lb.tex:142`). -/
public theorem minorGcd_symMatBInt_transpose {n d : ℕ} (hd : d < n) :
    (symMatBInt n d)ᵀ.minorGcd = 1 := by
  refine Int.eq_one_of_dvd_one (_root_.Matrix.minorGcd_nonneg _) ?_
  let emb : Fin (n - d) ↪ Fin (n + 1) :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hdvd := _root_.Matrix.minorGcd_dvd (symMatBInt n d)ᵀ emb
  have hdet : ((symMatBInt n d)ᵀ.submatrix id emb).det = 1 := by
    have htr : ((symMatBInt n d)ᵀ.submatrix id emb) =
        ((symMatBInt n d).submatrix emb id)ᵀ := by ext i j; rfl
    rw [htr, Matrix.det_transpose]
    exact det_top_submatrix_symMatBInt hd
  rwa [hdet] at hdvd

/-- Maximal-minor GCD of `M̂(n, d)` equals `1`. -/
public theorem minorGcd_symMatMInt {n d : ℕ} (hd : d < n) :
    (symMatMInt n d).minorGcd = 1 := by
  refine Int.eq_one_of_dvd_one (_root_.Matrix.minorGcd_nonneg _) ?_
  let emb : Fin (d + 1) ↪ Fin (n + 1) :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hdvd := _root_.Matrix.minorGcd_dvd (symMatMInt n d) emb
  rwa [show ((symMatMInt n d).submatrix id emb).det = 1 from
    det_left_submatrix_symMatMInt hd] at hdvd

/-- Columns of `symMatBInt n d` are linearly independent over any characteristic-zero field `K`. -/
public theorem linearIndependent_col_symMatBInt (K : Type*) [Field K] [CharZero K]
    {n d : ℕ} (hd : d < n) :
    LinearIndependent K ((symMatBInt n d).map ((↑) : ℤ → K)).col := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let T : Matrix (Fin (n - d)) (Fin (n - d)) ℤ :=
    (symMatBInt n d).submatrix (fun k ↦ ⟨k.1, by omega⟩) id
  have hTK_det : (T.map ((↑) : ℤ → K)).det = 1 := by
    rw [det_map_intCast, det_top_submatrix_symMatBInt hd, Int.cast_one]
  have hmul : T.map ((↑) : ℤ → K) *ᵥ c = 0 := by
    ext r
    have hr := congrFun hc ⟨r.1, by omega⟩
    simpa [T, Matrix.mulVec, dotProduct, mul_comm] using hr
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [hTK_det]; exact one_ne_zero) hmul
  intro k; simp [hc0]

/-- Rows of `symMatMInt n d` are linearly independent over any field `K` of characteristic `0`. -/
private lemma linearIndependent_row_symMatMInt (K : Type*) [Field K] [CharZero K]
    {n d : ℕ} (hd : d < n) :
    LinearIndependent K ((symMatMInt n d).map ((↑) : ℤ → K)).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    (symMatMInt n d).submatrix id (fun j ↦ ⟨j.1, by omega⟩)
  have hLK_det : (Lᵀ.map ((↑) : ℤ → K)).det = 1 := by
    rw [det_map_intCast, Matrix.det_transpose, det_left_submatrix_symMatMInt hd, Int.cast_one]
  have hmul : (Lᵀ.map ((↑) : ℤ → K)) *ᵥ c = 0 := by
    ext r
    have hr := congrFun hc ⟨r.1, by omega⟩
    simpa [L, Matrix.mulVec, dotProduct, mul_comm] using hr
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [hLK_det]; exact one_ne_zero) hmul
  intro j; simp [hc0]

/-- Over any characteristic-zero field `K`, `range (B̂_K) = ker (M̂_K)` by dimension counting. -/
private lemma range_symMatB_eq_ker_symMatM (K : Type*) [Field K] [CharZero K]
    {n d : ℕ} (hd : d < n) :
    LinearMap.range ((symMatBInt n d).map ((↑) : ℤ → K)).mulVecLin =
      LinearMap.ker ((symMatMInt n d).map ((↑) : ℤ → K)).mulVecLin := by
  set BK := (symMatBInt n d).map ((↑) : ℤ → K)
  set MK := (symMatMInt n d).map ((↑) : ℤ → K)
  have hle : LinearMap.range BK.mulVecLin ≤ LinearMap.ker MK.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have hmul : MK * BK = 0 := by
      have hmap : MK * BK = (symMatMInt n d * symMatBInt n d).map ((↑) : ℤ → K) := by
        ext j k; simp [MK, BK, Matrix.mul_apply]
      rw [hmap, symMatMInt_mul_symMatBInt hd]
      ext j k; simp
    rw [hmul, Matrix.zero_mulVec]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hdim_range : Module.finrank K (LinearMap.range BK.mulVecLin) = n - d := by
    rw [Matrix.range_mulVecLin, finrank_span_eq_card (linearIndependent_col_symMatBInt K hd),
      Fintype.card_fin]
  have hsurj : Function.Surjective MK.mulVecLin := by
    intro y
    -- Since rows of `MK` are linearly independent, `MK.mulVecLin` has right inverse on the first
    -- `d+1` coords!
    let L : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      MK.submatrix id (fun j ↦ ⟨j.1, by omega⟩)
    have hdet : L.det = 1 := by
      have hmap : L = ((symMatMInt n d).submatrix id (fun j ↦ ⟨j.1, by omega⟩)).map ((↑) : ℤ →
        K) := by
        ext j i; rfl
      rw [hmap, det_map_intCast, det_left_submatrix_symMatMInt hd, Int.cast_one]
    have hu : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (hdet ▸ isUnit_one)
    obtain ⟨uL, huL⟩ := hu
    let z : Fin (d + 1) → K := (↑uL⁻¹ : Matrix _ _ K) *ᵥ y
    let x : Fin (n + 1) → K := fun i ↦ if hi : (i : ℕ) < d + 1 then z ⟨i.1, hi⟩ else 0
    refine ⟨x, ?_⟩
    have hMKx : MK *ᵥ x = L *ᵥ z := by
      ext j
      simp only [Matrix.mulVec, dotProduct, x, L, Matrix.submatrix_apply, id_eq]
      have hsub : ∑ i : Fin (n + 1), MK j i * (if hi : (i : ℕ) < d + 1 then z ⟨i.1, hi⟩ else 0) =
          ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < d + 1),
            MK j i * (if hi : (i : ℕ) < d + 1 then z ⟨i.1, hi⟩ else 0) := by
        symm
        refine Finset.sum_subset (subset_univ _) fun i _ hnot ↦ ?_
        have hge : ¬((i : ℕ) < d + 1) := fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
        simp [hge]
      rw [hsub]
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (mem_filter.mp hi).2⟩) (fun _ _ ↦ mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨⟨r.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, r.2⟩, rfl⟩)
        (fun i hi ↦ by simp [(mem_filter.mp hi).2])
    change MK *ᵥ x = y
    rw [hMKx, ← huL]
    simp [z, Matrix.mulVec_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker MK.mulVecLin
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_pi, Fintype.card_fin] at hrn
  omega

/-- **Lemma 5.5** (`lem:latticebasis`, `sym_lb.tex:100`): for any `n ≥ 1` and `d < n`, the columns
of `B̂(n, d)` form an `ℝ`-basis for the nullspace `ker M̂(n, d)`. -/
public noncomputable def symMatBBasis {n d : ℕ} (hd : d < n) :
    Module.Basis (Fin (n - d)) ℝ (LinearMap.ker (symMatM n d).mulVecLin) := by
  have hli := linearIndependent_col_symMatBInt ℝ hd
  have hker := range_symMatB_eq_ker_symMatM ℝ hd
  rw [symMatMInt_map_real] at hker
  let colVec : Fin (n - d) → LinearMap.ker (symMatM n d).mulVecLin :=
    fun k ↦ ⟨(symMatB n d).col k, by
      rw [← hker, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨k, rfl⟩⟩
  have hli' : LinearIndependent ℝ colVec := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c ?_
    ext i
    have hi := congrArg (fun v : LinearMap.ker (symMatM n d).mulVecLin ↦ v.1 i) hc
    simpa [colVec, symMatB] using hi
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range colVec) := by
    rintro ⟨v, hv⟩ _
    rw [← hker] at hv
    obtain ⟨c, rfl⟩ := hv
    have heq : (⟨((symMatBInt n d).map ((↑) : ℤ → ℝ)).mulVecLin c, hv⟩ :
        LinearMap.ker (symMatM n d).mulVecLin) =
        ∑ k, c k • colVec k := by
      ext i
      simp [colVec, symMatB, Matrix.mulVec, dotProduct, mul_comm]
    rw [heq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact Module.Basis.mk hli' hspan

/-- Integral saturation of `B̂(n, d)`: `ψ ∈ ker M̂(n, d) ∩ ℤ^{n+1}` iff `ψ = B̂(n, d) *ᵥ z` for some
`z ∈ ℤ^{n-d}`. -/
public theorem mem_int_ker_symMatM_iff {n d : ℕ} (hd : d < n) (ψ : Fin (n + 1) → ℤ) :
    symMatM n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ↔ ∃ z : Fin (n - d) → ℤ, symMatBInt n d *ᵥ z = ψ := by
  constructor
  · intro hker
    have hv : (fun i ↦ (ψ i : ℝ)) ∈ LinearMap.ker (symMatM n d).mulVecLin := hker
    rw [← symMatMInt_map_real, ← range_symMatB_eq_ker_symMatM ℝ hd] at hv
    obtain ⟨c, hc⟩ := hv
    -- Look at the top `n - d` coordinates: `T *ᵥ c` is integral, and `T` is lower unitriangular
    -- over `ℤ`, so `c` itself is integral!
    let T : Matrix (Fin (n - d)) (Fin (n - d)) ℤ :=
      (symMatBInt n d).submatrix (fun k ↦ ⟨k.1, by omega⟩) id
    have hdetT : IsUnit T.det := by rw [det_top_submatrix_symMatBInt hd]; exact isUnit_one
    obtain ⟨uT, huT⟩ := (Matrix.isUnit_iff_isUnit_det T).mpr hdetT
    let y : Fin (n - d) → ℤ := fun k ↦ ψ ⟨k.1, by omega⟩
    let z : Fin (n - d) → ℤ := (↑uT⁻¹ : Matrix _ _ ℤ) *ᵥ y
    have hTz : T *ᵥ z = y := by
      simp only [z, Matrix.mulVec_mulVec, ← huT, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
    have hzc : (fun k ↦ (z k : ℝ)) = c := by
      have h1 : T.map ((↑) : ℤ → ℝ) *ᵥ (fun k ↦ (z k : ℝ)) = T.map ((↑) : ℤ → ℝ) *ᵥ c := by
        ext r
        have hzr : ((T *ᵥ z) r : ℝ) = (y r : ℝ) := by rw [hTz]
        have hcr := congrFun hc ⟨r.1, by omega⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hcr ⊢
        calc ∑ k, (T r k : ℝ) * (z k : ℝ) = ((T *ᵥ z) r : ℝ) := by simp [Matrix.mulVec, dotProduct]
          _ = (ψ ⟨r.1, by omega⟩ : ℝ) := hzr
          _ = ∑ k, (T r k : ℝ) * c k := hcr.symm
      have hsub : T.map ((↑) : ℤ → ℝ) *ᵥ ((fun k ↦ (z k : ℝ)) - c) = 0 := by
        rw [Matrix.mulVec_sub, h1, sub_self]
      have hdetR : (T.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
        rw [det_map_intCast, det_top_submatrix_symMatBInt hd, Int.cast_one]
        exact one_ne_zero
      exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdetR hsub)
    refine ⟨z, ?_⟩
    ext i
    have hi := congrFun hc i
    rw [← hzc] at hi
    have hcast : (((symMatBInt n d *ᵥ z) i : ℤ) : ℝ) = (ψ i : ℝ) := by
      simpa [Matrix.mulVec, dotProduct] using hi
    exact_mod_cast hcast
  · rintro ⟨z, rfl⟩
    have hmul := congrArg (· *ᵥ z) (symMatMInt_mul_symMatBInt hd)
    simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at hmul
    rw [← symMatMInt_map_real]
    ext j
    have hj : (((symMatMInt n d *ᵥ (symMatBInt n d *ᵥ z)) j : ℤ) : ℝ) = 0 := by
      simp [hmul]
    simpa [Matrix.mulVec, dotProduct] using hj

/-! ### Lemma 5.6 (`lem:symdet`): Gram determinant bound for `B̂(n, d)` -/

/-- Exact unimodular Hodge duality: `det(B̂(n, d)ᵀ B̂(n, d)) = det(M̂(n, d) M̂(n, d)ᵀ)`. -/
public theorem det_symMatBInt_gram_eq {n d : ℕ} (hd : d < n) :
    ((symMatBInt n d)ᵀ * symMatBInt n d).det =
      (symMatMInt n d * (symMatMInt n d)ᵀ).det :=
  PaperLib.Matrix.det_transpose_mul_self_eq_det_mul_transpose_of_ker
    (minorGcd_symMatMInt hd) (minorGcd_symMatBInt_transpose hd)
    (range_symMatB_eq_ker_symMatM ℚ hd)

/-- Exact polynomial bound on `det(B̂(n, d)ᵀ B̂(n, d))`: for all `d < n`,
`0 < det(B̂ᵀ B̂) ≤ ((d + 1) * (n + 1) ^ (2 * d + 1)) ^ (d + 1)`. -/
public theorem det_symMatBInt_gram_le_pow {n d : ℕ} (hd : d < n) :
    ((symMatBInt n d)ᵀ * symMatBInt n d).det ≤
      (((d + 1) * (n + 1) ^ (2 * d + 1)) ^ (d + 1) : ℕ) := by
  rw [det_symMatBInt_gram_eq hd]
  let G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    ((symMatMInt n d * (symMatMInt n d)ᵀ).map ((↑) : ℤ → ℝ))
  have hrow_sum : ∀ j : Fin (d + 1),
      ∑ k : Fin (d + 1), |G j k| ≤ (((d + 1) * (n + 1) ^ (2 * d + 1) : ℕ) : ℝ) := by
    intro j
    have hch_le : ∀ (i : Fin (n + 1)) (r : Fin (d + 1)),
        (i : ℕ).choose (r : ℕ) ≤ (n + 1) ^ d := by
      intro i r
      have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
      have hr : (r : ℕ) ≤ d := Nat.lt_succ_iff.mp r.2
      calc (i : ℕ).choose (r : ℕ)
          ≤ (r : ℕ).factorial * (i : ℕ).choose (r : ℕ) :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        _ = (i : ℕ).descFactorial (r : ℕ) :=
            (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ (i : ℕ) ^ (r : ℕ) := Nat.descFactorial_le_pow (i : ℕ) (r : ℕ)
        _ ≤ (n + 1) ^ (r : ℕ) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) hr
    have hentry : ∀ k : Fin (d + 1), |G j k| ≤ (((n + 1) ^ (2 * d + 1) : ℕ) : ℝ) := by
      intro k
      have hnn : 0 ≤ (symMatMInt n d * (symMatMInt n d)ᵀ) j k := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, symMatMInt]
        exact Finset.sum_nonneg fun i _ ↦ by positivity
      have hle_z : (symMatMInt n d * (symMatMInt n d)ᵀ) j k ≤
          (((n + 1) ^ (2 * d + 1) : ℕ) : ℤ) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, symMatMInt]
        have h1 : ∑ i : Fin (n + 1), ((i : ℕ).choose (j : ℕ) : ℤ) * ((i : ℕ).choose (k : ℕ) : ℤ) ≤
            ∑ _i : Fin (n + 1), (((n + 1) ^ d * (n + 1) ^ d : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact_mod_cast Nat.mul_le_mul (hch_le i j) (hch_le i k)
        refine h1.trans ?_
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact_mod_cast (show (n + 1) * ((n + 1) ^ d * (n + 1) ^ d) ≤ (n + 1) ^ (2 * d + 1) by
          rw [← pow_add, ← pow_succ']
          exact le_of_eq (by congr 1; omega))
      have h0 : (0 : ℝ) ≤ G j k := by simp only [G, Matrix.map_apply]; exact_mod_cast hnn
      rw [abs_of_nonneg h0]
      simp only [G, Matrix.map_apply]
      exact_mod_cast hle_z
    calc ∑ k : Fin (d + 1), |G j k|
        ≤ ∑ _k : Fin (d + 1), (((n + 1) ^ (2 * d + 1) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hentry k
      _ = (((d + 1) * (n + 1) ^ (2 * d + 1) : ℕ) : ℝ) := by simp
  have habs := Matrix.abs_det_le_prod_sum_abs G
  have hprod : ∏ j : Fin (d + 1), ∑ k : Fin (d + 1), |G j k| ≤
      ((((d + 1) * (n + 1) ^ (2 * d + 1)) ^ (d + 1) : ℕ) : ℝ) := by
    have hp : ∀ s : Finset (Fin (d + 1)),
        ∏ j ∈ s, ∑ k : Fin (d + 1), |G j k| ≤
          (((d + 1) * (n + 1) ^ (2 * d + 1) : ℕ) : ℝ) ^ #s := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hrow_sum a) ih
            (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (by positivity)
    simpa using hp univ
  have hdetG : G.det = (((symMatMInt n d * (symMatMInt n d)ᵀ).det : ℤ) : ℝ) :=
    det_map_intCast ℝ _
  have hle_r : (((symMatMInt n d * (symMatMInt n d)ᵀ).det : ℤ) : ℝ) ≤
      ((((d + 1) * (n + 1) ^ (2 * d + 1)) ^ (d + 1) : ℕ) : ℝ) :=
    (le_abs_self _).trans (hdetG ▸ habs.trans hprod)
  exact_mod_cast hle_r

/-- The real Gram determinant of `symMatB n d` equals the cast of the integer Gram determinant of
`symMatBInt n d`. -/
public theorem det_symMatB_gram_eq_intCast (n d : ℕ) :
    ((symMatB n d)ᵀ * symMatB n d).det =
      ((((symMatBInt n d)ᵀ * symMatBInt n d).det : ℤ) : ℝ) := by
  have hmap : (symMatB n d)ᵀ * symMatB n d =
      ((symMatBInt n d)ᵀ * symMatBInt n d).map ((↑) : ℤ → ℝ) := by
    ext j k; simp [symMatB, Matrix.mul_apply]
  rw [hmap, det_map_intCast]

/-- **Lemma 5.6** (`lem:symdet`, `sym_lb.tex:111`): there exists a universal constant `c > 0`
(explicitly `c = 16` in base-`2` logarithm, `c = 32` in natural logarithm) such that for every
`n, d` with `1 ≤ d < n` (matching the paper's `ℕ = {1, 2, …}`),
`det(B̂(n, d)ᵀ B̂(n, d)) ≤ 2 ^ (16 * d² * log₂ n)` and `≤ 2 ^ (32 * d² * log n)`. -/
public theorem det_symMatB_gram_le {n d : ℕ} (hd1 : 1 ≤ d) (hd : d < n) :
    ((symMatB n d)ᵀ * symMatB n d).det ≤ (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) ∧
    ((symMatB n d)ᵀ * symMatB n d).det ≤ (2 : ℝ) ^ (32 * (d : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hdet_eq := det_symMatB_gram_eq_intCast n d
  have hnat_bound : ((d + 1) * (n + 1) ^ (2 * d + 1)) ^ (d + 1) ≤ n ^ (16 * d ^ 2) := by
    have hn1_sq : n + 1 ≤ n ^ 2 := by nlinarith
    have hd1_n : d + 1 ≤ n ^ 2 := by nlinarith
    calc ((d + 1) * (n + 1) ^ (2 * d + 1)) ^ (d + 1)
        ≤ (n ^ 2 * (n ^ 2) ^ (2 * d + 1)) ^ (d + 1) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hd1_n (Nat.pow_le_pow_left hn1_sq _)) _
      _ = n ^ ((4 * d + 4) * (d + 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
      _ ≤ n ^ (16 * d ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hle_npow : ((symMatB n d)ᵀ * symMatB n d).det ≤ (n : ℝ) ^ (16 * d ^ 2) := by
    rw [hdet_eq]
    have h1 := det_symMatBInt_gram_le_pow hd
    have h2 : (((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ) ≤
        ((((d + 1) * (n + 1) ^ (2 * d + 1)) ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    exact h2.trans (by exact_mod_cast hnat_bound)
  have hnpow_eq :
      (n : ℝ) ^ (16 * d ^ 2) = (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    conv_lhs =>
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn_pos,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hfirst : ((symMatB n d)ᵀ * symMatB n d).det ≤
      (2 : ℝ) ^ (16 * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) := hnpow_eq ▸ hle_npow
  refine ⟨hfirst, hfirst.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  rw [Real.logb]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have h := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      have hprod : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      nlinarith
    have hlg := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_half
    rwa [Real.log_exp] at hlg
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hd2_nn : 0 ≤ 16 * (d : ℝ) ^ 2 := by positivity
  calc 16 * (d : ℝ) ^ 2 * (Real.log (n : ℝ) / Real.log 2)
      ≤ 16 * (d : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv hd2_nn
    _ = 32 * (d : ℝ) ^ 2 * Real.log (n : ℝ) := by ring

/-! ### Lemma 5.7 (`lem:rotation`): shifting nullspace vectors to make `ψ_n ≠ 0` -/

/-- Shifted vector `ψ'` from **Lemma 5.7** (`lem:rotation`, `sym_lb.tex:125–132`): shifts entries
right by `n - i₀` so that `ψ'_n = ψ_{i₀}` and zeros out `0 ≤ i < n - i₀`. -/
def shiftVec {n : ℕ} (ψ : Fin (n + 1) → ℝ) (i₀ : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  fun i ↦
    if h : n - (i₀ : ℕ) ≤ (i : ℕ) then
      ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩
    else 0

/-- Integer version of `shiftVec`. -/
def shiftVecInt {n : ℕ} (ψ : Fin (n + 1) → ℤ) (i₀ : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  fun i ↦
    if h : n - (i₀ : ℕ) ≤ (i : ℕ) then
      ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩
    else 0

/-- **Lemma 5.7** (`lem:rotation`, `sym_lb.tex:122`): if `ψ ∈ ker M̂(n, d)` (`d < n`) vanishes on
all coordinates strictly above `i₀` (in particular when `i₀` is the maximum nonzero coordinate of
`ψ`), then `shiftVec ψ i₀` also lies in `ker M̂(n, d)`, satisfies `(shiftVec ψ i₀)_n = ψ_{i₀}`, and
preserves the `ℓ¹` norm. -/
public theorem symMatM_mulVec_shiftVec {n d : ℕ} (hd : d < n) {ψ : Fin (n + 1) → ℝ}
    (hψ : symMatM n d *ᵥ ψ = 0)
    {i₀ : Fin (n + 1)} (hi₀_max : ∀ i : Fin (n + 1), i₀ < i → ψ i = 0) :
    symMatM n d *ᵥ shiftVec ψ i₀ = 0 ∧
    shiftVec ψ i₀ (Fin.last n) = ψ i₀ ∧
    l1Norm (shiftVec ψ i₀) = l1Norm ψ := by
  have hi₀_le : (i₀ : ℕ) ≤ n := Nat.lt_succ_iff.mp i₀.2
  have _ := hd
  let s : ℕ := n - (i₀ : ℕ)
  have hker : symMatM n d *ᵥ shiftVec ψ i₀ = 0 := by
    ext j
    rw [binomialMatrix_mulVec_apply, Pi.zero_apply]
    simp only [shiftVec]
    have hshift_sum : (∑ i : Fin (n + 1),
        ((i : ℕ).choose (j : ℕ) : ℝ) *
          (if h : n - (i₀ : ℕ) ≤ (i : ℕ) then ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ else 0)) =
        ∑ u : Fin ((i₀ : ℕ) + 1), (((u : ℕ) + s).choose (j : ℕ) : ℝ) * ψ ⟨u.1, by omega⟩ := by
      have hfilt : (∑ i : Fin (n + 1),
          ((i : ℕ).choose (j : ℕ) : ℝ) *
            (if h : n - (i₀ : ℕ) ≤ (i : ℕ) then ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ else 0)) =
          ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ s ≤ (i : ℕ)),
            ((i : ℕ).choose (j : ℕ) : ℝ) * ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ := by
        have hsub : (∑ i : Fin (n + 1),
            ((i : ℕ).choose (j : ℕ) : ℝ) *
              (if h : n - (i₀ : ℕ) ≤ (i : ℕ) then ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ else 0)) =
            ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ s ≤ (i : ℕ)),
              ((i : ℕ).choose (j : ℕ) : ℝ) *
                (if h : n - (i₀ : ℕ) ≤ (i : ℕ) then
                  ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ else 0) := by
          symm
          refine Finset.sum_subset (subset_univ _) fun i _ hnot ↦ ?_
          have hns : ¬(n - (i₀ : ℕ) ≤ (i : ℕ)) := fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
          simp [hns]
        rw [hsub]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hs : n - (i₀ : ℕ) ≤ (i : ℕ) := (mem_filter.mp hi).2
        simp [hs]
      rw [hfilt]
      refine Finset.sum_bij (fun i _ ↦ ⟨(i : ℕ) + (i₀ : ℕ) - n, by have := i.2; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun a ha b hb h ↦ by
          have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
          have hv := Fin.mk.inj h
          exact Fin.ext (by omega))
        (fun u _ ↦ ⟨⟨(u : ℕ) + s, by have := u.2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by simp⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun i hi ↦ by
          have := (mem_filter.mp hi).2
          have heq : (i : ℕ) + (i₀ : ℕ) - n + s = (i : ℕ) := by omega
          simp [heq])
    have hvan : ∀ u : ℕ, ((u + s).choose (j : ℕ) : ℝ) =
        ∑ r ∈ range ((j : ℕ) + 1), (s.choose ((j : ℕ) - r) : ℝ) * (u.choose r : ℝ) := by
      intro u
      have hv := Nat.add_choose_eq s u (j : ℕ)
      rw [add_comm u s, hv,
        Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ s.choose a * u.choose b) j,
        Nat.cast_sum]
      refine Finset.sum_bij (fun a _ ↦ (j : ℕ) - a) ?_ ?_ ?_ ?_
      · intro a _; rw [mem_range]; omega
      · intro a ha b hb h
        have := mem_range.mp ha; have := mem_range.mp hb; omega
      · intro r hr
        have := mem_range.mp hr
        exact ⟨(j : ℕ) - r, mem_range.mpr (by omega), by omega⟩
      · intro a ha
        have := mem_range.mp ha
        rw [show (j : ℕ) - ((j : ℕ) - a) = a by omega]
        push_cast; rfl
    rw [hshift_sum]
    simp_rw [hvan, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt : r < d + 1 := (Nat.lt_succ_iff.mp (mem_range.mp hr)).trans_lt j.2
    have hpull : ∑ u : Fin ((i₀ : ℕ) + 1),
        (s.choose ((j : ℕ) - r) : ℝ) * ((u : ℕ).choose r : ℝ) * ψ ⟨u.1, by omega⟩ =
        (s.choose ((j : ℕ) - r) : ℝ) *
          ∑ u : Fin ((i₀ : ℕ) + 1), ((u : ℕ).choose r : ℝ) * ψ ⟨u.1, by omega⟩ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have horth : ∑ u : Fin ((i₀ : ℕ) + 1), ((u : ℕ).choose r : ℝ) * ψ ⟨u.1, by omega⟩ = 0 := by
      have hrow := congrFun hψ ⟨r, hr_lt⟩
      rw [binomialMatrix_mulVec_apply, Pi.zero_apply] at hrow
      rw [← hrow]
      have hsub : ∑ i : Fin (n + 1), ((i : ℕ).choose r : ℝ) * ψ i =
          ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ (i₀ : ℕ)),
            ((i : ℕ).choose r : ℝ) * ψ i := by
        symm
        refine Finset.sum_subset (subset_univ _) fun i _ hnot ↦ ?_
        have hgt : i₀ < i := by
          change (i₀ : ℕ) < (i : ℕ)
          have : ¬((i : ℕ) ≤ (i₀ : ℕ)) := fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
          omega
        simp [hi₀_max i hgt]
      rw [hsub]
      refine Finset.sum_bij (fun u _ ↦ ⟨u.1, by omega⟩)
        (fun u _ ↦ mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_iff.mp u.2⟩)
        (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ⟨⟨i.1, Nat.lt_succ_of_le (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hpull, horth, mul_zero]
  have hlast : shiftVec ψ i₀ (Fin.last n) = ψ i₀ := by
    have hle : n - (i₀ : ℕ) ≤ n := Nat.sub_le _ _
    simp only [shiftVec, Fin.val_last, hle, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hl1 : l1Norm (shiftVec ψ i₀) = l1Norm ψ := by
    rw [l1Norm_eq_sum_of_support_subset _ (s := univ) (fun _ h ↦ absurd (mem_univ _) h),
      l1Norm_eq_sum_of_support_subset _ (s := univ) (fun _ h ↦ absurd (mem_univ _) h)]
    simp only [shiftVec]
    have hlhs : ∑ i : Fin (n + 1),
        |if h : n - (i₀ : ℕ) ≤ (i : ℕ) then ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ else 0| =
        ∑ u : Fin ((i₀ : ℕ) + 1), |ψ ⟨u.1, by omega⟩| := by
      have h1 : ∑ i : Fin (n + 1),
          |if h : n - (i₀ : ℕ) ≤ (i : ℕ) then ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ else 0| =
          ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ s ≤ (i : ℕ)),
            |ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩| := by
        have hsub : ∑ i : Fin (n + 1),
            |if h : n - (i₀ : ℕ) ≤ (i : ℕ) then ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ else 0| =
            ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ s ≤ (i : ℕ)),
              |if h : n - (i₀ : ℕ) ≤ (i : ℕ) then
                ψ ⟨(i : ℕ) + (i₀ : ℕ) - n, by omega⟩ else 0| := by
          symm
          refine Finset.sum_subset (subset_univ _) fun i _ hnot ↦ ?_
          have hns : ¬(n - (i₀ : ℕ) ≤ (i : ℕ)) := fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
          simp [hns]
        rw [hsub]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hs : n - (i₀ : ℕ) ≤ (i : ℕ) := (mem_filter.mp hi).2
        simp [hs]
      rw [h1]
      refine Finset.sum_bij (fun i _ ↦ ⟨(i : ℕ) + (i₀ : ℕ) - n, by have := i.2; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun a ha b hb h ↦ by
          have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
          have hv := Fin.mk.inj h
          exact Fin.ext (by omega))
        (fun u _ ↦ ⟨⟨(u : ℕ) + s, by have := u.2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by simp⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
    have hrhs : ∑ i : Fin (n + 1), |ψ i| = ∑ u : Fin ((i₀ : ℕ) + 1), |ψ ⟨u.1, by omega⟩| := by
      have h1 : ∑ i : Fin (n + 1), |ψ i| =
          ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ≤ (i₀ : ℕ)), |ψ i| := by
        symm
        refine Finset.sum_subset (subset_univ _) fun i _ hnot ↦ ?_
        have hgt : i₀ < i := by
          change (i₀ : ℕ) < (i : ℕ)
          have : ¬((i : ℕ) ≤ (i₀ : ℕ)) := fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
          omega
        simp [hi₀_max i hgt]
      rw [h1]
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, Nat.lt_succ_of_le (mem_filter.mp hi).2⟩)
        (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun u _ ↦ ⟨⟨u.1, by omega⟩,
          mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_iff.mp u.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hlhs, hrhs]
  exact ⟨hker, hlast, hl1⟩

/-! ### Theorem 5.4 (`thm:linfvec`, Bombieri–Vaaler) and counterexamples -/

/-- **Theorem 5.4 (saturated form, sharp repair)** (`thm:linfvec`, `sym_lb.tex:87`,
Bombieri–Vaaler 1983): for any full-column-rank `n × m` integer matrix `B` with `1 ≤ m`
(in particular for `1 ≤ m < n`), the saturated integer lattice `col_ℚ(B) ∩ ℤⁿ` contains a nonzero
vector `v ∈ ℤⁿ` with `‖v‖_∞ ≤ (√det(Bᵀ B) / D)^{1 / m}`, where `D = Bᵀ.minorGcd` is the GCD of all
`m × m` minors of `B`. (See `README.md` `## Formalization Notes` and
`linfvec_literal_exponent_counterexample`.) -/
public theorem bombieri_vaaler_colSpan {n m : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin n) (Fin m) ℤ}
    (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧
      (fun i ↦ (v i : ℚ)) ∈ LinearMap.range (B.map ((↑) : ℤ → ℚ)).mulVecLin ∧
      ∀ i : Fin n, |(v i : ℝ)| ≤ (√((Bᵀ * B).det : ℝ) / (Bᵀ.minorGcd : ℝ)) ^ (1 / (m : ℝ)) :=
  PaperLib.Matrix.exists_ne_zero_mem_colSpan_sup_le hm hB

/-- **Theorem 5.4 (column-lattice form, sharp repair)** (`thm:linfvec`, `sym_lb.tex:87`): for any
full-column-rank `n × m` integer matrix `B` with `1 ≤ m` (in particular for `1 ≤ m < n`), the
lattice `L(B) = B ℤᵐ` contains a nonzero vector `v = B *ᵥ z` with `‖v‖_∞ ≤ (√det(Bᵀ B))^{1 / m}`
(matching `(√det(Bᵀ B) / D)^{1 / m}` whenever `D = 1`, as in Claim 5.3). -/
public theorem bombieri_vaaler_colLattice {n m : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin n) (Fin m) ℤ}
    (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    ∃ z : Fin m → ℤ, B *ᵥ z ≠ 0 ∧
      ∀ i : Fin n, |((B *ᵥ z) i : ℝ)| ≤ (√((Bᵀ * B).det : ℝ)) ^ (1 / (m : ℝ)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨z, hz, hsup⟩ := PaperLib.Matrix.exists_ne_zero_mulVec_sup_le hB
  have hBz : B *ᵥ z ≠ 0 := by
    intro h0
    apply hz
    ext j
    have hq : (B.map ((↑) : ℤ → ℚ)) *ᵥ (fun k ↦ (z k : ℚ)) = 0 := by
      ext i
      have hi : ((B *ᵥ z) i : ℚ) = 0 := by simp [h0]
      simpa [Matrix.mulVec, dotProduct] using hi
    have := Fintype.linearIndependent_iff.mp hB (fun k ↦ (z k : ℚ)) (by
      ext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hq i) j
    exact_mod_cast this
  have hdet_nn : (0 : ℝ) ≤ ((Bᵀ * B).det : ℝ) :=
    (Int.cast_pos.mpr (PaperLib.Matrix.det_transpose_mul_self_pos hB)).le
  refine ⟨z, hBz, fun i ↦ (hsup i).trans_eq ?_⟩
  rw [Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_mul hdet_nn]
  congr 1; field_simp

/-- **Counterexample to the literal `1 / (n - m)` exponent in Theorem 5.4**
(`thm:linfvec`, `sym_lb.tex:92`; see `README.md` `## Formalization Notes`): the `3 × 1` full-rank
primitive integer matrix `B = [3, 4, 0]ᵀ` has `n = 3 > m = 1`, `D = gcd(3, 4, 0) = 1`, and
`√det(Bᵀ B) = 5`, yet every nonzero `v ∈ B ℤ` satisfies
`‖v‖_∞ ≥ 4 > √5 = (√det(Bᵀ B) / D)^{1 / (n - m)}`. -/
public theorem linfvec_literal_exponent_counterexample :
    ∃ B : Matrix (Fin 3) (Fin 1) ℤ,
      LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col ∧
      Bᵀ.minorGcd = 1 ∧
      ∀ z : Fin 1 → ℤ, B *ᵥ z ≠ 0 →
        ¬(∀ i : Fin 3,
          |((B *ᵥ z) i : ℝ)| ≤
            (√((Bᵀ * B).det : ℝ) / (Bᵀ.minorGcd : ℝ)) ^ (1 / ((3 : ℝ) - (1 : ℝ)))) := by
  let B : Matrix (Fin 3) (Fin 1) ℤ :=
    Matrix.of fun i _ ↦ if i = 0 then 3 else if i = 1 then 4 else 0
  have hli : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j; fin_cases j
    have h0 := congrFun hc 0
    simp only [B, Matrix.col_apply, Matrix.map_apply, Matrix.of_apply, ↓reduceIte,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, sum_singleton, Pi.smul_apply,
      smul_eq_mul, Int.cast_ofNat, Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
      or_false] at h0
    exact h0
  have hgcd : Bᵀ.minorGcd = 1 := by
    refine Int.eq_one_of_dvd_one (_root_.Matrix.minorGcd_nonneg _) ?_
    have h0 : Bᵀ.minorGcd ∣ 3 := by
      convert _root_.Matrix.minorGcd_dvd Bᵀ ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩ using 1
      rw [Matrix.det_unique]; rfl
    have h1 : Bᵀ.minorGcd ∣ 4 := by
      convert _root_.Matrix.minorGcd_dvd Bᵀ ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩ using 1
      rw [Matrix.det_unique]; rfl
    have hsub := dvd_sub h1 h0
    simpa using hsub
  have hdet : (Bᵀ * B).det = 25 := by
    rw [Matrix.det_unique]
    simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨B, hli, hgcd, fun z hBz hall ↦ ?_⟩
  have hz0 : z 0 ≠ 0 := fun h ↦ hBz (by ext i; simp [Matrix.mulVec, dotProduct, h])
  have h1 := hall 1
  have hv1 : (4 : ℝ) ≤ |((B *ᵥ z) 1 : ℝ)| := by
    have heq : (B *ᵥ z) 1 = 4 * z 0 := by simp [B, Matrix.mulVec, dotProduct]
    have hge : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    rw [heq, Int.cast_mul, Int.cast_ofNat, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
    linarith
  rw [hdet, hgcd, Int.cast_ofNat, Int.cast_one, div_one,
    show √(25 : ℝ) = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show (3 : ℝ) - 1 = 2 by norm_num, ← Real.sqrt_eq_rpow] at h1
  have hle : (4 : ℝ) ≤ √5 := hv1.trans h1
  have hsq : (4 : ℝ) ^ 2 ≤ (√5) ^ 2 := pow_le_pow_left₀ (by norm_num) hle 2
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### Claim 5.3 (`clm:shortvec`), Theorem 1.4 (`thm:andsymlb`), Theorem 1.2 (`thm:bhrushlb`),
    and Corollary 1 (`corr:symsep`) -/

/-- **Claim 5.3** (`clm:shortvec`, `sym_lb.tex:49`): there exists a universal constant `c > 0`
(explicitly `c = 64` in natural log) such that for all `n ≥ 4` and any
`d ≤ √(n / (c * log n))`, `ker M̂(n, d) ∩ ℤ^{n+1}` contains a vector `ψ̄` with `‖ψ̄‖_∞ = 1`
(meaning `max_i |ψ̄_i| = 1`) and `ψ̄_n = 1`. -/
public theorem exists_unit_linf_symNullVec :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 4 ≤ n → ∀ d : ℕ,
      (d : ℝ) ≤ √((n : ℝ) / (c * Real.log (n : ℝ))) →
      ∃ ψ : Fin (n + 1) → ℤ,
        symMatM n d *ᵥ (fun i ↦ (ψ i : ℝ)) = 0 ∧
        (∀ i : Fin (n + 1), |ψ i| ≤ 1) ∧
        ψ (Fin.last n) = 1 := by
  refine ⟨64, by norm_num, fun n hn d hd ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · let ψ : Fin (n + 1) → ℤ := fun i ↦
      if i = Fin.last n then 1 else if i = 0 then -1 else 0
    have h0_ne : (0 : Fin (n + 1)) ≠ Fin.last n := Fin.ne_of_val_ne (by simp; omega)
    refine ⟨ψ, ?_, ?_, by simp [ψ]⟩
    · ext j; fin_cases j
      change ∑ i : Fin (n + 1), (((i : ℕ).choose 0 : ℝ) * (ψ i : ℝ)) = 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [← Finset.add_sum_erase univ _ (mem_univ (Fin.last n)),
        ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨h0_ne, mem_univ 0⟩)]
      have hrest : ∑ i ∈ (univ.erase (Fin.last n)).erase 0, (ψ i : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have h1 : i ≠ 0 := (mem_erase.mp hi).1
          have h2 : i ≠ Fin.last n := (mem_erase.mp (mem_erase.mp hi).2).1
          simp [ψ, h1, h2]
      rw [hrest, add_zero]
      simp [ψ, h0_ne]
    · intro i
      by_cases h1 : i = Fin.last n
      · simp [ψ, h1]
      · by_cases h2 : i = 0
        · simp [ψ, h2, h0_ne]
        · simp [ψ, h1, h2]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_gt1 : 1 < Real.log (n : ℝ) := by
      have hexp1_lt4 : Real.exp 1 < 4 := by
        have hexp_half : Real.exp (1 / 2) < 2 := by
          have h := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
          have hprod : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
          nlinarith
        have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have he : Real.exp 1 < (n : ℝ) :=
        hexp1_lt4.trans_le (by exact_mod_cast hn)
      have hlg := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hlg
    have hd_sq : (d : ℝ) ^ 2 ≤ (n : ℝ) / (64 * Real.log (n : ℝ)) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have hd_le_half : 2 * (d : ℝ) ≤ (n : ℝ) := by
      have h1 : (d : ℝ) ^ 2 ≤ (n : ℝ) / 64 :=
        hd_sq.trans (div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by linarith))
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq_cmp : (2 * (d : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hd_lt : d < n := by
      have : (d : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    have hm1 : 1 ≤ n - d := by omega
    obtain ⟨z, hBz_ne, hsup⟩ :=
      bombieri_vaaler_colLattice hm1 (linearIndependent_col_symMatBInt ℚ hd_lt)
    set φ : Fin (n + 1) → ℤ := symMatBInt n d *ᵥ z
    have hφ_ker : symMatM n d *ᵥ (fun i ↦ (φ i : ℝ)) = 0 :=
      (mem_int_ker_symMatM_iff hd_lt φ).mpr ⟨z, rfl⟩
    have hdet_le := (det_symMatB_gram_le hd_pos hd_lt).2
    have hdet_eq : (((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ) =
        ((symMatB n d)ᵀ * symMatB n d).det := by
      have hmap : (symMatB n d)ᵀ * symMatB n d =
          ((symMatBInt n d)ᵀ * symMatBInt n d).map ((↑) : ℤ → ℝ) := by
        ext j k; simp [symMatB, Matrix.mul_apply]
      rw [hmap, det_map_intCast]
    have hdet_pos : (0 : ℝ) < (((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ) :=
      Int.cast_pos.mpr (PaperLib.Matrix.det_transpose_mul_self_pos
        (linearIndependent_col_symMatBInt ℚ hd_lt))
    have hexp_le : 32 * (d : ℝ) ^ 2 * Real.log (n : ℝ) / (2 * ((n - d : ℕ) : ℝ)) ≤ 1 / 2 := by
      have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnd_ge : (n : ℝ) / 2 ≤ ((n - d : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd_lt.le]; linarith
      rw [div_le_iff₀ (by positivity)]
      have hnum : 32 * (d : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
        have := (le_div_iff₀ (show 0 < 64 * Real.log (n : ℝ) by positivity)).mp hd_sq
        linarith
      linarith
    have hφ_le1 : ∀ i : Fin (n + 1), |φ i| ≤ 1 := by
      intro i
      have hlt2 : |(φ i : ℝ)| < 2 := by
        calc |(φ i : ℝ)|
            ≤ (√(((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ)) ^ (1 / ((n - d : ℕ) : ℝ)) := hsup i
          _ = (((symMatBInt n d)ᵀ * symMatBInt n d).det : ℝ) ^
                (1 / (2 * ((n - d : ℕ) : ℝ))) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdet_pos.le]; congr 1; field_simp
          _ ≤ ((2 : ℝ) ^ (32 * (d : ℝ) ^ 2 * Real.log (n : ℝ))) ^
                (1 / (2 * ((n - d : ℕ) : ℝ))) := by
              rw [hdet_eq]
              exact Real.rpow_le_rpow (hdet_eq ▸ hdet_pos.le) hdet_le (by positivity)
          _ = (2 : ℝ) ^ (32 * (d : ℝ) ^ 2 * Real.log (n : ℝ) / (2 * ((n - d : ℕ) : ℝ))) := by
              rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ < 2 := by
              rw [← Real.sqrt_eq_rpow]
              have : (√2) ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
              nlinarith [Real.sqrt_nonneg 2]
      have hint : |φ i| < 2 := by exact_mod_cast hlt2
      rw [abs_lt] at hint
      rw [abs_le]
      omega
    let supp : Finset (Fin (n + 1)) := univ.filter fun i ↦ φ i ≠ 0
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hBz_ne
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    let i₀ : Fin (n + 1) := supp.max' hsupp_ne
    have hi₀_ne : φ i₀ ≠ 0 := (mem_filter.mp (max'_mem supp hsupp_ne)).2
    have hi₀_max : ∀ i : Fin (n + 1), i₀ < i → (φ i : ℝ) = 0 := by
      intro i hi
      have hnot : i ∉ supp := fun hm ↦ not_lt_of_ge (le_max' supp i hm) hi
      have h0 : φ i = 0 := not_not.mp fun hne ↦ hnot (mem_filter.mpr ⟨mem_univ i, hne⟩)
      simp [h0]
    let φ' : Fin (n + 1) → ℤ := shiftVecInt φ i₀
    have hφ'_cast : (fun i ↦ (φ' i : ℝ)) = shiftVec (fun i ↦ (φ i : ℝ)) i₀ := by
      ext i; simp only [φ', shiftVecInt, shiftVec]; split_ifs <;> simp
    have hφ'_le1 : ∀ i : Fin (n + 1), |φ' i| ≤ 1 := by
      intro i; simp only [φ', shiftVecInt]; split_ifs with h
      · exact hφ_le1 _
      · simp
    have hφ'_last : φ' (Fin.last n) = φ i₀ := by simp [φ', shiftVecInt]
    have hpm : φ i₀ = 1 ∨ φ i₀ = -1 := by
      have hle := hφ_le1 i₀
      rw [abs_le] at hle
      omega
    have hφ'_ker : symMatM n d *ᵥ (fun i ↦ (φ' i : ℝ)) = 0 := by
      rw [hφ'_cast]
      exact (symMatM_mulVec_shiftVec hd_lt hφ_ker hi₀_max).1
    rcases hpm with h1 | hm1'
    · exact ⟨φ', hφ'_ker, hφ'_le1, hφ'_last.trans h1⟩
    · refine ⟨-φ', ?_, fun i ↦ by simpa using hφ'_le1 i, by simp [hφ'_last, hm1']⟩
      have : (fun i ↦ ((-φ') i : ℝ)) = -(fun i ↦ (φ' i : ℝ)) := by ext i; simp
      rw [this, Matrix.mulVec_neg, hφ'_ker, neg_zero]

/-- **Theorem 1.4** (`thm:andsymlb`, `intro.tex:174`, `sym_lb.tex:41`): any symmetric torus
polynomial that `(1 / (20 n))`-approximates `AND_n` has degree `Ω(√(n / log n))`. -/
public theorem symTdeg_andFn_omega :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * √((n : ℝ) / Real.log (n : ℝ)) ≤ (symTdeg (1 / (20 * (n : ℝ))) (andFn n) : ℝ) := by
  obtain ⟨C, hC_pos, hclaim⟩ := exists_unit_linf_symNullVec
  refine ⟨1 / √C, by positivity, 4, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set B : ℝ := √((n : ℝ) / (C * Real.log (n : ℝ)))
  have hB_eq : 1 / √C * √((n : ℝ) / Real.log (n : ℝ)) = B := by
    simp only [B]
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_div hn_pos.le, Real.sqrt_mul hC_pos.le]
    field_simp
  rw [hB_eq]
  let d : ℕ := ⌊B⌋₊
  have hd_le : (d : ℝ) ≤ B := Nat.floor_le (Real.sqrt_nonneg _)
  obtain ⟨ψ, hker, hlinf, hlast⟩ := hclaim n hn d hd_le
  have hl1 : l1Norm (fun i ↦ (ψ i : ℝ)) ≤ (n : ℝ) + 1 := by
    calc l1Norm (fun i ↦ (ψ i : ℝ))
        ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            dsimp only
            exact_mod_cast hlinf i
      _ = (n : ℝ) + 1 := by simp
  have hodd : Odd (∑ i : Fin (n + 1), ((andProfile n i).toNat : ℤ) * ψ i) := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [hlast]
    · intro i _ hne
      simp [andProfile_of_ne_last hne]
    · exact fun h ↦ absurd (mem_univ _) h
  have hl1_pos : 0 < l1Norm (fun i ↦ (ψ i : ℝ)) :=
    l1Norm_pos_of_ne_zero fun h0 ↦ by
      have : (ψ (Fin.last n) : ℝ) = 0 := congrFun h0 (Fin.last n)
      simp [hlast] at this
  have hε_lt : 1 / (20 * (n : ℝ)) < 1 / (2 * l1Norm (fun i ↦ (ψ i : ℝ))) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hd_lt : d + 1 ≤ symTdeg (1 / (20 * (n : ℝ))) (andFn n) := by
    rw [← ofWeightProfile_andProfile]
    exact lt_symTorusDegree_of_odd_int_ker hker hodd (by positivity) hε_lt
  have hlt_d1 : B < ((d + 1 : ℕ) : ℝ) := by
    simpa [d] using Nat.lt_floor_add_one B
  exact hlt_d1.le.trans (by exact_mod_cast hd_lt)

/-- Restricting a symmetric torus approximation of `MAJORITY_n` to `m = ⌈n / 2⌉` variables (by
setting the remaining `n - m` inputs to `0`) yields a symmetric torus approximation of `AND_m` of no
greater degree and the same error `ε`. -/
public theorem symTdeg_andFn_le_symTdeg_majorityFn {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    symTdeg ε (andFn ((n + 1) / 2)) ≤ symTdeg ε (majorityFn n) := by
  let m : ℕ := (n + 1) / 2
  have hm_le : m ≤ n := by omega
  obtain ⟨P, hdeg, hsym, Z, hZ⟩ :=
    exists_isSymTorusApprox_symTorusDegree hε (isSymmetric_majority (n := n))
  have hmem : evalBool P ∈ lowDegree ℝ (Fin n) (symTdeg ε (majorityFn n)) :=
    mem_lowDegree_iff_exists_mvPolynomial.mpr ⟨P, hdeg, rfl⟩
  obtain ⟨q, hq_deg, hq_ev⟩ := exists_natDegree_le_eval_eq_layerAverage hmem
  -- On every `a : BitString n`, `evalBool P a = q.eval (weight a)`.
  have hP_eq : ∀ a : BitString n, evalBool P a = q.eval (weight a : ℝ) := by
    intro a
    rw [hq_ev (weight a) (weight_le a), layerAverage, Finset.expect_eq_sum_div_card]
    have hsum : ∑ x ∈ univ.filter (fun x : BitString n ↦ weight x = weight a), evalBool P x =
        ∑ _x ∈ univ.filter (fun x : BitString n ↦ weight x = weight a), evalBool P a :=
      Finset.sum_congr rfl fun x hx ↦ evalBool_eq_of_isSymmetric hsym (mem_filter.mp hx).2
    have hne : (univ.filter fun x : BitString n ↦ weight x = weight a).Nonempty :=
      ⟨a, mem_filter.mpr ⟨mem_univ a, rfl⟩⟩
    have hc : ((#(univ.filter fun x : BitString n ↦ weight x = weight a) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hne.card_pos.ne'
    rw [hsum, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
  let Q : MvPolynomial (Fin m) ℝ := symPolyOfUnivariate m q
  refine symTorusDegree_le_of_isSymTorusApprox
    ((totalDegree_symPolyOfUnivariate_le m q).trans hq_deg)
    ⟨isSymmetric_symPolyOfUnivariate m q, ?_⟩
  let rep : ℕ → BitString n := fun i ↦
    if hi : i ≤ n then (exists_bitString_weight_eq hi).choose else fun _ ↦ false
  have hrep_w : ∀ i ≤ n, weight (rep i) = i := fun i hi ↦ by
    simp only [rep, hi, ↓reduceDIte]
    exact (exists_bitString_weight_eq hi).choose_spec
  refine ⟨fun x ↦ Z (rep (weight x)), fun x ↦ ?_⟩
  have hwx_m : weight x ≤ m := weight_le_length x
  have hwx_n : weight x ≤ n := hwx_m.trans hm_le
  have hmaj_eq : majorityFn n (rep (weight x)) = andFn m x := by
    rw [Bool.eq_iff_iff, majority_eq_true_iff, hrep_w (weight x) hwx_n, andFn_eq_true_iff_weight]
    omega
  have hQ_eq : evalBool Q x = evalBool P (rep (weight x)) := by
    rw [evalBool_symPolyOfUnivariate, hP_eq, hrep_w (weight x) hwx_n]
  rw [hQ_eq, ← hmaj_eq]
  exact hZ (rep (weight x))

/-- **Theorem 1.2** (`thm:bhrushlb`, `intro.tex:117`, Bhrushundi–Hosseini–Lovett–Rao 2019,
Corollary 23): any symmetric torus polynomial that `(1 / (20 n))`-approximates `MAJORITY_n` must
have degree `Ω(√(n / log n))`. -/
public theorem symTdeg_majorityFn_omega :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * √((n : ℝ) / Real.log (n : ℝ)) ≤ (symTdeg (1 / (20 * (n : ℝ))) (majorityFn n) : ℝ) := by
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := symTdeg_andFn_omega
  refine ⟨c₀ / 2, by positivity, max (2 * N₀) 8, fun n hn ↦ ?_⟩
  let m : ℕ := (n + 1) / 2
  have hm_ge : N₀ ≤ m := by omega
  have hm_le : m ≤ n := by omega
  have hm_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    exact_mod_cast (show n ≤ 2 * m by omega) |> fun h ↦ (by
      have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h
      linarith : (n : ℝ) / 2 ≤ (m : ℝ))
  have hm2 : 2 ≤ m := by omega
  have hε_le : 1 / (20 * (n : ℝ)) ≤ 1 / (20 * (m : ℝ)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le
    linarith
  have hanti : symTdeg (1 / (20 * (m : ℝ))) (andFn m) ≤ symTdeg (1 / (20 * (n : ℝ))) (andFn m) := by
    obtain ⟨P, hdeg, hsym, hP⟩ :=
      exists_isSymTorusApprox_symTorusDegree (ε := 1 / (20 * (n : ℝ)))
        (by positivity) (isSymmetric_andBool m)
    exact symTorusDegree_le_of_isSymTorusApprox hdeg ⟨hsym, hP.mono hε_le⟩
  have hred := symTdeg_andFn_le_symTdeg_majorityFn (show 1 ≤ n by omega)
    (show (0 : ℝ) ≤ 1 / (20 * (n : ℝ)) by positivity)
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm_le)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hsqrt_le : (1 / 2 : ℝ) * √((n : ℝ) / Real.log (n : ℝ)) ≤ √((m : ℝ) / Real.log (m : ℝ)) := by
    have h1 : (1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (m : ℝ) / Real.log (m : ℝ) := by
      calc (1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))
          ≤ ((n : ℝ) / 2) / Real.log (n : ℝ) := by
            have : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by
              have : 0 < Real.log (n : ℝ) := hlog_pos.trans_le hlog_le
              positivity
            rw [show ((n : ℝ) / 2) / Real.log (n : ℝ) =
              (1 / 2) * ((n : ℝ) / Real.log (n : ℝ)) by ring]
            linarith
        _ ≤ (m : ℝ) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hm_half (hlog_pos.trans_le hlog_le).le
        _ ≤ (m : ℝ) / Real.log (m : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
    calc (1 / 2 : ℝ) * √((n : ℝ) / Real.log (n : ℝ))
        = √((1 / 4 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ √((m : ℝ) / Real.log (m : ℝ)) := Real.sqrt_le_sqrt h1
  calc c₀ / 2 * √((n : ℝ) / Real.log (n : ℝ))
      = c₀ * ((1 / 2) * √((n : ℝ) / Real.log (n : ℝ))) := by ring
    _ ≤ c₀ * √((m : ℝ) / Real.log (m : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hc₀.le
    _ ≤ (symTdeg (1 / (20 * (m : ℝ))) (andFn m) : ℝ) := hN₀ m hm_ge
    _ ≤ (symTdeg (1 / (20 * (n : ℝ))) (majorityFn n) : ℝ) := by
        exact_mod_cast hanti.trans hred

/-- **Corollary 1** (`corr:symsep`, `sym_lb.tex:72`): symmetric torus polynomials are exponentially
weaker than asymmetric torus polynomials — for `AND_n` at error `ε = 1 / (20 n)`, asymmetric torus
degree is `O(log² n)` whereas symmetric torus degree is `Ω(√(n / log n))`, and in particular
`tdeg_{1/(20 n)}(AND_n) < symTdeg_{1/(20 n)}(AND_n)` for all sufficiently large `n`. -/
public theorem sym_vs_asym_torus_separation :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ n ≥ N₀,
      (tdeg (1 / (20 * (n : ℝ))) (andFn n) : ℝ) ≤ c₁ * (Real.log (n : ℝ)) ^ 2 ∧
      c₂ * √((n : ℝ) / Real.log (n : ℝ)) ≤ (symTdeg (1 / (20 * (n : ℝ))) (andFn n) : ℝ) ∧
      tdeg (1 / (20 * (n : ℝ))) (andFn n) < symTdeg (1 / (20 * (n : ℝ))) (andFn n) := by
  obtain ⟨c₂, hc₂, N₁, hN₁⟩ := symTdeg_andFn_omega
  let c₁ : ℝ := 10 * (4 / Real.log 2) ^ 2
  have hc₁ : 0 < c₁ := by positivity
  -- Since `(log n) ^ 5 / n → 0`, for large `n` we have `c₁ * (log n)^2 < c₂ * √(n / log n)`.
  have htend := Filter.Tendsto.comp
    (isLittleO_log_rpow_rpow_atTop (5 : ℝ) one_pos).tendsto_div_nhds_zero
    tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₂, hN₂⟩ := htend (c₂ ^ 2 / (c₁ ^ 2 + 1)) (by positivity)
  refine ⟨c₁, c₂, max (max N₁ N₂) 20, hc₁, hc₂, fun n hn ↦ ?_⟩
  have hn20 : 20 ≤ n := by omega
  have hn20_r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
  have hnN₁ : N₁ ≤ n := by omega
  have hnN₂ : N₂ ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε0 : (0 : ℝ) < 1 / (20 * (n : ℝ)) := by positivity
  have hε1 : 1 / (20 * (n : ℝ)) < 1 / 4 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hub : (tdeg (1 / (20 * (n : ℝ))) (andFn n) : ℝ) ≤ c₁ * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := tdeg_andFn_le_logb_sq (show 1 ≤ n by omega) hε0 hε1
    refine h1.trans ?_
    have hdiv : (n : ℝ) / (1 / (20 * (n : ℝ))) = 20 * (n : ℝ) ^ 2 := by field_simp
    have h20n2 : 20 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have hlogb : Real.logb 2 ((n : ℝ) / (1 / (20 * (n : ℝ)))) ≤
        (4 / Real.log 2) * Real.log (n : ℝ) := by
      rw [hdiv, Real.logb]
      have hlg : Real.log (20 * (n : ℝ) ^ 2) ≤ 3 * Real.log (n : ℝ) := by
        calc Real.log (20 * (n : ℝ) ^ 2)
            ≤ Real.log ((n : ℝ) ^ 3) := Real.log_le_log (by positivity) h20n2
          _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      calc Real.log (20 * (n : ℝ) ^ 2) / Real.log 2
          ≤ (3 * Real.log (n : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right hlg hlog2_pos.le
        _ ≤ (4 / Real.log 2) * Real.log (n : ℝ) := by
            have := div_pos hlog_pos hlog2_pos
            have h3 : (3 * Real.log (n : ℝ)) / Real.log 2 =
              3 * (Real.log (n : ℝ) / Real.log 2) := by ring
            have h4 : (4 / Real.log 2) * Real.log (n : ℝ) =
              4 * (Real.log (n : ℝ) / Real.log 2) := by ring
            linarith
    have hnn : 0 ≤ Real.logb 2 ((n : ℝ) / (1 / (20 * (n : ℝ)))) := by
      refine Real.logb_nonneg (by norm_num) ?_
      rw [hdiv]; nlinarith
    calc 10 * (Real.logb 2 ((n : ℝ) / (1 / (20 * (n : ℝ))))) ^ 2
        ≤ 10 * ((4 / Real.log 2) * Real.log (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlogb 2) (by norm_num)
      _ = c₁ * (Real.log (n : ℝ)) ^ 2 := by simp only [c₁]; ring
  have hlb := hN₁ n hnN₁
  have hstrict : c₁ * (Real.log (n : ℝ)) ^ 2 < c₂ * √((n : ℝ) / Real.log (n : ℝ)) := by
    have hsm := hN₂ n hnN₂
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, Real.rpow_one,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      abs_of_nonneg (show 0 ≤ Real.log (n : ℝ) ^ 5 / (n : ℝ) by positivity)] at hsm
    have hsq_lt : (c₁ * (Real.log (n : ℝ)) ^ 2) ^ 2 < (c₂ * √((n : ℝ) / Real.log (n : ℝ))) ^ 2 := by
      rw [mul_pow c₁, mul_pow c₂, Real.sq_sqrt (by positivity), ← mul_div_assoc,
        lt_div_iff₀ hlog_pos]
      have h5 : c₁ ^ 2 * (Real.log (n : ℝ) ^ 2) ^ 2 * Real.log (n : ℝ) =
          c₁ ^ 2 * Real.log (n : ℝ) ^ 5 := by ring
      rw [h5]
      have h1 := (div_lt_iff₀ hn_pos).mp hsm
      calc c₁ ^ 2 * Real.log (n : ℝ) ^ 5
          ≤ c₁ ^ 2 * (c₂ ^ 2 / (c₁ ^ 2 + 1) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1.le (sq_nonneg c₁)
        _ = (c₁ ^ 2 / (c₁ ^ 2 + 1)) * (c₂ ^ 2 * (n : ℝ)) := by ring
        _ < 1 * (c₂ ^ 2 * (n : ℝ)) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            rw [div_lt_one (by positivity)]; linarith
        _ = c₂ ^ 2 * (n : ℝ) := one_mul _
    nlinarith [show 0 ≤ c₁ * Real.log (n : ℝ) ^ 2 by positivity,
      show 0 ≤ c₂ * √((n : ℝ) / Real.log (n : ℝ)) by positivity]
  exact ⟨hub, hlb, by exact_mod_cast (hub.trans_lt (hstrict.trans_le hlb))⟩


end Papers.arxiv_2607_12346
