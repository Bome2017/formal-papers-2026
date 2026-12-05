module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Macias Marques, Chris McDaniel,
   Alexandra Seceleanu, "Corrigendum to "Higher Lorentzian polynomials,...in codimension two"
   [International Mathematics Research Notices, Volume 2025, Issue 13, July 2025,
   arXiv:2208.05653]", arXiv:2602.09976 (v1), https://arxiv.org/abs/2602.09976. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2602_09976.Basic
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.OfRowLens

import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Schur Polynomials, Littlewood–Richardson Expansions, and Toeplitz Minors

Formalization of Sections 3.1–3.2 (through Example 3.6) of `arXiv:2602.09976v1`, expressing
arbitrary $(r+1) \times (r+1)$ minors of the finite Toeplitz matrix $\phi^i_d(F)$ as nonnegative
integer linear combinations of maximal minors of $\phi^r_d(F)$ via skew Schur polynomials,
generalized Jacobi–Trudi determinants, surjectivity of complete homogeneous symmetric polynomials
over $\mathbb{C}$, and the Littlewood–Richardson rule.

## Main declarations

* `Papers.arxiv_2602_09976.skewSchurPoly_eq_sum_lr`,
  `Papers.arxiv_2602_09976.natCard_lrTableau_ne_zero_iff`: skew Littlewood–Richardson rule
* `Papers.arxiv_2602_09976.generalized_jacobi_trudi`,
  `Papers.arxiv_2602_09976.counterexample_fact_GJT_plus_p_sub_q`: generalized Jacobi–Trudi
  identity and counterexample to the sign typo $+p-q$ in the compiled source
* `Papers.arxiv_2602_09976.hsymm_surjective_of_isAlgClosed`,
  `Papers.arxiv_2602_09976.hsymm_surjective_complex`,
  `Papers.arxiv_2602_09976.exists_complex_hsymmInt_eq_normCoeff`: surjectivity of
  $(h_1, \dots, h_n)$ over algebraically closed fields and specialization to normalized coefficients
* `Papers.arxiv_2602_09976.partOfCols`, `Papers.arxiv_2602_09976.colsOfPart`,
  `Papers.arxiv_2602_09976.colsOfPartFin`, `Papers.arxiv_2602_09976.outerDiagram`,
  `Papers.arxiv_2602_09976.innerDiagram`,
  `Papers.arxiv_2602_09976.maxMinor_toeplitzMat_eq_schurPoly`,
  `Papers.arxiv_2602_09976.minor_toeplitzMat_eq_skewSchurPoly`: Toeplitz–Schur correspondence
* `Papers.arxiv_2602_09976.lrTableau_bounds`,
  `Papers.arxiv_2602_09976.minor_toeplitzMat_eq_sum_lr`,
  `Papers.arxiv_2602_09976.minor_toeplitzMat_eq_sum_lr_zero`: Littlewood–Richardson expansion
  of Toeplitz minors
* `Papers.arxiv_2602_09976.example_3_6`: explicit $3 \times 3$ Toeplitz minor expansion for
  $d = 9, a = 1, r = 2, i = 3$

## Source correspondence

* `arXiv:2602.09976v1` (`20260205LorentzianErratav12.tex`, Section 3 `\label{sec:Schur}`):
  - `\label{fact:LRRule}`, `\eqref{eq:LR}` -> `skewSchurPoly_eq_sum_lr`,
    `natCard_lrTableau_ne_zero_iff`
  - `\label{fact:GJT}` -> `generalized_jacobi_trudi`, `counterexample_fact_GJT_plus_p_sub_q`
  - `\label{lem:HSurj}`, `\eqref{eq:Surj}` -> `hsymm_surjective_of_isAlgClosed`,
    `hsymm_surjective_complex`, `exists_complex_hsymmInt_eq_normCoeff`
  - `\eqref{eq:DeltaK}`, `\eqref{eq:nu}`, `\eqref{eq:lambda0}`, `\eqref{eq:mu0}` ->
    `partOfCols`, `colsOfPart`, `outerDiagram`, `innerDiagram`,
    `maxMinor_toeplitzMat_eq_schurPoly`, `minor_toeplitzMat_eq_skewSchurPoly`
  - `\label{lem:LRr}`, `\eqref{eq:DeltaLR}` -> `lrTableau_bounds`,
    `minor_toeplitzMat_eq_sum_lr`, `minor_toeplitzMat_eq_sum_lr_zero`
  - Example 3.6 -> `example_3_6`

## Formalization Notes

* In `arXiv:2602.09976v1` (`20260205LorentzianErratav12.tex`, line 334),
  the generalized Jacobi–Trudi index is printed as $h_{\lambda_p - \mu_q + p - q}$ instead of
  $h_{\lambda_p - \mu_q - p + q}$ (the subsequent application on line 382 uses the intended sign
  $+ q - p$). The discrepancy is witnessed by `counterexample_fact_GJT_plus_p_sub_q` on
  $\mu = (1, 0) \subset \lambda = (2, 1)$ in $2$ variables, and `generalized_jacobi_trudi`
  establishes the corrected identity.
-/

public section

namespace Papers.arxiv_2602_09976

open Finset MvPolynomial Matrix

/-! ### 1. Littlewood–Richardson Rule, Jacobi–Trudi, and Complete Symmetric Surjectivity -/

/-- The skew Littlewood–Richardson rule: for nested Young diagrams `inner ≤ outer` and any
commutative semiring `R`, the skew Schur polynomial `s_{outer / inner}` expands in Schur
polynomials with coefficients equal to the number of Littlewood–Richardson tableaux of shape
`outer / inner` and content `ν`. -/
theorem skewSchurPoly_eq_sum_lr {R : Type*} [CommSemiring R] {inner outer : YoungDiagram}
    (h : inner ≤ outer) (n : ℕ) :
    TauCeti.skewSchurPoly n R inner outer =
      ∑ ν : (outer.card - inner.card).Partition,
        (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν)) : R) •
          TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition ν) :=
  TauCeti.skewSchurPoly_eq_sum_natCard_lrTableau_smul_diagramSchurPoly h n

/-- A Littlewood–Richardson coefficient is nonzero if and only if there exists a
Littlewood–Richardson tableau of the corresponding skew shape and content. -/
theorem natCard_lrTableau_ne_zero_iff (inner outer ν : YoungDiagram) :
    Nat.card (TauCeti.LRTableau inner outer ν) ≠ 0 ↔
      Nonempty (TauCeti.LRTableau inner outer ν) := by
  rw [← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- The generalized Jacobi–Trudi identity: for Young diagrams `inner` and `outer` with at most `r`
rows, the skew Schur polynomial `s_{outer / inner}` equals the determinant of
`(h_{outer_p - inner_q - p + q})_{0 ≤ p, q < r}`. -/
theorem generalized_jacobi_trudi (N : ℕ) (R : Type*) [CommRing R]
    (inner outer : YoungDiagram) {r : ℕ} (hinner : inner.colLen 0 ≤ r)
    (houter : outer.colLen 0 ≤ r) :
    TauCeti.skewSchurPoly N R inner outer =
      (Matrix.of fun p q : Fin r ↦
        TauCeti.hsymmInt (Fin N) R
          ((outer.rowLen p : ℤ) - (inner.rowLen q : ℤ) - (p : ℕ) + (q : ℕ))).det := by
  rw [TauCeti.skewSchurPoly_eq_det_hsymmInt N R inner outer hinner houter]
  exact congrArg Matrix.det (Matrix.ext fun p q ↦ congrArg (TauCeti.hsymmInt (Fin N) R) (by ring))

/-- Counterexample showing that replacing `- p + q` with `+ p - q` in the generalized
Jacobi–Trudi determinant fails for `μ = (1, 0) ⊂ λ = (2, 1)` in `2` variables over `ℝ`: all four
matrix entries become `h_1`, so the determinant vanishes identically, whereas
`s_{(2,1)/(1)} ≠ 0`. -/
theorem counterexample_fact_GJT_plus_p_sub_q :
    let inner := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)
    let outer := YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
    inner ≤ outer ∧ inner.colLen 0 ≤ 2 ∧ outer.colLen 0 ≤ 2 ∧
      TauCeti.skewSchurPoly 2 ℝ inner outer ≠
        (Matrix.of fun p q : Fin 2 ↦
          TauCeti.hsymmInt (Fin 2) ℝ
            ((outer.rowLen p : ℤ) - (inner.rowLen q : ℤ) + (p : ℕ) - (q : ℕ))).det := by
  dsimp only
  have hinner : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)).colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts]; simp
  have houter :
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition,
      TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  refine ⟨TauCeti.ofPartition_ones_one_le_singletonSecondRow_one, hinner, houter, ?_⟩
  have hrow_i0 : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)).rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition]; simp
  have hrow_i1 : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)).rowLen 1 = 0 := by
    rw [YoungDiagram.rowLen_ofPartition]; simp
  have hrow_o0 :
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition,
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have hrow_o1 :
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).rowLen 1 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition,
      TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; rfl
  have hdet_zero :
      (Matrix.of fun p q : Fin 2 ↦
        TauCeti.hsymmInt (Fin 2) ℝ
          (((YoungDiagram.ofPartition
                (TauCeti.Nat.Partition.singletonSecondRow 1)).rowLen p : ℤ) -
            ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1)).rowLen q : ℤ) +
            (p : ℕ) - (q : ℕ))).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hrow_i0, hrow_i1, hrow_o0, hrow_o1]
    have h00 : ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 1 := by omega
    have h01 : ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 1 := by omega
    have h10 : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 1 := by omega
    have h11 : ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 1 := by omega
    rw [h00, h01, h10, h11, sub_self]
  rw [hdet_zero]
  exact TauCeti.skewSchurPoly_ones_one_singletonSecondRow_one_ne_zero (by omega)

/-- Over any algebraically closed field `K`, the polynomial map sending `z : Fin n → K` to the
first `n` complete homogeneous symmetric polynomials `(h_1(z), …, h_n(z))` is surjective. -/
theorem hsymm_surjective_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ) :
    Function.Surjective (fun z : Fin n → K ↦ fun k : Fin n ↦
      MvPolynomial.eval z (MvPolynomial.hsymm (Fin n) K (k.1 + 1))) := by
  intro b
  let B : PowerSeries K :=
    PowerSeries.mk fun k ↦
      if hk0 : k = 0 then 1 else if h : k ≤ n then b ⟨k - 1, by omega⟩ else 0
  have hB0 : PowerSeries.constantCoeff B = 1 := by simp [B]
  let A : PowerSeries K := PowerSeries.invOfUnit B 1
  have hAB : A * B = 1 := PowerSeries.invOfUnit_mul B 1 (by simpa using hB0)
  have hA0 : PowerSeries.coeff 0 A = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [A]
  let P : Polynomial K :=
    Polynomial.X ^ n +
      ∑ k : Fin n, Polynomial.C (PowerSeries.coeff (k.1 + 1) A) * Polynomial.X ^ (n - 1 - k.1)
  have hsum_coeff : ∀ (f : Fin n → Polynomial K) (m : ℕ),
      (∑ k : Fin n, f k).coeff m = ∑ k : Fin n, (f k).coeff m := fun f m ↦ by
    simp [← Polynomial.lcoeff_apply]
  have hP_coeff_gt : ∀ m, n < m → P.coeff m = 0 := by
    intro m hm
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hm),
      zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hP_coeff_le : ∀ m ≤ n, P.coeff m = PowerSeries.coeff (n - m) A := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte, hsum_coeff,
        Polynomial.coeff_C_mul_X_pow, Nat.sub_self, hA0]
      rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
    · simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hlt), zero_add, hsum_coeff,
        Polynomial.coeff_C_mul_X_pow]
      let k₀ : Fin n := ⟨n - 1 - m, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have h1 : m = n - 1 - k₀.1 := by simp only [k₀]; omega
        have h2 : k₀.1 + 1 = n - m := by simp only [k₀]; omega
        simp [h1, h2]
      · intro k _ hkne
        refine ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext ?_) hkne
        simp only [k₀]
        omega
      · intro h; exact absurd (Finset.mem_univ k₀) h
  have hP_deg : P.natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP_coeff_gt) ?_
    rw [hP_coeff_le n le_rfl, Nat.sub_self, hA0]
    exact one_ne_zero
  have hP_lc : P.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hP_deg, hP_coeff_le n le_rfl, Nat.sub_self, hA0]
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard_roots : P.roots.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, hP_deg]
  have hesymm : ∀ j ≤ n, (-1 : K) ^ j * P.roots.esymm j = PowerSeries.coeff j A := by
    intro j hj
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hsplit (k := n - j)
      (by rw [hP_deg]; exact Nat.sub_le n j)
    rw [hP_deg, hP_lc, one_mul, Nat.sub_sub_self hj, hP_coeff_le (n - j) (Nat.sub_le n j),
      Nat.sub_sub_self hj] at hvieta
    exact hvieta.symm
  have hhsymm : ∀ k ≤ n, PaperLib.Multiset.hsymm P.roots k = PowerSeries.coeff k B := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [B, PaperLib.Multiset.hsymm_zero_degree]
      · have hconv := PaperLib.Multiset.sum_range_neg_one_pow_mul_esymm_mul_hsymm P.roots hpos
        have hprod := congrArg (PowerSeries.coeff k) hAB
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hpos),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hprod
        rw [Finset.sum_range_succ'] at hconv hprod
        simp only [pow_zero, Multiset.esymm_zero, one_mul, Nat.sub_zero, hA0] at hconv hprod
        have htail :
            ∑ j ∈ Finset.range k,
                (-1 : K) ^ (j + 1) * P.roots.esymm (j + 1) *
                  PaperLib.Multiset.hsymm P.roots (k - (j + 1)) =
              ∑ j ∈ Finset.range k,
                PowerSeries.coeff (j + 1) A * PowerSeries.coeff (k - (j + 1)) B := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [hesymm (j + 1) (by omega), ih (k - (j + 1)) (by omega) (by omega)]
        rw [htail] at hconv
        exact add_left_cancel (hconv.trans hprod.symm)
  let L : List K := P.roots.toList
  have hL_len : L.length = n := by rw [Multiset.length_toList, hcard_roots]
  let z : Fin n → K := fun i ↦ L.get (i.cast hL_len.symm)
  have hmap : Finset.univ.val.map z = P.roots := by
    have hofFn : List.ofFn z = L := by
      refine List.ext_get (by rw [List.length_ofFn, hL_len]) fun i h1 h2 ↦ ?_
      simp [z]
    rw [← Multiset.coe_toList P.roots]
    change Finset.univ.val.map z = (L : Multiset K)
    rw [← hofFn]
    change ((List.finRange n : List (Fin n)) : Multiset (Fin n)).map z = (List.ofFn z : Multiset K)
    rw [Multiset.map_coe, List.ofFn_eq_map]
  refine ⟨z, funext fun k ↦ ?_⟩
  dsimp only
  rw [PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm, hmap, hhsymm (k.1 + 1) (by omega)]
  have hne : k.1 + 1 ≠ 0 := Nat.succ_ne_zero k.1
  have hle : k.1 + 1 ≤ n := k.2
  simp only [B, PowerSeries.coeff_mk, hne, ↓reduceDIte, hle, Nat.add_sub_cancel, Fin.eta]

/-- Surjectivity of the complete homogeneous symmetric polynomial map `(h_1, …, h_n) : ℂⁿ → ℂⁿ`. -/
theorem hsymm_surjective_complex (n : ℕ) :
    Function.Surjective (fun z : Fin n → ℂ ↦ fun k : Fin n ↦
      MvPolynomial.eval z (MvPolynomial.hsymm (Fin n) ℂ (k.1 + 1))) :=
  hsymm_surjective_of_isAlgClosed n

/-- Given a bivariate form `F` whose normalized coefficients vanish below index `a ≤ d` and are
nonzero at `a`, there exists `z : Fin (d - a) → ℂ` realizing all normalized coefficients
`c_b = c_a · h_{b - a}(z)` for `0 ≤ b ≤ d`. -/
theorem exists_complex_hsymmInt_eq_normCoeff {d a : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (ha : a ≤ d) (hca : normCoeffNat d F a ≠ 0) (hvan : ∀ k < a, normCoeffNat d F k = 0) :
    ∃ z : Fin (d - a) → ℂ, ∀ b ≤ d,
      (normCoeffNat d F b : ℂ) =
        (normCoeffNat d F a : ℂ) *
          MvPolynomial.eval z (TauCeti.hsymmInt (Fin (d - a)) ℂ ((b : ℤ) - a)) := by
  obtain ⟨z, hz⟩ := hsymm_surjective_complex (d - a)
    (fun k : Fin (d - a) ↦ (normCoeffNat d F (a + k.1 + 1) : ℂ) / (normCoeffNat d F a : ℂ))
  refine ⟨z, fun b hb ↦ ?_⟩
  by_cases hba : b < a
  · rw [hvan b hba, Complex.ofReal_zero, TauCeti.hsymmInt_of_neg (by omega), map_zero, mul_zero]
  · rcases eq_or_lt_of_le (Nat.not_lt.mp hba) with rfl | hlt
    · rw [sub_self, TauCeti.hsymmInt_zero, map_one, mul_one]
    · let k : Fin (d - a) := ⟨b - a - 1, by omega⟩
      have hsub : ((b : ℤ) - a) = ((k.1 + 1 : ℕ) : ℤ) := by simp only [k]; omega
      have hidx : a + k.1 + 1 = b := by simp only [k]; omega
      have hzk := congrFun hz k
      simp only [hidx] at hzk
      rw [hsub, TauCeti.hsymmInt_natCast, hzk]
      have hcaC : (normCoeffNat d F a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hca
      exact (mul_div_cancel₀ _ hcaC).symm

/-! ### 2. Index–Partition Correspondences and Toeplitz–Schur Identities -/

/-- Monotonicity increment bound for a strictly increasing function `f : Fin n → ℕ`. -/
theorem strictMono_add_le {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    {u v : Fin n} (huv : u ≤ v) : f u + (v.1 - u.1) ≤ f v := by
  obtain ⟨m, hm⟩ : ∃ m, v.1 = u.1 + m := ⟨v.1 - u.1, by omega⟩
  have hm' : v.1 - u.1 = m := by omega
  rw [hm']
  induction m generalizing v with
  | zero =>
    have heq : v = u := Fin.ext (by omega)
    subst heq; simp
  | succ m ih =>
    let w : Fin n := ⟨u.1 + m, by omega⟩
    have hw : f u + m ≤ f w := ih (by change u.1 ≤ u.1 + m; omega) rfl (by simp [w])
    have hlt : w < v := by change u.1 + m < v.1; omega
    have hfw : f w < f v := hf hlt
    omega

/-- Any strictly increasing function `f : Fin n → ℕ` satisfies `u ≤ f u`. -/
theorem strictMono_le_apply {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) (u : Fin n) :
    u.1 ≤ f u := by
  let z : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) u.2⟩
  have h := strictMono_add_le hf (u := z) (v := u) (Nat.zero_le _)
  simp only [z, Nat.sub_zero] at h
  omega

/-- For a strictly increasing function `f : Fin n → ℕ`, the shifted sequence `u ↦ f u - u` is
monotone. -/
theorem strictMono_sub_mono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    Monotone (fun u : Fin n ↦ f u - u.1) := by
  intro u v huv
  dsimp only
  have h1 := strictMono_add_le hf huv
  have h2 := strictMono_le_apply hf u
  omega

/-- Upper bound `f u - u ≤ f (Fin.last r) - r` for a strictly increasing `f : Fin (r + 1) → ℕ`. -/
theorem strictMono_sub_le_last {r : ℕ} {f : Fin (r + 1) → ℕ} (hf : StrictMono f)
    (u : Fin (r + 1)) : f u - u.1 ≤ f (Fin.last r) - r :=
  strictMono_sub_mono hf (Fin.le_last u)

private lemma rowLen_ofRowLensFin_dite {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) (p : Fin n) :
    (if h : Antitone f then YoungDiagram.ofRowLensFin f h else ⊥).rowLen p = f p := by
  simp [hf]

private lemma rowLen_ofRowLensFin_dite_eq_zero {n : ℕ} (f : Fin n → ℕ) {p : ℕ} (hp : n ≤ p) :
    (if h : Antitone f then YoungDiagram.ofRowLensFin f h else ⊥).rowLen p = 0 := by
  split_ifs with h
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f h hp
  · exact YoungDiagram.rowLen_bot p

private lemma colLen_zero_ofRowLensFin_dite_le {n : ℕ} (f : Fin n → ℕ) :
    (if h : Antitone f then YoungDiagram.ofRowLensFin f h else ⊥).colLen 0 ≤ n := by
  split_ifs with h
  · exact YoungDiagram.colLen_zero_ofRowLensFin_le f h
  · simp

/-- The Young diagram `ν` associated with an `(r + 1)`-tuple of column indices `K` and shift `a`,
with row lengths `ν_p = (K (r - p) - (r - p)) + (r - a)` for `0 ≤ p ≤ r`. -/
def partOfCols (a r : ℕ) (K : Fin (r + 1) → ℕ) : YoungDiagram :=
  if h : Antitone (fun p : Fin (r + 1) ↦ (K p.rev - p.rev.1) + (r - a)) then
    YoungDiagram.ofRowLensFin (fun p : Fin (r + 1) ↦ (K p.rev - p.rev.1) + (r - a)) h
  else ⊥

theorem partOfCols_def (a r : ℕ) (K : Fin (r + 1) → ℕ) :
    partOfCols a r K =
      if h : Antitone (fun p : Fin (r + 1) ↦ (K p.rev - p.rev.1) + (r - a)) then
        YoungDiagram.ofRowLensFin (fun p : Fin (r + 1) ↦ (K p.rev - p.rev.1) + (r - a)) h
      else ⊥ := by rfl

theorem rowLen_partOfCols {a r : ℕ} {K : Fin (r + 1) → ℕ} (hK : StrictMono K)
    (p : Fin (r + 1)) :
    (partOfCols a r K).rowLen p = (K p.rev - p.rev.1) + (r - a) := by
  rw [partOfCols_def]
  refine rowLen_ofRowLensFin_dite (fun p₁ p₂ h ↦ ?_) p
  exact Nat.add_le_add_right (strictMono_sub_mono hK (Fin.rev_le_rev.mpr h)) (r - a)

theorem rowLen_partOfCols_eq_zero (a r : ℕ) (K : Fin (r + 1) → ℕ) {p : ℕ} (hp : r + 1 ≤ p) :
    (partOfCols a r K).rowLen p = 0 :=
  rowLen_ofRowLensFin_dite_eq_zero _ hp

theorem colLen_zero_partOfCols_le (a r : ℕ) (K : Fin (r + 1) → ℕ) :
    (partOfCols a r K).colLen 0 ≤ r + 1 :=
  colLen_zero_ofRowLensFin_dite_le _

/-- The column index sequence `K(ν)` associated with a Young diagram `ν` and shift `a`, given by
`k_q = ν_{r - q} - (r - a) + q` for `0 ≤ q ≤ r`. -/
def colsOfPart (a r : ℕ) (ν : YoungDiagram) (q : Fin (r + 1)) : ℕ :=
  ν.rowLen q.rev.1 - (r - a) + q.1

theorem colsOfPart_def (a r : ℕ) (ν : YoungDiagram) (q : Fin (r + 1)) :
    colsOfPart a r ν q = ν.rowLen q.rev.1 - (r - a) + q.1 := by rfl

/-- Bounded `Fin (d - r + 1)`-valued version of `colsOfPart`, truncating out-of-range values at
`d - r`. -/
def colsOfPartFin (d a r : ℕ) (ν : YoungDiagram) (q : Fin (r + 1)) : Fin (d - r + 1) :=
  ⟨min (colsOfPart a r ν q) (d - r), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem colsOfPartFin_def (d a r : ℕ) (ν : YoungDiagram) (q : Fin (r + 1)) :
    colsOfPartFin d a r ν q =
      ⟨min (colsOfPart a r ν q) (d - r), Nat.lt_succ_of_le (min_le_right _ _)⟩ := by rfl

theorem colsOfPartFin_val_of_le {d a r : ℕ} {ν : YoungDiagram} {q : Fin (r + 1)}
    (h : colsOfPart a r ν q ≤ d - r) : (colsOfPartFin d a r ν q).1 = colsOfPart a r ν q :=
  min_eq_left h

theorem strictMono_colsOfPart {a r : ℕ} {ν : YoungDiagram} (hlow : r - a ≤ ν.rowLen r) :
    StrictMono (colsOfPart a r ν) := by
  intro q₁ q₂ hlt
  simp only [colsOfPart_def]
  have hrev : q₂.rev.1 ≤ q₁.rev.1 := by
    simp only [Fin.val_rev]
    have := q₁.2; have := q₂.2; have : q₁.1 < q₂.1 := hlt; omega
  have hrow : ν.rowLen q₁.rev.1 ≤ ν.rowLen q₂.rev.1 := ν.rowLen_anti _ _ hrev
  have hlt' : q₁.1 < q₂.1 := hlt
  have hge : r - a ≤ ν.rowLen q₁.rev.1 :=
    hlow.trans (ν.rowLen_anti _ _ (by simp [Fin.val_rev]))
  omega

theorem colsOfPart_le {d a r : ℕ} {ν : YoungDiagram} (ha : a ≤ r) (hr : 2 * r ≤ d)
    (hup : ν.rowLen 0 ≤ d - r - a) (q : Fin (r + 1)) :
    colsOfPart a r ν q ≤ d - r := by
  simp only [colsOfPart_def]
  have hrow : ν.rowLen q.rev.1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 _ (Nat.zero_le _)
  have hq := q.2
  omega

theorem colsOfPart_partOfCols {a r : ℕ} {K : Fin (r + 1) → ℕ} (hK : StrictMono K) :
    colsOfPart a r (partOfCols a r K) = K := by
  funext q
  rw [colsOfPart_def, rowLen_partOfCols hK q.rev, Fin.rev_rev, Nat.add_sub_cancel]
  have hle := strictMono_le_apply hK q
  omega

theorem partOfCols_colsOfPart {a r : ℕ} {ν : YoungDiagram} (hcol : ν.colLen 0 ≤ r + 1)
    (hlow : r - a ≤ ν.rowLen r) :
    partOfCols a r (colsOfPart a r ν) = ν := by
  refine YoungDiagram.rowLen_injective (funext fun p ↦ ?_)
  by_cases hp : p < r + 1
  · let pf : Fin (r + 1) := ⟨p, hp⟩
    change (partOfCols a r (colsOfPart a r ν)).rowLen pf.1 = ν.rowLen pf.1
    rw [rowLen_partOfCols (strictMono_colsOfPart hlow) pf, colsOfPart_def, Fin.rev_rev,
      Nat.add_sub_cancel]
    have hge : r - a ≤ ν.rowLen pf.1 := hlow.trans (ν.rowLen_anti _ _ (by omega))
    omega
  · rw [rowLen_partOfCols_eq_zero _ _ _ (Nat.not_lt.mp hp),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.not_lt.mp hp))]

/-- The outer Young diagram `λ` associated with row indices `I` and column indices `J` of
`ϕ^i_d(F)`, with row lengths `λ_p = (J r - r) + i - (I p - p)` for `0 ≤ p ≤ r`. -/
def outerDiagram (i r : ℕ) (I J : Fin (r + 1) → ℕ) : YoungDiagram :=
  if h : Antitone (fun p : Fin (r + 1) ↦ (J (Fin.last r) - r) + i - (I p - p.1)) then
    YoungDiagram.ofRowLensFin
      (fun p : Fin (r + 1) ↦ (J (Fin.last r) - r) + i - (I p - p.1)) h
  else ⊥

theorem outerDiagram_def (i r : ℕ) (I J : Fin (r + 1) → ℕ) :
    outerDiagram i r I J =
      if h : Antitone (fun p : Fin (r + 1) ↦ (J (Fin.last r) - r) + i - (I p - p.1)) then
        YoungDiagram.ofRowLensFin
          (fun p : Fin (r + 1) ↦ (J (Fin.last r) - r) + i - (I p - p.1)) h
      else ⊥ := by rfl

theorem rowLen_outerDiagram {i r : ℕ} {I J : Fin (r + 1) → ℕ} (hI : StrictMono I)
    (p : Fin (r + 1)) :
    (outerDiagram i r I J).rowLen p = (J (Fin.last r) - r) + i - (I p - p.1) := by
  rw [outerDiagram_def]
  refine rowLen_ofRowLensFin_dite (fun p₁ p₂ h ↦ ?_) p
  exact Nat.sub_le_sub_left (strictMono_sub_mono hI h) _

theorem rowLen_outerDiagram_eq_zero (i r : ℕ) (I J : Fin (r + 1) → ℕ) {p : ℕ} (hp : r + 1 ≤ p) :
    (outerDiagram i r I J).rowLen p = 0 :=
  rowLen_ofRowLensFin_dite_eq_zero _ hp

theorem colLen_zero_outerDiagram_le (i r : ℕ) (I J : Fin (r + 1) → ℕ) :
    (outerDiagram i r I J).colLen 0 ≤ r + 1 :=
  colLen_zero_ofRowLensFin_dite_le _

/-- The shifted inner Young diagram `μ + a` associated with column indices `J` and shift `a`,
with row lengths `(μ + a)_q = (J r - r) - (J q - q) + a` for `0 ≤ q ≤ r`. -/
def innerDiagram (a r : ℕ) (J : Fin (r + 1) → ℕ) : YoungDiagram :=
  if h : Antitone (fun q : Fin (r + 1) ↦ (J (Fin.last r) - r) - (J q - q.1) + a) then
    YoungDiagram.ofRowLensFin
      (fun q : Fin (r + 1) ↦ (J (Fin.last r) - r) - (J q - q.1) + a) h
  else ⊥

theorem innerDiagram_def (a r : ℕ) (J : Fin (r + 1) → ℕ) :
    innerDiagram a r J =
      if h : Antitone (fun q : Fin (r + 1) ↦ (J (Fin.last r) - r) - (J q - q.1) + a) then
        YoungDiagram.ofRowLensFin
          (fun q : Fin (r + 1) ↦ (J (Fin.last r) - r) - (J q - q.1) + a) h
      else ⊥ := by rfl

theorem rowLen_innerDiagram {a r : ℕ} {J : Fin (r + 1) → ℕ} (hJ : StrictMono J)
    (q : Fin (r + 1)) :
    (innerDiagram a r J).rowLen q = (J (Fin.last r) - r) - (J q - q.1) + a := by
  rw [innerDiagram_def]
  refine rowLen_ofRowLensFin_dite (fun q₁ q₂ h ↦ ?_) q
  exact Nat.add_le_add_right (Nat.sub_le_sub_left (strictMono_sub_mono hJ h) _) a

theorem rowLen_innerDiagram_eq_zero (a r : ℕ) (J : Fin (r + 1) → ℕ) {q : ℕ} (hq : r + 1 ≤ q) :
    (innerDiagram a r J).rowLen q = 0 :=
  rowLen_ofRowLensFin_dite_eq_zero _ hq

theorem colLen_zero_innerDiagram_le (a r : ℕ) (J : Fin (r + 1) → ℕ) :
    (innerDiagram a r J).colLen 0 ≤ r + 1 :=
  colLen_zero_ofRowLensFin_dite_le _

/-- Containment `innerDiagram a r J ≤ outerDiagram i r I J` and the full-column width bound
`(outerDiagram i r I J).rowLen p ≥ (innerDiagram a r J).rowLen 0 + (r - a)`. -/
theorem innerDiagram_rowLen_zero_add_le_outerDiagram {a r i : ℕ} {I J : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hI : StrictMono I) (hI_le : I (Fin.last r) ≤ i)
    (hJ : StrictMono J) (p : Fin (r + 1)) :
    (innerDiagram a r J).rowLen 0 + (r - a) ≤ (outerDiagram i r I J).rowLen p := by
  have h0 := rowLen_innerDiagram (a := a) hJ 0
  simp only [Fin.val_zero, Nat.sub_zero] at h0
  rw [h0, rowLen_outerDiagram hI p]
  have hIp := strictMono_sub_le_last hI p
  omega

theorem innerDiagram_le_outerDiagram {a r i : ℕ} {I J : Fin (r + 1) → ℕ}
    (ha : a ≤ r) (hr : r ≤ i) (hI : StrictMono I) (hI_le : I (Fin.last r) ≤ i)
    (hJ : StrictMono J) :
    innerDiagram a r J ≤ outerDiagram i r I J := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro p
  by_cases hp : p < r + 1
  · let pf : Fin (r + 1) := ⟨p, hp⟩
    calc
      (innerDiagram a r J).rowLen p ≤ (innerDiagram a r J).rowLen 0 :=
        (innerDiagram a r J).rowLen_anti 0 p (Nat.zero_le p)
      _ ≤ (innerDiagram a r J).rowLen 0 + (r - a) := Nat.le_add_right _ _
      _ ≤ (outerDiagram i r I J).rowLen pf.1 :=
        innerDiagram_rowLen_zero_add_le_outerDiagram ha hr hI hI_le hJ pf
  · rw [rowLen_innerDiagram_eq_zero a r J (Nat.not_lt.mp hp)]
    exact Nat.zero_le _

/-- The anti-transpose `(A_{p, q}) ↦ (A_{q.rev, p.rev})` preserves determinants. -/
private lemma det_antiTranspose {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (Matrix.of fun p q : Fin n ↦ A q.rev p.rev).det = A.det := by
  have hmat : (Matrix.of fun p q : Fin n ↦ A q.rev p.rev) =
      A.transpose.submatrix Fin.revPerm Fin.revPerm := by
    ext p q; rfl
  rw [hmat, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- Maximal Toeplitz minors equal scaled Schur polynomials: if `z : Fin (d - a) → ℂ` satisfies
`c_b = c_a · h_{b - a}(z)` for all `b ≤ d`, then
`Δ_K(ϕ^r_d(F)) = c_a^{r+1} · s_{partOfCols a r K}(z)`. -/
theorem maxMinor_toeplitzMat_eq_schurPoly {d a r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (ha : a ≤ r) (hr : r ≤ d) {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K)
    {z : Fin (d - a) → ℂ}
    (hz : ∀ b ≤ d, (normCoeffNat d F b : ℂ) =
      (normCoeffNat d F a : ℂ) *
        MvPolynomial.eval z (TauCeti.hsymmInt (Fin (d - a)) ℂ ((b : ℤ) - a))) :
    ((maxMinor (toeplitzMat d r F) K : ℝ) : ℂ) =
      (normCoeffNat d F a : ℂ) ^ (r + 1) *
        MvPolynomial.eval z
          (TauCeti.diagramSchurPoly (d - a) ℂ (partOfCols a r (fun q ↦ (K q).1))) := by
  let Kf : Fin (r + 1) → ℕ := fun q ↦ (K q).1
  have hKf : StrictMono Kf := fun _ _ h ↦ hK h
  let ν := partOfCols a r Kf
  rw [maxMinor_def]
  change (algebraMap ℝ ℂ) ((toeplitzMat d r F).submatrix id K).det = _
  rw [RingHom.map_det]
  change (Matrix.of fun p q : Fin (r + 1) ↦ (toeplitzMat d r F p (K q) : ℂ)).det = _
  rw [← det_antiTranspose]
  have hmat :
      (Matrix.of fun p q : Fin (r + 1) ↦
          (Matrix.of fun u v : Fin (r + 1) ↦ (toeplitzMat d r F u (K v) : ℂ)) q.rev p.rev) =
        (normCoeffNat d F a : ℂ) •
          (Matrix.of fun p q : Fin (r + 1) ↦
            MvPolynomial.eval z
              (TauCeti.hsymmInt (Fin (d - a)) ℂ ((ν.rowLen p : ℤ) - (p.1 : ℕ) + (q.1 : ℕ)))) := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, toeplitzMat_apply]
    have hb_le : r + (K p.rev).1 - q.rev.1 ≤ d := by
      have h1 := (K p.rev).2
      have h2 := q.rev.2
      omega
    rw [hz _ hb_le]
    congr 3
    dsimp only [ν]
    rw [rowLen_partOfCols hKf p]
    have hKge := strictMono_le_apply hKf p.rev
    dsimp only [Kf] at hKge ⊢
    have hp : p.1 ≤ r := Nat.lt_succ_iff.mp p.2
    have hq : q.1 ≤ r := Nat.lt_succ_iff.mp q.2
    have hprev : p.rev.1 = r - p.1 := by simp [Fin.val_rev]
    have hqrev : q.rev.1 = r - q.1 := by simp [Fin.val_rev]
    rw [hprev, hqrev]
    rw [hprev] at hKge
    have h1 : r - q.1 ≤ r + (K p.rev).1 := by omega
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_sub hq, Nat.cast_add, Nat.cast_sub hKge,
      Nat.cast_sub hp, Nat.cast_sub ha]
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  congr 1
  rw [TauCeti.diagramSchurPoly_eq_det_hsymmInt (d - a) ν (colLen_zero_partOfCols_le a r Kf),
    RingHom.map_det]
  rfl

/-- Arbitrary `(r + 1) × (r + 1)` Toeplitz minors of `ϕ^i_d(F)` equal scaled skew Schur
polynomials `c_a^{r+1} · s_{outerDiagram / innerDiagram}(z)`. -/
theorem minor_toeplitzMat_eq_skewSchurPoly {d a r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hi : i ≤ d)
    {I : Fin (r + 1) → Fin (i + 1)} (hI : StrictMono I)
    {J : Fin (r + 1) → Fin (d - i + 1)} (hJ : StrictMono J)
    {z : Fin (d - a) → ℂ}
    (hz : ∀ b ≤ d, (normCoeffNat d F b : ℂ) =
      (normCoeffNat d F a : ℂ) *
        MvPolynomial.eval z (TauCeti.hsymmInt (Fin (d - a)) ℂ ((b : ℤ) - a))) :
    ((minor (toeplitzMat d i F) I J : ℝ) : ℂ) =
      (normCoeffNat d F a : ℂ) ^ (r + 1) *
        MvPolynomial.eval z
          (TauCeti.skewSchurPoly (d - a) ℂ
            (innerDiagram a r (fun q ↦ (J q).1))
            (outerDiagram i r (fun p ↦ (I p).1) (fun q ↦ (J q).1))) := by
  let If : Fin (r + 1) → ℕ := fun p ↦ (I p).1
  let Jf : Fin (r + 1) → ℕ := fun q ↦ (J q).1
  have hIf : StrictMono If := fun _ _ h ↦ hI h
  have hJf : StrictMono Jf := fun _ _ h ↦ hJ h
  let inner := innerDiagram a r Jf
  let outer := outerDiagram i r If Jf
  rw [minor_def]
  change (algebraMap ℝ ℂ) ((toeplitzMat d i F).submatrix I J).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hmat :
      ((toeplitzMat d i F).submatrix I J).map (algebraMap ℝ ℂ) =
        (normCoeffNat d F a : ℂ) •
          (Matrix.of fun p q : Fin (r + 1) ↦
            MvPolynomial.eval z
              (TauCeti.hsymmInt (Fin (d - a)) ℂ
                ((outer.rowLen p : ℤ) - (inner.rowLen q : ℤ) - (p.1 : ℕ) + (q.1 : ℕ)))) := by
    ext p q
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, toeplitzMat_apply]
    have hb_le : i + (J q).1 - (I p).1 ≤ d := by
      have h1 := (I p).2; have h2 := (J q).2; omega
    change (normCoeffNat d F (i + (J q).1 - (I p).1) : ℂ) = _
    rw [hz _ hb_le]
    congr 3
    dsimp only [outer, inner]
    rw [rowLen_outerDiagram hIf p, rowLen_innerDiagram hJf q]
    have hIge := strictMono_le_apply hIf p
    have hJge := strictMono_le_apply hJf q
    have hJlast := strictMono_le_apply hJf (Fin.last r)
    have hJle := strictMono_sub_le_last hJf q
    have hIp_le : (I p).1 ≤ i := Nat.lt_succ_iff.mp (I p).2
    simp only [Fin.val_last] at hJlast
    dsimp only [If, Jf] at hIge hJge hJlast hJle ⊢
    have h1 : (I p).1 ≤ i + (J q).1 := by omega
    have h2 : (I p).1 - p.1 ≤ ((J (Fin.last r)).1 - r) + i := by omega
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub hJlast,
      Nat.cast_sub hIge, Nat.cast_add, Nat.cast_sub hJle, Nat.cast_sub hJlast, Nat.cast_sub hJge]
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  congr 1
  rw [generalized_jacobi_trudi (d - a) ℂ inner outer (colLen_zero_innerDiagram_le a r Jf)
      (colLen_zero_outerDiagram_le i r If Jf),
    RingHom.map_det]
  rfl

/-! ### 3. Littlewood–Richardson Expansion of Toeplitz Minors -/

/-- Row- and column-length bounds for every Littlewood–Richardson partition `ν` of the skew shape
`outerDiagram i r I J / innerDiagram a r J`. -/
theorem lrTableau_bounds {d a r i : ℕ} {I J : Fin (r + 1) → ℕ} {ν : YoungDiagram}
    (ha : a ≤ r) (hr : r ≤ i) (hi : i ≤ d / 2)
    (hI : StrictMono I) (hI_le : I (Fin.last r) ≤ i)
    (hJ : StrictMono J) (hJ_le : J (Fin.last r) ≤ d - i)
    (T : TauCeti.LRTableau (innerDiagram a r J) (outerDiagram i r I J) ν) :
    ν.colLen 0 ≤ r + 1 ∧ r - a ≤ ν.rowLen r ∧
      (a < r → ν.colLen 0 = r + 1) ∧ ν.rowLen 0 ≤ d - r - a := by
  let inner := innerDiagram a r J
  let outer := outerDiagram i r I J
  have hcol_le : ν.colLen 0 ≤ r + 1 := by
    by_contra hgt
    have hmem : (r + 1, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hgt)
    have hpos : 0 < ν.rowLen (r + 1) := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rw [← T.2.1, TauCeti.SkewSemistandardYoungTableau.content_apply] at hpos
    obtain ⟨⟨p, c⟩, hpc⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells] at hpc
    dsimp only at hpc
    have hp_lt : p < r + 1 :=
      (YoungDiagram.lt_colLen_zero_of_mem hpc.1.1).trans_le (colLen_zero_outerDiagram_le i r I J)
    have hle := T.entry_le p c
    omega
  have hrow_r : r - a ≤ ν.rowLen r := by
    have hwidth : ∀ p : Fin (r + 1), inner.rowLen 0 + (r - a) ≤ outer.rowLen p.1 :=
      innerDiagram_rowLen_zero_add_le_outerDiagram ha hr hI hI_le hJ
    have hcol_forced : ∀ c ∈ Finset.Ico (inner.rowLen 0) (inner.rowLen 0 + (r - a)),
        ∀ p ≤ r, p ≤ T.1 p c := by
      intro c hc p
      rw [Finset.mem_Ico] at hc
      induction p with
      | zero => intro _; exact Nat.zero_le _
      | succ p ih =>
        intro hp
        have hprev := ih (by omega)
        have hnot_in : (p, c) ∉ inner := by
          rw [YoungDiagram.mem_iff_lt_rowLen]
          have := inner.rowLen_anti 0 p (Nat.zero_le p)
          omega
        have hin_out : (p + 1, c) ∈ outer := by
          rw [YoungDiagram.mem_iff_lt_rowLen]
          have := hwidth ⟨p + 1, by omega⟩
          dsimp only at this
          omega
        have hlt : T.1 p c < T.1 (p + 1) c := T.1.col_strict (Nat.lt_succ_self p) hnot_in hin_out
        omega
    rw [← T.2.1, TauCeti.SkewSemistandardYoungTableau.content_apply]
    have hcard_ico : (Finset.Ico (inner.rowLen 0) (inner.rowLen 0 + (r - a))).card = r - a := by
      rw [Nat.card_Ico]; omega
    rw [← hcard_ico]
    refine Finset.card_le_card_of_injOn (fun c ↦ (r, c)) (fun c hc ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Prod.snd h)
    rw [Finset.mem_coe, Finset.mem_Ico] at hc
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    refine ⟨⟨?_, ?_⟩, le_antisymm (T.entry_le r c) (hcol_forced c (Finset.mem_Ico.mpr hc) r le_rfl)⟩
    · have := hwidth (Fin.last r)
      simp only [Fin.val_last] at this
      dsimp only [inner, outer] at hc this ⊢
      omega
    · have := inner.rowLen_anti 0 r (Nat.zero_le r)
      dsimp only [inner] at hc this ⊢
      omega
  have hcol_eq : a < r → ν.colLen 0 = r + 1 := by
    intro hlt
    refine le_antisymm hcol_le ?_
    have hmem : (r, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    exact YoungDiagram.lt_colLen_zero_of_mem hmem
  have hrow_0 : ν.rowLen 0 ≤ d - r - a := by
    rw [← T.2.1, TauCeti.SkewSemistandardYoungTableau.content_apply]
    have hcard_le :
        ((outer.cells \ inner.cells).filter fun x ↦ T.1 x.1 x.2 = 0).card ≤
          (Finset.Ico a (outer.rowLen 0)).card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ x.2) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
          YoungDiagram.mem_cells] at hx
        have hp_lt : x.1 < r + 1 :=
          (YoungDiagram.lt_colLen_zero_of_mem hx.1.1).trans_le (colLen_zero_outerDiagram_le i r I J)
        have ha_le : a ≤ inner.rowLen x.1 := by
          have := rowLen_innerDiagram (a := a) hJ ⟨x.1, hp_lt⟩
          dsimp only [inner] at this ⊢
          omega
        have hc_ge : inner.rowLen x.1 ≤ x.2 :=
          Nat.not_lt.mp (YoungDiagram.mem_iff_lt_rowLen.not.mp hx.1.2)
        have hc_lt : x.2 < outer.rowLen 0 :=
          (YoungDiagram.mem_iff_lt_rowLen.mp hx.1.1).trans_le
            (outer.rowLen_anti 0 _ (Nat.zero_le _))
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨ha_le.trans hc_ge, hc_lt⟩)
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
          YoungDiagram.mem_cells] at hx hy
        dsimp only at hxy
        refine Prod.ext ?_ hxy
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hsc := T.1.col_strict hlt hx.1.2 (hxy ▸ hy.1.1)
          rw [hx.2, hxy, hy.2] at hsc
          exact lt_irrefl 0 hsc
        · have hsc := T.1.col_strict hlt hy.1.2 (hxy.symm ▸ hx.1.1)
          rw [hy.2, ← hxy, hx.2] at hsc
          exact lt_irrefl 0 hsc
    have houter0 : outer.rowLen 0 ≤ d - r := by
      have h0 := rowLen_outerDiagram (i := i) (J := J) hI 0
      simp only [Fin.val_zero, Nat.sub_zero] at h0
      dsimp only [outer]
      rw [h0]
      have hJr := strictMono_le_apply hJ (Fin.last r)
      simp only [Fin.val_last] at hJr
      omega
    rw [Nat.card_Ico] at hcard_le
    dsimp only [inner, outer] at hcard_le houter0
    omega
  exact ⟨hcol_le, hrow_r, hcol_eq, hrow_0⟩

/-- Continuity of finite sums of real-valued continuous functions. -/
private lemma continuous_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of finite products of real-valued continuous functions. -/
private lemma continuous_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `t ↦ det (M t)` for an entrywise continuous real matrix family. -/
private lemma continuous_det_of_entries {m : ℕ} (M : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ p q, Continuous fun t ↦ M t p q) :
    Continuous fun t ↦ (M t).det := by
  simp_rw [Matrix.det_apply]
  refine continuous_sum_real _ fun σ _ ↦ Continuous.zsmul ?_ _
  exact continuous_prod_real _ fun p _ ↦ hM (σ p) p

/-- Case `normCoeffNat d F a ≠ 0` of the Littlewood–Richardson expansion for Toeplitz minors. -/
private lemma minor_toeplitzMat_eq_sum_lr_of_ne_zero {d a r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (ha : a ≤ r) (hr : r ≤ i) (hi : i ≤ d / 2)
    (hca : normCoeffNat d F a ≠ 0) (hvan : ∀ k < a, normCoeffNat d F k = 0)
    (I : Fin (r + 1) → Fin (i + 1)) (hI : StrictMono I)
    (J : Fin (r + 1) → Fin (d - i + 1)) (hJ : StrictMono J) :
    let inner := innerDiagram a r (fun q ↦ (J q).1)
    let outer := outerDiagram i r (fun p ↦ (I p).1) (fun q ↦ (J q).1)
    minor (toeplitzMat d i F) I J =
      ∑ ν : (outer.card - inner.card).Partition,
        (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν)) : ℝ) *
          maxMinor (toeplitzMat d r F) (colsOfPartFin d a r (YoungDiagram.ofPartition ν)) := by
  dsimp only
  let If : Fin (r + 1) → ℕ := fun p ↦ (I p).1
  let Jf : Fin (r + 1) → ℕ := fun q ↦ (J q).1
  have hIf : StrictMono If := fun _ _ h ↦ hI h
  have hJf : StrictMono Jf := fun _ _ h ↦ hJ h
  have hI_le : If (Fin.last r) ≤ i := Nat.lt_succ_iff.mp (I (Fin.last r)).2
  have hJ_le : Jf (Fin.last r) ≤ d - i := Nat.lt_succ_iff.mp (J (Fin.last r)).2
  let inner := innerDiagram a r Jf
  let outer := outerDiagram i r If Jf
  have hle : inner ≤ outer := innerDiagram_le_outerDiagram ha hr hIf hI_le hJf
  obtain ⟨z, hz⟩ := exists_complex_hsymmInt_eq_normCoeff F (by omega) hca hvan
  refine Complex.ofReal_injective ?_
  rw [minor_toeplitzMat_eq_skewSchurPoly F (by omega) hI hJ hz,
    skewSchurPoly_eq_sum_lr hle (d - a), map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  by_cases hcard : Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν)) = 0
  · dsimp only [inner, outer, If, Jf] at hcard ⊢
    simp [hcard]
  · obtain ⟨T⟩ := (natCard_lrTableau_ne_zero_iff inner outer (YoungDiagram.ofPartition ν)).mp hcard
    obtain ⟨hcol, hlow, _, hup⟩ := lrTableau_bounds ha hr hi hIf hI_le hJf hJ_le T
    have hK_le : ∀ q : Fin (r + 1), colsOfPart a r (YoungDiagram.ofPartition ν) q ≤ d - r :=
      colsOfPart_le ha (by omega) hup
    have hK_mono : StrictMono (colsOfPartFin d a r (YoungDiagram.ofPartition ν)) := by
      intro q₁ q₂ hlt
      change (colsOfPartFin d a r (YoungDiagram.ofPartition ν) q₁).1 <
        (colsOfPartFin d a r (YoungDiagram.ofPartition ν) q₂).1
      rw [colsOfPartFin_val_of_le (hK_le q₁), colsOfPartFin_val_of_le (hK_le q₂)]
      exact strictMono_colsOfPart hlow hlt
    have hfun :
        (fun q : Fin (r + 1) ↦ (colsOfPartFin d a r (YoungDiagram.ofPartition ν) q).1) =
          colsOfPart a r (YoungDiagram.ofPartition ν) :=
      funext fun q ↦ colsOfPartFin_val_of_le (hK_le q)
    have hpart :
        partOfCols a r (fun q ↦ (colsOfPartFin d a r (YoungDiagram.ofPartition ν) q).1) =
          YoungDiagram.ofPartition ν := by
      rw [hfun]
      exact partOfCols_colsOfPart hcol hlow
    have hmax := maxMinor_toeplitzMat_eq_schurPoly F ha (by omega) hK_mono hz
    rw [hpart] at hmax
    rw [hmax]
    ring

/-- **Littlewood–Richardson expansion of Toeplitz minors**: for `a ≤ r ≤ i ≤ ⌊d/2⌋` and any
bivariate form `F` with `c_k = 0` for all `k < a`, every `(r + 1) × (r + 1)` minor of `ϕ^i_d(F)`
is a nonnegative integer linear combination of maximal minors of `ϕ^r_d(F)` with
Littlewood–Richardson coefficients. -/
theorem minor_toeplitzMat_eq_sum_lr {d a r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (ha : a ≤ r) (hr : r ≤ i) (hi : i ≤ d / 2)
    (hvan : ∀ k < a, normCoeffNat d F k = 0)
    (I : Fin (r + 1) → Fin (i + 1)) (hI : StrictMono I)
    (J : Fin (r + 1) → Fin (d - i + 1)) (hJ : StrictMono J) :
    let inner := innerDiagram a r (fun q ↦ (J q).1)
    let outer := outerDiagram i r (fun p ↦ (I p).1) (fun q ↦ (J q).1)
    minor (toeplitzMat d i F) I J =
      ∑ ν : (outer.card - inner.card).Partition,
        (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν)) : ℝ) *
          maxMinor (toeplitzMat d r F) (colsOfPartFin d a r (YoungDiagram.ofPartition ν)) := by
  dsimp only
  by_cases hca : normCoeffNat d F a ≠ 0
  · exact minor_toeplitzMat_eq_sum_lr_of_ne_zero F ha hr hi hca hvan I hI J hJ
  · push Not at hca
    let E : MvPolynomial (Fin 2) ℝ := ofNormCoeff d fun k : Fin (d + 1) ↦ if k.1 = a then 1 else 0
    let inner := innerDiagram a r (fun q ↦ (J q).1)
    let outer := outerDiagram i r (fun p ↦ (I p).1) (fun q ↦ (J q).1)
    let lhs : ℝ → ℝ := fun t ↦ minor (toeplitzMat d i (F + t • E)) I J
    let rhs : ℝ → ℝ := fun t ↦
      ∑ ν : (outer.card - inner.card).Partition,
        (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν)) : ℝ) *
          maxMinor (toeplitzMat d r (F + t • E)) (colsOfPartFin d a r (YoungDiagram.ofPartition ν))
    have hcont_entry : ∀ j (p : Fin (j + 1)) (q : Fin (d - j + 1)),
        Continuous fun t : ℝ ↦ toeplitzMat d j (F + t • E) p q := by
      intro j p q
      simp only [toeplitzMat_apply, normCoeffNat_add, normCoeffNat_smul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hcont_lhs : Continuous lhs := by
      simp only [lhs, minor_def]
      refine continuous_det_of_entries (fun t ↦ (toeplitzMat d i (F + t • E)).submatrix I J) ?_
      intro p q
      exact hcont_entry i (I p) (J q)
    have hcont_rhs : Continuous rhs := by
      simp only [rhs, maxMinor_def]
      refine continuous_sum_real _ fun ν _ ↦ continuous_const.mul ?_
      refine continuous_det_of_entries
        (fun t ↦ (toeplitzMat d r (F + t • E)).submatrix id
          (colsOfPartFin d a r (YoungDiagram.ofPartition ν))) ?_
      intro p q
      exact hcont_entry r p (colsOfPartFin d a r (YoungDiagram.ofPartition ν) q)
    have heq_pos : ∀ n : ℕ, lhs ((1 : ℝ) / ((n : ℝ) + 1)) = rhs ((1 : ℝ) / ((n : ℝ) + 1)) := by
      intro n
      have ht_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hca' : normCoeffNat d (F + ((1 : ℝ) / ((n : ℝ) + 1)) • E) a ≠ 0 := by
        rw [normCoeffNat_add, normCoeffNat_smul, normCoeffNat_ofNormCoeff d _ (by omega : a ≤ d)]
        simp only [hca, ↓reduceIte, mul_one, zero_add]
        exact ht_pos.ne'
      have hvan' : ∀ k < a, normCoeffNat d (F + ((1 : ℝ) / ((n : ℝ) + 1)) • E) k = 0 := by
        intro k hk
        rw [normCoeffNat_add, normCoeffNat_smul, normCoeffNat_ofNormCoeff d _ (by omega : k ≤ d)]
        simp [hvan k hk, Nat.ne_of_lt hk]
      exact minor_toeplitzMat_eq_sum_lr_of_ne_zero _ ha hr hi hca' hvan' I hI J hJ
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := (hcont_lhs.tendsto 0).comp htend0
    have h2 := (hcont_rhs.tendsto 0).comp htend0
    have heq0 : lhs 0 = rhs 0 :=
      tendsto_nhds_unique h1 (h2.congr fun n ↦ (heq_pos n).symm)
    simpa [lhs, rhs] using heq0

/-- Unconditional `a = 0` specialization of the Littlewood–Richardson expansion for Toeplitz
minors, requiring no vanishing condition on the normalized coefficients of `F`. -/
theorem minor_toeplitzMat_eq_sum_lr_zero {d r i : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : r ≤ i) (hi : i ≤ d / 2)
    (I : Fin (r + 1) → Fin (i + 1)) (hI : StrictMono I)
    (J : Fin (r + 1) → Fin (d - i + 1)) (hJ : StrictMono J) :
    let inner := innerDiagram 0 r (fun q ↦ (J q).1)
    let outer := outerDiagram i r (fun p ↦ (I p).1) (fun q ↦ (J q).1)
    minor (toeplitzMat d i F) I J =
      ∑ ν : (outer.card - inner.card).Partition,
        (Nat.card (TauCeti.LRTableau inner outer (YoungDiagram.ofPartition ν)) : ℝ) *
          maxMinor (toeplitzMat d r F) (colsOfPartFin d 0 r (YoungDiagram.ofPartition ν)) :=
  minor_toeplitzMat_eq_sum_lr F (Nat.zero_le r) hr hi (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
    I hI J hJ

/-! ### 4. Explicit $3 \times 3$ Toeplitz Minor Identity ($d = 9, r = 2, i = 3$) -/

/-- Explicit `3 × 3` Toeplitz minor expansion for `d = 9, r = 2, i = 3`, `I = {0, 1, 3}`,
`J = {0, 4, 6}`, expressing `Δ_{IJ}(ϕ^3_9(F))` as the sum of the three maximal minors
`Δ_{K_1}(ϕ^2_9(F)) + Δ_{K_2}(ϕ^2_9(F)) + Δ_{K_3}(ϕ^2_9(F))` for `K_1 = {0, 5, 7}`,
`K_2 = {1, 4, 7}`, and `K_3 = {1, 5, 6}` (holding identically for every bivariate form `F`). -/
theorem example_3_6 (F : MvPolynomial (Fin 2) ℝ) :
    let I : Fin 3 → Fin 4 := ![0, 1, 3]
    let J : Fin 3 → Fin 7 := ![0, 4, 6]
    let K₁ : Fin 3 → Fin 8 := ![0, 5, 7]
    let K₂ : Fin 3 → Fin 8 := ![1, 4, 7]
    let K₃ : Fin 3 → Fin 8 := ![1, 5, 6]
    minor (toeplitzMat 9 3 F) I J =
      maxMinor (toeplitzMat 9 2 F) K₁ +
      maxMinor (toeplitzMat 9 2 F) K₂ +
      maxMinor (toeplitzMat 9 2 F) K₃ := by
  dsimp only
  have hdet21 : ∀ M : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ, M.det =
      M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 -
      M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 - M 0 2 * M 1 1 * M 2 0 := by
    intro M
    rw [show M.det = (M : Matrix (Fin 3) (Fin 3) ℝ).det from rfl, Matrix.det_fin_three]
    ring
  simp only [minor_def, maxMinor_def, hdet21, Matrix.submatrix_apply,
    toeplitzMat_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.val_zero, Fin.val_one]
  norm_num
  ring

end Papers.arxiv_2602_09976
