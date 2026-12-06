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

public import Papers.arxiv_2607_12346.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Asymmetric Torus Polynomial Lower Bounds for `AND` and Tiny Error (`arXiv:2607.12346`, §4)

This module formalizes all constructions, lemmas, claims, and theorems of Section 4 (`lb.tex`),
including Theorem 1.3 (`thm:andlb`, restated in §4), Remark 1 / Lemma 4.6 (`lem:andub`), and
Theorem 4.7 (`thm:tightlb`) in Subsection 4.1 (`subsec:tinyerr`):

* Construction 4 (`cons:extremebasis`, `lb.tex:44`): `dropFirst` (`S[> d]`), `takeFirst`
  (`S[≤ d]`), and `extremeBasisMatrix` (`B(n, d)`).
* Full Boolean inclusion matrix `fullInclusionMatrix` (`D(n)`) and its Möbius inverse
  `mobiusInclusionMatrix` (`D(n)⁻¹`).
* Lemma 4.3 (`lem:dinv`, `lb.tex:80`): `fullInclusionMatrix_mul_mobius`,
  `mobius_mul_fullInclusionMatrix`.
* Lemma 4.2 (`lem:nullbasis`, `lb.tex:71`): `nullBasisPrime` (`B'(n, d)`) and
  `nullBasisPrimeBasis`.
* Unlabeled Lemma (`lb.tex:113`): `basisChangeMatrix` (`R(n, d)`) and
  `extremeBasisMatrix_eq_mul_basisChangeMatrix` (`B(n, d) = B'(n, d) * R(n, d)`).
* Claim 4.5 (`clm:extremebasis`, `lb.tex:122`): `extremeBasis`.
* Theorem 1.3 (`thm:andlb`, `intro.tex:158`, `lb.tex:4`): `lt_tdeg_andFn_of_lt`,
  `tdeg_andFn_ge_omega_log`, and `tdeg_andFn_ge_logb`.
* Lemma 4.6 (`lem:andub`, `lb.tex:143`): `tdeg_andFn_le_logb_sq`.
* Theorem 4.7 (`thm:tightlb`, `lb.tex:175`): `tdeg_andFn_eq_of_tiny_err`,
  `tdeg_majorityFn_pow_two_eq_of_tiny_err`, `tdeg_and_majority_eq_infinitely_many`,
  `exists_torusApprox_deg_pred_of_ge`, and `exists_symTorusApprox_deg_pred_of_ge`.
-/

public section

namespace Papers.arxiv_2607_12346

open Finset Cslib Cslib.BitString PaperLib PaperLib.TorusPolynomial
open scoped _root_.Matrix

/-! ### Full inclusion matrix `D(n)`, Möbius inverse, and nullspace basis `B(n, d)` -/

/-- The `2ⁿ × 2ⁿ` full subset-inclusion matrix `D(n)` with entry `1_{S ⊆ T}` (`lb.tex:65`). -/
def fullInclusionMatrix (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun S T ↦ if S ⊆ T then 1 else 0

/-- The `2ⁿ × 2ⁿ` Boolean Möbius matrix `(-1)^{|S| + |T|} · 1_{S ⊆ T}` (`lb.tex:82`). -/
def mobiusInclusionMatrix (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun S T ↦ if S ⊆ T then (-1 : ℝ) ^ (#S + #T) else 0

/-- Alternating sum over a Boolean interval `{U | A ⊆ U ∧ U ⊆ C}` equals `1` if `A = C` and `0`
otherwise. -/
private lemma sum_interval_neg_one_pow {α : Type*} [DecidableEq α] {A C : Finset α}
    (hAC : A ⊆ C) :
    ∑ U ∈ C.powerset.filter (fun U ↦ A ⊆ U), (-1 : ℝ) ^ (#U + #C) =
      if A = C then 1 else 0 := by
  let D : Finset α := C \ A
  have hbij : ∑ U ∈ C.powerset.filter (fun U ↦ A ⊆ U), (-1 : ℝ) ^ (#U + #C) =
      ∑ V ∈ D.powerset, (-1 : ℝ) ^ (#A + #C) * (-1 : ℝ) ^ #V := by
    refine Finset.sum_bij (fun U _ ↦ U \ A) ?_ ?_ ?_ ?_
    · intro U hU
      rw [mem_powerset]
      exact sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hU).1) Subset.rfl
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 := (mem_filter.mp hU₁).2
      have h2 := (mem_filter.mp hU₂).2
      rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, heq]
    · intro V hV
      have hVD : V ⊆ C \ A := mem_powerset.mp hV
      refine ⟨A ∪ V, mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset hAC (hVD.trans sdiff_subset)), subset_union_left⟩, ?_⟩
      have hdisj : Disjoint A V := disjoint_sdiff_self_right.mono_right hVD
      exact union_sdiff_cancel_left hdisj
    · intro U hU
      have hAU := (mem_filter.mp hU).2
      have hcard : #U = #A + #(U \ A) := by
        rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hAU]
      rw [hcard, show #A + #(U \ A) + #C = (#A + #C) + #(U \ A) by omega, pow_add]
  rw [hbij, ← Finset.mul_sum]
  have halt : ∑ V ∈ D.powerset, (-1 : ℝ) ^ #V = (1 + (-1 : ℝ)) ^ #D := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    rw [sum_powerset]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ∑ t ∈ D.powersetCard k, (-1 : ℝ) ^ #t = ∑ _t ∈ D.powersetCard k, (-1 : ℝ) ^ k :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(mem_powersetCard.mp ht).2]
    rw [hk, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
  rw [halt]
  split_ifs with hEq
  · subst hEq
    have hD0 : #D = 0 := by simp [D]
    rw [hD0, pow_zero, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · have hDpos : #D ≠ 0 := by
      rw [card_ne_zero, sdiff_nonempty]
      intro hCA
      exact hEq (Subset.antisymm hAC hCA)
    simp [zero_pow hDpos]

/-- **Lemma 4.3** (`lem:dinv`, `lb.tex:80`): `D(n) * D(n)⁻¹ = 1`, where
`D(n)⁻¹_{S, T} = (-1)^{|S| + |T|} · 1_{S ⊆ T}`. -/
public theorem fullInclusionMatrix_mul_mobius (n : ℕ) :
    fullInclusionMatrix n * mobiusInclusionMatrix n = 1 := by
  ext S T
  simp only [Matrix.mul_apply, fullInclusionMatrix, mobiusInclusionMatrix, Matrix.one_apply]
  by_cases hST : S ⊆ T
  · have hsum : (∑ U : Finset (Fin n),
        (if S ⊆ U then (1 : ℝ) else 0) * if U ⊆ T then (-1 : ℝ) ^ (#U + #T) else 0) =
        ∑ U ∈ T.powerset.filter (fun U ↦ S ⊆ U), (-1 : ℝ) ^ (#U + #T) := by
      have hite : (∑ U : Finset (Fin n),
          (if S ⊆ U then (1 : ℝ) else 0) * if U ⊆ T then (-1 : ℝ) ^ (#U + #T) else 0) =
          ∑ U : Finset (Fin n), if U ⊆ T ∧ S ⊆ U then (-1 : ℝ) ^ (#U + #T) else 0 := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        by_cases h1 : S ⊆ U <;> by_cases h2 : U ⊆ T <;> simp [h1, h2]
      rw [hite, ← sum_filter]
      exact Finset.sum_congr (by ext U; simp [mem_powerset]) fun _ _ ↦ rfl
    rw [hsum, sum_interval_neg_one_pow hST]
  · have hne : S ≠ T := fun h ↦ hST h.le
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    by_cases h1 : S ⊆ U
    · have h2 : ¬(U ⊆ T) := fun hUT ↦ hST (h1.trans hUT)
      simp [h1, h2]
    · simp [h1]

/-- Left-inverse companion to Lemma 4.3 (`lem:dinv`, `lb.tex:80`): `D(n)⁻¹ * D(n) = 1`. -/
public theorem mobius_mul_fullInclusionMatrix (n : ℕ) :
    mobiusInclusionMatrix n * fullInclusionMatrix n = 1 :=
  mul_eq_one_comm.mp (fullInclusionMatrix_mul_mobius n)

/-- The matrix `B'(n, d)` consisting of the columns of `D(n)⁻¹` indexed by `{S | #S > d}`
(`lem:nullbasis`, `lb.tex:73`). -/
def nullBasisPrime (n d : ℕ) :
    Matrix (Finset (Fin n)) {S : Finset (Fin n) // d < #S} ℝ :=
  fun T S ↦ mobiusInclusionMatrix n T S.1

/-- `M(n, d) * B'(n, d) = 0`. -/
public theorem matM_mul_nullBasisPrime (n d : ℕ) :
    matM n d * nullBasisPrime n d = 0 := by
  ext U S
  have hentry := congrFun (congrFun (fullInclusionMatrix_mul_mobius n) U.1) S.1
  have hne : U.1 ≠ S.1 := fun h ↦ by have := U.2; have := S.2; rw [h] at *; omega
  rw [inclusionMatrix_mul_apply, Matrix.zero_apply]
  simpa [nullBasisPrime, fullInclusionMatrix, Matrix.mul_apply, Matrix.one_apply, hne] using hentry

/-- **Lemma 4.2** (`lem:nullbasis`, `lb.tex:71`): the columns of `B'(n, d)` form an `ℝ`-basis for
the nullspace `ker M(n, d)`. -/
public noncomputable def nullBasisPrimeBasis (n d : ℕ) :
    Module.Basis {S : Finset (Fin n) // d < #S} ℝ (LinearMap.ker (matM n d).mulVecLin) := by
  let colVec : {S : Finset (Fin n) // d < #S} → LinearMap.ker (matM n d).mulVecLin :=
    fun S ↦ ⟨fun T ↦ nullBasisPrime n d T S, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext U
      exact congrFun (congrFun (matM_mul_nullBasisPrime n d) U) S⟩
  have hli : LinearIndependent ℝ colVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc S
    have hval : (nullBasisPrime n d) *ᵥ c = 0 := by
      ext T
      have hT := congrArg (fun v : LinearMap.ker (matM n d).mulVecLin ↦ v.1 T) hc
      simpa [colVec, Matrix.mulVec, dotProduct, mul_comm] using hT
    have hmul : (fullInclusionMatrix n *ᵥ (nullBasisPrime n d *ᵥ c)) S.1 = 0 := by
      simp [hval]
    rw [Matrix.mulVec_mulVec] at hmul
    have hcol : (fullInclusionMatrix n * nullBasisPrime n d) S.1 = fun S' ↦
        if S' = S then 1 else 0 := by
      ext S'
      have h1 := congrFun (congrFun (fullInclusionMatrix_mul_mobius n) S.1) S'.1
      simpa [nullBasisPrime, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff, eq_comm] using h1
    change ((fullInclusionMatrix n * nullBasisPrime n d) S.1) ⬝ᵥ c = 0 at hmul
    rw [hcol] at hmul
    simpa [dotProduct] using hmul
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range colVec) := by
    rintro ⟨γ, hγ⟩ _
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hγ
    let w : Finset (Fin n) → ℝ := fullInclusionMatrix n *ᵥ γ
    have hw_low : ∀ U : Finset (Fin n), #U ≤ d → w U = 0 := fun U hU ↦
      congrFun hγ ⟨U, hU⟩
    have hrec : γ =
      ∑ S : {S : Finset (Fin n) // d < #S}, w S.1 • (fun T ↦ nullBasisPrime n d T S) := by
      have h1 : mobiusInclusionMatrix n *ᵥ w = γ := by
        simp [w, Matrix.mulVec_mulVec, mobius_mul_fullInclusionMatrix]
      ext T
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        nullBasisPrime]
      have hsplit : ∑ U : Finset (Fin n), mobiusInclusionMatrix n T U * w U =
          ∑ U ∈ univ.filter (fun U : Finset (Fin n) ↦ d < #U),
            mobiusInclusionMatrix n T U * w U := by
        symm
        refine Finset.sum_subset (subset_univ _) fun U _ hnot ↦ ?_
        have hle : #U ≤ d := not_lt.mp fun h ↦ hnot (mem_filter.mpr ⟨mem_univ U, h⟩)
        simp [hw_low U hle]
      rw [hsplit]
      refine Finset.sum_bij (fun U hU ↦ ⟨U, (mem_filter.mp hU).2⟩)
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun S _ ↦ ⟨S.1, mem_filter.mpr ⟨mem_univ S.1, S.2⟩, rfl⟩)
        (fun U _ ↦ mul_comm _ _)
    have heq : (⟨γ, by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩ :
        LinearMap.ker (matM n d).mulVecLin) = ∑ S, w S.1 • colVec S := by
      ext T
      simpa [colVec] using congrFun hrec T
    rw [heq]
    exact Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  exact Module.Basis.mk hli hspan

/-- For `S ⊆ Fin n`, `dropFirst d S` (`S[> d]` in `cons:extremebasis`, `lb.tex:53`) consists of
`{s_{d+1}, …, s_{|S|-1}}` where `s₀ < s₁ < ⋯ < s_{|S|-1}` lists `S` in increasing order. -/
def dropFirst {n : ℕ} (d : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).drop (d + 1)).toFinset

/-- Complementary prefix `takeFirst d S = S \ dropFirst d S` (`S[≤ d] = {s₀, …, s_d}`,
`lb.tex:114`). -/
def takeFirst {n : ℕ} (d : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S \ dropFirst d S

theorem dropFirst_subset {n : ℕ} (d : ℕ) (S : Finset (Fin n)) :
    dropFirst d S ⊆ S := by
  intro x hx
  rw [dropFirst, List.mem_toFinset] at hx
  exact (mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx)

theorem takeFirst_subset {n : ℕ} (d : ℕ) (S : Finset (Fin n)) :
    takeFirst d S ⊆ S :=
  sdiff_subset

theorem card_dropFirst {n : ℕ} (d : ℕ) (S : Finset (Fin n)) :
    #(dropFirst d S) = #S - (d + 1) := by
  have hnd : ((S.sort (· ≤ ·)).drop (d + 1)).Nodup := (S.sort_nodup (· ≤ ·)).drop
  rw [dropFirst, List.toFinset_card_of_nodup hnd, List.length_drop, length_sort]

theorem card_takeFirst {n : ℕ} {d : ℕ} {S : Finset (Fin n)} (hS : d < #S) :
    #(takeFirst d S) = d + 1 := by
  rw [takeFirst, card_sdiff_of_subset (dropFirst_subset d S), card_dropFirst]
  omega

/-- **Construction 4** (`cons:extremebasis`, `lb.tex:44`): the `2ⁿ × C(n, > d)` integer-valued
matrix `B(n, d)` with entry `(-1)^{|S_i| + |S_j|} · 1_{S_i ⊆ S_j} · 1_{S_j[> d] ⊆ S_i}`. -/
def extremeBasisInt (n d : ℕ) :
    Matrix (Finset (Fin n)) {S : Finset (Fin n) // d < #S} ℤ :=
  fun Si Sj ↦ if Si ⊆ Sj.1 ∧ dropFirst d Sj.1 ⊆ Si then (-1 : ℤ) ^ (#Si + #Sj.1) else 0

/-- Real-valued matrix `B(n, d)` from Construction 4 (`cons:extremebasis`, `lb.tex:44`). -/
def extremeBasisMatrix (n d : ℕ) :
    Matrix (Finset (Fin n)) {S : Finset (Fin n) // d < #S} ℝ :=
  (extremeBasisInt n d).map ((↑) : ℤ → ℝ)

/-- The `C(n, > d) × C(n, > d)` upper-triangular change-of-basis matrix `R(n, d)` (`lb.tex:115`)
with entry `1_{S_i ⊆ S_j} · 1_{S_j[≤ d] ⊆ S_i}`. -/
def basisChangeMatrix (n d : ℕ) :
    Matrix {S : Finset (Fin n) // d < #S} {S : Finset (Fin n) // d < #S} ℝ :=
  fun Si Sj ↦ if Si.1 ⊆ Sj.1 ∧ takeFirst d Sj.1 ⊆ Si.1 then 1 else 0

/-- **Unlabeled Lemma** (`lb.tex:113–118`): `B(n, d) = B'(n, d) * R(n, d)`. -/
public theorem extremeBasisMatrix_eq_mul_basisChangeMatrix (n d : ℕ) :
    extremeBasisMatrix n d = nullBasisPrime n d * basisChangeMatrix n d := by
  ext Si Sj
  simp only [extremeBasisMatrix, extremeBasisInt, Matrix.map_apply, Matrix.mul_apply,
    nullBasisPrime, mobiusInclusionMatrix, basisChangeMatrix]
  by_cases hsub : Si ⊆ Sj.1
  · let A : Finset (Fin n) := Si ∪ takeFirst d Sj.1
    have hASj : A ⊆ Sj.1 := union_subset hsub (takeFirst_subset d Sj.1)
    have hsum :
        (∑ Sk : {S : Finset (Fin n) // d < #S},
          (if Si ⊆ Sk.1 then (-1 : ℝ) ^ (#Si + #Sk.1) else 0) *
            if Sk.1 ⊆ Sj.1 ∧ takeFirst d Sj.1 ⊆ Sk.1 then 1 else 0) =
        (-1 : ℝ) ^ (#Si + #Sj.1) *
          ∑ U ∈ Sj.1.powerset.filter (fun U ↦ A ⊆ U), (-1 : ℝ) ^ (#U + #Sj.1) := by
      rw [Finset.mul_sum]
      have h1 : (∑ Sk : {S : Finset (Fin n) // d < #S},
          (if Si ⊆ Sk.1 then (-1 : ℝ) ^ (#Si + #Sk.1) else 0) *
            if Sk.1 ⊆ Sj.1 ∧ takeFirst d Sj.1 ⊆ Sk.1 then 1 else 0) =
          ∑ Sk ∈ univ.filter (fun Sk : {S : Finset (Fin n) // d < #S} ↦
            Sk.1 ⊆ Sj.1 ∧ A ⊆ Sk.1), (-1 : ℝ) ^ (#Si + #Sk.1) := by
        have hite : (∑ Sk : {S : Finset (Fin n) // d < #S},
            (if Si ⊆ Sk.1 then (-1 : ℝ) ^ (#Si + #Sk.1) else 0) *
              if Sk.1 ⊆ Sj.1 ∧ takeFirst d Sj.1 ⊆ Sk.1 then 1 else 0) =
            ∑ Sk : {S : Finset (Fin n) // d < #S},
              if Sk.1 ⊆ Sj.1 ∧ A ⊆ Sk.1 then (-1 : ℝ) ^ (#Si + #Sk.1) else 0 := by
          refine Finset.sum_congr rfl fun Sk _ ↦ ?_
          by_cases h1 : Si ⊆ Sk.1 <;> by_cases h2 : Sk.1 ⊆ Sj.1 <;>
            by_cases h3 : takeFirst d Sj.1 ⊆ Sk.1 <;> simp [A, union_subset_iff, h1, h2, h3]
        rw [hite, ← sum_filter]
      rw [h1]
      refine Finset.sum_bij (fun Sk _ ↦ Sk.1) ?_ ?_ ?_ ?_
      · intro Sk hSk
        have h := (mem_filter.mp hSk).2
        exact mem_filter.mpr ⟨mem_powerset.mpr h.1, h.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro U hU
        have h := mem_filter.mp hU
        have hcard : d < #U := by
          have ht : takeFirst d Sj.1 ⊆ U := subset_union_right.trans h.2
          have := card_le_card ht
          rw [card_takeFirst Sj.2] at this
          omega
        exact ⟨⟨U, hcard⟩, mem_filter.mpr ⟨mem_univ _, mem_powerset.mp h.1, h.2⟩, rfl⟩
      · intro Sk _
        rw [← pow_add, show #Si + #Sj.1 + (#Sk.1 + #Sj.1) = (#Si + #Sk.1) + 2 * #Sj.1 by omega,
          pow_add (-1 : ℝ) (#Si + #Sk.1) (2 * #Sj.1), pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hsum, sum_interval_neg_one_pow hASj]
    have hiff : A = Sj.1 ↔ dropFirst d Sj.1 ⊆ Si := by
      constructor
      · intro hEq x hx
        have hxSj : x ∈ Sj.1 := dropFirst_subset d Sj.1 hx
        rw [← hEq] at hxSj
        rcases mem_union.mp hxSj with hSi | htake
        · exact hSi
        · exact absurd hx (mem_sdiff.mp htake).2
      · intro hdrop
        refine Subset.antisymm hASj fun x hx ↦ ?_
        by_cases hxd : x ∈ dropFirst d Sj.1
        · exact mem_union_left _ (hdrop hxd)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hxd⟩)
    by_cases hdrop : dropFirst d Sj.1 ⊆ Si
    · have hA : A = Sj.1 := hiff.mpr hdrop
      simp [hsub, hdrop, hA]
    · have hA : A ≠ Sj.1 := fun h ↦ hdrop (hiff.mp h)
      simp [hdrop, hA]
  · simp only [hsub, false_and, ↓reduceIte, Int.cast_zero]
    symm
    refine Finset.sum_eq_zero fun Sk _ ↦ ?_
    by_cases h1 : Si ⊆ Sk.1
    · have h2 : ¬(Sk.1 ⊆ Sj.1) := fun h' ↦ hsub (h1.trans h')
      simp [h1, h2]
    · simp [h1]

/-- `(R(n, d) - 1) ^ (n + 1) = 0` because every nonzero entry `(R - 1)_{S_i, S_j}` has
`#S_i < #S_j ≤ n`. -/
private lemma basisChangeMatrix_sub_one_pow_eq_zero (n d : ℕ) :
    (basisChangeMatrix n d - 1) ^ (n + 1) = 0 := by
  let N := basisChangeMatrix n d - 1
  have hstep : ∀ k : ℕ, ∀ Si Sj : {S : Finset (Fin n) // d < #S},
      (N ^ k) Si Sj ≠ 0 → #Si.1 + k ≤ #Sj.1 := by
    intro k
    induction k with
    | zero =>
        intro Si Sj hne
        simp only [pow_zero, Matrix.one_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
          imp_false, not_not] at hne
        subst hne; omega
    | succ k ih =>
        intro Si Sj hne
        rw [pow_succ, Matrix.mul_apply] at hne
        obtain ⟨Sk, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have h1 : (N ^ k) Si Sk ≠ 0 := left_ne_zero_of_mul hmul
        have h2 : N Sk Sj ≠ 0 := right_ne_zero_of_mul hmul
        have hik := ih Si Sk h1
        have hkj : #Sk.1 < #Sj.1 := by
          simp only [N, Matrix.sub_apply, basisChangeMatrix, Matrix.one_apply] at h2
          by_cases heq : Sk = Sj
          · subst heq; simp [takeFirst_subset] at h2
          · simp only [heq, ↓reduceIte, sub_zero] at h2
            split_ifs at h2 with hsub
            · exact card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hsub.1, fun h ↦ heq (Subtype.ext h)⟩)
            · exact absurd rfl h2
        omega
  ext Si Sj
  change (N ^ (n + 1)) Si Sj = 0
  by_contra hne
  have hle := hstep (n + 1) Si Sj hne
  have hmax : #Sj.1 ≤ n := (card_le_univ Sj.1).trans_eq (Fintype.card_fin n)
  omega

/-- `R(n, d)` is invertible over `ℝ`. -/
public theorem isUnit_basisChangeMatrix (n d : ℕ) :
    IsUnit (basisChangeMatrix n d) := by
  have hnil : IsNilpotent (1 - basisChangeMatrix n d) := by
    refine ⟨n + 1, ?_⟩
    have : 1 - basisChangeMatrix n d = -(basisChangeMatrix n d - 1) := by abel
    rw [this, neg_pow, basisChangeMatrix_sub_one_pow_eq_zero, mul_zero]
  have hu : IsUnit (1 - (1 - basisChangeMatrix n d)) := hnil.isUnit_one_sub
  simpa using hu

/-- `M(n, d) * B(n, d) = 0`. -/
public theorem matM_mul_extremeBasisMatrix (n d : ℕ) :
    matM n d * extremeBasisMatrix n d = 0 := by
  rw [extremeBasisMatrix_eq_mul_basisChangeMatrix, ← Matrix.mul_assoc,
    matM_mul_nullBasisPrime, Matrix.zero_mul]

/-- **Claim 4.5** (`clm:extremebasis`, `lb.tex:122`): for any `n` and `d < n`, Construction 4
outputs a basis `B(n, d)` for the nullspace `ker M(n, d)`. -/
public noncomputable def extremeBasis (n d : ℕ) :
    Module.Basis {S : Finset (Fin n) // d < #S} ℝ (LinearMap.ker (matM n d).mulVecLin) := by
  let u := (isUnit_basisChangeMatrix n d).unit
  have hu : (u : Matrix _ _ ℝ) = basisChangeMatrix n d := rfl
  let colVec : {S : Finset (Fin n) // d < #S} → LinearMap.ker (matM n d).mulVecLin :=
    fun S ↦ ⟨fun T ↦ extremeBasisMatrix n d T S, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext U
      exact congrFun (congrFun (matM_mul_extremeBasisMatrix n d) U) S⟩
  have hB'R : extremeBasisMatrix n d = nullBasisPrime n d * (u : Matrix _ _ ℝ) := by
    rw [hu, extremeBasisMatrix_eq_mul_basisChangeMatrix]
  have hB' : nullBasisPrime n d = extremeBasisMatrix n d * (↑u⁻¹ : Matrix _ _ ℝ) := by
    rw [hB'R, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have hli : LinearIndependent ℝ colVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (extremeBasisMatrix n d) *ᵥ c = 0 := by
      ext T
      have hT := congrArg (fun v : LinearMap.ker (matM n d).mulVecLin ↦ v.1 T) hc
      simpa [colVec, Matrix.mulVec, dotProduct, mul_comm] using hT
    rw [hB'R, ← Matrix.mulVec_mulVec] at hmul
    have huc : u.1 *ᵥ c = 0 := by
      have hbp := Fintype.linearIndependent_iff.mp (nullBasisPrimeBasis n d).linearIndependent
        (u.1 *ᵥ c)
      ext S
      refine hbp ?_ S
      ext T
      simpa [nullBasisPrimeBasis, Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul T
    have hc0 : c = (u⁻¹).1 *ᵥ (u.1 *ᵥ c) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    intro S
    rw [hc0, huc, Matrix.mulVec_zero, Pi.zero_apply]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range colVec) := by
    rw [← (nullBasisPrimeBasis n d).span_eq, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    have heq : nullBasisPrimeBasis n d S =
        ∑ S', ((↑u⁻¹ : Matrix _ _ ℝ) S' S) • colVec S' := by
      ext T
      have hT := congrFun (congrFun hB' T) S
      simpa [colVec, nullBasisPrimeBasis, Matrix.mul_apply, mul_comm] using hT
    rw [heq]
    exact Submodule.sum_mem _ fun S' _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨S', rfl⟩)
  exact Module.Basis.mk hli hspan

/-! ### Asymmetric lower and upper bounds for `AND` (`thm:andlb`, `lem:andub`) -/

/-- The column `γ̄` of `B(n, d)` indexed by `[n] = Finset.univ` (`lb.tex:131`), for `d < n`. -/
def extremeTopCol {n d : ℕ} (hd : d < n) : Finset (Fin n) → ℤ :=
  fun Si ↦ extremeBasisInt n d Si ⟨univ, by simpa using hd⟩

/-- `γ̄` lies in `ker M(n, d)`. -/
theorem matM_mulVec_extremeTopCol {n d : ℕ} (hd : d < n) :
    matM n d *ᵥ (fun Si ↦ (extremeTopCol hd Si : ℝ)) = 0 := by
  ext U
  simpa [extremeTopCol, extremeBasisMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
    congrFun (congrFun (matM_mul_extremeBasisMatrix n d) U) ⟨univ, by simpa using hd⟩

/-- The `ℓ¹` norm of `γ̄` equals `2 ^ (d + 1)` (`lb.tex:133`). -/
theorem l1Norm_extremeTopCol {n d : ℕ} (hd : d < n) :
    l1Norm (fun Si ↦ (extremeTopCol hd Si : ℝ)) = (2 : ℝ) ^ (d + 1) := by
  let D₀ : Finset (Fin n) := dropFirst d (univ : Finset (Fin n))
  let T₀ : Finset (Fin n) := takeFirst d (univ : Finset (Fin n))
  have hT₀_card : #T₀ = d + 1 := card_takeFirst (by simpa using hd)
  have hsum : l1Norm (fun Si ↦ (extremeTopCol hd Si : ℝ)) =
      (#(univ.filter fun Si : Finset (Fin n) ↦ D₀ ⊆ Si) : ℝ) := by
    rw [l1Norm_eq_sum_of_support_subset _ (s := univ) (fun _ h ↦ absurd (mem_univ _) h)]
    simp only [extremeTopCol, extremeBasisInt, subset_univ, true_and, D₀]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Si _ ↦ ?_
    by_cases h : dropFirst d (univ : Finset (Fin n)) ⊆ Si <;> simp [h]
  have hcard : #(univ.filter fun Si : Finset (Fin n) ↦ D₀ ⊆ Si) = #(T₀.powerset) := by
    refine Finset.card_bij (fun Si _ ↦ Si \ D₀) ?_ ?_ ?_
    · intro Si _
      rw [mem_powerset]
      exact sdiff_subset_sdiff (subset_univ Si) Subset.rfl
    · intro S₁ h₁ S₂ h₂ heq
      rw [← union_sdiff_of_subset (mem_filter.mp h₁).2,
        ← union_sdiff_of_subset (mem_filter.mp h₂).2, heq]
    · intro V hV
      have hVD : Disjoint D₀ V := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hV)
      exact ⟨D₀ ∪ V, mem_filter.mpr ⟨mem_univ _, subset_union_left⟩, union_sdiff_cancel_left hVD⟩
  rw [hsum, hcard, card_powerset, hT₀_card, Nat.cast_pow, Nat.cast_ofNat]

/-- The inner product `⟨AND_n, γ̄⟩` equals `1`, hence is odd (`lb.tex:132`). -/
theorem inner_andFn_extremeTopCol {n d : ℕ} (hd : d < n) :
    ∑ Si : Finset (Fin n), ((andFn n (setToBitString Si)).toNat : ℤ) * extremeTopCol hd Si = 1 := by
  rw [Finset.sum_eq_single (univ : Finset (Fin n))]
  · have hand : andFn n (setToBitString univ) = true :=
      andBool_eq_true_iff.mpr fun i ↦ (setToBitString_eq_true_iff univ i).mpr (mem_univ i)
    simp only [hand, Bool.toNat_true, Nat.cast_one, one_mul, extremeTopCol, extremeBasisInt,
      subset_refl, dropFirst_subset, and_self, ↓reduceIte, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · intro Si _ hne
    have hfalse : andFn n (setToBitString Si) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      apply hne
      ext i
      have hi : i ∈ Si := (setToBitString_eq_true_iff Si i).mp (andBool_eq_true_iff.mp ht i)
      simp [hi]
    simp [hfalse]
  · exact fun h ↦ absurd (mem_univ _) h

/-- **Theorem 1.3 (exact threshold form)** (`thm:andlb`, `lb.tex:134–136`): for any `n, d` with
`d < n` and any `0 ≤ ε < 1 / 2^{d+2}`, every torus polynomial that `ε`-approximates `AND_n` has
total degree strictly greater than `d` (i.e., `d < tdeg_ε(AND_n)`). -/
public theorem lt_tdeg_andFn_of_lt {n d : ℕ} (hd : d < n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / (2 * (2 : ℝ) ^ (d + 1))) :
    d < tdeg ε (andFn n) := by
  refine lt_torusDegree_of_odd_int_ker (matM_mulVec_extremeTopCol hd) ?_ hε0 ?_
  · rw [inner_andFn_extremeTopCol hd]; exact odd_one
  · rwa [l1Norm_extremeTopCol hd]

/-- **Theorem 1.3 (asymptotic `Ω(log(1/ε))` form)** (`thm:andlb`, `intro.tex:158`, `lb.tex:4`):
there exists an absolute constant `c > 0` (namely `c = 1 / 3`) such that for every `n ≥ 1` and
every `0 < ε < 1 / 4` with `1 / 2^{n+1} ≤ ε`, every torus polynomial that `ε`-approximates `AND_n`
has degree at least `c · log₂(1 / ε)` (and `min n (c · log₂(1 / ε))` across all `0 < ε < 1 / 4`). -/
public theorem tdeg_andFn_ge_omega_log {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    min (n : ℝ) ((1 / 3 : ℝ) * Real.logb 2 (1 / ε)) ≤ (tdeg ε (andFn n) : ℝ) := by
  by_cases htiny : ε < 1 / (2 : ℝ) ^ (n + 1)
  · have hlt : n - 1 < tdeg ε (andFn n) := by
      refine lt_tdeg_andFn_of_lt (by omega) hε0.le ?_
      have hpow_eq : 2 * (2 : ℝ) ^ (n - 1 + 1) = (2 : ℝ) ^ (n + 1) := by
        rw [show n - 1 + 1 = n by omega, pow_succ, mul_comm]
      rwa [hpow_eq]
    have hge : (n : ℝ) ≤ (tdeg ε (andFn n) : ℝ) := by
      exact_mod_cast (show n ≤ tdeg ε (andFn n) by omega)
    exact (min_le_left _ _).trans hge
  · push Not at htiny
    refine (min_le_right _ _).trans ?_
    have hinv_gt4 : (4 : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε0]; linarith
    have hinv_le : 1 / ε ≤ (2 : ℝ) ^ (n + 1) := by
      rw [div_le_iff₀ hε0, mul_comm]
      have h := mul_le_mul_of_nonneg_right htiny (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
      simpa [one_div, inv_mul_cancel₀ (show ((2 : ℝ) ^ (n + 1)) ≠ 0 by positivity)] using h
    by_cases hε8 : (1 / 8 : ℝ) ≤ ε
    · have h0 : 0 < tdeg ε (andFn n) :=
        lt_tdeg_andFn_of_lt (by omega) hε0.le (by norm_num; linarith)
      have h1 : (1 : ℝ) ≤ (tdeg ε (andFn n) : ℝ) := by exact_mod_cast h0
      have hlog_le3 : Real.logb 2 (1 / ε) ≤ 3 := by
        have hle8 : 1 / ε ≤ (2 : ℝ) ^ (3 : ℕ) := by
          rw [div_le_iff₀ hε0]; norm_num; linarith
        calc Real.logb 2 (1 / ε)
            ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
              (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr hle8
          _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      linarith
    · push Not at hε8
      have hlog_gt3 : 3 < Real.logb 2 (1 / ε) := by
        have hgt8 : (2 : ℝ) ^ (3 : ℕ) < 1 / ε := by
          rw [lt_div_iff₀ hε0]; norm_num; linarith
        calc (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
          _ < Real.logb 2 (1 / ε) := Real.logb_lt_logb (by norm_num) (by norm_num) hgt8
      let k : ℕ := ⌈Real.logb 2 (1 / ε)⌉₊ - 1
      have hceil_ge4 : 4 ≤ ⌈Real.logb 2 (1 / ε)⌉₊ := by
        by_contra hlt
        have hle3 : (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) ≤ 3 := by
          exact_mod_cast (by omega : ⌈Real.logb 2 (1 / ε)⌉₊ ≤ 3)
        linarith [Nat.le_ceil (Real.logb 2 (1 / ε))]
      have hk_lt : (k : ℝ) < Real.logb 2 (1 / ε) := by
        have hsub : (k : ℝ) = (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) - 1 := by
          change ((⌈Real.logb 2 (1 / ε)⌉₊ - 1 : ℕ) : ℝ) = _
          rw [Nat.cast_sub (show 1 ≤ ⌈Real.logb 2 (1 / ε)⌉₊ by omega), Nat.cast_one]
        rw [hsub]
        have := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (1 / ε) by linarith)
        linarith
      have hpow_lt : (2 : ℝ) ^ k < 1 / ε := by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠
          1) (by positivity : 0 < 1 / ε),
          ← Real.rpow_natCast]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_lt
      have hk_le_n1 : k ≤ n := by
        have hlt_pow : (2 : ℝ) ^ k < (2 : ℝ) ^ (n + 1) := hpow_lt.trans_le hinv_le
        have : k < n + 1 := by
          by_contra hge
          have hpow_ge : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        omega
      let d : ℕ := k - 2
      have hd_lt : d < n := by omega
      have hd2 : d + 2 = k := by omega
      have hε_lt : ε < 1 / (2 * (2 : ℝ) ^ (d + 1)) := by
        have h2 : 2 * (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ k := by
          rw [← hd2]; ring
        rw [h2, lt_div_iff₀ (by positivity), mul_comm]
        exact (lt_div_iff₀ hε0).mp hpow_lt
      have hd_tdeg : d + 1 ≤ tdeg ε (andFn n) := lt_tdeg_andFn_of_lt hd_lt hε0.le hε_lt
      have hge_log : Real.logb 2 (1 / ε) - 2 ≤ ((d + 1 : ℕ) : ℝ) := by
        have hdk : ((d + 1 : ℕ) : ℝ) = (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) - 2 := by
          have : d + 1 = ⌈Real.logb 2 (1 / ε)⌉₊ - 2 := by omega
          rw [this, Nat.cast_sub (by omega)]
          norm_num
        rw [hdk]
        linarith [Nat.le_ceil (Real.logb 2 (1 / ε))]
      calc (1 / 3 : ℝ) * Real.logb 2 (1 / ε)
          ≤ Real.logb 2 (1 / ε) - 2 := by linarith
        _ ≤ ((d + 1 : ℕ) : ℝ) := hge_log
        _ ≤ (tdeg ε (andFn n) : ℝ) := by exact_mod_cast hd_tdeg

/-- Direct specialization of `tdeg_andFn_ge_omega_log` in the standard regime
`1 / 2^{n+1} ≤ ε < 1 / 4` (`thm:andlb`, `intro.tex:158`). -/
public theorem tdeg_andFn_ge_logb {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε_lb : 1 / (2 : ℝ) ^ (n + 1) ≤ ε) (hε1 : ε < 1 / 4) :
    (1 / 3 : ℝ) * Real.logb 2 (1 / ε) ≤ (tdeg ε (andFn n) : ℝ) := by
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε_lb
  have hmin := tdeg_andFn_ge_omega_log hn hε0 hε1
  have hle : (1 / 3 : ℝ) * Real.logb 2 (1 / ε) ≤ (n : ℝ) := by
    have hinv : 1 / ε ≤ (2 : ℝ) ^ (n + 1) := by
      rw [div_le_iff₀ hε0, mul_comm]
      have h := mul_le_mul_of_nonneg_right hε_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
      simpa [one_div, inv_mul_cancel₀ (show ((2 : ℝ) ^ (n + 1)) ≠ 0 by positivity)] using h
    have hlog : Real.logb 2 (1 / ε) ≤ (n : ℝ) + 1 := by
      calc Real.logb 2 (1 / ε)
          ≤ Real.logb 2 ((2 : ℝ) ^ (n + 1)) :=
            (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr hinv
        _ = (n : ℝ) + 1 := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rwa [min_eq_right hle] at hmin

/-- **Lemma 4.6** (`lem:andub`, Remark 1, `lb.tex:143`, Razborov 1987;
Bhrushundi–Hosseini–Lovett–Rao 2019, Lemma 14): for any `n ≥ 1` and `0 < ε < 1 / 4`,
`tdeg_ε(AND_n) ≤ O(log²(n / ε))` (explicitly `≤ 10 · log₂²(n / ε)`). -/
public theorem tdeg_andFn_le_logb_sq {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (tdeg ε (andFn n) : ℝ) ≤ 10 * (Real.logb 2 ((n : ℝ) / ε)) ^ 2 :=
  torusDegree_andBool_le_logb_sq hn hε0 hε1

/-! ### Subsection 4.1: The very small error case (`thm:tightlb`, `lb.tex:175`) -/

/-- For `t ≥ 1` and `1 ≤ i ≤ 2^t - 1`, `C(2^t, i)` is even (`lb.tex:195`). -/
private lemma even_choose_two_pow {t i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ t) :
    Even ((2 ^ t).choose i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpoly : ((1 : Polynomial (ZMod 2)) + Polynomial.X) ^ (2 ^ t) =
      1 + Polynomial.X ^ (2 ^ t) := by
    rw [add_pow_char_pow, one_pow]
  have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff i) hpoly
  rw [add_comm (1 : Polynomial (ZMod 2)) Polynomial.X, add_pow] at hcoeff
  have hcsum : ∀ s : Finset ℕ,
      (∑ m ∈ s, (Polynomial.X : Polynomial (ZMod 2)) ^ m * 1 ^ (2 ^ t - m) *
        ((2 ^ t).choose m : Polynomial (ZMod 2))).coeff i =
      ∑ m ∈ s, (if i = m then (1 : ZMod 2) else 0) * ((2 ^ t).choose m : ZMod 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s' hm ih =>
        rw [sum_insert hm, sum_insert hm, Polynomial.coeff_add, ih, one_pow, mul_one,
          ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  rw [hcsum] at hcoeff
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hcoeff
  have hlhs : (∑ m ∈ range (2 ^ t + 1),
      ((if i = m then (1 : ZMod 2) else 0) * ((2 ^ t).choose m : ZMod 2))) =
      ((2 ^ t).choose i : ZMod 2) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  have hrhs : (if i = 0 then (1 : ZMod 2) else 0) + (if i = 2 ^ t then 1 else 0) = 0 := by
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 2 ^ t := by omega
    simp [h0, h1]
  rw [hlhs, hrhs] at hcoeff
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  exact hcoeff

/-- For `n = 2^t` (`t ≥ 1`), the alternating vector `γ̄_S = (-1)^{|S|}` has odd inner product with
`MAJORITY_n` (`lb.tex:193–196`). -/
private lemma odd_inner_majority_two_pow {t : ℕ} (ht : 1 ≤ t) :
    Odd (∑ S : Finset (Fin (2 ^ t)),
      ((majorityFn (2 ^ t) (setToBitString S)).toNat : ℤ) * (-1 : ℤ) ^ #S) := by
  let n := 2 ^ t
  have hn2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hhalf : 1 ≤ (n + 1) / 2 := by omega
  have hgroup : (∑ S : Finset (Fin n),
      ((majorityFn n (setToBitString S)).toNat : ℤ) * (-1 : ℤ) ^ #S) =
      ∑ i ∈ Icc ((n + 1) / 2) n, (n.choose i : ℤ) * (-1 : ℤ) ^ i := by
    have hpow : (univ : Finset (Finset (Fin n))) = (univ : Finset (Fin n)).powerset := by
      ext S; simp
    rw [hpow, sum_powerset]
    have hrange : range (Fintype.card (Fin n) + 1) =
        range ((n + 1) / 2) ∪ Icc ((n + 1) / 2) n := by
      ext i; simp only [Fintype.card_fin, mem_range, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (range ((n + 1) / 2)) (Icc ((n + 1) / 2) n) := by
      rw [disjoint_left]; intro i h1 h2
      simp only [mem_range, mem_Icc] at h1 h2; omega
    simp only [card_univ]
    rw [hrange, sum_union hdisj]
    have hzero : ∑ i ∈ range ((n + 1) / 2),
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard i,
          ((majorityFn n (setToBitString S)).toNat : ℤ) * (-1 : ℤ) ^ #S = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun S hS ↦ ?_
      have hc : #S = i := (mem_powersetCard.mp hS).2
      have hf : majorityFn n (setToBitString S) = false := by
        rw [← Bool.not_eq_true, majority_eq_true_iff, weight_setToBitString, hc]
        have := mem_range.mp hi; omega
      simp [hf]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge := (mem_Icc.mp hi).1
    have h1 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard i,
        ((majorityFn n (setToBitString S)).toNat : ℤ) * (-1 : ℤ) ^ #S =
        ∑ _S ∈ (univ : Finset (Fin n)).powersetCard i, (-1 : ℤ) ^ i := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hc : #S = i := (mem_powersetCard.mp hS).2
      have ht : majorityFn n (setToBitString S) = true := by
        rw [majority_eq_true_iff, weight_setToBitString, hc]; exact hge
      simp [ht, hc]
    rw [h1, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hgroup]
  have hsplit : Icc ((n + 1) / 2) n = insert n (Ico ((n + 1) / 2) n) := by
    ext i; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)]
  have htop : Odd ((n.choose n : ℤ) * (-1 : ℤ) ^ n) := by
    rw [Nat.choose_self, Nat.cast_one, one_mul]
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h]
    exacts [odd_one, odd_neg_one]
  have hrest : Even (∑ i ∈ Ico ((n + 1) / 2) n, (n.choose i : ℤ) * (-1 : ℤ) ^ i) := by
    refine even_iff_two_dvd.mpr (Finset.dvd_sum fun i hi ↦ ?_)
    have hmem := mem_Ico.mp hi
    have hev : Even (n.choose i) := even_choose_two_pow (by omega) hmem.2
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp hev)) _
  exact htop.add_even hrest

/-- **Theorem 4.7, Part 1 (`AND`)** (`thm:tightlb`, `lb.tex:180`): for every `n ≥ 1` and every
`0 ≤ ε < 1 / 2^{n+1}`, `tdeg_ε(AND_n) = n` (every torus polynomial `ε`-approximating `AND_n` has
degree at least `n`, and the minimum degree equals `n`). -/
public theorem tdeg_andFn_eq_of_tiny_err {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / (2 : ℝ) ^ (n + 1)) :
    tdeg ε (andFn n) = n := by
  refine le_antisymm (torusDegree_le_card hε0 _) ?_
  have hlt : n - 1 < tdeg ε (andFn n) := by
    refine lt_tdeg_andFn_of_lt (by omega) hε0 ?_
    have hpow_eq : 2 * (2 : ℝ) ^ (n - 1 + 1) = (2 : ℝ) ^ (n + 1) := by
      rw [show n - 1 + 1 = n by omega, pow_succ, mul_comm]
    rwa [hpow_eq]
  omega

/-- **Theorem 4.7, Part 1 (`MAJORITY` at `n = 2^t`)** (`thm:tightlb`, `lb.tex:180, 194`): for every
`t ≥ 1` and `n = 2^t`, whenever `0 ≤ ε < 1 / 2^{n+1}`, `tdeg_ε(MAJORITY_n) = n`. -/
public theorem tdeg_majorityFn_pow_two_eq_of_tiny_err {t : ℕ} (ht : 1 ≤ t) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / (2 : ℝ) ^ (2 ^ t + 1)) :
    tdeg ε (majorityFn (2 ^ t)) = 2 ^ t := by
  set n := 2 ^ t
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  refine le_antisymm (torusDegree_le_card hε0 _) ?_
  have hd : n - 1 < n := by omega
  let γ : Finset (Fin n) → ℤ := fun S ↦ (-1 : ℤ) ^ (#S + n)
  have hγ_eq : γ = extremeTopCol hd := by
    ext S
    have hdrop : dropFirst (n - 1) (univ : Finset (Fin n)) = ∅ := by
      rw [← card_eq_zero, card_dropFirst, card_univ, Fintype.card_fin]
      omega
    simp [γ, extremeTopCol, extremeBasisInt, hdrop]
  have hlt : n - 1 < tdeg ε (majorityFn n) := by
    refine lt_torusDegree_of_odd_int_ker (hγ_eq ▸ matM_mulVec_extremeTopCol hd) ?_ hε0 ?_
    · have hsign : (∑ S : Finset (Fin n),
          ((majorityFn n (setToBitString S)).toNat : ℤ) * γ S) =
          (-1 : ℤ) ^ n * ∑ S : Finset (Fin n),
            ((majorityFn n (setToBitString S)).toNat : ℤ) * (-1 : ℤ) ^ #S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [γ, pow_add]; ring
      rw [hsign]
      have h1 : Odd ((-1 : ℤ) ^ n) := by
        rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h]
        exacts [odd_one, odd_neg_one]
      exact h1.mul (odd_inner_majority_two_pow ht)
    · rw [hγ_eq, l1Norm_extremeTopCol hd]
      have hpow_eq : 2 * (2 : ℝ) ^ (n - 1 + 1) = (2 : ℝ) ^ (n + 1) := by
        rw [show n - 1 + 1 = n by omega, pow_succ, mul_comm]
      rwa [hpow_eq]
  omega

/-- **Theorem 4.7, Part 1 (infinitely many `n`)** (`thm:tightlb`, `lb.tex:180–181`): there exist
infinitely many `n ≥ 1` such that for every `0 ≤ ε < 1 / 2^{n+1}`, both `AND_n` and `MAJORITY_n`
have exact torus approximation degree `n`. -/
public theorem tdeg_and_majority_eq_infinitely_many :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ ∀ ε : ℝ, 0 ≤ ε → ε < 1 / (2 : ℝ) ^ (n + 1) →
      tdeg ε (andFn n) = n ∧ tdeg ε (majorityFn n) = n} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ 2 ^ (k + 1))
    (fun a b h ↦ Nat.succ.inj (Nat.pow_right_injective (by norm_num) h)) ?_
  intro k
  refine ⟨Nat.one_le_two_pow, fun ε hε0 hε ↦
    ⟨tdeg_andFn_eq_of_tiny_err Nat.one_le_two_pow hε0 hε,
      tdeg_majorityFn_pow_two_eq_of_tiny_err (Nat.succ_pos k) hε0 hε⟩⟩

/-- **Theorem 4.7, Part 2 (asymmetric)** (`thm:tightlb`, `lb.tex:183–184`): for every `n ≥ 1`,
every `ε ≥ 1 / 2^{n+1}`, and every Boolean function `f : {0, 1}ⁿ → {0, 1}`, there exists a torus
polynomial `P` of total degree at most `n - 1` that `ε`-approximates `f`. -/
public theorem exists_torusApprox_deg_pred_of_ge {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 1 / (2 : ℝ) ^ (n + 1) ≤ ε) (f : BooleanFunction n) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ n - 1 ∧ IsTorusPolynomialApprox P ε f := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  suffices hle : tdeg ε f ≤ n - 1 by
    obtain ⟨P, hdeg, hP⟩ := exists_isTorusApprox_torusDegree hε0 f
    exact ⟨P, hdeg.trans hle, hP⟩
  by_contra hgt
  push Not at hgt
  have hd : n - 1 < n := by omega
  have hgood := (lt_tdeg_iff_forall_isGood n (n - 1) hε0 f).mp hgt
  let γ₀ : Finset (Fin n) → ℤ := fun S ↦ (-1 : ℤ) ^ #S
  let s : ℤ := ∑ S : Finset (Fin n), ((f (setToBitString S)).toNat : ℤ) * γ₀ S
  let zTop : ℤ := -((-1 : ℤ) ^ n * (s / 2))
  let Z : Finset (Fin n) → ℤ := fun S ↦ if S = univ then zTop else 0
  obtain ⟨γ, hker, hlt⟩ := hgood Z
  -- `ker M(n, n - 1)` is 1-dimensional, spanned by `S ↦ (-1)^{#S}`.
  let hbas := extremeBasis n (n - 1)
  have hunique : Subsingleton {S : Finset (Fin n) // n - 1 < #S} := by
    refine ⟨fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ ↦ Subtype.ext ?_⟩
    have hu₁ : S₁ = univ := eq_univ_of_card S₁
      (by have := card_le_univ S₁; rw [Fintype.card_fin] at this ⊢; omega)
    have hu₂ : S₂ = univ := eq_univ_of_card S₂
      (by have := card_le_univ S₂; rw [Fintype.card_fin] at this ⊢; omega)
    exact hu₁.trans hu₂.symm
  let topIdx : {S : Finset (Fin n) // n - 1 < #S} := ⟨univ, by simp; omega⟩
  have hmem : (⟨γ, by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩ :
      LinearMap.ker (matM n (n - 1)).mulVecLin) =
      (hbas.repr ⟨γ, by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩ topIdx) • hbas topIdx := by
    have hsum := (hbas.sum_repr ⟨γ, by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩).symm
    rwa [Fintype.sum_subsingleton _ topIdx] at hsum
  set c : ℝ := hbas.repr ⟨γ, by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩ topIdx *
    (-1 : ℝ) ^ n
  have hγ_form : ∀ S : Finset (Fin n), γ S = c * (γ₀ S : ℝ) := by
    intro S
    set r : ℝ := hbas.repr ⟨γ, by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩ topIdx
    have hS : γ S = r * (hbas topIdx).1 S :=
      congrArg (fun v : LinearMap.ker (matM n (n - 1)).mulVecLin ↦ v.1 S) hmem
    have hdrop : dropFirst (n - 1) (univ : Finset (Fin n)) = ∅ := by
      rw [← card_eq_zero, card_dropFirst, card_univ, Fintype.card_fin]; omega
    have hb : (hbas topIdx).1 S = (-1 : ℝ) ^ #S * (-1 : ℝ) ^ n := by
      simp [hbas, extremeBasis, extremeBasisMatrix, extremeBasisInt, topIdx, hdrop, pow_add]
    rw [hS, hb]
    simp only [c, r, γ₀, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  have hl1 : l1Norm γ = |c| * (2 : ℝ) ^ n := by
    have h1 : l1Norm γ = ∑ _S : Finset (Fin n), |c| :=
      Finset.sum_congr rfl fun S _ ↦ by simp [hγ_form S, γ₀, abs_mul]
    rw [h1, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_comm,
      Nat.cast_pow, Nat.cast_ofNat]
  have hdot_γ₀ : |dualTarget f Z ⬝ᵥ (fun S ↦ (γ₀ S : ℝ))| ≤ 1 / 2 := by
    have hfsum : ∑ S : Finset (Fin n), bitVal ℝ (f (setToBitString S)) * (γ₀ S : ℝ) = (s : ℝ) := by
      simp only [s, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      cases f (setToBitString S) <;> simp [bitVal]
    have hzsum : ∑ S : Finset (Fin n), (Z S : ℝ) * (γ₀ S : ℝ) = -((s / 2 : ℤ) : ℝ) := by
      rw [Finset.sum_eq_single (univ : Finset (Fin n))]
      · simp only [Z, ↓reduceIte, zTop, γ₀, card_univ, Fintype.card_fin, Int.cast_neg,
          Int.cast_mul, Int.cast_pow, Int.cast_one]
        have : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        linear_combination -((s / 2 : ℤ) : ℝ) * this
      · intro S _ hne; simp [Z, hne]
      · exact fun h ↦ absurd (mem_univ _) h
    have hval : dualTarget f Z ⬝ᵥ (fun S ↦ (γ₀ S : ℝ)) = ((s % 2 : ℤ) : ℝ) / 2 := by
      have hdiv : (2 * (s / 2) + s % 2 : ℤ) = s := Int.mul_ediv_add_emod s 2
      have hdiv_r : (s : ℝ) = 2 * ((s / 2 : ℤ) : ℝ) + ((s % 2 : ℤ) : ℝ) := by
        exact_mod_cast hdiv.symm
      calc dualTarget f Z ⬝ᵥ (fun S ↦ (γ₀ S : ℝ))
          = (∑ S, (Z S : ℝ) * (γ₀ S : ℝ)) +
              (1 / 2) * ∑ S, bitVal ℝ (f (setToBitString S)) * (γ₀ S : ℝ) :=
            dualTarget_dotProduct f Z (fun S ↦ (γ₀ S : ℝ))
        _ = -((s / 2 : ℤ) : ℝ) + (1 / 2) * (s : ℝ) := by rw [hzsum, hfsum]
        _ = ((s % 2 : ℤ) : ℝ) / 2 := by rw [hdiv_r]; ring
    rw [hval]
    have hmod0 : (0 : ℤ) ≤ s % 2 := Int.emod_nonneg s (by norm_num)
    have hmod1 : s % 2 ≤ 1 := by have := Int.emod_lt_of_pos s (by norm_num : (0 : ℤ) < 2); omega
    have hr0 : (0 : ℝ) ≤ ((s % 2 : ℤ) : ℝ) := by exact_mod_cast hmod0
    have hr1 : ((s % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hmod1
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hdot : |dualTarget f Z ⬝ᵥ γ| ≤ |c| * (1 / 2) := by
    have heq : dualTarget f Z ⬝ᵥ γ = c * (dualTarget f Z ⬝ᵥ (fun S ↦ (γ₀ S : ℝ))) := by
      simp only [dotProduct, hγ_form, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_left hdot_γ₀ (abs_nonneg c)
  have hle : |dualTarget f Z ⬝ᵥ γ| ≤ ε * l1Norm γ := by
    calc |dualTarget f Z ⬝ᵥ γ|
        ≤ |c| * (1 / 2) := hdot
      _ = (1 / (2 : ℝ) ^ (n + 1)) * (|c| * (2 : ℝ) ^ n) := by rw [pow_succ]; field_simp
      _ ≤ ε * (|c| * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hε (by positivity)
      _ = ε * l1Norm γ := by rw [hl1]
  linarith

/-- **Theorem 4.7, Part 2 (symmetric)** (`thm:tightlb`, `lb.tex:185`): for every `n ≥ 1`, every
`ε ≥ 1 / 2^{n+1}`, and every symmetric Boolean function `f : {0, 1}ⁿ → {0, 1}`, there exists a
*symmetric* torus polynomial `P` of total degree at most `n - 1` that `ε`-approximates `f`. -/
public theorem exists_symTorusApprox_deg_pred_of_ge {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 1 / (2 : ℝ) ^ (n + 1) ≤ ε) {f : BooleanFunction n} (hf : f.IsSymmetric) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ n - 1 ∧ IsSymTorusPolynomialApprox P ε f := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  obtain ⟨g₀, hg₀⟩ := hf.exists_eq_comp_weight
  let g : Fin (n + 1) → Bool := fun i ↦ g₀ i.1
  have hfg : ofWeightProfile g = f := funext fun a ↦ hg₀ a
  rw [← hfg]
  suffices hle : symTdeg ε (ofWeightProfile g) ≤ n - 1 by
    obtain ⟨P, hdeg, hP⟩ :=
      exists_isSymTorusApprox_symTorusDegree hε0 (isSymmetric_ofWeightProfile g)
    exact ⟨P, hdeg.trans hle, hP⟩
  by_contra hgt
  push Not at hgt
  let ψ₀ : Fin (n + 1) → ℤ := fun i ↦ (-1 : ℤ) ^ (i : ℕ) * (n.choose (i : ℕ) : ℤ)
  let s : ℤ := ∑ i : Fin (n + 1), ((g i).toNat : ℤ) * ψ₀ i
  let zTop : ℤ := -((-1 : ℤ) ^ n * (s / 2))
  let Z : Fin (n + 1) → ℤ := fun i ↦ if i = Fin.last n then zTop else 0
  obtain ⟨ψ, hker, hlt⟩ := (lt_symTorusDegree_iff n (n - 1) hε0 g).mp hgt Z
  -- Every `ψ ∈ ker M̂(n, n - 1)` satisfies `ψ i = (-1)^{n - i} * C(n, i) * ψ n`, i.e.,
  -- `ψ i = ((-1)^n * ψ n) * ψ₀ i`, by backwards induction on `j = n - 1, …, 0`.
  set c : ℝ := (-1 : ℝ) ^ n * ψ (Fin.last n)
  have hψ_form : ∀ i : Fin (n + 1), ψ i = c * (ψ₀ i : ℝ) := by
    suffices hdown : ∀ m ≤ n, ψ ⟨n - m, by omega⟩ = c * (ψ₀ ⟨n - m, by omega⟩ : ℝ) by
      intro i
      have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
      have heq : i = ⟨n - (n - (i : ℕ)), by omega⟩ := Fin.ext (by simp; omega)
      rw [heq]
      exact hdown (n - (i : ℕ)) (by omega)
    intro m
    induction m using Nat.strong_induction_on with
    | ind k ih =>
        rcases k with _ | m
        · intro _
          have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
          rw [hlast]
          simp only [c, ψ₀, Fin.val_last, Nat.choose_self, Nat.cast_one, mul_one, Int.cast_pow,
            Int.cast_neg, Int.cast_one]
          rw [mul_comm ((-1 : ℝ) ^ n) (ψ (Fin.last n)), mul_assoc, ← pow_add, ← two_mul,
            pow_mul, neg_one_sq, one_pow, mul_one]
        · intro hm
          let j : Fin (n - 1 + 1) := ⟨n - (m + 1), by omega⟩
          have hrow := congrFun hker j
          rw [binomialMatrix_mulVec_apply, Pi.zero_apply] at hrow
          let jFin : Fin (n + 1) := ⟨n - (m + 1), by omega⟩
          have hrow_split : ψ jFin +
              ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (jFin : ℕ) < (i : ℕ)),
                ((i : ℕ).choose (jFin : ℕ) : ℝ) * (c * (ψ₀ i : ℝ)) = 0 := by
            have h1 := Finset.add_sum_erase univ
              (fun i : Fin (n + 1) ↦ ((i : ℕ).choose (jFin : ℕ) : ℝ) * ψ i) (mem_univ jFin)
            change (∑ i : Fin (n + 1), ((i : ℕ).choose (jFin : ℕ) : ℝ) * ψ i) = 0 at hrow
            rw [← h1, Nat.choose_self, Nat.cast_one, one_mul] at hrow
            have herase : ∑ i ∈ univ.erase jFin, ((i : ℕ).choose (jFin : ℕ) : ℝ) * ψ i =
                ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (jFin : ℕ) < (i : ℕ)),
                  ((i : ℕ).choose (jFin : ℕ) : ℝ) * (c * (ψ₀ i : ℝ)) := by
              have hsub : univ.filter (fun i : Fin (n + 1) ↦ (jFin : ℕ) < (i : ℕ)) ⊆
                  univ.erase jFin := fun i hi ↦
                mem_erase.mpr ⟨fun h ↦ (lt_irrefl _) (h ▸ (mem_filter.mp hi).2), mem_univ i⟩
              rw [← Finset.sum_subset hsub]
              · refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hlt_i : n - (m + 1) < (i : ℕ) := (mem_filter.mp hi).2
                have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
                have heq_i : i = ⟨n - (n - (i : ℕ)), by omega⟩ := Fin.ext (by simp; omega)
                rw [heq_i, ih (n - (i : ℕ)) (by omega) (by omega)]
              · intro i hi hnot
                have hne : (i : ℕ) ≠ (jFin : ℕ) := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
                have hlt' : (i : ℕ) < (jFin : ℕ) := by
                  have : ¬((jFin : ℕ) < (i : ℕ)) := fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
                  omega
                rw [Nat.choose_eq_zero_of_lt hlt', Nat.cast_zero, zero_mul]
            rwa [herase] at hrow
          have hψ₀_orth : (ψ₀ jFin : ℝ) +
              ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (jFin : ℕ) < (i : ℕ)),
                ((i : ℕ).choose (jFin : ℕ) : ℝ) * (ψ₀ i : ℝ) = 0 := by
            have hfull : ∑ i ∈ range (n + 1),
                (i.choose (jFin : ℕ) : ℝ) * ((-1 : ℝ) ^ i * (n.choose i : ℝ)) = 0 := by
              have hsplit_r : ∑ i ∈ range (n + 1),
                  (i.choose (jFin : ℕ) : ℝ) * ((-1 : ℝ) ^ i * (n.choose i : ℝ)) =
                  ∑ k ∈ range (m + 2),
                    (-1 : ℝ) ^ ((jFin : ℕ) + k) *
                      ((n.choose (jFin : ℕ) : ℝ) * ((m + 1).choose k : ℝ)) := by
                have hsub_eq : n - (jFin : ℕ) = m + 1 := by simp [jFin]; omega
                have h1 : ∑ i ∈ range (n + 1),
                    (i.choose (jFin : ℕ) : ℝ) * ((-1 : ℝ) ^ i * (n.choose i : ℝ)) =
                    ∑ i ∈ Icc (jFin : ℕ) n,
                      (i.choose (jFin : ℕ) : ℝ) * ((-1 : ℝ) ^ i * (n.choose i : ℝ)) := by
                  have hinc : Icc (jFin : ℕ) n ⊆ range (n + 1) := fun i hi ↦
                    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
                  symm
                  refine Finset.sum_subset hinc fun i hi hnot ↦ ?_
                  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
                  have hlt' : i < (jFin : ℕ) := by rw [mem_Icc] at hnot; omega
                  simp [Nat.choose_eq_zero_of_lt hlt']
                rw [h1]
                refine Finset.sum_bij (fun i _ ↦ i - (jFin : ℕ)) ?_ ?_ ?_ ?_
                · intro i hi; have := mem_Icc.mp hi; rw [mem_range]; simp [jFin] at *; omega
                · intro a ha b hb h
                  have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hb).1; omega
                · intro k hk
                  have hk_lt := mem_range.mp hk
                  refine ⟨(jFin : ℕ) + k, mem_Icc.mpr ⟨by omega, by simp [jFin]; omega⟩, by omega⟩
                · intro i hi
                  have hji := (mem_Icc.mp hi).1
                  have hcm : n.choose i * i.choose (jFin : ℕ) =
                      n.choose (jFin : ℕ) * (n - (jFin : ℕ)).choose (i - (jFin : ℕ)) :=
                    Nat.choose_mul hji
                  have hcm_r : (i.choose (jFin : ℕ) : ℝ) * (n.choose i : ℝ) =
                      (n.choose (jFin : ℕ) : ℝ) * ((m + 1).choose (i - (jFin : ℕ)) : ℝ) := by
                    rw [← hsub_eq, mul_comm (i.choose _ : ℝ)]; exact_mod_cast hcm
                  rw [show (jFin : ℕ) + (i - (jFin : ℕ)) = i by omega, ← hcm_r]
                  ring
              rw [hsplit_r]
              have hfact : ∑ k ∈ range (m + 2),
                  (-1 : ℝ) ^ ((jFin : ℕ) + k) *
                    ((n.choose (jFin : ℕ) : ℝ) * ((m + 1).choose k : ℝ)) =
                  (-1 : ℝ) ^ (jFin : ℕ) * (n.choose (jFin : ℕ) : ℝ) *
                    ∑ k ∈ range (m + 1 + 1), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
              rw [hfact]
              have halt : ∑ k ∈ range (m + 1 + 1), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) =
                  ((-1 : ℝ) + 1) ^ (m + 1) := by
                rw [add_pow]
                exact Finset.sum_congr rfl fun k _ ↦ by simp
              rw [halt]
              simp
            have hfin : ∑ i : Fin (n + 1), ((i : ℕ).choose (jFin : ℕ) : ℝ) * (ψ₀ i : ℝ) = 0 := by
              simp only [ψ₀, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
                Int.cast_natCast]
              rw [Fin.sum_univ_eq_sum_range
                (fun k ↦ (k.choose (jFin : ℕ) : ℝ) * ((-1 : ℝ) ^ k * (n.choose k : ℝ)))]
              exact hfull
            have h1 := Finset.add_sum_erase univ
              (fun i : Fin (n + 1) ↦ ((i : ℕ).choose (jFin : ℕ) : ℝ) * (ψ₀ i : ℝ)) (mem_univ jFin)
            rw [← h1, Nat.choose_self, Nat.cast_one, one_mul] at hfin
            have herase : ∑ i ∈ univ.erase jFin, ((i : ℕ).choose (jFin : ℕ) : ℝ) * (ψ₀ i : ℝ) =
                ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (jFin : ℕ) < (i : ℕ)),
                  ((i : ℕ).choose (jFin : ℕ) : ℝ) * (ψ₀ i : ℝ) := by
              symm
              refine Finset.sum_subset
                (fun i hi ↦ mem_erase.mpr ⟨fun h ↦ (lt_irrefl _) (h ▸ (mem_filter.mp hi).2),
                  mem_univ i⟩)
                fun i hi hnot ↦ ?_
              have hne : (i : ℕ) ≠ (jFin : ℕ) := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
              have hlt' : (i : ℕ) < (jFin : ℕ) := by
                have : ¬((jFin : ℕ) < (i : ℕ)) := fun h ↦ hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
                omega
              simp [Nat.choose_eq_zero_of_lt hlt']
            rwa [herase] at hfin
          have hmul_c := congrArg (c * ·) hψ₀_orth
          simp only [mul_add, Finset.mul_sum, mul_zero] at hmul_c
          have hsum_eq : ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (jFin : ℕ) < (i : ℕ)),
              ((i : ℕ).choose (jFin : ℕ) : ℝ) * (c * (ψ₀ i : ℝ)) =
              ∑ i ∈ univ.filter (fun i : Fin (n + 1) ↦ (jFin : ℕ) < (i : ℕ)),
                c * (((i : ℕ).choose (jFin : ℕ) : ℝ) * (ψ₀ i : ℝ)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_eq] at hrow_split
          change ψ jFin = c * (ψ₀ jFin : ℝ)
          linarith
  have hl1 : l1Norm ψ = |c| * (2 : ℝ) ^ n := by
    have h1 : l1Norm ψ = |c| * ∑ i : Fin (n + 1), (n.choose (i : ℕ) : ℝ) := by
      have hψ_eq : ψ = fun i ↦ c * (ψ₀ i : ℝ) := funext hψ_form
      rw [hψ_eq, l1Norm_const_mul,
        l1Norm_eq_sum_of_support_subset _ (s := univ) (fun _ h ↦ absurd (mem_univ _) h)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ψ₀, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [abs_of_nonneg (Nat.cast_nonneg (n.choose (i : ℕ)) : (0 : ℝ) ≤ _)]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℝ)), ← Nat.cast_sum,
      Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  have hdot_ψ₀ : |symDualTarget g Z ⬝ᵥ (fun i ↦ (ψ₀ i : ℝ))| ≤ 1 / 2 := by
    have hgsum : ∑ i : Fin (n + 1), bitVal ℝ (g i) * (ψ₀ i : ℝ) = (s : ℝ) := by
      simp only [s, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      refine Finset.sum_congr rfl fun i _ ↦ by cases g i <;> simp [bitVal]
    have hzsum : ∑ i : Fin (n + 1), (Z i : ℝ) * (ψ₀ i : ℝ) = -((s / 2 : ℤ) : ℝ) := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp only [Z, ↓reduceIte, zTop, ψ₀, Fin.val_last, Nat.choose_self, Nat.cast_one, mul_one,
          Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_one]
        have : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        linear_combination -((s / 2 : ℤ) : ℝ) * this
      · intro i _ hne; simp [Z, hne]
      · exact fun h ↦ absurd (mem_univ _) h
    have hval : symDualTarget g Z ⬝ᵥ (fun i ↦ (ψ₀ i : ℝ)) = ((s % 2 : ℤ) : ℝ) / 2 := by
      have hdiv : (s : ℝ) = 2 * ((s / 2 : ℤ) : ℝ) + ((s % 2 : ℤ) : ℝ) := by
        exact_mod_cast (Int.mul_ediv_add_emod s 2).symm
      calc symDualTarget g Z ⬝ᵥ (fun i ↦ (ψ₀ i : ℝ))
          = (∑ i, (Z i : ℝ) * (ψ₀ i : ℝ)) + (1 / 2) * ∑ i, bitVal ℝ (g i) * (ψ₀ i : ℝ) :=
            symDualTarget_dotProduct g Z (fun i ↦ (ψ₀ i : ℝ))
        _ = -((s / 2 : ℤ) : ℝ) + (1 / 2) * (s : ℝ) := by rw [hzsum, hgsum]
        _ = ((s % 2 : ℤ) : ℝ) / 2 := by rw [hdiv]; ring
    rw [hval]
    have hr0 : (0 : ℝ) ≤ ((s % 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg s (by norm_num)
    have hr1 : ((s % 2 : ℤ) : ℝ) ≤ 1 := by
      have := Int.emod_lt_of_pos s (by norm_num : (0 : ℤ) < 2)
      exact_mod_cast (by omega : s % 2 ≤ 1)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hle : |symDualTarget g Z ⬝ᵥ ψ| ≤ ε * l1Norm ψ := by
    have heq : symDualTarget g Z ⬝ᵥ ψ = c * (symDualTarget g Z ⬝ᵥ (fun i ↦ (ψ₀ i : ℝ))) := by
      simp only [dotProduct, hψ_form, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc |symDualTarget g Z ⬝ᵥ ψ|
        = |c| * |symDualTarget g Z ⬝ᵥ (fun i ↦ (ψ₀ i : ℝ))| := by rw [heq, abs_mul]
      _ ≤ |c| * (1 / 2) := mul_le_mul_of_nonneg_left hdot_ψ₀ (abs_nonneg c)
      _ = (1 / (2 : ℝ) ^ (n + 1)) * (|c| * (2 : ℝ) ^ n) := by rw [pow_succ]; field_simp
      _ ≤ ε * (|c| * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hε (by positivity)
      _ = ε * l1Norm ψ := by rw [hl1]
  exact (not_le_of_gt hlt) hle

end Papers.arxiv_2607_12346
