module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.Grassmannian

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Monad

/-!
# Reed–Muller Preliminaries and Lifted Affine-Invariant Codes

This module formalizes Section 2 (`main.tex:405-465`) of `arXiv:2605.22813`:

## Main results

* `rmCode_minDist_ge` and `rmCode_rate_le`: **Fact 2.1** (`fact: rm distance`) — the minimum
  relative Hamming distance of $\mathrm{RM}[n, q, d]$ is at least $q^{-d / (q - 1)}$ and its rate
  is at most $\binom{n + d}{d} / q^n$, proved unconditionally on `Cslib.Code.reedMuller`.
* `rmCode_isAffineInvariant`, `restrictedFamily_rmCode`,
  `affineRestrictedFamily_eq_restrictedFamily`, `liftedCode_isAffineInvariant`, and
  `restrictedFamily_liftedCode`: affine invariance and restriction consistency of Reed–Muller and
  lifted affine-invariant codes.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset MvPolynomial

section ReducedPolynomials

variable {F : Type*} [Field F] [Fintype F]

/-- Degree reduction of a single exponent modulo `q - 1`: sends `0 ↦ 0` and positive `e` to
`1 + (e - 1) % (q - 1) < q`. -/
private def reduceExp (q e : ℕ) : ℕ :=
  if e = 0 then 0 else 1 + (e - 1) % (q - 1)

private theorem reduceExp_zero (q : ℕ) : reduceExp q 0 = 0 := rfl

private theorem reduceExp_lt {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : reduceExp q e < q := by
  unfold reduceExp
  split_ifs with h
  · omega
  · have hpos : 0 < q - 1 := by omega
    have hlt := Nat.mod_lt (e - 1) hpos
    omega

private theorem reduceExp_le (q e : ℕ) : reduceExp q e ≤ e := by
  unfold reduceExp
  split_ifs with h
  · omega
  · have hle := Nat.mod_le (e - 1) (q - 1)
    omega

private theorem pow_reduceExp_eq (x : F) (e : ℕ) :
    x ^ reduceExp (Fintype.card F) e = x ^ e := by
  unfold reduceExp
  split_ifs with h
  · subst h; rfl
  · by_cases hx : x = 0
    · subst hx
      rw [zero_pow (by omega), zero_pow h]
    · have hq : 2 ≤ Fintype.card F := card_field_ge_two F
      have hfermat : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
      have hdiv : (e - 1) = (Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) +
          (e - 1) % (Fintype.card F - 1) := (Nat.div_add_mod (e - 1) (Fintype.card F - 1)).symm
      have he : e = (1 + (e - 1) % (Fintype.card F - 1)) +
          (Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) := by omega
      conv_rhs => rw [he, pow_add, pow_mul, hfermat, one_pow, mul_one]

/-- A multivariate polynomial is reduced if every monomial has individual degree `< |F|`. -/
private def IsReducedPoly {n : ℕ} (P : MvPolynomial (Fin n) F) : Prop :=
  ∀ m ∈ P.support, ∀ i : Fin n, m i < Fintype.card F

/-- Reduction of `P : MvPolynomial (Fin n) F` modulo `X_i^q - X_i`. -/
private noncomputable def reducePoly {n : ℕ} (P : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  ∑ m ∈ P.support,
    MvPolynomial.monomial (m.mapRange (reduceExp (Fintype.card F)) (reduceExp_zero _)) (P.coeff m)

private theorem eval_reducePoly {n : ℕ} (P : MvPolynomial (Fin n) F) (x : Fin n → F) :
    MvPolynomial.eval x (reducePoly P) = MvPolynomial.eval x P := by
  unfold reducePoly
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finsupp.mapRange_apply, pow_reduceExp_eq]
  · intro _ _; simp
  · intro _ _; simp

private theorem isReducedPoly_reducePoly {n : ℕ} (P : MvPolynomial (Fin n) F) :
    IsReducedPoly (reducePoly P) := by
  classical
  intro m hm i
  unfold reducePoly at hm
  have hmem := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨m', -, hm'⟩ := hmem
  have hmeq : m = m'.mapRange (reduceExp (Fintype.card F)) (reduceExp_zero _) :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  rw [hmeq, Finsupp.mapRange_apply]
  exact reduceExp_lt (card_field_ge_two F) (m' i)

private theorem totalDegree_reducePoly_le {n : ℕ} (P : MvPolynomial (Fin n) F) :
    (reducePoly P).totalDegree ≤ P.totalDegree := by
  classical
  unfold reducePoly
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hle : (m.mapRange (reduceExp (Fintype.card F)) (reduceExp_zero _)).sum (fun _ e ↦ e) ≤
      m.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _),
      Finsupp.sum_of_support_subset _ (Finset.subset_univ _)]
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finsupp.mapRange_apply]
      exact reduceExp_le (Fintype.card F) (m i)
    · intro _ _; rfl
    · intro _ _; rfl
  exact hle.trans (MvPolynomial.le_totalDegree hm)

/-- Convexity inequality: for `q ≥ 2` and `0 ≤ k ≤ q - 1`,
`q ^ (-(k : ℝ) / (q - 1)) ≤ 1 - (k : ℝ) / q`. -/
private theorem rpow_neg_div_le_one_sub {q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q - 1) :
    (q : ℝ) ^ (-(k : ℝ) / ((q : ℝ) - 1)) ≤ 1 - (k : ℝ) / (q : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let t : ℝ := (k : ℝ) / ((q : ℝ) - 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one hqm1_pos]
    have : (k : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
    exact this
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log (q : ℝ)))
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
    Real.exp_log hq0] at hconv
  have hlhs : (q : ℝ) ^ (-(k : ℝ) / ((q : ℝ) - 1)) = Real.exp (t * -Real.log (q : ℝ)) := by
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    simp only [t]
    ring
  have hrhs : (1 - t) + t * (q : ℝ)⁻¹ = 1 - (k : ℝ) / (q : ℝ) := by
    simp only [t]
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
    have hqm1ne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_pos
    field_simp
    ring
  linarith

/-- Induction proving the exact exponential distance bound for every nonzero reduced polynomial. -/
private theorem relHammingNorm_ge_of_isReducedPoly [DecidableEq F] :
    ∀ {n d : ℕ} (P : MvPolynomial (Fin n) F),
      IsReducedPoly P → P.totalDegree ≤ d → P ≠ 0 →
      (Fintype.card F : ℝ) ^ (-(d : ℝ) / ((Fintype.card F : ℝ) - 1)) ≤
        (hammingNorm (fun x ↦ MvPolynomial.eval x P) : ℝ) / ((Fintype.card F : ℝ) ^ n)
  | 0, d, P, _, _, hP0 => by
    have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by linarith
    have hexp_le0 : -(d : ℝ) / ((Fintype.card F : ℝ) - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by linarith)
    have hrpow_le1 : (Fintype.card F : ℝ) ^ (-(d : ℝ) / ((Fintype.card F : ℝ) - 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq1 hexp_le0
    have heval0 : MvPolynomial.eval (Fin.elim0 : Fin 0 → F) P ≠ 0 := by
      intro hzero
      apply hP0
      have hC : MvPolynomial.C (P.coeff 0) = P :=
        (MvPolynomial.isEmptyRingEquiv F (Fin 0)).symm_apply_apply P
      have hcoeff : P.coeff 0 = 0 := by
        rw [← hC, MvPolynomial.eval_C] at hzero
        exact hzero
      rw [← hC, hcoeff, map_zero]
    have hnorm : hammingNorm (fun x : Fin 0 → F ↦ MvPolynomial.eval x P) = 1 := by
      unfold hammingNorm
      have hflt : (Finset.univ.filter fun x : Fin 0 → F ↦ MvPolynomial.eval x P ≠ 0) =
          Finset.univ := by
        ext x
        have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        simp [hx, heval0]
      rw [hflt, Finset.card_univ, Fintype.card_unique]
    rw [hnorm, pow_zero, Nat.cast_one, div_one]
    exact hrpow_le1
  | n + 1, d, P, hred, hdeg, hP0 => by
    let Q := MvPolynomial.finSuccEquiv F n P
    have hQ0 : Q ≠ 0 := by
      intro h
      exact hP0 ((MvPolynomial.finSuccEquiv F n).map_eq_zero_iff.mp h)
    let k := Q.natDegree
    let L := Q.leadingCoeff
    have hL0 : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    have hcoeff_supp : ∀ (j : ℕ) (m' : Fin n →₀ ℕ), m' ∈ (Q.coeff j).support →
        Finsupp.cons j m' ∈ P.support := by
      intro j m' hm'
      rw [MvPolynomial.mem_support_iff] at hm' ⊢
      have hEq : (Q.coeff j).coeff m' = P.coeff (Finsupp.cons j m') :=
        MvPolynomial.finSuccEquiv_coeff_coeff m' P j
      rwa [← hEq]
    have hk_lt_q : k < Fintype.card F := by
      obtain ⟨m', hm'⟩ := MvPolynomial.support_nonempty.mpr hL0
      have hmem := hcoeff_supp k m' hm'
      have hlt := hred (Finsupp.cons k m') hmem 0
      simpa using hlt
    have hk_le_d : k ≤ d := by
      obtain ⟨m', hm'⟩ := MvPolynomial.support_nonempty.mpr hL0
      have hmem := hcoeff_supp k m' hm'
      have htd := MvPolynomial.le_totalDegree hmem
      have hsum : (Finsupp.cons k m').sum (fun _ e ↦ e) = k + m'.sum (fun _ e ↦ e) := by
        simp [Finsupp.sum_cons]
      omega
    have hL_red : IsReducedPoly L := fun m' hm' i ↦ by
      have hmem := hcoeff_supp k m' hm'
      have hlt := hred (Finsupp.cons k m') hmem i.succ
      simpa using hlt
    have hL_deg : L.totalDegree ≤ d - k := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro m' hm'
      have hmem := hcoeff_supp k m' hm'
      have htd := MvPolynomial.le_totalDegree hmem
      have hsum : (Finsupp.cons k m').sum (fun _ e ↦ e) = k + m'.sum (fun _ e ↦ e) := by
        simp [Finsupp.sum_cons]
      omega
    have hIH := relHammingNorm_ge_of_isReducedPoly L hL_red hL_deg hL0
    have hfiber : ∀ y : Fin n → F, MvPolynomial.eval y L ≠ 0 →
        Fintype.card F - k ≤ (Finset.univ.filter fun a : F ↦
          MvPolynomial.eval (Fin.cons a y) P ≠ 0).card := by
      intro y hy
      let py : Polynomial F := Q.map (MvPolynomial.eval y)
      have hpy_eval : ∀ a : F, py.eval a = MvPolynomial.eval (Fin.cons a y) P := fun a ↦ by
        simpa [py, Q] using (MvPolynomial.eval_eq_eval_mv_eval' y a P).symm
      have hpy_coeff_k : py.coeff k ≠ 0 := by
        rw [Polynomial.coeff_map]
        exact hy
      have hpy_deg : py.natDegree = k :=
        le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero hpy_coeff_k)
      have hpy_ne : py ≠ 0 := by
        intro h0
        apply hpy_coeff_k
        simp [h0]
      have hroots : (Finset.univ.filter fun a : F ↦ MvPolynomial.eval (Fin.cons a y) P = 0).card ≤
          k := by
        rw [← hpy_deg]
        calc
          (Finset.univ.filter fun a : F ↦ MvPolynomial.eval (Fin.cons a y) P = 0).card
            ≤ py.roots.toFinset.card := by
              refine Finset.card_le_card fun a ha ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hpy_ne, Polynomial.IsRoot, hpy_eval]
              exact ha
          _ ≤ py.roots.card := Multiset.toFinset_card_le _
          _ ≤ py.natDegree := Polynomial.card_roots' py
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
        (p := fun a : F ↦ MvPolynomial.eval (Fin.cons a y) P = 0)
      simp only [Finset.card_univ, ne_eq] at hsum ⊢
      omega
    have hnorm_ge : (Fintype.card F - k) * hammingNorm (fun y ↦ MvPolynomial.eval y L) ≤
        hammingNorm (fun x ↦ MvPolynomial.eval x P) := by
      let e : F × (Fin n → F) ≃ (Fin (n + 1) → F) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun x ↦ (x 0, Fin.tail x)
          left_inv := fun ⟨a, y⟩ ↦ by ext <;> simp
          right_inv := fun x ↦ Fin.cons_self_tail x }
      have hcard_eq : hammingNorm (fun x ↦ MvPolynomial.eval x P) =
          (Finset.univ.filter fun p : F × (Fin n → F) ↦
            MvPolynomial.eval (Fin.cons p.1 p.2) P ≠ 0).card := by
        unfold hammingNorm
        refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ h ↦ e.symm.injective h) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          simpa [e] using hx
        · intro p hp
          refine ⟨e p, ?_, e.symm_apply_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [hcard_eq]
      let Ynz : Finset (Fin n → F) := Finset.univ.filter fun y ↦ MvPolynomial.eval y L ≠ 0
      calc
        (Fintype.card F - k) * hammingNorm (fun y ↦ MvPolynomial.eval y L)
          = ∑ _y ∈ Ynz, (Fintype.card F - k) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∑ y ∈ Ynz, (Finset.univ.filter fun a : F ↦
              MvPolynomial.eval (Fin.cons a y) P ≠ 0).card :=
            Finset.sum_le_sum fun y hy ↦ hfiber y (Finset.mem_filter.mp hy).2
        _ ≤ (Finset.univ.filter fun p : F × (Fin n → F) ↦
              MvPolynomial.eval (Fin.cons p.1 p.2) P ≠ 0).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_le_card_of_injOn (fun x ↦ (x.2, x.1)) ?_ ?_
            · rintro ⟨y, a⟩ hya
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
                true_and] at hya
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hya.2⟩)
            · rintro ⟨y₁, a₁⟩ _ ⟨y₂, a₂⟩ _ h
              simp only [Prod.mk.injEq] at h
              exact Sigma.ext h.2 (heq_of_eq h.1)
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    have hq_pow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := card_field_pow_pos F n
    have hconv := rpow_neg_div_le_one_sub (card_field_ge_two F) (Nat.le_pred_of_lt hk_lt_q)
    have hadd_exp : -(d : ℝ) / ((Fintype.card F : ℝ) - 1) =
        -(k : ℝ) / ((Fintype.card F : ℝ) - 1) +
          -((d - k : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
      rw [Nat.cast_sub hk_le_d]
      ring
    have hnorm_geR : ((Fintype.card F - k : ℕ) : ℝ) *
        (hammingNorm (fun y ↦ MvPolynomial.eval y L) : ℝ) ≤
        (hammingNorm (fun x ↦ MvPolynomial.eval x P) : ℝ) := by
      exact_mod_cast hnorm_ge
    have hsubR : ((Fintype.card F - k : ℕ) : ℝ) / (Fintype.card F : ℝ) =
        1 - (k : ℝ) / (Fintype.card F : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hk_lt_q), sub_div, div_self (ne_of_gt hq_pos)]
    calc
      (Fintype.card F : ℝ) ^ (-(d : ℝ) / ((Fintype.card F : ℝ) - 1))
        = (Fintype.card F : ℝ) ^ (-(k : ℝ) / ((Fintype.card F : ℝ) - 1)) *
            (Fintype.card F : ℝ) ^ (-((d - k : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1)) := by
          rw [hadd_exp, Real.rpow_add hq_pos]
      _ ≤ (1 - (k : ℝ) / (Fintype.card F : ℝ)) *
            ((hammingNorm (fun y ↦ MvPolynomial.eval y L) : ℝ) / ((Fintype.card F : ℝ) ^ n)) :=
          mul_le_mul hconv hIH (Real.rpow_nonneg (le_of_lt hq_pos) _) (by
            have : (k : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast le_of_lt hk_lt_q
            have : (k : ℝ) / (Fintype.card F : ℝ) ≤ 1 := (div_le_one hq_pos).mpr this
            linarith)
      _ = (((Fintype.card F - k : ℕ) : ℝ) *
            (hammingNorm (fun y ↦ MvPolynomial.eval y L) : ℝ)) /
            ((Fintype.card F : ℝ) ^ (n + 1)) := by
          rw [← hsubR, pow_succ', div_mul_div_comm]
      _ ≤ (hammingNorm (fun x ↦ MvPolynomial.eval x P) : ℝ) /
            ((Fintype.card F : ℝ) ^ (n + 1)) := by
          gcongr

end ReducedPolynomials

section Fact21

/-- Stars-and-bars cardinality of bounded-sum tuples:
`#{α : Fin n → ℕ | ∑ i, α i ≤ d} = Nat.choose (n + d) d`. -/
private theorem card_bounded_tuples (n d : ℕ) :
    ((Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter
      fun α : Fin n → ℕ ↦ ∑ i : Fin n, α i ≤ d).card = Nat.choose (n + d) d := by
  induction n generalizing d with
  | zero =>
    have h1 : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (d + 1)).filter
        fun α : Fin 0 → ℕ ↦ ∑ i : Fin 0, α i ≤ d) = {Fin.elim0} := by
      ext α
      have hα : α = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hα
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton,
        iff_true]
      exact ⟨fun i ↦ Fin.elim0 i, by simp⟩
    rw [h1, Finset.card_singleton, zero_add, Nat.choose_self]
  | succ n ih =>
    induction d with
    | zero =>
      have h1 : ((Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.range 1).filter
          fun α : Fin (n + 1) → ℕ ↦ ∑ i : Fin (n + 1), α i ≤ 0) = {fun _ ↦ 0} := by
        ext α
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_one_iff,
          Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Finset.mem_singleton]
        constructor
        · rintro ⟨h, _⟩; funext i; exact h i
        · rintro rfl; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [h1, Finset.card_singleton, add_zero, Nat.choose_zero_right]
    | succ d ihd =>
      let S := (Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.range (d + 2)).filter
        fun α : Fin (n + 1) → ℕ ↦ ∑ i : Fin (n + 1), α i ≤ d + 1
      let S₀ := S.filter fun α ↦ α 0 = 0
      let S₁ := S.filter fun α ↦ α 0 ≠ 0
      have hsplit : S₀.card + S₁.card = S.card := Finset.card_filter_add_card_filter_not _
      have hS₀ : S₀.card = ((Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 2)).filter
          fun β : Fin n → ℕ ↦ ∑ i : Fin n, β i ≤ d + 1).card := by
        refine Finset.card_bij (fun α _ ↦ Fin.tail α) (fun α hα ↦ ?_) ?_ ?_
        · simp only [S₀, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα ⊢
          refine ⟨fun i ↦ hα.1.1 i.succ, ?_⟩
          have hsum := Fin.sum_univ_succ α
          rw [hα.2, zero_add] at hsum
          simpa [Fin.tail, ← hsum] using hα.1.2
        · intro α₁ h₁ α₂ h₂ htail
          have h01 : α₁ 0 = 0 := (Finset.mem_filter.mp h₁).2
          have h02 : α₂ 0 = 0 := (Finset.mem_filter.mp h₂).2
          rw [← Fin.cons_self_tail α₁, ← Fin.cons_self_tail α₂, h01, h02, htail]
        · intro β hβ
          refine ⟨Fin.cons 0 β, ?_, by ext i; simp⟩
          simp only [S₀, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hβ ⊢
          refine ⟨⟨fun i ↦ Fin.cases (by simp) (fun j ↦ by simpa using hβ.1 j) i, ?_⟩, rfl⟩
          rw [Fin.sum_univ_succ]
          simpa using hβ.2
      have hS₁ : S₁.card = ((Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.range (d + 1)).filter
          fun β : Fin (n + 1) → ℕ ↦ ∑ i : Fin (n + 1), β i ≤ d).card := by
        refine Finset.card_bij (fun α _ ↦ Fin.cons (α 0 - 1) (Fin.tail α)) (fun α hα ↦ ?_) ?_ ?_
        · simp only [S₁, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα ⊢
          have hsum := Fin.sum_univ_succ α
          have hpos : 1 ≤ α 0 := Nat.pos_of_ne_zero hα.2
          have hle_tail : ∀ i : Fin n, α i.succ ≤ d := fun i ↦ by
            have hmem : α i.succ ≤ ∑ j : Fin n, α j.succ :=
              Finset.single_le_sum (f := fun j : Fin n ↦ α j.succ) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)
            omega
          refine ⟨?_, ?_⟩
          · intro i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp only [Fin.cons_zero]; have := hα.1.1 0; omega
            · simp only [Fin.cons_succ, Fin.tail]; have := hle_tail j; omega
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
            omega
        · intro α₁ h₁ α₂ h₂ heq
          have h10 : 1 ≤ α₁ 0 := Nat.pos_of_ne_zero (Finset.mem_filter.mp h₁).2
          have h20 : 1 ≤ α₂ 0 := Nat.pos_of_ne_zero (Finset.mem_filter.mp h₂).2
          have h0 : α₁ 0 - 1 = α₂ 0 - 1 := by simpa using congrFun heq 0
          have ht : Fin.tail α₁ = Fin.tail α₂ := funext fun j ↦ by
            simpa using congrFun heq j.succ
          rw [← Fin.cons_self_tail α₁, ← Fin.cons_self_tail α₂, show α₁ 0 = α₂ 0 by omega, ht]
        · intro β hβ
          refine ⟨Fin.cons (β 0 + 1) (Fin.tail β), ?_, ?_⟩
          · simp only [S₁, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hβ ⊢
            have hsum := Fin.sum_univ_succ β
            refine ⟨⟨?_, ?_⟩, by simp⟩
            · intro i
              refine Fin.cases ?_ (fun j ↦ ?_) i
              · simp only [Fin.cons_zero]; have := hβ.1 0; omega
              · simp only [Fin.cons_succ, Fin.tail]; have := hβ.1 j.succ; omega
            · rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
              omega
          · simp [Fin.cons_self_tail]
      have hres : S.card = Nat.choose (n + (d + 1)) (d + 1) + Nat.choose (n + 1 + d) d := by
        rw [← hsplit, hS₀, hS₁, ih (d + 1), ihd]
      change S.card = Nat.choose (n + 1 + (d + 1)) (d + 1)
      rw [hres, show n + (d + 1) = n + d + 1 by omega, show n + 1 + d = n + d + 1 by omega,
        show n + 1 + (d + 1) = (n + d + 1) + 1 by omega, add_comm, ← Nat.choose_succ_succ]

/-- Dimension upper bound for $\mathrm{RM}[n, q, d]$:
$\dim_{\mathbb{F}_q} \mathrm{RM}[n, q, d] \le \binom{n + d}{d}$. -/
theorem finrank_rmCode_le {F : Type*} [Field F] (n d : ℕ) :
    Module.finrank F (Cslib.Code.reedMuller F n d) ≤ Nat.choose (n + d) d := by
  classical
  let T : Finset (Fin n → ℕ) := (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter
    fun α : Fin n → ℕ ↦ ∑ i : Fin n, α i ≤ d
  let mons : Finset ((Fin n → F) → F) := T.image fun α ↦
    fun x : Fin n → F ↦
      MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1)
  have hsub : Cslib.Code.reedMuller F n d ≤ Submodule.span F (mons : Set ((Fin n → F) → F)) := by
    intro f hf
    obtain ⟨P, hPdeg, rfl⟩ := Cslib.Code.mem_reedMuller.mp hf
    have hPeq : P = ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * MvPolynomial.monomial m 1 := by
      conv_lhs => rw [P.as_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    have hfun : (fun x ↦ MvPolynomial.eval x P) =
        ∑ m ∈ P.support, P.coeff m • (fun x ↦ MvPolynomial.eval x (MvPolynomial.monomial m 1)) := by
      ext x
      conv_lhs => rw [hPeq]
      simp [map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun i ↦ m i, ?_, ?_⟩
    · simp only [T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      have htd := (MvPolynomial.le_totalDegree hm).trans hPdeg
      have hsum_eq : ∑ i : Fin n, m i = m.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _)]
        intro _ _; rfl
      refine ⟨fun i ↦ ?_, by omega⟩
      have hle : m i ≤ ∑ j : Fin n, m j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    · ext x
      congr 2
      ext i
      simp
  calc
    Module.finrank F (Cslib.Code.reedMuller F n d)
      ≤ Module.finrank F (Submodule.span F (mons : Set ((Fin n → F) → F))) :=
        Submodule.finrank_mono hsub
    _ ≤ mons.card := by simpa using finrank_span_le_card (R := F) (mons : Set ((Fin n → F) → F))
    _ ≤ T.card := Finset.card_image_le
    _ = Nat.choose (n + d) d := card_bounded_tuples n d

variable {F : Type*} [Field F] [Fintype F]

/-- **Fact 2.1 (Minimum Distance)** (`fact: rm distance`, `main.tex:413-418`):
The relative minimum distance of $\mathrm{RM}[n, q, d]$ satisfies
$\delta(\mathrm{RM}[n, q, d]) \ge q^{-d / (q - 1)}$. -/
theorem rmCode_minDist_ge (n d : ℕ) :
    (Fintype.card F : ℝ) ^ (-(d : ℝ) / ((Fintype.card F : ℝ) - 1)) ≤
      codeMinDist (rmCode F d n) := by
  classical
  have hnt : (rmCode F d n).Nontrivial := by
    refine ⟨0, Submodule.zero_mem _, fun _ ↦ 1, ?_, ?_⟩
    · simpa using Cslib.Code.eval_mem_reedMuller (F := F) (m := n) (d := d) (P := 1) (by simp)
    · intro h
      have h01 : (0 : F) = 1 := congrFun h 0
      exact zero_ne_one h01
  obtain ⟨f, hf, g, hg, hfg, heq⟩ := exists_codeMinDist_pair hnt
  rw [← heq]
  have hsub : (f - g) ∈ Cslib.Code.reedMuller F n d := (Cslib.Code.reedMuller F n d).sub_mem hf hg
  obtain ⟨P, hPdeg, hPeval⟩ := Cslib.Code.mem_reedMuller.mp hsub
  let Q := reducePoly P
  have hQred : IsReducedPoly Q := isReducedPoly_reducePoly P
  have hQdeg : Q.totalDegree ≤ d := (totalDegree_reducePoly_le P).trans hPdeg
  have hQeval : (fun x ↦ MvPolynomial.eval x Q) = f - g := by
    ext x
    rw [eval_reducePoly]
    exact congrFun hPeval x
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hfg
    ext x
    have : (f - g) x = 0 := by rw [← hQeval, h0]; simp
    exact sub_eq_zero.mp this
  have hbound := relHammingNorm_ge_of_isReducedPoly Q hQred hQdeg hQ0
  rw [hQeval] at hbound
  rw [relHammingDist_eq_div]
  have hdist_eq : hammingDist f g = hammingNorm (f - g) := by
    simp only [hammingDist, hammingNorm, Pi.sub_apply, sub_ne_zero]
  rw [hdist_eq]
  exact hbound

/-- Cardinality upper bound `|RM[n, q, d]| ≤ q ^ Nat.choose (n + d) d`. -/
theorem ncard_rmCode_le (n d : ℕ) :
    (rmCode F d n).ncard ≤ Fintype.card F ^ Nat.choose (n + d) d := by
  classical
  have hcard : (rmCode F d n).ncard = Fintype.card (Cslib.Code.reedMuller F n d) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl
  rw [hcard, Module.card_eq_pow_finrank (K := F) (V := Cslib.Code.reedMuller F n d)]
  exact Nat.pow_le_pow_right Fintype.card_pos (finrank_rmCode_le n d)

/-- **Fact 2.1 (Rate)** (`fact: rm distance`, `main.tex:413-418`):
The rate of $\mathrm{RM}[n, q, d]$ satisfies
$\frac{\log_q |\mathrm{RM}[n, q, d]|}{q^n} \le \frac{\binom{n + d}{d}}{q^n}$. -/
theorem rmCode_rate_le (n d : ℕ) :
    Real.logb (Fintype.card F : ℝ) ((rmCode F d n).ncard : ℝ) / ((Fintype.card F : ℝ) ^ n) ≤
      ((Nat.choose (n + d) d : ℕ) : ℝ) / ((Fintype.card F : ℝ) ^ n) := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hpos_pow : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := card_field_pow_pos F n
  have hcard_pos : (0 : ℝ) < ((rmCode F d n).ncard : ℝ) := by
    have hne : (rmCode F d n).Nonempty := ⟨0, Submodule.zero_mem _⟩
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hne
  have hle : ((rmCode F d n).ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ Nat.choose (n + d) d := by
    exact_mod_cast ncard_rmCode_le (F := F) n d
  have hlog : Real.logb (Fintype.card F : ℝ) ((rmCode F d n).ncard : ℝ) ≤
      ((Nat.choose (n + d) d : ℕ) : ℝ) := by
    calc
      Real.logb (Fintype.card F : ℝ) ((rmCode F d n).ncard : ℝ)
        ≤ Real.logb (Fintype.card F : ℝ) ((Fintype.card F : ℝ) ^ Nat.choose (n + d) d) :=
          Real.logb_le_logb_of_le hq1 hcard_pos hle
      _ = ((Nat.choose (n + d) d : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]
  exact div_le_div_of_nonneg_right hlog (le_of_lt hpos_pow)

end Fact21

section AffineInvarianceOfRMAndLifted

variable {F : Type*} [Field F]

/-- Precomposing a polynomial of total degree `≤ d` with an affine map `T : F^m →ᵃ F^n` produces a
polynomial of total degree `≤ d`. -/
theorem eval_comp_affineMap_mem_rmCode {m n d : ℕ} {f : (Fin n → F) → F}
    (hf : f ∈ rmCode F d n) (T : (Fin m → F) →ᵃ[F] (Fin n → F)) :
    (f ∘ T) ∈ rmCode F d m := by
  obtain ⟨P, hPdeg, rfl⟩ := Cslib.Code.mem_reedMuller.mp hf
  let coordPoly : Fin n → MvPolynomial (Fin m) F := fun i ↦
    MvPolynomial.C (T 0 i) +
      ∑ j : Fin m, MvPolynomial.C (T.linear (Pi.single j 1) i) * MvPolynomial.X j
  have hcoord_deg : ∀ i : Fin n, (coordPoly i).totalDegree ≤ 1 := fun i ↦ by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  have hcoord_eval : ∀ (z : Fin m → F) (i : Fin n),
      MvPolynomial.eval z (coordPoly i) = T z i := fun z i ↦ by
    simp only [coordPoly, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
    have hT : T z = T.linear z + T 0 := by
      have h := T.map_vadd 0 z
      simpa [vadd_eq_add] using h
    have hz : z = ∑ j : Fin m, z j • Pi.single j (1 : F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : T.linear z = ∑ j : Fin m, z j • T.linear (Pi.single j 1) := by
      conv_lhs => rw [hz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    rw [hT, Pi.add_apply, hlin, Finset.sum_apply, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  refine Cslib.Code.mem_reedMuller.mpr ⟨MvPolynomial.bind₁ coordPoly P, ?_, ?_⟩
  · have hdeg := MvPolynomial.totalDegree_bind₁_le hcoord_deg P
    simpa using hdeg.trans (by omega : P.totalDegree * 1 ≤ d)
  · ext z
    have haeval : ∀ (p : MvPolynomial (Fin m) F), MvPolynomial.aeval z p = MvPolynomial.eval z p :=
      fun _ ↦ rfl
    have h1 := MvPolynomial.aeval_bind₁ z coordPoly P
    simpa [Function.comp_apply, haeval, hcoord_eval] using h1

/-- $\mathrm{RM}[n, q, d]$ is affine-invariant (`main.tex:410`). -/
theorem rmCode_isAffineInvariant (n d : ℕ) : IsAffineInvariant (rmCode F d n) := by
  rw [isAffineInvariant_iff]
  intro f hf T
  exact eval_comp_affineMap_mem_rmCode hf T

/-- For any affine-invariant family `C`, the affine-restricted family equals the linear-restricted
family (`main.tex:398`). -/
theorem affineRestrictedFamily_eq_restrictedFamily {n k : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) :
    affineRestrictedFamily C k = restrictedFamily C k := by
  ext g
  constructor
  · intro hg
    obtain ⟨f, hf, U, rfl⟩ := mem_affineRestrictedFamily_iff.mp hg
    let W : LinearSubspaceK F n k := ⟨U.1.direction, U.2.2⟩
    let x₀ : Fin n → F := U.2.1.some
    let transl : (Fin n → F) →ᵃ[F] (Fin n → F) :=
      { toFun := fun x ↦ x + x₀
        linear := LinearMap.id
        map_vadd' := fun p v ↦ by simp only [vadd_eq_add, LinearMap.id_apply]; abel }
    refine mem_restrictedFamily_iff.mpr
      ⟨f ∘ transl, (isAffineInvariant_iff C).mp hC f hf transl, W, ?_⟩
    ext z
    rw [restrictAffine_apply, restrictLinear_apply, Function.comp_apply, affineEmbed_eq_add]
    rfl
  · intro hg
    obtain ⟨f, hf, W, rfl⟩ := mem_restrictedFamily_iff.mp hg
    let U : AffineSubspaceK F n k :=
      ⟨W.1.toAffineSubspace, ⟨⟨0, W.1.zero_mem⟩, by
        rw [Submodule.toAffineSubspace_direction]; exact W.2⟩⟩
    let L₁ : (Fin k → F) →ₗ[F] (Fin n → F) := linearEmbed W
    let L₂ : (Fin k → F) →ₗ[F] (Fin n → F) := (affineEmbed U).linear
    have haff : ∀ z : Fin k → F, affineEmbed U z = L₂ z + affineEmbed U 0 := fun z ↦ by
      have h := (affineEmbed U).map_vadd 0 z
      simpa [vadd_eq_add] using h
    have hL₂_inj : Function.Injective L₂ := by
      intro z₁ z₂ h
      apply affineEmbed_injective U
      rw [haff z₁, haff z₂, h]
    obtain ⟨A, hA⟩ := exists_linearEquiv_comp_eq L₂ L₁ hL₂_inj (linearEmbed_injective W)
    let transl : (Fin n → F) →ᵃ[F] (Fin n → F) :=
      { toFun := fun x ↦ A x - A (affineEmbed U 0)
        linear := A.toLinearMap
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, LinearEquiv.coe_toLinearMap, map_add]; abel }
    refine mem_affineRestrictedFamily_iff.mpr
      ⟨f ∘ transl, (isAffineInvariant_iff C).mp hC f hf transl, U, ?_⟩
    ext z
    rw [restrictLinear_apply, restrictAffine_apply, Function.comp_apply]
    congr 1
    change L₁ z = A (affineEmbed U z) - A (affineEmbed U 0)
    rw [haff z, map_add, hA z]
    abel

/-- For $k \le n$, restricting $\mathrm{RM}[n, q, d]$ to $k$-dimensional linear subspaces yields
$\mathrm{RM}[k, q, d]$. -/
theorem restrictedFamily_rmCode {n k : ℕ} (hkn : k ≤ n) (d : ℕ) :
    restrictedFamily (rmCode F d n) k = rmCode F d k := by
  ext g
  constructor
  · intro hg
    obtain ⟨f, hf, W, rfl⟩ := mem_restrictedFamily_iff.mp hg
    have heq : restrictLinear f W = f ∘ (linearEmbed W).toAffineMap := by
      ext z; simp [restrictLinear_apply]
    rw [heq]
    exact eval_comp_affineMap_mem_rmCode hf (linearEmbed W).toAffineMap
  · intro hg
    let emb : (Fin k → F) →ₗ[F] (Fin n → F) :=
      { toFun := fun z i ↦ if h : i.1 < k then z ⟨i.1, h⟩ else 0
        map_add' := fun x y ↦ by ext i; by_cases h : i.1 < k <;> simp [h]
        map_smul' := fun c x ↦ by ext i; by_cases h : i.1 < k <;> simp [h] }
    have hemb_inj : Function.Injective emb := by
      intro z₁ z₂ h
      ext j
      have hj := congrFun h ⟨j.1, j.2.trans_le hkn⟩
      simpa [emb, j.2] using hj
    let W : LinearSubspaceK F n k := ⟨LinearMap.range emb, by
      rw [LinearMap.finrank_range_of_inj hemb_inj, Module.finrank_pi, Fintype.card_fin]⟩
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W.1
    let projW : (Fin n → F) →ₗ[F] (Fin k → F) :=
      (linearParam W).symm.toLinearMap.comp
        ((LinearMap.fst F W.1 U).comp (Submodule.prodEquivOfIsCompl W.1 U hU).symm.toLinearMap)
    have hproj : ∀ z, projW (linearEmbed W z) = z := fun z ↦ by
      have hpair : (Submodule.prodEquivOfIsCompl W.1 U hU).symm (linearEmbed W z) =
          (linearParam W z, 0) := by
        apply (Submodule.prodEquivOfIsCompl W.1 U hU).injective
        rw [LinearEquiv.apply_symm_apply, linearEmbed_apply]
        change ((linearParam W z : W.1) : Fin n → F) = ((linearParam W z : W.1) : Fin n → F) + 0
        simp
      change (linearParam W).symm ((LinearMap.fst F W.1 U)
        ((Submodule.prodEquivOfIsCompl W.1 U hU).symm (linearEmbed W z))) = z
      rw [hpair]
      simp
    refine mem_restrictedFamily_iff.mpr ⟨g ∘ projW.toAffineMap,
      eval_comp_affineMap_mem_rmCode hg projW.toAffineMap, W, ?_⟩
    ext z
    simp [restrictLinear_apply, hproj]

/-- Any affine map `U : F^r →ᵃ F^k` (`r ≤ k`) factors as `S ∘ A` where `S : F^r →ᵃ F^k` is an
injective affine map and `A : F^r →ᵃ F^r` is affine. -/
private theorem exists_inj_affine_factor {r k : ℕ} (hrk : r ≤ k)
    (U : (Fin r → F) →ᵃ[F] (Fin k → F)) :
    ∃ (S : (Fin r → F) →ᵃ[F] (Fin k → F)) (A : (Fin r → F) →ᵃ[F] (Fin r → F)),
      Function.Injective S ∧ ∀ z, S (A z) = U z := by
  let D : Submodule F (Fin k → F) := LinearMap.range U.linear
  have hD_le : Module.finrank F D ≤ r := by
    calc
      Module.finrank F D ≤ Module.finrank F (Fin r → F) := LinearMap.finrank_range_le U.linear
      _ = r := by rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨U₀, hU₀⟩ := Submodule.exists_isCompl D
  have hfinU₀ : Module.finrank F U₀ = k - Module.finrank F D := by
    have ha := Submodule.finrank_add_eq_of_isCompl hU₀
    rw [Module.finrank_pi, Fintype.card_fin] at ha
    omega
  let bU₀ := Module.finBasisOfFinrankEq F U₀ hfinU₀
  let s := r - Module.finrank F D
  let E : Submodule F (Fin k → F) :=
    Submodule.span F (Set.range fun j : Fin s ↦ (bU₀ ⟨j.1, by omega⟩ : Fin k → F))
  have hlinE : LinearIndependent F (fun j : Fin s ↦ (bU₀ ⟨j.1, by omega⟩ : Fin k → F)) := by
    have h1 : LinearIndependent F (fun j : Fin s ↦ bU₀ ⟨j.1, by omega⟩) :=
      bU₀.linearIndependent.comp (fun j : Fin s ↦ ⟨j.1, by omega⟩)
        (fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    exact h1.map' U₀.subtype (LinearMap.ker_eq_bot.mpr U₀.injective_subtype)
  have hEU₀ : E ≤ U₀ := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩; exact (bU₀ ⟨j.1, by omega⟩).2)
  have hdisj : Disjoint D E := hU₀.disjoint.mono_right hEU₀
  let V : LinearSubspaceK F k r := ⟨D ⊔ E, by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq D E
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_eq_card hlinE,
      Fintype.card_fin] at hadd
    omega⟩
  have hDV : D ≤ V.1 := le_sup_left
  let S : (Fin r → F) →ᵃ[F] (Fin k → F) :=
    { toFun := fun z ↦ linearEmbed V z + U 0
      linear := linearEmbed V
      map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add]; abel }
  have hS_inj : Function.Injective S := fun z₁ z₂ h ↦ by
    change linearEmbed V z₁ + U 0 = linearEmbed V z₂ + U 0 at h
    exact linearEmbed_injective V (add_right_cancel h)
  let A_lin : (Fin r → F) →ₗ[F] (Fin r → F) :=
    (linearParam V).symm.toLinearMap.comp (U.linear.codRestrict V.1 fun z ↦ hDV ⟨z, rfl⟩)
  refine ⟨S, A_lin.toAffineMap, hS_inj, fun z ↦ ?_⟩
  change linearEmbed V ((linearParam V).symm ⟨U.linear z, hDV ⟨z, rfl⟩⟩) + U 0 = U z
  rw [linearEmbed_apply, LinearEquiv.apply_symm_apply]
  have hU := U.map_vadd 0 z
  simpa [vadd_eq_add] using hU.symm

/-- For an affine-invariant base code `C`, its `n`-dimensional lift `liftedCode C n` is
affine-invariant (`main.tex:457`). -/
theorem liftedCode_isAffineInvariant {r n : ℕ} (hrn : r ≤ n) {C : Set ((Fin r → F) → F)}
    (hC : IsAffineInvariant C) : IsAffineInvariant (liftedCode C n) := by
  rw [isAffineInvariant_iff]
  intro f hf T
  rw [mem_liftedCode_iff]
  intro U hU
  obtain ⟨S, A, hS_inj, hSA⟩ := exists_inj_affine_factor hrn (T.comp U)
  have hfS : (f ∘ S) ∈ C := (mem_liftedCode_iff.mp hf) S hS_inj
  have hfSA : ((f ∘ S) ∘ A) ∈ C := (isAffineInvariant_iff C).mp hC (f ∘ S) hfS A
  convert hfSA using 1
  ext z
  simp [Function.comp_apply, hSA z]

/-- For an affine-invariant base code `C` and `r ≤ k ≤ n`, restricting `liftedCode C n` to
`k`-dimensional subspaces yields `liftedCode C k` (`main.tex:463`). -/
theorem restrictedFamily_liftedCode {r k n : ℕ} (hrk : r ≤ k) (hkn : k ≤ n)
    {C : Set ((Fin r → F) → F)} (hC : IsAffineInvariant C) :
    restrictedFamily (liftedCode C n) k = liftedCode C k := by
  ext g
  constructor
  · intro hg
    obtain ⟨f, hf, W, rfl⟩ := mem_restrictedFamily_iff.mp hg
    rw [mem_liftedCode_iff]
    intro U hU
    let T : (Fin r → F) →ᵃ[F] (Fin n → F) := (linearEmbed W).toAffineMap.comp U
    have hT_inj : Function.Injective T := (linearEmbed_injective W).comp hU
    have hmem := (mem_liftedCode_iff.mp hf) T hT_inj
    convert hmem using 1
    ext z
    simp [restrictLinear_apply, T]
  · intro hg
    let emb : (Fin k → F) →ₗ[F] (Fin n → F) :=
      { toFun := fun z i ↦ if h : i.1 < k then z ⟨i.1, h⟩ else 0
        map_add' := fun x y ↦ by ext i; by_cases h : i.1 < k <;> simp [h]
        map_smul' := fun c x ↦ by ext i; by_cases h : i.1 < k <;> simp [h] }
    have hemb_inj : Function.Injective emb := by
      intro z₁ z₂ h
      ext j
      have hj := congrFun h ⟨j.1, j.2.trans_le hkn⟩
      simpa [emb, j.2] using hj
    let W : LinearSubspaceK F n k := ⟨LinearMap.range emb, by
      rw [LinearMap.finrank_range_of_inj hemb_inj, Module.finrank_pi, Fintype.card_fin]⟩
    obtain ⟨U₀, hU₀⟩ := Submodule.exists_isCompl W.1
    let projW : (Fin n → F) →ₗ[F] (Fin k → F) :=
      (linearParam W).symm.toLinearMap.comp
        ((LinearMap.fst F W.1 U₀).comp (Submodule.prodEquivOfIsCompl W.1 U₀ hU₀).symm.toLinearMap)
    have hproj : ∀ z, projW (linearEmbed W z) = z := fun z ↦ by
      have hpair : (Submodule.prodEquivOfIsCompl W.1 U₀ hU₀).symm (linearEmbed W z) =
          (linearParam W z, 0) := by
        apply (Submodule.prodEquivOfIsCompl W.1 U₀ hU₀).injective
        rw [LinearEquiv.apply_symm_apply, linearEmbed_apply]
        change ((linearParam W z : W.1) : Fin n → F) = ((linearParam W z : W.1) : Fin n → F) + 0
        simp
      change (linearParam W).symm ((LinearMap.fst F W.1 U₀)
        ((Submodule.prodEquivOfIsCompl W.1 U₀ hU₀).symm (linearEmbed W z))) = z
      rw [hpair]
      simp
    refine mem_restrictedFamily_iff.mpr ⟨g ∘ projW.toAffineMap, ?_, W, ?_⟩
    · rw [mem_liftedCode_iff]
      intro T _
      obtain ⟨S, A, hS_inj, hSA⟩ := exists_inj_affine_factor hrk (projW.toAffineMap.comp T)
      have hgS : (g ∘ S) ∈ C := (mem_liftedCode_iff.mp hg) S hS_inj
      have hgSA : ((g ∘ S) ∘ A) ∈ C := (isAffineInvariant_iff C).mp hC (g ∘ S) hgS A
      convert hgSA using 1
      ext z
      simp [Function.comp_apply, hSA z]
    · ext z
      simp [restrictLinear_apply, hproj]

end AffineInvarianceOfRMAndLifted

end Papers.arxiv_2605_22813
