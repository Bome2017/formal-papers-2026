module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36088.CyclotomicEval

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Factorization Bridge and Minimal Polynomial Verification

This module provides a verified Vieta-polynomial checker in $\mathbb{Z}[\zeta_m][w]$, extracts
`verlindePoly`, `verlindeIntPoly`, `distinctRoots`, `rootMult`, `kMin`, and `minimalVerlindePoly`
from checked factor specifications, converts factors to reduced characteristic polynomials via
reciprocal scaling, and proves $\mathbb{Q}$-irreducibility of monic quadratics and cubics via
modular root-absence certificates.

## Main declarations

* `Papers.«arxiv-2609.36088».intToRev`, `Papers.«arxiv-2609.36088».vietaRev`,
  `Papers.«arxiv-2609.36088».checkFactorSpec`: computable Vieta and multiplicity checker.
* `Papers.«arxiv-2609.36088».verlindePoly_eq_of_checkFactorSpec`,
  `Papers.«arxiv-2609.36088».verlindeIntPoly_eq_of_checkFactorSpec`,
  `Papers.«arxiv-2609.36088».distinctRoots_eq_of_checkFactorSpec`,
  `Papers.«arxiv-2609.36088».kMin_eq_of_checkFactorSpec`,
  `Papers.«arxiv-2609.36088».rootMult_eq_of_checkFactorSpec`,
  `Papers.«arxiv-2609.36088».sum_distinctRoots_eq_of_checkFactorSpec`: extraction of all Binet
  and minimal-recursion spectral data from `checkFactorSpec`.
* `Papers.«arxiv-2609.36088».intRecipUnnorm`,
  `Papers.«arxiv-2609.36088».minimalVerlindePoly_eq_of_checkFactorSpec`: explicit integer
  reciprocal characteristic polynomials.
* `Papers.«arxiv-2609.36088».irreducible_rat_of_monic_noRoot_mod`: $\mathbb{Q}$-irreducibility
  for degree 2 and 3 monic integer polynomials.

## Source correspondence

* Supports Section 6 (`ex:N3m4` through `ex:N8m10`) of `JKS_SUN_26Sep_AK.tex` (`arXiv:2609.36088`).
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Vieta polynomial arithmetic in $\mathbb{Z}[\zeta_m][w]$ -/

/-- Canonical normal-form encoding of an integer constant in `trimZerosRev` format. -/
@[expose] def intToRev (c : ℤ) : List ℤ :=
  if c = 0 then [] else [c]

@[simp]
theorem evalRev_intToRev (z : ℂ) (c : ℤ) : evalRev z (intToRev c) = (c : ℂ) := by
  by_cases hc : c = 0 <;> simp [intToRev, hc]

/-- Computes the coefficients (highest degree first) of $\prod_{r \in \text{roots}} (w - r)$
in $\mathbb{Z}[\zeta_m][w]$ modulo `X ^ qTail.length + qTail`. -/
@[expose] def vietaRev (qTail : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => [[1]]
  | r :: rs =>
    let p := vietaRev qTail rs
    let xp := p ++ [[]]
    let rp := [] :: p.map (fun c ↦ mulRev qTail c r)
    List.zipWith subRev xp rp

/-- Evaluates a highest-degree-first polynomial with coefficients in $\mathbb{Z}[\zeta_m]$ at
`w : ℂ` with $\zeta_m = z$. -/
def evalPolyRev (z w : ℂ) : List (List ℤ) → ℂ
  | [] => 0
  | c :: cs => evalRev z c * w ^ cs.length + evalPolyRev z w cs

@[simp]
theorem evalPolyRev_nil (z w : ℂ) : evalPolyRev z w [] = 0 := by rfl

@[simp]
theorem evalPolyRev_cons (z w : ℂ) (c : List ℤ) (cs : List (List ℤ)) :
    evalPolyRev z w (c :: cs) = evalRev z c * w ^ cs.length + evalPolyRev z w cs := by rfl

private lemma evalPolyRev_append (z w : ℂ) (u v : List (List ℤ)) :
    evalPolyRev z w (u ++ v) = evalPolyRev z w u * w ^ v.length + evalPolyRev z w v := by
  induction u with
  | nil => simp
  | cons c u ih =>
    simp only [List.cons_append, evalPolyRev_cons, List.length_append, ih, pow_add]
    ring

private lemma evalPolyRev_map_mulRev {z : ℂ} (qTail : List ℤ)
    (hq : z ^ qTail.length + evalRev z qTail = 0) (w : ℂ) (r : List ℤ) (p : List (List ℤ)) :
    evalPolyRev z w (p.map fun c ↦ mulRev qTail c r) = evalRev z r * evalPolyRev z w p := by
  induction p with
  | nil => simp
  | cons c p ih =>
    simp only [List.map_cons, evalPolyRev_cons, List.length_map, evalRev_mulRev qTail hq, ih]
    ring

private lemma evalPolyRev_zipWith_subRev (z w : ℂ) :
    ∀ {u v : List (List ℤ)}, u.length = v.length →
      evalPolyRev z w (List.zipWith subRev u v) = evalPolyRev z w u - evalPolyRev z w v
  | [], [], _ => by simp
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: u, b :: v, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    have hlen : (List.zipWith subRev u v).length = u.length := by
      simp [List.length_zipWith, h]
    simp only [List.zipWith_cons_cons, evalPolyRev_cons, hlen, h, evalRev_subRev,
      evalPolyRev_zipWith_subRev z w h]
    ring

/-- Correctness of `vietaRev`: evaluating `vietaRev qTail roots` at `w` gives
$\prod_{r \in \text{roots}} (w - r)$. -/
theorem evalPolyRev_vietaRev {z : ℂ} (qTail : List ℤ)
    (hq : z ^ qTail.length + evalRev z qTail = 0) (roots : List (List ℤ)) (w : ℂ) :
    evalPolyRev z w (vietaRev qTail roots) = (roots.map fun r ↦ w - evalRev z r).prod := by
  induction roots with
  | nil => simp [vietaRev]
  | cons r rs ih =>
    simp only [vietaRev, List.map_cons, List.prod_cons, ← ih]
    have hlen : (vietaRev qTail rs ++ [[]]).length =
        ([] :: (vietaRev qTail rs).map fun c ↦ mulRev qTail c r).length := by
      simp
    rw [evalPolyRev_zipWith_subRev z w hlen, evalPolyRev_append]
    simp only [List.length_singleton, pow_one, evalPolyRev_cons, List.length_nil, pow_zero,
      evalRev_nil, zero_mul, add_zero, evalPolyRev_nil, List.length_map,
      evalPolyRev_map_mulRev qTail hq]
    ring

theorem evalPolyRev_map_intToRev (z w : ℂ) (cs : List ℤ) :
    evalPolyRev z w (cs.map intToRev) = ((revCoeffsToPoly cs).map (Int.castRingHom ℂ)).eval w := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, evalPolyRev_cons, List.length_map, evalRev_intToRev, ih,
      revCoeffsToPoly_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp

/-! ### Boolean factor specification checker -/

/-- Decidable duplicate-free check on a list. -/
@[expose] def nodupBool {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupBool xs

theorem nodup_of_nodupBool {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_nodupBool h.2⟩

/-- Checks that every factor `(polyCoeffs, mult, rootVecs)` in `spec` matches `vietaRev` over
$\mathbb{Z}[\zeta_m]$ and that the multiset of alcove normal forms equals `spec` with exact
multiplicities and pairwise distinct roots. -/
@[expose] def checkFactorSpec (m N : ℕ) (qTail : List ℤ)
    (spec : List (List ℤ × ℕ × List (List ℤ))) : Bool :=
  let norms := (alcoveList m N).map (alcoveCycloNorm m qTail)
  let allRoots := spec.flatMap (fun e ↦ e.2.2)
  let expected := spec.flatMap (fun e ↦ e.2.2.flatMap (List.replicate e.2.1))
  let checkFactors := spec.all fun e ↦
    0 < e.2.1 && !e.2.2.isEmpty && (vietaRev qTail e.2.2 == e.1.map intToRev)
  let checkNorms :=
    nodupBool allRoots &&
    norms.all (fun v ↦ allRoots.elem v) &&
    allRoots.all (fun r ↦ norms.count r == expected.count r)
  checkFactors && checkNorms

private lemma count_flatMap_replicate {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (k : ℕ) (l : List α) (r : α),
      l.Nodup → (l.flatMap (List.replicate k)).count r = if r ∈ l then k else 0
  | _, [], _, _ => by simp
  | k, a :: l, r, hnd => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.count_append, List.count_replicate,
      count_flatMap_replicate k l r hl]
    by_cases hra : r = a
    · subst hra
      simp [ha]
    · have hbeq : (a == r) = false := beq_false_of_ne (Ne.symm hra)
      simp [hra, hbeq]

private lemma count_expected_eq_of_mem {spec : List (List ℤ × ℕ × List (List ℤ))}
    (hnd : (spec.flatMap fun e ↦ e.2.2).Nodup) {e : List ℤ × ℕ × List (List ℤ)}
    (he : e ∈ spec) {r : List ℤ} (hr : r ∈ e.2.2) :
    (spec.flatMap fun e' ↦ e'.2.2.flatMap (List.replicate e'.2.1)).count r = e.2.1 := by
  induction spec with
  | nil => simp at he
  | cons e₀ rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨hnd₀, hnd_rest, hdisj⟩ := hnd
    rw [List.flatMap_cons, List.count_append, count_flatMap_replicate e₀.2.1 e₀.2.2 r hnd₀]
    rcases List.mem_cons.mp he with rfl | he_rest
    · have hr_notin : r ∉ rest.flatMap fun e' ↦ e'.2.2 :=
        fun hb ↦ hdisj r hr r hb rfl
      have hr_not_exp :
          r ∉ rest.flatMap fun e' ↦ e'.2.2.flatMap (List.replicate e'.2.1) := by
        intro hmem
        simp only [List.mem_flatMap, List.mem_replicate] at hmem
        obtain ⟨e', he', w, hw, _, rfl⟩ := hmem
        exact hr_notin (List.mem_flatMap.mpr ⟨e', he', hw⟩)
      simp only [hr, ↓reduceIte, List.count_eq_zero.mpr hr_not_exp, add_zero]
    · have hr_rest : r ∈ rest.flatMap fun e' ↦ e'.2.2 := List.mem_flatMap.mpr ⟨e, he_rest, hr⟩
      have hr_notin₀ : r ∉ e₀.2.2 := fun h0 ↦ hdisj r h0 r hr_rest rfl
      simp only [hr_notin₀, ↓reduceIte, zero_add]
      exact ih hnd_rest he_rest

/-- Real part of the cyclotomic evaluation at `circleRoot m 1`. -/
noncomputable def evalReal (m : ℕ) (r : List ℤ) : ℝ :=
  (evalRev (circleRoot m 1) r).re

theorem evalReal_def (m : ℕ) (r : List ℤ) :
    evalReal m r = (evalRev (circleRoot m 1) r).re := by
  rfl

private lemma checkFactorSpec_props {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true) :
    let norms := (alcoveList m N).map (alcoveCycloNorm m qTail)
    let allRoots := spec.flatMap (fun e ↦ e.2.2)
    let expected := spec.flatMap (fun e ↦ e.2.2.flatMap (List.replicate e.2.1))
    allRoots.Nodup ∧ norms.Perm expected ∧
      (∀ e ∈ spec, 0 < e.2.1 ∧ e.2.2 ≠ [] ∧ vietaRev qTail e.2.2 = e.1.map intToRev) ∧
      (∀ r ∈ allRoots, r.head? ≠ some 0 ∧ r.length ≤ Nat.totient m ∧
        0 < evalReal m r ∧ ((evalReal m r : ℝ) : ℂ) = evalRev (circleRoot m 1) r) ∧
      (allRoots.map (evalReal m)).Nodup := by
  dsimp only
  set norms := (alcoveList m N).map (alcoveCycloNorm m qTail)
  set allRoots := spec.flatMap (fun e ↦ e.2.2)
  set expected := spec.flatMap (fun e ↦ e.2.2.flatMap (List.replicate e.2.1))
  simp only [checkFactorSpec, Bool.and_eq_true, List.all_eq_true, List.elem_eq_mem,
    decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hchk
  obtain ⟨hfac, ⟨⟨hnd_b, hnorms_mem⟩, hcnt⟩⟩ := hchk
  have hnd : allRoots.Nodup := nodup_of_nodupBool hnd_b
  have hfac' : ∀ e ∈ spec,
      0 < e.2.1 ∧ e.2.2 ≠ [] ∧ vietaRev qTail e.2.2 = e.1.map intToRev := fun e he ↦ by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hfac e he
    exact ⟨h1, List.isEmpty_eq_false_iff.mp h2, h3⟩
  have hexp_mem : ∀ v ∈ expected, v ∈ allRoots := fun v hv ↦ by
    simp only [expected, List.mem_flatMap, List.mem_replicate] at hv
    obtain ⟨e, he, x, hx, _, rfl⟩ := hv
    exact List.mem_flatMap.mpr ⟨e, he, hx⟩
  have hperm : norms.Perm expected := by
    rw [List.perm_iff_count]
    intro v
    by_cases hv : v ∈ allRoots
    · exact hcnt v hv
    · have hv_n : v ∉ norms := fun h ↦ hv (hnorms_mem v h)
      have hv_e : v ∉ expected := fun h ↦ hv (hexp_mem v h)
      rw [List.count_eq_zero.mpr hv_n, List.count_eq_zero.mpr hv_e]
  have hroot_props : ∀ r ∈ allRoots, r.head? ≠ some 0 ∧ r.length ≤ Nat.totient m ∧
      0 < evalReal m r ∧ ((evalReal m r : ℝ) : ℂ) = evalRev (circleRoot m 1) r := by
    intro r hr
    obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
    have he_pos : 0 < e.2.1 := (hfac' e he).1
    have hr_exp : r ∈ expected := List.mem_flatMap.mpr
      ⟨e, he, List.mem_flatMap.mpr ⟨r, hre, List.mem_replicate.mpr ⟨by omega, rfl⟩⟩⟩
    have hr_norms : r ∈ norms := hperm.symm.subset hr_exp
    obtain ⟨xs, hxs_mem, rfl⟩ := List.mem_map.mp hr_norms
    have hlen_alcove : xs.length = N - 1 := length_of_mem_alcoveList hxs_mem
    refine ⟨head?_alcoveCycloNorm_ne_zero m qTail xs,
      hqlen ▸ length_alcoveCycloNorm_le m qTail xs, ?_, ?_⟩
    · rw [evalReal_def, evalRev_alcoveCycloNorm hN (by omega) qTail hq hlen_alcove,
        Complex.ofReal_re]
      exact alcoveRoot_pos (listToAlcoveTuple_mem_alcove hxs_mem)
    · rw [evalReal_def, evalRev_alcoveCycloNorm hN (by omega) qTail hq hlen_alcove,
        Complex.ofReal_re]
  have hinj : Set.InjOn (evalReal m) (allRoots.toFinset : Set (List ℤ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [List.coe_toFinset, Set.mem_ofPred_eq] at hr₁ hr₂
    obtain ⟨h1_nz, h1_len, _, h1_re⟩ := hroot_props r₁ hr₁
    obtain ⟨h2_nz, h2_len, _, h2_re⟩ := hroot_props r₂ hr₂
    apply evalRev_inj_of_noLeadingZero hm h1_nz h2_nz h1_len h2_len
    rw [← h1_re, ← h2_re]
    exact congrArg Complex.ofReal heq
  have hnd_real : (allRoots.map (evalReal m)).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro r₁ hr₁ r₂ hr₂ heq
    exact hinj (by simpa using hr₁) (by simpa using hr₂) heq
  exact ⟨hnd, hperm, hfac', hroot_props, hnd_real⟩

/-! ### Extraction of `verlindePoly`, `distinctRoots`, `rootMult`, and `kMin` -/

private lemma ofReal_eval_map_intCast (p : ℤ[X]) (w : ℝ) :
    Complex.ofReal ((p.map (Int.castRingHom ℝ)).eval w) =
      (p.map (Int.castRingHom ℂ)).eval (w : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Int.coe_castRingHom,
      Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow]

private lemma prod_map_flatMap_replicate {α M : Type*} [CommMonoid M]
    (l : List α) (k : ℕ) (f : α → M) :
    ((l.flatMap (List.replicate k)).map f).prod = (l.map f).prod ^ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih, mul_pow]

private lemma prod_map_flatMap {α β M : Type*} [CommMonoid M]
    (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).prod = (l.map fun x ↦ ((g x).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]

private lemma factor_eq_prod_linear_of_vietaRev {m : ℕ} (qTail : List ℤ)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {cs : List ℤ} {rs : List (List ℤ)}
    (hvieta : vietaRev qTail rs = cs.map intToRev)
    (hreal : ∀ r ∈ rs, ((evalReal m r : ℝ) : ℂ) = evalRev (circleRoot m 1) r) :
    (revCoeffsToPoly cs).map (Int.castRingHom ℝ) =
      (rs.map fun r ↦ X - C (evalReal m r)).prod := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun w _ ↦ ?_)
  apply Complex.ofReal_injective
  rw [ofReal_eval_map_intCast, ← evalPolyRev_map_intToRev (circleRoot m 1) (w : ℂ) cs, ← hvieta,
    evalPolyRev_vietaRev qTail hq]
  have h2 : Complex.ofReal ((rs.map fun r ↦ X - C (evalReal m r)).prod.eval w) =
      (rs.map fun r ↦ (w : ℂ) - evalRev (circleRoot m 1) r).prod := by
    change Complex.ofRealHom ((rs.map fun r ↦ X - C (evalReal m r)).prod.eval w) = _
    rw [Polynomial.eval_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Complex.ofReal_sub, hreal r hr]
  exact h2.symm

/-- Extracted real polynomial factorization of `verlindePoly m N` from `checkFactorSpec`. -/
theorem verlindePoly_eq_of_checkFactorSpec {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true) :
    verlindePoly m N =
      (spec.map fun e ↦ ((revCoeffsToPoly e.1).map (Int.castRingHom ℝ)) ^ e.2.1).prod := by
  obtain ⟨_, hperm, hfac, hroot, _⟩ := checkFactorSpec_props hN hm hqlen hq hchk
  have hpoly : verlindePoly m N =
      (((alcoveList m N).map (alcoveCycloNorm m qTail)).map
        fun r ↦ X - C (evalReal m r)).prod := by
    rw [verlindePoly_def, prod_alcove_eq_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun xs hxs ↦ ?_
    have hlen := length_of_mem_alcoveList hxs
    have heval := congrArg Complex.re (evalRev_alcoveCycloNorm hN (by omega) qTail hq hlen)
    rw [Complex.ofReal_re] at heval
    change X - C (alcoveRoot m (listToAlcoveTuple (N - 1) xs)) = X - C (evalReal m _)
    rw [evalReal_def, heval]
  rw [hpoly, (hperm.map fun r ↦ X - C (evalReal m r)).prod_eq,
    prod_map_flatMap spec (fun e ↦ e.2.2.flatMap (List.replicate e.2.1))]
  congr 1
  refine List.map_congr_left fun e he ↦ ?_
  rw [prod_map_flatMap_replicate]
  congr 1
  have hreal_e : ∀ r ∈ e.2.2, ((evalReal m r : ℝ) : ℂ) = evalRev (circleRoot m 1) r :=
    fun r hr ↦ (hroot r (List.mem_flatMap.mpr ⟨e, he, hr⟩)).2.2.2
  exact (factor_eq_prod_linear_of_vietaRev qTail hq (hfac e he).2.2 hreal_e).symm

/-- Extracted integer polynomial factorization of `verlindeIntPoly m N` from `checkFactorSpec`. -/
theorem verlindeIntPoly_eq_of_checkFactorSpec {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true) :
    verlindeIntPoly m N = (spec.map fun e ↦ revCoeffsToPoly e.1 ^ e.2.1).prod := by
  refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
  rw [map_verlindeIntPoly hN (by omega), verlindePoly_eq_of_checkFactorSpec hN hm hqlen hq hchk,
    Polynomial.map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  simp [Polynomial.map_pow]

/-- Exact finite set of distinct roots `distinctRoots m N` extracted from `checkFactorSpec`. -/
theorem distinctRoots_eq_of_checkFactorSpec {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true) :
    distinctRoots m N = ((spec.flatMap fun e ↦ e.2.2).map (evalReal m)).toFinset := by
  obtain ⟨_, hperm, hfac, _, _⟩ := checkFactorSpec_props hN hm hqlen hq hchk
  ext a
  simp only [mem_distinctRoots_iff, List.mem_toFinset, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxs : List.ofFn x ∈ alcoveList m N := mem_alcove_iff_mem_alcoveList.mp hx
    let r := alcoveCycloNorm m qTail (List.ofFn x)
    have hr_norms : r ∈ (alcoveList m N).map (alcoveCycloNorm m qTail) :=
      List.mem_map.mpr ⟨List.ofFn x, hxs, rfl⟩
    have hr_exp := hperm.subset hr_norms
    simp only [List.mem_flatMap, List.mem_replicate] at hr_exp
    obtain ⟨e, he, x', hx'e, _, hrx⟩ := hr_exp
    refine ⟨x', ⟨e, he, hx'e⟩, ?_⟩
    have hev := congrArg Complex.re
      (evalRev_alcoveCycloNorm hN (by omega) qTail hq (length_of_mem_alcoveList hxs))
    rw [listToAlcoveTuple_ofFn, Complex.ofReal_re] at hev
    change evalReal m x' = alcoveRoot m x
    rw [evalReal_def, ← hrx]
    exact hev
  · rintro ⟨r, ⟨e, he, hr⟩, rfl⟩
    have he_pos : 0 < e.2.1 := (hfac e he).1
    have hr_exp : r ∈ spec.flatMap fun e' ↦ e'.2.2.flatMap (List.replicate e'.2.1) :=
      List.mem_flatMap.mpr ⟨e, he, List.mem_flatMap.mpr ⟨r, hr, List.mem_replicate.mpr
        ⟨by omega, rfl⟩⟩⟩
    have hr_norms := hperm.symm.subset hr_exp
    obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hr_norms
    refine ⟨listToAlcoveTuple (N - 1) xs, listToAlcoveTuple_mem_alcove hxs, ?_⟩
    have hev := congrArg Complex.re
      (evalRev_alcoveCycloNorm hN (by omega) qTail hq (length_of_mem_alcoveList hxs))
    rw [Complex.ofReal_re] at hev
    exact hev.symm

/-- Exact minimal recursion order `kMin N m` extracted from `checkFactorSpec`. -/
theorem kMin_eq_of_checkFactorSpec {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true) :
    kMin N m = (spec.flatMap fun e ↦ e.2.2).length := by
  obtain ⟨_, _, _, _, hnd_eval⟩ := checkFactorSpec_props hN hm hqlen hq hchk
  rw [kMin_def, distinctRoots_eq_of_checkFactorSpec hN hm hqlen hq hchk,
    List.toFinset_card_of_nodup hnd_eval, List.length_map]

/-- Exact multiplicity `rootMult m N (evalReal m r) = e.2.1` for every root vector `r ∈ e.2.2`
in `spec`. -/
theorem rootMult_eq_of_checkFactorSpec {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true)
    {e : List ℤ × ℕ × List (List ℤ)} (he : e ∈ spec) {r : List ℤ} (hr : r ∈ e.2.2) :
    rootMult m N (evalReal m r) = e.2.1 := by
  obtain ⟨hnd, hperm, _, hroot, _⟩ := checkFactorSpec_props hN hm hqlen hq hchk
  have heq_count : rootMult m N (evalReal m r) =
      ((alcoveList m N).map (alcoveCycloNorm m qTail)).count r := by
    rw [rootMult_def, alcove_eq_map_alcoveList_toFinset]
    have hnd_list := nodup_alcoveList_map m N
    let p : (Fin (N - 1) → ℤ) → Prop := fun x ↦ alcoveRoot m x = evalReal m r
    classical
    have hfilt : ((alcoveList m N).map (listToAlcoveTuple (N - 1))).toFinset.filter p =
        (((alcoveList m N).filter fun xs ↦ decide (evalReal m (alcoveCycloNorm m qTail xs) =
          evalReal m r)).map (listToAlcoveTuple (N - 1))).toFinset := by
      ext x
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq, p]
      constructor
      · rintro ⟨⟨xs, hxs, rfl⟩, hx⟩
        have hev := congrArg Complex.re
          (evalRev_alcoveCycloNorm hN (by omega) qTail hq (length_of_mem_alcoveList hxs))
        rw [Complex.ofReal_re] at hev
        have hev' : evalReal m (alcoveCycloNorm m qTail xs) =
            alcoveRoot m (listToAlcoveTuple (N - 1) xs) := hev
        exact ⟨xs, ⟨hxs, hev'.trans hx⟩, rfl⟩
      · rintro ⟨xs, ⟨hxs, hx⟩, rfl⟩
        have hev := congrArg Complex.re
          (evalRev_alcoveCycloNorm hN (by omega) qTail hq (length_of_mem_alcoveList hxs))
        rw [Complex.ofReal_re] at hev
        have hev' : evalReal m (alcoveCycloNorm m qTail xs) =
            alcoveRoot m (listToAlcoveTuple (N - 1) xs) := hev
        exact ⟨⟨xs, hxs, rfl⟩, hev'.symm.trans hx⟩
    rw [hfilt, List.toFinset_card_of_nodup]
    · have hmap_filt : ((alcoveList m N).filter fun xs ↦
          decide (evalReal m (alcoveCycloNorm m qTail xs) = evalReal m r)) =
          ((alcoveList m N).filter fun xs ↦ decide (alcoveCycloNorm m qTail xs = r)) := by
        refine List.filter_congr fun xs hxs ↦ ?_
        have hxs_norm : alcoveCycloNorm m qTail xs ∈ spec.flatMap fun e' ↦ e'.2.2 := by
          have hmem_exp : alcoveCycloNorm m qTail xs ∈
              spec.flatMap fun e' ↦ e'.2.2.flatMap (List.replicate e'.2.1) :=
            hperm.subset (List.mem_map.mpr ⟨xs, hxs, rfl⟩)
          simp only [List.mem_flatMap, List.mem_replicate] at hmem_exp
          obtain ⟨e', he', r', hr', _, hrr⟩ := hmem_exp
          rw [hrr]
          exact List.mem_flatMap.mpr ⟨e', he', hr'⟩
        have hr_all : r ∈ spec.flatMap fun e' ↦ e'.2.2 := List.mem_flatMap.mpr ⟨e, he, hr⟩
        obtain ⟨h1_nz, h1_len, _, h1_re⟩ := hroot _ hxs_norm
        obtain ⟨h2_nz, h2_len, _, h2_re⟩ := hroot r hr_all
        simp only [decide_eq_decide]
        constructor
        · intro heq
          apply evalRev_inj_of_noLeadingZero hm h1_nz h2_nz h1_len h2_len
          rw [← h1_re, ← h2_re]
          exact congrArg Complex.ofReal heq
        · intro heq; rw [heq]
      rw [List.length_map, hmap_filt, List.count_eq_length_filter, List.filter_map,
        List.length_map]
      congr 1
      refine List.filter_congr fun xs _ ↦ ?_
      exact Bool.eq_iff_iff.mpr (by simp)
    · exact hnd_list.sublist ((List.filter_sublist).map _)
  rw [heq_count, hperm.count_eq]
  exact count_expected_eq_of_mem hnd he hr

private lemma sum_flatMap_mul_const {α β : Type*} (l : List α) (g : α → List β)
    (mult : α → ℝ) (val : β → ℝ) (w : β → ℝ)
    (h : ∀ a ∈ l, ∀ b ∈ g a, w b = mult a) :
    ((l.flatMap g).map fun b ↦ w b * val b).sum =
      (l.map fun a ↦ mult a * ((g a).map val).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have ha : ((g a).map fun b ↦ w b * val b).sum = mult a * ((g a).map val).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun b hb ↦ ?_
      rw [h a List.mem_cons_self b hb]
    rw [ha, ih fun a' ha' ↦ h a' (List.mem_cons_of_mem _ ha')]

/-- Groups any sum over `distinctRoots m N` with multiplicity weights `rootMult m N a` by the
factors in `spec`. -/
theorem sum_distinctRoots_eq_of_checkFactorSpec {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true)
    (f : ℝ → ℝ) :
    ∑ a ∈ distinctRoots m N, (rootMult m N a : ℝ) * f a =
      (spec.map fun e ↦ (e.2.1 : ℝ) * (e.2.2.map fun r ↦ f (evalReal m r)).sum).sum := by
  obtain ⟨_, _, _, _, hnd_eval⟩ := checkFactorSpec_props hN hm hqlen hq hchk
  rw [distinctRoots_eq_of_checkFactorSpec hN hm hqlen hq hchk,
    List.sum_toFinset _ hnd_eval, List.map_map]
  change ((spec.flatMap fun e ↦ e.2.2).map
    fun r ↦ (rootMult m N (evalReal m r) : ℝ) * f (evalReal m r)).sum = _
  exact sum_flatMap_mul_const spec (fun e ↦ e.2.2) (fun e ↦ (e.2.1 : ℝ))
    (fun r ↦ f (evalReal m r)) (fun r ↦ (rootMult m N (evalReal m r) : ℝ))
    fun e he r hr ↦ by rw [rootMult_eq_of_checkFactorSpec hN hm hqlen hq hchk he hr]

/-! ### Exact integer polynomial multiplication and reciprocal characteristic polynomials -/

/-- Exact product of two highest-degree-first integer polynomials. -/
@[expose] def mulPolyRev : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => addRev (bs.map (a * ·) ++ List.replicate as.length 0) (mulPolyRev as bs)

private lemma evalRev_append_local (z : ℂ) (u v : List ℤ) :
    evalRev z (u ++ v) = evalRev z u * z ^ v.length + evalRev z v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, evalRev_cons, List.length_append, ih, pow_add]
    ring

private lemma evalRev_replicate_zero_local (z : ℂ) (k : ℕ) :
    evalRev z (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private lemma evalRev_map_mul_local (z : ℂ) (a : ℤ) (bs : List ℤ) :
    evalRev z (bs.map (a * ·)) = (a : ℂ) * evalRev z bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, evalRev_cons, List.length_map, Int.cast_mul, ih]
    ring

private lemma evalRev_mulPolyRev (z : ℂ) (u v : List ℤ) :
    evalRev z (mulPolyRev u v) = evalRev z u * evalRev z v := by
  induction u with
  | nil => simp [mulPolyRev]
  | cons a as ih =>
    simp only [mulPolyRev, evalRev_addRev, evalRev_append_local, List.length_replicate,
      evalRev_replicate_zero_local, add_zero, evalRev_map_mul_local, ih, evalRev_cons]
    ring

/-- Correctness of `mulPolyRev` in `ℤ[X]`. -/
theorem revCoeffsToPoly_mulPolyRev (u v : List ℤ) :
    revCoeffsToPoly (mulPolyRev u v) = revCoeffsToPoly u * revCoeffsToPoly v := by
  refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun w _ ↦ ?_)
  apply Complex.ofReal_injective
  rw [ofReal_eval_map_intCast, Polynomial.map_mul, Polynomial.eval_mul, Complex.ofReal_mul,
    ofReal_eval_map_intCast, ofReal_eval_map_intCast, eval_revCoeffsToPoly_map,
    eval_revCoeffsToPoly_map, eval_revCoeffsToPoly_map, evalRev_mulPolyRev]

/-- Unnormalized reciprocal polynomial `y ^ d * P(c / y)` in highest-degree-first order. -/
@[expose] def intRecipUnnormRev (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => intRecipUnnormRev c as ++ [a * c ^ as.length]

private lemma evalRev_append_singleton (z : ℂ) (u : List ℤ) (x : ℤ) :
    evalRev z (u ++ [x]) = evalRev z u * z + (x : ℂ) := by
  rw [evalRev_append_local]
  simp

private lemma evalRev_intRecipUnnormRev {c : ℤ} {y : ℂ} (hy : y ≠ 0) :
    ∀ {cs : List ℤ}, cs ≠ [] →
      evalRev y (intRecipUnnormRev c cs) = y ^ (cs.length - 1) * evalRev ((c : ℂ) / y) cs
  | [], h => absurd rfl h
  | [a], _ => by simp [intRecipUnnormRev]
  | a :: b :: bs, _ => by
    have ih := evalRev_intRecipUnnormRev (c := c) (cs := b :: bs) hy (by simp)
    rw [intRecipUnnormRev, evalRev_append_singleton, ih]
    have hlen1 : (a :: b :: bs).length - 1 = bs.length + 1 := rfl
    have hlen2 : (b :: bs).length - 1 = bs.length := rfl
    rw [hlen1, hlen2, Int.cast_mul, Int.cast_pow]
    have hpow : y ^ (bs.length + 1) * ((c : ℂ) / y) ^ (bs.length + 1) =
        (c : ℂ) ^ (bs.length + 1) := by
      rw [← mul_pow, mul_div_cancel₀ _ hy]
    calc
      y ^ bs.length * evalRev ((c : ℂ) / y) (b :: bs) * y +
          (a : ℂ) * (c : ℂ) ^ (bs.length + 1)
          = (a : ℂ) * (y ^ (bs.length + 1) * ((c : ℂ) / y) ^ (bs.length + 1)) +
              y ^ (bs.length + 1) * evalRev ((c : ℂ) / y) (b :: bs) := by
            rw [hpow, pow_succ']; ring
      _ = y ^ (bs.length + 1) *
            ((a : ℂ) * ((c : ℂ) / y) ^ (bs.length + 1) + evalRev ((c : ℂ) / y) (b :: bs)) := by
            ring
      _ = y ^ (bs.length + 1) * evalRev ((c : ℂ) / y) (a :: b :: bs) := by
            conv_rhs => rw [evalRev_cons]
            rfl

private lemma revCoeffsToPoly_map_mul_int (cs : List ℤ) (k : ℤ) :
    revCoeffsToPoly (cs.map (· * k)) = C k * revCoeffsToPoly cs := by
  induction cs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, revCoeffsToPoly_cons, List.length_map, ih, C_mul]
    ring

private lemma revCoeffsToPoly_eval_zero :
    ∀ {cs : List ℤ}, cs ≠ [] → (revCoeffsToPoly cs).eval 0 = cs.getLastD 0
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: bs, _ => by
    have ih := revCoeffsToPoly_eval_zero (cs := b :: bs) (by simp)
    simp only [revCoeffsToPoly_cons, List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero bs.length), mul_zero, zero_add]
    simpa using ih

private lemma eval_zero_map_intCast (p : ℤ[X]) :
    (p.map (Int.castRingHom ℝ)).eval 0 = ((p.eval 0 : ℤ) : ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => cases n <;> simp

private lemma length_vietaRev (qTail : List ℤ) (rs : List (List ℤ)) :
    (vietaRev qTail rs).length = rs.length + 1 := by
  induction rs with
  | nil => simp [vietaRev]
  | cons r rs ih =>
    simp only [vietaRev, List.length_zipWith, List.length_append, List.length_cons,
      List.length_nil, List.length_map, ih, min_self]

/-- Checks that each factor in `spec` matches its explicit reciprocal polynomial in `qList`. -/
@[expose] def checkRecipSpec (c : ℤ) (spec : List (List ℤ × ℕ × List (List ℤ)))
    (qList : List (List ℤ)) : Bool :=
  (qList.length == spec.length) &&
    (spec.zip qList).all fun (e, qcs) ↦
      !e.1.isEmpty && (e.1.getLastD 0 != 0) &&
        (qcs.map (· * e.1.getLastD 0) == intRecipUnnormRev c e.1)

private lemma recip_factor_eq_of_check {m N : ℕ} (qTail : List ℤ)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {cs qcs : List ℤ} {rs : List (List ℤ)}
    (hvieta : vietaRev qTail rs = cs.map intToRev)
    (hreal : ∀ r ∈ rs, ((evalReal m r : ℝ) : ℂ) = evalRev (circleRoot m 1) r)
    (hpos : ∀ r ∈ rs, 0 < evalReal m r)
    (hne : cs ≠ []) (hp0 : cs.getLastD 0 ≠ 0)
    (hqeq : qcs.map (· * cs.getLastD 0) = intRecipUnnormRev (verlindeScale N m : ℤ) cs) :
    (revCoeffsToPoly qcs).map (Int.castRingHom ℝ) =
      (rs.map fun r ↦ X - C ((verlindeScale N m : ℝ) / evalReal m r)).prod := by
  have hlen : cs.length = rs.length + 1 := by
    have := congrArg List.length hvieta
    rw [length_vietaRev, List.length_map] at this
    exact this.symm
  have hfac := factor_eq_prod_linear_of_vietaRev qTail hq hvieta hreal
  have hp0_eq : ((cs.getLastD 0 : ℤ) : ℝ) = (rs.map fun r ↦ -evalReal m r).prod := by
    have hev0 := congrArg (Polynomial.eval (0 : ℝ)) hfac
    have hL : ((revCoeffsToPoly cs).map (Int.castRingHom ℝ)).eval 0 =
        ((cs.getLastD 0 : ℤ) : ℝ) := by
      rw [eval_zero_map_intCast, revCoeffsToPoly_eval_zero hne]
    rw [hL, Polynomial.eval_list_prod, List.map_map] at hev0
    simpa [Function.comp_def] using hev0
  have hmul : C ((cs.getLastD 0 : ℤ) : ℝ) * (revCoeffsToPoly qcs).map (Int.castRingHom ℝ) =
      C ((cs.getLastD 0 : ℤ) : ℝ) *
        (rs.map fun r ↦ X - C ((verlindeScale N m : ℝ) / evalReal m r)).prod := by
    change C ((Int.castRingHom ℝ) (cs.getLastD 0)) *
        (revCoeffsToPoly qcs).map (Int.castRingHom ℝ) = _
    rw [← Polynomial.map_C (Int.castRingHom ℝ), ← Polynomial.map_mul,
      ← revCoeffsToPoly_map_mul_int qcs (cs.getLastD 0), hqeq]
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))).mono fun y hy ↦ ?_)
    have hy0 : y ≠ 0 := fun h ↦ hy.2 h
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
    have hLHS : Complex.ofReal (((revCoeffsToPoly
        (intRecipUnnormRev (verlindeScale N m : ℤ) cs)).map (Int.castRingHom ℝ)).eval y) =
        (y : ℂ) ^ rs.length * ((revCoeffsToPoly cs).map (Int.castRingHom ℂ)).eval
          (((verlindeScale N m : ℝ) / y : ℝ) : ℂ) := by
      rw [ofReal_eval_map_intCast, eval_revCoeffsToPoly_map,
        evalRev_intRecipUnnormRev (c := (verlindeScale N m : ℤ)) hyC hne,
        show cs.length - 1 = rs.length by omega, eval_revCoeffsToPoly_map]
      simp
    have hLHS_R : ((revCoeffsToPoly (intRecipUnnormRev (verlindeScale N m : ℤ) cs)).map
        (Int.castRingHom ℝ)).eval y =
        y ^ rs.length * ((revCoeffsToPoly cs).map (Int.castRingHom ℝ)).eval
          ((verlindeScale N m : ℝ) / y) := by
      apply Complex.ofReal_injective
      rw [hLHS, Complex.ofReal_mul, Complex.ofReal_pow, ofReal_eval_map_intCast]
    rw [Set.mem_ofPred_eq, hLHS_R, hfac, Polynomial.eval_list_prod, List.map_map]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_list_prod, List.map_map,
      hp0_eq, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hpow_prod : ∀ l : List (List ℤ),
        y ^ l.length * (l.map fun r ↦ (verlindeScale N m : ℝ) / y - evalReal m r).prod =
          (l.map fun r ↦ y * ((verlindeScale N m : ℝ) / y - evalReal m r)).prod := fun l ↦ by
      induction l with
      | nil => simp
      | cons r l ihl =>
        simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons, ← ihl]
        ring
    rw [hpow_prod, ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    have hr0 : evalReal m r ≠ 0 := ne_of_gt (hpos r hr)
    field_simp [hy0, hr0]
    ring
  have hC0 : C ((cs.getLastD 0 : ℤ) : ℝ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hp0)
  exact mul_left_cancel₀ hC0 hmul

/-- Extracted minimal characteristic polynomial `minimalVerlindePoly N m` from `checkFactorSpec` and
`checkRecipSpec`. -/
theorem minimalVerlindePoly_eq_of_checkRecipSpec {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true)
    {qList : List (List ℤ)}
    (hqchk : checkRecipSpec (verlindeScale N m : ℤ) spec qList = true) :
    minimalVerlindePoly N m =
      (qList.map fun qcs ↦ (revCoeffsToPoly qcs).map (Int.castRingHom ℝ)).prod := by
  obtain ⟨_, _, hfac, hroot, hnd_eval⟩ := checkFactorSpec_props hN hm hqlen hq hchk
  simp only [checkRecipSpec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    bne_iff_ne] at hqchk
  obtain ⟨hqlen_eq, hqall⟩ := hqchk
  rw [minimalVerlindePoly_def, distinctRoots_eq_of_checkFactorSpec hN hm hqlen hq hchk,
    List.prod_toFinset _ hnd_eval]
  simp only [List.map_map, Function.comp_def]
  rw [prod_map_flatMap spec (fun e ↦ e.2.2) (fun r ↦ X - C (binetBase m N (evalReal m r)))]
  have hzip_map : ∀ (l₁ : List (List ℤ × ℕ × List (List ℤ))) (l₂ : List (List ℤ)),
      l₂.length = l₁.length →
      (∀ p ∈ l₁.zip l₂,
        ((p.1.2.2.map fun r ↦ X - C (binetBase m N (evalReal m r))).prod) =
          (revCoeffsToPoly p.2).map (Int.castRingHom ℝ)) →
      (l₁.map fun e ↦ (e.2.2.map fun r ↦ X - C (binetBase m N (evalReal m r))).prod).prod =
        (l₂.map fun qcs ↦ (revCoeffsToPoly qcs).map (Int.castRingHom ℝ)).prod := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl₂ _
      cases l₂ with
      | nil => simp
      | cons _ _ => simp at hl₂
    | cons e l₁ ih =>
      intro l₂ hl₂ hall
      cases l₂ with
      | nil => simp at hl₂
      | cons q l₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hl₂
        simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
        simp only [List.map_cons, List.prod_cons, hall.1, ih l₂ hl₂ hall.2]
  refine hzip_map spec qList hqlen_eq ?_
  intro ⟨e, qcs⟩ hp
  have he : e ∈ spec := (List.of_mem_zip hp).1
  obtain ⟨⟨hne, hp0⟩, hqeq⟩ := hqall (e, qcs) hp
  have hreal_e : ∀ r ∈ e.2.2, ((evalReal m r : ℝ) : ℂ) = evalRev (circleRoot m 1) r :=
    fun r hr ↦ (hroot r (List.mem_flatMap.mpr ⟨e, he, hr⟩)).2.2.2
  have hpos_e : ∀ r ∈ e.2.2, 0 < evalReal m r :=
    fun r hr ↦ (hroot r (List.mem_flatMap.mpr ⟨e, he, hr⟩)).2.2.1
  have heq := recip_factor_eq_of_check (N := N) qTail hq (hfac e he).2.2 hreal_e hpos_e
    (by simpa [List.isEmpty_iff] using hne) hp0 hqeq
  dsimp only at *
  simp_rw [binetBase_def]
  exact heq.symm

private lemma natDegree_revCoeffsToPoly_one_cons (tail : List ℤ) :
    (revCoeffsToPoly (1 :: tail)).natDegree = tail.length := by
  have htail0 : (revCoeffsToPoly tail).coeff tail.length = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (degree_revCoeffsToPoly_lt tail)
  have hcoeff : (revCoeffsToPoly (1 :: tail)).coeff tail.length = 1 := by
    simp [revCoeffsToPoly_cons, htail0]
  have hp0 : revCoeffsToPoly (1 :: tail) ≠ 0 := fun h ↦ by
    rw [h, Polynomial.coeff_zero] at hcoeff; omega
  have hlt : (revCoeffsToPoly (1 :: tail)).degree < ((tail.length + 1 : ℕ) : WithBot ℕ) := by
    simpa using degree_revCoeffsToPoly_lt (1 :: tail)
  exact le_antisymm (Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hlt))
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))

private lemma monic_revCoeffsToPoly_one_cons (tail : List ℤ) :
    (revCoeffsToPoly (1 :: tail)).Monic := by
  have htail0 : (revCoeffsToPoly tail).coeff tail.length = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (degree_revCoeffsToPoly_lt tail)
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_revCoeffsToPoly_one_cons]
  simp [revCoeffsToPoly_cons, htail0]

private lemma prod_revCoeffsToPoly_eq_foldl_aux :
    ∀ (qs : List (List ℤ)) (acc : List ℤ),
      revCoeffsToPoly acc * (qs.map revCoeffsToPoly).prod =
        revCoeffsToPoly (qs.foldl mulPolyRev acc)
  | [], acc => by simp
  | q :: qs, acc => by
    simp only [List.map_cons, List.prod_cons, List.foldl_cons,
      ← prod_revCoeffsToPoly_eq_foldl_aux qs (mulPolyRev acc q), revCoeffsToPoly_mulPolyRev]
    ring

/-- Collapses a list product of `revCoeffsToPoly` factors using `List.foldl mulPolyRev [1]`. -/
theorem prod_revCoeffsToPoly_eq_foldl (qs : List (List ℤ)) :
    (qs.map revCoeffsToPoly).prod = revCoeffsToPoly (qs.foldl mulPolyRev [1]) := by
  have h := prod_revCoeffsToPoly_eq_foldl_aux qs [1]
  simpa [revCoeffsToPoly_cons] using h

/-- Recurrence relation step extracted from an integer characteristic polynomial equal to
`minimalVerlindePoly N m`. -/
theorem verlindeSum_rec_step {N m : ℕ} {cs : List ℤ}
    (hhead : cs.head? = some 1)
    (hpoly : minimalVerlindePoly N m = (revCoeffsToPoly cs).map (Int.castRingHom ℝ))
    {n : ℕ} (hn : cs.length - 1 < n) :
    verlindeSum n N m =
      ∑ i : Fin (cs.length - 1),
        (-((revCoeffsToPoly cs).coeff i.1 : ℝ)) *
          verlindeSum (n - (cs.length - 1) + i.1) N m := by
  cases cs with
  | nil => simp at hhead
  | cons a tail =>
    have ha : a = 1 := by simpa using hhead
    subst ha
    let P := (revCoeffsToPoly (1 :: tail)).map (Int.castRingHom ℝ)
    have hP_monic : P.Monic := (monic_revCoeffsToPoly_one_cons tail).map _
    have hP_deg : P.natDegree = tail.length := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        natDegree_revCoeffsToPoly_one_cons]
    have hsol : (LinearRecurrence.ofMonic P).IsSolution (verlindeShiftSeq N m) := by
      refine (minimalVerlindeRecurrence_isSolution N m).of_charPoly_dvd ?_
      rw [minimalVerlindeRecurrence_charPoly, hpoly, LinearRecurrence.charPoly_ofMonic hP_monic]
    have hord : (LinearRecurrence.ofMonic P).order = tail.length := by
      rw [LinearRecurrence.ofMonic_order]; exact hP_deg
    have htail_len : (1 :: tail).length - 1 = tail.length := rfl
    rw [htail_len] at hn ⊢
    let k : ℕ := n - tail.length - 1
    have hspec := hsol k
    have hk_add : k + (LinearRecurrence.ofMonic P).order = n - 1 := by omega
    have hLHS : verlindeShiftSeq N m (k + (LinearRecurrence.ofMonic P).order) =
        verlindeSum n N m := by
      rw [verlindeShiftSeq_def]; dsimp only
      rw [hk_add, Nat.sub_add_cancel (by omega)]
    rw [hLHS] at hspec
    rw [hspec]
    refine Fintype.sum_equiv (finCongr hord) _ _ fun i ↦ ?_
    rw [LinearRecurrence.ofMonic_coeffs, verlindeShiftSeq_def]
    dsimp only
    have hc : P.coeff i.1 = ((revCoeffsToPoly (1 :: tail)).coeff i.1 : ℝ) := by simp [P]
    have hidx : k + i.1 + 1 = n - tail.length + (finCongr hord i).1 := by
      change k + i.1 + 1 = n - tail.length + i.1
      omega
    rw [hc, hidx]; rfl

/-! ### Newton power sums for degree 1, 2, 3 factors and seed verification -/

/-- Newton power sum recurrence for monic quadratic `y ^ 2 + b * y + c = 0`. -/
@[expose] def newtonDeg2 (b c : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => -b
  | n + 2 => -b * newtonDeg2 b c (n + 1) - c * newtonDeg2 b c n

/-- Newton power sum recurrence for monic cubic `y ^ 3 + b * y ^ 2 + c * y + d = 0`. -/
@[expose] def newtonDeg3 (b c d : ℤ) : ℕ → ℤ
  | 0 => 3
  | 1 => -b
  | 2 => b ^ 2 - 2 * c
  | n + 3 => -b * newtonDeg3 b c d (n + 2) - c * newtonDeg3 b c d (n + 1) - d * newtonDeg3 b c d n

/-- Exact integer Newton power sum of the roots of a monic degree 1, 2, or 3 polynomial given
in highest-degree-first list format. -/
@[expose] def newtonPowerSum : List ℤ → ℕ → ℤ
  | [1, b], n => (-b) ^ n
  | [1, b, c], n => newtonDeg2 b c n
  | [1, b, c, d], n => newtonDeg3 b c d n
  | _, _ => 0

/-- Exact integer Verlinde sum computed from checked reciprocal factor polynomials of degree
$\le 3$. -/
@[expose] def verlindeSeedSum (spec : List (List ℤ × ℕ × List (List ℤ))) (qList : List (List ℤ))
    (n : ℕ) : ℤ :=
  2 * ((spec.zip qList).map fun p ↦ (p.1.2.1 : ℤ) * newtonPowerSum p.2 n).sum

private lemma newtonDeg2_eq {b c : ℤ} {y₁ y₂ : ℝ}
    (h : (X - C y₁) * (X - C y₂) = X ^ 2 + C (b : ℝ) * X + C (c : ℝ)) (n : ℕ) :
    y₁ ^ n + y₂ ^ n = (newtonDeg2 b c n : ℝ) := by
  have h1 : -(y₁ + y₂) = (b : ℝ) := by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
    have hL : ((X - C y₁) * (X - C y₂)).coeff 1 = -(y₁ + y₂) := by
      have hex : (X - C y₁) * (X - C y₂) =
          X ^ 2 + C (-(y₁ + y₂)) * X + C (y₁ * y₂) := by
        simp only [C_neg, C_add, C_mul]; ring
      rw [hex]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have hR : (X ^ 2 + C (b : ℝ) * X + C (c : ℝ)).coeff 1 = (b : ℝ) := by
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    exact hL.symm.trans (hc.trans hR)
  have hy₁ : y₁ ^ 2 + (b : ℝ) * y₁ + (c : ℝ) = 0 := by
    have he := congrArg (Polynomial.eval y₁) h
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_add, eval_pow] at he
    exact he.symm
  have hy₂ : y₂ ^ 2 + (b : ℝ) * y₂ + (c : ℝ) = 0 := by
    have he := congrArg (Polynomial.eval y₂) h
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, eval_add, eval_pow] at he
    exact he.symm
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · norm_num [newtonDeg2]
    · simp only [show 0 + 1 = 1 from rfl, newtonDeg2, pow_one, Int.cast_neg]; linarith
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      simp only [newtonDeg2, Int.cast_sub, Int.cast_mul, Int.cast_neg]
      have hs1 : y₁ ^ (k + 2) = -(b : ℝ) * y₁ ^ (k + 1) - (c : ℝ) * y₁ ^ k := by
        linear_combination y₁ ^ k * hy₁
      have hs2 : y₂ ^ (k + 2) = -(b : ℝ) * y₂ ^ (k + 1) - (c : ℝ) * y₂ ^ k := by
        linear_combination y₂ ^ k * hy₂
      linear_combination hs1 + hs2 + -(b : ℝ) * ih1 + -(c : ℝ) * ih0

private lemma newtonDeg3_eq {b c d : ℤ} {y₁ y₂ y₃ : ℝ}
    (h : (X - C y₁) * (X - C y₂) * (X - C y₃) =
      X ^ 3 + C (b : ℝ) * X ^ 2 + C (c : ℝ) * X + C (d : ℝ)) (n : ℕ) :
    y₁ ^ n + y₂ ^ n + y₃ ^ n = (newtonDeg3 b c d n : ℝ) := by
  have hex : (X - C y₁) * (X - C y₂) * (X - C y₃) =
      X ^ 3 + C (-(y₁ + y₂ + y₃)) * X ^ 2 + C (y₁ * y₂ + y₂ * y₃ + y₃ * y₁) * X +
        C (-(y₁ * y₂ * y₃)) := by
    simp only [C_neg, C_add, C_mul]; ring
  have hc2 : -(y₁ + y₂ + y₃) = (b : ℝ) := by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) (hex.symm.trans h)
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc
    norm_num at hc
    linarith
  have hc1 : y₁ * y₂ + y₂ * y₃ + y₃ * y₁ = (c : ℝ) := by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) (hex.symm.trans h)
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc
    norm_num at hc
    linarith
  have hy₁ : y₁ ^ 3 + (b : ℝ) * y₁ ^ 2 + (c : ℝ) * y₁ + (d : ℝ) = 0 := by
    have he := congrArg (Polynomial.eval y₁) h
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_add, eval_pow] at he
    exact he.symm
  have hy₂ : y₂ ^ 3 + (b : ℝ) * y₂ ^ 2 + (c : ℝ) * y₂ + (d : ℝ) = 0 := by
    have he := congrArg (Polynomial.eval y₂) h
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero, eval_add,
      eval_pow] at he
    exact he.symm
  have hy₃ : y₃ ^ 3 + (b : ℝ) * y₃ ^ 2 + (c : ℝ) * y₃ + (d : ℝ) = 0 := by
    have he := congrArg (Polynomial.eval y₃) h
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, eval_add, eval_pow] at he
    exact he.symm
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | k
    · norm_num [newtonDeg3]
    · simp only [show 0 + 1 = 1 from rfl, newtonDeg3, pow_one, Int.cast_neg]; linarith
    · simp only [show 0 + 1 + 1 = 2 from rfl, newtonDeg3, Int.cast_sub, Int.cast_pow,
        Int.cast_mul, Int.cast_ofNat]
      linear_combination -(y₁ + y₂ + y₃ - (b : ℝ)) * hc2 - 2 * hc1
    · have ih2 := ih (k + 2) (by omega)
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      simp only [newtonDeg3, Int.cast_sub, Int.cast_mul, Int.cast_neg]
      have hs1 : y₁ ^ (k + 3) =
          -(b : ℝ) * y₁ ^ (k + 2) - (c : ℝ) * y₁ ^ (k + 1) - (d : ℝ) * y₁ ^ k := by
        linear_combination y₁ ^ k * hy₁
      have hs2 : y₂ ^ (k + 3) =
          -(b : ℝ) * y₂ ^ (k + 2) - (c : ℝ) * y₂ ^ (k + 1) - (d : ℝ) * y₂ ^ k := by
        linear_combination y₂ ^ k * hy₂
      have hs3 : y₃ ^ (k + 3) =
          -(b : ℝ) * y₃ ^ (k + 2) - (c : ℝ) * y₃ ^ (k + 1) - (d : ℝ) * y₃ ^ k := by
        linear_combination y₃ ^ k * hy₃
      linear_combination hs1 + hs2 + hs3 + -(b : ℝ) * ih2 + -(c : ℝ) * ih1 + -(d : ℝ) * ih0

private lemma sum_pow_eq_newtonPowerSum_of_prod {qcs : List ℤ} {ys : List ℝ}
    (hhead : qcs.head? = some 1) (hlen_lo : 2 ≤ qcs.length) (hlen_hi : qcs.length ≤ 4)
    (heq : (revCoeffsToPoly qcs).map (Int.castRingHom ℝ) = (ys.map fun y ↦ X - C y).prod)
    (n : ℕ) :
    (ys.map (· ^ n)).sum = (newtonPowerSum qcs n : ℝ) := by
  have hdeg : ys.length = qcs.length - 1 := by
    have hL : ((revCoeffsToPoly qcs).map (Int.castRingHom ℝ)).natDegree = qcs.length - 1 := by
      cases qcs with
      | nil => simp at hhead
      | cons a tail =>
        have ha : a = 1 := by simpa using hhead
        subst ha
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
          natDegree_revCoeffsToPoly_one_cons]
        rfl
    have hR : (ys.map fun y ↦ X - C y).prod.natDegree = ys.length := by
      have hm : (ys.map fun y ↦ X - C y).prod = ∏ i : Fin ys.length, (X - C (ys[i])) := by
        rw [← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        simp
      rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
      simp
    rw [← hR, ← heq, hL]
  rcases qcs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · simp at hhead
  · simp at hlen_lo
  · have ha : a = 1 := by simpa using hhead
    subst ha
    have hy_len : ys.length = 1 := by simpa using hdeg
    rcases ys with _ | ⟨y₁, _ | _⟩ <;> simp at hy_len
    have hc0 := congrArg (Polynomial.eval (0 : ℝ)) heq
    simp only [revCoeffsToPoly_cons, revCoeffsToPoly_nil, List.length_singleton,
      List.length_nil, pow_one, pow_zero, add_zero, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_add, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Polynomial.eval_sub, zero_sub] at hc0
    change (b : ℝ) = -y₁ at hc0
    have hy1 : y₁ = (-b : ℤ) := by
      simp only [Int.cast_neg]
      linarith
    simp [newtonPowerSum, hy1]
  · have ha : a = 1 := by simpa using hhead
    subst ha
    have hy_len : ys.length = 2 := by simpa using hdeg
    rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;> simp at hy_len
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, newtonPowerSum]
    refine newtonDeg2_eq ?_ n
    simpa [revCoeffsToPoly_cons, add_assoc] using heq.symm
  · have ha : a = 1 := by simpa using hhead
    subst ha
    have hy_len : ys.length = 3 := by simpa using hdeg
    rcases ys with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | _⟩⟩⟩ <;> simp at hy_len
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      newtonPowerSum]
    rw [← add_assoc]
    refine newtonDeg3_eq ?_ n
    simpa [revCoeffsToPoly_cons, add_assoc, mul_assoc] using heq.symm
  · simp at hlen_hi; omega

private lemma int_cast_list_sum_map {α : Type*} (l : List α) (f : α → ℤ) :
    ((l.map f).sum : ℝ) = (l.map fun x ↦ (f x : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Computes `verlindeSum n N m` for any `n ≥ 1` directly from checked reciprocal integer
polynomials of degree $\le 3$. -/
theorem verlindeSum_eq_verlindeSeedSum {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true)
    {qList : List (List ℤ)}
    (hqchk : checkRecipSpec (verlindeScale N m : ℤ) spec qList = true)
    (hq_deg : qList.all (fun qcs ↦ (qcs.head? == some 1) && (2 ≤ qcs.length) &&
      (qcs.length ≤ 4)) = true)
    {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n N m = (verlindeSeedSum spec qList n : ℝ) := by
  obtain ⟨_, _, hfac, hroot, _⟩ := checkFactorSpec_props hN hm hqlen hq hchk
  simp only [checkRecipSpec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    bne_iff_ne] at hqchk
  obtain ⟨hqlen_eq, hqall⟩ := hqchk
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq_deg
  rw [verlindeSum_eq_binet hn N m,
    sum_distinctRoots_eq_of_checkFactorSpec hN hm hqlen hq hchk
      (fun a ↦ binetBase m N a ^ n),
    verlindeSeedSum, Int.cast_mul, Int.cast_ofNat, int_cast_list_sum_map]
  congr 1
  have hzip_sum : ∀ (l₁ : List (List ℤ × ℕ × List (List ℤ))) (l₂ : List (List ℤ)),
      l₂.length = l₁.length →
      (∀ p ∈ l₁.zip l₂,
        (p.1.2.1 : ℝ) * (p.1.2.2.map fun r ↦ binetBase m N (evalReal m r) ^ n).sum =
          (((p.1.2.1 : ℤ) * newtonPowerSum p.2 n : ℤ) : ℝ)) →
      (l₁.map fun e ↦
          (e.2.1 : ℝ) * (e.2.2.map fun r ↦ binetBase m N (evalReal m r) ^ n).sum).sum =
        ((l₁.zip l₂).map fun p ↦ (((p.1.2.1 : ℤ) * newtonPowerSum p.2 n : ℤ) : ℝ)).sum := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl₂ _
      cases l₂ with
      | nil => simp
      | cons _ _ => simp at hl₂
    | cons e l₁ ih =>
      intro l₂ hl₂ hall
      cases l₂ with
      | nil => simp at hl₂
      | cons q l₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hl₂
        simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hall.1, ih l₂ hl₂ hall.2]
  refine hzip_sum spec qList hqlen_eq ?_
  intro ⟨e, qcs⟩ hp
  have he : e ∈ spec := (List.of_mem_zip hp).1
  have hq_mem : qcs ∈ qList := (List.of_mem_zip hp).2
  obtain ⟨⟨hhead, hlo⟩, hhi⟩ := hq_deg qcs hq_mem
  obtain ⟨⟨hne, hp0⟩, hqeq⟩ := hqall (e, qcs) hp
  have hreal_e : ∀ r ∈ e.2.2, ((evalReal m r : ℝ) : ℂ) = evalRev (circleRoot m 1) r :=
    fun r hr ↦ (hroot r (List.mem_flatMap.mpr ⟨e, he, hr⟩)).2.2.2
  have hpos_e : ∀ r ∈ e.2.2, 0 < evalReal m r :=
    fun r hr ↦ (hroot r (List.mem_flatMap.mpr ⟨e, he, hr⟩)).2.2.1
  have heq := recip_factor_eq_of_check (N := N) qTail hq (hfac e he).2.2 hreal_e hpos_e
    (by simpa [List.isEmpty_iff] using hne) hp0 hqeq
  have heq' : (revCoeffsToPoly qcs).map (Int.castRingHom ℝ) =
      ((e.2.2.map fun r ↦ binetBase m N (evalReal m r)).map fun y ↦ X - C y).prod := by
    rw [heq, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    simp [binetBase_def]
  have hpow := sum_pow_eq_newtonPowerSum_of_prod hhead hlo hhi heq' n
  rw [List.map_map] at hpow
  dsimp only [Function.comp_def] at hpow ⊢
  rw [hpow]
  push_cast
  rfl

/-- Root-power sum equality for a monic quadratic whose roots are explicitly given by `α, β`. -/
theorem sum_pow_eq_of_quadratic {y₁ y₂ α β : ℝ}
    (h : (X - C y₁) * (X - C y₂) = (X - C α) * (X - C β)) (n : ℕ) :
    y₁ ^ n + y₂ ^ n = α ^ n + β ^ n := by
  have heval : (y₁ - α) * (y₁ - β) = 0 := by
    have he := congrArg (Polynomial.eval y₁) h
    simpa using he.symm
  have hsum : y₁ + y₂ = α + β := by
    have hL : ((X - C y₁) * (X - C y₂)).coeff 1 = -(y₁ + y₂) := by
      have hex : (X - C y₁) * (X - C y₂) = X ^ 2 + C (-(y₁ + y₂)) * X + C (y₁ * y₂) := by
        simp only [C_neg, C_add, C_mul]; ring
      rw [hex]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have hR : ((X - C α) * (X - C β)).coeff 1 = -(α + β) := by
      have hex : (X - C α) * (X - C β) = X ^ 2 + C (-(α + β)) * X + C (α * β) := by
        simp only [C_neg, C_add, C_mul]; ring
      rw [hex]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
    linarith [hL.symm.trans (hc.trans hR)]
  rcases mul_eq_zero.mp heval with h1 | h2
  · have hy1 : y₁ = α := sub_eq_zero.mp h1
    have hy2 : y₂ = β := by linarith
    rw [hy1, hy2]
  · have hy1 : y₁ = β := sub_eq_zero.mp h2
    have hy2 : y₂ = α := by linarith
    rw [hy1, hy2, add_comm]

/-! ### Modular $\mathbb{Q}$-irreducibility for degree 2 and 3 monic polynomials -/

/-- Horner integer evaluation of a highest-degree-first integer polynomial. -/
@[expose] def evalRevInt (r : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c * r ^ cs.length + evalRevInt r cs

private lemma evalRevInt_eq_eval (r : ℤ) (cs : List ℤ) :
    evalRevInt r cs = (revCoeffsToPoly cs).eval r := by
  induction cs with
  | nil => simp [evalRevInt]
  | cons c cs ih =>
    simp [evalRevInt, revCoeffsToPoly_cons, ih]

private lemma evalRevInt_modEq (k : ℕ) {r₁ r₂ : ℤ} (hr : r₁ ≡ r₂ [ZMOD k]) (cs : List ℤ) :
    evalRevInt r₁ cs ≡ evalRevInt r₂ cs [ZMOD k] := by
  induction cs with
  | nil => simp [evalRevInt]
  | cons c cs ih =>
    simp only [evalRevInt]
    exact (Int.ModEq.mul_left c (hr.pow cs.length)).add ih

/-- Any monic integer polynomial of degree 2 or 3 having no root modulo some integer `k ≥ 1`
is irreducible in `ℚ[X]`. -/
theorem irreducible_rat_of_monic_noRoot_mod {cs : List ℤ} (hhead : cs.head? = some 1)
    (hlen : cs.length = 3 ∨ cs.length = 4) {k : ℕ} (hk : 1 ≤ k)
    (hmod : (List.range k).all (fun i ↦ evalRevInt (i : ℤ) cs % (k : ℤ) != 0) = true) :
    Irreducible ((revCoeffsToPoly cs).map (Int.castRingHom ℚ)) := by
  cases cs with
  | nil => simp at hhead
  | cons a tail =>
    have ha : a = 1 := by simpa using hhead
    subst ha
    have hP_monic : (revCoeffsToPoly (1 :: tail)).Monic := monic_revCoeffsToPoly_one_cons tail
    have hP_deg : (revCoeffsToPoly (1 :: tail)).natDegree = tail.length :=
      natDegree_revCoeffsToPoly_one_cons tail
    let P := revCoeffsToPoly (1 :: tail)
    let Q := P.map (Int.castRingHom ℚ)
    have hQ_monic : Q.Monic := hP_monic.map _
    have hQ_deg : Q.natDegree = tail.length := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
    have htail_deg : tail.length = 2 ∨ tail.length = 3 := by simp at hlen; omega
    have hQ_not_unit : ¬ IsUnit Q := by
      intro hu
      have h0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    have hno_rat_root : ∀ q : ℚ, ¬ Q.IsRoot q := by
      intro q hq
      have hint : IsIntegral ℤ q := by
        refine ⟨P, hP_monic, ?_⟩
        have hcomp : algebraMap ℤ ℚ = Int.castRingHom ℚ := rfl
        rw [hcomp, Polynomial.eval₂_eq_eval_map]
        exact hq
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have hrP : P.eval r = 0 := by
        apply Int.cast_injective (α := ℚ)
        have hr' : (r : ℚ) = q := hr
        rw [← hr'] at hq
        simpa [Q] using hq
      have hr_ev : evalRevInt r (1 :: tail) = 0 := by
        rw [evalRevInt_eq_eval]; exact hrP
      let r₀ : ℤ := r % (k : ℤ)
      have hmodEq : evalRevInt r₀ (1 :: tail) ≡ evalRevInt r (1 :: tail) [ZMOD k] :=
        evalRevInt_modEq k (Int.mod_modEq r k) (1 :: tail)
      rw [hr_ev] at hmodEq
      have hrem : evalRevInt r₀ (1 :: tail) % (k : ℤ) = 0 := by
        simpa [Int.ModEq] using hmodEq
      have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg r (Int.natCast_ne_zero.mpr (by omega))
      have hr₀_lt : r₀ < (k : ℤ) := Int.emod_lt_of_pos r (Int.natCast_pos.mpr hk)
      have hmem : r₀.toNat ∈ List.range k := List.mem_range.mpr (by omega)
      simp only [List.all_eq_true, bne_iff_ne] at hmod
      have hne := hmod r₀.toNat hmem
      have hcast : ((r₀.toNat : ℕ) : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_nn
      rw [hcast] at hne
      exact hne hrem
    refine ⟨hQ_not_unit, fun {A B} hAB ↦ ?_⟩
    change Q = A * B at hAB
    have hA0 : A ≠ 0 := fun h ↦ by rw [h, zero_mul] at hAB; exact hQ_monic.ne_zero hAB
    have hB0 : B ≠ 0 := fun h ↦ by rw [h, mul_zero] at hAB; exact hQ_monic.ne_zero hAB
    by_contra hneither
    rw [not_or] at hneither
    have hA_deg : 1 ≤ A.natDegree := by
      by_contra hlt
      have h0 : A.natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
      have hc0 : c ≠ 0 := fun hc0 ↦ hA0 (by rw [← hc, hc0, C_0])
      exact hneither.1 (by rw [← hc]; exact isUnit_C.mpr hc0.isUnit)
    have hB_deg : 1 ≤ B.natDegree := by
      by_contra hlt
      have h0 : B.natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
      have hc0 : c ≠ 0 := fun hc0 ↦ hB0 (by rw [← hc, hc0, C_0])
      exact hneither.2 (by rw [← hc]; exact isUnit_C.mpr hc0.isUnit)
    have hsum_deg : A.natDegree + B.natDegree = Q.natDegree := by
      rw [hAB, Polynomial.natDegree_mul hA0 hB0]
    rcases (by omega : A.natDegree = 1 ∨ B.natDegree = 1) with hA1 | hB1
    · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_natDegree_eq_one hA1
      exact hno_rat_root q (by rw [hAB, Polynomial.IsRoot, eval_mul, hq, zero_mul])
    · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_natDegree_eq_one hB1
      exact hno_rat_root q (by rw [hAB, Polynomial.IsRoot, eval_mul, hq, mul_zero])

end Papers.arxiv_2609_36088
