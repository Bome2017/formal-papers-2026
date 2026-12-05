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

public import PaperLib.Data.Nat.Zeckendorf
public import Papers.arxiv_2609_36088.FactorBridge
public import Papers.arxiv_2609_36088.Resultant

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit $\mathrm{SU}(6)$ and $\mathrm{SU}(8)$ Verlinde Sum Examples

Higher-rank worked examples from Jorgenson, Karlsson, and Smajlović (`arXiv:2609.36088`, `v1`)
under standard Lean axioms (`ex:N6m8`, `eq:N6m8_D_formula`, `ex:N6m8-full`, `ex:N8m10`,
`eq:binet Vn8,10`, `eq:Vn8,10`):
* $(N, m) = (6, 8)$: `ex68_alcove_point_check`, `spectral_six_eight`, `verlindeSum_six_eight_binet`,
  `verlindeSum_six_eight_rec`, `verlindeSum_six_eight_seeds`, `verlindeSum_five_six_eight`.
* $(N, m) = (8, 10)$: `spectral_eight_ten`, `verlindeSum_eight_ten_binet`,
  `verlindeSum_eight_ten_fib_lucas`, `verlindeSum_eight_ten_rec`, `verlindeSum_eight_ten_seeds`,
  `verlindeSum_eight_ten_reproduced`. Source: Sections 1, 4, 6. Errata: None.
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Common algebraic and Fibonacci–Lucas helpers -/

private lemma map_revCoeffs_deg1 {R : Type*} [CommRing R] (a : ℤ) :
    (revCoeffsToPoly [1, a]).map (Int.castRingHom R) = X + C (a : R) := by
  simp [revCoeffsToPoly_cons]

private lemma map_revCoeffs_deg2 {R : Type*} [CommRing R] (a b : ℤ) :
    (revCoeffsToPoly [1, a, b]).map (Int.castRingHom R) =
      X ^ 2 + C (a : R) * X + C (b : R) := by simp [revCoeffsToPoly_cons]; ring

private def coeffRev : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: r, k => (if k = r.length then c else 0) + coeffRev r k

private lemma coeff_revCoeffsToPoly :
    ∀ (cs : List ℤ) (k : ℕ), (revCoeffsToPoly cs).coeff k = coeffRev cs k
  | [], _ => by simp [coeffRev]
  | c :: r, k => by simp only [revCoeffsToPoly_cons, coeff_add, coeff_C_mul_X_pow, coeffRev,
      coeff_revCoeffsToPoly r k]

private lemma irr_quad {a b k : ℕ} (hk : 1 ≤ k)
    (hm : (List.range k).all (fun i ↦ evalRevInt (i : ℤ) [1, -(a : ℤ), b] % k != 0) = true) :
    Irreducible (X ^ 2 - C (a : ℚ) * X + C (b : ℚ)) := by
  have h := irreducible_rat_of_monic_noRoot_mod (cs := [1, -(a : ℤ), b]) rfl (Or.inl rfl) hk hm
  rw [map_revCoeffs_deg2] at h; simpa [C_neg, neg_mul, sub_eq_add_neg] using h

private lemma add_pow_eq_newtonDeg2 {b c : ℤ} {α β : ℝ}
    (hsum : α + β = -(b : ℝ)) (hprod : α * β = (c : ℝ)) (n : ℕ) :
    α ^ n + β ^ n = (newtonDeg2 b c n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [newtonDeg2]; norm_num
  | one => simpa [newtonDeg2] using hsum
  | more k ih0 ih1 =>
    rw [show newtonDeg2 b c (k + 2) = -b * newtonDeg2 b c (k + 1) - c * newtonDeg2 b c k from rfl]
    push_cast; rw [show α ^ (k + 2) + β ^ (k + 2) = (α + β) * (α ^ (k + 1) + β ^ (k + 1)) -
      (α * β) * (α ^ k + β ^ k) by ring, hsum, hprod, ih1, ih0]

private lemma newtonDeg2_eq_pow_mul_lucas_two (s : ℤ) (n : ℕ) :
    newtonDeg2 (-3 * s) (s ^ 2) n = s ^ n * Nat.lucas (2 * n) := by
  have hstep (k : ℕ) :
      (Nat.lucas (2 * (k + 2)) : ℤ) = 3 * Nat.lucas (2 * (k + 1)) - Nat.lucas (2 * k) := by
    have h1 := Nat.lucas_add_two (2 * k); have h2 := Nat.lucas_add_two (2 * k + 1)
    have h3 := Nat.lucas_add_two (2 * k + 2); simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
    rw [show 2 * (k + 2) = 2 * k + 4 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]; omega
  induction n using Nat.twoStepInduction with
  | zero => change (2 : ℤ) = _; simp
  | one => rw [show newtonDeg2 (-3 * s) (s ^ 2) 1 = -(-3 * s) from rfl, mul_one, pow_one,
      Nat.lucas_two]; ring
  | more k ih0 ih1 =>
    rw [show newtonDeg2 (-3 * s) (s ^ 2) (k + 2) = -(-3 * s) * newtonDeg2 (-3 * s) (s ^ 2)
      (k + 1) - s ^ 2 * newtonDeg2 (-3 * s) (s ^ 2) k from rfl, ih1, ih0, hstep k]; ring

private lemma lucas_add_two_eq_five_mul_fib (k : ℕ) :
    Nat.lucas (k + 2) + Nat.lucas k = 5 * Nat.fib (k + 1) := by
  have h1 := Nat.two_mul_fib_succ k; have h2 := Nat.two_mul_fib_succ (k + 1)
  have hf := Nat.fib_add_two (n := k); rw [show k + 1 + 1 = k + 2 from rfl] at h2
  rw [Nat.lucas_add_two]; omega

private def fibLucasMix (n : ℕ) : ℤ :=
  5 ^ ((n + 1) / 2) * if Even n then (Nat.lucas n : ℤ) else (Nat.fib n : ℤ)

private lemma fibLucasMix_step (k : ℕ) :
    fibLucasMix (k + 2) = 5 * fibLucasMix (k + 1) - 5 * fibLucasMix k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hL : (Nat.lucas (m + m + 2) : ℤ) + (Nat.lucas (m + m) : ℤ) =
        5 * (Nat.fib (m + m + 1) : ℤ) := by exact_mod_cast lucas_add_two_eq_five_mul_fib (m + m)
    simp only [fibLucasMix, show Even (m + m) from ⟨m, rfl⟩, show Even (m + m + 2) from
      ⟨m + 1, by ring⟩, show ¬ Even (m + m + 1) from by rintro ⟨t, ht⟩; omega, ↓reduceIte,
      show (m + m + 1) / 2 = m by omega, show (m + m + 1 + 1) / 2 = m + 1 by omega,
      show (m + m + 2 + 1) / 2 = m + 1 by omega, pow_succ]; linear_combination 5 ^ m * 5 * hL
  · have hF : (Nat.lucas (2 * m + 1 + 1) : ℤ) =
        (Nat.fib (2 * m + 1) : ℤ) + (Nat.fib (2 * m + 1 + 2) : ℤ) := by
      exact_mod_cast Nat.lucas_succ_eq_fib_add_fib_add_two (2 * m + 1)
    simp only [fibLucasMix, show ¬ Even (2 * m + 1) from by rintro ⟨t, ht⟩; omega,
      show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩, show ¬ Even (2 * m + 1 + 2) from by
      rintro ⟨t, ht⟩; omega, ↓reduceIte, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 2 + 1) / 2 = m + 2 by
      omega, pow_succ]; linear_combination -((5 : ℤ) ^ (m + 1) * 5 * hF)

private lemma newtonDeg2_80_1280 (n : ℕ) :
    newtonDeg2 (-80) 1280 n =
      16 ^ n * 5 ^ ((n + 1) / 2) * if Even n then (Nat.lucas n : ℤ) else (Nat.fib n : ℤ) := by
  have haux : ∀ k : ℕ, newtonDeg2 (-80) 1280 k = 16 ^ k * fibLucasMix k := fun k ↦ by
    induction k using Nat.twoStepInduction with
    | zero => change (2 : ℤ) = _; simp [fibLucasMix]
    | one => change (-(-80) : ℤ) = _; simp [fibLucasMix]
    | more k ih0 ih1 =>
      rw [show newtonDeg2 (-80) 1280 (k + 2) = -(-80) * newtonDeg2 (-80) 1280 (k + 1) -
        1280 * newtonDeg2 (-80) 1280 k from rfl, ih1, ih0, fibLucasMix_step k]; ring
  rw [haux n, fibLucasMix, mul_assoc]

private lemma rec_of_fold {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m)
    (hq : circleRoot m 1 ^ qTail.length + evalRev (circleRoot m 1) qTail = 0)
    {spec : List (List ℤ × ℕ × List (List ℤ))} (hchk : checkFactorSpec m N qTail spec = true)
    {cVal : ℤ} (hc : (verlindeScale N m : ℤ) = cVal) {qList : List (List ℤ)}
    (hqchk : checkRecipSpec cVal spec qList = true) {cs : List ℤ} (hhead : cs.head? = some 1)
    (hfold : qList.foldl mulPolyRev [1] = cs) {n : ℕ} (hn : cs.length - 1 < n) :
    verlindeSum n N m = ∑ i : Fin (cs.length - 1),
      (-(coeffRev cs i.1 : ℝ)) * verlindeSum (n - (cs.length - 1) + i.1) N m := by
  have hR := congrArg (Polynomial.map (Int.castRingHom ℝ))
    ((prod_revCoeffsToPoly_eq_foldl qList).trans (congrArg revCoeffsToPoly hfold))
  rw [Polynomial.map_list_prod, List.map_map] at hR
  simpa [coeff_revCoeffsToPoly] using verlindeSum_rec_step hhead (by
    simpa [Function.comp_def] using (minimalVerlindePoly_eq_of_checkRecipSpec hN hm hqlen hq hchk
      (hc ▸ hqchk)).trans hR) hn

private lemma prod_lin_pow_eval_zero_mem (M : List (ℝ × ℕ)) {a : ℝ}
    (h : (M.map fun p : ℝ × ℕ ↦ (X - C p.1) ^ p.2).prod.eval a = 0) : a ∈ M.map Prod.fst := by
  rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff] at h
  simp only [List.mem_map, Prod.exists] at h; rcases h with ⟨_, ⟨x, k, hm, rfl⟩, h0⟩
  simp only [eval_pow, eval_sub, eval_X, eval_C] at h0
  exact List.mem_map.mpr ⟨(x, k), hm, (sub_eq_zero.mp (pow_eq_zero_iff'.mp h0).1).symm⟩

private lemma rootMult_mul_X_sub_C {a : ℝ} {k : ℕ} {Q : ℝ[X]} (hQ : Q.eval a ≠ 0) :
    ((X - C a) ^ k * Q).rootMultiplicity a = k := by
  have hnz : (X - C a) ^ k * Q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) fun h ↦ hQ (by rw [h, eval_zero])
  rw [Polynomial.rootMultiplicity_mul hnz, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero hQ, add_zero]

private lemma spectral_roots_of_prod {m N : ℕ} (L : List (ℝ × ℕ))
    (hP : verlindePoly m N = (L.map fun p : ℝ × ℕ ↦ (X - C p.1) ^ p.2).prod)
    (hnd : (L.map Prod.fst).Nodup) (hpos : ∀ p ∈ L, 0 < p.2) :
    distinctRoots m N = (L.map Prod.fst).toFinset ∧ ∀ p ∈ L, rootMult m N p.1 = p.2 := by
  classical
  have hrm : ∀ (M : List (ℝ × ℕ)), (M.map Prod.fst).Nodup → ∀ p ∈ M,
      (M.map fun q : ℝ × ℕ ↦ (X - C q.1) ^ q.2).prod.rootMultiplicity p.1 = p.2 := by
    intro M; induction M with
    | nil => intro _ _ hp; simp at hp
    | cons q M ih =>
      intro hM p hp; rw [List.map_cons, List.nodup_cons] at hM; rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hp with rfl | hpM
      · exact rootMult_mul_X_sub_C (mt (prod_lin_pow_eval_zero_mem M) hM.1)
      · have hM0 : (M.map fun r : ℝ × ℕ ↦ (X - C r.1) ^ r.2).prod ≠ 0 := List.prod_ne_zero
          fun h ↦ let ⟨r, _, hr⟩ := List.mem_map.mp h; pow_ne_zero _ (X_sub_C_ne_zero r.1) hr
        have h0 : ((X - C q.1) ^ q.2).eval p.1 ≠ 0 := by
          simpa using pow_ne_zero q.2 (sub_ne_zero.mpr fun (h : p.1 = q.1) ↦
            hM.1 (h ▸ List.mem_map.mpr ⟨p, hpM, rfl⟩))
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hM0),
          Polynomial.rootMultiplicity_eq_zero h0, zero_add]; exact ih hM.2 p hpM
  have hdist : distinctRoots m N = (L.map Prod.fst).toFinset := by
    ext r
    have hmem : r ∈ distinctRoots m N ↔ (verlindePoly m N).IsRoot r := by
      rw [verlindePoly_eq_prod_distinctRoots, Polynomial.IsRoot, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff]
      exact ⟨fun hr ↦ ⟨r, hr, by simp [Nat.ne_of_gt (rootMult_pos_iff.mpr hr)]⟩, fun ⟨_, _, h0⟩ ↦
        by simp only [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at h0
           rwa [h0.1]⟩
    rw [hmem, hP, Polynomial.IsRoot, List.mem_toFinset]
    refine ⟨prod_lin_pow_eval_zero_mem L, fun hr ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; rw [Polynomial.eval_list_prod, List.prod_eq_zero_iff]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [Nat.ne_of_gt (hpos p hp)]⟩
  refine ⟨hdist, fun p hp ↦ ?_⟩
  have hmem : p.1 ∈ distinctRoots m N :=
    hdist ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hr : (∏ b ∈ (distinctRoots m N).erase p.1, (X - C b) ^ rootMult m N b).eval p.1 ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro b hb
    simpa using pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)
  have hm := congrArg (Polynomial.rootMultiplicity p.1) (verlindePoly_eq_prod_distinctRoots m N)
  rw [← Finset.mul_prod_erase _ _ hmem, rootMult_mul_X_sub_C hr] at hm
  rw [← hm, hP]; exact hrm L hnd p hp

/-! ### Examples `ex:N6m8` & `ex:N6m8-full` ($N = 6, m = 8$) -/

private def spec_6_8 : List (List ℤ × ℕ × List (List ℤ)) :=
  [([1, -8192], 6, [[8192]]), ([1, -16384], 3, [[16384]]),
   ([1, -16384, 33554432], 6, [[-4096, 0, 4096, 8192], [4096, 0, -4096, 8192]])]

private def qList_6_8 : List (List ℤ) := [[1, -24], [1, -12], [1, -96, 1152]]
private def charList_6_8 : List ℤ := [1, -132, 4896, -69120, 331776]
private lemma check_6_8 : checkFactorSpec 8 6 [0, 0, 0, 1] spec_6_8 = true := by decide
private lemma recip_6_8 : checkRecipSpec 196608 spec_6_8 qList_6_8 = true := by decide
private lemma foldl_qList_6_8 : qList_6_8.foldl mulPolyRev [1] = charList_6_8 := by decide

private lemma seedSum_6_8 {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 6 8 = (verlindeSeedSum spec_6_8 qList_6_8 n : ℝ) :=
  verlindeSum_eq_verlindeSeedSum (by omega) (by omega) cycloAnnih_eight.1 cycloAnnih_eight.2
    check_6_8 ((by norm_num [verlindeScale_def] : (verlindeScale 6 8 : ℤ) = 196608) ▸ recip_6_8)
    (by decide) hn

/-- Explicit check at $x = (1, 2, 3, 4, 6) \in \mathcal{A}(8, 6)$ (`ex:N6m8`, `ex:N6m8-full`):
$(-1)^{\binom{6}{2}} = -1$, $\Delta(u(x))^2 = -8192$, $W_6(u; 8192) = 0$, and $r_x = 8192$. -/
theorem ex68_alcove_point_check :
    (![1, 2, 3, 4, 6] : Fin 5 → ℤ) ∈ alcove 8 6 ∧ (-1 : ℂ) ^ Nat.choose 6 2 = -1 ∧
      vandermondeProd (alcoveTupleC (N := 6) 8 (![1, 2, 3, 4, 6] : Fin 5 → ℤ)) ^ 2 = -8192 ∧
      evalAuxPolyW (alcoveSubTupleC (N := 6) 8 (![1, 2, 3, 4, 6] : Fin 5 → ℤ)) (8192 : ℂ) = 0 ∧
      alcoveRoot (N := 6) 8 (![1, 2, 3, 4, 6] : Fin 5 → ℤ) = 8192 := by
  let x : Fin (6 - 1) → ℤ := ![1, 2, 3, 4, 6]
  have hx : x ∈ alcove 8 6 := mem_alcove_iff.mpr ⟨Fin.strictMono_iff_lt_succ.mpr
    fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  have hrx : alcoveRoot (N := 6) 8 x = 8192 := by
    have hev := evalRev_alcoveCycloNorm (N := 6) (m := 8) (by omega) (by omega) [0, 0, 0, 1]
      cycloAnnih_eight.2 (xs := [1, 2, 3, 4, 6]) rfl
    rw [show alcoveCycloNorm 8 [0, 0, 0, 1] [1, 2, 3, 4, 6] = [8192] by decide,
      show listToAlcoveTuple 5 [1, 2, 3, 4, 6] = x by rw [← show List.ofFn x = [1, 2, 3, 4, 6] by
        simp [x], listToAlcoveTuple_ofFn], evalRev_singleton] at hev
    exact Complex.ofReal_injective (by simpa using hev.symm)
  have hsign : (-1 : ℂ) ^ Nat.choose 6 2 = -1 := by norm_num [Nat.choose]
  have hprod : (∏ i : Fin 5, (alcoveSubTupleC (N := 6) 8 x i) ^ 5) = 1 := by
    have hpow (i : Fin 5) : (alcoveSubTupleC (N := 6) 8 x i) ^ 5 = circleRoot 8 (5 * x i) := by
      rw [alcoveSubTupleC_apply, circleRoot_eq_zpow, ← zpow_natCast, ← zpow_mul,
        ← circleRoot_eq_zpow, Nat.cast_ofNat, mul_comm]
    simp_rw [hpow, Fin.prod_univ_five, ← circleRoot_add]
    rw [circleRoot_eq_of_zmod_eq (by omega) (by decide : ((5 * x 0 + 5 * x 1 + 5 * x 2 +
      5 * x 3 + 5 * x 4 : ℤ) : ZMod 8) = ((0 : ℤ) : ZMod 8)), circleRoot_zero]
  have hv2 : vandermondeProd (alcoveTupleC (N := 6) 8 x) ^ 2 = -8192 := by
    rw [← oneConsFin_alcoveSubTupleC (by omega : 1 ≤ 6) 8 x, vandermondeProd_oneConsFin_sq _
      (fun i ↦ by simp [alcoveSubTupleC_apply]), oneConsFin_alcoveSubTupleC (by omega : 1 ≤ 6)
      8 x, ← alcoveRoot_eq_normSq_vandermondeProd, hrx, hsign, hprod]; norm_num
  exact ⟨hx, hsign, hv2, by rw [evalAuxPolyW_def, hprod,
    oneConsFin_alcoveSubTupleC (by omega : 1 ≤ 6) 8 x, hv2, hsign]; norm_num, hrx⟩

/-- Spectral invariants, `verlindePoly 8 6` (`eq:N6m8_D_formula`), $\mathbb{Q}$-irreducibility,
`distinctRoots 8 6`, `rootMult 8 6`, `widetildeD 8 6 ℝ`, and `minimalVerlindePoly 6 8` for
$(N, m) = (6, 8)$ (`ex:N6m8`, `ex:N6m8-full`). -/
theorem spectral_six_eight :
    alcoveCard 6 8 = 21 ∧ verlindeScale 6 8 = 196608 ∧ resultantSign 6 8 = 1 ∧ kMin 6 8 = 4 ∧
      verlindePoly 8 6 =
        (X - C 8192) ^ 6 * (X - C 16384) ^ 3 * (X ^ 2 - C 16384 * X + C 33554432) ^ 6 ∧
      Irreducible (X ^ 2 - C 16384 * X + C 33554432 : ℚ[X]) ∧
      distinctRoots 8 6 =
        {8192, 16384, 8192 + 4096 * Real.sqrt 2, 8192 - 4096 * Real.sqrt 2} ∧
      rootMult 8 6 8192 = 6 ∧ rootMult 8 6 16384 = 3 ∧
      rootMult 8 6 (8192 + 4096 * Real.sqrt 2) = 6 ∧
      rootMult 8 6 (8192 - 4096 * Real.sqrt 2) = 6 ∧
      widetildeD 8 6 ℝ = X ^ 30248 * (X - C 8192) ^ 720 *
        (X - C 16384) ^ 360 * (X ^ 2 - C 16384 * X + C 33554432) ^ 720 ∧
      widetildeD 8 6 ℝ = X ^ 30248 * verlindePoly 8 6 ^ 120 ∧
      minimalVerlindePoly 6 8 = (X - C 24) * (X - C 12) * (X ^ 2 - C 96 * X + C 1152) ∧
      minimalVerlindePoly 6 8 =
        X ^ 4 - C 132 * X ^ 3 + C 4896 * X ^ 2 - C 69120 * X + C 331776 := by
  have hcard : alcoveCard 6 8 = 21 := by rw [alcoveCard_def]; decide
  have hD := verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_eight.1
    cycloAnnih_eight.2 check_6_8
  simp only [spec_6_8, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, map_revCoeffs_deg2, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_assoc] at hD
  let α := 8192 + 4096 * Real.sqrt 2; let β := 8192 - 4096 * Real.sqrt 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquad : X ^ 2 - C 16384 * X + C 33554432 = (X - C α) * (X - C β) := by
    rw [← show α + β = 16384 by ring, ← show α * β = 33554432 by
      linear_combination -4096 ^ 2 * hsq2]; simp only [C_add, C_mul]; ring
  have hD_lin : verlindePoly 8 6 = ([(8192, 6), (16384, 3), (α, 6), (β, 6)].map fun p : ℝ × ℕ ↦
      (X - C p.1) ^ p.2).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hD, hquad, mul_pow, mul_assoc]
  have h1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnd : ([8192, 16384, α, β] : List ℝ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_self, and_true]
    refine ⟨⟨by norm_num, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> (dsimp only [α, β]; linarith)
  obtain ⟨hdist, hrm⟩ := spectral_roots_of_prod [(8192, 6), (16384, 3), (α, 6), (β, 6)]
    hD_lin hnd (by simp)
  have hmin := minimalVerlindePoly_eq_of_checkRecipSpec (by omega) (by omega) cycloAnnih_eight.1
    cycloAnnih_eight.2 check_6_8 ((by norm_num [verlindeScale_def] :
      (verlindeScale 6 8 : ℤ) = 196608) ▸ recip_6_8)
  simp only [qList_6_8, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, map_revCoeffs_deg2, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_assoc] at hmin
  have hwide : widetildeD 8 6 ℝ = X ^ 30248 * verlindePoly 8 6 ^ 120 := by
    rw [widetildeD_eq (by omega) (by omega), resultantSign_of_three_le (by omega), hcard]; norm_num
  refine ⟨hcard, by norm_num [verlindeScale_def], resultantSign_of_three_le (by omega) 8,
    by rw [kMin_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_eight.1 cycloAnnih_eight.2
      check_6_8]; decide, hD, irr_quad (k := 3) (by decide) (by decide), by simpa using hdist,
    hrm (8192, 6) (by simp), hrm (16384, 3) (by simp), hrm (α, 6) (by simp), hrm (β, 6) (by simp),
    by rw [hwide, hD, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; simp only [mul_assoc],
    hwide, hmin, by rw [hmin]; simp only [C_ofNat]; ring⟩

/-- Binet formula for $V_n(6, 8)$ ($n \ge 1$) (`ex:N6m8-full`, Section 4 remark). -/
theorem verlindeSum_six_eight_binet {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 6 8 = 2 * (6 * 24 ^ n + 3 * 12 ^ n +
      6 * (48 + 24 * Real.sqrt 2) ^ n + 6 * (48 - 24 * Real.sqrt 2) ^ n) := by
  have hs : verlindeSeedSum spec_6_8 qList_6_8 n = 2 * ([6 * (-(-24 : ℤ)) ^ n,
      3 * (-(-12 : ℤ)) ^ n, 6 * newtonDeg2 (-96) 1152 n] : List ℤ).sum := rfl
  have hseed : (verlindeSeedSum spec_6_8 qList_6_8 n : ℝ) =
      2 * (6 * 24 ^ n + 3 * 12 ^ n + 6 * (newtonDeg2 (-96) 1152 n : ℝ)) := by
    rw [hs]; simp; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnewt := add_pow_eq_newtonDeg2 (b := -96) (c := 1152) (α := 48 + 24 * Real.sqrt 2)
    (β := 48 - 24 * Real.sqrt 2) (by ring) (by linear_combination -24 ^ 2 * hsq2) n
  rw [seedSum_6_8 hn, hseed, ← hnewt]; ring

/-- Order-$4$ minimal linear recursion for $V_n(6, 8)$ ($n > 4$, `ex:N6m8-full`). -/
theorem verlindeSum_six_eight_rec {n : ℕ} (hn : 4 < n) :
    verlindeSum n 6 8 = 132 * verlindeSum (n - 1) 6 8 - 4896 * verlindeSum (n - 2) 6 8 +
      69120 * verlindeSum (n - 3) 6 8 - 331776 * verlindeSum (n - 4) 6 8 := by
  have h := rec_of_fold (by omega) (by omega) cycloAnnih_eight.1 cycloAnnih_eight.2 check_6_8
    (by norm_num [verlindeScale_def]) recip_6_8 (cs := charList_6_8) rfl foldl_qList_6_8
    (by simpa [charList_6_8] using hn)
  rw [show charList_6_8.length - 1 = 4 from rfl] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, zero_add,
    show n - 4 + 1 = n - 3 by omega, show n - 4 + 2 = n - 2 by omega,
    show n - 4 + 3 = n - 1 by omega] at h
  rw [h]; norm_num [charList_6_8, coeffRev]; ring

/-- Exact initial seeds $V_1(6, 8), \dots, V_4(6, 8)$ (`ex:N6m8-full`). -/
theorem verlindeSum_six_eight_seeds :
    verlindeSum 1 6 8 = 1512 ∧ verlindeSum 2 6 8 = 90720 ∧
      verlindeSum 3 6 8 = 6811776 ∧ verlindeSum 4 6 8 = 545564160 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [seedSum_6_8 (by decide)]; norm_cast

/-- Reproduced value $V_5(6, 8) = 44432934912$ (`ex:N6m8-full`). -/
theorem verlindeSum_five_six_eight : verlindeSum 5 6 8 = 44432934912 := by
  obtain ⟨s1, s2, s3, s4⟩ := verlindeSum_six_eight_seeds
  have h := verlindeSum_six_eight_rec (n := 5) (by decide); norm_num [s1, s2, s3, s4] at h; exact h

/-! ### Example `ex:N8m10` ($N = 8, m = 10$, `eq:binet Vn8,10`, `eq:Vn8,10`) -/

private def spec_8_10 : List (List ℤ × ℕ × List (List ℤ)) :=
  [([1, -3000000, 1000000000000], 8,
     [[-1000000, 1000000, 0, 2000000], [1000000, -1000000, 0, 1000000]]),
   ([1, -5000000, 5000000000000], 8,
     [[-1000000, 1000000, 0, 3000000], [1000000, -1000000, 0, 2000000]]),
   ([1, -4000000], 4, [[4000000]])]

private def qList_8_10 : List (List ℤ) := [[1, -240, 6400], [1, -80, 1280], [1, -20]]
private def charList_8_10 : List ℤ := [1, -340, 33280, -1356800, 24576000, -163840000]

private def repData10 : ℕ → List ℤ × List ℤ × List ℤ × List ℤ
  | 0 => ([3, 4, 5, 6, 7, 8, 9], [60, 40, 10, -10, -40, -60, -40, -10, 10, 40],
      [40000, 20000, 0, 0, -20000, -40000, -20000, 0, 0, 20000],
      [1000000, -1000000, 0, 1000000])
  | 1 => ([2, 4, 5, 6, 7, 8, 9], [300, 200, 50, -50, -200, -300, -200, -50, 50, 200],
      [120000, 80000, 20000, -20000, -80000, -120000, -80000, -20000, 20000, 80000],
      [1000000, -1000000, 0, 2000000])
  | 2 => ([2, 3, 5, 6, 7, 8, 9], [60, 40, 10, -10, -40, -60, -40, -10, 10, 40],
      [200000, 160000, 60000, -60000, -160000, -200000, -160000, -60000, 60000, 160000],
      [-1000000, 1000000, 0, 2000000])
  | 3 => ([2, 3, 4, 6, 7, 8, 9], [1300, -300, -325, -300, -325, 1200, -325, -300, -325, -300],
      [180000, 145000, 55000, -55000, -145000, -180000, -145000, -55000, 55000, 145000],
      [-1000000, 1000000, 0, 3000000])
  | _ => ([2, 3, 4, 5, 7, 8, 9], [40, 10, -10, 10, -10, -40, -10, 10, -10, 10],
      [24000, 16000, 4000, -4000, -16000, -24000, -16000, -4000, 4000, 16000], [4000000])

private lemma alcoveCycloNorm_10_rep {i : ℕ} (hi : i < 5) :
    alcoveCycloNorm 10 [-1, 1, -1, 1] (repData10 i).1 = (repData10 i).2.2.2 ∧
      (repData10 i).1 ∈ alcoveList 10 8 ∧ (repData10 i).2.2.2.head? ≠ some 0 ∧
      (repData10 i).2.2.2.length ≤ Nat.totient 10 := by
  have hstep (k : ℕ)
      (h1 : ((diffPairs 10 (0 :: (repData10 k).1)).take 10).foldl
        (fun v d ↦ circStep 10 d v) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = (repData10 k).2.1)
      (h2 : (((diffPairs 10 (0 :: (repData10 k).1)).drop 10).take 10).foldl
        (fun v d ↦ circStep 10 d v) (repData10 k).2.1 = (repData10 k).2.2.1)
      (h3 : trimZerosRev (reduceRev [-1, 1, -1, 1] (((diffPairs 10 (0 :: (repData10 k).1)).drop
        20).foldl (fun v d ↦ circStep 10 d v) (repData10 k).2.2.1).reverse) =
        (repData10 k).2.2.2) :
      alcoveCycloNorm 10 [-1, 1, -1, 1] (repData10 k).1 = (repData10 k).2.2.2 := by
    have hs (l : List ℕ) : l = l.take 10 ++ ((l.drop 10).take 10 ++ l.drop 20) := by
      rw [show 20 = 10 + 10 from rfl, ← List.drop_drop, List.take_append_drop,
        List.take_append_drop]
    change trimZerosRev (reduceRev [-1, 1, -1, 1] ((diffPairs 10 (0 :: (repData10 k).1)).foldl
      (fun v d ↦ circStep 10 d v) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]).reverse) = (repData10 k).2.2.2
    rw [hs (diffPairs 10 (0 :: (repData10 k).1)), List.foldl_append, h1, List.foldl_append, h2, h3]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨hstep _ (by decide) (by decide) (by decide), by decide, by decide, by decide⟩

private def zset10 (xs : List ℤ) : Finset (ZMod 10) :=
  ((0 :: xs).map fun z : ℤ ↦ (z : ZMod 10)).toFinset

private lemma alcoveToZModSet_ten_eq {xs : List ℤ} (hlen : xs.length = 7) :
    alcoveToZModSet (N := 8) 10 (listToAlcoveTuple 7 xs) = zset10 xs := by
  conv_rhs => rw [← ofFn_listToAlcoveTuple hlen]
  ext y; simp only [alcoveToZModSet_def, Finset.mem_image, Finset.mem_univ, true_and, zset10,
    List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_ofFn]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩; cases a using Fin.cases with
    | zero => exact ⟨0, Or.inl rfl, by
        rw [show (0 : Fin 8) = ⟨0, by omega⟩ from rfl, alcoveExtFin_zero (by omega)]⟩
    | succ i => exact ⟨_, Or.inr ⟨i, rfl⟩, by
        rw [show i.succ = ⟨i.1 + 1, by omega⟩ from rfl, alcoveExtFin_succ (by omega)]⟩
  · rintro ⟨_, rfl | ⟨i, rfl⟩, rfl⟩
    · exact ⟨0, by rw [show (0 : Fin 8) = ⟨0, by omega⟩ from rfl, alcoveExtFin_zero (by omega)]⟩
    · exact ⟨⟨i.1 + 1, by omega⟩, by rw [alcoveExtFin_succ (by omega)]⟩

private def classify10 (xs : List ℤ) : ℕ × ℕ :=
  match ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).filter (fun k : ℕ ↦ !xs.elem (k : ℤ)) with
  | [a, b] => if b - a ≤ 5 then (b - a - 1, 11 - a) else (9 - (b - a), 11 - b)
  | _ => (0, 0)

private lemma classify10_ok :
    (alcoveList 10 8).all (fun xs ↦ let p := classify10 xs; p.1 < 5 &&
      (0 :: xs).all (fun z ↦ (0 :: (repData10 p.1).1).any
        (fun w ↦ (z : ZMod 10) + (p.2 : ZMod 10) == (w : ZMod 10))) &&
      (0 :: (repData10 p.1).1).all (fun w ↦ (0 :: xs).any
        (fun z ↦ (z : ZMod 10) + (p.2 : ZMod 10) == (w : ZMod 10)))) = true := by decide

private lemma check_8_10 : checkFactorSpec 10 8 [-1, 1, -1, 1] spec_8_10 = true := by
  have hmap : (alcoveList 10 8).map (alcoveCycloNorm 10 [-1, 1, -1, 1]) =
      (alcoveList 10 8).map (fun xs ↦ (repData10 (classify10 xs).1).2.2.2) := by
    refine List.map_congr_left fun xs hxs ↦ ?_
    have hok := List.all_eq_true.mp classify10_ok xs hxs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      beq_iff_eq] at hok
    obtain ⟨⟨hp1, h12⟩, h21⟩ := hok
    obtain ⟨hrep_norm, hrep_mem, hrep_nz, hrep_len⟩ := alcoveCycloNorm_10_rep hp1
    have himg : (zset10 xs).image (· + ((classify10 xs).2 : ZMod 10)) =
        zset10 (repData10 (classify10 xs).1).1 := by
      ext y; simp only [Finset.mem_image, zset10, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; obtain ⟨w, hw, hwz⟩ := h12 z hz; exact ⟨w, hw, hwz.symm⟩
      · rintro ⟨w, hw, rfl⟩; obtain ⟨z, hz, hwz⟩ := h21 w hw; exact ⟨_, ⟨z, hz, rfl⟩, hwz⟩
    have hxlen := length_of_mem_alcoveList hxs; have hylen := length_of_mem_alcoveList hrep_mem
    have hroot : alcoveRoot (N := 8) 10 (listToAlcoveTuple 7 xs) =
        alcoveRoot (N := 8) 10 (listToAlcoveTuple 7 (repData10 (classify10 xs).1).1) := by
      rw [alcoveRoot_eq_subsetRho (by omega) (by omega) (listToAlcoveTuple_mem_alcove hxs),
        alcoveRoot_eq_subsetRho (by omega) (by omega) (listToAlcoveTuple_mem_alcove hrep_mem),
        alcoveToZModSet_ten_eq hxlen, alcoveToZModSet_ten_eq hylen, ← himg,
        show (fun t : ZMod 10 ↦ t + ((classify10 xs).2 : ZMod 10)) = fun t ↦
          ((1 : ℤ) : ZMod 10) * t + ((classify10 xs).2 : ZMod 10) from funext fun _ ↦ by simp]
      exact (subsetRho_affine_invariant (by omega) (zset10 xs) ((classify10 xs).2 : ZMod 10)
        (Or.inl rfl)).symm
    exact evalRev_inj_of_noLeadingZero (by omega) (head?_alcoveCycloNorm_ne_zero _ _ _) hrep_nz
      (cycloAnnih_ten.1 ▸ length_alcoveCycloNorm_le _ _ _) hrep_len
      (by rw [evalRev_alcoveCycloNorm (N := 8) (m := 10) (by omega) (by omega) _ cycloAnnih_ten.2
        hxlen, hroot, ← evalRev_alcoveCycloNorm (N := 8) (m := 10) (by omega) (by omega) _
        cycloAnnih_ten.2 hylen, hrep_norm])
  let f : List (List ℤ) → Bool := fun norms ↦
    let allRoots := spec_8_10.flatMap fun e ↦ e.2.2
    let expected := spec_8_10.flatMap fun e ↦ e.2.2.flatMap (List.replicate e.2.1)
    (spec_8_10.all fun e ↦
      0 < e.2.1 && !e.2.2.isEmpty && (vietaRev [-1, 1, -1, 1] e.2.2 == e.1.map intToRev)) &&
    (nodupBool allRoots && norms.all (fun v ↦ allRoots.elem v) &&
      allRoots.all (fun r ↦ norms.count r == expected.count r))
  have hf : f ((alcoveList 10 8).map fun xs ↦ (repData10 (classify10 xs).1).2.2.2) = true := by
    decide
  rw [← hmap] at hf; exact hf

private lemma recip_8_10 : checkRecipSpec 80000000 spec_8_10 qList_8_10 = true := by decide
private lemma foldl_qList_8_10 : qList_8_10.foldl mulPolyRev [1] = charList_8_10 := by decide

private lemma seedSum_8_10 {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 8 10 = (verlindeSeedSum spec_8_10 qList_8_10 n : ℝ) :=
  verlindeSum_eq_verlindeSeedSum (by omega) (by omega) cycloAnnih_ten.1 cycloAnnih_ten.2
    check_8_10 ((by norm_num [verlindeScale_def] : (verlindeScale 8 10 : ℤ) = 80000000) ▸
      recip_8_10) (by decide) hn

/-- Spectral invariants, `verlindePoly 10 8`, $\mathbb{Q}$-irreducibility of both quadratics,
`distinctRoots 10 8`, `rootMult 10 8`, and `minimalVerlindePoly 8 10` for $(N, m) = (8, 10)$
(`ex:N8m10`). -/
theorem spectral_eight_ten :
    alcoveCard 8 10 = 36 ∧ verlindeScale 8 10 = 80000000 ∧ kMin 8 10 = 5 ∧
      verlindePoly 10 8 = (X ^ 2 - C 3000000 * X + C 1000000000000) ^ 8 *
        (X ^ 2 - C 5000000 * X + C 5000000000000) ^ 8 * (X - C 4000000) ^ 4 ∧
      Irreducible (X ^ 2 - C 3000000 * X + C 1000000000000 : ℚ[X]) ∧
      Irreducible (X ^ 2 - C 5000000 * X + C 5000000000000 : ℚ[X]) ∧
      distinctRoots 10 8 =
        {1500000 + 500000 * Real.sqrt 5, 1500000 - 500000 * Real.sqrt 5,
         2500000 + 500000 * Real.sqrt 5, 2500000 - 500000 * Real.sqrt 5, 4000000} ∧
      rootMult 10 8 (1500000 + 500000 * Real.sqrt 5) = 8 ∧
      rootMult 10 8 (1500000 - 500000 * Real.sqrt 5) = 8 ∧
      rootMult 10 8 (2500000 + 500000 * Real.sqrt 5) = 8 ∧
      rootMult 10 8 (2500000 - 500000 * Real.sqrt 5) = 8 ∧ rootMult 10 8 4000000 = 4 ∧
      minimalVerlindePoly 8 10 =
        (X ^ 2 - C 240 * X + C 6400) * (X ^ 2 - C 80 * X + C 1280) * (X - C 20) ∧
      minimalVerlindePoly 8 10 = X ^ 5 - C 340 * X ^ 4 + C 33280 * X ^ 3 -
        C 1356800 * X ^ 2 + C 24576000 * X - C 163840000 := by
  have hD := verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_ten.1
    cycloAnnih_ten.2 check_8_10
  simp only [spec_8_10, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, map_revCoeffs_deg2, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_assoc] at hD
  let α₁ := 1500000 + 500000 * Real.sqrt 5; let β₁ := 1500000 - 500000 * Real.sqrt 5
  let α₂ := 2500000 + 500000 * Real.sqrt 5; let β₂ := 2500000 - 500000 * Real.sqrt 5
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hq1 : X ^ 2 - C 3000000 * X + C 1000000000000 = (X - C α₁) * (X - C β₁) := by
    rw [← show α₁ + β₁ = 3000000 by ring, ← show α₁ * β₁ = 1000000000000 by
      linear_combination -500000 ^ 2 * hsq5]; simp only [C_add, C_mul]; ring
  have hq2 : X ^ 2 - C 5000000 * X + C 5000000000000 = (X - C α₂) * (X - C β₂) := by
    rw [← show α₂ + β₂ = 5000000 by ring, ← show α₂ * β₂ = 5000000000000 by
      linear_combination -500000 ^ 2 * hsq5]; simp only [C_add, C_mul]; ring
  have hD_lin : verlindePoly 10 8 = ([(α₁, 8), (β₁, 8), (α₂, 8), (β₂, 8), (4000000, 4)].map
      fun p : ℝ × ℕ ↦ (X - C p.1) ^ p.2).prod := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hD, hq1, hq2, mul_pow, mul_pow]; simp only [mul_assoc]
  have h2lt : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnd : ([α₁, β₁, α₂, β₂, 4000000] : List ℝ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_self, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (dsimp only [α₁, β₁, α₂, β₂]; linarith)
  obtain ⟨hdist, hrm⟩ := spectral_roots_of_prod
    [(α₁, 8), (β₁, 8), (α₂, 8), (β₂, 8), (4000000, 4)] hD_lin hnd (by simp)
  have hmin := minimalVerlindePoly_eq_of_checkRecipSpec (by omega) (by omega) cycloAnnih_ten.1
    cycloAnnih_ten.2 check_8_10 ((by norm_num [verlindeScale_def] :
      (verlindeScale 8 10 : ℤ) = 80000000) ▸ recip_8_10)
  simp only [qList_8_10, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    map_revCoeffs_deg1, map_revCoeffs_deg2, Int.cast_neg, Int.cast_ofNat, C_neg, neg_mul,
    ← sub_eq_add_neg, ← mul_assoc] at hmin
  refine ⟨by rw [alcoveCard_def]; decide, by norm_num [verlindeScale_def],
    by rw [kMin_eq_of_checkFactorSpec (by omega) (by omega) cycloAnnih_ten.1 cycloAnnih_ten.2
      check_8_10]; decide, hD, irr_quad (k := 3) (by decide) (by decide),
    irr_quad (k := 3) (by decide) (by decide), by simpa using hdist, hrm (α₁, 8) (by simp),
    hrm (β₁, 8) (by simp), hrm (α₂, 8) (by simp), hrm (β₂, 8) (by simp), hrm (4000000, 4)
    (by simp), hmin, by rw [hmin]; simp only [C_ofNat]; ring⟩

private lemma seedSum_eight_ten_newton (n : ℕ) (hn : 1 ≤ n) :
    verlindeSum n 8 10 = 2 * (4 * 20 ^ n +
      8 * (newtonDeg2 (-240) 6400 n : ℝ) + 8 * (newtonDeg2 (-80) 1280 n : ℝ)) := by
  have hs : verlindeSeedSum spec_8_10 qList_8_10 n = 2 * ([8 * newtonDeg2 (-240) 6400 n,
      8 * newtonDeg2 (-80) 1280 n, 4 * (-(-20 : ℤ)) ^ n] : List ℤ).sum := rfl
  rw [seedSum_8_10 hn, hs]; simp; ring

/-- Explicit Binet formula `eq:binet Vn8,10` for $V_n(8, 10)$ ($n \ge 1$, `ex:N8m10`). -/
theorem verlindeSum_eight_ten_binet {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 8 10 = 2 * (4 * 20 ^ n +
      8 * (120 + 40 * Real.sqrt 5) ^ n + 8 * (120 - 40 * Real.sqrt 5) ^ n +
      8 * (40 + 8 * Real.sqrt 5) ^ n + 8 * (40 - 8 * Real.sqrt 5) ^ n) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 := add_pow_eq_newtonDeg2 (b := -240) (c := 6400) (α := 120 + 40 * Real.sqrt 5)
    (β := 120 - 40 * Real.sqrt 5) (by ring) (by linear_combination -40 ^ 2 * hsq5) n
  have h2 := add_pow_eq_newtonDeg2 (b := -80) (c := 1280) (α := 40 + 8 * Real.sqrt 5)
    (β := 40 - 8 * Real.sqrt 5) (by ring) (by linear_combination -8 ^ 2 * hsq5) n
  rw [seedSum_eight_ten_newton n hn, ← h1, ← h2]; ring

/-- Fibonacci–Lucas closed form `eq:Vn8,10` for $V_n(8, 10)$ ($n \ge 1$). -/
theorem verlindeSum_eight_ten_fib_lucas {n : ℕ} (hn : 1 ≤ n) :
    verlindeSum n 8 10 = 8 * 20 ^ n + 16 * 80 ^ n * (Nat.lucas (2 * n) : ℝ) +
      16 * (16 ^ n * 5 ^ ((n + 1) / 2) *
        (if Even n then (Nat.lucas n : ℝ) else (Nat.fib n : ℝ))) := by
  have h1 := newtonDeg2_eq_pow_mul_lucas_two 80 n; norm_num at h1
  rw [seedSum_eight_ten_newton n hn, h1, newtonDeg2_80_1280 n]; split_ifs <;> · push_cast; ring

/-- Order-$5$ minimal linear recursion for $V_n(8, 10)$ ($n > 5$, `ex:N8m10`). -/
theorem verlindeSum_eight_ten_rec {n : ℕ} (hn : 5 < n) :
    verlindeSum n 8 10 = 340 * verlindeSum (n - 1) 8 10 - 33280 * verlindeSum (n - 2) 8 10 +
      1356800 * verlindeSum (n - 3) 8 10 - 24576000 * verlindeSum (n - 4) 8 10 +
      163840000 * verlindeSum (n - 5) 8 10 := by
  have h := rec_of_fold (by omega) (by omega) cycloAnnih_ten.1 cycloAnnih_ten.2 check_8_10
    (by norm_num [verlindeScale_def]) recip_8_10 (cs := charList_8_10) rfl foldl_qList_8_10
    (by simpa [charList_8_10] using hn)
  rw [show charList_8_10.length - 1 = 5 from rfl] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, zero_add,
    show n - 5 + 1 = n - 4 by omega, show n - 5 + 2 = n - 3 by omega,
    show n - 5 + 3 = n - 2 by omega, show n - 5 + 4 = n - 1 by omega] at h
  rw [h]; norm_num [charList_8_10, coeffRev]; ring

/-- Exact initial seeds $V_1(8, 10), \dots, V_5(8, 10)$ (`ex:N8m10`). -/
theorem verlindeSum_eight_ten_seeds :
    verlindeSum 1 8 10 = 5280 ∧ verlindeSum 2 8 10 = 781440 ∧
      verlindeSum 3 8 10 = 150796800 ∧ verlindeSum 4 8 10 = 30986700800 ∧
      verlindeSum 5 8 10 = 6459253760000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · rw [seedSum_8_10 (by decide)]; norm_cast

/-- Reproduced values $V_6(8, 10), V_7(8, 10), V_8(8, 10)$ via the order-$5$ recursion
(`ex:N8m10`). -/
theorem verlindeSum_eight_ten_reproduced :
    verlindeSum 6 8 10 = 1351170379776000 ∧
      verlindeSum 7 8 10 = 282898768609280000 ∧
      verlindeSum 8 8 10 = 59245723978629120000 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := verlindeSum_eight_ten_seeds
  have h6 := verlindeSum_eight_ten_rec (n := 6) (by decide); norm_num [s1, s2, s3, s4, s5] at h6
  have h7 := verlindeSum_eight_ten_rec (n := 7) (by decide); norm_num [s2, s3, s4, s5, h6] at h7
  have h8 := verlindeSum_eight_ten_rec (n := 8) (by decide); norm_num [s3, s4, s5, h6, h7] at h8
  exact ⟨h6, h7, h8⟩

end Papers.arxiv_2609_36088
