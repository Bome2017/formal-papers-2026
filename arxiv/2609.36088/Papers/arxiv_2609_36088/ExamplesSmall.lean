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

public import Papers.arxiv_2609_36088.FactorBridge
public import Papers.arxiv_2609_36088.Resultant

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Small Worked Examples for $\mathrm{SU}(N)$ Verlinde Sums ($N \in \{2, 3, 4\}$)

Formalizes the small worked examples from Jorgenson, Karlsson, and Smajlović (`arXiv:2609.36088`,
`v1`) under standard Lean axioms: `ex:N3m4`, `subsec:N2` ($m = 5, 7$), `subsec:N3` ($m = 5, 6$),
and `ex:N4m5` / `subsec:N4` ($m = 5, 6, 7$).
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Shared algebraic and spectral helpers -/

private lemma add_pow_eq_newtonDeg2 {b c : ℤ} {α β : ℝ} (hsum : α + β = -(b : ℝ))
    (hprod : α * β = (c : ℝ)) (n : ℕ) : α ^ n + β ^ n = (newtonDeg2 b c n : ℝ) := by
  have hα : α ^ 2 + (b : ℝ) * α + (c : ℝ) = 0 := by linear_combination α * hsum - hprod
  have hβ : β ^ 2 + (b : ℝ) * β + (c : ℝ) = 0 := by linear_combination β * hsum - hprod
  induction n using Nat.strong_induction_on with | _ n ih =>
    rcases n with _ | _ | k
    · rw [show newtonDeg2 b c 0 = 2 from rfl]; norm_num
    · rw [show newtonDeg2 b c 1 = -b from rfl]; simp [hsum]
    · rw [show newtonDeg2 b c (k + 2) = -b * newtonDeg2 b c (k + 1) - c * newtonDeg2 b c k
        from rfl]; push_cast
      linear_combination α ^ k * hα + β ^ k * hβ - (b : ℝ) * ih (k + 1) (by omega) -
        (c : ℝ) * ih k (by omega)

private lemma cubic_vieta {x₀ x₁ x₂ a b c : ℝ}
    (h : (X - C x₀) * (X - C x₁) * (X - C x₂) = X ^ 3 - C a * X ^ 2 + C b * X - C c) :
    x₀ + x₁ + x₂ = a ∧ x₀ * x₁ + x₁ * x₂ + x₂ * x₀ = b ∧ x₀ * x₁ * x₂ = c := by
  have h' : X ^ 3 - C (x₀ + x₁ + x₂) * X ^ 2 + C (x₀ * x₁ + x₁ * x₂ + x₂ * x₀) * X -
      C (x₀ * x₁ * x₂) = X ^ 3 - C a * X ^ 2 + C b * X - C c := by
    rw [← h]; simp only [C_add, C_mul]; ring
  have hk (k : ℕ) := congrArg (fun p : ℝ[X] ↦ p.coeff k) h'
  have h2 := hk 2; have h1 := hk 1; have h0 := hk 0
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0; exact ⟨by linarith, by linarith, by linarith⟩

private lemma sum_three_pow_eq_newtonDeg3 {a b c : ℤ} {y₀ y₁ y₂ : ℝ} (h : (X - C y₀) * (X - C y₁) *
    (X - C y₂) = X ^ 3 - C (a : ℝ) * X ^ 2 + C (b : ℝ) * X - C (c : ℝ)) (n : ℕ) :
    y₀ ^ n + y₁ ^ n + y₂ ^ n = (newtonDeg3 (-a) b (-c) n : ℝ) := by
  obtain ⟨hs1, hs2, _⟩ := cubic_vieta h
  have hrt (y : ℝ) (hy : ((X - C y₀) * (X - C y₁) * (X - C y₂)).eval y = 0) :
      y ^ 3 - (a : ℝ) * y ^ 2 + (b : ℝ) * y - (c : ℝ) = 0 := by
    simpa [hy] using (congrArg (eval y) h).symm
  have hy₀ := hrt y₀ (by simp); have hy₁ := hrt y₁ (by simp); have hy₂ := hrt y₂ (by simp)
  induction n using Nat.strong_induction_on with | _ n ih =>
    rcases n with _ | _ | _ | k
    · rw [show newtonDeg3 (-a) b (-c) 0 = 3 from rfl]; norm_num
    · simp only [Nat.zero_add, pow_one]
      rw [show newtonDeg3 (-a) b (-c) 1 = -(-a) from rfl]; push_cast; linarith
    · simp only [Nat.reduceAdd]
      rw [show newtonDeg3 (-a) b (-c) 2 = (-a) ^ 2 - 2 * b from rfl]; push_cast
      linear_combination (y₀ + y₁ + y₂ + (a : ℝ)) * hs1 - 2 * hs2
    · rw [show newtonDeg3 (-a) b (-c) (k + 3) = -(-a) * newtonDeg3 (-a) b (-c) (k + 2) -
        b * newtonDeg3 (-a) b (-c) (k + 1) - (-c) * newtonDeg3 (-a) b (-c) k from rfl]; push_cast
      linear_combination y₀ ^ k * hy₀ + y₁ ^ k * hy₁ + y₂ ^ k * hy₂ + (a : ℝ) *
        ih (k + 2) (by omega) - (b : ℝ) * ih (k + 1) (by omega) + (c : ℝ) * ih k (by omega)

private lemma distinctRoots_eq_pair_of_quadratic {m N k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hD : verlindePoly m N = ((X - C α) * (X - C β)) ^ k) : distinctRoots m N = {α, β} := by
  ext r; have hroot : (verlindePoly m N).IsRoot r ↔ r ∈ distinctRoots m N := by
    rw [verlindePoly_eq_prod_distinctRoots, IsRoot, eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨fun ⟨a, ha, h0⟩ ↦ by simp only [eval_pow, eval_sub, eval_X, eval_C,
        pow_eq_zero_iff', sub_eq_zero] at h0; rwa [h0.1],
      fun hr ↦ ⟨r, hr, by simp [Nat.ne_of_gt (rootMult_pos_iff.mpr hr)]⟩⟩
  rw [← hroot, hD]; simp [IsRoot, pow_eq_zero_iff (by omega : k ≠ 0), sub_eq_zero]

private lemma rootMult_eq_of_singleFactorSpec {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m) (hq : circleRoot m 1 ^ qTail.length +
      evalRev (circleRoot m 1) qTail = 0) {cs : List ℤ} {k : ℕ} {rs : List (List ℤ)}
    (hchk : checkFactorSpec m N qTail [(cs, k, rs)] = true) {a : ℝ} (ha : a ∈ distinctRoots m N) :
    rootMult m N a = k := by
  rw [distinctRoots_eq_of_checkFactorSpec hN hm hqlen hq hchk] at ha
  simp only [List.mem_toFinset, List.mem_map, List.mem_flatMap, List.mem_singleton] at ha
  obtain ⟨r, ⟨e, rfl, hr⟩, rfl⟩ := ha
  exact rootMult_eq_of_checkFactorSpec hN hm hqlen hq hchk List.mem_cons_self hr

private lemma rootMult_const_mem {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m) (hq : circleRoot m 1 ^ qTail.length +
      evalRev (circleRoot m 1) qTail = 0) {spec : List (List ℤ × ℕ × List (List ℤ))}
    (hchk : checkFactorSpec m N qTail spec = true) {v : ℤ} {k : ℕ}
    (hv : ([1, -v], k, [[v]]) ∈ spec) : rootMult m N (v : ℝ) = k := by
  simpa [evalReal_def] using
    rootMult_eq_of_checkFactorSpec hN hm hqlen hq hchk hv (r := [v]) (by simp)

private lemma map_revCoeffsToPoly_3 {R : Type*} [CommRing R] (a b c : ℤ) :
    (revCoeffsToPoly [a, b, c]).map (Int.castRingHom R) =
      C (a : R) * X ^ 2 + C (b : R) * X + C (c : R) := by simp; ring

private lemma map_revCoeffsToPoly_4 {R : Type*} [CommRing R] (a b c d : ℤ) :
    (revCoeffsToPoly [a, b, c, d]).map (Int.castRingHom R) =
      C (a : R) * X ^ 3 + C (b : R) * X ^ 2 + C (c : R) * X + C (d : R) := by simp; ring

private lemma irr_quad_mod2 {b c : ℕ} (hmod : (List.range 2).all
    (fun i ↦ evalRevInt (i : ℤ) [1, -(b : ℤ), (c : ℤ)] % 2 != 0) = true) :
    Irreducible (X ^ 2 - C (b : ℚ) * X + C (c : ℚ)) := by
  convert irreducible_rat_of_monic_noRoot_mod (cs := [1, -(b : ℤ), (c : ℤ)]) rfl (Or.inl rfl)
    (by omega : 1 ≤ 2) hmod using 2; simp; ring

private lemma irr_cubic_mod2 {a b c : ℕ} (hmod : (List.range 2).all
    (fun i ↦ evalRevInt (i : ℤ) [1, -(a : ℤ), (b : ℤ), -(c : ℤ)] % 2 != 0) = true) :
    Irreducible (X ^ 3 - C (a : ℚ) * X ^ 2 + C (b : ℚ) * X - C (c : ℚ)) := by
  convert irreducible_rat_of_monic_noRoot_mod (cs := [1, -(a : ℤ), (b : ℤ), -(c : ℤ)]) rfl
    (Or.inr rfl) (by omega : 1 ≤ 2) hmod using 2; simp; ring

private lemma minPoly_of_recip_fold {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m) (hq : circleRoot m 1 ^ qTail.length +
      evalRev (circleRoot m 1) qTail = 0) {spec : List (List ℤ × ℕ × List (List ℤ))}
    (hchk : checkFactorSpec m N qTail spec = true) {cVal : ℤ} (hc : (verlindeScale N m : ℤ) = cVal)
    {qList : List (List ℤ)} (hqchk : checkRecipSpec cVal spec qList = true) (cs : List ℤ)
    (hfold : qList.foldl mulPolyRev [1] = cs) :
    minimalVerlindePoly N m = (revCoeffsToPoly cs).map (Int.castRingHom ℝ) := by
  have hmin := minimalVerlindePoly_eq_of_checkRecipSpec hN hm hqlen hq hchk (hc ▸ hqchk)
  have hR := congrArg (Polynomial.map (Int.castRingHom ℝ))
    ((prod_revCoeffsToPoly_eq_foldl qList).trans (congrArg revCoeffsToPoly hfold))
  rw [Polynomial.map_list_prod, List.map_map] at hR; simpa [Function.comp_def] using hmin.trans hR

private lemma rec_step_order3 {N m : ℕ} {b c d : ℤ}
    (hp : minimalVerlindePoly N m = (revCoeffsToPoly [1, b, c, d]).map (Int.castRingHom ℝ))
    {n : ℕ} (hn : 3 < n) : verlindeSum n N m = (-(b : ℝ)) * verlindeSum (n - 1) N m +
      (-(c : ℝ)) * verlindeSum (n - 2) N m + (-(d : ℝ)) * verlindeSum (n - 3) N m := by
  have h := verlindeSum_rec_step (cs := [1, b, c, d]) rfl hp (by simpa using hn)
  dsimp only [List.length_cons, List.length_nil] at h
  rw [Fin.sum_univ_three, show revCoeffsToPoly [1, b, c, d] =
      X ^ 3 + C b * X ^ 2 + C c * X + C d by simp; ring] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, coeff_add, coeff_X_pow,
    coeff_C_mul, coeff_X, coeff_C] at h; norm_num at h
  rw [show n - 3 + 1 = n - 2 from by omega, show n - 3 + 2 = n - 1 from by omega] at h; linarith

private lemma single_const_factor_data {m N k : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m) (hq : circleRoot m 1 ^ qTail.length +
      evalRev (circleRoot m 1) qTail = 0) {v : ℤ}
    (hfc : checkFactorSpec m N qTail [([1, -v], k, [[v]])] = true) :
    verlindePoly m N = (X - C (v : ℝ)) ^ k ∧ kMin N m = 1 ∧ distinctRoots m N = {(v : ℝ)} ∧
      rootMult m N (v : ℝ) = k ∧ ∀ x ∈ alcove m N, alcoveRoot m x = (v : ℝ) := by
  have hD : distinctRoots m N = {(v : ℝ)} := by
    rw [distinctRoots_eq_of_checkFactorSpec hN hm hqlen hq hfc]; simp [evalReal_def]
  exact ⟨(by rw [verlindePoly_eq_of_checkFactorSpec hN hm hqlen hq hfc]; simp; ring),
    by simpa using kMin_eq_of_checkFactorSpec hN hm hqlen hq hfc, hD,
    rootMult_const_mem hN hm hqlen hq hfc List.mem_cons_self, fun x hx ↦
      Finset.mem_singleton.mp (hD ▸ mem_distinctRoots_iff.mpr ⟨x, hx, rfl⟩)⟩

private lemma quad_binet_bridge {m N k : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (hk : 1 ≤ k)
    {qTail : List ℤ} (hqlen : qTail.length = Nat.totient m) (hq : circleRoot m 1 ^ qTail.length +
      evalRev (circleRoot m 1) qTail = 0) {s p : ℤ} {rs : List (List ℤ)} (hrs : rs.length = 2)
    (hfc : checkFactorSpec m N qTail [([1, -s, p], k, rs)] = true)
    {cVal b' c' : ℤ} (hc : (verlindeScale N m : ℤ) = cVal)
    (hrc : checkRecipSpec cVal [([1, -s, p], k, rs)] [[1, -b', c']] = true)
    (hfold : [[1, -b', c']].foldl mulPolyRev [1] = [1, -b', c'])
    {α β : ℝ} (hsum : α + β = (s : ℝ)) (hprod : α * β = (p : ℝ)) :
    verlindePoly m N = (X ^ 2 - C (s : ℝ) * X + C (p : ℝ)) ^ k ∧
      distinctRoots m N = {α, β} ∧ rootMult m N α = k ∧ rootMult m N β = k ∧
      kMin N m = 2 ∧ minimalVerlindePoly N m = X ^ 2 - C (b' : ℝ) * X + C (c' : ℝ) ∧
      (∀ n : ℕ, 2 < n → verlindeSum n N m =
        (b' : ℝ) * verlindeSum (n - 1) N m - (c' : ℝ) * verlindeSum (n - 2) N m) ∧
      (∀ n : ℕ, 1 ≤ n → verlindeSum n N m = (2 * k : ℝ) * (newtonDeg2 (-b') c' n : ℝ)) := by
  have hPoly : verlindePoly m N = (X ^ 2 - C (s : ℝ) * X + C (p : ℝ)) ^ k := by
    rw [verlindePoly_eq_of_checkFactorSpec hN hm hqlen hq hfc]; simp; ring
  have hquad : (X - C α) * (X - C β) = X ^ 2 - C (s : ℝ) * X + C (p : ℝ) := by
    rw [← hsum, ← hprod]; simp only [C_add, C_mul]; ring
  have hD := distinctRoots_eq_pair_of_quadratic hk (by rw [hPoly, hquad])
  have hmin_cs := minPoly_of_recip_fold hN hm hqlen hq hfc hc hrc [1, -b', c'] hfold
  refine ⟨hPoly, hD, rootMult_eq_of_singleFactorSpec hN hm hqlen hq hfc (by rw [hD]; simp),
    rootMult_eq_of_singleFactorSpec hN hm hqlen hq hfc (by rw [hD]; simp),
    by simpa [hrs] using kMin_eq_of_checkFactorSpec hN hm hqlen hq hfc,
    (by rw [hmin_cs, map_revCoeffsToPoly_3]; simp; ring), fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have h := verlindeSum_rec_step (cs := [1, -b', c']) rfl hmin_cs (by simpa using hn)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [Fin.sum_univ_two, show revCoeffsToPoly [1, -b', c'] = X ^ 2 - C b' * X + C c' by
      simp; ring] at h
    simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, coeff_add, coeff_sub, coeff_X_pow,
      coeff_C_mul, coeff_X, coeff_C] at h; norm_num at h
    rw [show n - 2 + 1 = n - 1 from by omega] at h; linarith
  · rw [verlindeSum_eq_verlindeSeedSum hN hm hqlen hq hfc (hc ▸ hrc) (by simp) hn]
    change ((2 * ((k : ℤ) * newtonDeg2 (-b') c' n + 0) : ℤ) : ℝ) = _; push_cast; ring

private lemma three_const_binet_bridge {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {qTail : List ℤ}
    (hqlen : qTail.length = Nat.totient m) (hq : circleRoot m 1 ^ qTail.length +
      evalRev (circleRoot m 1) qTail = 0) {a b c : ℤ} {k₁ k₂ k₃ : ℕ}
    (hfc : checkFactorSpec m N qTail [([1, -a], k₁, [[a]]), ([1, -b], k₂, [[b]]),
      ([1, -c], k₃, [[c]])] = true)
    {cVal B C' D r₁ r₂ r₃ : ℤ} (hc : (verlindeScale N m : ℤ) = cVal)
    (hrc : checkRecipSpec cVal [([1, -a], k₁, [[a]]), ([1, -b], k₂, [[b]]),
      ([1, -c], k₃, [[c]])] [[1, -r₁], [1, -r₂], [1, -r₃]] = true)
    (hfold : [[1, -r₁], [1, -r₂], [1, -r₃]].foldl mulPolyRev [1] = [1, -B, C', -D]) :
    verlindePoly m N = (X - C (a : ℝ)) ^ k₁ * (X - C (b : ℝ)) ^ k₂ * (X - C (c : ℝ)) ^ k₃ ∧
      distinctRoots m N = {(a : ℝ), (b : ℝ), (c : ℝ)} ∧
      rootMult m N a = k₁ ∧ rootMult m N b = k₂ ∧ rootMult m N c = k₃ ∧ kMin N m = 3 ∧
      minimalVerlindePoly N m = X ^ 3 - C (B : ℝ) * X ^ 2 + C (C' : ℝ) * X - C (D : ℝ) ∧
      (∀ n : ℕ, 3 < n → verlindeSum n N m = (B : ℝ) * verlindeSum (n - 1) N m -
        (C' : ℝ) * verlindeSum (n - 2) N m + (D : ℝ) * verlindeSum (n - 3) N m) ∧
      (∀ n : ℕ, 1 ≤ n → verlindeSum n N m =
        2 * ((k₁ : ℝ) * (r₁ : ℝ) ^ n + (k₂ : ℝ) * (r₂ : ℝ) ^ n + (k₃ : ℝ) * (r₃ : ℝ) ^ n)) := by
  have hPoly : verlindePoly m N =
      (X - C (a : ℝ)) ^ k₁ * (X - C (b : ℝ)) ^ k₂ * (X - C (c : ℝ)) ^ k₃ := by
    rw [verlindePoly_eq_of_checkFactorSpec hN hm hqlen hq hfc]; simp; ring
  have hD : distinctRoots m N = {(a : ℝ), (b : ℝ), (c : ℝ)} := by
    rw [distinctRoots_eq_of_checkFactorSpec hN hm hqlen hq hfc]; ext r; simp [evalReal_def]
  have hmin_cs := minPoly_of_recip_fold hN hm hqlen hq hfc hc hrc [1, -B, C', -D] hfold
  refine ⟨hPoly, hD, rootMult_const_mem hN hm hqlen hq hfc (by simp),
    rootMult_const_mem hN hm hqlen hq hfc (by simp),
    rootMult_const_mem hN hm hqlen hq hfc (by simp),
    by simpa using kMin_eq_of_checkFactorSpec hN hm hqlen hq hfc,
    (by rw [hmin_cs, map_revCoeffsToPoly_4]; simp; ring), fun n hn ↦ by
      have hr := rec_step_order3 hmin_cs hn; simp only [Int.cast_neg, neg_neg] at hr
      rw [hr]; ring,
    fun n hn ↦ by
      rw [verlindeSum_eq_verlindeSeedSum hN hm hqlen hq hfc (hc ▸ hrc) (by simp) hn]
      change ((2 * ((k₁ : ℤ) * (-(-r₁)) ^ n + ((k₂ : ℤ) * (-(-r₂)) ^ n +
        ((k₃ : ℤ) * (-(-r₃)) ^ n + 0))) : ℤ) : ℝ) = _; push_cast; ring⟩

private lemma coeff_comp_C_mul_X (p : ℝ[X]) (c : ℝ) (k : ℕ) :
    (p.comp (C c * X)).coeff k = p.coeff k * c ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h <;> simp [h]

private lemma cubic_eq_prod_of_three_roots {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3)
    {x₀ x₁ x₂ : ℝ} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hr0 : P.IsRoot x₀) (hr1 : P.IsRoot x₁) (hr2 : P.IsRoot x₂) :
    (X - C x₀) * (X - C x₁) * (X - C x₂) = P := by
  obtain ⟨q₁, hq1⟩ := dvd_iff_isRoot.mpr hr0
  obtain ⟨q₂, hq2⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp (by
    simpa [IsRoot, hq1] using hr1)).resolve_left (sub_ne_zero.mpr h01.symm))
  obtain ⟨q₃, hq3⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp (by
    simpa [IsRoot, hq1, hq2, mul_assoc] using hr2)).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)))
  have hP : P = (X - C x₀) * (X - C x₁) * (X - C x₂) * q₃ := by rw [hq1, hq2, hq3]; ring
  have hm2 := (monic_X_sub_C x₀).mul (monic_X_sub_C x₁); have hm3 := hm2.mul (monic_X_sub_C x₂)
  have hq3_ne : q₃ ≠ 0 := fun h ↦ hmon.ne_zero (by rw [hP, h, mul_zero])
  have hd := congrArg natDegree hP
  rw [hdeg, natDegree_mul hm3.ne_zero hq3_ne, natDegree_mul hm2.ne_zero (monic_X_sub_C x₂).ne_zero,
    natDegree_mul (monic_X_sub_C x₀).ne_zero (monic_X_sub_C x₁).ne_zero,
    natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C] at hd
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (by omega : q₃.natDegree = 0)
  rw [hP, ← hc, Monic, leadingCoeff_mul, hm3.leadingCoeff, one_mul, leadingCoeff_C] at hmon
  rw [hP, ← hc, hmon, C_1, mul_one]

/-! ### Example `ex:N3m4` ($N = 3, m = 4$) -/

section ExN3m4

private lemma ex34_fc : checkFactorSpec 4 3 [0, 1] [([1, -16], 3, [[16]])] = true := by decide

/-- Combinatorial invariants, Vandermonde evaluation $\Delta(1, i, -1) = 4$, and root check
$W_3(i, -1; 16) = 0$ for $(N, m) = (3, 4)$ (`ex:N3m4`). -/
theorem ex34_invariants_and_aux :
    resultantSign 3 4 = 1 ∧ alcoveCard 3 4 = 3 ∧ verlindeScale 3 4 = 48 ∧
      vandermondeProd ![1, Complex.I, -1] = 4 ∧
      evalAuxPolyW (N := 3) ![Complex.I, -1] (16 : ℂ) = 0 := by
  have hv : vandermondeProd ![1, Complex.I, -1] = 4 := by
    rw [vandermondeProd_def, Fin.prod_univ_three]
    simp only [show Finset.Ioi (0 : Fin 3) = {1, 2} from by decide,
      show Finset.Ioi (1 : Fin 3) = {2} from by decide,
      show Finset.Ioi (2 : Fin 3) = ∅ from by decide, Finset.prod_insert, Finset.mem_singleton,
      Fin.reduceEq, not_false_eq_true, Finset.prod_singleton, Finset.prod_empty, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * Complex.I_sq
  have hcons : oneConsFin (N := 3) ![Complex.I, -1] = ![1, Complex.I, -1] :=
    funext <| Fin.cases (oneConsFin_zero (N := 3) (by omega) _)
      (oneConsFin_succ (N := 3) (by omega) _)
  refine ⟨resultantSign_of_three_le (by omega) 4, by rw [alcoveCard_def]; decide,
    by rw [verlindeScale_def]; norm_num, hv, ?_⟩
  rw [evalAuxPolyW_def, hcons, hv, Fin.prod_univ_two, show Nat.choose 3 2 = 3 from by decide]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination 16 * Complex.I_sq

/-- Characteristic polynomial $D_3(w) = (w - 16)^3$, minimal polynomial, resultant
$\widetilde{D}_3(w) = w^{10} (w - 16)^6$, and $V_n(3, 4) = 6 \cdot 3^n$ (`ex:N3m4`). -/
theorem ex34_poly_widetildeD_and_sum :
    verlindePoly 4 3 = (X - C 16) ^ 3 ∧ kMin 3 4 = 1 ∧ distinctRoots 4 3 = {16} ∧
      rootMult 4 3 16 = 3 ∧ (∀ x ∈ alcove 4 3, alcoveRoot 4 x = 16) ∧
      minimalVerlindePoly 3 4 = X - C 3 ∧ widetildeD 4 3 ℝ = X ^ 10 * (X - C 16) ^ 6 ∧
      (∀ n : ℕ, 1 ≤ n → verlindeSum n 3 4 = 6 * 3 ^ n) ∧
      verlindeSum 1 3 4 = 18 ∧ verlindeSum 2 3 4 = 54 ∧ verlindeSum 3 3 4 = 162 := by
  have hd := single_const_factor_data (k := 3) (v := 16) (by omega) (by omega) cycloAnnih_four.1
    cycloAnnih_four.2 ex34_fc
  simp only [Int.cast_ofNat] at hd
  have hsc : (verlindeScale 3 4 : ℤ) = 48 := by norm_num [verlindeScale_def]
  have hrc : checkRecipSpec 48 [([1, -16], 3, [[16]])] [[1, -3]] = true := by decide
  have hcl : ∀ n : ℕ, 1 ≤ n → verlindeSum n 3 4 = 6 * 3 ^ n := fun n hn ↦ by
    have hs := verlindeSum_eq_verlindeSeedSum (by omega) (by omega) cycloAnnih_four.1
      cycloAnnih_four.2 ex34_fc (by rw [hsc]; exact hrc) (by decide) hn
    rw [hs]; change ((2 * (3 * (-(-3 : ℤ)) ^ n + 0) : ℤ) : ℝ) = _; push_cast; ring
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2,
    (by rw [minPoly_of_recip_fold (by omega) (by omega) cycloAnnih_four.1 cycloAnnih_four.2
          ex34_fc hsc hrc [1, -3] (by decide)]; simp [map_neg, map_ofNat, sub_eq_add_neg]),
    (by rw [widetildeD_eq (by omega) (by omega), ex34_invariants_and_aux.1,
          ex34_invariants_and_aux.2.1, hd.1]; norm_num; ring),
    hcl, by norm_num [hcl 1 (by omega)], by norm_num [hcl 2 (by omega)],
    by norm_num [hcl 3 (by omega)]⟩

end ExN3m4

/-! ### Examples for $N = 2$ (`subsec:N2`) -/

section SubsecN2

/-- General formula $r_x = 4 \sin^2(\pi x_0 / m)$ for $N = 2$ (`subsec:N2`). -/
theorem alcoveRoot_two_eq (m : ℕ) (x : Fin (2 - 1) → ℤ) :
    alcoveRoot m x = 4 * Real.sin (Real.pi * (x 0 : ℝ) / (m : ℝ)) ^ 2 := by
  rw [alcoveRoot_def, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} from by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ from by decide, Finset.prod_singleton,
    Finset.prod_empty, mul_one]
  have h0 := alcoveExtFin_zero (by omega) x; have h1 := alcoveExtFin_succ (by omega) x 0
  change alcoveExtFin x 0 = 0 at h0; change alcoveExtFin x 1 = x 0 at h1; rw [h0, h1, sub_zero]

/-- Spectral data, minimal polynomial, order-2 recursion, seeds, and Binet formula for
$(N, m) = (2, 5)$ (`subsec:N2`). -/
theorem ex25_all :
    verlindePoly 5 2 = (X ^ 2 - C 5 * X + C 5) ^ 2 ∧ Irreducible (X ^ 2 - C 5 * X + C 5 : ℚ[X]) ∧
      distinctRoots 5 2 = {(5 + Real.sqrt 5) / 2, (5 - Real.sqrt 5) / 2} ∧
      rootMult 5 2 ((5 + Real.sqrt 5) / 2) = 2 ∧ rootMult 5 2 ((5 - Real.sqrt 5) / 2) = 2 ∧
      kMin 2 5 = 2 ∧ minimalVerlindePoly 2 5 = X ^ 2 - C 10 * X + C 20 ∧
      (∀ n : ℕ, 2 < n → verlindeSum n 2 5 =
        10 * verlindeSum (n - 1) 2 5 - 20 * verlindeSum (n - 2) 2 5) ∧
      verlindeSum 1 2 5 = 40 ∧ verlindeSum 2 2 5 = 240 ∧ verlindeSum 3 2 5 = 1600 ∧
      verlindeSum 4 2 5 = 11200 ∧ ∀ n : ℕ, 1 ≤ n →
        verlindeSum n 2 5 = 4 * ((5 + Real.sqrt 5) ^ n + (5 - Real.sqrt 5) ^ n) := by
  have ha5 := cycloAnnih_of_prime (by decide : Nat.Prime 5)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hqb := quad_binet_bridge (m := 5) (N := 2) (k := 2) (qTail := [1, 1, 1, 1]) (by omega)
    (by omega) (by omega) ha5.1 ha5.2 (s := 5) (p := 5) (rs := [[-1, -1, 0, 2], [1, 1, 0, 3]]) rfl
    (by decide) (cVal := 10) (b' := 10) (c' := 20) (by norm_num [verlindeScale_def]) (by decide)
    (by decide) (α := (5 + Real.sqrt 5) / 2) (β := (5 - Real.sqrt 5) / 2) (by norm_num; ring)
    (by linear_combination -(1 / 4 : ℝ) * hsq)
  norm_num at hqb; have hb := hqb.2.2.2.2.2.2.2
  have hv (k : ℕ) (v : ℤ) (h : 4 * newtonDeg2 (-10) 20 (k + 1) = v) :
      verlindeSum (k + 1) 2 5 = (v : ℝ) := by rw [hb (k + 1) (by omega), ← h]; push_cast; ring
  exact ⟨hqb.1, by simpa using irr_quad_mod2 (b := 5) (c := 5) (by decide), hqb.2.1, hqb.2.2.1,
    hqb.2.2.2.1, hqb.2.2.2.2.1, hqb.2.2.2.2.2.1, hqb.2.2.2.2.2.2.1,
    by norm_num [hv 0 40 (by decide)], by norm_num [hv 1 240 (by decide)],
    by norm_num [hv 2 1600 (by decide)], by norm_num [hv 3 11200 (by decide)],
    fun n hn ↦ by rw [hb n hn, add_pow_eq_newtonDeg2 (b := -10) (c := 20) (α := 5 + Real.sqrt 5)
      (β := 5 - Real.sqrt 5) (by norm_num) (by linear_combination -hsq) n]⟩

private lemma ex27_fc : checkFactorSpec 7 2 [1, 1, 1, 1, 1, 1] [([1, -7, 14, -7], 2,
    [[-1, -1, 0, 0, 2], [-1, 0, 0, -1, 0, 2], [1, 1, 1, 1, 0, 3]])] = true := by decide

/-- Spectral factorization, $\mathbb{Q}$-irreducibility, minimal polynomial, order-3 recursion,
seeds, and Binet formula for $(N, m) = (2, 7)$ (`subsec:N2`). -/
theorem ex27_all :
    verlindePoly 7 2 = (X ^ 3 - C 7 * X ^ 2 + C 14 * X - C 7) ^ 2 ∧
      Irreducible (X ^ 3 - C 7 * X ^ 2 + C 14 * X - C 7 : ℚ[X]) ∧ kMin 2 7 = 3 ∧
      (∀ a ∈ distinctRoots 7 2, rootMult 7 2 a = 2) ∧
      minimalVerlindePoly 2 7 = X ^ 3 - C 28 * X ^ 2 + C 196 * X - C 392 ∧
      (∀ n : ℕ, 3 < n → verlindeSum n 2 7 = 28 * verlindeSum (n - 1) 2 7 -
        196 * verlindeSum (n - 2) 2 7 + 392 * verlindeSum (n - 3) 2 7) ∧
      verlindeSum 1 2 7 = 112 ∧ verlindeSum 2 2 7 = 1568 ∧ verlindeSum 3 2 7 = 26656 ∧
      verlindeSum 4 2 7 = 482944 ∧ verlindeSum 5 2 7 = 8912512 ∧
      (∀ y₀ y₁ y₂ : ℝ, (X - C y₀) * (X - C y₁) * (X - C y₂) =
        X ^ 3 - C 28 * X ^ 2 + C 196 * X - C 392 →
        ∀ n : ℕ, 1 ≤ n → verlindeSum n 2 7 = 4 * (y₀ ^ n + y₁ ^ n + y₂ ^ n)) ∧
      ∃ y₀ y₁ y₂ : ℝ, (X - C y₀) * (X - C y₁) * (X - C y₂) =
        X ^ 3 - C 28 * X ^ 2 + C 196 * X - C 392 := by
  have ha7 := cycloAnnih_of_prime (by decide : Nat.Prime 7)
  have hk : kMin 2 7 = 3 := kMin_eq_of_checkFactorSpec (by omega) (by omega) ha7.1 ha7.2 ex27_fc
  have hsc : (verlindeScale 2 7 : ℤ) = 14 := by norm_num [verlindeScale_def]
  have hrc : checkRecipSpec 14 [([1, -7, 14, -7], 2, [[-1, -1, 0, 0, 2], [-1, 0, 0, -1, 0, 2],
      [1, 1, 1, 1, 0, 3]])] [[1, -28, 196, -392]] = true := by decide
  have hmin_cs := minPoly_of_recip_fold (by omega) (by omega) ha7.1 ha7.2 ex27_fc hsc hrc
    [1, -28, 196, -392] (by decide)
  have hmin : minimalVerlindePoly 2 7 = X ^ 3 - C 28 * X ^ 2 + C 196 * X - C 392 := by
    rw [hmin_cs, map_revCoeffsToPoly_4]; simp [map_neg, map_ofNat, sub_eq_add_neg, add_assoc]
  have hseed (n : ℕ) (hn : 1 ≤ n) :
      verlindeSum n 2 7 = 4 * (newtonDeg3 (-28) 196 (-392) n : ℝ) := by
    have hs := verlindeSum_eq_verlindeSeedSum (by omega) (by omega) ha7.1 ha7.2 ex27_fc
      (by rw [hsc]; exact hrc) (by decide) hn
    rw [hs]; change ((2 * (2 * newtonDeg3 (-28) 196 (-392) n + 0) : ℤ) : ℝ) = _; push_cast; ring
  have hv (k : ℕ) (v : ℤ) (h : 4 * newtonDeg3 (-28) 196 (-392) (k + 1) = v) :
      verlindeSum (k + 1) 2 7 = (v : ℝ) := by rw [hseed (k + 1) (by omega), ← h]; push_cast; ring
  refine ⟨(by rw [verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) ha7.1 ha7.2 ex27_fc]
              simp [map_neg, map_ofNat]; ring),
    by simpa using irr_cubic_mod2 (a := 7) (b := 14) (c := 7) (by decide), hk,
    fun a ha ↦ rootMult_eq_of_singleFactorSpec (by omega) (by omega) ha7.1 ha7.2 ex27_fc ha, hmin,
    fun n hn ↦ by have hr := rec_step_order3 hmin_cs hn; norm_num at hr; linarith,
    by norm_num [hv 0 112 rfl], by norm_num [hv 1 1568 rfl], by norm_num [hv 2 26656 rfl],
    by norm_num [hv 3 482944 rfl], by norm_num [hv 4 8912512 rfl], fun y₀ y₁ y₂ h n hn ↦ by
      rw [hseed n hn, sum_three_pow_eq_newtonDeg3 (a := 28) (b := 196) (c := 392)
        (by simpa [map_ofNat] using h) n], ?_⟩
  obtain ⟨a₀, a₁, a₂, h01, h02, h12, hset⟩ := Finset.card_eq_three.mp (by rw [← kMin_def, hk])
  exact ⟨binetBase 7 2 a₀, binetBase 7 2 a₁, binetBase 7 2 a₂, by
    rw [← hmin, minimalVerlindePoly_def, hset, Finset.prod_insert (by simp [h01, h02]),
      Finset.prod_pair h12]; ring⟩

end SubsecN2

/-! ### Examples for $N = 3$ (`subsec:N3`) -/

section SubsecN3

/-- Spectral factorization, $\mathbb{Q}$-irreducibility, minimal polynomial, order-2 recursion,
seeds, and Binet formula for $(N, m) = (3, 5)$ (`subsec:N3`). -/
theorem ex35_all :
    verlindeScale 3 5 = 75 ∧ verlindePoly 5 3 = (X ^ 2 - C 25 * X + C 125) ^ 3 ∧
      Irreducible (X ^ 2 - C 25 * X + C 125 : ℚ[X]) ∧
      distinctRoots 5 3 = {(25 + 5 * Real.sqrt 5) / 2, (25 - 5 * Real.sqrt 5) / 2} ∧
      rootMult 5 3 ((25 + 5 * Real.sqrt 5) / 2) = 3 ∧
      rootMult 5 3 ((25 - 5 * Real.sqrt 5) / 2) = 3 ∧ kMin 3 5 = 2 ∧
      minimalVerlindePoly 3 5 = X ^ 2 - C 15 * X + C 45 ∧
      (∀ n : ℕ, 2 < n → verlindeSum n 3 5 =
        15 * verlindeSum (n - 1) 3 5 - 45 * verlindeSum (n - 2) 3 5) ∧
      verlindeSum 1 3 5 = 90 ∧ verlindeSum 2 3 5 = 810 ∧ verlindeSum 3 3 5 = 8100 ∧
      verlindeSum 4 3 5 = 85050 ∧ ∀ n : ℕ, 1 ≤ n → verlindeSum n 3 5 =
        6 * ((3 * (5 + Real.sqrt 5) / 2) ^ n + (3 * (5 - Real.sqrt 5) / 2) ^ n) := by
  have ha5 := cycloAnnih_of_prime (by decide : Nat.Prime 5)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hqb := quad_binet_bridge (m := 5) (N := 3) (k := 3) (qTail := [1, 1, 1, 1]) (by omega)
    (by omega) (by omega) ha5.1 ha5.2 (s := 25) (p := 125) (rs := [[-5, -5, 0, 10], [5, 5, 0, 15]])
    rfl (by decide) (cVal := 75) (b' := 15) (c' := 45) (by norm_num [verlindeScale_def])
    (by decide) (by decide) (α := (25 + 5 * Real.sqrt 5) / 2) (β := (25 - 5 * Real.sqrt 5) / 2)
    (by norm_num; ring) (by linear_combination -(25 / 4 : ℝ) * hsq)
  norm_num at hqb; have hb := hqb.2.2.2.2.2.2.2
  have hv (k : ℕ) (v : ℤ) (h : 6 * newtonDeg2 (-15) 45 (k + 1) = v) :
      verlindeSum (k + 1) 3 5 = (v : ℝ) := by rw [hb (k + 1) (by omega), ← h]; push_cast; ring
  exact ⟨by rw [verlindeScale_def]; norm_num, hqb.1,
    by simpa using irr_quad_mod2 (b := 25) (c := 125) (by decide), hqb.2.1, hqb.2.2.1, hqb.2.2.2.1,
    hqb.2.2.2.2.1, hqb.2.2.2.2.2.1, hqb.2.2.2.2.2.2.1,
    by norm_num [hv 0 90 (by decide)], by norm_num [hv 1 810 (by decide)],
    by norm_num [hv 2 8100 (by decide)], by norm_num [hv 3 85050 (by decide)],
    fun n hn ↦ by rw [hb n hn, add_pow_eq_newtonDeg2 (b := -15) (c := 45)
      (α := 3 * (5 + Real.sqrt 5) / 2) (β := 3 * (5 - Real.sqrt 5) / 2) (by norm_num; ring)
      (by linear_combination -(9 / 4 : ℝ) * hsq) n]⟩

/-- Characteristic polynomial, distinct roots, multiplicities, minimal polynomial, recursion,
seeds, and Binet formula for $(N, m) = (3, 6)$ (`subsec:N3`). -/
theorem ex36_all :
    verlindeScale 3 6 = 108 ∧ verlindePoly 6 3 = (X - C 3) ^ 3 * (X - C 12) ^ 6 * (X - C 27) ∧
      distinctRoots 6 3 = {3, 12, 27} ∧ rootMult 6 3 3 = 3 ∧ rootMult 6 3 12 = 6 ∧
      rootMult 6 3 27 = 1 ∧ kMin 3 6 = 3 ∧
      minimalVerlindePoly 3 6 = X ^ 3 - C 49 * X ^ 2 + C 504 * X - C 1296 ∧
      (∀ n : ℕ, 3 < n → verlindeSum n 3 6 = 49 * verlindeSum (n - 1) 3 6 -
        504 * verlindeSum (n - 2) 3 6 + 1296 * verlindeSum (n - 3) 3 6) ∧
      verlindeSum 1 3 6 = 332 ∧ verlindeSum 2 3 6 = 8780 ∧ verlindeSum 3 3 6 = 288812 ∧
      verlindeSum 4 3 6 = 10156940 ∧
      ∀ n : ℕ, 1 ≤ n → verlindeSum n 3 6 = 6 * 36 ^ n + 12 * 9 ^ n + 2 * 4 ^ n := by
  have hb := three_const_binet_bridge (m := 6) (N := 3) (by omega) (by omega) cycloAnnih_six.1
    cycloAnnih_six.2 (a := 3) (b := 12) (c := 27) (k₁ := 3) (k₂ := 6) (k₃ := 1) (by decide)
    (cVal := 108) (B := 49) (C' := 504) (D := 1296) (r₁ := 36) (r₂ := 9) (r₃ := 4)
    (by norm_num [verlindeScale_def]) (by decide) (by decide)
  norm_num at hb
  have hbinet : ∀ n : ℕ, 1 ≤ n → verlindeSum n 3 6 = 6 * 36 ^ n + 12 * 9 ^ n + 2 * 4 ^ n :=
    fun n hn ↦ by rw [hb.2.2.2.2.2.2.2.2 n hn]; ring
  exact ⟨by rw [verlindeScale_def]; norm_num, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    by norm_num [hbinet 1 (by omega)], by norm_num [hbinet 2 (by omega)],
    by norm_num [hbinet 3 (by omega)], by norm_num [hbinet 4 (by omega)], hbinet⟩

end SubsecN3

/-! ### Examples for $N = 4$ (`ex:N4m5` and `subsec:N4`) -/

section SubsecN4

/-- Combinatorial invariants, $D_4(w)$, Vandermonde check, $W_4 = 0$, and $\widetilde{D}_4(w) =$
$w^{101}(w - 125)^{24}$ for $(N, m) = (4, 5)$ (`ex:N4m5`, `subsec:N4`). -/
theorem ex45_poly_and_widetildeD :
    resultantSign 4 5 = 1 ∧ alcoveCard 4 5 = 4 ∧ verlindeScale 4 5 = 500 ∧
      verlindePoly 5 4 = (X - C 125) ^ 4 ∧ verlindePoly 5 4 =
        X ^ 4 - C 500 * X ^ 3 + C 93750 * X ^ 2 - C 7812500 * X + C 244140625 ∧
      kMin 4 5 = 1 ∧ distinctRoots 5 4 = {125} ∧ rootMult 5 4 125 = 4 ∧
      (∀ x ∈ alcove 5 4, alcoveRoot 5 x = 125) ∧
      widetildeD 5 4 ℝ = X ^ 101 * (X - C 125) ^ 24 ∧
      vandermondeProd ![1, circleRoot 5 1, circleRoot 5 2, circleRoot 5 3] ^ 2 =
        125 * circleRoot 5 3 ∧
      evalAuxPolyW (N := 4) ![circleRoot 5 1, circleRoot 5 2, circleRoot 5 3] (125 : ℂ) = 0 := by
  have hsign := resultantSign_of_three_le (by omega : 3 ≤ 4) 5
  have hcard : alcoveCard 4 5 = 4 := by rw [alcoveCard_def]; decide
  have ha5 := cycloAnnih_of_prime (by decide : Nat.Prime 5)
  have hd := single_const_factor_data (m := 5) (N := 4) (k := 4) (qTail := [1, 1, 1, 1]) (by omega)
    (by omega) ha5.1 ha5.2 (v := 125) (by decide)
  simp only [Int.cast_ofNat] at hd
  let x : Fin 3 → ℤ := ![1, 2, 3]
  have hx_mem : x ∈ alcove 5 4 := mem_alcove_iff.mpr ⟨Fin.strictMono_iff_lt_succ.mpr
    fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  let u : Fin 4 → ℂ := ![1, circleRoot 5 1, circleRoot 5 2, circleRoot 5 3]
  have hcons : oneConsFin (N := 4) ![circleRoot 5 1, circleRoot 5 2, circleRoot 5 3] = u :=
    funext <| Fin.cases (oneConsFin_zero (N := 4) (by omega) _)
      (oneConsFin_succ (N := 4) (by omega) _)
  have hu_eq : u = alcoveTupleC 5 x := by
    have hsub_eq : alcoveSubTupleC 5 (N := 4) x =
        ![circleRoot 5 1, circleRoot 5 2, circleRoot 5 3] := by
      funext i; rw [alcoveSubTupleC_apply]; fin_cases i <;> rfl
    rw [← hcons, ← hsub_eq]; exact oneConsFin_alcoveSubTupleC (N := 4) (by omega) 5 x
  have hsub : (∏ i : Fin 3, (![circleRoot 5 1, circleRoot 5 2, circleRoot 5 3] i) ^ 3) =
      circleRoot 5 3 := by
    have hz2 : circleRoot 5 2 = circleRoot 5 1 ^ 2 := (circleRoot_add 5 1 1).trans (sq _).symm
    have hz3 : circleRoot 5 3 = circleRoot 5 1 ^ 3 := (circleRoot_add 5 2 1).trans (hz2 ▸ by ring)
    rw [Fin.prod_univ_three]; dsimp; rw [hz2, hz3]
    linear_combination (circleRoot 5 1 ^ 10 + circleRoot 5 1 ^ 5 + 1) * circleRoot 5 1 ^ 3 *
      circleRoot_pow_eq_one (by omega : 5 ≠ 0) 1
  have hprod : (∏ a : Fin 4, u a ^ 3) = circleRoot 5 3 := by
    rw [Fin.prod_univ_four, ← hsub, Fin.prod_univ_three]; dsimp [u]; ring
  have hch : Nat.choose 4 2 = 6 := by decide
  have hv2 : vandermondeProd u ^ 2 = 125 * circleRoot 5 3 := by
    have hsq := vandermondeProd_sq_unitCircle (N := 4) (by omega) (u := u) rfl
      (fun a ↦ by rw [hu_eq, alcoveTupleC_apply, norm_circleRoot])
    rw [hsq, show Complex.normSq (vandermondeProd u) = 125 by
      rw [hu_eq, ← alcoveRoot_eq_normSq_vandermondeProd, hd.2.2.2.2 x hx_mem], hprod, hch]
    norm_num
  exact ⟨hsign, hcard, by rw [verlindeScale_def]; norm_num, hd.1,
    by rw [hd.1]; simp only [map_ofNat]; ring, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2,
    by rw [widetildeD_eq (by omega) (by omega), hsign, hcard, hd.1]; norm_num; ring,
    hv2, by rw [evalAuxPolyW_def, hcons, hsub, hv2, hch]; norm_num⟩

/-- Polynomials $Q_4, P_4$, order-4 recursions, generating-function collapse, and closed form
$V_n(4, 5) = 8 \cdot 4^n$ for $(N, m) = (4, 5)$ (`subsec:N4`). -/
theorem ex45_gf_recursion_and_binet :
    verlindeDenomPoly 5 4 = C (5 ^ 12 : ℝ) * (C 4 * X - 1) ^ 4 ∧
      verlindeDenomPoly 5 4 = C 244140625 - C 3906250000 * X +
        C 23437500000 * X ^ 2 - C 62500000000 * X ^ 3 + C 62500000000 * X ^ 4 ∧
      verlindeNumerPoly 5 4 = C (-1953125000 : ℝ) * (C 4 * X - 1) ^ 3 ∧
      verlindeNumerPoly 5 4 = C 1953125000 - C 23437500000 * X +
        C 93750000000 * X ^ 2 - C 125000000000 * X ^ 3 ∧
      (∀ n : ℕ, 4 < n → 244140625 * verlindeSum n 4 5 - 3906250000 * verlindeSum (n - 1) 4 5 +
        23437500000 * verlindeSum (n - 2) 4 5 - 62500000000 * verlindeSum (n - 3) 4 5 +
        62500000000 * verlindeSum (n - 4) 4 5 = 0) ∧
      (∀ n : ℕ, 4 < n → verlindeSum n 4 5 - 16 * verlindeSum (n - 1) 4 5 +
        96 * verlindeSum (n - 2) 4 5 - 256 * verlindeSum (n - 3) 4 5 +
        256 * verlindeSum (n - 4) 4 5 = 0) ∧
      verlindePowerSeries 4 5 = PowerSeries.C 8 * (1 - PowerSeries.C 4 * PowerSeries.X)⁻¹ ∧
      (∀ n : ℕ, verlindeSum n 4 5 = 8 * 4 ^ n) ∧ verlindeSum 1 4 5 = 32 ∧
      verlindeSum 2 4 5 = 128 ∧ verlindeSum 3 4 5 = 512 ∧ verlindeSum 4 4 5 = 2048 := by
  obtain ⟨_, hcard, hsc, hD, _⟩ := ex45_poly_and_widetildeD
  have hQ_fac : verlindeDenomPoly 5 4 = C (5 ^ 12 : ℝ) * (C 4 * X - 1) ^ 4 := by
    rw [verlindeDenomPoly_def, hD, hsc, pow_comp, sub_comp, X_comp, C_comp]
    simp only [map_pow, map_ofNat, map_natCast]; ring
  have hQ_exp : verlindeDenomPoly 5 4 = C 244140625 - C 3906250000 * X + C 23437500000 * X ^ 2 -
      C 62500000000 * X ^ 3 + C 62500000000 * X ^ 4 := by
    rw [hQ_fac]; simp only [map_pow, map_ofNat]; ring
  have hP_fac : verlindeNumerPoly 5 4 = C (-1953125000 : ℝ) * (C 4 * X - 1) ^ 3 := by
    have hderiv : (verlindePoly 5 4).derivative = C 4 * (X - C 125) ^ 3 := by
      rw [hD, derivative_pow, derivative_X_sub_C]; simp only [map_ofNat, map_natCast]; ring
    rw [verlindeNumerPoly_def, hcard, hQ_fac, hderiv, hsc]
    simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    simp only [map_pow, map_neg, map_ofNat, map_natCast]; ring
  have hrec0 (n : ℕ) (hn : 4 < n) : 244140625 * verlindeSum n 4 5 - 3906250000 *
      verlindeSum (n - 1) 4 5 + 23437500000 * verlindeSum (n - 2) 4 5 - 62500000000 *
      verlindeSum (n - 3) 4 5 + 62500000000 * verlindeSum (n - 4) 4 5 = 0 := by
    have hu := verlindeSum_unreduced_recursion (m := 5) (N := 4) (by omega) (by omega) n
    rw [hcard, min_eq_right (by omega : 4 ≤ n), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      show Finset.Icc 0 4 = {0, 1, 2, 3, 4} from by decide, hQ_exp] at hu
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      Nat.sub_zero, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hu
    norm_num at hu; linarith
  let u : PowerSeries ℝ := 1 - PowerSeries.C 4 * PowerSeries.X
  have hu_c : PowerSeries.constantCoeff u ≠ 0 := by simp [u]
  have hgf : verlindePowerSeries 4 5 = PowerSeries.C 8 * u⁻¹ := by
    have hQ_ps : (verlindeDenomPoly 5 4 : PowerSeries ℝ) = PowerSeries.C (5 ^ 12 : ℝ) * u ^ 4 := by
      rw [hQ_fac]; simp only [coe_mul, coe_C, coe_pow, coe_sub, coe_X, coe_one, u]; ring
    have hP_ps : (verlindeNumerPoly 5 4 : PowerSeries ℝ) = PowerSeries.C 8 * u⁻¹ *
        (verlindeDenomPoly 5 4 : PowerSeries ℝ) := by
      rw [hQ_ps, hP_fac, show PowerSeries.C 8 * u⁻¹ * (PowerSeries.C (5 ^ 12 : ℝ) * u ^ 4) =
          PowerSeries.C 8 * PowerSeries.C (5 ^ 12 : ℝ) * u ^ 3 * (u⁻¹ * u) from by ring,
        PowerSeries.inv_mul_cancel u hu_c, mul_one]
      simp only [coe_mul, coe_C, coe_pow, coe_sub, coe_X, coe_one, u, ← map_mul]; norm_num; ring
    rw [verlindePowerSeries_eq_numer_mul_denom_inv (m := 5) (by omega) 4, hP_ps, mul_assoc,
      PowerSeries.mul_inv_cancel _ (constantCoeff_verlindeDenomPoly_ne_zero 5 4), mul_one]
  have hclosed : ∀ n : ℕ, verlindeSum n 4 5 = 8 * 4 ^ n := fun n ↦ by
    have hcn := congrArg (PowerSeries.coeff n) hgf; rw [coeff_verlindePowerSeries] at hcn
    have hinv : u⁻¹ = PowerSeries.mk fun k : ℕ ↦ (4 : ℝ) ^ k :=
      ((PowerSeries.eq_inv_iff_mul_eq_one hu_c).mpr <| by
        ext k; cases k with | zero => simp [u] | succ k =>
          simp [u, mul_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X]; ring).symm
    rwa [hinv, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at hcn
  exact ⟨hQ_fac, hQ_exp, hP_fac, by rw [hP_fac]; simp only [map_neg, map_ofNat]; ring, hrec0,
    fun n hn ↦ by linarith [hrec0 n hn], hgf, hclosed, by norm_num [hclosed 1],
    by norm_num [hclosed 2], by norm_num [hclosed 3], by norm_num [hclosed 4]⟩

/-- Characteristic polynomial (factored and expanded), denominator coefficients, minimal
polynomial, order-3 recursion, seeds, and Binet formula for $(N, m) = (4, 6)$ (`subsec:N4`). -/
theorem ex46_all :
    verlindeScale 4 6 = 864 ∧ alcoveCard 4 6 = 10 ∧
      verlindePoly 6 4 = (X - C 36) ^ 4 * (X - C 108) ^ 4 * (X - C 144) ^ 2 ∧
      verlindePoly 6 4 = X ^ 10 - C 864 * X ^ 9 + C 326592 * X ^ 8 - C 70917120 * X ^ 7 +
        C 9765287424 * X ^ 6 - C 888127193088 * X ^ 5 + C 53871009251328 * X ^ 4 -
        C 2147805009543168 * X ^ 3 + C 53852167023427584 * X ^ 2 - C 767793272413224960 * X +
        C 4738381338321616896 ∧
      (verlindeDenomPoly 6 4).coeff 0 = 4738381338321616896 ∧
      (verlindeDenomPoly 6 4).coeff 9 = -231812806445087701493115518976 ∧
      (verlindeDenomPoly 6 4).coeff 10 = 231812806445087701493115518976 ∧
      distinctRoots 6 4 = {36, 108, 144} ∧ rootMult 6 4 36 = 4 ∧ rootMult 6 4 108 = 4 ∧
      rootMult 6 4 144 = 2 ∧ kMin 4 6 = 3 ∧
      minimalVerlindePoly 4 6 = X ^ 3 - C 38 * X ^ 2 + C 384 * X - C 1152 ∧
      (∀ n : ℕ, 3 < n → verlindeSum n 4 6 = 38 * verlindeSum (n - 1) 4 6 -
        384 * verlindeSum (n - 2) 4 6 + 1152 * verlindeSum (n - 3) 4 6) ∧
      verlindeSum 1 4 6 = 280 ∧ verlindeSum 2 4 6 = 5264 ∧ verlindeSum 3 4 6 = 115552 ∧
      ∀ n : ℕ, 1 ≤ n → verlindeSum n 4 6 = 2 * (4 * 24 ^ n + 4 * 8 ^ n + 2 * 6 ^ n) := by
  have hsc : verlindeScale 4 6 = 864 := by rw [verlindeScale_def]; norm_num
  have hb := three_const_binet_bridge (m := 6) (N := 4) (by omega) (by omega) cycloAnnih_six.1
    cycloAnnih_six.2 (a := 36) (b := 108) (c := 144) (k₁ := 4) (k₂ := 4) (k₃ := 2) (by decide)
    (cVal := 864) (B := 38) (C' := 384) (D := 1152) (r₁ := 24) (r₂ := 8) (r₃ := 6)
    (by norm_num [verlindeScale_def]) (by decide) (by decide)
  norm_num at hb
  have hExp : verlindePoly 6 4 = X ^ 10 - C 864 * X ^ 9 + C 326592 * X ^ 8 - C 70917120 * X ^ 7 +
      C 9765287424 * X ^ 6 - C 888127193088 * X ^ 5 + C 53871009251328 * X ^ 4 -
      C 2147805009543168 * X ^ 3 + C 53852167023427584 * X ^ 2 - C 767793272413224960 * X +
      C 4738381338321616896 := by
    let qs := List.replicate 4 [1, -36] ++ List.replicate 4 [1, -108] ++ List.replicate 2 [1, -144]
    have hfold : qs.foldl mulPolyRev [1] = [1, -864, 326592, -70917120, 9765287424, -888127193088,
        53871009251328, -2147805009543168, 53852167023427584, -767793272413224960,
        4738381338321616896] := by decide
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ))
      ((prod_revCoeffsToPoly_eq_foldl qs).trans (congrArg revCoeffsToPoly hfold))
    rw [Polynomial.map_list_prod, List.map_map] at hR; rw [hb.1, show (X - C (36 : ℝ)) ^ 4 *
        (X - C 108) ^ 4 * (X - C 144) ^ 2 = (qs.map (Polynomial.map (Int.castRingHom ℝ) ∘
        revCoeffsToPoly)).prod by simp [qs, map_neg, map_ofNat, ← sub_eq_add_neg]; ring, hR]
    simp [map_neg, map_ofNat]; ring
  have hQ0910 : (verlindeDenomPoly 6 4).coeff 0 = 4738381338321616896 ∧
      (verlindeDenomPoly 6 4).coeff 9 = -231812806445087701493115518976 ∧
      (verlindeDenomPoly 6 4).coeff 10 = 231812806445087701493115518976 := by
    simp only [verlindeDenomPoly_def, hsc, coeff_comp_C_mul_X, hExp, coeff_add, coeff_sub,
      coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  have hbinet := hb.2.2.2.2.2.2.2.2
  exact ⟨hsc, by rw [alcoveCard_def]; decide, hb.1, hExp, hQ0910.1, hQ0910.2.1, hQ0910.2.2,
    hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.1, by norm_num [hbinet 1 (by omega)],
    by norm_num [hbinet 2 (by omega)], by norm_num [hbinet 3 (by omega)], hbinet⟩

/-- Explicit expanded denominator $Q_4(\tau) = \sum_{k=0}^{10} q_k \tau^k$ and the order-$10$
unreduced recursion $\sum_{k=0}^{10} q_k V_{n-k}(4, 6) = 0$ for $n > 10$ (`subsec:N4`). -/
theorem ex46_unreduced_recursion :
    verlindeDenomPoly 6 4 = C 4738381338321616896 - C 663373387365026365440 * X +
      C 40200427274320597745664 * X ^ 2 - C 1385275261021001342779392 * X ^ 3 +
      C 30019958108360543985205248 * X ^ 4 - C 427606088277614032702144512 * X ^ 5 +
      C 4062257838637333310670372864 * X ^ 6 - C 25488676634587189400284692480 * X ^ 7 +
      C 101418102819725869403238039552 * X ^ 8 - C 231812806445087701493115518976 * X ^ 9 +
      C 231812806445087701493115518976 * X ^ 10 ∧
      ∀ n : ℕ, 10 < n →
        ∑ k ∈ Finset.Icc 0 10, (verlindeDenomPoly 6 4).coeff k * verlindeSum (n - k) 4 6 = 0 := by
  have hex := ex46_all
  have hQ_exp : verlindeDenomPoly 6 4 = C 4738381338321616896 - C 663373387365026365440 * X +
      C 40200427274320597745664 * X ^ 2 - C 1385275261021001342779392 * X ^ 3 +
      C 30019958108360543985205248 * X ^ 4 - C 427606088277614032702144512 * X ^ 5 +
      C 4062257838637333310670372864 * X ^ 6 - C 25488676634587189400284692480 * X ^ 7 +
      C 101418102819725869403238039552 * X ^ 8 - C 231812806445087701493115518976 * X ^ 9 +
      C 231812806445087701493115518976 * X ^ 10 := by
    rw [verlindeDenomPoly_def, hex.1, hex.2.2.1]
    simp only [sub_comp, mul_comp, pow_comp, X_comp, C_comp]
    simp only [map_natCast, map_ofNat]
    ring
  refine ⟨hQ_exp, fun n hn ↦ ?_⟩
  have hu := verlindeSum_unreduced_recursion (m := 6) (N := 4) (by omega) (by omega) n
  rwa [hex.2.1, min_eq_right hn.le, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hu

private lemma ex47_fc : checkFactorSpec 7 4 [1, 1, 1, 1, 1, 1] [([1, -49], 8, [[49]]),
    ([1, -245, 14406, -117649], 4, [[-49, -49, -49, -49, 0, 49], [49, 0, 0, 49, 0, 98],
      [49, 49, 0, 0, 98]])] = true := by decide

/-- Characteristic polynomial, $\mathbb{Q}$-irreducibility, minimal polynomial, order-4 recursion,
seeds, and Binet formula for $(N, m) = (4, 7)$ (`subsec:N4`). -/
theorem ex47_all :
    verlindeScale 4 7 = 1372 ∧ alcoveCard 4 7 = 20 ∧
      verlindePoly 7 4 = (X - C 49) ^ 8 * (X ^ 3 - C 245 * X ^ 2 + C 14406 * X - C 117649) ^ 4 ∧
      Irreducible (X ^ 3 - C 245 * X ^ 2 + C 14406 * X - C 117649 : ℚ[X]) ∧ kMin 4 7 = 4 ∧
      minimalVerlindePoly 4 7 = X ^ 4 - C 196 * X ^ 3 + C 8624 * X ^ 2 - C 131712 * X + C 614656 ∧
      (∀ n : ℕ, 4 < n → verlindeSum n 4 7 = 196 * verlindeSum (n - 1) 4 7 -
        8624 * verlindeSum (n - 2) 4 7 + 131712 * verlindeSum (n - 3) 4 7 -
        614656 * verlindeSum (n - 4) 4 7) ∧
      verlindeSum 1 4 7 = 1792 ∧ verlindeSum 2 4 7 = 175616 ∧ verlindeSum 3 4 7 = 23005696 ∧
      verlindeSum 4 4 7 = 3206045696 ∧ verlindeSum 5 4 7 = 452013105152 ∧
      verlindeSum 6 4 7 = 63867813330944 ∧
      (∀ x₀ x₁ x₂ : ℝ, (X - C x₀) * (X - C x₁) * (X - C x₂) =
          X ^ 3 - C 245 * X ^ 2 + C 14406 * X - C 117649 →
        x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ (X - C (1372 / x₀)) * (X - C (1372 / x₁)) *
          (X - C (1372 / x₂)) = X ^ 3 - C 168 * X ^ 2 + C 3920 * X - C 21952 ∧
        ∀ n : ℕ, 1 ≤ n → verlindeSum n 4 7 =
          16 * 28 ^ n + 8 * ((1372 / x₀) ^ n + (1372 / x₁) ^ n + (1372 / x₂) ^ n)) ∧
      ∃ x₀ x₁ x₂ : ℝ, (X - C x₀) * (X - C x₁) * (X - C x₂) =
        X ^ 3 - C 245 * X ^ 2 + C 14406 * X - C 117649 := by
  have ha7 := cycloAnnih_of_prime (by decide : Nat.Prime 7)
  have hPoly : verlindePoly 7 4 = (X - C 49) ^ 8 * (X ^ 3 - C 245 * X ^ 2 +
      C 14406 * X - C 117649) ^ 4 := by
    rw [verlindePoly_eq_of_checkFactorSpec (by omega) (by omega) ha7.1 ha7.2 ex47_fc]
    simp [map_neg, map_ofNat]; ring
  have hk : kMin 4 7 = 4 := kMin_eq_of_checkFactorSpec (by omega) (by omega) ha7.1 ha7.2 ex47_fc
  have hscZ : (verlindeScale 4 7 : ℤ) = 1372 := by norm_num [verlindeScale_def]
  have hrc : checkRecipSpec 1372 [([1, -49], 8, [[49]]), ([1, -245, 14406, -117649], 4,
      [[-49, -49, -49, -49, 0, 49], [49, 0, 0, 49, 0, 98], [49, 49, 0, 0, 98]])]
      [[1, -28], [1, -168, 3920, -21952]] = true := by decide
  have hmin_cs := minPoly_of_recip_fold (by omega) (by omega) ha7.1 ha7.2 ex47_fc hscZ hrc
    [1, -196, 8624, -131712, 614656] (by decide)
  have hseed (n : ℕ) (hn : 1 ≤ n) : verlindeSum n 4 7 =
      16 * 28 ^ n + 8 * (newtonDeg3 (-168) 3920 (-21952) n : ℝ) := by
    rw [verlindeSum_eq_verlindeSeedSum (by omega) (by omega) ha7.1 ha7.2 ex47_fc
      (hscZ ▸ hrc) (by decide) hn]
    change ((2 * (8 * (-(-28 : ℤ)) ^ n +
      (4 * newtonDeg3 (-168) 3920 (-21952) n + 0)) : ℤ) : ℝ) = _; push_cast; ring
  have hv (k : ℕ) (v : ℤ) (h : 16 * 28 ^ (k + 1) + 8 * newtonDeg3 (-168) 3920 (-21952) (k + 1) =
      v) : verlindeSum (k + 1) 4 7 = (v : ℝ) := by
    rw [hseed (k + 1) (by omega), ← h]; push_cast; ring
  refine ⟨by rw [verlindeScale_def]; norm_num, by rw [alcoveCard_def]; decide, hPoly,
    by simpa using irr_cubic_mod2 (a := 245) (b := 14406) (c := 117649) (by decide), hk,
    (by rw [hmin_cs]; simp [map_neg, map_ofNat, sub_eq_add_neg, add_assoc]), fun n hn ↦ by
      have h := verlindeSum_rec_step (cs := [1, -196, 8624, -131712, 614656]) rfl hmin_cs
        (by simpa using hn)
      dsimp only [List.length_cons, List.length_nil] at h
      rw [Fin.sum_univ_four, show revCoeffsToPoly [1, -196, 8624, -131712, 614656] =
          X ^ 4 - C 196 * X ^ 3 + C 8624 * X ^ 2 - C 131712 * X + C 614656 by simp; ring] at h
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
        Nat.add_zero, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
      norm_num at h; rw [show n - 4 + 1 = n - 3 from by omega,
        show n - 4 + 2 = n - 2 from by omega, show n - 4 + 3 = n - 1 from by omega] at h
      linarith,
    by norm_num [hv 0 1792 rfl], by norm_num [hv 1 175616 rfl],
    by norm_num [hv 2 23005696 rfl], by norm_num [hv 3 3206045696 rfl],
    by norm_num [hv 4 452013105152 (by decide)], by norm_num [hv 5 63867813330944 (by decide)],
    fun x₀ x₁ x₂ h ↦ by
      obtain ⟨hsum, hsum2, hprod⟩ := cubic_vieta h
      have hne : x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 := ⟨fun h0 ↦ by simp [h0] at hprod,
        fun h1 ↦ by simp [h1] at hprod, fun h2 ↦ by simp [h2] at hprod⟩
      have hs1 : 1372 / x₀ + 1372 / x₁ + 1372 / x₂ = 168 := by
        field_simp [hne.1, hne.2.1, hne.2.2]; linear_combination 1372 * hsum2 - 168 * hprod
      have hs2 : 1372 / x₀ * (1372 / x₁) + 1372 / x₁ * (1372 / x₂) +
          1372 / x₂ * (1372 / x₀) = 3920 := by
        field_simp [hne.1, hne.2.1, hne.2.2]; linear_combination 1882384 * hsum - 3920 * hprod
      have hp : 1372 / x₀ * (1372 / x₁) * (1372 / x₂) = 21952 := by
        field_simp [hne.1, hne.2.1, hne.2.2]; linear_combination -21952 * hprod
      have hy_poly : (X - C (1372 / x₀)) * (X - C (1372 / x₁)) * (X - C (1372 / x₂)) =
          X ^ 3 - C 168 * X ^ 2 + C 3920 * X - C 21952 := by
        rw [← hs1, ← hs2, ← hp]; simp only [C_add, C_mul]; ring
      refine ⟨hne.1, hne.2.1, hne.2.2, hy_poly, fun n hn ↦ by
        rw [hseed n hn, sum_three_pow_eq_newtonDeg3 (a := 168) (b := 3920) (c := 21952)
          (by simpa [map_ofNat] using hy_poly) n]⟩, ?_⟩
  have h49_mem : (49 : ℝ) ∈ distinctRoots 7 4 := by
    rw [distinctRoots_eq_of_checkFactorSpec (by omega) (by omega) ha7.1 ha7.2 ex47_fc]
    simp [evalReal_def]
  obtain ⟨x₀, x₁, x₂, h01, h02, h12, hset⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_erase_of_mem h49_mem, ← kMin_def, hk])
  have hroot_P : ∀ x ∈ ({x₀, x₁, x₂} : Finset ℝ),
      (X ^ 3 - C (245 : ℝ) * X ^ 2 + C 14406 * X - C 117649).IsRoot x := fun x hx ↦ by
    have hx' : x ∈ (distinctRoots 7 4).erase 49 := hset ▸ hx
    have hV : (verlindePoly 7 4).IsRoot x := by
      rw [verlindePoly_eq_prod_distinctRoots, IsRoot, eval_prod, Finset.prod_eq_zero_iff]
      exact ⟨x, Finset.mem_of_mem_erase hx',
        by simp [Nat.ne_of_gt (rootMult_pos_iff.mpr (Finset.mem_of_mem_erase hx'))]⟩
    rw [hPoly, IsRoot, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero] at hV
    exact hV.elim (fun h49 ↦ absurd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h49))
      (Finset.ne_of_mem_erase hx')) eq_zero_of_pow_eq_zero
  exact ⟨x₀, x₁, x₂, cubic_eq_prod_of_three_roots (by
      rw [show X ^ 3 - C (245 : ℝ) * X ^ 2 + C 14406 * X - C 117649 =
        X ^ 3 + (-C 245 * X ^ 2 + C 14406 * X - C 117649) from by ring]
      exact monic_X_pow_add (by compute_degree!)) (by compute_degree!) h01 h02 h12
    (hroot_P x₀ (by simp)) (hroot_P x₁ (by simp)) (hroot_P x₂ (by simp))⟩

end SubsecN4

end Papers.arxiv_2609_36088
