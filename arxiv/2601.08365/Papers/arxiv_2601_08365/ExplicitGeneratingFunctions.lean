module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08365.TreeBranchCounting

/-!
# Explicit Generating Functions and Order Polynomials for Section 3

This module formalizes the explicit layer and basin generating-function identities of Section 3
and the order polynomials of Theorem 2 of Malors Espinosa and Zander Karaganis,
*Impacted Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), under standard Lean axioms:

1. **Order polynomials** (`orderPolyR`, `orderPolyU`,
   `orderPolyS`): definitions, recurrences, and explicit coefficient and sum expansions.
2. **Unramified case** (`unramified_one_sub_X_sq_mul_layerGenFun`,
   `unramified_basinGeoGenFun_eq_orderPolyU`, `unramified_one_sub_X_sq_mul_basinGenFun`):
   repaired Proposition `\label{prop: unram gen fun}` and the accompanying geodesic remark.
3. **Ramified case** (`ramified_one_sub_X_mul_layerGenFun_zero`,
   `ramified_one_sub_X_mul_layerGenFun_of_pos`, `ramified_one_sub_X_mul_basinGenFun`):
   Proposition 5.
4. **Split case** (`split_one_sub_X_sq_mul_layerGenFun_zero`,
   `split_one_sub_X_sq_mul_layerGenFun_of_pos`, `split_one_sub_X_sq_mul_basinGenFun`):
   repaired Proposition 6.
5. **Source discrepancy witnesses** (`sourceProp3PrintedNum`,
   `discrepancy1_prop3_poly_at_two_one`, `discrepancy1_prop3_poly_at_two_two`,
   `discrepancy1_prop3_building`, `sourceLemma3PrintedCoeff`, `discrepancy2_lemma3_building`,
   `sourceProp6PrintedLayerNum`, `discrepancy2_prop6_layer_building`,
   `sourceProp6PrintedBasinNum`, `discrepancy2_prop6_basin_building`): explicit counterexamples
   showing the source discrepancies in Proposition `\label{prop: unram gen fun}`, Lemma
   `\label{L: coeffs split}`, and Proposition 6.

## Source correspondence

Corresponds to Proposition `\label{prop: unram gen fun}`, the geodesic remark following it,
Propositions 5 and 6 of Section 3, and Theorem `\label{thm: polynomialvalues}` of Section 4 of
`arXiv:2601.08365v1`.

## Formalization Notes

1. Proposition `\label{prop: unram gen fun}` prints `m ^ n` instead of `m ^ (n - 1)` in the
   penultimate term `m ^ (n - 1) * (X ^ (2 * n - 2) + X ^ (2 * n - 1))` of the basin numerator.
2. Lemma `\label{L: coeffs split}` prints `m ^ (k - 1)` and `ℓ * (m - 1) * m ^ (n - 1)`, and
   Proposition 6 prints `(m - 1) * X ^ (2 * k)`, `- 2 * X ^ (2 * n - 1)`, and
   `m ^ n * (X ^ n - X ^ (n + 1))` instead of the true coefficients proved in
   `split_one_sub_X_sq_mul_layerGenFun_of_pos` and `split_one_sub_X_sq_mul_basinGenFun`.
-/

public section

namespace Papers.arxiv_2601_08365

open SimpleGraph

/-! ### 1. Coefficient helpers and the order polynomials $R_n$, $U_n$, $S_n$ -/

section OrderPolynomials

private lemma ps_coeff_X_mul_zero (φ : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * φ) = 0 := by
  simp

private lemma ps_coeff_X_mul_succ (φ : PowerSeries ℚ) (d : ℕ) :
    PowerSeries.coeff (d + 1) (PowerSeries.X * φ) = PowerSeries.coeff d φ := by
  simp

private lemma poly_coeff_X_mul (p : Polynomial ℚ) (d : ℕ) :
    (Polynomial.X * p).coeff d = if d = 0 then 0 else p.coeff (d - 1) := by
  rcases d with _ | d
  · simp
  · simp [Polynomial.coeff_X_mul]

private lemma coeff_two_mul_X (d : ℕ) :
    (2 * Polynomial.X : Polynomial ℚ).coeff d = if d = 1 then 2 else 0 := by
  rw [two_mul, Polynomial.coeff_add, Polynomial.coeff_X]; split_ifs <;> first | omega | norm_num

private lemma coeff_C_mul_X_pow_nat (c : ℚ) (k d : ℕ) :
    (Polynomial.C c * Polynomial.X ^ k).coeff d = if d = k then c else 0 := by
  rw [Polynomial.coeff_C_mul_X_pow]

private lemma coeff_sum_C_mul_X_pow_even (s : Finset ℕ) (f : ℕ → ℚ) (d : ℕ) :
    (∑ k ∈ s, Polynomial.C (f k) * Polynomial.X ^ (2 * k)).coeff d =
      if d % 2 = 0 ∧ d / 2 ∈ s then f (d / 2) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ s, (Polynomial.C (f k) * Polynomial.X ^ (2 * k)).coeff d =
      if k = d / 2 then (if d % 2 = 0 then f (d / 2) else 0) else 0 := fun k _ ↦ by
    rw [coeff_C_mul_X_pow_nat]
    split_ifs with h1 h2 h3 <;> try first | omega | rfl
    subst h1; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs <;> simp_all

private lemma coeff_sum_C_mul_X_pow_odd (s : Finset ℕ) (f : ℕ → ℚ) (d : ℕ) :
    (∑ k ∈ s, Polynomial.C (f k) * Polynomial.X ^ (2 * k + 1)).coeff d =
      if d % 2 = 1 ∧ d / 2 ∈ s then f (d / 2) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ s, (Polynomial.C (f k) * Polynomial.X ^ (2 * k + 1)).coeff d =
      if k = d / 2 then (if d % 2 = 1 then f (d / 2) else 0) else 0 := fun k _ ↦ by
    rw [coeff_C_mul_X_pow_nat]
    split_ifs with h1 h2 h3 <;> try first | omega | rfl
    subst h1; simp [show (2 * k + 1) / 2 = k by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hs : d / 2 ∈ s <;> by_cases hodd : d % 2 = 1 <;> simp [hs, hodd]

/-- Order polynomial $R_n(X) = \sum_{k=0}^{n} m^k X^{2k}$. -/
noncomputable def orderPolyR (m n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((m : ℚ) ^ k) * Polynomial.X ^ (2 * k)

theorem orderPolyR_def (m n : ℕ) :
    orderPolyR m n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((m : ℚ) ^ k) * Polynomial.X ^ (2 * k) := by
  rfl

@[simp, grind =] theorem orderPolyR_zero (m : ℕ) : orderPolyR m 0 = 1 := by
  simp [orderPolyR_def]

theorem orderPolyR_succ (m n : ℕ) :
    orderPolyR m (n + 1) =
      orderPolyR m n + Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * n + 2) := by
  simp [orderPolyR_def, Finset.sum_range_succ, mul_add]

@[simp, grind =] theorem coeff_orderPolyR (m n d : ℕ) :
    (orderPolyR m n).coeff d = if d ≤ 2 * n ∧ d % 2 = 0 then (m : ℚ) ^ (d / 2) else 0 := by
  rw [orderPolyR_def, coeff_sum_C_mul_X_pow_even]; simp only [Finset.mem_range]
  by_cases h1 : d ≤ 2 * n <;> by_cases h2 : d % 2 = 0 <;> simp [h1, h2] <;> omega

/-- Unramified order polynomial $U_n(X)$: $U_0(X) = 1$ and
$U_{n+1}(X) = (1 + X) R_n(X) + m^{n+1} X^{2n+2}$. -/
noncomputable def orderPolyU (m : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
    (1 + Polynomial.X) * orderPolyR m n +
      Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * n + 2)

@[simp, grind =] theorem orderPolyU_zero (m : ℕ) : orderPolyU m 0 = 1 := by rfl

@[simp, grind =] theorem orderPolyU_succ (m n : ℕ) :
    orderPolyU m (n + 1) =
      (1 + Polynomial.X) * orderPolyR m n +
        Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * n + 2) := by
  rfl

@[simp, grind =] theorem coeff_orderPolyU (m n d : ℕ) :
    (orderPolyU m n).coeff d = if d ≤ 2 * n then (m : ℚ) ^ (d / 2) else 0 := by
  cases n with
  | zero =>
    rw [orderPolyU_zero, Polynomial.coeff_one]; split_ifs with h1 h2 <;> simp_all
  | succ n =>
    rw [orderPolyU_succ, Polynomial.coeff_add, add_mul, one_mul, Polynomial.coeff_add,
      poly_coeff_X_mul, coeff_C_mul_X_pow_nat, coeff_orderPolyR, coeff_orderPolyR]
    by_cases h0 : d = 0
    · subst h0; simp
    · by_cases heq : d = 2 * n + 2
      · subst heq
        simp [show 2 * n + 2 ≤ 2 * (n + 1) by omega, show ¬ 2 * n + 2 ≤ 2 * n by omega,
          show ¬ 2 * n + 1 ≤ 2 * n by omega, show (2 * n + 2) / 2 = n + 1 by omega]
      · by_cases hgt : 2 * (n + 1) < d
        · simp [show ¬ d ≤ 2 * (n + 1) by omega, show ¬ d ≤ 2 * n by omega,
            show ¬ d - 1 ≤ 2 * n by omega, heq]
        · by_cases hev : d % 2 = 0
          · simp [h0, heq, hev, show d ≤ 2 * (n + 1) by omega, show d ≤ 2 * n by omega,
              show (d - 1) % 2 ≠ 0 by omega]
          · simp [h0, heq, hev, show d ≤ 2 * (n + 1) by omega, show d - 1 ≤ 2 * n by omega,
              show (d - 1) % 2 = 0 by omega, show (d - 1) / 2 = d / 2 by omega]

/-- Explicit alternating-pair sum form of $U_n(X)$. -/
theorem orderPolyU_eq_sum (m n : ℕ) :
    orderPolyU m n =
      (∑ k ∈ Finset.range n,
        Polynomial.C ((m : ℚ) ^ k) * (Polynomial.X ^ (2 * k) + Polynomial.X ^ (2 * k + 1))) +
        Polynomial.C ((m : ℚ) ^ n) * Polynomial.X ^ (2 * n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [orderPolyU_succ, orderPolyR_def, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Split order polynomial $S_n(X)$: $S_0(X) = 1$ and
$S_{n+1}(X) = (1 - X) R_n(X) + m^{n+1} X^{2n+2}$. -/
noncomputable def orderPolyS (m : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
    (1 - Polynomial.X) * orderPolyR m n +
      Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * n + 2)

@[simp, grind =] theorem orderPolyS_zero (m : ℕ) : orderPolyS m 0 = 1 := by rfl

@[simp, grind =] theorem orderPolyS_succ (m n : ℕ) :
    orderPolyS m (n + 1) =
      (1 - Polynomial.X) * orderPolyR m n +
        Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * n + 2) := by
  rfl

@[simp, grind =] theorem coeff_orderPolyS (m n d : ℕ) :
    (orderPolyS m n).coeff d = if d ≤ 2 * n then (-1 : ℚ) ^ d * (m : ℚ) ^ (d / 2) else 0 := by
  cases n with
  | zero =>
    rw [orderPolyS_zero, Polynomial.coeff_one]; split_ifs with h1 h2 <;> simp_all
  | succ n =>
    rw [orderPolyS_succ, Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub,
      poly_coeff_X_mul, coeff_C_mul_X_pow_nat, coeff_orderPolyR, coeff_orderPolyR]
    by_cases h0 : d = 0
    · subst h0; simp
    · by_cases heq : d = 2 * n + 2
      · subst heq
        have hneg : (-1 : ℚ) ^ (2 * n + 2) = 1 := Even.neg_one_pow ⟨n + 1, by omega⟩
        simp [hneg, show 2 * n + 2 ≤ 2 * (n + 1) by omega, show ¬ 2 * n + 2 ≤ 2 * n by omega,
          show ¬ 2 * n + 1 ≤ 2 * n by omega, show (2 * n + 2) / 2 = n + 1 by omega]
      · by_cases hgt : 2 * (n + 1) < d
        · simp [show ¬ d ≤ 2 * (n + 1) by omega, show ¬ d ≤ 2 * n by omega,
            show ¬ d - 1 ≤ 2 * n by omega, heq]
        · by_cases hev : d % 2 = 0
          · have hneg : (-1 : ℚ) ^ d = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
            simp [h0, heq, hev, hneg, show d ≤ 2 * (n + 1) by omega, show d ≤ 2 * n by omega,
              show (d - 1) % 2 ≠ 0 by omega]
          · have hneg : (-1 : ℚ) ^ d = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
            simp [h0, heq, hev, hneg, show d ≤ 2 * (n + 1) by omega, show d - 1 ≤ 2 * n by omega,
              show (d - 1) % 2 = 0 by omega, show (d - 1) / 2 = d / 2 by omega]

/-- Explicit alternating-sign sum form of $S_n(X)$. -/
theorem orderPolyS_eq_sum (m n : ℕ) :
    orderPolyS m n =
      (∑ k ∈ Finset.range n,
        Polynomial.C ((m : ℚ) ^ k) * (Polynomial.X ^ (2 * k) - Polynomial.X ^ (2 * k + 1))) +
        Polynomial.C ((m : ℚ) ^ n) * Polynomial.X ^ (2 * n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [orderPolyS_succ, orderPolyR_def, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

end OrderPolynomials

/-! ### 2. Unramified case: repaired Proposition 3 and geodesic remark -/

section UnramifiedGenFun

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma unramified_wayOut_vertex_zero {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V)
    (W : (unramifiedBuilding G hTree hReg hm o₀).WayOut) : W.vertex 0 = o₀ := by
  have hmem := W.vertex_zero_mem; rwa [unramifiedBuilding_basin, Set.mem_singleton_iff] at hmem

private lemma unramified_wayOut_vertex_ne {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V)
    (W : (unramifiedBuilding G hTree hReg hm o₀).WayOut) {n : ℕ} (hn : 1 ≤ n) :
    W.vertex n ≠ o₀ := fun h ↦ by
  have hh := W.height_vertex n
  rw [h, (unramifiedBuilding G hTree hReg hm o₀).height_eq_zero_iff.mpr (by simp)] at hh; omega

/-- **Proposition 3, layer formula**: explicit formula for
$(1 - X^2) \zeta_{\mathcal{O}_n}(X)$ along any way out in `unramifiedBuilding`. -/
theorem unramified_one_sub_X_sq_mul_layerGenFun {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V)
    (W : (unramifiedBuilding G hTree hReg hm o₀).WayOut) (n : ℕ) :
    (1 - PowerSeries.X ^ 2) *
        (unramifiedBuilding G hTree hReg hm o₀).layerGenFun (W.vertex n) =
      ((1 + (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((m : ℚ) ^ (k - 1) * ((m : ℚ) - 1)) * Polynomial.X ^ (2 * k)) +
        if n = 0 then 0 else Polynomial.C ((m : ℚ) ^ n) * Polynomial.X ^ (2 * n) :
          Polynomial ℚ) : PowerSeries ℚ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [unramified_wayOut_vertex_zero hTree hReg hm o₀ W]
    ext d; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    rcases d with _ | _ | d
    · simp
    · simp [unramified_layerWalkCoeff_root]
    · rw [ImpactedBuilding.coeff_layerGenFun, ImpactedBuilding.coeff_layerGenFun,
        unramified_layerWalkCoeff_root, unramified_layerWalkCoeff_root,
        show d + 1 + 1 = d + 2 by omega, Nat.add_mod_right]; simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hne : W.vertex n ≠ o₀ := unramified_wayOut_vertex_ne hTree hReg hm o₀ W hn
    rw [ImpactedBuilding.one_sub_X_sq_mul_layerGenFun]
    ext d
    rw [ImpactedBuilding.coeff_layerGeoGenFun, Polynomial.coeff_coe,
      unramified_layerGeoCoeff_of_ne hTree hReg hm hne d, W.height_vertex n,
      Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      coeff_sum_C_mul_X_pow_even, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      coeff_C_mul_X_pow_nat]
    simp only [Finset.mem_Ico]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [hn0]
    · by_cases hgt : 2 * n < d
      · have hne2n : d ≠ 2 * n := by omega
        have hnotico : ¬ (1 ≤ d / 2 ∧ d / 2 < n) := by omega
        simp [hd0, hgt, hne2n, hnotico]
      · by_cases hodd : d % 2 = 1
        · have hne2n : d ≠ 2 * n := by omega
          simp [hd0, hodd, hne2n]
        · by_cases hlt : d < 2 * n
          · have hev : d % 2 = 0 := by omega
            have hne2n : d ≠ 2 * n := by omega
            have hico : 1 ≤ d / 2 ∧ d / 2 < n := by omega
            have hsub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := Nat.cast_sub hm
            simp [hd0, hgt, hlt, hev, hne2n, hico, hsub]; ring
          · have heq : d = 2 * n := by omega
            subst heq
            simp [show 2 * n ≠ 0 by omega]

/-- **Remark (`\label{prop: geodesic non geodesic}` + `\label{prop: unram gen fun}`)**: in
`unramifiedBuilding`, $\widetilde{\zeta}_{\mathcal{O}_n}^{\mathscr{P}}(X) = U_n(X)$. -/
theorem unramified_basinGeoGenFun_eq_orderPolyU {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V)
    (W : (unramifiedBuilding G hTree hReg hm o₀).WayOut) (n : ℕ) :
    (unramifiedBuilding G hTree hReg hm o₀).basinGeoGenFun (W.vertex n) =
      (orderPolyU m n : PowerSeries ℚ) := by
  induction n with
  | zero =>
    rw [← ImpactedBuilding.one_sub_X_sq_mul_basinGenFun,
      ImpactedBuilding.basinGenFun_eq_layerGenFun_of_mem _ W.vertex_zero_mem,
      unramified_one_sub_X_sq_mul_layerGenFun hTree hReg hm o₀ W 0]
    simp
  | succ n ih =>
    rw [W.basinGeoGenFun_vertex_succ n, ih, ← ImpactedBuilding.one_sub_X_sq_mul_layerGenFun,
      unramified_one_sub_X_sq_mul_layerGenFun hTree hReg hm o₀ W (n + 1),
      ← Polynomial.coe_X, ← Polynomial.coe_mul, ← Polynomial.coe_add]
    congr 1; ext d
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      coeff_sum_C_mul_X_pow_even, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      coeff_C_mul_X_pow_nat, coeff_orderPolyU]
    simp only [Finset.mem_Ico]
    rcases d with _ | d
    · simp
    · rw [Polynomial.coeff_X_mul, coeff_orderPolyU]
      by_cases hle : d + 1 ≤ 2 * (n + 1)
      · by_cases heq : d + 1 = 2 * (n + 1)
        · simp [heq, show ¬ (d ≤ 2 * n) by omega]
        · by_cases hev : (d + 1) % 2 = 0
          · have h1 : 1 ≤ (d + 1) / 2 := by omega
            have h2 : (d + 1) / 2 < n + 1 := by omega
            have h3 : d ≤ 2 * n := by omega
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hev, h1, h2,
              and_self, heq, add_zero, zero_add, h3, hle]
            have hp : (d + 1) / 2 = d / 2 + 1 := by omega
            rw [hp, Nat.add_sub_cancel, pow_succ']; ring
          · simp [hle, hev, heq, show d ≤ 2 * n by omega, show (d + 1) / 2 = d / 2 by omega]
      · simp [hle, show ¬ (d + 1) / 2 < n + 1 by omega, show d + 1 ≠ 2 * (n + 1) by omega,
          show ¬ (d ≤ 2 * n) by omega]

/-- **Proposition 3 (repaired), basin formula**:
$(1 - X^2) \zeta_{\mathcal{O}_n}^{\mathscr{P}}(X) = U_n(X)$ in `unramifiedBuilding`. -/
theorem unramified_one_sub_X_sq_mul_basinGenFun {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V)
    (W : (unramifiedBuilding G hTree hReg hm o₀).WayOut) (n : ℕ) :
    (1 - PowerSeries.X ^ 2) *
        (unramifiedBuilding G hTree hReg hm o₀).basinGenFun (W.vertex n) =
      (orderPolyU m n : PowerSeries ℚ) := by
  rw [ImpactedBuilding.one_sub_X_sq_mul_basinGenFun,
    unramified_basinGeoGenFun_eq_orderPolyU hTree hReg hm o₀ W n]

end UnramifiedGenFun

/-! ### 3. Ramified case: Proposition 5 -/

section RamifiedGenFun

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma ramified_wayOut_notMem {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁)
    (W : (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).WayOut) {n : ℕ} (hn : 1 ≤ n) :
    W.vertex n ∉ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basin := fun h ↦ by
  have hh := W.height_vertex n
  rw [(ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height_eq_zero_iff.mpr h] at hh; omega

/-- **Proposition 5 (`n = 0` case)**: in `ramifiedBuilding`,
$(1 - X) \zeta_{\mathcal{O}_0}(X) = 1$. -/
theorem ramified_one_sub_X_mul_layerGenFun_zero {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁)
    (W : (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).WayOut) :
    (1 - PowerSeries.X) *
        (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).layerGenFun (W.vertex 0) = 1 := by
  ext d; rw [sub_mul, one_mul, map_sub]
  rcases d with _ | d
  · simp [ps_coeff_X_mul_zero,
      ramified_layerWalkCoeff_of_mem hTree hReg hm hadj W.vertex_zero_mem]
  · simp [ramified_layerWalkCoeff_of_mem hTree hReg hm hadj W.vertex_zero_mem]

/-- **Proposition 5 (`1 ≤ n` layer formula)**: in `ramifiedBuilding`,
$(1 - X) \zeta_{\mathcal{O}_n}(X) = (1 - X) R_{n-1}(X) + m^n X^{2n}$. -/
theorem ramified_one_sub_X_mul_layerGenFun_of_pos {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁)
    (W : (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).WayOut) {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X) *
        (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).layerGenFun (W.vertex n) =
      (((1 - Polynomial.X) * orderPolyR m (n - 1) +
        Polynomial.C ((m : ℚ) ^ n) * Polynomial.X ^ (2 * n) : Polynomial ℚ) : PowerSeries ℚ) := by
  have hnot := ramified_wayOut_notMem hTree hReg hm hadj W hn
  have hr := ramified_layerWalkCoeff hTree hReg hm hadj hnot
  ext d
  rw [sub_mul, one_mul, map_sub, Polynomial.coeff_coe, Polynomial.coeff_add, sub_mul, one_mul,
    Polynomial.coeff_sub, coeff_C_mul_X_pow_nat, coeff_orderPolyR]
  rcases d with _ | d
  · simp [ps_coeff_X_mul_zero, hr 0, W.height_vertex n, show 0 < n by omega, show n ≠ 0 by omega]
  · rw [ps_coeff_X_mul_succ, ImpactedBuilding.coeff_layerGenFun,
      ImpactedBuilding.coeff_layerGenFun, Polynomial.coeff_X_mul, coeff_orderPolyR, hr (d + 1),
      hr d, W.height_vertex n]
    by_cases h1 : d + 1 < 2 * n
    · by_cases hodd : (d + 1) % 2 = 1
      · simp [h1, hodd, show d < 2 * n by omega, show d % 2 = 0 by omega,
          show d ≤ 2 * (n - 1) by omega, show d + 1 ≠ 2 * n by omega]
      · simp [h1, hodd, show d < 2 * n by omega, show d % 2 = 1 by omega,
          show d + 1 ≤ 2 * (n - 1) by omega, show d + 1 ≠ 2 * n by omega]
    · by_cases heq : d + 1 = 2 * n
      · simp [heq, show d < 2 * n by omega, show d % 2 = 1 by omega,
          show ¬ (2 * n ≤ 2 * (n - 1)) by omega]
      · simp [h1, heq, show ¬ d < 2 * n by omega, show ¬ (d + 1 ≤ 2 * (n - 1)) by omega,
          show ¬ (d ≤ 2 * (n - 1)) by omega]

/-- Explicit alternating-sign polynomial expansion for the numerator of Proposition 5. -/
theorem ramified_layerNumerator_eq_sum (m n : ℕ) (hn : 1 ≤ n) :
    (1 - Polynomial.X) * orderPolyR m (n - 1) +
        Polynomial.C ((m : ℚ) ^ n) * Polynomial.X ^ (2 * n) =
      (∑ k ∈ Finset.range n,
        Polynomial.C ((m : ℚ) ^ k) * (Polynomial.X ^ (2 * k) - Polynomial.X ^ (2 * k + 1))) +
        Polynomial.C ((m : ℚ) ^ n) * Polynomial.X ^ (2 * n) := by
  rw [orderPolyR_def, show n - 1 + 1 = n by omega, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- **Proposition 5 (basin formula)**: for all `n : ℕ`,
$(1 - X) \zeta_{\mathcal{O}_n}^{\mathscr{P}}(X) = R_n(X)$ in `ramifiedBuilding`. -/
theorem ramified_one_sub_X_mul_basinGenFun {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁)
    (W : (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).WayOut) (n : ℕ) :
    (1 - PowerSeries.X) *
        (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basinGenFun (W.vertex n) =
      (orderPolyR m n : PowerSeries ℚ) := by
  induction n with
  | zero =>
    rw [ImpactedBuilding.basinGenFun_eq_layerGenFun_of_mem _ W.vertex_zero_mem,
      ramified_one_sub_X_mul_layerGenFun_zero hTree hReg hm hadj W, orderPolyR_zero,
      Polynomial.coe_one]
  | succ n ih =>
    have hcomm : (1 - PowerSeries.X) *
        (PowerSeries.X *
          (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basinGenFun (W.vertex n)) =
        PowerSeries.X * ((1 - PowerSeries.X) *
          (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basinGenFun (W.vertex n)) := by ring
    rw [W.basinGenFun_vertex_succ n, mul_add, hcomm, ih,
      ramified_one_sub_X_mul_layerGenFun_of_pos hTree hReg hm hadj W (Nat.succ_pos n),
      ← Polynomial.coe_X, ← Polynomial.coe_mul, ← Polynomial.coe_add, orderPolyR_succ]
    congr 1; rw [Nat.succ_sub_one, show 2 * n.succ = 2 * n + 2 by omega,
      show n.succ = n + 1 from rfl]; ring

end RamifiedGenFun

/-! ### 4. Split case: repaired Proposition 6 -/

section SplitGenFun

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- **Proposition 6 (`n = 0` case)**: in `splitBuilding`,
$(1 - X)^2 \zeta_{\mathcal{O}_0}(X) = 1$. -/
theorem split_one_sub_X_sq_mul_layerGenFun_zero {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs)
    (W : (splitBuilding G hTree hReg hm apt hapt).WayOut) :
    (1 - PowerSeries.X) ^ 2 *
        (splitBuilding G hTree hReg hm apt hapt).layerGenFun (W.vertex 0) = 1 := by
  have hr := split_layerWalkCoeff_of_mem hTree hReg hm hapt W.vertex_zero_mem
  have h1 : (1 - PowerSeries.X) *
      (splitBuilding G hTree hReg hm apt hapt).layerGenFun (W.vertex 0) =
      PowerSeries.mk fun _ ↦ (1 : ℚ) := by
    ext d; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
    rcases d with _ | d
    · simp [ps_coeff_X_mul_zero, hr 0]
    · rw [ps_coeff_X_mul_succ, ImpactedBuilding.coeff_layerGenFun,
        ImpactedBuilding.coeff_layerGenFun, hr (d + 1), hr d]
      push_cast; ring
  rw [sq, mul_assoc, h1]
  ext d; rw [sub_mul, one_mul, map_sub]
  rcases d with _ | d
  · simp [ps_coeff_X_mul_zero]
  · simp

/-- **Proposition 6 (repaired, `1 ≤ n` layer formula)**: in `splitBuilding`,
$(1 - X)^2 \zeta_{\mathcal{O}_n}(X)$ equals
$1 - 2X + \sum_{k=1}^{n-1} m^{k-1}(m+1) X^{2k} - \sum_{k=1}^{n-1} 2 m^k X^{2k+1} + m^n X^{2n}$. -/
theorem split_one_sub_X_sq_mul_layerGenFun_of_pos {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs)
    (W : (splitBuilding G hTree hReg hm apt hapt).WayOut) {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X) ^ 2 *
        (splitBuilding G hTree hReg hm apt hapt).layerGenFun (W.vertex n) =
      ((1 - 2 * Polynomial.X +
        (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((m : ℚ) ^ (k - 1) * ((m : ℚ) + 1)) * Polynomial.X ^ (2 * k)) -
        (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C (2 * (m : ℚ) ^ k) * Polynomial.X ^ (2 * k + 1)) +
        Polynomial.C ((m : ℚ) ^ n) * Polynomial.X ^ (2 * n) : Polynomial ℚ) : PowerSeries ℚ) := by
  have hht : 1 ≤ (splitBuilding G hTree hReg hm apt hapt).height (W.vertex n) := by
    rw [W.height_vertex n]; exact hn
  have hr := split_layerWalkCoeff hTree hReg hm hapt hht
  have hsq : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 =
      1 - 2 • PowerSeries.X + PowerSeries.X ^ 2 := by ring
  ext d
  rw [hsq, add_mul, sub_mul, one_mul, map_add, map_sub, smul_mul_assoc, map_nsmul, two_smul,
    PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    coeff_two_mul_X, coeff_sum_C_mul_X_pow_even, coeff_sum_C_mul_X_pow_odd,
    coeff_C_mul_X_pow_nat]
  simp only [Finset.mem_Ico]
  rcases d with _ | _ | d
  · simp [ps_coeff_X_mul_zero, hr 0, W.height_vertex n, show 0 < n by omega, show n ≠ 0 by omega]
  · rw [ps_coeff_X_mul_succ]
    simp [hr 0, hr 1, W.height_vertex n, show 0 < n by omega, show 1 < 2 * n by omega]
    split_ifs with h
    · omega
    · ring
  · rw [ps_coeff_X_mul_succ, ImpactedBuilding.coeff_layerGenFun,
      ImpactedBuilding.coeff_layerGenFun, ImpactedBuilding.coeff_layerGenFun]
    simp only [Nat.le_add_left, ↓reduceIte]
    rw [show d + 1 + 1 - 2 = d by omega, hr (d + 2), hr (d + 1), hr d, W.height_vertex n]
    have hm1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := Nat.cast_sub (by omega)
    by_cases hlt : d + 2 < 2 * n
    · by_cases hev : (d + 2) % 2 = 0
      · have h3 : (d + 2) / 2 = d / 2 + 1 := by omega
        simp only [hlt, hev, zero_ne_one, and_false, ↓reduceIte, h3, pow_succ', Nat.cast_mul,
          Nat.cast_pow, show d + 1 < 2 * n by omega, show (d + 1) % 2 = 1 by omega, and_self,
          CharP.cast_eq_zero, add_zero, sub_zero, show d < 2 * n by omega,
          show d % 2 = 0 by omega, Nat.add_eq_zero_iff, one_ne_zero, Nat.add_eq_right, sub_self,
          le_add_iff_nonneg_left, zero_le, true_and, add_tsub_cancel_right, zero_add, false_and,
          show d + 2 ≠ 2 * n by omega]
        split_ifs <;> [ring; omega]
      · have h1 : 1 ≤ (d + 2) / 2 := by omega
        have h2 : (d + 2) / 2 < n := by omega
        have h3 : (d + 1) / 2 = (d + 2) / 2 := by omega
        simp only [hlt, Nat.add_mod_right, show d % 2 = 1 by omega, and_self, ↓reduceIte,
          CharP.cast_eq_zero, show d + 1 < 2 * n by omega, show (d + 1) % 2 = 0 by omega,
          zero_ne_one, and_false, h3, Order.lt_two_iff, zero_le, Nat.add_div_right, Nat.cast_pow,
          zero_sub, neg_add_rev, show d < 2 * n by omega, add_zero, Nat.add_eq_zero_iff,
          one_ne_zero, Nat.add_eq_right, sub_self, hev, h1, h2, and_true,
          show d + 2 ≠ 2 * n by omega]
        rw [show (d + 1 + 1) % 2 = 1 by omega, show (d + 1 + 1) / 2 = d / 2 + 1 by omega]
        simp [pow_succ']; ring
    · by_cases heq : d + 2 = 2 * n
      · simp only [heq, lt_self_iff_false, Nat.mul_mod_right, zero_ne_one, and_self, ↓reduceIte,
          tsub_self, zero_add, one_mul, Nat.cast_mul, hm1, Nat.cast_pow,
          show d + 1 < 2 * n by omega, show (d + 1) % 2 = 1 by omega, CharP.cast_eq_zero,
          add_zero, sub_zero, show d < 2 * n by omega, show d % 2 = 0 by omega, and_false,
          show d / 2 = n - 1 by omega, mul_eq_zero, OfNat.ofNat_ne_zero, show n ≠ 0 by omega,
          or_self, mul_eq_one, OfNat.ofNat_ne_one, false_and, sub_self, ne_eq, not_false_eq_true,
          mul_div_cancel_left₀]
        rw [show (m : ℚ) ^ n = (m : ℚ) * (m : ℚ) ^ (n - 1) by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']]
        ring
      · by_cases heq1 : d + 2 = 2 * n + 1
        · simp [heq1, show ¬ ((2 * n + 1) / 2 < n) by omega, show ¬ (2 * n + 1) < 2 * n by omega,
            show ¬ d + 1 < 2 * n by omega, show d < 2 * n by omega, show d % 2 = 1 by omega,
            hm1, show n ≠ 0 by omega]; ring
        · simp only [hlt, Nat.add_mod_right, false_and, ↓reduceIte, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one, hm1, Nat.cast_pow, show ¬ d + 1 < 2 * n by omega,
            show ¬ d < 2 * n by omega, Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self,
            Nat.add_eq_right, sub_self, show ¬ (d + 2) / 2 < n by omega, add_zero, heq]
          rw [show d + 2 - 2 * n = (d - 2 * n) + 2 by omega,
            show d + 1 - 2 * n = (d - 2 * n) + 1 by omega]
          push_cast; ring

/-- **Proposition 6 (repaired, basin formula)**: for all `n : ℕ`,
$(1 - X)^2 \zeta_{\mathcal{O}_n}^{\mathscr{P}}(X) = S_n(X)$ in `splitBuilding`. -/
theorem split_one_sub_X_sq_mul_basinGenFun {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs)
    (W : (splitBuilding G hTree hReg hm apt hapt).WayOut) (n : ℕ) :
    (1 - PowerSeries.X) ^ 2 *
        (splitBuilding G hTree hReg hm apt hapt).basinGenFun (W.vertex n) =
      (orderPolyS m n : PowerSeries ℚ) := by
  induction n with
  | zero =>
    rw [ImpactedBuilding.basinGenFun_eq_layerGenFun_of_mem _ W.vertex_zero_mem,
      split_one_sub_X_sq_mul_layerGenFun_zero hTree hReg hm hapt W, orderPolyS_zero,
      Polynomial.coe_one]
  | succ n ih =>
    have hcomm : (1 - PowerSeries.X) ^ 2 *
        (PowerSeries.X * (splitBuilding G hTree hReg hm apt hapt).basinGenFun (W.vertex n)) =
        PowerSeries.X * ((1 - PowerSeries.X) ^ 2 *
          (splitBuilding G hTree hReg hm apt hapt).basinGenFun (W.vertex n)) := by ring
    rw [W.basinGenFun_vertex_succ n, mul_add, hcomm, ih,
      split_one_sub_X_sq_mul_layerGenFun_of_pos hTree hReg hm hapt W (Nat.succ_pos n),
      ← Polynomial.coe_X, ← Polynomial.coe_mul, ← Polynomial.coe_add]
    congr 1; ext d
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_one, coeff_two_mul_X,
      coeff_sum_C_mul_X_pow_even, coeff_sum_C_mul_X_pow_odd,
      coeff_C_mul_X_pow_nat, coeff_orderPolyS]
    simp only [Finset.mem_Ico]
    rcases d with _ | _ | d
    · simp
    · simp [show (1 : ℕ) ≠ 2 * (n + 1) by omega, show 1 ≤ 2 * (n + 1) by omega]; norm_num
    · rw [Polynomial.coeff_X_mul, coeff_orderPolyS]
      by_cases hle : d + 2 ≤ 2 * (n + 1)
      · by_cases heq : d + 2 = 2 * (n + 1)
        · simp [heq, show ¬ d + 1 ≤ 2 * n by omega]
        · by_cases hev : (d + 2) % 2 = 0
          · have hneg2 : (-1 : ℚ) ^ (d + 2) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
            have hneg1 : (-1 : ℚ) ^ (d + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
            have hp : (d + 2) / 2 = d / 2 + 1 := by omega
            have hdn : d / 2 < n := by omega
            have h3 : d + 1 ≤ 2 * n := by omega
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, ↓reduceIte,
              Nat.add_eq_right, sub_self, hev, hp, le_add_iff_nonneg_left, zero_le,
              Nat.succ_eq_add_one, Order.lt_add_one_iff, Order.add_one_le_iff, hdn,
              add_tsub_cancel_right, zero_add, zero_ne_one, and_true, sub_zero, heq, add_zero, h3,
              hneg1, neg_mul, one_mul, hle, hneg2, pow_succ']
            rw [show (d + 1) / 2 = d / 2 by omega]; ring
          · have hneg2 : (-1 : ℚ) ^ (d + 2) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
            have hneg1 : (-1 : ℚ) ^ (d + 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
            have h3 : (d + 1) / 2 = (d + 2) / 2 := by omega
            have h4 : d + 1 ≤ 2 * n := by omega
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, ↓reduceIte,
              Nat.add_eq_right, sub_self, Nat.succ_eq_add_one, Order.lt_add_one_iff, zero_add,
              heq, add_zero, h4, hneg1, h3, Order.lt_two_iff, zero_le, Nat.add_div_right, one_mul,
              hle, hneg2, neg_mul]
            rw [show (d + 1 + 1) % 2 = 1 by omega, show (d + 1 + 1) / 2 = d / 2 + 1 by omega]
            simp [show d / 2 < n by omega]; ring
      · simp [hle, show ¬ (d + 2) / 2 < n + 1 by omega, show d + 2 ≠ 2 * (n + 1) by omega,
          show ¬ d + 1 ≤ 2 * n by omega]

end SplitGenFun

/-! ### 5. Source discrepancy theorems for Proposition 3, Lemma 3, and Proposition 6 -/

section Discrepancies

/-- Exact polynomial formula printed in `arXiv:2601.08365v1` for the basin numerator of
Proposition `\label{prop: unram gen fun}`, with `m ^ n` instead of `m ^ (n - 1)` in the
penultimate term. -/
noncomputable def sourceProp3PrintedNum (m : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
    (∑ k ∈ Finset.range n,
      Polynomial.C ((m : ℚ) ^ k) * (Polynomial.X ^ (2 * k) + Polynomial.X ^ (2 * k + 1))) +
      Polynomial.C ((m : ℚ) ^ (n + 1)) * (Polynomial.X ^ (2 * n) + Polynomial.X ^ (2 * n + 1)) +
      Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * n + 2)

/-- **Discrepancy 1 (`m = 2, n = 1`)**: the printed Proposition `\label{prop: unram gen fun}`
numerator differs from `orderPolyU 2 1` already at degree `0` (`2 ≠ 1`). -/
theorem discrepancy1_prop3_poly_at_two_one :
    sourceProp3PrintedNum 2 1 ≠ orderPolyU 2 1 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h
  norm_num [sourceProp3PrintedNum, orderPolyU] at hc

/-- **Discrepancy 1 (`m = 2, n = 2`)**: the printed Proposition `\label{prop: unram gen fun}`
numerator differs from `orderPolyU 2 2` at degree `2` (`4 ≠ 2`). -/
theorem discrepancy1_prop3_poly_at_two_two :
    sourceProp3PrintedNum 2 2 ≠ orderPolyU 2 2 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h
  rw [coeff_orderPolyU] at hc
  norm_num [sourceProp3PrintedNum, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow] at hc

/-- **Discrepancy 1 on any `(2 + 1)`-regular tree**: the true basin generating function of
`unramifiedBuilding` at `n = 1` and `n = 2` disagrees with `sourceProp3PrintedNum`. -/
theorem discrepancy1_prop3_building {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (2 + 1)) (o₀ : V)
    (W : (unramifiedBuilding G hTree hReg (by omega : 1 ≤ 2) o₀).WayOut) :
    (1 - PowerSeries.X ^ 2) *
        (unramifiedBuilding G hTree hReg (by omega : 1 ≤ 2) o₀).basinGenFun (W.vertex 1) ≠
        (sourceProp3PrintedNum 2 1 : PowerSeries ℚ) ∧
      (1 - PowerSeries.X ^ 2) *
        (unramifiedBuilding G hTree hReg (by omega : 1 ≤ 2) o₀).basinGenFun (W.vertex 2) ≠
        (sourceProp3PrintedNum 2 2 : PowerSeries ℚ) := by
  refine ⟨fun h ↦ discrepancy1_prop3_poly_at_two_one ?_,
    fun h ↦ discrepancy1_prop3_poly_at_two_two ?_⟩
  · rw [unramified_one_sub_X_sq_mul_basinGenFun] at h
    exact (Polynomial.coe_injective ℚ h).symm
  · rw [unramified_one_sub_X_sq_mul_basinGenFun] at h
    exact (Polynomial.coe_injective ℚ h).symm

/-- Exact layer walk coefficient formula printed in Lemma `\label{L: coeffs split}` of
`arXiv:2601.08365v1`, with `m ^ (d / 2 - 1)` for even `d < 2 * n` and `ℓ * (m - 1) * m ^ (n - 1)`
for `d = 2 * n + ℓ`. -/
def sourceLemma3PrintedCoeff (m n d : ℕ) : ℕ :=
  if d < 2 * n ∧ d % 2 = 1 then 0
  else if d < 2 * n then m ^ (d / 2 - 1)
  else (d - 2 * n) * (m - 1) * m ^ (n - 1)

/-- **Discrepancy 2 (Lemma 3)**: on any `(2 + 1)`-regular tree, any vertex `v` of height `2` in
`splitBuilding` violates `sourceLemma3PrintedCoeff 2 2` at both `d = 2` (`2 ≠ 1`) and `d = 4`
(`2 ≠ 0`). -/
theorem discrepancy2_lemma3_building {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (2 + 1)) (apt : ℤ → V)
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) {v : V}
    (hv : (splitBuilding G hTree hReg le_rfl apt hapt).height v = 2) :
    (splitBuilding G hTree hReg le_rfl apt hapt).layerWalkCoeff 2 v ≠
        sourceLemma3PrintedCoeff 2 2 2 ∧
      (splitBuilding G hTree hReg le_rfl apt hapt).layerWalkCoeff 4 v ≠
        sourceLemma3PrintedCoeff 2 2 4 := by
  have hh : 1 ≤ (splitBuilding G hTree hReg le_rfl apt hapt).height v := by omega
  simp [split_layerWalkCoeff hTree hReg le_rfl hapt hh, sourceLemma3PrintedCoeff, hv]

/-- Exact polynomial numerator printed for $(1 - X)^2 \zeta_{\mathcal{O}_n}(X)$ in Proposition 6
of `arXiv:2601.08365v1`. -/
noncomputable def sourceProp6PrintedLayerNum (m n : ℕ) : Polynomial ℚ :=
  1 - 2 * Polynomial.X +
    (∑ k ∈ Finset.Ico 1 n,
      Polynomial.C ((m : ℚ) ^ (k - 1) * ((m : ℚ) - 1)) * Polynomial.X ^ (2 * k)) -
    (∑ k ∈ Finset.Ico 1 n, Polynomial.C (2 : ℚ) * Polynomial.X ^ (2 * k + 1)) +
    Polynomial.C ((m : ℚ) ^ n) * Polynomial.X ^ (2 * n)

/-- **Discrepancy 2 (Prop 6 layer)**: on any `(2 + 1)`-regular tree, `(1 - X)^2 * layerGenFun` at
`m = 2, n = 2` disagrees with `sourceProp6PrintedLayerNum 2 2` (for example at degree `2`:
`3 ≠ 1`, and at degree `3`: `-4 ≠ -2`). -/
theorem discrepancy2_prop6_layer_building {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (2 + 1)) (apt : ℤ → V)
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs)
    (W : (splitBuilding G hTree hReg le_rfl apt hapt).WayOut) :
    (1 - PowerSeries.X) ^ 2 *
        (splitBuilding G hTree hReg le_rfl apt hapt).layerGenFun (W.vertex 2) ≠
      (sourceProp6PrintedLayerNum 2 2 : PowerSeries ℚ) := by
  rw [split_one_sub_X_sq_mul_layerGenFun_of_pos hTree hReg le_rfl hapt W (by omega)]
  intro h
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) (Polynomial.coe_injective ℚ h)
  simp only [sourceProp6PrintedLayerNum, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, coeff_two_mul_X, coeff_sum_C_mul_X_pow_even,
    coeff_sum_C_mul_X_pow_odd, coeff_C_mul_X_pow_nat] at hc
  norm_num [Finset.mem_Ico] at hc

/-- Exact polynomial formula printed for the basin numerator of Proposition 6 in
`arXiv:2601.08365v1`, ending in `m ^ n * (X ^ n - X ^ (n + 1))`. -/
noncomputable def sourceProp6PrintedBasinNum (m n : ℕ) : Polynomial ℚ :=
  (∑ k ∈ Finset.range n,
    Polynomial.C ((m : ℚ) ^ k) * (Polynomial.X ^ (2 * k) - Polynomial.X ^ (2 * k + 1))) +
    Polynomial.C ((m : ℚ) ^ n) * (Polynomial.X ^ n - Polynomial.X ^ (n + 1))

/-- **Discrepancy 2 (Prop 6 basin)**: on any `(2 + 1)`-regular tree, `(1 - X)^2 * basinGenFun` at
`m = 2, n = 2` disagrees with `sourceProp6PrintedBasinNum 2 2` (degree `4` coefficient:
`4 ≠ 0`). -/
theorem discrepancy2_prop6_basin_building {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (2 + 1)) (apt : ℤ → V)
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs)
    (W : (splitBuilding G hTree hReg le_rfl apt hapt).WayOut) :
    (1 - PowerSeries.X) ^ 2 *
        (splitBuilding G hTree hReg le_rfl apt hapt).basinGenFun (W.vertex 2) ≠
      (sourceProp6PrintedBasinNum 2 2 : PowerSeries ℚ) := by
  rw [split_one_sub_X_sq_mul_basinGenFun hTree hReg le_rfl hapt W 2]
  intro h
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 4) (Polynomial.coe_injective ℚ h)
  rw [coeff_orderPolyS] at hc
  have hdeg : (sourceProp6PrintedBasinNum 2 2).coeff 4 = 0 := by
    simp only [sourceProp6PrintedBasinNum, Nat.cast_ofNat, map_pow, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      pow_zero, mul_zero, mul_one, pow_one, zero_add, one_mul, Nat.reduceAdd,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, OfNat.ofNat_ne_zero,
      ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.reduceEqDiff, add_zero,
      Polynomial.coeff_X, OfNat.one_ne_ofNat, Nat.succ_ne_self, sub_self]
    rw [← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    norm_num
  rw [hdeg] at hc; norm_num at hc

end Discrepancies

end Papers.arxiv_2601_08365
