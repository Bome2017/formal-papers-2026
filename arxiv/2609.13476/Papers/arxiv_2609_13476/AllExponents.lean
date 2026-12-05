module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyar Afrasyab, "Edge-addition monotonicity
   of positive p-energy fails for every p >= 1", arXiv:2609.13476,
   https://arxiv.org/abs/2609.13476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13476.LowExponentPair
public import Papers.arxiv_2609_13476.QuotientLimit

import Mathlib.Data.Set.Finite.Basic

/-!
# Disproof of Positive $p$-Energy Monotonicity for Every $p \ge 1$ (Theorem 1 and Corollary 1)

This module combines the quotient perturbation limit (`lem:limit`), the noninteger and integer
spectral endpoint negativity theorems (`PathSpectralSigns`), and the $10$-vertex low-exponent
counterexample pair on $[1, 2]$ (`LowExponentPair`) to prove Theorem 1 (`thm:main`) and
Corollary 1 (`cor:allp`) of Koyar Afrasyab, *"Edge-addition monotonicity of positive $p$-energy
fails for every $p \ge 1$"* (`arXiv:2609.13476`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_13476.tendsto_posEnergy_generalChainGraph_sub_of_eigenvalues`:
  quotient perturbation limit assuming nonvanishing Hermitian eigenvalues of `limitQuotient k c`.
- `Papers.arxiv_2609_13476.tendsto_posEnergy_chainGraph_sub_mul`:
  subsequence specialization along multiples `m * b` with `d = m * a`.
- `Papers.arxiv_2609_13476.exists_chainGraph_counterexample_of_two_lt_not_int`:
  asymptotic chain-graph counterexamples for every noninteger `p > 2`.
- `Papers.arxiv_2609_13476.exists_chainGraph_counterexample_of_three_le_nat`:
  asymptotic chain-graph counterexamples for every integer `p_int ≥ 3`.
- `Papers.arxiv_2609_13476.exists_chainGraph_counterexample_of_two_lt`:
  unified chain-graph counterexample family for every real `p > 2`.
- `Papers.arxiv_2609_13476.exists_infinite_counterexample_of_two_lt`:
  **Theorem 1 (`thm:main`)**: for every real `p > 2`, an infinite strictly increasing sequence of
  connected simple graphs `G i` on `Fin (N i)` and nonedges `u i, v i` such that adding `u i, v i`
  strictly decreases positive $p$-energy.
- `Papers.arxiv_2609_13476.infinite_card_counterexample_of_two_lt`:
  infinitude of the set of vertex counts admitting a connected counterexample for `p > 2`.
- `Papers.arxiv_2609_13476.exists_counterexample_of_one_le`:
  **Corollary 1 (`cor:allp`)**: for every real `p ≥ 1`, existence of a connected counterexample.
- `Papers.arxiv_2609_13476.not_monotone_posEnergy_of_one_le`:
  explicit negation of edge-addition monotonicity of positive $p$-energy for every `p ≥ 1`.

## Source correspondence

Corresponds to `arXiv:2609.13476` (`main.tex`):
- Section 1, Theorem 1 (, lines 54–59):
  `exists_infinite_counterexample_of_two_lt`, `infinite_card_counterexample_of_two_lt`.
- Section 1, Corollary 1 (, lines 61–67):
  `exists_counterexample_of_one_le`, `not_monotone_posEnergy_of_one_le`.
- Sections 3–4 (`main.tex`, lines 241–370):
  - Section 3 (`lines 241–315`): `tendsto_posEnergy_chainGraph_sub_mul`,
    `exists_chainGraph_counterexample_of_two_lt_not_int`.
  - Section 4 (`lines 316–370`): `exists_chainGraph_counterexample_of_three_le_nat`,
    `exists_chainGraph_counterexample_of_two_lt`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2609_13476

/-! ### 1. Quotient Limit Variants along Rational Subsequences -/

section SubsequenceLimit

/-- Quotient perturbation limit (`lem:limit`) stated directly in terms of nonvanishing Hermitian
eigenvalues of `limitQuotient k c`. -/
theorem tendsto_posEnergy_generalChainGraph_sub_of_eigenvalues {k : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ}
    {R : (n : ℕ) → Fin (k - 1) → Fin n → Fin n → Prop}
    (hR : ∀ᶠ n : ℕ in atTop, ∀ s : Fin (k - 1), IsRegularBipartiteRel (d n) (R n s))
    {c p : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds c))
    (hQ : ∀ j : Fin k, (isHermitian_limitQuotient k c).eigenvalues j ≠ 0) (hp : 2 < p) :
    Tendsto (fun n : ℕ ↦
      (posEnergy (generalChainGraphOne n k (R n)) p -
        posEnergy (generalChainGraphZero n k (R n)) p) / (n : ℝ) ^ (p - 2))
      atTop
      (nhds (2 * p * posSpectralPower (isHermitian_limitQuotient k c) (p - 3)
        ⟨0, by omega⟩ ⟨k - 1, by omega⟩)) :=
  tendsto_posEnergy_generalChainGraph_sub hk hR hc hd
    ((eigenvalues_limitQuotient_ne_zero_iff k c).mp hQ) hp

private lemma tendsto_div_mul_div_self (a b : ℕ) (hb : 1 ≤ b) :
    Tendsto (fun n : ℕ ↦ (((n / b) * a : ℕ) : ℝ) / (n : ℝ)) atTop
      (nhds ((a : ℝ) / (b : ℝ))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hupper : ∀ᶠ n : ℕ in atTop, (((n / b) * a : ℕ) : ℝ) / (n : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : ((n / b : ℕ) : ℝ) * (b : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n b
    rw [div_le_div_iff₀ hn_pos hb_pos]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg a]
  have hlower : ∀ᶠ n : ℕ in atTop,
      (a : ℝ) / (b : ℝ) - (a : ℝ) / (n : ℝ) ≤ (((n / b) * a : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : n < (n / b + 1) * b := by
      have hdiv := Nat.div_add_mod n b
      have hmod : n % b < b := Nat.mod_lt n hb
      nlinarith
    have hlt_real : (n : ℝ) ≤ (((n / b : ℕ) : ℝ) + 1) * (b : ℝ) := by
      exact_mod_cast hlt.le
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hb_pos hn_pos]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg a]
  have ht_lo : Tendsto (fun n : ℕ ↦ (a : ℝ) / (b : ℝ) - (a : ℝ) / (n : ℝ)) atTop
      (nhds ((a : ℝ) / (b : ℝ))) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo tendsto_const_nhds hlower hupper

/-- Quotient perturbation limit (`lem:limit`) specialized along multiples `n = m * b` with
degree `d = m * a` for a rational ratio `a / b ∈ (0, 1]`. -/
theorem tendsto_posEnergy_chainGraph_sub_mul {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : a ≤ b)
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k ((a : ℝ) / (b : ℝ)) j ≠ 0)
    {p : ℝ} (hp : 2 < p) :
    Tendsto (fun m : ℕ ↦
      (posEnergy (chainGraphOne (m * b) (m * a) k) p -
        posEnergy (chainGraphZero (m * b) (m * a) k) p) /
        ((m * b : ℕ) : ℝ) ^ (p - 2))
      atTop
      (nhds (2 * p * posSpectralPower (isHermitian_limitQuotient k ((a : ℝ) / (b : ℝ))) (p - 3)
        ⟨0, by omega⟩ ⟨k - 1, by omega⟩)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hc : (a : ℝ) / (b : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos (by exact_mod_cast ha) hb_pos,
      (div_le_one hb_pos).mpr (by exact_mod_cast hab)⟩
  let d : ℕ → ℕ := fun n ↦ (n / b) * a
  have hd : Tendsto (fun n ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds ((a : ℝ) / (b : ℝ))) :=
    tendsto_div_mul_div_self a b hb
  have hd_le : ∀ᶠ n : ℕ in atTop, d n ≤ n :=
    Filter.Eventually.of_forall fun n ↦
      (Nat.mul_le_mul_left (n / b) hab).trans (Nat.div_mul_le_self n b)
  have hmul : Tendsto (fun m : ℕ ↦ m * b) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m hb)⟩
  have hlim := (tendsto_posEnergy_chainGraph_sub hk hc hd hd_le hQ hp).comp hmul
  simpa [Function.comp_def, d, Nat.mul_div_cancel _ hb] using hlim

end SubsequenceLimit

/-! ### 2. Chain-Graph Counterexamples for $p > 2$ -/

section HighExponents

private lemma rat_pos_lt_one_decompose {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    1 ≤ q.num.natAbs ∧ 1 ≤ q.den ∧ q.num.natAbs < q.den ∧
      ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) = (q : ℝ) := by
  have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq0
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have ha : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
  have hb : 1 ≤ q.den := q.pos
  have heq : ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) = (q : ℝ) := by
    rw [Rat.cast_def, ← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have hlt : q.num.natAbs < q.den := by
    have hb_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hb
    rw [← heq, div_lt_one hb_pos] at hq1
    exact_mod_cast hq1
  exact ⟨ha, hb, hlt, heq⟩

private lemma exists_threshold_chainGraph_lt {k a b : ℕ} {p : ℝ} (hk : 2 ≤ k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : a < b) (hp : 2 < p)
    (hQ : ∀ j : Fin k, limitQuotientEigenvalue k ((a : ℝ) / (b : ℝ)) j ≠ 0)
    (hneg : posSpectralPower (isHermitian_limitQuotient k ((a : ℝ) / (b : ℝ))) (p - 3)
      ⟨0, by omega⟩ ⟨k - 1, by omega⟩ < 0) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M,
      (chainGraphZero (m * b) (m * a) k).Connected ∧
        (chainU : ChainVertex k (m * b)) ≠ chainV ∧
        ¬ (chainGraphZero (m * b) (m * a) k).Adj chainU chainV ∧
        posEnergy (chainGraphOne (m * b) (m * a) k) p <
          posEnergy (chainGraphZero (m * b) (m * a) k) p := by
  have hlim := tendsto_posEnergy_chainGraph_sub_mul hk ha hb hab.le hQ hp
  have hL_neg : 2 * p * posSpectralPower (isHermitian_limitQuotient k ((a : ℝ) / (b : ℝ)))
      (p - 3) ⟨0, by omega⟩ ⟨k - 1, by omega⟩ < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hneg
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hL_neg))
  refine ⟨max M₀ 1, le_max_right _ _, fun m hm ↦ ?_⟩
  have hm_pos : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hdiv_lt := hM₀ m (le_trans (le_max_left _ _) hm)
  have hden_pos : (0 : ℝ) < ((m * b : ℕ) : ℝ) ^ (p - 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.mul_pos hm_pos hb) _
  have hdiff_neg : posEnergy (chainGraphOne (m * b) (m * a) k) p -
      posEnergy (chainGraphZero (m * b) (m * a) k) p < 0 :=
    (div_neg_iff.mp hdiv_lt).elim (fun h ↦ absurd h.2 hden_pos.not_gt) (fun h ↦ h.1)
  exact ⟨connected_chainGraphZero (by omega) (Nat.mul_pos hm_pos hb) (Nat.mul_pos hm_pos ha),
    chainU_ne_chainV, not_adj_chainGraphZero_chainU_chainV (m * b) (m * a) k,
    sub_lt_zero.mp hdiff_neg⟩

/-- **Noninteger high-exponent chain counterexamples**: for every noninteger `p > 2`, taking
`k = ⌊p⌋₊` and a rational `a / b` below `1 / (2 * cos (π / (k + 1)))` yields infinitely many
connected chain counterexamples `(chainGraphZero (m * b) (m * a) k, chainGraphOne ...)`. -/
theorem exists_chainGraph_counterexample_of_two_lt_not_int {p : ℝ} (hp : 2 < p)
    (hnotint : ∀ z : ℤ, p ≠ (z : ℝ)) :
    ∃ (k a b M : ℕ), 2 ≤ k ∧ 1 ≤ a ∧ 1 ≤ b ∧ a < b ∧ 1 ≤ M ∧ ∀ m ≥ M,
      (chainGraphZero (m * b) (m * a) k).Connected ∧
        (chainU : ChainVertex k (m * b)) ≠ chainV ∧
        ¬ (chainGraphZero (m * b) (m * a) k).Adj chainU chainV ∧
        posEnergy (chainGraphOne (m * b) (m * a) k) p <
          posEnergy (chainGraphZero (m * b) (m * a) k) p := by
  have hk : 2 ≤ ⌊p⌋₊ := Nat.le_floor (by norm_num; linarith)
  obtain ⟨q, hq0, hq_thr, hq1⟩ := exists_rat_nonint_threshold hk
  obtain ⟨ha, hb, hab, heq⟩ := rat_pos_lt_one_decompose hq0 hq1
  have hQ_herm := eigenvalues_limitQuotient_ne_zero_of_lt_threshold hk
    (heq ▸ hq0) (heq ▸ hq_thr)
  have hQ : ∀ j : Fin ⌊p⌋₊,
      limitQuotientEigenvalue ⌊p⌋₊ ((q.num.natAbs : ℝ) / (q.den : ℝ)) j ≠ 0 :=
    (eigenvalues_limitQuotient_ne_zero_iff ⌊p⌋₊ _).mp hQ_herm
  have hneg := posSpectralPower_limitQuotient_end_neg_of_not_int hp hnotint
    (heq ▸ hq0) (heq ▸ hq_thr)
  obtain ⟨M, hM, hprop⟩ := exists_threshold_chainGraph_lt hk ha hb hab hp hQ hneg
  exact ⟨⌊p⌋₊, q.num.natAbs, q.den, M, hk, ha, hb, hab, hM, hprop⟩

/-- **Integer high-exponent chain counterexamples**: for every integer `p_int ≥ 3`, taking
`k = p_int` and a rational `a / b ∈ (0, 1)` between the first and second spectral thresholds
yields infinitely many connected chain counterexamples. -/
theorem exists_chainGraph_counterexample_of_three_le_nat {p_int : ℕ} (hp_int : 3 ≤ p_int) :
    ∃ (a b M : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ a < b ∧ 1 ≤ M ∧ ∀ m ≥ M,
      (chainGraphZero (m * b) (m * a) p_int).Connected ∧
        (chainU : ChainVertex p_int (m * b)) ≠ chainV ∧
        ¬ (chainGraphZero (m * b) (m * a) p_int).Adj chainU chainV ∧
        posEnergy (chainGraphOne (m * b) (m * a) p_int) (p_int : ℝ) <
          posEnergy (chainGraphZero (m * b) (m * a) p_int) (p_int : ℝ) := by
  obtain ⟨q, hq0, hq1, hq_thr1, hq_thr2⟩ := exists_rat_int_threshold hp_int
  obtain ⟨ha, hb, hab, heq⟩ := rat_pos_lt_one_decompose hq0 hq1
  have hQ_herm := eigenvalues_limitQuotient_ne_zero_of_int_threshold hp_int
    (heq ▸ hq0) (heq ▸ hq_thr1) (heq ▸ hq_thr2)
  have hQ : ∀ j : Fin p_int,
      limitQuotientEigenvalue p_int ((q.num.natAbs : ℝ) / (q.den : ℝ)) j ≠ 0 :=
    (eigenvalues_limitQuotient_ne_zero_iff p_int _).mp hQ_herm
  have hneg := posSpectralPower_limitQuotient_end_neg_of_int hp_int
    (heq ▸ hq0) (heq ▸ hq_thr1) (heq ▸ hq_thr2)
  have hp_real : (2 : ℝ) < (p_int : ℝ) := by exact_mod_cast (by omega : 2 < p_int)
  obtain ⟨M, hM, hprop⟩ := exists_threshold_chainGraph_lt (by omega : 2 ≤ p_int) ha hb hab
    hp_real hQ hneg
  exact ⟨q.num.natAbs, q.den, M, ha, hb, hab, hM, hprop⟩

/-- **Unified chain-graph counterexamples for all `p > 2`**: combines the integer (`p ≥ 3`) and
noninteger (`p > 2`) cases. -/
theorem exists_chainGraph_counterexample_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ (k a b M : ℕ), 2 ≤ k ∧ 1 ≤ a ∧ 1 ≤ b ∧ a < b ∧ 1 ≤ M ∧ ∀ m ≥ M,
      (chainGraphZero (m * b) (m * a) k).Connected ∧
        (chainU : ChainVertex k (m * b)) ≠ chainV ∧
        ¬ (chainGraphZero (m * b) (m * a) k).Adj chainU chainV ∧
        posEnergy (chainGraphOne (m * b) (m * a) k) p <
          posEnergy (chainGraphZero (m * b) (m * a) k) p := by
  by_cases hint : ∃ z : ℤ, p = (z : ℝ)
  · obtain ⟨z, rfl⟩ := hint
    have hz3 : (3 : ℤ) ≤ z := by
      have hz2 : (2 : ℤ) < z := by exact_mod_cast hp
      omega
    let p_int : ℕ := z.toNat
    have hp_cast : (p_int : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hp_int : 3 ≤ p_int := by omega
    obtain ⟨a, b, M, ha, hb, hab, hM, hprop⟩ :=
      exists_chainGraph_counterexample_of_three_le_nat hp_int
    refine ⟨p_int, a, b, M, by omega, ha, hb, hab, hM, fun m hm ↦ ?_⟩
    simpa [hp_cast] using hprop m hm
  · push Not at hint
    exact exists_chainGraph_counterexample_of_two_lt_not_int hp hint

end HighExponents

/-! ### 3. Theorem 1 (`thm:main`) and Corollary 1 (`cor:allp`) on `Fin n` -/

section MainResults

private lemma reindex_chainGraph_counterexample {k n N : ℕ}
    (hcard : Fintype.card (ChainVertex k n) = N)
    {H : SimpleGraph (ChainVertex k n)} {p : ℝ} (hconn : H.Connected)
    (hne : (chainU : ChainVertex k n) ≠ chainV) (hnotadj : ¬ H.Adj chainU chainV)
    (hlt : posEnergy (H ⊔ SimpleGraph.fromEdgeSet {s(chainU, chainV)}) p < posEnergy H p) :
    ∃ (G : SimpleGraph (Fin N)) (u v : Fin N),
      G.Connected ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        posEnergy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) p < posEnergy G p := by
  let e : ChainVertex k n ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin N) := H.map e.toEmbedding
  let u : Fin N := e chainU
  let v : Fin N := e chainV
  have hG_adj : ∀ x y : ChainVertex k n, G.Adj (e x) (e y) ↔ H.Adj x y := fun x y ↦ by
    change (H.map e.toEmbedding).Adj (e x) (e y) ↔ H.Adj x y
    rw [SimpleGraph.map_adj]
    exact ⟨fun ⟨x', y', hadj, hx', hy'⟩ ↦ e.injective hx' ▸ e.injective hy' ▸ hadj,
      fun hadj ↦ ⟨x, y, hadj, rfl, rfl⟩⟩
  let eIso0 : H ≃g G := { toEquiv := e, map_rel_iff' := hG_adj _ _ }
  let eIso1 : (H ⊔ SimpleGraph.fromEdgeSet {s(chainU, chainV)}) ≃g
      (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff, ne_eq, hG_adj, u, v, e.injective.eq_iff] }
  have hG_conn : G.Connected := eIso0.connected_iff.mp hconn
  have huv_ne : u ≠ v := e.injective.ne hne
  have huv_notadj : ¬ G.Adj u v := fun hadj ↦ hnotadj ((hG_adj chainU chainV).mp hadj)
  have hG_lt : posEnergy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) p < posEnergy G p := by
    rw [← posEnergy_iso eIso0 p, ← posEnergy_iso eIso1 p]; exact hlt
  exact ⟨G, u, v, hG_conn, huv_ne, huv_notadj, hG_lt⟩

private lemma reindex_generalChainGraph_counterexample {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {p : ℝ}
    (hlt : posEnergy (chainGraphOne n d k) p < posEnergy (chainGraphZero n d k) p) :
    ∃ (G : SimpleGraph (Fin (k * n + 2))) (u v : Fin (k * n + 2)),
      G.Connected ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        posEnergy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) p < posEnergy G p := by
  let R : Fin (k - 1) → Fin n → Fin n → Prop := fun _ ↦ circulantBipartiteRel n d
  have hR : ∀ s : Fin (k - 1), IsRegularBipartiteRel d (R s) :=
    fun _ ↦ isRegularBipartiteRel_circulantBipartiteRel_of_le hn hdn
  let H : SimpleGraph (ChainVertex k n) := generalChainGraphZero n k R
  have hconn : H.Connected := connected_generalChainGraphZero hk hn hd1 hR
  have hnotadj : ¬ H.Adj chainU chainV := not_adj_generalChainGraphZero_chainU_chainV n k R
  have hlt_gen : posEnergy (H ⊔ SimpleGraph.fromEdgeSet {s(chainU, chainV)}) p <
      posEnergy H p := by
    rw [← generalChainGraphOne_def]
    have hdiff_gen := posEnergy_generalChainGraphOne_sub_generalChainGraphZero hk hn hR p
    have hdiff_circ := posEnergy_chainGraphOne_sub_chainGraphZero_of_le (d := d) hk hn hdn p
    linarith
  exact reindex_chainGraph_counterexample (card_chainVertex k n) hconn chainU_ne_chainV hnotadj
    hlt_gen

/-- **Theorem 1 (`thm:main`)**: for every real `p > 2`, there exists a strictly increasing
sequence of vertex counts `N i`, connected simple graphs `G i` on `Fin (N i)`, and nonedges
`u i, v i` such that
`posEnergy (G i ⊔ SimpleGraph.fromEdgeSet {s(u i, v i)}) p < posEnergy (G i) p`. -/
theorem exists_infinite_counterexample_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i))) (u v : ∀ i, Fin (N i)),
      StrictMono N ∧ ∀ i, (G i).Connected ∧ u i ≠ v i ∧ ¬ (G i).Adj (u i) (v i) ∧
        posEnergy (G i ⊔ SimpleGraph.fromEdgeSet {s(u i, v i)}) p < posEnergy (G i) p := by
  obtain ⟨k, a, b, M, hk, ha, hb, hab, hM, hchain⟩ :=
    exists_chainGraph_counterexample_of_two_lt hp
  let N : ℕ → ℕ := fun i ↦ k * ((M + i) * b) + 2
  have hmono : StrictMono N := fun i j hij ↦ by
    dsimp [N]
    have h1 : M + i < M + j := by omega
    have h2 : (M + i) * b < (M + j) * b := Nat.mul_lt_mul_of_pos_right h1 hb
    nlinarith
  have hstep : ∀ i : ℕ, ∃ (G : SimpleGraph (Fin (N i))) (u v : Fin (N i)),
      G.Connected ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        posEnergy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) p < posEnergy G p := fun i ↦ by
    obtain ⟨_, _, _, hlt⟩ := hchain (M + i) (Nat.le_add_right M i)
    exact reindex_generalChainGraph_counterexample (by omega)
      (Nat.mul_pos (by omega) hb) (Nat.mul_pos (by omega) ha)
      (Nat.mul_le_mul_left (M + i) hab.le) hlt
  choose G u v hprop using hstep
  exact ⟨N, G, u, v, hmono, hprop⟩

/-- For every real `p > 2`, infinitely many graph orders `n : ℕ` admit a connected simple graph
`G` on `Fin n` and a nonedge `u, v` whose addition strictly decreases `posEnergy · p`. -/
theorem infinite_card_counterexample_of_two_lt {p : ℝ} (hp : 2 < p) :
    {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (u v : Fin n),
      G.Connected ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        posEnergy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) p < posEnergy G p}.Infinite := by
  obtain ⟨N, G, u, v, hmono, hprop⟩ := exists_infinite_counterexample_of_two_lt hp
  exact Set.infinite_of_injective_forall_mem hmono.injective fun i ↦ ⟨G i, u i, v i, hprop i⟩

/-- **Corollary 1 (`cor:allp`)**: for every real exponent `p ≥ 1`, there exists a connected simple
graph `G` on `Fin n` and a nonedge `u, v` such that adding the edge `s(u, v)` strictly decreases
`posEnergy · p`. -/
theorem exists_counterexample_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n),
      G.Connected ∧ u ≠ v ∧ ¬ G.Adj u v ∧
        posEnergy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) p < posEnergy G p := by
  by_cases hp2 : p ≤ 2
  · obtain ⟨G, u, v, hprop⟩ := reindex_generalChainGraph_counterexample
      (k := 2) (n := 4) (d := 4) (by omega) (by omega) (by omega) le_rfl
      (posEnergy_tenGraphOne_lt_of_one_le_le_two hp hp2)
    exact ⟨10, G, u, v, hprop⟩
  · obtain ⟨N, G, u, v, _, hprop⟩ := exists_infinite_counterexample_of_two_lt (lt_of_not_ge hp2)
    exact ⟨N 0, G 0, u 0, v 0, hprop 0⟩

/-- Explicit nonmonotonicity statement: for every real `p ≥ 1`, edge-addition monotonicity of
positive $p$-energy fails. -/
theorem not_monotone_posEnergy_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n),
      G.Connected → u ≠ v → ¬ G.Adj u v →
        posEnergy G p ≤ posEnergy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) p := by
  intro hmono
  obtain ⟨n, G, u, v, hconn, hne, hnotadj, hlt⟩ := exists_counterexample_of_one_le hp
  exact hlt.not_ge (hmono n G u v hconn hne hnotadj)

end MainResults

end Papers.arxiv_2609_13476
