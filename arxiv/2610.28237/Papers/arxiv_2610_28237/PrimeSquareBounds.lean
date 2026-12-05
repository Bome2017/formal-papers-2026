module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Hui Yan, Ya-Ting Xu, "A necessary
   condition for a Romanoff type theorem", arXiv:2610.28237, https://arxiv.org/abs/2610.28237.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RomanoffSumset.Basic
public import Papers.arxiv_2610_28237.LocalSieve

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sieve Counting Bounds for Ordinary Integers and Prime-Square Pairs

Establishes the asymptotic sieve estimates modulo $Q = \prod_{q \in \mathcal{F}} q$ for a fixed
nonempty finite set $\mathcal{F}$ of odd primes:

* `Nat.sieve_ordinary_count_le` and `Nat.sieve_ordinary_count_bound`: the periodic upper bound
  $|\{1 \le n \le X : T(n) \ge H / 2\}| \le 4 X / H + O_{\mathcal{F}}(1)$.
* `Nat.sieve_prime_pair_count_bound`: using the fixed-modulus prime number theorem in arithmetic
  progressions `Nat.tendsto_primeCountingMod_div_primeCounting_floor` and `Nat.sieve_unit_bound`,
  proves $|\{(p, q) : p, q \le \sqrt{X}\text{ prime},\; T(p^2 + q^2) < H / 2\}| \le
  (10 / H + o_{\mathcal{F}}(1)) \pi(\lfloor \sqrt{X} \rfloor_+)^2$.

## Main declarations

- `Nat.sieve_ordinary_count_le`, `Nat.sieve_ordinary_count_bound`.
- `Nat.sieve_prime_pair_count_bound`.

## Source correspondence

- `romanoff_necessity_final_noAI.tex`:
  - `\label{lem:primes}` (`\eqref{eq:ordinary-count}`): `Nat.sieve_ordinary_count_bound`
    (with explicit all-$X$ form `Nat.sieve_ordinary_count_le`).
  - `\label{lem:primes}` (`\eqref{eq:prime-count}`): `Nat.sieve_prime_pair_count_bound`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

/-! ### 1. Ordinary-Integer Sieve Bound (`\eqref{eq:ordinary-count}`) -/

/-- Explicit integer-sieve count bound on $[1, \lfloor X \rfloor_+]$: for every nonempty finite
set $\mathcal{F}$ of odd primes and every real $X \ge 0$,
$|\{1 \le n \le \lfloor X \rfloor_+ : T_{\mathcal{F}}(n) \ge H(\mathcal{F}) / 2\}| \le
4 X / H(\mathcal{F}) + 4 Q(\mathcal{F}) / H(\mathcal{F})$. -/
theorem sieve_ordinary_count_le (F : Finset ℕ) (hF_ne : F.Nonempty)
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) {X : ℝ} (hX : 0 ≤ X) :
    (((Finset.Icc 1 ⌊X⌋₊).filter
        (fun n ↦ sieveRecipSum F / 2 ≤ sieveDeviation F n)).card : ℝ) ≤
      4 * X / sieveRecipSum F + 4 * (sieveModulus F : ℝ) / sieveRecipSum F := by
  classical
  let Q : ℕ := sieveModulus F
  let H : ℝ := sieveRecipSum F
  let N : ℕ := ⌊X⌋₊
  let A : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ H / 2 ≤ sieveDeviation F n)
  let B : Finset ℕ := (Finset.Icc 1 Q).filter (fun n ↦ H / 2 ≤ sieveDeviation F n)
  have hQ_pos : 0 < Q := sieveModulus_pos fun q hq ↦ (hF_pr q hq).1.pos
  have hH_pos : 0 < H := sieveRecipSum_pos hF_ne fun q hq ↦ (hF_pr q hq).1.pos
  let f : ℕ → ℕ × ℕ := fun n ↦ ((n - 1) / Q, (n - 1) % Q + 1)
  have hsub : A.image f ⊆ Finset.range (N / Q + 1) ×ˢ B := by
    intro kr hkr
    rcases Finset.mem_image.mp hkr with ⟨n, hn, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨hnI, hT⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
    have hk_lt : (n - 1) / Q < N / Q + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le n 1 |>.trans hnN))
    have hr_lt : (n - 1) % Q < Q := Nat.mod_lt (n - 1) hQ_pos
    have hmod : n ≡ (n - 1) % Q + 1 [MOD Q] := by
      have hdiv : n = Q * ((n - 1) / Q) + ((n - 1) % Q + 1) := by
        have h1 : Q * ((n - 1) / Q) + (n - 1) % Q = n - 1 := Nat.div_add_mod (n - 1) Q
        omega
      rw [Nat.ModEq]
      conv_lhs => rw [hdiv]
      rw [Nat.mul_add_mod]
    have hT_r : H / 2 ≤ sieveDeviation F ((n - 1) % Q + 1) := by
      rwa [← sieveDeviation_eq_of_modEq F hmod]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hr_lt⟩, hT_r⟩⟩
  have hinj : Set.InjOn f A := by
    intro m hm n hn hmn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hq : (m - 1) / Q = (n - 1) / Q := congr_arg Prod.fst hmn
    have hr : (m - 1) % Q + 1 = (n - 1) % Q + 1 := congr_arg Prod.snd hmn
    have hrmod : (m - 1) % Q = (n - 1) % Q := by omega
    have hsub1 : m - 1 = n - 1 := by
      calc m - 1 = Q * ((m - 1) / Q) + (m - 1) % Q := (Nat.div_add_mod (m - 1) Q).symm
        _ = Q * ((n - 1) / Q) + (n - 1) % Q := by rw [hq, hrmod]
        _ = n - 1 := Nat.div_add_mod (n - 1) Q
    omega
  have hcard_le : A.card ≤ (N / Q + 1) * B.card := by
    calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N / Q + 1) ×ˢ B).card := Finset.card_le_card hsub
      _ = (N / Q + 1) * B.card := by rw [Finset.card_product, Finset.card_range]
  have hdiv_le : ((N / Q : ℕ) : ℝ) ≤ X / (Q : ℝ) := by
    have h1 : ((N / Q : ℕ) : ℝ) * (Q : ℝ) ≤ X := by
      have hnat : (N / Q) * Q ≤ N := Nat.div_mul_le_self N Q
      exact (by exact_mod_cast hnat : ((N / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (N : ℝ)).trans
        (Nat.floor_le hX)
    exact (le_div_iff₀ (by positivity)).mpr h1
  have hB_le : (B.card : ℝ) ≤ 4 * (Q : ℝ) / H := sieve_integer_bound F hF_ne hF_pr
  have hXQ_nn : 0 ≤ X / (Q : ℝ) := div_nonneg hX (Nat.cast_nonneg Q)
  calc (A.card : ℝ) ≤ (((N / Q + 1 : ℕ) : ℝ)) * (B.card : ℝ) := by exact_mod_cast hcard_le
    _ = ((N / Q : ℕ) : ℝ) * (B.card : ℝ) + (B.card : ℝ) := by push_cast; ring
    _ ≤ (X / (Q : ℝ)) * (4 * (Q : ℝ) / H) + 4 * (Q : ℝ) / H :=
        _root_.add_le_add (mul_le_mul hdiv_le hB_le (Nat.cast_nonneg _) hXQ_nn) hB_le
    _ = 4 * X / H + 4 * (Q : ℝ) / H := by
        have hQ_ne : (Q : ℝ) ≠ 0 := by positivity
        field_simp [hQ_ne]

/-- **Ordinary-integer sieve bound** (`O_F(1)` error term): for any nonempty finite set
$\mathcal{F}$ of odd primes, there exists a constant $C > 0$ such that eventually as
$X \to \infty$,
$|\{1 \le n \le \lfloor X \rfloor_+ : T_{\mathcal{F}}(n) \ge H(\mathcal{F}) / 2\}| \le
4 X / H(\mathcal{F}) + C$. -/
theorem sieve_ordinary_count_bound (F : Finset ℕ) (hF_ne : F.Nonempty)
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      (((Finset.Icc 1 ⌊X⌋₊).filter
          (fun n ↦ sieveRecipSum F / 2 ≤ sieveDeviation F n)).card : ℝ) ≤
        4 * X / sieveRecipSum F + C := by
  have hQ_pos : (0 : ℝ) < sieveModulus F :=
    Nat.cast_pos.mpr (sieveModulus_pos fun q hq ↦ (hF_pr q hq).1.pos)
  have hH_pos : 0 < sieveRecipSum F := sieveRecipSum_pos hF_ne fun q hq ↦ (hF_pr q hq).1.pos
  refine ⟨4 * (sieveModulus F : ℝ) / sieveRecipSum F, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  exact sieve_ordinary_count_le F hF_ne hF_pr hX

/-! ### 2. Prime-Pair Sieve Bound (`\eqref{eq:prime-count}`) -/

private lemma tendsto_primeCounting_floor_atTop :
    Filter.Tendsto (fun u : ℝ ↦ (Nat.primeCounting ⌊u⌋₊ : ℝ)) Filter.atTop Filter.atTop := by
  have hlog_div : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlog_div_gt : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with u hu
    exact _root_.div_pos (Real.log_pos (by linarith)) (by linarith)
  have hdiv_log : Filter.Tendsto (fun u : ℝ ↦ u / Real.log u) Filter.atTop Filter.atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hlog_div_gt).congr fun u ↦ ?_
    simp [inv_div]
  refine (Nat.tendsto_primeCounting_floor_div_div_log.pos_mul_atTop zero_lt_one hdiv_log).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with u hu
  have hden : u / Real.log u ≠ 0 := (_root_.div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  exact div_mul_cancel₀ _ hden

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (c i))) :
    Filter.Tendsto (fun X : ℝ ↦ ∑ i ∈ s, f i X) Filter.atTop (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma card_primesLE_filter_mod_eq_primeCountingMod (z : ℝ) (Q u : ℕ) :
    ((Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ p % Q = u % Q)).card =
      Nat.primeCountingMod z Q u := by
  rw [Nat.primeCountingMod_def]
  congr 1
  ext p
  rw [Finset.mem_filter, Finset.mem_filter, Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter,
    Int.natCast_modEq_iff]
  tauto

private lemma mem_of_prime_dvd_sieveModulus {F : Finset ℕ} (hF : ∀ q ∈ F, q.Prime)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ sieveModulus F) : p ∈ F := by
  classical
  rw [sieveModulus_def] at hd
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact False.elim (hp.not_dvd_one hd)
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq] at hd
    rcases hp.dvd_mul.mp hd with hdpq | hdps
    · rw [(Nat.prime_dvd_prime_iff_eq hp (hF q (Finset.mem_insert_self q s))).mp hdpq]
      exact Finset.mem_insert_self q s
    · exact Finset.mem_insert_of_mem (ih (fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)) hdps)

private lemma coprime_mod_of_coprime {a Q : ℕ} (hQ_pos : 0 < Q) (hQ_gt1 : 1 < Q)
    (ha : a.Coprime Q) :
    0 < a % Q ∧ a % Q ≤ Q ∧ (a % Q).Coprime Q := by
  have hmod_pos : 0 < a % Q := by
    by_contra! h0
    have hd : Q ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    have hgcd : Nat.gcd a Q = Q := Nat.gcd_eq_right hd
    rw [Nat.Coprime] at ha
    omega
  have hcop_mod : (a % Q).Coprime Q := by
    rw [Nat.Coprime, ← Nat.gcd_rec Q a, Nat.gcd_comm]
    exact ha
  exact ⟨hmod_pos, (Nat.mod_lt a hQ_pos).le, hcop_mod⟩

private lemma sieve_prime_pair_coprime_bound (F : Finset ℕ) (hF_ne : F.Nonempty)
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    ∃ err₁ : ℝ → ℝ, Filter.Tendsto err₁ Filter.atTop (nhds 0) ∧
      ∀ X : ℝ, 0 < (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) →
        (((Nat.primesLE ⌊Real.sqrt X⌋₊ ×ˢ Nat.primesLE ⌊Real.sqrt X⌋₊).filter
            (fun pq ↦ sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < sieveRecipSum F / 2 ∧
              Nat.Coprime (pq.1 * pq.2) (sieveModulus F))).card : ℝ) ≤
          (10 / sieveRecipSum F + err₁ X) * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := by
  classical
  let Q : ℕ := sieveModulus F
  let H : ℝ := sieveRecipSum F
  have hQ_pos : 0 < Q := sieveModulus_pos fun q hq ↦ (hF_pr q hq).1.pos
  have hQ_gt1 : 1 < Q := by
    rcases hF_ne with ⟨q₀, hq₀⟩
    exact lt_of_lt_of_le (hF_pr q₀ hq₀).1.one_lt (Nat.le_of_dvd hQ_pos (dvd_sieveModulus hq₀))
  let U : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter
      (fun uv ↦ Nat.Coprime (uv.1 * uv.2) Q ∧ sieveDeviation F (uv.1 ^ 2 + uv.2 ^ 2) < H / 2)
  let err₁ : ℝ → ℝ := fun X ↦
    (∑ uv ∈ U, (Nat.primeCountingMod (Real.sqrt X) Q uv.1 : ℝ) *
        (Nat.primeCountingMod (Real.sqrt X) Q uv.2 : ℝ)) /
      (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 -
    (U.card : ℝ) / (Q.totient : ℝ) ^ 2
  have herr₁ : Filter.Tendsto err₁ Filter.atTop (nhds 0) := by
    have hterm : ∀ uv ∈ U, Filter.Tendsto
        (fun X : ℝ ↦
          ((Nat.primeCountingMod (Real.sqrt X) Q uv.1 : ℝ) /
            (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ)) *
          ((Nat.primeCountingMod (Real.sqrt X) Q uv.2 : ℝ) /
            (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ)))
        Filter.atTop (nhds ((1 / (Q.totient : ℝ)) * (1 / (Q.totient : ℝ)))) := by
      intro uv huv
      have hcop_uv : Nat.Coprime (uv.1 * uv.2) Q := (Finset.mem_filter.mp huv).2.1
      have hcop1 : IsCoprime (uv.1 : ℤ) (Q : ℤ) := (Nat.coprime_mul_iff_left.mp hcop_uv).1.isCoprime
      have hcop2 : IsCoprime (uv.2 : ℤ) (Q : ℤ) := (Nat.coprime_mul_iff_left.mp hcop_uv).2.isCoprime
      exact ((Nat.tendsto_primeCountingMod_div_primeCounting_floor hQ_pos hcop1).comp
        Real.tendsto_sqrt_atTop).mul
        ((Nat.tendsto_primeCountingMod_div_primeCounting_floor hQ_pos hcop2).comp
          Real.tendsto_sqrt_atTop)
    have hsum_lim := tendsto_finset_sum_atTop U _ _ hterm
    have hlim_val :
        ∑ _uv ∈ U, (1 / (Q.totient : ℝ)) * (1 / (Q.totient : ℝ)) =
          (U.card : ℝ) / (Q.totient : ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_eq : Filter.Tendsto
        (fun X : ℝ ↦
          (∑ uv ∈ U, (Nat.primeCountingMod (Real.sqrt X) Q uv.1 : ℝ) *
              (Nat.primeCountingMod (Real.sqrt X) Q uv.2 : ℝ)) /
            (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2)
        Filter.atTop (nhds ((U.card : ℝ) / (Q.totient : ℝ) ^ 2)) := by
      rw [← hlim_val]
      refine hsum_lim.congr fun X ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      ring
    have ht := hsum_eq.sub_const ((U.card : ℝ) / (Q.totient : ℝ) ^ 2)
    have hsub0 : (U.card : ℝ) / (Q.totient : ℝ) ^ 2 - (U.card : ℝ) / (Q.totient : ℝ) ^ 2 = 0 :=
      sub_self _
    rwa [hsub0] at ht
  refine ⟨err₁, herr₁, fun X hpi_pos ↦ ?_⟩
  let P : Finset ℕ := Nat.primesLE ⌊Real.sqrt X⌋₊
  let S₁ : Finset (ℕ × ℕ) :=
    (P ×ˢ P).filter (fun pq ↦
      sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < H / 2 ∧ Nat.Coprime (pq.1 * pq.2) Q)
  have hS1_sub :
      S₁ ⊆ U.biUnion (fun uv ↦
        P.filter (fun p ↦ p % Q = uv.1 % Q) ×ˢ P.filter (fun q ↦ q % Q = uv.2 % Q)) := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hpqP, hT, hcop_pq⟩
    rcases Finset.mem_product.mp hpqP with ⟨hpP, hqP⟩
    have hp_mod := coprime_mod_of_coprime hQ_pos hQ_gt1 (Nat.coprime_mul_iff_left.mp hcop_pq).1
    have hq_mod := coprime_mod_of_coprime hQ_pos hQ_gt1 (Nat.coprime_mul_iff_left.mp hcop_pq).2
    have hmod_sq : pq.1 ^ 2 + pq.2 ^ 2 ≡ (pq.1 % Q) ^ 2 + (pq.2 % Q) ^ 2 [MOD Q] :=
      ((Nat.mod_modEq pq.1 Q).symm.pow 2).add ((Nat.mod_modEq pq.2 Q).symm.pow 2)
    have hT_uv : sieveDeviation F ((pq.1 % Q) ^ 2 + (pq.2 % Q) ^ 2) < H / 2 := by
      rwa [← sieveDeviation_eq_of_modEq F hmod_sq]
    have huv_mem : (pq.1 % Q, pq.2 % Q) ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_mod.1, hp_mod.2.1⟩,
         Finset.mem_Icc.mpr ⟨hq_mod.1, hq_mod.2.1⟩⟩,
        hp_mod.2.2.mul_left hq_mod.2.2, hT_uv⟩
    exact Finset.mem_biUnion.mpr ⟨(pq.1 % Q, pq.2 % Q), huv_mem, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hpP, (Nat.mod_mod pq.1 Q).symm⟩,
       Finset.mem_filter.mpr ⟨hqP, (Nat.mod_mod pq.2 Q).symm⟩⟩⟩
  have hS1_card :
      (S₁.card : ℝ) ≤
        ∑ uv ∈ U, (Nat.primeCountingMod (Real.sqrt X) Q uv.1 : ℝ) *
          (Nat.primeCountingMod (Real.sqrt X) Q uv.2 : ℝ) := by
    have hnat :
        S₁.card ≤ ∑ uv ∈ U,
          (P.filter (fun p ↦ p % Q = uv.1 % Q)).card *
            (P.filter (fun q ↦ q % Q = uv.2 % Q)).card := by
      calc S₁.card
          ≤ (U.biUnion (fun uv ↦
              P.filter (fun p ↦ p % Q = uv.1 % Q) ×ˢ
                P.filter (fun q ↦ q % Q = uv.2 % Q))).card := Finset.card_le_card hS1_sub
        _ ≤ ∑ uv ∈ U, (P.filter (fun p ↦ p % Q = uv.1 % Q) ×ˢ
              P.filter (fun q ↦ q % Q = uv.2 % Q)).card := Finset.card_biUnion_le
        _ = ∑ uv ∈ U, (P.filter (fun p ↦ p % Q = uv.1 % Q)).card *
              (P.filter (fun q ↦ q % Q = uv.2 % Q)).card :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _
    have hcast :
        (S₁.card : ℝ) ≤
          ∑ uv ∈ U,
            ((P.filter (fun p ↦ p % Q = uv.1 % Q)).card : ℝ) *
              ((P.filter (fun q ↦ q % Q = uv.2 % Q)).card : ℝ) := by
      exact_mod_cast hnat
    refine hcast.trans_eq (Finset.sum_congr rfl fun uv _ ↦ ?_)
    rw [card_primesLE_filter_mod_eq_primeCountingMod, card_primesLE_filter_mod_eq_primeCountingMod]
  have hunit : (U.card : ℝ) / (Q.totient : ℝ) ^ 2 ≤ 10 / H := sieve_unit_bound F hF_ne hF_pr
  have hpi_sq_pos : 0 < (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := sq_pos_of_pos hpi_pos
  have hS1_eq :
      (∑ uv ∈ U, (Nat.primeCountingMod (Real.sqrt X) Q uv.1 : ℝ) *
          (Nat.primeCountingMod (Real.sqrt X) Q uv.2 : ℝ)) =
        ((U.card : ℝ) / (Q.totient : ℝ) ^ 2 + err₁ X) *
          (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := by
    dsimp [err₁]; field_simp [hpi_sq_pos.ne']; ring
  calc (S₁.card : ℝ)
      ≤ ((U.card : ℝ) / (Q.totient : ℝ) ^ 2 + err₁ X) *
          (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := hS1_eq ▸ hS1_card
    _ ≤ (10 / H + err₁ X) * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hpi_sq_pos.le

private lemma sieve_prime_pair_noncoprime_card_le (F : Finset ℕ)
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) (X : ℝ) :
    (((Nat.primesLE ⌊Real.sqrt X⌋₊ ×ˢ Nat.primesLE ⌊Real.sqrt X⌋₊).filter
        (fun pq ↦ sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < sieveRecipSum F / 2 ∧
          ¬ Nat.Coprime (pq.1 * pq.2) (sieveModulus F))).card : ℝ) ≤
      2 * (F.card : ℝ) * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) := by
  classical
  let Q : ℕ := sieveModulus F
  let P : Finset ℕ := Nat.primesLE ⌊Real.sqrt X⌋₊
  let S₂ : Finset (ℕ × ℕ) :=
    (P ×ˢ P).filter (fun pq ↦
      sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < sieveRecipSum F / 2 ∧
        ¬ Nat.Coprime (pq.1 * pq.2) Q)
  have hS2_sub : S₂ ⊆ (F ×ˢ P) ∪ (P ×ˢ F) := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hpqP, _, hnc⟩
    rcases Finset.mem_product.mp hpqP with ⟨hpP, hqP⟩
    have hp_pr : pq.1.Prime := (Nat.mem_primesLE.mp hpP).2
    have hq_pr : pq.2.Prime := (Nat.mem_primesLE.mp hqP).2
    have hdisj : ¬ pq.1.Coprime Q ∨ ¬ pq.2.Coprime Q := by
      by_contra! hboth
      exact hnc (hboth.1.mul_left hboth.2)
    rcases hdisj with h1 | h2
    · have hd1 : pq.1 ∣ Q := by
        by_contra hnd
        exact h1 (hp_pr.coprime_iff_not_dvd.mpr hnd)
      have hmem1 : pq.1 ∈ F :=
        mem_of_prime_dvd_sieveModulus (fun q hq ↦ (hF_pr q hq).1) hp_pr hd1
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hmem1, hqP⟩)
    · have hd2 : pq.2 ∣ Q := by
        by_contra hnd
        exact h2 (hq_pr.coprime_iff_not_dvd.mpr hnd)
      have hmem2 : pq.2 ∈ F :=
        mem_of_prime_dvd_sieveModulus (fun q hq ↦ (hF_pr q hq).1) hq_pr hd2
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hpP, hmem2⟩)
  have hnat : S₂.card ≤ 2 * F.card * P.card := by
    calc S₂.card ≤ ((F ×ˢ P) ∪ (P ×ˢ F)).card := Finset.card_le_card hS2_sub
      _ ≤ (F ×ˢ P).card + (P ×ˢ F).card := Finset.card_union_le _ _
      _ = F.card * P.card + P.card * F.card := by rw [Finset.card_product, Finset.card_product]
      _ = 2 * F.card * P.card := by ring
  exact (Nat.cast_le.mpr hnat).trans_eq (by push_cast; rw [Nat.primesLE_card_eq_primeCounting])

/-- **Prime-pair sieve bound**: for a nonempty finite set $\mathcal{F}$ of odd primes, there exists
a function $e(X) \to 0$ as $X \to \infty$ such that eventually
$|\{(p, q) : p, q \le \sqrt{X}\text{ prime},\; T_{\mathcal{F}}(p^2 + q^2) < H(\mathcal{F}) / 2\}|
\le (10 / H(\mathcal{F}) + e(X)) \pi(\lfloor \sqrt{X} \rfloor_+)^2$. -/
theorem sieve_prime_pair_count_bound (F : Finset ℕ) (hF_ne : F.Nonempty)
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    ∃ err : ℝ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ᶠ X : ℝ in Filter.atTop,
        (((Nat.primesLE ⌊Real.sqrt X⌋₊ ×ˢ Nat.primesLE ⌊Real.sqrt X⌋₊).filter
            (fun pq ↦ sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < sieveRecipSum F / 2)).card : ℝ) ≤
          (10 / sieveRecipSum F + err X) * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := by
  classical
  let Q : ℕ := sieveModulus F
  let H : ℝ := sieveRecipSum F
  let err₂ : ℝ → ℝ := fun X ↦ 2 * (F.card : ℝ) / (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ)
  have hpi_sqrt_atTop :
      Filter.Tendsto (fun X : ℝ ↦ (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ))
        Filter.atTop Filter.atTop :=
    tendsto_primeCounting_floor_atTop.comp Real.tendsto_sqrt_atTop
  obtain ⟨err₁, herr₁, hS1_all⟩ := sieve_prime_pair_coprime_bound F hF_ne hF_pr
  have herr₂ : Filter.Tendsto err₂ Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := 2 * (F.card : ℝ))).div_atTop hpi_sqrt_atTop
  refine ⟨fun X ↦ err₁ X + err₂ X, by simpa using herr₁.add herr₂, ?_⟩
  filter_upwards [hpi_sqrt_atTop.eventually_gt_atTop 0] with X hpi_pos
  let P : Finset ℕ := Nat.primesLE ⌊Real.sqrt X⌋₊
  let S : Finset (ℕ × ℕ) :=
    (P ×ˢ P).filter (fun pq ↦ sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < H / 2)
  let S₁ : Finset (ℕ × ℕ) :=
    (P ×ˢ P).filter (fun pq ↦
      sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < H / 2 ∧ Nat.Coprime (pq.1 * pq.2) Q)
  let S₂ : Finset (ℕ × ℕ) :=
    (P ×ˢ P).filter (fun pq ↦
      sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < H / 2 ∧ ¬ Nat.Coprime (pq.1 * pq.2) Q)
  have hS_sub : S ⊆ S₁ ∪ S₂ := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hpqP, hT⟩
    by_cases hc : Nat.Coprime (pq.1 * pq.2) Q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpqP, hT, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpqP, hT, hc⟩)
  have hS_nat : S.card ≤ S₁.card + S₂.card := (Finset.card_le_card hS_sub).trans
    (Finset.card_union_le _ _)
  have hS1_bound := hS1_all X hpi_pos
  have hS2_bound := sieve_prime_pair_noncoprime_card_le F hF_pr X
  have hS2_eq :
      2 * (F.card : ℝ) * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) =
        err₂ X * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := by
    dsimp [err₂]; field_simp [hpi_pos.ne']
  calc (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hS_nat
    _ ≤ (10 / H + err₁ X) * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 +
        err₂ X * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := by
        linarith [hS1_bound, hS2_bound, hS2_eq]
    _ = (10 / H + (err₁ X + err₂ X)) * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := by
        ring

end Nat
