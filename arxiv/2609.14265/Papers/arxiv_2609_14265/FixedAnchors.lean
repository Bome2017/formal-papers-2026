module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of
   Finite Rank-Capped Enots-Wolley Sequences", arXiv:2609.14265,
   https://arxiv.org/abs/2609.14265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14265.LandauBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Fixed-Anchor Counting and Asymptotics

Counting functions with fixed prime anchor sets, exact reciprocal anchor series, and
fixed-anchor asymptotics for `arXiv:2609.14265`.

## Main declarations

- Anchor counting functions:
  `EnotsWolley.piEqWithAnchors`, `EnotsWolley.piEqWithAnchors_def`,
  `EnotsWolley.piLeWithAnchors`, `EnotsWolley.piLeWithAnchors_def`,
  `EnotsWolley.piEqWithAnchors_of_le_one`, `EnotsWolley.piLeWithAnchors_of_le_one`,
  `EnotsWolley.piEqWithAnchors_empty`, `EnotsWolley.piLeWithAnchors_empty`,
  `EnotsWolley.piEqWithAnchors_mono`, `EnotsWolley.piLeWithAnchors_mono`,
  `EnotsWolley.piEqWithAnchors_le_piLeWithAnchors`,
  `EnotsWolley.piLeWithAnchors_eq_sum_piEqWithAnchors`.
- Reciprocal anchor series:
  `EnotsWolley.summable_inv_exactSupport`,
  `EnotsWolley.tsum_inv_exactSupport_eq_anchorWeight`.
- Fixed anchor set asymptotics:
  `EnotsWolley.piEqWithAnchors_isEquivalent`,
  `EnotsWolley.piLeWithAnchors_isEquivalent`.

## Source correspondence

- `05-counting.tex` (`\label{lem:fixed-anchors}`, lines 156–261,
  `\eqref{eq:fixed-anchor-asymptotic}`): asymptotic counts of integers `m < X` divisible by every
  prime in a fixed finite prime set `S` with exact rank `ω(m) = K` and cumulative rank
  `ω(m) ≤ K`, for `S.card < K`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics

namespace EnotsWolley

/-! ### Anchor counting functions -/

/-- Number of positive integers `m < X` whose prime factors contain `S` and with `ω(m) = K`. -/
noncomputable def piEqWithAnchors (K : ℕ) (S : Finset ℕ) (X : ℝ) : ℕ :=
  ((Finset.Ico 1 ⌈X⌉₊).filter
    (fun m ↦ S ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m = K)).card

/-- Number of positive integers `m < X` whose prime factors contain `S` and with `ω(m) ≤ K`. -/
noncomputable def piLeWithAnchors (K : ℕ) (S : Finset ℕ) (X : ℝ) : ℕ :=
  ((Finset.Ico 1 ⌈X⌉₊).filter
    (fun m ↦ S ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m ≤ K)).card

/-- Definitional expansion of `piEqWithAnchors`. -/
theorem piEqWithAnchors_def (K : ℕ) (S : Finset ℕ) (X : ℝ) :
    piEqWithAnchors K S X =
      ((Finset.Ico 1 ⌈X⌉₊).filter
        (fun m ↦ S ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m = K)).card :=
  rfl

/-- Definitional expansion of `piLeWithAnchors`. -/
theorem piLeWithAnchors_def (K : ℕ) (S : Finset ℕ) (X : ℝ) :
    piLeWithAnchors K S X =
      ((Finset.Ico 1 ⌈X⌉₊).filter
        (fun m ↦ S ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m ≤ K)).card :=
  rfl

/-- For `X ≤ 1`, there are no positive integers `m < X`, so `piEqWithAnchors K S X = 0`. -/
@[simp, grind =]
theorem piEqWithAnchors_of_le_one (K : ℕ) (S : Finset ℕ) {X : ℝ} (hX : X ≤ 1) :
    piEqWithAnchors K S X = 0 := by
  have hceil : ⌈X⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hX)
  rw [piEqWithAnchors_def, Finset.Ico_eq_empty_iff.mpr (not_lt.mpr hceil)]
  simp

/-- For `X ≤ 1`, there are no positive integers `m < X`, so `piLeWithAnchors K S X = 0`. -/
@[simp, grind =]
theorem piLeWithAnchors_of_le_one (K : ℕ) (S : Finset ℕ) {X : ℝ} (hX : X ≤ 1) :
    piLeWithAnchors K S X = 0 := by
  have hceil : ⌈X⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hX)
  rw [piLeWithAnchors_def, Finset.Ico_eq_empty_iff.mpr (not_lt.mpr hceil)]
  simp

/-- With an empty anchor set, `piEqWithAnchors` reduces to `piEq`. -/
@[simp, grind =]
theorem piEqWithAnchors_empty (K : ℕ) (X : ℝ) : piEqWithAnchors K ∅ X = piEq K X := by
  rw [piEqWithAnchors_def, piEq_def]
  simp

/-- With an empty anchor set, `piLeWithAnchors` reduces to `piLe`. -/
@[simp, grind =]
theorem piLeWithAnchors_empty (K : ℕ) (X : ℝ) : piLeWithAnchors K ∅ X = piLe K X := by
  rw [piLeWithAnchors_def, piLe_def]
  simp

/-- `piEqWithAnchors K S` is monotone in its real upper bound. -/
theorem piEqWithAnchors_mono (K : ℕ) (S : Finset ℕ) : Monotone (piEqWithAnchors K S) :=
  fun _ _ hxy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Ico_subset_Ico_right (Nat.ceil_mono hxy)

/-- `piLeWithAnchors K S` is monotone in its real upper bound. -/
theorem piLeWithAnchors_mono (K : ℕ) (S : Finset ℕ) : Monotone (piLeWithAnchors K S) :=
  fun _ _ hxy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Ico_subset_Ico_right (Nat.ceil_mono hxy)

/-- Every integer counted by `piEqWithAnchors K S X` is counted by `piLeWithAnchors K S X`. -/
theorem piEqWithAnchors_le_piLeWithAnchors (K : ℕ) (S : Finset ℕ) (X : ℝ) :
    piEqWithAnchors K S X ≤ piLeWithAnchors K S X :=
  Finset.card_le_card fun _ hm ↦ by
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1, hm.2.2.le⟩

/-- Cumulative decomposition of `piLeWithAnchors` into exact-rank anchor counts over
`S.card ≤ r ≤ K`. -/
theorem piLeWithAnchors_eq_sum_piEqWithAnchors (K : ℕ) (S : Finset ℕ) (X : ℝ) :
    piLeWithAnchors K S X = ∑ r ∈ Finset.Icc S.card K, piEqWithAnchors r S X := by
  let f : ℕ → Finset ℕ := fun r ↦
    (Finset.Ico 1 ⌈X⌉₊).filter
      (fun m ↦ S ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m = r)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc S.card K : Set ℕ) f := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hma hmb
    simp only [f, Finset.mem_filter] at hma hmb
    exact hab (hma.2.2.symm.trans hmb.2.2)
  have hset :
      (Finset.Ico 1 ⌈X⌉₊).filter
          (fun m ↦ S ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m ≤ K) =
        (Finset.Icc S.card K).biUnion f := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, f]
    constructor
    · rintro ⟨hm, hSm, hmK⟩
      have hcard : S.card ≤ ArithmeticFunction.cardDistinctFactors m := by
        rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
        exact Finset.card_le_card hSm
      exact ⟨ArithmeticFunction.cardDistinctFactors m, ⟨hcard, hmK⟩, hm, hSm, rfl⟩
    · rintro ⟨r, ⟨_, hrK⟩, hm, hSm, rfl⟩
      exact ⟨hm, hSm, hrK⟩
  rw [piLeWithAnchors_def, hset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [piEqWithAnchors_def]

/-! ### Reciprocal anchor series -/

private lemma hasSum_inv_prime_pow_succ {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ ↦ ((p : ℝ) ^ (k + 1))⁻¹) (((p : ℝ) - 1)⁻¹) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_inv_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h0 := (hasSum_geometric_of_lt_one hp_inv_nn hp_inv_lt).mul_left (p : ℝ)⁻¹
  have heq_fn :
      (fun k : ℕ ↦ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ k) = fun k : ℕ ↦ ((p : ℝ) ^ (k + 1))⁻¹ := by
    ext k
    rw [pow_succ', mul_inv, inv_pow]
  have heq_val : (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ = ((p : ℝ) - 1)⁻¹ := by
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h1mp : 1 - (p : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hp_inv_lt.ne'
    field_simp
  rwa [heq_fn, heq_val] at h0

private lemma hasSum_inv_exactSupport {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) :
    HasSum (fun u : ℕ ↦ if 1 ≤ u ∧ u.primeFactors = S then (u : ℝ)⁻¹ else 0)
      (anchorWeight S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [anchorWeight_empty]
    have hfun :
        (fun u : ℕ ↦ if 1 ≤ u ∧ u.primeFactors = (∅ : Finset ℕ) then (u : ℝ)⁻¹ else 0) =
          fun u : ℕ ↦ if u = 1 then (1 : ℝ) else 0 := by
      ext u
      rcases eq_or_ne u 1 with rfl | hu1
      · simp
      · have hnot : ¬ (1 ≤ u ∧ u.primeFactors = (∅ : Finset ℕ)) := by
          rintro ⟨hu_ge, hemp⟩
          rw [Nat.primeFactors_eq_empty] at hemp
          omega
        rw [ite_eq_right hnot, ite_eq_right hu1]
    rw [hfun]
    exact hasSum_ite_eq (1 : ℕ) (1 : ℝ)
  | @insert p S hp_not ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ s ∈ S, s.Prime := fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)
    have ih_sum := ih hS'
    have hgeom := hasSum_inv_prime_pow_succ hp
    let g : ℕ → ℝ := fun k ↦ ((p : ℝ) ^ (k + 1))⁻¹
    let f' : ℕ → ℝ := fun u' ↦ if 1 ≤ u' ∧ u'.primeFactors = S then (u' : ℝ)⁻¹ else 0
    let prodFn : ℕ × ℕ → ℝ := fun z ↦ g z.1 * f' z.2
    let f : ℕ → ℝ := fun u ↦ if 1 ≤ u ∧ u.primeFactors = insert p S then (u : ℝ)⁻¹ else 0
    have hprod_summable : Summable prodFn :=
      Summable.mul_of_nonneg hgeom.summable ih_sum.summable
        (fun k ↦ by dsimp only [g]; positivity)
        (fun u' ↦ by dsimp only [f']; split_ifs <;> positivity)
    have hprod : HasSum prodFn (((p : ℝ) - 1)⁻¹ * anchorWeight S) :=
      hgeom.mul ih_sum hprod_summable
    rw [← anchorWeight_insert hp_not] at hprod
    have hsupp_prod :
        ∀ z : Function.support prodFn, 1 ≤ z.1.2 ∧ z.1.2.primeFactors = S := by
      rintro ⟨⟨k, u'⟩, hz⟩
      by_contra hnot
      have hf'0 : f' u' = 0 := ite_eq_right hnot
      exact hz (by simp [prodFn, hf'0])
    let i : Function.support prodFn → ℕ := fun z ↦ p ^ (z.1.1 + 1) * z.1.2
    have hi : Function.Injective i := by
      rintro ⟨⟨k₁, u₁'⟩, hz₁⟩ ⟨⟨k₂, u₂'⟩, hz₂⟩ heq
      have h1 := hsupp_prod ⟨(k₁, u₁'), hz₁⟩
      have h2 := hsupp_prod ⟨(k₂, u₂'), hz₂⟩
      dsimp only at h1 h2
      have hnp₁ : ¬ p ∣ u₁' := fun hd ↦ hp_not <| h1.2 ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
      have hnp₂ : ¬ p ∣ u₂' := fun hd ↦ hp_not <| h2.2 ▸ Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
      have hfac := congrArg (fun n : ℕ ↦ n.factorization p) heq
      dsimp only [i] at hfac
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega),
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega), Finsupp.add_apply,
        Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_pow_self hp,
        Nat.factorization_eq_zero_of_not_dvd hnp₁, Nat.factorization_eq_zero_of_not_dvd hnp₂,
        add_zero, add_zero] at hfac
      have hk : k₁ = k₂ := by omega
      have hu : u₁' = u₂' := Nat.mul_left_cancel (pow_pos hp.pos _)
        (by simpa only [i, hk] using heq)
      exact Subtype.ext (Prod.ext hk hu)
    have hf : Function.support f ⊆ Set.range i := by
      intro u hu
      have hcond : 1 ≤ u ∧ u.primeFactors = insert p S := by
        by_contra hnot; exact hu (by simp [f, hnot])
      have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors (hcond.2 ▸ Finset.mem_insert_self p S)
      have ha_pos : 1 ≤ u.factorization p := hp.factorization_pos_of_dvd (by omega) hpu
      let k : ℕ := u.factorization p - 1
      let u' : ℕ := u / p ^ u.factorization p
      have hmul : p ^ (k + 1) * u' = u := by
        rw [show k + 1 = u.factorization p by omega]
        exact Nat.mul_div_cancel' (Nat.ordProj_dvd u p)
      have hu'_ne : u' ≠ 0 := fun hu'0 ↦ by rw [hu'0, mul_zero] at hmul; omega
      have hnpu' : ¬ p ∣ u' := by
        rintro ⟨w, hw⟩
        have hpow : p ^ (u.factorization p + 1) ∣ u := ⟨w, by
          calc u = p ^ u.factorization p * u' := by
                rw [← show k + 1 = u.factorization p by omega]; exact hmul.symm
            _ = p ^ u.factorization p * (p * w) := by rw [hw]
            _ = p ^ (u.factorization p + 1) * w := by rw [pow_succ]; ring⟩
        exact Nat.pow_succ_factorization_not_dvd (by omega) hp hpow
      have hsupp_u' : u'.primeFactors = S := by
        have hpf : u.primeFactors = insert p u'.primeFactors := by
          nth_rw 1 [← hmul]
          rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hu'_ne,
            Nat.primeFactors_prime_pow (by omega) hp, Finset.singleton_union]
        rw [hcond.2] at hpf
        ext q
        by_cases hqp : q = p
        · subst hqp
          have hnq : q ∉ u'.primeFactors := fun hmem ↦ hnpu' (Nat.dvd_of_mem_primeFactors hmem)
          simp [hp_not, hnq]
        · have hmem := Finset.ext_iff.mp hpf q
          simp only [Finset.mem_insert, hqp, false_or] at hmem
          exact hmem.symm
      have hz_supp : (k, u') ∈ Function.support prodFn := by
        have hg_ne : g k ≠ 0 := inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
        have hf'_ne : f' u' ≠ 0 := by
          have h1 : 1 ≤ u' ∧ u'.primeFactors = S := ⟨Nat.one_le_iff_ne_zero.mpr hu'_ne, hsupp_u'⟩
          simp only [f', ite_eq_left h1]
          exact inv_ne_zero (Nat.cast_ne_zero.mpr hu'_ne)
        exact mul_ne_zero hg_ne hf'_ne
      exact ⟨⟨(k, u'), hz_supp⟩, hmul⟩
    have hfg : ∀ x : Function.support prodFn, f (i x) = prodFn x := by
      rintro ⟨⟨k, u'⟩, hz⟩
      have h1 := hsupp_prod ⟨(k, u'), hz⟩
      dsimp only at h1
      have hpf : (p ^ (k + 1) * u').primeFactors = insert p S := by
        rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (by omega),
          Nat.primeFactors_prime_pow (by omega) hp, h1.2, Finset.singleton_union]
      have hcond : 1 ≤ p ^ (k + 1) * u' ∧ (p ^ (k + 1) * u').primeFactors = insert p S :=
        ⟨Nat.mul_pos (pow_pos hp.pos _) (by omega), hpf⟩
      dsimp only [f, prodFn, g, f', i]
      rw [ite_eq_left hcond, ite_eq_left h1, Nat.cast_mul, Nat.cast_pow, mul_inv]
    exact (hasSum_iff_hasSum_of_ne_zero_bij i hi hf hfg).mpr hprod

/-- The reciprocal sum over integers with exact prime support `S` is summable when every
element of `S` is prime. -/
theorem summable_inv_exactSupport {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) :
    Summable (fun u : ℕ ↦ if 1 ≤ u ∧ u.primeFactors = S then (u : ℝ)⁻¹ else 0) :=
  (hasSum_inv_exactSupport hS).summable

/-- The reciprocal sum over all positive integers with exact prime support `S` equals
`anchorWeight S`. -/
theorem tsum_inv_exactSupport_eq_anchorWeight {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) :
    (∑' u : ℕ, if 1 ≤ u ∧ u.primeFactors = S then (u : ℝ)⁻¹ else 0) = anchorWeight S :=
  (hasSum_inv_exactSupport hS).tsum_eq

/-! ### Fixed anchor set asymptotics -/

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

private lemma tendsto_pow_log_div_sqrt_atTop (k : ℕ) :
    Tendsto (fun X : ℝ ↦ (Real.log X) ^ k / Real.sqrt X) atTop (nhds 0) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    rw [Tendsto, Filter.map_le_iff_le_comap]
    intro s hs
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
    rw [Filter.mem_atTop_sets] at ht ⊢
    obtain ⟨b, hb⟩ := ht
    refine ⟨(max b 0) ^ 2, fun y hy ↦ hts (hb (Real.sqrt y) ?_)⟩
    exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm ▸ Real.sqrt_le_sqrt hy)
  have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    hsqrt).const_mul ((2 : ℝ) ^ k)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  dsimp only [Function.comp_apply]
  have hX0 : 0 ≤ X := by linarith
  rw [Real.log_sqrt hX0, one_mul, add_zero, div_pow, ← mul_div_assoc,
    mul_comm ((2 : ℝ) ^ k), div_mul_cancel₀ _ (pow_ne_zero k two_ne_zero)]

private lemma log_pos_of_exp_exp_one_le {X : ℝ} (hX : Real.exp (Real.exp 1) ≤ X) :
    0 < Real.log X := by
  have h1 : Real.exp 1 < X :=
    (Real.exp_lt_exp.mpr (by linarith [two_lt_exp_one])).trans_le hX
  exact Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) h1)

private lemma div_log_le_landauScale (j : ℕ) {X : ℝ} (hX : Real.exp (Real.exp 1) ≤ X) :
    X / Real.log X ≤ landauScale j X := by
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
  have hlog_pos : 0 < Real.log X := log_pos_of_exp_exp_one_le hX
  have hll_ge1 : 1 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((Real.le_log_iff_exp_le hX0).mpr hX)
  rw [landauScale_def]
  exact le_mul_of_one_le_right (div_nonneg hX0.le hlog_pos.le) (one_le_pow₀ hll_ge1)

private lemma isLittleO_pow_log_mul_sqrt_landauScale (s j : ℕ) :
    (fun X : ℝ ↦ Real.sqrt X * (Real.log X) ^ s) =o[atTop] landauScale j := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero' ?_ ?_ (tendsto_pow_log_div_sqrt_atTop (s + 1))
    · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
      have hlog_pos : 0 < Real.log X :=
        Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX)
      exact div_nonneg (by positivity) (landauScale_pos j hX).le
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with X hX
      have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
      have hlog_pos : 0 < Real.log X := log_pos_of_exp_exp_one_le hX
      have hs_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX0).ne'
      have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
      have hlog_ne : Real.log X ≠ 0 := hlog_pos.ne'
      calc (Real.sqrt X * (Real.log X) ^ s) / landauScale j X
          ≤ (Real.sqrt X * (Real.log X) ^ s) / (X / Real.log X) :=
            div_le_div_of_nonneg_left (by positivity) (div_pos hX0 hlog_pos)
              (div_log_le_landauScale j hX)
        _ = (Real.sqrt X * (Real.log X) ^ (s + 1)) / (Real.sqrt X * Real.sqrt X) := by
            rw [div_div_eq_mul_div, pow_succ, hsq]; ring
        _ = (Real.log X) ^ (s + 1) / Real.sqrt X := by field_simp
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX h0
    exact absurd h0 (landauScale_pos j hX).ne'

private lemma isLittleO_pow_log_landauScale (s j : ℕ) :
    (fun X : ℝ ↦ (Real.log X) ^ s) =o[atTop] landauScale j := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun X : ℝ ↦ (Real.log X) ^ (s + 1) / X) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (s + 1) one_ne_zero
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
      have hlog_pos : 0 < Real.log X :=
        Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX)
      exact div_nonneg (by positivity) (landauScale_pos j hX).le
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with X hX
      have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
      have hlog_pos : 0 < Real.log X := log_pos_of_exp_exp_one_le hX
      have hX_ne : X ≠ 0 := hX0.ne'
      have hlog_ne : Real.log X ≠ 0 := hlog_pos.ne'
      calc (Real.log X) ^ s / landauScale j X
          ≤ (Real.log X) ^ s / (X / Real.log X) :=
            div_le_div_of_nonneg_left (by positivity) (div_pos hX0 hlog_pos)
              (div_log_le_landauScale j hX)
        _ = (Real.log X) ^ (s + 1) / X := by rw [pow_succ]; field_simp
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX h0
    exact absurd h0 (landauScale_pos j hX).ne'

private lemma isLittleO_landauScale_of_lt {r j : ℕ} (hr : 1 ≤ r) (hrj : r < j) :
    landauScale r =o[atTop] landauScale j := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hll : Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hpow : Tendsto (fun X : ℝ ↦ (Real.log (Real.log X)) ^ (j - r)) atTop atTop :=
      (tendsto_pow_atTop (by omega : j - r ≠ 0)).comp hll
    have hlim : Tendsto (fun X : ℝ ↦ ((Real.log (Real.log X)) ^ (j - r))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hpow
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hX0 : 0 < X := (Real.exp_pos 1).trans hX
    have hlog_pos : 0 < Real.log X :=
      Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX)
    have hll_pos : 0 < Real.log (Real.log X) :=
      Real.log_pos ((Real.lt_log_iff_exp_lt hX0).mpr hX)
    have hpow_split :
        (Real.log (Real.log X)) ^ (j - 1) =
          (Real.log (Real.log X)) ^ (r - 1) * (Real.log (Real.log X)) ^ (j - r) := by
      rw [← pow_add, show r - 1 + (j - r) = j - 1 by omega]
    rw [landauScale_def, landauScale_def, hpow_split]
    have hne_X : X / Real.log X ≠ 0 := (div_pos hX0 hlog_pos).ne'
    have hne_r : (Real.log (Real.log X)) ^ (r - 1) ≠ 0 := (pow_pos hll_pos _).ne'
    have hne_jr : (Real.log (Real.log X)) ^ (j - r) ≠ 0 := (pow_pos hll_pos _).ne'
    field_simp
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX h0
    exact absurd h0 (landauScale_pos j hX).ne'

private lemma primeFactors_prod_pow {T : Finset ℕ} {a : ℕ → ℕ}
    (hT : ∀ s ∈ T, s.Prime) (ha : ∀ s ∈ T, 1 ≤ a s) :
    (∏ s ∈ T, s ^ a s).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp_not ih =>
    have hp : p.Prime := hT p (Finset.mem_insert_self p T)
    have hap : 1 ≤ a p := ha p (Finset.mem_insert_self p T)
    have hT' : ∀ s ∈ T, s.Prime := fun s hs ↦ hT s (Finset.mem_insert_of_mem hs)
    have ha' : ∀ s ∈ T, 1 ≤ a s := fun s hs ↦ ha s (Finset.mem_insert_of_mem hs)
    have hprod_ne : ∏ s ∈ T, s ^ a s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s hs ↦ pow_ne_zero _ (hT' s hs).ne_zero
    rw [Finset.prod_insert hp_not,
      Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hprod_ne,
      Nat.primeFactors_prime_pow (by omega) hp, ih hT' ha', Finset.singleton_union]

private lemma piEqWithAnchors_eq_sum_piEqAvoid {K : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hSK : S.card ≤ K) (X : ℝ) :
    piEqWithAnchors K S X =
      ∑ u ∈ (Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S),
        piEqAvoid (K - S.card) S (X / u) := by
  let A : Finset ℕ := (Finset.Ico 1 ⌈X⌉₊).filter
    (fun m ↦ S ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m = K)
  let U : Finset ℕ := (Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S)
  let V : ℕ → Finset ℕ := fun u ↦ (Finset.Ico 1 ⌈X / u⌉₊).filter
    (fun v ↦ ArithmeticFunction.cardDistinctFactors v = K - S.card ∧ Disjoint v.primeFactors S)
  let φ : ℕ → (u : ℕ) × ℕ := fun m ↦
    ⟨∏ s ∈ S, s ^ m.factorization s, m / (∏ s ∈ S, s ^ m.factorization s)⟩
  let ψ : ((u : ℕ) × ℕ) → ℕ := fun z ↦ z.1 * z.2
  have hmaps₁ : Set.MapsTo φ (A : Set ℕ) (U.sigma V : Set _) := by
    intro m hm
    simp only [Finset.mem_coe, A, Finset.mem_filter, mem_Ico_one_ceil_iff,
      Finset.mem_sigma, U, V] at hm ⊢
    obtain ⟨⟨hm1, hmX⟩, hSm, hmK⟩ := hm
    have hm_ne : m ≠ 0 := by omega
    let u : ℕ := ∏ s ∈ S, s ^ m.factorization s
    let w : ℕ := ∏ p ∈ m.primeFactors \ S, p ^ m.factorization p
    have hu_pos : 1 ≤ u := Finset.prod_pos fun s hs ↦ pow_pos (hS s hs).pos _
    have hw_pos : 1 ≤ w := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
    have hmul : u * w = m := by
      calc u * w = w * u := mul_comm u w
        _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
            Finset.prod_sdiff hSm (f := fun p ↦ p ^ m.factorization p)
        _ = m := (Nat.prod_primeFactors_pow_factorization hm_ne).symm
    have hdiv : m / u = w := by rw [← hmul, Nat.mul_div_cancel_left w hu_pos]
    have hu_supp : u.primeFactors = S := primeFactors_prod_pow hS fun s hs ↦
      (hS s hs).factorization_pos_of_dvd hm_ne (Nat.dvd_of_mem_primeFactors (hSm hs))
    have hw_supp : w.primeFactors = m.primeFactors \ S := by
      refine primeFactors_prod_pow
        (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) fun p hp ↦ ?_
      have hp_mem := (Finset.mem_sdiff.mp hp).1
      exact (Nat.prime_of_mem_primeFactors hp_mem).factorization_pos_of_dvd hm_ne
        (Nat.dvd_of_mem_primeFactors hp_mem)
    have huX : (u : ℝ) < X :=
      (Nat.cast_le.mpr (Nat.le_of_dvd hm1 ⟨w, hmul.symm⟩)).trans_lt hmX
    have hu_real_pos : (0 : ℝ) < u := by exact_mod_cast hu_pos
    have hmul_real : (u : ℝ) * (w : ℝ) = (m : ℝ) := by exact_mod_cast hmul
    have hw_lt : (w : ℝ) < X / u := by rw [lt_div_iff₀ hu_real_pos, mul_comm]; linarith
    have hw_om : ArithmeticFunction.cardDistinctFactors w = K - S.card := by
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hw_supp,
        Finset.card_sdiff_of_subset hSm,
        ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hmK]
    refine ⟨⟨⟨hu_pos, huX⟩, hu_supp⟩, ?_⟩
    dsimp only [φ]
    rw [hdiv]
    exact ⟨⟨hw_pos, hw_lt⟩, hw_om, hw_supp ▸ Finset.sdiff_disjoint⟩
  have hmaps₂ : Set.MapsTo ψ (U.sigma V : Set _) (A : Set ℕ) := by
    rintro ⟨u, v⟩ huv
    simp only [Finset.mem_coe, Finset.mem_sigma, U, V, A, Finset.mem_filter,
      mem_Ico_one_ceil_iff] at huv ⊢
    obtain ⟨⟨⟨hu1, _⟩, hu_supp⟩, ⟨⟨hv1, hvX⟩, hv_om, hv_disj⟩⟩ := huv
    have hu_real_pos : (0 : ℝ) < u := by exact_mod_cast hu1
    have hmul_lt : ((u * v : ℕ) : ℝ) < X := by
      rw [Nat.cast_mul]; have hv_lt := (lt_div_iff₀ hu_real_pos).mp hvX; linarith
    have hSm : S ⊆ (u * v).primeFactors := by
      rw [Nat.primeFactors_mul (by omega) (by omega), hu_supp]; exact Finset.subset_union_left
    have hdisj_uv : Disjoint u.primeFactors v.primeFactors := by rw [hu_supp]; exact hv_disj.symm
    have hm_om : ArithmeticFunction.cardDistinctFactors (u * v) = K := by
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hdisj_uv,
        hu_supp, ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hv_om]
      omega
    exact ⟨⟨Nat.mul_pos hu1 hv1, hmul_lt⟩, hSm, hm_om⟩
  have hleft : Set.LeftInvOn ψ φ (A : Set ℕ) := by
    intro m hm
    simp only [Finset.mem_coe, A, Finset.mem_filter, mem_Ico_one_ceil_iff] at hm
    obtain ⟨⟨hm1, _⟩, hSm, _⟩ := hm
    have hu_dvd : ∏ s ∈ S, s ^ m.factorization s ∣ m :=
      ⟨∏ p ∈ m.primeFactors \ S, p ^ m.factorization p, by
        calc m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
              Nat.prod_primeFactors_pow_factorization (by omega)
          _ = (∏ p ∈ m.primeFactors \ S, p ^ m.factorization p) *
                ∏ s ∈ S, s ^ m.factorization s :=
              (Finset.prod_sdiff hSm (f := fun p ↦ p ^ m.factorization p)).symm
          _ = _ := mul_comm _ _⟩
    exact Nat.mul_div_cancel' hu_dvd
  have hright : Set.RightInvOn ψ φ (U.sigma V : Set _) := by
    rintro ⟨u, v⟩ huv
    simp only [Finset.mem_coe, Finset.mem_sigma, U, V, Finset.mem_filter,
      mem_Ico_one_ceil_iff] at huv
    obtain ⟨⟨⟨hu1, _⟩, hu_supp⟩, ⟨⟨hv1, _⟩, _, hv_disj⟩⟩ := huv
    have hu_eq : ∏ s ∈ S, s ^ (u * v).factorization s = u := by
      have hcongr : ∏ s ∈ S, s ^ (u * v).factorization s = ∏ s ∈ S, s ^ u.factorization s := by
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hnsv : ¬ s ∣ v := fun hd ↦ Finset.disjoint_left.mp hv_disj
          (Nat.mem_primeFactors.mpr ⟨hS s hs, hd, by omega⟩) hs
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnsv, add_zero]
      rw [hcongr, ← hu_supp]
      exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
    exact Sigma.ext hu_eq (heq_of_eq (by
      dsimp only [φ, ψ]; rw [hu_eq, Nat.mul_div_cancel_left v (by omega)]))
  have hcard := Finset.card_nbij' φ ψ hmaps₁ hmaps₂ hleft hright
  rw [Finset.card_sigma] at hcard
  rw [piEqWithAnchors_def]
  refine hcard.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [piEqAvoid_def]

private lemma card_exactSupport_lt_le {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime)
    {X : ℝ} (hX : 1 ≤ X) :
    (((Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S)).card : ℝ) ≤
      (Real.log X / Real.log 2) ^ S.card := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  set U := (Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S)
  set N := ⌊Real.log X / Real.log 2⌋₊
  let T : Finset (↥S → ℕ) := Fintype.piFinset (fun _ : ↥S ↦ Finset.Icc 1 N)
  let φ : ℕ → (↥S → ℕ) := fun u s ↦ u.factorization s.1
  have hmaps : Set.MapsTo φ (U : Set ℕ) (T : Set (↥S → ℕ)) := by
    intro u hu
    simp only [Finset.mem_coe, U, Finset.mem_filter, mem_Ico_one_ceil_iff,
      T, Fintype.mem_piFinset, Finset.mem_Icc] at hu ⊢
    obtain ⟨⟨hu1, huX⟩, hu_supp⟩ := hu
    intro ⟨s, hs⟩
    have hs_prime : s.Prime := hS s hs
    have hs_mem : s ∈ u.primeFactors := hu_supp ▸ hs
    have ha1 : 1 ≤ u.factorization s :=
      hs_prime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hs_mem)
    have hpow_le : s ^ u.factorization s ≤ u := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd u s)
    have hpow_lt : ((s ^ u.factorization s : ℕ) : ℝ) < X :=
      (Nat.cast_le.mpr hpow_le).trans_lt huX
    rw [Nat.cast_pow] at hpow_lt
    have hlog_pow : Real.log ((2 : ℝ) ^ u.factorization s) < Real.log X := by
      have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs_prime.two_le
      have h2_lt : (2 : ℝ) ^ u.factorization s < X :=
        lt_of_le_of_lt (pow_le_pow_left₀ zero_le_two hs2 _) hpow_lt
      exact Real.log_lt_log (pow_pos zero_lt_two _) h2_lt
    rw [Real.log_pow] at hlog_pow
    exact ⟨ha1, Nat.le_floor ((le_div_iff₀ hlog2).mpr hlog_pow.le)⟩
  have hinj : Set.InjOn φ (U : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, U, Finset.mem_filter, mem_Ico_one_ceil_iff] at hu₁ hu₂
    have hcongr : ∀ s ∈ S, u₁.factorization s = u₂.factorization s := fun s hs ↦
      congrFun heq ⟨s, hs⟩
    have hu₁_ne : u₁ ≠ 0 := by omega
    have hu₂_ne : u₂ ≠ 0 := by omega
    calc u₁ = ∏ s ∈ u₁.primeFactors, s ^ u₁.factorization s :=
          Nat.prod_primeFactors_pow_factorization hu₁_ne
      _ = ∏ s ∈ S, s ^ u₁.factorization s := by rw [hu₁.2]
      _ = ∏ s ∈ S, s ^ u₂.factorization s :=
          Finset.prod_congr rfl fun s hs ↦ by rw [hcongr s hs]
      _ = ∏ s ∈ u₂.primeFactors, s ^ u₂.factorization s := by rw [hu₂.2]
      _ = u₂ := (Nat.prod_primeFactors_pow_factorization hu₂_ne).symm
  have hcard_le : U.card ≤ N ^ S.card := by
    have h1 := Finset.card_le_card_of_injOn φ hmaps hinj
    have hT : T.card = N ^ S.card := by
      simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, Nat.card_Icc, add_tsub_cancel_right]
    exact h1.trans_eq hT
  have hN_le : (N : ℝ) ≤ Real.log X / Real.log 2 :=
    Nat.floor_le (div_nonneg hlogX_nn hlog2.le)
  calc (U.card : ℝ) ≤ (N : ℝ) ^ S.card := by exact_mod_cast hcard_le
    _ ≤ (Real.log X / Real.log 2) ^ S.card :=
        pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le S.card

private lemma tendsto_piEqAvoid_div_landauScale {j : ℕ} (hj : 1 ≤ j) {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) {u : ℕ} (hu : 1 ≤ u) :
    Tendsto (fun X : ℝ ↦ (piEqAvoid j S (X / u) : ℝ) / landauScale j X -
      (u : ℝ)⁻¹ / ((j - 1).factorial : ℝ)) atTop (nhds 0) := by
  let fac : ℝ := ((j - 1).factorial : ℝ)
  have hfac_pos : 0 < fac := Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu
  have h1 : (fun Y : ℝ ↦ (piEqAvoid j S Y : ℝ)) ~[atTop]
      (fun Y : ℝ ↦ landauScale j Y / fac) :=
    (piEqAvoid_isEquivalent_piEq hj hS).trans (piEq_isEquivalent_landau hj)
  have h2 := h1.comp_tendsto (tendsto_id.atTop_div_const hu_pos)
  have h3 : (fun X : ℝ ↦ landauScale j (X / u) / fac) ~[atTop]
      (fun X : ℝ ↦ ((u : ℝ)⁻¹ / fac) * landauScale j X) := by
    have hrefl : (fun _ : ℝ ↦ fac) ~[atTop] (fun _ : ℝ ↦ fac) := Asymptotics.IsEquivalent.refl
    have hdiv := (landauScale_div_isEquivalent j hu_pos).div hrefl
    refine hdiv.congr_right (Eventually.of_forall fun X ↦ ?_)
    dsimp only [Pi.div_apply]
    ring
  have h4 := h2.trans h3
  let α : ℝ := (u : ℝ)⁻¹ / fac
  have hα_pos : 0 < α := by positivity
  have hden_ne : ∀ᶠ X : ℝ in atTop, α * landauScale j X ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    exact (mul_pos hα_pos (landauScale_pos j hX)).ne'
  have h5 := (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp h4
  have h6 : Tendsto (fun X : ℝ ↦ (piEqAvoid j S (X / u) : ℝ) / landauScale j X)
      atTop (nhds α) := by
    have hmul := h5.const_mul α
    rw [mul_one] at hmul
    refine hmul.congr' (Eventually.of_forall fun X ↦ ?_)
    dsimp only [Function.comp_apply, Pi.div_apply, id_eq]
    have hα_ne : α ≠ 0 := hα_pos.ne'
    rw [mul_div_assoc', mul_div_mul_left _ _ hα_ne]
  simpa [α] using h6.sub_const α

private lemma sum_mid_piEqAvoid_div_landauScale_le {j : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) {M : ℕ} {C₁ X_win X : ℝ} (hC₁_pos : 0 < C₁)
    (hX_win : Real.exp (Real.exp 2) ≤ X_win) (hX : X_win ≤ X)
    (hwin : ∀ X ≥ X_win, ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      (piLe j Y : ℝ) / Y ≤ C₁ * ((Real.log (Real.log X)) ^ (j - 1) / Real.log X)) :
    let U₂ := ((Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S)).filter
      (fun u ↦ M < u ∧ (u : ℝ) ≤ Real.sqrt X)
    let f_u : ℕ → ℝ := fun u ↦ if 1 ≤ u ∧ u.primeFactors = S then (u : ℝ)⁻¹ else 0
    ∑ u ∈ U₂, (piEqAvoid j S (X / u) : ℝ) / landauScale j X ≤
      C₁ * (anchorWeight S - ∑ u ∈ Finset.range (M + 1), f_u u) := by
  intro U₂ f_u
  have hX_exp2 : Real.exp (Real.exp 2) ≤ X := hX_win.trans hX
  have hX_exp1 : Real.exp 1 < X :=
    (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num))).trans_le hX_exp2
  have hX_pos : 0 < X := (Real.exp_pos 1).trans hX_exp1
  have hscale_pos : 0 < landauScale j X := landauScale_pos j hX_exp1
  have hf_hasSum : HasSum f_u (anchorWeight S) := hasSum_inv_exactSupport hS
  have hf_summable : Summable f_u := hf_hasSum.summable
  have hf_nn : ∀ u, 0 ≤ f_u u := fun u ↦ by dsimp only [f_u]; split_ifs <;> positivity
  have hbound_term : ∀ u ∈ U₂,
      (piEqAvoid j S (X / u) : ℝ) / landauScale j X ≤ C₁ * f_u u := by
    intro u hu
    simp only [U₂, Finset.mem_filter, mem_Ico_one_ceil_iff] at hu
    obtain ⟨⟨⟨hu1, _⟩, huS⟩, _, hu_sqrt⟩ := hu
    have hu_ge1 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have hu_pos : (0 : ℝ) < u := by linarith
    set Y := X / u
    have hY_lo : Real.sqrt X ≤ Y := by
      rw [le_div_iff₀ hu_pos]
      calc Real.sqrt X * u ≤ Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_left hu_sqrt (Real.sqrt_nonneg X)
        _ = X := Real.mul_self_sqrt hX_pos.le
    have hY_hi : Y ≤ X := div_le_self hX_pos.le hu_ge1
    have hY_pos : 0 < Y := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hY_lo
    have hpi_le : (piEqAvoid j S Y : ℝ) ≤ (piLe j Y : ℝ) := by
      exact_mod_cast (piEqAvoid_le_piEq j S Y).trans (piEq_le_piLe j Y)
    have hwin_Y := hwin X hX Y hY_lo hY_hi
    rw [div_le_iff₀ hY_pos] at hwin_Y
    have hle_C₁ : (piEqAvoid j S Y : ℝ) ≤ C₁ * (u : ℝ)⁻¹ * landauScale j X := by
      calc (piEqAvoid j S Y : ℝ) ≤ (piLe j Y : ℝ) := hpi_le
        _ ≤ C₁ * ((Real.log (Real.log X)) ^ (j - 1) / Real.log X) * Y := hwin_Y
        _ = C₁ * (u : ℝ)⁻¹ * (X / Real.log X * (Real.log (Real.log X)) ^ (j - 1)) := by
            simp only [Y]; ring
        _ = C₁ * (u : ℝ)⁻¹ * landauScale j X := by rw [landauScale_def]
    have hdiv := (div_le_iff₀ hscale_pos).mpr hle_C₁
    rwa [show f_u u = (u : ℝ)⁻¹ from ite_eq_left ⟨hu1, huS⟩]
  have hsum_U₂_le : ∑ u ∈ U₂, f_u u ≤ anchorWeight S - ∑ u ∈ Finset.range (M + 1), f_u u := by
    let B : Finset ℕ := U₂.image (fun u ↦ u - (M + 1))
    have himg : ∑ k ∈ B, f_u (k + (M + 1)) = ∑ u ∈ U₂, f_u u := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huM : M < u := (Finset.mem_filter.mp hu).2.1
        rw [Nat.sub_add_cancel (by omega)]
      · intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 : M < u₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2.1
        have h2 : M < u₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2.1
        omega
    have hB_le : ∑ k ∈ B, f_u (k + (M + 1)) ≤ ∑' k : ℕ, f_u (k + (M + 1)) := by
      have hshift_sum : Summable (fun k : ℕ ↦ f_u (k + (M + 1))) :=
        hf_summable.comp_injective (add_left_injective (M + 1))
      exact hshift_sum.sum_le_tsum B (fun k _ ↦ hf_nn _)
    have hadd := hf_summable.sum_add_tsum_nat_add (M + 1)
    rw [hf_hasSum.tsum_eq] at hadd
    linarith
  calc ∑ u ∈ U₂, (piEqAvoid j S (X / u) : ℝ) / landauScale j X
      ≤ ∑ u ∈ U₂, C₁ * f_u u := Finset.sum_le_sum hbound_term
    _ = C₁ * ∑ u ∈ U₂, f_u u := (Finset.mul_sum _ _ _).symm
    _ ≤ C₁ * (anchorWeight S - ∑ u ∈ Finset.range (M + 1), f_u u) :=
        mul_le_mul_of_nonneg_left hsum_U₂_le hC₁_pos.le

private lemma sum_high_piEqAvoid_div_landauScale_le {j : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (M : ℕ) {X : ℝ} (hX_exp1 : Real.exp 1 < X) :
    let U₃ := ((Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S)).filter
      (fun u ↦ M < u ∧ Real.sqrt X < (u : ℝ))
    ∑ u ∈ U₃, (piEqAvoid j S (X / u) : ℝ) / landauScale j X ≤
      (Real.log X / Real.log 2) ^ S.card * Real.sqrt X / landauScale j X := by
  intro U₃
  have hX_pos : 0 < X := (Real.exp_pos 1).trans hX_exp1
  have hX1 : (1 : ℝ) ≤ X := (Real.one_le_exp (by norm_num)).trans hX_exp1.le
  have hscale_pos : 0 < landauScale j X := landauScale_pos j hX_exp1
  have hterm_le : ∀ u ∈ U₃, (piEqAvoid j S (X / u) : ℝ) ≤ Real.sqrt X := by
    intro u hu
    simp only [U₃, Finset.mem_filter, mem_Ico_one_ceil_iff] at hu
    obtain ⟨_, _, hu_gt⟩ := hu
    have hdiv_lt : X / u < Real.sqrt X := by
      have h1 : X / u < X / Real.sqrt X :=
        div_lt_div_of_pos_left hX_pos (Real.sqrt_pos.mpr hX_pos) hu_gt
      have hsq : X / Real.sqrt X = Real.sqrt X := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hX_pos).ne', Real.mul_self_sqrt hX_pos.le]
      linarith
    have hIco_le : (Finset.Ico 1 ⌈X / u⌉₊).card ≤ (Finset.Ico 1 ⌈Real.sqrt X⌉₊).card :=
      Finset.card_le_card (Finset.Ico_subset_Ico_right (Nat.ceil_mono hdiv_lt.le))
    have hsqrt_card : ((Finset.Ico 1 ⌈Real.sqrt X⌉₊).card : ℝ) ≤ Real.sqrt X := by
      rw [Nat.card_Ico]
      have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
      have hlt : (⌈Real.sqrt X⌉₊ : ℝ) < Real.sqrt X + 1 := Nat.ceil_lt_add_one hs0.le
      rcases le_or_gt 1 ⌈Real.sqrt X⌉₊ with h1 | h1
      · rw [Nat.cast_sub h1, Nat.cast_one]; linarith
      · rw [show ⌈Real.sqrt X⌉₊ - 1 = 0 by omega, Nat.cast_zero]; exact hs0.le
    have hpi_le : piEqAvoid j S (X / u) ≤ (Finset.Ico 1 ⌈X / u⌉₊).card := by
      rw [piEqAvoid_def]; exact Finset.card_filter_le _ _
    exact ((by exact_mod_cast hpi_le.trans hIco_le :
      (piEqAvoid j S (X / u) : ℝ) ≤ (Finset.Ico 1 ⌈Real.sqrt X⌉₊).card)).trans hsqrt_card
  have hU₃_card : (U₃.card : ℝ) ≤ (Real.log X / Real.log 2) ^ S.card :=
    (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
      (U₃.card : ℝ) ≤ ((Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S)).card).trans
      (card_exactSupport_lt_le hS hX1)
  calc ∑ u ∈ U₃, (piEqAvoid j S (X / u) : ℝ) / landauScale j X
      = (∑ u ∈ U₃, (piEqAvoid j S (X / u) : ℝ)) / landauScale j X := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ (∑ _u ∈ U₃, Real.sqrt X) / landauScale j X :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hterm_le) hscale_pos.le
    _ = (U₃.card : ℝ) * Real.sqrt X / landauScale j X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log X / Real.log 2) ^ S.card * Real.sqrt X / landauScale j X :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hU₃_card (Real.sqrt_nonneg X)) hscale_pos.le

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s his ih =>
      have hi : Tendsto (f i) l (nhds 0) := hf i (Finset.mem_insert_self i s)
      have hs : Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (nhds 0) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sum_insert his, add_zero] using hi.add hs

private lemma sum_Icc_exactSupport_eq_range (S : Finset ℕ) (M : ℕ) :
    ∑ u ∈ (Finset.Icc 1 M).filter (fun u ↦ u.primeFactors = S), (u : ℝ)⁻¹ =
      ∑ u ∈ Finset.range (M + 1), if 1 ≤ u ∧ u.primeFactors = S then (u : ℝ)⁻¹ else 0 := by
  have hIcc : Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hM'⟩ ↦ ⟨u - 1, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩
  rw [Finset.sum_filter, Finset.sum_range_succ']
  have hf0 : (if 1 ≤ 0 ∧ (0 : ℕ).primeFactors = S then ((0 : ℕ) : ℝ)⁻¹ else 0) = 0 := by simp
  rw [hf0, add_zero, hIcc, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma piEqWithAnchors_eq_split_sum {K : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hSK : S.card < K) (M : ℕ) {X : ℝ} (hXM : (M : ℝ) + 1 ≤ X) :
    let j := K - S.card
    let U := (Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S)
    let U_le := (Finset.Icc 1 M).filter (fun u ↦ u.primeFactors = S)
    let U₂ := U.filter (fun u ↦ M < u ∧ (u : ℝ) ≤ Real.sqrt X)
    let U₃ := U.filter (fun u ↦ M < u ∧ Real.sqrt X < (u : ℝ))
    (piEqWithAnchors K S X : ℝ) / landauScale j X =
      ∑ u ∈ U_le, (piEqAvoid j S (X / u) : ℝ) / landauScale j X +
        ∑ u ∈ U₂, (piEqAvoid j S (X / u) : ℝ) / landauScale j X +
          ∑ u ∈ U₃, (piEqAvoid j S (X / u) : ℝ) / landauScale j X := by
  intro j U U_le U₂ U₃
  have hU₁_eq : U.filter (fun u ↦ u ≤ M) = U_le := by
    ext u
    simp only [U, U_le, Finset.mem_filter, mem_Ico_one_ceil_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hu1, _⟩, huS⟩, huM⟩; exact ⟨⟨hu1, huM⟩, huS⟩
    · rintro ⟨⟨hu1, huM⟩, huS⟩
      have hu_le : (u : ℝ) ≤ M := by exact_mod_cast huM
      exact ⟨⟨⟨hu1, by linarith⟩, huS⟩, huM⟩
  have h1 := (Finset.sum_filter_add_sum_filter_not U (fun u ↦ u ≤ M)
    (fun u ↦ piEqAvoid j S (X / u))).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not (U.filter (fun u ↦ ¬ u ≤ M))
    (fun (u : ℕ) ↦ (u : ℝ) ≤ Real.sqrt X) (fun u ↦ piEqAvoid j S (X / u))).symm
  have hU₂_eq : (U.filter (fun u ↦ ¬ u ≤ M)).filter (fun (u : ℕ) ↦ (u : ℝ) ≤ Real.sqrt X) =
      U₂ := by
    ext u; simp only [Finset.mem_filter, U₂]; exact ⟨fun ⟨⟨h, hM'⟩, hs⟩ ↦
      ⟨h, Nat.lt_of_not_le hM', hs⟩, fun ⟨h, hM', hs⟩ ↦ ⟨⟨h, not_le.mpr hM'⟩, hs⟩⟩
  have hU₃_eq : (U.filter (fun u ↦ ¬ u ≤ M)).filter
      (fun (u : ℕ) ↦ ¬ (u : ℝ) ≤ Real.sqrt X) = U₃ := by
    ext u; simp only [Finset.mem_filter, U₃]; exact ⟨fun ⟨⟨h, hM'⟩, hs⟩ ↦
      ⟨h, Nat.lt_of_not_le hM', lt_of_not_ge hs⟩,
      fun ⟨h, hM', hs⟩ ↦ ⟨⟨h, not_le.mpr hM'⟩, not_le.mpr hs⟩⟩
  rw [hU₂_eq, hU₃_eq] at h2
  have hcast :
      (piEqWithAnchors K S X : ℝ) =
        ∑ u ∈ U_le, (piEqAvoid j S (X / u) : ℝ) +
          ∑ u ∈ U₂, (piEqAvoid j S (X / u) : ℝ) +
            ∑ u ∈ U₃, (piEqAvoid j S (X / u) : ℝ) := by
    have hsum_nat : piEqWithAnchors K S X = ∑ u ∈ U, piEqAvoid j S (X / u) :=
      piEqWithAnchors_eq_sum_piEqAvoid hS hSK.le X
    rw [hsum_nat, h1, h2, hU₁_eq, ← add_assoc]
    push_cast; rfl
  rw [hcast, add_div, add_div]; simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma tendsto_piEqWithAnchors_div_landauScale {K : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hSK : S.card < K) :
    Tendsto (fun X : ℝ ↦ (piEqWithAnchors K S X : ℝ) / landauScale (K - S.card) X)
      atTop (nhds (anchorWeight S / ((K - S.card - 1).factorial : ℝ))) := by
  set j := K - S.card
  have hj : 1 ≤ j := by omega
  let fac : ℝ := ((j - 1).factorial : ℝ)
  have hfac_pos : 0 < fac := Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))
  let f_u : ℕ → ℝ := fun u ↦ if 1 ≤ u ∧ u.primeFactors = S then (u : ℝ)⁻¹ else 0
  have hf_hasSum : HasSum f_u (anchorWeight S) := hasSum_inv_exactSupport hS
  obtain ⟨C₁, hC₁_pos, X_win, hX_win, hwin⟩ := exists_piLe_div_le_window hj
  have hlim_sqrt :
      Tendsto (fun X : ℝ ↦ (Real.log X / Real.log 2) ^ S.card * Real.sqrt X / landauScale j X)
        atTop (nhds 0) := by
    have h1 := ((Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX h0
      exact absurd h0 (landauScale_pos j hX).ne')).mp
      (isLittleO_pow_log_mul_sqrt_landauScale S.card j)).const_mul ((Real.log 2)⁻¹ ^ S.card)
    rw [mul_zero] at h1
    refine h1.congr' (Eventually.of_forall fun X ↦ ?_)
    simp only [div_eq_mul_inv, mul_pow]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 4 * fac) (ε / (4 * C₁))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf_hasSum.tendsto_sum_nat δ hδ_pos
  have hsum_le_anchor : ∑ u ∈ Finset.range (M + 1), f_u u ≤ anchorWeight S := by
    rw [← hf_hasSum.tsum_eq]
    exact hf_hasSum.summable.sum_le_tsum _ fun u _ ↦ by dsimp only [f_u]; split_ifs <;> positivity
  have htail_lt : anchorWeight S - ∑ u ∈ Finset.range (M + 1), f_u u < δ := by
    have hM_dist := hM (M + 1) (Nat.le_succ M)
    rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsum_le_anchor), neg_sub] at hM_dist
  let U_le : Finset ℕ := (Finset.Icc 1 M).filter (fun u ↦ u.primeFactors = S)
  have hU_le_sum : ∑ u ∈ U_le, (u : ℝ)⁻¹ = ∑ u ∈ Finset.range (M + 1), f_u u :=
    sum_Icc_exactSupport_eq_range S M
  have hterm2 : |(∑ u ∈ U_le, (u : ℝ)⁻¹ - anchorWeight S) / fac| < ε / 4 := by
    rw [hU_le_sum, abs_div, abs_of_pos hfac_pos, div_lt_iff₀ hfac_pos,
      abs_of_nonpos (sub_nonpos.mpr hsum_le_anchor), neg_sub]
    exact htail_lt.trans_le (min_le_left _ _)
  have hlim_U_le :
      Tendsto (fun X : ℝ ↦ ∑ u ∈ U_le,
          ((piEqAvoid j S (X / u) : ℝ) / landauScale j X - (u : ℝ)⁻¹ / fac))
        atTop (nhds 0) :=
    tendsto_finset_sum_zero U_le fun u hu ↦
      tendsto_piEqAvoid_div_landauScale hj hS (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hlim_U_le (ε / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hlim_sqrt (ε / 4) (by positivity)
  refine ⟨max (max X_win X₁) (max X₂ ((M : ℝ) + 1)), fun X hX ↦ ?_⟩
  have hX_win' : X_win ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX_exp1 : Real.exp 1 < X :=
    (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (by norm_num))).trans_le (hX_win.trans hX_win')
  have hscale_pos : 0 < landauScale j X := landauScale_pos j hX_exp1
  have hX_X1 : X₁ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_X2 : X₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX_M : (M : ℝ) + 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  set U := (Finset.Ico 1 ⌈X⌉₊).filter (fun u ↦ u.primeFactors = S)
  set U₂ := U.filter (fun u ↦ M < u ∧ (u : ℝ) ≤ Real.sqrt X)
  set U₃ := U.filter (fun u ↦ M < u ∧ Real.sqrt X < (u : ℝ))
  have hsplit := piEqWithAnchors_eq_split_sum hS hSK M hX_M
  set t1 := ∑ u ∈ U_le, ((piEqAvoid j S (X / u) : ℝ) / landauScale j X - (u : ℝ)⁻¹ / fac)
  set t2 := (∑ u ∈ U_le, (u : ℝ)⁻¹ - anchorWeight S) / fac
  set t3 := ∑ u ∈ U₂, (piEqAvoid j S (X / u) : ℝ) / landauScale j X
  set t4 := ∑ u ∈ U₃, (piEqAvoid j S (X / u) : ℝ) / landauScale j X
  have hterm1 : |t1| < ε / 4 := by
    have hdist := hX₁ X hX_X1; rwa [Real.dist_eq, sub_zero] at hdist
  have hterm3 : |t3| < ε / 4 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hscale_pos.le)]
    have hle := sum_mid_piEqAvoid_div_landauScale_le hS (M := M) hC₁_pos hX_win hX_win' hwin
    calc t3 ≤ C₁ * (anchorWeight S - ∑ u ∈ Finset.range (M + 1), f_u u) := hle
      _ < C₁ * δ := mul_lt_mul_of_pos_left htail_lt hC₁_pos
      _ ≤ C₁ * (ε / (4 * C₁)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁_pos.le
      _ = ε / 4 := by field_simp
  have hterm4 : |t4| < ε / 4 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hscale_pos.le)]
    have hle := sum_high_piEqAvoid_div_landauScale_le hS (j := j) M hX_exp1
    have hdist_sqrt := hX₂ X hX_X2; rw [Real.dist_eq, sub_zero] at hdist_sqrt
    exact hle.trans_lt (lt_of_le_of_lt (le_abs_self _) hdist_sqrt)
  have hcomb :
      (piEqWithAnchors K S X : ℝ) / landauScale j X - anchorWeight S / fac = t1 + t2 + t3 + t4 := by
    have hsum_fac : (∑ u ∈ U_le, (u : ℝ)⁻¹) / fac = ∑ u ∈ U_le, (u : ℝ)⁻¹ / fac := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hsplit]
    dsimp only [t1, t2, t3, t4]
    rw [Finset.sum_sub_distrib, sub_div, hsum_fac]; ring
  rw [Real.dist_eq, hcomb]
  have h12 := abs_add_le t1 t2
  have h123 := abs_add_le (t1 + t2) t3
  have h1234 := abs_add_le (t1 + t2 + t3) t4
  linarith

/-- Fixed anchor set asymptotic (`\label{lem:fixed-anchors}`, `\eqref{eq:fixed-anchor-asymptotic}`):
for a finite prime set `S` and `K > S.card`,
`piEqWithAnchors K S X ~ (anchorWeight S / (K - S.card - 1)!) * landauScale (K - S.card) X`. -/
theorem piEqWithAnchors_isEquivalent {K : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hSK : S.card < K) :
    (fun X : ℝ ↦ (piEqWithAnchors K S X : ℝ)) ~[Filter.atTop]
      (fun X : ℝ ↦ (anchorWeight S / ((K - S.card - 1).factorial : ℝ)) *
        landauScale (K - S.card) X) := by
  let c : ℝ := anchorWeight S / ((K - S.card - 1).factorial : ℝ)
  have hc_pos : 0 < c :=
    div_pos (anchorWeight_pos hS) (by exact_mod_cast Nat.factorial_pos (K - S.card - 1))
  have hden_ne : ∀ᶠ X : ℝ in atTop, c * landauScale (K - S.card) X ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    exact (mul_pos hc_pos (landauScale_pos (K - S.card) hX)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hden_ne]
  have hlim := ((tendsto_piEqWithAnchors_div_landauScale hS hSK).div_const c)
  rw [div_self hc_pos.ne'] at hlim
  refine hlim.congr' (Eventually.of_forall fun X ↦ ?_)
  dsimp only [Pi.div_apply]; rw [div_div, mul_comm (landauScale (K - S.card) X) c]

/-- Cumulative fixed anchor set asymptotic (`\label{lem:fixed-anchors}`,
`\eqref{eq:fixed-anchor-asymptotic}`): for a finite prime set `S` and `K > S.card`,
`piLeWithAnchors K S X ~ (anchorWeight S / (K - S.card - 1)!) * landauScale (K - S.card) X`. -/
theorem piLeWithAnchors_isEquivalent {K : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hSK : S.card < K) :
    (fun X : ℝ ↦ (piLeWithAnchors K S X : ℝ)) ~[Filter.atTop]
      (fun X : ℝ ↦ (anchorWeight S / ((K - S.card - 1).factorial : ℝ)) *
        landauScale (K - S.card) X) := by
  set j := K - S.card
  let c : ℝ := anchorWeight S / ((j - 1).factorial : ℝ)
  have hc_pos : 0 < c :=
    div_pos (anchorWeight_pos hS) (by exact_mod_cast Nat.factorial_pos (j - 1))
  let mainTerm : ℝ → ℝ := fun X ↦ c * landauScale j X
  have hmain : (fun X : ℝ ↦ (piEqWithAnchors K S X : ℝ)) ~[atTop] mainTerm :=
    piEqWithAnchors_isEquivalent hS hSK
  have hrankS : (fun X : ℝ ↦ (piEqWithAnchors S.card S X : ℝ)) =o[atTop] mainTerm := by
    have hlog_o : (fun X : ℝ ↦ (Real.log X / Real.log 2) ^ S.card) =o[atTop] landauScale j := by
      have h1 := (isLittleO_pow_log_landauScale S.card j).const_mul_left ((Real.log 2)⁻¹ ^ S.card)
      exact h1.congr_left fun X ↦ by rw [div_eq_mul_inv, mul_pow]; ring
    have hbound_O :
        (fun X : ℝ ↦ (piEqWithAnchors S.card S X : ℝ)) =O[atTop]
          (fun X : ℝ ↦ (Real.log X / Real.log 2) ^ S.card) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
      have hset :
          (Finset.Ico 1 ⌈X⌉₊).filter
              (fun m ↦ S ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m = S.card) =
            (Finset.Ico 1 ⌈X⌉₊).filter (fun m ↦ m.primeFactors = S) := by
        ext m; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hm, hSm, hcard⟩ ↦ ?_, fun ⟨hm, heq⟩ ↦ ?_⟩
        · rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hcard
          exact ⟨hm, (Finset.eq_of_subset_of_card_le hSm hcard.le).symm⟩
        · rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, heq]
          exact ⟨hm, Subset.rfl, rfl⟩
      have hle : (piEqWithAnchors S.card S X : ℝ) ≤ (Real.log X / Real.log 2) ^ S.card := by
        rw [piEqWithAnchors_def, hset]; exact card_exactSupport_lt_le hS hX
      rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (pow_nonneg (div_nonneg hlogX_nn hlog2.le) _)]
      exact hle
    exact (hbound_O.trans_isLittleO hlog_o).const_mul_right hc_pos.ne'
  have hmid :
      (fun X : ℝ ↦ ∑ r ∈ Finset.Ico (S.card + 1) K, (piEqWithAnchors r S X : ℝ)) =o[atTop]
        mainTerm := by
    have heach : ∀ r ∈ Finset.Ico (S.card + 1) K,
        (fun X : ℝ ↦ (piEqWithAnchors r S X : ℝ)) =o[atTop] mainTerm := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      let cr : ℝ := anchorWeight S / ((r - S.card - 1).factorial : ℝ)
      have hO :
          (fun X : ℝ ↦ (piEqWithAnchors r S X : ℝ)) =O[atTop] landauScale (r - S.card) :=
        (piEqWithAnchors_isEquivalent hS hr.1).isBigO.trans
          ((Asymptotics.isBigO_refl (landauScale (r - S.card)) atTop).const_mul_left cr)
      exact (hO.trans_isLittleO (isLittleO_landauScale_of_lt (by omega) (by omega))).const_mul_right
        hc_pos.ne'
    exact (Asymptotics.IsLittleO.sum heach).congr_left fun X ↦
      Finset.sum_apply X (Finset.Ico (S.card + 1) K) _
  have hsum_eq :
      (fun X : ℝ ↦ (piLeWithAnchors K S X : ℝ)) =
        (fun X : ℝ ↦ (piEqWithAnchors K S X : ℝ)) +
          ((fun X : ℝ ↦ (piEqWithAnchors S.card S X : ℝ)) +
            fun X : ℝ ↦ ∑ r ∈ Finset.Ico (S.card + 1) K, (piEqWithAnchors r S X : ℝ)) := by
    ext X; dsimp only [Pi.add_apply]
    have hIcc : Finset.Icc S.card K = insert K (insert S.card (Finset.Ico (S.card + 1) K)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hK_not : K ∉ insert S.card (Finset.Ico (S.card + 1) K) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hS_not : S.card ∉ Finset.Ico (S.card + 1) K := by simp only [Finset.mem_Ico]; omega
    rw [piLeWithAnchors_eq_sum_piEqWithAnchors, hIcc, Finset.sum_insert hK_not,
      Finset.sum_insert hS_not]
    push_cast; rfl
  rw [hsum_eq]; exact hmain.add_isLittleO (hrankS.add hmid)

end EnotsWolley
