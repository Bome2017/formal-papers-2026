module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Prashant Gokhale, Sarvagya
   Jain, Adam Kieżun, "Asymptotic Behavior of Iterated Sets of Remainders", arXiv:2609.24412,
   https://arxiv.org/abs/2609.24412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2609_24412.LimInfLimSup

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2609_24412.EngelThreeBand
import Papers.arxiv_2609_24412.LengthLowerBounds

/-!
# Convergence for $j = 1$ and Non-Convergence for $j \ge 2$ of Engel Remainder Sets

This module establishes the asymptotic behavior of the normalized Engel remainder-set sizes
$t_j(n) / n$ using standard Lean axioms:

- For $j = 1$ (Proposition 5.3): evaluates $\alpha_E(1, t) = \beta_E(1, t) =
  1 - \prod_{p \le t} (1 - 1/p)$, proves the summation-by-parts prime-series identity, and
  concludes that $\lim_{n \to \infty} t_1(n) / n$ exists and equals both infinite series.
- Two-sided quantitative bounds (Proposition 5.5): proves
  $3 / 2^{j+1} - 1 / (2 \cdot 3^j) \le \liminf t_j(n)/n \le \limsup t_j(n)/n < 2^{(1-j)/2}$.
- Main Engel theorem (Theorem 1.4): combines the three-band gap from `EngelThreeBand` with the
  above results to prove $\Delta_j^E \ge 1 / (24 \cdot 3^j)$, nonexistence of
  $\lim_{n \to \infty} t_j(n)/n$ for $j \ge 2$, the two-sided bounds, and convergence for $j = 1$.

## Main declarations

- **Case $j = 1$ (Proposition 5.3)**: `engelOnePrimeProd`, `engelOnePrimeProd_def`,
  `engelData_one_eq`, `engelModulus_one`, `engelAlpha_one`, `engelBeta_one_eq_engelAlpha_one`,
  `engel_one_series_eq_prime_tsum`, `tendsto_engelCard_one_div`, `prop_limit_engel_one`.
- **Quantitative bounds (Proposition 5.5)**: `engelAlpha_two`, `liminf_engelCard_div_ge`,
  `limsup_engelCard_div_lt`, `prop_bounds_engel_liminf_limsup`.
- **Main theorem (Theorem 1.4)**: `engelDelta_ge`, `not_exists_tendsto_engelCard_div`,
  `thm_nonconvergence_engel`.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 1, Theorem 1.4: `thm_nonconvergence_engel`,
  `engelDelta_ge`, `not_exists_tendsto_engelCard_div`.
- Section 5, Proposition 5.3:
  `prop_limit_engel_one`, `engelAlpha_one`, `engelBeta_one_eq_engelAlpha_one`,
  `engel_one_series_eq_prime_tsum`, `tendsto_engelCard_one_div`.
- Section 5, Proposition 5.5:
  `prop_bounds_engel_liminf_limsup`, `engelAlpha_two`, `liminf_engelCard_div_ge`,
  `limsup_engelCard_div_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24412

open Finset Filter

/-! ### 1. Proposition 5.3: Convergence and series identities for $j = 1$ -/

/-- The prime-product density $F_t = 1 - \prod_{p \le t,\, p\text{ prime}} (1 - 1/p)$. -/
noncomputable def engelOnePrimeProd (t : ℕ) : ℝ :=
  1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- Definitional unfolding of `engelOnePrimeProd`. -/
theorem engelOnePrimeProd_def (t : ℕ) :
    engelOnePrimeProd t = 1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  rfl

private lemma filter_prime_Icc_one_eq_Icc_two (t : ℕ) :
    (Finset.Icc 1 t).filter Nat.Prime = (Finset.Icc 2 t).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hpt⟩, hp⟩ ↦ ⟨⟨hp.two_le, hpt⟩, hp⟩,
    fun ⟨⟨hp2, hpt⟩, hp⟩ ↦ ⟨⟨by omega, hpt⟩, hp⟩⟩

private lemma filter_prime_Icc_one_eq_range_succ (t : ℕ) :
    (Finset.Icc 1 t).filter Nat.Prime = (Finset.range (t + 1)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun ⟨⟨_, hpt⟩, hp⟩ ↦ ⟨by omega, hp⟩,
    fun ⟨hpt, hp⟩ ↦ ⟨⟨hp.one_le, by omega⟩, hp⟩⟩

/-- For every `t`, $\mathcal{D}_E(1, t) = \{(p, []) : p \le t,\, p \text{ prime}\}$. -/
theorem engelData_one_eq (t : ℕ) :
    engelData 1 t = ((Finset.Icc 1 t).filter Nat.Prime).image (fun p ↦ (p, [])) := by
  rw [engelData_one, filter_prime_Icc_one_eq_Icc_two]

private lemma coprime_prod_of_prime_not_mem {p : ℕ} {s : Finset ℕ}
    (hp : p.Prime) (hs : ∀ q ∈ s, q.Prime) (hps : p ∉ s) :
    Nat.Coprime p (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.coprime_one_right p
  | insert q t hqt ih =>
    rw [Finset.prod_insert hqt]
    have hq : q.Prime := hs q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    have hpq : Nat.Coprime p q :=
      hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        hps ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd ▸ Finset.mem_insert_self q t)
    exact hpq.mul_right (ih ht fun h ↦ hps (Finset.mem_insert_of_mem h))

private lemma exists_mem_dvd_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ)
    (hdvd : q ∣ ∏ p ∈ S, p) : ∃ p ∈ S, q ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd hdvd hq.not_dvd_one
  | insert p s hps ih =>
    rw [Finset.prod_insert hps] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqp | hqs
    · exact ⟨p, Finset.mem_insert_self p s, hqp⟩
    · obtain ⟨r, hr, hqr⟩ := ih hqs
      exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩

private lemma lcm_id_eq_prod_of_prime (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    S.lcm id = ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.lcm_insert, Finset.prod_insert hps, ih hs, id_eq]
    exact (coprime_prod_of_prime_not_mem hp hs hps).lcm_eq_mul

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have hcop := coprime_prod_of_prime_not_mem hp hs hps
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

/-- The global modulus `engelModulus 1 t` equals the primorial $\prod_{p \le t} p$. -/
theorem engelModulus_one (t : ℕ) :
    engelModulus 1 t = ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, p := by
  rw [engelModulus_def, engelData_one_eq, Finset.lcm_image]
  have hcomp : tupleMod ∘ (fun p ↦ (p, [])) = id := by
    funext p; exact tupleMod_nil p
  rw [hcomp]
  exact lcm_id_eq_prod_of_prime _ fun _ hp ↦ (Finset.mem_filter.mp hp).2

private lemma engelAlpha_one_all (t : ℕ) : engelAlpha 1 t = engelOnePrimeProd t := by
  set S : Finset ℕ := (Finset.Icc 1 t).filter Nat.Prime
  set P : ℕ := engelModulus 1 t
  have hP_eq : P = ∏ p ∈ S, p := engelModulus_one t
  have hP_pos : 0 < P := engelModulus_pos 1 t
  have : NeZero P := ⟨hP_pos.ne'⟩
  have hS_prime : ∀ p ∈ S, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hmem_compl : ∀ x : ZMod P, x ∉ engelResidueUnion 1 t 0 ↔ P.Coprime x.val := by
    intro x
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_zero hP_pos, engelData_one_eq]
    constructor
    · intro hx
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hqP : q ∣ P := hq_dvd.trans (Nat.gcd_dvd_left P x.val)
      have hqx : q ∣ x.val := hq_dvd.trans (Nat.gcd_dvd_right P x.val)
      rw [hP_eq] at hqP
      obtain ⟨p, hpS, hqp⟩ := exists_mem_dvd_of_prime_dvd_prod hq_prime S hqP
      have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime (hS_prime p hpS)).mp hqp
      subst hpeq
      refine hx ⟨(q, []), Finset.mem_image_of_mem _ hpS, ?_⟩
      rw [tupleMod_nil, Int.modEq_zero_iff_dvd]
      exact Int.natCast_dvd_natCast.mpr hqx
    · intro hcop ⟨d, hd, hmod⟩
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hd
      rw [tupleMod_nil, Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast] at hmod
      have hpP : p ∣ P := hP_eq ▸ Finset.dvd_prod_of_mem _ hpS
      have hpgcd : p ∣ Nat.gcd P x.val := Nat.dvd_gcd hpP hmod
      rw [hcop.gcd_eq_one] at hpgcd
      exact (hS_prime p hpS).not_dvd_one hpgcd
  have hcompl_card : (Finset.univ \ engelResidueUnion 1 t 0).card = P.totient := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), (hmem_compl x).mp hx.2⟩
    · intro x₁ _ x₂ _ h
      exact ZMod.val_injective P h
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨(k : ZMod P), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
        ZMod.val_natCast_of_lt hk.1⟩
      rw [hmem_compl, ZMod.val_natCast_of_lt hk.1]
      exact hk.2
  have hsum_card : (engelResidueUnion 1 t 0).card + P.totient = P := by
    rw [← hcompl_card, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, ZMod.card]
  have htot_div : (P.totient : ℝ) / (P : ℝ) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    rw [hP_eq, totient_prod_primes S hS_prime, Nat.cast_prod, Nat.cast_prod,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS_prime p hp).pos
    rw [Nat.cast_sub (hS_prime p hp).one_le, Nat.cast_one, sub_div, div_self hp_pos.ne']
  rw [engelAlpha_def, engelLocalDensity_def, engelOnePrimeProd_def]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  have hcard_real : ((engelResidueUnion 1 t 0).card : ℝ) = (P : ℝ) - (P.totient : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hsum_card; push_cast at h; linarith
  rw [hcard_real, sub_div, div_self hP_ne, htot_div]

/-- For every `t ≥ 2`, $\alpha_E(1, t) = 1 - \prod_{p \le t} (1 - 1/p)$. -/
theorem engelAlpha_one {t : ℕ} (_ht : 2 ≤ t) :
    engelAlpha 1 t = 1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
  engelAlpha_one_all t

/-- For every `t ≥ 2`, $\beta_E(1, t) = \alpha_E(1, t)$ via translation by `1` in `ZMod P_t`. -/
theorem engelBeta_one_eq_engelAlpha_one {t : ℕ} (_ht : 2 ≤ t) :
    engelBeta 1 t = engelAlpha 1 t := by
  rw [engelBeta_def, engelAlpha_def, engelLocalDensity_def, engelLocalDensity_def]
  congr 1; norm_cast
  have hP_pos : 0 < engelModulus 1 t := engelModulus_pos 1 t
  have : NeZero (engelModulus 1 t) := ⟨hP_pos.ne'⟩
  have hdvd : ∀ d ∈ engelData 1 t, tupleMod d ∣ engelModulus 1 t :=
    fun _ hd ↦ tupleMod_dvd_engelModulus hd
  have hcoeff : ∀ d ∈ engelData 1 t, engelCoeff d = -1 := fun d hd ↦ by
    rw [engelData_one_eq] at hd
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
    exact engelCoeff_nil p
  have hcastHom_val : ∀ (d : ℕ × List ℕ) (hd : d ∈ engelData 1 t) (z : ZMod (engelModulus 1 t)),
      ZMod.castHom (hdvd d hd) (ZMod (tupleMod d)) z = (z.val : ZMod (tupleMod d)) :=
    fun d hd z ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast _ _
  refine Finset.card_bij (fun x _ ↦ x + 1) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
  · intro x hx
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_one hP_pos hdvd] at hx
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_zero hP_pos]
    obtain ⟨d, hd, hmod⟩ := hx
    refine ⟨d, hd, ?_⟩
    rw [hcoeff d hd] at hmod
    have hcast : ((x + 1).val : ℤ) ≡ (x.val : ℤ) + 1 [ZMOD tupleMod d] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have h1 : ZMod.castHom (hdvd d hd) (ZMod (tupleMod d)) (x + 1) =
          ZMod.castHom (hdvd d hd) (ZMod (tupleMod d)) x + 1 := by rw [map_add, map_one]
      rw [hcastHom_val d hd, hcastHom_val d hd] at h1
      simpa using h1
    exact (hcast.trans (hmod.add_right 1)).trans (by norm_num : (-1 : ℤ) + 1 ≡ 0 [ZMOD tupleMod d])
  · intro y hy
    refine ⟨y - 1, ?_, sub_add_cancel y 1⟩
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_zero hP_pos] at hy
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_one hP_pos hdvd]
    obtain ⟨d, hd, hmod⟩ := hy
    refine ⟨d, hd, ?_⟩
    rw [hcoeff d hd]
    have hcast : ((y - 1).val : ℤ) ≡ (y.val : ℤ) - 1 [ZMOD tupleMod d] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have h1 : ZMod.castHom (hdvd d hd) (ZMod (tupleMod d)) (y - 1) =
          ZMod.castHom (hdvd d hd) (ZMod (tupleMod d)) y - 1 := by rw [map_sub, map_one]
      rw [hcastHom_val d hd, hcastHom_val d hd] at h1
      simpa using h1
    exact (hcast.trans (hmod.sub_right 1)).trans (by norm_num : (0 : ℤ) - 1 ≡ -1 [ZMOD tupleMod d])

private lemma engelOnePrimeProd_step (t : ℕ) :
    engelOnePrimeProd (t + 1) - engelOnePrimeProd t =
      if (t + 1).Prime then
        (1 / ((t + 1 : ℕ) : ℝ)) *
          ∏ q ∈ (Finset.range (t + 1)).filter Nat.Prime, (1 - 1 / (q : ℝ))
      else 0 := by
  rw [engelOnePrimeProd_def, engelOnePrimeProd_def,
    filter_prime_Icc_one_eq_range_succ, filter_prime_Icc_one_eq_range_succ]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.prod_insert (by simp)]
    ring
  · ring

/-- Summation-by-parts prime-series identity for $j = 1$ (Proposition 5.3). -/
theorem engel_one_series_eq_prime_tsum :
    (∑' t : ℕ, if 2 ≤ t then
        (1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
          ((t : ℝ) * ((t : ℝ) - 1)) else 0) =
      ∑' p : ℕ, if p.Prime then
        (1 / ((p : ℝ) * ((p : ℝ) - 1))) *
          ∏ q ∈ (Finset.range p).filter Nat.Prime, (1 - 1 / (q : ℝ)) else 0 := by
  let g : ℕ → ℝ := fun p ↦
    if p.Prime then
      (1 / ((p : ℝ) * ((p : ℝ) - 1))) *
        ∏ q ∈ (Finset.range p).filter Nat.Prime, (1 - 1 / (q : ℝ))
    else 0
  have hEqL : (∑' t : ℕ, if 2 ≤ t then
        (1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
          ((t : ℝ) * ((t : ℝ) - 1)) else 0) =
      ∑' t : ℕ, if 2 ≤ t then engelAlpha 1 t / ((t : ℝ) * ((t : ℝ) - 1)) else 0 :=
    tsum_congr fun t ↦ by
      split_ifs with ht
      · rw [engelAlpha_one ht]
      · rfl
  rw [hEqL, engelLiminfSeries_eq_summation_by_parts 1]
  have h2 : engelAlpha 1 2 = g 2 := by
    rw [engelAlpha_one (le_rfl)]
    have hIcc2 : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
    have hrng2 : (Finset.range 2).filter Nat.Prime = ∅ := by decide
    simp only [g, Nat.prime_two, ↓reduceIte, hIcc2, hrng2, Finset.prod_singleton,
      Finset.prod_empty]
    norm_num
  have hdiff_eq : (fun t : ℕ ↦
      if 2 ≤ t then (engelAlpha 1 (t + 1) - engelAlpha 1 t) / (t : ℝ) else 0) =
      (fun t : ℕ ↦ if 2 ≤ t then g (t + 1) else 0) := by
    funext t
    split_ifs with ht
    · rw [engelAlpha_one_all, engelAlpha_one_all, engelOnePrimeProd_step]
      dsimp only [g]
      split_ifs with hp
      · push_cast
        have h1 : (t : ℝ) + 1 - 1 = (t : ℝ) := by ring
        rw [h1]
        have ht_ne : (t : ℝ) ≠ 0 := by positivity
        have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      · simp
    · rfl
  have hsum_diff : Summable (fun t : ℕ ↦ if 2 ≤ t then g (t + 1) else 0) :=
    hdiff_eq ▸ summable_engelAlpha_diff_term 1
  have hsum_shift : Summable (fun t : ℕ ↦ g (t + 3)) := by
    have h1 := (summable_nat_add_iff 2).mpr hsum_diff
    refine h1.congr fun n ↦ ?_
    have hge : 2 ≤ n + 2 := by omega
    simp only [hge, ↓reduceIte, show n + 2 + 1 = n + 3 by omega]
  have hsum_g : Summable g := (summable_nat_add_iff 3).mp hsum_shift
  have htsum_diff : (∑' t : ℕ, if 2 ≤ t then g (t + 1) else 0) = ∑' n : ℕ, g (n + 3) := by
    have hsum1 : Summable (fun t : ℕ ↦ if 2 ≤ t + 1 then g (t + 1 + 1) else 0) :=
      (summable_nat_add_iff 1).mpr hsum_diff
    rw [hsum_diff.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp only [Nat.not_le_of_lt (by omega : 0 < 2), Nat.not_le_of_lt (by omega : 1 < 2),
      ↓reduceIte, zero_add]
    refine tsum_congr fun n ↦ ?_
    have hge : 2 ≤ n + 1 + 1 := by omega
    simp only [hge, ↓reduceIte, show n + 1 + 1 + 1 = n + 3 by omega]
  have htsum_g : (∑' p : ℕ, g p) = g 2 + ∑' n : ℕ, g (n + 3) := by
    have hg1 : Summable (fun n : ℕ ↦ g (n + 1)) := (summable_nat_add_iff 1).mpr hsum_g
    have hg2 : Summable (fun n : ℕ ↦ g (n + 2)) := (summable_nat_add_iff 2).mpr hsum_g
    rw [hsum_g.tsum_eq_zero_add, hg1.tsum_eq_zero_add,
      show (fun n : ℕ ↦ g (n + 1 + 1)) = (fun n ↦ g (n + 2)) from rfl, hg2.tsum_eq_zero_add]
    have hg0 : g 0 = 0 := by simp [g]
    have hg1_val : g 1 = 0 := by simp [g]
    rw [hg0, hg1_val, zero_add, zero_add]
  rw [hdiff_eq, h2, htsum_diff, htsum_g]

/-- Convergence of $t_1(n) / n$ as $n \to \infty$ (Proposition 5.3). -/
theorem tendsto_engelCard_one_div :
    Filter.Tendsto (fun n : ℕ ↦ (engelCard n 1 : ℝ) / n) Filter.atTop
      (nhds (∑' t : ℕ, if 2 ≤ t then
        (1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
          ((t : ℝ) * ((t : ℝ) - 1)) else 0)) := by
  let L : ℝ := ∑' t : ℕ, if 2 ≤ t then
    (1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
      ((t : ℝ) * ((t : ℝ) - 1)) else 0
  have hliminf : Filter.liminf (fun n : ℕ ↦ (engelCard n 1 : ℝ) / n) Filter.atTop = L := by
    rw [liminf_engelCard_div_eq le_rfl]
    refine tsum_congr fun t ↦ ?_
    split_ifs with ht
    · rw [engelAlpha_one ht]
    · rfl
  have hlimsup : Filter.limsup (fun n : ℕ ↦ (engelCard n 1 : ℝ) / n) Filter.atTop = L := by
    rw [limsup_engelCard_div_eq le_rfl]
    refine tsum_congr fun t ↦ ?_
    split_ifs with ht
    · rw [engelBeta_one_eq_engelAlpha_one ht, engelAlpha_one ht]
    · rfl
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (engelCard n 1 : ℝ) / n) := by
    refine ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    change (engelCard n 1 : ℝ) / n ≤ 1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact_mod_cast engelCard_le_n n 1
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (engelCard n 1 : ℝ) / n) :=
    ⟨0, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ by
      change (0 : ℝ) ≤ (engelCard n 1 : ℝ) / n; positivity⟩⟩
  exact tendsto_of_le_liminf_of_limsup_le (le_of_eq hliminf.symm) (le_of_eq hlimsup)
    hbdd_above hbdd_below

/-- Bundled statement of Proposition 5.3. -/
theorem prop_limit_engel_one :
    (∀ t : ℕ, 2 ≤ t →
      engelBeta 1 t = engelAlpha 1 t ∧
      engelAlpha 1 t = 1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) ∧
    ((∑' t : ℕ, if 2 ≤ t then
        (1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
          ((t : ℝ) * ((t : ℝ) - 1)) else 0) =
      ∑' p : ℕ, if p.Prime then
        (1 / ((p : ℝ) * ((p : ℝ) - 1))) *
          ∏ q ∈ (Finset.range p).filter Nat.Prime, (1 - 1 / (q : ℝ)) else 0) ∧
    Filter.Tendsto (fun n : ℕ ↦ (engelCard n 1 : ℝ) / n) Filter.atTop
      (nhds (∑' t : ℕ, if 2 ≤ t then
        (1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
          ((t : ℝ) * ((t : ℝ) - 1)) else 0)) :=
  ⟨fun _ ht ↦ ⟨engelBeta_one_eq_engelAlpha_one ht, engelAlpha_one ht⟩,
    engel_one_series_eq_prime_tsum, tendsto_engelCard_one_div⟩

/-! ### 2. Proposition 5.5: Quantitative bounds on $\liminf$ and $\limsup$ for $j \ge 2$ -/

/-- For $j \ge 1$, $\alpha_E(j, 2) = 1 / 2^j$. -/
theorem engelAlpha_two {j : ℕ} (hj : 1 ≤ j) : engelAlpha j 2 = 1 / (2 : ℝ) ^ j := by
  have hM : engelModulus j 2 = 2 ^ j := by
    rw [engelModulus_def, engelData_two_eq_singleton hj, Finset.lcm_singleton, normalize_eq,
      tupleMod_replicate_two hj]
  have hM_pos : 0 < engelModulus j 2 := engelModulus_pos j 2
  have : NeZero (engelModulus j 2) := ⟨hM_pos.ne'⟩
  have hU : engelResidueUnion j 2 0 = {0} := by
    ext x
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_zero hM_pos,
      engelData_two_eq_singleton hj, Finset.mem_singleton]
    simp only [Finset.mem_singleton, exists_eq_left, tupleMod_replicate_two hj,
      Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast, ← hM]
    constructor
    · intro hdvd
      by_contra hx0
      have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
      exact (Nat.le_of_dvd hpos hdvd).not_gt (ZMod.val_lt x)
    · rintro rfl; simp
  rw [engelAlpha_def, engelLocalDensity_def, hU, Finset.card_singleton, hM]
  push_cast
  rfl

/-- Lower bound on $\liminf_{n \to \infty} t_j(n)/n$ for $j \ge 2$ (Proposition 5.5). -/
theorem liminf_engelCard_div_ge {j : ℕ} (hj : 2 ≤ j) :
    3 / (2 : ℝ) ^ (j + 1) - 1 / (2 * (3 : ℝ) ^ j) ≤
      Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop := by
  rw [liminf_engelCard_div_eq (by omega), engelLiminfSeries_eq_summation_by_parts j]
  have hnonneg : ∀ t : ℕ, 0 ≤ if 2 ≤ t then (engelAlpha j (t + 1) - engelAlpha j t) / (t : ℝ)
      else 0 := by
    intro t
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr (engelAlpha_mono (Nat.le_succ t))) (Nat.cast_nonneg t)
    · exact le_rfl
  have hterm2 := (summable_engelAlpha_diff_term j).le_tsum 2 fun t _ ↦ hnonneg t
  simp only [le_refl, ↓reduceIte, Nat.cast_ofNat] at hterm2
  have hcomb : (engelAlpha j 2 + engelAlpha j 3) / 2 ≤
      engelAlpha j 2 +
        ∑' t : ℕ, if 2 ≤ t then (engelAlpha j (t + 1) - engelAlpha j t) / (t : ℝ) else 0 := by
    linarith
  refine le_trans ?_ hcomb
  rw [engelAlpha_two (by omega), engelAlpha_three hj, pow_succ]
  have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h3ne : (3 : ℝ) ^ j ≠ 0 := by positivity
  apply le_of_eq
  field_simp
  ring

private lemma card_zmod_modEq_eq_local {M d : ℕ} [NeZero M] (hdM : d ∣ M) (r : ℤ) :
    (Finset.univ.filter (fun x : ZMod M ↦ (x.val : ℤ) ≡ r [ZMOD d])).card = M / d := by
  have h := card_inter_residueClass_eq_of_pairwise (M := M) (B := {()})
    (fun _ ↦ d) (fun _ _ ↦ hdM) (fun _ ↦ r) (fun _ _ _ _ ↦ Int.ModEq.rfl)
  simp only [Finset.mem_singleton, Finset.lcm_singleton, normalize_eq, forall_const] at h
  exact h

private lemma engelBeta_le_sum_inv_tupleMod (j t : ℕ) :
    engelBeta j t ≤ ∑ d ∈ engelData j t, (1 : ℝ) / (tupleMod d : ℝ) := by
  set M := engelModulus j t
  have hM_pos : 0 < M := engelModulus_pos j t
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hdvd : ∀ d ∈ engelData j t, tupleMod d ∣ M := fun _ hd ↦ tupleMod_dvd_engelModulus hd
  let S : ℕ × List ℕ → Finset (ZMod M) := fun d ↦
    Finset.univ.filter fun x : ZMod M ↦ (x.val : ℤ) ≡ engelCoeff d [ZMOD tupleMod d]
  have hU : engelResidueUnion j t 1 = (engelData j t).biUnion S := by
    ext x
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_one hM_pos hdvd, Finset.mem_biUnion]
    simp [S]
  rw [engelBeta_def, engelLocalDensity_def, hU]
  have hcard : ((engelData j t).biUnion S).card ≤ ∑ d ∈ engelData j t, (M / tupleMod d) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    exact (card_zmod_modEq_eq_local (hdvd d hd) (engelCoeff d)).le
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  calc
    (((engelData j t).biUnion S).card : ℝ) / (M : ℝ)
        ≤ (∑ d ∈ engelData j t, ((M / tupleMod d : ℕ) : ℝ)) / (M : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
          exact_mod_cast hcard
    _ = ∑ d ∈ engelData j t, ((M / tupleMod d : ℕ) : ℝ) / (M : ℝ) := Finset.sum_div ..
    _ = ∑ d ∈ engelData j t, (1 : ℝ) / (tupleMod d : ℝ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have htd_ne : (tupleMod d : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (tupleMod_pos_of_mem_engelData hd).ne'
          rw [Nat.cast_div (hdvd d hd) htd_ne]
          field_simp

private def nondecLists (j t : ℕ) : Finset (List ℕ) :=
  ((Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 2 t)).image List.ofFn).filter
    (List.IsChain (· ≤ ·))

private lemma mem_nondecLists_iff {j t : ℕ} {L : List ℕ} :
    L ∈ nondecLists j t ↔
      L.length = j ∧ List.IsChain (· ≤ ·) L ∧ ∀ q ∈ L, 2 ≤ q ∧ q ≤ t := by
  rw [nondecLists, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hchain⟩
    rw [Fintype.mem_piFinset] at hf
    refine ⟨List.length_ofFn, hchain, fun q hq ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact Finset.mem_Icc.mp (hf i)
  · rintro ⟨hlen, hchain, hmem⟩
    refine ⟨⟨fun i ↦ L[i.1]'(by omega), Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩, hchain⟩
    · exact Finset.mem_Icc.mpr (hmem _ (List.getElem_mem _))
    · apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2; simp

private lemma nondecLists_two (j : ℕ) : nondecLists j 2 = {List.replicate j 2} := by
  ext L
  rw [mem_nondecLists_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, _, hmem⟩
    exact List.eq_replicate_iff.mpr ⟨hlen, fun q hq ↦ by have := hmem q hq; omega⟩
  · rintro rfl
    refine ⟨List.length_replicate, ?_, fun q hq ↦ by simp only [List.mem_replicate] at hq; omega⟩
    rw [List.isChain_iff_pairwise, List.pairwise_replicate]; exact Or.inr le_rfl

private lemma nondecLists_split {L : List ℕ} {t : ℕ}
    (hchain : List.IsChain (· ≤ ·) L) (hmem : ∀ q ∈ L, q ≤ t + 1) :
    L = L.take (L.length - L.count (t + 1)) ++ List.replicate (L.count (t + 1)) (t + 1) ∧
      ∀ q ∈ L.take (L.length - L.count (t + 1)), q ≤ t := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have hp := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)
    have hchain_l : List.IsChain (· ≤ ·) l := List.isChain_iff_pairwise.mpr hp.2
    have hmem_l : ∀ q ∈ l, q ≤ t + 1 := fun q hq ↦ hmem q (List.mem_cons_of_mem a hq)
    have ha_le : a ≤ t + 1 := hmem a (List.mem_cons_self ..)
    by_cases ha : a = t + 1
    · subst ha
      have hall : ∀ q ∈ l, q = t + 1 := fun q hq ↦ le_antisymm (hmem_l q hq) (hp.1 q hq)
      have hl_rep : l = List.replicate l.length (t + 1) := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      have hcnt : ((t + 1) :: l).count (t + 1) = l.length + 1 := by
        conv_lhs => rw [hl_rep]
        rw [List.count_cons_self, List.count_replicate_self]
      rw [hcnt, List.length_cons, Nat.sub_self, List.take_zero, List.nil_append,
        List.replicate_succ, ← hl_rep]
      exact ⟨rfl, by simp⟩
    · have ha_lt : a ≤ t := by omega
      have hcnt_le : l.count (t + 1) ≤ l.length := List.count_le_length
      have hcnt : (a :: l).count (t + 1) = l.count (t + 1) := by
        rw [List.count_cons, beq_eq_false_iff_ne.mpr ha]; simp
      obtain ⟨hih1, hih2⟩ := ih hchain_l hmem_l
      rw [hcnt, List.length_cons,
        show l.length + 1 - l.count (t + 1) = (l.length - l.count (t + 1)) + 1 by omega,
        List.take_succ_cons, List.cons_append]
      refine ⟨congrArg (a :: ·) hih1, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hql
      · exact ha_lt
      · exact hih2 q hql

private lemma sum_nondecLists_le {t : ℕ} (ht : 2 ≤ t) :
    ∀ j : ℕ, (∑ L ∈ nondecLists j t, (1 : ℝ) / (L.prod : ℝ)) ≤
      ((t : ℝ) * ((t : ℝ) - 1)) / (2 : ℝ) ^ (j + 1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro j
    rw [nondecLists_two, Finset.sum_singleton, List.prod_replicate, Nat.cast_pow, Nat.cast_ofNat,
      pow_succ]
    ring_nf
    exact le_rfl
  | succ t ht ih =>
    intro j
    have hbij : (∑ L ∈ nondecLists j (t + 1), (1 : ℝ) / (L.prod : ℝ)) =
        ∑ k ∈ Finset.range (j + 1),
          (1 / ((t + 1 : ℕ) : ℝ) ^ k) *
            ∑ L' ∈ nondecLists (j - k) t, (1 : ℝ) / (L'.prod : ℝ) := by
      have hflat : nondecLists j (t + 1) =
          (Finset.range (j + 1)).biUnion fun k ↦
            (nondecLists (j - k) t).image (fun L' ↦ L' ++ List.replicate k (t + 1)) := by
        ext L
        rw [mem_nondecLists_iff, Finset.mem_biUnion]
        constructor
        · rintro ⟨hlen, hchain, hmem⟩
          obtain ⟨hL_eq, htake_le⟩ := nondecLists_split hchain (fun q hq ↦ (hmem q hq).2)
          set k := L.count (t + 1)
          have hk_le : k ≤ j := hlen ▸ List.count_le_length
          refine ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
          refine ⟨L.take (j - k), mem_nondecLists_iff.mpr ?_, by rw [← hlen]; exact hL_eq.symm⟩
          refine ⟨by rw [List.length_take, hlen]; omega, ?_, fun q hq ↦ ?_⟩
          · rw [List.isChain_iff_pairwise] at hchain ⊢
            exact hchain.sublist (List.take_sublist _ _)
          · exact ⟨(hmem q (List.mem_of_mem_take hq)).1, htake_le q (hlen ▸ hq)⟩
        · rintro ⟨k, hk, hL⟩
          rw [Finset.mem_range] at hk
          obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
          rw [mem_nondecLists_iff] at hL'
          refine ⟨by rw [List.length_append, hL'.1, List.length_replicate]; omega, ?_, ?_⟩
          · rw [List.isChain_iff_pairwise, List.pairwise_append]
            refine ⟨List.isChain_iff_pairwise.mp hL'.2.1,
              by rw [List.pairwise_replicate]; exact Or.inr le_rfl,
              fun x hx y hy ↦ ?_⟩
            rw [List.mem_replicate] at hy
            have := (hL'.2.2 x hx).2
            omega
          · intro q hq
            rcases List.mem_append.mp hq with hq' | hqr
            · have := hL'.2.2 q hq'; omega
            · rw [List.mem_replicate] at hqr; omega
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (j + 1)) : Set ℕ) fun k ↦
          (nondecLists (j - k) t).image (fun L' ↦ L' ++ List.replicate k (t + 1)) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L h1 h2
        obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨L₂, hL₂, hEq⟩ := Finset.mem_image.mp h2
        rw [mem_nondecLists_iff] at hL₁ hL₂
        have hc1 : (L₁ ++ List.replicate k₁ (t + 1)).count (t + 1) = k₁ := by
          rw [List.count_append, List.count_replicate_self,
            List.count_eq_zero.mpr (fun h ↦ by have := (hL₁.2.2 _ h).2; omega), zero_add]
        have hc2 : (L₂ ++ List.replicate k₂ (t + 1)).count (t + 1) = k₂ := by
          rw [List.count_append, List.count_replicate_self,
            List.count_eq_zero.mpr (fun h ↦ by have := (hL₂.2.2 _ h).2; omega), zero_add]
        exact hne (by rw [← hc1, ← hEq, hc2])
      rw [hflat, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_right h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun L' _ ↦ ?_
      rw [List.prod_append, List.prod_replicate, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [hbij]
    have hstep : (∑ k ∈ Finset.range (j + 1),
          (1 / ((t + 1 : ℕ) : ℝ) ^ k) *
            ∑ L' ∈ nondecLists (j - k) t, (1 : ℝ) / (L'.prod : ℝ)) ≤
        (((t : ℝ) * ((t : ℝ) - 1)) / (2 : ℝ) ^ (j + 1)) *
          ∑ k ∈ Finset.range (j + 1), (2 / ((t + 1 : ℕ) : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have h1 := mul_le_mul_of_nonneg_left (ih (j - k))
        (by positivity : (0 : ℝ) ≤ 1 / ((t + 1 : ℕ) : ℝ) ^ k)
      refine h1.trans_eq ?_
      have hpow2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (j - k + 1) * (2 : ℝ) ^ k := by
        rw [← pow_add, show j - k + 1 + k = j + 1 by omega]
      rw [div_pow, hpow2]
      have h2ne : (2 : ℝ) ^ (j - k + 1) ≠ 0 := by positivity
      have h2kne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have htne : ((t + 1 : ℕ) : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    refine hstep.trans ?_
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
      linarith
    have hr_lt : 2 / ((t + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
      push_cast
      linarith
    have hgeom : (∑ k ∈ Finset.range (j + 1), (2 / ((t + 1 : ℕ) : ℝ)) ^ k) ≤
        ((t + 1 : ℕ) : ℝ) / ((t : ℝ) - 1) := by
      rw [geom_sum_eq hr_lt.ne]
      have hnum : (2 / ((t + 1 : ℕ) : ℝ)) ^ (j + 1) - 1 ≥ -1 := by
        have : (0 : ℝ) ≤ (2 / ((t + 1 : ℕ) : ℝ)) ^ (j + 1) := by positivity
        linarith
      have hden_neg : 2 / ((t + 1 : ℕ) : ℝ) - 1 < 0 := sub_neg.mpr hr_lt
      have hdiv : ((2 / ((t + 1 : ℕ) : ℝ)) ^ (j + 1) - 1) / (2 / ((t + 1 : ℕ) : ℝ) - 1) ≤
          (-1) / (2 / ((t + 1 : ℕ) : ℝ) - 1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right hnum (inv_nonpos.mpr hden_neg.le)
      refine hdiv.trans_eq ?_
      have ht1_ne : (t : ℝ) - 1 ≠ 0 := ht1_pos.ne'
      have ht_add_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hden_eq : 2 / ((t + 1 : ℕ) : ℝ) - 1 = -((t : ℝ) - 1) / ((t + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hden_eq]
      field_simp
    have hcoeff_nonneg : 0 ≤ ((t : ℝ) * ((t : ℝ) - 1)) / (2 : ℝ) ^ (j + 1) := by positivity
    refine (mul_le_mul_of_nonneg_left hgeom hcoeff_nonneg).trans_eq ?_
    have ht1_ne : (t : ℝ) - 1 ≠ 0 := ht1_pos.ne'
    have h2ne : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma engelBeta_le_quad_div_pow {j t : ℕ} (hj : 1 ≤ j) (ht : 2 ≤ t) :
    engelBeta j t ≤ ((t : ℝ) * ((t : ℝ) - 1)) / (2 : ℝ) ^ (j + 1) := by
  refine (engelBeta_le_sum_inv_tupleMod j t).trans ?_
  have hle : (∑ d ∈ engelData j t, (1 : ℝ) / (tupleMod d : ℝ)) ≤
      ∑ L ∈ nondecLists j t, (1 : ℝ) / (L.prod : ℝ) := by
    let f : ℕ × List ℕ → List ℕ := fun d ↦ d.1 :: d.2
    have hsub : (engelData j t).image f ⊆ nondecLists j t := by
      intro L hL
      obtain ⟨⟨p, qs⟩, hd, rfl⟩ := Finset.mem_image.mp hL
      rw [mem_engelData_iff hj] at hd
      rw [mem_nondecLists_iff]
      refine ⟨by rw [List.length_cons, hd.2.1]; omega, hd.2.2.1, fun q hq ↦ ⟨?_, hd.2.2.2 q hq⟩⟩
      rcases List.mem_cons.mp hq with rfl | hqs
      · exact hd.1.two_le
      · exact hd.1.two_le.trans
          ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hd.2.2.1)).1 q hqs)
    have hinj : Set.InjOn f (engelData j t) := fun ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h ↦ by
      simp only [f, List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    calc
      (∑ d ∈ engelData j t, (1 : ℝ) / (tupleMod d : ℝ))
          = ∑ L ∈ (engelData j t).image f, (1 : ℝ) / (L.prod : ℝ) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            simp [f, tupleMod_def]
      _ ≤ ∑ L ∈ nondecLists j t, (1 : ℝ) / (L.prod : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  exact hle.trans (sum_nondecLists_le ht j)

private lemma hasSum_tail_inv_mul_pred {T : ℕ} (hT : 1 ≤ T) :
    HasSum (fun t : ℕ ↦ if T + 1 ≤ t then 1 / ((t : ℝ) * ((t : ℝ) - 1)) else 0)
      (1 / (T : ℝ)) := by
  have hnonneg : ∀ t : ℕ, 0 ≤ if T + 1 ≤ t then 1 / ((t : ℝ) * ((t : ℝ) - 1)) else 0 := fun t ↦ by
    split_ifs with ht
    · have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
      positivity
    · exact le_rfl
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg, ← tendsto_add_atTop_iff_nat (T + 1)]
  have hpartial : ∀ n : ℕ,
      (∑ t ∈ Finset.range (n + (T + 1)),
        if T + 1 ≤ t then 1 / ((t : ℝ) * ((t : ℝ) - 1)) else 0) =
      1 / (T : ℝ) - 1 / ((n + T : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, sub_self]
      exact Finset.sum_eq_zero fun t ht ↦ by simp [Nat.not_le_of_lt (Finset.mem_range.mp ht)]
    | succ n ih =>
      rw [show n + 1 + (T + 1) = (n + (T + 1)) + 1 by omega, Finset.sum_range_succ, ih]
      simp only [show T + 1 ≤ n + (T + 1) by omega, ↓reduceIte,
        show ((n + (T + 1) : ℕ) : ℝ) = ((n + 1 + T : ℕ) : ℝ) by congr 1; omega]
      push_cast
      rw [show (n : ℝ) + 1 + (T : ℝ) - 1 = (n : ℝ) + (T : ℝ) by ring]
      have h1' : (n : ℝ) + (T : ℝ) ≠ 0 := by positivity
      have h2' : (n : ℝ) + 1 + (T : ℝ) ≠ 0 := by positivity
      field_simp; ring
  have hlim : Tendsto (fun n : ℕ ↦ 1 / (T : ℝ) - 1 / ((n + T : ℕ) : ℝ))
      Filter.atTop (nhds (1 / (T : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat T)))
  rw [sub_zero] at hlim
  exact hlim.congr fun n ↦ (hpartial n).symm

/-- Strict upper bound on $\limsup_{n \to \infty} t_j(n)/n$ for $j \ge 2$ (Proposition 5.5). -/
theorem limsup_engelCard_div_lt {j : ℕ} (hj : 2 ≤ j) :
    Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop <
      (2 : ℝ) ^ ((1 - (j : ℝ)) / 2) := by
  rw [limsup_engelCard_div_eq (by omega)]
  set X : ℝ := (2 : ℝ) ^ (((j : ℝ) + 1) / 2)
  set T : ℕ := ⌈X⌉₊
  have hX_pos : 0 < X := Real.rpow_pos_of_pos (by norm_num) _
  have hX_sq : X ^ 2 = (2 : ℝ) ^ (j + 1) := by
    dsimp only [X]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((j : ℝ) + 1) / 2 * (2 : ℕ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hX_gt2 : 2 < X := by
    have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ j + 1))
    nlinarith [hX_sq]
  have hT_ge2 : 2 ≤ T := by exact_mod_cast (hX_gt2.trans_le (Nat.le_ceil X)).le
  let fInit : ℕ → ℝ := fun t ↦ if 2 ≤ t ∧ t ≤ T then 1 / (2 : ℝ) ^ (j + 1) else 0
  let fTail : ℕ → ℝ := fun t ↦ if T + 1 ≤ t then 1 / ((t : ℝ) * ((t : ℝ) - 1)) else 0
  have hsum_init : Summable fInit :=
    summable_of_ne_finset_zero (s := Finset.Icc 2 T) fun t ht ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at ht
      simp only [fInit]; split_ifs with h
      · omega
      · rfl
  have hsum_tail : Summable fTail := (hasSum_tail_inv_mul_pred (by omega : 1 ≤ T)).summable
  have hpt : ∀ t : ℕ,
      (if 2 ≤ t then engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0) ≤ fInit t + fTail t := by
    intro t
    by_cases ht2 : 2 ≤ t
    · have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht2; linarith
      have hden_pos : (0 : ℝ) < (t : ℝ) * ((t : ℝ) - 1) := by positivity
      by_cases htT : t ≤ T
      · simp only [ht2, htT, and_self, show ¬ T + 1 ≤ t by omega, ↓reduceIte, add_zero, fInit,
          fTail]
        refine (div_le_div_of_nonneg_right
          (engelBeta_le_quad_div_pow (by omega : 1 ≤ j) ht2) hden_pos.le).trans_eq ?_
        have ht_ne : (t : ℝ) ≠ 0 := by positivity
        have ht1_ne : (t : ℝ) - 1 ≠ 0 := ht1_pos.ne'
        field_simp
      · simp only [ht2, htT, and_false, show T + 1 ≤ t by omega, ↓reduceIte, zero_add, fInit, fTail]
        exact div_le_div_of_nonneg_right (engelBeta_le_one j t) hden_pos.le
    · simp only [ht2, false_and, show ¬ T + 1 ≤ t by omega, ↓reduceIte, add_zero, le_refl,
        fInit, fTail]
  have htsum_init : ∑' t : ℕ, fInit t = ((T : ℝ) - 1) / (2 : ℝ) ^ (j + 1) := by
    rw [tsum_eq_sum (s := Finset.Icc 2 T) fun t ht ↦ by
      simp only [Finset.mem_Icc] at ht; simp [fInit, ht]]
    have hsum_eq : ∑ t ∈ Finset.Icc 2 T, fInit t =
        ∑ _t ∈ Finset.Icc 2 T, (1 / (2 : ℝ) ^ (j + 1)) :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [Finset.mem_Icc] at ht; simp [fInit, ht]
    rw [hsum_eq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show T + 1 - 2 = T - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    ring
  have htsum_tail : ∑' t : ℕ, fTail t = 1 / (T : ℝ) :=
    (hasSum_tail_inv_mul_pred (by omega : 1 ≤ T)).tsum_eq
  have hbound : (∑' t : ℕ, if 2 ≤ t then engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0) ≤
      ((T : ℝ) - 1) / (2 : ℝ) ^ (j + 1) + 1 / (T : ℝ) := by
    calc
      (∑' t : ℕ, if 2 ≤ t then engelBeta j t / ((t : ℝ) * ((t : ℝ) - 1)) else 0)
          ≤ ∑' t : ℕ, (fInit t + fTail t) :=
            (summable_engelBeta_term j).tsum_le_tsum hpt (hsum_init.add hsum_tail)
      _ = ((T : ℝ) - 1) / (2 : ℝ) ^ (j + 1) + 1 / (T : ℝ) := by
            rw [hsum_init.tsum_add hsum_tail, htsum_init, htsum_tail]
  refine hbound.trans_lt ?_
  have hT_lt : (T : ℝ) - 1 < X := by have := Nat.ceil_lt_add_one hX_pos.le; linarith
  have h1 : ((T : ℝ) - 1) / (2 : ℝ) ^ (j + 1) < X / X ^ 2 := by
    rw [hX_sq]; exact div_lt_div_of_pos_right hT_lt (by positivity)
  have h2 : 1 / (T : ℝ) ≤ 1 / X := one_div_le_one_div_of_le hX_pos (Nat.le_ceil X)
  have h3 : X / X ^ 2 + 1 / X = (2 : ℝ) ^ ((1 - (j : ℝ)) / 2) := by
    have hX_ne : X ≠ 0 := hX_pos.ne'
    rw [show X / X ^ 2 + 1 / X = 2 / X by field_simp; ring]
    dsimp only [X]
    rw [show (2 : ℝ) / (2 : ℝ) ^ (((j : ℝ) + 1) / 2) =
        (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (((j : ℝ) + 1) / 2) by rw [Real.rpow_one],
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  linarith

/-- Bundled statement of Proposition 5.5. -/
theorem prop_bounds_engel_liminf_limsup {j : ℕ} (hj : 2 ≤ j) :
    3 / (2 : ℝ) ^ (j + 1) - 1 / (2 * (3 : ℝ) ^ j) ≤
        Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop <
        (2 : ℝ) ^ ((1 - (j : ℝ)) / 2) :=
  ⟨liminf_engelCard_div_ge hj, liminf_engelCard_div_le_limsup j, limsup_engelCard_div_lt hj⟩

/-! ### 3. Theorem 1.4: Oscillation lower bound and non-convergence for $j \ge 2$ -/

/-- Lower bound $\Delta_j^E \ge 1 / (24 \cdot 3^j)$ for $j \ge 2$ (Theorem 1.4). -/
theorem engelDelta_ge {j : ℕ} (hj : 2 ≤ j) :
    1 / (24 * (3 : ℝ) ^ j) ≤ engelDelta j := by
  rw [engelDelta_eq_tsum (by omega)]
  have hnonneg : ∀ t : ℕ, 0 ≤ if 2 ≤ t then
      (engelBeta j t - engelAlpha j t) / ((t : ℝ) * ((t : ℝ) - 1)) else 0 := by
    intro t
    split_ifs with ht
    · have : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
      have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
      exact div_nonneg (sub_nonneg.mpr (engelAlpha_le_engelBeta j t)) (by positivity)
    · exact le_rfl
  have hterm3 := (summable_engelDelta_term j).le_tsum 3 fun t _ ↦ hnonneg t
  simp only [show (2 : ℕ) ≤ 3 by omega, ↓reduceIte, Nat.cast_ofNat] at hterm3
  have hgap := engelBeta_sub_engelAlpha_three_ge hj
  have hstep : 1 / (24 * (3 : ℝ) ^ j) ≤
      (engelBeta j 3 - engelAlpha j 3) / ((3 : ℝ) * ((3 : ℝ) - 1)) := by
    have h6 : (3 : ℝ) * ((3 : ℝ) - 1) = 6 := by norm_num
    rw [h6]
    calc
      1 / (24 * (3 : ℝ) ^ j) = (1 / (4 * (3 : ℝ) ^ j)) / 6 := by ring
      _ ≤ (engelBeta j 3 - engelAlpha j 3) / 6 := by linarith
  exact hstep.trans hterm3

/-- Nonexistence of $\lim_{n \to \infty} t_j(n)/n$ for every $j \ge 2$ (Theorem 1.4). -/
theorem not_exists_tendsto_engelCard_div {j : ℕ} (hj : 2 ≤ j) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop (nhds L) :=
  not_exists_tendsto_engelCard_div_of_pos_delta
    (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (24 * (3 : ℝ) ^ j)) (engelDelta_ge hj))

/-- Main Engel asymptotic theorem (Theorem 1.4). -/
theorem thm_nonconvergence_engel :
    (∀ j : ℕ, 2 ≤ j →
      1 / (24 * (3 : ℝ) ^ j) ≤ engelDelta j ∧
      (¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop (nhds L)) ∧
      3 / (2 : ℝ) ^ (j + 1) - 1 / (2 * (3 : ℝ) ^ j) ≤
        Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (engelCard n j : ℝ) / n) Filter.atTop ≤
        (2 : ℝ) ^ (-(((j : ℝ) - 1) / 2))) ∧
    (Filter.Tendsto (fun n : ℕ ↦ (engelCard n 1 : ℝ) / n) Filter.atTop
        (nhds (∑' t : ℕ, if 2 ≤ t then
          (1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
            ((t : ℝ) * ((t : ℝ) - 1)) else 0)) ∧
      (∑' t : ℕ, if 2 ≤ t then
          (1 - ∏ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
            ((t : ℝ) * ((t : ℝ) - 1)) else 0) =
        ∑' p : ℕ, if p.Prime then
          (1 / ((p : ℝ) * ((p : ℝ) - 1))) *
            ∏ q ∈ (Finset.range p).filter Nat.Prime, (1 - 1 / (q : ℝ)) else 0) := by
  refine ⟨fun j hj ↦ ?_, tendsto_engelCard_one_div, engel_one_series_eq_prime_tsum⟩
  have hlt := limsup_engelCard_div_lt hj
  have hexp : (1 - (j : ℝ)) / 2 = -(((j : ℝ) - 1) / 2) := by ring
  rw [hexp] at hlt
  exact ⟨engelDelta_ge hj, not_exists_tendsto_engelCard_div hj, liminf_engelCard_div_ge hj,
    liminf_engelCard_div_le_limsup j, hlt.le⟩

end Papers.arxiv_2609_24412
