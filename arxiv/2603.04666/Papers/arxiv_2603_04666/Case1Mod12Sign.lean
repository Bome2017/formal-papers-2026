module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Timothy Huber, James
   McLaughlin, Dongxi Ye, "The $p$-Dissection of a Product of Quintuple Products",
   arXiv:2603.04666, https://arxiv.org/abs/2603.04666, DOI:
   https://doi.org/10.1007/s40993-026-00794-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.Positivity
public import Papers.arxiv_2603_04666.Case1Mod12

import PaperLib.NumberTheory.QSeries.Winquist
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Section 3 (Part 2): Quotient Positivity and Sign Patterns for $p \equiv 1 \pmod{12}$

Formal Laurent (`ℤ⸨X⸩`) and analytic (`[NormedField 𝕜] [CompleteSpace 𝕜]`, `‖q‖ < 1`, `q ≠ 0`)
identities for quotient positivity (`\label{lem:PosCoeffs}`), quintuple step-reduction
(`\label{lem:Q-rReduction2}`), eventual quotient sign patterns (`\label{Qdissectanvanceqsign1}`),
and the $p = 13$ sign table (`\label{p13signpat}`) in Section 3 (`\label{sec:1(mod12)}`) of
`arXiv:2603.04666v1` (*The $p$-Dissection of a Product of Quintuple Products* by Taylor Daniels,
Timothy Huber, James McLaughlin, and Dongxi Ye).

## Main declarations

* Quotient positivity and step-reduction (`\label{lem:PosCoeffs}`, `\label{lem:Q-rReduction2}`):
  `quintupleDivQPoch`, `quintupleDivQPoch_def`, `quintupleDivQPoch_eq_coe_product`,
  `coeff_quintupleDivQPoch_{of_neg,nonneg,zero}`, `eventually_coeff_quintupleDivQPoch_pos`,
  `tsum_coeff_quintupleDivQPoch_eq`, `quintupleSeries_step_reduce{_ite,}`,
  `quintupleProd_step_reduce{_ite,}`, `quintupleSeries_step_reduce_even_counterexample`.
* Quotient sign patterns (`\label{Qdissectanvanceqsign1}`, `\label{p13signpat}`):
  `coeffB_sign_dichotomy_one_mod_twelve`, `coeffB_sign_one_mod_twelve{_one,_two,}`,
  `coeffB_p13_sign_pattern`.

## Source correspondence and errata

Corresponds to `pDissectionQuintuple.tex` (`arXiv:2603.04666v1`,
lines 1045--1210): `\label{lem:PosCoeffs}`, `\label{lem:Q-rReduction2}`,
`\label{Qdissectanvanceqsign1}`, and `\label{p13signpat}`.
In `\label{lem:Q-rReduction2}` (p.~10, line 1111), $(-1)^\varepsilon = -1$ for
$\varepsilon = p - 2\lambda$ requires $p$ odd (`quintupleSeries_step_reduce` vs
`quintupleSeries_step_reduce_even_counterexample` at $p = 4$, $h = 3$).
-/

public section

namespace Papers.arxiv_2603_04666

open scoped LaurentSeries PowerSeries
open HahnSeries (single)
open LaurentSeries (thetaBracket quintupleSeries dissectComponent)
open QSeries (quintupleProd HasAbsLaurentSum hasAbsLaurentSum_single hasAbsLaurentSum_mul
  hasAbsLaurentSum_quintupleSeries)

/-! ### Part 3: Quotient Positivity and Step-Reduction -/

/-- Formal Laurent quotient $Q(X^l, X^p) / (X; X)_\infty \in \mathbb{Z}\mathopen{\lParen} X
\mathclose{\rParen}$ for `p : ℕ+` and `l : ℕ`. -/
noncomputable def quintupleDivQPoch (p : ℕ+) (l : ℕ) : ℤ⸨X⸩ :=
  quintupleSeries (l : ℤ) p * (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩)

/-- Definitional unfolding of `quintupleDivQPoch`. -/
theorem quintupleDivQPoch_def (p : ℕ+) (l : ℕ) :
    quintupleDivQPoch p l =
      quintupleSeries (l : ℤ) p * (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩) := by rfl

private lemma arith_mem_iff_res {r p m : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) (hm : 1 ≤ m) :
    (r ≤ m ∧ p ∣ m - r) ↔ (m - 1) % p + 1 = r := by
  constructor
  · rintro ⟨hrm, k, hk⟩
    rw [show m - 1 = (r - 1) + p * k by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega
  · intro hmod; have := Nat.div_add_mod (m - 1) p; exact ⟨by omega, (m - 1) / p, by omega⟩

private lemma restricted_residues_eq_prod_invQPoch {p : ℕ} (hp : 0 < p) (S : Finset ℕ)
    (hS : ∀ r ∈ S, 1 ≤ r ∧ r ≤ p) :
    PowerSeries.restrictedPartitionSeries (fun m ↦ (m - 1) % p + 1 ∈ S) =
      ∏ r ∈ S, PowerSeries.invQPochInfSeries r p := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact PowerSeries.restrictedPartitionSeries_eq_one_of_forall_not fun _ _ ↦ by simp
  | insert a t ha ih =>
    have ha_b := hS a (Finset.mem_insert_self a t)
    have hcongr := PowerSeries.restrictedPartitionSeries_congr
      (P := fun m ↦ (m - 1) % p + 1 ∈ insert a t)
      (Q := fun m ↦ (a ≤ m ∧ p ∣ m - a) ∨ (m - 1) % p + 1 ∈ t) fun m hm ↦ by
        rw [Finset.mem_insert, ← arith_mem_iff_res ha_b.1 ha_b.2 hm]
    have hdisj : ∀ m, ¬ ((a ≤ m ∧ p ∣ m - a) ∧ (m - 1) % p + 1 ∈ t) := fun m ⟨ham, hmt⟩ ↦ by
      rw [(arith_mem_iff_res ha_b.1 ha_b.2 (by omega)).mp ham] at hmt; exact ha hmt
    rw [hcongr, PowerSeries.restrictedPartitionSeries_or_of_disjoint hdisj,
      ← PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries ha_b.1 hp,
      ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)), Finset.prod_insert ha]

private lemma invQPoch_split_two_mul {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    PowerSeries.invQPochInfSeries a p =
      PowerSeries.invQPochInfSeries a (2 * p) * PowerSeries.invQPochInfSeries (a + p) (2 * p) := by
  rw [PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries ha hp,
    PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries ha (by omega),
    PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries (by omega) (by omega),
    ← PowerSeries.restrictedPartitionSeries_or_of_disjoint]
  · refine PowerSeries.restrictedPartitionSeries_congr fun m _ ↦ ⟨?_, ?_⟩
    · rintro ⟨ham, k, hk⟩; set q := k / 2
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · exact Or.inl ⟨ham, q, by rw [hk, show k = 2 * q by omega]; ring⟩
      · have : p ≤ p * k := Nat.le_mul_of_pos_right p (by omega)
        have hpk : p * k = 2 * p * q + p := by rw [show k = 2 * q + 1 by omega]; ring
        exact Or.inr ⟨by omega, q, by omega⟩
    · rintro (⟨ham, j, hj⟩ | ⟨ham, j, hj⟩)
      · exact ⟨ham, 2 * j, by rw [hj]; ring⟩
      · exact ⟨by omega, 2 * j + 1, by
          calc m - a = (m - (a + p)) + p := by omega
            _ = 2 * p * j + p := by rw [hj]
            _ = p * (2 * j + 1) := by ring⟩
  · rintro m ⟨⟨_, j1, hj1⟩, ⟨_, j2, hj2⟩⟩
    have h2 : p * (2 * j1) = p * (1 + 2 * j2) := by
      have hlin : 2 * p * j1 = p + 2 * p * j2 := by omega
      linarith
    have := Nat.eq_of_mul_eq_mul_left hp h2; omega

private lemma hasAbs_prod_coe_powerSeries {ι : Type*} (s : Finset ι) {f : ι → ℤ⟦X⟧} {q : ℂ}
    (hq0 : q ≠ 0) {v : ι → ℂ} (hf : ∀ i ∈ s, HasAbsLaurentSum (f i : ℤ⸨X⸩) q (v i)) :
    HasAbsLaurentSum ((∏ i ∈ s, f i : ℤ⟦X⟧) : ℤ⸨X⸩) q (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QSeries.hasAbsLaurentSum_one q
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coe_mul, Finset.prod_insert ha]
    exact hasAbsLaurentSum_mul hq0 (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasAbs_restricted_sdiff {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {P : ℕ} (hP : 0 < P)
    (Ex : Finset ℕ) :
    HasAbsLaurentSum
      ((PowerSeries.restrictedPartitionSeries (fun m ↦
          (m - 1) % P + 1 ∈ Finset.Icc 1 (P - 1) \ Ex) : ℤ⟦X⟧) : ℤ⸨X⸩) q
      (∏ r ∈ Finset.Icc 1 (P - 1) \ Ex, (TauCeti.qPochhammerInf (q ^ r) (q ^ P))⁻¹) := by
  rw [restricted_residues_eq_prod_invQPoch hP _ fun r hr ↦ by
    have := Finset.mem_Icc.mp (Finset.sdiff_subset hr); omega]
  exact hasAbs_prod_coe_powerSeries _ hq0 fun r hr ↦
    QSeries.hasAbsLaurentSum_invQPochInfSeries
      (Finset.mem_Icc.mp (Finset.sdiff_subset hr)).1 hP hq

private lemma hasAbs_quintupleDivQPoch {q : ℂ} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1) (p : ℕ+) (l : ℕ) :
    HasAbsLaurentSum (quintupleDivQPoch p l) q
      (quintupleProd (q ^ (l : ℤ)) (q ^ (p : ℕ)) * (TauCeti.qPochhammerInf q q)⁻¹) := by
  rw [quintupleDivQPoch_def]
  have hinv := QSeries.hasAbsLaurentSum_invQPochInfSeries Nat.one_pos Nat.one_pos hq
  rw [pow_one] at hinv
  exact hasAbsLaurentSum_mul (norm_pos_iff.mp hq0)
    (hasAbsLaurentSum_quintupleSeries hq (norm_pos_iff.mp hq0) (l : ℤ) p) hinv

private lemma qPochhammerInf_self_dissect_sdiff {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {p : ℕ}
    (hp : 0 < p) {Ex : Finset ℕ} (hex : Ex ⊆ Finset.Icc 1 (p - 1)) :
    (TauCeti.qPochhammerInf q q)⁻¹ =
      (TauCeti.qPochhammerInf (q ^ p) (q ^ p))⁻¹ *
        ((∏ r ∈ Finset.Icc 1 (p - 1) \ Ex, (TauCeti.qPochhammerInf (q ^ r) (q ^ p))⁻¹) *
          ∏ r ∈ Ex, (TauCeti.qPochhammerInf (q ^ r) (q ^ p))⁻¹) := by
  have h1 := QSeries.hasAbsLaurentSum_invQPochInfSeries Nat.one_pos Nat.one_pos hq
  have hIcc_eq : PowerSeries.invQPochInfSeries 1 1 =
      ∏ r ∈ Finset.Icc 1 p, PowerSeries.invQPochInfSeries r p := by
    rw [PowerSeries.invQPochInfSeries_eq_restrictedPartitionSeries Nat.one_pos Nat.one_pos,
      ← restricted_residues_eq_prod_invQPoch hp (Finset.Icc 1 p) fun _ h ↦ Finset.mem_Icc.mp h]
    exact PowerSeries.restrictedPartitionSeries_congr fun m hm ↦ by
      simp only [hm, Nat.one_dvd, and_self, Finset.mem_Icc, true_iff]
      have := Nat.mod_lt (m - 1) hp; omega
  rw [pow_one, hIcc_eq] at h1
  have hdis := h1.2.unique (hasAbs_prod_coe_powerSeries (Finset.Icc 1 p) hq0 fun r hr ↦
    QSeries.hasAbsLaurentSum_invQPochInfSeries (Finset.mem_Icc.mp hr).1 hp hq).2
  have hsplit : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rwa [hsplit, Finset.prod_insert (by rw [Finset.mem_Icc]; omega), ← Finset.prod_sdiff hex] at hdis

private lemma qPochhammerInf_inv_split_two_mul {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {a p : ℕ}
    (ha : 0 < a) (hp : 0 < p) :
    (TauCeti.qPochhammerInf (q ^ a) (q ^ p))⁻¹ =
      (TauCeti.qPochhammerInf (q ^ a) (q ^ (2 * p)))⁻¹ *
        (TauCeti.qPochhammerInf (q ^ (a + p)) (q ^ (2 * p)))⁻¹ := by
  have h1 := QSeries.hasAbsLaurentSum_invQPochInfSeries ha hp hq
  rw [invQPoch_split_two_mul ha hp, PowerSeries.coe_mul] at h1
  exact h1.2.unique (hasAbsLaurentSum_mul hq0
    (QSeries.hasAbsLaurentSum_invQPochInfSeries (a := a) (p := 2 * p) ha (by omega) hq)
    (QSeries.hasAbsLaurentSum_invQPochInfSeries (a := a + p) (p := 2 * p)
      (by omega) (by omega) hq)).2

private lemma quintupleProd_nat_eq {q : ℂ} (hq0 : q ≠ 0) {l P : ℕ} (h2l : 2 * l < P) :
    quintupleProd (q ^ (l : ℤ)) (q ^ P) =
      TauCeti.qPochhammerInf (q ^ l) (q ^ P) * TauCeti.qPochhammerInf (q ^ (P - l)) (q ^ P) *
        TauCeti.qPochhammerInf (q ^ P) (q ^ P) *
        TauCeti.qPochhammerInf (q ^ (P + 2 * l)) (q ^ (2 * P)) *
        TauCeti.qPochhammerInf (q ^ (P - 2 * l)) (q ^ (2 * P)) := by
  rw [QSeries.quintupleProd_def, QSeries.thetaBracket_def, zpow_natCast,
    show q ^ P / q ^ l = q ^ (P - l) by
      rw [div_eq_iff (pow_ne_zero l hq0), ← pow_add, Nat.sub_add_cancel (by omega)],
    show q ^ P * (q ^ l) ^ 2 = q ^ (P + 2 * l) by rw [← pow_mul, ← pow_add, mul_comm l 2],
    show q ^ P / (q ^ l) ^ 2 = q ^ (P - 2 * l) by
      rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero l hq0)), ← pow_mul, mul_comm l 2, ← pow_add,
        Nat.sub_add_cancel (by omega)],
    show (q ^ P) ^ 2 = q ^ (2 * P) by rw [← pow_mul, mul_comm]]

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k b : ℕ} (hk : 0 < k)
    (hb : 0 < b) : TauCeti.qPochhammerInf (q ^ k) (q ^ b) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hb.ne')
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk.ne')

private lemma distinctSigned_mul_pair_nonneg {u v d : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    ∃ G : ℤ⟦X⟧, (∀ n, 0 ≤ PowerSeries.coeff n G) ∧ PowerSeries.coeff 0 G = 1 ∧
      (∀ {q : ℂ}, q ≠ 0 → ‖q‖ < 1 → HasAbsLaurentSum (G : ℤ⸨X⸩) q
        (TauCeti.qPochhammerInf (q ^ (u + v)) (q ^ (2 * d)) *
          ((TauCeti.qPochhammerInf (q ^ u) (q ^ d))⁻¹ *
            (TauCeti.qPochhammerInf (q ^ v) (q ^ d))⁻¹))) := by
  open scoped PowerSeries.WithPiTopology in
  let f : ℕ → ℤ⟦X⟧ := fun k ↦ PowerSeries.invOneSubXPowInt (u + d * k) +
    PowerSeries.invOneSubXPowInt (v + d * k) * (PowerSeries.X : ℤ⟦X⟧) ^ (v + d * k)
  have hf_dvd : ∀ n k, k ∉ Finset.range (n + 1) →
      (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) ∣ f k - 1 := fun n k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; rw [PowerSeries.X_pow_dvd_iff]; intro j hj
    dsimp [f]; rw [map_sub, map_add, PowerSeries.coeff_invOneSubXPowInt,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [Nat.not_le.mpr (show 0 < v + d * k by omega)]
    · simp [hj0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (by nlinarith : j < u + d * k),
        Nat.not_le.mpr (by nlinarith : j < v + d * k)]
  let G : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ k ∈ Finset.range (n + 1), f k)
  have hG_prod : HasProd f G :=
    PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (n + 1)) hf_dvd
  have hG_eq : PowerSeries.distinctSignedPartitionSeries
      (fun m ↦ u + v ≤ m ∧ (2 * d) ∣ m - (u + v)) *
      (PowerSeries.invQPochInfSeries u d * PowerSeries.invQPochInfSeries v d) = G := by
    have hP1 := PowerSeries.multipliable_one_sub_X_pow_arith (a := u + v) (p := 2 * d)
      (by omega) (by omega)
    have hP2 := PowerSeries.hasProd_invQPochInfSeries hu hd
    have hP3 := PowerSeries.hasProd_invQPochInfSeries hv hd
    set D := PowerSeries.distinctSignedPartitionSeries (fun m ↦ u + v ≤ m ∧ 2 * d ∣ m - (u + v))
    set T := ∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (u + v + 2 * d * k))
    have hds : D = T := by
      have h1 := PowerSeries.invQPochInfSeries_mul_distinctSigned_arith (a := u + v) (p := 2 * d)
        (by omega) (by omega)
      have h2 := PowerSeries.invQPochInfSeries_mul_tprod_one_sub (a := u + v) (p := 2 * d)
        (by omega) (by omega)
      calc D = (PowerSeries.invQPochInfSeries (u + v) (2 * d) * T) * D := by rw [h2, one_mul]
        _ = (PowerSeries.invQPochInfSeries (u + v) (2 * d) * D) * T := by ring
        _ = T := by rw [h1, one_mul]
    rw [hds, ← hP2.tprod_eq, ← hP3.tprod_eq, ← hP2.multipliable.tprod_mul hP3.multipliable,
      ← hP1.tprod_mul (hP2.multipliable.mul hP3.multipliable), ← hG_prod.tprod_eq]
    congr 1; funext k; dsimp only [f]
    rw [show u + v + 2 * d * k = (u + d * k) + (v + d * k) by ring, pow_add]
    linear_combination PowerSeries.invOneSubXPowInt (u + d * k) *
        PowerSeries.one_sub_mul_invOneSubXPowInt (show 0 < v + d * k by omega) +
      PowerSeries.invOneSubXPowInt (v + d * k) * (PowerSeries.X : ℤ⟦X⟧) ^ (v + d * k) *
        PowerSeries.one_sub_mul_invOneSubXPowInt (show 0 < u + d * k by omega)
  refine ⟨G, fun n ↦ ?_, ?_, fun {q} hq0 hq ↦ ?_⟩
  · rw [PowerSeries.coeff_mk]; refine PowerSeries.coeff_prod_nonneg _ (fun k _ m ↦ ?_) n
    dsimp [f]; rw [map_add, PowerSeries.coeff_mul_X_pow']
    refine add_nonneg (PowerSeries.coeff_invOneSubXPowInt_nonneg _ _) ?_
    split_ifs
    · exact PowerSeries.coeff_invOneSubXPowInt_nonneg _ _
    · exact le_rfl
  · dsimp [G, f]; rw [PowerSeries.coeff_mk, Finset.range_one, Finset.prod_singleton, map_add,
      PowerSeries.coeff_invOneSubXPowInt, PowerSeries.coeff_mul_X_pow']; simp [Nat.not_le.mpr hv]
  · rw [← hG_eq, PowerSeries.coe_mul, PowerSeries.coe_mul]
    exact hasAbsLaurentSum_mul hq0
      (QSeries.hasAbsLaurentSum_distinctSigned_arith (by omega) (by omega) hq)
      (hasAbsLaurentSum_mul hq0 (QSeries.hasAbsLaurentSum_invQPochInfSeries hu hd hq)
        (QSeries.hasAbsLaurentSum_invQPochInfSeries hv hd hq))

/-- Formal power-series product representation of `quintupleDivQPoch p l` when
$0 < l$, $2 l < p$, $3 l \ne p$, and $4 l \ne p$. -/
theorem quintupleDivQPoch_eq_coe_product {p : ℕ+} {l : ℕ} (hl0 : 0 < l) (h2l : 2 * l < (p : ℕ))
    (h3l : 3 * l ≠ (p : ℕ)) (h4l : 4 * l ≠ (p : ℕ)) :
    quintupleDivQPoch p l =
      ((PowerSeries.invQPochInfSeries (2 * l) (2 * (p : ℕ)) *
          PowerSeries.invQPochInfSeries (2 * (p : ℕ) - 2 * l) (2 * (p : ℕ)) *
          PowerSeries.restrictedPartitionSeries (fun m ↦
            (m - 1) % (p : ℕ) + 1 ∈
              Finset.Icc 1 ((p : ℕ) - 1) \ {l, 2 * l, (p : ℕ) - l, (p : ℕ) - 2 * l}) :
          ℤ⟦X⟧) : ℤ⸨X⸩) := by
  set P : ℕ := (p : ℕ); have hP : 0 < P := p.pos
  let Ex : Finset ℕ := {l, 2 * l, P - l, P - 2 * l}
  have hex_sub : Ex ⊆ Finset.Icc 1 (P - 1) := fun x hx ↦ by
    simp only [Ex, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]; rcases hx with rfl | rfl | rfl | rfl <;> omega
  refine QSeries.eq_of_hasAbsLaurentSum_complex (fun q hq0 hq ↦ hasAbs_quintupleDivQPoch hq0 hq p l)
    fun q hq0 hq ↦ ?_
  have hq_ne := norm_pos_iff.mp hq0
  have hRHS := hasAbsLaurentSum_mul hq_ne
    (hasAbsLaurentSum_mul hq_ne
      (QSeries.hasAbsLaurentSum_invQPochInfSeries (a := 2 * l) (p := 2 * P)
        (by omega) (by omega) hq)
      (QSeries.hasAbsLaurentSum_invQPochInfSeries (a := 2 * P - 2 * l) (p := 2 * P)
        (by omega) (by omega) hq))
    (hasAbs_restricted_sdiff hq hq_ne hP Ex)
  rw [← PowerSeries.coe_mul, ← PowerSeries.coe_mul] at hRHS
  suffices hval : quintupleProd (q ^ (l : ℤ)) (q ^ P) * (TauCeti.qPochhammerInf q q)⁻¹ = _ by
    rwa [hval]
  have hs2l := qPochhammerInf_inv_split_two_mul hq hq_ne (a := 2 * l) (by omega) hP
  have hs4 := qPochhammerInf_inv_split_two_mul hq hq_ne (a := P - 2 * l) (by omega) hP
  rw [show 2 * l + P = P + 2 * l by omega] at hs2l
  rw [show P - 2 * l + P = 2 * P - 2 * l by omega] at hs4
  have hEx : ∏ r ∈ Ex, (TauCeti.qPochhammerInf (q ^ r) (q ^ P))⁻¹ =
      (TauCeti.qPochhammerInf (q ^ l) (q ^ P))⁻¹ *
        ((TauCeti.qPochhammerInf (q ^ (2 * l)) (q ^ P))⁻¹ *
          ((TauCeti.qPochhammerInf (q ^ (P - l)) (q ^ P))⁻¹ *
            (TauCeti.qPochhammerInf (q ^ (P - 2 * l)) (q ^ P))⁻¹)) := by
    dsimp only [Ex]
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton]
  rw [quintupleProd_nat_eq hq_ne h2l, qPochhammerInf_self_dissect_sdiff hq hq_ne hP hex_sub,
    hEx, hs2l, hs4]
  field_simp [qPochhammerInf_pow_ne_zero hq hl0 hP,
    qPochhammerInf_pow_ne_zero hq (show 0 < P - l by omega) hP,
    qPochhammerInf_pow_ne_zero hq hP hP,
    qPochhammerInf_pow_ne_zero hq (show 0 < P + 2 * l by omega) (show 0 < 2 * P by omega),
    qPochhammerInf_pow_ne_zero hq (show 0 < P - 2 * l by omega) (show 0 < 2 * P by omega)]

private lemma restricted_sdiff_pos_of_coprime {P : ℕ} {Ex : Finset ℕ} {x y : ℕ}
    (hx1 : 1 ≤ x) (hxP : x < P) (hy1 : 1 ≤ y) (hyP : y < P)
    (hxEx : x ∉ Ex) (hyEx : y ∉ Ex) (hcop : Nat.Coprime x y) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 0 < PowerSeries.coeff t
      (PowerSeries.restrictedPartitionSeries (fun m ↦
        (m - 1) % P + 1 ∈ Finset.Icc 1 (P - 1) \ Ex)) := by
  refine ⟨x * y + 1, fun t ht ↦ PowerSeries.eventually_coeff_restrictedPartitionSeries_pos
    (fun m ↦ (m - 1) % P + 1 ∈ Finset.Icc 1 (P - 1) \ Ex) hx1 hy1 hcop ?_ ?_ t (by omega)⟩
  · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hx1]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, hxEx⟩
  · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hy1]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, by omega⟩, hyEx⟩

private lemma exists_powerSeries_quintupleDivQPoch {p : ℕ+} {l : ℕ} (hp : 10 < (p : ℕ))
    (hl0 : 0 < l) (h2l : 2 * l < (p : ℕ)) :
    ∃ F : ℤ⟦X⟧, quintupleDivQPoch p l = (F : ℤ⸨X⸩) ∧
      (∀ n, 0 ≤ PowerSeries.coeff n F) ∧ PowerSeries.coeff 0 F = 1 ∧
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ < t → 0 < PowerSeries.coeff t F := by
  set P : ℕ := (p : ℕ); have hP : 0 < P := p.pos
  by_cases h3l : 3 * l = P
  · let Ex6 : Finset ℕ := {1, l - 1, l, 2 * l, 2 * l + 1, P - 1}
    have hex_sub : Ex6 ⊆ Finset.Icc 1 (P - 1) := fun r hr ↦ by
      simp only [Ex6, Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Finset.mem_Icc]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    obtain ⟨G₁, hG₁_nn, hG₁_0, hG₁_abs⟩ :=
      distinctSigned_mul_pair_nonneg (u := 1) (v := l - 1) (d := P) (by omega) (by omega) hP
    obtain ⟨G₂, hG₂_nn, hG₂_0, hG₂_abs⟩ :=
      distinctSigned_mul_pair_nonneg (u := 2 * l + 1) (v := P - 1) (d := P)
        (by omega) (by omega) hP
    let R := PowerSeries.restrictedPartitionSeries
      (fun m ↦ (m - 1) % P + 1 ∈ Finset.Icc 1 (P - 1) \ Ex6)
    have hR_ev := restricted_sdiff_pos_of_coprime (P := P) (Ex := Ex6) (x := l + 1) (y := l + 2)
      (by omega) (by omega) (by omega) (by omega) (by simp [Ex6]; omega) (by simp [Ex6]; omega)
      (by rw [show l + 2 = (l + 1) + 1 by omega]; simp [Nat.coprime_self_add_right])
    have hG_nn := PowerSeries.coeff_mul_nonneg hG₁_nn hG₂_nn
    have hG_0 : PowerSeries.coeff 0 (G₁ * G₂) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG₁_0, hG₂_0, mul_one]
    obtain ⟨N, hN⟩ := PowerSeries.eventually_coeff_mul_pos
      (PowerSeries.coeff_restrictedPartitionSeries_nonneg _) hR_ev hG_nn (by omega)
    refine ⟨R * (G₁ * G₂), ?_, PowerSeries.coeff_mul_nonneg
      (PowerSeries.coeff_restrictedPartitionSeries_nonneg _) hG_nn, ?_,
      ⟨N, fun t ht ↦ hN t (by omega)⟩⟩
    · refine QSeries.eq_of_hasAbsLaurentSum_complex
        (fun q hq0 hq ↦ hasAbs_quintupleDivQPoch hq0 hq p l) fun q hq0 hq ↦ ?_
      have hq_ne := norm_pos_iff.mp hq0
      have hRG := hasAbsLaurentSum_mul hq_ne (hasAbs_restricted_sdiff hq hq_ne hP Ex6)
        (hasAbsLaurentSum_mul hq_ne (hG₁_abs hq_ne hq) (hG₂_abs hq_ne hq))
      rw [← PowerSeries.coe_mul, ← PowerSeries.coe_mul] at hRG
      suffices hval : quintupleProd (q ^ (l : ℤ)) (q ^ P) * (TauCeti.qPochhammerInf q q)⁻¹ = _ by
        rwa [hval]
      have hEx6 : ∏ r ∈ Ex6, (TauCeti.qPochhammerInf (q ^ r) (q ^ P))⁻¹ =
          (TauCeti.qPochhammerInf (q ^ 1) (q ^ P))⁻¹ *
            ((TauCeti.qPochhammerInf (q ^ (l - 1)) (q ^ P))⁻¹ *
              ((TauCeti.qPochhammerInf (q ^ l) (q ^ P))⁻¹ *
                ((TauCeti.qPochhammerInf (q ^ (2 * l)) (q ^ P))⁻¹ *
                  ((TauCeti.qPochhammerInf (q ^ (2 * l + 1)) (q ^ P))⁻¹ *
                    (TauCeti.qPochhammerInf (q ^ (P - 1)) (q ^ P))⁻¹)))) := by
        dsimp only [Ex6]
        rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton]
      rw [quintupleProd_nat_eq hq_ne h2l, show P - l = 2 * l by omega,
        show P + 2 * l = 2 * l + 1 + (P - 1) by omega, show P - 2 * l = 1 + (l - 1) by omega,
        qPochhammerInf_self_dissect_sdiff hq hq_ne hP hex_sub, hEx6]
      field_simp [qPochhammerInf_pow_ne_zero hq hl0 hP,
        qPochhammerInf_pow_ne_zero hq (show 0 < 2 * l by omega) hP,
        qPochhammerInf_pow_ne_zero hq hP hP]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_restrictedPartitionSeries, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG_0]
  · by_cases h4l : 4 * l = P
    · let Ex3 : Finset ℕ := {l, 2 * l, P - l}
      have hex_sub : Ex3 ⊆ Finset.Icc 1 (P - 1) := fun r hr ↦ by
        simp only [Ex3, Finset.mem_insert, Finset.mem_singleton] at hr
        rw [Finset.mem_Icc]; rcases hr with rfl | rfl | rfl <;> omega
      obtain ⟨x, y, hx1, hxP, hy1, hyP, hnx, hny, hcop⟩ :=
        QSeries.exists_coprime_not_mem_four (by omega : 11 ≤ P) l (2 * l) (P - l) (P - l)
      let R := PowerSeries.restrictedPartitionSeries
        (fun m ↦ (m - 1) % P + 1 ∈ Finset.Icc 1 (P - 1) \ Ex3)
      obtain ⟨N, hN⟩ := restricted_sdiff_pos_of_coprime (P := P) (Ex := Ex3) hx1 hxP hy1 hyP
        (by simpa [Ex3] using hnx) (by simpa [Ex3] using hny) hcop
      refine ⟨R, ?_, PowerSeries.coeff_restrictedPartitionSeries_nonneg _,
        by rw [PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.constantCoeff_restrictedPartitionSeries], ⟨N, fun t ht ↦ hN t (by omega)⟩⟩
      refine QSeries.eq_of_hasAbsLaurentSum_complex
        (fun q hq0 hq ↦ hasAbs_quintupleDivQPoch hq0 hq p l) fun q hq0 hq ↦ ?_
      have hq_ne := norm_pos_iff.mp hq0
      have hR_abs := hasAbs_restricted_sdiff hq hq_ne hP Ex3
      suffices hval : quintupleProd (q ^ (l : ℤ)) (q ^ P) * (TauCeti.qPochhammerInf q q)⁻¹ = _ by
        rwa [hval]
      have hs2l := qPochhammerInf_inv_split_two_mul hq hq_ne (a := 2 * l) (by omega) hP
      rw [show 2 * l + P = P + 2 * l by omega] at hs2l
      have hEx3 : ∏ r ∈ Ex3, (TauCeti.qPochhammerInf (q ^ r) (q ^ P))⁻¹ =
          (TauCeti.qPochhammerInf (q ^ l) (q ^ P))⁻¹ *
            ((TauCeti.qPochhammerInf (q ^ (2 * l)) (q ^ P))⁻¹ *
              (TauCeti.qPochhammerInf (q ^ (P - l)) (q ^ P))⁻¹) := by
        dsimp only [Ex3]
        rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton]
      rw [quintupleProd_nat_eq hq_ne h2l, show P - 2 * l = 2 * l by omega,
        qPochhammerInf_self_dissect_sdiff hq hq_ne hP hex_sub, hEx3, hs2l]
      field_simp [qPochhammerInf_pow_ne_zero hq hl0 hP,
        qPochhammerInf_pow_ne_zero hq (show 0 < P - l by omega) hP,
        qPochhammerInf_pow_ne_zero hq hP hP,
        qPochhammerInf_pow_ne_zero hq (show 0 < P + 2 * l by omega) (show 0 < 2 * P by omega),
        qPochhammerInf_pow_ne_zero hq (show 0 < 2 * l by omega) (show 0 < 2 * P by omega)]
    · obtain ⟨x, y, hx1, hxP, hy1, hyP, hnx, hny, hcop⟩ :=
        QSeries.exists_coprime_not_mem_four (by omega : 11 ≤ P) l (2 * l) (P - l) (P - 2 * l)
      let Ex4 : Finset ℕ := {l, 2 * l, P - l, P - 2 * l}
      let R := PowerSeries.restrictedPartitionSeries
        (fun m ↦ (m - 1) % P + 1 ∈ Finset.Icc 1 (P - 1) \ Ex4)
      let M := PowerSeries.invQPochInfSeries (2 * l) (2 * P) *
        PowerSeries.invQPochInfSeries (2 * P - 2 * l) (2 * P)
      have hM_nn := PowerSeries.coeff_mul_nonneg
        (PowerSeries.coeff_invQPochInfSeries_nonneg (2 * l) (2 * P))
        (PowerSeries.coeff_invQPochInfSeries_nonneg (2 * P - 2 * l) (2 * P))
      have hM_0 : PowerSeries.coeff 0 M = 1 := by
        dsimp [M]; simp [PowerSeries.coeff_zero_eq_constantCoeff]
      obtain ⟨N, hN⟩ := PowerSeries.eventually_coeff_mul_pos
        (PowerSeries.coeff_restrictedPartitionSeries_nonneg _)
        (restricted_sdiff_pos_of_coprime (P := P) (Ex := Ex4) hx1 hxP hy1 hyP hnx hny hcop)
        hM_nn (by rw [hM_0]; decide)
      refine ⟨M * R, quintupleDivQPoch_eq_coe_product hl0 h2l h3l h4l,
        PowerSeries.coeff_mul_nonneg hM_nn (PowerSeries.coeff_restrictedPartitionSeries_nonneg _),
        ?_, ⟨N, fun t ht ↦ by rw [mul_comm]; exact hN t (by omega)⟩⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_restrictedPartitionSeries, mul_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hM_0]

/-- Negative-degree coefficients of `quintupleDivQPoch p l` vanish for $10 < p$ and
$0 < 2 l < p$. -/
theorem coeff_quintupleDivQPoch_of_neg {p : ℕ+} {l : ℕ} (hp : 10 < (p : ℕ)) (hl0 : 0 < l)
    (h2l : 2 * l < (p : ℕ)) {t : ℤ} (ht : t < 0) :
    (quintupleDivQPoch p l).coeff t = 0 := by
  obtain ⟨F, hF, -⟩ := exists_powerSeries_quintupleDivQPoch hp hl0 h2l
  rw [hF, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, rfl⟩; exact absurd ht (not_lt.mpr (Nat.cast_nonneg n))

/-- Nonnegativity of all coefficients of `quintupleDivQPoch p l` for $10 < p$ and $0 < 2 l < p$. -/
theorem coeff_quintupleDivQPoch_nonneg {p : ℕ+} {l : ℕ} (hp : 10 < (p : ℕ)) (hl0 : 0 < l)
    (h2l : 2 * l < (p : ℕ)) (t : ℕ) :
    0 ≤ (quintupleDivQPoch p l).coeff (t : ℤ) := by
  obtain ⟨F, hF, hnn, -⟩ := exists_powerSeries_quintupleDivQPoch hp hl0 h2l
  rw [hF, LaurentSeries.coeff_coe_powerSeries]; exact hnn t

/-- Constant coefficient `1` of `quintupleDivQPoch p l` for $10 < p$ and $0 < 2 l < p$. -/
theorem coeff_quintupleDivQPoch_zero {p : ℕ+} {l : ℕ} (hp : 10 < (p : ℕ)) (hl0 : 0 < l)
    (h2l : 2 * l < (p : ℕ)) :
    (quintupleDivQPoch p l).coeff 0 = 1 := by
  obtain ⟨F, hF, _, h0, -⟩ := exists_powerSeries_quintupleDivQPoch hp hl0 h2l
  rw [hF, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries, h0]

/-- Eventual strict positivity of the coefficients of `quintupleDivQPoch p l` for $10 < p$ and
$0 < 2 l < p$. -/
theorem eventually_coeff_quintupleDivQPoch_pos {p : ℕ+} {l : ℕ} (hp : 10 < (p : ℕ)) (hl0 : 0 < l)
    (h2l : 2 * l < (p : ℕ)) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ < t → 0 < (quintupleDivQPoch p l).coeff (t : ℤ) := by
  obtain ⟨F, hF, _, _, t₀, ht₀⟩ := exists_powerSeries_quintupleDivQPoch hp hl0 h2l
  exact ⟨t₀, fun t ht ↦ by rw [hF, LaurentSeries.coeff_coe_powerSeries]; exact ht₀ t ht⟩

/-- Analytic unilateral power-series evaluation of `quintupleDivQPoch p l` over `𝕜`. -/
theorem tsum_coeff_quintupleDivQPoch_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {p : ℕ+} {l : ℕ} (hp : 10 < (p : ℕ)) (hl0 : 0 < l)
    (h2l : 2 * l < (p : ℕ)) :
    (∑' t : ℕ, ((quintupleDivQPoch p l).coeff t : 𝕜) * q ^ t) =
      quintupleProd (q ^ l) (q ^ (p : ℕ)) / TauCeti.qPochhammerInf q q := by
  have hinv := QSeries.hasAbsLaurentSum_invQPochInfSeries (𝕜 := 𝕜) Nat.one_pos Nat.one_pos hq
  rw [pow_one] at hinv
  have hbil := hasAbsLaurentSum_mul hq0 (hasAbsLaurentSum_quintupleSeries hq hq0 (l : ℤ) p) hinv
  rw [← quintupleDivQPoch_def, zpow_natCast, ← div_eq_mul_inv] at hbil
  have hzero : ∀ n : ℤ, n ∉ Set.range (Nat.cast : ℕ → ℤ) →
      (((quintupleDivQPoch p l).coeff n : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    have hlt : n < 0 := by by_contra hge; exact hn ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [coeff_quintupleDivQPoch_of_neg hp hl0 h2l hlt, Int.cast_zero, zero_mul]
  exact ((Nat.cast_injective.hasSum_iff hzero).mpr hbil.2).congr_fun
    (fun t ↦ by dsimp only [Function.comp_apply]; rw [zpow_natCast]) |>.tsum_eq

private lemma pent_ediv_eq {p : ℕ} (k l : ℤ) :
    -(3 * k * l + (p : ℤ) * (k * (3 * k - 1) / 2)) =
      -3 * k * l - k * (3 * k - 1) * (p : ℤ) / 2 := by
  have hd : (2 : ℤ) ∣ k * (3 * k - 1) := by
    rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
  have h1 := Int.mul_ediv_cancel' hd
  have h2 := Int.mul_ediv_cancel' (dvd_mul_of_dvd_left hd (p : ℤ))
  linarith [show (p : ℤ) * (2 * (k * (3 * k - 1) / 2)) = (p : ℤ) * (k * (3 * k - 1)) by rw [h1]]

/-- Parity-independent formal step-reduction of `quintupleSeries h p`. -/
theorem quintupleSeries_step_reduce_ite (p : ℕ+) (h : ℤ) :
    let k := h / (p : ℤ); let l := h % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let H := -3 * k * l - k * (3 * k - 1) * (p : ℤ) / 2
    quintupleSeries (R := ℤ) h p =
      (if 2 * l ≤ (p : ℤ) then (1 : ℤ) else -1) •
        (single (H + ε) 1 * quintupleSeries (l + ε) p) := by
  dsimp only; set k := h / (p : ℤ); set l := h % (p : ℤ)
  have hsplit : h = l + k * (p : ℤ) := by
    have := Int.emod_add_mul_ediv h (p : ℤ); dsimp [k, l]; linarith
  have hshift := hsplit ▸ LaurentSeries.quintupleSeries_shift (R := ℤ) l p k
  rw [pent_ediv_eq k l] at hshift
  by_cases hle : 2 * l ≤ (p : ℤ)
  · simp [hle, hshift]
  · simp only [hle, ↓reduceIte, neg_one_smul]
    set H := -(3 * k) * l - k * (3 * k - 1) * (p : ℤ) / 2
    rw [hshift, show -3 * k * l - k * (3 * k - 1) * (p : ℤ) / 2 = H by ring,
      LaurentSeries.quintupleSeries_eq_neg_mul_reflect l p,
      show (p : ℤ) - l = l + ((p : ℤ) - 2 * l) by ring,
      neg_mul, mul_neg, ← mul_assoc, HahnSeries.single_mul_single, mul_one]

/-- Parity-independent analytic step-reduction of `quintupleProd (q ^ h) (q ^ (p : ℕ))`. -/
theorem quintupleProd_step_reduce_ite {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (h : ℤ) :
    let k := h / (p : ℤ); let l := h % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let H := -3 * k * l - k * (3 * k - 1) * (p : ℤ) / 2
    quintupleProd (q ^ h) (q ^ (p : ℕ)) =
      (if 2 * l ≤ (p : ℤ) then (1 : 𝕜) else -1) * q ^ (H + ε) *
        quintupleProd (q ^ (l + ε)) (q ^ (p : ℕ)) := by
  have hL := hasAbsLaurentSum_quintupleSeries hq hq0 h p
  rw [quintupleSeries_step_reduce_ite p h] at hL; dsimp only at hL ⊢
  set k := h / (p : ℤ); set l := h % (p : ℤ)
  set ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
  set H := -3 * k * l - k * (3 * k - 1) * (p : ℤ) / 2
  have hs := hasAbsLaurentSum_mul hq0 (by simpa using hasAbsLaurentSum_single (H + ε) 1 q)
    (hasAbsLaurentSum_quintupleSeries hq hq0 (l + ε) p)
  by_cases hle : 2 * l ≤ (p : ℤ)
  · simp only [hle, ↓reduceIte, one_smul, one_mul] at hL ⊢; exact hL.2.unique hs.2
  · simp only [hle, ↓reduceIte, neg_one_smul] at hL ⊢
    simpa [neg_mul] using hL.2.unique (QSeries.hasAbsLaurentSum_neg hs).2

/-- Formal step-reduction of `quintupleSeries h p` with sign $(-1)^\varepsilon$ for odd $p$. -/
theorem quintupleSeries_step_reduce (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) (h : ℤ) :
    let k := h / (p : ℤ); let l := h % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let H := -3 * k * l - k * (3 * k - 1) * (p : ℤ) / 2
    quintupleSeries (R := ℤ) h p =
      (((-1 : ℤˣ) ^ ε : ℤˣ) : ℤ) • (single (H + ε) 1 * quintupleSeries (l + ε) p) := by
  dsimp only; rw [quintupleSeries_step_reduce_ite p h]; congr 1
  split_ifs with hle
  · simp
  · obtain ⟨m, hm⟩ : Odd ((p : ℤ) - 2 * (h % (p : ℤ))) := ⟨(p : ℤ) / 2 - h % (p : ℤ), by omega⟩
    rw [hm, zpow_add, zpow_one, zpow_mul]; simp

/-- Analytic step-reduction of `quintupleProd (q ^ h) (q ^ (p : ℕ))` with sign $(-1)^\varepsilon$
for odd $p$. -/
theorem quintupleProd_step_reduce {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (p : ℕ+) (hp2 : (p : ℕ) % 2 = 1) (h : ℤ) :
    let k := h / (p : ℤ); let l := h % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let H := -3 * k * l - k * (3 * k - 1) * (p : ℤ) / 2
    quintupleProd (q ^ h) (q ^ (p : ℕ)) =
      (-1 : 𝕜) ^ ε * q ^ (H + ε) * quintupleProd (q ^ (l + ε)) (q ^ (p : ℕ)) := by
  dsimp only; rw [quintupleProd_step_reduce_ite hq hq0 p h]; congr 2
  split_ifs with hle
  · simp
  · obtain ⟨m, hm⟩ : Odd ((p : ℤ) - 2 * (h % (p : ℤ))) := ⟨(p : ℤ) / 2 - h % (p : ℤ), by omega⟩
    rw [hm, zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_one, zpow_mul, zpow_two]; norm_num

/-- Even-$p$ counterexample at $p = 4, h = 3$: $Q(X^3, X^4) = -X^{-2} Q(X, X^4) \ne
(-1)^{-2} X^{-2} Q(X, X^4)$. -/
theorem quintupleSeries_step_reduce_even_counterexample :
    quintupleSeries (R := ℤ) 3 4 = -(single (-2) 1 * quintupleSeries 1 4) ∧
      quintupleSeries (R := ℤ) 3 4 ≠
        (((-1 : ℤˣ) ^ (-2 : ℤ) : ℤˣ) : ℤ) • (single (-2) 1 * quintupleSeries 1 4) := by
  have hred := quintupleSeries_step_reduce_ite 4 3
  rw [show (3 : ℤ) / ((4 : ℕ+) : ℤ) = 0 by decide,
    show (3 : ℤ) % ((4 : ℕ+) : ℤ) = 3 by decide] at hred
  simp only [show ¬ (2 * (3 : ℤ) ≤ ((4 : ℕ+) : ℤ)) by decide, ↓reduceIte,
    show ((4 : ℕ+) : ℤ) - 2 * 3 = -2 by decide] at hred
  rw [show -3 * (0 : ℤ) * 3 - 0 * (3 * 0 - 1) * ((4 : ℕ+) : ℤ) / 2 + -2 = -2 by decide,
    show (3 : ℤ) + -2 = 1 by decide, neg_one_smul] at hred
  refine ⟨hred, fun heq ↦ ?_⟩
  rw [show (((-1 : ℤˣ) ^ (-2 : ℤ) : ℤˣ) : ℤ) = 1 by decide, one_smul, hred] at heq
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hs := hasAbsLaurentSum_mul hq0
    (by simpa using hasAbsLaurentSum_single (-2 : ℤ) 1 (1 / 2 : ℂ))
    (hasAbsLaurentSum_quintupleSeries hq hq0 1 4)
  have hval := (heq ▸ QSeries.hasAbsLaurentSum_neg hs).2.unique hs.2
  have hQ0 : quintupleProd ((1 / 2 : ℂ) ^ ((1 : ℕ) : ℤ)) ((1 / 2 : ℂ) ^ 4) = 0 := by
    have : 2 * ((1 / 2 : ℂ) ^ (-2 : ℤ) *
        quintupleProd ((1 / 2 : ℂ) ^ ((1 : ℕ) : ℤ)) ((1 / 2 : ℂ) ^ 4)) = 0 := by
      have hsub : -(quintupleProd ((1 / 2 : ℂ) ^ (1 : ℤ)) ((1 / 2 : ℂ) ^ (4 : ℕ)) *
          ((1 / 2 : ℂ) ^ (-2 : ℤ))) =
          ((1 / 2 : ℂ) ^ (-2 : ℤ) *
            quintupleProd ((1 / 2 : ℂ) ^ (1 : ℤ)) ((1 / 2 : ℂ) ^ (4 : ℕ))) := by
        simpa [mul_comm] using hval
      linear_combination -hsub
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))).resolve_left
      (by norm_num)
  rw [quintupleProd_nat_eq (l := 1) (P := 4) hq0 (by decide)] at hQ0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (qPochhammerInf_pow_ne_zero hq (by decide) (by decide))
    (qPochhammerInf_pow_ne_zero hq (by decide) (by decide)))
    (qPochhammerInf_pow_ne_zero hq (by decide) (by decide)))
    (qPochhammerInf_pow_ne_zero hq (by decide) (by decide)))
    (qPochhammerInf_pow_ne_zero hq (by decide) (by decide)) hQ0

/-! ### Part 4: Quotient Sign Patterns and $p = 13$ Sign Table -/

private lemma ediv_three_mul_eq {p : ℕ+} {X h : ℤ} (h3 : (3 : ℤ) ∣ X)
    (hx : X / 3 = (p : ℤ) * h) : X / (3 * (p : ℤ)) = h := by
  have hX : X = (3 * (p : ℤ)) * h := by linarith [Int.mul_ediv_cancel' h3]
  have hpZ : (0 : ℤ) < p := by exact_mod_cast p.pos
  rw [hX, Int.mul_ediv_cancel_left _ (by positivity)]

private lemma expand_quintuple_mul_invQPoch (p : ℕ+) (h : ℤ) :
    quintupleSeries ((p : ℤ) * h) (p ^ 2) *
        LaurentSeries.expand ℤ p (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) =
      LaurentSeries.expand ℤ p
        (quintupleSeries h p * (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩)) := by
  have hpart : (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) =
      (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩) :=
    QSeries.eq_of_hasAbsLaurentSum_complex
      (fun _ _ hq ↦ QSeries.hasAbsLaurentSum_partitionSeries hq)
      (fun _ _ hq ↦ by
        simpa using QSeries.hasAbsLaurentSum_invQPochInfSeries Nat.one_pos Nat.one_pos hq)
  rw [hpart, map_mul, LaurentSeries.quintupleSeries_expand, show p * p = p ^ 2 from (sq p).symm]

private def quotientSignAlt (p : ℕ+) (m n b r h h' : ℤ) : Prop :=
  let l := h % (p : ℤ); let l' := h' % (p : ℤ)
  let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
  let ε' := if 2 * l' ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l'
  (l = 0 ∨ l' = 0 → ∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∧
    (l ≠ 0 → l' ≠ 0 → ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
      Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = (((-1 : ℤˣ) ^ (ε + ε') : ℤˣ) : ℤ))

private lemma quotientSignAlt_or {p : ℕ+} {m n b r h h' : ℤ} (hd : quotientSignAlt p m n b r h h') :
    let l := h % (p : ℤ); let l' := h' % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let ε' := if 2 * l' ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l'
    (∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∨
      (∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
        Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = (((-1 : ℤˣ) ^ (ε + ε') : ℤˣ) : ℤ)) := by
  dsimp only [quotientSignAlt] at hd ⊢
  by_cases hl : h % (p : ℤ) = 0
  · exact Or.inl (hd.1 (Or.inl hl))
  · by_cases hl' : h' % (p : ℤ) = 0
    · exact Or.inl (hd.1 (Or.inr hl'))
    · exact Or.inr (hd.2 hl hl')

private lemma dissectComponent_quotient_factor {p : ℕ+} {m n b r γ h h' : ℤ}
    (hp2 : (p : ℕ) % 2 = 1) (hp10 : 10 < (p : ℕ)) (hmod_r : γ ≡ r [ZMOD (p : ℕ)])
    (hcomp : dissectComponent p r (quintuplePairSeries p m n b) =
      single γ 1 * (quintupleSeries ((p : ℤ) * h) (p ^ 2) *
        quintupleSeries ((p : ℤ) * h') (p ^ 2))) :
    quotientSignAlt p m n b r h h' := by
  dsimp only [quotientSignAlt]
  set l := h % (p : ℤ); set l' := h' % (p : ℤ)
  set ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
  set ε' := if 2 * l' ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l'
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast p.pos
  have hl_nn := Int.emod_nonneg h hp_pos.ne'; have hl_lt := Int.emod_lt_of_pos h hp_pos
  have hl'_nn := Int.emod_nonneg h' hp_pos.ne'; have hl'_lt := Int.emod_lt_of_pos h' hp_pos
  have hQ_comp : dissectComponent p r (quintupleQuotientSeries p m n b) =
      single γ 1 * LaurentSeries.expand ℤ p
        ((quintupleSeries h p * (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩)) *
          (quintupleSeries h' p * (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩))) := by
    rw [quintupleQuotientSeries_def, sq, ← map_mul, LaurentSeries.dissectComponent_mul_expand,
      hcomp, map_mul, show single γ 1 * (quintupleSeries ((p : ℤ) * h) (p ^ 2) *
          quintupleSeries ((p : ℤ) * h') (p ^ 2)) *
        (LaurentSeries.expand ℤ p (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) *
          LaurentSeries.expand ℤ p (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩)) =
        single γ 1 * ((quintupleSeries ((p : ℤ) * h) (p ^ 2) *
            LaurentSeries.expand ℤ p (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩)) *
          (quintupleSeries ((p : ℤ) * h') (p ^ 2) *
            LaurentSeries.expand ℤ p (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩))) by ring,
      expand_quintuple_mul_invQPoch, expand_quintuple_mul_invQPoch, ← map_mul]
  constructor
  · rintro (hl0 | hl'0) t
    · have hz : quintupleSeries (R := ℤ) h p = 0 := quintupleSeries_eq_zero_of_modEq_zero
        (Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero hl0))
      rw [hz, zero_mul, zero_mul, map_zero, mul_zero] at hQ_comp
      rw [coeffB_def]; exact (LaurentSeries.dissectComponent_eq_zero_iff p r _).mp hQ_comp t
    · have hz : quintupleSeries (R := ℤ) h' p = 0 := quintupleSeries_eq_zero_of_modEq_zero
        (Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero hl'0))
      rw [hz, zero_mul, mul_zero, map_zero, mul_zero] at hQ_comp
      rw [coeffB_def]; exact (LaurentSeries.dissectComponent_eq_zero_iff p r _).mp hQ_comp t
  · intro hl0 hl'0
    set k := h / (p : ℤ); set k' := h' / (p : ℤ)
    set H := -3 * k * l - k * (3 * k - 1) * (p : ℤ) / 2
    set H' := -3 * k' * l' - k' * (3 * k' - 1) * (p : ℤ) / 2
    set m₁ : ℕ := (l + ε).toNat; set m₂ : ℕ := (l' + ε').toNat
    have hpZ2 : (p : ℤ) % 2 = 1 := by omega
    have hm₁ : 0 < m₁ ∧ 2 * m₁ < (p : ℕ) ∧ (m₁ : ℤ) = l + ε := by
      dsimp [m₁, ε]; split_ifs <;> refine ⟨by omega, by omega, Int.toNat_of_nonneg (by omega)⟩
    have hm₂ : 0 < m₂ ∧ 2 * m₂ < (p : ℕ) ∧ (m₂ : ℤ) = l' + ε' := by
      dsimp [m₂, ε']; split_ifs <;> refine ⟨by omega, by omega, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨F₁, hF₁, hF₁_nn, _, N₁, hN₁⟩ := exists_powerSeries_quintupleDivQPoch hp10 hm₁.1 hm₁.2.1
    obtain ⟨F₂, hF₂, hF₂_nn, _, N₂, hN₂⟩ := exists_powerSeries_quintupleDivQPoch hp10 hm₂.1 hm₂.2.1
    obtain ⟨N, hN⟩ := PowerSeries.eventually_coeff_mul_pos_of_pos_both
      hF₁_nn ⟨N₁ + 1, fun n hn ↦ hN₁ n (by omega)⟩ hF₂_nn ⟨N₂ + 1, fun n hn ↦ hN₂ n (by omega)⟩
    have hstep1 : quintupleSeries (R := ℤ) h p =
        (((-1 : ℤˣ) ^ ε : ℤˣ) : ℤ) • (single (H + ε) 1 * quintupleSeries (l + ε) p) :=
      quintupleSeries_step_reduce p hp2 h
    have hstep2 : quintupleSeries (R := ℤ) h' p =
        (((-1 : ℤˣ) ^ ε' : ℤˣ) : ℤ) • (single (H' + ε') 1 * quintupleSeries (l' + ε') p) :=
      quintupleSeries_step_reduce p hp2 h'
    set sgn : ℤ := (((-1 : ℤˣ) ^ (ε + ε') : ℤˣ) : ℤ)
    have hprod_red :
        (quintupleSeries h p * (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩)) *
          (quintupleSeries h' p * (PowerSeries.invQPochInfSeries 1 1 : ℤ⸨X⸩)) =
        sgn • (single (H + ε + (H' + ε')) 1 * ((F₁ * F₂ : ℤ⟦X⟧) : ℤ⸨X⸩)) := by
      have hsgn : (((-1 : ℤˣ) ^ ε : ℤˣ) : ℤ) * (((-1 : ℤˣ) ^ ε' : ℤˣ) : ℤ) = sgn := by
        dsimp [sgn]; rw [zpow_add, Units.val_mul]
      have hss : (single (H + ε + (H' + ε')) 1 : ℤ⸨X⸩) = single (H + ε) 1 * single (H' + ε') 1 := by
        rw [HahnSeries.single_mul_single, mul_one]
      rw [hstep1, hstep2, ← hm₁.2.2, ← hm₂.2.2, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
        PowerSeries.coe_mul, ← hF₁, ← hF₂, quintupleDivQPoch_def, quintupleDivQPoch_def,
        hss, ← hsgn, Int.cast_mul]
      ring
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℤ, γ - r = (p : ℤ) * q₀ := by
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod_r.symm; exact ⟨c, by linarith⟩
    let shift : ℤ := q₀ + H + ε + (H' + ε')
    refine ⟨shift + (N : ℤ), fun t ht ↦ ?_⟩
    have hc_eq : coeffB p m n b ((p : ℤ) * t + r) =
        (dissectComponent p r (quintupleQuotientSeries p m n b)).coeff ((p : ℤ) * t + r) := by
      rw [LaurentSeries.coeff_dissectComponent, ite_eq_left ⟨t, by ring⟩, coeffB_def]
    rw [hc_eq, hQ_comp, hprod_red, zsmul_eq_mul, map_mul, map_mul, map_intCast,
      LaurentSeries.expand_single, show single γ (1 : ℤ) *
          ((sgn : ℤ⸨X⸩) * (single ((p : ℤ) * (H + ε + (H' + ε'))) 1 *
            LaurentSeries.expand ℤ p ((F₁ * F₂ : ℤ⟦X⟧) : ℤ⸨X⸩))) =
        sgn • ((single γ 1 * single ((p : ℤ) * (H + ε + (H' + ε'))) 1) *
          LaurentSeries.expand ℤ p ((F₁ * F₂ : ℤ⟦X⟧) : ℤ⸨X⸩)) by rw [zsmul_eq_mul]; ring,
      HahnSeries.single_mul_single, mul_one, HahnSeries.coeff_smul, HahnSeries.coeff_single_mul,
      one_mul, smul_eq_mul]
    set u : ℕ := (t - shift).toNat
    have hu_eq : (u : ℤ) = t - shift := Int.toNat_of_nonneg (by omega)
    rw [show (p : ℤ) * t + r - (γ + (p : ℤ) * (H + ε + (H' + ε'))) = (p : ℤ) * (u : ℤ) by
        rw [hu_eq]; dsimp [shift]; linear_combination -hq₀,
      LaurentSeries.coeff_expand_mul, LaurentSeries.coeff_coe_powerSeries]
    have hpos : 0 < PowerSeries.coeff u (F₁ * F₂) := hN u (by omega)
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (ε + ε')) with hs | hs
    · rw [show sgn = 1 by dsimp [sgn]; rw [hs]; rfl, one_mul, Int.sign_eq_one_iff_pos.mpr hpos]
    · rw [show sgn = -1 by dsimp [sgn]; rw [hs]; rfl, neg_one_mul, Int.sign_neg,
        Int.sign_eq_one_iff_pos.mpr hpos]

private lemma coeffB_sign_dichotomy_branch_two (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 1) {m n b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hn3 : (3 : ℤ) ∣ n) (hm3 : m ≡ 2 [ZMOD 3]) (hbp : IsCoprime b (p : ℤ))
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    quotientSignAlt p m n b r (-b - κ * m + ((p : ℤ) + m + n) / 6)
      (κ * n + ((p : ℤ) + m - n) / 6) := by
  have hp13 : 13 ≤ (p : ℕ) := by have := hp.ne_one; omega
  have hpb : ¬ ((p : ℕ) : ℤ) ∣ b := fun hdvd ↦
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (hbp.isUnit_of_dvd' hdvd dvd_rfl)
  exact dissectComponent_quotient_factor (by omega) (by omega) ((paramGamma_modEq p m b κ).trans hκ)
    (by rw [dissectComponent_one_mod_twelve_two p hp hp12 hmn hn3 hm3 hpb hκ,
      (two_mul_sq_sub_paramAlpha_ediv_three hp12 hmn hn3 hm3 b κ).2.2,
      (paramBeta_sub_sq_ediv_three hp12 hmn hn3 hm3 κ).2.2])

/-- Exact sign/vanishing dichotomy for $b_{p t + r}$ when $p \equiv 1 \pmod{12}$ is prime,
$p = m^2 + n^2$, $3 \mid n$, $(b, p) = 1$, and $3 b \kappa m \equiv r \pmod p$. -/
theorem coeffB_sign_dichotomy_one_mod_twelve (p : ℕ+) (hp : (p : ℕ).Prime)
    (hp12 : (p : ℕ) % 12 = 1) {m n b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2)
    (hn3 : (3 : ℤ) ∣ n) (hbp : IsCoprime b (p : ℤ)) (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    let h := if m % 3 = 1 then (paramAlpha p m n b κ - (p : ℤ) ^ 2) / (3 * (p : ℤ))
      else (2 * (p : ℤ) ^ 2 - paramAlpha p m n b κ) / (3 * (p : ℤ))
    let h' := if m % 3 = 1 then (2 * (p : ℤ) ^ 2 - paramBeta p m n κ) / (3 * (p : ℤ))
      else (paramBeta p m n κ - (p : ℤ) ^ 2) / (3 * (p : ℤ))
    let l := h % (p : ℤ); let l' := h' % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let ε' := if 2 * l' ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l'
    (l = 0 ∨ l' = 0 → ∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∧
      (l ≠ 0 → l' ≠ 0 → ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
        Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = (((-1 : ℤˣ) ^ (ε + ε') : ℤˣ) : ℤ)) := by
  have hp13 : 13 ≤ (p : ℕ) := by have := hp.ne_one; omega
  have hpb : ¬ ((p : ℕ) : ℤ) ∣ b := fun hdvd ↦
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (hbp.isUnit_of_dvd' hdvd dvd_rfl)
  dsimp only
  rcases m_mod_three_dichotomy hp12 hmn hn3 with hm1 | hm2
  · have hm_rem : m % 3 = 1 := hm1
    have ha := paramAlpha_sub_sq_ediv_three hp12 hmn hn3 hm1 b κ
    have hb := two_mul_sq_sub_paramBeta_ediv_three hp12 hmn hn3 hm1 κ
    simp only [hm_rem, ↓reduceIte, ediv_three_mul_eq ha.1 ha.2.2, ediv_three_mul_eq hb.1 hb.2.2]
    exact dissectComponent_quotient_factor (by omega) (by omega)
      ((paramGamma_modEq p m b κ).trans hκ)
      (by rw [dissectComponent_one_mod_twelve_one p hp hp12 hmn hn3 hm1 hpb hκ, ha.2.2, hb.2.2])
  · have hm_rem : m % 3 = 2 := hm2; have hne1 : m % 3 ≠ 1 := by omega
    have ha := two_mul_sq_sub_paramAlpha_ediv_three hp12 hmn hn3 hm2 b κ
    have hb := paramBeta_sub_sq_ediv_three hp12 hmn hn3 hm2 κ
    simp only [hne1, ↓reduceIte, ediv_three_mul_eq ha.1 ha.2.2, ediv_three_mul_eq hb.1 hb.2.2]
    exact coeffB_sign_dichotomy_branch_two p hp hp12 hmn hn3 hm2 hbp hκ

/-- Quotient sign alternative for $m \equiv 1 \pmod 3$. -/
theorem coeffB_sign_one_mod_twelve_one (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1)
    {m n b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n)
    (hm3 : m ≡ 1 [ZMOD 3]) (hbp : IsCoprime b (p : ℤ))
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    let h := b + κ * m + ((p : ℤ) - m - n) / 6; let h' := -κ * n + ((p : ℤ) - m + n) / 6
    let l := h % (p : ℤ); let l' := h' % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let ε' := if 2 * l' ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l'
    (∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∨ (∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
      Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = (((-1 : ℤˣ) ^ (ε + ε') : ℤˣ) : ℤ)) := by
  have hd := coeffB_sign_dichotomy_one_mod_twelve p hp hp12 hmn hn3 hbp hκ
  have hm_rem : m % 3 = 1 := hm3
  have ha := paramAlpha_sub_sq_ediv_three hp12 hmn hn3 hm3 b κ
  have hb := two_mul_sq_sub_paramBeta_ediv_three hp12 hmn hn3 hm3 κ
  dsimp only at hd
  simp only [hm_rem, ↓reduceIte, ediv_three_mul_eq ha.1 ha.2.2, ediv_three_mul_eq hb.1 hb.2.2] at hd
  exact quotientSignAlt_or hd

/-- Quotient sign alternative for $m \equiv 2 \pmod 3$. -/
theorem coeffB_sign_one_mod_twelve_two (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1)
    {m n b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n)
    (hm3 : m ≡ 2 [ZMOD 3]) (hbp : IsCoprime b (p : ℤ))
    (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    let h := -b - κ * m + ((p : ℤ) + m + n) / 6; let h' := κ * n + ((p : ℤ) + m - n) / 6
    let l := h % (p : ℤ); let l' := h' % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let ε' := if 2 * l' ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l'
    (∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∨ (∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
      Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = (((-1 : ℤˣ) ^ (ε + ε') : ℤˣ) : ℤ)) :=
  quotientSignAlt_or (coeffB_sign_dichotomy_branch_two p hp hp12 hmn hn3 hm3 hbp hκ)

/-- Combined quotient sign alternative across both branches $m \equiv 1, 2 \pmod 3$. -/
theorem coeffB_sign_one_mod_twelve (p : ℕ+) (hp : (p : ℕ).Prime) (hp12 : (p : ℕ) % 12 = 1)
    {m n b r κ : ℤ} (hmn : (p : ℤ) = m ^ 2 + n ^ 2) (hn3 : (3 : ℤ) ∣ n)
    (hbp : IsCoprime b (p : ℤ)) (hκ : 3 * b * κ * m ≡ r [ZMOD (p : ℕ)]) :
    let h := if m % 3 = 1 then (paramAlpha p m n b κ - (p : ℤ) ^ 2) / (3 * (p : ℤ))
      else (2 * (p : ℤ) ^ 2 - paramAlpha p m n b κ) / (3 * (p : ℤ))
    let h' := if m % 3 = 1 then (2 * (p : ℤ) ^ 2 - paramBeta p m n κ) / (3 * (p : ℤ))
      else (paramBeta p m n κ - (p : ℤ) ^ 2) / (3 * (p : ℤ))
    let l := h % (p : ℤ); let l' := h' % (p : ℤ)
    let ε := if 2 * l ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l
    let ε' := if 2 * l' ≤ (p : ℤ) then (0 : ℤ) else (p : ℤ) - 2 * l'
    (∀ t : ℤ, coeffB p m n b ((p : ℤ) * t + r) = 0) ∨ (∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
      Int.sign (coeffB p m n b ((p : ℤ) * t + r)) = (((-1 : ℤˣ) ^ (ε + ε') : ℤˣ) : ℤ)) :=
  quotientSignAlt_or (coeffB_sign_dichotomy_one_mod_twelve p hp hp12 hmn hn3 hbp hκ)

/-- Complete 13-residue sign pattern `[-1, 1, 1, 1, -1, -1, 0, 1, 1, 0, 1, 1, -1]` for
$b_{13 t + r}$ when $p = 13 = 2^2 + 3^2$ and $b = 5$. -/
theorem coeffB_p13_sign_pattern (r : Fin 13) :
    let signTable : Fin 13 → ℤ := ![-1, 1, 1, 1, -1, -1, 0, 1, 1, 0, 1, 1, -1]
    (signTable r = 0 ∧ ∀ t : ℤ, coeffB 13 2 3 5 (13 * t + (r : ℤ)) = 0) ∨
      (signTable r ≠ 0 ∧ ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t →
        Int.sign (coeffB 13 2 3 5 (13 * t + (r : ℤ))) = signTable r) := by
  dsimp only
  have hcop : IsCoprime (5 : ℤ) ((13 : ℕ+) : ℤ) := by decide
  let κMap : Fin 13 → ℤ := ![0, 10, 7, 4, 1, 11, 8, 5, 2, 12, 9, 6, 3]
  have hκ : 3 * (5 : ℤ) * κMap r * 2 ≡ (r : ℤ) [ZMOD (13 : ℕ)] := by fin_cases r <;> decide
  have hd := coeffB_sign_dichotomy_branch_two 13 (by decide) (by decide)
    (m := 2) (n := 3) (b := 5) (r := (r : ℤ)) (κ := κMap r)
    (by decide) (by decide) (by decide) hcop hκ
  dsimp only [quotientSignAlt] at hd; have h13 : ((13 : ℕ+) : ℤ) = 13 := rfl
  fin_cases r <;>
  · first
    | refine Or.inl ⟨by decide, fun t ↦ ?_⟩; simpa [h13] using hd.1 (by decide) t
    | refine Or.inr ⟨by decide, ?_⟩
      obtain ⟨t₀, ht₀⟩ := hd.2 (by decide) (by decide)
      exact ⟨t₀, fun t ht ↦ by
        have hval := ht₀ t ht; rw [h13] at hval; exact hval.trans (by decide)⟩

end Papers.arxiv_2603_04666
