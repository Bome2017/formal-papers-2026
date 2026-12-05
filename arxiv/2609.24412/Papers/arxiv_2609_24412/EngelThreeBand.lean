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

public import Papers.arxiv_2609_24412.LimInfLimSup

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Three-Band Engel Data and the Non-Convergence Gap at $t = 3$

This module establishes the three-band structure of Engel remainder-set data for $j \ge 2$ and
proves the strict oscillation lower bound $\beta_E(j, 3) - \alpha_E(j, 3) \ge 1 / (4 \cdot 3^j)$
using standard Lean axioms:

- **Engel tail stripping and three-band data (Lemmas 5.8–5.9)**: proves the tail-stripping
  identity for $A_E$, classifies $\mathcal{D}_E(j, 3) = \{d_*\} \cup \{d_r : 0 \le r < j\}$, and
  computes the moduli $m(d_r) = 2^{j-r} 3^r$, $m(d_*) = 3^j$, and shift congruences
  $A_E(d_r) \equiv (3^r + 1)/2 \pmod{2^{j-r} 3^r}$.
- **Exact three-band density and oscillation gap (Proposition 5.2)**: evaluates
  $M_E(j, 3) = 6^j$, proves $\alpha_E(j, 3) = 2^{1-j} - 3^{-j}$, and proves
  $\beta_E(j, 3) - \alpha_E(j, 3) \ge 1 / (4 \cdot 3^j)$.

## Main declarations

- **Three-band Engel data (Lemmas 5.8–5.9)**: `engel_tail_stripping`, `engelBand3Tuple`,
  `engelBand3Tuple_def`, `engelBand3Star`, `engelBand3Star_def`, `engelData_three_eq`,
  `tupleMod_engelBand3Tuple`, `tupleMod_engelBand3Star`, `engelCoeff_engelBand3Tuple_eq`,
  `engelCoeff_engelBand3Tuple_modEq`.
- **Non-convergence gap at $t = 3$ (Proposition 5.2)**: `engelModulus_three`,
  `engelAlpha_three`, `engelAlpha_three_zpow`, `engelBeta_sub_engelAlpha_three_ge`,
  `prop_limit_nonexistence_engel`.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 5, Proposition 5.2:
  `prop_limit_nonexistence_engel`, `engelModulus_three`, `engelAlpha_three`,
  `engelBeta_sub_engelAlpha_three_ge`.
- Section 5, Lemmas 5.8 and 5.9: `engel_tail_stripping`, `engelData_three_eq`,
  `tupleMod_engelBand3Tuple`, `tupleMod_engelBand3Star`, `engelCoeff_engelBand3Tuple_modEq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24412

open Finset

/-! ### 1. Lemma 5.8 and Lemma 5.9: Engel tail stripping and three-band data -/

/-- Engel tail-stripping identity (Lemma 5.8):
$A_E(\mathbf{u}, \mathbf{t}) - A_E(\mathbf{v}, \mathbf{t}) =
(\prod_\ell t_\ell) (A_E(\mathbf{u}) - A_E(\mathbf{v}))$. -/
theorem engel_tail_stripping (us vs ts : List ℤ) :
    coeffAInt (us ++ ts) (-1) - coeffAInt (vs ++ ts) (-1) =
      ts.prod * (coeffAInt us (-1) - coeffAInt vs (-1)) := by
  rw [coeffAInt_append_sub_coeffAInt_append]
  simp

/-- The three-band Engel tuple $d_r = (2; \underbrace{2,\ldots,2}_{j-1-r},
\underbrace{3,\ldots,3}_{r})$. -/
def engelBand3Tuple (j r : ℕ) : ℕ × List ℕ :=
  (2, List.replicate (j - 1 - r) 2 ++ List.replicate r 3)

/-- Definitional unfolding of `engelBand3Tuple`. -/
theorem engelBand3Tuple_def (j r : ℕ) :
    engelBand3Tuple j r = (2, List.replicate (j - 1 - r) 2 ++ List.replicate r 3) := by
  rfl

/-- The all-threes Engel tuple $d_* = (3; 3, \ldots, 3)$. -/
def engelBand3Star (j : ℕ) : ℕ × List ℕ :=
  (3, List.replicate (j - 1) 3)

/-- Definitional unfolding of `engelBand3Star`. -/
theorem engelBand3Star_def (j : ℕ) :
    engelBand3Star j = (3, List.replicate (j - 1) 3) := by
  rfl

private lemma list_eq_replicate_two_append_three {l : List ℕ}
    (hchain : List.IsChain (· ≤ ·) l) (hmem : ∀ q ∈ l, q = 2 ∨ q = 3) :
    l = List.replicate (l.length - l.count 3) 2 ++ List.replicate (l.count 3) 3 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hp := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)
    have hchain_t : List.IsChain (· ≤ ·) t := List.isChain_iff_pairwise.mpr hp.2
    have hmem_t : ∀ q ∈ t, q = 2 ∨ q = 3 := fun q hq ↦ hmem q (List.mem_cons_of_mem a hq)
    rcases hmem a (List.mem_cons_self ..) with rfl | rfl
    · have hcnt_le : t.count 3 ≤ t.length := List.count_le_length
      have hcnt : (2 :: t).count 3 = t.count 3 := by simp
      rw [hcnt, List.length_cons, show t.length + 1 - t.count 3 = (t.length - t.count 3) + 1 by
        omega, List.replicate_succ, List.cons_append]
      exact congrArg (2 :: ·) (ih hchain_t hmem_t)
    · have hall3 : ∀ q ∈ t, q = 3 := fun q hq ↦ by
        have hle := hp.1 q hq
        rcases hmem_t q hq with rfl | rfl
        · omega
        · rfl
      have ht_rep : t = List.replicate t.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hall3⟩
      have hcnt : (3 :: t).count 3 = t.length + 1 := by
        conv_lhs => rw [ht_rep]
        rw [List.count_cons_self, List.count_replicate_self]
      rw [hcnt, List.length_cons, Nat.sub_self, List.replicate_zero, List.nil_append,
        List.replicate_succ, ← ht_rep]

private lemma isChain_two_replicate_two_append_three (s r : ℕ) :
    List.IsChain (· ≤ ·) (2 :: (List.replicate s 2 ++ List.replicate r 3)) := by
  rw [List.isChain_iff_pairwise, List.pairwise_cons]
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · simp only [List.mem_append, List.mem_replicate] at hq
    rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, fun x hx y hy ↦ ?_⟩
    · rw [List.pairwise_replicate]; exact Or.inr le_rfl
    · rw [List.pairwise_replicate]; exact Or.inr le_rfl
    · simp only [List.mem_replicate] at hx hy
      omega

/-- Classification of $\mathcal{D}_E(j, 3)$ for $j \ge 2$ (Lemma 5.9). -/
theorem engelData_three_eq {j : ℕ} (hj : 2 ≤ j) :
    engelData j 3 = insert (engelBand3Star j) ((Finset.range j).image (engelBand3Tuple j)) := by
  ext ⟨p, qs⟩
  rw [mem_engelData_iff (by omega), Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hlen, hchain, hle⟩
    have hp_le : p ≤ 3 := hle p (List.mem_cons_self ..)
    have hp_ge : 2 ≤ p := hp.two_le
    have hp_cases : p = 2 ∨ p = 3 := by omega
    have hpw := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)
    rcases hp_cases with rfl | rfl
    · right
      have hqs_mem : ∀ q ∈ qs, q = 2 ∨ q = 3 := fun q hq ↦ by
        have hq2 := hpw.1 q hq
        have hq3 := hle q (List.mem_cons_of_mem 2 hq)
        omega
      have hrep := list_eq_replicate_two_append_three (List.isChain_iff_pairwise.mpr hpw.2) hqs_mem
      refine ⟨qs.count 3, Finset.mem_range.mpr ?_, ?_⟩
      · have : qs.count 3 ≤ qs.length := List.count_le_length
        omega
      · rw [engelBand3Tuple_def, Prod.mk.injEq]
        exact ⟨rfl, by rw [← hlen, ← hrep]⟩
    · left
      rw [engelBand3Star_def]
      refine ⟨rfl, List.eq_replicate_iff.mpr ⟨hlen, fun q hq ↦ ?_⟩⟩
      have hq3_ge := hpw.1 q hq
      have hq3_le := hle q (List.mem_cons_of_mem 3 hq)
      omega
  · rintro (hstar | ⟨r, hr, htuple⟩)
    · rw [engelBand3Star_def] at hstar
      rcases hstar with ⟨rfl, rfl⟩
      refine ⟨Nat.prime_three, List.length_replicate, ?_, fun q hq ↦ ?_⟩
      · rw [List.isChain_iff_pairwise, List.pairwise_cons]
        refine ⟨fun q hq ↦ by simp only [List.mem_replicate] at hq; omega, ?_⟩
        rw [List.pairwise_replicate]; exact Or.inr le_rfl
      · simp only [List.mem_cons, List.mem_replicate] at hq
        rcases hq with rfl | ⟨_, rfl⟩ <;> omega
    · rw [Finset.mem_range] at hr
      rw [engelBand3Tuple_def, Prod.mk.injEq] at htuple
      rcases htuple with ⟨rfl, rfl⟩
      refine ⟨Nat.prime_two, ?_, isChain_two_replicate_two_append_three _ _, fun q hq ↦ ?_⟩
      · rw [List.length_append, List.length_replicate, List.length_replicate]
        omega
      · simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hq
        rcases hq with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- Tuple modulus of $d_r$: $m(d_r) = 2^{j-r} 3^r$ (Lemma 5.9). -/
theorem tupleMod_engelBand3Tuple {j r : ℕ} (hr : r ≤ j - 1) (hj : 2 ≤ j) :
    tupleMod (engelBand3Tuple j r) = 2 ^ (j - r) * 3 ^ r := by
  rw [engelBand3Tuple_def, tupleMod_def, List.prod_append, List.prod_replicate, List.prod_replicate,
    ← mul_assoc, ← pow_succ', show j - 1 - r + 1 = j - r by omega]

/-- Tuple modulus of $d_*$: $m(d_*) = 3^j$ (Lemma 5.9). -/
theorem tupleMod_engelBand3Star {j : ℕ} (hj : 1 ≤ j) :
    tupleMod (engelBand3Star j) = 3 ^ j := by
  rw [engelBand3Star_def, tupleMod_def, List.prod_replicate, ← pow_succ', Nat.sub_add_cancel hj]

private lemma coeffA_replicate_two (s : ℕ) :
    coeffA (List.replicate s 2) (-1) = 1 - (2 : ℤ) ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ', coeffA_concat, ih, pow_succ]
    ring

private lemma two_mul_coeffA_replicate_three (r : ℕ) :
    2 * coeffA (List.replicate r 3) (-1) = 1 - (3 : ℤ) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ', coeffA_concat, pow_succ, Nat.cast_ofNat]
    linarith

private lemma two_dvd_three_pow_add_one (r : ℕ) : 2 ∣ 3 ^ r + 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨3 * k - 1, ?_⟩
    rw [pow_succ]
    omega

/-- Exact shift formula for $d_r$: $A_E(d_r) = (3^r + 1)/2 - 2^{j-r} 3^r$. -/
theorem engelCoeff_engelBand3Tuple_eq {j r : ℕ} (hj : 2 ≤ j) (hr : r ≤ j - 1) :
    engelCoeff (engelBand3Tuple j r) =
      (((3 ^ r + 1) / 2 : ℕ) : ℤ) - ((2 ^ (j - r) * 3 ^ r : ℕ) : ℤ) := by
  set s := j - 1 - r
  have hs : s + 1 = j - r := by omega
  have hstrip := coeffA_append_sub_coeffA_append
    (List.replicate s 2) [] (List.replicate r 3) (-1)
  simp only [List.nil_append, neg_neg, one_pow, one_mul, List.prod_replicate, Nat.cast_pow,
    Nat.cast_ofNat, coeffA_nil] at hstrip
  rw [coeffA_replicate_two] at hstrip
  have hhalf : (2 : ℤ) * (((3 ^ r + 1) / 2 : ℕ) : ℤ) = (3 : ℤ) ^ r + 1 := by
    have hnat : 2 * ((3 ^ r + 1) / 2) = 3 ^ r + 1 :=
      Nat.mul_div_cancel' (two_dvd_three_pow_add_one r)
    exact_mod_cast hnat
  have h3 := two_mul_coeffA_replicate_three r
  have h2mul : 2 * coeffA (List.replicate s 2 ++ List.replicate r 3) (-1) =
      ((3 : ℤ) ^ r + 1) - 2 * ((2 : ℤ) ^ (s + 1) * (3 : ℤ) ^ r) := by
    have hpow3 : (3 : ℤ) ^ (r + 1) = 3 * (3 : ℤ) ^ r := by rw [pow_succ]; ring
    linarith
  rw [engelCoeff_def, engelBand3Tuple_def]
  change coeffA (List.replicate s 2 ++ List.replicate r 3) (-1) = _
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← hs]
  linarith

/-- Congruence for $A_E(d_r)$ modulo $m(d_r) = 2^{j-r} 3^r$ (Lemma 5.9). -/
theorem engelCoeff_engelBand3Tuple_modEq {j r : ℕ} (hj : 2 ≤ j) (hr : r ≤ j - 1) :
    engelCoeff (engelBand3Tuple j r) ≡
      (((3 ^ r + 1) / 2 : ℕ) : ℤ) [ZMOD ((2 ^ (j - r) * 3 ^ r : ℕ) : ℤ)] := by
  rw [engelCoeff_engelBand3Tuple_eq hj hr, Int.modEq_iff_dvd]
  exact ⟨1, by ring⟩

/-! ### 2. Proposition 5.2: Exact $\alpha_E(j, 3)$ and gap $\beta_E(j, 3) - \alpha_E(j, 3)$ -/

/-- For $j \ge 2$, the three-band Engel modulus equals $6^j$. -/
theorem engelModulus_three {j : ℕ} (hj : 2 ≤ j) : engelModulus j 3 = 6 ^ j := by
  have h6 : 6 ^ j = 2 ^ j * 3 ^ j := by rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [engelModulus_def]
    refine Finset.lcm_dvd fun d hd ↦ ?_
    rw [engelData_three_eq hj, Finset.mem_insert, Finset.mem_image] at hd
    rw [h6]
    rcases hd with rfl | ⟨r, hr, rfl⟩
    · rw [tupleMod_engelBand3Star (by omega)]
      exact dvd_mul_left _ _
    · rw [Finset.mem_range] at hr
      rw [tupleMod_engelBand3Tuple (by omega) hj]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
  · rw [h6]
    have hcop : Nat.Coprime (2 ^ j) (3 ^ j) :=
      ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow j j
    refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
    · have h0 : engelBand3Tuple j 0 ∈ engelData j 3 := by
        rw [engelData_three_eq hj]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      have hdvd := tupleMod_dvd_engelModulus h0
      rwa [tupleMod_engelBand3Tuple (Nat.zero_le _) hj, Nat.sub_zero, pow_zero, mul_one] at hdvd
    · have hstar : engelBand3Star j ∈ engelData j 3 := by
        rw [engelData_three_eq hj]; exact Finset.mem_insert_self _ _
      have hdvd := tupleMod_dvd_engelModulus hstar
      rwa [tupleMod_engelBand3Star (by omega)] at hdvd

private lemma card_zmod_dvd_eq {M d : ℕ} [NeZero M] (hdM : d ∣ M) :
    (Finset.univ.filter (fun x : ZMod M ↦ d ∣ x.val)).card = M / d := by
  have h := card_inter_residueClass_zero (M := M) (B := {()}) (fun _ ↦ d) (fun _ _ ↦ hdM)
  simp only [Finset.mem_singleton, Finset.lcm_singleton, normalize_eq, Int.modEq_zero_iff_dvd,
    Int.natCast_dvd_natCast, forall_const] at h
  exact h

private lemma card_engelResidueUnion_three_zero {j : ℕ} (hj : 2 ≤ j) :
    (engelResidueUnion j 3 0).card = 2 * 3 ^ j - 2 ^ j := by
  set M := engelModulus j 3
  have hM6 : M = 6 ^ j := engelModulus_three hj
  have hM : M = 2 ^ j * 3 ^ j := by rw [hM6, show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
  have hM_pos : 0 < M := engelModulus_pos j 3
  have : NeZero M := ⟨hM_pos.ne'⟩
  have h2j_pos : 0 < 2 ^ j := by positivity
  have h3j_pos : 0 < 3 ^ j := by positivity
  have : NeZero (2 ^ j) := ⟨h2j_pos.ne'⟩
  have : NeZero (3 ^ j) := ⟨h3j_pos.ne'⟩
  have hcop : Nat.Coprime (2 ^ j) (3 ^ j) :=
    ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow j j
  let e : ZMod M ≃+* ZMod (2 ^ j) × ZMod (3 ^ j) :=
    (ZMod.ringEquivCongr hM).trans (ZMod.chineseRemainder hcop)
  have he1 : ∀ x : ZMod M, ∀ k ≤ j, 2 ^ k ∣ (e x).1.val ↔ 2 ^ k ∣ x.val := by
    intro x k hk
    have h2k2j : 2 ^ k ∣ 2 ^ j := Nat.pow_dvd_pow 2 hk
    have hval : ((e x).1.val : ZMod (2 ^ j)) = (x.val : ZMod (2 ^ j)) := by
      rw [ZMod.natCast_zmod_val]
      have hx : x = (x.val : ZMod M) := (ZMod.natCast_zmod_val x).symm
      conv_lhs => rw [hx, map_natCast]
      rfl
    have hmod : (e x).1.val ≡ x.val [MOD 2 ^ k] :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hval).of_dvd h2k2j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]
  have he2 : ∀ x : ZMod M, ∀ k ≤ j, 3 ^ k ∣ (e x).2.val ↔ 3 ^ k ∣ x.val := by
    intro x k hk
    have h3k3j : 3 ^ k ∣ 3 ^ j := Nat.pow_dvd_pow 3 hk
    have hval : ((e x).2.val : ZMod (3 ^ j)) = (x.val : ZMod (3 ^ j)) := by
      rw [ZMod.natCast_zmod_val]
      have hx : x = (x.val : ZMod M) := (ZMod.natCast_zmod_val x).symm
      conv_lhs => rw [hx, map_natCast]
      rfl
    have hmod : (e x).2.val ≡ x.val [MOD 3 ^ k] :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hval).of_dvd h3k3j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]
  let A : ℕ → Finset (ZMod (2 ^ j)) := fun b ↦
    Finset.univ.filter fun u : ZMod (2 ^ j) ↦ 2 ^ (j - b) ∣ u.val
  let B : ℕ → Finset (ZMod (3 ^ j)) := fun b ↦
    Finset.univ.filter fun v : ZMod (3 ^ j) ↦ 3 ^ b ∣ v.val ∧ ¬ 3 ^ (b + 1) ∣ v.val
  let Ustar : Finset (ZMod (2 ^ j) × ZMod (3 ^ j)) := Finset.univ ×ˢ {0}
  let Ustrat : Finset (ZMod (2 ^ j) × ZMod (3 ^ j)) :=
    (Finset.range j).biUnion fun b ↦ A b ×ˢ B b
  have hbij : (engelResidueUnion j 3 0).card = (Ustar ∪ Ustrat).card := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro x hx
      rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_zero hM_pos,
        engelData_three_eq hj] at hx
      rw [Finset.mem_union]
      by_cases hv0 : (e x).2 = 0
      · left
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr hv0⟩
      · right
        have hv_pos : 0 < (e x).2.val := Nat.pos_of_ne_zero fun h ↦ hv0 ((ZMod.val_eq_zero _).mp h)
        set b := (e x).2.val.factorization 3
        have hb_dvd : 3 ^ b ∣ (e x).2.val := Nat.ordProj_dvd (e x).2.val 3
        have hb_ndvd : ¬ 3 ^ (b + 1) ∣ (e x).2.val := by
          rw [Nat.prime_three.pow_dvd_iff_le_factorization hv_pos.ne']
          omega
        have hb_lt : b < j := by
          by_contra hge
          push Not at hge
          have h3j_dvd : 3 ^ j ∣ (e x).2.val := (Nat.pow_dvd_pow 3 hge).trans hb_dvd
          have hlt : (e x).2.val < 3 ^ j := ZMod.val_lt _
          exact (Nat.le_of_dvd hv_pos h3j_dvd).not_gt hlt
        obtain ⟨d, hd, hmod⟩ := hx
        rw [Finset.mem_insert, Finset.mem_image] at hd
        rcases hd with rfl | ⟨r, hr, rfl⟩
        · rw [tupleMod_engelBand3Star (by omega), Int.modEq_zero_iff_dvd,
            Int.natCast_dvd_natCast] at hmod
          have h3j_dvd := (he2 x j le_rfl).mpr hmod
          exact absurd (Nat.le_of_dvd hv_pos h3j_dvd) (ZMod.val_lt _).not_ge
        · rw [Finset.mem_range] at hr
          rw [tupleMod_engelBand3Tuple (by omega) hj, Int.modEq_zero_iff_dvd,
            Int.natCast_dvd_natCast] at hmod
          have h2r : 2 ^ (j - r) ∣ (e x).1.val :=
            (he1 x (j - r) (by omega)).mpr ((dvd_mul_right _ _).trans hmod)
          have h3r : 3 ^ r ∣ (e x).2.val :=
            (he2 x r (by omega)).mpr ((dvd_mul_left _ _).trans hmod)
          have hrb : r ≤ b :=
            (Nat.prime_three.pow_dvd_iff_le_factorization hv_pos.ne').mp h3r
          have h2b : 2 ^ (j - b) ∣ (e x).1.val := (Nat.pow_dvd_pow 2 (by omega)).trans h2r
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hb_lt,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2b⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_dvd, hb_ndvd⟩⟩⟩
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_zero hM_pos, engelData_three_eq hj]
      rw [Finset.mem_union] at hy
      rcases hy with hy_star | hy_strat
      · rw [Finset.mem_product, Finset.mem_singleton] at hy_star
        refine ⟨engelBand3Star j, Finset.mem_insert_self _ _, ?_⟩
        rw [tupleMod_engelBand3Star (by omega), Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast,
          ← he2 (e.symm y) j le_rfl, e.apply_symm_apply, hy_star.2, ZMod.val_zero]
        exact dvd_zero _
      · obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hy_strat
        rw [Finset.mem_range] at hb
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hyb
        refine ⟨engelBand3Tuple j b,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hb)), ?_⟩
        rw [tupleMod_engelBand3Tuple (by omega) hj, Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
        have h2b : 2 ^ (j - b) ∣ (e.symm y).val := by
          rw [← he1 (e.symm y) (j - b) (by omega), e.apply_symm_apply]; exact hyb.1.2
        have h3b : 3 ^ b ∣ (e.symm y).val := by
          rw [← he2 (e.symm y) b (by omega), e.apply_symm_apply]; exact hyb.2.2.1
        have hcop_b : Nat.Coprime (2 ^ (j - b)) (3 ^ b) :=
          ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow (j - b) b
        exact hcop_b.mul_dvd_of_dvd_of_dvd h2b h3b
  have hdisj_star : Disjoint Ustar Ustrat := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    rw [Finset.mem_product, Finset.mem_singleton] at h1
    obtain ⟨b, _, hyb⟩ := Finset.mem_biUnion.mp h2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hyb
    have hnd := hyb.2.2.2
    rw [h1.2, ZMod.val_zero] at hnd
    exact hnd (dvd_zero _)
  have hdisj_strat : Set.PairwiseDisjoint (↑(Finset.range j) : Set ℕ) fun b ↦ A b ×ˢ B b := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y h1 h2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2.2.2 ((Nat.pow_dvd_pow 3 (by omega)).trans h2.2.2.1)
    · exact h2.2.2.2 ((Nat.pow_dvd_pow 3 (by omega)).trans h1.2.2.1)
  have hcard_Ustar : Ustar.card = 2 ^ j := by
    simp [Ustar, ZMod.card]
  have hcard_A : ∀ b ∈ Finset.range j, (A b).card = 2 ^ b := by
    intro b hb
    rw [Finset.mem_range] at hb
    rw [card_zmod_dvd_eq (Nat.pow_dvd_pow 2 (by omega)),
      show 2 ^ j = 2 ^ b * 2 ^ (j - b) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      Nat.mul_div_cancel _ (by positivity)]
  have hcard_B : ∀ b ∈ Finset.range j, (B b).card = 2 * 3 ^ (j - 1 - b) := by
    intro b hb
    rw [Finset.mem_range] at hb
    let S₁ : Finset (ZMod (3 ^ j)) := Finset.univ.filter fun v ↦ 3 ^ b ∣ v.val
    let S₂ : Finset (ZMod (3 ^ j)) := Finset.univ.filter fun v ↦ 3 ^ (b + 1) ∣ v.val
    have hsub : S₂ ⊆ S₁ := fun v hv ↦ by
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, (Nat.pow_dvd_pow 3 (Nat.le_succ b)).trans hv.2⟩
    have hBeq : B b = S₁ \ S₂ := by
      ext v; simp [B, S₁, S₂]
    rw [hBeq, Finset.card_sdiff_of_subset hsub,
      card_zmod_dvd_eq (Nat.pow_dvd_pow 3 (by omega)),
      card_zmod_dvd_eq (Nat.pow_dvd_pow 3 (by omega))]
    have hd1 : 3 ^ j / 3 ^ b = 3 ^ (j - b) := by
      rw [show 3 ^ j = 3 ^ (j - b) * 3 ^ b by rw [← pow_add, Nat.sub_add_cancel (by omega)],
        Nat.mul_div_cancel _ (by positivity)]
    have hd2 : 3 ^ j / 3 ^ (b + 1) = 3 ^ (j - 1 - b) := by
      rw [show 3 ^ j = 3 ^ (j - 1 - b) * 3 ^ (b + 1) by
        rw [← pow_add, show j - 1 - b + (b + 1) = j by omega],
        Nat.mul_div_cancel _ (by positivity)]
    rw [hd1, hd2, show j - b = (j - 1 - b) + 1 by omega, pow_succ]
    omega
  rw [hbij, Finset.card_union_of_disjoint hdisj_star, hcard_Ustar,
    Finset.card_biUnion hdisj_strat]
  have hsum : (∑ b ∈ Finset.range j, (A b ×ˢ B b).card) = 2 * (3 ^ j - 2 ^ j) := by
    have hrewrite : (∑ b ∈ Finset.range j, (A b ×ˢ B b).card) =
        2 * ∑ b ∈ Finset.range j, 2 ^ b * 3 ^ (j - 1 - b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.card_product, hcard_A b hb, hcard_B b hb]
      ring
    rw [hrewrite]
    congr 1
    have hgeom := geom_sum₂_mul (3 : ℤ) (2 : ℤ) j
    have hgeom_comm : ∑ b ∈ Finset.range j, (2 : ℤ) ^ b * (3 : ℤ) ^ (j - 1 - b) =
        (3 : ℤ) ^ j - (2 : ℤ) ^ j := by
      have hcomm : ∑ i ∈ Finset.range j, (3 : ℤ) ^ i * (2 : ℤ) ^ (j - 1 - i) =
          ∑ b ∈ Finset.range j, (2 : ℤ) ^ b * (3 : ℤ) ^ (j - 1 - b) := by
        rw [← Finset.sum_range_reflect (fun i ↦ (3 : ℤ) ^ i * (2 : ℤ) ^ (j - 1 - i)) j]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_range] at hb
        rw [show j - 1 - (j - 1 - b) = b by omega, mul_comm]
      linarith
    have hle23 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by omega) j
    zify [hle23]
    exact hgeom_comm
  rw [hsum]
  have hle23 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by omega) j
  omega

/-- Exact formula for $\alpha_E(j, 3)$ when $j \ge 2$: $\alpha_E(j, 3) = 2 / 2^j - 1 / 3^j$. -/
theorem engelAlpha_three {j : ℕ} (hj : 2 ≤ j) :
    engelAlpha j 3 = 2 / (2 : ℝ) ^ j - 1 / (3 : ℝ) ^ j := by
  rw [engelAlpha_def, engelLocalDensity_def, card_engelResidueUnion_three_zero hj,
    engelModulus_three hj]
  have hle : 2 ^ j ≤ 2 * 3 ^ j := by
    have : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by omega) j
    omega
  rw [Nat.cast_sub hle]
  push_cast
  have h6 : (6 : ℝ) ^ j = (2 : ℝ) ^ j * (3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  rw [h6]
  have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
  have h3ne : (3 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

/-- Equivalent `zpow` form of $\alpha_E(j, 3) = 2^{1-j} - 3^{-j}$ for $j \ge 2$. -/
theorem engelAlpha_three_zpow {j : ℕ} (hj : 2 ≤ j) :
    engelAlpha j 3 = (2 : ℝ) ^ (1 - (j : ℤ)) - (3 : ℝ) ^ (-(j : ℤ)) := by
  rw [engelAlpha_three hj, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast,
    zpow_neg, zpow_natCast, one_div]

private lemma card_zmod_modEq_eq {M d : ℕ} [NeZero M] (hdM : d ∣ M) (r : ℤ) :
    (Finset.univ.filter (fun x : ZMod M ↦ (x.val : ℤ) ≡ r [ZMOD d])).card = M / d := by
  have h := card_inter_residueClass_eq_of_pairwise (M := M) (B := {()})
    (fun _ ↦ d) (fun _ _ ↦ hdM) (fun _ ↦ r) (fun _ _ _ _ ↦ Int.ModEq.rfl)
  simp only [Finset.mem_singleton, Finset.lcm_singleton, normalize_eq, forall_const] at h
  exact h

/-- For $j \ge 2$, $\beta_E(j, 3) - \alpha_E(j, 3) \ge 1 / (4 \cdot 3^j)$ (Proposition 5.2). -/
theorem engelBeta_sub_engelAlpha_three_ge {j : ℕ} (hj : 2 ≤ j) :
    1 / (4 * (3 : ℝ) ^ j) ≤ engelBeta j 3 - engelAlpha j 3 := by
  set M := engelModulus j 3
  have hM6 : M = 6 ^ j := engelModulus_three hj
  have hM23 : M = 2 ^ j * 3 ^ j := by rw [hM6, show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
  have hM_pos : 0 < M := engelModulus_pos j 3
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hdvd : ∀ d ∈ engelData j 3, tupleMod d ∣ M := fun _ hd ↦ tupleMod_dvd_engelModulus hd
  let C0 : Finset (ZMod M) :=
    Finset.univ.filter fun x : ZMod M ↦ (x.val : ℤ) ≡ 1 [ZMOD ((2 ^ j : ℕ) : ℤ)]
  let C1 : Finset (ZMod M) :=
    Finset.univ.filter fun x : ZMod M ↦ (x.val : ℤ) ≡ 2 [ZMOD ((2 ^ (j - 1) * 3 : ℕ) : ℤ)]
  have hC0_sub : C0 ⊆ engelResidueUnion j 3 1 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_one hM_pos hdvd]
    have h0_mem : engelBand3Tuple j 0 ∈ engelData j 3 := by
      rw [engelData_three_eq hj]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    refine ⟨engelBand3Tuple j 0, h0_mem, ?_⟩
    have hmod0 := engelCoeff_engelBand3Tuple_modEq hj (Nat.zero_le _)
    have htm0 : tupleMod (engelBand3Tuple j 0) = 2 ^ j := by
      rw [tupleMod_engelBand3Tuple (Nat.zero_le _) hj]; simp
    rw [htm0]
    simp only [Nat.sub_zero, pow_zero, mul_one] at hmod0
    have h1 : (((1 + 1) / 2 : ℕ) : ℤ) = 1 := by norm_num
    rw [h1] at hmod0
    exact hx.2.trans hmod0.symm
  have hC1_sub : C1 ⊆ engelResidueUnion j 3 1 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_one hM_pos hdvd]
    have h1_mem : engelBand3Tuple j 1 ∈ engelData j 3 := by
      rw [engelData_three_eq hj]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    refine ⟨engelBand3Tuple j 1, h1_mem, ?_⟩
    have hmod1 := engelCoeff_engelBand3Tuple_modEq hj (by omega : 1 ≤ j - 1)
    have htm1 : tupleMod (engelBand3Tuple j 1) = 2 ^ (j - 1) * 3 := by
      rw [tupleMod_engelBand3Tuple (by omega) hj, pow_one]
    rw [htm1]
    simp only [pow_one] at hmod1
    have h2 : (((3 + 1) / 2 : ℕ) : ℤ) = 2 := by norm_num
    rw [h2] at hmod1
    exact hx.2.trans hmod1.symm
  have hdisj01 : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [Finset.mem_filter] at hx0 hx1
    have h2_0 : ((2 : ℕ) : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self 2 (by omega))
    have h2_1 : ((2 : ℕ) : ℤ) ∣ ((2 ^ (j - 1) * 3 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr ((dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _))
    have hm0 := hx0.2.of_dvd h2_0
    have hm1 := hx1.2.of_dvd h2_1
    have h12 : (1 : ℤ) ≡ 2 [ZMOD 2] := hm0.symm.trans hm1
    norm_num [Int.ModEq] at h12
  have hdvd0 : 2 ^ j ∣ M := by rw [hM23]; exact dvd_mul_right _ _
  have hdvd1 : 2 ^ (j - 1) * 3 ∣ M := by
    rw [hM23]
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (dvd_pow_self 3 (by omega))
  have hcard0 : C0.card = 3 ^ j := by
    rw [card_zmod_modEq_eq hdvd0, hM23, Nat.mul_div_cancel_left _ (by positivity)]
  have hcard1 : C1.card = 2 * 3 ^ (j - 1) := by
    rw [card_zmod_modEq_eq hdvd1, hM23]
    have hfac : 2 ^ j * 3 ^ j = (2 ^ (j - 1) * 3) * (2 * 3 ^ (j - 1)) := by
      have h2 : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h3 : 3 ^ j = 3 * 3 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [h2, h3]; ring
    rw [hfac, Nat.mul_div_cancel_left _ (by positivity)]
  by_cases hj2 : j = 2
  · subst hj2
    have hbeta : (5 : ℝ) / 12 ≤ engelBeta 2 3 := by
      rw [engelBeta_def, engelLocalDensity_def,
        show ((engelModulus 2 3 : ℕ) : ℝ) = ((6 ^ 2 : ℕ) : ℝ) by rw [engelModulus_three le_rfl]]
      have hsub : C0 ∪ C1 ⊆ engelResidueUnion 2 3 1 := Finset.union_subset hC0_sub hC1_sub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj01, hcard0, hcard1] at hle
      have hleR : (15 : ℝ) ≤ ((engelResidueUnion 2 3 1).card : ℝ) := by
        exact_mod_cast (show 15 ≤ (engelResidueUnion 2 3 1).card by omega)
      norm_num
      linarith
    have halpha : engelAlpha 2 3 = 7 / 18 := by
      rw [engelAlpha_three (le_rfl)]; norm_num
    rw [halpha]
    norm_num
    linarith
  · have hj3 : 3 ≤ j := by omega
    let C2 : Finset (ZMod M) :=
      Finset.univ.filter fun x : ZMod M ↦ (x.val : ℤ) ≡ 5 [ZMOD ((2 ^ (j - 2) * 3 ^ 2 : ℕ) : ℤ)]
    have hC2_sub : C2 ⊆ engelResidueUnion j 3 1 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [engelResidueUnion_eq_dilationUnion, mem_dilationUnion_one hM_pos hdvd]
      have h2_mem : engelBand3Tuple j 2 ∈ engelData j 3 := by
        rw [engelData_three_eq hj]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      refine ⟨engelBand3Tuple j 2, h2_mem, ?_⟩
      have hmod2 := engelCoeff_engelBand3Tuple_modEq hj (by omega : 2 ≤ j - 1)
      have htm2 : tupleMod (engelBand3Tuple j 2) = 2 ^ (j - 2) * 3 ^ 2 :=
        tupleMod_engelBand3Tuple (by omega) hj
      rw [htm2]
      have h5 : (((3 ^ 2 + 1) / 2 : ℕ) : ℤ) = 5 := by norm_num
      rw [h5] at hmod2
      exact hx.2.trans hmod2.symm
    have hdisj12 : Disjoint C1 C2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      have h2_1 : ((2 : ℕ) : ℤ) ∣ ((2 ^ (j - 1) * 3 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _))
      have h2_2 : ((2 : ℕ) : ℤ) ∣ ((2 ^ (j - 2) * 3 ^ 2 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr ((dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _))
      have h25 : (2 : ℤ) ≡ 5 [ZMOD 2] := (hx1.2.of_dvd h2_1).symm.trans (hx2.2.of_dvd h2_2)
      norm_num [Int.ModEq] at h25
    have hdvd2 : 2 ^ (j - 2) * 3 ^ 2 ∣ M := by
      rw [hM23]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
    have hcard2 : C2.card = 4 * 3 ^ (j - 2) := by
      rw [card_zmod_modEq_eq hdvd2, hM23]
      have hfac : 2 ^ j * 3 ^ j = (2 ^ (j - 2) * 3 ^ 2) * (4 * 3 ^ (j - 2)) := by
        have h2 : 2 ^ j = 2 ^ (j - 2) * 4 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
        have h3 : 3 ^ j = 3 ^ 2 * 3 ^ (j - 2) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [h2, h3]; ring
      rw [hfac, Nat.mul_div_cancel_left _ (by positivity)]
    have hdisj_02_1 : Disjoint (C0 ∪ C2) C1 :=
      Finset.disjoint_union_left.mpr ⟨hdisj01, hdisj12.symm⟩
    have hcard_inter_le : (C0 ∩ C2).card ≤ 3 ^ (j - 2) := by
      have hlcm : Nat.lcm (2 ^ j) (2 ^ (j - 2) * 3 ^ 2) = 2 ^ j * 3 ^ 2 := by
        refine Nat.dvd_antisymm ?_ ?_
        · exact Nat.lcm_dvd (dvd_mul_right _ _)
            (mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) dvd_rfl)
        · have hcop29 : Nat.Coprime (2 ^ j) (3 ^ 2) :=
            ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow j 2
          exact hcop29.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
            ((dvd_mul_left _ _).trans (Nat.dvd_lcm_right _ _))
      let B : Finset Bool := Finset.univ
      let mB : Bool → ℕ := fun b ↦ if b then 2 ^ j else 2 ^ (j - 2) * 3 ^ 2
      let rB : Bool → ℤ := fun b ↦ if b then 1 else 5
      have hmB : ∀ b ∈ B, mB b ∣ M := by
        intro b _; cases b <;> assumption
      have hcard_eq := card_inter_residueClass_eq mB hmB rB
      have hC02_card : (C0 ∩ C2).card =
          (Finset.univ.filter
            (fun x : ZMod M ↦ ∀ b ∈ B, (x.val : ℤ) ≡ rB b [ZMOD mB b])).card := by
        congr 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, C0, C2, B,
          Bool.forall_bool, mB, rB, ↓reduceIte, Bool.false_eq_true, true_implies, and_comm]
      rw [hC02_card]
      have hcongr_dec : (Finset.univ.filter
          (fun x : ZMod M ↦ ∀ b ∈ B, (x.val : ℤ) ≡ rB b [ZMOD mB b])).card =
          if ∀ d₁ ∈ B, ∀ d₂ ∈ B, rB d₁ ≡ rB d₂ [ZMOD (Nat.gcd (mB d₁) (mB d₂) : ℤ)] then
            M / B.lcm mB else 0 := by
        convert hcard_eq
      rw [hcongr_dec]
      split_ifs
      · have hBlcm : B.lcm mB = 2 ^ j * 3 ^ 2 := by
          have : B = {true, false} := by decide
          rw [this, Finset.lcm_insert, Finset.lcm_singleton, normalize_eq]
          exact hlcm
        rw [hBlcm, hM23]
        have hfac : 2 ^ j * 3 ^ j = (2 ^ j * 3 ^ 2) * 3 ^ (j - 2) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hfac, Nat.mul_div_cancel_left _ (by positivity)]
      · exact Nat.zero_le _
    have hcard_union : 2 * 3 ^ j ≤ (engelResidueUnion j 3 1).card := by
      have hsub : (C0 ∪ C2) ∪ C1 ⊆ engelResidueUnion j 3 1 :=
        Finset.union_subset (Finset.union_subset hC0_sub hC2_sub) hC1_sub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_02_1, hcard1] at hle
      have h02 := Finset.card_union_add_card_inter C0 C2
      rw [hcard0, hcard2] at h02
      have h3j1 : 3 ^ j = 3 * 3 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h3j2 : 3 ^ j = 9 * 3 ^ (j - 2) := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
      have h312 : 3 ^ (j - 1) = 3 * 3 ^ (j - 2) := by
        rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]
      omega
    have hbeta : 2 / (2 : ℝ) ^ j ≤ engelBeta j 3 := by
      rw [engelBeta_def, engelLocalDensity_def,
        show ((engelModulus j 3 : ℕ) : ℝ) = ((6 ^ j : ℕ) : ℝ) by rw [engelModulus_three hj]]
      have hleR : ((2 * 3 ^ j : ℕ) : ℝ) ≤ ((engelResidueUnion j 3 1).card : ℝ) :=
        Nat.cast_le.mpr hcard_union
      push_cast at hleR ⊢
      have h6 : (6 : ℝ) ^ j = (2 : ℝ) ^ j * (3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
      rw [h6]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
      rw [div_le_div_iff₀ h2pos (mul_pos h2pos h3pos)]
      nlinarith
    rw [engelAlpha_three hj]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
    have hquarter : 1 / (4 * (3 : ℝ) ^ j) ≤ 1 / (3 : ℝ) ^ j := by
      rw [div_le_div_iff₀ (by positivity) h3pos]
      linarith
    linarith

/-- Bundled statement of Proposition 5.2. -/
theorem prop_limit_nonexistence_engel {j : ℕ} (hj : 2 ≤ j) :
    1 / (4 * (3 : ℝ) ^ j) ≤ engelBeta j 3 - engelAlpha j 3 ∧
      ∀ t : ℕ, 2 ≤ t → engelAlpha j t ≤ engelBeta j t :=
  ⟨engelBeta_sub_engelAlpha_three_ge hj, fun t _ ↦ engelAlpha_le_engelBeta j t⟩

end Papers.arxiv_2609_24412
