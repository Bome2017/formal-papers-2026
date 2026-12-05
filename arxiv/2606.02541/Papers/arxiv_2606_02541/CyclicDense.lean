module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_02541.IntervalDense

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.QuotientRing
import Papers.arxiv_2606_02541.AnalyticPrimes
import Papers.arxiv_2606_02541.Basic

/-!
# Cyclic Dense Hitting Sets

This module formalizes Section 2.2 of Jacob Fox and Zach Hunter, *Three-color van der Waerden
numbers grow super-exponentially* (`arXiv:2606.02541`), all proved under standard Lean axioms,
building on `Papers.arxiv_2606_02541.IntervalDense` (re-exported via `public import`):

1. **Wrapping-progression hitting sets**: `exists_wrapping_ap_hittingSet`, combining cyclic
   Dirichlet approximation and balanced-interval dilations by $\mathrm{lcm}(1, \dots,
   \lceil 1/\varepsilon \rceil)$.
2. **Product bootstrapping and cyclic hitting sets**: `exists_product_dense_hittingSet`,
   `exists_product_dense_hittingSet_distinct`, `exists_cyclic_dense_hittingSet`,
   `exists_cyclic_dense_hittingSet_finset`, and `exists_prime_cyclic_dense_hittingSet`.

## Main declarations

- `Papers.arxiv_2606_02541.exists_wrapping_ap_hittingSet`: sparse hitting set for wrapping
  progressions in `ZMod N`.
- `Papers.arxiv_2606_02541.exists_product_dense_hittingSet`,
  `Papers.arxiv_2606_02541.exists_product_dense_hittingSet_distinct`: product-group lifting
  lemmas (index-multiplicity and distinct-element set-intersection forms).
- `Papers.arxiv_2606_02541.exists_cyclic_dense_hittingSet`,
  `Papers.arxiv_2606_02541.exists_cyclic_dense_hittingSet_finset`,
  `Papers.arxiv_2606_02541.exists_prime_cyclic_dense_hittingSet`: sparse cyclic hitting sets.

## Source correspondence

- `main_5_.tex` (Section 2.2, L374–454):
  - `\label{intervaltocyclic}`: `Papers.arxiv_2606_02541.exists_wrapping_ap_hittingSet`.
  - `\label{crtproduct}`: `Papers.arxiv_2606_02541.exists_product_dense_hittingSet` and
    `Papers.arxiv_2606_02541.exists_product_dense_hittingSet_distinct`.
  - `\label{cyclicdense}`: `Papers.arxiv_2606_02541.exists_cyclic_dense_hittingSet`,
    `Papers.arxiv_2606_02541.exists_cyclic_dense_hittingSet_finset`, and
    `Papers.arxiv_2606_02541.exists_prime_cyclic_dense_hittingSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

open Finset
open scoped Nat

/-! ### 1. Wrapping-progression hitting sets -/

section WrappingHitting

private lemma reverse_ap_term {G : Type*} [AddCommGroup G] {k : ℕ} (a d : G) (j : Fin k) :
    (a + (k - 1) • d) + j.1 • (-d) = a + (k - 1 - j.1) • d := by
  have h1 : (k - 1 - j.1) • d + j.1 • d = (k - 1) • d := by
    rw [← add_nsmul, Nat.sub_add_cancel (by omega : j.1 ≤ k - 1)]
  rw [smul_neg, ← sub_eq_add_neg, add_sub_assoc, sub_eq_of_eq_add h1.symm]

private lemma card_reverse_ap_filter {G : Type*} [AddCommGroup G] [DecidableEq G]
    (k : ℕ) (a d : G) (T : Finset G) :
    (Finset.univ.filter fun j : Fin k ↦ (a + (k - 1) • d) + j.1 • (-d) ∈ T).card =
      (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card :=
  Finset.card_bij (fun j _ ↦ ⟨k - 1 - j.1, by omega⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm := (Finset.mem_filter.mp hj).2; rwa [reverse_ap_term] at hm⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
    (fun j hj ↦ ⟨⟨k - 1 - j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [reverse_ap_term]; simpa [Nat.sub_sub_self (by omega : j.1 ≤ k - 1)] using
        (Finset.mem_filter.mp hj).2⟩, Fin.ext (by simp only; omega)⟩)

private lemma fin_sum_sub_telescope {n : ℕ} (h : Fin (n + 1) → ℤ) :
    ∑ i : Fin n, (h i.succ - h i.castSucc) = h (Fin.last n) - h 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∑ x : Fin n, (h x.castSucc.succ - h x.castSucc.castSucc) =
        ∑ x : Fin n, (h x.succ.castSucc - h x.castSucc.castSucc) := rfl
    rw [hstep, ih (fun i ↦ h i.castSucc)]
    change h (Fin.last n).castSucc - h 0 +
      (h (Fin.last (n + 1)) - h (Fin.last n).castSucc) = h (Fin.last (n + 1)) - h 0; ring

private lemma zmodDist_neg_zero {N : ℕ} (x : ZMod N) : zmodDist (-x) 0 = zmodDist x 0 := by
  rw [zmodDist_zero, zmodDist_zero, neg_neg, min_comm]

private lemma zmodDist_natCast_zero_le {N : ℕ} (m : ℕ) : zmodDist (m : ZMod N) 0 ≤ m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [zmodDist_zero]
  · rw [zmodDist_zero]
    exact le_trans (min_le_left _ _) (by rw [ZMod.val_natCast]; exact Nat.mod_le m N)

private lemma dirichlet_zmod_mul_dist_le {N : ℕ} [NeZero N] (d : ZMod N) {B : ℕ} (hB : 0 < B) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ zmodDist (q • d) 0 ≤ N / (B + 1) := by
  let f : Fin (B + 1) → ZMod N := fun i ↦ i.1 • d
  have from_diff : ∀ {i₁ i₂ : Fin (B + 1)}, i₁ ≠ i₂ → zmodDist (f i₂ - f i₁) 0 ≤ N / (B + 1) →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ zmodDist (q • d) 0 ≤ N / (B + 1) := by
    intro i₁ i₂ hne hdist
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
    · refine ⟨i₂.1 - i₁.1, by omega, by omega, ?_⟩
      have hsum : f i₁ + (i₂.1 - i₁.1) • d = f i₂ := by
        dsimp [f]; rw [← add_nsmul, Nat.add_sub_cancel' hlt.le]
      rwa [← eq_sub_of_add_eq' hsum] at hdist
    · refine ⟨i₁.1 - i₂.1, by omega, by omega, ?_⟩
      have hsum : f i₂ + (i₁.1 - i₂.1) • d = f i₁ := by
        dsimp [f]; rw [← add_nsmul, Nat.add_sub_cancel' hgt.le]
      have heq : (i₁.1 - i₂.1) • d = -(f i₂ - f i₁) := by rw [neg_sub]; exact eq_sub_of_add_eq' hsum
      rwa [heq, zmodDist_neg_zero]
  by_cases hinj : Function.Injective f
  · let S : Finset ℕ := Finset.univ.image (ZMod.val ∘ f)
    have hS_card : S.card = B + 1 := by
      rw [Finset.card_image_of_injective _ ((ZMod.val_injective N).comp hinj), Finset.card_fin]
    let e : Fin (B + 1) ↪o ℕ := S.orderEmbOfFin hS_card
    have he_lt : ∀ r : Fin (B + 1), e r < N := fun r ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hS_card r)
      exact hi ▸ ZMod.val_lt (f i)
    let gap : Fin (B + 1) → ℕ := fun r ↦
      if hr : r.1 < B then e ⟨r.1 + 1, by omega⟩ - e r else e 0 + N - e r
    have hgap_sum : ∑ r : Fin (B + 1), gap r = N := by
      suffices h : ((∑ r : Fin (B + 1), gap r : ℕ) : ℤ) = N by exact_mod_cast h
      rw [Nat.cast_sum, Fin.sum_univ_castSucc]
      have hbody : ∀ r : Fin B,
          (gap r.castSucc : ℤ) = (e r.succ : ℤ) - (e r.castSucc : ℤ) := fun r ↦ by
        have hlt : r.castSucc.1 < B := r.isLt
        have hle : e r.castSucc ≤ e r.succ := e.monotone (Nat.le_succ _)
        simp only [gap, hlt, ↓reduceDIte]
        rw [show (⟨r.castSucc.1 + 1, by omega⟩ : Fin (B + 1)) = r.succ from Fin.ext rfl,
          Nat.cast_sub hle]
      simp_rw [hbody, fin_sum_sub_telescope (fun r ↦ (e r : ℤ))]
      have hlast : ¬ (Fin.last B).1 < B := Nat.lt_irrefl B
      have hle_last : e (Fin.last B) ≤ e 0 + N :=
        (he_lt (Fin.last B)).le.trans (Nat.le_add_left N _)
      simp only [gap, hlast, ↓reduceDIte, Nat.cast_sub hle_last, Nat.cast_add]; ring
    obtain ⟨r, hr_le⟩ : ∃ r : Fin (B + 1), gap r ≤ N / (B + 1) := by
      by_contra hnot; push Not at hnot
      have h1 : (B + 1) * (N / (B + 1) + 1) ≤ ∑ r : Fin (B + 1), gap r := by
        calc (B + 1) * (N / (B + 1) + 1) = ∑ _r : Fin (B + 1), (N / (B + 1) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ r : Fin (B + 1), gap r := Finset.sum_le_sum fun r _ ↦ hnot r
      have hdiv := Nat.div_add_mod N (B + 1); have hmlt := Nat.mod_lt N (by positivity : 0 < B + 1)
      nlinarith [hgap_sum]
    by_cases hr : r.1 < B
    · set r' : Fin (B + 1) := ⟨r.1 + 1, by omega⟩
      have hlt_e : e r < e r' := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hS_card r)
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hS_card r')
      have hi₁' : (f i₁).val = e r := hi₁; have hi₂' : (f i₂).val = e r' := hi₂
      have hne : i₁ ≠ i₂ := fun h ↦ by have : e r = e r' := hi₁'.symm.trans (h ▸ hi₂'); omega
      have hval_eq : (f i₂ - f i₁).val = gap r := by
        rw [ZMod.val_sub (by omega : (f i₁).val ≤ (f i₂).val), hi₁', hi₂']; simp [gap, hr, r']
      exact from_diff hne
        (le_trans (by rw [zmodDist_zero]; exact min_le_left _ _) (hval_eq ▸ hr_le))
    · have hrB : r = Fin.last B := Fin.ext (by have := r.isLt; rw [Fin.val_last]; omega)
      subst hrB
      have h0_lt : e 0 < e (Fin.last B) :=
        e.strictMono (Fin.mk_lt_mk.mpr hB : (0 : Fin (B + 1)) < Fin.last B)
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hS_card (Fin.last B))
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hS_card 0)
      have hi₁' : (f i₁).val = e (Fin.last B) := hi₁; have hi₂' : (f i₂).val = e 0 := hi₂
      have hne : i₁ ≠ i₂ := fun h ↦ by
        have : e (Fin.last B) = e 0 := hi₁'.symm.trans (h ▸ hi₂'); omega
      have hlt_N := he_lt (Fin.last B)
      have hcast : ((e 0 + N - e (Fin.last B) : ℕ) : ZMod N) = f i₂ - f i₁ := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ← hi₂', ← hi₁',
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hval_eq : (f i₂ - f i₁).val = gap (Fin.last B) := by
        rw [← hcast, ZMod.val_natCast,
          show gap (Fin.last B) = e 0 + N - e (Fin.last B) by simp [gap],
          Nat.mod_eq_of_lt (by omega)]
      exact from_diff hne
        (le_trans (by rw [zmodDist_zero]; exact min_le_left _ _) (hval_eq ▸ hr_le))
  · rw [Function.Injective] at hinj; push Not at hinj; obtain ⟨i₁, i₂, heq, hne⟩ := hinj
    exact from_diff hne (by rw [heq, sub_self, zmodDist_self]; exact Nat.zero_le _)

private lemma dvd_lcmUpto_of_le {q m : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m) : q ∣ Nat.lcmUpto m :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hq1, hqm⟩)

private lemma not_dvd_lcmUpto_of_prime_lt {m N : ℕ} (hN : N.Prime) (hmN : m < N) :
    ¬ N ∣ Nat.lcmUpto m := fun h ↦ by
  have hmem : N ∈ (Nat.lcmUpto m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hN, h, Nat.lcmUpto_ne_zero m⟩
  rw [Nat.primeFactors_lcmUpto, Nat.mem_primesLE] at hmem; omega

private lemma two_pow_ge_mul_add {t : ℕ} (ht : 20 ≤ t) : 90 * 14 * (t + 2) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t _ ih => rw [pow_succ]; omega

/-- **Wrapping-progression hitting set**: for all sufficiently small `ε > 0`, any
`k > 3 ^ (1 / ε)`, and any prime `N ≥ k`, there exists `T ⊆ ZMod N` with
`T.card ≤ 4 * ε * N` that contains at least an `ε / 4`-fraction of every wrapping $k$-AP in
`ZMod N`. -/
theorem exists_wrapping_ap_hittingSet :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (k N : ℕ), (3 : ℝ) ^ (1 / ε) < (k : ℝ) → k ≤ N → N.Prime →
        ∃ T : Finset (ZMod N), (T.card : ℝ) ≤ 4 * ε * N ∧
          ∀ a d : ZMod N, WrapsAroundAP k a d →
            (ε / 4) * k ≤
              ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card : ℝ) := by
  obtain ⟨ε₀_lcm, hε₀_lcm_pos, hε₀_lcm⟩ := eventually_lcmUpto_ceil_inv_lt
  refine ⟨min ε₀_lcm (1 / 2000), lt_min hε₀_lcm_pos (by norm_num),
    fun ε hε hε₀ k N hk_pow hkN hN ↦ ?_⟩
  have : NeZero N := ⟨hN.ne_zero⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  have hε_2000 : ε ≤ 1 / 2000 := hε₀.trans (min_le_right _ _)
  have hinv_ge : (2000 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  set B : ℕ := ⌊1 / ε⌋₊
  have hB_ge : 2000 ≤ B := Nat.le_floor hinv_ge
  have hB_pos : 0 < B := by omega
  have hpow_cmp : 90 * (1 / ε + 1) * (2.8 : ℝ) ^ (1 / ε) < (3 : ℝ) ^ (1 / ε) := by
    have h2_14 : (2 : ℝ) ≤ ((15 : ℝ) / 14) ^ 14 := by norm_num
    have h1_r : (1 / ε + 1 : ℝ) < (14 * (B / 14 + 2 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (1 / ε)
      have h1n : (B : ℝ) < 14 * ((B / 14 : ℕ) + 1) := by
        exact_mod_cast (by
          have := Nat.div_add_mod B 14; have := Nat.mod_lt B (by norm_num : 0 < 14)
          omega : B < 14 * (B / 14 + 1))
      push_cast; linarith
    have h2 : (90 : ℝ) * (14 * (B / 14 + 2 : ℕ)) ≤ (2 : ℝ) ^ (B / 14) := by
      have h2n : 90 * (14 * (B / 14 + 2)) ≤ 2 ^ (B / 14) := by
        rw [← mul_assoc]; exact two_pow_ge_mul_add (by omega)
      exact_mod_cast h2n
    have h_exp : ((14 * (B / 14) : ℕ) : ℝ) ≤ 1 / ε := by
      have h1 : 14 * (B / 14) ≤ B := by rw [mul_comm]; exact Nat.div_mul_le_self B 14
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    have h_pow_le : (2 : ℝ) ^ (B / 14) ≤ ((15 : ℝ) / 14) ^ (1 / ε) := by
      calc (2 : ℝ) ^ (B / 14) ≤ (((15 : ℝ) / 14) ^ 14) ^ (B / 14) :=
            pow_le_pow_left₀ (by positivity) h2_14 _
        _ = ((15 : ℝ) / 14) ^ ((14 * (B / 14) : ℕ) : ℝ) := by rw [← pow_mul, ← Real.rpow_natCast]
        _ ≤ ((15 : ℝ) / 14) ^ (1 / ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h_exp
    have h28_pos : (0 : ℝ) < (2.8 : ℝ) ^ (1 / ε) := Real.rpow_pos_of_pos (by norm_num) _
    calc 90 * (1 / ε + 1) * (2.8 : ℝ) ^ (1 / ε)
        < ((15 : ℝ) / 14) ^ (1 / ε) * (2.8 : ℝ) ^ (1 / ε) :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith) h_pow_le) h28_pos
      _ = ((3 : ℝ) / 2.8) ^ (1 / ε) * (2.8 : ℝ) ^ (1 / ε) := by norm_num
      _ = (3 : ℝ) ^ (1 / ε) := by
          rw [Real.div_rpow (by norm_num) (by norm_num), div_mul_cancel₀ _ h28_pos.ne']
  have h28_ge1 : (1 : ℝ) ≤ (2.8 : ℝ) ^ (1 / ε) := Real.one_le_rpow (by norm_num) (by positivity)
  have hk_gt_90 : 90 * (1 / ε + 1) < (k : ℝ) := by
    have : 90 * (1 / ε + 1) ≤ 90 * (1 / ε + 1) * (2.8 : ℝ) ^ (1 / ε) :=
      le_mul_of_one_le_right (by positivity) h28_ge1
    linarith
  have hceil_lt_k : ⌈1 / ε⌉₊ < k := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ε)
    exact_mod_cast (by linarith : (⌈1 / ε⌉₊ : ℝ) < k)
  have hεN_ge90 : 90 ≤ ε * N := by
    have hkN_r : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have := mul_lt_mul_of_pos_left (by linarith : 90 * (1 / ε) < N) hε
    rw [show ε * (90 * (1 / ε)) = 90 by field_simp] at this; exact this.le
  set ℓ : ℕ := Nat.lcmUpto ⌈1 / ε⌉₊
  have hℓ_lt : (ℓ : ℝ) < (2.8 : ℝ) ^ (1 / ε) := hε₀_lcm ε hε (hε₀.trans (min_le_left _ _))
  have hℓ_ndvd : ¬ N ∣ ℓ := not_dvd_lcmUpto_of_prime_lt hN (lt_of_lt_of_le hceil_lt_k hkN)
  have hℓ_inv : (ℓ : ZMod N) * (ℓ : ZMod N)⁻¹ = 1 := by
    have hgcd : Nat.gcd (ℓ : ZMod N).val N = 1 := by
      rw [ZMod.val_natCast, ← Nat.gcd_rec]; exact (hN.coprime_iff_not_dvd.mpr hℓ_ndvd).gcd_eq_one
    rw [ZMod.mul_inv_eq_gcd, hgcd, Nat.cast_one]
  set M : ℕ := ⌊ε * N⌋₊
  have hM_le : (M : ℝ) ≤ ε * N := Nat.floor_le (by positivity)
  have hM_gt : ε * N - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (ε * N)]
  have h2MN : 2 * M < N := by exact_mod_cast (by nlinarith : (2 * M : ℝ) < N)
  set I : Finset (ZMod N) := balancedInterval N M
  set T : Finset (ZMod N) := I ∪ I.image (fun x ↦ (ℓ : ZMod N) * x)
  refine ⟨T, ?_, fun a d hwrap ↦ ?_⟩
  · have hT_card : T.card ≤ I.card + (I.image fun x ↦ (ℓ : ZMod N) * x).card :=
      Finset.card_union_le _ _
    have himg_le : (I.image fun x ↦ (ℓ : ZMod N) * x).card ≤ I.card := Finset.card_image_le
    have hI_card : I.card = 2 * M := card_balancedInterval h2MN
    have : (T.card : ℝ) ≤ 4 * M := by exact_mod_cast (by omega : T.card ≤ 4 * M)
    linarith
  · have hk_pos : (0 : ℝ) < k := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hk_pow
    have hM_div5 : ε / 4 ≤ (2 * (M : ℝ)) / (5 * N) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hN_pos)]; nlinarith
    have hM_div4 : ε / 4 ≤ (2 * (M : ℝ)) / (4 * N) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hN_pos)]; nlinarith
    suffices hwlog : ∀ a d : ZMod N, WrapsAroundAP k a d → 0 < d.val → d.val ≤ N / 2 →
        (ε / 4) * k ≤ ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card : ℝ) by
      rcases eq_or_eq_neg_of_zmodDist_zero d with hd_eq | hd_neg
      · refine hwlog a d hwrap
          (Nat.pos_of_ne_zero fun h0 ↦ hwrap.1 (ZMod.val_injective N (by simp [h0]))) ?_
        have := zmodDist_le_half d 0; rwa [hd_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      · have hwrap' : WrapsAroundAP k (a + (k - 1) • d) (-d) :=
          (wrapsAroundAP_reverse k a d).mpr hwrap
        rw [← card_reverse_ap_filter k a d T]
        refine hwlog _ _ hwrap'
          (Nat.pos_of_ne_zero fun h0 ↦ hwrap'.1 (ZMod.val_injective N (by simp [h0]))) ?_
        have h1 : -d = (zmodDist d 0 : ZMod N) := neg_eq_iff_eq_neg.mpr hd_neg
        have hdist_le := zmodDist_le_half d 0
        rwa [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    intro a d hwrap hd_pos hd_half
    set d₁ : ZMod N := (ℓ : ZMod N)⁻¹ * d
    obtain ⟨q, hq1, hqB, hq_dist⟩ := dirichlet_zmod_mul_dist_le d₁ hB_pos
    have hq_le_ceil : q ≤ ⌈1 / ε⌉₊ := hqB.trans (Nat.floor_le_ceil _)
    have hq_lt_k : q < k := lt_of_le_of_lt hq_le_ceil hceil_lt_k
    have hq_dvd_ℓ : q ∣ ℓ := dvd_lcmUpto_of_le hq1 hq_le_ceil
    set d' : ℕ := zmodDist (q • d₁) 0
    have hd'_le_M : d' ≤ M := by
      refine le_trans hq_dist (Nat.le_floor ?_)
      have h1 : ((N / (B + 1) : ℕ) : ℝ) ≤ (N : ℝ) / (B + 1) :=
        (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N (B + 1))
      have h2 : (N : ℝ) / (B + 1) < ε * N := by
        rw [div_lt_iff₀ (by positivity)]
        exact (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (1 / ε)) |> fun h ↦ by nlinarith
      linarith
    have hd'_pos : 0 < d' := by
      by_contra h0; have hz : q • d₁ = 0 := zmodDist_eq_zero_iff.mp (by omega)
      have hinvq : (q : ZMod N)⁻¹ * (q : ZMod N) = 1 := by
        have hgcd : Nat.gcd (q : ZMod N).val N = 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : q < N)]
          exact (Nat.Coprime.symm (hN.coprime_iff_not_dvd.mpr
            fun h ↦ by have := Nat.le_of_dvd hq1 h; omega)).gcd_eq_one
        rw [mul_comm, ZMod.mul_inv_eq_gcd, hgcd, Nat.cast_one]
      have hd₁_0 : d₁ = 0 := by
        rw [nsmul_eq_mul] at hz
        rw [← one_mul d₁, ← hinvq, mul_assoc, hz, mul_zero]
      exact hwrap.1 (by rw [← one_mul d, ← hℓ_inv, mul_assoc, show (ℓ : ZMod N)⁻¹ * d = d₁ from rfl,
        hd₁_0, mul_zero])
    have hd'_val : (d' : ZMod N).val = d' := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    set k' : ℕ := k / q
    by_cases hspan : 9 * N ≤ k' * d'
    · let m : Fin q → ℕ := fun i ↦ (k - 1 - i.1) / q + 1
      have hm_ge : ∀ i : Fin q, k' ≤ m i := fun i ↦ by
        rcases Nat.eq_zero_or_pos k' with hk'0 | hk'pos
        · exact hk'0 ▸ Nat.zero_le _
        · have hdm : k' * q ≤ k := Nat.div_mul_le_self k q
          have hkq : (k' - 1) * q + q = k' * q := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left q hk'pos)]
          have hle2 : k' - 1 ≤ (k - 1 - i.1) / q := (Nat.le_div_iff_mul_le hq1).mpr (by omega)
          dsimp [m]; omega
      have hsum_m : ∑ i : Fin q, m i = k := by
        let fPart : (Σ i : Fin q, Fin (m i)) → Fin k := fun p ↦ ⟨p.1.1 + p.2.1 * q, by
          have hs := Nat.lt_succ_iff.mp p.2.isLt
          have h1 := Nat.mul_le_mul_right q hs
          have h2 := Nat.div_mul_le_self (k - 1 - p.1.1) q; omega⟩
        let gPart : Fin k → (Σ i : Fin q, Fin (m i)) := fun j ↦
          ⟨⟨j.1 % q, Nat.mod_lt j.1 hq1⟩, ⟨j.1 / q, by
            have hdiv := Nat.div_add_mod j.1 q; have hmul := mul_comm q (j.1 / q)
            have hj := j.isLt; have hmod := Nat.mod_lt j.1 hq1
            exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq1).mpr (by dsimp only; omega))⟩⟩
        have e_part : (Σ i : Fin q, Fin (m i)) ≃ Fin k :=
          { toFun := fPart, invFun := gPart
            left_inv := fun ⟨i, s⟩ ↦ by
              have hi_eq : (gPart (fPart ⟨i, s⟩)).1 = i := Fin.ext (by
                simp [fPart, gPart, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt])
              exact Sigma.ext hi_eq ((Fin.heq_ext_iff (congrArg m hi_eq)).mpr (by
                simp [fPart, gPart, Nat.add_mul_div_right _ _ hq1, Nat.div_eq_of_lt i.isLt]))
            right_inv := fun j ↦ Fin.ext (by simp [fPart, gPart, mul_comm, Nat.mod_add_div]) }
        simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr e_part
      have hsub_hit : ∀ i : Fin q, (m i : ℝ) * (2 * (M : ℝ)) / (5 * N) ≤
          ((Finset.univ.filter fun s : Fin (m i) ↦
            (ℓ : ZMod N)⁻¹ * (a + (i.1 + s.1 * q) • d) ∈ I).card : ℝ) := fun i ↦ by
        have hspan_i : 9 * N ≤ m i * (d' : ZMod N).val := by
          rw [hd'_val]; exact hspan.trans (Nat.mul_le_mul_right d' (hm_ge i))
        have hd'_le_val : (d' : ZMod N).val ≤ M := by rwa [hd'_val]
        have hd'_pos_val : 0 < (d' : ZMod N).val := by rwa [hd'_val]
        rcases eq_or_eq_neg_of_zmodDist_zero (q • d₁) with hpos_q | hneg_q
        · have hdens := balancedInterval_ap_density_of_large_span (k := m i) h2MN
            (a := (ℓ : ZMod N)⁻¹ * a + i.1 • d₁) hd'_pos_val hd'_le_val hspan_i
          rw [card_balancedInterval h2MN, Nat.cast_mul, Nat.cast_ofNat] at hdens
          refine hdens.trans (le_of_eq (congrArg Nat.cast (congrArg Finset.card
            (Finset.filter_congr fun s _ ↦ ?_))))
          rw [show (ℓ : ZMod N)⁻¹ * (a + (i.1 + s.1 * q) • d) =
              ((ℓ : ZMod N)⁻¹ * a + i.1 • d₁) + s.1 • (d' : ZMod N) by
            rw [← hpos_q]; simp only [d₁, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]; ring]
        · have hdens := balancedInterval_ap_density_of_large_span (k := m i) h2MN
            (a := (ℓ : ZMod N)⁻¹ * a + i.1 • d₁ + (m i - 1) • (q • d₁))
            hd'_pos_val hd'_le_val hspan_i
          rw [card_balancedInterval h2MN, Nat.cast_mul, Nat.cast_ofNat] at hdens
          have hrev := card_reverse_ap_filter (m i) ((ℓ : ZMod N)⁻¹ * a + i.1 • d₁) (q • d₁) I
          have hflip : ((Finset.univ.filter fun s : Fin (m i) ↦
              ((ℓ : ZMod N)⁻¹ * a + i.1 • d₁ + (m i - 1) • (q • d₁)) +
                s.1 • (d' : ZMod N) ∈ I).card : ℝ) =
              ((Finset.univ.filter fun s : Fin (m i) ↦
                (ℓ : ZMod N)⁻¹ * (a + (i.1 + s.1 * q) • d) ∈ I).card : ℝ) := by
            rw [show (d' : ZMod N) = -(q • d₁) by rw [hneg_q, neg_neg], hrev]
            congr 1; apply congrArg Finset.card; refine Finset.filter_congr fun s _ ↦ ?_
            rw [show (ℓ : ZMod N)⁻¹ * (a + (i.1 + s.1 * q) • d) =
                ((ℓ : ZMod N)⁻¹ * a + i.1 • d₁) + s.1 • (q • d₁) by
              simp only [d₁, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]; ring]
          linarith
      have htotal : (k : ℝ) * (2 * (M : ℝ)) / (5 * N) ≤
          ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card : ℝ) := by
        have hsum_le : ∑ i : Fin q,
            (Finset.univ.filter fun s : Fin (m i) ↦
              (ℓ : ZMod N)⁻¹ * (a + (i.1 + s.1 * q) • d) ∈ I).card ≤
            (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1.1 + p.2.1 * q, by
            have hs := Nat.lt_succ_iff.mp p.2.isLt
            have h1 := Nat.mul_le_mul_right q hs
            have h2 := Nat.div_mul_le_self (k - 1 - p.1.1) q; omega⟩)
            (fun ⟨i, s⟩ hp ↦ ?_) (fun ⟨i₁, s₁⟩ _ ⟨i₂, s₂⟩ _ h ↦ ?_)
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
              true_and] at hp ⊢
            refine Finset.mem_union_right I (Finset.mem_image.mpr
              ⟨(ℓ : ZMod N)⁻¹ * (a + (i.1 + s.1 * q) • d), hp, ?_⟩)
            rw [← mul_assoc, hℓ_inv, one_mul]
          · simp only [Fin.mk.injEq] at h
            have hi : i₁ = i₂ := Fin.ext (by
              have := congrArg (· % q) h
              simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₁.isLt,
                Nat.mod_eq_of_lt i₂.isLt] using this)
            subst hi
            have hs : s₁ = s₂ := Fin.ext (by
              have := congrArg (· / q) h
              simpa [Nat.add_mul_div_right _ _ hq1, Nat.div_eq_of_lt i₁.isLt] using this)
            subst hs; rfl
        have hsum_r : (∑ i : Fin q, (m i : ℝ)) * (2 * (M : ℝ)) / (5 * N) ≤
            ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_div]
          exact (Finset.sum_le_sum fun i _ ↦ hsub_hit i).trans (by exact_mod_cast hsum_le)
        rwa [show (∑ i : Fin q, (m i : ℝ)) = k by exact_mod_cast hsum_m] at hsum_r
      exact le_trans (by
        rw [show (k : ℝ) * (2 * (M : ℝ)) / (5 * N) = ((2 * (M : ℝ)) / (5 * N)) * k by ring]
        exact mul_le_mul_of_nonneg_right hM_div5 hk_pos.le) htotal
    · push Not at hspan
      have hqk_ge : k ≤ 2 * q * k' := by
        have hkq : 2 ≤ k' := (Nat.le_div_iff_mul_le hq1).mpr (by
          have : (q : ℝ) ≤ 1 / ε := le_trans (by exact_mod_cast hqB) (Nat.floor_le (by positivity))
          exact_mod_cast (by linarith : (2 * q : ℝ) ≤ k))
        have hmod := Nat.div_add_mod k q; have hmlt := Nat.mod_lt k hq1
        change q * k' + k % q = k at hmod; nlinarith
      have hℓq_mul : ((ℓ / q : ℕ) : ℝ) * d' < ε * N / 5 := by
        have hℓ_pos : 0 < ℓ := Nat.lcmUpto_pos _
        have h1 : (((ℓ / q) * d' : ℕ) : ℝ) * k ≤ ((ℓ / q) * q * (2 * k' * d') : ℕ) := by
          exact_mod_cast (calc ((ℓ / q) * d') * k ≤ ((ℓ / q) * d') * (2 * q * k') :=
                Nat.mul_le_mul_left _ hqk_ge
            _ = ((ℓ / q) * q) * (2 * k' * d') := by ring)
        have h2 : ((ℓ / q) * q * (2 * k' * d') : ℕ) < 18 * ℓ * N := by
          rw [Nat.div_mul_cancel hq_dvd_ℓ, mul_assoc 18 ℓ N]
          exact Nat.mul_lt_mul_of_pos_left (by nlinarith : 2 * k' * d' < 18 * N) hℓ_pos |>
            fun h ↦ by linarith [show ℓ * (18 * N) = 18 * (ℓ * N) by ring]
        have h3 : (18 * ℓ * N : ℝ) < (ε / 5) * N * k := by
          have hk_prod := hpow_cmp.trans hk_pow
          have h1e : 18 * (2.8 : ℝ) ^ (1 / ε) <
              (ε / 5) * (90 * (1 / ε + 1) * (2.8 : ℝ) ^ (1 / ε)) := by
            have hpos : (0 : ℝ) < (2.8 : ℝ) ^ (1 / ε) := Real.rpow_pos_of_pos (by norm_num) _
            have : (18 : ℝ) < (ε / 5) * (90 * (1 / ε + 1)) := by
              rw [show (ε / 5) * (90 * (1 / ε + 1)) = 18 + 18 * ε by field_simp; ring]; linarith
            nlinarith
          have h18 : (18 : ℝ) * ℓ < (ε / 5) * k :=
            (mul_lt_mul_of_pos_left hℓ_lt (by norm_num)).trans
              (h1e.trans (mul_lt_mul_of_pos_left hk_prod (by positivity : 0 < ε / 5)))
          rw [show (18 * ℓ * N : ℝ) = ((18 : ℝ) * ℓ) * N by ring,
            show ((ε / 5) * N * k : ℝ) = ((ε / 5) * k) * N by ring]
          exact mul_lt_mul_of_pos_right h18 hN_pos
        have h2r : (((ℓ / q) * q * (2 * k' * d') : ℕ) : ℝ) < 18 * ℓ * N := by exact_mod_cast h2
        have hmul_lt : (((ℓ / q) * d' : ℕ) : ℝ) * k < ((ε / 5) * N) * k :=
          (h1.trans_lt h2r).trans (by convert h3 using 1)
        have hmul_lt' : (((ℓ / q : ℕ) : ℝ) * d') * k < (ε * N / 5) * k := by
          push_cast at hmul_lt; convert hmul_lt using 1; ring
        exact lt_of_mul_lt_mul_right hmul_lt' hk_pos.le
      have hd_eq_pm : d = (((ℓ / q) * d' : ℕ) : ZMod N) ∨ d = -(((ℓ / q) * d' : ℕ) : ZMod N) := by
        have hmul_d : d = ((ℓ / q : ℕ) : ZMod N) * (q • d₁) := by
          calc d = ((ℓ : ZMod N) * (ℓ : ZMod N)⁻¹) * d := by rw [hℓ_inv, one_mul]
            _ = (((ℓ / q) * q : ℕ) : ZMod N) * d₁ := by rw [Nat.div_mul_cancel hq_dvd_ℓ, mul_assoc]
            _ = ((ℓ / q : ℕ) : ZMod N) * (q • d₁) := by rw [Nat.cast_mul, nsmul_eq_mul, mul_assoc]
        rcases eq_or_eq_neg_of_zmodDist_zero (q • d₁) with hpos_q | hneg_q
        · left; rw [hmul_d, hpos_q, Nat.cast_mul]
        · right; rw [hmul_d, hneg_q, mul_neg, Nat.cast_mul]
      have hd_dist : d.val = zmodDist d 0 := by
        rw [zmodDist_zero]; refine (min_eq_left ?_).symm
        by_cases hd0 : d = 0
        · exact False.elim (hwrap.1 hd0)
        · rw [ZMod.neg_val, ite_eq_right hd0]; omega
      have h4d_M : 4 * d.val ≤ M := by
        have hd_le_prod : d.val ≤ (ℓ / q) * d' := by
          rw [hd_dist]; rcases hd_eq_pm with h1 | h2
          · rw [h1]; exact zmodDist_natCast_zero_le _
          · rw [h2, zmodDist_neg_zero]; exact zmodDist_natCast_zero_le _
        have hd_le_r : (d.val : ℝ) ≤ ((ℓ / q : ℕ) : ℝ) * d' := by
          have : (d.val : ℝ) ≤ ((ℓ / q * d' : ℕ) : ℝ) := by exact_mod_cast hd_le_prod
          push_cast at this; exact this
        exact_mod_cast (by linarith : (4 * d.val : ℝ) ≤ M)
      have hdens := balancedInterval_ap_density_of_wrapping h2MN hd_pos h4d_M hwrap
      rw [card_balancedInterval h2MN, Nat.cast_mul, Nat.cast_ofNat] at hdens
      have hI_sub : ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ I).card : ℝ) ≤
          ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card : ℝ) := by
        exact_mod_cast Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_filter.mp hj).2⟩
      exact le_trans (by
        rw [show (k : ℝ) * (2 * (M : ℝ)) / (4 * N) = ((2 * (M : ℝ)) / (4 * N)) * k by ring]
        exact mul_le_mul_of_nonneg_right hM_div4 hk_pos.le) (hdens.trans hI_sub)

end WrappingHitting

/-! ### 2. Product bootstrapping and cyclic hitting sets -/

section CyclicDense

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hu0 a (Finset.mem_insert_self a s)
    have ha1 := hu1 a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi ↦ hu0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hu1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i hi ↦ hu0 i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg ha0 hs0, mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr ha1)]

/-- **Product-group dense hitting set (index-multiplicity form)**: if each cyclic factor
`ZMod (N i)` admits a subset `S i` of density at most `ε` hitting every $k$-AP in at least `δ * k`
indices, then `{(x_i) | ∃ i, x_i ∈ S i}` in `∀ i, ZMod (N i)` has density at most `m * ε` and hits
every $k$-AP with nonzero difference in at least `δ * k` indices. -/
theorem exists_product_dense_hittingSet {m k : ℕ} (N : Fin m → ℕ) [∀ i, NeZero (N i)]
    {ε δ : ℝ} (S : ∀ i, Finset (ZMod (N i)))
    (hS_card : ∀ i, ((S i).card : ℝ) ≤ ε * (N i))
    (hS_hit : ∀ i, ∀ a d : ZMod (N i), d ≠ 0 →
      δ * k ≤ ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ S i).card : ℝ)) :
    ∃ T : Finset ((i : Fin m) → ZMod (N i)),
      (T.card : ℝ) ≤ m * ε * (∏ i : Fin m, (N i : ℝ)) ∧
      ∀ a d : (i : Fin m) → ZMod (N i), d ≠ 0 →
        δ * k ≤ ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card : ℝ) := by
  classical
  let T : Finset ((i : Fin m) → ZMod (N i)) := Finset.univ.filter fun x ↦ ∃ i, x i ∈ S i
  refine ⟨T, ?_, fun a d hd ↦ ?_⟩
  · have hcompl_eq : (Finset.univ.filter fun x : (i : Fin m) → ZMod (N i) ↦ ¬ ∃ i, x i ∈ S i).card =
        ∏ i : Fin m, (N i - (S i).card) := by
      have heq : (Finset.univ.filter fun x : (i : Fin m) → ZMod (N i) ↦ ¬ ∃ i, x i ∈ S i).card =
          Fintype.card ((i : Fin m) → {y : ZMod (N i) // y ∉ S i}) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ i ↦ ⟨x i, by
              have hx' := (Finset.mem_filter.mp hx).2; push Not at hx'; exact hx' i⟩
            invFun := fun f ↦ ⟨fun i ↦ (f i).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by push Not; exact fun i ↦ (f i).2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_coe]
    have hprod_tot : (Finset.univ : Finset ((i : Fin m) → ZMod (N i))).card = ∏ i : Fin m, N i := by
      rw [Finset.card_univ, Fintype.card_pi]; exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (N i)
    have hT_card_nat : T.card = (∏ i : Fin m, N i) - ∏ i : Fin m, (N i - (S i).card) := by
      have hdisj : Disjoint T
          (Finset.univ.filter fun x : (i : Fin m) → ZMod (N i) ↦ ¬ ∃ i, x i ∈ S i) :=
        Finset.disjoint_filter.mpr fun _ _ hx1 hx2 ↦ hx2 hx1
      have huniv : T ∪ (Finset.univ.filter fun x : (i : Fin m) → ZMod (N i) ↦ ¬ ∃ i, x i ∈ S i) =
          Finset.univ := by
        ext x
        simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have h1 := Finset.card_union_of_disjoint hdisj
      rw [huniv, hcompl_eq, hprod_tot] at h1; omega
    have hle_prod : ∏ i : Fin m, (N i - (S i).card) ≤ ∏ i : Fin m, N i :=
      Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _
    have hT_real : (T.card : ℝ) = (∏ i : Fin m, (N i : ℝ)) -
        ∏ i : Fin m, ((N i : ℝ) - ((S i).card : ℝ)) := by
      rw [hT_card_nat, Nat.cast_sub hle_prod, Nat.cast_prod, Nat.cast_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact Nat.cast_sub (by simpa [ZMod.card] using Finset.card_le_univ (S i))
    let u : Fin m → ℝ := fun i ↦ ((S i).card : ℝ) / (N i : ℝ)
    have hu_prod : ∏ i : Fin m, ((N i : ℝ) - ((S i).card : ℝ)) =
        (∏ i : Fin m, (N i : ℝ)) * ∏ i : Fin m, (1 - u i) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hNpos : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N i))
      simp only [u]; field_simp
    have h1m : 1 - (m : ℝ) * ε ≤ ∏ i : Fin m, (1 - u i) := by
      have hsum_le : ∑ i : Fin m, u i ≤ (m : ℝ) * ε := calc
        ∑ i : Fin m, u i ≤ ∑ _i : Fin m, ε := Finset.sum_le_sum fun i _ ↦
            (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos (N i)))).mpr (hS_card i)
        _ = (m : ℝ) * ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hprod := one_sub_sum_le_prod Finset.univ u (fun i _ ↦ by positivity)
        (fun i _ ↦ (div_le_one (Nat.cast_pos.mpr (NeZero.pos (N i)))).mpr
          (by exact_mod_cast
            (by simpa [ZMod.card] using Finset.card_le_univ (S i) : (S i).card ≤ N i)))
      linarith
    have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin m, (N i : ℝ) := Finset.prod_nonneg fun i _ ↦ by positivity
    rw [hT_real, hu_prod]; nlinarith
  · obtain ⟨i, hdi⟩ : ∃ i : Fin m, d i ≠ 0 := by
      by_contra h0; push Not at h0; exact hd (funext h0)
    have hsub : (Finset.univ.filter fun j : Fin k ↦ a i + j.1 • d i ∈ S i).card ≤
        (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card := by
      refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, (Finset.mem_filter.mp hj).2⟩⟩
    exact le_trans (hS_hit i (a i) (d i) hdi) (by exact_mod_cast hsub)

private lemma card_ap_image_inter_eq_filter {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k : ℕ} (hG : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p)
    {a d : G} (hd : d ≠ 0) (T : Finset G) :
    ((Finset.univ.image fun j : Fin k ↦ a + j.1 • d) ∩ T).card =
      (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card := by
  have hinj := ap_injective_of_no_small_prime_factor hG a hd
  symm
  refine Finset.card_bij (fun (j : Fin k) _ ↦ a + j.1 • d)
    (fun j hj ↦ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
      (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ heq ↦ hinj heq) (fun x hx ↦ ?_)
  obtain ⟨hj_img, hxT⟩ := Finset.mem_inter.mp hx
  obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hj_img
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_eq.symm ▸ hxT⟩, hj_eq⟩

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) {s : Finset ι} {f : ι → ℕ}
    (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    exact (hp.dvd_mul.mp h).elim (fun hpa ↦ ⟨a, Finset.mem_insert_self a s, hpa⟩)
      fun hps ↦ let ⟨i, his, hi⟩ := ih hps; ⟨i, Finset.mem_insert_of_mem his, hi⟩

/-- **Product-group dense hitting set (distinct-element set-intersection form)**: if each positive
integer `N i` has no prime factor less than `k` and each `S i ⊆ ZMod (N i)` has density at most `ε`
and contains at least `δ * k` distinct elements from every $k$-AP in `ZMod (N i)`, then there exists
`T ⊆ ∀ i, ZMod (N i)` of density at most `m * ε` containing at least `δ * k` distinct elements in
every $k$-AP in `∀ i, ZMod (N i)`. -/
theorem exists_product_dense_hittingSet_distinct {m k : ℕ} (N : Fin m → ℕ) [∀ i, NeZero (N i)]
    (hprime : ∀ (i : Fin m) (p : ℕ), p.Prime → p ∣ N i → k ≤ p)
    {ε δ : ℝ} (S : ∀ i, Finset (ZMod (N i)))
    (hS_card : ∀ i, ((S i).card : ℝ) ≤ ε * (N i))
    (hS_hit : ∀ i, ∀ a d : ZMod (N i), d ≠ 0 →
      δ * k ≤ (((Finset.univ.image fun j : Fin k ↦ a + j.1 • d) ∩ S i).card : ℝ)) :
    ∃ T : Finset ((i : Fin m) → ZMod (N i)),
      (T.card : ℝ) ≤ m * ε * (∏ i : Fin m, (N i : ℝ)) ∧
      ∀ a d : (i : Fin m) → ZMod (N i), d ≠ 0 →
        δ * k ≤ (((Finset.univ.image fun j : Fin k ↦ a + j.1 • d) ∩ T).card : ℝ) := by
  classical
  have hS_filt : ∀ i, ∀ a d : ZMod (N i), d ≠ 0 →
      δ * k ≤ ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ S i).card : ℝ) := by
    intro i a d hd
    have hfac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod (N i)) → k ≤ p := by
      intro p hp hdvd; rw [ZMod.card] at hdvd; exact hprime i p hp hdvd
    rw [← card_ap_image_inter_eq_filter hfac hd (S i)]
    exact hS_hit i a d hd
  obtain ⟨T, hT_card, hT_hit⟩ := exists_product_dense_hittingSet N S hS_card hS_filt
  have hprod_fac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card ((i : Fin m) → ZMod (N i)) → k ≤ p := by
    intro p hp hdvd
    rw [Fintype.card_pi, Finset.prod_congr rfl (fun i _ ↦ ZMod.card (N i))] at hdvd
    obtain ⟨i, _, hi⟩ := prime_dvd_finset_prod hp hdvd
    exact hprime i p hp hi
  refine ⟨T, hT_card, fun a d hd ↦ ?_⟩
  rw [card_ap_image_inter_eq_filter hprod_fac hd T]
  exact hT_hit a d hd

private lemma two_pow_ge_mul_25 {n : ℕ} (hn : 10 ≤ n) : 25 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

/-- **Cyclic dense hitting set**: for all sufficiently small `ε > 0`, any
positive integer `m ≥ 1`, any `k ≥ exp(72 * m / ε)`, and `N = ∏ i : Fin m, p i` where
`p : Fin m → ℕ` are pairwise distinct primes in `[k, 2.5 ^ k]`, there exists `S ⊆ ZMod N`
with `S.card ≤ ε * N` that contains at least `2 ^ (-800 * m / ε) * k` elements of every $k$-AP
in `ZMod N`. -/
theorem exists_cyclic_dense_hittingSet :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (m : ℕ), 1 ≤ m → ∀ (k : ℕ) (p : Fin m → ℕ),
        Function.Injective p → (∀ i, (p i).Prime ∧ k ≤ p i ∧ (p i : ℝ) ≤ (2.5 : ℝ) ^ k) →
        Real.exp (72 * m / ε) ≤ (k : ℝ) →
        let N : ℕ := ∏ i : Fin m, p i
        ∃ S : Finset (ZMod N), (S.card : ℝ) ≤ ε * N ∧
          ∀ a d : ZMod N, d ≠ 0 →
            (2 : ℝ) ^ (-800 * (m : ℝ) / ε) * k ≤
              ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ S).card : ℝ) := by
  obtain ⟨ε₀_int, hε₀_int_pos, h_int⟩ := exists_interval_dense_hittingSet
  obtain ⟨ε₀_cyc, hε₀_cyc_pos, h_cyc⟩ := exists_wrapping_ap_hittingSet
  refine ⟨min (min (2 * ε₀_int) (8 * ε₀_cyc)) 1,
    lt_min (lt_min (by positivity) (by positivity)) one_pos,
    fun ε hε hε₀ m hm k p hp_inj hp_prop hk_exp ↦ ?_⟩
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε_le1 : ε ≤ 1 := hε₀.trans (min_le_right _ _)
  have hε_int : ε / (2 * m) ≤ ε₀_int := by
    have h1 : ε ≤ 2 * ε₀_int := hε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hε_cyc : ε / (8 * m) ≤ ε₀_cyc := by
    have h1 : ε ≤ 8 * ε₀_cyc := hε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hlog3_lt2 : Real.log 3 < 2 := by
    have hp : (2.71 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hp
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by norm_num at hp; linarith)
  have h3_lt_k : (3 : ℝ) ^ (1 / (ε / (8 * m))) < (k : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hexp : Real.log 3 * (1 / (ε / (8 * m))) < 72 * m / ε := by
      rw [show (1 / (ε / (8 * m))) = 8 * m / ε by field_simp,
        show Real.log 3 * (8 * m / ε) = (8 * Real.log 3) * (m / ε) by ring,
        show (72 : ℝ) * m / ε = 72 * (m / ε) by ring]
      exact mul_lt_mul_of_pos_right (by linarith) (div_pos hm_pos hε)
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hexp) hk_exp
  have hexp_int : Real.exp (36 / (ε / (2 * m))) ≤ (k : ℝ) := by
    rwa [show 36 / (ε / (2 * m)) = 72 * (m : ℝ) / ε by field_simp; ring]
  set δ : ℝ := (2 : ℝ) ^ (-800 * (m : ℝ) / ε)
  have hδ_eq : (2 : ℝ) ^ (-400 / (ε / (2 * m))) = δ := by congr 1; field_simp; ring
  have hδ_le_cyc : δ ≤ (ε / (8 * m)) / 4 := by
    have hx_ge : (800 : ℝ) ≤ 800 * m / ε := by
      have : (1 : ℝ) ≤ m / ε := (one_le_div hε).mpr (by linarith)
      rw [mul_div_assoc]; nlinarith
    have hpow_ge : (32 : ℝ) * m / ε ≤ (2 : ℝ) ^ (800 * (m : ℝ) / ε) := by
      set n : ℕ := ⌊800 * (m : ℝ) / ε⌋₊
      have hn800 : 800 ≤ n := Nat.le_floor (by linarith)
      have hpow_n : ((25 * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (800 * (m : ℝ) / ε) := by
        have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (800 * (m : ℝ) / ε) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
        have h2 : ((25 * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast two_pow_ge_mul_25 (by omega)
        exact h2.trans h1
      have h32_le : (32 : ℝ) * m / ε ≤ ((25 * n : ℕ) : ℝ) := by
        have hlt : 800 * (m : ℝ) / ε < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        have h25 : (n : ℝ) + 1 ≤ ((25 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 25 * n)
        have h32' : (32 : ℝ) * m / ε = (800 * (m : ℝ) / ε) / 25 := by ring
        have h25' : ((25 * n : ℕ) : ℝ) = 25 * (n : ℝ) := by push_cast; ring
        linarith
      exact h32_le.trans hpow_n
    rw [show δ = ((2 : ℝ) ^ (800 * (m : ℝ) / ε))⁻¹ by
        dsimp [δ]; rw [← Real.rpow_neg zero_lt_two.le, neg_mul, neg_div],
      show (ε / (8 * m)) / 4 = (32 * m / ε)⁻¹ by field_simp; ring]
    exact inv_anti₀ (by positivity) hpow_ge
  have hNeZ : ∀ i : Fin m, NeZero (p i) := fun i ↦ ⟨(hp_prop i).1.ne_zero⟩
  have hfactor : ∀ i : Fin m, ∃ U : Finset (ZMod (p i)),
      (U.card : ℝ) ≤ (ε / m) * (p i : ℝ) ∧
      ∀ a d : ZMod (p i), d ≠ 0 →
        δ * k ≤ ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ U).card : ℝ) := fun i ↦ by
    obtain ⟨hp_pr, hk_pi, hpi_ub⟩ := hp_prop i
    obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_hit⟩ :=
      h_int (ε / (2 * m)) (by positivity) hε_int k (p i) hexp_int hk_pi hpi_ub
    obtain ⟨T₀, hT₀_card, hT₀_hit⟩ :=
      h_cyc (ε / (8 * m)) (by positivity) hε_cyc k (p i) h3_lt_k hk_pi hp_pr
    let S_mod : Finset (ZMod (p i)) := S₀.image fun n ↦ ((n - 1 : ℕ) : ZMod (p i))
    refine ⟨S_mod ∪ T₀, ?_, fun a d hd ↦ ?_⟩
    · have h1 : ((S_mod ∪ T₀).card : ℝ) ≤ (S_mod.card : ℝ) + (T₀.card : ℝ) := by
        exact_mod_cast Finset.card_union_le S_mod T₀
      have h2 : (S_mod.card : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast Finset.card_image_le
      have hsum : ε / (2 * m) * (p i : ℝ) + 4 * (ε / (8 * m)) * (p i : ℝ) =
          (ε / m) * (p i : ℝ) := by ring
      linarith
    · by_cases hwrap : WrapsAroundAP k a d
      · have hT_le : ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T₀).card : ℝ) ≤
            ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ S_mod ∪ T₀).card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_filter.mp hj).2⟩
        exact (mul_le_mul_of_nonneg_right hδ_le_cyc (Nat.cast_nonneg k)).trans
          ((hT₀_hit a d hwrap).trans hT_le)
      · have hnw : IsNonWrappingAP k a d := by rw [wrapsAroundAP_def] at hwrap; tauto
        have h_hit_S : ∀ a' d' : ZMod (p i), IsNonWrappingAP k a' d' →
            (∃ a₀ d₀ : ℤ, 0 < d₀ ∧ ∀ j : Fin k, ((a' + j.1 • d').val : ℤ) = a₀ + j.1 * d₀) →
            δ * k ≤ ((Finset.univ.filter fun j : Fin k ↦ a' + j.1 • d' ∈ S_mod).card : ℝ) := by
          intro a' d' _ ⟨a₀, d₀, hd₀_pos, h_eq⟩
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simp
          · have ha₀_nn : 0 ≤ a₀ := by
              have h0 : ((a' + (0 : ℕ) • d').val : ℤ) = a₀ := by simpa using h_eq ⟨0, hk_pos⟩
              exact h0 ▸ Int.natCast_nonneg _
            have hlast_lt : a₀ + ((k - 1 : ℕ) : ℤ) * d₀ < p i := by
              have hlast := h_eq ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩
              have hlt : ((a' + (k - 1) • d').val : ℤ) < p i := by exact_mod_cast ZMod.val_lt _
              rw [hlast] at hlt; exact hlt
            have hS_hit_pos := hS₀_hit (a₀.toNat + 1) d₀.toNat (by omega) (by omega) (by
              have hle_z : ((a₀.toNat + 1 + (k - 1) * d₀.toNat : ℕ) : ℤ) ≤ p i := by
                push_cast; rw [Int.toNat_of_nonneg ha₀_nn, Int.toNat_of_nonneg hd₀_pos.le]; omega
              exact_mod_cast hle_z)
            rw [hδ_eq] at hS_hit_pos
            have hsub_S : (Finset.univ.filter fun j : Fin k ↦
                a₀.toNat + 1 + j.1 * d₀.toNat ∈ S₀).card ≤
                (Finset.univ.filter fun j : Fin k ↦ a' + j.1 • d' ∈ S_mod).card := by
              refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              refine Finset.mem_image.mpr
                ⟨a₀.toNat + 1 + j.1 * d₀.toNat, (Finset.mem_filter.mp hj).2, ?_⟩
              have hval_eq : (a' + j.1 • d').val = a₀.toNat + j.1 * d₀.toNat := by
                zify; rw [h_eq j, Int.toNat_of_nonneg ha₀_nn, Int.toNat_of_nonneg hd₀_pos.le]
              rw [show a₀.toNat + 1 + j.1 * d₀.toNat - 1 = a₀.toNat + j.1 * d₀.toNat by omega,
                ← hval_eq, ZMod.natCast_zmod_val]
            exact hS_hit_pos.trans (by exact_mod_cast hsub_S)
        have hS_to_U : ∀ (a' d' : ZMod (p i)),
            δ * k ≤ ((Finset.univ.filter fun j : Fin k ↦ a' + j.1 • d' ∈ S_mod).card : ℝ) →
            δ * k ≤ ((Finset.univ.filter fun j : Fin k ↦
              a' + j.1 • d' ∈ S_mod ∪ T₀).card : ℝ) := fun a' d' h ↦ by
          have hsub : (Finset.univ.filter fun j : Fin k ↦ a' + j.1 • d' ∈ S_mod).card ≤
              (Finset.univ.filter fun j : Fin k ↦ a' + j.1 • d' ∈ S_mod ∪ T₀).card :=
            Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_filter.mp hj).2⟩
          exact h.trans (by exact_mod_cast hsub)
        rcases hnw with ⟨a₀, d₀, hd₀, h_eq⟩
        rcases lt_or_gt_of_ne hd₀ with hd_neg | hd_pos
        · have hnw_rev := (isNonWrappingAP_reverse k a d).mpr ⟨a₀, d₀, hd₀, h_eq⟩
          have h_pos_rev : ∃ a₁ d₁ : ℤ, 0 < d₁ ∧
              ∀ j : Fin k, (((a + (k - 1) • d) + j.1 • (-d)).val : ℤ) = a₁ + j.1 * d₁ := by
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · exact ⟨0, 1, one_pos, fun j ↦ Fin.elim0 j⟩
            · refine ⟨a₀ + (k - 1 : ℤ) * d₀, -d₀, neg_pos.mpr hd_neg, fun j ↦ ?_⟩
              rw [reverse_ap_term, h_eq ⟨k - 1 - j.1, by omega⟩,
                show ((k - 1 - j.1 : ℕ) : ℤ) = (k - 1 : ℤ) - j.1 by omega]; ring
          have hrev := h_hit_S (a + (k - 1) • d) (-d) hnw_rev h_pos_rev
          rw [card_reverse_ap_filter k a d S_mod] at hrev
          exact hS_to_U a d hrev
        · exact hS_to_U a d (h_hit_S a d ⟨a₀, d₀, hd₀, h_eq⟩ ⟨a₀, d₀, hd_pos, h_eq⟩)
  choose U hU_card hU_hit using hfactor
  obtain ⟨S_prod, hS_prod_card, hS_prod_hit⟩ :=
    exists_product_dense_hittingSet p U hU_card hU_hit
  have hcop : Pairwise fun i j : Fin m ↦ Nat.Coprime (p i) (p j) := fun i j hij ↦
    (Nat.coprime_primes (hp_prop i).1 (hp_prop j).1).mpr (hp_inj.ne hij)
  let equiv := ZMod.prodEquivPi p hcop
  refine ⟨S_prod.map equiv.symm.toEquiv.toEmbedding, ?_, fun a d hd ↦ ?_⟩
  · rw [Finset.card_map]
    calc (S_prod.card : ℝ) ≤ m * (ε / m) * (∏ i : Fin m, (p i : ℝ)) := hS_prod_card
      _ = ε * ((∏ i : Fin m, p i : ℕ) : ℝ) := by rw [Nat.cast_prod]; field_simp
  · have hed : equiv d ≠ 0 := fun h0 ↦ hd (equiv.injective (by simpa using h0))
    refine (hS_prod_hit (equiv a) (equiv d) hed).trans (le_of_eq (congrArg Nat.cast
      (congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_))))
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hj; refine ⟨equiv a + j.1 • equiv d, hj, ?_⟩
      have h1 : equiv (a + j.1 • d) = equiv a + j.1 • equiv d := by simp [map_add]
      change equiv.symm (equiv a + j.1 • equiv d) = a + j.1 • d
      rw [← h1, equiv.symm_apply_apply]
    · rintro ⟨y, hy, hy_eq⟩
      change equiv.symm y = a + j.1 • d at hy_eq
      have heq : equiv (a + j.1 • d) = y := by rw [← hy_eq, equiv.apply_symm_apply]
      have h1 : equiv (a + j.1 • d) = equiv a + j.1 • equiv d := by simp [map_add]
      rw [← h1, heq]; exact hy

/-- Finset-of-primes variant of `exists_cyclic_dense_hittingSet`. -/
theorem exists_cyclic_dense_hittingSet_finset :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (k : ℕ) (P : Finset ℕ), P.Nonempty →
        (∀ p ∈ P, p.Prime ∧ k ≤ p ∧ (p : ℝ) ≤ (2.5 : ℝ) ^ k) →
        Real.exp (72 * P.card / ε) ≤ (k : ℝ) →
        let N : ℕ := ∏ p ∈ P, p
        ∃ S : Finset (ZMod N), (S.card : ℝ) ≤ ε * N ∧
          ∀ a d : ZMod N, d ≠ 0 →
            (2 : ℝ) ^ (-800 * (P.card : ℝ) / ε) * k ≤
              ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ S).card : ℝ) := by
  obtain ⟨ε₀, hε₀_pos, hcyc⟩ := exists_cyclic_dense_hittingSet
  refine ⟨ε₀, hε₀_pos, fun ε hε hε₀ k P hP hP_prop hk_exp ↦ ?_⟩
  let e : Fin P.card ≃ P := P.equivFin.symm
  let p : Fin P.card → ℕ := fun i ↦ (e i).1
  have hprod_eq : (∏ i : Fin P.card, p i) = ∏ q ∈ P, q := by
    rw [← Finset.prod_coe_sort P]; exact Fintype.prod_equiv e p (fun q ↦ q.1) (fun _ ↦ rfl)
  have hgoal := hcyc ε hε hε₀ P.card hP.card_pos k p (Subtype.val_injective.comp e.injective)
    (fun i ↦ hP_prop (e i).1 (e i).2) hk_exp
  dsimp only at hgoal ⊢; rwa [hprod_eq] at hgoal

/-- Single-prime (`m = 1`) specialization of `exists_cyclic_dense_hittingSet`. -/
theorem exists_prime_cyclic_dense_hittingSet :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (k N : ℕ), N.Prime → k ≤ N → (N : ℝ) ≤ (2.5 : ℝ) ^ k → Real.exp (72 / ε) ≤ (k : ℝ) →
        ∃ S : Finset (ZMod N), (S.card : ℝ) ≤ ε * N ∧
          ∀ a d : ZMod N, d ≠ 0 →
            (2 : ℝ) ^ (-800 / ε) * k ≤
              ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ S).card : ℝ) := by
  obtain ⟨ε₀, hε₀_pos, hcyc⟩ := exists_cyclic_dense_hittingSet
  refine ⟨ε₀, hε₀_pos, fun ε hε hε₀ k N hN hkN hN_ub hk_exp ↦ ?_⟩
  have hgoal := hcyc ε hε hε₀ 1 le_rfl k (fun _ ↦ N)
    (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ ⟨hN, hkN, hN_ub⟩) (by simpa using hk_exp)
  suffices h : ∀ M : ℕ, (∏ _i : Fin 1, N) = M →
      ∃ S : Finset (ZMod M), (S.card : ℝ) ≤ ε * M ∧ ∀ a d : ZMod M, d ≠ 0 →
        (2 : ℝ) ^ (-800 / ε) * k ≤
          ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ S).card : ℝ) from
    h N (Fin.prod_univ_one _)
  rintro M rfl; dsimp only at hgoal; simpa using hgoal

end CyclicDense

end Papers.arxiv_2606_02541
