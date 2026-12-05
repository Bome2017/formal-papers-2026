module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewoong Cheong, Hunseok Kang, Jinbeom Kim,
   "The Mattila-Sjölin problem for the k-distance over a finite field", arXiv:2601.00529,
   https://arxiv.org/abs/2601.00529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00529.SphereBDecomposition

/-!
# Main Theorems, Non-Vacuity Witnesses, and Lemma  Errata

This module formalizes the main results (, , and Conjecture
 / ) of Cheong–Kang–Kim, *"The Mattila-Sjölin problem for the
$k$-distance over a finite field"* (`arXiv:2601.00529v1`), together with proper-subset
non-vacuity witnesses and formal disproofs of the unguarded statements in Lemma .

## Main declarations

- `Papers.arxiv_2601_00529.kDistCount_ge_section5`,
  `Papers.arxiv_2601_00529.kDistCount_ge_sharp`: combined explicit lower bounds on
  `kDistCount k t E` using Section 5(ii) (`2^d`) and the sharp Plancherel (`d.choose k`)
  estimate.
- `Papers.arxiv_2601_00529.thm_first_star`: Theorem  with explicit constant
  $C = 2 \cdot 3^d + 2^d + 1$.
- `Papers.arxiv_2601_00529.thm_first`: Theorem  (`IsKDistMSExponent`).
- `Papers.arxiv_2601_00529.kDistMSConjectureOdd_true`: proof of `KDistMSConjectureOdd`.
- `Papers.arxiv_2601_00529.thm_first_star_proper_subset_witness`: joint non-vacuity witness on a
  proper subset `E ⊂ (ZMod p)^d` for every `d ≥ 2` and `1 ≤ k ≤ d`.
- `Papers.arxiv_2601_00529.lemma_main_part_i_false_at_zero`,
  `Papers.arxiv_2601_00529.lemma_main_part_ii_false_small_q`: compiled-source disproofs of the
  unguarded inequalities in Lemma .

## Source correspondence

- `20260101_MS_k-distance_Arxiv.tex` (`arXiv:2601.00529v1`):
  -  lower bound display: `kDistCount_ge_section5`, `kDistCount_ge_sharp`.
  - : `thm_first_star`.
  - : `thm_first`.
  - : `kDistMSConjectureOdd_true`.
  - : `lemma_main_part_i_false_at_zero`,
    `lemma_main_part_ii_false_small_q`.

## Formalization Notes

- Lemma (i) omits the hypothesis $t \neq 0$; at $t = 0$ over prime
  fields $\mathbb{F}_p^2$ ($d = 2, k = 1, E = \mathbb{F}_p^2$), the LHS equals
  $(p - 1)|\eta(-1)p + 1| \ge (p - 1)^2$ while the RHS is $C p^{3/2}$, refuting any uniform bound
  $C > 0$ (`lemma_main_part_i_false_at_zero`).
- Lemma (ii) factors a single constant $c \le 1$ outside
  $q^{-d}|E|^2 - q^{-k}|E|$ instead of retaining the combinatorial constant (`\binom{d}{k}` or
  $2^d$) on the negative $q^{-k}|E|$ term; over $\mathbb{F}_3^5$ with $k = 3$ and
  $E = \{x : \mathcal{Z}(x) \ge 4\}$, $|E| = 11$ and $\text{LHS} = 0$ while
  $3^{-5}|E|^2 - 3^{-3}|E| = 22/243 > 0$ (`lemma_main_part_ii_false_small_q`).
-/

public section

namespace Papers.arxiv_2601_00529

open PaperLib.FiniteFieldDistance Finset

/-! ### Explicit lower bounds on `kDistCount` and main Mattila–Sjölin theorems -/

section MainTheorems

private lemma kDistCount_ge_of_sphereTermB_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d) {t : F} (ht : t ≠ 0) (E : Finset (Fin d → F))
    (cB : ℝ)
    (hcB : (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d -
        cB * (Fintype.card F : ℝ) ^ (-(k : ℤ)) * (E.card : ℝ) ≤
      ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * sphereTermBReal d k m) :
    (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) -
        cB * (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) * (E.card : ℝ) -
        2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) ≤
      (kDistCount k t E : ℝ) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hAB := kDistCount_eq_sphereTerm_sum hF he hd hk ht E
  have hRe := congrArg Complex.re hAB
  have hC_re :
      (kDistCount k t E : ℝ) =
        (Fintype.card F : ℝ) ^ (d - 1) *
          ((∑ m : Fin d → F,
              ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
                sphereTermA e d k m t).re +
            ∑ m : Fin d → F,
              ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * sphereTermBReal d k m) := by
    have hsplit :
        (∑ m : Fin d → F,
            ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
              (sphereTermA e d k m t + sphereTermB (F := F) d k m)) =
          (∑ m : Fin d → F,
              ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) * sphereTermA e d k m t) +
            ∑ m : Fin d → F,
              ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
                (sphereTermBReal (F := F) d k m : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sphereTermB_eq_ofReal, mul_add]
    rw [hsplit] at hRe
    have hpow_re : ((Fintype.card F : ℂ) ^ (d - 1)).re = (Fintype.card F : ℝ) ^ (d - 1) := by
      norm_cast
    have hpow_im : ((Fintype.card F : ℂ) ^ (d - 1)).im = 0 := by norm_cast
    rw [Complex.natCast_re, Complex.mul_re, hpow_re, hpow_im, zero_mul, sub_zero,
      Complex.add_re] at hRe
    have hBre :
        (∑ m : Fin d → F,
            ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
              (sphereTermBReal (F := F) d k m : ℂ)).re =
          ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * sphereTermBReal d k m := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rwa [hBre] at hRe
  have hA_bound :
      -(2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * (E.card : ℝ)) ≤
        (∑ m : Fin d → F,
            ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
              sphereTermA e d k m t).re := by
    have hnorm := norm_sum_normSq_vecFourier_mul_sphereTermA_le hF he hk ht E
    have hre_le := neg_le_of_abs_le (Complex.abs_re_le_norm
      (∑ m : Fin d → F,
        ((‖vecFourier e (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) * sphereTermA e d k m t))
    linarith [hnorm, hre_le]
  have hcomb :
      (Fintype.card F : ℝ) ^ (d - 1) *
          (((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d -
              cB * (Fintype.card F : ℝ) ^ (-(k : ℤ)) * (E.card : ℝ)) -
            2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * (E.card : ℝ)) ≤
        (kDistCount k t E : ℝ) := by
    rw [hC_re]
    exact mul_le_mul_of_nonneg_left (by linarith [hcB, hA_bound]) (pow_nonneg hqpos.le _)
  have hpow1 :
      (Fintype.card F : ℝ) ^ (d - 1) * ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d) =
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by
    have hd_split : d = (d - 1) + 1 := by omega
    have hqpow : (Fintype.card F : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hqpos.ne'
    calc (Fintype.card F : ℝ) ^ (d - 1) * ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d)
        = (Fintype.card F : ℝ) ^ (d - 1) * (E.card : ℝ) ^ 2 /
            ((Fintype.card F : ℝ) ^ (d - 1) * (Fintype.card F : ℝ)) := by
          conv_lhs => rhs; rhs; rw [hd_split, pow_add, pow_one]
          rw [mul_div_assoc']
      _ = (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := mul_div_mul_left _ _ hqpow
  have hpow2 :
      (Fintype.card F : ℝ) ^ (d - 1) *
          (cB * (Fintype.card F : ℝ) ^ (-(k : ℤ)) * (E.card : ℝ)) =
        cB * (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) * (E.card : ℝ) := by
    rw [← Real.rpow_natCast (Fintype.card F : ℝ) (d - 1),
      ← Real.rpow_intCast (Fintype.card F : ℝ) (-(k : ℤ))]
    have hmul :
        (Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ ((-(k : ℤ) : ℤ) : ℝ) =
          (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) := by
      rw [← Real.rpow_add hqpos]
      congr 1
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      rw [hcast]
      push_cast
      ring
    calc (Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) *
          (cB * (Fintype.card F : ℝ) ^ ((-(k : ℤ) : ℤ) : ℝ) * (E.card : ℝ))
        = cB *
            ((Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) *
              (Fintype.card F : ℝ) ^ ((-(k : ℤ) : ℤ) : ℝ)) * (E.card : ℝ) := by ring
      _ = cB * (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) * (E.card : ℝ) := by rw [hmul]
  have hpow3 :
      (Fintype.card F : ℝ) ^ (d - 1) *
          (2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * (E.card : ℝ)) =
        2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
    rw [← Real.rpow_natCast (Fintype.card F : ℝ) (d - 1)]
    have hmul :
        (Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) *
            (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) =
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hqpos]
      congr 1
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      rw [hcast]
      ring
    calc (Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) *
          (2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2)) * (E.card : ℝ))
        = 2 * (3 : ℝ) ^ d *
            ((Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) *
              (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 1) / 2))) * (E.card : ℝ) := by ring
      _ = 2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) := by
          rw [hmul]
  rw [mul_sub, mul_sub, hpow1, hpow2, hpow3] at hcomb
  exact hcomb

/-- Explicit analytic lower bound for `kDistCount k t E` via the Section 5 decomposition:
`(kDistCount k t E : ℝ) ≥ |E| ^ 2 / |F| - 2 ^ d * |F| ^ (d - k - 1) * |E| -`
`2 * 3 ^ d * |F| ^ ((d - 1) / 2) * |E|`. -/
theorem kDistCount_ge_section5 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d) {t : F} (ht : t ≠ 0) (E : Finset (Fin d → F)) :
    (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) -
        (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) * (E.card : ℝ) -
        2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) ≤
      (kDistCount k t E : ℝ) :=
  kDistCount_ge_of_sphereTermB_bound hF he hd hk ht E ((2 : ℝ) ^ d)
    (sum_normSq_vecFourier_mul_sphereTermB_ge_section5 he hk E)

/-- Sharp explicit lower bound for `kDistCount k t E` with `d.choose k` on the $q^{d-k-1}|E|$
error term. -/
theorem kDistCount_ge_sharp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d k : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d) {t : F} (ht : t ≠ 0) (E : Finset (Fin d → F)) :
    (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) -
        (d.choose k : ℝ) * (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) * (E.card : ℝ) -
        2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) ≤
      (kDistCount k t E : ℝ) := by
  refine kDistCount_ge_of_sphereTermB_bound hF he hd hk ht E (d.choose k : ℝ) ?_
  have h := sum_normSq_vecFourier_mul_sphereTermB_ge_sharp he hk E
  rwa [zpow_neg, zpow_natCast, mul_assoc, mul_comm _ (E.card : ℝ), ← mul_assoc,
    ← div_eq_mul_inv]

/-- **Theorem  (explicit threshold form)**: for any $d \ge 2$ and $k \le d$,
letting $C = 2 \cdot 3^d + 2^d + 1$, every subset $E \subset F^d$ over an odd-characteristic
finite field $F$ with $|E| \ge C |F|^{\max\{(d+1)/2, d - k\}}$ satisfies $D_k(E) = F$. -/
theorem thm_first_star {d k : ℕ} (hd : 2 ≤ d) (hkd : k ≤ d) :
    ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ E : Finset (Fin d → F),
        (2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 1) *
            (Fintype.card F : ℝ) ^ (max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ))) ≤
          (E.card : ℝ) →
          kDistSet k (E : Set (Fin d → F)) = Set.univ := by
  intro F _ _ _ hF E hE
  set C : ℝ := 2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 1
  set γ : ℝ := max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ))
  have hCpos : 0 < C := by positivity
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card.le
  have hEpos : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hE
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast hEpos)
  rw [kDistSet_eq_univ_iff]
  intro t
  by_cases ht : t = 0
  · subst ht
    exact kDistCount_zero_pos_of_nonempty k hE_ne
  · have hcount := kDistCount_ge_section5 hF (AddChar.FiniteField.isPrimitive_stdAddChar F)
      (by omega : 1 ≤ d) hkd ht E
    have hpow_dk :
        (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) ≤ (Fintype.card F : ℝ) ^ γ /
          (Fintype.card F : ℝ) := by
      have hsplit : (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) =
          (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ)) / (Fintype.card F : ℝ) := by
        rw [← Real.rpow_sub_one hqpos.ne']
      rw [hsplit]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1 (le_max_right _ _))
        hqpos.le
    have hpow_half :
        (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ (Fintype.card F : ℝ) ^ γ /
          (Fintype.card F : ℝ) := by
      have hexp : ((d : ℝ) - 1) / 2 = (((d : ℝ) + 1) / 2) - 1 := by ring
      have hsplit : (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) =
          (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (Fintype.card F : ℝ) := by
        rw [hexp, ← Real.rpow_sub_one hqpos.ne']
      rw [hsplit]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1 (le_max_left _ _))
        hqpos.le
    have hq_dk_mul :
        (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) * (E.card : ℝ) * C ≤
          (2 : ℝ) ^ d * ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) := by
      calc (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) * (E.card : ℝ) * C
          ≤ (2 : ℝ) ^ d * ((Fintype.card F : ℝ) ^ γ / (Fintype.card F : ℝ)) *
              (E.card : ℝ) * C := by
            gcongr
        _ = (2 : ℝ) ^ d * (C * (Fintype.card F : ℝ) ^ γ) * (E.card : ℝ) /
              (Fintype.card F : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ d * (E.card : ℝ) * (E.card : ℝ) / (Fintype.card F : ℝ) := by
            gcongr
        _ = (2 : ℝ) ^ d * ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) := by ring
    have hq_half_mul :
        2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) * C ≤
          2 * (3 : ℝ) ^ d * ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) := by
      calc 2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ) * C
          ≤ 2 * (3 : ℝ) ^ d * ((Fintype.card F : ℝ) ^ γ / (Fintype.card F : ℝ)) *
              (E.card : ℝ) * C := by
            gcongr
        _ = 2 * (3 : ℝ) ^ d * (C * (Fintype.card F : ℝ) ^ γ) * (E.card : ℝ) /
              (Fintype.card F : ℝ) := by ring
        _ ≤ 2 * (3 : ℝ) ^ d * (E.card : ℝ) * (E.card : ℝ) / (Fintype.card F : ℝ) := by
            gcongr
        _ = 2 * (3 : ℝ) ^ d * ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) := by ring
    have hmul_pos : 0 < (kDistCount k t E : ℝ) * C := by
      have hpos_main : 0 < (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := by positivity
      calc (0 : ℝ) < (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) := hpos_main
        _ = (C - (2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d)) *
              ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) := by
            dsimp [C]; ring
        _ ≤ ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) -
              (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ ((d : ℝ) - (k : ℝ) - 1) * (E.card : ℝ) -
              2 * (3 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) * (E.card : ℝ)) *
              C := by
            linarith [hq_dk_mul, hq_half_mul]
        _ ≤ (kDistCount k t E : ℝ) * C := mul_le_mul_of_nonneg_right hcount hCpos.le
    have hreal_pos : (0 : ℝ) < (kDistCount k t E : ℝ) := pos_of_mul_pos_left hmul_pos hCpos.le
    exact_mod_cast hreal_pos

/-- **Theorem **: for every $d \ge 2$ and $k \le d$, the exponent
$\max\{(d+1)/2, d - k\}$ is admissible for the $k$-distance Mattila–Sjölin problem
(`IsKDistMSExponent`). -/
theorem thm_first {d k : ℕ} (hd : 2 ≤ d) (hkd : k ≤ d) :
    IsKDistMSExponent d k (max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ))) := by
  rw [isKDistMSExponent_def]
  refine ⟨lt_max_of_lt_left (by positivity), 2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 1, by positivity, ?_⟩
  intro F _ _ _ hF E hE
  exact thm_first_star hd hkd F hF E hE

/-- **Conjecture  /  (`KDistMSConjectureOdd`)**: the
odd-dimensional $k$-distance Mattila–Sjölin conjecture holds unconditionally for all odd $d \ge 2$
and $1 \le k \le d$. -/
theorem kDistMSConjectureOdd_true : KDistMSConjectureOdd := by
  rw [kDistMSConjectureOdd_def]
  exact fun _ hd _ _ _ hkd ↦ thm_first hd hkd

/-- Proper-subset non-vacuity witness for `thm_first_star`: for every $d \ge 2$ and $1 \le k \le d$,
there exist an odd prime $p$ and a proper subset $E \subsetneq (\mathrm{ZMod}\,p)^d$ satisfying
the exact size hypothesis of `thm_first_star` and hence $D_k(E) = \mathrm{ZMod}\,p$. -/
theorem thm_first_star_proper_subset_witness {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (E : Finset (Fin d → ZMod p)),
      ringChar (ZMod p) ≠ 2 ∧ E ≠ Finset.univ ∧ E.Nonempty ∧
        (2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 1) *
            (Fintype.card (ZMod p) : ℝ) ^ (max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ))) ≤
          (E.card : ℝ) ∧
        kDistSet k (E : Set (Fin d → ZMod p)) = Set.univ := by
  let M : ℕ := (2 * 3 ^ d + 2 ^ d + 2) ^ 2 + 3
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes M
  have : Fact p.Prime := ⟨hp⟩
  let E : Finset (Fin d → ZMod p) := Finset.univ.erase 0
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hne_univ : E ≠ Finset.univ := by
    intro h
    have h0 : (0 : Fin d → ZMod p) ∈ E := h ▸ Finset.mem_univ 0
    exact (Finset.mem_erase.mp h0).1 rfl
  have hcard : E.card = p ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hp_ge3 : 3 ≤ p := by omega
  have hpd_gt1 : 1 < p ^ d := by
    have hp1 : 1 < p := by omega
    exact one_lt_pow₀ hp1 (by omega : d ≠ 0)
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hthresh :
      (2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 1) *
          (Fintype.card (ZMod p) : ℝ) ^ (max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ))) ≤
        (E.card : ℝ) := by
    rw [ZMod.card, hcard, Nat.cast_sub hpd_gt1.le, Nat.cast_one]
    have hppos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hγ_le : max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ)) ≤ (d : ℝ) - 1 / 2 := by
      refine max_le ?_ ?_
      · have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
    have hsqrt_le : 2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 2 ≤ Real.sqrt p := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : ((2 * 3 ^ d + 2 ^ d + 2 : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 3) hMp
      simpa using hsq
    have hrpow_le : (p : ℝ) ^ (max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ))) ≤
        (p : ℝ) ^ ((d : ℝ) - 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le hp1 hγ_le
    have hpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ ((d : ℝ) - 1 / 2) := by
      refine Real.one_le_rpow hp1 ?_
      have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hmul_sqrt : Real.sqrt p * (p : ℝ) ^ ((d : ℝ) - 1 / 2) = (p : ℝ) ^ d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hppos, ← Real.rpow_natCast (p : ℝ) d]
      congr 1
      ring
    calc (2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 1) *
          (p : ℝ) ^ (max (((d : ℝ) + 1) / 2) ((d : ℝ) - (k : ℝ)))
        ≤ (2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 1) * (p : ℝ) ^ ((d : ℝ) - 1 / 2) := by
          gcongr
      _ ≤ (2 * (3 : ℝ) ^ d + (2 : ℝ) ^ d + 2) * (p : ℝ) ^ ((d : ℝ) - 1 / 2) - 1 := by
          linarith
      _ ≤ Real.sqrt p * (p : ℝ) ^ ((d : ℝ) - 1 / 2) - 1 := by gcongr
      _ = ((p ^ d : ℕ) : ℝ) - 1 := by rw [hmul_sqrt]; push_cast; rfl
  exact ⟨p, ⟨hp⟩, E, hchar, hne_univ, hE_ne, hthresh,
    thm_first_star hd hkd (ZMod p) hchar E hthresh⟩

end MainTheorems

/-! ### Compiled-source discrepancy disproofs for Lemma  -/

section MainLemmaErrataWitnesses

/-- Counterexample showing Lemma (i) fails without $t \neq 0$:
over $F = \mathrm{ZMod}\,p$ ($p$ odd prime), $d = 2$, $k = 1$, $t = 0$, and $E = F^2$, the
left-hand side equals $|A(0, 0)| \ge (p - 1)^2$ while the right-hand side is $C p^{3/2}$,
contradicting any uniform constant $C > 0$ independent of $q$ as $p \to \infty$. -/
theorem lemma_main_part_i_false_at_zero :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ E : Finset (Fin 2 → F),
        ‖∑ m : Fin 2 → F,
            ((‖vecFourier (stdChar F) (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
              sphereTermA (stdChar F) 2 1 m 0‖ ≤
          C * (Fintype.card F : ℝ) ^ (-(((2 : ℝ) - 1) / 2)) * (E.card : ℝ) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (Nat.ceil ((C + 3) ^ 2) + 5)
  have : Fact p.Prime := ⟨hp⟩
  let F := ZMod p
  have hp5 : 5 ≤ p := by omega
  have hF : ringChar F ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have he : (stdChar F).IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let E : Finset (Fin 2 → F) := Finset.univ
  have hfour (m : Fin 2 → F) :
      vecFourier (stdChar F) (finsetIndicator E) m = if m = 0 then 1 else 0 := by
    rw [vecFourier_def]
    have hsum :
        (∑ x : Fin 2 → F, finsetIndicator E x * (stdChar F) (-(x ⬝ᵥ m))) =
          ∑ x : Fin 2 → F, (stdChar F) (x ⬝ᵥ (-m)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [finsetIndicator_eq_one_iff.mpr (Finset.mem_univ x), one_mul, dotProduct_neg]
    rw [hsum, sum_addChar_dotProduct_eq_ite he (-m)]
    have hq0 : (Fintype.card F : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, neg_eq_zero.not.mpr hm]
  have hLHS_eq :
      ‖∑ m : Fin 2 → F,
          ((‖vecFourier (stdChar F) (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
            sphereTermA (stdChar F) 2 1 m 0‖ =
        ‖sphereTermA (stdChar F) 2 1 0 0‖ := by
    have hcoll :
        (∑ m : Fin 2 → F,
            ((‖vecFourier (stdChar F) (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
              sphereTermA (stdChar F) 2 1 m 0) =
          sphereTermA (stdChar F) 2 1 0 0 := by
      have hsingle :
          (∑ m : Fin 2 → F,
              ((‖vecFourier (stdChar F) (finsetIndicator E) m‖ ^ 2 : ℝ) : ℂ) *
                sphereTermA (stdChar F) 2 1 m 0) =
            ∑ m : Fin 2 → F, if m = 0 then sphereTermA (stdChar F) 2 1 0 0 else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hfour m]
        split_ifs with hm
        · subst hm; norm_num
        · simp
      rw [hsingle, Finset.sum_ite_eq']
      simp
    rw [hcoll]
  have hA_eval :
      sphereTermA (stdChar F) 2 1 0 0 =
        ((p - 1 : ℕ) : ℂ) * ((quadraticChar F (-1) : ℂ) * (p : ℂ) + 1) := by
    rw [sphereTermA_def, Finset.range_one, Finset.sum_singleton]
    have hfilt :
        ((Finset.univ : Finset (Finset (Fin 2))).filter fun I ↦ I.card = 2 - 0) =
          {Finset.univ} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.sub_zero]
      exact ⟨fun hI ↦ Finset.eq_univ_of_card I (by simpa using hI), fun hI ↦ hI ▸ by simp⟩
    rw [hfilt, Finset.sum_singleton]
    have hterm (s : F) :
        (stdChar F) (-(s * 0)) *
            ∏ i : Fin 2,
              ((quadraticChar F s : ℂ) * gaussSumQuad F (stdChar F) *
                (stdChar F) (-((0 : Fin 2 → F) i ^ 2 / (4 * s))) - 1) =
          (quadraticChar F s : ℂ) ^ 2 * gaussSumQuad F (stdChar F) ^ 2 -
            2 * (quadraticChar F s : ℂ) * gaussSumQuad F (stdChar F) + 1 := by
      simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul, Pi.zero_apply, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hη_sum : ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) = 0 := by
      have htot := MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one hF)
      have hzero :
          ∑ s ∈ Finset.univ.erase (0 : F), quadraticChar F s = ∑ s : F, quadraticChar F s := by
        rw [← Finset.add_sum_erase Finset.univ (quadraticChar F) (Finset.mem_univ 0)]
        simp
      have hint : ∑ s ∈ Finset.univ.erase (0 : F), quadraticChar F s = 0 := hzero.trans htot
      exact_mod_cast hint
    have hη_sq_sum :
        ∑ s ∈ Finset.univ.erase (0 : F),
            (quadraticChar F s : ℂ) ^ 2 * gaussSumQuad F (stdChar F) ^ 2 =
          ((p - 1 : ℕ) : ℂ) * ((quadraticChar F (-1) : ℂ) * (p : ℂ)) := by
      have hcongr :
          ∑ s ∈ Finset.univ.erase (0 : F),
              (quadraticChar F s : ℂ) ^ 2 * gaussSumQuad F (stdChar F) ^ 2 =
            ∑ _s ∈ Finset.univ.erase (0 : F), gaussSumQuad F (stdChar F) ^ 2 := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsq : (quadraticChar F s : ℂ) ^ 2 = 1 := by
          exact_mod_cast quadraticChar_sq_one (Finset.mem_erase.mp hs).1
        rw [hsq, one_mul]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, gaussSumQuad_sq hF he, ZMod.card]
    have hlin :
        ∑ s ∈ Finset.univ.erase (0 : F),
            2 * (quadraticChar F s : ℂ) * gaussSumQuad F (stdChar F) = 0 := by
      have hpull :
          (∑ s ∈ Finset.univ.erase (0 : F),
              2 * (quadraticChar F s : ℂ) * gaussSumQuad F (stdChar F)) =
            (2 * gaussSumQuad F (stdChar F)) *
              ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      rw [hpull, hη_sum, mul_zero]
    have hones : ∑ _s ∈ Finset.univ.erase (0 : F), (1 : ℂ) = ((p - 1 : ℕ) : ℂ) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    rw [hη_sq_sum, hlin, hones, sub_zero]
    ring
  have hLHS_ge : ((p : ℝ) - 1) ^ 2 ≤ ‖sphereTermA (stdChar F) 2 1 0 0‖ := by
    rw [hA_eval, norm_mul, Complex.norm_natCast, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hη_dich := quadraticChar_dichotomy (F := F) (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
    have hfactor : (p : ℝ) - 1 ≤ ‖(quadraticChar F (-1) : ℂ) * (p : ℂ) + 1‖ := by
      rcases hη_dich with hpos1 | hneg1
      · rw [hpos1, Int.cast_one, one_mul]
        have hval : ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [hneg1, Int.cast_neg, Int.cast_one, neg_one_mul]
        have hval : (-(p : ℂ) + 1) = (-((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by
          have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
          linarith)]
    calc ((p : ℝ) - 1) ^ 2
        = ((p : ℝ) - 1) * ((p : ℝ) - 1) := sq _
      _ ≤ ((p : ℝ) - 1) * ‖(quadraticChar F (-1) : ℂ) * (p : ℂ) + 1‖ :=
          mul_le_mul_of_nonneg_left hfactor (by
            have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
            linarith)
  have hRHS_eq :
      C * (Fintype.card F : ℝ) ^ (-(((2 : ℝ) - 1) / 2)) * (E.card : ℝ) =
        C * (p : ℝ) * Real.sqrt p := by
    have hEcard : E.card = p ^ 2 := by
      simp [E, F]
    rw [hEcard, ZMod.card]
    have hppos : (0 : ℝ) < (p : ℝ) := by positivity
    rw [show -(((2 : ℝ) - 1) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hppos.le,
      ← Real.sqrt_eq_rpow, Nat.cast_pow, sq]
    have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hppos.le
    have hsqrt_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hppos).ne'
    field_simp [hsqrt_ne]
    nlinarith [hsqp]
  have hle := hbound F hF E
  rw [hLHS_eq, hRHS_eq] at hle
  have hp_bound : C * (p : ℝ) * Real.sqrt p < ((p : ℝ) - 1) ^ 2 := by
    have hCsqrt : C + 3 ≤ Real.sqrt p := by
      refine Real.le_sqrt_of_sq_le ?_
      have hceil : (C + 3) ^ 2 ≤ (Nat.ceil ((C + 3) ^ 2) : ℝ) := Nat.le_ceil _
      have hnp : (Nat.ceil ((C + 3) ^ 2) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 5) hMp
      exact hceil.trans hnp
    have h2sqrt : 2 < Real.sqrt p := by
      refine (Real.lt_sqrt_of_sq_lt ?_)
      exact_mod_cast (by omega : 2 ^ 2 < p)
    have hppos : (0 : ℝ) < p := by positivity
    have hsqp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hppos.le
    have h1 : C * Real.sqrt p < (p : ℝ) - 2 := by nlinarith [hCsqrt, h2sqrt, hsqp]
    have h2 : C * (p : ℝ) * Real.sqrt p < (p : ℝ) * ((p : ℝ) - 2) := by
      calc C * (p : ℝ) * Real.sqrt p
          = (p : ℝ) * (C * Real.sqrt p) := by ring
        _ < (p : ℝ) * ((p : ℝ) - 2) := mul_lt_mul_of_pos_left h1 hppos
    nlinarith
  linarith [hLHS_ge, hle, hp_bound]

/-- Counterexample showing Lemma (ii) fails as stated without
retaining a $d$-dependent combinatorial constant on the negative $q^{-k}|E|$ term: over
$F = \mathrm{ZMod}\,3$, $d = 5$, $k = 3$, the Hamming ball
$E = \{x \in F^5 : \mathcal{Z}(x) \ge 4\}$ has $|E| = 11$ and
$\sum_m \|\widehat{E}(m)\|^2 B(m) = 0$ while $3^{-5} \cdot 11^2 - 3^{-3} \cdot 11 = 22/243 > 0$. -/
theorem lemma_main_part_ii_false_small_q :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ∀ E : Finset (Fin 5 → F),
          c * ((Fintype.card F : ℝ) ^ (-(5 : ℤ)) * (E.card : ℝ) ^ 2 -
            (Fintype.card F : ℝ) ^ (-(3 : ℤ)) * (E.card : ℝ)) ≤
            ∑ m : Fin 5 → F,
              ‖vecFourier (stdChar F) (finsetIndicator E) m‖ ^ 2 * sphereTermBReal 5 3 m := by
  rintro ⟨c, hc, hbound⟩
  let F := ZMod 3
  have hF : ringChar F ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  let E : Finset (Fin 5 → F) := Finset.univ.filter fun x ↦ 4 ≤ zeroCount x
  have hE_card : E.card = 11 := by
    have hpart : E = coordZeroSlice (F := F) 5 4 ∪ coordZeroSlice (F := F) 5 5 := by
      ext x
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        mem_coordZeroSlice_iff]
      have hle := zeroCount_le x
      omega
    rw [hpart, Finset.card_union_of_disjoint (disjoint_coordZeroSlice (by omega : 4 ≠ 5)),
      card_coordZeroSlice (by omega : 4 ≤ 5), card_coordZeroSlice (by omega : 5 ≤ 5), ZMod.card]
    norm_num
  have hfilt_empty : ((E ×ˢ E).filter fun p ↦ zeroCount (p.1 - p.2) < 3) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hlt⟩
    dsimp only at hx hy hlt
    rw [Finset.mem_filter] at hx hy
    let Ax := (Finset.univ : Finset (Fin 5)).filter fun i ↦ x i ≠ 0
    let Ay := (Finset.univ : Finset (Fin 5)).filter fun i ↦ y i ≠ 0
    have hAx : Ax.card ≤ 1 := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun i ↦ x i = 0)
      rw [← zeroCount_def, Finset.card_univ, Fintype.card_fin] at hsplit
      have hAx' : Ax = (Finset.univ : Finset (Fin 5)).filter fun i ↦ ¬x i = 0 := rfl
      rw [hAx']
      omega
    have hAy : Ay.card ≤ 1 := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun i ↦ y i = 0)
      rw [← zeroCount_def, Finset.card_univ, Fintype.card_fin] at hsplit
      have hAy' : Ay = (Finset.univ : Finset (Fin 5)).filter fun i ↦ ¬y i = 0 := rfl
      rw [hAy']
      omega
    have hsub :
        ((Finset.univ : Finset (Fin 5)).filter fun i ↦ (x - y) i ≠ 0) ⊆ Ax ∪ Ay := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_union]
      by_contra hnot
      simp only [Ax, Ay, not_or, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      apply hi
      simp [hnot.1, hnot.2]
    have hsub_card := (Finset.card_le_card hsub).trans (Finset.card_union_le Ax Ay)
    have hsplit_xy := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5))) (p := fun i ↦ (x - y) i = 0)
    rw [← zeroCount_def, Finset.card_univ, Fintype.card_fin] at hsplit_xy
    have hdiff' :
        ((Finset.univ : Finset (Fin 5)).filter fun i ↦ ¬(x - y) i = 0) =
          (Finset.univ : Finset (Fin 5)).filter fun i ↦ (x - y) i ≠ 0 := rfl
    rw [hdiff'] at hsplit_xy
    omega
  have hLHS0 :
      ∑ m : Fin 5 → F,
          ‖vecFourier (stdChar F) (finsetIndicator E) m‖ ^ 2 * sphereTermBReal 5 3 m = 0 := by
    rw [sum_normSq_vecFourier_mul_sphereTermB_eq (AddChar.FiniteField.isPrimitive_stdAddChar F)
      (by omega : 3 ≤ 5) E, hfilt_empty, Finset.card_empty, Nat.cast_zero, zero_div]
  have hineq := hbound F hF E
  rw [hLHS0, hE_card, ZMod.card] at hineq
  norm_num at hineq
  nlinarith

end MainLemmaErrataWitnesses

end Papers.arxiv_2601_00529

end
