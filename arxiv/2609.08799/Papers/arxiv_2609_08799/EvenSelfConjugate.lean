module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2609_08799.SelfConjugateFamilies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Family 5 and Summary Discussion for Self-Conjugate CMPs of Powers of `m`

This file formalizes Lemmas 5.6, 5.8, Corollaries 5.7, 5.9, 5.10, and Discussion 5.11 of Dietz,
Flowers, and Lockard (2026), *A study of m-ary partitions whose conjugates are q-ary*
(`arXiv:2609.08799`), constructing the `m / 2`-member Family 5 partitioning `m ^ (2m)` for even `m`
and establishing the summary properties, `(R^k, M^k)` capping operation, and exponent-parity
characterization.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.family5Core`,
  `Papers.arxiv_2609_08799.ConjAryPartition.lemma56_selfConj`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor57_even_selfConj_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.family5Ops`,
  `Papers.arxiv_2609_08799.ConjAryPartition.lemma58_selfConj`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor59_even_selfConj_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor510_even_selfConj_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor510_injective`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor510_card`: capped even-`m` families partitioning
  `m ^ (2m)` with exact count `m / 2` (Lemmas 5.6, 5.8, Corollaries 5.7, 5.9, 5.10).
- `Papers.arxiv_2609_08799.ConjAryPartition.summary_families_nonSquare`,
  `Papers.arxiv_2609_08799.ConjAryPartition.selfConj_cap_R_M`,
  `Papers.arxiv_2609_08799.ConjAryPartition.exists_selfConj_of_even_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.even_base_exists_nonSquare_selfConj_of_odd_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.even_base_family_exponents`,
  `Papers.arxiv_2609_08799.ConjAryPartition.odd_base_families_even_exponents`: summary
  properties, capping by `R^k` and `M^k`, and exponent parity (Discussion 5.11).

## Source correspondence

- Lemma 5.6 & Corollary 5.7 (lines 915–933): `family5Core`, `lemma56_selfConj`,
  `cor57_even_selfConj_pow`.
- Lemma 5.8, Corollary 5.9, Corollary 5.10 (lines 937–963): `family5Ops`, `lemma58_selfConj`,
  `cor59_even_selfConj_pow`, `cor510_even_selfConj_pow`, `cor510_injective`, `cor510_card`.
- Discussion 5.11 (`\label{summarylist}`, lines 966–991): `summary_families_nonSquare`,
  `selfConj_cap_R_M`, `exists_selfConj_of_even_pow`,
  `even_base_exists_nonSquare_selfConj_of_odd_pow`, `even_base_family_exponents`,
  `odd_base_families_even_exponents`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section LocalHelpers

private lemma count_M_replicate_R' (t : ℕ) : (List.replicate t RMOp.R).count .M = 0 := by
  rw [List.count_replicate]; rfl

private lemma count_M_replicate_M' (s : ℕ) : (List.replicate s RMOp.M).count .M = s := by
  rw [List.count_replicate]; rfl

end LocalHelpers

section FamilyFive

/-- Capped core sequence `M^2 R (M R^2 M R M^2 R)^r M R^2`. -/
def family5Core (r : ℕ) : List RMOp :=
  [.M, .M, .R] ++ family4Pow r ++ [.M, .R, .R]

@[simp]
theorem family5Core_count_M (r : ℕ) : (family5Core r).count .M = 4 * r + 3 := by
  simp only [family5Core, List.count_append, family4Pow_count_M,
    show ([RMOp.M, .M, .R] : List RMOp).count .M = 2 by rfl,
    show ([RMOp.M, .R, .R] : List RMOp).count .M = 1 by rfl]
  omega

@[simp]
theorem family5Core_count_R (r : ℕ) : (family5Core r).count .R = 4 * r + 3 := by
  simp only [family5Core, List.count_append, family4Pow_count_R,
    show ([RMOp.M, .M, .R] : List RMOp).count .R = 1 by rfl,
    show ([RMOp.M, .R, .R] : List RMOp).count .R = 2 by rfl]
  omega

theorem family5Core_reverse_swap (r : ℕ) :
    (family5Core r).reverse.map RMOp.swap = family5Core r := by
  rw [family5Core, List.reverse_append, List.reverse_append, List.map_append, List.map_append,
    family4Pow_reverse_swap]
  rfl

private lemma eval_charPoly_family5Core (m : ℤ) (r : ℕ) :
    MvPolynomial.eval ![m, m] (charPoly (family5Core r)) =
      2 * ((r : ℤ) + 1) * m ^ (4 * r + 3) + m ^ (4 * r + 2) -
        2 * ((r : ℤ) + 1) * m ^ (4 * r + 1) := by
  have hwrap : family5Core r =
      [RMOp.M] ++ ([RMOp.M] ++ ([RMOp.R] ++ family4Pow r ++ [RMOp.M]) ++ [RMOp.R]) ++
        [RMOp.R] := by
    simp [family5Core, List.append_assoc]
  obtain ⟨hRS, hM1, hR1⟩ := charPoly_RS (family4Pow r)
  obtain ⟨hMJ1, hM2, hR2⟩ := charPoly_MJ ([RMOp.R] ++ family4Pow r ++ [RMOp.M])
  obtain ⟨hMJ2, _, _⟩ :=
    charPoly_MJ ([RMOp.M] ++ ([RMOp.R] ++ family4Pow r ++ [RMOp.M]) ++ [RMOp.R])
  rw [hwrap, hMJ2, hM2, hR2, hMJ1, hM1, hR1, hRS, family4Pow_count_M, family4Pow_count_R]
  simp only [map_add, map_sub, map_mul, map_pow, eval_mVar, eval_qVar]
  rw [eval_charPoly_family4Pow]
  rcases eq_or_ne r 0 with rfl | hr
  · simp; ring
  · simp only [hr, ↓reduceIte]
    have ha1 : m * m * m ^ (4 * r + 1) = m ^ (4 * r + 3) := by
      rw [show 4 * r + 3 = (4 * r + 1) + 2 by omega, pow_add]; ring
    have ha2 : m * m * m ^ (4 * r) = m ^ (4 * r + 2) := by
      rw [show 4 * r + 2 = (4 * r) + 2 by omega, pow_add]; ring
    have ha3 : m * m * m ^ (4 * r - 1) = m ^ (4 * r + 1) := by
      rw [show 4 * r + 1 = (4 * r - 1) + 2 by omega, pow_add]; ring
    have h4r3 : 4 * r + 1 + 1 + 1 = 4 * r + 3 := by omega
    have h4r2 : 4 * r + 1 + 1 = 4 * r + 2 := by omega
    rw [h4r3, h4r2]
    calc
      m ^ (4 * r + 3) - m ^ (4 * r + 2) + (m ^ (4 * r + 3) - m ^ (4 * r + 2)) +
          (m ^ (4 * r + 2) - m ^ (4 * r + 1) + (m ^ (4 * r + 2) - m ^ (4 * r + 1)) +
          m * m * (2 * (r : ℤ) * m ^ (4 * r + 1) + m ^ (4 * r) - 2 * (r : ℤ) * m ^ (4 * r - 1)))
          = 2 * m ^ (4 * r + 3) - 2 * m ^ (4 * r + 1) +
            2 * (r : ℤ) * (m * m * m ^ (4 * r + 1)) + m * m * m ^ (4 * r) -
            2 * (r : ℤ) * (m * m * m ^ (4 * r - 1)) := by ring
      _ = 2 * ((r : ℤ) + 1) * m ^ (4 * r + 3) + m ^ (4 * r + 2) -
          2 * ((r : ℤ) + 1) * m ^ (4 * r + 1) := by
          rw [ha1, ha2, ha3]; ring

private lemma even_alt_pow_eq {h : ℕ} (hh : 1 ≤ h) :
    2 * h * (h + h) ^ (4 * h - 1) + (h + h) ^ (4 * h - 2) - 2 * h * (h + h) ^ (4 * h - 3) =
      (h + h) ^ (2 * (h + h)) := by
  have hm_pow : (h + h) ^ (4 * h - 1) = (h + h) ^ 2 * (h + h) ^ (4 * h - 3) := by
    rw [← pow_add]; congr 1; omega
  have hm_pow2 : (h + h) ^ (4 * h - 2) = (h + h) * (h + h) ^ (4 * h - 3) := by
    have hexp : 4 * h - 2 = (4 * h - 3) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
  have hsub : 2 * h * (h + h) ^ (4 * h - 3) ≤
      2 * h * (h + h) ^ (4 * h - 1) + (h + h) ^ (4 * h - 2) := by
    rw [hm_pow]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))
      (Nat.le_add_right _ _)
  have hZ : ((2 * h * (h + h) ^ (4 * h - 1) + (h + h) ^ (4 * h - 2) -
      2 * h * (h + h) ^ (4 * h - 3) : ℕ) : ℤ) = (((h + h) ^ (2 * (h + h)) : ℕ) : ℤ) := by
    push_cast [hsub]
    have hex1 : (h + h : ℤ) ^ (4 * h - 1 + 1) = (h + h : ℤ) ^ (2 * (h + h)) := by congr 1; omega
    have hmulZ : (2 * (h : ℤ)) * (h + h : ℤ) ^ (4 * h - 1) =
        (h + h : ℤ) * (h + h : ℤ) ^ (4 * h - 1) := by ring
    have hmul2 : (h + h : ℤ) * (h + h : ℤ) ^ (4 * h - 1) = (h + h : ℤ) ^ (4 * h - 1 + 1) :=
      (by rw [pow_succ, mul_comm] : (h + h : ℤ) ^ (4 * h - 1 + 1) = _).symm
    have hsub1 : (h + h : ℤ) ^ (4 * h - 2) = (h + h : ℤ) * (h + h : ℤ) ^ (4 * h - 3) := by
      exact_mod_cast hm_pow2
    linarith [hex1, hmulZ, hmul2, hsub1]
  exact Int.ofNat.inj hZ

/-- Lemma 5.6: for `m ≥ 2` and `k ≥ 1`, `M^2 R (M R^2 M R M^2 R)^(k - 1) M R^2` has `4k - 1`
operations each of `M` and `R` and generates a self-conjugate CMP of
`2k m^(4k - 1) + m^(4k - 2) - 2k m^(4k - 3)`. -/
theorem lemma56_selfConj {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let ops := family5Core (k - 1)
    let μ := applyRM hm hm ops (trivial m m)
    ops.count .M = 4 * k - 1 ∧ ops.count .R = 4 * k - 1 ∧
      μ = μ.conjugate ∧
      μ.size = 2 * k * m ^ (4 * k - 1) + m ^ (4 * k - 2) - 2 * k * m ^ (4 * k - 3) := by
  dsimp only
  have hcM : (family5Core (k - 1)).count .M = 4 * k - 1 := by rw [family5Core_count_M]; omega
  have hcR : (family5Core (k - 1)).count .R = 4 * k - 1 := by rw [family5Core_count_R]; omega
  have hconj := eq_conjugate_of_reverse_map_swap hm (family5Core_reverse_swap (k - 1))
  have hev := eval_charPoly hm hm (family5Core (k - 1))
  rw [eval_charPoly_family5Core] at hev
  have h4k1 : 4 * (k - 1) + 3 = 4 * k - 1 := by omega
  have h4k2 : 4 * (k - 1) + 2 = 4 * k - 2 := by omega
  have h4k3 : 4 * (k - 1) + 1 = 4 * k - 3 := by omega
  rw [h4k1, h4k2, h4k3] at hev
  have hpow_le : m ^ (4 * k - 3) ≤ m ^ (4 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub_le : 2 * k * m ^ (4 * k - 3) ≤ 2 * k * m ^ (4 * k - 1) + m ^ (4 * k - 2) :=
    le_trans (Nat.mul_le_mul_left _ hpow_le) (Nat.le_add_right _ _)
  have hZ : ((applyRM hm hm (family5Core (k - 1)) (trivial m m)).size : ℤ) =
      ((2 * k * m ^ (4 * k - 1) + m ^ (4 * k - 2) - 2 * k * m ^ (4 * k - 3) : ℕ) : ℤ) := by
    rw [← hev]; push_cast [hsub_le, hk]; ring
  exact ⟨hcM, hcR, hconj, Int.ofNat.inj hZ⟩

/-- Corollary 5.7: if `m ≥ 2` is even, `M^2 R (M R^2 M R M^2 R)^((m - 2) / 2) M R^2 (1)_m` is a
non-square self-conjugate CMP of `m ^ (2 * m)`. -/
theorem cor57_even_selfConj_pow {m : ℕ} (hm : 2 ≤ m) (hme : Even m) :
    let μ := applyRM hm hm (family5Core ((m - 2) / 2)) (trivial m m)
    μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (2 * m) := by
  obtain ⟨h, rfl⟩ := hme
  have hh : 1 ≤ h := by omega
  have h56 := lemma56_selfConj (m := h + h) (k := h) hm hh
  have heq : (h + h - 2) / 2 = h - 1 := by omega
  have hns : ¬ IsSquareCMP hm (applyRM hm hm (family5Core ((h + h - 2) / 2))
      (trivial (h + h) (h + h))) :=
    not_isSquareCMP_of_head?_eq_M hm (by simp [family5Core])
  rw [heq] at hns
  rw [heq]
  exact ⟨h56.2.2.1, hns, h56.2.2.2.trans (even_alt_pow_eq hh)⟩

private def m2r2Pow : ℕ → List RMOp
  | 0 => []
  | ℓ + 1 => [.M, .M, .R, .R] ++ m2r2Pow ℓ

private lemma m2r2Pow_add (a b : ℕ) : m2r2Pow (a + b) = m2r2Pow a ++ m2r2Pow b := by
  induction a with
  | zero => simp [m2r2Pow]
  | succ a ih => simp [Nat.succ_add, m2r2Pow, ih]

private lemma m2r2Pow_succ_right (ℓ : ℕ) :
    m2r2Pow (ℓ + 1) = m2r2Pow ℓ ++ [.M, .M, .R, .R] := by
  rw [m2r2Pow_add]; simp [m2r2Pow]

private lemma m2r2Pow_count_M (ℓ : ℕ) : (m2r2Pow ℓ).count .M = 2 * ℓ := by
  induction ℓ with
  | zero => simp [m2r2Pow]
  | succ ℓ ih =>
    rw [m2r2Pow, List.count_append, ih, show ([RMOp.M, .M, .R, .R] : List RMOp).count .M = 2 by rfl]
    omega

private lemma m2r2Pow_count_R (ℓ : ℕ) : (m2r2Pow ℓ).count .R = 2 * ℓ := by
  induction ℓ with
  | zero => simp [m2r2Pow]
  | succ ℓ ih =>
    rw [m2r2Pow, List.count_append, ih, show ([RMOp.M, .M, .R, .R] : List RMOp).count .R = 2 by rfl]
    omega

private lemma m2r2Pow_reverse_swap (ℓ : ℕ) :
    (m2r2Pow ℓ).reverse.map RMOp.swap = m2r2Pow ℓ := by
  induction ℓ with
  | zero => simp [m2r2Pow]
  | succ ℓ ih =>
    conv_lhs => rw [m2r2Pow]
    rw [List.reverse_append, List.map_append, ih, m2r2Pow_succ_right]
    rfl

/-- Full Family 5 operator sequence
`(M^2 R^2)^ℓ M^2 R (M R^2 M R M^2 R)^k M R^2 (M^2 R^2)^ℓ`. -/
def family5Ops (k ℓ : ℕ) : List RMOp :=
  m2r2Pow ℓ ++ family5Core k ++ m2r2Pow ℓ

@[simp]
theorem family5Ops_count_M (k ℓ : ℕ) : (family5Ops k ℓ).count .M = 4 * (k + ℓ + 1) - 1 := by
  simp only [family5Ops, List.count_append, m2r2Pow_count_M, family5Core_count_M]
  omega

@[simp]
theorem family5Ops_count_R (k ℓ : ℕ) : (family5Ops k ℓ).count .R = 4 * (k + ℓ + 1) - 1 := by
  simp only [family5Ops, List.count_append, m2r2Pow_count_R, family5Core_count_R]
  omega

theorem family5Ops_reverse_swap (k ℓ : ℕ) :
    (family5Ops k ℓ).reverse.map RMOp.swap = family5Ops k ℓ := by
  rw [family5Ops, List.reverse_append, List.reverse_append, List.map_append, List.map_append,
    m2r2Pow_reverse_swap, family5Core_reverse_swap, List.append_assoc]

private lemma eval_charPoly_m2r2_cap (m : ℤ) (ops : List RMOp) (heq : ops.count .M = ops.count .R) :
    MvPolynomial.eval ![m, m] (charPoly ([RMOp.M, .M, .R, .R] ++ ops ++ [.M, .M, .R, .R])) =
      m ^ 4 * MvPolynomial.eval ![m, m] (charPoly ops) +
        2 * (m ^ (ops.count .M + 4) - m ^ (ops.count .M + 2)) := by
  have hwrap : [RMOp.M, .M, .R, .R] ++ ops ++ [RMOp.M, .M, .R, .R] =
      [RMOp.M] ++ ([RMOp.M] ++ ([RMOp.R] ++ ([RMOp.R] ++ ops ++ [RMOp.M]) ++ [RMOp.M]) ++
        [RMOp.R]) ++ [RMOp.R] := by
    simp [List.append_assoc]
  obtain ⟨hRS1, hM1, hR1⟩ := charPoly_RS ops
  obtain ⟨hRS2, hM2, hR2⟩ := charPoly_RS ([RMOp.R] ++ ops ++ [RMOp.M])
  obtain ⟨hMJ1, hM3, hR3⟩ := charPoly_MJ ([RMOp.R] ++ ([RMOp.R] ++ ops ++ [RMOp.M]) ++ [RMOp.M])
  obtain ⟨hMJ2, _, _⟩ :=
    charPoly_MJ ([RMOp.M] ++ ([RMOp.R] ++ ([RMOp.R] ++ ops ++ [RMOp.M]) ++ [RMOp.M]) ++ [RMOp.R])
  rw [hwrap, hMJ2, hM3, hR3, hMJ1, hM2, hR2, hRS2, hM1, hR1, hRS1, ← heq]
  simp only [map_add, map_sub, map_mul, map_pow, eval_mVar, eval_qVar]
  ring

private lemma family5Ops_succ_wrap (k ℓ : ℕ) :
    family5Ops k (ℓ + 1) = [RMOp.M, .M, .R, .R] ++ family5Ops k ℓ ++ [.M, .M, .R, .R] := by
  have h1 : m2r2Pow (ℓ + 1) = [.M, .M, .R, .R] ++ m2r2Pow ℓ := rfl
  have h2 : m2r2Pow (ℓ + 1) = m2r2Pow ℓ ++ [.M, .M, .R, .R] := m2r2Pow_succ_right ℓ
  rw [family5Ops]
  conv_lhs => rhs; rw [h2]
  conv_lhs => lhs; rw [h1]
  simp [family5Ops, List.append_assoc]

private lemma eval_charPoly_family5Ops (m : ℤ) (k ℓ : ℕ) :
    MvPolynomial.eval ![m, m] (charPoly (family5Ops k ℓ)) =
      2 * ((k : ℤ) + 1 + ℓ) * m ^ (4 * (k + 1 + ℓ) - 1) +
        m ^ (4 * (k + 1 + ℓ) - 2) -
        2 * ((k : ℤ) + 1 + ℓ) * m ^ (4 * (k + 1 + ℓ) - 3) := by
  induction ℓ with
  | zero =>
    have h1 : 4 * (k + 1 + 0) - 1 = 4 * k + 3 := by omega
    have h2 : 4 * (k + 1 + 0) - 2 = 4 * k + 2 := by omega
    have h3 : 4 * (k + 1 + 0) - 3 = 4 * k + 1 := by omega
    rw [h1, h2, h3]
    simpa [family5Ops, m2r2Pow] using eval_charPoly_family5Core m k
  | succ ℓ ih =>
    rw [family5Ops_succ_wrap, eval_charPoly_m2r2_cap m (family5Ops k ℓ) (by simp), ih,
      family5Ops_count_M]
    have ha1 : m ^ 4 * m ^ (4 * (k + 1 + ℓ) - 1) = m ^ (4 * (k + 1 + (ℓ + 1)) - 1) := by
      rw [← pow_add]; congr 1; omega
    have ha2 : m ^ 4 * m ^ (4 * (k + 1 + ℓ) - 2) = m ^ (4 * (k + 1 + (ℓ + 1)) - 2) := by
      rw [← pow_add]; congr 1; omega
    have ha3 : m ^ 4 * m ^ (4 * (k + 1 + ℓ) - 3) = m ^ (4 * (k + 1 + (ℓ + 1)) - 3) := by
      rw [← pow_add]; congr 1; omega
    have ha4 : 4 * (k + ℓ + 1) - 1 + 4 = 4 * (k + 1 + (ℓ + 1)) - 1 := by omega
    have ha5 : 4 * (k + ℓ + 1) - 1 + 2 = 4 * (k + 1 + (ℓ + 1)) - 3 := by omega
    rw [ha4, ha5]
    push_cast
    calc
      m ^ 4 * (2 * ((k : ℤ) + 1 + ℓ) * m ^ (4 * (k + 1 + ℓ) - 1) +
            m ^ (4 * (k + 1 + ℓ) - 2) -
            2 * ((k : ℤ) + 1 + ℓ) * m ^ (4 * (k + 1 + ℓ) - 3)) +
          2 * (m ^ (4 * (k + 1 + (ℓ + 1)) - 1) - m ^ (4 * (k + 1 + (ℓ + 1)) - 3))
          = 2 * ((k : ℤ) + 1 + ℓ) * (m ^ 4 * m ^ (4 * (k + 1 + ℓ) - 1)) +
            m ^ 4 * m ^ (4 * (k + 1 + ℓ) - 2) -
            2 * ((k : ℤ) + 1 + ℓ) * (m ^ 4 * m ^ (4 * (k + 1 + ℓ) - 3)) +
            2 * m ^ (4 * (k + 1 + (ℓ + 1)) - 1) -
            2 * m ^ (4 * (k + 1 + (ℓ + 1)) - 3) := by ring
      _ = 2 * ((k : ℤ) + 1 + ((ℓ : ℤ) + 1)) * m ^ (4 * (k + 1 + (ℓ + 1)) - 1) +
          m ^ (4 * (k + 1 + (ℓ + 1)) - 2) -
          2 * ((k : ℤ) + 1 + ((ℓ : ℤ) + 1)) * m ^ (4 * (k + 1 + (ℓ + 1)) - 3) := by
          rw [ha1, ha2, ha3]; ring

/-- Lemma 5.8: for `m ≥ 2`, `ℓ ≥ 0`, and `k ≥ 1`,
`(M^2 R^2)^ℓ M^2 R (M R^2 M R M^2 R)^(k - 1) M R^2 (M^2 R^2)^ℓ` has `4(k + ℓ) - 1` operations
each of `M` and `R` and generates a self-conjugate CMP of
`2(k + ℓ) m^(4(k + ℓ) - 1) + m^(4(k + ℓ) - 2) - 2(k + ℓ) m^(4(k + ℓ) - 3)`. -/
theorem lemma58_selfConj {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (ℓ : ℕ) :
    let ops := family5Ops (k - 1) ℓ
    let μ := applyRM hm hm ops (trivial m m)
    ops.count .M = 4 * (k + ℓ) - 1 ∧ ops.count .R = 4 * (k + ℓ) - 1 ∧
      μ = μ.conjugate ∧
      μ.size = 2 * (k + ℓ) * m ^ (4 * (k + ℓ) - 1) + m ^ (4 * (k + ℓ) - 2) -
        2 * (k + ℓ) * m ^ (4 * (k + ℓ) - 3) := by
  dsimp only
  have hcM : (family5Ops (k - 1) ℓ).count .M = 4 * (k + ℓ) - 1 := by
    rw [family5Ops_count_M]; congr 2; omega
  have hcR : (family5Ops (k - 1) ℓ).count .R = 4 * (k + ℓ) - 1 := by
    rw [family5Ops_count_R]; congr 2; omega
  have hconj := eq_conjugate_of_reverse_map_swap hm (family5Ops_reverse_swap (k - 1) ℓ)
  have hev := eval_charPoly hm hm (family5Ops (k - 1) ℓ)
  rw [eval_charPoly_family5Ops] at hev
  have hk1 : k - 1 + 1 + ℓ = k + ℓ := by omega
  rw [hk1] at hev
  have hpow_le : m ^ (4 * (k + ℓ) - 3) ≤ m ^ (4 * (k + ℓ) - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsub_le : 2 * (k + ℓ) * m ^ (4 * (k + ℓ) - 3) ≤
      2 * (k + ℓ) * m ^ (4 * (k + ℓ) - 1) + m ^ (4 * (k + ℓ) - 2) :=
    le_trans (Nat.mul_le_mul_left _ hpow_le) (Nat.le_add_right _ _)
  have hZ : ((applyRM hm hm (family5Ops (k - 1) ℓ) (trivial m m)).size : ℤ) =
      ((2 * (k + ℓ) * m ^ (4 * (k + ℓ) - 1) + m ^ (4 * (k + ℓ) - 2) -
        2 * (k + ℓ) * m ^ (4 * (k + ℓ) - 3) : ℕ) : ℤ) := by
    rw [← hev]; push_cast [hsub_le, hk]; ring
  exact ⟨hcM, hcR, hconj, Int.ofNat.inj hZ⟩

/-- Corollary 5.10 (membership): for even `m ≥ 2` and `k + ℓ = (m - 2) / 2`, `family5Ops k ℓ`
generates a non-square self-conjugate CMP of `m ^ (2 * m)`. -/
theorem cor510_even_selfConj_pow {m k ℓ : ℕ} (hm : 2 ≤ m) (hme : Even m)
    (hsum : k + ℓ = (m - 2) / 2) :
    let μ := applyRM hm hm (family5Ops k ℓ) (trivial m m)
    μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (2 * m) := by
  obtain ⟨h, rfl⟩ := hme
  have hh : 1 ≤ h := by omega
  have hsum' : (k + 1) + ℓ = h := by omega
  have h58 := lemma58_selfConj (m := h + h) (k := k + 1) hm (by omega) ℓ
  simp only [Nat.add_sub_cancel, hsum'] at h58
  have hns : ¬ IsSquareCMP hm (applyRM hm hm (family5Ops k ℓ) (trivial (h + h) (h + h))) := by
    apply not_isSquareCMP_of_head?_eq_M hm
    cases ℓ with
    | zero => simp [family5Ops, m2r2Pow, family5Core]
    | succ ℓ => simp [family5Ops, m2r2Pow]
  exact ⟨h58.2.2.1, hns, h58.2.2.2.trans (even_alt_pow_eq hh)⟩

/-- Corollary 5.9: if `m ≥ 2` is even,
`(M^2 R^2)^((m - 2) / 2) M^2 R M R^2 (M^2 R^2)^((m - 2) / 2) (1)_m` is a non-square
self-conjugate CMP of `m ^ (2 * m)`. -/
theorem cor59_even_selfConj_pow {m : ℕ} (hm : 2 ≤ m) (hme : Even m) :
    let μ := applyRM hm hm (family5Ops 0 ((m - 2) / 2)) (trivial m m)
    μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (2 * m) :=
  cor510_even_selfConj_pow hm hme (zero_add _)

private lemma family5Ops_eq_iff {k₁ ℓ₁ k₂ ℓ₂ : ℕ}
    (h : family5Ops k₁ ℓ₁ = family5Ops k₂ ℓ₂) : k₁ = k₂ ∧ ℓ₁ = ℓ₂ := by
  have hl_eq : ∀ {a₁ a₂ b₁ b₂ : ℕ}, family5Ops b₁ a₁ = family5Ops b₂ a₂ → a₁ = a₂ := by
    intro a₁
    induction a₁ with
    | zero =>
      intro a₂ b₁ b₂ heq
      cases a₂ with
      | zero => rfl
      | succ a₂ =>
        exfalso
        rw [family5Ops, family5Ops, m2r2Pow, m2r2Pow, family5Core, family5Core] at heq
        have hdrop := congrArg (List.drop 3) heq
        cases b₁ with
        | zero => rw [family4Pow_zero] at hdrop; simp at hdrop
        | succ b₁ => rw [family4Pow_succ, word54_def] at hdrop; simp at hdrop
    | succ a₁ ih =>
      intro a₂ b₁ b₂ heq
      cases a₂ with
      | zero =>
        exfalso
        rw [family5Ops, family5Ops, m2r2Pow, m2r2Pow, family5Core, family5Core] at heq
        have hdrop := congrArg (List.drop 3) heq
        cases b₂ with
        | zero => rw [family4Pow_zero] at hdrop; simp at hdrop
        | succ b₂ => rw [family4Pow_succ, word54_def] at hdrop; simp at hdrop
      | succ a₂ =>
        rw [family5Ops_succ_wrap b₁ a₁, family5Ops_succ_wrap b₂ a₂] at heq
        have hstep : [RMOp.M, .M, .R, .R] ++ (family5Ops b₁ a₁ ++ [.M, .M, .R, .R]) =
            [RMOp.M, .M, .R, .R] ++ (family5Ops b₂ a₂ ++ [.M, .M, .R, .R]) := by
          simpa [List.append_assoc] using heq
        have h1 := List.append_cancel_left hstep
        exact congrArg Nat.succ (ih (List.append_cancel_right h1))
  have hℓ_eq : ℓ₁ = ℓ₂ := hl_eq h
  subst hℓ_eq
  have hcnt := congrArg (List.count RMOp.M) h
  simp only [family5Ops_count_M] at hcnt
  exact ⟨by omega, rfl⟩

/-- Corollary 5.10 (distinctness): the `m / 2` pairs `(k, (m - 2) / 2 - k)` yield distinct
self-conjugate CMPs of `m ^ (2 * m)`. -/
theorem cor510_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (fun k : Fin (m / 2) ↦
      applyRM hm hm (family5Ops k.1 ((m - 2) / 2 - k.1)) (trivial m m)) := by
  intro k₁ k₂ h
  have hseq := applyRM_trivial_inj hm hm h
  exact Fin.ext (family5Ops_eq_iff hseq).1

/-- Corollary 5.10 (exact count): for even `m ≥ 2`, there are exactly `m / 2` distinct
self-conjugate CMPs of `m ^ (2 * m)` in Family 5. -/
theorem cor510_card {m : ℕ} (hm : 2 ≤ m) (hme : Even m) :
    Nat.card { μ : ConjAryPartition m m //
      ∃ k ℓ : ℕ, k + ℓ = (m - 2) / 2 ∧ μ = applyRM hm hm (family5Ops k ℓ) (trivial m m) } =
      m / 2 := by
  let f : Fin (m / 2) → { μ : ConjAryPartition m m //
      ∃ k ℓ : ℕ, k + ℓ = (m - 2) / 2 ∧ μ = applyRM hm hm (family5Ops k ℓ) (trivial m m) } :=
    fun k ↦ ⟨applyRM hm hm (family5Ops k.1 ((m - 2) / 2 - k.1)) (trivial m m),
      k.1, (m - 2) / 2 - k.1, by obtain ⟨h, rfl⟩ := hme; have := k.isLt; omega, rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun k₁ k₂ h ↦ cor510_injective hm (congrArg Subtype.val h), ?_⟩
    rintro ⟨μ, k, ℓ, hsum, rfl⟩
    have hlt : k < m / 2 := by obtain ⟨h, rfl⟩ := hme; omega
    refine ⟨⟨k, hlt⟩, Subtype.ext ?_⟩
    simp [f, show (m - 2) / 2 - k = ℓ by omega]
  have he : Fin (m / 2) ≃ { μ : ConjAryPartition m m //
      ∃ k ℓ : ℕ, k + ℓ = (m - 2) / 2 ∧ μ = applyRM hm hm (family5Ops k ℓ) (trivial m m) } :=
    Equiv.ofBijective f hbij
  rw [← Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_fin]

end FamilyFive

section SummaryDiscussion

/-- Discussion 5.11: all five constructed families consist of non-square
self-conjugate CMPs of powers of `m`. -/
theorem summary_families_nonSquare {m : ℕ} (hm : 2 ≤ m) :
    (let μ := applyRM hm hm (mrPowOps m) (trivial m m);
      μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (m + 1)) ∧
    (∀ k : ℕ, let μ := applyRM hm hm (family2Ops m k) (trivial m m);
      μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (family2Base m k + k + 1)) ∧
    (∀ k ≤ (m - 1) / 2, let μ := applyRM hm hm (family3Ops m k) (trivial m m);
      μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧
        μ.size = m ^ (m ^ 2 - (2 * k + 1) * m + 2 * (k + 1))) ∧
    (Even m → let μ := applyRM hm hm (family4Pow (m / 2)) (trivial m m);
      μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (2 * (m + 1))) ∧
    (Even m → ∀ k ℓ : ℕ, k + ℓ = (m - 2) / 2 →
      let μ := applyRM hm hm (family5Ops k ℓ) (trivial m m);
      μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (2 * m)) :=
  ⟨mr_pow_m_selfConj hm, fun k ↦ family2_selfConj_pow hm k,
    fun _ hk ↦ family3_selfConj_pow hm hk, fun hme ↦ cor55_even_selfConj_pow hm hme,
    fun hme _ _ hsum ↦ cor510_even_selfConj_pow hm hme hsum⟩

/-- Discussion 5.11 (capping with `R^k` and `M^k`): capping any self-conjugate CMP `μ` on the left
by `R^k` and on the right by `M^k` preserves self-conjugacy, preserves non-squareness, and
multiplies its size by `m ^ (2 * k)`. -/
theorem selfConj_cap_R_M {m : ℕ} (hm : 2 ≤ m) {μ : ConjAryPartition m m}
    (hconj : μ = μ.conjugate) (k : ℕ) :
    let ν := applyRM hm hm (List.replicate k .R ++ genSeq hm hm μ ++ List.replicate k .M)
      (trivial m m)
    ν = ν.conjugate ∧ ν.size = m ^ (2 * k) * μ.size ∧
      (¬ IsSquareCMP hm μ → ¬ IsSquareCMP hm ν) := by
  dsimp only
  have hrev_μ : (genSeq hm hm μ).reverse.map RMOp.swap = genSeq hm hm μ := by
    rw [← genSeq_conjugate hm hm μ, ← hconj]
  have hrev : (List.replicate k RMOp.R ++ genSeq hm hm μ ++ List.replicate k RMOp.M).reverse.map
      RMOp.swap = List.replicate k RMOp.R ++ genSeq hm hm μ ++ List.replicate k RMOp.M := by
    rw [List.reverse_append, List.reverse_append, List.map_append, List.map_append,
      List.reverse_replicate, List.reverse_replicate, List.map_replicate, List.map_replicate,
      RMOp.swap_R, RMOp.swap_M, hrev_μ, List.append_assoc]
  have hev := eval_charPoly hm hm (List.replicate k .R ++ genSeq hm hm μ ++ List.replicate k .M)
  rw [charPoly_replicate_R_append_replicate_M, map_mul, map_mul, map_pow, map_pow,
    eval_mVar, eval_qVar, eval_charPoly hm hm, applyRM_genSeq] at hev
  have hsz : (applyRM hm hm (List.replicate k .R ++ genSeq hm hm μ ++ List.replicate k .M)
      (trivial m m)).size = m ^ (2 * k) * μ.size := by
    have hZ : ((applyRM hm hm (List.replicate k .R ++ genSeq hm hm μ ++ List.replicate k .M)
        (trivial m m)).size : ℤ) = ((m ^ (2 * k) * μ.size : ℕ) : ℤ) := by
      rw [← hev]; push_cast [two_mul, pow_add]; ring
    exact Int.ofNat.inj hZ
  refine ⟨eq_conjugate_of_reverse_map_swap hm hrev, hsz, fun hns hsq ↦ hns ?_⟩
  obtain ⟨r, hr⟩ := (isSquareCMP_iff hm _).mp hsq
  have hseq := applyRM_trivial_inj hm hm hr
  have hk_le : k ≤ r := by
    have hcnt := congrArg (List.count RMOp.M) hseq
    simp only [List.count_append, count_M_replicate_R', count_M_replicate_M', zero_add] at hcnt
    omega
  have hdrop : genSeq hm hm μ ++ List.replicate k .M =
      List.replicate (r - k) .R ++ List.replicate r .M := by
    have h1 : List.replicate r RMOp.R ++ List.replicate r .M =
        List.replicate k .R ++ (List.replicate (r - k) .R ++ List.replicate r .M) := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' hk_le]
    rw [List.append_assoc, h1] at hseq
    exact List.append_cancel_left hseq
  have hd_rev := congrArg (fun l ↦ l.reverse.map RMOp.swap) hdrop
  simp only [List.reverse_append, List.map_append, List.reverse_replicate, List.map_replicate,
    RMOp.swap_M, RMOp.swap_R, hrev_μ] at hd_rev
  have hμ_seq : genSeq hm hm μ = List.replicate (r - k) .R ++ List.replicate (r - k) .M := by
    have h2r : List.replicate r RMOp.R =
        List.replicate k .R ++ List.replicate (r - k) .R := by
      rw [← List.replicate_add, Nat.add_sub_cancel' hk_le]
    rw [h2r, ← List.replicate_add] at hd_rev
    have hd_rev' : List.replicate k RMOp.R ++ genSeq hm hm μ =
        List.replicate k RMOp.R ++
          (List.replicate (r - k) RMOp.R ++ List.replicate (r - k) RMOp.M) := by
      rw [← List.append_assoc, ← List.replicate_add]
      exact hd_rev
    exact List.append_cancel_left hd_rev'
  exact (isSquareCMP_iff hm μ).mpr ⟨r - k, by rw [← hμ_seq, applyRM_genSeq]⟩

/-- Discussion 5.11: every even power of any `m ≥ 2` possesses a self-conjugate CMP. -/
theorem exists_selfConj_of_even_pow {m e : ℕ} (hm : 2 ≤ m) (he : Even e) :
    ∃ μ : ConjAryPartition m m, μ = μ.conjugate ∧ μ.size = m ^ e := by
  obtain ⟨k, rfl⟩ := he
  rw [← two_mul]
  exact ⟨_, (square_selfConj_eq hm k).1, (square_selfConj_eq hm k).2⟩

/-- Discussion 5.11: for even `m ≥ 2`, every odd power `m ^ e` with `e ≥ m + 1` has a non-square
self-conjugate CMP generated by capping `(MR)^m` with `R^k` and `M^k`. -/
theorem even_base_exists_nonSquare_selfConj_of_odd_pow {m e : ℕ} (hm : 2 ≤ m) (hme : Even m)
    (heo : Odd e) (hem : m + 1 ≤ e) :
    ∃ μ : ConjAryPartition m m, μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ e := by
  obtain ⟨a, ha⟩ := heo
  obtain ⟨h, rfl⟩ := hme
  have hh : 1 ≤ h := by omega
  let k := (e - (h + h + 1)) / 2
  have hk2 : e = (h + h + 1) + 2 * k := by omega
  have h1 := mr_pow_m_selfConj (m := h + h) hm
  have hcap := selfConj_cap_R_M hm h1.1 k
  refine ⟨_, hcap.1, hcap.2.2 h1.2.1, ?_⟩
  rw [hcap.2.1, h1.2.2, ← pow_add, add_comm (2 * k), ← hk2]

/-- Discussion 5.11: when `m ≥ 2` is even, Family 1 partitions an odd power of `m`, Family 2
partitions odd or even powers according to the parity of `k`, and Families 3, 4, and 5 partition
even powers of `m`. -/
theorem even_base_family_exponents {m : ℕ} (hm : 2 ≤ m) (hme : Even m) :
    Odd (m + 1) ∧
    (∀ k : ℕ, Even (family2Base m k + k + 1) ↔ Odd k) ∧
    (∀ k ≤ (m - 1) / 2, Even (m ^ 2 - (2 * k + 1) * m + 2 * (k + 1))) ∧
    Even (2 * (m + 1)) ∧ Even (2 * m) := by
  refine ⟨hme.add_one, fun k ↦ ?_, fun k hk ↦ ?_, ⟨m + 1, by ring⟩, ⟨m, by ring⟩⟩
  · have hsum_even : Even (∑ i ∈ Finset.Icc 1 k, m ^ i) := by
      apply Finset.even_sum
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact hme.pow_of_ne_zero (by omega)
    have hsum_le : ∑ i ∈ Finset.Icc 1 k, m ^ i ≤ m ^ (k + 1) := by
      have := family2Base_ge hm k; rw [family2Base_def] at this; omega
    have hbase_even : Even (family2Base m k) := by
      rw [family2Base_def, Nat.even_sub hsum_le]
      simp [hme.pow_of_ne_zero (Nat.succ_ne_zero k), hsum_even]
    rw [add_assoc, Nat.even_add, Nat.even_add_one, Nat.not_even_iff_odd]
    simp [hbase_even]
  · have hle : (2 * k + 1) * m ≤ m ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right m (by omega)
    have hm2 : Even (m ^ 2) := hme.pow_of_ne_zero (by decide)
    have hmul : Even ((2 * k + 1) * m) := hme.mul_left _
    have h2 : Even (2 * (k + 1)) := ⟨k + 1, by ring⟩
    rw [Nat.even_add, Nat.even_sub hle]
    simp [hm2, hmul, h2]

/-- Discussion 5.11: when `m ≥ 3` is odd, Families 1, 2, and 3 all partition even powers of `m`. -/
theorem odd_base_families_even_exponents {m : ℕ} (hm : 2 ≤ m) (hmo : Odd m) :
    Even (m + 1) ∧
    (∀ k : ℕ, Even (family2Base m k + k + 1)) ∧
    (∀ k ≤ (m - 1) / 2, Even (m ^ 2 - (2 * k + 1) * m + 2 * (k + 1))) := by
  refine ⟨hmo.add_one, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · have hsum_parity : Even (∑ i ∈ Finset.Icc 1 k, m ^ i) ↔ Even k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.even_add]
        have hodd : ¬ Even (m ^ (k + 1)) := Nat.not_even_iff_odd.mpr hmo.pow
        simp [hodd, ih, Nat.even_add_one]
    have hsum_le : ∑ i ∈ Finset.Icc 1 k, m ^ i ≤ m ^ (k + 1) := by
      have := family2Base_ge hm k; rw [family2Base_def] at this; omega
    have hm_odd : ¬ Even (m ^ (k + 1)) := Nat.not_even_iff_odd.mpr hmo.pow
    rw [family2Base_def, add_assoc, Nat.even_add]
    have hev_diff : Even (m ^ (k + 1) - ∑ i ∈ Finset.Icc 1 k, m ^ i) ↔ Odd k := by
      rw [Nat.even_sub hsum_le, hsum_parity, ← Nat.not_even_iff_odd]
      simp [hm_odd]
    rw [hev_diff, Nat.even_add_one, Nat.not_even_iff_odd]
  · have hle : (2 * k + 1) * m ≤ m ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right m (by omega)
    have h2 : Even (2 * (k + 1)) := ⟨k + 1, by ring⟩
    have hm2_odd : Odd (m ^ 2) := hmo.pow
    have hmul_odd : Odd ((2 * k + 1) * m) := (by simp : Odd (2 * k + 1)).mul hmo
    rw [Nat.even_add, Nat.even_sub hle]
    simp [Nat.not_even_iff_odd.mpr hm2_odd, Nat.not_even_iff_odd.mpr hmul_odd, h2]

end SummaryDiscussion

end Papers.arxiv_2609_08799.ConjAryPartition
