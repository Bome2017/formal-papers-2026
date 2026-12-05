module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Jameson, James A. Sellers, "A uniform
   proof approach for congruences modulo 3 for partitions with $k$-colored odd parts",
   arXiv:2609.19440, https://arxiv.org/abs/2609.19440. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2609_19440.Preliminaries

import Mathlib.Data.ZMod.Basic

/-!
# Main $3$-, $9$-, and $27$-Dissection Congruences Modulo $3$ for $a_{3\alpha+2}(n)$

This module formalizes Section 3 and the main congruences of Section 1 of Marie Jameson and
James A. Sellers, *A uniform proof approach for congruences modulo 3 for partitions with
$k$-colored odd parts* (`arXiv:2609.19440`), under standard Lean axioms:

- **Full $3$-dissection of $\phi_{3\alpha+2}(q)$ modulo $3$**:
  Proves `dissect_three_oddColoredPartitionSeries` and its explicit residue cases
  `dissect_three_zero_oddColoredPartitionSeries`, `dissect_three_one_oddColoredPartitionSeries`,
  and `dissect_three_two_oddColoredPartitionSeries` in `(ZMod 3)⟦X⟧`, together with the
  subtractive form `dissect_three_oddColoredPartitionSeries_of_le` when $r \le \alpha$ and the
  unit Laurent-power form `dissect_three_oddColoredPartitionSeries_zpow`.
- **Intermediate $9$-dissections modulo $3$**:
  For $\alpha = 9a + b$ with $0 \le b < 9$, composes two $3$-dissections to establish
  `dissect_nine_oddColoredPartitionSeries` and `dissect_nine_oddColoredPartitionSeries_eq` in
  `(ZMod 3)⟦X⟧`.
- **Main $27$-dissection congruences and divisibility**:
  Proves the three $27$-dissection identities
  `dissect_twentyseven_add_b_oddColoredPartitionSeries`,
  `dissect_twentyseven_add_nine_add_b_oddColoredPartitionSeries`, and
  `dissect_twentyseven_add_eighteen_add_b_oddColoredPartitionSeries` (packaged as
  `main_congruences_mod_three`), their coefficientwise `[ZMOD 3]` convolution forms, and the
  vanishing congruence `sellers_divisibility_mod_three` ($a_{3\alpha+2}(27n + (18 + b)) \equiv 0
  \pmod{3}$).
- **Finite internal congruence sets (A), (B), and (C)**:
  Derives the three families of internal congruences modulo $3$ (`internal_congruence_setA`,
  `internal_congruence_setB`, `internal_congruence_setC`) and their power-series counterparts.

## Main declarations

- `Papers.arxiv_2609_19440.dissect_three_oddColoredPartitionSeries`: unified $3$-dissection of
  $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧` for all $\alpha \in \mathbb{N}$ and $r < 3$.
- `Papers.arxiv_2609_19440.dissect_nine_oddColoredPartitionSeries`: intermediate $9$-dissection
  of $\phi_{3\alpha+2}(q)$ modulo $3$ at residue $b < 9$.
- `Papers.arxiv_2609_19440.main_congruences_mod_three`: the three $27$-dissection congruences
  for $\phi_{3\alpha+2}(q)$ modulo $3$ when $\alpha = 9a + b$, $b < 9$.
- `Papers.arxiv_2609_19440.sellers_divisibility_mod_three`: divisibility congruence
  $a_{3\alpha+2}(27n + (18 + b)) \equiv 0 \pmod{3}$.
- `Papers.arxiv_2609_19440.internal_congruence_setA`,
  `Papers.arxiv_2609_19440.internal_congruence_setB`,
  `Papers.arxiv_2609_19440.internal_congruence_setC`: internal congruences modulo $3$ for
  $0 \le \alpha < 9$ and $9 \le \alpha < 18$.

## Source correspondence

Source file: `Jameson_Sellers_ak_RamJ_16Sept2026.tex`:

- Section `\label{sec:proofofmainthm}`, $3$-dissections and equation `\label{eqn:KU3abc}`:
  `dissect_three_zero_oddColoredPartitionSeries`, `dissect_three_one_oddColoredPartitionSeries`,
  `dissect_three_two_oddColoredPartitionSeries`, `dissect_three_oddColoredPartitionSeries`,
  `dissect_three_oddColoredPartitionSeries_of_le`, `dissect_three_oddColoredPartitionSeries_zpow`.
- Section `\label{sec:proofofmainthm}`, $9$-dissections:
  `dissect_nine_oddColoredPartitionSeries`, `dissect_nine_oddColoredPartitionSeries_eq`.
- Section `\label{section:intro}` and Section `\label{sec:proofofmainthm}`:
  `dissect_twentyseven_add_b_oddColoredPartitionSeries`,
  `dissect_twentyseven_add_nine_add_b_oddColoredPartitionSeries`,
  `dissect_twentyseven_add_eighteen_add_b_oddColoredPartitionSeries`,
  `main_congruences_mod_three`, `oddColoredPartitionCount_twentyseven_add_b_mod_three`,
  `oddColoredPartitionCount_twentyseven_add_nine_add_b_mod_three`.
- Section `\label{section:intro}`, `\label{thm:sellersdivprop}` and internal congruence sets
  `\label{bullet1}`--`\label{bullet3}`:
  `sellers_divisibility_mod_three`,
  `oddColoredPartitionCount_twentyseven_add_eighteen_add_mod_three`,
  `three_dvd_oddColoredPartitionCount_twentyseven_add_eighteen_add`,
  `internal_congruence_setA`, `internal_congruence_setB`, `internal_congruence_setC`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19440

open PowerSeries (X expand)
open scoped Finset PowerSeries

/-! ### Private Algebraic and Dissection Helpers -/

private theorem expand_nine_eq_expand_three_expand_three {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 9 (NeZero.ne 9) f = expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) f) :=
  PowerSeries.expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3) f

private theorem neg_one_pow_three_mul_add {R : Type*} [CommRing R] (c r : ℕ) :
    (-1 : R⟦X⟧) ^ (3 * c + r) = (-1 : R⟦X⟧) ^ c * (-1 : R⟦X⟧) ^ r := by
  rw [show 3 * c + r = (c + r) + 2 * c by omega, pow_add, pow_mul, neg_sq]
  simp [pow_add]

private theorem bigFSeries_pow_mul_bigFInvSeries_pow_of_le (R : Type*) [CommRing R] {r α : ℕ}
    (h : r ≤ α) :
    bigFSeries R ^ r * bigFInvSeries R ^ α = bigFInvSeries R ^ (α - r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, bigFSeries_mul_bigFInvSeries,
    one_pow, one_mul]

private theorem dissect_three_expand_mul_one_sub_add {R : Type*} [CommRing R] (f g : R⟦X⟧)
    {r : ℕ} (hr : r < 3) :
    PowerSeries.dissect 3 r (expand 3 (NeZero.ne 3) f *
        (1 - X * expand 3 (NeZero.ne 3) g + X ^ 2 * expand 3 (NeZero.ne 3) (g ^ 2))) =
      (-1 : R⟦X⟧) ^ r * f * g ^ r := by
  rcases r with _ | _ | _ | r
  · rw [dissect_three_zero_expand_mul_one_sub_add]
    simp
  · rw [dissect_three_one_expand_mul_one_sub_add]
    ring
  · rw [dissect_three_two_expand_mul_one_sub_add]
    ring
  · omega

private theorem coeff_neg_one_pow_mul (k n : ℕ) (f : (ZMod 3)⟦X⟧) :
    ((-1 : (ZMod 3)⟦X⟧) ^ k * f).coeff n = (((-1 : ℤ) ^ k : ℤ) : ZMod 3) * f.coeff n := by
  have hC : (-1 : (ZMod 3)⟦X⟧) ^ k = PowerSeries.C ((((-1 : ℤ) ^ k : ℤ) : ZMod 3)) := by
    rw [← map_one (PowerSeries.C : ZMod 3 →+* (ZMod 3)⟦X⟧), ← map_neg, ← map_pow]
    simp
  rw [hC, PowerSeries.coeff_C_mul]

private theorem int_modEq_three_of_zmod_eq {a b : ℤ} (h : (a : ZMod 3) = (b : ZMod 3)) :
    a ≡ b [ZMOD 3] :=
  (ZMod.intCast_eq_intCast_iff a b 3).mp h

/-! ### Full $3$-Dissection of $\phi_{3\alpha+2}(q)$ Modulo $3$ -/

/-- Unified $3$-dissection of $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧` for all $\alpha \in
\mathbb{N}$ and $r < 3$:
$\mathrm{dissect}_{3, r}(\phi_{3\alpha+2}(q)) = \phi_{3\alpha+2}(q^3) ((-1)^r F(q)^r F(q)^{-\alpha})
(1 + H(q))^{-1}$. -/
theorem dissect_three_oddColoredPartitionSeries (α r : ℕ) (hr : r < 3) :
    PowerSeries.dissect 3 r (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      expand 3 (NeZero.ne 3) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
        ((-1 : (ZMod 3)⟦X⟧) ^ r * bigFSeries (ZMod 3) ^ r * bigFInvSeries (ZMod 3) ^ α) *
        Ring.inverse (1 + hSeries (ZMod 3)) := by
  have hrewrite : oddColoredPartitionSeries (ZMod 3) (3 * α + 2) =
      expand 3 (NeZero.ne 3)
          (expand 3 (NeZero.ne 3) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
            bigFInvSeries (ZMod 3) ^ α * Ring.inverse (1 + hSeries (ZMod 3))) *
        (1 - X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) +
          X ^ 2 * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3) ^ 2)) := by
    conv_lhs =>
      rw [oddColoredPartitionSeries_mod_three α, expand_nine_eq_expand_three_expand_three,
        ringInverse_one_add_hSeries_three_dissection']
    simp only [map_mul, map_pow]
    ring
  conv_lhs => rw [hrewrite, dissect_three_expand_mul_one_sub_add _ _ hr]
  ring

/-- Subtractive form of the $3$-dissection of $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧` when
$r \le \alpha$:
$\mathrm{dissect}_{3, r}(\phi_{3\alpha+2}(q)) = \phi_{3\alpha+2}(q^3) ((-1)^r F(q)^{-(\alpha - r)})
(1 + H(q))^{-1}$. -/
theorem dissect_three_oddColoredPartitionSeries_of_le (α r : ℕ) (hr : r < 3) (hrα : r ≤ α) :
    PowerSeries.dissect 3 r (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      expand 3 (NeZero.ne 3) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
        ((-1 : (ZMod 3)⟦X⟧) ^ r * bigFInvSeries (ZMod 3) ^ (α - r)) *
        Ring.inverse (1 + hSeries (ZMod 3)) := by
  rw [dissect_three_oddColoredPartitionSeries α r hr, mul_assoc ((-1 : (ZMod 3)⟦X⟧) ^ r),
    bigFSeries_pow_mul_bigFInvSeries_pow_of_le (ZMod 3) hrα]

/-- Laurent-power unit form of the $3$-dissection of $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧` for
all $\alpha \in \mathbb{N}$ and $r < 3$, interpreting $F(q)^{-(\alpha - r)}$ via `zpow` on the
unit `isUnit_bigFSeries (ZMod 3)`. -/
theorem dissect_three_oddColoredPartitionSeries_zpow (α r : ℕ) (hr : r < 3) :
    PowerSeries.dissect 3 r (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      expand 3 (NeZero.ne 3) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
        ((-1 : (ZMod 3)⟦X⟧) ^ r *
          (((isUnit_bigFSeries (ZMod 3)).unit ^ ((r : ℤ) - (α : ℤ)) : (ZMod 3)⟦X⟧ˣ) :
            (ZMod 3)⟦X⟧)) *
        Ring.inverse (1 + hSeries (ZMod 3)) := by
  let u : (ZMod 3)⟦X⟧ˣ := (isUnit_bigFSeries (ZMod 3)).unit
  have hu : (u : (ZMod 3)⟦X⟧) = bigFSeries (ZMod 3) := rfl
  have hu_inv : ((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) = bigFInvSeries (ZMod 3) := by
    have hmul : ((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) * bigFSeries (ZMod 3) = 1 := by
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧)
        = ((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) *
            (bigFSeries (ZMod 3) * bigFInvSeries (ZMod 3)) := by
          rw [bigFSeries_mul_bigFInvSeries, mul_one]
      _ = (((u⁻¹ : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) * bigFSeries (ZMod 3)) *
            bigFInvSeries (ZMod 3) := by
          rw [mul_assoc]
      _ = bigFInvSeries (ZMod 3) := by rw [hmul, one_mul]
  have hzpow : ((u ^ ((r : ℤ) - (α : ℤ)) : (ZMod 3)⟦X⟧ˣ) : (ZMod 3)⟦X⟧) =
      bigFSeries (ZMod 3) ^ r * bigFInvSeries (ZMod 3) ^ α := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul,
      Units.val_pow_eq_pow_val, hu, Units.val_pow_eq_pow_val, hu_inv]
  rw [dissect_three_oddColoredPartitionSeries α r hr, hzpow, mul_assoc ((-1 : (ZMod 3)⟦X⟧) ^ r)]

/-- Residue-$0$ component of the $3$-dissection of $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_three_zero_oddColoredPartitionSeries (α : ℕ) :
    PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      expand 3 (NeZero.ne 3) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
        bigFInvSeries (ZMod 3) ^ α * Ring.inverse (1 + hSeries (ZMod 3)) := by
  rw [dissect_three_oddColoredPartitionSeries α 0 (by decide)]
  simp

/-- Residue-$1$ component of the $3$-dissection of $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_three_one_oddColoredPartitionSeries (α : ℕ) :
    PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      expand 3 (NeZero.ne 3) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
        bigFInvSeries (ZMod 3) ^ α * (-bigFSeries (ZMod 3)) *
        Ring.inverse (1 + hSeries (ZMod 3)) := by
  rw [dissect_three_oddColoredPartitionSeries α 1 (by decide)]
  ring

/-- Residue-$2$ component of the $3$-dissection of $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_three_two_oddColoredPartitionSeries (α : ℕ) :
    PowerSeries.dissect 3 2 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      expand 3 (NeZero.ne 3) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
        bigFInvSeries (ZMod 3) ^ α * bigFSeries (ZMod 3) ^ 2 *
        Ring.inverse (1 + hSeries (ZMod 3)) := by
  rw [dissect_three_oddColoredPartitionSeries α 2 (by decide)]
  ring

/-- Comparison between the residue-$1$ and residue-$0$ $3$-dissections of $\phi_{3\alpha+2}(q)$ in
`(ZMod 3)⟦X⟧`: $\mathrm{dissect}_{3, 1}(\phi_{3\alpha+2}) = - F(q) \cdot
\mathrm{dissect}_{3, 0}(\phi_{3\alpha+2})$. -/
theorem dissect_three_one_eq_neg_bigFSeries_mul_dissect_three_zero (α : ℕ) :
    PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      -(bigFSeries (ZMod 3) *
        PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2))) := by
  rw [dissect_three_one_oddColoredPartitionSeries, dissect_three_zero_oddColoredPartitionSeries]
  ring

/-- Canceling $F(q)$ in the comparison between residue-$1$ and residue-$0$ $3$-dissections:
$F(q)^{-1} \cdot \mathrm{dissect}_{3, 1}(\phi_{3\alpha+2}) =
-\mathrm{dissect}_{3, 0}(\phi_{3\alpha+2})$ in `(ZMod 3)⟦X⟧`. -/
theorem bigFInvSeries_mul_dissect_three_one_eq_neg_dissect_three_zero (α : ℕ) :
    bigFInvSeries (ZMod 3) *
        PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      -PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  rw [dissect_three_one_eq_neg_bigFSeries_mul_dissect_three_zero, mul_neg, ← mul_assoc,
    bigFInvSeries_mul_bigFSeries, one_mul]

/-! ### Intermediate $9$-Dissections of $\phi_{3\alpha+2}(q)$ Modulo $3$ -/

/-- First $9$-dissection identity for $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧`: when
$\alpha = 9a + b$ with $b < 9$,
$\mathrm{dissect}_{9, b}(\phi_{3\alpha+2}(q)) = (-1)^b \phi_{3\alpha+2}(q) F(q^3)^{-a}
(1 + H(q))^{-1}$. -/
theorem dissect_nine_oddColoredPartitionSeries (α a b : ℕ) (hα : α = 9 * a + b) (hb : b < 9) :
    PowerSeries.dissect 9 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ b * oddColoredPartitionSeries (ZMod 3) (3 * α + 2) *
        expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) ^ a *
        Ring.inverse (1 + hSeries (ZMod 3)) := by
  set c : ℕ := b / 3
  set r : ℕ := b % 3
  have hc : c < 3 := by omega
  have hr : r < 3 := by omega
  have hb_eq : 3 * c + r = b := by omega
  have hcomp : PowerSeries.dissect 9 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      PowerSeries.dissect 3 c
        (PowerSeries.dissect 3 r (oddColoredPartitionSeries (ZMod 3) (3 * α + 2))) := by
    rw [dissect_dissect, show (3 * 3 : ℕ) = 9 from rfl, hb_eq]
  have hrα : r ≤ α := by omega
  have hαr : α - r = 3 * (3 * a + c) := by omega
  have hF : bigFInvSeries (ZMod 3) ^ (α - r) =
      expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3) ^ (3 * a + c)) := by
    rw [hαr, pow_mul, ← expand_three_bigFInvSeries, map_pow]
  have hdiss_r : PowerSeries.dissect 3 r (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      expand 3 (NeZero.ne 3)
          ((-1 : (ZMod 3)⟦X⟧) ^ r * oddColoredPartitionSeries (ZMod 3) (3 * α + 2) *
            bigFInvSeries (ZMod 3) ^ (3 * a + c) * Ring.inverse (1 + hSeries (ZMod 3))) *
        (1 - X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3)) +
          X ^ 2 * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3) ^ 2)) := by
    conv_lhs =>
      rw [dissect_three_oddColoredPartitionSeries_of_le α r hr hrα, hF,
        ringInverse_one_add_hSeries_three_dissection']
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hcomp, hdiss_r, dissect_three_expand_mul_one_sub_add _ _ hc]
  have hneg : (-1 : (ZMod 3)⟦X⟧) ^ c * (-1 : (ZMod 3)⟦X⟧) ^ r = (-1 : (ZMod 3)⟦X⟧) ^ b := by
    rw [← neg_one_pow_three_mul_add, hb_eq]
  have hc_le : c ≤ 3 * a + c := by omega
  have hF_cancel : bigFInvSeries (ZMod 3) ^ (3 * a + c) * bigFSeries (ZMod 3) ^ c =
      expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) ^ a := by
    rw [mul_comm (bigFInvSeries (ZMod 3) ^ (3 * a + c)),
      bigFSeries_pow_mul_bigFInvSeries_pow_of_le (ZMod 3) hc_le,
      show 3 * a + c - c = 3 * a by omega, pow_mul, ← expand_three_bigFInvSeries]
  calc (-1 : (ZMod 3)⟦X⟧) ^ c *
        ((-1 : (ZMod 3)⟦X⟧) ^ r * oddColoredPartitionSeries (ZMod 3) (3 * α + 2) *
          bigFInvSeries (ZMod 3) ^ (3 * a + c) * Ring.inverse (1 + hSeries (ZMod 3))) *
        bigFSeries (ZMod 3) ^ c
      = ((-1 : (ZMod 3)⟦X⟧) ^ c * (-1 : (ZMod 3)⟦X⟧) ^ r) *
          oddColoredPartitionSeries (ZMod 3) (3 * α + 2) *
          (bigFInvSeries (ZMod 3) ^ (3 * a + c) * bigFSeries (ZMod 3) ^ c) *
          Ring.inverse (1 + hSeries (ZMod 3)) := by ring
    _ = (-1 : (ZMod 3)⟦X⟧) ^ b * oddColoredPartitionSeries (ZMod 3) (3 * α + 2) *
          expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) ^ a *
          Ring.inverse (1 + hSeries (ZMod 3)) := by rw [hneg, hF_cancel]

/-- Second $9$-dissection identity for $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧` obtained by
substituting the Hauptmodul congruence into `dissect_nine_oddColoredPartitionSeries`:
$\mathrm{dissect}_{9, b}(\phi_{3\alpha+2}(q)) = (-1)^b \phi_{3\alpha+2}(q^9) F(q^3)^{-(\alpha+a)}
(1 + H(q))^{-2}$. -/
theorem dissect_nine_oddColoredPartitionSeries_eq (α a b : ℕ) (hα : α = 9 * a + b) (hb : b < 9) :
    PowerSeries.dissect 9 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ b *
        expand 9 (NeZero.ne 9) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
        expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3)) ^ (α + a) *
        Ring.inverse (1 + hSeries (ZMod 3)) ^ 2 := by
  rw [dissect_nine_oddColoredPartitionSeries α a b hα hb]
  nth_rw 1 [oddColoredPartitionSeries_mod_three α]
  rw [pow_add, pow_two]
  ring

private theorem dissect_nine_oddColoredPartitionSeries_split (α a b : ℕ) (hα : α = 9 * a + b)
    (hb : b < 9) :
    PowerSeries.dissect 9 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      expand 3 (NeZero.ne 3)
          ((-1 : (ZMod 3)⟦X⟧) ^ b *
            expand 3 (NeZero.ne 3) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) *
            bigFInvSeries (ZMod 3) ^ (α + a) * Ring.inverse (1 + hSeries (ZMod 3))) *
        (1 + X * expand 3 (NeZero.ne 3) (bigFSeries (ZMod 3))) := by
  conv_lhs =>
    rw [dissect_nine_oddColoredPartitionSeries_eq α a b hα hb,
      expand_nine_eq_expand_three_expand_three, ringInverse_one_add_hSeries_sq_three_dissection']
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-! ### Main $27$-Dissection Congruences Modulo $3$ -/

/-- First $27$-dissection congruence for $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧`: when
$\alpha = 9a + b$ with $b < 9$,
$\mathrm{dissect}_{27, b}(\phi_{3\alpha+2}(q)) = (-1)^b F(q)^{-a} \,
\mathrm{dissect}_{3, 0}(\phi_{3\alpha+2}(q))$. -/
theorem dissect_twentyseven_add_b_oddColoredPartitionSeries (α a b : ℕ) (hα : α = 9 * a + b)
    (hb : b < 9) :
    PowerSeries.dissect 27 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ b * bigFInvSeries (ZMod 3) ^ a *
        PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  have hcomp : PowerSeries.dissect 27 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      PowerSeries.dissect 3 0
        (PowerSeries.dissect 9 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2))) := by
    rw [dissect_dissect, show (9 * 3 : ℕ) = 27 from rfl, mul_zero, zero_add]
  rw [hcomp, dissect_nine_oddColoredPartitionSeries_split α a b hα hb,
    dissect_three_zero_expand_mul_one_add, dissect_three_zero_oddColoredPartitionSeries, pow_add]
  ring

/-- Second $27$-dissection congruence for $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧`: when
$\alpha = 9a + b$ with $b < 9$,
$\mathrm{dissect}_{27, 9 + b}(\phi_{3\alpha+2}(q)) = (-1)^{b+1} F(q)^{-a} \,
\mathrm{dissect}_{3, 1}(\phi_{3\alpha+2}(q))$. -/
theorem dissect_twentyseven_add_nine_add_b_oddColoredPartitionSeries (α a b : ℕ)
    (hα : α = 9 * a + b) (hb : b < 9) :
    PowerSeries.dissect 27 (9 + b) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ (b + 1) * bigFInvSeries (ZMod 3) ^ a *
        PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  have hcomp :
      PowerSeries.dissect 27 (9 + b) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
        PowerSeries.dissect 3 1
          (PowerSeries.dissect 9 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2))) := by
    rw [dissect_dissect, show (9 * 3 : ℕ) = 27 from rfl, mul_one]
  rw [hcomp, dissect_nine_oddColoredPartitionSeries_split α a b hα hb,
    dissect_three_one_expand_mul_one_add, dissect_three_one_oddColoredPartitionSeries, pow_add,
    pow_succ]
  ring

/-- Third $27$-dissection congruence for $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧`: when
$\alpha = 9a + b$ with $b < 9$, $\mathrm{dissect}_{27, 18 + b}(\phi_{3\alpha+2}(q)) = 0$. -/
theorem dissect_twentyseven_add_eighteen_add_b_oddColoredPartitionSeries (α a b : ℕ)
    (hα : α = 9 * a + b) (hb : b < 9) :
    PowerSeries.dissect 27 (18 + b) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) = 0 := by
  have hcomp :
      PowerSeries.dissect 27 (18 + b) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
        PowerSeries.dissect 3 2
          (PowerSeries.dissect 9 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2))) := by
    rw [dissect_dissect, show (9 * 3 : ℕ) = 27 from rfl, show (9 * 2 + b : ℕ) = 18 + b from rfl]
  rw [hcomp, dissect_nine_oddColoredPartitionSeries_split α a b hα hb,
    dissect_three_two_expand_mul_one_add]

/-- Combined main $27$-dissection congruences for $\phi_{3\alpha+2}(q)$ in `(ZMod 3)⟦X⟧` when
$\alpha = 9a + b$ with $b < 9$. -/
theorem main_congruences_mod_three (α a b : ℕ) (hα : α = 9 * a + b) (hb : b < 9) :
    PowerSeries.dissect 27 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
        (-1 : (ZMod 3)⟦X⟧) ^ b * bigFInvSeries (ZMod 3) ^ a *
          PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) ∧
      PowerSeries.dissect 27 (9 + b) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
        (-1 : (ZMod 3)⟦X⟧) ^ (b + 1) * bigFInvSeries (ZMod 3) ^ a *
          PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) ∧
      PowerSeries.dissect 27 (18 + b) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) = 0 :=
  ⟨dissect_twentyseven_add_b_oddColoredPartitionSeries α a b hα hb,
   dissect_twentyseven_add_nine_add_b_oddColoredPartitionSeries α a b hα hb,
   dissect_twentyseven_add_eighteen_add_b_oddColoredPartitionSeries α a b hα hb⟩

/-- Coefficientwise convolution congruence for the first $27$-dissection congruence:
$a_{3\alpha+2}(27n + b) \equiv (-1)^b \sum_{i + j = n} ([q^i] F(q)^{-a}) a_{3\alpha+2}(3j)
\pmod{3}$. -/
theorem oddColoredPartitionCount_twentyseven_add_b_mod_three (α a b n : ℕ) (hα : α = 9 * a + b)
    (hb : b < 9) :
    (oddColoredPartitionCount (3 * α + 2) (27 * n + b) : ℤ) ≡
      (-1 : ℤ) ^ b *
        ∑ p ∈ Finset.antidiagonal n,
          (bigFInvSeries ℤ ^ a).coeff p.1 * oddColoredPartitionCount (3 * α + 2) (3 * p.2)
      [ZMOD 3] := by
  refine int_modEq_three_of_zmod_eq ?_
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyseven_add_b_oddColoredPartitionSeries α a b hα hb)
  rw [PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, mul_assoc, coeff_neg_one_pow_mul,
    PowerSeries.coeff_mul] at h
  have hsum :
      (∑ p ∈ Finset.antidiagonal n,
          (bigFInvSeries (ZMod 3) ^ a).coeff p.1 *
            (PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2))).coeff p.2) =
        ((∑ p ∈ Finset.antidiagonal n,
            (bigFInvSeries ℤ ^ a).coeff p.1 *
              (oddColoredPartitionCount (3 * α + 2) (3 * p.2) : ℤ) : ℤ) : ZMod 3) := by
    rw [← map_bigFInvSeries (R := ℤ) (Int.castRingHom (ZMod 3)), ← map_pow]
    push_cast
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_dissect, add_zero,
      coeff_oddColoredPartitionSeries]
  rw [hsum] at h
  simpa only [Int.cast_natCast, Int.cast_mul] using h

/-- Coefficientwise convolution congruence for the second $27$-dissection congruence:
$a_{3\alpha+2}(27n + 9 + b) \equiv (-1)^{b+1} \sum_{i + j = n} ([q^i] F(q)^{-a})
a_{3\alpha+2}(3j + 1) \pmod{3}$. -/
theorem oddColoredPartitionCount_twentyseven_add_nine_add_b_mod_three (α a b n : ℕ)
    (hα : α = 9 * a + b) (hb : b < 9) :
    (oddColoredPartitionCount (3 * α + 2) (27 * n + 9 + b) : ℤ) ≡
      (-1 : ℤ) ^ (b + 1) *
        ∑ p ∈ Finset.antidiagonal n,
          (bigFInvSeries ℤ ^ a).coeff p.1 * oddColoredPartitionCount (3 * α + 2) (3 * p.2 + 1)
      [ZMOD 3] := by
  refine int_modEq_three_of_zmod_eq ?_
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyseven_add_nine_add_b_oddColoredPartitionSeries α a b hα hb)
  rw [PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, mul_assoc, coeff_neg_one_pow_mul,
    PowerSeries.coeff_mul, ← add_assoc] at h
  have hsum :
      (∑ p ∈ Finset.antidiagonal n,
          (bigFInvSeries (ZMod 3) ^ a).coeff p.1 *
            (PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2))).coeff p.2) =
        ((∑ p ∈ Finset.antidiagonal n,
            (bigFInvSeries ℤ ^ a).coeff p.1 *
              (oddColoredPartitionCount (3 * α + 2) (3 * p.2 + 1) : ℤ) : ℤ) : ZMod 3) := by
    rw [← map_bigFInvSeries (R := ℤ) (Int.castRingHom (ZMod 3)), ← map_pow]
    push_cast
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_dissect,
      coeff_oddColoredPartitionSeries]
  rw [hsum] at h
  simpa only [Int.cast_natCast, Int.cast_mul] using h

/-! ### Divisibility Property and Internal Congruence Sets (A)--(C) -/

/-- Divisibility congruence modulo $3$: if $\alpha = 9a + b$ with $b < 9$, then
$a_{3\alpha+2}(27n + (18 + b)) \equiv 0 \pmod{3}$ for every $n \in \mathbb{N}$. -/
theorem sellers_divisibility_mod_three (α a b n : ℕ) (hα : α = 9 * a + b) (hb : b < 9) :
    oddColoredPartitionCount (3 * α + 2) (27 * n + (18 + b)) ≡ 0 [MOD 3] := by
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyseven_add_eighteen_add_b_oddColoredPartitionSeries α a b hα hb)
  rw [PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, map_zero, ← Nat.cast_zero,
    ZMod.natCast_eq_natCast_iff] at h
  exact h

/-- Left-associated sum version of the divisibility congruence modulo $3$:
$a_{3\alpha+2}(27n + 18 + b) \equiv 0 \pmod{3}$. -/
theorem oddColoredPartitionCount_twentyseven_add_eighteen_add_mod_three (α a b n : ℕ)
    (hα : α = 9 * a + b) (hb : b < 9) :
    oddColoredPartitionCount (3 * α + 2) (27 * n + 18 + b) ≡ 0 [MOD 3] := by
  rw [add_assoc]
  exact sellers_divisibility_mod_three α a b n hα hb

/-- Divisibility by $3$ form: $3 \mid a_{3\alpha+2}(27n + (18 + b))$ whenever $\alpha = 9a + b$
with $b < 9$. -/
theorem three_dvd_oddColoredPartitionCount_twentyseven_add_eighteen_add (α a b n : ℕ)
    (hα : α = 9 * a + b) (hb : b < 9) :
    3 ∣ oddColoredPartitionCount (3 * α + 2) (27 * n + (18 + b)) :=
  Nat.dvd_of_mod_eq_zero (sellers_divisibility_mod_three α a b n hα hb)

/-- Power-series identity for internal congruence set (A): for $0 \le \alpha < 9$,
$\mathrm{dissect}_{27, \alpha}(\phi_{3\alpha+2}(q)) = (-1)^\alpha \,
\mathrm{dissect}_{3, 0}(\phi_{3\alpha+2}(q))$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_twentyseven_add_oddColoredPartitionSeries_of_lt_nine (α : ℕ) (hα : α < 9) :
    PowerSeries.dissect 27 α (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ α *
        PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  have h := dissect_twentyseven_add_b_oddColoredPartitionSeries α 0 α (by omega) hα
  simpa only [pow_zero, mul_one] using h

/-- Internal congruence set (A): for $0 \le \alpha < 9$ and all $n \in \mathbb{N}$,
$a_{3\alpha+2}(27n + \alpha) \equiv (-1)^\alpha a_{3\alpha+2}(3n) \pmod{3}$. -/
theorem internal_congruence_setA (α n : ℕ) (hα : α < 9) :
    (oddColoredPartitionCount (3 * α + 2) (27 * n + α) : ℤ) ≡
      (-1 : ℤ) ^ α * oddColoredPartitionCount (3 * α + 2) (3 * n) [ZMOD 3] := by
  refine int_modEq_three_of_zmod_eq ?_
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyseven_add_oddColoredPartitionSeries_of_lt_nine α hα)
  rw [PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, coeff_neg_one_pow_mul,
    PowerSeries.coeff_dissect, add_zero, coeff_oddColoredPartitionSeries] at h
  simpa only [Int.cast_natCast, Int.cast_mul] using h

/-- Power-series identity for internal congruence set (B): for $0 \le \alpha < 9$,
$\mathrm{dissect}_{27, 9 + \alpha}(\phi_{3\alpha+2}(q)) = (-1)^{\alpha+1} \,
\mathrm{dissect}_{3, 1}(\phi_{3\alpha+2}(q))$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_twentyseven_add_nine_add_oddColoredPartitionSeries_of_lt_nine (α : ℕ)
    (hα : α < 9) :
    PowerSeries.dissect 27 (9 + α) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ (α + 1) *
        PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  have h := dissect_twentyseven_add_nine_add_b_oddColoredPartitionSeries α 0 α (by omega) hα
  simpa only [pow_zero, mul_one] using h

/-- Internal congruence set (B): for $0 \le \alpha < 9$ and all $n \in \mathbb{N}$,
$a_{3\alpha+2}(27n + 9 + \alpha) \equiv (-1)^{\alpha+1} a_{3\alpha+2}(3n + 1) \pmod{3}$. -/
theorem internal_congruence_setB (α n : ℕ) (hα : α < 9) :
    (oddColoredPartitionCount (3 * α + 2) (27 * n + 9 + α) : ℤ) ≡
      (-1 : ℤ) ^ (α + 1) * oddColoredPartitionCount (3 * α + 2) (3 * n + 1) [ZMOD 3] := by
  refine int_modEq_three_of_zmod_eq ?_
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyseven_add_nine_add_oddColoredPartitionSeries_of_lt_nine α hα)
  rw [PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, coeff_neg_one_pow_mul,
    PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, ← add_assoc] at h
  simpa only [Int.cast_natCast, Int.cast_mul] using h

/-- Power-series identity for internal congruence set (C): for $9 \le \alpha < 18$,
$\mathrm{dissect}_{27, \alpha}(\phi_{3\alpha+2}(q)) = (-1)^{\alpha+1} \,
\mathrm{dissect}_{3, 0}(\phi_{3\alpha+2}(q))$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_twentyseven_add_oddColoredPartitionSeries_of_nine_le_of_lt_eighteen (α : ℕ)
    (h9 : 9 ≤ α) (h18 : α < 18) :
    PowerSeries.dissect 27 α (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ (α + 1) *
        PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  have hb : α - 9 < 9 := by omega
  have hα : α = 9 * 1 + (α - 9) := by omega
  have h9b : 9 + (α - 9) = α := by omega
  have h := dissect_twentyseven_add_nine_add_b_oddColoredPartitionSeries α 1 (α - 9) hα hb
  rw [h9b, pow_one, mul_assoc, bigFInvSeries_mul_dissect_three_one_eq_neg_dissect_three_zero] at h
  have hsign : (-1 : (ZMod 3)⟦X⟧) ^ (α - 9 + 1) = (-1 : (ZMod 3)⟦X⟧) ^ α := by
    conv_rhs => rw [show α = (α - 9 + 1) + 2 * 4 by omega, pow_add, pow_mul, neg_sq]
    simp
  rw [h, hsign, mul_neg]
  ring

/-- Internal congruence set (C): for $9 \le \alpha < 18$ and all $n \in \mathbb{N}$,
$a_{3\alpha+2}(27n + \alpha) \equiv (-1)^{\alpha+1} a_{3\alpha+2}(3n) \pmod{3}$. -/
theorem internal_congruence_setC (α n : ℕ) (h9 : 9 ≤ α) (h18 : α < 18) :
    (oddColoredPartitionCount (3 * α + 2) (27 * n + α) : ℤ) ≡
      (-1 : ℤ) ^ (α + 1) * oddColoredPartitionCount (3 * α + 2) (3 * n) [ZMOD 3] := by
  refine int_modEq_three_of_zmod_eq ?_
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyseven_add_oddColoredPartitionSeries_of_nine_le_of_lt_eighteen α h9 h18)
  rw [PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, coeff_neg_one_pow_mul,
    PowerSeries.coeff_dissect, add_zero, coeff_oddColoredPartitionSeries] at h
  simpa only [Int.cast_natCast, Int.cast_mul] using h

end Papers.arxiv_2609_19440
