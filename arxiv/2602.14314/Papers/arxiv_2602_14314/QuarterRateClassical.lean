module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14314.Foundations
public import Papers.arxiv_2602_14314.HypergeometricSums

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Classical `q → 1` `+1/4` WZ Theorem and Examples 1--8 (Section 4.1)

This module proves under standard Lean axioms the classical (`q → 1`) WZ theorem underlying
Section 4.1 of John M. Campbell's paper *"The construction of $q$-analogues via $_3\phi_2$-series
and $q$-difference equations"* (`arXiv:2602.14314v1`), together with all eight accelerated
Ramanujan-type series of convergence rate `+1/4`:

1. **General classical `+1/4` WZ identity**: `theoremquarter_classical` for arbitrary real
   parameters `a + b + 1 < c + d` with non-pole denominators `c + m ≠ 0`, `d + m ≠ 0`.
2. **All eight Section 4.1 Ramanujan-type evaluations**:
   - `ramanujan_quarter_sum` (Example 1: `4 / π`).
   - `fabry_guillera_sum` (Example 2: `π^2 / 4`).
   - `apery_quarter_sum` (Example 3: `π^2 / 9`).
   - `chu_zhang_ex84_sum` (Example 4: `6 G`).
   - `ramanujan_type_ex5_sum` (Example 5: `8 √3 / 3`).
   - `ramanujan_type_ex6_sum` (Example 6: `3 Γ(1/3)^3 / (2 π^2)`).
   - `ramanujan_type_ex7_sum` (Example 7: `2^(4/3) √3 Γ(1/3)^3 / π^2`).
   - `ramanujan_type_ex8_sum` (Example 8: `-Γ(1/6)^3 / (3 * 2^(2/3) * π^(3/2))`).

## Main declarations

* `Papers.arxiv_2602_14314.quarterClassicalPoly`,
  `Papers.arxiv_2602_14314.theoremquarter_classical`.
* `Papers.arxiv_2602_14314.ramanujan_quarter_sum`,
  `Papers.arxiv_2602_14314.fabry_guillera_sum`,
  `Papers.arxiv_2602_14314.apery_quarter_sum`,
  `Papers.arxiv_2602_14314.chu_zhang_ex84_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex5_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex6_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex7_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex8_sum`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{subRamanujan}`: `ramanujan_quarter_sum`.
  - `\label{subFabryGuillera}`: `fabry_guillera_sum`.
  - `\label{subApery}`: `apery_quarter_sum`.
  - Section 4.1 Examples 1--8: `theoremquarter_classical`, `ramanujan_quarter_sum`,
    `fabry_guillera_sum`, `apery_quarter_sum`, `chu_zhang_ex84_sum`,
    `ramanujan_type_ex5_sum`, `ramanujan_type_ex6_sum`, `ramanujan_type_ex7_sum`,
    `ramanujan_type_ex8_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-- Classical `q → 1` WZ polynomial factor `p_cl(n)` matching the quadratic `(q - 1)^2` limit of
`quarterPolyAlg`. -/
noncomputable def quarterClassicalPoly (a b c d : ℝ) (n : ℕ) : ℝ :=
  ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 + (a + b + d + 1) ^ 2 -
    (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n) ^ 2) / 2

theorem quarterClassicalPoly_def (a b c d : ℝ) (n : ℕ) :
    quarterClassicalPoly a b c d n =
      ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 + (a + b + d + 1) ^ 2 -
        (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n) ^ 2) / 2 :=
  rfl

private noncomputable def quarterClassicalFbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  (pochhammer a k * pochhammer b k / (pochhammer (c + n) k * pochhammer (d + n) k)) *
    (pochhammer (c - a) n * pochhammer (c - b) n *
      pochhammer (d - a) n * pochhammer (d - b) n /
      (pochhammer c n * pochhammer d n * pochhammer (c + d - a - b - 1) (2 * n)))

private noncomputable def quarterClassicalRbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  ((a + b + c + 1) ^ 2 - (a + b + c + d + n + k) ^ 2 + (a + b + d + 1) ^ 2 -
    (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n + k) ^ 2) /
    (2 * (a + b - c - d - 2 * n) * (a + b + 1 - c - d - 2 * n))

private noncomputable def quarterClassicalGbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  quarterClassicalRbar a b c d n k * quarterClassicalFbar a b c d n k

private lemma pochhammer_add_shift_one (x : ℝ) (n k : ℕ) :
    (x + n) * pochhammer (x + ((n + 1 : ℕ) : ℝ)) k =
      pochhammer (x + n) k * (x + n + k) := by
  have h1 : x + ((n + 1 : ℕ) : ℝ) = (x + n) + 1 := by push_cast; ring
  have h2 : (x + n) * pochhammer ((x + n) + 1) k = pochhammer (x + n) (k + 1) :=
    (pochhammer_succ_left (x + n) k).symm
  rw [h1, h2, pochhammer_succ]

private lemma quarterClassicalFbar_step_alg
    {pa pb pcn pdn pca pcb pda pdb pc pd p2n ca cb da db cnk dnk cn0 dn0 u0 u1 : ℝ}
    (h1 : pcn ≠ 0) (h2 : pdn ≠ 0) (h3 : pc ≠ 0) (h4 : pd ≠ 0) (h5 : p2n ≠ 0)
    (h6 : cn0 ≠ 0) (h7 : dn0 ≠ 0) (h8 : cnk ≠ 0) (h9 : dnk ≠ 0) (h10 : u0 ≠ 0) (h11 : u1 ≠ 0) :
    (pa * pb / ((pcn * cnk / cn0) * (pdn * dnk / dn0))) *
        ((pca * ca) * (pcb * cb) * (pda * da) * (pdb * db) /
          ((pc * cn0) * (pd * dn0) * (p2n * u0 * u1))) =
      (ca * cb * da * db / (cnk * dnk * u0 * u1)) *
        ((pa * pb / (pcn * pdn)) * (pca * pcb * pda * pdb / (pc * pd * p2n))) := by
  field_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private lemma isWZPair_quarterClassicalFbar {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    IsWZPair (quarterClassicalFbar a b c d) (quarterClassicalGbar a b c d) := by
  rw [isWZPair_iff]
  intro n k
  have hcn_k : pochhammer (c + n) k ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hc (n + j) (by push_cast; linear_combination hj)
  have hdn_k : pochhammer (d + n) k ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hd (n + j) (by push_cast; linear_combination hj)
  have hcn : pochhammer c n ≠ 0 := pochhammer_ne_zero fun j _ ↦ hc j
  have hdn : pochhammer d n ≠ 0 := pochhammer_ne_zero fun j _ ↦ hd j
  have hu_pos : 0 < c + d - a - b - 1 := by linarith
  have h2n : pochhammer (c + d - a - b - 1) (2 * n) ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcn0 : c + n ≠ 0 := hc n
  have hdn0 : d + n ≠ 0 := hd n
  have hcnk : c + n + k ≠ 0 := fun hh ↦ hc (n + k) (by push_cast; linear_combination hh)
  have hdnk : d + n + k ≠ 0 := fun hh ↦ hd (n + k) (by push_cast; linear_combination hh)
  have hu2n : c + d - a - b - 1 + 2 * (n : ℝ) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu2n1 : c + d - a - b - 1 + (2 * (n : ℝ) + 1) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsub1 : a + b - c - d - 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsub2 : a + b + 1 - c - d - 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp1 : pochhammer (c + ((n + 1 : ℕ) : ℝ)) k =
      pochhammer (c + n) k * (c + n + k) / (c + n) :=
    (eq_div_iff hcn0).mpr (by rw [mul_comm _ (c + n), pochhammer_add_shift_one])
  have hp2 : pochhammer (d + ((n + 1 : ℕ) : ℝ)) k =
      pochhammer (d + n) k * (d + n + k) / (d + n) :=
    (eq_div_iff hdn0).mpr (by rw [mul_comm _ (d + n), pochhammer_add_shift_one])
  have hF_step : quarterClassicalFbar a b c d (n + 1) k =
      ((c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) /
        ((c + n + k) * (d + n + k) * (c + d - a - b - 1 + 2 * n) *
          (c + d - a - b - 1 + (2 * n + 1)))) *
        quarterClassicalFbar a b c d n k := by
    dsimp only [quarterClassicalFbar]
    push_cast
    rw [show c + ((n : ℝ) + 1) = c + ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      show d + ((n : ℝ) + 1) = d + ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      hp1, hp2, pochhammer_succ c n, pochhammer_succ d n,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      pochhammer_succ (c + d - a - b - 1) (2 * n + 1),
      pochhammer_succ (c + d - a - b - 1) (2 * n),
      pochhammer_succ (c - a) n, pochhammer_succ (c - b) n,
      pochhammer_succ (d - a) n, pochhammer_succ (d - b) n]
    push_cast
    exact quarterClassicalFbar_step_alg hcn_k hdn_k hcn hdn h2n hcn0 hdn0 hcnk hdnk hu2n hu2n1
  have hF_k1 : quarterClassicalFbar a b c d n (k + 1) =
      ((a + k) * (b + k) / ((c + n + k) * (d + n + k))) *
        quarterClassicalFbar a b c d n k := by
    dsimp only [quarterClassicalFbar]
    rw [pochhammer_succ a k, pochhammer_succ b k,
      pochhammer_succ (c + n) k, pochhammer_succ (d + n) k]
    generalize pochhammer a k = pa
    generalize pochhammer b k = pb
    generalize pochhammer (c + n) k = pcn at hcn_k
    generalize pochhammer (d + n) k = pdn at hdn_k
    generalize pochhammer (c - a) n = pca
    generalize pochhammer (c - b) n = pcb
    generalize pochhammer (d - a) n = pda
    generalize pochhammer (d - b) n = pdb
    generalize pochhammer c n = pc at hcn
    generalize pochhammer d n = pd at hdn
    generalize pochhammer (c + d - a - b - 1) (2 * n) = p2n at h2n
    field_simp [hcn_k, hdn_k, hcn, hdn, h2n, hcnk, hdnk]
  have hfrac : ((c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) /
      ((c + n + k) * (d + n + k) * (c + d - a - b - 1 + 2 * n) *
        (c + d - a - b - 1 + (2 * n + 1)))) - 1 =
      (quarterClassicalRbar a b c d n (k + 1) * ((a + k) * (b + k) / ((c + n + k) * (d + n + k))) -
        quarterClassicalRbar a b c d n k) := by
    dsimp only [quarterClassicalRbar]
    push_cast
    generalize (n : ℝ) = nr at hcnk hdnk hu2n hu2n1 hsub1 hsub2 ⊢
    generalize (k : ℝ) = kr at hcnk hdnk ⊢
    have hdenL : (c + nr + kr) * (d + nr + kr) * (c + d - a - b - 1 + 2 * nr) *
        (c + d - a - b - 1 + (2 * nr + 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hcnk hdnk) hu2n) hu2n1
    have hcnkd : (c + nr + kr) * (d + nr + kr) ≠ 0 := mul_ne_zero hcnk hdnk
    have hr12 : 2 * (a + b - c - d - 2 * nr) * (a + b + 1 - c - d - 2 * nr) =
        2 * (c + d - a - b - 1 + 2 * nr) * (c + d - a - b - 1 + (2 * nr + 1)) := by ring
    have hdenR : (2 * (a + b - c - d - 2 * nr) * (a + b + 1 - c - d - 2 * nr)) *
        ((c + nr + kr) * (d + nr + kr)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hsub1) hsub2) hcnkd
    have hL : (c - a + nr) * (c - b + nr) * (d - a + nr) * (d - b + nr) /
        ((c + nr + kr) * (d + nr + kr) * (c + d - a - b - 1 + 2 * nr) *
          (c + d - a - b - 1 + (2 * nr + 1))) - 1 =
      ((c - a + nr) * (c - b + nr) * (d - a + nr) * (d - b + nr) -
        (c + nr + kr) * (d + nr + kr) * (c + d - a - b - 1 + 2 * nr) *
          (c + d - a - b - 1 + (2 * nr + 1))) /
        ((c + nr + kr) * (d + nr + kr) * (c + d - a - b - 1 + 2 * nr) *
          (c + d - a - b - 1 + (2 * nr + 1))) := div_sub_one hdenL
    have hrhs : (((a + b + c + 1) ^ 2 - (a + b + c + d + nr + (kr + 1)) ^ 2 +
          (a + b + d + 1) ^ 2 - (a + c + d + nr + 1) ^ 2 - (b + c + d + nr + 1) ^ 2 +
          (2 * c + 2 * d + 3 * nr + (kr + 1)) ^ 2) /
          (2 * (a + b - c - d - 2 * nr) * (a + b + 1 - c - d - 2 * nr)) *
          ((a + kr) * (b + kr) / ((c + nr + kr) * (d + nr + kr))) -
        ((a + b + c + 1) ^ 2 - (a + b + c + d + nr + kr) ^ 2 + (a + b + d + 1) ^ 2 -
          (a + c + d + nr + 1) ^ 2 - (b + c + d + nr + 1) ^ 2 +
          (2 * c + 2 * d + 3 * nr + kr) ^ 2) /
          (2 * (a + b - c - d - 2 * nr) * (a + b + 1 - c - d - 2 * nr))) =
        ((((a + b + c + 1) ^ 2 - (a + b + c + d + nr + (kr + 1)) ^ 2 +
          (a + b + d + 1) ^ 2 - (a + c + d + nr + 1) ^ 2 - (b + c + d + nr + 1) ^ 2 +
          (2 * c + 2 * d + 3 * nr + (kr + 1)) ^ 2) * ((a + kr) * (b + kr))) -
        (((a + b + c + 1) ^ 2 - (a + b + c + d + nr + kr) ^ 2 + (a + b + d + 1) ^ 2 -
          (a + c + d + nr + 1) ^ 2 - (b + c + d + nr + 1) ^ 2 +
          (2 * c + 2 * d + 3 * nr + kr) ^ 2) * ((c + nr + kr) * (d + nr + kr)))) /
          ((2 * (a + b - c - d - 2 * nr) * (a + b + 1 - c - d - 2 * nr)) *
            ((c + nr + kr) * (d + nr + kr))) := by
      have hdenR0 : 2 * (a + b - c - d - 2 * nr) * (a + b + 1 - c - d - 2 * nr) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hsub1) hsub2
      generalize ((a + b + c + 1) ^ 2 - (a + b + c + d + nr + (kr + 1)) ^ 2 +
        (a + b + d + 1) ^ 2 - (a + c + d + nr + 1) ^ 2 - (b + c + d + nr + 1) ^ 2 +
        (2 * c + 2 * d + 3 * nr + (kr + 1)) ^ 2) = P1
      generalize ((a + b + c + 1) ^ 2 - (a + b + c + d + nr + kr) ^ 2 + (a + b + d + 1) ^ 2 -
        (a + c + d + nr + 1) ^ 2 - (b + c + d + nr + 1) ^ 2 +
        (2 * c + 2 * d + 3 * nr + kr) ^ 2) = P0
      generalize 2 * (a + b - c - d - 2 * nr) * (a + b + 1 - c - d - 2 * nr) = D1 at hdenR0
      generalize (c + nr + kr) * (d + nr + kr) = D2 at hcnkd
      generalize (a + kr) * (b + kr) = N2
      field_simp [hdenR0, hcnkd]
    rw [hL, hrhs, div_eq_div_iff hdenL hdenR, hr12]
    ring
  dsimp only [quarterClassicalGbar]
  rw [hF_step, hF_k1]
  have hfact := congrArg (· * quarterClassicalFbar a b c d n k) hfrac
  linear_combination hfact

private lemma pochhammer_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ pochhammer x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma abs_pochhammer_le_abs (a : ℝ) (k : ℕ) : |pochhammer a k| ≤ pochhammer |a| k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ, pochhammer_succ, abs_mul]
    have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    have hk : |a + (k : ℝ)| ≤ |a| + (k : ℝ) := by
      calc |a + (k : ℝ)| ≤ |a| + |(k : ℝ)| := abs_add_le a (k : ℝ)
        _ = |a| + (k : ℝ) := by rw [hk_abs]
    exact mul_le_mul ih hk (abs_nonneg _) (pochhammer_nonneg (abs_nonneg a) k)

private noncomputable def quarterCseq (a b c d : ℝ) (n : ℕ) : ℝ :=
  pochhammer (c - a) n * pochhammer (c - b) n *
    pochhammer (d - a) n * pochhammer (d - b) n /
    (pochhammer c n * pochhammer d n * pochhammer (c + d - a - b - 1) (2 * n))

private lemma quarterCseq_succ {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    quarterCseq a b c d (n + 1) =
      ((c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) /
        ((c + n) * (d + n) * (c + d - a - b - 1 + 2 * n) *
          (c + d - a - b - 1 + (2 * n + 1)))) * quarterCseq a b c d n := by
  have hcn : pochhammer c n ≠ 0 := pochhammer_ne_zero fun j _ ↦ hc j
  have hdn : pochhammer d n ≠ 0 := pochhammer_ne_zero fun j _ ↦ hd j
  have h2n : pochhammer (c + d - a - b - 1) (2 * n) ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcn0 : c + n ≠ 0 := hc n
  have hdn0 : d + n ≠ 0 := hd n
  have hu2n : c + d - a - b - 1 + 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu2n1 : c + d - a - b - 1 + (2 * (n : ℝ) + 1) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp only [quarterCseq]
  rw [pochhammer_succ (c - a) n, pochhammer_succ (c - b) n,
    pochhammer_succ (d - a) n, pochhammer_succ (d - b) n,
    pochhammer_succ c n, pochhammer_succ d n,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    pochhammer_succ (c + d - a - b - 1) (2 * n + 1),
    pochhammer_succ (c + d - a - b - 1) (2 * n)]
  push_cast
  rw [div_mul_div_comm]
  congr 1 <;> ring

private lemma quarterClassicalNum_le (a b c d : ℝ) (n k : ℕ) :
    |((a + b + c + 1) ^ 2 - (a + b + c + d + n + k) ^ 2 + (a + b + d + 1) ^ 2 -
        (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 +
        (2 * c + 2 * d + 3 * n + k) ^ 2)| ≤
      2 * (10 * (|a| + |b| + |c| + |d| + 10) ^ 2) * ((n : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) := by
  have hrew : ((a + b + c + 1) ^ 2 - (a + b + c + d + n + k) ^ 2 + (a + b + d + 1) ^ 2 -
      (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n + k) ^ 2) =
      ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 + (a + b + d + 1) ^ 2 -
        (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n) ^ 2 -
        (2 * (c + d + 2 * n - a - b))) +
        (2 * (c + d + 2 * n - a - b)) * ((k : ℝ) + 1) := by ring
  set S : ℝ := |a| + |b| + |c| + |d| + 1
  have hS1 : 1 ≤ S := by
    dsimp only [S]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  have hS_nn : 0 ≤ S := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hS_add : ∀ t : ℝ, t ≤ S + (n : ℝ) → t ≤ (S + 1) * ((n : ℝ) + 1) := fun t ht ↦ by
    have h_n : (n : ℝ) ≤ (S + 1) * (n : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith)
    calc t ≤ S + (n : ℝ) := ht
      _ ≤ (S + 1) + (S + 1) * (n : ℝ) := by linarith
      _ = (S + 1) * ((n : ℝ) + 1) := by ring
  have hA : |a + b + c + 1| ≤ (S + 1) * ((n : ℝ) + 1) := by
    have s1 := abs_add_le (a + b + c) (1 : ℝ)
    have s2 := abs_add_le (a + b) c
    have s3 := abs_add_le a b
    rw [abs_one] at s1
    exact hS_add _ (by dsimp only [S]; linarith [abs_nonneg d, Nat.cast_nonneg (α := ℝ) n])
  have hB' : |a + b + c + d + n| ≤ (S + 1) * ((n : ℝ) + 1) := by
    have s1 := abs_add_le (a + b + c + d) (n : ℝ)
    have s2 := abs_add_le (a + b + c) d
    have s3 := abs_add_le (a + b) c
    have s4 := abs_add_le a b
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at s1
    exact hS_add _ (by dsimp only [S]; linarith)
  have hC' : |a + b + d + 1| ≤ (S + 1) * ((n : ℝ) + 1) := by
    have s1 := abs_add_le (a + b + d) (1 : ℝ)
    have s2 := abs_add_le (a + b) d
    have s3 := abs_add_le a b
    rw [abs_one] at s1
    exact hS_add _ (by dsimp only [S]; linarith [abs_nonneg c, Nat.cast_nonneg (α := ℝ) n])
  have hD' : |a + c + d + n + 1| ≤ (S + 1) * ((n : ℝ) + 1) := by
    have s1 := abs_add_le (a + c + d + n) (1 : ℝ)
    have s2 := abs_add_le (a + c + d) (n : ℝ)
    have s3 := abs_add_le (a + c) d
    have s4 := abs_add_le a c
    rw [abs_one] at s1
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at s2
    exact hS_add _ (by dsimp only [S]; linarith [abs_nonneg b])
  have hE' : |b + c + d + n + 1| ≤ (S + 1) * ((n : ℝ) + 1) := by
    have s1 := abs_add_le (b + c + d + n) (1 : ℝ)
    have s2 := abs_add_le (b + c + d) (n : ℝ)
    have s3 := abs_add_le (b + c) d
    have s4 := abs_add_le b c
    rw [abs_one] at s1
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at s2
    exact hS_add _ (by dsimp only [S]; linarith [abs_nonneg a])
  have hF' : |2 * c + 2 * d + 3 * n| ≤ (2 * S + 3) * ((n : ℝ) + 1) := by
    have h2c : |2 * c| = 2 * |c| := by rw [abs_mul, abs_of_pos zero_lt_two]
    have h2d : |2 * d| = 2 * |d| := by rw [abs_mul, abs_of_pos zero_lt_two]
    have h3n : |3 * (n : ℝ)| = 3 * n := abs_of_nonneg (by positivity)
    have s1 := abs_add_le (2 * c + 2 * d) (3 * (n : ℝ))
    have s2 := abs_add_le (2 * c) (2 * d)
    have ht : |2 * c + 2 * d + 3 * n| ≤ 2 * S + 3 * n := by
      dsimp only [S]; linarith [abs_nonneg a, abs_nonneg b]
    have h_n : 3 * (n : ℝ) ≤ (2 * S + 3) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    calc |2 * c + 2 * d + 3 * n| ≤ 2 * S + 3 * n := ht
      _ ≤ (2 * S + 3) + (2 * S + 3) * n := by linarith
      _ = (2 * S + 3) * ((n : ℝ) + 1) := by ring
  have hlin_coef : |2 * (c + d + 2 * (n : ℝ) - a - b)| ≤ (2 * S + 4) * ((n : ℝ) + 1) := by
    have h2 : |2 * (c + d + 2 * (n : ℝ) - a - b)| = 2 * |c + d + 2 * (n : ℝ) - a - b| := by
      rw [abs_mul, abs_of_pos zero_lt_two]
    have s1 := abs_sub (c + d + 2 * (n : ℝ)) a
    have s2 := abs_sub (c + d + 2 * (n : ℝ) - a) b
    have s3 := abs_add_le (c + d) (2 * (n : ℝ))
    have s4 := abs_add_le c d
    have h2n : |2 * (n : ℝ)| = 2 * (n : ℝ) := abs_of_nonneg (by positivity)
    have ht : |2 * (c + d + 2 * (n : ℝ) - a - b)| ≤ 2 * S + 4 * n := by
      dsimp only [S]; linarith
    have h_n : 4 * (n : ℝ) ≤ (2 * S + 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    calc |2 * (c + d + 2 * (n : ℝ) - a - b)| ≤ 2 * S + 4 * n := ht
      _ ≤ (2 * S + 4) + (2 * S + 4) * n := by linarith
      _ = (2 * S + 4) * ((n : ℝ) + 1) := by ring
  have hp0_le : |(a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 + (a + b + d + 1) ^ 2 -
      (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n) ^ 2| ≤
      ((S + 1) ^ 2 * 5 + (2 * S + 3) ^ 2) * ((n : ℝ) + 1) ^ 2 := by
    have ha2 : |(a + b + c + 1) ^ 2| ≤ ((S + 1) * ((n : ℝ) + 1)) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
    have hb2 : |(a + b + c + d + n) ^ 2| ≤ ((S + 1) * ((n : ℝ) + 1)) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hB' 2
    have hc2 : |(a + b + d + 1) ^ 2| ≤ ((S + 1) * ((n : ℝ) + 1)) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hC' 2
    have hd2 : |(a + c + d + n + 1) ^ 2| ≤ ((S + 1) * ((n : ℝ) + 1)) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hD' 2
    have he2 : |(b + c + d + n + 1) ^ 2| ≤ ((S + 1) * ((n : ℝ) + 1)) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hE' 2
    have hf2 : |(2 * c + 2 * d + 3 * n) ^ 2| ≤ ((2 * S + 3) * ((n : ℝ) + 1)) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hF' 2
    have s1 := abs_add_le ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 +
      (a + b + d + 1) ^ 2 - (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2)
      ((2 * c + 2 * d + 3 * n) ^ 2)
    have s2 := abs_sub ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 +
      (a + b + d + 1) ^ 2 - (a + c + d + n + 1) ^ 2) ((b + c + d + n + 1) ^ 2)
    have s3 := abs_sub ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 +
      (a + b + d + 1) ^ 2) ((a + c + d + n + 1) ^ 2)
    have s4 := abs_add_le ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2)
      ((a + b + d + 1) ^ 2)
    have s5 := abs_sub ((a + b + c + 1) ^ 2) ((a + b + c + d + n) ^ 2)
    linarith
  have hn1_sq : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [pow_two]; exact le_mul_of_one_le_right (by positivity) hn1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hrew]
  have htot := abs_add_le
    ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 + (a + b + d + 1) ^ 2 -
      (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n) ^ 2 -
      (2 * (c + d + 2 * n - a - b)))
    (2 * (c + d + 2 * n - a - b) * ((k : ℝ) + 1))
  have hsub_t := abs_sub
    ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 + (a + b + d + 1) ^ 2 -
      (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n) ^ 2)
    (2 * (c + d + 2 * (n : ℝ) - a - b))
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1)] at htot
  have h1 : |2 * (c + d + 2 * (n : ℝ) - a - b)| ≤ (2 * S + 4) * ((n : ℝ) + 1) ^ 2 :=
    hlin_coef.trans (mul_le_mul_of_nonneg_left hn1_sq (by linarith))
  have h1k := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)
  have hC1 : 0 ≤ (S + 1) ^ 2 * 5 + (2 * S + 3) ^ 2 := by positivity
  have hC2 : 0 ≤ 2 * S + 4 := by linarith
  have hN2 : 0 ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
  have hM_bound2 : (S + 1) ^ 2 * 5 + (2 * S + 3) ^ 2 + (2 * S + 4) + (2 * S + 4) ≤
      2 * (10 * (S + 9) ^ 2) := by
    have hpos : 0 ≤ 11 * S ^ 2 + 334 * S + 1598 := by positivity
    linarith
  have hMS : 10 * (|a| + |b| + |c| + |d| + 10) ^ 2 = 10 * (S + 9) ^ 2 := by dsimp only [S]; ring
  rw [hMS]
  have hA1 : ((S + 1) ^ 2 * 5 + (2 * S + 3) ^ 2) * ((n : ℝ) + 1) ^ 2 ≤
      ((S + 1) ^ 2 * 5 + (2 * S + 3) ^ 2) * ((n : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) :=
    le_mul_of_one_le_right (mul_nonneg hC1 hN2) hk1
  have hA2 : (2 * S + 4) * ((n : ℝ) + 1) ^ 2 ≤
      (2 * S + 4) * ((n : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) :=
    le_mul_of_one_le_right (mul_nonneg hC2 hN2) hk1
  have hM_tot : (((S + 1) ^ 2 * 5 + (2 * S + 3) ^ 2) + (2 * S + 4) + (2 * S + 4)) *
      ((n : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ≤
      2 * (10 * (S + 9) ^ 2) * ((n : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_bound2 hN2) (by linarith)
  linarith

/-- **Classical `q → 1` WZ Theorem (Section 4.1)**:
for real parameters `a, b, c, d : ℝ` with `a + b + 1 < c + d` and
`∀ m : ℕ, c + m ≠ 0 ∧ d + m ≠ 0`, expresses `(a + b - c - d) * (a + b + 1 - c - d) *
₃F₂(a, b, 1; c, d | 1)` as the accelerated `1 / 4`-rate classical series with polynomial
factor `quarterClassicalPoly a b c d n`. -/
theorem theoremquarter_classical {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (c - a) n * pochhammer (c - b) n *
          pochhammer (d - a) n * pochhammer (d - b) n /
          (pochhammer c n * pochhammer d n *
            pochhammer ((c + d - a - b + 1) / 2) n *
            pochhammer ((c + d - a - b + 2) / 2) n)) *
        quarterClassicalPoly a b c d n)
      ((a + b - c - d) * (a + b + 1 - c - d) *
        ∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) := by
  let Cseq : ℕ → ℝ := quarterCseq a b c d
  have hC_sum_poly : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 * |Cseq n|) := by
    let fac : ℕ → ℝ := fun n ↦
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 3 *
        |(c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) /
          ((c + n) * (d + n) * (c + d - a - b - 1 + 2 * n) *
            (c + d - a - b - 1 + (2 * n + 1)))|
    have hfac_lim : Tendsto fac atTop (𝓝 (1 / 4 : ℝ)) := by
      have hn1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at h
        exact h.congr fun n ↦ by
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn]; ring
      have hlin : ∀ α : ℝ, Tendsto (fun n : ℕ ↦ (α + (n : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
        fun α ↦ by
          have h : Tendsto (fun n : ℕ ↦ 1 + (α - 1) / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [add_zero] at h
          exact h.congr fun n ↦ by
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn]; ring
      have hlin2 : ∀ α : ℝ, Tendsto (fun n : ℕ ↦ (α + 2 * (n : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 2) :=
        fun α ↦ by
          have h : Tendsto (fun n : ℕ ↦ 2 + (α - 2) / ((n : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [add_zero] at h
          exact h.congr fun n ↦ by
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn]; ring
      have hnum := (((hlin (c - a)).mul (hlin (c - b))).mul (hlin (d - a))).mul (hlin (d - b))
      have hden := (((hlin c).mul (hlin d)).mul (hlin2 (c + d - a - b - 1))).mul
        (hlin2 (c + d - a - b))
      have hq := (hnum.div hden (by norm_num)).abs
      have htot := (hn1.pow 3).mul hq
      rw [one_pow, one_mul,
        show |(1 * 1 * 1 * 1 / (1 * 1 * 2 * 2) : ℝ)| = 1 / 4 by norm_num] at htot
      refine htot.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n _
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [fac, Pi.div_apply]
      congr 2
      have hu : c + d - a - b - 1 + (2 * (n : ℝ) + 1) = c + d - a - b + 2 * (n : ℝ) := by ring
      rw [hu]
      field_simp [hn]
    have hstep : ∀ᶠ n : ℕ in atTop,
        (((n + 1 : ℕ) : ℝ) + 1) ^ 3 * |Cseq (n + 1)| =
          fac n * (((n : ℝ) + 1) ^ 3 * |Cseq n|) := by
      refine Eventually.of_forall fun n ↦ ?_
      have hC_step : Cseq (n + 1) =
          ((c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) /
            ((c + n) * (d + n) * (c + d - a - b - 1 + 2 * n) *
              (c + d - a - b - 1 + (2 * n + 1)))) * Cseq n :=
        quarterCseq_succ hconv hc hd n
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [fac]
      rw [hC_step, abs_mul]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      field_simp [hn1]
    have hsn := summable_norm_of_tendsto_factor_lt_one
      (f := fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 * |Cseq n|)
      (by rw [Real.norm_eq_abs]; norm_num : ‖(1 / 4 : ℝ)‖ < 1) hfac_lim hstep
    exact hsn.congr fun n ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) 3) (abs_nonneg _))]
  have hC_zero : Tendsto Cseq atTop (𝓝 0) := by
    have hlim := hC_sum_poly.tendsto_atTop_zero
    have h0 : Tendsto (fun n : ℕ ↦ |Cseq n|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ by
        have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact le_mul_of_one_le_left (abs_nonneg _) h1) hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h0)
  have hF_col : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ quarterClassicalFbar a b c d N k) atTop (𝓝 0) := by
    intro k
    have hden_ge1 : ∀ᶠ N : ℕ in atTop,
        (1 : ℝ) ≤ |pochhammer (c + N) k * pochhammer (d + N) k| := by
      obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, |c| + 1 ≤ N₁ ∧ |d| + 1 ≤ N₁ :=
        ⟨Nat.ceil (max (|c| + 1) (|d| + 1)), by
          have := Nat.le_ceil (max (|c| + 1) (|d| + 1))
          exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩⟩
      refine eventually_atTop.mpr ⟨N₁, fun N hN ↦ ?_⟩
      have hN' : (N₁ : ℝ) ≤ N := Nat.cast_le.mpr hN
      have hc1 : 1 ≤ c + N := by linarith [neg_le_abs c, hN₁.1]
      have hd1 : 1 ≤ d + N := by linarith [neg_le_abs d, hN₁.2]
      have hpoch_ge1 : ∀ {x : ℝ}, 1 ≤ x → 1 ≤ pochhammer x k := by
        intro x hx
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pochhammer_succ]
          exact one_le_mul_of_one_le_of_one_le ih (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hp1 : 1 ≤ pochhammer (c + N) k := hpoch_ge1 hc1
      have hp2 : 1 ≤ pochhammer (d + N) k := hpoch_ge1 hd1
      rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      exact one_le_mul_of_one_le_of_one_le hp1 hp2
    have hlim : Tendsto (fun N : ℕ ↦ |pochhammer a k * pochhammer b k| * |Cseq N|) atTop (𝓝 0) := by
      simpa only [mul_zero, abs_zero] using hC_zero.abs.const_mul |pochhammer a k * pochhammer b k|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (by
        filter_upwards [hden_ge1] with N hN
        dsimp only [quarterClassicalFbar, Cseq]
        rw [abs_mul, abs_div]
        exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hN) (abs_nonneg _)) hlim
  have hF0_sum : Summable (fun k : ℕ ↦ quarterClassicalFbar a b c d 0 k) := by
    refine (summable_abs_pochhammer_ratio hc hd hconv).of_abs.congr fun k ↦ ?_
    simp only [quarterClassicalFbar, Nat.cast_zero, add_zero, mul_zero, pochhammer_zero,
      div_one, mul_one]
  have hG_lim : ∀ n : ℕ, Tendsto (fun k : ℕ ↦ quarterClassicalGbar a b c d n k) atTop (𝓝 0) := by
    intro n
    have hcn_k : ∀ k : ℕ, c + n + k ≠ 0 := fun k ↦ by
      simpa [Nat.cast_add, add_assoc] using hc (n + k)
    have hdn_k : ∀ k : ℕ, d + n + k ≠ 0 := fun k ↦ by
      simpa [Nat.cast_add, add_assoc] using hd (n + k)
    have hab_n : a + b + 1 < (c + n) + (d + n) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlim0 := (tendsto_pochhammer_ratio_zero (a := a) (b := b)
      hcn_k hdn_k (by linarith)).const_mul
      (Cseq n * (((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 + (a + b + d + 1) ^ 2 -
        (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n) ^ 2 -
        (2 * (c + d + 2 * n - a - b))) /
        (2 * (a + b - c - d - 2 * n) * (a + b + 1 - c - d - 2 * n))))
    have hlim1 := (tendsto_add_one_mul_pochhammer_ratio_zero hcn_k hdn_k hab_n).const_mul
      (Cseq n * ((2 * (c + d + 2 * n - a - b)) /
        (2 * (a + b - c - d - 2 * n) * (a + b + 1 - c - d - 2 * n))))
    have hlim_sum := hlim0.add hlim1
    simp only [mul_zero, add_zero] at hlim_sum
    refine hlim_sum.congr fun k ↦ ?_
    dsimp only [quarterClassicalGbar, quarterClassicalRbar, quarterClassicalFbar]
    rw [← show Cseq n = pochhammer (c - a) n * pochhammer (c - b) n *
      pochhammer (d - a) n * pochhammer (d - b) n /
      (pochhammer c n * pochhammer d n * pochhammer (c + d - a - b - 1) (2 * n)) from rfl]
    have hlin : ((a + b + c + 1) ^ 2 - (a + b + c + d + n + k) ^ 2 + (a + b + d + 1) ^ 2 -
        (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n + k) ^ 2) =
        ((a + b + c + 1) ^ 2 - (a + b + c + d + n) ^ 2 + (a + b + d + 1) ^ 2 -
          (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n) ^ 2 -
          (2 * (c + d + 2 * n - a - b))) +
          (2 * (c + d + 2 * n - a - b)) * ((k : ℝ) + 1) := by ring
    generalize Cseq n = cn
    generalize pochhammer a k = pa
    generalize pochhammer b k = pb
    generalize pochhammer (c + n) k = pc
    generalize pochhammer (d + n) k = pd
    generalize 2 * (a + b - c - d - 2 * (n : ℝ)) * (a + b + 1 - c - d - 2 * (n : ℝ)) = den
    rw [hlin]
    ring
  let x₀ : ℝ := max (max (|a| + 2 - c) (|b| + 1 - d)) ((a + b + 2 - c - d) / 2)
  obtain ⟨N₀, hN₀_c, hN₀_d, hN₀_den⟩ :
      ∃ N₀ : ℕ, |a| + 2 ≤ c + N₀ ∧ |b| + 1 ≤ d + N₀ ∧ 1 ≤ c + d + 2 * (N₀ : ℝ) - a - b - 1 := by
    refine ⟨Nat.ceil x₀, ?_, ?_, ?_⟩
    · have h := (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_ceil x₀))
      linarith
    · have h := (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_ceil x₀))
      linarith
    · have h := (le_max_right _ _).trans (Nat.le_ceil x₀)
      linarith
  let M₀ : ℝ := 10 * (|a| + |b| + |c| + |d| + 10) ^ 2
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  let B : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * (|c| + (n : ℝ) + 1) * M₀ * |Cseq n|
  have hB_sum : Summable B := by
    have hconst : Summable (fun n : ℕ ↦ ((|c| + 1) * M₀) * (((n : ℝ) + 1) ^ 3 * |Cseq n|)) :=
      hC_sum_poly.mul_left ((|c| + 1) * M₀)
    have hB_le : ∀ n : ℕ,
        ‖B n‖ ≤ ((|c| + 1) * M₀) * (((n : ℝ) + 1) ^ 3 * |Cseq n|) := fun n ↦ by
      have hB_nn : 0 ≤ B n := by dsimp only [B]; positivity
      rw [Real.norm_of_nonneg hB_nn]
      dsimp only [B]
      have hc1 : |c| + (n : ℝ) + 1 ≤ (|c| + 1) * ((n : ℝ) + 1) := by
        have h_n : (n : ℝ) ≤ (|c| + 1) * (n : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith [abs_nonneg c])
        linarith
      calc
        ((n : ℝ) + 1) ^ 2 * (|c| + (n : ℝ) + 1) * M₀ * |Cseq n|
            ≤ ((n : ℝ) + 1) ^ 2 * ((|c| + 1) * ((n : ℝ) + 1)) * M₀ * |Cseq n| := by
              gcongr
        _ = ((|c| + 1) * M₀) * (((n : ℝ) + 1) ^ 3 * |Cseq n|) := by ring
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [B]; positivity) (fun n ↦ ?_) hconst
    simpa only [Real.norm_of_nonneg (show 0 ≤ B n by dsimp only [B]; positivity)] using hB_le n
  have hdom : ∀ n ≥ N₀, ∀ k : ℕ, ‖quarterClassicalGbar a b c d n k‖ ≤ B n := by
    intro n hn k
    have hn' : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hcu : 1 < c + n := by linarith [abs_nonneg a]
    have hdv : 0 < d + n := by linarith [abs_nonneg b]
    have hstep : ∀ j < k, (|a| + (j : ℝ)) * (|b| + (j : ℝ)) ≤
        (c + (n : ℝ) - 1 + (j : ℝ)) * (d + (n : ℝ) + (j : ℝ)) := fun j _ ↦ by
      have h1 : |a| + (j : ℝ) ≤ c + (n : ℝ) - 1 + (j : ℝ) := by linarith
      have h2 : |b| + (j : ℝ) ≤ d + (n : ℝ) + (j : ℝ) := by linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hbound := add_one_mul_pochhammer_ratio_le hcu hdv k (fun j _ ↦ by positivity) hstep
    have hc_pos : 0 < pochhammer (c + n) k := pochhammer_pos (by linarith) k
    have hd_pos : 0 < pochhammer (d + n) k := pochhammer_pos (by linarith) k
    have hratio_abs : ((k : ℝ) + 1) * |pochhammer a k * pochhammer b k /
        (pochhammer (c + n) k * pochhammer (d + n) k)| ≤ c + n := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hc_pos hd_pos)]
      have hnum_abs : |pochhammer a k| * |pochhammer b k| ≤ pochhammer |a| k * pochhammer |b| k :=
        mul_le_mul (abs_pochhammer_le_abs a k) (abs_pochhammer_le_abs b k)
          (abs_nonneg _) (pochhammer_nonneg (abs_nonneg a) k)
      exact (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hnum_abs (mul_pos hc_pos hd_pos).le)
        (by positivity)).trans hbound
    have hden_ge : 2 ≤
        |2 * (a + b - c - d - 2 * (n : ℝ)) * (a + b + 1 - c - d - 2 * (n : ℝ))| := by
      have hs1 : 1 ≤ c + d + 2 * (n : ℝ) - a - b := by linarith
      have hs2 : 1 ≤ c + d + 2 * (n : ℝ) - a - b - 1 := by linarith
      have heq1 : |a + b - c - d - 2 * (n : ℝ)| = c + d + 2 * (n : ℝ) - a - b := by
        rw [abs_of_nonpos (by linarith)]; ring
      have heq2 : |a + b + 1 - c - d - 2 * (n : ℝ)| = c + d + 2 * (n : ℝ) - a - b - 1 := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), heq1, heq2]
      exact (le_mul_of_one_le_right (by positivity) hs2).trans' (by linarith)
    have hnum_le : |((a + b + c + 1) ^ 2 - (a + b + c + d + n + k) ^ 2 + (a + b + d + 1) ^ 2 -
        (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n + k) ^ 2)| ≤
        2 * M₀ * ((n : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) :=
      quarterClassicalNum_le a b c d n k
    dsimp only [quarterClassicalGbar, quarterClassicalRbar, quarterClassicalFbar, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul (pochhammer a k * pochhammer b k / _)]
    have hcn_abs : c + (n : ℝ) ≤ |c| + (n : ℝ) + 1 := by linarith [le_abs_self c]
    have hG_div : |((a + b + c + 1) ^ 2 - (a + b + c + d + n + k) ^ 2 + (a + b + d + 1) ^ 2 -
          (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 + (2 * c + 2 * d + 3 * n + k) ^ 2) /
          (2 * (a + b - c - d - 2 * (n : ℝ)) * (a + b + 1 - c - d - 2 * (n : ℝ)))| *
          |pochhammer a k * pochhammer b k / (pochhammer (c + n) k * pochhammer (d + n) k)| ≤
          ((n : ℝ) + 1) ^ 2 * (|c| + (n : ℝ) + 1) * M₀ := by
      have hdiv_le : |((a + b + c + 1) ^ 2 - (a + b + c + d + n + k) ^ 2 + (a + b + d + 1) ^ 2 -
            (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 +
            (2 * c + 2 * d + 3 * n + k) ^ 2) /
            (2 * (a + b - c - d - 2 * (n : ℝ)) * (a + b + 1 - c - d - 2 * (n : ℝ)))| ≤
            2 * M₀ * ((n : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) / 2 := by
        rw [abs_div]
        exact div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      calc
        |((a + b + c + 1) ^ 2 - (a + b + c + d + n + k) ^ 2 + (a + b + d + 1) ^ 2 -
            (a + c + d + n + 1) ^ 2 - (b + c + d + n + 1) ^ 2 +
            (2 * c + 2 * d + 3 * n + k) ^ 2) /
            (2 * (a + b - c - d - 2 * (n : ℝ)) * (a + b + 1 - c - d - 2 * (n : ℝ)))| *
            |pochhammer a k * pochhammer b k / (pochhammer (c + n) k * pochhammer (d + n) k)|
            ≤ (2 * M₀ * ((n : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) / 2) *
                |pochhammer a k * pochhammer b k /
                  (pochhammer (c + n) k * pochhammer (d + n) k)| :=
              mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _)
        _ = M₀ * ((n : ℝ) + 1) ^ 2 *
              (((k : ℝ) + 1) * |pochhammer a k * pochhammer b k /
                (pochhammer (c + n) k * pochhammer (d + n) k)|) := by ring
        _ ≤ M₀ * ((n : ℝ) + 1) ^ 2 * (c + (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hratio_abs (by positivity)
        _ ≤ M₀ * ((n : ℝ) + 1) ^ 2 * (|c| + (n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hcn_abs (by positivity)
        _ = ((n : ℝ) + 1) ^ 2 * (|c| + (n : ℝ) + 1) * M₀ := by ring
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hG_div (abs_nonneg (Cseq n))
  obtain ⟨hcol_sum, hGK⟩ := tendsto_tsum_zero_of_eventually_dominated hG_lim hB_sum hdom
  have hwz := hasSum_wz_of_tendsto_zero (isWZPair_quarterClassicalFbar hconv hc hd)
    hF0_sum hF_col hcol_sum hGK
  have hpref_ne : (a + b - c - d) * (a + b + 1 - c - d) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  have hwz' : HasSum
      (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k))
      (∑' n : ℕ, quarterClassicalGbar a b c d n 0) := by
    refine hwz.congr_fun fun k ↦ ?_
    simp only [quarterClassicalFbar, Nat.cast_zero, add_zero, mul_zero, pochhammer_zero,
      div_one, mul_one]
  have hG0_sum : HasSum (fun n : ℕ ↦ quarterClassicalGbar a b c d n 0)
      (∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) :=
    hwz'.tsum_eq ▸ (hcol_sum 0).hasSum
  refine (hG0_sum.mul_left ((a + b - c - d) * (a + b + 1 - c - d))).congr_fun fun n ↦ Eq.symm ?_
  dsimp only [quarterClassicalGbar, quarterClassicalRbar, quarterClassicalFbar,
    quarterClassicalPoly]
  have hu_pos : 0 < c + d - a - b - 1 := by linarith
  have h2n_ne : pochhammer (c + d - a - b - 1) (2 * n) ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcn_ne : pochhammer c n ≠ 0 := pochhammer_ne_zero fun j _ ↦ hc j
  have hdn_ne : pochhammer d n ≠ 0 := pochhammer_ne_zero fun j _ ↦ hd j
  have hshift : pochhammer (c + d - a - b - 1) (2 * n) *
      (2 * (a + b - c - d - 2 * (n : ℝ)) * (a + b + 1 - c - d - 2 * (n : ℝ))) =
      2 * (a + b - c - d) * (a + b + 1 - c - d) *
        (4 ^ n * pochhammer ((c + d - a - b + 1) / 2) n *
          pochhammer ((c + d - a - b + 2) / 2) n) := by
    have hu2 : pochhammer (c + d - a - b - 1) (2 * n + 2) =
        pochhammer (c + d - a - b - 1) (2 * n) *
          ((c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b - 1 + (2 * (n : ℝ) + 1))) := by
      rw [pochhammer_succ, pochhammer_succ, mul_assoc]; push_cast; rfl
    have hu2' : pochhammer (c + d - a - b - 1) (2 * n + 2) =
        (c + d - a - b - 1) * (c + d - a - b) *
          pochhammer (c + d - a - b + 1) (2 * n) := by
      rw [show 2 * n + 2 = 2 + 2 * n by omega, pochhammer_add, pochhammer_succ, pochhammer_one]
      push_cast
      rw [show c + d - a - b - 1 + 1 = c + d - a - b by ring,
        show c + d - a - b - 1 + 2 = c + d - a - b + 1 by ring]
    have hdup := pochhammer_two_mul (c + d - a - b + 1) n
    rw [show (c + d - a - b + 1 + 1) / 2 = (c + d - a - b + 2) / 2 by ring] at hdup
    have heq := hu2.symm.trans hu2'
    rw [hdup] at heq
    linear_combination 2 * heq
  have hd_q2 : pochhammer ((c + d - a - b + 1) / 2) n *
      pochhammer ((c + d - a - b + 2) / 2) n ≠ 0 := by
    exact mul_ne_zero
      (pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
      (pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
  simp only [Nat.cast_zero, add_zero, pochhammer_zero, one_mul, div_one]
  generalize pochhammer (c - a) n * pochhammer (c - b) n *
    pochhammer (d - a) n * pochhammer (d - b) n = Pnum
  generalize pochhammer c n = pc at hcn_ne
  generalize pochhammer d n = pd at hdn_ne
  generalize ((a + b + c + 1) ^ 2 - (a + b + c + d + (n : ℝ)) ^ 2 + (a + b + d + 1) ^ 2 -
    (a + c + d + (n : ℝ) + 1) ^ 2 - (b + c + d + (n : ℝ) + 1) ^ 2 +
    (2 * c + 2 * d + 3 * (n : ℝ)) ^ 2) = Ppoly
  calc
    (a + b - c - d) * (a + b + 1 - c - d) *
        ((Ppoly / (2 * (a + b - c - d - 2 * (n : ℝ)) * (a + b + 1 - c - d - 2 * (n : ℝ)))) *
          (Pnum / (pc * pd * pochhammer (c + d - a - b - 1) (2 * n))))
        = (a + b - c - d) * (a + b + 1 - c - d) * Ppoly * Pnum /
            (pc * pd * (pochhammer (c + d - a - b - 1) (2 * n) *
              (2 * (a + b - c - d - 2 * (n : ℝ)) * (a + b + 1 - c - d - 2 * (n : ℝ))))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    _ = (a + b - c - d) * (a + b + 1 - c - d) * Ppoly * Pnum /
          (pc * pd * (2 * (a + b - c - d) * (a + b + 1 - c - d) *
            (4 ^ n * pochhammer ((c + d - a - b + 1) / 2) n *
              pochhammer ((c + d - a - b + 2) / 2) n))) := by rw [hshift]
    _ = (1 / 4 : ℝ) ^ n *
          (Pnum / (pc * pd * pochhammer ((c + d - a - b + 1) / 2) n *
            pochhammer ((c + d - a - b + 2) / 2) n)) * (Ppoly / 2) := by
          generalize pochhammer ((c + d - a - b + 1) / 2) n = q1 at hd_q2
          generalize pochhammer ((c + d - a - b + 2) / 2) n = q2 at hd_q2
          have hq1 : q1 ≠ 0 := left_ne_zero_of_mul hd_q2
          have hq2 : q2 ≠ 0 := right_ne_zero_of_mul hd_q2
          have hpref1 : a + b - c - d ≠ 0 := left_ne_zero_of_mul hpref_ne
          have hpref2 : a + b + 1 - c - d ≠ 0 := right_ne_zero_of_mul hpref_ne
          rw [one_div, inv_pow]
          field_simp [hcn_ne, hdn_ne, hq1, hq2, hpref1, hpref2]

private lemma pochhammer_ratio_succ_step {a : ℝ} (ha0 : a ≠ 0) (ha : ∀ j : ℕ, a + 1 + j ≠ 0)
    (n : ℕ) :
    pochhammer a n / pochhammer (a + 1) n = a / (a + n) := by
  have hden : pochhammer (a + 1) n ≠ 0 := pochhammer_ne_zero fun j _ ↦ ha j
  have han : a + n ≠ 0 := by
    cases n with
    | zero => simpa using ha0
    | succ m => simpa [Nat.cast_succ, add_assoc, add_comm, add_left_comm] using ha m
  rw [div_eq_div_iff hden han]
  exact (pochhammer_succ a n).symm.trans (pochhammer_succ_left a n)

private lemma pochhammer_one_div_two (n : ℕ) :
    pochhammer (1 : ℝ) n / pochhammer (2 : ℝ) n = 1 / ((n : ℝ) + 1) := by
  have h := pochhammer_ratio_succ_step (a := (1 : ℝ)) one_ne_zero (fun j ↦ by positivity) n
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
  rw [h, add_comm 1 (n : ℝ)]

private lemma pochhammer_two_thirds_div_five_thirds (n : ℕ) :
    pochhammer (2 / 3 : ℝ) n / pochhammer (5 / 3 : ℝ) n = 2 / (3 * (n : ℝ) + 2) := by
  have h := pochhammer_ratio_succ_step (a := (2 / 3 : ℝ)) (by norm_num) (fun j ↦ by positivity) n
  rw [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num] at h
  rw [h]
  have hd1 : (2 / 3 : ℝ) + n ≠ 0 := by positivity
  have hd2 : 3 * (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hd1, hd2]; ring

private lemma pochhammer_five_sixths_div_eleven_sixths (n : ℕ) :
    pochhammer (5 / 6 : ℝ) n / pochhammer (11 / 6 : ℝ) n = 5 / (6 * (n : ℝ) + 5) := by
  have h := pochhammer_ratio_succ_step (a := (5 / 6 : ℝ)) (by norm_num) (fun j ↦ by positivity) n
  rw [show (5 / 6 : ℝ) + 1 = 11 / 6 by norm_num] at h
  rw [h]
  have hd1 : (5 / 6 : ℝ) + n ≠ 0 := by positivity
  have hd2 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
  field_simp [hd1, hd2]; ring

/-- **Section 3.1 / Example 1 (Ramanujan's `4 / π` formula)**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (1 / 2) n ^ 3 / pochhammer 1 n ^ 3) * (6 * n + 1))`
`(4 / π)`. -/
theorem ramanujan_quarter_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n * (pochhammer (1 / 2 : ℝ) n ^ 3 / pochhammer (1 : ℝ) n ^ 3) *
        (6 * (n : ℝ) + 1))
      (4 / Real.pi) := by
  have hcl := theoremquarter_classical (a := 1 / 2) (b := 1 / 2) (c := 2) (d := 2) (by norm_num)
    (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_ramanujan_quarter_hypergeom.tsum_eq] at hcl
  have hscale := hcl.mul_left (1 / 24 : ℝ)
  have hval : (1 / 24 : ℝ) * ((1 / 2 + 1 / 2 - 2 - 2) * (1 / 2 + 1 / 2 + 1 - 2 - 2) *
      (16 / Real.pi - 4)) = 4 / Real.pi - 1 := by ring
  rw [hval] at hscale
  have hterm : ∀ n : ℕ,
      (1 / 24 : ℝ) *
          ((1 / 4 : ℝ) ^ n *
            (pochhammer (2 - 1 / 2 : ℝ) n * pochhammer (2 - 1 / 2 : ℝ) n *
              pochhammer (2 - 1 / 2 : ℝ) n * pochhammer (2 - 1 / 2 : ℝ) n /
              (pochhammer (2 : ℝ) n * pochhammer (2 : ℝ) n *
                pochhammer (((2 : ℝ) + 2 - 1 / 2 - 1 / 2 + 1) / 2) n *
                pochhammer (((2 : ℝ) + 2 - 1 / 2 - 1 / 2 + 2) / 2) n)) *
            quarterClassicalPoly (1 / 2) (1 / 2) 2 2 n) =
        (1 / 4 : ℝ) ^ (n + 1) *
          (pochhammer (1 / 2 : ℝ) (n + 1) ^ 3 / pochhammer (1 : ℝ) (n + 1) ^ 3) *
          (6 * ((n + 1 : ℕ) : ℝ) + 1) := fun n ↦ by
    have hnorm : (2 : ℝ) - 1 / 2 = 3 / 2 ∧
        ((2 : ℝ) + 2 - 1 / 2 - 1 / 2 + 1) / 2 = 2 ∧
        ((2 : ℝ) + 2 - 1 / 2 - 1 / 2 + 2) / 2 = 5 / 2 := by norm_num
    have hpoly : quarterClassicalPoly (1 / 2) (1 / 2) 2 2 n =
        (2 * (n : ℝ) + 3) * (6 * (n : ℝ) + 7) / 4 := by
      dsimp only [quarterClassicalPoly]; ring
    have hrat : pochhammer (3 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n = 3 / (2 * (n : ℝ) + 3) := by
      have h := pochhammer_ratio_succ_step (a := (3 / 2 : ℝ)) (by norm_num)
        (fun j ↦ by positivity) n
      rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h
      rw [h]
      have hd1 : (3 / 2 : ℝ) + n ≠ 0 := by positivity
      have hd2 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have h2 : pochhammer (2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
    have h52 : pochhammer (5 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
    have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    rw [hnorm.1, hnorm.2.1, hnorm.2.2, hpoly,
      pochhammer_succ_left (1 / 2 : ℝ) n, pochhammer_succ_left (1 : ℝ) n,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, pow_succ]
    push_cast
    have hrew : pochhammer (3 / 2 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
        pochhammer (3 / 2 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
        (pochhammer (2 : ℝ) n * pochhammer (2 : ℝ) n *
          pochhammer (2 : ℝ) n * pochhammer (5 / 2 : ℝ) n) =
        (pochhammer (3 / 2 : ℝ) n ^ 3 / pochhammer (2 : ℝ) n ^ 3) *
          (pochhammer (3 / 2 : ℝ) n / pochhammer (5 / 2 : ℝ) n) := by
      field_simp [h2, h52]
    rw [hrew, hrat]
    field_simp [h2, h2n3]; ring
  have hsum_shift : HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ (n + 1) *
        (pochhammer (1 / 2 : ℝ) (n + 1) ^ 3 / pochhammer (1 : ℝ) (n + 1) ^ 3) *
        (6 * ((n + 1 : ℕ) : ℝ) + 1))
      (4 / Real.pi - ∑ i ∈ range 1,
        (1 / 4 : ℝ) ^ i * (pochhammer (1 / 2 : ℝ) i ^ 3 / pochhammer (1 : ℝ) i ^ 3) *
          (6 * (i : ℝ) + 1)) := by
    simpa only [sum_range_one, pow_zero, pochhammer_zero, one_pow, div_one, mul_one,
      Nat.cast_zero, mul_zero, zero_add] using hscale.congr_fun fun n ↦ (hterm n).symm
  exact (hasSum_nat_add_iff' (f := fun n : ℕ ↦
    (1 / 4 : ℝ) ^ n * (pochhammer (1 / 2 : ℝ) n ^ 3 / pochhammer (1 : ℝ) n ^ 3) *
      (6 * (n : ℝ) + 1)) 1).mp hsum_shift

/-- **Section 3.2(a) / Example 2 (Fabry--Guillera `π^2 / 4` formula)**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer 1 n ^ 3 / pochhammer (3 / 2) n ^ 3) * (3 * n + 2))`
`(π ^ 2 / 4)`. -/
theorem fabry_guillera_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n * (pochhammer (1 : ℝ) n ^ 3 / pochhammer (3 / 2 : ℝ) n ^ 3) *
        (3 * (n : ℝ) + 2))
      (Real.pi ^ 2 / 4) := by
  have hcl := theoremquarter_classical (a := 1 / 2) (b := 1 / 2) (c := 3 / 2) (d := 3 / 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_odd_basel_hypergeom.tsum_eq] at hcl
  have hval : (1 / 2 + 1 / 2 - 3 / 2 - 3 / 2 : ℝ) * (1 / 2 + 1 / 2 + 1 - 3 / 2 - 3 / 2) *
      (Real.pi ^ 2 / 8) = Real.pi ^ 2 / 4 := by ring
  rw [hval] at hcl
  refine hcl.congr_fun fun n ↦ ?_
  have hnorm : (3 / 2 : ℝ) - 1 / 2 = 1 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 / 2 - 1 / 2 + 1) / 2 = 3 / 2 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 / 2 - 1 / 2 + 2) / 2 = 2 := by norm_num
  have hpoly : quarterClassicalPoly (1 / 2) (1 / 2) (3 / 2) (3 / 2) n =
      ((n : ℝ) + 1) * (3 * (n : ℝ) + 2) := by
    dsimp only [quarterClassicalPoly]; ring
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2 : pochhammer (2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hnorm.1, hnorm.2.1, hnorm.2.2, hpoly]
  have hrew : pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n *
      pochhammer (1 : ℝ) n /
      (pochhammer (3 / 2 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
        pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n) =
      (pochhammer (1 : ℝ) n ^ 3 / pochhammer (3 / 2 : ℝ) n ^ 3) *
        (pochhammer (1 : ℝ) n / pochhammer (2 : ℝ) n) := by
    field_simp [h32, h2]
  rw [hrew, pochhammer_one_div_two]
  field_simp [hn1]

/-- **Section 3.3 / Example 3 (Apéry's `π^2 / 9` formula)**:
`HasSum (fun k ↦ (1 / 4) ^ k * (pochhammer 1 k / pochhammer (3 / 2) k) / (k + 1)) (π ^ 2 / 9)`.
-/
theorem apery_quarter_sum :
    HasSum (fun k : ℕ ↦
      (1 / 4 : ℝ) ^ k * (pochhammer (1 : ℝ) k / pochhammer (3 / 2 : ℝ) k) / ((k : ℝ) + 1))
      (Real.pi ^ 2 / 9) := by
  have hcl := theoremquarter_classical (a := 1) (b := 1) (c := 2) (d := 2) (by norm_num)
    (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_basel_hypergeom.tsum_eq] at hcl
  have hscale := hcl.mul_left (1 / 3 : ℝ)
  have hval : (1 / 3 : ℝ) * ((1 + 1 - 2 - 2) * (1 + 1 + 1 - 2 - 2) * (Real.pi ^ 2 / 6)) =
      Real.pi ^ 2 / 9 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun k ↦ ?_
  have hnorm : (2 : ℝ) - 1 = 1 ∧
      ((2 : ℝ) + 2 - 1 - 1 + 1) / 2 = 3 / 2 ∧
      ((2 : ℝ) + 2 - 1 - 1 + 2) / 2 = 2 := by norm_num
  have hpoly : quarterClassicalPoly 1 1 2 2 k = 3 * ((k : ℝ) + 1) ^ 2 := by
    dsimp only [quarterClassicalPoly]; ring
  have h2 : pochhammer (2 : ℝ) k ≠ 0 := (pochhammer_pos (by norm_num) k).ne'
  have h32 : pochhammer (3 / 2 : ℝ) k ≠ 0 := (pochhammer_pos (by norm_num) k).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hnorm.1, hnorm.2.1, hnorm.2.2, hpoly]
  have hrew : pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k *
      pochhammer (1 : ℝ) k /
      (pochhammer (2 : ℝ) k * pochhammer (2 : ℝ) k *
        pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k) =
      (pochhammer (1 : ℝ) k / pochhammer (3 / 2 : ℝ) k) *
        (pochhammer (1 : ℝ) k / pochhammer (2 : ℝ) k) ^ 3 := by
    field_simp [h2, h32]
  rw [hrew, pochhammer_one_div_two]
  field_simp [hk1]

/-- **Section 4.1 Example 4 (Chu--Zhang Example 84, `6 G`)**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer 1 n ^ 2 / (pochhammer (5 / 4) n * pochhammer (7 / 4) n))`
` * ((6 * n + 5) / (2 * n + 1))) (6 * Real.catalanConstant)`. -/
theorem chu_zhang_ex84_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (1 : ℝ) n ^ 2 /
          (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        ((6 * (n : ℝ) + 5) / (2 * (n : ℝ) + 1)))
      (6 * Real.catalanConstant) := by
  have hcl := theoremquarter_classical (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 3 / 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_catalan_hypergeom.tsum_eq] at hcl
  have hscale := hcl.mul_left 4
  have hval : 4 * ((1 / 2 + 1 - 3 / 2 - 3 / 2 : ℝ) * (1 / 2 + 1 + 1 - 3 / 2 - 3 / 2) *
      (2 * Real.catalanConstant)) = 6 * Real.catalanConstant := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ ?_
  have hnorm : (3 / 2 : ℝ) - 1 / 2 = 1 ∧ (3 / 2 : ℝ) - 1 = 1 / 2 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 / 2 - 1 + 1) / 2 = 5 / 4 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 / 2 - 1 + 2) / 2 = 7 / 4 := by norm_num
  have hpoly : quarterClassicalPoly (1 / 2) 1 (3 / 2) (3 / 2) n =
      (2 * (n : ℝ) + 1) * (6 * (n : ℝ) + 5) / 4 := by
    dsimp only [quarterClassicalPoly]; ring
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2, hpoly]
  have hrew : pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n *
      pochhammer (1 / 2 : ℝ) n /
      (pochhammer (3 / 2 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
        pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n) =
      (pochhammer (1 : ℝ) n ^ 2 / (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) ^ 2 := by
    field_simp [h32, h54, h74]
  rw [hrew, pochhammer_half_div_three_halves]
  field_simp [h2n1]

/-- **Section 4.1 Example 5**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (1 / 6) n * pochhammer (5 / 6) n *`
` pochhammer (3 / 2) n / (pochhammer (1 / 3) n * pochhammer 1 n * pochhammer (4 / 3) n))`
` * (18 * n + 1)) (8 * √3 / 3)`. -/
theorem ramanujan_type_ex5_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 6 : ℝ) n * pochhammer (5 / 6 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
          (pochhammer (1 / 3 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (4 / 3 : ℝ) n)) *
        (18 * (n : ℝ) + 1))
      (8 * Real.sqrt 3 / 3) := by
  have hcl := theoremquarter_classical (a := -1 / 2) (b := 1 / 6) (c := 1 / 3) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom_symm (a := -1 / 2) (b := 1 / 6) (c := 1 / 3)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (1 / 3) * Real.Gamma (1 / 3 - (-1 / 2) - 1 / 6) /
      (Real.Gamma (1 / 3 - (-1 / 2)) * Real.Gamma (1 / 3 - 1 / 6)) = Real.sqrt 3 / 3 := by
    rw [show (1 / 3 : ℝ) - (-1 / 2) - 1 / 6 = 2 / 3 by norm_num,
      show (1 / 3 : ℝ) - (-1 / 2) = 5 / 6 by norm_num,
      show (1 / 3 : ℝ) - 1 / 6 = 1 / 6 by norm_num, gamma_two_thirds, gamma_five_sixths]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG6 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hG3, hG6, hs3, hpi]
    rw [hs3_sq]
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (36 / 5 : ℝ)
  have hval : (36 / 5 : ℝ) *
      ((-1 / 2 + 1 / 6 - 1 / 3 - 1 : ℝ) * (-1 / 2 + 1 / 6 + 1 - 1 / 3 - 1) *
        (Real.sqrt 3 / 3)) = 8 * Real.sqrt 3 / 3 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ ?_
  have hnorm : (1 / 3 : ℝ) - (-1 / 2) = 5 / 6 ∧ (1 / 3 : ℝ) - 1 / 6 = 1 / 6 ∧
      (1 : ℝ) - (-1 / 2) = 3 / 2 ∧ (1 : ℝ) - 1 / 6 = 5 / 6 ∧
      ((1 / 3 : ℝ) + 1 - (-1 / 2) - 1 / 6 + 1) / 2 = 4 / 3 ∧
      ((1 / 3 : ℝ) + 1 - (-1 / 2) - 1 / 6 + 2) / 2 = 11 / 6 := by norm_num
  have hpoly : quarterClassicalPoly (-1 / 2) (1 / 6) (1 / 3) 1 n =
      (6 * (n : ℝ) + 5) * (18 * (n : ℝ) + 1) / 36 := by
    dsimp only [quarterClassicalPoly]; ring
  have h13 : pochhammer (1 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h43 : pochhammer (4 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h116 : pochhammer (11 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h6n5 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2, hpoly]
  have hrew : pochhammer (5 / 6 : ℝ) n * pochhammer (1 / 6 : ℝ) n *
      pochhammer (3 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
      (pochhammer (1 / 3 : ℝ) n * pochhammer (1 : ℝ) n *
        pochhammer (4 / 3 : ℝ) n * pochhammer (11 / 6 : ℝ) n) =
      (pochhammer (1 / 6 : ℝ) n * pochhammer (5 / 6 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
        (pochhammer (1 / 3 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (4 / 3 : ℝ) n)) *
        (pochhammer (5 / 6 : ℝ) n / pochhammer (11 / 6 : ℝ) n) := by
    field_simp [h13, h1, h43, h116]
  rw [hrew, pochhammer_five_sixths_div_eleven_sixths]
  field_simp [h6n5]

/-- **Section 4.1 Example 6**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (2 / 3) n ^ 3 /`
` (pochhammer 1 n ^ 2 * pochhammer (7 / 6) n)) * (9 * n + 2))`
`(3 * Γ(1 / 3) ^ 3 / (2 * π ^ 2))`. -/
theorem ramanujan_type_ex6_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (2 / 3 : ℝ) n ^ 3 /
          (pochhammer (1 : ℝ) n ^ 2 * pochhammer (7 / 6 : ℝ) n)) *
        (9 * (n : ℝ) + 2))
      (3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi ^ 2)) := by
  have hcl := theoremquarter_classical (a := 1 / 3) (b := 1 / 3) (c := 1) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 3) (b := 1 / 3) (d := 1)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma 1 * Real.Gamma (1 - 1 / 3 - 1 / 3) /
      (Real.Gamma (1 - 1 / 3) * Real.Gamma (1 - 1 / 3)) =
      3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi ^ 2) := by
    rw [show (1 : ℝ) - 1 / 3 - 1 / 3 = 1 / 3 by norm_num,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.Gamma_one, gamma_two_thirds]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hG3, hs3, hpi]
    rw [hs3_sq]
    ring
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (9 / 2 : ℝ)
  have hval : (9 / 2 : ℝ) *
      ((1 / 3 + 1 / 3 - 1 - 1 : ℝ) * (1 / 3 + 1 / 3 + 1 - 1 - 1) *
        (3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi ^ 2))) =
      3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi ^ 2) := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ ?_
  have hnorm : (1 : ℝ) - 1 / 3 = 2 / 3 ∧
      ((1 : ℝ) + 1 - 1 / 3 - 1 / 3 + 1) / 2 = 7 / 6 ∧
      ((1 : ℝ) + 1 - 1 / 3 - 1 / 3 + 2) / 2 = 5 / 3 := by norm_num
  have hpoly : quarterClassicalPoly (1 / 3) (1 / 3) 1 1 n =
      (3 * (n : ℝ) + 2) * (9 * (n : ℝ) + 2) / 9 := by
    dsimp only [quarterClassicalPoly]; ring
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h53 : pochhammer (5 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h3n2 : 3 * (n : ℝ) + 2 ≠ 0 := by positivity
  rw [hnorm.1, hnorm.2.1, hnorm.2.2, hpoly]
  have hrew : pochhammer (2 / 3 : ℝ) n * pochhammer (2 / 3 : ℝ) n *
      pochhammer (2 / 3 : ℝ) n * pochhammer (2 / 3 : ℝ) n /
      (pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n *
        pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 3 : ℝ) n) =
      (pochhammer (2 / 3 : ℝ) n ^ 3 / (pochhammer (1 : ℝ) n ^ 2 * pochhammer (7 / 6 : ℝ) n)) *
        (pochhammer (2 / 3 : ℝ) n / pochhammer (5 / 3 : ℝ) n) := by
    field_simp [h1, h76, h53]
  rw [hrew, pochhammer_two_thirds_div_five_thirds]
  field_simp [h3n2]

/-- **Section 4.1 Example 7**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (5 / 6) n ^ 3 /`
` (pochhammer 1 n ^ 2 * pochhammer (4 / 3) n)) * (18 * n + 5))`
`((2 : ℝ) ^ (4 / 3 : ℝ) * √3 * Γ(1 / 3) ^ 3 / π ^ 2)`. -/
theorem ramanujan_type_ex7_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (5 / 6 : ℝ) n ^ 3 /
          (pochhammer (1 : ℝ) n ^ 2 * pochhammer (4 / 3 : ℝ) n)) *
        (18 * (n : ℝ) + 5))
      ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) := by
  have hcl := theoremquarter_classical (a := 1 / 6) (b := 1 / 6) (c := 1) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 6) (b := 1 / 6) (d := 1)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma 1 * Real.Gamma (1 - 1 / 6 - 1 / 6) /
      (Real.Gamma (1 - 1 / 6) * Real.Gamma (1 - 1 / 6)) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (8 * Real.pi ^ 2) := by
    rw [show (1 : ℝ) - 1 / 6 - 1 / 6 = 2 / 3 by norm_num,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, Real.Gamma_one, gamma_two_thirds,
      gamma_five_sixths_eq_gamma_one_third]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2_ne : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2_add : (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) = 16 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlhs : 1 * (2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3))) /
        ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi * Real.sqrt Real.pi /
            (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2) *
          ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi * Real.sqrt Real.pi /
            (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2))) =
        2 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 /
          ((2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi ^ 2) := by
      field_simp [hG3, hs3, hpi, hspi, h2_ne]
      rw [hpi_sq]
    rw [hlhs, div_eq_div_iff (mul_ne_zero (mul_ne_zero h2_ne h2_ne) (pow_ne_zero 2 hpi))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))]
    calc
      2 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 * (8 * Real.pi ^ 2)
          = 16 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 * Real.pi ^ 2 := by ring
      _ = ((2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ)) *
            Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 * Real.pi ^ 2 := by rw [h2_add]
      _ = _ := by ring
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (36 / 5 : ℝ)
  have hval : (36 / 5 : ℝ) *
      ((1 / 6 + 1 / 6 - 1 - 1 : ℝ) * (1 / 6 + 1 / 6 + 1 - 1 - 1) *
        ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (8 * Real.pi ^ 2))) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ ?_
  have hnorm : (1 : ℝ) - 1 / 6 = 5 / 6 ∧
      ((1 : ℝ) + 1 - 1 / 6 - 1 / 6 + 1) / 2 = 4 / 3 ∧
      ((1 : ℝ) + 1 - 1 / 6 - 1 / 6 + 2) / 2 = 11 / 6 := by norm_num
  have hpoly : quarterClassicalPoly (1 / 6) (1 / 6) 1 1 n =
      (6 * (n : ℝ) + 5) * (18 * (n : ℝ) + 5) / 36 := by
    dsimp only [quarterClassicalPoly]; ring
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h43 : pochhammer (4 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h116 : pochhammer (11 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h6n5 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
  rw [hnorm.1, hnorm.2.1, hnorm.2.2, hpoly]
  have hrew : pochhammer (5 / 6 : ℝ) n * pochhammer (5 / 6 : ℝ) n *
      pochhammer (5 / 6 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
      (pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n *
        pochhammer (4 / 3 : ℝ) n * pochhammer (11 / 6 : ℝ) n) =
      (pochhammer (5 / 6 : ℝ) n ^ 3 / (pochhammer (1 : ℝ) n ^ 2 * pochhammer (4 / 3 : ℝ) n)) *
        (pochhammer (5 / 6 : ℝ) n / pochhammer (11 / 6 : ℝ) n) := by
    field_simp [h1, h43, h116]
  rw [hrew, pochhammer_five_sixths_div_eleven_sixths]
  field_simp [h6n5]

/-- **Section 4.1 Example 8**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (-1 / 6) n * pochhammer (2 / 3) n *`
` pochhammer (3 / 2) n / (pochhammer (1 / 6) n * pochhammer 1 n * pochhammer (7 / 6) n))`
` * (18 * n - 1)) (-Γ(1 / 6) ^ 3 / (3 * (2 : ℝ) ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)))`. -/
theorem ramanujan_type_ex8_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (-1 / 6 : ℝ) n * pochhammer (2 / 3 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
          (pochhammer (1 / 6 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (7 / 6 : ℝ) n)) *
        (18 * (n : ℝ) - 1))
      (-Real.Gamma (1 / 6) ^ 3 / (3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.pi ^ (3 / 2 : ℝ))) := by
  have hcl := theoremquarter_classical (a := 1 / 3) (b := -1 / 2) (c := 1) (d := 1 / 6)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 3) (b := -1 / 2) (d := 1 / 6)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (1 / 6) * Real.Gamma (1 / 6 - 1 / 3 - (-1 / 2)) /
      (Real.Gamma (1 / 6 - 1 / 3) * Real.Gamma (1 / 6 - (-1 / 2))) =
      -Real.Gamma (1 / 6) ^ 3 / (12 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.pi ^ (3 / 2 : ℝ)) := by
    rw [show (1 / 6 : ℝ) - 1 / 3 - (-1 / 2) = 1 / 3 by norm_num,
      show (1 / 6 : ℝ) - 1 / 3 = -1 / 6 by norm_num,
      show (1 / 6 : ℝ) - (-1 / 2) = 2 / 3 by norm_num]
    have hGm : Real.Gamma (5 / 6) = (-1 / 6 : ℝ) * Real.Gamma (-1 / 6) := by
      have hg := Real.Gamma_add_one (show (-1 / 6 : ℝ) ≠ 0 by norm_num)
      rwa [show (-1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at hg
    have hGm_eq : Real.Gamma (-1 / 6) = -6 * Real.Gamma (5 / 6) := by linarith
    have hG6 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2_ne : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have h_sq : Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 =
        Real.Gamma (1 / 6) * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi := by
      have h2m_inv : (2 : ℝ) ^ (-1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
      rw [gamma_one_sixth_eq_gamma_one_third]
      calc
        Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2
            = ((2 : ℝ) ^ (-1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
                Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 *
                (Real.sqrt Real.pi / Real.sqrt Real.pi) := by
              rw [h2m_inv, div_self hspi, one_mul, mul_one]
        _ = ((2 : ℝ) ^ (-1 / 3 : ℝ) * (Real.sqrt 3 / Real.sqrt Real.pi) *
              Real.Gamma (1 / 3) ^ 2) * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi := by
            ring
    have h2_cube : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    calc
      Real.Gamma (1 / 6) * Real.Gamma (1 / 3) / (Real.Gamma (-1 / 6) * Real.Gamma (2 / 3))
          = Real.Gamma (1 / 6) * Real.Gamma (1 / 3) /
              ((-6 * (2 * Real.pi / Real.Gamma (1 / 6))) *
                (2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)))) := by
            rw [hGm_eq, gamma_five_sixths, gamma_two_thirds]
      _ = -(Real.Gamma (1 / 6) ^ 2 * (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2) /
            (24 * Real.pi ^ 2)) := by
            field_simp [hG6, hG3, hs3, hpi_ne]; ring
      _ = -(Real.Gamma (1 / 6) ^ 2 *
            (Real.Gamma (1 / 6) * (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) /
            (24 * Real.pi ^ 2)) := by rw [h_sq]
      _ = -Real.Gamma (1 / 6) ^ 3 / (12 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.pi ^ (3 / 2 : ℝ)) := by
            rw [hpi32]
            have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
            field_simp [hpi_ne, hspi, h2_ne]
            rw [hpi_sq]
            calc
              -((2 : ℝ) ^ (1 / 3 : ℝ) * Real.pi * 12 * (2 : ℝ) ^ (2 / 3 : ℝ)) =
                  -(((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) * 12 * Real.pi) := by ring
              _ = -(24 * Real.pi) := by rw [h2_cube]; ring
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left 9
  have hval : 9 *
      ((1 / 3 + (-1 / 2) - 1 - 1 / 6 : ℝ) * (1 / 3 + (-1 / 2) + 1 - 1 - 1 / 6) *
        (-Real.Gamma (1 / 6) ^ 3 / (12 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.pi ^ (3 / 2 : ℝ)))) =
      -Real.Gamma (1 / 6) ^ 3 / (3 * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.pi ^ (3 / 2 : ℝ)) := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ ?_
  have hnorm : (1 : ℝ) - 1 / 3 = 2 / 3 ∧ (1 : ℝ) - (-1 / 2) = 3 / 2 ∧
      (1 / 6 : ℝ) - 1 / 3 = -1 / 6 ∧ (1 / 6 : ℝ) - (-1 / 2) = 2 / 3 ∧
      ((1 : ℝ) + 1 / 6 - 1 / 3 - (-1 / 2) + 1) / 2 = 7 / 6 ∧
      ((1 : ℝ) + 1 / 6 - 1 / 3 - (-1 / 2) + 2) / 2 = 5 / 3 := by norm_num
  have hpoly : quarterClassicalPoly (1 / 3) (-1 / 2) 1 (1 / 6) n =
      (3 * (n : ℝ) + 2) * (18 * (n : ℝ) - 1) / 18 := by
    dsimp only [quarterClassicalPoly]; ring
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h16 : pochhammer (1 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h53 : pochhammer (5 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h3n2 : 3 * (n : ℝ) + 2 ≠ 0 := by positivity
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2, hpoly]
  have hrew : pochhammer (2 / 3 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
      pochhammer (-1 / 6 : ℝ) n * pochhammer (2 / 3 : ℝ) n /
      (pochhammer (1 : ℝ) n * pochhammer (1 / 6 : ℝ) n *
        pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 3 : ℝ) n) =
      (pochhammer (-1 / 6 : ℝ) n * pochhammer (2 / 3 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
        (pochhammer (1 / 6 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (7 / 6 : ℝ) n)) *
        (pochhammer (2 / 3 : ℝ) n / pochhammer (5 / 3 : ℝ) n) := by
    field_simp [h1, h16, h76, h53]
  rw [hrew, pochhammer_two_thirds_div_five_thirds]
  field_simp [h3n2]
  ring

end Papers.arxiv_2602_14314
