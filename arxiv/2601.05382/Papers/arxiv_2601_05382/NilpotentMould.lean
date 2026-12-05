module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.VarianceOps

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Universal Nilpotent and Diagonalizable Moulds (`Nil^•` and `Dia^•`)

Constructs the exact universal alternal moulds `Nil^•` and `Dia^•` together with the universal
symmetral prenormalization mould `P = exp_×(L)`, its inverse `Q = exp_×(-L)`, and the resonant
alternal mould `R` via Duhamel's formula in the associative mould algebra, and proves Theorem 4
and the resonant variance identity for `Dia^•` from Section 5.1 of Jacky Cresson and Jordy
Palafox, "Variance of vector fields -- Definition
and properties" (`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.Mould.adMould`, `Papers.arxiv_2601_05382.Mould.adMouldIter`,
  `Papers.arxiv_2601_05382.Mould.expMould_neg_mul_mul_expMould`,
  `Papers.arxiv_2601_05382.Mould.expMould_neg_mul_nabla_expMould`:
  iterated adjoint operator, Hadamard conjugation identity, and Duhamel identity for `expMould`.
- `Papers.arxiv_2601_05382.Mould.pullbackMould`, `Papers.arxiv_2601_05382.Mould.preNormLog`,
  `Papers.arxiv_2601_05382.Mould.preNormP`, `Papers.arxiv_2601_05382.Mould.preNormQ`,
  `Papers.arxiv_2601_05382.Mould.preNormR`, `Papers.arxiv_2601_05382.Mould.nilMould`,
  `Papers.arxiv_2601_05382.Mould.diaMould`:
  universal prenormalization moulds and exact universal alternal moulds `Nil^•` and `Dia^•`.
- `Papers.arxiv_2601_05382.Mould.varMould_nilMould`,
  `Papers.arxiv_2601_05382.Mould.nablaMould_nilMould`,
  `Papers.arxiv_2601_05382.Mould.varMould_diaMould_of_weight_zero`:
  Theorem 4 (`Var_c(Nil) = I_c × Nil - Nil × I_c` and `∇(Nil) = I × Nil - Nil × I`) and the
  resonant variance equation `Var_c(Dia) = I_c × Dia - Dia × I_c` for `ω(c) = 0`.

## Source correspondence

- `main.tex` (`\label{varnilpo}`, lines 629–780 and 840–858).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- Line 631 of `main.tex` omits `X_lin +` from `X_dia = ∑_{n ∈ A*} Dia^n B_n`; this is repaired in
  `NilpotentBridge.lean` (`diaPart_preparedVF_eq_linearVF_add_actDeriv`, counterexample
  `exists_counterexample_diaPart_mould_erratum`).
- Line 771 of `main.tex` claims `ω(c) = 0 → Var_c(I^•) = 0`; in fact `Var_c(I)^{[c,m]} = 1` and
  `Var_c(I)^{[m,c]} = -1` (`VarianceOps.lean`: `varMould_unitMould`,
  `exists_counterexample_varMould_unitMould_ne_zero`), while the deduced identity `(773)`
  `Var_c(I) - I_c * I + I * I_c = 0` (`varMould_unitMould_of_weight_zero`) holds and yields
  `varMould_diaMould_of_weight_zero`.
-/

public section

namespace Papers.arxiv_2601_05382

namespace Mould

/-! ### 1. Adjoint action, Hadamard identity, and Duhamel identity -/

section Duhamel

variable {α : Type*}

/-- Adjoint Lie bracket `ad_L(X) = L * X - X * L` in the mould algebra. -/
def adMould (L X : Mould α) : Mould α := L * X - X * L

theorem adMould_def (L X : Mould α) : adMould L X = L * X - X * L := by rfl

@[simp] theorem adMould_apply (L X : Mould α) (w : List α) :
    adMould L X w = (L * X) w - (X * L) w := by rfl

/-- `k`-fold iterated adjoint operator `ad_L^k(X)` in the mould algebra. -/
def adMouldIter (L : Mould α) (k : ℕ) (X : Mould α) : Mould α := (adMould L)^[k] X

theorem adMouldIter_def (L : Mould α) (k : ℕ) (X : Mould α) :
    adMouldIter L k X = (adMould L)^[k] X := by rfl

@[simp] theorem adMouldIter_zero (L X : Mould α) : adMouldIter L 0 X = X := by rfl

theorem adMouldIter_succ (L : Mould α) (k : ℕ) (X : Mould α) :
    adMouldIter L (k + 1) X = L * adMouldIter L k X - adMouldIter L k X * L := by
  rw [adMouldIter_def, Function.iterate_succ_apply', adMould_def, adMouldIter_def]

/-- The iterated adjoint `ad_L^k(X)` of alternal moulds `L` and `X` is alternal. -/
theorem IsAlternal.adMouldIter {L X : Mould α} (hL : IsAlternal L) (hX : IsAlternal X) (k : ℕ) :
    IsAlternal (adMouldIter L k X) := by
  induction k with
  | zero => simpa using hX
  | succ k ih => rw [adMouldIter_succ]; exact hL.comm ih

private lemma finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Mould α) (w : List α) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Binomial expansion of the iterated adjoint `ad_L^k(X)`. -/
theorem adMouldIter_eq_sum (L : Mould α) (k : ℕ) (X : Mould α) :
    adMouldIter L k X =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) • (L ^ j * X * L ^ (k - j)) := by
  let g (m j : ℕ) : Mould α :=
    ((-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)) • (L ^ j * X * L ^ (m - j))
  change adMouldIter L k X = ∑ j ∈ Finset.range (k + 1), g k j
  induction k with
  | zero => simp [g]
  | succ k ih =>
    rw [adMouldIter_succ, ih, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    have hL : ∑ j ∈ Finset.range (k + 1), L * g k j =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) • (L ^ (j + 1) * X * L ^ (k - j)) :=
      Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [g]; rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ']
    have hR : ∑ j ∈ Finset.range (k + 1), -(g k j * L) =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k + 1 - j) * (k.choose j : ℂ)) • (L ^ j * X * L ^ (k + 1 - j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        dsimp only [g]
        rw [smul_mul_assoc, mul_assoc, ← pow_succ, ← neg_smul, hsub, pow_succ]
        congr 1; ring
    rw [hL, hR,
      Finset.sum_range_succ (fun j ↦
        ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) • (L ^ (j + 1) * X * L ^ (k - j))),
      Finset.sum_range_succ' (fun j ↦
        ((-1 : ℂ) ^ (k + 1 - j) * (k.choose j : ℂ)) • (L ^ j * X * L ^ (k + 1 - j))),
      Finset.sum_range_succ' (g (k + 1)), Finset.sum_range_succ (fun x ↦ g (k + 1) (x + 1))]
    simp only [g, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_zero,
      Nat.choose_zero_right]
    have hmid :
        (∑ x ∈ Finset.range k,
          ((-1 : ℂ) ^ (k - x) * (k.choose x : ℂ)) • (L ^ (x + 1) * X * L ^ (k - x))) +
        (∑ x ∈ Finset.range k,
          ((-1 : ℂ) ^ (k + 1 - (x + 1)) * (k.choose (x + 1) : ℂ)) •
            (L ^ (x + 1) * X * L ^ (k + 1 - (x + 1)))) =
        ∑ x ∈ Finset.range k,
          ((-1 : ℂ) ^ (k + 1 - (x + 1)) * ((k + 1).choose (x + 1) : ℂ)) •
            (L ^ (x + 1) * X * L ^ (k + 1 - (x + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show k + 1 - (x + 1) = k - x by omega, ← add_smul]
      congr 1; rw [Nat.choose_succ_succ', Nat.cast_add]; ring
    have hre : ∀ A B C D : Mould α, (A + B) + (C + D) = (A + C) + B + D := fun _ _ _ _ ↦ by abel
    rw [hre, hmid]

private lemma mul_apply_eq_zero_of_length_lt {A B : Mould α} {a b : ℕ}
    (hA : ∀ u : List α, u.length < a → A u = 0)
    (hB : ∀ v : List α, v.length < b → B v = 0)
    {w : List α} (hw : w.length < a + b) : (A * B) w = 0 := by
  rw [mul_apply_fin]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : (w.take i.val).length < a
  · rw [hA _ hi, zero_mul]
  · rw [hB _ (by simp at hi ⊢; omega), mul_zero]

private lemma pow_mul_pow_eq_zero_of_length_lt {L X : Mould α} (hL : L [] = 0) (hX : X [] = 0)
    {p q : ℕ} {w : List α} (hw : w.length < p + 1 + q) : (L ^ p * X * L ^ q) w = 0 :=
  mul_apply_eq_zero_of_length_lt
    (fun _ hu ↦ mul_apply_eq_zero_of_length_lt (fun _ hz ↦ pow_apply_eq_zero_of_length_lt hL hz)
      (fun z hz ↦ by have hz0 : z = [] := List.length_eq_zero_iff.mp (by omega); rw [hz0, hX]) hu)
    (fun _ hz ↦ pow_apply_eq_zero_of_length_lt hL hz) hw

private lemma expMould_eq_sum_of_length_le {L : Mould α} (hL : L [] = 0) {N : ℕ} {u : List α}
    (hu : u.length ≤ N) :
    expMould L u = ∑ k ∈ Finset.range (N + 1), (k.factorial : ℂ)⁻¹ * (L ^ k) u := by
  rw [expMould_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [pow_apply_eq_zero_of_length_lt hL (by simp only [Finset.mem_range] at hk; omega), mul_zero]

private lemma expMould_neg_mul_apply {L : Mould α} (hL : L [] = 0) (A : Mould α) (w : List α) :
    (expMould (-L) * A) w =
      ∑ p ∈ Finset.range (w.length + 1),
        ((-1 : ℂ) ^ p * (p.factorial : ℂ)⁻¹) * (L ^ p * A) w := by
  have hnegL : (-L) [] = 0 := by simp [hL]
  rw [mul_apply_fin]
  have hterm : ∀ i : Fin (w.length + 1),
      expMould (-L) (w.take i.val) * A (w.drop i.val) =
        ∑ p ∈ Finset.range (w.length + 1),
          ((-1 : ℂ) ^ p * (p.factorial : ℂ)⁻¹) * ((L ^ p) (w.take i.val) * A (w.drop i.val)) := by
    intro i
    rw [expMould_eq_sum_of_length_le hnegL (N := w.length) (by simp), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hnp : ((-L) ^ p) (w.take i.val) = (-1 : ℂ) ^ p * (L ^ p) (w.take i.val) := by
      rw [show (-L) = (-1 : ℂ) • L by simp, smul_pow, smul_apply]
    rw [hnp]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_apply_fin]

private lemma mul_expMould_apply {L : Mould α} (hL : L [] = 0) (A : Mould α) (w : List α) :
    (A * expMould L) w =
      ∑ q ∈ Finset.range (w.length + 1), (q.factorial : ℂ)⁻¹ * (A * L ^ q) w := by
  rw [mul_apply_fin]
  have hterm : ∀ i : Fin (w.length + 1),
      A (w.take i.val) * expMould L (w.drop i.val) =
        ∑ q ∈ Finset.range (w.length + 1),
          (q.factorial : ℂ)⁻¹ * (A (w.take i.val) * (L ^ q) (w.drop i.val)) := fun i ↦ by
    rw [expMould_eq_sum_of_length_le hL (N := w.length) (by simp), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_apply_fin]

private lemma neg_one_pow_mul_sub {k j : ℕ} (hjk : j ≤ k) :
    (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k - j) = (-1 : ℂ) ^ j := by
  rw [show (-1 : ℂ) ^ k = (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k - j) by
    rw [← pow_add, Nat.add_sub_of_le hjk], mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma inv_factorial_mul_choose {k j : ℕ} (hjk : j ≤ k) :
    (k.factorial : ℂ)⁻¹ * (k.choose j : ℂ) =
      (j.factorial : ℂ)⁻¹ * ((k - j).factorial : ℂ)⁻¹ := by
  have hcb : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) = (k.factorial : ℂ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkj0 : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hc0 : (k.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjk).ne'
  rw [← hcb]; field_simp [hj0, hkj0, hk0, hc0]

/-- Hadamard conjugation formula `exp(-L) * X * exp(L) = ∑_{k < |w|} ((-1)^k / k!) ad_L^k(X)`
for moulds `L, X` vanishing on the empty word. -/
theorem expMould_neg_mul_mul_expMould {L X : Mould α} (hL : L [] = 0) (hX : X [] = 0)
    (w : List α) :
    (expMould (-L) * X * expMould L) w =
      ∑ k ∈ Finset.range w.length,
        ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * adMouldIter L k X w := by
  let N := w.length
  let c (p q : ℕ) : ℂ := (-1 : ℂ) ^ p * (p.factorial : ℂ)⁻¹ * (q.factorial : ℂ)⁻¹
  let t (p q : ℕ) : ℂ := (L ^ p * X * L ^ q) w
  rw [mul_expMould_apply hL]
  have hexp : ∑ q ∈ Finset.range (N + 1), (q.factorial : ℂ)⁻¹ * (expMould (-L) * X * L ^ q) w =
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), c p q * t p q := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_assoc, expMould_neg_mul_apply hL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [c, t]; rw [← mul_assoc (L ^ p)]; ring
  rw [hexp]
  let T := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 < N)
  have hT : ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), c p q * t p q =
      ∑ pq ∈ T, c pq.1 pq.2 * t pq.1 pq.2 := by
    rw [← Finset.sum_product']
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun ⟨p, q⟩ hmem hnot ↦ ?_).symm
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnot
    have hge : N ≤ p + q := Nat.le_of_not_lt (hnot hmem)
    dsimp only [t]
    rw [pow_mul_pow_eq_zero_of_length_lt hL hX (by dsimp [N] at hge; omega), mul_zero]
  rw [hT]
  have hreidx : ∑ pq ∈ T, c pq.1 pq.2 * t pq.1 pq.2 =
      ∑ x ∈ (Finset.range N).sigma (fun k ↦ Finset.range (k + 1)),
        c x.2 (x.1 - x.2) * t x.2 (x.1 - x.2) :=
    Finset.sum_nbij' (fun ⟨p, q⟩ ↦ ⟨p + q, p⟩) (fun ⟨k, p⟩ ↦ (p, k - p))
      (fun ⟨p, q⟩ h ↦ by simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_sigma] at h ⊢; omega)
      (fun ⟨k, p⟩ h ↦ by simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_sigma] at h ⊢; omega)
      (fun ⟨p, q⟩ _ ↦ Prod.ext rfl (by dsimp only; omega))
      (fun ⟨k, p⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        exact Sigma.ext (by dsimp only; omega) HEq.rfl)
      (fun ⟨p, q⟩ _ ↦ by dsimp only; rw [Nat.add_sub_cancel_left])
  rw [hreidx, ← Finset.sum_sigma' (Finset.range N) (fun k ↦ Finset.range (k + 1))
    (fun k p ↦ c p (k - p) * t p (k - p))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adMouldIter_eq_sum, finset_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_apply, div_eq_mul_inv, ← mul_assoc]
  congr 1; dsimp only [c]
  rw [mul_assoc, ← inv_factorial_mul_choose hjk, ← neg_one_pow_mul_sub hjk]; ring

private lemma nablaMould_mul_general (ω : α → ℂ) (M N : Mould α) :
    nablaMould ω (M * N) = nablaMould ω M * N + M * nablaMould ω N := by
  ext w
  rw [nablaMould_apply, add_apply, mul_apply_fin, mul_apply_fin, mul_apply_fin, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum := congrArg (fun l : List α ↦ (l.map ω).sum) (List.take_append_drop i.val w).symm
  simp only [List.map_append, List.sum_append] at hsum
  rw [nablaMould_apply, nablaMould_apply, hsum]; ring

private lemma nablaMould_one (ω : α → ℂ) : nablaMould ω (1 : Mould α) = 0 := by
  ext w; cases w <;> simp [nablaMould_apply]

private lemma nablaMould_sub (ω : α → ℂ) (M N : Mould α) :
    nablaMould ω (M - N) = nablaMould ω M - nablaMould ω N := by
  ext w; simp [nablaMould_apply]; ring

private lemma nablaMould_pow (ω : α → ℂ) (L : Mould α) (m : ℕ) :
    nablaMould ω (L ^ m) =
      ∑ r ∈ Finset.range m, L ^ r * nablaMould ω L * L ^ (m - 1 - r) := by
  induction m with
  | zero => simp [nablaMould_one]
  | succ m ih =>
    rw [pow_succ, nablaMould_mul_general, ih, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun r hr ↦ by
      have hrm : r < m := Finset.mem_range.mp hr
      rw [mul_assoc, show m - r = (m - 1 - r) + 1 by omega, pow_succ]

private lemma mul_nabla_expMould_apply (ω : α → ℂ) {L : Mould α} (hL : L [] = 0)
    (A : Mould α) (w : List α) :
    (A * nablaMould ω (expMould L)) w =
      ∑ q ∈ Finset.range (w.length + 1), (q.factorial : ℂ)⁻¹ * (A * nablaMould ω (L ^ q)) w := by
  rw [mul_apply_fin]
  have hterm : ∀ i : Fin (w.length + 1),
      A (w.take i.val) * nablaMould ω (expMould L) (w.drop i.val) =
        ∑ q ∈ Finset.range (w.length + 1),
          (q.factorial : ℂ)⁻¹ * (A (w.take i.val) * nablaMould ω (L ^ q) (w.drop i.val)) :=
    fun i ↦ by
      rw [nablaMould_apply, expMould_eq_sum_of_length_le hL (N := w.length) (by simp),
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [nablaMould_apply]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_apply_fin]

private lemma sum_alt_choose_gen (n a : ℕ) :
    ∑ m ∈ Finset.range (a + 1), (-1 : ℂ) ^ m * ((n + 1).choose m : ℂ) =
      (-1 : ℂ) ^ a * (n.choose a : ℂ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring

/-- Alternating partial sum of binomial coefficients:
`∑_{m=0}^a (-1)^m C(a + b + 1, m) = (-1)^a C(a + b, a)`. -/
theorem sum_alt_choose (a b : ℕ) :
    ∑ m ∈ Finset.range (a + 1), (-1 : ℂ) ^ m * ((a + b + 1).choose m : ℂ) =
      (-1 : ℂ) ^ a * ((a + b).choose a : ℂ) :=
  sum_alt_choose_gen (a + b) a

/-- Duhamel's formula in the associative mould algebra: for any weight map `ω : α → ℂ` and any
mould `L` with `L [] = 0`,
`(exp(-L) * ∇(exp(L))) w = ∑_{k < |w|} ((-1)^k / (k + 1)!) ad_L^k(∇L) w`. -/
theorem expMould_neg_mul_nabla_expMould (ω : α → ℂ) {L : Mould α} (hL : L [] = 0)
    (w : List α) :
    (expMould (-L) * nablaMould ω (expMould L)) w =
      ∑ k ∈ Finset.range w.length,
        ((-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)) * adMouldIter L k (nablaMould ω L) w := by
  let N := w.length
  let c (p q : ℕ) : ℂ := (-1 : ℂ) ^ p * (p.factorial : ℂ)⁻¹ * (q.factorial : ℂ)⁻¹
  let t (a b : ℕ) : ℂ := (L ^ a * nablaMould ω L * L ^ b) w
  have hDL0 : nablaMould ω L [] = 0 := nablaMould_nil ω L
  rw [expMould_neg_mul_apply hL]
  have hexpand :
      (∑ p ∈ Finset.range (N + 1),
        ((-1 : ℂ) ^ p * (p.factorial : ℂ)⁻¹) * (L ^ p * nablaMould ω (expMould L)) w) =
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), ∑ r ∈ Finset.range q,
        c p q * t (p + r) (q - 1 - r) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_nabla_expMould_apply ω hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [nablaMould_pow, Finset.mul_sum, finset_sum_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [c, t]; rw [← mul_assoc (L ^ p), ← mul_assoc (L ^ p), ← pow_add]; ring
  rw [hexpand]
  let S₁ := ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).sigma
    (fun pq ↦ Finset.range pq.2)).filter (fun x ↦ x.1.1 + x.1.2 ≤ N)
  let S₂ := ((Finset.range N).sigma (fun k ↦ Finset.range (k + 1))).sigma
    (fun kj ↦ Finset.range (kj.2 + 1))
  have hS₁ :
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), ∑ r ∈ Finset.range q,
        c p q * t (p + r) (q - 1 - r) =
      ∑ x ∈ S₁, c x.1.1 x.1.2 * t (x.1.1 + x.2) (x.1.2 - 1 - x.2) := by
    have hprod :
        ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), ∑ r ∈ Finset.range q,
          c p q * t (p + r) (q - 1 - r) =
        ∑ x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).sigma (fun pq ↦ Finset.range pq.2),
          c x.1.1 x.1.2 * t (x.1.1 + x.2) (x.1.2 - 1 - x.2) := by
      rw [← Finset.sum_product']
      exact Finset.sum_sigma' (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
        (fun pq ↦ Finset.range pq.2) (fun pq r ↦ c pq.1 pq.2 * t (pq.1 + r) (pq.2 - 1 - r))
    rw [hprod]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_).symm
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
      not_and] at hnot
    have hgt : N < x.1.1 + x.1.2 := Nat.lt_of_not_ge (hnot hx)
    dsimp only [t]
    rw [pow_mul_pow_eq_zero_of_length_lt hL hDL0 (by dsimp [N] at hgt; omega), mul_zero]
  rw [hS₁]
  have hbij : ∑ x ∈ S₁, c x.1.1 x.1.2 * t (x.1.1 + x.2) (x.1.2 - 1 - x.2) =
      ∑ y ∈ S₂, c y.2 (y.1.1 + 1 - y.2) * t y.1.2 (y.1.1 - y.1.2) :=
    Finset.sum_nbij'
      (fun x ↦ ⟨⟨x.1.1 + x.1.2 - 1, x.1.1 + x.2⟩, x.1.1⟩)
      (fun y ↦ ⟨(y.2, y.1.1 + 1 - y.2), y.1.2 - y.2⟩)
      (fun x h ↦ by simp only [S₁, S₂, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
        Finset.mem_range] at h ⊢; omega)
      (fun y h ↦ by simp only [S₁, S₂, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
        Finset.mem_range] at h ⊢; omega)
      (fun ⟨⟨p, q⟩, r⟩ h ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
          Finset.mem_range] at h
        exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq (by dsimp only; omega)))
      (fun ⟨⟨k, j⟩, p⟩ h ↦ by
        simp only [S₂, Finset.mem_sigma, Finset.mem_range] at h
        exact Sigma.ext (Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega)))
          (heq_of_eq rfl))
      (fun x h ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
          Finset.mem_range] at h
        dsimp only
        rw [show x.1.1 + x.1.2 - 1 + 1 - x.1.1 = x.1.2 by omega,
          show x.1.1 + x.1.2 - 1 - (x.1.1 + x.2) = x.1.2 - 1 - x.2 by omega])
  rw [hbij]
  have hunsigma : ∑ y ∈ S₂, c y.2 (y.1.1 + 1 - y.2) * t y.1.2 (y.1.1 - y.1.2) =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1),
        (∑ p ∈ Finset.range (j + 1), c p (k + 1 - p)) * t j (k - j) := by
    dsimp only [S₂]
    rw [← Finset.sum_sigma' ((Finset.range N).sigma fun k ↦ Finset.range (k + 1))
      (fun kj ↦ Finset.range (kj.2 + 1)) (fun kj p ↦ c p (kj.1 + 1 - p) * t kj.2 (kj.1 - kj.2)),
      ← Finset.sum_sigma' (Finset.range N) (fun k ↦ Finset.range (k + 1))
      (fun k j ↦ ∑ p ∈ Finset.range (j + 1), c p (k + 1 - p) * t j (k - j))]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
  rw [hunsigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adMouldIter_eq_sum, finset_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_apply, div_eq_mul_inv, ← mul_assoc]
  congr 1
  have hsum_coeff : ∑ p ∈ Finset.range (j + 1), c p (k + 1 - p) =
      ((k + 1).factorial : ℂ)⁻¹ *
        ∑ p ∈ Finset.range (j + 1), (-1 : ℂ) ^ p * ((k + 1).choose p : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpj : p ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    dsimp only [c]; rw [mul_assoc, ← inv_factorial_mul_choose (by omega : p ≤ k + 1)]; ring
  rw [hsum_coeff, sum_alt_choose_gen k j, ← neg_one_pow_mul_sub hjk]; ring

end Duhamel

/-! ### 2. Pullback of universal moulds along a weight map `ω : α → ℂ` -/

section Pullback

variable {α : Type*}

/-- Pullback of a mould on `ℂ` along a weight function `ω : α → ℂ`, automatically universal. -/
def pullbackMould (ω : α → ℂ) (M : Mould ℂ) : Mould α := ⟨fun w ↦ M (w.map ω)⟩

@[simp] theorem pullbackMould_apply (ω : α → ℂ) (M : Mould ℂ) (w : List α) :
    pullbackMould ω M w = M (w.map ω) := by rfl

theorem isUniversal_pullbackMould (ω : α → ℂ) (M : Mould ℂ) :
    IsUniversal ω (pullbackMould ω M) :=
  isUniversal_iff_eq_on_map.mpr fun _ _ huv ↦ by simp [huv]

@[simp] theorem pullbackMould_zero (ω : α → ℂ) : pullbackMould ω 0 = 0 := by ext w; simp
@[simp] theorem pullbackMould_one (ω : α → ℂ) : pullbackMould ω 1 = 1 := by ext w; cases w <;> simp
@[simp] theorem pullbackMould_add (ω : α → ℂ) (M N : Mould ℂ) :
    pullbackMould ω (M + N) = pullbackMould ω M + pullbackMould ω N := by ext w; simp
@[simp] theorem pullbackMould_neg (ω : α → ℂ) (M : Mould ℂ) :
    pullbackMould ω (-M) = -pullbackMould ω M := by ext w; simp
@[simp] theorem pullbackMould_sub (ω : α → ℂ) (M N : Mould ℂ) :
    pullbackMould ω (M - N) = pullbackMould ω M - pullbackMould ω N := by ext w; simp
@[simp] theorem pullbackMould_smul (ω : α → ℂ) (c : ℂ) (M : Mould ℂ) :
    pullbackMould ω (c • M) = c • pullbackMould ω M := by ext w; simp
@[simp] theorem pullbackMould_unitMould (ω : α → ℂ) :
    pullbackMould ω (unitMould ℂ) = unitMould α := by ext w; simp

theorem pullbackMould_mul (ω : α → ℂ) (M N : Mould ℂ) :
    pullbackMould ω (M * N) = pullbackMould ω M * pullbackMould ω N := by
  ext w; rw [pullbackMould_apply, mul_apply_fin, mul_apply_fin]
  exact Finset.sum_nbij'
    (fun i ↦ ⟨i.val, by have hi := i.isLt; simp only [List.length_map] at hi; exact hi⟩)
    (fun j ↦ ⟨j.val, by simp [j.isLt]⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [List.map_take, List.map_drop])

theorem pullbackMould_pow (ω : α → ℂ) (M : Mould ℂ) (k : ℕ) :
    pullbackMould ω (M ^ k) = pullbackMould ω M ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, pow_succ, pullbackMould_mul, ih]

theorem pullbackMould_expMould (ω : α → ℂ) (L : Mould ℂ) :
    pullbackMould ω (expMould L) = expMould (pullbackMould ω L) := by
  ext w; simp only [pullbackMould_apply, expMould_apply, List.length_map]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← pullbackMould_apply ω (L ^ k) w, pullbackMould_pow]

theorem pullbackMould_nablaMould (ω : α → ℂ) (M : Mould ℂ) :
    pullbackMould ω (nablaMould id M) = nablaMould ω (pullbackMould ω M) := by
  ext w; simp [nablaMould_apply]

private lemma shuffleWords_map {β : Type*} (f : α → β) (u v : List α) :
    (List.shuffleWords u v).map (List.map f) = List.shuffleWords (u.map f) (v.map f) := by
  induction u generalizing v with
  | nil => simp [List.shuffleWords_nil_left]
  | cons a u ihu =>
    induction v with
    | nil => simp [List.shuffleWords_nil_right]
    | cons b v ihv =>
      rw [List.shuffleWords_cons_cons, List.map_append, List.map_map, List.map_map]
      simp only [List.map_cons, List.shuffleWords_cons_cons]
      congr 1
      · have h := ihu (b :: v); simp only [List.map_cons] at h; rw [← h, List.map_map]; rfl
      · have h := ihv; simp only [List.map_cons] at h; rw [← h, List.map_map]; rfl

private lemma shufSum_pullbackMould (ω : α → ℂ) (M : Mould ℂ) (u v : List α) :
    List.shufSum (pullbackMould ω M) u v = List.shufSum M (u.map ω) (v.map ω) := by
  rw [List.shufSum_def, List.shufSum_def, ← shuffleWords_map ω u v, List.map_map]; rfl

theorem IsAlternal.pullbackMould {M : Mould ℂ} (hM : IsAlternal M) (ω : α → ℂ) :
    IsAlternal (pullbackMould ω M) := by
  rw [isAlternal_iff] at hM ⊢
  refine ⟨by simpa using hM.1, fun u v hu hv ↦ ?_⟩
  rw [shufSum_pullbackMould]
  exact hM.2 (u.map ω) (v.map ω) (by simpa using hu) (by simpa using hv)

theorem IsSymmetral.pullbackMould {M : Mould ℂ} (hM : IsSymmetral M) (ω : α → ℂ) :
    IsSymmetral (pullbackMould ω M) := by
  rw [isSymmetral_iff] at hM ⊢
  refine ⟨by simpa using hM.1, fun u v ↦ ?_⟩
  rw [shufSum_pullbackMould]; exact hM.2 (u.map ω) (v.map ω)

end Pullback

/-! ### 3. Inductive prenormalization and universal moulds `Nil^•`, `Dia^•` -/

section PreNormalization

variable {α : Type*}

private lemma sum_map_mem_shuffleWords' (ω : α → ℂ) {u v z : List α}
    (hz : z ∈ List.shuffleWords u v) : (z.map ω).sum = (u.map ω).sum + (v.map ω).sum := by
  induction u generalizing v z with
  | nil => simp only [List.shuffleWords_nil_left, List.mem_singleton] at hz; subst hz; simp
  | cons a u ihu =>
    induction v generalizing z with
    | nil => simp only [List.shuffleWords_nil_right, List.mem_singleton] at hz; subst hz; simp
    | cons b v ihv =>
      rw [List.shuffleWords_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · simp [ihu hw]; ring
      · simp [ihv hw]; ring

private lemma isAlternal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Mould α)
    (hf : ∀ i ∈ s, IsAlternal (f i)) : IsAlternal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlternal_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isAlternal_mul_weight_fun (ω : α → ℂ) (f : ℂ → ℂ) {M : Mould α}
    (hM : IsAlternal M) : IsAlternal ⟨fun w ↦ f (w.map ω).sum * M w⟩ := by
  rw [isAlternal_iff] at hM ⊢
  refine ⟨by simp [hM.1], fun u v hu hv ↦ ?_⟩
  rw [List.shufSum_def]
  have hcongr : (List.shuffleWords u v).map (fun w ↦ f (w.map ω).sum * M w) =
      (List.shuffleWords u v).map (fun w ↦ f ((u.map ω).sum + (v.map ω).sum) * M w) :=
    List.map_congr_left fun z hz ↦ by rw [sum_map_mem_shuffleWords' ω hz]
  change ((List.shuffleWords u v).map (fun w ↦ f (w.map ω).sum * M w)).sum = 0
  rw [hcongr, ← List.shufSum_def, List.shufSum_const_mul, hM.2 u v hu hv, mul_zero]

private lemma isAlternal_nablaMould (ω : α → ℂ) {M : Mould α} (hM : IsAlternal M) :
    IsAlternal (nablaMould ω M) := isAlternal_mul_weight_fun ω id hM

private lemma isAlternal_restrict_length (n : ℕ) {M : Mould α} (hM : IsAlternal M) :
    IsAlternal ⟨fun w ↦ if w.length = n then M w else 0⟩ := by
  rw [isAlternal_iff] at hM ⊢
  refine ⟨by simp [hM.1], fun u v hu hv ↦ ?_⟩
  rw [List.shufSum_def]
  by_cases hlen : u.length + v.length = n
  · change ((List.shuffleWords u v).map (fun w ↦ if w.length = n then M w else 0)).sum = 0
    have hcongr : (List.shuffleWords u v).map (fun w ↦ if w.length = n then M w else 0) =
        (List.shuffleWords u v).map M :=
      List.map_congr_left fun z hz ↦ by rw [List.length_mem_shuffleWords hz, hlen]; simp
    rw [hcongr, ← List.shufSum_def]; exact hM.2 u v hu hv
  · refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
    simp [show z.length ≠ n by rw [List.length_mem_shuffleWords hz]; exact hlen]

private lemma isAlternal_expMould_neg_mul_nabla_expMould (ω : α → ℂ) {L : Mould α}
    (hL : IsAlternal L) : IsAlternal (expMould (-L) * nablaMould ω (expMould L)) := by
  have hL0 : L [] = 0 := (isAlternal_iff.mp hL).1
  rw [isAlternal_iff]
  refine ⟨by simp [mul_apply], fun u v hu hv ↦ ?_⟩
  have hcongr : List.shufSum (expMould (-L) * nablaMould ω (expMould L)) u v =
      List.shufSum (fun z ↦ ∑ k ∈ Finset.range (u.length + v.length),
        ((-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)) * adMouldIter L k (nablaMould ω L) z) u v := by
    rw [List.shufSum_def, List.shufSum_def]
    exact congrArg List.sum (List.map_congr_left fun z hz ↦ by
      rw [expMould_neg_mul_nabla_expMould ω hL0 z, List.length_mem_shuffleWords hz])
  rw [hcongr, List.shufSum_finset_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [List.shufSum_const_mul,
      (isAlternal_iff.mp (hL.adMouldIter (isAlternal_nablaMould ω hL) k)).2 u v hu hv, mul_zero]

private lemma mul_apply_congr_of_le {A₁ A₂ B₁ B₂ : Mould α} {n : ℕ}
    (hA : ∀ u : List α, u.length ≤ n → A₁ u = A₂ u)
    (hB : ∀ v : List α, v.length ≤ n → B₁ v = B₂ v)
    {w : List α} (hw : w.length ≤ n) : (A₁ * B₁) w = (A₂ * B₂) w := by
  rw [mul_apply_fin, mul_apply_fin]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hA _ (by simp; omega), hB _ (by simp; omega)]

private lemma pow_apply_congr_of_le {L₁ L₂ : Mould α} {n : ℕ}
    (hL : ∀ u : List α, u.length ≤ n → L₁ u = L₂ u) (k : ℕ)
    {w : List α} (hw : w.length ≤ n) : (L₁ ^ k) w = (L₂ ^ k) w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ]; exact mul_apply_congr_of_le (fun _ hu ↦ ih hu) hL hw

private lemma expMould_apply_congr_of_le {L₁ L₂ : Mould α} {n : ℕ}
    (hL : ∀ u : List α, u.length ≤ n → L₁ u = L₂ u)
    {w : List α} (hw : w.length ≤ n) : expMould L₁ w = expMould L₂ w := by
  rw [expMould_apply, expMould_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_apply_congr_of_le hL k hw]

private lemma mul_apply_congr_nil {A₁ A₂ B₁ B₂ : Mould α} {n : ℕ}
    (hA₁ : A₁ [] = 0) (hA₂ : A₂ [] = 0) (hB₁ : B₁ [] = 0) (hB₂ : B₂ [] = 0)
    (hA : ∀ u : List α, u.length < n → A₁ u = A₂ u)
    (hB : ∀ v : List α, v.length < n → B₁ v = B₂ v)
    {w : List α} (hw : w.length ≤ n) : (A₁ * B₁) w = (A₂ * B₂) w := by
  rw [mul_apply_fin, mul_apply_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi0 : i.val = 0
  · rw [hi0, List.take_zero, hA₁, hA₂, zero_mul, zero_mul]
  · by_cases hiw : i.val = w.length
    · rw [List.drop_eq_nil_of_le (by omega), hB₁, hB₂, mul_zero, mul_zero]
    · have hile : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
      rw [hA _ (by simp only [List.length_take]; omega),
        hB _ (by simp only [List.length_drop]; omega)]

private lemma mul_apply_congr_right_nil {A₁ A₂ B : Mould α} {n : ℕ}
    (hB0 : B [] = 0) (hA : ∀ u : List α, u.length < n → A₁ u = A₂ u)
    {w : List α} (hw : w.length ≤ n) : (A₁ * B) w = (A₂ * B) w := by
  rw [mul_apply_fin, mul_apply_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val = w.length
  · rw [List.drop_eq_nil_of_le (by omega), hB0, mul_zero, mul_zero]
  · have hile : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
    rw [hA _ (by simp only [List.length_take]; omega)]

private lemma mul_apply_congr_left_nil {A B₁ B₂ : Mould α} {n : ℕ}
    (hA0 : A [] = 0) (hB : ∀ v : List α, v.length < n → B₁ v = B₂ v)
    {w : List α} (hw : w.length ≤ n) : (A * B₁) w = (A * B₂) w := by
  rw [mul_apply_fin, mul_apply_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val = 0
  · rw [hi, List.take_zero, hA0, zero_mul, zero_mul]
  · rw [hB _ (by simp only [List.length_drop]; omega)]

private lemma adMouldIter_nabla_congr_of_lt {L₁ L₂ : Mould ℂ} {n k : ℕ}
    (h1 : L₁ [] = 0) (h2 : L₂ [] = 0) (hk : 1 ≤ k)
    (hL : ∀ u : List ℂ, u.length < n → L₁ u = L₂ u)
    {w : List ℂ} (hw : w.length ≤ n) :
    adMouldIter L₁ k (nablaMould id L₁) w = adMouldIter L₂ k (nablaMould id L₂) w := by
  rw [adMouldIter_eq_sum, adMouldIter_eq_sum, finset_sum_apply, finset_sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [smul_apply]; congr 1
  cases n with
  | zero => rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]; simp [mul_apply]
  | succ m =>
    have hL_le : ∀ u : List ℂ, u.length ≤ m → L₁ u = L₂ u := fun u hu ↦ hL u (by omega)
    have hD_le : ∀ u : List ℂ, u.length ≤ m → nablaMould id L₁ u = nablaMould id L₂ u :=
      fun u hu ↦ by simp [nablaMould_apply, hL_le u hu]
    by_cases hj0 : j = 0
    · subst hj0; simp only [pow_zero, one_mul, Nat.sub_zero]
      exact mul_apply_congr_nil (nablaMould_nil id L₁) (nablaMould_nil id L₂)
        (pow_nil_of_zero_nil h1 (by omega)) (pow_nil_of_zero_nil h2 (by omega))
        (fun u hu ↦ hD_le u (by omega)) (fun v hv ↦ pow_apply_congr_of_le hL_le k (by omega)) hw
    · rw [mul_assoc, mul_assoc]
      exact mul_apply_congr_nil (pow_nil_of_zero_nil h1 hj0) (pow_nil_of_zero_nil h2 hj0)
        (by simp [mul_apply]) (by simp [mul_apply])
        (fun u hu ↦ pow_apply_congr_of_le hL_le j (by omega))
        (fun v hv ↦ mul_apply_congr_of_le hD_le
          (fun _ hz ↦ pow_apply_congr_of_le hL_le (k - j) hz) (by omega)) hw

private noncomputable def preNormH (L : Mould ℂ) (n : ℕ) : Mould ℂ :=
  ⟨fun w ↦
    if w.length = n then
      (expMould (-L) * unitMould ℂ * expMould L) w -
        ∑ k ∈ Finset.Ico 1 n,
          ((-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)) * adMouldIter L k (nablaMould id L) w
    else 0⟩

/-- `n`-th truncation of the universal prenormalization logarithm on `Mould ℂ`, supported on
words of length `< n`. -/
noncomputable def preNormLogTrunc : ℕ → Mould ℂ
  | 0 => 0
  | n + 1 =>
    let L := preNormLogTrunc n
    L + ⟨fun w ↦ if w.sum = 0 then 0 else w.sum⁻¹ * preNormH L n w⟩

/-- Universal prenormalization logarithm `L` on `Mould ℂ`. -/
noncomputable def preNormLogUniv : Mould ℂ := ⟨fun w ↦ preNormLogTrunc (w.length + 1) w⟩

/-- Universal resonant mould `R = exp(-L) * I * exp(L) - exp(-L) * ∇(exp(L))` on `Mould ℂ`. -/
noncomputable def preNormResUniv : Mould ℂ :=
  expMould (-preNormLogUniv) * unitMould ℂ * expMould preNormLogUniv -
    expMould (-preNormLogUniv) * nablaMould id (expMould preNormLogUniv)

private lemma preNormLogTrunc_eq_zero_of_le (n : ℕ) {w : List ℂ} (hw : n ≤ w.length) :
    preNormLogTrunc n w = 0 := by
  induction n with
  | zero => simp [preNormLogTrunc]
  | succ n ih =>
    simp only [preNormLogTrunc, add_apply, mk_apply, preNormH]
    rw [ih (by omega), zero_add]; simp [show w.length ≠ n by omega]

private lemma isAlternal_preNormH {L : Mould ℂ} (hL : IsAlternal L) (n : ℕ) :
    IsAlternal (preNormH L n) := by
  have hconj : IsAlternal (expMould (-L) * unitMould ℂ * expMould L) := by
    have h := hL.neg.conj_expMould isAlternal_unitMould; rwa [neg_neg] at h
  have hsum : IsAlternal
      (∑ k ∈ Finset.Ico 1 n,
        ((-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)) • adMouldIter L k (nablaMould id L)) :=
    isAlternal_finset_sum _ _ fun k _ ↦ (hL.adMouldIter (isAlternal_nablaMould id hL) k).smul _
  have heq : preNormH L n =
      ⟨fun w ↦ if w.length = n then
        (expMould (-L) * unitMould ℂ * expMould L -
          ∑ k ∈ Finset.Ico 1 n,
            ((-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)) • adMouldIter L k (nablaMould id L)) w
      else 0⟩ := by
    ext w; simp only [preNormH, mk_apply, sub_apply, finset_sum_apply, smul_apply]
  rw [heq]; exact isAlternal_restrict_length n (hconj.sub hsum)

private lemma isAlternal_preNormLogTrunc (n : ℕ) : IsAlternal (preNormLogTrunc n) := by
  induction n with
  | zero => exact isAlternal_zero
  | succ n ih =>
    rw [preNormLogTrunc]; refine ih.add ?_
    have heq : (⟨fun w : List ℂ ↦ if w.sum = 0 then 0 else
          w.sum⁻¹ * preNormH (preNormLogTrunc n) n w⟩ : Mould ℂ) =
        ⟨fun w : List ℂ ↦ (if (w.map id).sum = 0 then 0 else (w.map id).sum⁻¹) *
          preNormH (preNormLogTrunc n) n w⟩ := by ext w; simp
    rw [heq]
    exact isAlternal_mul_weight_fun id (fun s : ℂ ↦ if s = 0 then 0 else s⁻¹)
      (isAlternal_preNormH ih n)

private lemma preNormLogTrunc_agree {n m : ℕ} (hnm : n ≤ m) {w : List ℂ} (hw : w.length < n) :
    preNormLogTrunc m w = preNormLogTrunc n w := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h; rfl
    · simp only [preNormLogTrunc, add_apply, mk_apply, preNormH]
      simp [show w.length ≠ m by omega, ih (by omega)]

private lemma preNormLogTrunc_eq_univ {n : ℕ} {w : List ℂ} (hw : w.length < n) :
    preNormLogTrunc n w = preNormLogUniv w :=
  preNormLogTrunc_agree (n := w.length + 1) (m := n) (by omega) (by omega)

theorem isAlternal_preNormLogUniv : IsAlternal preNormLogUniv := by
  rw [isAlternal_iff]
  refine ⟨by simpa [preNormLogUniv] using (isAlternal_iff.mp (isAlternal_preNormLogTrunc 1)).1,
    fun u v hu hv ↦ ?_⟩
  have hcongr : List.shufSum preNormLogUniv u v =
      List.shufSum (preNormLogTrunc (u.length + v.length + 1)) u v := by
    rw [List.shufSum_def, List.shufSum_def]
    exact congrArg List.sum (List.map_congr_left fun z hz ↦
      (preNormLogTrunc_eq_univ (by rw [List.length_mem_shuffleWords hz]; omega)).symm)
  rw [hcongr]
  exact (isAlternal_iff.mp (isAlternal_preNormLogTrunc (u.length + v.length + 1))).2 u v hu hv

theorem preNormResUniv_eq_zero_of_sum_ne_zero {w : List ℂ} (hw : w.sum ≠ 0) :
    preNormResUniv w = 0 := by
  let n := w.length
  have hn_pos : 1 ≤ n := by cases w with | nil => simp at hw | cons _ _ => simp [n]
  let L := preNormLogUniv
  let Ln := preNormLogTrunc n
  have hL0 : L [] = 0 := (isAlternal_iff.mp isAlternal_preNormLogUniv).1
  have hLn0 : Ln [] = 0 := (isAlternal_iff.mp (isAlternal_preNormLogTrunc n)).1
  have hagree : ∀ u : List ℂ, u.length < n → Ln u = L u := fun _ hu ↦ preNormLogTrunc_eq_univ hu
  have hL_w : L w = w.sum⁻¹ * preNormH Ln n w := by
    change preNormLogTrunc (n + 1) w = _
    rw [preNormLogTrunc]; simp [Ln, preNormLogTrunc_eq_zero_of_le n (le_refl n), hw]
  have hconj_eq : (expMould (-Ln) * unitMould ℂ * expMould Ln) w =
      (expMould (-L) * unitMould ℂ * expMould L) w :=
    calc
      (expMould (-Ln) * unitMould ℂ * expMould Ln) w
        = (expMould (-L) * unitMould ℂ * expMould Ln) w :=
          mul_apply_congr_of_le (fun _ hu ↦ mul_apply_congr_right_nil (by simp)
            (fun _ hz ↦ expMould_apply_congr_of_le (n := n - 1)
              (fun u hu' ↦ by simp [hagree u (by omega)]) (by omega)) hu)
            (fun _ _ ↦ rfl) (le_refl n)
      _ = (expMould (-L) * unitMould ℂ * expMould L) w :=
          mul_apply_congr_left_nil (by simp [mul_apply])
            (fun _ hz ↦ expMould_apply_congr_of_le (n := n - 1)
              (fun u hu' ↦ hagree u (by omega)) (by omega)) (le_refl n)
  have hsum_eq :
      ∑ k ∈ Finset.Ico 1 n,
        ((-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)) * adMouldIter Ln k (nablaMould id Ln) w =
      ∑ k ∈ Finset.Ico 1 n,
        ((-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)) * adMouldIter L k (nablaMould id L) w :=
    Finset.sum_congr rfl fun _ hk ↦ by
      rw [adMouldIter_nabla_congr_of_lt hLn0 hL0 (Finset.mem_Ico.mp hk).1 hagree (le_refl n)]
  have hH_w : preNormH Ln n w = (expMould (-L) * unitMould ℂ * expMould L) w -
      ∑ k ∈ Finset.Ico 1 n,
        ((-1 : ℂ) ^ k / ((k + 1).factorial : ℂ)) * adMouldIter L k (nablaMould id L) w := by
    simp [preNormH, n, hconj_eq, hsum_eq]
  have hduhamel := expMould_neg_mul_nabla_expMould id hL0 w
  rw [show Finset.range n = insert 0 (Finset.Ico 1 n) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)] at hduhamel
  simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
    adMouldIter_zero, nablaMould_apply, List.map_id] at hduhamel
  rw [hL_w, ← mul_assoc, mul_inv_cancel₀ hw, one_mul, hH_w] at hduhamel
  change (expMould (-L) * unitMould ℂ * expMould L) w -
    (expMould (-L) * nablaMould id (expMould L)) w = 0
  rw [hduhamel]; ring

theorem isAlternal_preNormResUniv : IsAlternal preNormResUniv := by
  have hconj :
      IsAlternal (expMould (-preNormLogUniv) * unitMould ℂ * expMould preNormLogUniv) := by
    have h := isAlternal_preNormLogUniv.neg.conj_expMould isAlternal_unitMould; rwa [neg_neg] at h
  exact hconj.sub (isAlternal_expMould_neg_mul_nabla_expMould id isAlternal_preNormLogUniv)

/-- Universal prenormalization logarithm `L` pulled back along weight map `ω : α → ℂ`. -/
noncomputable def preNormLog (ω : α → ℂ) : Mould α := pullbackMould ω preNormLogUniv
theorem preNormLog_def (ω : α → ℂ) : preNormLog ω = pullbackMould ω preNormLogUniv := by rfl
@[simp] theorem preNormLog_apply (ω : α → ℂ) (w : List α) :
    preNormLog ω w = preNormLogUniv (w.map ω) := by rfl

/-- Universal symmetral prenormalization mould `P = exp_×(L)` associated to `ω`. -/
noncomputable def preNormP (ω : α → ℂ) : Mould α := expMould (preNormLog ω)
theorem preNormP_def (ω : α → ℂ) : preNormP ω = expMould (preNormLog ω) := by rfl

/-- Inverse universal symmetral prenormalization mould `Q = exp_×(-L)` associated to `ω`. -/
noncomputable def preNormQ (ω : α → ℂ) : Mould α := expMould (-preNormLog ω)
theorem preNormQ_def (ω : α → ℂ) : preNormQ ω = expMould (-preNormLog ω) := by rfl

/-- Universal resonant alternal mould `R` associated to `ω`. -/
noncomputable def preNormR (ω : α → ℂ) : Mould α := pullbackMould ω preNormResUniv
theorem preNormR_def (ω : α → ℂ) : preNormR ω = pullbackMould ω preNormResUniv := by rfl
@[simp] theorem preNormR_apply (ω : α → ℂ) (w : List α) :
    preNormR ω w = preNormResUniv (w.map ω) := by rfl

/-- Exact universal alternal nilpotent mould `Nil^• = P * R * Q`. -/
noncomputable def nilMould (ω : α → ℂ) : Mould α := preNormP ω * preNormR ω * preNormQ ω
theorem nilMould_def (ω : α → ℂ) : nilMould ω = preNormP ω * preNormR ω * preNormQ ω := by rfl

/-- Exact universal alternal diagonalizable mould `Dia^• = I - Nil^•`. -/
noncomputable def diaMould (ω : α → ℂ) : Mould α := unitMould α - nilMould ω
theorem diaMould_def (ω : α → ℂ) : diaMould ω = unitMould α - nilMould ω := by rfl

theorem diaMould_add_nilMould (ω : α → ℂ) : diaMould ω + nilMould ω = unitMould α := by
  rw [diaMould_def, sub_add_cancel]

theorem isAlternal_preNormLog (ω : α → ℂ) : IsAlternal (preNormLog ω) :=
  isAlternal_preNormLogUniv.pullbackMould ω
theorem isSymmetral_preNormP (ω : α → ℂ) : IsSymmetral (preNormP ω) :=
  IsSymmetral.expMould_of_isAlternal (isAlternal_preNormLog ω)
theorem isSymmetral_preNormQ (ω : α → ℂ) : IsSymmetral (preNormQ ω) :=
  IsSymmetral.expMould_of_isAlternal (isAlternal_preNormLog ω).neg
theorem isAlternal_preNormR (ω : α → ℂ) : IsAlternal (preNormR ω) :=
  isAlternal_preNormResUniv.pullbackMould ω
theorem isAlternal_nilMould (ω : α → ℂ) : IsAlternal (nilMould ω) :=
  (isAlternal_preNormLog ω).conj_expMould (isAlternal_preNormR ω)
theorem isAlternal_diaMould (ω : α → ℂ) : IsAlternal (diaMould ω) :=
  isAlternal_unitMould.sub (isAlternal_nilMould ω)

theorem isUniversal_preNormP (ω : α → ℂ) : IsUniversal ω (preNormP ω) := by
  rw [preNormP_def, preNormLog_def, ← pullbackMould_expMould]; exact isUniversal_pullbackMould ω _
theorem isUniversal_preNormQ (ω : α → ℂ) : IsUniversal ω (preNormQ ω) := by
  rw [preNormQ_def, preNormLog_def, ← pullbackMould_neg, ← pullbackMould_expMould]
  exact isUniversal_pullbackMould ω _
theorem isUniversal_preNormR (ω : α → ℂ) : IsUniversal ω (preNormR ω) :=
  isUniversal_pullbackMould ω preNormResUniv

private lemma nilMould_eq_pullback (ω : α → ℂ) :
    nilMould ω =
      pullbackMould ω (expMould preNormLogUniv * preNormResUniv * expMould (-preNormLogUniv)) := by
  rw [pullbackMould_mul, pullbackMould_mul, pullbackMould_expMould, pullbackMould_expMould,
    pullbackMould_neg]; rfl

theorem isUniversal_nilMould (ω : α → ℂ) : IsUniversal ω (nilMould ω) := by
  rw [nilMould_eq_pullback]; exact isUniversal_pullbackMould ω _
theorem isUniversal_diaMould (ω : α → ℂ) : IsUniversal ω (diaMould ω) := by
  rw [diaMould_def, nilMould_eq_pullback, ← pullbackMould_unitMould ω, ← pullbackMould_sub]
  exact isUniversal_pullbackMould ω _

theorem preNormP_mul_preNormQ (ω : α → ℂ) : preNormP ω * preNormQ ω = 1 :=
  expMould_mul_neg (isAlternal_iff.mp (isAlternal_preNormLog ω)).1
theorem preNormQ_mul_preNormP (ω : α → ℂ) : preNormQ ω * preNormP ω = 1 :=
  expMould_neg_mul (isAlternal_iff.mp (isAlternal_preNormLog ω)).1

theorem preNormR_eq_zero_of_sum_ne_zero (ω : α → ℂ) {w : List α} (hw : (w.map ω).sum ≠ 0) :
    preNormR ω w = 0 := preNormResUniv_eq_zero_of_sum_ne_zero hw

/-- The resonant mould `R` lies in the kernel of `∇`: `∇(R) = 0`. -/
theorem nablaMould_preNormR (ω : α → ℂ) : nablaMould ω (preNormR ω) = 0 := by
  ext w; rw [nablaMould_apply, zero_apply]
  by_cases hw : (w.map ω).sum = 0
  · simp [hw]
  · rw [preNormR_eq_zero_of_sum_ne_zero ω hw, mul_zero]

/-- Fundamental prenormalization equation `∇(P) = I * P - P * R`. -/
theorem nablaMould_preNormP (ω : α → ℂ) :
    nablaMould ω (preNormP ω) = unitMould α * preNormP ω - preNormP ω * preNormR ω := by
  have hR : preNormR ω =
      preNormQ ω * unitMould α * preNormP ω - preNormQ ω * nablaMould ω (preNormP ω) := by
    rw [preNormR_def, preNormResUniv, pullbackMould_sub, pullbackMould_mul, pullbackMould_mul,
      pullbackMould_mul, pullbackMould_nablaMould, pullbackMould_expMould, pullbackMould_expMould,
      pullbackMould_neg, pullbackMould_unitMould]; rfl
  have hmul : preNormP ω * preNormR ω =
      unitMould α * preNormP ω - nablaMould ω (preNormP ω) := by
    rw [hR, mul_sub, ← mul_assoc (preNormP ω), ← mul_assoc (preNormP ω), preNormP_mul_preNormQ,
      one_mul, ← mul_assoc (preNormP ω), preNormP_mul_preNormQ, one_mul]
  rw [hmul, sub_sub_cancel]

/-- Dual prenormalization equation `∇(Q) = R * Q - Q * I`. -/
theorem nablaMould_preNormQ (ω : α → ℂ) :
    nablaMould ω (preNormQ ω) = preNormR ω * preNormQ ω - preNormQ ω * unitMould α := by
  have h0 : nablaMould ω (preNormQ ω * preNormP ω) = 0 := by
    rw [preNormQ_mul_preNormP, nablaMould_one]
  rw [nablaMould_mul_general, nablaMould_preNormP] at h0
  have hmul := congrArg (· * preNormQ ω) h0
  simp only [zero_mul, add_mul, mul_sub, sub_mul, mul_assoc, preNormP_mul_preNormQ, mul_one,
    ← mul_assoc (preNormQ ω) (preNormP ω), preNormQ_mul_preNormP, one_mul] at hmul
  calc
    nablaMould ω (preNormQ ω)
      = (nablaMould ω (preNormQ ω) + (preNormQ ω * unitMould α - preNormR ω * preNormQ ω)) +
          (preNormR ω * preNormQ ω - preNormQ ω * unitMould α) := by abel
    _ = preNormR ω * preNormQ ω - preNormQ ω * unitMould α := by rw [hmul, zero_add]

@[simp] theorem nilMould_nil (ω : α → ℂ) : nilMould ω [] = 0 :=
  (isAlternal_iff.mp (isAlternal_nilMould ω)).1
@[simp] theorem diaMould_nil (ω : α → ℂ) : diaMould ω [] = 0 :=
  (isAlternal_iff.mp (isAlternal_diaMould ω)).1

private lemma mul_mul_singleton_of_nil {A B C : Mould α} (hB0 : B [] = 0) (a : α) :
    (A * B * C) [a] = A [] * B [a] * C [] := by
  rw [mul_apply_fin]
  change ∑ i : Fin 2, (A * B) ([a].take i.val) * C ([a].drop i.val) = _
  rw [Fin.sum_univ_two]
  have hAB0 : (A * B) [] = 0 := by simp [mul_apply, hB0]
  simp only [Fin.val_zero, List.take_zero, List.drop_zero, Fin.val_one, List.take_succ_cons,
    List.drop_succ_cons, hAB0, zero_mul, zero_add]
  congr 1; rw [mul_apply_fin]
  change ∑ i : Fin 2, A ([a].take i.val) * B ([a].drop i.val) = _
  rw [Fin.sum_univ_two]; simp [hB0]

theorem nilMould_singleton (ω : α → ℂ) (a : α) :
    nilMould ω [a] = if ω a = 0 then 1 else 0 := by
  have hR0 : preNormR ω [] = 0 := (isAlternal_iff.mp (isAlternal_preNormR ω)).1
  have hP0 : preNormP ω [] = 1 := (isSymmetral_iff.mp (isSymmetral_preNormP ω)).1
  have hQ0 : preNormQ ω [] = 1 := (isSymmetral_iff.mp (isSymmetral_preNormQ ω)).1
  rw [nilMould_def, mul_mul_singleton_of_nil hR0, hP0, hQ0, one_mul, mul_one]
  by_cases ha : ω a = 0
  · simp only [ha, ↓reduceIte, preNormR_apply, List.map_cons, List.map_nil, preNormResUniv,
      sub_apply]
    have hL0 : preNormLogUniv [] = 0 := (isAlternal_iff.mp isAlternal_preNormLogUniv).1
    rw [mul_mul_singleton_of_nil (by simp : unitMould ℂ [] = 0), expMould_nil, expMould_nil,
      expMould_neg_mul_nabla_expMould id hL0 [0]]
    simp [nablaMould_apply]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    exact preNormR_eq_zero_of_sum_ne_zero ω (by simp [ha])

theorem diaMould_singleton (ω : α → ℂ) (a : α) :
    diaMould ω [a] = if ω a = 0 then 0 else 1 := by
  rw [diaMould_def, sub_apply, unitMould_apply, nilMould_singleton]
  simp only [List.length_singleton, ↓reduceIte]; split_ifs <;> simp

private lemma shuffleWords_singleton_replicate (x : ℂ) (r : ℕ) :
    List.shuffleWords [x] (List.replicate r x) =
      List.replicate (r + 1) (List.replicate (r + 1) x) := by
  induction r with
  | zero => simp [List.shuffleWords_nil_right]
  | succ r ih =>
    rw [List.replicate_succ, List.shuffleWords_cons_cons, List.shuffleWords_nil_left, ih]
    simp [List.replicate_succ]

/-- Vanishing of `Nil^•` on every fully resonant word of length at least `2`. -/
theorem nilMould_all_zero (ω : α → ℂ) {w : List α} (hlen : 2 ≤ w.length)
    (hw : ∀ a ∈ w, ω a = 0) : nilMould ω w = 0 := by
  let NilUniv : Mould ℂ := expMould preNormLogUniv * preNormResUniv * expMould (-preNormLogUniv)
  have hAlt : IsAlternal NilUniv :=
    isAlternal_preNormLogUniv.conj_expMould isAlternal_preNormResUniv
  have hmap : w.map ω = List.replicate w.length (0 : ℂ) :=
    List.ext_getElem (by simp) fun i h1 _ ↦ by simp [hw _ (List.getElem_mem (by simpa using h1))]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, w.length = r + 1 := ⟨w.length - 1, by omega⟩
  have hshuf : List.shufSum NilUniv [0] (List.replicate r 0) = 0 :=
    (isAlternal_iff.mp hAlt).2 [0] (List.replicate r 0) (by simp)
      (fun h ↦ by have := congrArg List.length h; simp at this; omega)
  rw [List.shufSum_def, shuffleWords_singleton_replicate, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul] at hshuf
  have hzero : NilUniv (List.replicate (r + 1) 0) = 0 :=
    (mul_eq_zero.mp hshuf).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
  rw [nilMould_eq_pullback, pullbackMould_apply, hmap, hr, hzero]

/-- Vanishing of `Dia^•` on every fully resonant word of length at least `2`. -/
theorem diaMould_all_zero (ω : α → ℂ) {w : List α} (hlen : 2 ≤ w.length)
    (hw : ∀ a ∈ w, ω a = 0) : diaMould ω w = 0 := by
  rw [diaMould_def, sub_apply, unitMould_apply, ite_eq_right_iff.mpr (by omega),
    nilMould_all_zero ω hlen hw, sub_zero]

end PreNormalization

/-! ### 4. Theorem 4: Variance equations for `Nil^•` and `Dia^•` -/

section TheoremFour

private lemma sum_map_of_conf?_eq_some {α : Type*} [Add α] {ω : α → ℂ}
    (hω : ∀ a b : α, ω (a + b) = ω a + ω b) {w u : List α} {i : ℕ} (h : conf? w i = some u) :
    (u.map ω).sum = (w.map ω).sum := by
  change (if _ : i + 1 < w.length then
    some (w.take i ++ (w[i] + w[i + 1]) :: w.drop (i + 2)) else none) = some u at h
  split_ifs at h with hi; injection h with hu; subst hu
  have hw_split : w = w.take i ++ w[i] :: w[i + 1] :: w.drop (i + 2) :=
    calc
      w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
      _ = w.take i ++ w[i] :: w.drop (i + 1) := by rw [List.drop_eq_getElem_cons (by omega)]
      _ = w.take i ++ w[i] :: w[i + 1] :: w.drop (i + 2) := by rw [List.drop_eq_getElem_cons hi]
  conv_rhs => rw [hw_split]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hω]; ring

private lemma sum_map_of_conb?_eq_some {α : Type*} [Add α] {ω : α → ℂ}
    (hω : ∀ a b : α, ω (a + b) = ω a + ω b) {w u : List α} {i : ℕ} (h : conb? w i = some u) :
    (u.map ω).sum = (w.map ω).sum := by
  cases i with
  | zero => rw [conb?_zero] at h; cases h
  | succ j =>
    by_cases hj : j + 1 < w.length
    · rw [← conf?_eq_conb?_succ hj] at h; exact sum_map_of_conf?_eq_some hω h
    · rw [conb?_eq_none (Or.inr (by omega))] at h; cases h

/-- For an additive weight map `ω`, the derivations `∇` and `Var_c` commute. -/
theorem nablaMould_varMould {α : Type*} [Add α] [DecidableEq α] {ω : α → ℂ}
    (hω : ∀ a b : α, ω (a + b) = ω a + ω b) (c : α) (M : Mould α) :
    nablaMould ω (varMould ω c M) = varMould ω c (nablaMould ω M) := by
  ext w; rw [nablaMould_apply, varMould_apply, varMould_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (w.map ω).sum *
      (if w[i] = c then ω c * M w + evalOpt M (conf? w i.val) - evalOpt M (conb? w i.val)
        else 0) =
    if w[i] = c then
      ω c * nablaMould ω M w + evalOpt (nablaMould ω M) (conf? w i.val) -
        evalOpt (nablaMould ω M) (conb? w i.val)
    else 0
  split_ifs with hwc
  · have hconf : evalOpt (nablaMould ω M) (conf? w i.val) =
        (w.map ω).sum * evalOpt M (conf? w i.val) := by
      cases hc : conf? w i.val with
      | none => simp | some u => simp [nablaMould_apply, sum_map_of_conf?_eq_some hω hc]
    have hconb : evalOpt (nablaMould ω M) (conb? w i.val) =
        (w.map ω).sum * evalOpt M (conb? w i.val) := by
      cases hc : conb? w i.val with
      | none => simp | some u => simp [nablaMould_apply, sum_map_of_conb?_eq_some hω hc]
    rw [hconf, hconb, nablaMould_apply]; ring
  · rw [mul_zero]

/-- Identity `Var_c(I) = ∇(I_c) + I_c * I - I * I_c` for the length-1 indicator mould `I`. -/
theorem varMould_unitMould_eq {α : Type*} [Add α] [DecidableEq α] (ω : α → ℂ) (c : α) :
    varMould ω c (unitMould α) =
      nablaMould ω (letterMould c) + letterMould c * unitMould α -
        unitMould α * letterMould c := by
  ext w; rw [varMould_unitMould, sub_apply, add_apply, nablaMould_apply]
  match w with
  | [] => simp [letterMould_mul, mul_letterMould]
  | [a] =>
    rw [letterMould_mul, mul_letterMould]
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac]
  | [a, b] =>
    rw [letterMould_mul, mul_letterMould]
    by_cases hac : a = c <;> by_cases hbc : b = c <;> simp [hac, hbc]
  | a :: b :: d :: u => rw [letterMould_mul, mul_letterMould]; simp

/-- Variance equation `Var_c(Nil^•) = I_c * Nil^• - Nil^• * I_c` for an additive weight map `ω`. -/
theorem varMould_nilMould {α : Type*} [Add α] [DecidableEq α] {ω : α → ℂ}
    (hω : ∀ a b : α, ω (a + b) = ω a + ω b) (c : α) :
    varMould ω c (nilMould ω) =
      letterMould c * nilMould ω - nilMould ω * letterMould c := by
  set P := preNormP ω; set Q := preNormQ ω; set R := preNormR ω
  set I := unitMould α; set Ic := letterMould c
  have hPQ : P * Q = 1 := preNormP_mul_preNormQ ω
  have hQP : Q * P = 1 := preNormQ_mul_preNormP ω
  have hNP : nablaMould ω P = I * P - P * R := nablaMould_preNormP ω
  have hNQ : nablaMould ω Q = R * Q - Q * I := nablaMould_preNormQ ω
  have hNR : nablaMould ω R = 0 := nablaMould_preNormR ω
  have hR0 : R [] = 0 := (isAlternal_iff.mp (isAlternal_preNormR ω)).1
  set U := varMould ω c P - Ic * P; set W := Q * U
  have hNU : nablaMould ω U = I * U - U * R - P * varMould ω c R := by
    have h1 : nablaMould ω (varMould ω c P) =
        varMould ω c I * P + I * varMould ω c P - varMould ω c P * R - P * varMould ω c R := by
      rw [nablaMould_varMould hω, hNP, varMould_sub, varMould_mul, varMould_mul]; abel
    have h2 : nablaMould ω (Ic * P) = nablaMould ω Ic * P + Ic * (I * P - P * R) := by
      rw [nablaMould_mul_general, hNP]
    rw [show U = varMould ω c P - Ic * P from rfl, nablaMould_sub, h1, h2,
      varMould_unitMould_eq ω c]
    simp only [sub_mul, add_mul, mul_sub, mul_assoc]; abel
  have hNW : nablaMould ω W = R * W - W * R - varMould ω c R := by
    rw [show W = Q * U from rfl, nablaMould_mul_general, hNQ, hNU]
    have hQPR : Q * (P * varMould ω c R) = varMould ω c R := by rw [← mul_assoc, hQP, one_mul]
    simp only [sub_mul, mul_sub, mul_assoc]; rw [hQPR]; abel
  have hVarR_res : ∀ w : List α, (w.map ω).sum ≠ 0 → varMould ω c R w = 0 := fun w hw ↦ by
    have h0 : nablaMould ω (varMould ω c R) w = 0 := by
      rw [nablaMould_varMould hω, hNR, varMould_zero, zero_apply]
    exact (mul_eq_zero.mp (by rwa [nablaMould_apply] at h0)).resolve_left hw
  have hW_res : ∀ n : ℕ, ∀ w : List α, w.length = n → (w.map ω).sum ≠ 0 → W w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hlen hsum
      have heq := congrArg (fun M : Mould α ↦ M w) hNW
      simp only [nablaMould_apply, sub_apply] at heq
      have hRW : (R * W) w = 0 := by
        rw [mul_apply_fin]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi0 : i.val = 0
        · rw [hi0, List.take_zero, hR0, zero_mul]
        · by_cases hs : ((w.take i.val).map ω).sum = 0
          · have hsp := congrArg (fun l : List α ↦ (l.map ω).sum) (List.take_append_drop i.val w)
            simp only [List.map_append, List.sum_append, hs, zero_add] at hsp
            rw [ih _ (by simp; omega) _ rfl (hsp ▸ hsum), mul_zero]
          · rw [preNormR_eq_zero_of_sum_ne_zero ω hs, zero_mul]
      have hWR : (W * R) w = 0 := by
        rw [mul_apply_fin]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hiw : i.val = w.length
        · rw [List.drop_eq_nil_of_le (by omega), hR0, mul_zero]
        · by_cases hs : ((w.drop i.val).map ω).sum = 0
          · have hsp := congrArg (fun l : List α ↦ (l.map ω).sum) (List.take_append_drop i.val w)
            simp only [List.map_append, List.sum_append, hs, add_zero] at hsp
            have hile : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
            rw [ih _ (by simp; omega) _ rfl (hsp ▸ hsum), zero_mul]
          · rw [preNormR_eq_zero_of_sum_ne_zero ω hs, mul_zero]
      rw [hRW, hWR, hVarR_res w hsum] at heq
      exact (mul_eq_zero.mp (by simpa using heq)).resolve_left hsum
  have hNW0 : nablaMould ω W = 0 := by
    ext w; rw [nablaMould_apply, zero_apply]
    by_cases hw : (w.map ω).sum = 0
    · simp [hw]
    · rw [hW_res w.length w rfl hw, mul_zero]
  have hVarR : varMould ω c R = R * W - W * R := by
    rw [hNW0] at hNW; exact (sub_eq_zero.mp hNW.symm).symm
  have hVarP : varMould ω c P = Ic * P + P * W := by
    have hPW : P * W = U := by rw [show W = Q * U from rfl, ← mul_assoc, hPQ, one_mul]
    rw [hPW]; simp only [U]; abel
  have hVarQ : varMould ω c Q = -(Q * Ic) - W * Q := by
    have h0 : varMould ω c (Q * P) = 0 := by rw [hQP, varMould_one]
    rw [varMould_mul, hVarP] at h0
    have hmul := congrArg (· * Q) h0
    simp only [zero_mul, add_mul, mul_add, mul_assoc, hPQ, mul_one,
      ← mul_assoc Q P, hQP, one_mul] at hmul
    calc
      varMould ω c Q = (varMould ω c Q + (Q * Ic + W * Q)) - (Q * Ic + W * Q) := by abel
      _ = -(Q * Ic) - W * Q := by rw [hmul]; abel
  rw [nilMould_def, varMould_mul, varMould_mul, hVarP, hVarR, hVarQ]
  simp only [add_mul, sub_mul, mul_sub, mul_neg, mul_assoc]; abel

/-- Diagonal derivation equation `∇(Nil^•) = I * Nil^• - Nil^• * I` on any alphabet `α`. -/
theorem nablaMould_nilMould {α : Type*} (ω : α → ℂ) :
    nablaMould ω (nilMould ω) =
      unitMould α * nilMould ω - nilMould ω * unitMould α := by
  rw [nilMould_def, nablaMould_mul_general, nablaMould_mul_general, nablaMould_preNormP,
    nablaMould_preNormR, nablaMould_preNormQ]
  simp only [mul_zero, add_zero, sub_mul, mul_sub, mul_assoc]; abel

/-- Resonant variance equation `Var_c(Dia^•) = I_c * Dia^• - Dia^• * I_c` for `ω(c) = 0`. -/
theorem varMould_diaMould_of_weight_zero {α : Type*} [Add α] [DecidableEq α] {ω : α → ℂ}
    (hω : ∀ a b : α, ω (a + b) = ω a + ω b) {c : α} (hc : ω c = 0) :
    varMould ω c (diaMould ω) =
      letterMould c * diaMould ω - diaMould ω * letterMould c := by
  rw [diaMould_def, varMould_sub, varMould_unitMould_of_weight_zero hc, varMould_nilMould hω c]
  simp only [mul_sub, sub_mul]; abel

end TheoremFour

end Mould

end Papers.arxiv_2601_05382
