module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Lahcen Oussi, Matthias
   Schork, "Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. I: Algebraic
   Framework and Combinatorial Identities", arXiv:2606.22585 (v3),
   https://arxiv.org/abs/2606.22585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22585.StirlingNumbers
public import Papers.arxiv_2606_22585.Words

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Word-Indexed Generalized $(p, q)$-Stirling Numbers and Closed-Sum Formulas

This module formalizes the closed-sum formula for `genPQStirling`, the word-indexed generalized
$(p, q)$-Stirling numbers $S_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}[k]$, their normal-ordering
and PBW uniqueness theorems, and the specialization to $\mathbf{m} = \mathbf{n} = \mathbf{1}_r$
from Section 3.2 of Toufik Mansour, Lahcen Oussi, and Matthias Schork, *Normal ordering in the
$(p,q)$-deformed generalized Weyl algebra. I: Algebraic Framework and Combinatorial Identities*
(`arXiv:2606.22585v3`).

## Main declarations

- `sum_boxPart_pow_mul_zpow`: all-$s$ unit-$q$ box-partition bridge to `QAnalogue.qBinom`.
- `genPQStirling_eq_sum_unitWord`, `genPQStirling_eq_sum_word`,
  `IsPQGenWeylTriple.mul_Y_X_pow_eq_sum_corpower`: closed-sum formula for `genPQStirling` and
  its derivation from $(Y X)^n = Y (X Y)^{n - 1} X$.
- `headWordM`, `wordPQStirling`, `wordPQStirlingOfPos`,
  `IsPQGenWeylTriple.wordYX_eq_sum_wordPQStirling`, `wordPQStirling_unique_s_zero`,
  `wordPQStirling_unique_p_one`, `wordPQStirling_ones_eq_genPQStirling`: word-indexed
  generalized $(p, q)$-Stirling numbers, normal ordering, PBW uniqueness, and eq. (48).

## Source correspondence

- Section 3.2 (`TLM_Part_I_arXiv_v3.tex`, `arXiv:2606.22585v3`):
  - Lemma `\label{lpq}` (all-$s$ unit-$q$ form): `sum_boxPart_pow_mul_zpow`.
  - Proposition: `genPQStirling_eq_sum_unitWord`, `genPQStirling_eq_sum_word`,
    `IsPQGenWeylTriple.mul_Y_X_pow_eq_sum_corpower`.
  - Definition `\label{rooknum}` (with $p^s = 1$), eq. `\label{pqrook}`, and eq. (48):
    `headWordM`, `wordPQStirling`, `wordPQStirlingOfPos`,
    `IsPQGenWeylTriple.wordYX_eq_sum_wordPQStirling`, `wordPQStirling_unique_s_zero`,
    `wordPQStirling_unique_p_one`, `wordPQStirling_ones_eq_genPQStirling`,
    `wordPQStirlingOfPos_ones_eq_genPQStirling`.

## Formalization notes

See `Papers/arxiv_2606_22585/README.md` (`## Formalization Notes`) for source discrepancies
and `WordBell.lean` for $\Psi$-product formulas, word-indexed Bell polynomials, and
operator-level counterexamples.
-/

public section

namespace Papers.arxiv_2606_22585

open scoped BigOperators Polynomial
open IsPQGenWeylTriple (wordCoeffJ wordCoeffJZ wordCoeffJ_zero wordCoeffJZ_zero)

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma eval_sum_finset {R ι : Type*} [CommSemiring R] (x : R) (s : Finset ι)
    (f : ι → R[X]) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma coeff_sum_finset {R ι : Type*} [Semiring R] (k : ℕ) (s : Finset ι)
    (f : ι → R[X]) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

section AllSBoxPartBridge

/-- All-$s$ generating sum of $p^{|\lambda|} (q^{s - 1})^{|\lambda|}$ over Young diagrams
$\lambda \in \mathcal{I}_{m - k, k}$ with unit `q : Rˣ`, evaluating to the single-base Gaussian
binomial `QAnalogue.qBinom (p * q ^ ((s : ℤ) - 1)) m k`. -/
theorem sum_boxPart_pow_mul_zpow {R : Type*} [CommRing R] (p : R) (q : Rˣ) (s : ℕ) {m k : ℕ}
    (hk : k ≤ m) :
    ∑ lam : BoxPart (m - k) k, p ^ lam.1.card * ((q ^ ((s : ℤ) - 1) : Rˣ) : R) ^ lam.1.card =
      QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) m k := by
  have hsum :
      (∑ lam : BoxPart (m - k) k,
        p ^ lam.1.card * ((q ^ ((s : ℤ) - 1) : Rˣ) : R) ^ lam.1.card) =
      ∑ lam : BoxPart (m - k) k,
        (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) ^ lam.1.card :=
    Finset.sum_congr rfl fun lam _ ↦ (mul_pow p _ lam.1.card).symm
  rw [hsum, sum_boxPart_pow_card_eq_qBinom _ hk]

end AllSBoxPartBridge

section ClosedSumStirling

variable {R : Type*} [CommRing R]

private noncomputable def unitWordSum (s : ℕ) (p q : R) (m j : ℕ) : R :=
  ∑ kv ∈ Finset.univ.filter (fun kv : Fin m → Fin 2 ↦ ∑ i : Fin m, (kv i).1 = j),
    p ^ wordP m (fun _ ↦ 1) (fun i ↦ (kv i).1) * q ^ unitWordQ m s kv * unitWordA p q m s kv

private lemma unitWordSum_zero (s : ℕ) (p q : R) (j : ℕ) :
    unitWordSum s p q 0 j = if j = 0 then 1 else 0 := by
  unfold unitWordSum
  rcases eq_or_ne j 0 with rfl | hj
  · rw [ite_true_of rfl, Finset.sum_eq_single Fin.elim0
      (fun kv _ hne ↦ absurd (funext fun i ↦ Fin.elim0 i) hne)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hnot)]
    simp [wordP_def, unitWordQ_def, unitWordA_def]
  · rw [ite_false_of hj]
    exact Finset.sum_eq_zero fun kv hkv ↦ by
      have h0 := (Finset.mem_filter.mp hkv).2
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      exact absurd h0.symm hj

private lemma unitWordSum_eq_zero_of_lt (s : ℕ) (p q : R) {m j : ℕ} (hlt : m < j) :
    unitWordSum s p q m j = 0 := by
  unfold unitWordSum
  refine Finset.sum_eq_zero fun kv hkv ↦ ?_
  have hsum := (Finset.mem_filter.mp hkv).2
  have hle : ∑ i : Fin m, (kv i).1 ≤ m :=
    (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (kv i).2).trans_eq (by simp)
  omega

private lemma unitWordSum_succ (s : ℕ) (p q : R) (m j : ℕ) :
    unitWordSum s p q (m + 1) j =
      p ^ j * q ^ ((m + 1) + s * j - j) * unitWordSum s p q m j +
        if 1 ≤ j then pqInt p q ((m + 1) + s * (j - 1) - (j - 1)) * unitWordSum s p q m (j - 1)
        else 0 := by
  unfold unitWordSum
  let e : ((Fin m → Fin 2) × Fin 2) ≃ (Fin (m + 1) → Fin 2) :=
    { toFun := fun p' ↦ Fin.snoc p'.1 p'.2
      invFun := fun kv ↦ (fun i ↦ kv (Fin.castSucc i), kv (Fin.last m))
      left_inv := fun ⟨k0, kr⟩ ↦ Prod.ext
        (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin 2) kr k0 i)
        (Fin.snoc_last (α := fun _ ↦ Fin 2) kr k0)
      right_inv := Fin.snoc_init_self }
  have hfn (k0 : Fin m → Fin 2) (b : Fin 2) :
      (fun i : Fin (m + 1) ↦ (e (k0, b) i).1) = Fin.snoc (fun i : Fin m ↦ (k0 i).1) b.1 := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      exact (congrArg Fin.val (Fin.snoc_last (α := fun _ ↦ Fin 2) b k0)).trans
        (Fin.snoc_last (α := fun _ ↦ ℕ) b.1 (fun i ↦ (k0 i).1)).symm
    | cast u =>
      exact (congrArg Fin.val (Fin.snoc_castSucc (α := fun _ ↦ Fin 2) b k0 u)).trans
        (Fin.snoc_castSucc (α := fun _ ↦ ℕ) b.1 (fun i ↦ (k0 i).1) u).symm
  have hsum_e (k0 : Fin m → Fin 2) (b : Fin 2) :
      ∑ i : Fin (m + 1), (e (k0, b) i).1 = (∑ i : Fin m, (k0 i).1) + b.1 := by
    rw [hfn, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit :
      (∑ kv ∈ Finset.univ.filter (fun kv : Fin (m + 1) → Fin 2 ↦ ∑ i : Fin (m + 1), (kv i).1 = j),
        p ^ wordP (m + 1) (fun _ ↦ 1) (fun i ↦ (kv i).1) * q ^ unitWordQ (m + 1) s kv *
          unitWordA p q (m + 1) s kv) =
      (∑ k0 ∈ Finset.univ.filter (fun k0 : Fin m → Fin 2 ↦ ∑ i : Fin m, (k0 i).1 = j),
        p ^ wordP (m + 1) (fun _ ↦ 1) (fun i ↦ (e (k0, 0) i).1) *
          q ^ unitWordQ (m + 1) s (e (k0, 0)) * unitWordA p q (m + 1) s (e (k0, 0))) +
      (∑ k0 ∈ Finset.univ.filter (fun k0 : Fin m → Fin 2 ↦ (∑ i : Fin m, (k0 i).1) + 1 = j),
        p ^ wordP (m + 1) (fun _ ↦ 1) (fun i ↦ (e (k0, 1) i).1) *
          q ^ unitWordQ (m + 1) s (e (k0, 1)) * unitWordA p q (m + 1) s (e (k0, 1))) := by
    rw [Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type_right, Fin.sum_univ_two]
    simp only [hsum_e, Fin.val_zero, add_zero, Fin.val_one, ← Finset.sum_filter]
  rw [hsplit]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k0 hk0 ↦ ?_
    have hSj : ∑ i : Fin m, (k0 i).1 = j := (Finset.mem_filter.mp hk0).2
    rw [hfn k0 0, wordP_succ]
    change p ^ (wordP m (fun _ ↦ 1) (fun i ↦ (k0 i).1) + (1 - 0) * ∑ i : Fin m, (k0 i).1) *
        q ^ unitWordQ (m + 1) s (Fin.snoc k0 0) * unitWordA p q (m + 1) s (Fin.snoc k0 0) = _
    rw [unitWordQ_succ, unitWordA_succ]
    simp only [Fin.val_zero, Nat.sub_zero, one_mul, hSj, pqStepProd_zero_right, mul_one, pow_add]
    ring
  · by_cases hj : 1 ≤ j
    · rw [ite_true_of hj, Finset.mul_sum,
        show Finset.univ.filter (fun k0 : Fin m → Fin 2 ↦ (∑ i : Fin m, (k0 i).1) + 1 = j) =
          Finset.univ.filter (fun k0 : Fin m → Fin 2 ↦ ∑ i : Fin m, (k0 i).1 = j - 1) by
          ext k0; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
      refine Finset.sum_congr rfl fun k0 hk0 ↦ ?_
      have hSj : ∑ i : Fin m, (k0 i).1 = j - 1 := (Finset.mem_filter.mp hk0).2
      rw [hfn k0 1, wordP_succ]
      change p ^ (wordP m (fun _ ↦ 1) (fun i ↦ (k0 i).1) + (1 - 1) * ∑ i : Fin m, (k0 i).1) *
          q ^ unitWordQ (m + 1) s (Fin.snoc k0 1) * unitWordA p q (m + 1) s (Fin.snoc k0 1) = _
      rw [unitWordQ_succ, unitWordA_succ]
      simp only [Fin.val_one, Nat.sub_self, zero_mul, add_zero, hSj, pqStepProd_one_right]
      ring
    · rw [ite_false_of hj]
      exact Finset.sum_eq_zero fun k0 hk0 ↦ by have := (Finset.mem_filter.mp hk0).2; omega

/-- Closed-sum representation of generalized $(p, q)$-Stirling numbers over $\{0, 1\}^{n - 1}$,
valid for all $s \in \mathbb{N}$, $1 \le n$, and $k \le n$ over any commutative ring `R`. -/
theorem genPQStirling_eq_sum_unitWord (s : ℕ) (h p q : R) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    genPQStirling s h p q n k =
      h ^ (n - k) *
        ∑ kv ∈ Finset.univ.filter (fun kv : Fin (n - 1) → Fin 2 ↦
            ∑ j : Fin (n - 1), (kv j).1 = n - k),
          p ^ wordP (n - 1) (fun _ ↦ 1) (fun j ↦ (kv j).1) * q ^ unitWordQ (n - 1) s kv *
            unitWordA p q (n - 1) s kv := by
  change genPQStirling s h p q n k = h ^ (n - k) * unitWordSum s p q (n - 1) (n - k)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  rw [Nat.add_sub_cancel]
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [unitWordSum_zero]
    | succ k =>
      obtain rfl : k = 0 := by omega
      simp [genPQStirling_self, unitWordSum_zero]
  | succ m ih =>
    cases k with
    | zero =>
      rw [genPQStirling_succ_zero, Nat.sub_zero,
        unitWordSum_eq_zero_of_lt s p q (Nat.lt_succ_self (m + 1)), mul_zero]
    | succ k =>
      have hkm : k ≤ m + 1 := Nat.le_of_succ_le_succ hk
      rw [genPQStirling_succ_succ, unitWordSum_succ, ih hkm]
      simp only [Nat.add_sub_add_right]
      rcases eq_or_lt_of_le hkm with rfl | hklt
      · rw [genPQStirling_eq_zero_of_lt s h p q (Nat.lt_succ_self _), mul_zero, add_zero,
          Nat.sub_self, ite_false_of (by omega), add_zero]
        simp
      · have hle1 : 1 ≤ m + 1 - k := by omega
        have hk1 : k + 1 ≤ m + 1 := by omega
        have hsub1 : m + 1 - k - 1 = m + 1 - (k + 1) := by omega
        have hpow : h ^ (m + 1 - k) = h * h ^ (m + 1 - (k + 1)) := by
          rw [show m + 1 - k = (m + 1 - (k + 1)) + 1 by omega, pow_succ']
        have hexp1 : s * (m + 1 - k) + k = m + 1 + s * (m + 1 - k) - (m + 1 - k) := by omega
        have hexp2 : s * (m - k) + (k + 1) =
            m + 1 + s * (m + 1 - (k + 1)) - (m + 1 - (k + 1)) := by
          rw [Nat.add_sub_add_right]; omega
        rw [ih hk1, ite_true_of hle1, hsub1, hexp1, hexp2, mul_add, hpow]
        ring

/-- Closed-sum representation of generalized $(p, q)$-Stirling numbers in terms of `wordQ` and
`wordA` for $s \ge 1$, $1 \le n$, and $k \le n$. -/
theorem genPQStirling_eq_sum_word {s : ℕ} (hs : 1 ≤ s) (h p q : R) {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) :
    genPQStirling s h p q n k =
      h ^ (n - k) *
        ∑ kv ∈ Finset.univ.filter (fun kv : Fin (n - 1) → Fin 2 ↦
            ∑ j : Fin (n - 1), (kv j).1 = n - k),
          p ^ wordP (n - 1) (fun _ ↦ 1) (fun j ↦ (kv j).1) *
            q ^ wordQ (n - 1) s (fun _ ↦ 1) (fun _ ↦ 1) (fun j ↦ (kv j).1) *
            wordA p q (n - 1) s (fun _ ↦ 1) (fun j ↦ (kv j).1) := by
  rw [genPQStirling_eq_sum_unitWord s h p q hn hk]
  congr 1
  exact Finset.sum_congr rfl fun kv _ ↦ by rw [unitWordQ_eq_wordQ hs, unitWordA_eq_wordA p q hs]

/-- Derivation of the normal-ordered expansion of $(Y X)^n$ via $(Y X)^n = Y (X Y)^{n - 1} X$
and `mul_pow_eq_sum_group`, reindexed over `Finset.Icc 1 n`. -/
theorem IsPQGenWeylTriple.mul_Y_X_pow_eq_sum_corpower {A : Type*} [Ring A] [Algebra R A]
    {s : ℕ} {h p q : R} {X Y Z : A} (ht : IsPQGenWeylTriple s h p q X Y Z)
    {n : ℕ} (hn : 1 ≤ n) :
    (Y * X) ^ n =
      ∑ κ ∈ Finset.Icc 1 n,
        (h ^ (n - κ) *
          ∑ kv ∈ Finset.univ.filter (fun kv : Fin (n - 1) → Fin 2 ↦
              ∑ j : Fin (n - 1), (kv j).1 = n - κ),
            p ^ wordP (n - 1) (fun _ ↦ 1) (fun j ↦ (kv j).1) * q ^ unitWordQ (n - 1) s kv *
              unitWordA p q (n - 1) s kv) •
          (Y ^ (s * (n - κ) + κ) * Z ^ (n - κ) * X ^ κ) := by
  have hYX : (Y * X) ^ n = Y * (X * Y) ^ (n - 1) * X := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    rw [Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]
  rw [hYX, ht.mul_pow_eq_sum_group (n - 1), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_nbij (fun k ↦ n - k)
    (fun k hk ↦ Finset.mem_Icc.mpr (by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega))
    (fun a ha b hb hab ↦ by
      dsimp only at hab
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb); omega)
    (fun κ hκ ↦ ⟨n - κ, Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hκ with ⟨_, _⟩; omega),
      by dsimp only; rcases Finset.mem_Icc.mp hκ with ⟨_, _⟩; omega⟩)
    (fun k hk ↦ ?_)
  have hkle : k ≤ n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n - (n - k) = k := by omega
  have hYexp : 1 + (n - 1 + s * k - k) = s * k + (n - k) := by omega
  have hXexp : (n - 1 - k) + 1 = n - k := by omega
  rw [hsub, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul]
  congr 1
  calc
    Y * (Y ^ (n - 1 + s * k - k) * Z ^ k * X ^ (n - 1 - k)) * X
      = (Y * Y ^ (n - 1 + s * k - k)) * Z ^ k * (X ^ (n - 1 - k) * X) := by simp only [mul_assoc]
    _ = Y ^ (1 + (n - 1 + s * k - k)) * Z ^ k * X ^ ((n - 1 - k) + 1) := by
          rw [← pow_succ', ← pow_succ, add_comm 1]
    _ = Y ^ (s * k + (n - k)) * Z ^ k * X ^ (n - k) := by rw [hYexp, hXexp]

end ClosedSumStirling

section WordIndexedStirling

/-- Leading $X$-exponent $m_0$ of a word of length $r$ (or $0$ when $r = 0$). -/
def headWordM (r : ℕ) (m : Fin r → ℕ) : ℕ :=
  if h : 0 < r then m ⟨0, h⟩ else 0

/-- Explicit unfolding of `headWordM`. -/
lemma headWordM_def (r : ℕ) (m : Fin r → ℕ) :
    headWordM r m = if h : 0 < r then m ⟨0, h⟩ else 0 := by rfl

/-- Empty-word leading exponent `headWordM 0 m = 0`. -/
@[simp, grind =] lemma headWordM_zero (m : Fin 0 → ℕ) : headWordM 0 m = 0 := by
  simp [headWordM_def]

/-- Nonempty-word leading exponent `headWordM (r + 1) m = m 0`. -/
@[simp, grind =] lemma headWordM_succ (r : ℕ) (m : Fin (r + 1) → ℕ) :
    headWordM (r + 1) m = m 0 := by
  simp [headWordM_def]

/-- The leading $X$-exponent is bounded by the total $X$-degree $|\mathbf{m}|$. -/
lemma headWordM_le_sum (r : ℕ) (m : Fin r → ℕ) : headWordM r m ≤ ∑ j : Fin r, m j := by
  cases r with
  | zero => simp
  | succ r =>
    rw [headWordM_succ, Fin.sum_univ_succ]
    exact Nat.le_add_right _ _

section WordStirlingDefs

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Word-indexed generalized $(p, q)$-Stirling number
$S_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}[k]$ for all $s \in \mathbb{N}$ over a unit
`q : Rˣ`, vanishing for $k > |\mathbf{m}|$. -/
noncomputable def wordPQStirling (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ)
    (k : ℕ) : R :=
  if k ≤ ∑ j : Fin r, m j then
    h ^ ((∑ j : Fin r, m j) - k) *
      wordCoeffJZ p q r s m (shiftedWordN r n) ((∑ j : Fin r, m j) - k)
  else 0

/-- Explicit conditional unfolding of `wordPQStirling`. -/
lemma wordPQStirling_def (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) (k : ℕ) :
    wordPQStirling s h p q r m n k =
      if k ≤ ∑ j : Fin r, m j then
        h ^ ((∑ j : Fin r, m j) - k) *
          wordCoeffJZ p q r s m (shiftedWordN r n) ((∑ j : Fin r, m j) - k)
      else 0 := by rfl

/-- Word-indexed generalized $(p, q)$-Stirling number
$S_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}[k]$ for $s \ge 1$ over any commutative ring `R`
without unit assumptions on `q`. -/
noncomputable def wordPQStirlingOfPos (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ)
    (k : ℕ) : R :=
  if k ≤ ∑ j : Fin r, m j then
    h ^ ((∑ j : Fin r, m j) - k) *
      wordCoeffJ p q r s m (shiftedWordN r n) ((∑ j : Fin r, m j) - k)
  else 0

/-- Explicit conditional unfolding of `wordPQStirlingOfPos`. -/
lemma wordPQStirlingOfPos_def (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) (k : ℕ) :
    wordPQStirlingOfPos s h p q r m n k =
      if k ≤ ∑ j : Fin r, m j then
        h ^ ((∑ j : Fin r, m j) - k) *
          wordCoeffJ p q r s m (shiftedWordN r n) ((∑ j : Fin r, m j) - k)
      else 0 := by rfl

private lemma wordCoeffJZ_of_pos (p : R) (q : Rˣ) {r s : ℕ} (hs : 1 ≤ s)
    (m n : Fin r → ℕ) (k : ℕ) :
    wordCoeffJZ p q r s m n k = wordCoeffJ p (q : R) r s m n k := by
  rw [wordCoeffJZ, wordCoeffJ]
  refine Finset.sum_congr rfl fun kv _ ↦ ?_
  have hqs : ((q ^ ((s : ℤ) - 1) : Rˣ) : R) = (q : R) ^ (s - 1) := by
    rw [show ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val]
  have hqq : ((q ^ wordQZ r s m n kv.1 : Rˣ) : R) = (q : R) ^ wordQ r s m n kv.1 := by
    rw [wordQZ_of_pos hs, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hqs, hqq, wordAZ_of_pos p (q : R) hs]

/-- For $s \ge 1$, `wordPQStirling` coincides with `wordPQStirlingOfPos`. -/
@[simp, grind =] lemma wordPQStirling_of_pos {s : ℕ} (hs : 1 ≤ s) (h p : R) (q : Rˣ) (r : ℕ)
    (m n : Fin r → ℕ) (k : ℕ) :
    wordPQStirling s h p q r m n k = wordPQStirlingOfPos s h p (q : R) r m n k := by
  rw [wordPQStirling_def, wordPQStirlingOfPos_def]
  split_ifs
  · rw [wordCoeffJZ_of_pos p q hs]
  · rfl

/-- Empty-word evaluation `wordPQStirling` for $r = 0$. -/
@[simp, grind =] lemma wordPQStirling_zero_len (s : ℕ) (h p : R) (q : Rˣ)
    (m n : Fin 0 → ℕ) (k : ℕ) :
    wordPQStirling s h p q 0 m n k = if k = 0 then 1 else 0 := by
  rw [wordPQStirling_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero]
  split_ifs with hk
  · subst hk; simp [wordCoeffJZ_zero, wordIndex_def]
  · rfl

/-- Empty-word evaluation `wordPQStirlingOfPos` for $r = 0$. -/
@[simp, grind =] lemma wordPQStirlingOfPos_zero_len (s : ℕ) (h p q : R)
    (m n : Fin 0 → ℕ) (k : ℕ) :
    wordPQStirlingOfPos s h p q 0 m n k = if k = 0 then 1 else 0 := by
  rw [wordPQStirlingOfPos_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero]
  split_ifs with hk
  · subst hk; simp [wordCoeffJ_zero, wordIndex_def]
  · rfl

/-- Vanishing of `wordPQStirling` above the total $X$-degree $|\mathbf{m}|$. -/
@[simp low, grind =] lemma wordPQStirling_eq_zero_of_sum_lt (s : ℕ) (h p : R) (q : Rˣ)
    (r : ℕ) (m n : Fin r → ℕ) {k : ℕ} (hlt : ∑ j : Fin r, m j < k) :
    wordPQStirling s h p q r m n k = 0 := by
  rw [wordPQStirling_def, ite_false_of (not_le.mpr hlt)]

/-- Vanishing of `wordPQStirlingOfPos` above the total $X$-degree $|\mathbf{m}|$. -/
@[simp low, grind =] lemma wordPQStirlingOfPos_eq_zero_of_sum_lt (s : ℕ) (h p q : R)
    (r : ℕ) (m n : Fin r → ℕ) {k : ℕ} (hlt : ∑ j : Fin r, m j < k) :
    wordPQStirlingOfPos s h p q r m n k = 0 := by
  rw [wordPQStirlingOfPos_def, ite_false_of (not_le.mpr hlt)]

private lemma filter_le_zero_fin (r : ℕ) :
    Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ (0 : Fin (r + 1)).1) = {0} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Nat.le_zero,
    Finset.mem_singleton, Fin.ext_iff]

private lemma filter_lt_zero_fin (r : ℕ) :
    Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < (0 : Fin (r + 1)).1) = ∅ := by
  ext u; simp

private lemma pqStepProd_zero_left_of_pos (p q : R) (s : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    pqStepProd p q s 0 k = 0 := by
  by_cases hs : s = 0
  · subst hs; rw [pqStepProd_zero, ite_false_of (by omega)]
  · rw [pqStepProd_of_pos p q (Nat.pos_of_ne_zero hs)]
    exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp)

private lemma wordAZ_shifted_eq_zero_of_head_pos (p q : R) (r s : ℕ)
    (n k : Fin (r + 1) → ℕ) (hk0 : 1 ≤ k 0) :
    wordAZ p q (r + 1) s (shiftedWordN (r + 1) n) k = 0 := by
  rw [wordAZ_def]
  refine Finset.prod_eq_zero (i := (0 : Fin (r + 1))) (Finset.mem_univ _) ?_
  dsimp only
  rw [filter_le_zero_fin, filter_lt_zero_fin, Finset.sum_singleton, Finset.sum_empty]
  change (if (0 : ℤ) ≤ (((0 : ℕ) : ℤ) + ((s : ℤ) - 1) * ((0 : ℕ) : ℤ)) then
      pqStepProd p q s ((((0 : ℕ) : ℤ) + ((s : ℤ) - 1) * ((0 : ℕ) : ℤ))).toNat (k 0)
    else if k 0 = 0 then 1 else 0) = 0
  simp [pqStepProd_zero_left_of_pos p q s hk0]

private lemma wordA_shifted_eq_zero_of_head_pos (p q : R) (r s : ℕ)
    (n k : Fin (r + 1) → ℕ) (hk0 : 1 ≤ k 0) :
    wordA p q (r + 1) s (shiftedWordN (r + 1) n) k = 0 := by
  rw [wordA_def]
  refine Finset.prod_eq_zero (i := (0 : Fin (r + 1))) (Finset.mem_univ _) ?_
  rw [filter_le_zero_fin, filter_lt_zero_fin, Finset.sum_singleton, Finset.sum_empty]
  change pqStepProd p q s (0 + (s - 1) * 0) (k 0) = 0
  simp [pqStepProd_zero_left_of_pos p q s hk0]

private lemma wordBox_head_pos_of_sum_eq {r : ℕ} {m : Fin (r + 1) → ℕ} {k : ℕ}
    (hkm : k < m 0) (kv : WordBox (r + 1) m)
    (hsum : ∑ j : Fin (r + 1), kv.1 j = (∑ j : Fin (r + 1), m j) - k) :
    1 ≤ kv.1 0 := by
  have htail : ∑ j : Fin r, kv.1 j.succ ≤ ∑ j : Fin r, m j.succ :=
    Finset.sum_le_sum fun j _ ↦ kv.2 j.succ
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  omega

/-- Vanishing of `wordPQStirling` below the leading $X$-exponent `headWordM r m`. -/
lemma wordPQStirling_eq_zero_of_lt_head (s : ℕ) (h p : R) (q : Rˣ) {r : ℕ}
    (m n : Fin r → ℕ) {k : ℕ} (hlt : k < headWordM r m) :
    wordPQStirling s h p q r m n k = 0 := by
  cases r with
  | zero => simp at hlt
  | succ r =>
    rw [headWordM_succ] at hlt
    rw [wordPQStirling_def]
    split_ifs with hkle
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun kv hkv ↦ ?_)
      have hpos := wordBox_head_pos_of_sum_eq hlt kv (Finset.mem_filter.mp hkv).2
      rw [wordAZ_shifted_eq_zero_of_head_pos p (q : R) r s n kv.1 hpos, mul_zero]
    · rfl

/-- Vanishing of `wordPQStirlingOfPos` below the leading $X$-exponent `headWordM r m`. -/
lemma wordPQStirlingOfPos_eq_zero_of_lt_head (s : ℕ) (h p q : R) {r : ℕ}
    (m n : Fin r → ℕ) {k : ℕ} (hlt : k < headWordM r m) :
    wordPQStirlingOfPos s h p q r m n k = 0 := by
  cases r with
  | zero => simp at hlt
  | succ r =>
    rw [headWordM_succ] at hlt
    rw [wordPQStirlingOfPos_def]
    split_ifs with hkle
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun kv hkv ↦ ?_)
      have hpos := wordBox_head_pos_of_sum_eq hlt kv (Finset.mem_filter.mp hkv).2
      rw [wordA_shifted_eq_zero_of_head_pos p q r s n kv.1 hpos, mul_zero]
    · rfl

/-- Homogeneous $h$-scaling of `wordPQStirling`:
$S_{s, h; p, q}^{\mathbf{m}, \mathbf{n}}[k] =
h^{|\mathbf{m}| - k} S_{s, 1; p, q}^{\mathbf{m}, \mathbf{n}}[k]$. -/
theorem wordPQStirling_scale_h (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ) (k : ℕ) :
    wordPQStirling s h p q r m n k =
      h ^ ((∑ j : Fin r, m j) - k) * wordPQStirling s 1 p q r m n k := by
  rw [wordPQStirling_def, wordPQStirling_def]
  split_ifs <;> simp

/-- Homogeneous $h$-scaling of `wordPQStirlingOfPos`. -/
theorem wordPQStirlingOfPos_scale_h (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ) (k : ℕ) :
    wordPQStirlingOfPos s h p q r m n k =
      h ^ ((∑ j : Fin r, m j) - k) * wordPQStirlingOfPos s 1 p q r m n k := by
  rw [wordPQStirlingOfPos_def, wordPQStirlingOfPos_def]
  split_ifs <;> simp

private lemma map_wordBinom (f : R →+* S) (t : R) (r : ℕ) (m k : Fin r → ℕ) :
    f (wordBinom t r m k) = wordBinom (f t) r m k := by
  simp only [wordBinom_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [← pqBinom_one_left, map_pqBinom, map_one, pqBinom_one_left]

private lemma map_wordAZ (f : R →+* S) (p q : R) (r s : ℕ) (n k : Fin r → ℕ) :
    f (wordAZ p q r s n k) = wordAZ (f p) (f q) r s n k := by
  simp only [wordAZ_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs
  · exact map_pqStepProd f p q s _ _
  · exact map_one f
  · exact map_zero f

private lemma map_wordA (f : R →+* S) (p q : R) (r s : ℕ) (n k : Fin r → ℕ) :
    f (wordA p q r s n k) = wordA (f p) (f q) r s n k := by
  simp only [wordA_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ map_pqStepProd f p q s _ _

/-- Ring homomorphisms preserve `wordPQStirling`. -/
lemma map_wordPQStirling (f : R →+* S) (s : ℕ) (h p : R) (q : Rˣ) (r : ℕ) (m n : Fin r → ℕ)
    (k : ℕ) :
    f (wordPQStirling s h p q r m n k) =
      wordPQStirling s (f h) (f p) (Units.map f.toMonoidHom q) r m n k := by
  rw [wordPQStirling_def, wordPQStirling_def]
  split_ifs with hk
  · simp only [map_mul, map_pow, wordCoeffJZ, map_sum, map_wordBinom, map_wordAZ]
    congr 1
    refine Finset.sum_congr rfl fun kv _ ↦ ?_
    have hz (e : ℤ) : f ((q ^ e : Rˣ) : R) = (((Units.map f.toMonoidHom q) ^ e : Sˣ) : S) := by
      rw [← map_zpow (Units.map f.toMonoidHom), Units.coe_map]; rfl
    have hq1 : f (q : R) = ((Units.map f.toMonoidHom q : Sˣ) : S) := rfl
    rw [hz, hz, hq1]
  · exact map_zero f

/-- Ring homomorphisms preserve `wordPQStirlingOfPos`. -/
lemma map_wordPQStirlingOfPos (f : R →+* S) (s : ℕ) (h p q : R) (r : ℕ) (m n : Fin r → ℕ)
    (k : ℕ) :
    f (wordPQStirlingOfPos s h p q r m n k) =
      wordPQStirlingOfPos s (f h) (f p) (f q) r m n k := by
  rw [wordPQStirlingOfPos_def, wordPQStirlingOfPos_def]
  split_ifs with hk
  · simp only [map_mul, map_pow, wordCoeffJ, map_sum, map_wordBinom, map_wordA]
  · exact map_zero f

end WordStirlingDefs

section WordNormalOrderingAndPBW

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma wordAZ_zero_eq_zero_of_lt_ws (p q : R) {r : ℕ} {n k : Fin r → ℕ}
    (hlt : ∑ j : Fin r, n j < ∑ j : Fin r, k j) : wordAZ p q r 0 n k = 0 := by
  induction r with
  | zero => simp at hlt
  | succ r ih =>
    let n0 : Fin r → ℕ := fun j ↦ n (Fin.castSucc j)
    let k0 : Fin r → ℕ := fun j ↦ k (Fin.castSucc j)
    rw [← Fin.snoc_init_self k]; change wordAZ p q (r + 1) 0 n (Fin.snoc k0 (k (Fin.last r))) = 0
    rw [wordAZ_succ_zero]
    by_cases h0 : ∑ j : Fin r, n0 j < ∑ j : Fin r, k0 j
    · rw [ih h0, zero_mul]
    · push Not at h0
      have hn : ∑ j : Fin (r + 1), n j = (∑ j : Fin r, n0 j) + n (Fin.last r) :=
        Fin.sum_univ_castSucc n
      have hk : ∑ j : Fin (r + 1), k j = (∑ j : Fin r, k0 j) + k (Fin.last r) :=
        Fin.sum_univ_castSucc k
      have hnn : 0 ≤ ((n (Fin.last r) + ∑ l : Fin r, n0 l : ℕ) : ℤ) -
          ((∑ l : Fin r, k0 l : ℕ) : ℤ) := by omega
      have hgt : (((n (Fin.last r) + ∑ l : Fin r, n0 l : ℕ) : ℤ) -
          ((∑ l : Fin r, k0 l : ℕ) : ℤ)).toNat < k (Fin.last r) := by
        rw [hn, hk] at hlt; omega
      dsimp only
      rw [ite_true_of hnn, pqStepProd_zero, ite_false_of (not_le.mpr hgt), mul_zero]

private lemma wordYX_sum_range_eq_Icc (r : ℕ) (m : Fin r → ℕ) (f : ℕ → A)
    (hf : ∀ k < headWordM r m, f k = 0) :
    ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1), f k =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j), f k := by
  have hsub : Finset.Icc (headWordM r m) (∑ j : Fin r, m j) ⊆
      Finset.range ((∑ j : Fin r, m j) + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  refine (Finset.sum_subset hsub fun k hk hnot ↦ ?_).symm
  have hle : k ≤ ∑ j : Fin r, m j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine hf k ?_
  by_contra hge
  exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hle⟩)

private lemma sum_range_sub_reindex {M : ℕ} (f g : ℕ → A)
    (hfg : ∀ d ≤ M, f d = g (M - d)) :
    ∑ d ∈ Finset.range (M + 1), f d = ∑ k ∈ Finset.range (M + 1), g k := by
  refine Finset.sum_nbij (fun d ↦ M - d)
    (fun d hd ↦ Finset.mem_range.mpr (by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd); omega))
    (fun a ha b hb hab ↦ by
      dsimp only at hab
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb); omega)
    (fun k hk ↦ ⟨M - k, Finset.mem_range.mpr (by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega), by
      dsimp only; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega⟩)
    (fun d hd ↦ hfg d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)))

/-- Normal ordered expansion of `wordYX X Y r m n` in terms of `wordPQStirling` for all
$s \in \mathbb{N}$ over unit `q : Rˣ`. -/
theorem IsPQGenWeylTriple.wordYX_eq_sum_wordPQStirling {s : ℕ} {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordYX X Y r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        wordPQStirling s h p q r m n k •
          (Y ^ ((∑ j : Fin r, n j) + s * ((∑ j : Fin r, m j) - k) - ((∑ j : Fin r, m j) - k)) *
            Z ^ ((∑ j : Fin r, m j) - k) * X ^ k) := by
  let M : ℕ := ∑ j : Fin r, m j
  rw [wordYX_eq_pow_mul_wordXY, ht.wordXY_eq_sum_group_all q r m (shiftedWordN r n),
    Finset.mul_sum, ← wordYX_sum_range_eq_Icc r m _ (fun k hk ↦ by
      rw [wordPQStirling_eq_zero_of_lt_head s h p q m n hk, zero_smul])]
  refine sum_range_sub_reindex (M := M) _ _ fun d hd ↦ ?_
  rw [mul_smul_comm, wordPQStirling_def, ite_true_of (Nat.sub_le M d),
    show ∑ j : Fin r, m j = M from rfl, show M - (M - d) = d by omega]
  by_cases hle : d ≤ (∑ j : Fin r, shiftedWordN r n j) + s * d
  · congr 1
    rw [← mul_assoc, ← mul_assoc, ← pow_add Y,
      show leadWordY r n + ((∑ j : Fin r, shiftedWordN r n j) + s * d - d) =
        (∑ j : Fin r, n j) + s * d - d by
        have := leadWordY_add_sum_shiftedWordN r n; omega]
  · have hs0 : s = 0 := by
      by_contra hne
      have := Nat.le_mul_of_pos_left d (Nat.one_le_iff_ne_zero.mpr hne); omega
    subst hs0
    have hzero : wordCoeffJZ p q r 0 m (shiftedWordN r n) d = 0 := by
      rw [wordCoeffJZ]
      exact Finset.sum_eq_zero fun kv hkv ↦ by
        have hsum := (Finset.mem_filter.mp hkv).2
        rw [wordAZ_zero_eq_zero_of_lt_ws p (q : R) (by omega), mul_zero]
    rw [hzero, mul_zero, zero_smul, zero_smul]

/-- Normal ordered expansion of `wordYX X Y r m n` in terms of `wordPQStirlingOfPos` for
$s \ge 1$ over any commutative ring `R`. -/
theorem IsPQGenWeylTriple.wordYX_eq_sum_wordPQStirlingOfPos {s : ℕ} (hs : 1 ≤ s) {h p q : R}
    {X Y Z : A} (ht : IsPQGenWeylTriple s h p q X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordYX X Y r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        wordPQStirlingOfPos s h p q r m n k •
          (Y ^ ((∑ j : Fin r, n j) + (s - 1) * ((∑ j : Fin r, m j) - k)) *
            Z ^ ((∑ j : Fin r, m j) - k) * X ^ k) := by
  let M : ℕ := ∑ j : Fin r, m j
  rw [wordYX_eq_pow_mul_wordXY, ht.wordXY_eq_sum_group hs r m (shiftedWordN r n),
    Finset.mul_sum, ← wordYX_sum_range_eq_Icc r m _ (fun k hk ↦ by
      rw [wordPQStirlingOfPos_eq_zero_of_lt_head s h p q m n hk, zero_smul])]
  refine sum_range_sub_reindex (M := M) _ _ fun d hd ↦ ?_
  rw [mul_smul_comm, wordPQStirlingOfPos_def, ite_true_of (Nat.sub_le M d),
    show ∑ j : Fin r, m j = M from rfl, show M - (M - d) = d by omega]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← pow_add Y, ← add_assoc, leadWordY_add_sum_shiftedWordN]

/-- PBW uniqueness of the word-indexed normal-ordering coefficients at $s = 0$: in the faithful
bivariate polynomial representation `(bivXOp p q h, bivYOp R, bivZOp p)` over an integral domain
`R` with `q : Rˣ`, $h \neq 0$, and $[m]_{p, q} \neq 0$ ($m > 0$), the expansion coefficients
uniquely equal `wordPQStirling 0 h p q r m n k`. -/
theorem wordPQStirling_unique_s_zero [IsDomain R] {h p : R} (q : Rˣ)
    (hh : h ≠ 0) (hpq : ∀ m : ℕ, 0 < m → pqInt p (q : R) m ≠ 0)
    {r : ℕ} {m n : Fin r → ℕ} {c : ℕ → R}
    (hc : wordYX (bivXOp p (q : R) h) (bivYOp R) r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        c k • (bivYOp R ^ ((∑ j : Fin r, n j) - ((∑ j : Fin r, m j) - k)) *
          bivZOp p ^ ((∑ j : Fin r, m j) - k) * bivXOp p (q : R) h ^ k)) :
    ∀ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
      c k = wordPQStirling 0 h p q r m n k := by
  have hstd := (isPQGenWeylTriple_bivOp p (q : R) h).wordYX_eq_sum_wordPQStirling q r m n
  simp only [Nat.zero_mul, Nat.add_zero] at hstd
  have hli := (linearIndependent_bivOp_monomials hh hpq).comp
    (fun k : ℕ ↦ ((∑ j : Fin r, n j) - ((∑ j : Fin r, m j) - k), (∑ j : Fin r, m j) - k, k))
    (fun _ _ hab ↦ congrArg (fun t : ℕ × ℕ × ℕ ↦ t.2.2) hab)
  rw [linearIndependent_iff'] at hli
  have hsub : ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
      (c k - wordPQStirling 0 h p q r m n k) •
        (bivYOp R ^ ((∑ j : Fin r, n j) - ((∑ j : Fin r, m j) - k)) *
          bivZOp p ^ ((∑ j : Fin r, m j) - k) * bivXOp p (q : R) h ^ k) = 0 := by
    rw [← sub_eq_zero.mpr (hc.symm.trans hstd), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ext g; simp [sub_smul]
  intro k hk
  exact sub_eq_zero.mp (hli (Finset.Icc (headWordM r m) (∑ j : Fin r, m j))
    (fun i ↦ c i - wordPQStirling 0 h p q r m n i) hsub k hk)

private lemma mulXOp_pow_apply_ws (r : ℕ) (g : R[X]) :
    (mulXOp ^ r : Module.End R R[X]) g = Polynomial.X ^ r * g := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, mulXOp_apply, ih, pow_succ', mul_assoc]

private lemma qDerivShiftOp_zero_pow_X_pow_ws (q h : R) (k m : ℕ) :
    (qDerivShiftOp 0 q h ^ k : Module.End R R[X]) (Polynomial.X ^ m) =
      if k ≤ m then (h ^ k * ∏ j ∈ Finset.range k, QAnalogue.qInt q (m - j)) •
        Polynomial.X ^ (m - k) else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, qDerivShiftOp_apply, pow_zero, one_mul,
      pqDeriv_X_pow, pqInt_one_left, ← Polynomial.smul_eq_C_mul, smul_smul, map_smul]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, ih m]
      rcases le_or_gt k m with hkm | hlt
      · rw [ite_true_of hkm, ite_true_of (Nat.succ_le_succ hkm), smul_smul,
          Nat.succ_sub_succ_eq_sub, Finset.prod_range_succ' _ k, Nat.sub_zero, pow_succ]
        congr 1; simp only [Nat.succ_sub_succ_eq_sub]; ring
      · rw [ite_false_of (not_le.mpr hlt), smul_zero,
          ite_false_of (not_le.mpr (Nat.succ_lt_succ hlt))]

private lemma qDerivShiftOp_succ_pow_X_pow_ws (t : ℕ) (q h : R) (k m : ℕ) :
    (qDerivShiftOp (t + 1) q h ^ k : Module.End R R[X]) (Polynomial.X ^ m) =
      (h ^ k * ∏ j ∈ Finset.range k, QAnalogue.qInt q (j * t + m)) •
        Polynomial.X ^ (m + k * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, qDerivShiftOp_apply,
      pqDeriv_X_pow, pqInt_one_left, ← Polynomial.smul_eq_C_mul, mul_smul_comm, smul_smul,
      smul_smul, ← pow_add, Finset.prod_range_succ, pow_succ, add_comm m (k * t)]
    cases hd : k * t + m with
    | zero =>
      have hm0 : m = 0 := by omega
      simp [hm0]
    | succ r =>
      have h1 : m + (k + 1) * t = t + 1 + r := by rw [Nat.add_mul, one_mul]; omega
      rw [h1]; congr 1; ring

private noncomputable def qShiftBasisPolyWS (q h : R) (t k : ℕ) : R[X] :=
  Polynomial.C (h ^ k) * ∏ j ∈ Finset.range k,
    (Polynomial.C (QAnalogue.qInt q (j * t)) + Polynomial.C (q ^ (j * t)) * Polynomial.X)

private lemma eval_qShiftBasisPolyWS_qInt (q h : R) (t k m : ℕ) :
    (qShiftBasisPolyWS q h t k).eval (QAnalogue.qInt q m) =
      h ^ k * ∏ j ∈ Finset.range k, QAnalogue.qInt q (j * t + m) := by
  simp only [qShiftBasisPolyWS, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_X]
  exact congrArg (h ^ k * ·) (Finset.prod_congr rfl fun j _ ↦ by
    simpa [pqInt_one_left] using (pqInt_add (1 : R) q (j * t) m).symm)

private lemma natDegree_and_coeff_qShiftBasisPolyWS (q h : R) (t k : ℕ) :
    (qShiftBasisPolyWS q h t k).natDegree ≤ k ∧
      (qShiftBasisPolyWS q h t k).coeff k = h ^ k * ∏ j ∈ Finset.range k, q ^ (j * t) := by
  induction k with
  | zero => simp [qShiftBasisPolyWS]
  | succ k ih =>
    set g := Polynomial.C h * qShiftBasisPolyWS q h t k
    have hrec : qShiftBasisPolyWS q h t (k + 1) = g *
        (Polynomial.C (QAnalogue.qInt q (k * t)) + Polynomial.C (q ^ (k * t)) * Polynomial.X) := by
      simp only [g, qShiftBasisPolyWS, pow_succ, Polynomial.C_mul, Finset.prod_range_succ]; ring
    have hg : g.natDegree ≤ k := (Polynomial.natDegree_C_mul_le h _).trans ih.1
    have hlin : (Polynomial.C (QAnalogue.qInt q (k * t)) +
        Polynomial.C (q ^ (k * t)) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans <| by
        rw [Polynomial.natDegree_C, zero_max, ← pow_one Polynomial.X,
          Polynomial.C_mul_X_pow_eq_monomial]
        exact Polynomial.natDegree_monomial_le _
    rw [hrec]
    refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hg hlin), ?_⟩
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hg), zero_mul, zero_add,
      ← mul_assoc g, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
      ih.2, Finset.prod_range_succ, pow_succ]; ring

private lemma qDerivShiftOp_linear_indep [IsDomain R] (s : ℕ) {h q : R}
    (hh : h ≠ 0) (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 0 < m → QAnalogue.qInt q m ≠ 0)
    (M N : ℕ) {S : Finset ℕ} (hSM : ∀ k ∈ S, k ≤ M) {d : ℕ → R}
    (hsum : ∑ k ∈ S, d k •
      ((mulXOp ^ (N + s * (M - k) - (M - k)) : Module.End R R[X]) *
        qDerivShiftOp s q h ^ k) = 0) :
    ∀ k ∈ S, d k = 0 := by
  classical
  cases s with
  | zero =>
    intro k hk; by_contra hdk
    let sNe := S.filter (fun i ↦ d i ≠ 0)
    have hne : sNe.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hdk⟩⟩
    let k0 := sNe.min' hne
    have hk0 : k0 ∈ sNe := Finset.min'_mem sNe hne
    have hev : (∑ i ∈ S, d i • ((mulXOp ^ (N + 0 * (M - i) - (M - i)) : Module.End R R[X]) *
        qDerivShiftOp 0 q h ^ i)) (Polynomial.X ^ k0) = 0 := by rw [hsum]; rfl
    simp only [Nat.zero_mul, Nat.add_zero, LinearMap.sum_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, qDerivShiftOp_zero_pow_X_pow_ws] at hev
    rw [Finset.sum_eq_single k0 (fun i hi hik0 ↦ by
      rcases lt_trichotomy i k0 with hlt | rfl | hgt
      · have hdi : d i = 0 := by
          by_contra h0
          exact not_le.mpr hlt (Finset.min'_le sNe i (Finset.mem_filter.mpr ⟨hi, h0⟩))
        rw [hdi, zero_smul]
      · exact absurd rfl hik0
      · rw [ite_false_of (not_le.mpr hgt), map_zero, smul_zero])
      (fun hnot ↦ absurd (Finset.mem_filter.mp hk0).1 hnot), ite_true_of le_rfl, Nat.sub_self,
      pow_zero, map_smul, mulXOp_pow_apply_ws, mul_one, smul_smul] at hev
    have hc := congrArg (fun p : R[X] ↦ p.coeff (N - (M - k0))) hev
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
      mul_one,
      Polynomial.coeff_zero] at hc
    exact mul_ne_zero (Finset.mem_filter.mp hk0).2 (mul_ne_zero (pow_ne_zero k0 hh)
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hq _ (by have := Finset.mem_range.mp hj; omega))) hc
  | succ t =>
    let P : R[X] := ∑ k ∈ S, d k • qShiftBasisPolyWS q h t k
    have hevalP (m : ℕ) : P.eval (QAnalogue.qInt q m) = 0 := by
      have hev : (∑ k ∈ S, d k • ((mulXOp ^ (N + (t + 1) * (M - k) - (M - k)) : Module.End R R[X]) *
          qDerivShiftOp (t + 1) q h ^ k)) (Polynomial.X ^ m) = 0 := by rw [hsum]; rfl
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        qDerivShiftOp_succ_pow_X_pow_ws, map_smul, mulXOp_pow_apply_ws, ← pow_add,
        smul_smul] at hev
      have hcongr : (∑ k ∈ S, (d k * (h ^ k * ∏ j ∈ Finset.range k, QAnalogue.qInt q (j * t + m))) •
            (Polynomial.X : R[X]) ^ (N + (t + 1) * (M - k) - (M - k) + (m + k * t))) =
          (∑ k ∈ S, d k * (qShiftBasisPolyWS q h t k).eval (QAnalogue.qInt q m)) •
            (Polynomial.X : R[X]) ^ (N + m + t * M) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ M := hSM k hk
        have hexp : N + (t + 1) * (M - k) - (M - k) + (m + k * t) = N + m + t * M := by
          rw [show N + (t + 1) * (M - k) - (M - k) = N + t * (M - k) by
            rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel]]
          calc N + t * (M - k) + (m + k * t) = N + m + t * ((M - k) + k) := by ring
            _ = N + m + t * M := by rw [Nat.sub_add_cancel hkm]
        rw [hexp, eval_qShiftBasisPolyWS_qInt]
      rw [hcongr] at hev
      have hc := congrArg (fun p : R[X] ↦ p.coeff (N + m + t * M)) hev
      simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        mul_one,
        Polynomial.coeff_zero] at hc
      dsimp only [P]; rw [eval_sum_finset]; simpa [Polynomial.smul_eq_C_mul] using hc
    have hlt_ne {a b : ℕ} (hab : a < b) : QAnalogue.qInt q a ≠ QAnalogue.qInt q b := fun heq ↦ by
      have hadd := pqInt_add (1 : R) q a (b - a)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hab), pqInt_one_left, pqInt_one_left, pqInt_one_left,
        one_pow, one_mul] at hadd
      have h0 : q ^ a * QAnalogue.qInt q (b - a) = 0 := by
        simpa [heq] using (congrArg (· - QAnalogue.qInt q a) hadd).symm
      exact mul_ne_zero (pow_ne_zero a hq0) (hq (b - a) (by omega)) h0
    have hinj : Function.Injective (fun i : Fin (M + 1) ↦ QAnalogue.qInt q i.1) := fun i₁ i₂ h ↦ by
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
      · exact absurd h (hlt_ne hlt)
      · exact Fin.ext heq
      · exact absurd h.symm (hlt_ne hgt)
    have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj
      (fun i ↦ hevalP i.1) <| by
        rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le ((Polynomial.natDegree_sum_le _ _).trans
          (Finset.sup_le fun k hk ↦ (Polynomial.natDegree_smul_le (d k) _).trans
            ((natDegree_and_coeff_qShiftBasisPolyWS q h t k).1.trans (hSM k hk))))
    intro k hk; by_contra hdk
    let sNe := S.filter (fun i ↦ d i ≠ 0)
    have hne : sNe.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hdk⟩⟩
    let km := sNe.max' hne
    have hkm : km ∈ sNe := Finset.max'_mem sNe hne
    have hc : P.coeff km = 0 := by rw [hP0, Polynomial.coeff_zero]
    dsimp only [P] at hc; rw [coeff_sum_finset] at hc
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at hc
    rw [Finset.sum_eq_single km (fun i hi hikm ↦ by
      rcases lt_trichotomy i km with hlt | rfl | hgt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_and_coeff_qShiftBasisPolyWS q h t i).1 hlt), mul_zero]
      · exact absurd rfl hikm
      · have hdi : d i = 0 := by
          by_contra h0
          exact not_le.mpr hgt (Finset.le_max' sNe i (Finset.mem_filter.mpr ⟨hi, h0⟩))
        rw [hdi, zero_mul]) (fun hnot ↦ absurd (Finset.mem_filter.mp hkm).1 hnot),
      (natDegree_and_coeff_qShiftBasisPolyWS q h t km).2] at hc
    exact mul_ne_zero (Finset.mem_filter.mp hkm).2 (mul_ne_zero (pow_ne_zero km hh)
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hq0)) hc

private lemma wordPQStirling_unique_p_one_aux [IsDomain R] (s : ℕ) {h q : R}
    (hh : h ≠ 0) (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 0 < m → QAnalogue.qInt q m ≠ 0)
    {r : ℕ} {m n : Fin r → ℕ} {c c' : ℕ → R}
    (heq : ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        c k • ((mulXOp ^ ((∑ j : Fin r, n j) + s * ((∑ j : Fin r, m j) - k) -
          ((∑ j : Fin r, m j) - k)) : Module.End R R[X]) * qDerivShiftOp s q h ^ k) =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        c' k • ((mulXOp ^ ((∑ j : Fin r, n j) + s * ((∑ j : Fin r, m j) - k) -
          ((∑ j : Fin r, m j) - k)) : Module.End R R[X]) * qDerivShiftOp s q h ^ k)) :
    ∀ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j), c k = c' k := by
  have hsub : ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
      (c k - c' k) • ((mulXOp ^ ((∑ j : Fin r, n j) + s * ((∑ j : Fin r, m j) - k) -
        ((∑ j : Fin r, m j) - k)) : Module.End R R[X]) * qDerivShiftOp s q h ^ k) = 0 := by
    rw [← sub_eq_zero.mpr heq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ext g; simp [sub_smul]
  exact fun k hk ↦ sub_eq_zero.mp (qDerivShiftOp_linear_indep s hh hq0 hq (∑ j : Fin r, m j)
    (∑ j : Fin r, n j) (fun i hi ↦ (Finset.mem_Icc.mp hi).2) hsub k hk)

/-- PBW uniqueness of the word-indexed normal-ordering coefficients at $p = 1$ for $s \ge 1$ in
the univariate $q$-derivative-shift representation `(qDerivShiftOp s q h, mulXOp, 1)`. -/
theorem wordPQStirling_unique_p_one [IsDomain R] {s : ℕ} (hs : 1 ≤ s) {h q : R}
    (hh : h ≠ 0) (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 0 < m → QAnalogue.qInt q m ≠ 0)
    {r : ℕ} {m n : Fin r → ℕ} {c : ℕ → R}
    (hc : wordYX (qDerivShiftOp s q h) mulXOp r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        c k • ((mulXOp ^ ((∑ j : Fin r, n j) + (s - 1) * ((∑ j : Fin r, m j) - k)) :
            Module.End R R[X]) * qDerivShiftOp s q h ^ k)) :
    ∀ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
      c k = wordPQStirlingOfPos s h (1 : R) q r m n k := by
  have hstd := (isPQGenWeylTriple_qDerivShiftOp s q h).wordYX_eq_sum_wordPQStirlingOfPos hs r m n
  simp only [one_pow, mul_one] at hstd
  have hexp (d : ℕ) : (∑ j : Fin r, n j) + s * d - d = (∑ j : Fin r, n j) + (s - 1) * d := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.add_mul, one_mul, ← Nat.add_assoc,
      Nat.add_sub_cancel]
  have hstd' : wordYX (qDerivShiftOp s q h) mulXOp r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        wordPQStirlingOfPos s h (1 : R) q r m n k •
          ((mulXOp ^ ((∑ j : Fin r, n j) + s * ((∑ j : Fin r, m j) - k) -
              ((∑ j : Fin r, m j) - k)) : Module.End R R[X]) * qDerivShiftOp s q h ^ k) :=
    hstd.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hexp])
  have hc' : wordYX (qDerivShiftOp s q h) mulXOp r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        c k • ((mulXOp ^ ((∑ j : Fin r, n j) + s * ((∑ j : Fin r, m j) - k) -
              ((∑ j : Fin r, m j) - k)) : Module.End R R[X]) * qDerivShiftOp s q h ^ k) :=
    hc.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hexp])
  exact wordPQStirling_unique_p_one_aux s hh hq0 hq (hc'.symm.trans hstd')

/-- PBW uniqueness of the word-indexed normal-ordering coefficients at $p = 1$, $s = 0$ over a
unit `q : Rˣ` in the univariate $q$-derivative-shift representation. -/
theorem wordPQStirling_unique_p_one_zero [IsDomain R] {h : R} (q : Rˣ)
    (hh : h ≠ 0) (hq : ∀ m : ℕ, 0 < m → QAnalogue.qInt (q : R) m ≠ 0)
    {r : ℕ} {m n : Fin r → ℕ} {c : ℕ → R}
    (hc : wordYX (qDerivShiftOp 0 (q : R) h) mulXOp r m n =
      ∑ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
        c k • ((mulXOp ^ ((∑ j : Fin r, n j) - ((∑ j : Fin r, m j) - k)) :
            Module.End R R[X]) * qDerivShiftOp 0 (q : R) h ^ k)) :
    ∀ k ∈ Finset.Icc (headWordM r m) (∑ j : Fin r, m j),
      c k = wordPQStirling 0 h (1 : R) q r m n k := by
  have hstd := (isPQGenWeylTriple_qDerivShiftOp 0 (q : R) h).wordYX_eq_sum_wordPQStirling q r m n
  simp only [Nat.zero_mul, Nat.add_zero, one_pow, mul_one] at hstd
  exact wordPQStirling_unique_p_one_aux 0 hh q.ne_zero hq
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hc.symm.trans hstd)

end WordNormalOrderingAndPBW

section OnesSpecialization

variable {R : Type*} [CommRing R]

private lemma sum_filter_lt_cons_zero {r : ℕ} (k : Fin r → ℕ) (i : Fin r) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < i.succ.1),
        (Fin.cons (0 : ℕ) k : Fin (r + 1) → ℕ) l =
      ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < i.1), k l := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
    Nat.succ_lt_succ_iff, ite_self, zero_add]

private lemma sum_filter_le_cons_zero {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ i.succ.1),
        (Fin.cons (0 : ℕ) n : Fin (r + 1) → ℕ) l =
      ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ i.1), n l := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
    Nat.succ_le_succ_iff, ite_self, zero_add]

private lemma wordP_cons_zero {r : ℕ} (m : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) :
    wordP (r + 1) m (Fin.cons 0 κ) = wordP r (fun i ↦ m i.succ) κ := by
  rw [wordP_def, Fin.sum_univ_succ, wordP_def, filter_lt_zero_fin, Finset.sum_empty, mul_zero,
    zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.cons_succ, sum_filter_lt_cons_zero]

private lemma wordQZ_cons_zero {r : ℕ} (s : ℕ) (m n : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) :
    wordQZ (r + 1) s m (shiftedWordN (r + 1) n) (Fin.cons 0 κ) =
      wordQZ r s (fun i ↦ m i.succ) (fun i ↦ n i.castSucc) κ := by
  rw [wordQZ_def, Fin.sum_univ_succ, wordQZ_def, filter_le_zero_fin, filter_lt_zero_fin,
    Finset.sum_singleton, Finset.sum_empty]
  change (((m 0 - 0 : ℕ) : ℤ) * ((0 : ℤ) + ((s : ℤ) - 1) * (0 : ℤ))) + _ = _
  rw [mul_zero, add_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (((m i.succ - κ i : ℕ) : ℤ) *
    (((∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ i.succ.1),
        (Fin.cons (0 : ℕ) (fun j : Fin r ↦ n j.castSucc) : Fin (r + 1) → ℕ) l : ℕ) : ℤ) +
      ((s : ℤ) - 1) *
        ((∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < i.succ.1),
          (Fin.cons (0 : ℕ) κ : Fin (r + 1) → ℕ) l : ℕ) : ℤ))) = _
  rw [sum_filter_le_cons_zero, sum_filter_lt_cons_zero]

private lemma wordBinom_cons_zero (t : R) {r : ℕ} (m : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) :
    wordBinom t (r + 1) m (Fin.cons 0 κ) = wordBinom t r (fun i ↦ m i.succ) κ := by
  rw [wordBinom_def, Fin.prod_univ_succ, wordBinom_def, Fin.cons_zero, QAnalogue.qBinom_zero_right,
    one_mul]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.cons_succ]

private lemma wordAZ_cons_zero (p q : R) {r : ℕ} (s : ℕ) (n : Fin (r + 1) → ℕ) (κ : Fin r → ℕ) :
    wordAZ p q (r + 1) s (shiftedWordN (r + 1) n) (Fin.cons 0 κ) =
      wordAZ p q r s (fun i ↦ n i.castSucc) κ := by
  rw [wordAZ_def, Fin.prod_univ_succ, wordAZ_def]
  have h0 : (let preY : ℤ :=
      ((∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ (0 : Fin (r + 1)).1),
          shiftedWordN (r + 1) n l : ℕ) : ℤ) +
        ((s : ℤ) - 1) *
          ((∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < (0 : Fin (r + 1)).1),
            (Fin.cons (0 : ℕ) κ : Fin (r + 1) → ℕ) l : ℕ) : ℤ)
      if 0 ≤ preY then
        pqStepProd p q s preY.toNat ((Fin.cons (0 : ℕ) κ : Fin (r + 1) → ℕ) 0)
      else if (Fin.cons (0 : ℕ) κ : Fin (r + 1) → ℕ) 0 = 0 then 1 else 0) = 1 := by simp
  rw [h0, one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (let preY : ℤ :=
      ((∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ i.succ.1),
          (Fin.cons (0 : ℕ) (fun j : Fin r ↦ n j.castSucc) : Fin (r + 1) → ℕ) l : ℕ) : ℤ) +
        ((s : ℤ) - 1) *
          ((∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < i.succ.1),
            (Fin.cons (0 : ℕ) κ : Fin (r + 1) → ℕ) l : ℕ) : ℤ)
      if 0 ≤ preY then pqStepProd p q s preY.toNat (κ i) else if κ i = 0 then 1 else 0) = _
  rw [sum_filter_le_cons_zero, sum_filter_lt_cons_zero]

/-- Reduction of the length-`r + 1` shifted coefficient `wordCoeffJZ` to a sum over `WordBox r`
by dropping terms with positive leading contraction index. -/
lemma wordCoeffJZ_succ_eq_sum_cons (p : R) (q : Rˣ) (r s : ℕ)
    (m n : Fin (r + 1) → ℕ) (d : ℕ) :
    wordCoeffJZ p q (r + 1) s m (shiftedWordN (r + 1) n) d =
      ∑ κ ∈ Finset.univ.filter (fun κ : WordBox r (fun i ↦ m i.succ) ↦ ∑ i : Fin r, κ.1 i = d),
        p ^ wordP r (fun i ↦ m i.succ) κ.1 *
          ((q ^ wordQZ r s (fun i ↦ m i.succ) (fun i ↦ n i.castSucc) κ.1 : Rˣ) : R) *
          wordBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) r (fun i ↦ m i.succ) κ.1 *
          wordAZ p (q : R) r s (fun i ↦ n i.castSucc) κ.1 := by
  rw [IsPQGenWeylTriple.wordCoeffJZ_def]
  let f (kv : WordBox (r + 1) m) : R :=
    p ^ wordP (r + 1) m kv.1 * ((q ^ wordQZ (r + 1) s m (shiftedWordN (r + 1) n) kv.1 : Rˣ) : R) *
      wordBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) (r + 1) m kv.1 *
      wordAZ p (q : R) (r + 1) s (shiftedWordN (r + 1) n) kv.1
  let S₀ := (Finset.univ.filter (fun kv : WordBox (r + 1) m ↦ ∑ j : Fin (r + 1), kv.1 j = d)).filter
    (fun kv : WordBox (r + 1) m ↦ kv.1 0 = 0)
  have hdrop : ∑ kv ∈ Finset.univ.filter (fun kv : WordBox (r + 1) m ↦ ∑ j, kv.1 j = d), f kv =
      ∑ kv ∈ S₀, f kv := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun kv hkv hnot ↦ ?_).symm
    have hpos : 1 ≤ kv.1 0 := by
      by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨hkv, by omega⟩)
    simp only [f, wordAZ_shifted_eq_zero_of_head_pos p (q : R) r s n kv.1 hpos, mul_zero]
  change ∑ kv ∈ _, f kv = _
  rw [hdrop]
  refine (Finset.sum_nbij
    (fun κ : WordBox r (fun i ↦ m i.succ) ↦
      (⟨Fin.cons 0 κ.1, fun j ↦ by
        cases j using Fin.cases with
        | zero => simp
        | succ i => simpa using κ.2 i⟩ : WordBox (r + 1) m))
    (fun κ hκ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fin.sum_univ_succ]; simpa using (Finset.mem_filter.mp hκ).2⟩, rfl⟩)
    (fun _ _ _ _ hab ↦ WordBox.ext (funext fun i ↦ by
      simpa using congrArg (fun kv : WordBox (r + 1) m ↦ kv.1 i.succ) hab))
    (fun kv hkv ↦ by
      rcases Finset.mem_filter.mp hkv with ⟨hkv1, hkv0⟩
      refine ⟨⟨fun i ↦ kv.1 i.succ, fun i ↦ kv.2 i.succ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hs := (Finset.mem_filter.mp hkv1).2
          rw [Fin.sum_univ_succ, hkv0, zero_add] at hs; exact hs⟩,
        WordBox.ext (funext fun j ↦ by
          cases j using Fin.cases with
          | zero => exact hkv0.symm
          | succ i => rfl)⟩)
    (fun κ _ ↦ by
      dsimp only [f]
      rw [wordP_cons_zero, wordQZ_cons_zero, wordBinom_cons_zero, wordAZ_cons_zero])).symm

/-- Recovery of `genPQStirling` from `wordPQStirling` at $\mathbf{m} = \mathbf{n} = \mathbf{1}_r$
for all $s, r, k \in \mathbb{N}$ and unit `q : Rˣ`. -/
theorem wordPQStirling_ones_eq_genPQStirling (s : ℕ) (h p : R) (q : Rˣ) (r k : ℕ) :
    wordPQStirling s h p q r (fun _ ↦ 1) (fun _ ↦ 1) k = genPQStirling s h p (q : R) r k := by
  cases r with
  | zero => rw [wordPQStirling_zero_len]; cases k <;> simp
  | succ r =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [wordPQStirling_eq_zero_of_lt_head s h p q (fun _ ↦ 1) (fun _ ↦ 1) (by simp),
        genPQStirling_succ_zero]
    · rcases le_or_gt k (r + 1) with hkr | hlt
      · rw [genPQStirling_eq_sum_unitWord s h p (q : R) (Nat.succ_pos r) hkr,
          wordPQStirling_def, show ∑ _ : Fin (r + 1), (1 : ℕ) = r + 1 by simp,
          ite_true_of hkr, wordCoeffJZ_succ_eq_sum_cons, Nat.succ_sub_one]
        congr 1
        refine Finset.sum_nbij
          (fun κ : WordBox r (fun _ ↦ 1) ↦ (fun i : Fin r ↦ ⟨κ.1 i, Nat.lt_succ_of_le (κ.2 i)⟩))
          (fun κ hκ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hκ).2⟩)
          (fun _ _ _ _ hab ↦ WordBox.ext (funext fun i ↦ congrArg (fun f : Fin r → Fin 2 ↦ (f i).1)
            hab))
          (fun kv hkv ↦ ⟨⟨fun i ↦ (kv i).1, fun i ↦ Nat.lt_succ_iff.mp (kv i).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hkv).2⟩,
            funext fun i ↦ Fin.ext rfl⟩)
          (fun κ _ ↦ ?_)
        let kv : Fin r → Fin 2 := fun i ↦ ⟨κ.1 i, Nat.lt_succ_of_le (κ.2 i)⟩
        have hB : wordBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) r (fun _ ↦ 1) κ.1 = 1 :=
          Finset.prod_eq_one fun i _ ↦ by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (κ.2 i) with h0 | h1
            · rw [h0, QAnalogue.qBinom_zero_right]
            · rw [h1, QAnalogue.qBinom_self]
        rw [hB, mul_one]
        change p ^ wordP r (fun _ ↦ 1) (fun i ↦ (kv i).1) *
            ((q ^ wordQZ r s (fun _ ↦ 1) (fun _ ↦ 1) (fun i ↦ (kv i).1) : Rˣ) : R) *
            wordAZ p (q : R) r s (fun _ ↦ 1) (fun i ↦ (kv i).1) = _
        rw [← unitWordQ_cast_eq_wordQZ, zpow_natCast, Units.val_pow_eq_pow_val,
          ← unitWordA_eq_wordAZ]
      · rw [wordPQStirling_eq_zero_of_sum_lt s h p q (r + 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (by simpa using hlt),
          genPQStirling_eq_zero_of_lt s h p (q : R) hlt]

private lemma eval3_eq_of_away_eq (h p q : R) {x y : MvPolynomial (Fin 3) ℤ}
    (hL : algebraMap (MvPolynomial (Fin 3) ℤ)
        (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)) x =
      algebraMap (MvPolynomial (Fin 3) ℤ)
        (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ)) y) :
    MvPolynomial.eval₂Hom (Int.castRingHom R)
        (fun i : Fin 3 ↦ if i = 0 then h else if i = 1 then p else q) x =
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (fun i : Fin 3 ↦ if i = 0 then h else if i = 1 then p else q) y := by
  have hxy : x = y :=
    IsLocalization.injective (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 2))) hL
  rw [hxy]

/-- Recovery of `genPQStirling` from `wordPQStirlingOfPos` at $\mathbf{m} = \mathbf{n} =
\mathbf{1}_r$ for $s \ge 1$ over any commutative ring `R`, without unit assumptions on `q`. -/
theorem wordPQStirlingOfPos_ones_eq_genPQStirling {s : ℕ} (hs : 1 ≤ s) (h p q : R) (r k : ℕ) :
    wordPQStirlingOfPos s h p q r (fun _ ↦ 1) (fun _ ↦ 1) k = genPQStirling s h p q r k := by
  let P := MvPolynomial (Fin 3) ℤ
  let L := Localization.Away (MvPolynomial.X 2 : P)
  let qL : Lˣ := (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X 2 : P)).unit
  have hidL : algebraMap P L (wordPQStirlingOfPos s (MvPolynomial.X 0 : P) (MvPolynomial.X 1)
      (MvPolynomial.X 2) r (fun _ ↦ 1) (fun _ ↦ 1) k) =
    algebraMap P L (genPQStirling s (MvPolynomial.X 0 : P) (MvPolynomial.X 1)
      (MvPolynomial.X 2) r k) := by
    simp only [map_wordPQStirlingOfPos, map_genPQStirling]
    change wordPQStirlingOfPos s _ _ (qL : L) _ _ _ _ = genPQStirling s _ _ (qL : L) _ _
    rw [← wordPQStirling_of_pos hs, wordPQStirling_ones_eq_genPQStirling]
  simpa only [map_wordPQStirlingOfPos, map_genPQStirling, MvPolynomial.eval₂Hom_X',
    ite_true, ite_false_of (by decide : (1 : Fin 3) ≠ 0),
    ite_false_of (by decide : (2 : Fin 3) ≠ 0),
    ite_false_of (by decide : (2 : Fin 3) ≠ 1)] using eval3_eq_of_away_eq h p q hidL

end OnesSpecialization

end WordIndexedStirling

end Papers.arxiv_2606_22585
