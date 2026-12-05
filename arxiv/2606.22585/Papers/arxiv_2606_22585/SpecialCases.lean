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

public import Papers.arxiv_2606_22585.Partitions

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Monomial Specialization, Normal Ordering of $X^m Y^n$, and Special Algebras

This module formalizes Section 2.1 (monomial specialization `f = X^s`) and Sections 2.2--2.3 of
Toufik Mansour, Lahcen Oussi, and Matthias Schork, *Normal ordering in the $(p,q)$-deformed
generalized Weyl algebra. I: Algebraic Framework and Combinatorial Identities*
(`arXiv:2606.22585v3`).

## Main declarations

- `gdPoly_X_pow`, `gdElem_X_pow`, `gdBoxElem_X_pow`: evaluation of $g_d(\lambda; Y)$ at
  $f(y) = y^s$ for $d \ge 1$.
- `sum_boxPart_pow_mul_pow`, `sum_boxPart_pow_mul_pow_homog`: box generating sums over
  $\mathcal{I}_{m - k, k}$ yielding `QAnalogue.qBinom` (and homogeneous `pqBinom`).
- `IsPQGenWeylTriple.X_pow_mul_Y`, `IsPQGenWeylTriple.X_pow_mul_Y_pow`: normal ordering formulas
  for $X^m Y$ and $X^m Y^n$ in $A_{s; h \mid p, q}$, together with their $p = 1$, $h = 0$,
  $m = 1$, and $\mathcal{O}(h^2)$ specializations.
- `IsPQGenWeylTriple.structure_const_weyl`, `IsPQGenWeylTriple.structure_const_shift`,
  `IsPQGenWeylTriple.structure_const_shift_p_one`, `IsPQGenWeylTriple.structure_const_jordan`,
  `IsPQGenWeylTriple.structure_const_s3`: normal-ordered product structure constants
  $\mathscr{C}, \mathscr{D}, \mathscr{E}$ for $s = 0, 1, 2, 3$, plus the $q$- and $(p, q)$-shift
  and Sau-type polynomial shift identities.

## Source correspondence (`TLM_Part_I_arXiv_v3.tex`, `arXiv:2606.22585v3`)

- Section 2.1 (`f(y) = y^s`):
  - Corollary 2.9 (monomial evaluation of `g_d(\lambda; Y)`): `gdPoly_X_pow_all`,
    `gdElem_X_pow_all`, `gdPoly_X_pow`, `gdElem_X_pow`.
  - Lemma 2.10 (`\label{lpq}`, repaired to `QAnalogue.qBinom (p * q^(s - 1)) m k` and
    homogeneous `pqBinom`): `sum_boxPart_pow_mul_pow`, `sum_boxPart_pow_mul_pow_homog`.
  - Corollary 2.13 (`\label{xmycor}`, eq. `\label{xmyone}`): `IsPQGenWeylTriple.X_pow_mul_Y`,
    `IsPQGenWeylTriple.X_pow_mul_Y_one_left`.
- Section 2.2:
  - Proposition 2.14 (eq. `\label{xmyn}`): `IsPQGenWeylTriple.X_pow_mul_Y_pow`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_of_pos`, `IsPQGenWeylTriple.X_pow_mul_Y_pow_zero`.
  - Eq. `\label{xmynexpand}`, Remark 2.15 (`h = 0` and `p = 1`), Example 2.16 (`m = 1`):
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_expand`, `IsPQGenWeylTriple.X_pow_mul_Y_pow_h_zero`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_p_one`, `IsPQGenWeylTriple.X_mul_Y_pow_unit`.
- Section 2.3:
  - $s = 0$ (`\label{SectpqWeyl}`, eqs. `\label{xmynWeyl}`--`\label{xmynWeyl2}`, Proposition
    2.17 `\label{structurepqWeyl}`): `IsPQGenWeylTriple.X_pow_mul_Y_pow_weyl`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_weyl_p_one`, `IsPQGenWeylTriple.structure_const_weyl`.
  - $s = 1$ (`\label{Sectpqshift}`, eqs. `\label{xmynShiftp}`, and
    Proposition 2.18 `\label{structurepqshift}`, which in `v3` restrict to $p = 1$):
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_shift_p_one`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_shift_p_one_q_one`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_shift_pow_p_one`,
    `IsPQGenWeylTriple.structure_const_shift_p_one`; together with the general-$p$
    generalizations `IsPQGenWeylTriple.X_pow_mul_Y_pow_shift`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_shift_pow`, `IsPQGenWeylTriple.aeval_X_mul_Y_pow_shift`,
    `IsPQGenWeylTriple.aeval_X_mul_Y_sau`, and `IsPQGenWeylTriple.structure_const_shift`.
  - $s = 2$ (`\label{SectpqJordan}`, eqs. `\label{xmynJordan}`--`\label{xmynJordan2}`,
    Proposition 2.19 `\label{structurepqJordan}`): `IsPQGenWeylTriple.X_pow_mul_Y_pow_jordan`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_jordan_pqBinom`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_jordan_factorial`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_jordan_p_one`,
    `IsPQGenWeylTriple.structure_const_jordan`,
    `IsPQGenWeylTriple.structure_const_jordan_pqBinom`.
  - $s = 3$ (`\label{Sects3}`, eq. `\label{xmyns3}`, Proposition 2.20
    `\label{structurepqdgWeyl}`): `IsPQGenWeylTriple.X_pow_mul_Y_pow_s3`,
    `IsPQGenWeylTriple.X_pow_mul_Y_pow_s3_genFactorial`,
    `IsPQGenWeylTriple.structure_const_s3`,
    `IsPQGenWeylTriple.structure_const_s3_genFactorial`.

## Formalization notes

See `Papers/arxiv_2606_22585/README.md` (`## Formalization Notes`) for the single-base
Gaussian binomial `QAnalogue.qBinom (p * q ^ (s - 1))` vs homogeneous twin-basic
`pqBinom p (q ^ (s - 1))` distinction in Lemma 2.10, Corollary 2.13, Proposition 2.14 (eq.
`\label{xmyn}`), and Section 2.3 ($s = 0, 2, 3$).
-/

@[expose] public section

namespace Papers.arxiv_2606_22585

open scoped BigOperators Polynomial

section MonomialSpecialization

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- For $s \ge 1$ and $d \ge 1$, the polynomial `gdPoly p q (X ^ s) (d + 1) lam` evaluates
explicitly to $q^{s \sum_j \lambda_j} (\prod_{j = 0}^{d - 1} [1 + (s - 1) (j + 1)]_{p, q})
  X^{1 + (s - 1) (d + 1)}$. -/
theorem gdPoly_X_pow {p q : R} {s : ℕ} (hs : 1 ≤ s) (d : ℕ) (lam : Fin (d + 1) → ℕ) :
    gdPoly p q ((Polynomial.X : R[X]) ^ s) (d + 1) lam =
      Polynomial.C (q ^ (s * ∑ j : Fin (d + 1), lam j) *
        ∏ j : Fin d, pqInt p q (1 + (s - 1) * (j.1 + 1))) *
        Polynomial.X ^ (1 + (s - 1) * (d + 1)) := by
  induction d with
  | zero =>
    rw [gdPoly_one]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← pow_mul,
      mul_comm (lam 0) s]
    have hexp : 1 + (s - 1) * 1 = s := by omega
    rw [hexp]
    simp
  | succ d ih =>
    rw [gdPoly_succ, ih (fun j ↦ lam (Fin.castSucc j))]
    have hcomp :
        ((Polynomial.X : R[X]) ^ s).comp (Polynomial.C (q ^ lam (Fin.last (d + 1))) *
          Polynomial.X) =
        Polynomial.C (q ^ (s * lam (Fin.last (d + 1)))) * Polynomial.X ^ s := by
      rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← pow_mul,
        mul_comm (lam (Fin.last (d + 1))) s]
    have hderiv :
        pqDeriv p q
          (Polynomial.C (q ^ (s * ∑ j : Fin (d + 1), lam (Fin.castSucc j)) *
              ∏ j : Fin d, pqInt p q (1 + (s - 1) * (j.1 + 1))) *
            Polynomial.X ^ (1 + (s - 1) * (d + 1))) =
        Polynomial.C (q ^ (s * ∑ j : Fin (d + 1), lam (Fin.castSucc j)) *
            (∏ j : Fin d, pqInt p q (1 + (s - 1) * (j.1 + 1))) *
              pqInt p q (1 + (s - 1) * (d + 1))) *
          Polynomial.X ^ ((s - 1) * (d + 1)) := by
      rw [← Polynomial.smul_eq_C_mul, map_smul, pqDeriv_X_pow, Nat.add_sub_cancel_left,
        Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
    rw [hcomp, hderiv]
    have hexpY : s + (s - 1) * (d + 1) = 1 + (s - 1) * (d + 2) := by
      have : s = (s - 1) + 1 := by omega
      nlinarith
    calc
      (Polynomial.C (q ^ (s * lam (Fin.last (d + 1)))) * Polynomial.X ^ s) *
          (Polynomial.C (q ^ (s * ∑ x : Fin (d + 1), lam x.castSucc) *
            (∏ x : Fin d, pqInt p q (1 + (s - 1) * (x.1 + 1))) *
              pqInt p q (1 + (s - 1) * (d + 1))) *
          Polynomial.X ^ ((s - 1) * (d + 1)))
        = Polynomial.C ((q ^ (s * ∑ x : Fin (d + 1), lam x.castSucc) *
            q ^ (s * lam (Fin.last (d + 1)))) *
            ((∏ x : Fin d, pqInt p q (1 + (s - 1) * (x.1 + 1))) *
              pqInt p q (1 + (s - 1) * (d + 1)))) *
          (Polynomial.X ^ s * Polynomial.X ^ ((s - 1) * (d + 1))) := by
            rw [mul_assoc (Polynomial.C (q ^ (s * lam (Fin.last (d + 1))))),
              mul_left_comm (Polynomial.X ^ s), ← mul_assoc (Polynomial.C _), ← Polynomial.C_mul]
            congr 2
            ring
      _ = Polynomial.C (q ^ (s * ∑ x : Fin (d + 2), lam x) *
            ∏ x : Fin (d + 1), pqInt p q (1 + (s - 1) * (x.1 + 1))) *
          Polynomial.X ^ (1 + (s - 1) * (d + 2)) := by
            rw [← pow_add (Polynomial.X : R[X]) s ((s - 1) * (d + 1)), hexpY, ← pow_add q,
              ← mul_add s, Fin.sum_univ_castSucc lam, Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]

/-- Unconditional evaluation of `gdPoly p q (X ^ s) d lam` valid for all $s, d \in \mathbb{N}$
(including $s = 0$ and $d = 0$):
$g_d(\lambda; y) = q^{s \sum_j \lambda_j} \left(\prod_{j = 1}^{d - 1} [1 + s j - j]_{p, q}\right)
  y^{1 + s d - d}$. -/
theorem gdPoly_X_pow_all (p q : R) (s d : ℕ) (lam : Fin d → ℕ) :
    gdPoly p q ((Polynomial.X : R[X]) ^ s) d lam =
      Polynomial.C (q ^ (s * ∑ j : Fin d, lam j) *
        ∏ j : Fin (d - 1), pqInt p q (1 + s * (j.1 + 1) - (j.1 + 1))) *
        Polynomial.X ^ (1 + s * d - d) := by
  cases d with
  | zero => simp [gdPoly_zero]
  | succ d =>
    cases s with
    | zero =>
      cases d with
      | zero => simp [gdPoly_one]
      | succ d =>
        have hgd0 : gdPoly p q (1 : R[X]) (d + 2) lam = 0 := by
          induction d with
          | zero => simp [gdPoly_succ]
          | succ d ih =>
            rw [gdPoly_succ, ih (fun j ↦ lam (Fin.castSucc j)), map_zero, mul_zero]
        simp [pow_zero, hgd0]
    | succ s =>
      have hexp : ∀ k : ℕ, 1 + (s + 1) * k - k = 1 + s * k := fun k ↦ by
        rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
      simp only [hexp]
      exact gdPoly_X_pow (Nat.succ_pos s) d lam

/-- Unconditional evaluation of `gdElem p q (X ^ s) Y lam` valid for all $s, d \in \mathbb{N}$:
$g_d(\lambda; Y) = q^{s \sum_j \lambda_j} \left(\prod_{j = 1}^{d - 1} [1 + s j - j]_{p, q}\right)
  Y^{1 + s d - d}$. -/
theorem gdElem_X_pow_all (p q : R) (s : ℕ) (Y : A) {d : ℕ} (lam : Fin d → ℕ) :
    gdElem p q ((Polynomial.X : R[X]) ^ s) Y lam =
      (q ^ (s * ∑ j : Fin d, lam j) *
        ∏ j : Fin (d - 1), pqInt p q (1 + s * (j.1 + 1) - (j.1 + 1))) •
          Y ^ (1 + s * d - d) := by
  rw [gdElem_def, gdPoly_X_pow_all, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    ← Algebra.smul_def]

/-- Algebra element version of `gdPoly_X_pow` for $s \ge 1$, $d \ge 1$. -/
lemma gdElem_X_pow {p q : R} {s : ℕ} (hs : 1 ≤ s) (Y : A) (d : ℕ) (lam : Fin (d + 1) → ℕ) :
    gdElem p q ((Polynomial.X : R[X]) ^ s) Y lam =
      (q ^ (s * ∑ j : Fin (d + 1), lam j) *
        ∏ j : Fin d, pqInt p q (1 + (s - 1) * (j.1 + 1))) • Y ^ (1 + (s - 1) * (d + 1)) := by
  rw [gdElem_def, gdPoly_X_pow hs d lam, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    ← Algebra.smul_def]

/-- Young diagram box version of `gdElem_X_pow` for $s \ge 1$ and $k \ge 1$. -/
lemma gdBoxElem_X_pow {p q : R} {s : ℕ} (hs : 1 ≤ s) (Y : A) {ℓ k : ℕ} (lam : BoxPart ℓ (k + 1)) :
    gdBoxElem p q ((Polynomial.X : R[X]) ^ s) Y lam =
      (q ^ (s * lam.1.card) * ∏ j : Fin k, pqInt p q (1 + (s - 1) * (j.1 + 1))) •
        Y ^ (1 + (s - 1) * (k + 1)) := by
  have hcard : ∑ j : Fin (k + 1), lam.1.rowLen j.1 = lam.1.card := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam.1.rowLen i) (k + 1),
      ← YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le]
  rw [gdBoxElem_def, gdElem_X_pow hs Y k (fun j : Fin (k + 1) ↦ lam.1.rowLen j.1), hcard]

/-- Generating sum of $p^{|\lambda|} q^{(s - 1) |\lambda|}$ over Young diagrams
$\lambda \in \mathcal{I}_{m - k, k}$, evaluating to the single-base Gaussian binomial
`QAnalogue.qBinom (p * q ^ (s - 1)) m k`. -/
theorem sum_boxPart_pow_mul_pow (p q : R) (s : ℕ) {m k : ℕ} (hk : k ≤ m) :
    ∑ lam : BoxPart (m - k) k, p ^ lam.1.card * q ^ ((s - 1) * lam.1.card) =
      QAnalogue.qBinom (p * q ^ (s - 1)) m k := by
  have hsum : (∑ lam : BoxPart (m - k) k, p ^ lam.1.card * q ^ ((s - 1) * lam.1.card)) =
      ∑ lam : BoxPart (m - k) k, (p * q ^ (s - 1)) ^ lam.1.card := by
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm (s - 1) lam.1.card]
  rw [hsum, sum_boxPart_pow_card_eq_qBinom _ hk]

/-- Homogeneous twin-basic partition generating sum over $\mathcal{I}_{m - k, k}$:
$\sum_{\lambda \in \mathcal{I}_{m - k, k}} p^{|\lambda|} (q^{s - 1})^{k (m - k) - |\lambda|} =
  \binom{m}{k}_{p, q^{s - 1}}$. -/
theorem sum_boxPart_pow_mul_pow_homog (p : R) (q : Rˣ) (s : ℕ) {m k : ℕ} (hk : k ≤ m) :
    ∑ lam : BoxPart (m - k) k,
        p ^ lam.1.card * ((q ^ (s - 1) : Rˣ) : R) ^ (k * (m - k) - lam.1.card) =
      pqBinom p (((q ^ (s - 1) : Rˣ) : R)) m k := by
  have hle : ∀ lam : BoxPart (m - k) k, lam.1.card ≤ k * (m - k) := fun lam ↦ by
    have hcard := YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le
    calc
      lam.1.card = ∑ i ∈ Finset.range k, lam.1.rowLen i := hcard
      _ ≤ ∑ _i ∈ Finset.range k, (m - k) := Finset.sum_le_sum fun i _ ↦ lam.rowLen_le i
      _ = k * (m - k) := by simp
  have hsum :
      (∑ lam : BoxPart (m - k) k,
        p ^ lam.1.card * ((q ^ (s - 1) : Rˣ) : R) ^ (k * (m - k) - lam.1.card)) =
      ((q ^ (s - 1) : Rˣ) : R) ^ (k * (m - k)) *
        ∑ lam : BoxPart (m - k) k,
          (p * (((q ^ (s - 1) : Rˣ)⁻¹ : Rˣ) : R)) ^ lam.1.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have hl : lam.1.card ≤ k * (m - k) := hle lam
    have hval : ((q ^ (s - 1) : Rˣ) : R) ^ (k * (m - k) - lam.1.card) =
        ((q ^ (s - 1) : Rˣ) : R) ^ (k * (m - k)) *
          (((q ^ (s - 1) : Rˣ)⁻¹ : Rˣ) : R) ^ lam.1.card := by
      have hpow : (((q ^ (s - 1) : Rˣ) ^ ((k * (m - k) - lam.1.card : ℕ) : ℤ) : Rˣ) : R) =
          (((q ^ (s - 1) : Rˣ) ^ ((k * (m - k) : ℕ) : ℤ) *
            ((q ^ (s - 1) : Rˣ)⁻¹) ^ ((lam.1.card : ℕ) : ℤ) : Rˣ) : R) := by
        rw [inv_zpow, ← zpow_sub, Int.ofNat_sub hl]
      simpa only [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val] using hpow
    rw [hval, mul_pow]
    ring
  rw [hsum, sum_boxPart_pow_card_eq_qBinom _ hk,
    ← pqBinom_eq_unit_pow_mul_qBinom_right p (q ^ (s - 1)) m k]

end MonomialSpecialization

namespace IsPQGenWeylTriple

section NormalOrderingPowers

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Partition-sum derivation of normal ordering of $X^m Y$ for $s \ge 1$ over unit `q : Rˣ`,
combining `IsPQCommTriple.X_pow_mul_Y`, `gdBoxElem_X_pow`, and `sum_boxPart_pow_mul_pow`. -/
theorem X_pow_mul_Y_from_partition {s : ℕ} (hs : 1 ≤ s) {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) (m : ℕ) :
    X ^ m * Y =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * (q : R) ^ (m - k) * QAnalogue.qBinom (p * (q : R) ^ (s - 1)) m k *
          pqStepProd p (q : R) s 1 k) •
            (Y ^ (1 + (s - 1) * k) * Z ^ k * X ^ (m - k)) := by
  rw [ht.toCommTriple.X_pow_mul_Y q m]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  cases k with
  | zero =>
    have h0 : ∀ lam : BoxPart (m - 0) 0, lam = ⟨⊥, YoungDiagram.fitsInBox_bot 0 (m - 0)⟩ := by
      intro lam
      refine Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
      rw [YoungDiagram.rowLen_bot]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.zero_le i))
    rw [Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot 0 (m - 0)⟩
      (fun μ _ hne ↦ absurd (h0 μ) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [gdBoxElem_def]
    simp [YoungDiagram.card]
  | succ k =>
    have hbox :
        (∑ lam : BoxPart (m - (k + 1)) (k + 1),
          (((q ^ ((m - (k + 1) : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) * p ^ lam.1.card) •
            gdBoxElem p (q : R) ((Polynomial.X : R[X]) ^ s) Y lam) =
        ((q : R) ^ (m - (k + 1)) * QAnalogue.qBinom (p * (q : R) ^ (s - 1)) m (k + 1) *
          pqStepProd p (q : R) s 1 (k + 1)) • Y ^ (1 + (s - 1) * (k + 1)) := by
      have hterm : ∀ lam : BoxPart (m - (k + 1)) (k + 1),
          (((q ^ ((m - (k + 1) : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) * p ^ lam.1.card) •
            gdBoxElem p (q : R) ((Polynomial.X : R[X]) ^ s) Y lam =
          ((q : R) ^ (m - (k + 1)) * pqStepProd p (q : R) s 1 (k + 1)) •
            ((p ^ lam.1.card * (q : R) ^ ((s - 1) * lam.1.card)) •
              Y ^ (1 + (s - 1) * (k + 1))) := by
        intro lam
        rw [gdBoxElem_X_pow hs Y lam, smul_smul, smul_smul,
          pqStepProd_of_pos p (q : R) hs 1 (k + 1),
          Fin.prod_univ_eq_prod_range (fun j ↦ pqInt p (q : R) (1 + (s - 1) * (j + 1))) k]
        congr 1
        have hq : ((q ^ (((m : ℤ) - ((k : ℤ) + 1) - (lam.1.card : ℤ))) : Rˣ) : R) *
            (q : R) ^ (s * lam.1.card) =
            (q : R) ^ (m - (k + 1)) * (q : R) ^ ((s - 1) * lam.1.card) := by
          have hmk : k + 1 ≤ m := hkm
          have hexp : ((m : ℤ) - ((k : ℤ) + 1) - (lam.1.card : ℤ)) +
              ((s * lam.1.card : ℕ) : ℤ) =
              ((m - (k + 1) : ℕ) : ℤ) + (((s - 1) * lam.1.card : ℕ) : ℤ) := by
            zify [hs, hmk]
            ring
          calc
            ((q ^ (((m : ℤ) - ((k : ℤ) + 1) - (lam.1.card : ℤ))) : Rˣ) : R) *
                (q : R) ^ (s * lam.1.card)
              = (((q ^ ((m : ℤ) - ((k : ℤ) + 1) - (lam.1.card : ℤ)) *
                  q ^ ((s * lam.1.card : ℕ) : ℤ) : Rˣ) : R)) := by
                rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
            _ = (((q ^ (((m - (k + 1) : ℕ) : ℤ) + (((s - 1) * lam.1.card : ℕ) : ℤ)) :
                  Rˣ) : R)) := by
                rw [← zpow_add]
                exact congrArg (fun e : ℤ ↦ ((q ^ e : Rˣ) : R)) hexp
            _ = (q : R) ^ (m - (k + 1)) * (q : R) ^ ((s - 1) * lam.1.card) := by
                rw [zpow_add, Units.val_mul, zpow_natCast, zpow_natCast,
                  Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        calc
          ((q ^ ((m - (k + 1) : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) * p ^ lam.1.card *
              ((q : R) ^ (s * lam.1.card) *
                ∏ j ∈ Finset.range k, pqInt p (q : R) (1 + (s - 1) * (j + 1)))
            = (((q ^ ((m : ℤ) - ((k : ℤ) + 1) - (lam.1.card : ℤ)) : Rˣ) : R) *
                (q : R) ^ (s * lam.1.card)) * p ^ lam.1.card *
                ∏ j ∈ Finset.range k, pqInt p (q : R) (1 + (s - 1) * (j + 1)) := by
                ring
          _ = ((q : R) ^ (m - (k + 1)) * (q : R) ^ ((s - 1) * lam.1.card)) * p ^ lam.1.card *
                ∏ j ∈ Finset.range k, pqInt p (q : R) (1 + (s - 1) * (j + 1)) := by rw [hq]
          _ = (q : R) ^ (m - (k + 1)) *
                ((∏ j ∈ Finset.range k, pqInt p (q : R) (1 + (s - 1) * (j + 1))) *
                  pqInt p (q : R) (1 + (s - 1) * 0)) *
                (p ^ lam.1.card * (q : R) ^ ((s - 1) * lam.1.card)) := by
                simp only [mul_zero, add_zero, pqInt_one, mul_one]; ring
          _ = (q : R) ^ (m - (k + 1)) *
                (∏ j ∈ Finset.range (k + 1), pqInt p (q : R) (1 + (s - 1) * j)) *
                (p ^ lam.1.card * (q : R) ^ ((s - 1) * lam.1.card)) := by
                rw [← Finset.prod_range_succ' (fun j ↦ pqInt p (q : R) (1 + (s - 1) * j)) k]
      rw [Finset.sum_congr rfl (fun lam _ ↦ hterm lam), ← Finset.smul_sum, ← Finset.sum_smul,
        sum_boxPart_pow_mul_pow p (q : R) s hkm, smul_smul]
      congr 1
      ring
    have hbox' :
        (∑ lam : BoxPart (m - (k + 1)) (k + 1),
          (((q ^ ((m : ℤ) - ((k + 1 : ℕ) : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) *
            p ^ lam.1.card) • gdBoxElem p (q : R) ((Polynomial.X : R[X]) ^ s) Y lam) =
        ((q : R) ^ (m - (k + 1)) * QAnalogue.qBinom (p * (q : R) ^ (s - 1)) m (k + 1) *
          pqStepProd p (q : R) s 1 (k + 1)) • Y ^ (1 + (s - 1) * (k + 1)) := by
      have hcast : ∀ lam : BoxPart (m - (k + 1)) (k + 1),
          ((m : ℤ) - ((k + 1 : ℕ) : ℤ) - (lam.1.card : ℤ)) =
            ((m : ℤ) - ((k : ℤ) + 1) - (lam.1.card : ℤ)) := fun lam ↦ by omega
      simp_rw [hcast]
      exact hbox
    rw [hbox', smul_mul_assoc, smul_mul_assoc, smul_smul]
    congr 1
    ring

/-- Normal ordered form of $X^m Y^n$ for $s \ge 1$, characteristic-free over any commutative
ring `R` without unit assumptions on `q`:
$X^m Y^n = \sum_{k = 0}^m \left(h^k q^{n (m - k)} \binom{m}{k}_{p q^{s - 1}}
  \prod_{j = 0}^{k - 1} [n + (s - 1) j]_{p, q}\right) Y^{n + (s - 1) k} Z_p^k X^{m - k}$. -/
theorem X_pow_mul_Y_pow_of_pos {s : ℕ} (hs : 1 ≤ s) {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) m k *
          pqStepProd p q s n k) •
            (Y ^ (n + (s - 1) * k) * Z ^ k * X ^ (m - k)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep : X ^ (m + 1) * Y ^ n = X * (X ^ m * Y ^ n) := by rw [pow_succ', mul_assoc]
    rw [hstep, ih, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        X * ((h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) m k *
            pqStepProd p q s n k) • (Y ^ (n + (s - 1) * k) * Z ^ k * X ^ (m - k))) =
          (h ^ k * q ^ (n * (m + 1 - k)) *
            ((p * q ^ (s - 1)) ^ k * QAnalogue.qBinom (p * q ^ (s - 1)) m k) *
            pqStepProd p q s n k) • (Y ^ (n + (s - 1) * k) * Z ^ k * X ^ (m + 1 - k)) +
          (h ^ (k + 1) * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) m k *
            pqStepProd p q s n (k + 1)) • (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) *
              X ^ (m - k)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hXZ : X * Z ^ k = p ^ k • (Z ^ k * X) := by
        simpa [pow_one, one_mul] using ht.X_pow_mul_Z_pow 1 k
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ht.X_mul_Y_pow (n + (s - 1) * k),
        add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_add, smul_smul, smul_smul]
      congr 1
      · rw [mul_assoc (Y ^ (n + (s - 1) * k)) X (Z ^ k), hXZ, mul_smul_comm, smul_mul_assoc,
          smul_smul, mul_assoc (Y ^ (n + (s - 1) * k)) (Z ^ k * X) (X ^ (m - k)),
          mul_assoc (Z ^ k) X (X ^ (m - k)), ← pow_succ' X (m - k), ← hsub,
          ← mul_assoc (Y ^ (n + (s - 1) * k)) (Z ^ k) (X ^ (m + 1 - k))]
        congr 1
        rw [mul_pow, ← pow_mul, hsub, mul_add n (m - k) 1, mul_one,
          pow_add q (n * (m - k)) n, pow_add q n ((s - 1) * k)]
        ring
      · rw [mul_assoc (Y ^ s) (Y ^ (n + (s - 1) * k - 1)) Z, ← mul_assoc (Y ^ s),
          ← pow_add Y s (n + (s - 1) * k - 1),
          mul_assoc (Y ^ (s + (n + (s - 1) * k - 1))) Z (Z ^ k), ← pow_succ' Z k,
          pqStepProd_of_pos p q hs n (k + 1), pqStepProd_of_pos p q hs n k,
          Finset.prod_range_succ]
        rcases eq_or_ne (n + (s - 1) * k) 0 with h0 | hpos
        · rw [h0, pqInt_zero]
          simp only [mul_zero, zero_smul]
        · have hYexp : s + (n + (s - 1) * k - 1) = n + (s - 1) * (k + 1) := by
            have hs1 : s = (s - 1) + 1 := by omega
            have hne1 : 1 ≤ n + (s - 1) * k := Nat.one_le_iff_ne_zero.mpr hpos
            calc
              s + (n + (s - 1) * k - 1) = (s - 1) + 1 + (n + (s - 1) * k - 1) := by rw [← hs1]
              _ = (s - 1) + (n + (s - 1) * k - 1 + 1) := by ring
              _ = (s - 1) + (n + (s - 1) * k) := by rw [Nat.sub_add_cancel hne1]
              _ = n + (s - 1) * (k + 1) := by ring
          rw [hYexp]
          congr 1
          ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let A0 (k : ℕ) : A :=
      (h ^ k * q ^ (n * (m + 1 - k)) *
        ((p * q ^ (s - 1)) ^ k * QAnalogue.qBinom (p * q ^ (s - 1)) m k) *
        pqStepProd p q s n k) • (Y ^ (n + (s - 1) * k) * Z ^ k * X ^ (m + 1 - k))
    let B0 (k : ℕ) : A :=
      (h ^ (k + 1) * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) m k *
        pqStepProd p q s n (k + 1)) • (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k))
    rw [Finset.sum_range_succ' A0 m, Finset.sum_range_succ B0 m, Finset.sum_range_succ' (fun k ↦
      (h ^ k * q ^ (n * (m + 1 - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) (m + 1) k *
        pqStepProd p q s n k) • (Y ^ (n + (s - 1) * k) * Z ^ k * X ^ (m + 1 - k))) (m + 1),
      Finset.sum_range_succ (fun k ↦
        (h ^ (k + 1) * q ^ (n * (m + 1 - (k + 1))) * QAnalogue.qBinom (p * q ^ (s - 1)) (m + 1)
          (k + 1) * pqStepProd p q s n (k + 1)) •
          (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m + 1 - (k + 1)))) m]
    simp only [A0, B0, pow_zero, one_mul, QAnalogue.qBinom_zero_right, pqStepProd_zero_right,
      mul_one, Nat.sub_zero, mul_zero, QAnalogue.qBinom_self, Nat.sub_self,
      Nat.add_sub_add_right, add_zero]
    have hmid :
        (∑ k ∈ Finset.range m,
          (h ^ (k + 1) * q ^ (n * (m - k)) *
            ((p * q ^ (s - 1)) ^ (k + 1) * QAnalogue.qBinom (p * q ^ (s - 1)) m (k + 1)) *
            pqStepProd p q s n (k + 1)) •
              (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k))) +
        (∑ k ∈ Finset.range m,
          (h ^ (k + 1) * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) m k *
            pqStepProd p q s n (k + 1)) •
              (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k))) =
        ∑ k ∈ Finset.range m,
          (h ^ (k + 1) * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) (m + 1) (k + 1) *
            pqStepProd p q s n (k + 1)) •
              (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, QAnalogue.qBinom_succ_succ]
      congr 1
      ring
    have hgoal :
        ∑ k ∈ Finset.range m,
            (h ^ (k + 1) * q ^ (n * (m - k)) *
              ((p * q ^ (s - 1)) ^ (k + 1) * QAnalogue.qBinom (p * q ^ (s - 1)) m (k + 1)) *
              pqStepProd p q s n (k + 1)) •
              (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) +
          q ^ (n * (m + 1)) • (Y ^ n * X ^ (m + 1)) +
        (∑ k ∈ Finset.range m,
            (h ^ (k + 1) * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) m k *
              pqStepProd p q s n (k + 1)) •
              (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) +
          (h ^ (m + 1) * pqStepProd p q s n (m + 1)) •
            (Y ^ (n + (s - 1) * (m + 1)) * Z ^ (m + 1))) =
        ∑ k ∈ Finset.range m,
            (h ^ (k + 1) * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) (m + 1) (k + 1) *
              pqStepProd p q s n (k + 1)) •
              (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) +
          (h ^ (m + 1) * pqStepProd p q s n (m + 1)) •
            (Y ^ (n + (s - 1) * (m + 1)) * Z ^ (m + 1)) +
          q ^ (n * (m + 1)) • (Y ^ n * X ^ (m + 1)) := by
      calc
        _ = (∑ k ∈ Finset.range m,
              (h ^ (k + 1) * q ^ (n * (m - k)) *
                ((p * q ^ (s - 1)) ^ (k + 1) * QAnalogue.qBinom (p * q ^ (s - 1)) m (k + 1)) *
                pqStepProd p q s n (k + 1)) •
                (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) +
            ∑ k ∈ Finset.range m,
              (h ^ (k + 1) * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ (s - 1)) m k *
                pqStepProd p q s n (k + 1)) •
                (Y ^ (n + (s - 1) * (k + 1)) * Z ^ (k + 1) * X ^ (m - k))) +
            (h ^ (m + 1) * pqStepProd p q s n (m + 1)) •
              (Y ^ (n + (s - 1) * (m + 1)) * Z ^ (m + 1)) +
            q ^ (n * (m + 1)) • (Y ^ n * X ^ (m + 1)) := by abel
        _ = _ := by rw [hmid]
    simpa only [add_comm 1 m, add_comm 1 _] using hgoal

/-- Normal ordered form of $X^m Y$ in $A_{s; h \mid p, q}$ for $s \ge 1$ over any commutative
ring `R`, without unit assumptions on `q`. -/
theorem X_pow_mul_Y_of_pos {s : ℕ} (hs : 1 ≤ s) {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (m : ℕ) :
    X ^ m * Y =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (m - k) * QAnalogue.qBinom (p * q ^ (s - 1)) m k *
          pqStepProd p q s 1 k) •
            (Y ^ (1 + (s - 1) * k) * Z ^ k * X ^ (m - k)) := by
  simpa using ht.X_pow_mul_Y_pow_of_pos hs m 1

/-- Normal ordered form of $X^m Y^n$ in the $(p, q)$-deformed Weyl algebra ($s = 0$) over unit
`q : Rˣ`:
$X^m Y^n = \sum_{k = 0}^m \left(h^k q^{n (m - k)} \binom{m}{k}_{p q^{-1}}
  a_{0; p, q}(n, k)\right) Y^{n - k} Z_p^k X^{m - k}$,
where `pqStepProd p (q : R) 0 n k` vanishes automatically for $k > n$. -/
theorem X_pow_mul_Y_pow_zero {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple 0 h p (q : R) X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
          pqStepProd p (q : R) 0 n k) •
            (Y ^ (n - k) * Z ^ k * X ^ (m - k)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep : X ^ (m + 1) * Y ^ n = X * (X ^ m * Y ^ n) := by rw [pow_succ', mul_assoc]
    rw [hstep, ih, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        X * ((h ^ k * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
            pqStepProd p (q : R) 0 n k) • (Y ^ (n - k) * Z ^ k * X ^ (m - k))) =
          (h ^ k * (q : R) ^ (n * (m + 1 - k)) *
            ((p * ((q⁻¹ : Rˣ) : R)) ^ k * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k) *
            pqStepProd p (q : R) 0 n k) • (Y ^ (n - k) * Z ^ k * X ^ (m + 1 - k)) +
          (h ^ (k + 1) * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
            pqStepProd p (q : R) 0 n (k + 1)) • (Y ^ (n - (k + 1)) * Z ^ (k + 1) *
              X ^ (m - k)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hXZ : X * Z ^ k = p ^ k • (Z ^ k * X) := by
        simpa [pow_one, one_mul] using ht.X_pow_mul_Z_pow 1 k
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ht.X_mul_Y_pow (n - k), add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_add, smul_smul,
        smul_smul]
      congr 1
      · rw [mul_assoc (Y ^ (n - k)) X (Z ^ k), hXZ, mul_smul_comm, smul_mul_assoc, smul_smul,
          mul_assoc (Y ^ (n - k)) (Z ^ k * X) (X ^ (m - k)),
          mul_assoc (Z ^ k) X (X ^ (m - k)), ← pow_succ' X (m - k), ← hsub,
          ← mul_assoc (Y ^ (n - k)) (Z ^ k) (X ^ (m + 1 - k))]
        rcases le_or_gt k n with hkn | hlt
        · have hsubn : n - k + k = n := Nat.sub_add_cancel hkn
          congr 1
          calc
            (h ^ k * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
                pqStepProd p (q : R) 0 n k) * (q : R) ^ (n - k) * p ^ k
              = h ^ k * (q : R) ^ (n * (m - k)) * ((q : R) ^ (n - k) * (q : R) ^ k) *
                  ((p * ((q⁻¹ : Rˣ) : R)) ^ k * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k) *
                  pqStepProd p (q : R) 0 n k := by
                rw [mul_pow]
                have hqinv : (q : R) ^ k * ((q⁻¹ : Rˣ) : R) ^ k = 1 := by
                  rw [← mul_pow, Units.mul_inv, one_pow]
                calc
                  _ = h ^ k * (q : R) ^ (n * (m - k)) * ((q : R) ^ (n - k) * 1) *
                        (p ^ k * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k) *
                        pqStepProd p (q : R) 0 n k := by rw [mul_one]; ring
                  _ = _ := by rw [← hqinv]; ring
            _ = h ^ k * (q : R) ^ (n * (m + 1 - k)) *
                  ((p * ((q⁻¹ : Rˣ) : R)) ^ k * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k) *
                  pqStepProd p (q : R) 0 n k := by
                rw [← pow_add, hsubn, hsub, mul_add n (m - k) 1, mul_one, pow_add]
                ring
        · rw [pqStepProd_zero, ite_eq_right (not_le.mpr hlt)]
          simp
      · rcases le_or_gt (k + 1) n with hkn | hlt
        · have hkn0 : k ≤ n := Nat.le_of_succ_le hkn
          rw [pow_zero, one_mul, show n - k - 1 = n - (k + 1) by omega,
            mul_assoc (Y ^ (n - (k + 1))) Z (Z ^ k), ← pow_succ' Z k,
            pqStepProd_zero, pqStepProd_zero, ite_eq_left hkn0, ite_eq_left hkn,
            Finset.prod_range_succ]
          congr 1
          ring
        · have hzeroR : pqStepProd p (q : R) 0 n (k + 1) = 0 := by
            rw [pqStepProd_zero, ite_eq_right (not_le.mpr hlt)]
          rw [hzeroR, mul_zero, zero_smul]
          rcases le_or_gt k n with hkn0 | hgt0
          · obtain rfl : k = n := by omega
            simp
          · have hzeroL : pqStepProd p (q : R) 0 n k = 0 := by
              rw [pqStepProd_zero, ite_eq_right (not_le.mpr hgt0)]
            rw [hzeroL, mul_zero, zero_mul, zero_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    let A0 (k : ℕ) : A :=
      (h ^ k * (q : R) ^ (n * (m + 1 - k)) *
        ((p * ((q⁻¹ : Rˣ) : R)) ^ k * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k) *
        pqStepProd p (q : R) 0 n k) • (Y ^ (n - k) * Z ^ k * X ^ (m + 1 - k))
    let B0 (k : ℕ) : A :=
      (h ^ (k + 1) * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
        pqStepProd p (q : R) 0 n (k + 1)) • (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k))
    rw [Finset.sum_range_succ' A0 m, Finset.sum_range_succ B0 m, Finset.sum_range_succ' (fun k ↦
      (h ^ k * (q : R) ^ (n * (m + 1 - k)) *
        QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) (m + 1) k *
        pqStepProd p (q : R) 0 n k) • (Y ^ (n - k) * Z ^ k * X ^ (m + 1 - k))) (m + 1),
      Finset.sum_range_succ (fun k ↦
        (h ^ (k + 1) * (q : R) ^ (n * (m + 1 - (k + 1))) *
          QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) (m + 1) (k + 1) *
          pqStepProd p (q : R) 0 n (k + 1)) •
          (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m + 1 - (k + 1)))) m]
    simp only [A0, B0, pow_zero, one_mul, QAnalogue.qBinom_zero_right, pqStepProd_zero_right,
      mul_one, Nat.sub_zero, mul_zero, QAnalogue.qBinom_self, Nat.sub_self,
      Nat.add_sub_add_right]
    have hmid :
        (∑ k ∈ Finset.range m,
          (h ^ (k + 1) * (q : R) ^ (n * (m - k)) *
            ((p * ((q⁻¹ : Rˣ) : R)) ^ (k + 1) *
              QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m (k + 1)) *
            pqStepProd p (q : R) 0 n (k + 1)) •
              (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k))) +
        (∑ k ∈ Finset.range m,
          (h ^ (k + 1) * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
            pqStepProd p (q : R) 0 n (k + 1)) •
              (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k))) =
        ∑ k ∈ Finset.range m,
          (h ^ (k + 1) * (q : R) ^ (n * (m - k)) *
            QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) (m + 1) (k + 1) *
            pqStepProd p (q : R) 0 n (k + 1)) •
              (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, QAnalogue.qBinom_succ_succ]
      congr 1
      ring
    have hgoal :
        ∑ k ∈ Finset.range m,
            (h ^ (k + 1) * (q : R) ^ (n * (m - k)) *
              ((p * ((q⁻¹ : Rˣ) : R)) ^ (k + 1) *
                QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m (k + 1)) *
              pqStepProd p (q : R) 0 n (k + 1)) •
              (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) +
          (q : R) ^ (n * (m + 1)) • (Y ^ n * X ^ (m + 1)) +
        (∑ k ∈ Finset.range m,
            (h ^ (k + 1) * (q : R) ^ (n * (m - k)) *
              QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
              pqStepProd p (q : R) 0 n (k + 1)) •
              (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) +
          (h ^ (m + 1) * pqStepProd p (q : R) 0 n (m + 1)) •
            (Y ^ (n - (m + 1)) * Z ^ (m + 1))) =
        ∑ k ∈ Finset.range m,
            (h ^ (k + 1) * (q : R) ^ (n * (m - k)) *
              QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) (m + 1) (k + 1) *
              pqStepProd p (q : R) 0 n (k + 1)) •
              (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) +
          (h ^ (m + 1) * pqStepProd p (q : R) 0 n (m + 1)) •
            (Y ^ (n - (m + 1)) * Z ^ (m + 1)) +
          (q : R) ^ (n * (m + 1)) • (Y ^ n * X ^ (m + 1)) := by
      calc
        _ = (∑ k ∈ Finset.range m,
              (h ^ (k + 1) * (q : R) ^ (n * (m - k)) *
                ((p * ((q⁻¹ : Rˣ) : R)) ^ (k + 1) *
                  QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m (k + 1)) *
                pqStepProd p (q : R) 0 n (k + 1)) •
                (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k)) +
            ∑ k ∈ Finset.range m,
              (h ^ (k + 1) * (q : R) ^ (n * (m - k)) *
                QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
                pqStepProd p (q : R) 0 n (k + 1)) •
                (Y ^ (n - (k + 1)) * Z ^ (k + 1) * X ^ (m - k))) +
            (h ^ (m + 1) * pqStepProd p (q : R) 0 n (m + 1)) •
              (Y ^ (n - (m + 1)) * Z ^ (m + 1)) +
            (q : R) ^ (n * (m + 1)) • (Y ^ n * X ^ (m + 1)) := by abel
        _ = _ := by rw [hmid]
    simpa only [add_comm 1 m, add_comm 1 _] using hgoal

/-- Unified normal ordered form of $X^m Y^n$ in $A_{s; h \mid p, q}$: for any unit $q \in R^\times$
and any $s \in \mathbb{N}$,
$X^m Y^n = \sum_{k = 0}^m \left(h^k q^{n (m - k)} \binom{m}{k}_{p q^{s - 1}} a_{s; p, q}(n, k)
  \right) Y^{n + s k - k} Z_p^k X^{m - k}$. -/
theorem X_pow_mul_Y_pow {s : ℕ} {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * (q : R) ^ (n * (m - k)) *
          QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) m k *
          pqStepProd p (q : R) s n k) •
            (Y ^ (n + s * k - k) * Z ^ k * X ^ (m - k)) := by
  cases s with
  | zero =>
    have hq : ((q ^ ((0 : ℕ) - 1 : ℤ) : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) := by
      have hexp : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
      rw [hexp, zpow_neg_one]
    simp only [Nat.zero_mul, Nat.add_zero, hq]
    exact ht.X_pow_mul_Y_pow_zero q m n
  | succ s =>
    have hq : ((q ^ (((s + 1 : ℕ) : ℤ) - 1) : Rˣ) : R) = (q : R) ^ s := by
      have hexp : (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) := by omega
      rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val]
    have hpow : ∀ k, n + (s + 1) * k - k = n + s * k := fun k ↦ by
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
    simp_rw [hq, hpow]
    simpa [Nat.succ_sub_one] using ht.X_pow_mul_Y_pow_of_pos (Nat.succ_pos s) m n

/-- Normal ordered form of $X^m Y$ in $A_{s; h \mid p, q}$ for any unit $q \in R^\times$ and
$s \in \mathbb{N}$ (`n = 1` specialization of `X_pow_mul_Y_pow`). -/
theorem X_pow_mul_Y {s : ℕ} {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) (m : ℕ) :
    X ^ m * Y =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * (q : R) ^ (m - k) *
          QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) m k *
          pqStepProd p (q : R) s 1 k) •
            (Y ^ (1 + s * k - k) * Z ^ k * X ^ (m - k)) := by
  simpa using ht.X_pow_mul_Y_pow q m 1

/-- Specialization of `X_pow_mul_Y` at $p = 1$ (where `pqBinom 1` and `QAnalogue.qBinom`
coincide). -/
theorem X_pow_mul_Y_one_left {s : ℕ} {h : R} (q : Rˣ) {X Y : A}
    (ht : IsPQGenWeylTriple s h (1 : R) (q : R) X Y (1 : A)) (m : ℕ) :
    X ^ m * Y =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * (q : R) ^ (m - k) *
          pqBinom (1 : R) ((q ^ ((s : ℤ) - 1) : Rˣ) : R) m k *
          pqStepProd (1 : R) (q : R) s 1 k) •
            (Y ^ (1 + s * k - k) * X ^ (m - k)) := by
  simpa [pqBinom_one_left, one_mul] using ht.X_pow_mul_Y q m

/-- Specialization of `X_pow_mul_Y_pow` at $p = 1$ (where `pqBinom 1` and `QAnalogue.qBinom`
coincide). -/
theorem X_pow_mul_Y_pow_p_one {s : ℕ} {h : R} (q : Rˣ) {X Y : A}
    (ht : IsPQGenWeylTriple s h (1 : R) (q : R) X Y (1 : A)) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * (q : R) ^ (n * (m - k)) *
          pqBinom (1 : R) ((q ^ ((s : ℤ) - 1) : Rˣ) : R) m k *
          pqStepProd (1 : R) (q : R) s n k) •
            (Y ^ (n + s * k - k) * X ^ (m - k)) := by
  simpa [pqBinom_one_left, one_mul] using ht.X_pow_mul_Y_pow q m n

/-- $h = 0$ specialization of `X_pow_mul_Y_pow` ($q$-commuting quantum plane):
$X^m Y^n = q^{n m} Y^n X^m$. -/
theorem X_pow_mul_Y_pow_h_zero {s : ℕ} {p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s (0 : R) p q X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n = q ^ (n * m) • (Y ^ n * X ^ m) := by
  have hXY : X * Y = q • (Y * X) := by simpa using ht.X_mul_Y
  simpa [mul_comm n m] using pow_mul_pow_of_skewCommute hXY m n

/-- Single-$X$ specialization $X Y^n = q^n Y^n X + h [n]_{p, q} Y^{n + s - 1} Z_p$
(for $n \ge 1$ when $s = 0$, or all $n \in \mathbb{N}$ when $s \ge 1$). -/
theorem X_mul_Y_pow_unit {s : ℕ} {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) {n : ℕ} (hn : 1 ≤ n ∨ 1 ≤ s) :
    X * Y ^ n = q ^ n • (Y ^ n * X) + (h * pqInt p q n) • (Y ^ (n + s - 1) * Z) := by
  rcases hn with hn1 | hs1
  · have hsum : s + (n - 1) = n + s - 1 := by omega
    simpa [← pow_add, hsum] using ht.X_mul_Y_pow n
  · cases n with
    | zero => simp
    | succ n =>
      have hsum : s + n = n + 1 + s - 1 := by omega
      simpa [← pow_add, hsum] using ht.X_mul_Y_pow (n + 1)

/-- Second-order $h$-expansion of $X^m Y^n$ separating the $k = 0$ and $k = 1$ summands
from the $k \ge 2$ remainder when $1 \le m$. -/
theorem X_pow_mul_Y_pow_expand {s : ℕ} {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    X ^ m * Y ^ n =
      (q : R) ^ (n * m) • (Y ^ n * X ^ m) +
      (h * (q : R) ^ (n * (m - 1)) *
        QAnalogue.qInt (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) m * pqInt p (q : R) n) •
          (Y ^ (n + s - 1) * Z * X ^ (m - 1)) +
      ∑ k ∈ Finset.Ico 2 (m + 1),
        (h ^ k * (q : R) ^ (n * (m - k)) *
          QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) m k *
          pqStepProd p (q : R) s n k) •
            (Y ^ (n + s * k - k) * Z ^ k * X ^ (m - k)) := by
  rw [ht.X_pow_mul_Y_pow q m n]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ r]
  have hshift :
      ∑ k ∈ Finset.range r,
        (h ^ (k + 2) * (q : R) ^ (n * (r + 1 - (k + 2))) *
          QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) (r + 1) (k + 2) *
          pqStepProd p (q : R) s n (k + 2)) •
            (Y ^ (n + s * (k + 2) - (k + 2)) * Z ^ (k + 2) * X ^ (r + 1 - (k + 2))) =
      ∑ k ∈ Finset.Ico 2 (r + 1 + 1),
        (h ^ k * (q : R) ^ (n * (r + 1 - k)) *
          QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) (r + 1) k *
          pqStepProd p (q : R) s n k) •
            (Y ^ (n + s * k - k) * Z ^ k * X ^ (r + 1 - k)) := by
    rw [show r + 1 + 1 = r + 2 by omega, ← Finset.sum_Ico_add' _ 0 r 2, Nat.Ico_zero_eq_range]
  rw [hshift]
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero0 : ∀ k, k ∈ Finset.Ico 2 (r + 1 + 1) →
        pqStepProd p (q : R) s 0 k = 0 := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      cases s with
      | zero => simp [pqStepProd_zero, show ¬ k ≤ 0 by omega]
      | succ s =>
        rw [pqStepProd_of_pos p (q : R) (Nat.succ_pos s)]
        exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega))
          (by rw [zero_add, mul_zero, pqInt_zero])
    have h1_0 : pqStepProd p (q : R) s 0 1 = 0 := by
      rw [pqStepProd_one_right, pqInt_zero]
    simp only [Nat.zero_mul, pow_zero, QAnalogue.qBinom_zero_right, pqStepProd_zero_right,
      mul_one, Nat.sub_zero, one_mul, h1_0, mul_zero, zero_smul, add_zero, Nat.add_sub_cancel,
      pqInt_zero]
    rw [add_comm]
  · have hexp1 : n + s * 1 - 1 = n + s - 1 := by omega
    have h1n : pqStepProd p (q : R) s n 1 = pqInt p (q : R) n := pqStepProd_one_right p (q : R) s n
    have hb1 : QAnalogue.qBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) (r + 1) 1 =
        QAnalogue.qInt (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) (r + 1) :=
      QAnalogue.qBinom_one_right _ _
    simp only [pow_zero, one_mul, QAnalogue.qBinom_zero_right, pqStepProd_zero_right,
      mul_one, Nat.sub_zero, h1n, hb1, Nat.add_sub_cancel, hexp1, mul_zero, add_zero]
    rw [add_comm _ (∑ x ∈ Finset.Ico 2 (r + 1 + 1), _), add_comm ((q : R) ^ (n * (r + 1)) • _),
      ← add_assoc]
    simp only [pow_one, Nat.zero_add]

end NormalOrderingPowers

section SpecialCases23

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma normalOrder_prod_of_X_pow_mul_Y_pow {s : ℕ} {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (r₁ r₂ s₁ s₂ t₁ t₂ : ℕ)
    (c : ℕ → R) (eY : ℕ → ℕ)
    (hXY : X ^ t₂ * Y ^ r₁ =
      ∑ k ∈ Finset.range (t₂ + 1), c k • (Y ^ eY k * Z ^ k * X ^ (t₂ - k))) :
    (Y ^ r₂ * Z ^ s₂ * X ^ t₂) * (Y ^ r₁ * Z ^ s₁ * X ^ t₁) =
      ∑ k ∈ Finset.range (t₂ + 1),
        (c k * p ^ (s₂ * eY k + s₁ * (t₂ - k))) •
          (Y ^ (r₂ + eY k) * Z ^ (s₂ + s₁ + k) * X ^ (t₂ + t₁ - k)) := by
  calc
    (Y ^ r₂ * Z ^ s₂ * X ^ t₂) * (Y ^ r₁ * Z ^ s₁ * X ^ t₁)
      = Y ^ r₂ * Z ^ s₂ * ((X ^ t₂ * Y ^ r₁) * Z ^ s₁ * X ^ t₁) := by
          simp only [mul_assoc]
    _ = ∑ k ∈ Finset.range (t₂ + 1),
          c k • (Y ^ r₂ * (Z ^ s₂ * Y ^ eY k) * Z ^ k * (X ^ (t₂ - k) * Z ^ s₁) * X ^ t₁) := by
          rw [hXY, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
          simp only [mul_assoc]
    _ = _ := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkt : k ≤ t₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hexpX : t₂ - k + t₁ = t₂ + t₁ - k := by omega
          rw [ht.Z_pow_mul_Y_pow s₂ (eY k), ht.X_pow_mul_Z_pow (t₂ - k) s₁]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← mul_assoc]
          congr 1
          · rw [mul_assoc _ (p ^ ((t₂ - k) * s₁)) (p ^ (s₂ * eY k)), ← pow_add p]
            congr 1
            rw [mul_comm (t₂ - k) s₁, add_comm]
          · rw [← hexpX, pow_add Y r₂ (eY k), pow_add X (t₂ - k) t₁]
            simp only [mul_assoc]
            congr 1
            have hZ : Z ^ s₂ * (Z ^ k * (Z ^ s₁ * (X ^ (t₂ - k) * X ^ t₁))) =
                Z ^ (s₂ + s₁ + k) * (X ^ (t₂ - k) * X ^ t₁) := by
              rw [← mul_assoc (Z ^ k), ← pow_add Z k s₁, add_comm k s₁, ← mul_assoc (Z ^ s₂),
                ← pow_add Z s₂ (s₁ + k), add_assoc]
            exact congrArg _ hZ

/-! ### $s = 0$: The $(p, q)$-deformed Weyl algebra -/

/-- Normal ordering of $X^m Y^n$ in $A_{0; h \mid p, q}$ over unit `q : Rˣ`, expressed via
`pqFactorial p (q : R) k * pqBinom p (q : R) n k` and `QAnalogue.qBinom (p * q⁻¹) m k`. -/
theorem X_pow_mul_Y_pow_weyl {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple 0 h p (q : R) X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) m k *
          pqFactorial p (q : R) k * pqBinom p (q : R) n k) •
            (Y ^ (n - k) * Z ^ k * X ^ (m - k)) := by
  rw [ht.X_pow_mul_Y_pow_zero q m n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pqStepProd_zero_eq_pqBinom_mul_pqFactorial]
  congr 1
  ring

/-- $p = 1$ specialization of `X_pow_mul_Y_pow_weyl` (`X^m Y^n` in the $q$-deformed Weyl algebra).
-/
theorem X_pow_mul_Y_pow_weyl_p_one {h : R} (q : Rˣ) {X Y : A}
    (ht : IsPQGenWeylTriple 0 h (1 : R) (q : R) X Y (1 : A)) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (min m n + 1),
        (h ^ k * (q : R) ^ ((n - k) * (m - k)) * QAnalogue.qFactorial (q : R) k *
          QAnalogue.qBinom (q : R) m k * QAnalogue.qBinom (q : R) n k) •
            (Y ^ (n - k) * X ^ (m - k)) := by
  rw [ht.X_pow_mul_Y_pow_weyl q m n]
  have hle : min m n + 1 ≤ m + 1 := Nat.succ_le_succ (min_le_left m n)
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have htail :
      ∑ k ∈ Finset.Ico (min m n + 1) (m + 1),
        (h ^ k * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom (1 * ((q⁻¹ : Rˣ) : R)) m k *
          pqFactorial (1 : R) (q : R) k * pqBinom (1 : R) (q : R) n k) •
            (Y ^ (n - k) * (1 : A) ^ k * X ^ (m - k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkgt : min m n < k := Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
    have hnk : n < k := by omega
    rw [pqBinom_one_left, QAnalogue.qBinom_eq_zero_of_lt _ hnk]
    simp
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkmin : k ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkm : k ≤ m := le_trans hkmin (min_le_left m n)
  have hkn : k ≤ n := le_trans hkmin (min_le_right m n)
  rw [one_mul, qBinom_inv_eq_pow_mul_qBinom q m k, pqFactorial_one_left, pqBinom_one_left,
    one_pow, mul_one]
  congr 1
  have hinv : (q : R) ^ (n * (m - k)) * ((q⁻¹ : Rˣ) : R) ^ (k * (m - k)) =
      (q : R) ^ ((n - k) * (m - k)) := by
    have hexp : n * (m - k) = (n - k) * (m - k) + k * (m - k) := by
      rw [← add_mul, Nat.sub_add_cancel hkn]
    rw [hexp, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  calc
    h ^ k * (q : R) ^ (n * (m - k)) *
        (((q⁻¹ : Rˣ) : R) ^ (k * (m - k)) * QAnalogue.qBinom (q : R) m k) *
        QAnalogue.qFactorial (q : R) k * QAnalogue.qBinom (q : R) n k
      = h ^ k * ((q : R) ^ (n * (m - k)) * ((q⁻¹ : Rˣ) : R) ^ (k * (m - k))) *
          QAnalogue.qFactorial (q : R) k * QAnalogue.qBinom (q : R) m k *
          QAnalogue.qBinom (q : R) n k := by ring
    _ = h ^ k * (q : R) ^ ((n - k) * (m - k)) * QAnalogue.qFactorial (q : R) k *
          QAnalogue.qBinom (q : R) m k * QAnalogue.qBinom (q : R) n k := by rw [hinv]

/-- Normal-ordered product structure constants of the $(p, q)$-deformed Weyl algebra
$A_{0; h \mid p, q}$ over unit `q : Rˣ`. -/
theorem structure_const_weyl {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple 0 h p (q : R) X Y Z) (r₁ r₂ s₁ s₂ t₁ t₂ : ℕ) :
    (Y ^ r₂ * Z ^ s₂ * X ^ t₂) * (Y ^ r₁ * Z ^ s₁ * X ^ t₁) =
      ∑ k ∈ Finset.range (t₂ + 1),
        (h ^ k * p ^ (s₂ * r₁ + s₁ * t₂ - k * (s₂ + s₁)) * (q : R) ^ (r₁ * (t₂ - k)) *
          pqFactorial p (q : R) k * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) t₂ k *
          pqBinom p (q : R) r₁ k) •
            (Y ^ (r₂ + r₁ - k) * Z ^ (s₂ + s₁ + k) * X ^ (t₂ + t₁ - k)) := by
  rw [normalOrder_prod_of_X_pow_mul_Y_pow ht r₁ r₂ s₁ s₂ t₁ t₂ _ (fun k ↦ r₁ - k)
    (ht.X_pow_mul_Y_pow_weyl q t₂ r₁)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases le_or_gt k r₁ with hkr | hgt
  · have hexpP : s₂ * (r₁ - k) + s₁ * (t₂ - k) = s₂ * r₁ + s₁ * t₂ - k * (s₂ + s₁) := by
      have h1 : k * s₂ ≤ s₂ * r₁ := by rw [mul_comm k s₂]; exact Nat.mul_le_mul_left s₂ hkr
      have h2 : k * s₁ ≤ s₁ * t₂ := by rw [mul_comm k s₁]; exact Nat.mul_le_mul_left s₁ hkt
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm s₂ k, mul_comm s₁ k,
        mul_add]
      omega
    have hexpY : r₂ + (r₁ - k) = r₂ + r₁ - k := by omega
    rw [hexpP, hexpY]
    congr 1
    ring
  · rw [pqBinom_eq_zero_of_lt _ _ hgt]
    simp

/-! ### $s = 1$: The $(p, q)$-deformed shift algebra -/

/-- Normal ordering of $X^m Y^n$ in the $(p, q)$-deformed shift algebra $A_{1; h \mid p, q}$,
characteristic-free over any commutative ring `R` without requiring `q` to be a unit. -/
theorem X_pow_mul_Y_pow_shift {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 1 h p q X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom p m k * pqInt p q n ^ k) •
          (Y ^ n * Z ^ k * X ^ (m - k)) := by
  have h1 := ht.X_pow_mul_Y_pow_of_pos le_rfl m n
  simpa [pqStepProd_one_param] using h1

/-- Factored shift-power identity $X^m Y^n = Y^n (q^n X + h [n]_{p, q} Z_p)^m$ in
$A_{1; h \mid p, q}$, proved via the Potter--Sch\"utzenberger binomial theorem
`smul_add_smul_pow_of_skewCommute`. -/
theorem X_pow_mul_Y_pow_shift_pow {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 1 h p q X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n = Y ^ n * (q ^ n • X + (h * pqInt p q n) • Z) ^ m := by
  rw [smul_add_smul_pow_of_skewCommute ht.X_mul_Z, Finset.mul_sum, ht.X_pow_mul_Y_pow_shift m n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, ← mul_assoc (Y ^ n), mul_pow, ← pow_mul]
  congr 1
  ring

/-- Polynomial shift identity in $A_{1; h \mid p, q}$:
$L(X) Y^n = Y^n L(q^n X + h [n]_{p, q} Z_p)$ for any polynomial $L \in R[X]$. -/
theorem aeval_X_mul_Y_pow_shift {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 1 h p q X Y Z) (L : R[X]) (n : ℕ) :
    Polynomial.aeval X L * Y ^ n =
      Y ^ n * Polynomial.aeval (q ^ n • X + (h * pqInt p q n) • Z) L := by
  induction L using Polynomial.induction_on' with
  | add L₁ L₂ ih₁ ih₂ =>
    rw [map_add, add_mul, map_add, mul_add, ih₁, ih₂]
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, ht.X_pow_mul_Y_pow_shift_pow]

/-- Sau-type polynomial shift relation: if $X Y - q Y X = Y Z_p h(X)$ for $h \in R[X]$, then
$L(X) Y = Y L(q X + Z_p h(X))$ for every polynomial $L \in R[X]$. -/
theorem aeval_X_mul_Y_sau (q : R) (h : R[X]) {X Y Z : A}
    (hXY : X * Y - q • (Y * X) = Y * Z * Polynomial.aeval X h) (L : R[X]) :
    Polynomial.aeval X L * Y = Y * Polynomial.aeval (q • X + Z * Polynomial.aeval X h) L := by
  have h1 : X * Y = Y * (q • X + Z * Polynomial.aeval X h) := by
    rw [eq_add_of_sub_eq' hXY, mul_add, mul_smul_comm, mul_assoc]
  have hpow : ∀ m : ℕ, X ^ m * Y = Y * (q • X + Z * Polynomial.aeval X h) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, h1, mul_assoc, ← pow_succ']
  induction L using Polynomial.induction_on' with
  | add L₁ L₂ ih₁ ih₂ =>
    rw [map_add, add_mul, map_add, mul_add, ih₁, ih₂]
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, hpow]

/-- Structure constants $\mathscr{D}_{p, q, h}$ of the $(p, q)$-deformed shift algebra
$A_{1; h \mid p, q}$. -/
theorem structure_const_shift {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 1 h p q X Y Z) (r₁ r₂ s₁ s₂ t₁ t₂ : ℕ) :
    (Y ^ r₂ * Z ^ s₂ * X ^ t₂) * (Y ^ r₁ * Z ^ s₁ * X ^ t₁) =
      ∑ k ∈ Finset.range (t₂ + 1),
        (h ^ k * p ^ (s₂ * r₁ + s₁ * t₂ - k * s₁) * q ^ (r₁ * (t₂ - k)) *
          QAnalogue.qBinom p t₂ k * pqInt p q r₁ ^ k) •
            (Y ^ (r₂ + r₁) * Z ^ (s₂ + s₁ + k) * X ^ (t₂ + t₁ - k)) := by
  rw [normalOrder_prod_of_X_pow_mul_Y_pow ht r₁ r₂ s₁ s₂ t₁ t₂ _ (fun _ ↦ r₁)
    (ht.X_pow_mul_Y_pow_shift t₂ r₁)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexpP : s₂ * r₁ + s₁ * (t₂ - k) = s₂ * r₁ + s₁ * t₂ - k * s₁ := by
    rw [Nat.mul_sub_left_distrib, mul_comm s₁ k, ← Nat.add_sub_assoc]
    rw [mul_comm k s₁]
    exact Nat.mul_le_mul_left s₁ hkt
  rw [hexpP]
  congr 1
  ring

/-- Normal ordering of $X^m Y^n$ in the $q$-deformed shift algebra ($p = 1$, $s = 1$)
assuming only $X Y - q Y X = h Y$. -/
theorem X_pow_mul_Y_pow_shift_p_one {h q : R} {X Y : A}
    (hcomm : X * Y - q • (Y * X) = h • Y) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (n * (m - k)) * (Nat.choose m k : R) * QAnalogue.qInt q n ^ k) •
          (Y ^ n * X ^ (m - k)) := by
  have ht : IsPQGenWeylTriple 1 h (1 : R) q X Y (1 : A) :=
    (isPQGenWeylTriple_iff 1 h (1 : R) q X Y (1 : A)).mpr
      ⟨by simpa using hcomm, by simp, by simp⟩
  simpa [QAnalogue.qBinom_one_left, pqInt_one_left] using ht.X_pow_mul_Y_pow_shift m n

/-- Classical shift algebra ($p = 1$, $q = 1$, $s = 1$) normal ordering identity
$X^m Y^n = Y^n (X + h n)^m$ assuming only $X Y - Y X = h Y$. -/
theorem X_pow_mul_Y_pow_shift_p_one_q_one {h : R} {X Y : A}
    (hcomm : X * Y - Y * X = h • Y) (m n : ℕ) :
    X ^ m * Y ^ n = Y ^ n * (X + (h * (n : R)) • 1) ^ m := by
  have ht : IsPQGenWeylTriple 1 h (1 : R) (1 : R) X Y (1 : A) :=
    (isPQGenWeylTriple_iff 1 h (1 : R) (1 : R) X Y (1 : A)).mpr
      ⟨by simpa using hcomm, by simp, by simp⟩
  simpa [QAnalogue.qInt_one_left] using ht.X_pow_mul_Y_pow_shift_pow m n

/-- Factored shift-power identity $X^m Y^n = Y^n (q^n X + h [n]_q)^m$ in the $q$-deformed
shift algebra ($p = 1$, $s = 1$) assuming only $X Y - q Y X = h Y$. -/
theorem X_pow_mul_Y_pow_shift_pow_p_one {h q : R} {X Y : A}
    (hcomm : X * Y - q • (Y * X) = h • Y) (m n : ℕ) :
    X ^ m * Y ^ n = Y ^ n * (q ^ n • X + (h * QAnalogue.qInt q n) • 1) ^ m := by
  have ht : IsPQGenWeylTriple 1 h (1 : R) q X Y (1 : A) :=
    (isPQGenWeylTriple_iff 1 h (1 : R) q X Y (1 : A)).mpr
      ⟨by simpa using hcomm, by simp, by simp⟩
  simpa [pqInt_one_left] using ht.X_pow_mul_Y_pow_shift_pow m n

/-- Structure constants $\mathscr{D}_{q, h}$ of the $q$-deformed shift algebra ($p = 1$,
$s = 1$) assuming only $X Y - q Y X = h Y$. -/
theorem structure_const_shift_p_one {h q : R} {X Y : A}
    (hcomm : X * Y - q • (Y * X) = h • Y) (r₁ r₂ t₁ t₂ : ℕ) :
    (Y ^ r₂ * X ^ t₂) * (Y ^ r₁ * X ^ t₁) =
      ∑ k ∈ Finset.range (t₂ + 1),
        (h ^ k * q ^ (r₁ * (t₂ - k)) * (Nat.choose t₂ k : R) * QAnalogue.qInt q r₁ ^ k) •
          (Y ^ (r₂ + r₁) * X ^ (t₂ + t₁ - k)) := by
  have ht : IsPQGenWeylTriple 1 h (1 : R) q X Y (1 : A) :=
    (isPQGenWeylTriple_iff 1 h (1 : R) q X Y (1 : A)).mpr
      ⟨by simpa using hcomm, by simp, by simp⟩
  simpa [QAnalogue.qBinom_one_left, pqInt_one_left] using
    ht.structure_const_shift r₁ r₂ 0 0 t₁ t₂

/-! ### $s = 2$: The $(p, q)$-deformed Jordan plane -/

/-- Normal ordering of $X^m Y^n$ in the $(p, q)$-deformed Jordan plane $A_{2; h \mid p, q}$,
characteristic-free over any commutative ring `R` without unit assumptions on `q`. -/
theorem X_pow_mul_Y_pow_jordan {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 2 h p q X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q) m k * pqStepProd p q 2 n k) •
          (Y ^ (n + k) * Z ^ k * X ^ (m - k)) := by
  have h2 := ht.X_pow_mul_Y_pow_of_pos (by norm_num) m n
  simpa [show ∀ k, n + (2 - 1) * k = n + k from fun k ↦ by omega] using h2

/-- Rising $(p, q)$-step product identity for $s = 2$:
$\prod_{j = 0}^{k - 1} [n + j]_{p, q} = [k]_{p, q}! \binom{n + k - 1}{k}_{p, q}$,
characteristic-free over any commutative ring `R`. -/
theorem pqStepProd_two_eq_pqBinom_mul_pqFactorial (p q : R) (n k : ℕ) :
    pqStepProd p q 2 n k = pqFactorial p q k * pqBinom p q (n + k - 1) k := by
  by_cases hn : n = 0
  · subst hn
    cases k with
    | zero => simp
    | succ k =>
      have h0 : pqStepProd p q 2 0 (k + 1) = 0 := by
        rw [pqStepProd_of_pos p q (by norm_num)]
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
      rw [h0, Nat.zero_add, Nat.add_sub_cancel, pqBinom_eq_zero_of_lt _ _ (Nat.lt_succ_self k),
        mul_zero]
  · have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [pqStepProd_of_pos p q (by norm_num)]
    have h0eq : pqStepProd p q 0 (n + k - 1) k =
        ∏ j ∈ Finset.range k, pqInt p q (n + (2 - 1) * j) := by
      have hkn : k ≤ n + k - 1 := by omega
      rw [pqStepProd_zero, ite_eq_left hkn, ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : n + k - 1 - (k - 1 - j) = n + (2 - 1) * j := by omega
      rw [hsub]
    rw [← h0eq, pqStepProd_zero_eq_pqBinom_mul_pqFactorial, mul_comm]

/-- Denominator-cleared factorial form of Jordan-plane normal ordering for $X^m Y^n$ over any
commutative ring `R`. -/
theorem X_pow_mul_Y_pow_jordan_factorial {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 2 h p q X Y Z) (m n : ℕ) :
    pqFactorial p q m • (X ^ m * Y ^ n) =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q) m k *
          pqFactorial p q k * pqFactorial p q m * pqBinom p q (n + k - 1) k) •
            (Y ^ (n + k) * Z ^ k * X ^ (m - k)) := by
  rw [ht.X_pow_mul_Y_pow_jordan m n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pqStepProd_two_eq_pqBinom_mul_pqFactorial, smul_smul]
  congr 1
  ring

/-- Specialization of Jordan-plane normal ordering to $p = 1$ over a field `K` when
$[j]_q \neq 0$ for $1 \le j \le m$. -/
theorem X_pow_mul_Y_pow_jordan_p_one {K B : Type*} [Field K] [Ring B] [Algebra K B]
    {h q : K} {X Y : B} (ht : IsPQGenWeylTriple 2 h (1 : K) q X Y (1 : B))
    (m n : ℕ) (hm : ∀ j, 1 ≤ j → j ≤ m → QAnalogue.qInt q j ≠ 0) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom q (n + k - 1) k *
          (QAnalogue.qFactorial q m / QAnalogue.qFactorial q (m - k))) •
            (Y ^ (n + k) * X ^ (m - k)) := by
  have hfac_ne : ∀ r ≤ m, QAnalogue.qFactorial q r ≠ 0 := fun r hr ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [QAnalogue.qFactorial_succ]
      exact mul_ne_zero (ih (Nat.le_of_succ_le hr)) (hm (r + 1) (Nat.succ_pos r) hr)
  rw [ht.X_pow_mul_Y_pow_jordan m n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [one_mul, pqStepProd_two_eq_pqBinom_mul_pqFactorial, pqFactorial_one_left, pqBinom_one_left,
    one_pow, mul_one]
  congr 1
  have hdiv : QAnalogue.qBinom q m k * QAnalogue.qFactorial q k =
      QAnalogue.qFactorial q m / QAnalogue.qFactorial q (m - k) := by
    refine eq_div_of_mul_eq (hfac_ne (m - k) (Nat.sub_le m k)) ?_
    simpa [pqBinom_one_left, pqFactorial_one_left] using
      pqBinom_mul_pqFactorial_mul_pqFactorial (1 : K) q hkm
  calc
    h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom q m k *
        (QAnalogue.qFactorial q k * QAnalogue.qBinom q (n + k - 1) k)
      = h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom q (n + k - 1) k *
          (QAnalogue.qBinom q m k * QAnalogue.qFactorial q k) := by ring
    _ = h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom q (n + k - 1) k *
          (QAnalogue.qFactorial q m / QAnalogue.qFactorial q (m - k)) := by rw [hdiv]

/-- Structure constants $\mathscr{E}_{p, q, h}$ of the $(p, q)$-deformed Jordan plane
$A_{2; h \mid p, q}$. -/
theorem structure_const_jordan {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 2 h p q X Y Z) (r₁ r₂ s₁ s₂ t₁ t₂ : ℕ) :
    (Y ^ r₂ * Z ^ s₂ * X ^ t₂) * (Y ^ r₁ * Z ^ s₁ * X ^ t₁) =
      ∑ k ∈ Finset.range (t₂ + 1),
        (h ^ k * p ^ (s₂ * r₁ + s₁ * t₂ + k * s₂ - k * s₁) * q ^ (r₁ * (t₂ - k)) *
          QAnalogue.qBinom (p * q) t₂ k * pqStepProd p q 2 r₁ k) •
            (Y ^ (r₂ + r₁ + k) * Z ^ (s₂ + s₁ + k) * X ^ (t₂ + t₁ - k)) := by
  rw [normalOrder_prod_of_X_pow_mul_Y_pow ht r₁ r₂ s₁ s₂ t₁ t₂ _ (fun k ↦ r₁ + k)
    (ht.X_pow_mul_Y_pow_jordan t₂ r₁)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexpP : s₂ * (r₁ + k) + s₁ * (t₂ - k) = s₂ * r₁ + s₁ * t₂ + k * s₂ - k * s₁ := by
    rw [mul_add, Nat.mul_sub_left_distrib, mul_comm s₂ k, mul_comm s₁ k]
    have hsub1 : k * s₁ ≤ s₁ * t₂ := by rw [mul_comm k s₁]; exact Nat.mul_le_mul_left s₁ hkt
    omega
  have hexpY : r₂ + (r₁ + k) = r₂ + r₁ + k := by omega
  rw [hexpP, hexpY]
  congr 1
  ring

/-- Jordan-plane normal ordering of $X^m Y^n$ written in terms of $\binom{n + k - 1}{k}_{p, q}$
and $[k]_{p, q}! \binom{m}{k}_{p q}$. -/
theorem X_pow_mul_Y_pow_jordan_pqBinom {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 2 h p q X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (n * (m - k)) * pqBinom p q (n + k - 1) k *
          (QAnalogue.qBinom (p * q) m k * pqFactorial p q k)) •
            (Y ^ (n + k) * Z ^ k * X ^ (m - k)) := by
  rw [ht.X_pow_mul_Y_pow_jordan m n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pqStepProd_two_eq_pqBinom_mul_pqFactorial]
  congr 1
  ring

/-- Structure constants $\mathscr{E}_{p, q, h}$ of the $(p, q)$-deformed Jordan plane
$A_{2; h \mid p, q}$ written in terms of $\binom{r_1 + k - 1}{k}_{p, q}$ and
$[k]_{p, q}! \binom{t_2}{k}_{p q}$. -/
theorem structure_const_jordan_pqBinom {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 2 h p q X Y Z) (r₁ r₂ s₁ s₂ t₁ t₂ : ℕ) :
    (Y ^ r₂ * Z ^ s₂ * X ^ t₂) * (Y ^ r₁ * Z ^ s₁ * X ^ t₁) =
      ∑ k ∈ Finset.range (t₂ + 1),
        (h ^ k * p ^ (s₂ * r₁ + s₁ * t₂ + k * s₂ - k * s₁) * q ^ (r₁ * (t₂ - k)) *
          pqBinom p q (r₁ + k - 1) k *
          (QAnalogue.qBinom (p * q) t₂ k * pqFactorial p q k)) •
            (Y ^ (r₂ + r₁ + k) * Z ^ (s₂ + s₁ + k) * X ^ (t₂ + t₁ - k)) := by
  rw [ht.structure_const_jordan r₁ r₂ s₁ s₂ t₁ t₂]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pqStepProd_two_eq_pqBinom_mul_pqFactorial]
  congr 1
  ring

/-! ### $s = 3$: Normal ordering and structure constants of $A_{3; h \mid p, q}$ -/

/-- Normal ordering of $X^m Y^n$ in $A_{3; h \mid p, q}$ in characteristic-free step-product
form over any commutative ring `R`. -/
theorem X_pow_mul_Y_pow_s3 {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 3 h p q X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * q ^ (n * (m - k)) * QAnalogue.qBinom (p * q ^ 2) m k * pqStepProd p q 3 n k) •
          (Y ^ (n + 2 * k) * Z ^ k * X ^ (m - k)) := by
  have h3 := ht.X_pow_mul_Y_pow_of_pos (by norm_num) m n
  simpa [show ∀ k, n + (3 - 1) * k = n + 2 * k from fun k ↦ by omega] using h3

/-- Normal ordering of $X^m Y^n$ in $A_{3; h \mid p, q}$ expressed via the generalized factorial
`[n | -2]_{k | p, q}` over units `p, q : Rˣ`. -/
theorem X_pow_mul_Y_pow_s3_genFactorial {h : R} (p q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple 3 h (p : R) (q : R) X Y Z) (m n : ℕ) :
    X ^ m * Y ^ n =
      ∑ k ∈ Finset.range (m + 1),
        (h ^ k * (q : R) ^ (n * (m - k)) * QAnalogue.qBinom ((p : R) * (q : R) ^ 2) m k *
          pqGenFactorial p q (n : ℤ) (-2) k) •
            (Y ^ (n + 2 * k) * Z ^ k * X ^ (m - k)) := by
  simp_rw [pqGenFactorial_neg_two_eq_pqStepProd_three]
  exact ht.X_pow_mul_Y_pow_s3 m n

/-- Structure constants of $A_{3; h \mid p, q}$ for normal ordering products of two
normal-ordered monomials. -/
theorem structure_const_s3 {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 3 h p q X Y Z) (r₁ r₂ s₁ s₂ t₁ t₂ : ℕ) :
    (Y ^ r₂ * Z ^ s₂ * X ^ t₂) * (Y ^ r₁ * Z ^ s₁ * X ^ t₁) =
      ∑ k ∈ Finset.range (t₂ + 1),
        (h ^ k * p ^ (s₂ * r₁ + s₁ * t₂ + 2 * k * s₂ - k * s₁) * q ^ (r₁ * (t₂ - k)) *
          QAnalogue.qBinom (p * q ^ 2) t₂ k * pqStepProd p q 3 r₁ k) •
            (Y ^ (r₂ + r₁ + 2 * k) * Z ^ (s₂ + s₁ + k) * X ^ (t₂ + t₁ - k)) := by
  rw [normalOrder_prod_of_X_pow_mul_Y_pow ht r₁ r₂ s₁ s₂ t₁ t₂ _ (fun k ↦ r₁ + 2 * k)
    (ht.X_pow_mul_Y_pow_s3 t₂ r₁)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : k ≤ t₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexpP : s₂ * (r₁ + 2 * k) + s₁ * (t₂ - k) =
      s₂ * r₁ + s₁ * t₂ + 2 * k * s₂ - k * s₁ := by
    rw [mul_add, Nat.mul_sub_left_distrib, mul_comm s₂ (2 * k), mul_comm s₁ k]
    have hsub1 : k * s₁ ≤ s₁ * t₂ := by rw [mul_comm k s₁]; exact Nat.mul_le_mul_left s₁ hkt
    omega
  have hexpY : r₂ + (r₁ + 2 * k) = r₂ + r₁ + 2 * k := by omega
  rw [hexpP, hexpY]
  congr 1
  ring

/-- Structure constants of $A_{3; h \mid p, q}$ expressed via `[r₁ | -2]_{k | p, q}` over units
`p, q : Rˣ`. -/
theorem structure_const_s3_genFactorial {h : R} (p q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple 3 h (p : R) (q : R) X Y Z) (r₁ r₂ s₁ s₂ t₁ t₂ : ℕ) :
    (Y ^ r₂ * Z ^ s₂ * X ^ t₂) * (Y ^ r₁ * Z ^ s₁ * X ^ t₁) =
      ∑ k ∈ Finset.range (t₂ + 1),
        (h ^ k * (p : R) ^ (s₂ * r₁ + s₁ * t₂ + 2 * k * s₂ - k * s₁) *
          (q : R) ^ (r₁ * (t₂ - k)) * QAnalogue.qBinom ((p : R) * (q : R) ^ 2) t₂ k *
          pqGenFactorial p q (r₁ : ℤ) (-2) k) •
            (Y ^ (r₂ + r₁ + 2 * k) * Z ^ (s₂ + s₁ + k) * X ^ (t₂ + t₁ - k)) := by
  simp_rw [pqGenFactorial_neg_two_eq_pqStepProd_three]
  exact ht.structure_const_s3 r₁ r₂ s₁ s₂ t₁ t₂

end SpecialCases23

end IsPQGenWeylTriple

end Papers.arxiv_2606_22585
