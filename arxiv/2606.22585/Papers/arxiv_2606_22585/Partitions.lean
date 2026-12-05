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

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Papers.arxiv_2606_22585.WeylAlgebra

import PaperLib.Combinatorics.Young.BetaSet
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Young Diagrams, $g_d(\lambda; Y)$ Polynomials, and Normal Ordering of $X^m Y$

This module formalizes the Young-diagram partition machinery $\mathcal{I}_{\ell, k}$, the
recursively normal-ordered polynomials $g_d(\lambda; Y)$, and the normal ordered form of
$X^m Y$ for an arbitrary polynomial $f$ in Toufik Mansour, Lahcen Oussi, and Matthias Schork,
*Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. I: Algebraic Framework and
Combinatorial Identities* (`arXiv:2606.22585v3`).

## Main declarations

- `BoxPart`, `boxStar`, `boxSub`, `boxPartSumEquiv`, `card_sigma_boxDiagram`,
  `card_sigma_boxDiagram_four`, `sum_boxPart_pow_card_eq_qBinom`: row-addition $\lambda^*$ and
  empty-column addition $\lambda_*$ operations partitioning $\mathcal{I}_{\ell + 1, k + 1}$,
  the enumeration $|\mathcal{I}_m| = 2^m$ (with the $m = 4$ instance), and the single-base
  partition generating sum $\sum_{\lambda \in \mathcal{I}_{m - k, k}} t^{|\lambda|} =
  \binom{m}{k}_t$.
- `gdPoly`, `gdPoly_eq_sum`, `gdElem`, `gdBoxElem`: the polynomial family $g_d(\lambda; y)$
  (recursive definition and explicit multi-sum expansion) and algebra element $g_d(\lambda; Y)$.
- `IsPQCommTriple.X_mul_gdElem_zero`, `IsPQCommTriple.X_mul_gdElem_succ`,
  `IsPQCommTriple.X_mul_gdElem_unit`: recursive step for normal ordering $X g_d(\lambda; Y)$.
- `IsPQCommTriple.X_pow_mul_Y`: normal ordering of $X^m Y$ for any polynomial $f$.
- `X_pow_mul_Y_one`, `X_pow_mul_Y_two`, `X_pow_mul_Y_three`: small-$m$ normal ordering examples.

## Source correspondence

- Section 2.1 (`TLM_Part_I_arXiv_v3.tex`, `arXiv:2606.22585v3`):
  - Partition count $|\mathcal{I}_m| = 2^m$ (`TLM_Part_I_arXiv_v3.tex:212`) & Figure 1:
    `card_sigma_boxDiagram`, `card_sigma_boxDiagram_four`.
  - Definition: `gdPoly`, `gdPoly_eq_sum`, `gdElem`, `gdBoxElem`.
  - Example & Example: `gdPoly_one`,
    `gdPoly_two_zero`, `gdPoly_two_one`, `gdPoly_two_oneZero`, `gdPoly_two_oneOne`,
    `gdPoly_three_zero`, `X_pow_mul_Y_one`, `X_pow_mul_Y_two`, `X_pow_mul_Y_three`.
  - Lemma (`\label{lxgd}`, eq. `\label{xgde}`): `IsPQCommTriple.X_mul_gdElem_zero`,
    `IsPQCommTriple.X_mul_gdElem_succ`, `IsPQCommTriple.X_mul_gdElem_unit`.
  - Theorem (eq. `\label{noxmy}`): `IsPQCommTriple.X_pow_mul_Y`.

## Formalization notes

None recorded in this module; see `Papers/arxiv_2606_22585/README.md` (`## Formalization Notes`)
for source discrepancies and operator-level counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2606_22585

open scoped BigOperators Polynomial

section YoungBoxPartition

/-- Young diagrams in `YoungDiagram.BoxDiagram k ℓ` (`colLen 0 ≤ k`, `rowLen 0 ≤ ℓ`) correspond
to the paper's $\mathcal{I}_{\ell, k}$ of partitions $\lambda = (\lambda_1, \dots, \lambda_k)$
with $0 \le \lambda_k \le \dots \le \lambda_1 \le \ell$. -/
abbrev BoxPart (ℓ k : ℕ) : Type := YoungDiagram.BoxDiagram k ℓ

lemma antitone_rowLen_add_one {ℓ k : ℕ} (lam : BoxPart ℓ k) :
    Antitone (fun i : Fin k ↦ lam.1.rowLen i.val + 1) :=
  fun _ _ hij ↦ Nat.add_le_add_right (lam.1.rowLen_anti _ _ hij) 1

/-- Row-addition $\lambda \mapsto \lambda^* = (\lambda_1 + 1, \dots, \lambda_k + 1)$ mapping
`BoxPart ℓ k` into `BoxPart (ℓ + 1) k`. -/
def boxStar {ℓ k : ℕ} (lam : BoxPart ℓ k) : BoxPart (ℓ + 1) k :=
  ⟨YoungDiagram.ofRowLensFin (fun i : Fin k ↦ lam.1.rowLen i.val + 1)
    (antitone_rowLen_add_one lam),
    YoungDiagram.fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le _)
      · simpa only [YoungDiagram.rowLen_ofRowLensFin _ (antitone_rowLen_add_one lam) ⟨0, hk⟩] using
          Nat.add_le_add_right (lam.rowLen_le 0) 1⟩⟩

/-- Empty-column addition $\lambda \mapsto \lambda_* = (\lambda_1, \dots, \lambda_k, 0)$
mapping `BoxPart ℓ k` into `BoxPart ℓ (k + 1)`. -/
def boxSub {ℓ k : ℕ} (lam : BoxPart ℓ k) : BoxPart ℓ (k + 1) :=
  ⟨lam.1, YoungDiagram.fitsInBox_iff.mpr
    ⟨lam.colLen_zero_le.trans (Nat.le_succ k), lam.rowLen_le 0⟩⟩

@[simp] lemma rowLen_boxStar_lt {ℓ k : ℕ} (lam : BoxPart ℓ k) {i : ℕ} (hi : i < k) :
    (boxStar lam).1.rowLen i = lam.1.rowLen i + 1 := by
  simpa [boxStar] using
    YoungDiagram.rowLen_ofRowLensFin _ (antitone_rowLen_add_one lam) ⟨i, hi⟩

@[simp] lemma rowLen_boxStar_le {ℓ k : ℕ} (lam : BoxPart ℓ k) {i : ℕ} (hi : k ≤ i) :
    (boxStar lam).1.rowLen i = 0 := by
  simpa [boxStar] using
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_rowLen_add_one lam) hi

@[simp] lemma boxSub_val {ℓ k : ℕ} (lam : BoxPart ℓ k) : (boxSub lam).1 = lam.1 := rfl

lemma card_boxStar {ℓ k : ℕ} (lam : BoxPart ℓ k) : (boxStar lam).1.card = lam.1.card + k := by
  have h1 : (boxStar lam).1.card = ∑ i ∈ Finset.range k, (boxStar lam).1.rowLen i :=
    YoungDiagram.card_eq_sum_range_rowLen (boxStar lam).1 (boxStar lam).colLen_zero_le
  have h2 : lam.1.card = ∑ i ∈ Finset.range k, lam.1.rowLen i :=
    YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le
  rw [h1, h2]
  calc
    ∑ i ∈ Finset.range k, (boxStar lam).1.rowLen i
      = ∑ i ∈ Finset.range k, (lam.1.rowLen i + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ rowLen_boxStar_lt lam (Finset.mem_range.mp hi)
    _ = (∑ i ∈ Finset.range k, lam.1.rowLen i) + k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

@[simp] lemma card_boxSub {ℓ k : ℕ} (lam : BoxPart ℓ k) : (boxSub lam).1.card = lam.1.card := rfl

lemma boxStar_injective {ℓ k : ℕ} : Function.Injective (boxStar (ℓ := ℓ) (k := k)) := by
  intro μ ν h
  refine Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  by_cases hi : i < k
  · have hrow := congrArg (fun x : BoxPart (ℓ + 1) k ↦ x.1.rowLen i) h
    rw [rowLen_boxStar_lt μ hi, rowLen_boxStar_lt ν hi] at hrow
    omega
  · have hik : k ≤ i := not_lt.mp hi
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (μ.colLen_zero_le.trans hik),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans hik)]

lemma boxSub_injective {ℓ k : ℕ} : Function.Injective (boxSub (ℓ := ℓ) (k := k)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : BoxPart ℓ (k + 1) ↦ x.1) h)

lemma boxStar_mem_iff_colLen_eq {ℓ k : ℕ} (ν : BoxPart (ℓ + 1) (k + 1)) :
    (∃ μ : BoxPart ℓ (k + 1), boxStar μ = ν) ↔ ν.1.colLen 0 = k + 1 := by
  constructor
  · rintro ⟨μ, rfl⟩
    by_contra hne
    have hlt : (boxStar μ).1.colLen 0 < k + 1 := lt_of_le_of_ne (boxStar μ).colLen_zero_le hne
    have hmem : (k, 0) ∈ (boxStar μ).1 := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_boxStar_lt μ (Nat.lt_succ_self k)]
      exact Nat.succ_pos _
    exact absurd (YoungDiagram.lt_colLen_zero_of_mem hmem) (not_lt.mpr (Nat.le_of_lt_succ hlt))
  · intro hcol
    have hpos : ∀ i < k + 1, 0 < ν.1.rowLen i := fun i hi ↦ by
      have h0 : (k, 0) ∈ ν.1 := by
        rw [YoungDiagram.mem_iff_lt_colLen, hcol]
        exact Nat.lt_succ_self k
      have hi0 : (i, 0) ∈ ν.1 := ν.1.up_left_mem (Nat.le_of_lt_succ hi) le_rfl h0
      exact YoungDiagram.mem_iff_lt_rowLen.mp hi0
    have hanti : Antitone (fun i : Fin (k + 1) ↦ ν.1.rowLen i.val - 1) := fun _ _ hij ↦
      Nat.sub_le_sub_right (ν.1.rowLen_anti _ _ hij) 1
    let μ0 : YoungDiagram :=
      YoungDiagram.ofRowLensFin (fun i : Fin (k + 1) ↦ ν.1.rowLen i.val - 1) hanti
    have hμ0 : μ0.FitsInBox (k + 1) ℓ := YoungDiagram.fitsInBox_iff.mpr
      ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
        have h0row : μ0.rowLen 0 = ν.1.rowLen 0 - 1 := by
          simpa [μ0] using YoungDiagram.rowLen_ofRowLensFin _ hanti ⟨0, Nat.succ_pos k⟩
        have hle0 := ν.rowLen_le 0
        have hpos0 := hpos 0 (Nat.succ_pos k)
        omega⟩
    refine ⟨⟨μ0, hμ0⟩, Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))⟩
    by_cases hi : i < k + 1
    · rw [rowLen_boxStar_lt ⟨μ0, hμ0⟩ hi]
      have hrow : μ0.rowLen i = ν.1.rowLen i - 1 :=
        YoungDiagram.rowLen_ofRowLensFin _ hanti ⟨i, hi⟩
      rw [hrow]
      have := hpos i hi
      omega
    · have hik : k + 1 ≤ i := not_lt.mp hi
      rw [rowLen_boxStar_le ⟨μ0, hμ0⟩ hik,
        YoungDiagram.rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans hik)]

/-- Exact partition of `BoxPart (ℓ + 1) (k + 1)` into `boxStar` on `BoxPart ℓ (k + 1)` (first
column has height `k + 1`) and `boxSub` on `BoxPart (ℓ + 1) k` (first column has height `≤ k`). -/
noncomputable def boxPartSumEquiv (ℓ k : ℕ) :
    BoxPart ℓ (k + 1) ⊕ BoxPart (ℓ + 1) k ≃ BoxPart (ℓ + 1) (k + 1) where
  toFun := Sum.elim boxStar boxSub
  invFun ν :=
    if h : ν.1.colLen 0 = k + 1 then
      Sum.inl (Classical.choose ((boxStar_mem_iff_colLen_eq ν).mpr h))
    else
      Sum.inr ⟨ν.1, YoungDiagram.fitsInBox_iff.mpr
        ⟨Nat.lt_succ_iff.mp (lt_of_le_of_ne ν.colLen_zero_le h), ν.rowLen_le 0⟩⟩
  left_inv x := by
    rcases x with μ | μ
    · have hcol : (boxStar μ).1.colLen 0 = k + 1 :=
        (boxStar_mem_iff_colLen_eq (boxStar μ)).mp ⟨μ, rfl⟩
      change (if h : (boxStar μ).1.colLen 0 = k + 1 then _ else _) = Sum.inl μ
      rw [dite_eq_left hcol]
      exact congrArg Sum.inl (boxStar_injective
        (Classical.choose_spec ((boxStar_mem_iff_colLen_eq (boxStar μ)).mpr hcol)))
    · have hlt : ¬ (boxSub μ).1.colLen 0 = k + 1 := by
        have := μ.colLen_zero_le
        change ¬ μ.1.colLen 0 = k + 1
        omega
      change (if h : (boxSub μ).1.colLen 0 = k + 1 then _ else _) = Sum.inr μ
      rw [dite_eq_right hlt]
      rfl
  right_inv ν := by
    by_cases h : ν.1.colLen 0 = k + 1
    · change Sum.elim boxStar boxSub
          (if h : ν.1.colLen 0 = k + 1 then _ else _) = ν
      rw [dite_eq_left h, Sum.elim_inl]
      exact Classical.choose_spec ((boxStar_mem_iff_colLen_eq ν).mpr h)
    · change Sum.elim boxStar boxSub
          (if h : ν.1.colLen 0 = k + 1 then _ else _) = ν
      rw [dite_eq_right h, Sum.elim_inr]
      rfl

/-- Exact enumeration of $\mathcal{I}_m = \bigcup_{k = 0}^m \mathcal{I}_{m - k, k}$:
the total cardinality is $|\mathcal{I}_m| = \sum_{k = 0}^m \binom{m}{k} = 2^m$. -/
theorem card_sigma_boxDiagram (m : ℕ) :
    Fintype.card (Σ k : Fin (m + 1), BoxPart (m - k.1) k.1) = 2 ^ m := by
  have hsum : Fintype.card (Σ k : Fin (m + 1), BoxPart (m - k.1) k.1) =
      ∑ k : Fin (m + 1), Nat.choose m k.1 := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [YoungDiagram.BoxDiagram.card_boxDiagram,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.2)]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ Nat.choose m k) (m + 1), Nat.sum_range_choose]

/-- Exact enumeration of Figure 1 ($\mathcal{I}_4 = \bigcup_{k = 0}^4 \mathcal{I}_{4 - k, k}$):
the total cardinality is $2^4 = 16$. -/
theorem card_sigma_boxDiagram_four :
    Fintype.card (Σ k : Fin 5, BoxPart (4 - k.1) k.1) = 16 := by
  have hsum : Fintype.card (Σ k : Fin 5, BoxPart (4 - k.1) k.1) =
      ∑ k : Fin 5, Nat.choose 4 k.1 := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [YoungDiagram.BoxDiagram.card_boxDiagram, add_comm k.1 (4 - k.1),
      show 4 - k.1 + k.1 = 4 by omega]
  rw [hsum, Fin.sum_univ_five]
  decide

private lemma sum_boxPart_pow_card_eq_one_of_zero {R : Type*} [Semiring R] (t : R)
    {a b : ℕ} (hab : a = 0 ∨ b = 0) :
    ∑ lam : BoxPart a b, t ^ lam.1.card = 1 := by
  have hbot : ∀ lam : BoxPart a b, lam = ⟨⊥, YoungDiagram.fitsInBox_bot b a⟩ := by
    intro lam
    refine Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
    rw [YoungDiagram.rowLen_bot]
    rcases hab with rfl | rfl
    · exact Nat.eq_zero_of_le_zero (lam.rowLen_le i)
    · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.zero_le i))
  rw [Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot b a⟩
    (fun μ _ hne ↦ absurd (hbot μ) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [YoungDiagram.card]

/-- Single-base partition generating sum over $\mathcal{I}_{m - k, k}$:
$\sum_{\lambda \in \mathcal{I}_{m - k, k}} t^{|\lambda|} = \binom{m}{k}_t$. -/
theorem sum_boxPart_pow_card_eq_qBinom {R : Type*} [Semiring R] (t : R) {m k : ℕ}
    (hk : k ≤ m) :
    ∑ lam : BoxPart (m - k) k, t ^ lam.1.card = QAnalogue.qBinom t m k := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [sum_boxPart_pow_card_eq_one_of_zero t (Or.inr rfl), QAnalogue.qBinom_zero_right]
  | succ m ih =>
    cases k with
    | zero =>
      rw [sum_boxPart_pow_card_eq_one_of_zero t (Or.inr rfl), QAnalogue.qBinom_zero_right]
    | succ k =>
      rcases eq_or_lt_of_le hk with hkm | hklt
      · obtain rfl : k = m := Nat.succ.inj hkm
        rw [sum_boxPart_pow_card_eq_one_of_zero t (Or.inl (Nat.sub_self (k + 1))),
          QAnalogue.qBinom_self]
      · have hkm : k + 1 ≤ m := Nat.lt_succ_iff.mp hklt
        have hk_le : k ≤ m := (Nat.le_succ k).trans hkm
        have h1 : m + 1 - (k + 1) = m - (k + 1) + 1 := by omega
        have h2 : m - (k + 1) + 1 = m - k := by omega
        have hreindex :
            (∑ lam : BoxPart (m + 1 - (k + 1)) (k + 1), t ^ lam.1.card) =
              ∑ lam : BoxPart (m - (k + 1) + 1) (k + 1), t ^ lam.1.card :=
          Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by rw [h1]) _ _ fun _ ↦ rfl
        have hsplit :
            (∑ lam : BoxPart (m - (k + 1) + 1) (k + 1), t ^ lam.1.card) =
              (∑ lam : BoxPart (m - (k + 1)) (k + 1), t ^ (boxStar lam).1.card) +
                ∑ lam : BoxPart (m - (k + 1) + 1) k, t ^ (boxSub lam).1.card := by
          rw [← Fintype.sum_equiv (boxPartSumEquiv (m - (k + 1)) k)
            (Sum.elim (fun lam ↦ t ^ (boxStar lam).1.card)
              (fun lam ↦ t ^ (boxSub lam).1.card))
            (fun lam ↦ t ^ lam.1.card)
            (fun s ↦ by rcases s with lam | lam <;> rfl),
            Fintype.sum_sum_type]
          rfl
        have hstar :
            (∑ lam : BoxPart (m - (k + 1)) (k + 1), t ^ (boxStar lam).1.card) =
              t ^ (k + 1) * QAnalogue.qBinom t m (k + 1) := by
          calc
            ∑ lam : BoxPart (m - (k + 1)) (k + 1), t ^ (boxStar lam).1.card
              = ∑ lam : BoxPart (m - (k + 1)) (k + 1), t ^ (k + 1) * t ^ lam.1.card := by
                  refine Finset.sum_congr rfl fun lam _ ↦ ?_
                  rw [card_boxStar, Nat.add_comm, pow_add]
            _ = t ^ (k + 1) * ∑ lam : BoxPart (m - (k + 1)) (k + 1), t ^ lam.1.card := by
                  rw [← Finset.mul_sum]
            _ = t ^ (k + 1) * QAnalogue.qBinom t m (k + 1) := by
                  rw [ih hkm]
        have hsub :
            (∑ lam : BoxPart (m - (k + 1) + 1) k, t ^ (boxSub lam).1.card) =
              QAnalogue.qBinom t m k := by
          calc
            ∑ lam : BoxPart (m - (k + 1) + 1) k, t ^ (boxSub lam).1.card
              = ∑ lam : BoxPart (m - k) k, t ^ lam.1.card :=
                  Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by rw [h2]) _ _
                    fun lam ↦ congrArg (t ^ ·) (card_boxSub lam)
            _ = QAnalogue.qBinom t m k := ih hk_le
        rw [hreindex, hsplit, hstar, hsub, ← QAnalogue.qBinom_succ_succ]

end YoungBoxPartition

section GdPolynomials

section CoreDefs

variable {R : Type*} [CommRing R]

/-- Recursive polynomial family $g_d(\lambda; y) \in R[X]$:
- $g_0(\emptyset; y) = y$,
- $g_{d + 1}((\lambda_1, \dots, \lambda_{d + 1}); y) =
  f(q^{\lambda_{d + 1}} y) \cdot D_{p, q}(g_d((\lambda_1, \dots, \lambda_d); \cdot))(y)$. -/
noncomputable def gdPoly (p q : R) (f : R[X]) : (d : ℕ) → (Fin d → ℕ) → R[X]
  | 0, _ => Polynomial.X
  | d + 1, lam =>
    Polynomial.comp f (Polynomial.C (q ^ lam (Fin.last d)) * Polynomial.X) *
      pqDeriv p q (gdPoly p q f d (fun j ↦ lam (Fin.castSucc j)))

/-- Base case $g_0(\emptyset; y) = y$. -/
@[simp, grind =] lemma gdPoly_zero (p q : R) (f : R[X]) (lam : Fin 0 → ℕ) :
    gdPoly p q f 0 lam = Polynomial.X := rfl

/-- Step formula for $g_{d + 1}(\lambda; y)$ in terms of $g_d$ and `pqDeriv`. -/
lemma gdPoly_succ (p q : R) (f : R[X]) (d : ℕ) (lam : Fin (d + 1) → ℕ) :
    gdPoly p q f (d + 1) lam =
      Polynomial.comp f (Polynomial.C (q ^ lam (Fin.last d)) * Polynomial.X) *
        pqDeriv p q (gdPoly p q f d (fun j ↦ lam (Fin.castSucc j))) := rfl

/-- $d = 1$ evaluation $g_1(k; y) = f(q^k y)$. -/
@[simp, grind =] lemma gdPoly_one (p q : R) (f : R[X]) (lam : Fin 1 → ℕ) :
    gdPoly p q f 1 lam = Polynomial.comp f (Polynomial.C (q ^ lam 0) * Polynomial.X) := by
  simp [gdPoly_succ]

private lemma comp_C_mul_X_monomial (c : R) (n : ℕ) (a : R) :
    (Polynomial.monomial n a).comp (Polynomial.C c * Polynomial.X) =
      Polynomial.monomial n (a * c ^ n) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
    ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

lemma comp_C_mul_X_comp (a b : R) (g : R[X]) :
    (g.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C b * Polynomial.X) =
      g.comp (Polynomial.C (a * b) * Polynomial.X) := by
  rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul]

/-- Scaling commutation with `pqDeriv`:
$D_{p, q}(g(c y)) = c \cdot (D_{p, q} g)(c y)$ for every $c \in R$ and $g \in R[X]$. -/
lemma pqDeriv_comp_C_mul_X (p q c : R) (g : R[X]) :
    pqDeriv p q (g.comp (Polynomial.C c * Polynomial.X)) =
      Polynomial.C c * (pqDeriv p q g).comp (Polynomial.C c * Polynomial.X) := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, map_add, map_add, Polynomial.add_comp, mul_add, ih₁, ih₂]
  | monomial n a =>
    rw [comp_C_mul_X_monomial, pqDeriv_monomial, pqDeriv_monomial, comp_C_mul_X_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← Polynomial.C_mul]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ']
      congr 2
      ring

/-- Shift property under $\lambda \mapsto \lambda^*$:
$g_{d + 1}(\lambda^*; y) = q^d \cdot (g_{d + 1}(\lambda; \cdot))(q y)$ for all $d \in \mathbb{N}$
and $\lambda : \mathrm{Fin}\,(d + 1) \to \mathbb{N}$. -/
lemma gdPoly_star_succ (p q : R) (f : R[X]) (d : ℕ) (lam : Fin (d + 1) → ℕ) :
    gdPoly p q f (d + 1) (fun j ↦ lam j + 1) =
      Polynomial.C (q ^ d) * (gdPoly p q f (d + 1) lam).comp (Polynomial.C q * Polynomial.X) := by
  induction d with
  | zero =>
    rw [gdPoly_one, gdPoly_one, pow_zero, Polynomial.C_1, one_mul, comp_C_mul_X_comp, pow_succ,
      Polynomial.C_mul]
  | succ d ih =>
    have hL : gdPoly p q f (d + 2) (fun j ↦ lam j + 1) =
        f.comp (Polynomial.C (q ^ (lam (Fin.last (d + 1)) + 1)) * Polynomial.X) *
          pqDeriv p q (gdPoly p q f (d + 1) (fun j ↦ lam (Fin.castSucc j) + 1)) :=
      gdPoly_succ p q f (d + 1) (fun j ↦ lam j + 1)
    have hR : gdPoly p q f (d + 2) lam =
        f.comp (Polynomial.C (q ^ lam (Fin.last (d + 1))) * Polynomial.X) *
          pqDeriv p q (gdPoly p q f (d + 1) (fun j ↦ lam (Fin.castSucc j))) :=
      gdPoly_succ p q f (d + 1) lam
    rw [hL, hR, Polynomial.mul_comp]
    have hcast : (fun j : Fin (d + 1) ↦ lam (Fin.castSucc j) + 1) =
        (fun j ↦ (fun u : Fin (d + 1) ↦ lam (Fin.castSucc u)) j + 1) := rfl
    rw [hcast, ih (fun u ↦ lam (Fin.castSucc u)), ← Polynomial.smul_eq_C_mul (q ^ d), map_smul,
      pqDeriv_comp_C_mul_X, Algebra.smul_def, Polynomial.algebraMap_eq]
    have hl : q ^ (lam (Fin.last (d + 1)) + 1) = q ^ lam (Fin.last (d + 1)) * q :=
      pow_succ _ _
    rw [hl, ← comp_C_mul_X_comp (q ^ lam (Fin.last (d + 1))) q f, pow_succ']
    simp only [Polynomial.C_mul]
    ring

private lemma eq_sum_fin_monomial (f : R[X]) :
    f = ∑ i : Fin (f.natDegree + 1), Polynomial.monomial i.1 (f.coeff i.1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.monomial k (f.coeff k)) (f.natDegree + 1)]
  calc
    f = ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ k :=
      Polynomial.as_sum_range_C_mul_X_pow f
    _ = ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (f.coeff k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial]

/-- Explicit multi-sum expansion of `gdPoly`:
for $d \ge 1$, $g_d(\lambda; y)$ equals
$\sum_{i_1, \dots, i_d = 0}^{\deg f} q^{\sum_j i_j \lambda_j} (\prod_j \alpha_{i_j})
(\prod_{j = 1}^{d - 1} [i_1 + \dots + i_j + 1 - j]_{p, q}) y^{i_1 + \dots + i_d + 1 - d}$,
where $\alpha_i = f.\mathrm{coeff}\, i$ and terms with $i_1 + \dots + i_j + 1 - j = 0$ vanish
automatically via $[0]_{p, q} = 0$. -/
theorem gdPoly_eq_sum (p q : R) (f : R[X]) (d : ℕ) (lam : Fin (d + 1) → ℕ) :
    gdPoly p q f (d + 1) lam =
      ∑ i : Fin (d + 1) → Fin (f.natDegree + 1),
        let stepProd : R := ∏ j : Fin d,
          pqInt p q ((∑ r ∈ Finset.univ.filter (fun u : Fin (d + 1) ↦ u.1 ≤ j.1), (i r).1) +
            1 - (j.1 + 1))
        let expQ : ℕ := ∑ j : Fin (d + 1), (i j).1 * lam j
        let coeffF : R := ∏ j : Fin (d + 1), f.coeff (i j).1
        let expY : ℕ := (∑ j : Fin (d + 1), (i j).1) + 1 - (d + 1)
        Polynomial.monomial expY (q ^ expQ * coeffF * stepProd) := by
  induction d with
  | zero =>
    rw [gdPoly_one]
    conv_lhs => rw [eq_sum_fin_monomial f]
    rw [Polynomial.sum_comp]
    let e0 : Fin (f.natDegree + 1) ≃ (Fin 1 → Fin (f.natDegree + 1)) :=
      (Equiv.funUnique (Fin 1) (Fin (f.natDegree + 1))).symm
    rw [← e0.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [comp_C_mul_X_monomial]
    simp only [e0, Equiv.funUnique_symm_apply, Fin.isValue, Nat.reduceAdd, Finset.univ_unique,
      Fin.default_eq_zero, uniqueElim_const, Finset.sum_const, Finset.card_singleton, smul_eq_mul,
      one_mul, zero_add, add_tsub_cancel_right, Finset.sum_singleton, Finset.prod_const, pow_one,
      Finset.univ_eq_empty, Fin.val_eq_zero, zero_le, Finset.filter_true, Nat.reduceSubDiff,
      Finset.prod_empty, mul_one]
    rw [← pow_mul, mul_comm (lam 0) a.1, pow_mul, mul_comm (f.coeff a.1)]
  | succ d ih =>
    rw [gdPoly_succ, ih (fun j ↦ lam (Fin.castSucc j)), map_sum]
    conv_lhs =>
      arg 1
      rw [eq_sum_fin_monomial f, Polynomial.sum_comp]
    rw [Finset.sum_mul]
    have hsplit :
        (∑ x : Fin (f.natDegree + 1),
          (Polynomial.monomial x.1 (f.coeff x.1)).comp (Polynomial.C (q ^ lam (Fin.last (d + 1))) *
            Polynomial.X) *
          ∑ i : Fin (d + 1) → Fin (f.natDegree + 1),
            pqDeriv p q (Polynomial.monomial ((∑ j, (i j).1) + 1 - (d + 1))
              (q ^ (∑ j, (i j).1 * lam (Fin.castSucc j)) *
                (∏ j, f.coeff (i j).1) *
                ∏ j : Fin d,
                  pqInt p q ((∑ r ∈ Finset.univ.filter (fun u : Fin (d + 1) ↦ u.1 ≤ j.1),
                    (i r).1) + 1 - (j.1 + 1))))) =
        ∑ p' : Fin (f.natDegree + 1) × (Fin (d + 1) → Fin (f.natDegree + 1)),
          Polynomial.monomial
            (p'.1.1 + ((∑ j, (p'.2 j).1) + 1 - (d + 1) - 1))
            ((f.coeff p'.1.1 * (q ^ lam (Fin.last (d + 1))) ^ p'.1.1) *
              ((q ^ (∑ j, (p'.2 j).1 * lam (Fin.castSucc j)) *
                (∏ j, f.coeff (p'.2 j).1) *
                ∏ j : Fin d,
                  pqInt p q ((∑ r ∈ Finset.univ.filter (fun u : Fin (d + 1) ↦ u.1 ≤ j.1),
                    (p'.2 r).1) + 1 - (j.1 + 1))) *
                pqInt p q ((∑ j, (p'.2 j).1) + 1 - (d + 1)))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [comp_C_mul_X_monomial, pqDeriv_monomial, Polynomial.monomial_mul_monomial]
    rw [hsplit]
    let e : (Fin (f.natDegree + 1) × (Fin (d + 1) → Fin (f.natDegree + 1))) ≃
        (Fin (d + 2) → Fin (f.natDegree + 1)) :=
      { toFun := fun p' ↦ Fin.snoc p'.2 p'.1
        invFun := fun h ↦ (h (Fin.last (d + 1)), fun j ↦ h (Fin.castSucc j))
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp)
        right_inv := fun h ↦ Fin.snoc_init_self h }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rcases p' with ⟨a, g⟩
    have ha : (e (a, g)) (Fin.last (d + 1)) = a :=
      @Fin.snoc_last (d + 1) (fun _ ↦ Fin (f.natDegree + 1)) a g
    have hg : ∀ j : Fin (d + 1), (e (a, g)) (Fin.castSucc j) = g j := fun j ↦
      @Fin.snoc_castSucc (d + 1) (fun _ ↦ Fin (f.natDegree + 1)) a g j
    have hsumFin :
        ∑ j : Fin (d + 2), ((e (a, g)) j).1 =
          (∑ j : Fin (d + 1), (g j).1) + a.1 := by
      rw [Fin.sum_univ_castSucc]
      simp [ha, hg]
    have hsumQ :
        ∑ j : Fin (d + 2), ((e (a, g)) j).1 * lam j =
          (∑ j : Fin (d + 1), (g j).1 * lam (Fin.castSucc j)) + a.1 * lam (Fin.last (d + 1)) := by
      rw [Fin.sum_univ_castSucc]
      simp [ha, hg]
    have hprodF :
        ∏ j : Fin (d + 2), f.coeff ((e (a, g)) j).1 =
          (∏ j : Fin (d + 1), f.coeff (g j).1) * f.coeff a.1 := by
      rw [Fin.prod_univ_castSucc]
      simp [ha, hg]
    have hprodStep :
        (∏ j : Fin (d + 1),
          pqInt p q ((∑ r ∈ Finset.univ.filter (fun u : Fin (d + 2) ↦ u.1 ≤ j.1),
            ((e (a, g)) r).1) + 1 - (j.1 + 1))) =
        (∏ j : Fin d,
          pqInt p q ((∑ r ∈ Finset.univ.filter (fun u : Fin (d + 1) ↦ u.1 ≤ j.1),
            (g r).1) + 1 - (j.1 + 1))) *
          pqInt p q ((∑ j : Fin (d + 1), (g j).1) + 1 - (d + 1)) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 2
        have heqFilter :
            Finset.univ.filter (fun u : Fin (d + 2) ↦ u.1 ≤ (Fin.castSucc j).1) =
            Finset.map Fin.castSuccEmb
              (Finset.univ.filter (fun u : Fin (d + 1) ↦ u.1 ≤ j.1)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.coe_castSuccEmb, Fin.val_castSucc]
          constructor
          · intro hu
            have hlt : u.1 < d + 1 := lt_of_le_of_lt hu (lt_trans j.2 (Nat.lt_succ_self d))
            exact ⟨⟨u.1, hlt⟩, hu, rfl⟩
          · rintro ⟨r, hr, rfl⟩
            exact hr
        rw [heqFilter, Finset.sum_map]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact congrArg Fin.val (hg r)
      · congr 2
        have hlast : Finset.univ.filter (fun u : Fin (d + 2) ↦ u.1 ≤ (Fin.last d).1) =
            Finset.map Fin.castSuccEmb Finset.univ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.coe_castSuccEmb, Fin.val_last]
          constructor
          · intro hu
            exact ⟨⟨u.1, Nat.lt_succ_iff.mpr hu⟩, rfl⟩
          · rintro ⟨r, rfl⟩
            exact Nat.le_of_lt_succ r.2
        rw [hlast, Finset.sum_map]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact congrArg Fin.val (hg r)
    rw [hsumFin, hsumQ, hprodF, hprodStep]
    by_cases hS : ∑ j : Fin (d + 1), (g j).1 ≤ d
    · have hzero : (∑ j : Fin (d + 1), (g j).1) + 1 - (d + 1) = 0 := by omega
      simp [hzero]
    · have hge : d + 1 ≤ ∑ j : Fin (d + 1), (g j).1 := Nat.lt_of_not_ge hS
      have hexp : a.1 + ((∑ j : Fin (d + 1), (g j).1) + 1 - (d + 1) - 1) =
          (∑ j : Fin (d + 1), (g j).1) + a.1 + 1 - (d + 2) := by omega
      rw [hexp]
      congr 1
      rw [pow_add, pow_mul]
      ring

/-- Algebra element $g_d(\lambda; Y)$ obtained by evaluating `gdPoly p q f d` at `Y`,
where $\lambda : \mathrm{Fin}\, d \to \mathbb{N}$ records the row lengths of `lam : BoxPart ℓ d`. -/
noncomputable def gdElem {A : Type*} [Ring A] [Algebra R A]
    (p q : R) (f : R[X]) (Y : A) {d : ℕ} (lam : Fin d → ℕ) : A :=
  Polynomial.aeval Y (gdPoly p q f d lam)

/-- Definition lemma for `gdElem`. -/
lemma gdElem_def {A : Type*} [Ring A] [Algebra R A]
    (p q : R) (f : R[X]) (Y : A) {d : ℕ} (lam : Fin d → ℕ) :
    gdElem p q f Y lam = Polynomial.aeval Y (gdPoly p q f d lam) := rfl

/-- Algebra element $g_d(\lambda; Y)$ for a Young diagram `lam : BoxPart ℓ d`. -/
noncomputable def gdBoxElem {A : Type*} [Ring A] [Algebra R A]
    (p q : R) (f : R[X]) (Y : A) {ℓ d : ℕ} (lam : BoxPart ℓ d) : A :=
  gdElem p q f Y (fun i : Fin d ↦ lam.1.rowLen i.1)

/-- Definition lemma for `gdBoxElem`. -/
lemma gdBoxElem_def {A : Type*} [Ring A] [Algebra R A]
    (p q : R) (f : R[X]) (Y : A) {ℓ d : ℕ} (lam : BoxPart ℓ d) :
    gdBoxElem p q f Y lam = gdElem p q f Y (fun i : Fin d ↦ lam.1.rowLen i.1) := rfl

@[simp] lemma gdElem_zero {A : Type*} [Ring A] [Algebra R A]
    (p q : R) (f : R[X]) (Y : A) (lam : Fin 0 → ℕ) :
    gdElem p q f Y lam = Y := by
  simp [gdElem, gdPoly_zero]

lemma gdElem_one {A : Type*} [Ring A] [Algebra R A]
    (p q : R) (f : R[X]) (Y : A) (lam : Fin 1 → ℕ) :
    gdElem p q f Y lam = Polynomial.aeval (q ^ lam 0 • Y) f := by
  simp [gdElem, gdPoly_one, Polynomial.aeval_comp, Algebra.smul_def]

/-- Evaluation $g_2((0, 0); y) = f(y) (D_{p, q} f)(y)$. -/
lemma gdPoly_two_zero (p q : R) (f : R[X]) :
    gdPoly p q f 2 (fun _ ↦ 0) = f * pqDeriv p q f := by
  simp [gdPoly_succ]

/-- Evaluation $g_2((1, 1); y) = f(q y) \cdot q (D_{p, q} f)(q y)$ (expanded via
`pqDeriv_comp_C_mul_X`). -/
lemma gdPoly_two_one (p q : R) (f : R[X]) :
    gdPoly p q f 2 (fun _ ↦ 1) =
      f.comp (Polynomial.C q * Polynomial.X) *
        (Polynomial.C q * (pqDeriv p q f).comp (Polynomial.C q * Polynomial.X)) := by
  simp [gdPoly_succ, pqDeriv_comp_C_mul_X]

/-- Evaluation $g_2((1, 0); y) = f(y) D_{p, q}(f(q \cdot))(y)$. -/
lemma gdPoly_two_oneZero (p q : R) (f : R[X]) :
    gdPoly p q f 2 ![1, 0] =
      f * pqDeriv p q (f.comp (Polynomial.C q * Polynomial.X)) := by
  simp [gdPoly_succ]

/-- Evaluation $g_2((1, 1); y) = f(q y) D_{p, q}(f(q \cdot))(y)$. -/
lemma gdPoly_two_oneOne (p q : R) (f : R[X]) :
    gdPoly p q f 2 ![1, 1] =
      f.comp (Polynomial.C q * Polynomial.X) *
        pqDeriv p q (f.comp (Polynomial.C q * Polynomial.X)) := by
  simp [gdPoly_succ]

/-- General-parameter evaluation
$g_3((0, 0, 0); y) = f(y) \bigl((D_{p, q} f)(y) \sigma_q(D_{p, q} f)(y) +
  \sigma_p(f)(y) D_{p, q}^2 f(y)\bigr)$. -/
lemma gdPoly_three_zero (p q : R) (f : R[X]) :
    gdPoly p q f 3 (fun _ ↦ 0) =
      f * (pqDeriv p q f * pqScale q (pqDeriv p q f) +
        pqScale p f * pqDeriv p q (pqDeriv p q f)) := by
  rw [gdPoly_succ, show (fun j : Fin 2 ↦ (0 : ℕ)) = (fun _ ↦ 0) from rfl,
    gdPoly_two_zero, pqDeriv_mul]
  simp

/-- Unit-$q$ form of $g_3((0, 0, 0); y)$:
$g_3((0, 0, 0); y) = f(y) \bigl(f(p y) D_{p, q}^2 f(y) + q^{-1} D_{p, q}(f(q \cdot))(y)
D_{p, q} f(y)\bigr)$. -/
lemma gdPoly_three_zero_unit (p : R) (q : Rˣ) (f : R[X]) :
    gdPoly p (q : R) f 3 (fun _ ↦ 0) =
      f * (pqScale p f * pqDeriv p (q : R) (pqDeriv p (q : R) f) +
        Polynomial.C ((q⁻¹ : Rˣ) : R) *
          pqDeriv p (q : R) (f.comp (Polynomial.C (q : R) * Polynomial.X)) *
          pqDeriv p (q : R) f) := by
  have hsc : ∀ g : R[X], pqScale (q : R) g =
      g.comp (Polynomial.C (q : R) * Polynomial.X) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, Polynomial.add_comp, ih₁, ih₂]
    | monomial n a =>
      rw [pqScale_monomial, comp_C_mul_X_monomial]
  rw [gdPoly_three_zero, pqDeriv_comp_C_mul_X, ← mul_assoc (Polynomial.C ((q⁻¹ : Rˣ) : R)),
    ← Polynomial.C_mul, Units.inv_mul, Polynomial.C_1, one_mul, hsc (pqDeriv p (q : R) f)]
  ring

end CoreDefs

section NormalOrderingXpowY

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Recursion relation for $X g_d(\lambda; Y)$ at $d = 0$. -/
theorem IsPQCommTriple.X_mul_gdElem_zero {p q h : R} {f : R[X]} {X Y Z : A}
    (ht : IsPQCommTriple p q h f X Y Z) (lam : Fin 0 → ℕ) :
    X * gdElem p q f Y lam =
      q • (gdElem p q f Y (fun j ↦ lam j + 1) * X) +
        h • (gdElem p q f Y (Fin.snoc lam 0) * Z) := by
  have hsn0 : (Fin.snoc lam 0 : Fin 1 → ℕ) 0 = 0 :=
    Fin.snoc_last (α := fun _ ↦ ℕ) (0 : ℕ) lam
  have h0 : gdElem p q f Y (Fin.snoc lam 0) = Polynomial.aeval Y f := by
    rw [gdElem_one, hsn0, pow_zero, one_smul]
  have h1 : gdElem p q f Y (fun j ↦ lam j + 1) = Y := by
    rw [gdElem_zero]
  rw [gdElem_zero, h0, h1, ht.X_mul_Y]

/-- Denominator-cleared recursion relation for $X g_{d + 1}(\lambda; Y)$:
$q^d X g_{d + 1}(\lambda; Y) = g_{d + 1}(\lambda^*; Y) X + h q^d g_{d + 2}(\lambda_*; Y) Z_p$. -/
theorem IsPQCommTriple.X_mul_gdElem_succ {p q h : R} {f : R[X]} {X Y Z : A}
    (ht : IsPQCommTriple p q h f X Y Z) (d : ℕ) (lam : Fin (d + 1) → ℕ) :
    q ^ d • (X * gdElem p q f Y lam) =
      gdElem p q f Y (fun j ↦ lam j + 1) * X +
        (h * q ^ d) • (gdElem p q f Y (Fin.snoc lam 0) * Z) := by
  have hL := ht.X_mul_aeval_Y (gdPoly p q f (d + 1) lam)
  have hcomp : Polynomial.aeval (q • Y) (gdPoly p q f (d + 1) lam) =
      Polynomial.aeval Y ((gdPoly p q f (d + 1) lam).comp (Polynomial.C q * Polynomial.X)) := by
    rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  have hstar : gdElem p q f Y (fun j ↦ lam j + 1) =
      q ^ d • Polynomial.aeval (q • Y) (gdPoly p q f (d + 1) lam) := by
    rw [gdElem, gdPoly_star_succ, map_mul, Polynomial.aeval_C, Algebra.smul_def, hcomp]
  have hsnoc : gdElem p q f Y (Fin.snoc lam 0) =
      Polynomial.aeval Y f *
        Polynomial.aeval Y (pqDeriv p q (gdPoly p q f (d + 1) lam)) := by
    rw [gdElem, gdPoly_succ]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hX : X * gdElem p q f Y lam =
      Polynomial.aeval (q • Y) (gdPoly p q f (d + 1) lam) * X +
        h • (Polynomial.aeval Y f *
          Polynomial.aeval Y (pqDeriv p q (gdPoly p q f (d + 1) lam)) * Z) :=
    hL
  calc
    q ^ d • (X * gdElem p q f Y lam)
      = q ^ d • (Polynomial.aeval (q • Y) (gdPoly p q f (d + 1) lam) * X) +
          q ^ d • (h • (Polynomial.aeval Y f *
            Polynomial.aeval Y (pqDeriv p q (gdPoly p q f (d + 1) lam)) * Z)) := by
          rw [hX, smul_add]
    _ = gdElem p q f Y (fun j ↦ lam j + 1) * X +
          (h * q ^ d) • (gdElem p q f Y (Fin.snoc lam 0) * Z) := by
          rw [← smul_mul_assoc, ← hstar, hsnoc, smul_smul, mul_comm (q ^ d) h]

/-- Unit-$q$ recursion relation for $X g_d(\lambda; Y)$: for any unit $q \in R^\times$ and
$d \in \mathbb{N}$,
$X g_d(\lambda; Y) = q^{1 - d} g_d(\lambda^*; Y) X + h g_{d + 1}(\lambda_*; Y) Z_p$. -/
theorem IsPQCommTriple.X_mul_gdElem_unit {p h : R} (q : Rˣ) {f : R[X]} {X Y Z : A}
    (ht : IsPQCommTriple p (q : R) h f X Y Z) (d : ℕ) (lam : Fin d → ℕ) :
    X * gdElem p (q : R) f Y lam =
      (((q ^ (1 - (d : ℤ)) : Rˣ) : R)) • (gdElem p (q : R) f Y (fun j ↦ lam j + 1) * X) +
        h • (gdElem p (q : R) f Y (Fin.snoc lam 0) * Z) := by
  cases d with
  | zero =>
    simpa using ht.X_mul_gdElem_zero lam
  | succ d =>
    have hinv : (((q⁻¹ : Rˣ) : R) ^ d) * (q : R) ^ d = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    have hz : ((q⁻¹ : Rˣ) : R) ^ d = (((q ^ (1 - ((d + 1 : ℕ) : ℤ)) : Rˣ) : R)) := by
      have hexp : (1 - ((d + 1 : ℕ) : ℤ)) = -(d : ℤ) := by omega
      rw [hexp, zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
    have hcoeff : ((q⁻¹ : Rˣ) : R) ^ d * (h * (q : R) ^ d) = h := by
      rw [mul_comm h ((q : R) ^ d), ← mul_assoc, hinv, one_mul]
    calc
      X * gdElem p (q : R) f Y lam
        = (((q⁻¹ : Rˣ) : R) ^ d) • ((q : R) ^ d • (X * gdElem p (q : R) f Y lam)) := by
            rw [smul_smul, hinv, one_smul]
      _ = (((q⁻¹ : Rˣ) : R) ^ d) • (gdElem p (q : R) f Y (fun j ↦ lam j + 1) * X +
            (h * (q : R) ^ d) • (gdElem p (q : R) f Y (Fin.snoc lam 0) * Z)) := by
            rw [ht.X_mul_gdElem_succ d lam]
      _ = (((q ^ (1 - ((d + 1 : ℕ) : ℤ)) : Rˣ) : R)) •
            (gdElem p (q : R) f Y (fun j ↦ lam j + 1) * X) +
          h • (gdElem p (q : R) f Y (Fin.snoc lam 0) * Z) := by
            rw [smul_add, smul_smul, hcoeff, hz]

private lemma gdBoxElem_boxStar {p q : R} {f : R[X]} {Y : A} {ℓ d : ℕ} (lam : BoxPart ℓ d) :
    gdBoxElem p q f Y (boxStar lam) =
      gdElem p q f Y (fun i : Fin d ↦ lam.1.rowLen i.1 + 1) := by
  refine congrArg (fun fn ↦ gdElem p q f Y fn) (funext fun i ↦ ?_)
  exact rowLen_boxStar_lt lam i.2

private lemma gdBoxElem_boxSub {p q : R} {f : R[X]} {Y : A} {ℓ d : ℕ} (lam : BoxPart ℓ d) :
    gdBoxElem p q f Y (boxSub lam) =
      gdElem p q f Y (Fin.snoc (fun i : Fin d ↦ lam.1.rowLen i.1) 0) := by
  refine congrArg (fun fn ↦ gdElem p q f Y fn) (funext fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last =>
    simpa [Fin.snoc_last] using YoungDiagram.rowLen_eq_zero_of_colLen_le lam.colLen_zero_le
  | cast j =>
    simp [Fin.snoc_castSucc]

private lemma rowLen_zero_eq_zero_of_fitsInBox {k : ℕ} (lam : BoxPart 0 k) :
    lam = ⟨⊥, YoungDiagram.fitsInBox_bot k 0⟩ := by
  refine Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  rw [YoungDiagram.rowLen_bot]
  exact Nat.eq_zero_of_le_zero (lam.rowLen_le i)

/-- Normal ordered form of $X^m Y$ for any polynomial $f \in R[X]$ over any commutative ring `R`
with unit parameter `q : Rˣ`:
$X^m Y = \sum_{j = 0}^m h^j \left(\sum_{\lambda \in \mathcal{I}_{m - j, j}}
  q^{m - j - |\lambda|} p^{|\lambda|} g_j(\lambda; Y)\right) Z_p^j X^{m - j}$. -/
theorem IsPQCommTriple.X_pow_mul_Y {p h : R} (q : Rˣ) {f : R[X]} {X Y Z : A}
    (ht : IsPQCommTriple p (q : R) h f X Y Z) (m : ℕ) :
    X ^ m * Y =
      ∑ j ∈ Finset.range (m + 1),
        (h ^ j) •
          ((∑ lam : BoxPart (m - j) j,
              (((q ^ ((m - j : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) * p ^ lam.1.card) •
                gdBoxElem p (q : R) f Y lam) * Z ^ j * X ^ (m - j)) := by
  induction m with
  | zero =>
    have h0 : ∀ lam : BoxPart 0 0, lam = ⟨⊥, YoungDiagram.fitsInBox_bot 0 0⟩ :=
      fun lam ↦ Subtype.ext (YoungDiagram.colLen_zero_eq_zero_iff.mp
        (Nat.le_zero.mp lam.colLen_zero_le))
    rw [Finset.sum_range_one]
    rw [Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot 0 0⟩
      (fun μ _ hne ↦ absurd (h0 μ) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [gdBoxElem, YoungDiagram.card]
  | succ m ih =>
    have hstep : X ^ (m + 1) * Y = X * (X ^ m * Y) := by rw [pow_succ', mul_assoc]
    rw [hstep, ih, Finset.mul_sum]
    have hsplit :
        ∑ j ∈ Finset.range (m + 1),
          X * ((h ^ j) •
            ((∑ lam : BoxPart (m - j) j,
                (((q ^ ((m - j : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) * p ^ lam.1.card) •
                  gdBoxElem p (q : R) f Y lam) * Z ^ j * X ^ (m - j))) =
        ∑ j ∈ Finset.range (m + 1),
          (h ^ j) •
            ((∑ lam : BoxPart (m - j) j,
                (((q ^ ((m + 1 - j : ℤ) - ((boxStar lam).1.card : ℤ)) : Rˣ) : R) *
                  p ^ (boxStar lam).1.card) •
                  gdBoxElem p (q : R) f Y (boxStar lam)) * Z ^ j * X ^ (m + 1 - j)) +
        ∑ j ∈ Finset.range (m + 1),
          (h ^ (j + 1)) •
            ((∑ lam : BoxPart (m - j) j,
                (((q ^ ((m - j : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
                  p ^ (boxSub lam).1.card) •
                  gdBoxElem p (q : R) f Y (boxSub lam)) * Z ^ (j + 1) * X ^ (m - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_smul_comm, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc]
      have hterm : ∀ lam : BoxPart (m - j) j,
          X * gdBoxElem p (q : R) f Y lam * Z ^ j * X ^ (m - j) =
            (((q ^ (1 - (j : ℤ)) : Rˣ) : R) * p ^ j) •
              (gdBoxElem p (q : R) f Y (boxStar lam) * Z ^ j * X ^ (m + 1 - j)) +
            h • (gdBoxElem p (q : R) f Y (boxSub lam) * Z ^ (j + 1) * X ^ (m - j)) := by
        intro lam
        change X * gdElem p (q : R) f Y (fun i ↦ lam.1.rowLen i.1) * Z ^ j * X ^ (m - j) = _
        rw [ht.X_mul_gdElem_unit q j (fun i ↦ lam.1.rowLen i.1), ← gdBoxElem_boxStar,
          ← gdBoxElem_boxSub, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
          smul_mul_assoc, smul_mul_assoc]
        congr 1
        · have hXZ : X * Z ^ j = p ^ j • (Z ^ j * X) := by
            simpa [pow_one, one_mul] using ht.X_pow_mul_Z_pow 1 j
          rw [mul_assoc (gdBoxElem p (q : R) f Y (boxStar lam)) X (Z ^ j), hXZ,
            mul_smul_comm, smul_mul_assoc, smul_smul,
            mul_assoc (gdBoxElem p (q : R) f Y (boxStar lam)) (Z ^ j * X) (X ^ (m - j)),
            mul_assoc (Z ^ j) X (X ^ (m - j)), ← pow_succ' X (m - j),
            ← mul_assoc (gdBoxElem p (q : R) f Y (boxStar lam)) (Z ^ j) (X ^ (m - j + 1))]
          exact congrArg (fun k : ℕ ↦ (((q ^ (1 - (j : ℤ)) : Rˣ) : R) * p ^ j) •
            (gdBoxElem p (q : R) f Y (boxStar lam) * Z ^ j * X ^ k))
            (show m - j + 1 = m + 1 - j by omega)
        · rw [mul_assoc (gdBoxElem p (q : R) f Y (boxSub lam)) Z (Z ^ j), ← pow_succ' Z j]
      have hsum_lam :
          (∑ lam : BoxPart (m - j) j,
            (((q ^ ((m - j : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) * p ^ lam.1.card) •
              (X * gdBoxElem p (q : R) f Y lam * Z ^ j * X ^ (m - j))) =
          (∑ lam : BoxPart (m - j) j,
            (((q ^ ((m + 1 - j : ℤ) - ((boxStar lam).1.card : ℤ)) : Rˣ) : R) *
              p ^ (boxStar lam).1.card) •
              (gdBoxElem p (q : R) f Y (boxStar lam) * Z ^ j * X ^ (m + 1 - j))) +
          h • (∑ lam : BoxPart (m - j) j,
            (((q ^ ((m - j : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
              p ^ (boxSub lam).1.card) •
              (gdBoxElem p (q : R) f Y (boxSub lam) * Z ^ (j + 1) * X ^ (m - j))) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [hterm lam, smul_add, smul_smul, smul_smul, smul_smul]
        congr 1
        · congr 1
          rw [card_boxStar]
          have hexp' : (m + 1 - j : ℤ) - ((lam.1.card + j : ℕ) : ℤ) =
              ((m - j : ℤ) - (lam.1.card : ℤ)) + (1 - (j : ℤ)) := by omega
          rw [hexp', zpow_add, Units.val_mul, pow_add]
          ring
        · congr 1
          rw [card_boxSub]
          ring
      calc
        h ^ j • ∑ lam : BoxPart (m - j) j,
            (((q ^ ((m - j : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) * p ^ lam.1.card) •
              (X * gdBoxElem p (q : R) f Y lam * Z ^ j * X ^ (m - j))
          = h ^ j • (
              (∑ lam : BoxPart (m - j) j,
                (((q ^ ((m + 1 - j : ℤ) - ((boxStar lam).1.card : ℤ)) : Rˣ) : R) *
                  p ^ (boxStar lam).1.card) •
                  (gdBoxElem p (q : R) f Y (boxStar lam) * Z ^ j * X ^ (m + 1 - j))) +
              h • (∑ lam : BoxPart (m - j) j,
                (((q ^ ((m - j : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
                  p ^ (boxSub lam).1.card) •
                  (gdBoxElem p (q : R) f Y (boxSub lam) * Z ^ (j + 1) * X ^ (m - j)))) := by
                    rw [hsum_lam]
        _ = h ^ j •
              ((∑ lam : BoxPart (m - j) j,
                  (((q ^ ((m + 1 - j : ℤ) - ((boxStar lam).1.card : ℤ)) : Rˣ) : R) *
                    p ^ (boxStar lam).1.card) •
                    gdBoxElem p (q : R) f Y (boxStar lam)) * Z ^ j * X ^ (m + 1 - j)) +
            h ^ (j + 1) •
              ((∑ lam : BoxPart (m - j) j,
                  (((q ^ ((m - j : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
                    p ^ (boxSub lam).1.card) •
                    gdBoxElem p (q : R) f Y (boxSub lam)) * Z ^ (j + 1) * X ^ (m - j)) := by
              rw [smul_add, smul_smul, ← pow_succ, Finset.sum_mul,
                Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              simp only [smul_mul_assoc]
    rw [hsplit]
    let TStar (j : ℕ) : A :=
      h ^ j •
        ((∑ lam : BoxPart (m - j) j,
            (((q ^ (((m + 1 - j : ℕ) : ℤ) - (lam.1.card : ℤ) - (j : ℤ)) : Rˣ) : R) *
              p ^ (boxStar lam).1.card) •
              gdBoxElem p (q : R) f Y (boxStar lam)) * Z ^ j * X ^ (m + 1 - j))
    let TSub (j : ℕ) : A :=
      if hj : 1 ≤ j then
        h ^ j •
          ((∑ lam : BoxPart (m + 1 - j) (j - 1),
              (((q ^ (((m + 1 - j : ℕ) : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) *
                p ^ (boxSub lam).1.card) •
                gdBoxElem p (q : R) f Y (boxSub lam)) * Z ^ j * X ^ (m + 1 - j))
      else 0
    have hstarTerm :
        ∑ j ∈ Finset.range (m + 1),
          (h ^ j) •
            ((∑ lam : BoxPart (m - j) j,
                (((q ^ ((m + 1 - j : ℤ) - ((boxStar lam).1.card : ℤ)) : Rˣ) : R) *
                  p ^ (boxStar lam).1.card) •
                  gdBoxElem p (q : R) f Y (boxStar lam)) * Z ^ j * X ^ (m + 1 - j)) =
        ∑ j ∈ Finset.range (m + 1), TStar j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      congr 3
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      congr 2
      rw [card_boxStar]
      have hexp : (m + 1 - j : ℤ) - ((lam.1.card + j : ℕ) : ℤ) =
          ((m + 1 - j : ℕ) : ℤ) - (lam.1.card : ℤ) - (j : ℤ) := by omega
      rw [hexp]
    have hsubEq :
        ∑ j ∈ Finset.range (m + 1),
          (h ^ (j + 1)) •
            ((∑ lam : BoxPart (m - j) j,
                (((q ^ ((m - j : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
                  p ^ (boxSub lam).1.card) •
                  gdBoxElem p (q : R) f Y (boxSub lam)) * Z ^ (j + 1) * X ^ (m - j)) =
        ∑ j ∈ Finset.range (m + 2), TSub j := by
      rw [Finset.sum_range_succ' TSub (m + 1)]
      have hz0 : TSub 0 = 0 := by simp [TSub]
      rw [hz0, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
      change _ = if hj : 1 ≤ j + 1 then _ else 0
      rw [dite_eq_left hj1]
      have hsubj : m + 1 - (j + 1) = m - j := by omega
      let eqSub : BoxPart (m - j) j ≃ BoxPart (m + 1 - (j + 1)) (j + 1 - 1) :=
        Equiv.subtypeEquivRight fun μ ↦ by rw [hsubj, Nat.add_sub_cancel]
      have hsumSub :
          (∑ lam : BoxPart (m - j) j,
            (((q ^ ((m - j : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
              p ^ (boxSub lam).1.card) • gdBoxElem p (q : R) f Y (boxSub lam)) =
          ∑ lam : BoxPart (m + 1 - (j + 1)) (j + 1 - 1),
            (((q ^ (((m + 1 - (j + 1) : ℕ) : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) *
              p ^ (boxSub lam).1.card) • gdBoxElem p (q : R) f Y (boxSub lam) := by
        refine Fintype.sum_equiv eqSub _ _ fun lam ↦ ?_
        simp only [eqSub, Equiv.subtypeEquivRight_apply, card_boxSub]
        have hexp : (m - j : ℤ) - (lam.1.card : ℤ) =
            ((m + 1 - (j + 1) : ℕ) : ℤ) - (lam.1.card : ℤ) := by omega
        rw [hexp]
        rfl
      rw [hsumSub]
      simp only [hsubj]
    have hstarEq :
        ∑ j ∈ Finset.range (m + 1), TStar j =
        ∑ j ∈ Finset.range (m + 2),
          if hj : j ≤ m then TStar j else 0 := by
      rw [Finset.sum_range_succ (fun j ↦ if hj : j ≤ m then TStar j else 0) (m + 1),
        dite_eq_right (Nat.not_le.mpr (Nat.lt_succ_self m)), add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      change TStar j = if hj : j ≤ m then TStar j else 0
      rw [dite_eq_left hjm]
    rw [hstarTerm, hsubEq, hstarEq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases j with _ | j
    · have h1 : (if hj : 0 ≤ m then TStar 0 else 0) = TStar 0 := dite_eq_left (Nat.zero_le m)
      have h2 : TSub 0 = 0 := by simp [TSub]
      rw [h1, h2, add_zero]
      simp only [TStar, pow_zero, one_smul, Nat.sub_zero]
      have h0 : ∀ lam : BoxPart (m + 1) 0, lam = ⟨⊥, YoungDiagram.fitsInBox_bot 0 (m + 1)⟩ :=
        fun lam ↦ Subtype.ext (YoungDiagram.colLen_zero_eq_zero_iff.mp
          (Nat.le_zero.mp lam.colLen_zero_le))
      have h0' : ∀ lam : BoxPart m 0, lam = ⟨⊥, YoungDiagram.fitsInBox_bot 0 m⟩ :=
        fun lam ↦ Subtype.ext (YoungDiagram.colLen_zero_eq_zero_iff.mp
          (Nat.le_zero.mp lam.colLen_zero_le))
      rw [Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot 0 m⟩
          (fun μ _ hne ↦ absurd (h0' μ) hne) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot 0 (m + 1)⟩
          (fun μ _ hne ↦ absurd (h0 μ) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [card_boxStar, gdBoxElem, gdElem, gdPoly_zero, YoungDiagram.card]
    · rcases eq_or_lt_of_le hjle with hjm | hjlt
      · obtain rfl : j = m := Nat.succ.inj hjm
        have h1 : (if hj : j + 1 ≤ j then TStar (j + 1) else 0) = 0 :=
          dite_eq_right (Nat.not_le.mpr (Nat.lt_succ_self j))
        have h2 : TSub (j + 1) =
            h ^ (j + 1) •
              ((∑ lam : BoxPart 0 j,
                  (((q ^ ((0 : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) *
                    p ^ (boxSub lam).1.card) •
                    gdBoxElem p (q : R) f Y (boxSub lam)) * Z ^ (j + 1) * X ^ 0) := by
          have hjj : (1 : ℕ) ≤ j + 1 := Nat.succ_pos j
          change (if hj : 1 ≤ j + 1 then _ else 0) = _
          rw [dite_eq_left hjj, Nat.sub_self, Nat.add_sub_cancel]
          simp only [Int.ofNat_zero]
        rw [h1, h2, zero_add, Nat.sub_self]
        rw [Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot j 0⟩
            (fun μ _ hne ↦ absurd (rowLen_zero_eq_zero_of_fitsInBox μ) hne)
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single ⟨⊥, YoungDiagram.fitsInBox_bot (j + 1) 0⟩
            (fun μ _ hne ↦ absurd (rowLen_zero_eq_zero_of_fitsInBox μ) hne)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [boxSub, gdBoxElem, YoungDiagram.card]
      · have hjle' : j + 1 ≤ m := Nat.lt_succ_iff.mp hjlt
        have h1 : (if hj : j + 1 ≤ m then TStar (j + 1) else 0) = TStar (j + 1) :=
          dite_eq_left hjle'
        have h2 : TSub (j + 1) =
            h ^ (j + 1) •
              ((∑ lam : BoxPart (m + 1 - (j + 1)) j,
                  (((q ^ (((m + 1 - (j + 1) : ℕ) : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) *
                    p ^ (boxSub lam).1.card) •
                    gdBoxElem p (q : R) f Y (boxSub lam)) * Z ^ (j + 1) *
                X ^ (m + 1 - (j + 1))) := by
          have hjj : (1 : ℕ) ≤ j + 1 := Nat.succ_pos j
          change (if hj : 1 ≤ j + 1 then _ else 0) = _
          rw [dite_eq_left hjj, Nat.add_sub_cancel]
        rw [h1, h2]
        dsimp only [TStar]
        have hsub1 : m - (j + 1) + 1 = m + 1 - (j + 1) := by omega
        rw [← smul_add, ← add_mul, ← add_mul]
        congr 3
        have hcastStar :
            (∑ lam : BoxPart (m - (j + 1)) (j + 1),
              (((q ^ (((m + 1 - (j + 1) : ℕ) : ℤ) - (lam.1.card : ℤ) - ((j + 1 : ℕ) : ℤ)) :
                  Rˣ) : R) * p ^ (boxStar lam).1.card) •
                gdBoxElem p (q : R) f Y (boxStar lam)) =
            ∑ lam : BoxPart (m - (j + 1)) (j + 1),
              (((q ^ ((m + 1 - (j + 1) : ℤ) - ((boxStar lam).1.card : ℤ)) : Rˣ) : R) *
                p ^ (boxStar lam).1.card) •
                gdBoxElem p (q : R) f Y (boxStar lam) := by
          refine Finset.sum_congr rfl fun lam _ ↦ ?_
          congr 2
          rw [card_boxStar]
          have hexp : ((m + 1 - (j + 1) : ℕ) : ℤ) - (lam.1.card : ℤ) - ((j + 1 : ℕ) : ℤ) =
              ((m + 1 - (j + 1) : ℤ) - ((lam.1.card + (j + 1) : ℕ) : ℤ)) := by omega
          rw [hexp]
        have hcastSub :
            (∑ lam : BoxPart (m + 1 - (j + 1)) j,
              (((q ^ (((m + 1 - (j + 1) : ℕ) : ℤ) - (lam.1.card : ℤ)) : Rˣ) : R) *
                p ^ (boxSub lam).1.card) •
                gdBoxElem p (q : R) f Y (boxSub lam)) =
            ∑ lam : BoxPart (m - (j + 1) + 1) j,
              (((q ^ ((m + 1 - (j + 1) : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
                p ^ (boxSub lam).1.card) •
                gdBoxElem p (q : R) f Y (boxSub lam) := by
          let eq1 : BoxPart (m + 1 - (j + 1)) j ≃ BoxPart (m - (j + 1) + 1) j :=
            Equiv.subtypeEquivRight fun μ ↦ by rw [hsub1]
          refine Fintype.sum_equiv eq1 _ _ fun lam ↦ ?_
          simp only [eq1, Equiv.subtypeEquivRight_apply, card_boxSub]
          have hexp : ((m + 1 - (j + 1) : ℕ) : ℤ) = (m + 1 - (j + 1) : ℤ) := by omega
          rw [hexp]
          rfl
        have hbox :
            (∑ lam : BoxPart (m - (j + 1)) (j + 1),
              (((q ^ ((m + 1 - (j + 1) : ℤ) - ((boxStar lam).1.card : ℤ)) : Rˣ) : R) *
                p ^ (boxStar lam).1.card) •
                gdBoxElem p (q : R) f Y (boxStar lam)) +
            (∑ lam : BoxPart (m - (j + 1) + 1) j,
              (((q ^ ((m + 1 - (j + 1) : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
                p ^ (boxSub lam).1.card) •
                gdBoxElem p (q : R) f Y (boxSub lam)) =
            ∑ ν : BoxPart (m - (j + 1) + 1) (j + 1),
              (((q ^ ((m + 1 - (j + 1) : ℤ) - (ν.1.card : ℤ)) : Rˣ) : R) * p ^ ν.1.card) •
                gdBoxElem p (q : R) f Y ν := by
          rw [← Fintype.sum_equiv (boxPartSumEquiv (m - (j + 1)) j)
            (Sum.elim
              (fun lam : BoxPart (m - (j + 1)) (j + 1) ↦
                (((q ^ ((m + 1 - (j + 1) : ℤ) - ((boxStar lam).1.card : ℤ)) : Rˣ) : R) *
                  p ^ (boxStar lam).1.card) •
                  gdBoxElem p (q : R) f Y (boxStar lam))
              (fun lam : BoxPart (m - (j + 1) + 1) j ↦
                (((q ^ ((m + 1 - (j + 1) : ℤ) - ((boxSub lam).1.card : ℤ)) : Rˣ) : R) *
                  p ^ (boxSub lam).1.card) •
                  gdBoxElem p (q : R) f Y (boxSub lam)))
            (fun ν : BoxPart (m - (j + 1) + 1) (j + 1) ↦
              (((q ^ ((m + 1 - (j + 1) : ℤ) - (ν.1.card : ℤ)) : Rˣ) : R) * p ^ ν.1.card) •
                gdBoxElem p (q : R) f Y ν)
            (fun s ↦ by rcases s with lam | lam <;> rfl), Fintype.sum_sum_type]
          rfl
        have hcastFull :
            (∑ ν : BoxPart (m - (j + 1) + 1) (j + 1),
              (((q ^ ((m + 1 - (j + 1) : ℤ) - (ν.1.card : ℤ)) : Rˣ) : R) * p ^ ν.1.card) •
                gdBoxElem p (q : R) f Y ν) =
            ∑ ν : BoxPart (m + 1 - (j + 1)) (j + 1),
              (((q ^ ((m + 1 - (j + 1) : ℤ) - (ν.1.card : ℤ)) : Rˣ) : R) * p ^ ν.1.card) •
                gdBoxElem p (q : R) f Y ν := by
          let eq2 : BoxPart (m - (j + 1) + 1) (j + 1) ≃ BoxPart (m + 1 - (j + 1)) (j + 1) :=
            Equiv.subtypeEquivRight fun μ ↦ by rw [hsub1]
          exact Fintype.sum_equiv eq2 _ _ fun _ ↦ rfl
        rw [hcastStar, hcastSub, hbox, hcastFull]
        rfl

/-- Small-$m$ normal ordering identity for $X^1 Y$ expressed in terms of `gdElem`. -/
lemma X_pow_mul_Y_one {p q h : R} {f : R[X]} {X Y Z : A}
    (ht : IsPQCommTriple p q h f X Y Z) :
    X ^ 1 * Y = q • (gdElem p q f Y (Fin.elim0) * X) +
      h • (gdElem p q f Y ![0] * Z) := by
  simpa [gdElem_one] using ht.X_mul_Y

/-- Small-$m$ normal ordering identity for $X^2 Y$ expressed in terms of `gdElem`. -/
lemma X_pow_mul_Y_two {p q h : R} {f : R[X]} {X Y Z : A}
    (ht : IsPQCommTriple p q h f X Y Z) :
    X ^ 2 * Y = q ^ 2 • (gdElem p q f Y (Fin.elim0) * X ^ 2) +
      h • ((q • gdElem p q f Y ![0] + p • gdElem p q f Y ![1]) * Z * X) +
      h ^ 2 • (gdElem p q f Y ![0, 0] * Z ^ 2) := by
  have h00 : gdElem p q f Y ![0, 0] =
      Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p q f) := by
    have h2 : gdPoly p q f 2 ![0, 0] = f * pqDeriv p q f := by
      have hf : (fun _ : Fin 2 ↦ (0 : ℕ)) = ![0, 0] := by ext i; fin_cases i <;> rfl
      rw [← hf, gdPoly_two_zero]
    rw [gdElem, h2, map_mul]
  have hf0 : gdElem p q f Y ![0] = Polynomial.aeval Y f := by
    rw [gdElem_one]; simp
  have hf1 : gdElem p q f Y ![1] = Polynomial.aeval (q • Y) f := by
    rw [gdElem_one]; simp
  rw [h00, hf0, hf1, gdElem_zero]
  exact ht.X_sq_mul_Y

/-- Small-$m$ normal ordering identity for $X^3 Y$ with unit parameter `q : Rˣ`, expressed in
terms of `gdElem`. -/
lemma X_pow_mul_Y_three {p h : R} (q : Rˣ) {f : R[X]} {X Y Z : A}
    (ht : IsPQCommTriple p (q : R) h f X Y Z) :
    X ^ 3 * Y = (q : R) ^ 3 • (Y * X ^ 3) +
      h • (((q : R) ^ 2 • gdElem p (q : R) f Y ![0] +
        ((q : R) * p) • gdElem p (q : R) f Y ![1] +
        p ^ 2 • gdElem p (q : R) f Y ![2]) * Z * X ^ 2) +
      h ^ 2 • (((q : R) • gdElem p (q : R) f Y ![0, 0] +
        p • gdElem p (q : R) f Y ![1, 0] +
        (((q⁻¹ : Rˣ) : R) * p ^ 2) • gdElem p (q : R) f Y ![1, 1]) * Z ^ 2 * X) +
      h ^ 3 • (gdElem p (q : R) f Y ![0, 0, 0] * Z ^ 3) := by
  have h00 : gdElem p (q : R) f Y ![0, 0] =
      Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p (q : R) f) := by
    have h2 : gdPoly p (q : R) f 2 ![0, 0] = f * pqDeriv p (q : R) f := by
      have hf : (fun _ : Fin 2 ↦ (0 : ℕ)) = ![0, 0] := by ext i; fin_cases i <;> rfl
      rw [← hf, gdPoly_two_zero]
    rw [gdElem, h2, map_mul]
  have hf1 : Polynomial.aeval ((q : R) • Y) f = gdElem p (q : R) f Y ![1] := by
    rw [gdElem_one]; simp
  have hf2 : Polynomial.aeval (((q : R) ^ 2) • Y) f = gdElem p (q : R) f Y ![2] := by
    rw [gdElem_one]; simp
  have hf0 : Polynomial.aeval Y f = gdElem p (q : R) f Y ![0] := by
    rw [gdElem_one]; simp
  have hL1 : X * Polynomial.aeval Y f =
      gdElem p (q : R) f Y ![1] * X + h • (gdElem p (q : R) f Y ![0, 0] * Z) := by
    rw [ht.X_mul_aeval_self, ← hf1, ← h00]
  have hL2 : X * gdElem p (q : R) f Y ![1] =
      gdElem p (q : R) f Y ![2] * X + h • (gdElem p (q : R) f Y ![1, 0] * Z) := by
    have hst := ht.X_mul_gdElem_succ 0 ![1]
    have hfn : (fun j : Fin 1 ↦ ![1] j + 1) = ![2] := by ext i; fin_cases i; rfl
    have hsn : Fin.snoc (![1] : Fin 1 → ℕ) 0 = ![1, 0] := by ext i; fin_cases i <;> rfl
    rw [pow_zero, one_smul, hfn, hsn, mul_one] at hst
    exact hst
  have hL3 : (q : R) • (X * gdElem p (q : R) f Y ![0, 0]) =
      gdElem p (q : R) f Y ![1, 1] * X +
        (h * (q : R)) • (gdElem p (q : R) f Y ![0, 0, 0] * Z) := by
    have hst := ht.X_mul_gdElem_succ 1 ![0, 0]
    have hfn : (fun j : Fin 2 ↦ ![0, 0] j + 1) = ![1, 1] := by ext i; fin_cases i <;> rfl
    have hsn : Fin.snoc (![0, 0] : Fin 2 → ℕ) 0 = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
    simpa [pow_one, hfn, hsn] using hst
  have hL3' : X * gdElem p (q : R) f Y ![0, 0] =
      ((q⁻¹ : Rˣ) : R) • (gdElem p (q : R) f Y ![1, 1] * X) +
        h • (gdElem p (q : R) f Y ![0, 0, 0] * Z) := by
    have hm := congrArg (((q⁻¹ : Rˣ) : R) • ·) hL3
    have hcoeff : ((q⁻¹ : Rˣ) : R) * (h * (q : R)) = h := by
      rw [mul_comm h (q : R), ← mul_assoc, Units.inv_mul, one_mul]
    rw [smul_smul, Units.inv_mul, one_smul, smul_add, smul_smul] at hm
    rw [hcoeff] at hm
    exact hm
  have hXq : X * Polynomial.aeval ((q : R) • Y) f =
      gdElem p (q : R) f Y ![2] * X + h • (gdElem p (q : R) f Y ![1, 0] * Z) := by
    rw [hf1, hL2]
  have hXsq : X * (Y * X ^ 2) =
      (q : R) • (Y * X ^ 3) + h • (gdElem p (q : R) f Y ![0] * Z * X ^ 2) := by
    rw [← mul_assoc, ht.X_mul_Y, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc Y X (X ^ 2),
      ← pow_succ' X 2, ← hf0]
  have hXZ1 : X * Z = p • (Z * X) := ht.X_mul_Z
  have hXZ2 : X * Z ^ 2 = p ^ 2 • (Z ^ 2 * X) := by
    simpa [pow_one, one_mul] using ht.X_pow_mul_Z_pow 1 2
  have hmid :
      X * (((q : R) • Polynomial.aeval Y f + p • Polynomial.aeval ((q : R) • Y) f) * Z * X) =
        ((q : R) * p) • (gdElem p (q : R) f Y ![1] * Z * X ^ 2) +
        p ^ 2 • (gdElem p (q : R) f Y ![2] * Z * X ^ 2) +
        (h * (q : R)) • (gdElem p (q : R) f Y ![0, 0] * Z ^ 2 * X) +
        (h * p) • (gdElem p (q : R) f Y ![1, 0] * Z ^ 2 * X) := by
    rw [add_mul, add_mul, mul_add]
    have ht1 : X * ((q : R) • Polynomial.aeval Y f * Z * X) =
        ((q : R) * p) • (gdElem p (q : R) f Y ![1] * Z * X ^ 2) +
          (h * (q : R)) • (gdElem p (q : R) f Y ![0, 0] * Z ^ 2 * X) := by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
      have h1 : X * (Polynomial.aeval Y f * Z * X) =
          p • (gdElem p (q : R) f Y ![1] * Z * X ^ 2) +
            h • (gdElem p (q : R) f Y ![0, 0] * Z ^ 2 * X) := by
        rw [mul_assoc (Polynomial.aeval Y f) Z X, ← mul_assoc X (Polynomial.aeval Y f) (Z * X),
          hL1, add_mul, smul_mul_assoc, ← mul_assoc (gdElem p (q : R) f Y ![1] * X) Z X,
          mul_assoc (gdElem p (q : R) f Y ![1]) X Z, hXZ1,
          ← mul_assoc (gdElem p (q : R) f Y ![0, 0] * Z) Z X,
          mul_assoc (gdElem p (q : R) f Y ![0, 0]) Z Z, ← sq]
        simp only [smul_mul_assoc, mul_smul_comm, pow_two, mul_assoc]
      rw [h1, smul_add, smul_smul, smul_smul, mul_comm (q : R) h]
    have ht2 : X * (p • Polynomial.aeval ((q : R) • Y) f * Z * X) =
        p ^ 2 • (gdElem p (q : R) f Y ![2] * Z * X ^ 2) +
          (h * p) • (gdElem p (q : R) f Y ![1, 0] * Z ^ 2 * X) := by
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
      have h2 : X * (Polynomial.aeval ((q : R) • Y) f * Z * X) =
          p • (gdElem p (q : R) f Y ![2] * Z * X ^ 2) +
            h • (gdElem p (q : R) f Y ![1, 0] * Z ^ 2 * X) := by
        rw [mul_assoc (Polynomial.aeval ((q : R) • Y) f) Z X,
          ← mul_assoc X (Polynomial.aeval ((q : R) • Y) f) (Z * X),
          hXq, add_mul, smul_mul_assoc, ← mul_assoc (gdElem p (q : R) f Y ![2] * X) Z X,
          mul_assoc (gdElem p (q : R) f Y ![2]) X Z, hXZ1,
          ← mul_assoc (gdElem p (q : R) f Y ![1, 0] * Z) Z X,
          mul_assoc (gdElem p (q : R) f Y ![1, 0]) Z Z, ← sq]
        simp only [smul_mul_assoc, mul_smul_comm, pow_two, mul_assoc]
      rw [h2, smul_add, smul_smul, smul_smul, ← sq, mul_comm p h]
    rw [ht1, ht2]
    module
  have htop :
      X * (Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p (q : R) f) * Z ^ 2) =
        (((q⁻¹ : Rˣ) : R) * p ^ 2) • (gdElem p (q : R) f Y ![1, 1] * Z ^ 2 * X) +
        h • (gdElem p (q : R) f Y ![0, 0, 0] * Z ^ 3) := by
    rw [← h00, ← mul_assoc X _ (Z ^ 2), hL3', add_mul, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (gdElem p (q : R) f Y ![1, 1]) X (Z ^ 2), hXZ2,
      mul_assoc (gdElem p (q : R) f Y ![0, 0, 0]) Z (Z ^ 2), ← pow_succ' Z 2]
    simp only [mul_smul_comm, smul_smul, ← mul_assoc]
  calc
    X ^ 3 * Y = X * (X ^ 2 * Y) := by rw [pow_succ', mul_assoc]
    _ = X * ((q : R) ^ 2 • (Y * X ^ 2) +
          h • (((q : R) • Polynomial.aeval Y f + p • Polynomial.aeval ((q : R) • Y) f) * Z * X) +
          h ^ 2 • (Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p (q : R) f) * Z ^ 2)) := by
          rw [ht.X_sq_mul_Y]
    _ = (q : R) ^ 2 • (X * (Y * X ^ 2)) +
          h • (X * (((q : R) • Polynomial.aeval Y f +
            p • Polynomial.aeval ((q : R) • Y) f) * Z * X)) +
          h ^ 2 • (X * (Polynomial.aeval Y f *
            Polynomial.aeval Y (pqDeriv p (q : R) f) * Z ^ 2)) := by
          rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    _ = _ := by
          rw [hXsq, hmid, htop]
          simp only [smul_add, add_mul, smul_mul_assoc, smul_smul, pow_succ]
          module

end NormalOrderingXpowY

end GdPolynomials

end Papers.arxiv_2606_22585
