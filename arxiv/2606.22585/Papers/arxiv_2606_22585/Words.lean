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

public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2606_22585.SpecialCases

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Normal Ordering of Arbitrary Words in $A_{s; h \mid p, q}$

This module formalizes normal ordering of arbitrary alternating words in $X, Y$ and general
$Z_p$-interleaved words in $X, Y, Z_p$ inside the $(p, q)$-deformed generalized Weyl algebra
$A_{s; h \mid p, q}$, from Section 3.1 of Toufik Mansour, Lahcen Oussi, and Matthias Schork,
*Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. I: Algebraic Framework and
Combinatorial Identities* (`arXiv:2606.22585v3`).

## Main declarations

- `wordXY`, `WordBox`, `wordBoxEquivFin`, `wordBoxSuccEquiv`: alternating words
  $X^{m_{r-1}} Y^{n_{r-1}} \cdots X^{m_0} Y^{n_0}$, the multi-index box
  $(\mathbf{0}, \mathbf{m})_r$, and its recursive splitting equivalence.
- `wordQ`, `wordQZ`, `wordP`, `wordA`, `wordAZ`, `wordAZ_eq_prod_pqGenFactorial`, `wordBinom`,
  `wordIndex`: auxiliary $p$- and $q$-exponents $\mathcal{P}_r, \mathcal{Q}_{r \mid s}$,
  step-product factors $\mathcal{A}_{r \mid s; p, q}$ (including all-$s$ integer-parameter
  extensions and equivalence with `pqGenFactorial`), multi-binomial factor, and word index
  $\mathcal{I}(\omega)$.
- `IsPQGenWeylTriple.wordXY_eq_sum_of_pos`, `IsPQGenWeylTriple.wordXY_eq_sum`: normal ordered
  form of arbitrary alternating words `wordXY` for $s \ge 1$ (over arbitrary `R`) and for all
  $s \in \mathbb{N}$ (over `q : Rˣ`).
- `wordCoeffJ`, `wordCoeffJZ`, `IsPQGenWeylTriple.wordXY_eq_sum_group`,
  `IsPQGenWeylTriple.wordXY_eq_sum_group_all`, `IsPQGenWeylTriple.wordXY_expand`: $h$-degree
  grouping with coefficients $\mathscr{J}_{p, q, s}(\mathbf{m}, \mathbf{n}, k)$ and the
  $\mathcal{O}(h)$ expansion.
- `IsPQGenWeylTriple.wordXY_shift`, `IsPQGenWeylTriple.wordXY_shift_p_one_sum`,
  `IsPQGenWeylTriple.wordXY_shift_p_one`, `IsPQGenWeylTriple.wordXY_h_zero`: shift-algebra
  ($s = 1$, including the $p = 1$ sum and factored product) and quantum-plane ($h = 0$)
  specializations.
- `unitWordQ`, `unitWordA`, `IsPQGenWeylTriple.mul_pow_eq_sum`,
  `IsPQGenWeylTriple.mul_pow_eq_sum_of_pos`, `IsPQGenWeylTriple.mul_pow_eq_sum_group`: normal
  ordering of $(X Y)^r$ over $\{0, 1\}^r$ and grouped by powers of $h$.
- `wordXYZ`, `wordYX`, `shiftedWordN`, `leadWordY`, `wordZExp`,
  `IsPQGenWeylTriple.wordXYZ_eq_mul_wordYX`, `IsPQGenWeylTriple.wordXYZ_eq_sum`,
  `IsPQGenWeylTriple.wordXYZ_eq_sum_of_pos`, `counterexample_prop35_p_zero`,
  `counterexample_prop35_unshifted_n`: $Z_p$-interleaved words
  $\mathrm{w}_{\mathbf{m}, \mathbf{n}, \mathbf{u}}$, pulling $Z_p$ factors to the right with
  exponent $\mathscr{L}(\mathbf{m}, \mathbf{n}, \mathbf{u})$, normal ordering over invertible
  $p$, and bivariate operator counterexamples at $s = 0, p = 0$ (where $p^0 = 1$ holds) and
  $s = 0, p = -1$.

## Source correspondence (`TLM_Part_I_arXiv_v3.tex`, `arXiv:2606.22585v3`)

- Section 3, Subsection 3.1:
  - Eq. `\label{wordxy}` & auxiliary functions $\mathcal{Q}_{r\mid s}, \mathcal{P}_r,
    \mathcal{A}_{r\mid s; p, q}$: `wordXY`, `WordBox`, `wordQ`, `wordQZ`, `wordP`, `wordA`,
    `wordAZ`, `wordAZ_eq_prod_pqGenFactorial`, `wordBinom`.
  - Theorem (`\label{thmword}`, eq. `\label{Main}`, which in `v3` adds `(with p^s = 1)`):
    `IsPQGenWeylTriple.wordXY_eq_sum_of_pos`, `IsPQGenWeylTriple.wordXY_eq_sum` (proven without
    requiring $p^s = 1$).
  - Eqs. `\label{MainOther}`, word index $\mathcal{I}(\omega)$, and eq.
    `\label{ExpGen}`: `wordCoeffJ`, `wordCoeffJZ`, `IsPQGenWeylTriple.wordXY_eq_sum_group`,
    `IsPQGenWeylTriple.wordXY_eq_sum_group_all`, `wordIndex`, `IsPQGenWeylTriple.wordXY_expand`.
  - Section 3.1 Corollary (`TLM_Part_I_arXiv_v3.tex:704-714`, which in `v3` specializes $s = 1$
    to $p = 1$): `IsPQGenWeylTriple.wordXY_shift_p_one_sum`,
    `IsPQGenWeylTriple.wordXY_shift_p_one`, and the general-$p$ extension
    `IsPQGenWeylTriple.wordXY_shift`.
  - Section 3.1 Corollary ($h = 0$ $q$-commuting reduction): `IsPQGenWeylTriple.wordXY_h_zero`.
  - Corollary (`\label{corpower}`, eqs. `\label{corpowereq}` & `\label{pqBinomRed}`):
    `unitWordQ`, `unitWordA`, `IsPQGenWeylTriple.mul_pow_eq_sum`,
    `IsPQGenWeylTriple.mul_pow_eq_sum_of_pos`, `IsPQGenWeylTriple.mul_pow_eq_sum_group`.
  - Eq. `\label{PQWeylWord}`, eq. `\label{PQExponent}`, and $Z_p$-right-pulling identity:
    `wordXYZ`, `wordYX`, `shiftedWordN`, `leadWordY`, `wordZExp`,
    `IsPQGenWeylTriple.wordXYZ_eq_mul_wordYX`.
  - Section 3.1 Proposition (`TLM_Part_I_arXiv_v3.tex:750-759`, which in `v3` adds
    `(with p^s = 1)`): `IsPQGenWeylTriple.wordXYZ_eq_sum`,
    `IsPQGenWeylTriple.wordXYZ_eq_sum_of_pos`, `counterexample_prop35_p_zero`,
    `counterexample_prop35_unshifted_n`.

## Formalization notes

See `Papers/arxiv_2606_22585/README.md` (`## Formalization Notes`) for full details on:
- Theorem `\label{thmword}` (eq. `\label{Main}`) and eq. `\label{MainOtherCo}`: the multi-binomial
  factor is the single-base product $\prod_j \binom{m_j}{k_j}_{p q^{s - 1}}$ (`wordBinom`)
  rather than the twin-basic $\binom{\mathbf{m}}{\mathbf{k}}_{p, q^{s - 1}}$ printed in the
  source.
- Proposition at `TLM_Part_I_arXiv_v3.tex:750-759` (normal ordering of $Z_p$-interleaved words
  $\mathrm{w}_{\mathbf{m}, \mathbf{n}, \mathbf{u}}$): (i) even with the `v3` hypothesis $p^s = 1$,
  invertibility `p ≠ 0` (`p : Rˣ`) is still required to pull $Z_p$ factors right, since at
  $s = 0, p = 0$ we have $p^0 = 1$ while pulling $Z_0$ past $X$ fails, as witnessed in
  `isPQGenWeylTriple_bivOp 0 1 1` by `counterexample_prop35_p_zero`; (ii) the $p$-exponent carries
  $|\mathbf{u}|(|\mathbf{m}| - |\mathbf{k}|)$ rather than $|\mathbf{u}|(|\mathbf{m}| - k)$; and
  (iii) the reduced word $\mathrm{w}^* = Y^{n_{r-1}} X^{m_{r-1}} \cdots Y^{n_0} X^{m_0}$
  requires evaluating $\mathcal{P}_r^*, \mathcal{Q}_{r\mid s}^*, \mathcal{A}_{r\mid s; p, q}^*$
  at the shifted exponent vector $\mathbf{n}^* = (0, n_0, \ldots, n_{r - 2})$ (`shiftedWordN r n`)
  rather than $\mathbf{n}$, as witnessed at $s = 0, p = -1$ by `counterexample_prop35_unshifted_n`.
-/

@[expose] public section

namespace Papers.arxiv_2606_22585

open scoped BigOperators

section WordAuxiliaryFunctions
variable {R : Type*} [CommRing R]

/-- Alternating word $X^{m_{r-1}} Y^{n_{r-1}} \cdots X^{m_0} Y^{n_0}$ built from the right. -/
def wordXY {A : Type*} [Ring A] (X Y : A) : (r : ℕ) → (Fin r → ℕ) → (Fin r → ℕ) → A
  | 0, _, _ => 1
  | r + 1, m, n => (X ^ m (Fin.last r) * Y ^ n (Fin.last r)) *
      wordXY X Y r (fun j ↦ m (Fin.castSucc j)) (fun j ↦ n (Fin.castSucc j))

@[simp, grind =] lemma wordXY_zero {A : Type*} [Ring A] (X Y : A) (m n : Fin 0 → ℕ) :
    wordXY X Y 0 m n = 1 := rfl
lemma wordXY_succ {A : Type*} [Ring A] (X Y : A) (r : ℕ) (m n : Fin (r + 1) → ℕ) :
    wordXY X Y (r + 1) m n = (X ^ m (Fin.last r) * Y ^ n (Fin.last r)) *
      wordXY X Y r (fun j ↦ m (Fin.castSucc j)) (fun j ↦ n (Fin.castSucc j)) := rfl
lemma wordXY_one {A : Type*} [Ring A] (X Y : A) (m n : Fin 1 → ℕ) :
    wordXY X Y 1 m n = X ^ m 0 * Y ^ n 0 := by simp [wordXY_succ]
lemma wordXY_two {A : Type*} [Ring A] (X Y : A) (m₁ m₂ n₁ n₂ : ℕ) :
    wordXY X Y 2 ![m₁, m₂] ![n₁, n₂] = (X ^ m₂ * Y ^ n₂) * (X ^ m₁ * Y ^ n₁) := by
  simp [wordXY_succ, wordXY_zero, mul_one]
lemma wordXY_three {A : Type*} [Ring A] (X Y : A) (m₁ m₂ m₃ n₁ n₂ n₃ : ℕ) :
    wordXY X Y 3 ![m₁, m₂, m₃] ![n₁, n₂, n₃] =
      (X ^ m₃ * Y ^ n₃) * ((X ^ m₂ * Y ^ n₂) * (X ^ m₁ * Y ^ n₁)) := by
  simp [wordXY_succ, wordXY_zero, mul_one]

private lemma sum_filter_castSucc {r : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k, P k → k < r) (f : Fin (r + 1) → ℕ) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ P u.1), f l =
      ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ P u.1), f (Fin.castSucc l) :=
  (Finset.sum_nbij Fin.castSucc
    (fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective r h)
    (fun u hu ↦ ⟨⟨u.1, hP u.1 (Finset.mem_filter.mp hu).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_filter_le_last {r : ℕ} (f : Fin (r + 1) → ℕ) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ (Fin.last r).1), f l =
      f (Fin.last r) + ∑ l : Fin r, f (Fin.castSucc l) := by
  rw [show Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ (Fin.last r).1) = Finset.univ by
    ext u; simp [Fin.is_le], Fin.sum_univ_castSucc, add_comm]
private lemma sum_filter_lt_last {r : ℕ} (f : Fin (r + 1) → ℕ) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < (Fin.last r).1), f l =
      ∑ l : Fin r, f (Fin.castSucc l) := by
  rw [Fin.val_last, sum_filter_castSucc (fun k ↦ k < r) (fun _ h ↦ h)]; congr 1; ext u; simp
private lemma sum_filter_lt_snoc {α : Type*} {r : ℕ} (g : α → ℕ) (k0 : Fin r → α) (kr : α)
    (j : Fin r) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < j.1),
        g ((Fin.snoc k0 kr : Fin (r + 1) → α) l) =
      ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), g (k0 l) := by
  rw [sum_filter_castSucc (fun k ↦ k < j.1) (fun _ h ↦ lt_trans h j.2)]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg g (Fin.snoc_castSucc (α := fun _ ↦ α) kr k0 l)
private lemma sum_filter_lt_last_snoc {α : Type*} {r : ℕ} (g : α → ℕ) (k0 : Fin r → α) (kr : α) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < (Fin.last r).1),
        g ((Fin.snoc k0 kr : Fin (r + 1) → α) l) = ∑ l : Fin r, g (k0 l) := by
  rw [sum_filter_lt_last]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg g (Fin.snoc_castSucc (α := fun _ ↦ α) kr k0 l)

/-- The $q$-exponent $\mathcal{Q}_{r \mid s}(\mathbf{m}, \mathbf{n}, \mathbf{k})$ for $s \ge 1$. -/
def wordQ (r s : ℕ) (m n k : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, (m j - k j) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) +
    (s - 1) * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l))
/-- Signed integer $q$-exponent $\mathcal{Q}_{r \mid s}(\mathbf{m}, \mathbf{n}, \mathbf{k})$
for all $s$. -/
def wordQZ (r s : ℕ) (m n k : Fin r → ℕ) : ℤ :=
  ∑ j : Fin r, ((m j - k j : ℕ) : ℤ) *
    (((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l : ℕ) : ℤ) +
      ((s : ℤ) - 1) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l : ℕ) : ℤ))
/-- The $p$-exponent $\mathcal{P}_r(\mathbf{m}, \mathbf{k})$. -/
def wordP (r : ℕ) (m k : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, (m j - k j) * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l)
/-- Step-product factor $\mathcal{A}_{r \mid s; p, q}(\mathbf{n}, \mathbf{k})$ for $s \ge 1$. -/
noncomputable def wordA (p q : R) (r s : ℕ) (n k : Fin r → ℕ) : R :=
  ∏ j : Fin r, pqStepProd p q s ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) +
    (s - 1) * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l)) (k j)
/-- Step-product factor $\mathcal{A}_{r \mid s; p, q}(\mathbf{n}, \mathbf{k})$ for all
$s \in \mathbb{N}$. -/
noncomputable def wordAZ (p q : R) (r s : ℕ) (n k : Fin r → ℕ) : R :=
  ∏ j : Fin r,
    let preY : ℤ := ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l : ℕ) : ℤ) +
      ((s : ℤ) - 1) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l : ℕ) : ℤ)
    if 0 ≤ preY then pqStepProd p q s preY.toNat (k j) else if k j = 0 then 1 else 0
/-- Multi-binomial factor $\prod_{j = 0}^{r - 1} \binom{m_j}{k_j}_{t}$ at $t = p q^{s - 1}$. -/
def wordBinom (t : R) (r : ℕ) (m k : Fin r → ℕ) : R := ∏ j : Fin r, QAnalogue.qBinom t (m j) (k j)
/-- Word index $\mathcal{I}(\omega) = \sum_{j = 0}^{r - 1} m_j \sum_{l \le j} n_l$. -/
def wordIndex (r : ℕ) (m n : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, m j * ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l

/-- Explicit unfolding of `wordQ`. -/
lemma wordQ_def (r s : ℕ) (m n k : Fin r → ℕ) :
    wordQ r s m n k =
      ∑ j : Fin r, (m j - k j) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) +
        (s - 1) * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l)) := rfl

/-- Explicit unfolding of `wordQZ`. -/
lemma wordQZ_def (r s : ℕ) (m n k : Fin r → ℕ) :
    wordQZ r s m n k =
      ∑ j : Fin r, ((m j - k j : ℕ) : ℤ) *
        (((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l : ℕ) : ℤ) +
          ((s : ℤ) - 1) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l : ℕ) : ℤ)) :=
  rfl

/-- Explicit unfolding of `wordP`. -/
lemma wordP_def (r : ℕ) (m k : Fin r → ℕ) :
    wordP r m k =
      ∑ j : Fin r, (m j - k j) * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l) := rfl

/-- Explicit unfolding of `wordA`. -/
lemma wordA_def (p q : R) (r s : ℕ) (n k : Fin r → ℕ) :
    wordA p q r s n k =
      ∏ j : Fin r, pqStepProd p q s ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) +
        (s - 1) * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l)) (k j) := rfl

/-- Explicit unfolding of `wordAZ`. -/
lemma wordAZ_def (p q : R) (r s : ℕ) (n k : Fin r → ℕ) :
    wordAZ p q r s n k =
      ∏ j : Fin r,
        let preY : ℤ := ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l : ℕ) : ℤ) +
          ((s : ℤ) - 1) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l : ℕ) : ℤ)
        if 0 ≤ preY then pqStepProd p q s preY.toNat (k j) else if k j = 0 then 1 else 0 := rfl

/-- Explicit unfolding of `wordBinom`. -/
lemma wordBinom_def (t : R) (r : ℕ) (m k : Fin r → ℕ) :
    wordBinom t r m k = ∏ j : Fin r, QAnalogue.qBinom t (m j) (k j) := rfl

/-- Explicit unfolding of `wordIndex`. -/
lemma wordIndex_def (r : ℕ) (m n : Fin r → ℕ) :
    wordIndex r m n =
      ∑ j : Fin r, m j * ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l := rfl
/-- Multi-index box
$(\mathbf{0}, \mathbf{m})_r = \{ \mathbf{k} \in \mathbb{N}^r \mid \forall j,\, k_j \le m_j \}$. -/
@[ext] structure WordBox (r : ℕ) (m : Fin r → ℕ) : Type where
  /-- Coordinate tuple $\mathbf{k} \in \mathbb{N}^r$. -/
  val : Fin r → ℕ
  /-- Coordinatewise upper bound $k_j \le m_j$. -/
  le : ∀ j : Fin r, val j ≤ m j

/-- Bijection between `WordBox r m` and dependent box `(j : Fin r) → Fin (m j + 1)`. -/
def wordBoxEquivFin (r : ℕ) (m : Fin r → ℕ) : WordBox r m ≃ ((j : Fin r) → Fin (m j + 1)) where
  toFun k j := ⟨k.1 j, Nat.lt_succ_of_le (k.2 j)⟩
  invFun k := ⟨fun j ↦ (k j).1, fun j ↦ Nat.lt_succ_iff.mp (k j).2⟩
  left_inv _ := WordBox.ext rfl
  right_inv _ := funext fun _ ↦ Fin.ext rfl

/-- Finite type instance for the multi-index box `WordBox r m`. -/
instance instFintypeWordBox (r : ℕ) (m : Fin r → ℕ) : Fintype (WordBox r m) :=
  Fintype.ofEquiv _ (wordBoxEquivFin r m).symm

/-- Decidable equality instance for `WordBox r m`. -/
instance instDecidableEqWordBox (r : ℕ) (m : Fin r → ℕ) : DecidableEq (WordBox r m) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) WordBox.ext_iff.symm

/-- Decomposition of `WordBox (r + 1) m` into `WordBox r (m ∘ castSucc) × Fin (m (last r) + 1)`. -/
def wordBoxSuccEquiv (r : ℕ) (m : Fin (r + 1) → ℕ) :
    (WordBox r (fun j ↦ m (Fin.castSucc j)) × Fin (m (Fin.last r) + 1)) ≃ WordBox (r + 1) m where
  toFun p := ⟨Fin.snoc p.1.1 p.2.1, fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using Nat.lt_succ_iff.mp p.2.2
    | cast j => simpa [Fin.snoc_castSucc] using p.1.2 j⟩
  invFun k := (⟨fun j ↦ k.1 (Fin.castSucc j), fun j ↦ k.2 (Fin.castSucc j)⟩,
    ⟨k.1 (Fin.last r), Nat.lt_succ_of_le (k.2 (Fin.last r))⟩)
  left_inv p := by ext j <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv k := WordBox.ext (Fin.snoc_init_self k.1)

@[simp] lemma wordQZ_of_pos {r s : ℕ} (hs : 1 ≤ s) (m n k : Fin r → ℕ) :
    wordQZ r s m n k = (wordQ r s m n k : ℤ) := by
  rw [wordQZ, wordQ, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by zify [hs]
@[simp] lemma wordAZ_of_pos (p q : R) {r s : ℕ} (hs : 1 ≤ s) (n k : Fin r → ℕ) :
    wordAZ p q r s n k = wordA p q r s n k := by
  rw [wordAZ, wordA]; refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only
  rw [show (((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l : ℕ) : ℤ) +
      ((s : ℤ) - 1) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l : ℕ) : ℤ)) =
      (((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) +
        (s - 1) * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l) : ℕ) : ℤ) by
    zify [hs], ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg _) h), Int.toNat_natCast]

/-- Equivalence between `wordAZ` and the product of generalized $(p, q)$-factorials
`pqGenFactorial p q` over units `p, q : Rˣ` for all $s \in \mathbb{N}$. -/
theorem wordAZ_eq_prod_pqGenFactorial (p q : Rˣ) (r s : ℕ) (n k : Fin r → ℕ) :
    wordAZ (p : R) (q : R) r s n k = ∏ j : Fin r, pqGenFactorial p q
      (((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l : ℕ) : ℤ) +
        ((s : ℤ) - 1) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l : ℕ) : ℤ))
      (1 - (s : ℤ)) (k j) := by
  by_cases hs : 1 ≤ s
  · rw [wordAZ_of_pos (p : R) (q : R) hs, wordA]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show (((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l : ℕ) : ℤ) +
        ((s : ℤ) - 1) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l : ℕ) : ℤ)) =
        (((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) +
          (s - 1) * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l) : ℕ) : ℤ) by
      zify [hs], pqGenFactorial_eq_pqStepProd]
  · obtain rfl : s = 0 := by omega
    let preY (j : Fin r) : ℤ :=
      ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l : ℕ) : ℤ) +
      ((0 : ℕ) - 1 : ℤ) * ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k l : ℕ) : ℤ)
    have hpre_step (i : ℕ) (hi : i + 1 < r) :
        preY ⟨i + 1, hi⟩ = preY ⟨i, by omega⟩ - (k ⟨i, by omega⟩ : ℤ) + (n ⟨i + 1, hi⟩ : ℤ) := by
      dsimp only [preY]
      rw [show Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ i + 1) = insert ⟨i + 1, hi⟩
          (Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ i)) by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega, Finset.sum_insert (by simp),
        show Finset.univ.filter (fun u : Fin r ↦ u.1 < i + 1) = insert ⟨i, by omega⟩
          (Finset.univ.filter (fun u : Fin r ↦ u.1 < i)) by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega, Finset.sum_insert (by simp)]; push_cast; ring
    have hnn : ∀ (j : Fin r), (∀ u : Fin r, u.1 < j.1 → (k u : ℤ) ≤ preY u) → 0 ≤ preY j
      | ⟨0, _⟩, _ => by
        dsimp only [preY]
        rw [show Finset.univ.filter (fun u : Fin r ↦ u.1 < 0) = ∅ by ext u; simp, Finset.sum_empty]
        omega
      | ⟨i + 1, hi⟩, hpref => by
        rw [hpre_step i hi]; have := hpref ⟨i, by omega⟩ (Nat.lt_succ_self i); omega
    by_cases hall : ∀ j : Fin r, (k j : ℤ) ≤ preY j
    · rw [wordAZ]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h0 : 0 ≤ preY j := hnn j (fun u _ ↦ hall u)
      change (if 0 ≤ preY j then pqStepProd (p : R) (q : R) 0 (preY j).toNat (k j)
          else if k j = 0 then 1 else 0) = pqGenFactorial p q (preY j) (1 - ((0 : ℕ) : ℤ)) (k j)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), ← pqGenFactorial_eq_pqStepProd p q 0,
        Int.toNat_of_nonneg h0]
    · push Not at hall; classical
      have hex : ∃ i : ℕ, ∃ hi : i < r, preY ⟨i, hi⟩ < (k ⟨i, hi⟩ : ℤ) :=
        let ⟨j, hj⟩ := hall; ⟨j.1, j.2, hj⟩
      rcases Nat.find_spec hex with ⟨hi0, hlt0⟩
      let j0 : Fin r := ⟨Nat.find hex, hi0⟩
      have h0j0 : 0 ≤ preY j0 := hnn j0 fun u hu ↦ by
        by_contra hnot; push Not at hnot; exact Nat.find_min hex hu ⟨u.2, hnot⟩
      have hnat_lt : (preY j0).toNat < k j0 :=
        Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0j0]; exact hlt0)
      have hrhs : (∏ j : Fin r, pqGenFactorial p q (preY j) (1 - ((0 : ℕ) : ℤ)) (k j)) = 0 :=
        Finset.prod_eq_zero (i := j0) (Finset.mem_univ j0) (by
          rw [← Int.toNat_of_nonneg h0j0, pqGenFactorial_eq_pqStepProd p q 0, pqStepProd_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hnat_lt))])
      rw [wordAZ, Finset.prod_eq_zero (i := j0) (Finset.mem_univ j0) (by
          change (if 0 ≤ preY j0 then pqStepProd (p : R) (q : R) 0 (preY j0).toNat (k j0)
            else if k j0 = 0 then 1 else 0) = 0
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0j0 h), pqStepProd_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hnat_lt))]), hrhs]

private lemma sum_filter_le_castSucc_val {r : ℕ} (n : Fin (r + 1) → ℕ) (j : Fin r) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ (Fin.castSucc j).1), n l =
      ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n (Fin.castSucc l) := by
  rw [Fin.val_castSucc, sum_filter_castSucc (fun u ↦ u ≤ j.1) (fun _ h ↦ lt_of_le_of_lt h j.2)]

private lemma sum_filter_lt_castSucc_snoc {r : ℕ} (k0 : Fin r → ℕ) (kr : ℕ) (j : Fin r) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 < (Fin.castSucc j).1),
        (Fin.snoc k0 kr : Fin (r + 1) → ℕ) l =
      ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), k0 l := by
  rw [Fin.val_castSucc]
  exact sum_filter_lt_snoc (fun x ↦ x) k0 kr j

lemma wordQ_succ (r s : ℕ) (m n : Fin (r + 1) → ℕ) (k0 : Fin r → ℕ) (kr : ℕ) :
    wordQ (r + 1) s m n (Fin.snoc k0 kr) =
      wordQ r s (fun j ↦ m (Fin.castSucc j)) (fun j ↦ n (Fin.castSucc j)) k0 +
        (m (Fin.last r) - kr) *
          (n (Fin.last r) + (∑ l : Fin r, n (Fin.castSucc l)) + (s - 1) * (∑ l : Fin r, k0 l)) := by
  rw [wordQ, Fin.sum_univ_castSucc, wordQ, Fin.snoc_last (α := fun _ ↦ ℕ), sum_filter_le_last,
    sum_filter_lt_last_snoc (fun x ↦ x)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
  rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), sum_filter_le_castSucc_val,
    sum_filter_lt_castSucc_snoc]
lemma wordQZ_succ (r s : ℕ) (m n : Fin (r + 1) → ℕ) (k0 : Fin r → ℕ) (kr : ℕ) :
    wordQZ (r + 1) s m n (Fin.snoc k0 kr) =
      wordQZ r s (fun j ↦ m (Fin.castSucc j)) (fun j ↦ n (Fin.castSucc j)) k0 +
        ((m (Fin.last r) - kr : ℕ) : ℤ) *
          (((n (Fin.last r) + ∑ l : Fin r, n (Fin.castSucc l) : ℕ) : ℤ) +
            ((s : ℤ) - 1) * ((∑ l : Fin r, k0 l : ℕ) : ℤ)) := by
  rw [wordQZ, Fin.sum_univ_castSucc, wordQZ, Fin.snoc_last (α := fun _ ↦ ℕ), sum_filter_le_last,
    sum_filter_lt_last_snoc (fun x ↦ x)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
  rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), sum_filter_le_castSucc_val,
    sum_filter_lt_castSucc_snoc]
lemma wordP_succ (r : ℕ) (m : Fin (r + 1) → ℕ) (k0 : Fin r → ℕ) (kr : ℕ) :
    wordP (r + 1) m (Fin.snoc k0 kr) =
      wordP r (fun j ↦ m (Fin.castSucc j)) k0 + (m (Fin.last r) - kr) * (∑ l : Fin r, k0 l) := by
  rw [wordP, Fin.sum_univ_castSucc, wordP]; refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.val_castSucc, sum_filter_lt_snoc (fun x ↦ x)])
    (by rw [Fin.snoc_last (α := fun _ ↦ ℕ), sum_filter_lt_last_snoc (fun x ↦ x)])
lemma wordA_succ (p q : R) (r s : ℕ) (n : Fin (r + 1) → ℕ) (k0 : Fin r → ℕ) (kr : ℕ) :
    wordA p q (r + 1) s n (Fin.snoc k0 kr) = wordA p q r s (fun j ↦ n (Fin.castSucc j)) k0 *
      pqStepProd p q s (n (Fin.last r) + (∑ l : Fin r, n (Fin.castSucc l)) +
        (s - 1) * (∑ l : Fin r, k0 l)) kr := by
  rw [wordA, Fin.prod_univ_castSucc, wordA, Fin.snoc_last (α := fun _ ↦ ℕ), sum_filter_le_last,
    sum_filter_lt_last_snoc (fun x ↦ x)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_) rfl
  rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), sum_filter_le_castSucc_val,
    sum_filter_lt_castSucc_snoc]
lemma wordAZ_succ_zero (p q : R) (r : ℕ) (n : Fin (r + 1) → ℕ) (k0 : Fin r → ℕ) (kr : ℕ) :
    wordAZ p q (r + 1) 0 n (Fin.snoc k0 kr) = wordAZ p q r 0 (fun j ↦ n (Fin.castSucc j)) k0 *
      (let preY : ℤ := ((n (Fin.last r) + ∑ l : Fin r, n (Fin.castSucc l) : ℕ) : ℤ) -
        ((∑ l : Fin r, k0 l : ℕ) : ℤ)
      if 0 ≤ preY then pqStepProd p q 0 preY.toNat kr else if kr = 0 then 1 else 0) := by
  rw [wordAZ, Fin.prod_univ_castSucc, wordAZ]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_) ?_
  · dsimp only
    rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), sum_filter_le_castSucc_val,
      sum_filter_lt_castSucc_snoc]
  · dsimp only
    rw [Fin.snoc_last (α := fun _ ↦ ℕ), sum_filter_le_last,
      sum_filter_lt_last_snoc (fun x ↦ x),
      show ((n (Fin.last r) + ∑ l : Fin r, n (Fin.castSucc l) : ℕ) : ℤ) +
        ((0 : ℕ) - 1 : ℤ) * ((∑ l : Fin r, k0 l : ℕ) : ℤ) =
        ((n (Fin.last r) + ∑ l : Fin r, n (Fin.castSucc l) : ℕ) : ℤ) -
          ((∑ l : Fin r, k0 l : ℕ) : ℤ) by ring]
lemma wordBinom_succ (t : R) (r : ℕ) (m : Fin (r + 1) → ℕ) (k0 : Fin r → ℕ) (kr : ℕ) :
    wordBinom t (r + 1) m (Fin.snoc k0 kr) =
      wordBinom t r (fun j ↦ m (Fin.castSucc j)) k0 * QAnalogue.qBinom t (m (Fin.last r)) kr := by
  rw [wordBinom, Fin.prod_univ_castSucc, wordBinom]; simp [Fin.snoc_castSucc, Fin.snoc_last]

@[simp] lemma wordQ_zero_k (r s : ℕ) (m n : Fin r → ℕ) : wordQ r s m n 0 = wordIndex r m n := by
  simp [wordQ, wordIndex]
@[simp] lemma wordQZ_zero_k (r s : ℕ) (m n : Fin r → ℕ) :
    wordQZ r s m n 0 = (wordIndex r m n : ℤ) := by simp [wordQZ, wordIndex]
@[simp] lemma wordP_zero_k (r : ℕ) (m : Fin r → ℕ) : wordP r m 0 = 0 := by simp [wordP]
@[simp] lemma wordA_zero_k (p q : R) (r s : ℕ) (n : Fin r → ℕ) : wordA p q r s n 0 = 1 := by
  simp [wordA]
@[simp] lemma wordAZ_zero_k (p q : R) (r s : ℕ) (n : Fin r → ℕ) : wordAZ p q r s n 0 = 1 := by
  rw [wordAZ]; exact Finset.prod_eq_one fun _ _ ↦ by dsimp only; simp
@[simp] lemma wordBinom_zero_k (t : R) (r : ℕ) (m : Fin r → ℕ) : wordBinom t r m 0 = 1 := by
  simp [wordBinom]

private lemma wordAZ_zero_eq_zero_of_lt (p q : R) {r : ℕ} {n k : Fin r → ℕ}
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
      dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnn h), pqStepProd_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)), mul_zero]

/-- Unit-word ($m = n = \mathbf{1}_r$) $q$-exponent for $(X Y)^r$,
valid for all $s \in \mathbb{N}$. -/
def unitWordQ (r s : ℕ) (k : Fin r → Fin 2) : ℕ :=
  ∑ j : Fin r, (1 - (k j).1) * ((j.1 + 1) +
    s * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1) -
      (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1))
/-- Unit-word ($m = n = \mathbf{1}_r$) step-product factor for $(X Y)^r$,
valid for all $s \in \mathbb{N}$. -/
noncomputable def unitWordA (p q : R) (r s : ℕ) (k : Fin r → Fin 2) : R :=
  ∏ j : Fin r, pqStepProd p q s ((j.1 + 1) +
    s * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1) -
      (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1)) (k j).1

/-- Explicit unfolding of `unitWordQ`. -/
lemma unitWordQ_def (r s : ℕ) (k : Fin r → Fin 2) :
    unitWordQ r s k =
      ∑ j : Fin r, (1 - (k j).1) * ((j.1 + 1) +
        s * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1) -
          (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1)) := rfl

/-- Explicit unfolding of `unitWordA`. -/
lemma unitWordA_def (p q : R) (r s : ℕ) (k : Fin r → Fin 2) :
    unitWordA p q r s k =
      ∏ j : Fin r, pqStepProd p q s ((j.1 + 1) +
        s * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1) -
          (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1)) (k j).1 := rfl

private lemma card_filter_lt_fin (r b : ℕ) (hb : b ≤ r) :
    (Finset.univ.filter (fun u : Fin r ↦ u.1 < b)).card = b := by
  rw [show Finset.univ.filter (fun u : Fin r ↦ u.1 < b) =
      (Finset.range b).attach.image (fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun hu ↦ ⟨u.1, hu, rfl⟩, fun ⟨_, ha, h⟩ ↦ by omega⟩,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]
private lemma sum_filter_le_ones (r : ℕ) (j : Fin r) :
    ∑ _l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), (1 : ℕ) = j.1 + 1 := by
  rw [Finset.sum_const, smul_eq_mul, mul_one, show Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1) =
    Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1 + 1) by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
    card_filter_lt_fin r (j.1 + 1) j.2]
private lemma sum_filter_lt_fin2_le (r : ℕ) (k : Fin r → Fin 2) (j : Fin r) :
    ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1 ≤ j.1 :=
  (Finset.sum_le_sum fun l _ ↦ Nat.lt_succ_iff.mp (k l).2).trans_eq <| by
    rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin r j.1 (le_of_lt j.2)]

lemma unitWordQ_eq_wordQ {r s : ℕ} (hs : 1 ≤ s) (k : Fin r → Fin 2) :
    unitWordQ r s k = wordQ r s (fun _ ↦ 1) (fun _ ↦ 1) (fun j ↦ (k j).1) := by
  rw [unitWordQ, wordQ]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_filter_le_ones]; congr 1; conv_lhs => rw [show s = (s - 1) + 1 by omega, add_mul, one_mul]
  omega
lemma unitWordQ_cast_eq_wordQZ (r s : ℕ) (k : Fin r → Fin 2) :
    (unitWordQ r s k : ℤ) = wordQZ r s (fun _ ↦ 1) (fun _ ↦ 1) (fun j ↦ (k j).1) := by
  rw [unitWordQ, wordQZ, Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle := sum_filter_lt_fin2_le r k j
  rw [sum_filter_le_ones, Nat.cast_mul]; congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
lemma unitWordA_eq_wordA (p q : R) {r s : ℕ} (hs : 1 ≤ s) (k : Fin r → Fin 2) :
    unitWordA p q r s k = wordA p q r s (fun _ ↦ 1) (fun j ↦ (k j).1) := by
  rw [unitWordA, wordA]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sum_filter_le_ones]; congr 1; conv_lhs => rw [show s = (s - 1) + 1 by omega, add_mul, one_mul]
  omega
lemma unitWordA_eq_wordAZ (p q : R) (r s : ℕ) (k : Fin r → Fin 2) :
    unitWordA p q r s k = wordAZ p q r s (fun _ ↦ 1) (fun j ↦ (k j).1) := by
  rw [unitWordA, wordAZ]; refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only
  have hle := sum_filter_lt_fin2_le r k j
  rw [sum_filter_le_ones, show (((j.1 + 1 : ℕ) : ℤ) + ((s : ℤ) - 1) *
      ((∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1 : ℕ) : ℤ)) =
      (((j.1 + 1) + s * (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1) -
        (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 < j.1), (k l).1) : ℕ) : ℤ) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg _) h), Int.toNat_natCast]
lemma unitWordQ_succ (r s : ℕ) (k0 : Fin r → Fin 2) (kr : Fin 2) :
    unitWordQ (r + 1) s (Fin.snoc k0 kr) = unitWordQ r s k0 +
      (1 - kr.1) * ((r + 1) + s * (∑ l : Fin r, (k0 l).1) - (∑ l : Fin r, (k0 l).1)) := by
  rw [unitWordQ, Fin.sum_univ_castSucc, unitWordQ]; refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [Fin.snoc_castSucc (α := fun _ ↦ Fin 2), Fin.val_castSucc, sum_filter_lt_snoc Fin.val])
    (by rw [Fin.snoc_last (α := fun _ ↦ Fin 2), sum_filter_lt_last_snoc Fin.val, Fin.val_last])
lemma unitWordA_succ (p q : R) (r s : ℕ) (k0 : Fin r → Fin 2) (kr : Fin 2) :
    unitWordA p q (r + 1) s (Fin.snoc k0 kr) = unitWordA p q r s k0 *
      pqStepProd p q s ((r + 1) + s * (∑ l : Fin r, (k0 l).1) - (∑ l : Fin r, (k0 l).1)) kr.1 := by
  rw [unitWordA, Fin.prod_univ_castSucc, unitWordA]; refine congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ ↦ by
      rw [Fin.snoc_castSucc (α := fun _ ↦ Fin 2), Fin.val_castSucc, sum_filter_lt_snoc Fin.val])
    (by rw [Fin.snoc_last (α := fun _ ↦ Fin 2), sum_filter_lt_last_snoc Fin.val, Fin.val_last])
end WordAuxiliaryFunctions

namespace IsPQGenWeylTriple
section WordNormalOrdering
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma normal_monomial_step {s : ℕ} {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (a b c d e : ℕ) :
    (Y ^ a * Z ^ b * X ^ c) * Z ^ d * X ^ e =
      p ^ (c * d) • (Y ^ a * Z ^ (d + b) * X ^ (c + e)) := by
  calc (Y ^ a * Z ^ b * X ^ c) * Z ^ d * X ^ e
      = Y ^ a * Z ^ b * (X ^ c * Z ^ d) * X ^ e := by simp only [mul_assoc]
    _ = p ^ (c * d) • (Y ^ a * (Z ^ b * Z ^ d) * (X ^ c * X ^ e)) := by
          rw [ht.X_pow_mul_Z_pow c d, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
    _ = _ := by rw [← pow_add Z, add_comm b d, ← pow_add X]

private lemma wordBoxSuccEquiv_val (r : ℕ) (m : Fin (r + 1) → ℕ)
    (k0 : WordBox r (fun j ↦ m (Fin.castSucc j))) (kr : Fin (m (Fin.last r) + 1)) :
    (wordBoxSuccEquiv r m (k0, kr)).1 = Fin.snoc k0.1 kr.1 := rfl

private lemma sum_wordBoxSuccEquiv (r : ℕ) (m : Fin (r + 1) → ℕ)
    (k0 : WordBox r (fun j ↦ m (Fin.castSucc j))) (kr : Fin (m (Fin.last r) + 1)) :
    ∑ j : Fin (r + 1), (wordBoxSuccEquiv r m (k0, kr)).1 j = (∑ j : Fin r, k0.1 j) + kr.1 := by
  rw [wordBoxSuccEquiv_val, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Normal ordered expansion of an alternating word `wordXY X Y r m n` for $s \ge 1$ over any
commutative ring `R`, without unit assumptions on `p` or `q`. -/
theorem wordXY_eq_sum_of_pos {s : ℕ} (hs : 1 ≤ s) {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = ∑ k : WordBox r m,
      (h ^ (∑ j : Fin r, k.1 j) * p ^ wordP r m k.1 * q ^ wordQ r s m n k.1 *
        wordBinom (p * q ^ (s - 1)) r m k.1 * wordA p q r s n k.1) •
          (Y ^ ((∑ j : Fin r, n j) + (s - 1) * (∑ j : Fin r, k.1 j)) *
            Z ^ (∑ j : Fin r, k.1 j) * X ^ ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))) := by
  induction r with
  | zero =>
    rw [wordXY_zero, Finset.sum_eq_single ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
      (fun _ _ hne ↦ absurd (WordBox.ext (funext fun j ↦ Fin.elim0 j)) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [wordP, wordQ, wordBinom, wordA]
  | succ r ih =>
    let m0 : Fin r → ℕ := fun j ↦ m (Fin.castSucc j)
    let n0 : Fin r → ℕ := fun j ↦ n (Fin.castSucc j)
    rw [wordXY_succ, ih m0 n0, Finset.mul_sum, ← (wordBoxSuccEquiv r m).sum_comp,
      Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k0 _ ↦ ?_
    have hk0_le : ∑ j : Fin r, k0.1 j ≤ ∑ j : Fin r, m0 j := Finset.sum_le_sum fun j _ ↦ k0.2 j
    rw [mul_smul_comm, show (X ^ m (Fin.last r) * Y ^ n (Fin.last r)) *
        (Y ^ ((∑ j : Fin r, n0 j) + (s - 1) * (∑ j : Fin r, k0.1 j)) *
          Z ^ (∑ j : Fin r, k0.1 j) * X ^ ((∑ j : Fin r, m0 j) - (∑ j : Fin r, k0.1 j))) =
        (X ^ m (Fin.last r) *
          Y ^ (n (Fin.last r) + ((∑ j : Fin r, n0 j) + (s - 1) * (∑ j : Fin r, k0.1 j)))) *
          Z ^ (∑ j : Fin r, k0.1 j) * X ^ ((∑ j : Fin r, m0 j) - (∑ j : Fin r, k0.1 j)) by
      rw [pow_add Y (n (Fin.last r))]; simp only [mul_assoc],
      ht.X_pow_mul_Y_pow_of_pos hs (m (Fin.last r)) _, Finset.sum_mul, Finset.sum_mul,
      Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun kr _ ↦ ?_
    have hkr : kr.1 ≤ m (Fin.last r) := Nat.lt_succ_iff.mp kr.2
    have hm_sum : ∑ j : Fin (r + 1), m j = (∑ j : Fin r, m0 j) + m (Fin.last r) :=
      Fin.sum_univ_castSucc m
    have hn_sum : ∑ j : Fin (r + 1), n j = (∑ j : Fin r, n0 j) + n (Fin.last r) :=
      Fin.sum_univ_castSucc n
    rw [smul_mul_assoc, smul_mul_assoc, smul_smul,
      ht.normal_monomial_step, smul_smul, sum_wordBoxSuccEquiv, wordBoxSuccEquiv_val,
      wordP_succ, wordQ_succ, wordBinom_succ, wordA_succ,
      show n (Fin.last r) + ((∑ j : Fin r, n0 j) + (s - 1) * (∑ j : Fin r, k0.1 j)) +
        (s - 1) * kr.1 = (∑ j : Fin (r + 1), n j) + (s - 1) * ((∑ j : Fin r, k0.1 j) + kr.1) by
        rw [hn_sum]; ring,
      show m (Fin.last r) - kr.1 + ((∑ j : Fin r, m0 j) - (∑ j : Fin r, k0.1 j)) =
        (∑ j : Fin (r + 1), m j) - ((∑ j : Fin r, k0.1 j) + kr.1) by rw [hm_sum]; omega]; congr 1
    rw [pow_add h, pow_add p, pow_add q,
      show (n (Fin.last r) + ((∑ j : Fin r, n0 j) + (s - 1) * (∑ j : Fin r, k0.1 j))) *
        (m (Fin.last r) - kr.1) = (m (Fin.last r) - kr.1) *
          (n (Fin.last r) + (∑ j : Fin r, n0 j) + (s - 1) * (∑ j : Fin r, k0.1 j)) by ring,
      show n (Fin.last r) + ((∑ j : Fin r, n0 j) + (s - 1) * (∑ j : Fin r, k0.1 j)) =
        n (Fin.last r) + (∑ j : Fin r, n0 j) + (s - 1) * (∑ j : Fin r, k0.1 j) by ring]; ring

private theorem wordXY_eq_sum_zero {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple 0 h p (q : R) X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = ∑ k : WordBox r m,
      (h ^ (∑ j : Fin r, k.1 j) * p ^ wordP r m k.1 * ((q ^ wordQZ r 0 m n k.1 : Rˣ) : R) *
        wordBinom (p * ((q⁻¹ : Rˣ) : R)) r m k.1 * wordAZ p (q : R) r 0 n k.1) •
          (Y ^ ((∑ j : Fin r, n j) - (∑ j : Fin r, k.1 j)) *
            Z ^ (∑ j : Fin r, k.1 j) * X ^ ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))) := by
  induction r with
  | zero =>
    rw [wordXY_zero, Finset.sum_eq_single ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
      (fun _ _ hne ↦ absurd (WordBox.ext (funext fun j ↦ Fin.elim0 j)) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [wordP, wordQZ, wordBinom, wordAZ]
  | succ r ih =>
    let m0 : Fin r → ℕ := fun j ↦ m (Fin.castSucc j)
    let n0 : Fin r → ℕ := fun j ↦ n (Fin.castSucc j)
    rw [wordXY_succ, ih m0 n0, Finset.mul_sum, ← (wordBoxSuccEquiv r m).sum_comp,
      Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k0 _ ↦ ?_
    have hk0_le : ∑ j : Fin r, k0.1 j ≤ ∑ j : Fin r, m0 j := Finset.sum_le_sum fun j _ ↦ k0.2 j
    rcases le_or_gt (∑ j : Fin r, k0.1 j) (∑ j : Fin r, n0 j) with hk0n0 | hk0n0_gt
    · rw [mul_smul_comm, show (X ^ m (Fin.last r) * Y ^ n (Fin.last r)) *
          (Y ^ ((∑ j : Fin r, n0 j) - (∑ j : Fin r, k0.1 j)) *
            Z ^ (∑ j : Fin r, k0.1 j) * X ^ ((∑ j : Fin r, m0 j) - (∑ j : Fin r, k0.1 j))) =
          (X ^ m (Fin.last r) *
            Y ^ (n (Fin.last r) + ((∑ j : Fin r, n0 j) - (∑ j : Fin r, k0.1 j)))) *
            Z ^ (∑ j : Fin r, k0.1 j) * X ^ ((∑ j : Fin r, m0 j) - (∑ j : Fin r, k0.1 j)) by
        rw [pow_add Y (n (Fin.last r))]; simp only [mul_assoc],
        ht.X_pow_mul_Y_pow_zero q (m (Fin.last r)) _, Finset.sum_mul, Finset.sum_mul,
        Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun kr _ ↦ ?_
      have hkr : kr.1 ≤ m (Fin.last r) := Nat.lt_succ_iff.mp kr.2
      have hm_sum : ∑ j : Fin (r + 1), m j = (∑ j : Fin r, m0 j) + m (Fin.last r) :=
        Fin.sum_univ_castSucc m
      have hn_sum : ∑ j : Fin (r + 1), n j = (∑ j : Fin r, n0 j) + n (Fin.last r) :=
        Fin.sum_univ_castSucc n
      have hpre_nn : 0 ≤ ((n (Fin.last r) + ∑ l : Fin r, n0 l : ℕ) : ℤ) -
          ((∑ l : Fin r, k0.1 l : ℕ) : ℤ) := by omega
      have hqpow : ((q ^ wordQZ r 0 m0 n0 k0.1 : Rˣ) : R) *
          (q : R) ^ ((n (Fin.last r) + ((∑ j : Fin r, n0 j) - (∑ j : Fin r, k0.1 j))) *
            (m (Fin.last r) - kr.1)) =
          ((q ^ wordQZ (r + 1) 0 m n (Fin.snoc k0.1 kr.1) : Rˣ) : R) := by
        rw [wordQZ_succ, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
        exact congrArg (fun e : ℤ ↦ ((q ^ e : Rˣ) : R)) (by zify [hk0n0]; ring)
      rw [smul_mul_assoc, smul_mul_assoc, smul_smul,
        ht.normal_monomial_step, smul_smul, sum_wordBoxSuccEquiv, wordBoxSuccEquiv_val,
        wordP_succ, wordBinom_succ, wordAZ_succ_zero,
        show n (Fin.last r) + ((∑ j : Fin r, n0 j) - (∑ j : Fin r, k0.1 j)) - kr.1 =
          (∑ j : Fin (r + 1), n j) - ((∑ j : Fin r, k0.1 j) + kr.1) by rw [hn_sum]; omega,
        show m (Fin.last r) - kr.1 + ((∑ j : Fin r, m0 j) - (∑ j : Fin r, k0.1 j)) =
          (∑ j : Fin (r + 1), m j) - ((∑ j : Fin r, k0.1 j) + kr.1) by rw [hm_sum]; omega]
      congr 1; dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpre_nn h),
        show (((n (Fin.last r) + ∑ l : Fin r, n0 l : ℕ) : ℤ) -
          ((∑ l : Fin r, k0.1 l : ℕ) : ℤ)).toNat =
          n (Fin.last r) + ((∑ j : Fin r, n0 j) - (∑ j : Fin r, k0.1 j)) by omega,
        pow_add h, pow_add p, ← hqpow]; ring
    · have hzero := wordAZ_zero_eq_zero_of_lt p (q : R) hk0n0_gt
      have hzero' (kr : Fin (m (Fin.last r) + 1)) :
          wordAZ p (q : R) (r + 1) 0 n (wordBoxSuccEquiv r m (k0, kr)).1 = 0 := by
        rw [wordBoxSuccEquiv_val, wordAZ_succ_zero, hzero, zero_mul]
      simp [hzero, hzero']

/-- Normal ordered expansion of an alternating word `wordXY X Y r m n` for all $s \in \mathbb{N}$
over a unit `q : Rˣ`. -/
theorem wordXY_eq_sum {s : ℕ} {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = ∑ k : WordBox r m,
      (h ^ (∑ j : Fin r, k.1 j) * p ^ wordP r m k.1 * ((q ^ wordQZ r s m n k.1 : Rˣ) : R) *
        wordBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) r m k.1 * wordAZ p (q : R) r s n k.1) •
          (Y ^ ((∑ j : Fin r, n j) + s * (∑ j : Fin r, k.1 j) - (∑ j : Fin r, k.1 j)) *
            Z ^ (∑ j : Fin r, k.1 j) * X ^ ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))) := by
  cases s with
  | zero =>
    have hq : ((q ^ ((0 : ℕ) - 1 : ℤ) : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) := by
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 from rfl, zpow_neg_one]
    simp only [Nat.zero_mul, Nat.add_zero, hq]; exact ht.wordXY_eq_sum_zero q r m n
  | succ s =>
    have hs : 1 ≤ s + 1 := Nat.succ_pos s
    rw [ht.wordXY_eq_sum_of_pos hs r m n]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((q ^ (((s + 1 : ℕ) : ℤ) - 1) : Rˣ) : R) = (q : R) ^ s by
        rw [show (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) by omega,
          zpow_natCast, Units.val_pow_eq_pow_val],
      show ((q ^ wordQZ r (s + 1) m n k.1 : Rˣ) : R) = (q : R) ^ wordQ r (s + 1) m n k.1 by
        rw [wordQZ_of_pos hs, zpow_natCast, Units.val_pow_eq_pow_val],
      wordAZ_of_pos (p : R) (q : R) hs, Nat.add_mul, one_mul, Nat.add_sub_cancel,
      ← Nat.add_assoc, Nat.add_sub_cancel]

/-- Coefficient $\mathscr{J}_{p, q, s}(\mathbf{m}, \mathbf{n}, k)$ of $h^k$ in the normal
ordered expansion of `wordXY` for $s \ge 1$. -/
noncomputable def wordCoeffJ (p q : R) (r s : ℕ) (m n : Fin r → ℕ) (k : ℕ) : R :=
  ∑ kv ∈ Finset.univ.filter (fun kv : WordBox r m ↦ ∑ j : Fin r, kv.1 j = k),
    p ^ wordP r m kv.1 * q ^ wordQ r s m n kv.1 *
      wordBinom (p * q ^ (s - 1)) r m kv.1 * wordA p q r s n kv.1

/-- All-$s$ $h$-degree coefficient $\mathscr{J}_{p, q, s}(\mathbf{m}, \mathbf{n}, k)$
over `q : Rˣ`. -/
noncomputable def wordCoeffJZ (p : R) (q : Rˣ) (r s : ℕ) (m n : Fin r → ℕ) (k : ℕ) : R :=
  ∑ kv ∈ Finset.univ.filter (fun kv : WordBox r m ↦ ∑ j : Fin r, kv.1 j = k),
    p ^ wordP r m kv.1 * ((q ^ wordQZ r s m n kv.1 : Rˣ) : R) *
      wordBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) r m kv.1 * wordAZ p (q : R) r s n kv.1

/-- Explicit unfolding of `wordCoeffJ`. -/
lemma wordCoeffJ_def (p q : R) (r s : ℕ) (m n : Fin r → ℕ) (k : ℕ) :
    wordCoeffJ p q r s m n k =
      ∑ kv ∈ Finset.univ.filter (fun kv : WordBox r m ↦ ∑ j : Fin r, kv.1 j = k),
        p ^ wordP r m kv.1 * q ^ wordQ r s m n kv.1 *
          wordBinom (p * q ^ (s - 1)) r m kv.1 * wordA p q r s n kv.1 := rfl

/-- Explicit unfolding of `wordCoeffJZ`. -/
lemma wordCoeffJZ_def (p : R) (q : Rˣ) (r s : ℕ) (m n : Fin r → ℕ) (k : ℕ) :
    wordCoeffJZ p q r s m n k =
      ∑ kv ∈ Finset.univ.filter (fun kv : WordBox r m ↦ ∑ j : Fin r, kv.1 j = k),
        p ^ wordP r m kv.1 * ((q ^ wordQZ r s m n kv.1 : Rˣ) : R) *
          wordBinom (p * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) r m kv.1 * wordAZ p (q : R) r s n kv.1 :=
  rfl

private lemma filter_wordBox_sum_eq_zero (r : ℕ) (m : Fin r → ℕ) :
    Finset.univ.filter (fun kv : WordBox r m ↦ ∑ j : Fin r, kv.1 j = 0) =
      {⟨0, fun j ↦ Nat.zero_le (m j)⟩} := by
  ext kv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    WordBox.ext_iff, funext_iff, Pi.zero_apply]
  exact ⟨fun hsum j ↦ Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j),
    fun hz ↦ Finset.sum_eq_zero fun j _ ↦ hz j⟩

lemma wordCoeffJ_zero (p q : R) (r s : ℕ) (m n : Fin r → ℕ) :
    wordCoeffJ p q r s m n 0 = q ^ wordIndex r m n := by
  rw [wordCoeffJ, filter_wordBox_sum_eq_zero, Finset.sum_singleton]; simp
lemma wordCoeffJZ_zero (p : R) (q : Rˣ) (r s : ℕ) (m n : Fin r → ℕ) :
    wordCoeffJZ p q r s m n 0 = (q : R) ^ wordIndex r m n := by
  rw [wordCoeffJZ, filter_wordBox_sum_eq_zero, Finset.sum_singleton]; simp [zpow_natCast]

/-- Normal ordered expansion of `wordXY X Y r m n` grouped by powers of $h$ for $s \ge 1$. -/
theorem wordXY_eq_sum_group {s : ℕ} (hs : 1 ≤ s) {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1),
      (h ^ k * wordCoeffJ p q r s m n k) •
        (Y ^ ((∑ j : Fin r, n j) + (s - 1) * k) * Z ^ k * X ^ ((∑ j : Fin r, m j) - k)) := by
  rw [ht.wordXY_eq_sum_of_pos hs r m n, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range ((∑ j : Fin r, m j) + 1)) (g := fun kv : WordBox r m ↦ ∑ j : Fin r, kv.1 j)
    (fun kv _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.sum_le_sum fun j _ ↦ kv.2 j)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [wordCoeffJ, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun kv hkv ↦ by rw [(Finset.mem_filter.mp hkv).2]; congr 1; ring

/-- Normal ordered expansion of `wordXY X Y r m n` grouped by powers of $h$ for all
$s \in \mathbb{N}$ over a unit `q : Rˣ`. -/
theorem wordXY_eq_sum_group_all {s : ℕ} {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = ∑ k ∈ Finset.range ((∑ j : Fin r, m j) + 1),
      (h ^ k * wordCoeffJZ p q r s m n k) •
        (Y ^ ((∑ j : Fin r, n j) + s * k - k) * Z ^ k * X ^ ((∑ j : Fin r, m j) - k)) := by
  rw [ht.wordXY_eq_sum q r m n, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range ((∑ j : Fin r, m j) + 1)) (g := fun kv : WordBox r m ↦ ∑ j : Fin r, kv.1 j)
    (fun kv _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.sum_le_sum fun j _ ↦ kv.2 j)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [wordCoeffJZ, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun kv hkv ↦ by rw [(Finset.mem_filter.mp hkv).2]; congr 1; ring

/-- First-order expansion of `wordXY X Y r m n` in $h$, separating the $k = 0$ leading term
$q^{\mathcal{I}(\omega)} Y^{|\mathbf{n}|} X^{|\mathbf{m}|}$ from the $k \ge 1$ terms. -/
theorem wordXY_expand {s : ℕ} {h p : R} (q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p (q : R) X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n =
      (q : R) ^ wordIndex r m n • (Y ^ (∑ j : Fin r, n j) * X ^ (∑ j : Fin r, m j)) +
      ∑ k ∈ Finset.Ico 1 ((∑ j : Fin r, m j) + 1), (h ^ k * wordCoeffJZ p q r s m n k) •
        (Y ^ ((∑ j : Fin r, n j) + s * k - k) * Z ^ k * X ^ ((∑ j : Fin r, m j) - k)) := by
  rw [ht.wordXY_eq_sum_group_all q r m n, Finset.sum_range_succ', ← Nat.Ico_zero_eq_range, add_comm]
  exact congrArg₂ (· + ·) (by simp [wordCoeffJZ_zero])
    (Finset.sum_Ico_add' (fun k ↦ (h ^ k * wordCoeffJZ p q r s m n k) •
      (Y ^ ((∑ j : Fin r, n j) + s * k - k) * Z ^ k * X ^ ((∑ j : Fin r, m j) - k)))
      0 (∑ j : Fin r, m j) 1)

/-- Normal ordered expansion of `wordXY X Y r m n` in the $(p, q)$-deformed shift algebra
($s = 1$). -/
theorem wordXY_shift {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple 1 h p q X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = ∑ k : WordBox r m,
      (h ^ (∑ j : Fin r, k.1 j) * p ^ wordP r m k.1 *
        q ^ (∑ j : Fin r,
          (m j - k.1 j) * ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) *
        wordBinom p r m k.1 *
        ∏ j : Fin r,
          (pqInt p q (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l)) ^ k.1 j) •
          (Y ^ (∑ j : Fin r, n j) * Z ^ (∑ j : Fin r, k.1 j) *
            X ^ ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))) := by
  rw [ht.wordXY_eq_sum_of_pos le_rfl r m n]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Nat.sub_self, zero_mul, add_zero, pow_zero, mul_one, wordQ, wordA,
      pqStepProd_one_param]

/-- Normal ordered sum formula for `wordXY X Y r m n` in the $q$-deformed shift algebra
($s = 1$, $p = 1$). -/
theorem wordXY_shift_p_one_sum {h q : R} {X Y : A}
    (ht : IsPQGenWeylTriple 1 h (1 : R) q X Y (1 : A)) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = ∑ k : WordBox r m,
      (h ^ (∑ j : Fin r, k.1 j) *
        q ^ (∑ j : Fin r,
          (m j - k.1 j) * ∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) *
        (∏ j : Fin r, (Nat.choose (m j) (k.1 j) : R)) *
        ∏ j : Fin r,
          (QAnalogue.qInt q (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l)) ^
            k.1 j) •
        (Y ^ (∑ j : Fin r, n j) * X ^ ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))) := by
  rw [ht.wordXY_shift]
  simp [wordBinom, QAnalogue.qBinom_one_left]

private lemma commute_linear_X {X : A} (a₁ b₁ a₂ b₂ : R) :
    Commute (a₁ • X + b₁ • (1 : A)) (a₂ • X + b₂ • (1 : A)) := by
  change (a₁ • X + b₁ • (1 : A)) * (a₂ • X + b₂ • (1 : A)) =
    (a₂ • X + b₂ • (1 : A)) * (a₁ • X + b₁ • (1 : A))
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul, mul_one]
  rw [mul_comm a₂ a₁, mul_comm b₂ b₁, mul_comm a₂ b₁, mul_comm b₂ a₁]; abel

/-- Factored product formula for `wordXY X Y r m n` in the $q$-deformed shift algebra
($s = 1$, $p = 1$). -/
theorem wordXY_shift_p_one {h q : R} {X Y : A}
    (ht : IsPQGenWeylTriple 1 h (1 : R) q X Y (1 : A)) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = Y ^ (∑ j : Fin r, n j) * (List.ofFn (fun j : Fin r ↦
      (q ^ (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l) • X +
        (h * QAnalogue.qInt q
          (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n l)) • (1 : A)) ^ m j)).prod := by
  induction r with
  | zero => simp [wordXY_zero]
  | succ r ih =>
    let m0 : Fin r → ℕ := fun j ↦ m (Fin.castSucc j)
    let n0 : Fin r → ℕ := fun j ↦ n (Fin.castSucc j)
    let g (N M : ℕ) : A := (q ^ N • X + (h * QAnalogue.qInt q N) • (1 : A)) ^ M
    let fLast : A := g (∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ (Fin.last r).1), n l)
      (m (Fin.last r))
    let l0 : List A := List.ofFn fun j : Fin r ↦
      g (∑ l ∈ Finset.univ.filter (fun u : Fin r ↦ u.1 ≤ j.1), n0 l) (m0 j)
    have hcomm : Commute fLast l0.prod := Commute.list_prod_right l0 fLast fun x hx ↦ by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨_, rfl⟩
      exact ((commute_linear_X (X := X) _ _ _ _).pow_left _).pow_right _
    have hle_last := sum_filter_le_last n
    have hofFn : (List.ofFn fun j : Fin (r + 1) ↦
        g (∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ j.1), n l) (m j)) =
        l0.concat fLast := by
      rw [List.ofFn_succ']; congr 1; refine congrArg List.ofFn (funext fun j ↦ ?_)
      simp only [g, m0, n0, Fin.val_castSucc,
        sum_filter_castSucc (fun u ↦ u ≤ j.1) (fun _ h ↦ lt_of_le_of_lt h j.2)]
    rw [wordXY_succ, ih m0 n0, mul_assoc (X ^ m (Fin.last r)) (Y ^ n (Fin.last r)),
      ← mul_assoc (Y ^ n (Fin.last r)), ← pow_add, ← mul_assoc (X ^ m (Fin.last r)),
      ht.X_pow_mul_Y_pow_shift_pow, pqInt_one_left, mul_assoc (Y ^ _), ← hle_last]
    change Y ^ (∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ (Fin.last r).1), n l) *
      (fLast * l0.prod) = Y ^ (∑ j : Fin (r + 1), n j) *
      (List.ofFn fun j : Fin (r + 1) ↦
        g (∑ l ∈ Finset.univ.filter (fun u : Fin (r + 1) ↦ u.1 ≤ j.1), n l) (m j)).prod
    rw [hofFn, hle_last, Fin.sum_univ_castSucc n, add_comm (∑ i : Fin r, n0 i), hcomm.eq,
      List.prod_concat]

/-- Normal ordering of `wordXY X Y r m n` in the $q$-plane ($h = 0$):
$\omega = q^{\mathcal{I}(\omega)} Y^{|\mathbf{n}|} X^{|\mathbf{m}|}$. -/
theorem wordXY_h_zero {s : ℕ} {p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s (0 : R) p q X Y Z) (r : ℕ) (m n : Fin r → ℕ) :
    wordXY X Y r m n = q ^ wordIndex r m n • (Y ^ (∑ j : Fin r, n j) * X ^ (∑ j : Fin r, m j)) := by
  induction r with
  | zero => simp [wordXY_zero, wordIndex]
  | succ r ih =>
    let m0 : Fin r → ℕ := fun j ↦ m (Fin.castSucc j)
    let n0 : Fin r → ℕ := fun j ↦ n (Fin.castSucc j)
    rw [wordXY_succ, ih m0 n0, mul_smul_comm,
      mul_assoc (X ^ m (Fin.last r)) (Y ^ n (Fin.last r)), ← mul_assoc (Y ^ n (Fin.last r)),
      ← pow_add, ← mul_assoc (X ^ m (Fin.last r)), ht.X_pow_mul_Y_pow_h_zero, smul_mul_assoc,
      smul_smul, mul_assoc (Y ^ _), ← pow_add X,
      show wordIndex (r + 1) m n =
          wordIndex r m0 n0 + (n (Fin.last r) + ∑ j : Fin r, n0 j) * m (Fin.last r) by
        rw [wordIndex, Fin.sum_univ_castSucc, wordIndex]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by
          rw [Fin.val_castSucc,
            sum_filter_castSucc (fun u ↦ u ≤ j.1) (fun _ h ↦ lt_of_le_of_lt h j.2)])
          (by rw [sum_filter_le_last, mul_comm (m (Fin.last r))]),
      Fin.sum_univ_castSucc n, add_comm (∑ i : Fin r, n0 i), Fin.sum_univ_castSucc m,
      add_comm (∑ i : Fin r, m0 i), pow_add q, mul_comm (q ^ wordIndex r m0 n0)]

/-- Normal ordered expansion of $(X Y)^r$ over $\{0, 1\}^r$ for all $s \in \mathbb{N}$ and
arbitrary `h, p, q : R`. -/
theorem mul_pow_eq_sum {s : ℕ} {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (r : ℕ) :
    (X * Y) ^ r = ∑ k : (Fin r → Fin 2),
      (h ^ (∑ j : Fin r, (k j).1) * p ^ wordP r (fun _ ↦ 1) (fun j ↦ (k j).1) *
        q ^ unitWordQ r s k * unitWordA p q r s k) •
          (Y ^ (r + s * (∑ j : Fin r, (k j).1) - (∑ j : Fin r, (k j).1)) *
            Z ^ (∑ j : Fin r, (k j).1) * X ^ (r - (∑ j : Fin r, (k j).1))) := by
  induction r with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single Fin.elim0
      (fun _ _ hne ↦ absurd (funext fun j ↦ Fin.elim0 j) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [wordP, unitWordQ, unitWordA]
  | succ r ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    let e : ((Fin r → Fin 2) × Fin 2) ≃ (Fin (r + 1) → Fin 2) :=
      { toFun := fun p' ↦ Fin.snoc p'.1 p'.2
        invFun := fun k ↦ (fun j ↦ k (Fin.castSucc j), k (Fin.last r))
        left_inv := fun ⟨k0, kr⟩ ↦ Prod.ext
          (funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin 2) kr k0 j)
          (Fin.snoc_last (α := fun _ ↦ Fin 2) kr k0)
        right_inv := Fin.snoc_init_self }
    rw [← e.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k0 _ ↦ ?_
    let S : ℕ := ∑ j : Fin r, (k0 j).1
    have hSle : S ≤ r :=
      (Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (k0 j).2).trans_eq (by simp)
    let E : ℕ := (r + 1) + s * S - S
    have hXZ : X * Z ^ S = p ^ S • (Z ^ S * X) := by
      simpa [pow_one, one_mul] using ht.X_pow_mul_Z_pow 1 S
    have hfn (b : Fin 2) : (fun j : Fin (r + 1) ↦ (e (k0, b) j).1) =
        Fin.snoc (fun j : Fin r ↦ (k0 j).1) b.1 := funext fun j ↦ by
      induction j using Fin.lastCases with
      | last =>
        exact (congrArg Fin.val (Fin.snoc_last (α := fun _ ↦ Fin 2) b k0)).trans
          (Fin.snoc_last (α := fun _ ↦ ℕ) b.1 (fun j ↦ (k0 j).1)).symm
      | cast i =>
        exact (congrArg Fin.val (Fin.snoc_castSucc (α := fun _ ↦ Fin 2) b k0 i)).trans
          (Fin.snoc_castSucc (α := fun _ ↦ ℕ) b.1 (fun j ↦ (k0 j).1) i).symm
    rw [mul_smul_comm, show (X * Y) * (Y ^ (r + s * S - S) * Z ^ S * X ^ (r - S)) =
          (X * Y ^ E) * Z ^ S * X ^ (r - S) by
        rw [mul_assoc X Y, ← mul_assoc Y, ← mul_assoc Y, ← pow_succ' Y,
          show r + s * S - S + 1 = E by omega]; simp only [mul_assoc],
      ht.X_mul_Y_pow E, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_add, smul_smul, smul_smul, Fin.sum_univ_two]; congr 1
    · rw [mul_assoc (Y ^ E) X (Z ^ S), hXZ, mul_smul_comm, smul_mul_assoc, smul_smul,
        mul_assoc (Y ^ E) (Z ^ S * X) (X ^ (r - S)), mul_assoc (Z ^ S) X (X ^ (r - S)),
        ← pow_succ' X (r - S), show r - S + 1 = r + 1 - S by omega, ← mul_assoc (Y ^ E) (Z ^ S),
        show ∑ j : Fin (r + 1), (e (k0, 0) j).1 = S by
          rw [hfn 0, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, S],
        show wordP (r + 1) (fun _ ↦ 1) (fun j ↦ (e (k0, 0) j).1) =
          wordP r (fun _ ↦ 1) (fun j ↦ (k0 j).1) + S by rw [hfn 0, wordP_succ]; simp [S],
        show unitWordQ (r + 1) s (e (k0, 0)) = unitWordQ r s k0 + E by
          change unitWordQ (r + 1) s (Fin.snoc k0 0) = _; rw [unitWordQ_succ]; simp [S, E],
        show unitWordA p q (r + 1) s (e (k0, 0)) = unitWordA p q r s k0 by
          change unitWordA p q (r + 1) s (Fin.snoc k0 0) = _; rw [unitWordA_succ]; simp,
        pow_add p, pow_add q]; congr 1; ring
    · rw [← pow_add Y s (E - 1), show s + (E - 1) = r + 1 + s * (S + 1) - (S + 1) by
          dsimp only [E]; rw [mul_add, mul_one]; omega,
        mul_assoc (Y ^ _) Z (Z ^ S), ← pow_succ' Z S,
        show ∑ j : Fin (r + 1), (e (k0, 1) j).1 = S + 1 by
          rw [hfn 1, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, S],
        show wordP (r + 1) (fun _ ↦ 1) (fun j ↦ (e (k0, 1) j).1) =
          wordP r (fun _ ↦ 1) (fun j ↦ (k0 j).1) by rw [hfn 1, wordP_succ]; simp,
        show unitWordQ (r + 1) s (e (k0, 1)) = unitWordQ r s k0 by
          change unitWordQ (r + 1) s (Fin.snoc k0 1) = _; rw [unitWordQ_succ]; simp,
        show unitWordA p q (r + 1) s (e (k0, 1)) = unitWordA p q r s k0 * pqInt p q E by
          change unitWordA p q (r + 1) s (Fin.snoc k0 1) = _; rw [unitWordA_succ]; simp [S, E],
        show r - S = r + 1 - (S + 1) by omega, pow_succ h]; congr 1; ring

/-- Normal ordered expansion of $(X Y)^r$ over $\{0, 1\}^r$ for $s \ge 1$ over any
commutative ring `R`. -/
theorem mul_pow_eq_sum_of_pos {s : ℕ} (hs : 1 ≤ s) {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (r : ℕ) :
    (X * Y) ^ r = ∑ k : (Fin r → Fin 2),
      (h ^ (∑ j : Fin r, (k j).1) * p ^ wordP r (fun _ ↦ 1) (fun j ↦ (k j).1) *
        q ^ wordQ r s (fun _ ↦ 1) (fun _ ↦ 1) (fun j ↦ (k j).1) *
        wordA p q r s (fun _ ↦ 1) (fun j ↦ (k j).1)) •
          (Y ^ (r + (s - 1) * (∑ j : Fin r, (k j).1)) *
            Z ^ (∑ j : Fin r, (k j).1) * X ^ (r - (∑ j : Fin r, (k j).1))) := by
  rw [ht.mul_pow_eq_sum r]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unitWordQ_eq_wordQ hs, unitWordA_eq_wordA p q hs,
    show r + s * (∑ j : Fin r, (k j).1) - (∑ j : Fin r, (k j).1) =
      r + (s - 1) * (∑ j : Fin r, (k j).1) by
      (conv_lhs => rw [show s = (s - 1) + 1 by omega, add_mul, one_mul]); omega]

/-- Normal ordered expansion of $(X Y)^r$ grouped by powers of $h$ for all $s \in \mathbb{N}$. -/
theorem mul_pow_eq_sum_group {s : ℕ} {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (r : ℕ) :
    (X * Y) ^ r = ∑ k ∈ Finset.range (r + 1), h ^ k •
      ((∑ kv ∈ Finset.univ.filter (fun kv : Fin r → Fin 2 ↦ ∑ j : Fin r, (kv j).1 = k),
        p ^ wordP r (fun _ ↦ 1) (fun j ↦ (kv j).1) * q ^ unitWordQ r s kv *
          unitWordA p q r s kv) • (Y ^ (r + s * k - k) * Z ^ k * X ^ (r - k))) := by
  rw [ht.mul_pow_eq_sum r, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (r + 1)) (g := fun kv : Fin r → Fin 2 ↦ ∑ j : Fin r, (kv j).1)
    (fun kv _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (kv j).2).trans_eq (by simp))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_smul, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun kv hkv ↦ by rw [(Finset.mem_filter.mp hkv).2]; congr 1; ring

end WordNormalOrdering
end IsPQGenWeylTriple

section InterleavedZWords
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Interleaved word $\mathrm{w}_{\mathbf{m}, \mathbf{n}, \mathbf{u}} =
Z_p^{u_{2r}} Y^{n_{r-1}} Z_p^{u_{2r-1}} X^{m_{r-1}} \cdots Z_p^{u_2} Y^{n_0} Z_p^{u_1}
X^{m_0} Z_p^{u_0}$ in $X, Y, Z_p$. -/
def wordXYZ (X Y Z : A) : (r : ℕ) → (Fin r → ℕ) → (Fin r → ℕ) → (Fin (2 * r + 1) → ℕ) → A
  | 0, _, _, u => Z ^ u 0
  | r + 1, m, n, u => (Z ^ u ⟨2 * r + 2, by omega⟩ * Y ^ n (Fin.last r) *
      Z ^ u ⟨2 * r + 1, by omega⟩ * X ^ m (Fin.last r)) *
      wordXYZ X Y Z r (fun j ↦ m (Fin.castSucc j))
        (fun j ↦ n (Fin.castSucc j)) (fun l ↦ u ⟨l.1, by omega⟩)

/-- Reduced word $\mathrm{w}^* = Y^{n_{r-1}} X^{m_{r-1}} \cdots Y^{n_0} X^{m_0}$. -/
def wordYX (X Y : A) : (r : ℕ) → (Fin r → ℕ) → (Fin r → ℕ) → A
  | 0, _, _ => 1
  | r + 1, m, n => (Y ^ n (Fin.last r) * X ^ m (Fin.last r)) *
      wordYX X Y r (fun j ↦ m (Fin.castSucc j)) (fun j ↦ n (Fin.castSucc j))

/-- Shifted $Y$-exponent vector $\mathbf{n}^* = (0, n_0, \ldots, n_{r-2})$ matching `wordYX`. -/
def shiftedWordN : (r : ℕ) → (Fin r → ℕ) → (Fin r → ℕ)
  | 0, _ => Fin.elim0
  | _ + 1, n => Fin.cons 0 (fun j ↦ n (Fin.castSucc j))

/-- Leftmost $Y$-exponent $n_{r - 1}$ (or $0$ when $r = 0$) factored out of `wordYX`. -/
def leadWordY : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r + 1, n => n (Fin.last r)

/-- Factorization of `wordYX` into a leading $Y$-power times an alternating `wordXY`. -/
lemma wordYX_eq_pow_mul_wordXY (X Y : A) (r : ℕ) (m n : Fin r → ℕ) :
    wordYX X Y r m n = Y ^ leadWordY r n * wordXY X Y r m (shiftedWordN r n) := by
  induction r with
  | zero => simp [wordYX, leadWordY, wordXY_zero]
  | succ r ih =>
    cases r with
    | zero => simp [wordYX, leadWordY, wordXY_succ, wordXY_zero, shiftedWordN]
    | succ r =>
      rw [wordYX, ih (fun j ↦ m (Fin.castSucc j)) (fun j ↦ n (Fin.castSucc j)),
        wordXY_succ X Y (r + 1) m (shiftedWordN (r + 2) n),
        show (fun j : Fin (r + 1) ↦ shiftedWordN (r + 2) n (Fin.castSucc j)) =
          shiftedWordN (r + 1) (fun j ↦ n (Fin.castSucc j)) by
          ext j; cases j using Fin.cases <;> rfl]
      simp only [leadWordY, shiftedWordN, Fin.last, mul_assoc]; rfl

lemma leadWordY_add_sum_shiftedWordN (r : ℕ) (n : Fin r → ℕ) :
    leadWordY r n + ∑ j : Fin r, shiftedWordN r n j = ∑ j : Fin r, n j := by
  cases r with
  | zero => simp [leadWordY]
  | succ r =>
    rw [leadWordY, shiftedWordN, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp [Fin.cons_zero, Fin.cons_succ, add_comm]

/-- Signed $p$-exponent $\mathscr{L}(\mathbf{m}, \mathbf{n}, \mathbf{u}) \in \mathbb{Z}$
accumulated when pulling all $Z_p$ factors of `wordXYZ` to the right. -/
def wordZExp (r : ℕ) (m n : Fin r → ℕ) (u : Fin (2 * r + 1) → ℕ) : ℤ :=
  ∑ ℓ ∈ (Finset.Icc 1 (2 * r)).attach,
    (u ⟨ℓ.1, by have := (Finset.mem_Icc.mp ℓ.2).2; omega⟩ : ℤ) *
      (((∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 + 1 ≤ ℓ.1 / 2), n j : ℕ) : ℤ) -
        ((∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 + 1 ≤ (ℓ.1 + 1) / 2), m j : ℕ) : ℤ))

private lemma wordZExp_succ (r : ℕ) (m n : Fin (r + 1) → ℕ) (u : Fin (2 * (r + 1) + 1) → ℕ) :
    wordZExp (r + 1) m n u =
      wordZExp r (fun j ↦ m (Fin.castSucc j)) (fun j ↦ n (Fin.castSucc j))
        (fun l ↦ u ⟨l.1, by omega⟩) +
      (u ⟨2 * r + 1, by omega⟩ : ℤ) * (((∑ j : Fin r, n (Fin.castSucc j) : ℕ) : ℤ) -
        ((m (Fin.last r) + ∑ j : Fin r, m (Fin.castSucc j) : ℕ) : ℤ)) +
      (u ⟨2 * r + 2, by omega⟩ : ℤ) *
        (((n (Fin.last r) + ∑ j : Fin r, n (Fin.castSucc j) : ℕ) : ℤ) -
        ((m (Fin.last r) + ∑ j : Fin r, m (Fin.castSucc j) : ℕ) : ℤ)) := by
  let f (s : ℕ) (ms ns : Fin s → ℕ) (us : Fin (2 * s + 1) → ℕ) (ℓ : ℕ) : ℤ :=
    (us ⟨ℓ % (2 * s + 1), Nat.mod_lt _ (by omega)⟩ : ℤ) *
      (((∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 + 1 ≤ ℓ / 2), ns j : ℕ) : ℤ) -
        ((∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 + 1 ≤ (ℓ + 1) / 2), ms j : ℕ) : ℤ))
  have hf (s : ℕ) (ms ns : Fin s → ℕ) (us : Fin (2 * s + 1) → ℕ) :
      wordZExp s ms ns us = ∑ ℓ ∈ Finset.Icc 1 (2 * s), f s ms ns us ℓ := by
    rw [wordZExp, ← Finset.sum_attach (Finset.Icc 1 (2 * s)) (f s ms ns us)]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      have hlt : ℓ.1 < 2 * s + 1 := by have := (Finset.mem_Icc.mp ℓ.2).2; omega
      dsimp only [f]; simp only [Nat.mod_eq_of_lt hlt]
  rw [hf, hf, show Finset.Icc 1 (2 * (r + 1)) =
      insert (2 * r + 2) (insert (2 * r + 1) (Finset.Icc 1 (2 * r))) by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hall (k : ℕ) (hk : r + 1 ≤ k) (g : Fin (r + 1) → ℕ) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ j.1 + 1 ≤ k), g j =
        g (Fin.last r) + ∑ j : Fin r, g (Fin.castSucc j) := by
    rw [show Finset.univ.filter (fun j : Fin (r + 1) ↦ j.1 + 1 ≤ k) = Finset.univ by
      ext j; simp; omega, Fin.sum_univ_castSucc, add_comm]
  rw [show ∑ ℓ ∈ Finset.Icc 1 (2 * r), f (r + 1) m n u ℓ =
      ∑ ℓ ∈ Finset.Icc 1 (2 * r), f r (fun j ↦ m (Fin.castSucc j)) (fun j ↦ n (Fin.castSucc j))
        (fun l ↦ u ⟨l.1, by omega⟩) ℓ from Finset.sum_congr rfl fun ℓ hℓ ↦ by
    have := (Finset.mem_Icc.mp hℓ).2; dsimp only [f]
    simp only [Nat.mod_eq_of_lt (by omega : ℓ < 2 * (r + 1) + 1),
      Nat.mod_eq_of_lt (by omega : ℓ < 2 * r + 1)]
    rw [sum_filter_castSucc (fun k ↦ k + 1 ≤ ℓ / 2) (fun _ h ↦ by omega),
      sum_filter_castSucc (fun k ↦ k + 1 ≤ (ℓ + 1) / 2) (fun _ h ↦ by omega)]]; dsimp only [f]
  simp only [Nat.mod_eq_of_lt (by omega : 2 * r + 2 < 2 * (r + 1) + 1),
    Nat.mod_eq_of_lt (by omega : 2 * r + 1 < 2 * (r + 1) + 1)]
  rw [hall _ (by omega) n, hall _ (by omega) m, hall _ (by omega) m,
    show ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ j.1 + 1 ≤ (2 * r + 1) / 2), n j =
      ∑ j : Fin r, n (Fin.castSucc j) by
      rw [show Finset.univ.filter (fun j : Fin (r + 1) ↦ j.1 + 1 ≤ (2 * r + 1) / 2) =
        Finset.univ.filter (fun j : Fin (r + 1) ↦ j.1 < (Fin.last r).1) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]; omega,
        sum_filter_lt_last]]; ring

namespace IsPQGenWeylTriple

private lemma Z_pow_mul_X_pow_unit {s : ℕ} {h q : R} (p : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h (p : R) q X Y Z) (a b : ℕ) :
    Z ^ a * X ^ b = ((p ^ (-(a * b : ℤ)) : Rˣ) : R) • (X ^ b * Z ^ a) := by
  have hmul := congrArg (((p ^ (-(a * b : ℤ)) : Rˣ) : R) • ·) (ht.X_pow_mul_Z_pow b a)
  rw [smul_smul, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add,
    show -(a * b : ℤ) + ((b * a : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, Units.val_one,
    one_smul] at hmul; exact hmul.symm

private lemma Z_pow_mul_wordYX {s : ℕ} {h q : R} (p : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h (p : R) q X Y Z) (a r : ℕ) (m n : Fin r → ℕ) :
    Z ^ a * wordYX X Y r m n =
      ((p ^ ((a : ℤ) * (((∑ j : Fin r, n j : ℕ) : ℤ) -
        ((∑ j : Fin r, m j : ℕ) : ℤ))) : Rˣ) : R) • (wordYX X Y r m n * Z ^ a) := by
  induction r with
  | zero => simp [wordYX]
  | succ r ih =>
    let m0 : Fin r → ℕ := fun j ↦ m (Fin.castSucc j)
    let n0 : Fin r → ℕ := fun j ↦ n (Fin.castSucc j)
    conv_lhs => rw [wordYX]
    rw [← mul_assoc, ← mul_assoc, ht.Z_pow_mul_Y_pow, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (Y ^ _), ht.Z_pow_mul_X_pow_unit p, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_assoc (Y ^ _), mul_assoc _ (Z ^ a), ih m0 n0, mul_smul_comm, mul_smul_comm, smul_smul,
      show Y ^ n (Fin.last r) * (X ^ m (Fin.last r) * (wordYX X Y r m0 n0 * Z ^ a)) =
        wordYX X Y (r + 1) m n * Z ^ a by rw [wordYX]; simp only [mul_assoc]; rfl]; congr 1
    simp only [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
    exact congrArg (fun e : ℤ ↦ ((p ^ e : Rˣ) : R)) (by
      rw [Fin.sum_univ_castSucc n, Fin.sum_univ_castSucc m]; push_cast; ring)

/-- Reduction of `wordXYZ` by pulling all $Z_p$ factors to the right over unit `p : Rˣ`:
$\mathrm{w}_{\mathbf{m}, \mathbf{n}, \mathbf{u}} =
p^{\mathscr{L}(\mathbf{m}, \mathbf{n}, \mathbf{u})}
\mathrm{w}^*_{\mathbf{m}, \mathbf{n}, \mathbf{u}} Z_p^{|\mathbf{u}|}$. -/
theorem wordXYZ_eq_mul_wordYX {s : ℕ} {h q : R} (p : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h (p : R) q X Y Z)
    (r : ℕ) (m n : Fin r → ℕ) (u : Fin (2 * r + 1) → ℕ) :
    wordXYZ X Y Z r m n u =
      ((p ^ wordZExp r m n u : Rˣ) : R) •
        (wordYX X Y r m n * Z ^ (∑ i : Fin (2 * r + 1), u i)) := by
  induction r with
  | zero => simp [wordXYZ, wordYX, wordZExp]
  | succ r ih =>
    let m0 : Fin r → ℕ := fun j ↦ m (Fin.castSucc j)
    let n0 : Fin r → ℕ := fun j ↦ n (Fin.castSucc j)
    let u0 : Fin (2 * r + 1) → ℕ := fun l ↦ u ⟨l.1, by omega⟩
    have hu_sum : u ⟨2 * r + 2, by omega⟩ + u ⟨2 * r + 1, by omega⟩ + ∑ i : Fin (2 * r + 1), u0 i =
        ∑ i : Fin (2 * (r + 1) + 1), u i := by
      have : ∑ i : Fin (2 * (r + 1) + 1), u i =
          (∑ i : Fin (2 * r + 2), u (Fin.castSucc i)) + u ⟨2 * r + 2, by omega⟩ :=
        Fin.sum_univ_castSucc u
      have : ∑ i : Fin (2 * r + 2), u (Fin.castSucc i) =
          (∑ i : Fin (2 * r + 1), u0 i) + u ⟨2 * r + 1, by omega⟩ :=
        Fin.sum_univ_castSucc (fun i : Fin (2 * r + 2) ↦ u (Fin.castSucc i))
      omega
    rw [wordXYZ, ih m0 n0 u0, mul_smul_comm]
    rw [show (Z ^ u ⟨2 * r + 2, by omega⟩ * Y ^ n (Fin.last r) *
          Z ^ u ⟨2 * r + 1, by omega⟩ * X ^ m (Fin.last r)) *
          (wordYX X Y r m0 n0 * Z ^ (∑ i : Fin (2 * r + 1), u0 i)) =
        Z ^ u ⟨2 * r + 2, by omega⟩ * Y ^ n (Fin.last r) *
          (Z ^ u ⟨2 * r + 1, by omega⟩ * X ^ m (Fin.last r)) *
          wordYX X Y r m0 n0 * Z ^ (∑ i : Fin (2 * r + 1), u0 i) by simp only [mul_assoc],
      ht.Z_pow_mul_X_pow_unit p, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul,
      show Z ^ u ⟨2 * r + 2, by omega⟩ * Y ^ n (Fin.last r) *
          (X ^ m (Fin.last r) * Z ^ u ⟨2 * r + 1, by omega⟩) * wordYX X Y r m0 n0 =
        Z ^ u ⟨2 * r + 2, by omega⟩ * Y ^ n (Fin.last r) * X ^ m (Fin.last r) *
          (Z ^ u ⟨2 * r + 1, by omega⟩ * wordYX X Y r m0 n0) by simp only [mul_assoc],
      ht.Z_pow_mul_wordYX p, mul_smul_comm, smul_mul_assoc, smul_smul,
      show Z ^ u ⟨2 * r + 2, by omega⟩ * Y ^ n (Fin.last r) * X ^ m (Fin.last r) *
          (wordYX X Y r m0 n0 * Z ^ u ⟨2 * r + 1, by omega⟩) =
        (Z ^ u ⟨2 * r + 2, by omega⟩ * wordYX X Y (r + 1) m n) * Z ^ u ⟨2 * r + 1, by omega⟩ by
        rw [wordYX]; simp only [mul_assoc]; rfl,
      ht.Z_pow_mul_wordYX p, smul_mul_assoc, smul_mul_assoc, smul_smul,
      mul_assoc (wordYX X Y (r + 1) m n), ← pow_add Z,
      mul_assoc (wordYX X Y (r + 1) m n), ← pow_add Z, hu_sum]; congr 1
    simp only [← Units.val_mul, ← zpow_add]
    exact congrArg (fun e : ℤ ↦ ((p ^ e : Rˣ) : R)) (by
      rw [wordZExp_succ, Fin.sum_univ_castSucc n, Fin.sum_univ_castSucc m]; push_cast; ring)

private lemma wordXYZ_monomial_step {s : ℕ} {h q : R} (p : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h (p : R) q X Y Z) (a b c d e : ℕ) :
    Y ^ a * (Y ^ b * Z ^ c * X ^ d) * Z ^ e =
      ((p : R) ^ (d * e)) • (Y ^ (a + b) * Z ^ (e + c) * X ^ d) := by
  calc Y ^ a * (Y ^ b * Z ^ c * X ^ d) * Z ^ e
      = (Y ^ a * Y ^ b) * Z ^ c * (X ^ d * Z ^ e) := by simp only [mul_assoc]
    _ = ((p : R) ^ (d * e)) • (Y ^ (a + b) * (Z ^ c * Z ^ e) * X ^ d) := by
          rw [ht.X_pow_mul_Z_pow d e, ← pow_add Y, mul_smul_comm]; simp only [mul_assoc]
    _ = _ := by rw [← pow_add Z, add_comm c e]

private lemma zpow_p_combine (p : Rˣ) (a b c : ℕ) (L : ℤ) :
    ((p ^ L : Rˣ) : R) * (p : R) ^ a * (p : R) ^ (b * c) =
      ((p ^ ((a : ℤ) + (c : ℤ) * (b : ℤ) + L) : Rˣ) : R) := by
  simp only [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add]
  exact congrArg (fun e : ℤ ↦ ((p ^ e : Rˣ) : R)) (by push_cast; ring)

/-- Normal ordered expansion of the $Z_p$-interleaved word `wordXYZ X Y Z r m n u` for all
$s \in \mathbb{N}$ over units `p, q : Rˣ`. -/
theorem wordXYZ_eq_sum {s : ℕ} {h : R} (p q : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h (p : R) (q : R) X Y Z)
    (r : ℕ) (m n : Fin r → ℕ) (u : Fin (2 * r + 1) → ℕ) :
    wordXYZ X Y Z r m n u = ∑ k : WordBox r m,
      (h ^ (∑ j : Fin r, k.1 j) *
        ((p ^ ((wordP r m k.1 : ℤ) + ((∑ i : Fin (2 * r + 1), u i : ℕ) : ℤ) *
          (((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j) : ℕ) : ℤ) +
          wordZExp r m n u) : Rˣ) : R) *
        ((q ^ wordQZ r s m (shiftedWordN r n) k.1 : Rˣ) : R) *
        wordBinom ((p : R) * ((q ^ ((s : ℤ) - 1) : Rˣ) : R)) r m k.1 *
        wordAZ (p : R) (q : R) r s (shiftedWordN r n) k.1) •
          (Y ^ ((∑ j : Fin r, n j) + s * (∑ j : Fin r, k.1 j) - (∑ j : Fin r, k.1 j)) *
            Z ^ ((∑ i : Fin (2 * r + 1), u i) + (∑ j : Fin r, k.1 j)) *
            X ^ ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))) := by
  rw [ht.wordXYZ_eq_mul_wordYX p, wordYX_eq_pow_mul_wordXY,
    ht.wordXY_eq_sum q r m (shiftedWordN r n), Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, ht.wordXYZ_monomial_step p, smul_smul]
  have hYsum := leadWordY_add_sum_shiftedWordN r n
  by_cases hle : ∑ j : Fin r, k.1 j ≤ (∑ j : Fin r, shiftedWordN r n j) + s * (∑ j : Fin r, k.1 j)
  · rw [show leadWordY r n + ((∑ j : Fin r, shiftedWordN r n j) + s * (∑ j : Fin r, k.1 j) -
        (∑ j : Fin r, k.1 j)) =
      (∑ j : Fin r, n j) + s * (∑ j : Fin r, k.1 j) - (∑ j : Fin r, k.1 j) by omega]; congr 1
    rw [← zpow_p_combine p (wordP r m k.1) ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))
      (∑ i : Fin (2 * r + 1), u i) (wordZExp r m n u)]; ring
  · have hs0 : s = 0 := by
      by_contra hne
      have := Nat.le_mul_of_pos_left (∑ j : Fin r, k.1 j) (Nat.one_le_iff_ne_zero.mpr hne); omega
    subst hs0; rw [wordAZ_zero_eq_zero_of_lt (p : R) (q : R) (by omega)]; simp

/-- Normal ordered expansion of the $Z_p$-interleaved word `wordXYZ X Y Z r m n u` for
$s \ge 1$ over unit `p : Rˣ` and arbitrary `q : R`. -/
theorem wordXYZ_eq_sum_of_pos {s : ℕ} (hs : 1 ≤ s) {h q : R} (p : Rˣ) {X Y Z : A}
    (ht : IsPQGenWeylTriple s h (p : R) q X Y Z)
    (r : ℕ) (m n : Fin r → ℕ) (u : Fin (2 * r + 1) → ℕ) :
    wordXYZ X Y Z r m n u = ∑ k : WordBox r m,
      (h ^ (∑ j : Fin r, k.1 j) *
        ((p ^ ((wordP r m k.1 : ℤ) + ((∑ i : Fin (2 * r + 1), u i : ℕ) : ℤ) *
          (((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j) : ℕ) : ℤ) +
          wordZExp r m n u) : Rˣ) : R) *
        q ^ wordQ r s m (shiftedWordN r n) k.1 * wordBinom ((p : R) * q ^ (s - 1)) r m k.1 *
        wordA (p : R) q r s (shiftedWordN r n) k.1) •
          (Y ^ ((∑ j : Fin r, n j) + (s - 1) * (∑ j : Fin r, k.1 j)) *
            Z ^ ((∑ i : Fin (2 * r + 1), u i) + (∑ j : Fin r, k.1 j)) *
            X ^ ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))) := by
  rw [ht.wordXYZ_eq_mul_wordYX p, wordYX_eq_pow_mul_wordXY,
    ht.wordXY_eq_sum_of_pos hs r m (shiftedWordN r n), Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, ht.wordXYZ_monomial_step p, smul_smul,
    ← add_assoc, leadWordY_add_sum_shiftedWordN]; congr 1
  rw [← zpow_p_combine p (wordP r m k.1) ((∑ j : Fin r, m j) - (∑ j : Fin r, k.1 j))
    (∑ i : Fin (2 * r + 1), u i) (wordZExp r m n u)]; ring

end IsPQGenWeylTriple
end InterleavedZWords

section Prop35Counterexample

private lemma bivXOp_mul_bivZOp_zero {R : Type*} [CommRing R] (q h : R) :
    bivXOp (0 : R) q h * bivZOp (0 : R) = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  induction f using MvPolynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    simp only [mul_apply_eq_comp, map_add, LinearMap.zero_apply] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂, add_zero]
  | monomial e c =>
    have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
      ext i; fin_cases i <;> simp
    rw [he, mul_apply_eq_comp, bivZOp_monomial, LinearMap.zero_apply]
    cases h0 : e 0 with
    | zero => rw [pow_zero, mul_one, bivXOp_monomial_zero]
    | succ k => rw [zero_pow (Nat.succ_ne_zero k), mul_zero, MvPolynomial.monomial_zero, map_zero]

/-- Bivariate polynomial operator counterexample showing that even under the `v3` condition
$p^s = 1$, pulling $Z_p$ factors to the right in $Z_p$-interleaved words still requires $p$ to
be a unit: at $s = 0, p = 0, q = 1, h = 1$, $(0 : \mathbb{Q})^0 = 1$ holds and
`IsPQGenWeylTriple 0 1 0 1 (bivXOp 0 1 1) (bivYOp ℚ) (bivZOp 0)` holds, yet `¬ IsUnit (0 : ℚ)`,
$Z_0 X \neq 0$ while $X Z_0 = 0$, and for $r = 1, \mathbf{m} = (2), \mathbf{n} = (1),
\mathbf{u} = (0, 1, 0)$ (with $\mathscr{L} = -2 < 0$), `wordXYZ` sends $x_0^2$ to $x_0 x_1^3 \neq 0$
whereas `wordYX * Z_0 = 0` (so `wordXYZ ≠ c • (wordYX * Z_0)` for every scalar $c \in \mathbb{Q}$).
-/
theorem counterexample_prop35_p_zero :
    (0 : ℚ) ^ 0 = 1 ∧
      ¬ IsUnit (0 : ℚ) ∧
      IsPQGenWeylTriple 0 (1 : ℚ) (0 : ℚ) (1 : ℚ)
        (bivXOp (0 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (0 : ℚ)) ∧
      bivZOp (0 : ℚ) * bivXOp (0 : ℚ) 1 1 ≠ 0 ∧
      bivXOp (0 : ℚ) 1 1 * bivZOp (0 : ℚ) = 0 ∧
      wordZExp 1 ![2] ![1] ![0, 1, 0] = -2 ∧
      wordYX (bivXOp (0 : ℚ) 1 1) (bivYOp ℚ) 1 ![2] ![1] *
        bivZOp (0 : ℚ) ^ (∑ i : Fin 3, (![0, 1, 0] : Fin 3 → ℕ) i) = 0 ∧
      ((wordXYZ (bivXOp (0 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (0 : ℚ)) 1 ![2] ![1] ![0, 1, 0])
        (MvPolynomial.X 0 ^ 2)).coeff (Finsupp.single 0 1 + Finsupp.single 1 3) = 1 ∧
      ∀ c : ℚ,
        wordXYZ (bivXOp (0 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (0 : ℚ)) 1 ![2] ![1] ![0, 1, 0] ≠
          c • (wordYX (bivXOp (0 : ℚ) 1 1) (bivYOp ℚ) 1 ![2] ![1] *
            bivZOp (0 : ℚ) ^ (∑ i : Fin 3, (![0, 1, 0] : Fin 3 → ℕ) i)) := by
  have hht := isPQGenWeylTriple_bivOp (0 : ℚ) 1 1
  have hXZ : bivXOp (0 : ℚ) 1 1 * bivZOp (0 : ℚ) = 0 := bivXOp_mul_bivZOp_zero 1 1
  have hZX : bivZOp (0 : ℚ) * bivXOp (0 : ℚ) 1 1 ≠ 0 := by
    intro h0
    have hv := congrArg (fun F : Module.End ℚ (MvPolynomial (Fin 2) ℚ) ↦
      (F (MvPolynomial.monomial (Finsupp.single 0 (0 + 1) + Finsupp.single 1 0) 1)).coeff
        (Finsupp.single 0 0 + Finsupp.single 1 2)) h0
    rw [mul_apply_eq_comp, bivXOp_monomial_succ, bivZOp_monomial, pqInt_one,
      MvPolynomial.coeff_monomial, ite_eq_left rfl, LinearMap.zero_apply,
      AddMonoidAlgebra.coeff_zero] at hv
    norm_num at hv
  have hL : wordZExp 1 ![2] ![1] ![0, 1, 0] = -2 := by
    rw [wordZExp_succ, wordZExp]; simp
  have hYXZ : wordYX (bivXOp (0 : ℚ) 1 1) (bivYOp ℚ) 1 ![2] ![1] *
      bivZOp (0 : ℚ) ^ (∑ i : Fin 3, (![0, 1, 0] : Fin 3 → ℕ) i) = 0 := by
    have hsum : ∑ i : Fin 3, (![0, 1, 0] : Fin 3 → ℕ) i = 1 := by decide
    have h1 : (![1] : Fin 1 → ℕ) (Fin.last 0) = 1 := rfl
    have h2 : (![2] : Fin 1 → ℕ) (Fin.last 0) = 2 := rfl
    rw [hsum, pow_one, wordYX, wordYX, mul_one, h1, h2, pow_one, sq, mul_assoc, mul_assoc, hXZ,
      mul_zero, mul_zero]
  have hv_eq : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 =
      MvPolynomial.monomial (Finsupp.single 0 (1 + 1) + Finsupp.single 1 0) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_pow]
  have hw_coeff :
      ((wordXYZ (bivXOp (0 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (0 : ℚ)) 1 ![2] ![1] ![0, 1, 0])
        (MvPolynomial.X 0 ^ 2)).coeff (Finsupp.single 0 1 + Finsupp.single 1 3) = 1 := by
    rw [show wordXYZ (bivXOp (0 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (0 : ℚ)) 1 ![2] ![1] ![0, 1, 0] =
        bivYOp ℚ * bivZOp (0 : ℚ) * (bivXOp (0 : ℚ) 1 1 ^ 2) by simp [wordXYZ, mul_assoc],
      hv_eq, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, bivXOp_pow_monomial,
      ite_eq_left (by decide : 2 ≤ 1 + 1), Nat.sub_self, pqStepProd_zero, ite_eq_left (le_refl 2),
      Finset.prod_range_succ, Finset.prod_range_one, pqInt_two, pqInt_one, bivZOp_monomial,
      bivYOp_monomial, MvPolynomial.coeff_monomial, ite_eq_left (by simp)]
    norm_num
  refine ⟨pow_zero 0, not_isUnit_zero, hht, hZX, hXZ, hL, hYXZ, hw_coeff, fun c heq ↦ ?_⟩
  rw [hYXZ, smul_zero] at heq
  have hc := congrArg (fun F : Module.End ℚ (MvPolynomial (Fin 2) ℚ) ↦
    (F (MvPolynomial.X 0 ^ 2)).coeff (Finsupp.single 0 1 + Finsupp.single 1 3)) heq
  rw [hw_coeff, LinearMap.zero_apply, AddMonoidAlgebra.coeff_zero] at hc; norm_num at hc

/-- Counterexample in `isPQGenWeylTriple_bivOp (-1) 1 1` over `ℚ` ($s = 0, p = -1, q = 1, h = 1$,
where both $(-1)^0 = 1$ and `IsUnit (-1 : ℚ)` hold) showing that:
(i) evaluating $\mathcal{Q}_{r\mid s}^*$ and $\mathcal{A}_{r\mid s; p, q}^*$ at unshifted
$\mathbf{n}$ rather than `shiftedWordN r n` fails for $r = 1, \mathbf{m} = (1), \mathbf{n} = (1),
\mathbf{u} = (0, 0, 1)$; and
(ii) writing $|\mathbf{u}|(|\mathbf{m}| - k_0)$ rather than $|\mathbf{u}|(|\mathbf{m}| -
|\mathbf{k}|)$ fails for $r = 2, \mathbf{m} = (1, 1), \mathbf{n} = (1, 0),
\mathbf{u} = (0, 0, 0, 0, 1)$. -/
theorem counterexample_prop35_unshifted_n :
    (-1 : ℚ) ^ 0 = 1 ∧
      IsUnit (-1 : ℚ) ∧
      IsPQGenWeylTriple 0 (1 : ℚ) (-1 : ℚ) (1 : ℚ)
        (bivXOp (-1 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (-1 : ℚ)) ∧
      let pu : ℚˣ := ⟨-1, -1, by norm_num, by norm_num⟩
      (wordXYZ (bivXOp (-1 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (-1 : ℚ)) 1 ![1] ![1] ![0, 0, 1] ≠
        ∑ k : WordBox 1 ![1],
          ((1 : ℚ) ^ (∑ j : Fin 1, k.1 j) *
            ((pu ^ ((wordP 1 ![1] k.1 : ℤ) +
              ((∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℕ) i : ℕ) : ℤ) *
                (((∑ j : Fin 1, (![1] : Fin 1 → ℕ) j) - (∑ j : Fin 1, k.1 j) : ℕ) : ℤ) +
              wordZExp 1 ![1] ![1] ![0, 0, 1]) : ℚˣ) : ℚ) *
            (1 : ℚ) ^ (∑ j : Fin 1, (1 - k.1 j) *
              ((∑ l ∈ Finset.univ.filter (fun u : Fin 1 ↦ u.1 ≤ j.1),
                (![1] : Fin 1 → ℕ) l) : ℕ)) *
            wordBinom ((-1 : ℚ) * (1 : ℚ)) 1 ![1] k.1 *
            wordAZ (-1 : ℚ) 1 1 0 ![1] k.1) •
              (bivYOp ℚ ^ ((∑ j : Fin 1, (![1] : Fin 1 → ℕ) j) - (∑ j : Fin 1, k.1 j)) *
                bivZOp (-1 : ℚ) ^ ((∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℕ) i) +
                  (∑ j : Fin 1, k.1 j)) *
                bivXOp (-1 : ℚ) 1 1 ^
                  ((∑ j : Fin 1, (![1] : Fin 1 → ℕ) j) - (∑ j : Fin 1, k.1 j)))) ∧
      (wordXYZ (bivXOp (-1 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (-1 : ℚ))
          2 ![1, 1] ![1, 0] ![0, 0, 0, 0, 1] ≠
        ∑ k : WordBox 2 ![1, 1],
          ((1 : ℚ) ^ (∑ j : Fin 2, k.1 j) *
            ((pu ^ ((wordP 2 ![1, 1] k.1 : ℤ) +
              ((∑ i : Fin 5, (![0, 0, 0, 0, 1] : Fin 5 → ℕ) i : ℕ) : ℤ) *
                (((∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j) - k.1 0 : ℕ) : ℤ) +
              wordZExp 2 ![1, 1] ![1, 0] ![0, 0, 0, 0, 1]) : ℚˣ) : ℚ) *
            (1 : ℚ) *
            wordBinom ((-1 : ℚ) * (1 : ℚ)) 2 ![1, 1] k.1 *
            wordAZ (-1 : ℚ) 1 2 0 (shiftedWordN 2 ![1, 0]) k.1) •
              (bivYOp ℚ ^ ((∑ j : Fin 2, (![1, 0] : Fin 2 → ℕ) j) - (∑ j : Fin 2, k.1 j)) *
                bivZOp (-1 : ℚ) ^ ((∑ i : Fin 5, (![0, 0, 0, 0, 1] : Fin 5 → ℕ) i) +
                  (∑ j : Fin 2, k.1 j)) *
                bivXOp (-1 : ℚ) 1 1 ^
                  ((∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j) - (∑ j : Fin 2, k.1 j)))) := by
  let pu : ℚˣ := ⟨-1, -1, by norm_num, by norm_num⟩
  refine ⟨pow_zero (-1), isUnit_one.neg, isPQGenWeylTriple_bivOp (-1) 1 1, ?_, ?_⟩
  · intro heq
    let v0 : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 0) 1
    have hc := congrArg (fun F : Module.End ℚ (MvPolynomial (Fin 2) ℚ) ↦
      (F v0).coeff (Finsupp.single 0 0 + Finsupp.single 1 2)) heq
    have hL : wordXYZ (bivXOp (-1 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (-1 : ℚ))
        1 ![1] ![1] ![0, 0, 1] v0 = 0 := by
      rw [show wordXYZ (bivXOp (-1 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (-1 : ℚ)) 1 ![1] ![1] ![0, 0, 1] =
          bivZOp (-1 : ℚ) * bivYOp ℚ * bivXOp (-1 : ℚ) 1 1 by simp [wordXYZ, mul_assoc]]
      dsimp only [v0]; rw [mul_apply_eq_comp, mul_apply_eq_comp, bivXOp_monomial_zero]; simp
    have hLexp : wordZExp 1 ![1] ![1] ![0, 0, 1] = 0 := by rw [wordZExp_succ, wordZExp]; simp
    have hc1 : (∑ j : Fin 1, (![1] : Fin 1 → ℕ) j) = 1 := by decide
    have hu1 : (∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℕ) i) = 1 := by decide
    let k1 : WordBox 1 ![1] := ⟨![1], fun j ↦ by fin_cases j; simp⟩
    rw [hL, AddMonoidAlgebra.coeff_zero, LinearMap.sum_apply, MvPolynomial.coeff_sum,
      Finset.sum_eq_single k1] at hc
    · have hA1 : wordAZ (-1 : ℚ) 1 1 0 ![1] ![1] = 1 := by
        have h0 : Finset.univ.filter (fun u : Fin 1 ↦ u.1 ≤ (0 : Fin 1).1) = {0} := by decide
        have hlt : Finset.univ.filter (fun u : Fin 1 ↦ u.1 < (0 : Fin 1).1) = ∅ := by decide
        rw [wordAZ, Fin.prod_univ_one]; dsimp only; rw [h0, hlt]; simp
      have hk1 : ((bivYOp ℚ ^ 0 * bivZOp (-1 : ℚ) ^ 2 * bivXOp (-1 : ℚ) 1 1 ^ 0) v0).coeff
          (Finsupp.single 0 0 + Finsupp.single 1 2) = 1 := by
        dsimp only [v0]; rw [pow_zero, one_mul, pow_zero, mul_one, bivZOp_pow_monomial,
          MvPolynomial.coeff_monomial, ite_eq_left rfl]; norm_num
      simp only [LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul, hc1, hu1, k1,
        Fin.sum_univ_one, Matrix.cons_val_zero, wordP, wordBinom, Fin.prod_univ_one, hLexp, hA1,
        Nat.sub_self, hk1] at hc
      norm_num [QAnalogue.qBinom_self] at hc
    · intro k _ hne
      have hk0 : k.1 0 = 0 := by
        have hle : k.1 0 ≤ 1 := by simpa using k.2 0
        by_contra hne0; apply hne; ext j; fin_cases j; simp [k1]; omega
      have hkx : (bivYOp ℚ ^ (∑ j : Fin 1, (![1] : Fin 1 → ℕ) j - ∑ j : Fin 1, k.1 j) *
          bivZOp (-1 : ℚ) ^ (∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℕ) i + ∑ j : Fin 1, k.1 j) *
          bivXOp (-1 : ℚ) 1 1 ^ (∑ j : Fin 1, (![1] : Fin 1 → ℕ) j - ∑ j : Fin 1, k.1 j)) v0 =
          0 := by
        have hksum : ∑ j : Fin 1, k.1 j = 0 := by simp [hk0]
        rw [hksum, hc1, Nat.sub_zero, pow_one, pow_one, mul_apply_eq_comp, bivXOp_monomial_zero,
          map_zero]
      rw [LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul, hkx]; simp
    · intro hmem; exact absurd (Finset.mem_univ k1) hmem
  · intro heq
    let v : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.monomial (Finsupp.single 0 (0 + 1) + Finsupp.single 1 0) 1
    have hc := congrArg (fun F : Module.End ℚ (MvPolynomial (Fin 2) ℚ) ↦
      (F v).coeff (Finsupp.single 0 0 + Finsupp.single 1 3)) heq
    have hL : (wordXYZ (bivXOp (-1 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (-1 : ℚ))
        2 ![1, 1] ![1, 0] ![0, 0, 0, 0, 1] v).coeff
        (Finsupp.single 0 0 + Finsupp.single 1 3) = 1 := by
      rw [show wordXYZ (bivXOp (-1 : ℚ) 1 1) (bivYOp ℚ) (bivZOp (-1 : ℚ))
          2 ![1, 1] ![1, 0] ![0, 0, 0, 0, 1] =
          bivZOp (-1 : ℚ) * bivXOp (-1 : ℚ) 1 1 * bivYOp ℚ * bivXOp (-1 : ℚ) 1 1 by
        simp [wordXYZ, mul_assoc]]
      dsimp only [v]
      rw [mul_assoc, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        bivXOp_monomial_succ, pqInt_one, bivYOp_monomial, bivXOp_monomial_succ, pqInt_one,
        bivZOp_monomial, MvPolynomial.coeff_monomial, ite_eq_left (by simp)]
      norm_num
    have hLexp : wordZExp 2 ![1, 1] ![1, 0] ![0, 0, 0, 0, 1] = -1 := by
      rw [wordZExp_succ, wordZExp_succ, wordZExp]; simp
    have hsh : shiftedWordN 2 ![1, 0] = ![0, 1] := by ext i; fin_cases i <;> rfl
    have h0 : Finset.univ.filter (fun u : Fin 2 ↦ u.1 ≤ (0 : Fin 2).1) = {0} := by decide
    have h1 : Finset.univ.filter (fun u : Fin 2 ↦ u.1 ≤ (1 : Fin 2).1) = {0, 1} := by decide
    have hlt0 : Finset.univ.filter (fun u : Fin 2 ↦ u.1 < (0 : Fin 2).1) = ∅ := by decide
    have hlt1 : Finset.univ.filter (fun u : Fin 2 ↦ u.1 < (1 : Fin 2).1) = {0} := by decide
    have hm2 : (∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j) = 2 := by decide
    have hn1 : (∑ j : Fin 2, (![1, 0] : Fin 2 → ℕ) j) = 1 := by decide
    have hu1 : (∑ i : Fin 5, (![0, 0, 0, 0, 1] : Fin 5 → ℕ) i) = 1 := by decide
    let k01 : WordBox 2 ![1, 1] := ⟨![0, 1], fun j ↦ by fin_cases j <;> simp⟩
    rw [hL, LinearMap.sum_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single k01] at hc
    · have hA01 : wordAZ (-1 : ℚ) 1 2 0 ![0, 1] ![0, 1] = 1 := by
        rw [wordAZ, Fin.prod_univ_two]; dsimp only; rw [h0, h1, hlt0, hlt1]; simp
      have hv01 : ((bivYOp ℚ ^ (1 - (0 + 1)) * bivZOp (-1 : ℚ) ^ (1 + (0 + 1)) *
          bivXOp (-1 : ℚ) 1 1 ^ (2 - (0 + 1))) v).coeff
          (Finsupp.single 0 0 + Finsupp.single 1 3) = 1 := by
        dsimp only [v]
        rw [show (1 - (0 + 1) : ℕ) = 0 from rfl, show (1 + (0 + 1) : ℕ) = 2 from rfl,
          show (2 - (0 + 1) : ℕ) = 1 from rfl, pow_zero, one_mul, pow_one, mul_apply_eq_comp,
          bivXOp_monomial_succ, pqInt_one, bivZOp_pow_monomial, MvPolynomial.coeff_monomial,
          ite_eq_left (by simp)]
        norm_num
      simp only [LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul, hm2, hn1, hu1, hsh,
        hLexp, k01, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, wordP, wordBinom,
        Fin.prod_univ_two, hA01, QAnalogue.qBinom_zero_right, hv01] at hc
      norm_num [pu] at hc
    · intro k _ hne
      have hk0_le : k.1 0 ≤ 1 := by simpa using k.2 0
      have hk1_le : k.1 1 ≤ 1 := by simpa using k.2 1
      by_cases hk0 : k.1 0 = 0
      · have hk1 : k.1 1 = 0 := by
          by_contra hne0; apply hne; ext j; fin_cases j <;> simp [k01] <;> omega
        have hk00 : (bivXOp (-1 : ℚ) 1 1 ^ 2) v = 0 := by
          dsimp only [v]; rw [bivXOp_pow_monomial, ite_eq_right (by decide)]
        simp [hm2, Fin.sum_univ_two, hk0, hk1, mul_apply_eq_comp, hk00]
      · have hk01 : k.1 0 = 1 := by omega
        have hAz0 : wordAZ (-1 : ℚ) 1 2 0 ![0, 1] k.1 = 0 := by
          rw [wordAZ, Fin.prod_univ_two]; dsimp only; rw [h0, hlt0]; simp [hk01, pqStepProd_zero]
        rw [hsh]; simp only [LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]
        rw [hAz0, mul_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ k01) hmem

end Prop35Counterexample

end Papers.arxiv_2606_22585

