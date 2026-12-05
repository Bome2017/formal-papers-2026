module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoichi Kamada, "Identities that represent
   powers of positive integers using multinomial coefficients", arXiv:2603.17332,
   https://arxiv.org/abs/2603.17332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Multinomial.PermutationOrbit
public import Papers.arxiv_2603_17332.MatrixSpace

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm

/-!
# Column and Row Multinomial Power Identities

This module formalizes the background multinomial power expansions on `Fin s` (Section 1.1) and the
column-multiset and row-entry-multiset equivalence-class identities for integer powers $s^m$
(Section 2) from Shoichi Kamada (`arXiv:2603.17332`), together with the monotone-within-fiber
row-permutation count and complete characterizations of when existential witnesses $V \subseteq K^n$
exist over an ambient carrier $K$, inside `namespace Papers.arxiv_2603_17332` under standard Lean
axioms.

1. **Background multinomial identities on `Fin s`**: finitely supported `Fin s → ℕ` formulations of
   the multinomial theorem, the single-multinomial expansion of $s^m$, the multinomial
   Chu--Vandermonde convolution, and the double-sum expansion of $s^{m_1 + m_2}$.
2. **Column multinomial identity**: for any $\mathcal{S}_n$-invariant subset $V \subseteq K^n$,
   every column equivalence class $[A]_{\mathrm{c}}$ in $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$
   has cardinality $\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$, yielding
   $s^m = \sum_{[A]_{\mathrm{c}} \in \mathcal{X}/{\overset{\mathrm{c}}{\sim}}}
   \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$ whenever $V$ is finite with $|V| = s$. Over a
   nonempty carrier $K$ and $s > 0$, a witness $(n, V)$ exists if and only if $s = 1$ or $K$ is
   nontrivial.
3. **Row-multiset identity, monotone-fiber permutation count, and weighted class formula**: for any
   tuple $p : \mathrm{Fin}\,m \to \alpha$, the map $\sigma \mapsto p \circ \sigma^{-1}$ bijects
   the permutations $\sigma \in \mathcal{S}_m$ that are strictly monotone on every fiber of $p$
   onto the multiset rearrangements of $p$, giving count
   $\binom{m}{\mathrm{Mult}(\mathrm{ofFn}(p))}$ (and $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}$
   for $p_i = f(A_i)$). For any $\mathcal{S}_n$-invariant subset $V \subseteq K^n$, every row
   equivalence class $[A]_{\mathrm{r}}$ has exact cardinality
   $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))} \prod_{i=1}^m \binom{n}{\mathrm{Mult}(f(A_i))}$.
   Consequently, for $m > 0$ and finite $\mathcal{S}_n$-invariant $V$, the unweighted row sum
   equals $|V|^m$ if and only if every vector in $V$ has constant coordinates, and a witness
   $(n, V)$ of cardinality $s$ exists if and only if $\mathrm{Fin}\,s$ embeds into $K$.

## Main declarations

- **Background `Fin s` multinomial identities**: `sum_pow_eq_finsum_ofFn`, `pow_eq_finsum_ofFn`,
  `multisetChoose_add_ofFn_eq_finsum`, `pow_add_eq_finsum_ofFn`.
- **Column multinomial identity**: `colClassMultinomial`, `colClassMultinomial_def`,
  `colClassMultinomial_mk`, `ncard_col_permOrbit`, `ncard_colSetoid_class`,
  `pow_eq_finsum_colSetoid`, `not_exists_col_identity_unit`,
  `exists_col_identity_of_nontrivial`, `exists_col_identity_iff`.
- **Monotone-within-fiber row permutations and row-multiset identity**: `IsFiberMonoPerm`,
  `isFiberMonoPerm_def`, `isFiberMonoPerm_iff`, `bijOn_comp_symm_isFiberMonoPerm`,
  `ncard_isFiberMonoPerm`, `ncard_rowEntry_isFiberMonoPerm`, `rowClassMultinomial`,
  `rowClassMultinomial_def`, `rowClassMultinomial_mk`, `rowClassWeightedMultinomial`,
  `rowClassWeightedMultinomial_def`, `rowClassWeightedMultinomial_mk`,
  `ncard_rowEntrySetoid_class`, `ncard_rowEntrySetoid_class_of_const`,
  `pow_eq_finsum_rowEntrySetoid_weighted`, `pow_eq_finsum_rowEntrySetoid_iff`,
  `not_ncard_rowEntrySetoid_class_eq_rowClassMultinomial`,
  `not_pow_eq_finsum_rowEntrySetoid_pair`, `exists_row_f_identity_of_embedding`,
  `exists_row_f_identity_iff`, `not_exists_row_f_identity_fin_two`.

## Source correspondence

- Section 1.1, equation (1.1): `sum_pow_eq_finsum_ofFn`.
- Section 1.1, equation (1.2): `pow_eq_finsum_ofFn`.
- Section 1.1, multinomial Vandermonde convolution (line 249):
  `multisetChoose_add_ofFn_eq_finsum`.
- Section 1.1, equation (1.3): `pow_add_eq_finsum_ofFn`.
- Section 2, Theorem 2.1 and proof orbit formula (line 333):
  `colClassMultinomial`, `ncard_col_permOrbit`, `ncard_colSetoid_class`, `pow_eq_finsum_colSetoid`,
  `not_exists_col_identity_unit`, `exists_col_identity_of_nontrivial`, `exists_col_identity_iff`.
- Section 2, Theorem 2.2, monotone-within-fiber permutation count (lines 367--373),
  and class-size analysis: `IsFiberMonoPerm`, `bijOn_comp_symm_isFiberMonoPerm`,
  `ncard_isFiberMonoPerm`, `ncard_rowEntry_isFiberMonoPerm`, `rowClassMultinomial`,
  `rowClassWeightedMultinomial`, `ncard_rowEntrySetoid_class`,
  `ncard_rowEntrySetoid_class_of_const`, `pow_eq_finsum_rowEntrySetoid_weighted`,
  `pow_eq_finsum_rowEntrySetoid_iff`, `not_ncard_rowEntrySetoid_class_eq_rowClassMultinomial`,
  `not_pow_eq_finsum_rowEntrySetoid_pair`, `not_exists_row_f_identity_fin_two`,
  `exists_row_f_identity_of_embedding`, `exists_row_f_identity_iff`.

## Formalization notes

Two statement discrepancies in `arXiv:2603.17332` (`v1`) are resolved here via both universal
fixed-$V$ theorems and sharp necessary-and-sufficient existential characterizations:

1. Theorem 2.1 quantifies over any nonempty set $K$ and positive integers $m, s$,
   claiming the existence of $n > 0$ and an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with
   $|V| = s$. When $|K| = 1$ and $s \ge 2$, $|K^n| = 1$ for every $n \ge 1$, so no subset
   $V \subseteq K^n$ has $|V| = s$ (`not_exists_col_identity_unit`). Over a nonempty carrier $K$
   with $s > 0$, a witness exists if and only if $s = 1$ or $K$ is nontrivial
   (`exists_col_identity_iff`), while for any fixed finite $\mathcal{S}_n$-invariant
   $V \subseteq K^n$ with $|V| = s$ the identity holds unconditionally (`pow_eq_finsum_colSetoid`).
2. Theorem 2.2 counts the row permutations $\sigma \in \mathcal{S}_m$ that are
   monotone on each fiber of $i \mapsto f(\mathbf{r}_i)$ (`ncard_rowEntry_isFiberMonoPerm`) and
   equates this count with $|[A]_{\mathrm{r}}|$, omitting the within-row coordinate-rearrangement
   factors $\prod_{i=1}^m \binom{n}{\mathrm{Mult}(f(\mathbf{r}_i))}$ present whenever an
   $\mathcal{S}_n$-invariant set $V$ contains vectors with non-constant coordinates
   (`ncard_rowEntrySetoid_class`, `pow_eq_finsum_rowEntrySetoid_weighted`). For $m \ge 1$, the
   unweighted identity holds on a fixed finite $\mathcal{S}_n$-invariant subset $V$ if and only if
   every vector in $V$ has constant coordinates (`pow_eq_finsum_rowEntrySetoid_iff`,
   `not_pow_eq_finsum_rowEntrySetoid_pair`), and an $\mathcal{S}_n$-invariant witness
   $V \subseteq K^n$ of cardinality $s$ exists if and only if $|K| \ge s$, i.e.
   `Nonempty (Fin s ↪ K)` (`exists_row_f_identity_iff`, failing e.g. for $K = \mathrm{Fin}\,2$,
   $m = 1$, $s = 3$ in `not_exists_row_f_identity_fin_two`).
-/

public section

namespace Papers.arxiv_2603_17332

open PaperLib
open scoped Matrix

/-! ### Background multinomial power identities on `Fin s` -/

section FinMultinomial

/-- Multinomial expansion of `(∑ i : Fin s, x i) ^ m` over any commutative semiring `R` as a
finitely supported sum over all exponent tuples `r : Fin s → ℕ`. -/
theorem sum_pow_eq_finsum_ofFn {s : ℕ} {R : Type*} [CommSemiring R] (x : Fin s → R) (m : ℕ) :
    (∑ i : Fin s, x i) ^ m =
      ∑ᶠ r : Fin s → ℕ,
        (Nat.multisetChoose m (List.ofFn r : Multiset ℕ) : R) * ∏ i : Fin s, x i ^ r i := by
  simpa only [Fin.univ_val_map] using Nat.sum_pow_eq_finsum_multisetChoose x m

/-- Representation of `s ^ m` as the finitely supported sum of multinomial coefficients
`Nat.multisetChoose m (List.ofFn r : Multiset ℕ)` over all tuples `r : Fin s → ℕ`. -/
theorem pow_eq_finsum_ofFn (s m : ℕ) :
    s ^ m = ∑ᶠ r : Fin s → ℕ, Nat.multisetChoose m (List.ofFn r : Multiset ℕ) := by
  simpa only [Fintype.card_fin, Fin.univ_val_map] using
    Nat.card_pow_eq_finsum_multisetChoose (ι := Fin s) m

/-- Multinomial Chu--Vandermonde convolution on `Fin s`, expressing
`Nat.multisetChoose (m₁ + m₂) (List.ofFn r : Multiset ℕ)` as a finitely supported sum over all
`k : Fin s → ℕ` via `Nat.signedMultinomial`. -/
theorem multisetChoose_add_ofFn_eq_finsum {s : ℕ} (m₁ m₂ : ℕ) (r : Fin s → ℕ) :
    Nat.multisetChoose (m₁ + m₂) (List.ofFn r : Multiset ℕ) =
      ∑ᶠ k : Fin s → ℕ,
        Nat.multisetChoose m₁ (List.ofFn k : Multiset ℕ) *
          Nat.signedMultinomial m₂ (fun i ↦ (r i : ℤ) - (k i : ℤ)) := by
  simpa only [Fin.univ_val_map] using Nat.multisetChoose_add_eq_finsum m₁ m₂ r

/-- Double finitely supported sum representation of `s ^ (m₁ + m₂)` over pairs of tuples in
`Fin s → ℕ` obtained from the multinomial Chu--Vandermonde convolution. -/
theorem pow_add_eq_finsum_ofFn (s m₁ m₂ : ℕ) :
    s ^ (m₁ + m₂) =
      ∑ᶠ p : (Fin s → ℕ) × (Fin s → ℕ),
        Nat.multisetChoose m₁ (List.ofFn p.2 : Multiset ℕ) *
          Nat.signedMultinomial m₂ (fun i ↦ (p.1 i : ℤ) - (p.2 i : ℤ)) := by
  simpa only [Fintype.card_fin, Fin.univ_val_map] using
    Nat.card_pow_add_eq_finsum_mul_signedMultinomial (ι := Fin s) m₁ m₂

end FinMultinomial

/-! ### Column multinomial identity -/

section ColIdentity

variable {m n : ℕ} {K : Type*}

/-- The column multinomial coefficient $\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$ lifted to column
equivalence classes $[A]_{\mathrm{c}} \in \mathcal{X}/{\overset{\mathrm{c}}{\sim}}$. -/
noncomputable def colClassMultinomial (m : ℕ) (V : Set (Fin n → K)) :
    Quotient (colSetoid m V) → ℕ :=
  Quotient.lift (fun a ↦ Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset)
    fun _ _ hab ↦ by rw [colEquiv_iff.mp (equiv_colSetoid_iff.mp hab)]

/-- Definitional unfolding identity for `colClassMultinomial`. -/
theorem colClassMultinomial_def (m : ℕ) (V : Set (Fin n → K)) :
    colClassMultinomial m V =
      Quotient.lift (fun a ↦ Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset)
        (fun _ _ hab ↦ by rw [colEquiv_iff.mp (equiv_colSetoid_iff.mp hab)]) := by
  unfold colClassMultinomial; rfl

@[simp, grind =]
theorem colClassMultinomial_mk {V : Set (Fin n → K)} (a : ↥(rowMatrixSet m V)) :
    colClassMultinomial m V ⟦a⟧ = Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset := by
  rw [colClassMultinomial_def, Quotient.lift_mk]

/-- For any matrix $A \in \mathcal{M}_{m, n}(K)$, the column-permutation orbit
$\{(A_{i, \tau(j)}) : \tau \in \mathcal{S}_n\}$ has cardinality
$\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$. -/
theorem ncard_col_permOrbit (A : Matrix (Fin m) (Fin n) K) :
    { B : Matrix (Fin m) (Fin n) K | ∃ τ : Equiv.Perm (Fin n), B = A.submatrix id τ }.ncard =
      Nat.multisetChoose n (colMultiset A).multiplicityMultiset := by
  let φ : Matrix (Fin m) (Fin n) K → (Fin n → Fin m → K) := fun B ↦ B.col
  have hφ_inj : Function.Injective φ := fun B₁ B₂ h ↦
    Matrix.ext fun i j ↦ congr_fun (congr_fun h j) i
  have himg : φ '' { B : Matrix (Fin m) (Fin n) K | ∃ τ : Equiv.Perm (Fin n),
        B = A.submatrix id τ } =
      { c : Fin n → Fin m → K | ∃ τ : Equiv.Perm (Fin n), c = A.col ∘ τ } := by
    ext c
    simp only [Set.mem_ofPred_eq, φ]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, ⟨τ, rfl⟩, rfl⟩
      exact ⟨τ, rfl⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨A.submatrix id τ, ⟨τ, rfl⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ hφ_inj, himg, Set.ncard_permOrbit, Fintype.card_fin,
    Fin.univ_val_map, colMultiset_def]
  rfl

/-- For an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$, the column equivalence class
$[A]_{\mathrm{c}}$ of any matrix $A \in \mathcal{X}$ has cardinality
$\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$. -/
theorem ncard_colSetoid_class {V : Set (Fin n → K)} (hV_symm : IsSymmGroupInvariant V)
    (a : ↥(rowMatrixSet m V)) :
    { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (colSetoid m V)) = ⟦a⟧ }.ncard =
      Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset := by
  let f : ↥(rowMatrixSet m V) → (Fin n → Fin m → K) := fun x ↦ x.1ᵀ
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Matrix.ext fun i j ↦ congr_fun (congr_fun hxy j) i)
  have himg :
      f '' { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (colSetoid m V)) = ⟦a⟧ } =
        { c : Fin n → Fin m → K | (List.ofFn c : Multiset (Fin m → K)) = colMultiset a.1 } := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      have hcol : colMultiset x.1 = colMultiset a.1 :=
        colEquiv_iff.mp (equiv_colSetoid_iff.mp (Quotient.exact hx))
      simpa only [colMultiset_def] using hcol
    · let B : Matrix (Fin m) (Fin n) K := (Matrix.of c)ᵀ
      have hBt : (Bᵀ : Fin n → Fin m → K) = c := rfl
      have hcolB : colMultiset B = colMultiset a.1 := by
        rw [colMultiset_def, hBt, hc]
      have hB_mem : B ∈ rowMatrixSet m V :=
        mem_rowMatrixSet_of_colEquiv hV_symm a.2 (colEquiv_iff.mpr hcolB)
      exact ⟨⟨B, hB_mem⟩, Quotient.sound (equiv_colSetoid_iff.mpr (colEquiv_iff.mpr hcolB)), hBt⟩
  rw [← Set.ncard_image_of_injective _ hf_inj, himg, Set.ncard_coe_ofFn_eq]

/-- For any finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$, the power
$s^m$ equals the finitely supported sum of $\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$ over all
column equivalence classes $[A]_{\mathrm{c}} \in \mathcal{X}/{\overset{\mathrm{c}}{\sim}}$. -/
theorem pow_eq_finsum_colSetoid {s : ℕ} {V : Set (Fin n → K)} (hV_fin : V.Finite)
    (hV_symm : IsSymmGroupInvariant V) (hs : V.ncard = s) :
    s ^ m = ∑ᶠ q : Quotient (colSetoid m V), colClassMultinomial m V q := by
  rw [pow_eq_finsum_quotient_ncard hV_fin hs (colSetoid m V)]
  refine finsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn with
  | h a => rw [ncard_colSetoid_class hV_symm a, colClassMultinomial_mk]

/-- Over the singleton carrier $K = \mathrm{Unit}$, no positive integer $n$ admits a subset
$V \subseteq K^n$ of cardinality $s = 2$ witnessing the column multinomial identity at $m = 1$. -/
theorem not_exists_col_identity_unit :
    ¬ ∃ n > 0, ∃ V : Set (Fin n → Unit), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = 2 ∧
      2 ^ 1 = ∑ᶠ q : Quotient (colSetoid 1 V), colClassMultinomial 1 V q := by
  rintro ⟨n, -, V, -, -, hcard, -⟩
  have hle : V.ncard ≤ Nat.card (Fin n → Unit) := Set.ncard_le_card V
  rw [Nat.card_unique] at hle
  omega

/-- Over any nontrivial carrier $K$, for every natural number $m$ and positive integer $s$, there
exist $n > 0$ and a finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$
satisfying the column multinomial identity for $s^m$. -/
theorem exists_col_identity_of_nontrivial [Nontrivial K] (m : ℕ) {s : ℕ} (hs : 0 < s) :
    ∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (colSetoid m V), colClassMultinomial m V q := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  let g : Fin s → Fin s → K := fun i ↦ Function.update (Function.const (Fin s) a) i b
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    have hval := congr_fun hij i
    simp only [g, Function.update_self, Function.update_of_ne hne, Function.const_apply] at hval
    exact hab hval.symm
  have hV_fin : (Set.range g).Finite := Set.finite_range g
  have hV_symm : IsSymmGroupInvariant (Set.range g) := by
    rw [isSymmGroupInvariant_iff]
    rintro _ ⟨i, rfl⟩ σ
    refine ⟨σ.symm i, funext fun k ↦ ?_⟩
    by_cases hk : k = σ.symm i
    · subst hk; simp [g]
    · have hσk : σ k ≠ i := fun h ↦ hk (by simpa using congr_arg σ.symm h)
      simp [g, hk, hσk]
  have hV_card : (Set.range g).ncard = s := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hg_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨s, hs, Set.range g, hV_fin, hV_symm, hV_card,
    pow_eq_finsum_colSetoid hV_fin hV_symm hV_card⟩

/-- Over a nonempty carrier $K$, for any natural number $m$ and positive integer $s$, there exist
$n > 0$ and a finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ satisfying
the column multinomial identity for $s^m$ if and only if $s = 1$ or $K$ is nontrivial. -/
theorem exists_col_identity_iff [Nonempty K] (m : ℕ) {s : ℕ} (hs : 0 < s) :
    (∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (colSetoid m V), colClassMultinomial m V q) ↔
      s = 1 ∨ Nontrivial K := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, -, V, -, -, hcard, -⟩
    rcases subsingleton_or_nontrivial K with hsub | hnt
    · left
      have : Subsingleton K := hsub
      have hle : V.ncard ≤ Nat.card (Fin n → K) := Set.ncard_le_card V
      rw [Nat.card_unique] at hle
      omega
    · exact Or.inr hnt
  · rintro (rfl | hnt)
    · obtain ⟨x₀⟩ := ‹Nonempty K›
      let V : Set (Fin 1 → K) := Function.const (Fin 1) '' ({x₀} : Set K)
      have hV_fin : V.Finite := (Set.finite_singleton x₀).image _
      have hV_symm : IsSymmGroupInvariant V := isSymmGroupInvariant_const_image {x₀}
      have hV_card : V.ncard = 1 := by simp [V]
      exact ⟨1, Nat.zero_lt_one, V, hV_fin, hV_symm, hV_card,
        pow_eq_finsum_colSetoid hV_fin hV_symm hV_card⟩
    · exact exists_col_identity_of_nontrivial m hs

end ColIdentity

/-! ### Row-multiset identity, monotone-fiber permutations, and weighted class cardinality -/

section RowIdentity

variable {m n : ℕ} {K : Type*}

/-- A permutation $\sigma \in \mathcal{S}_m$ is strictly monotone on every fiber of a tuple
$p : \mathrm{Fin}\,m \to \alpha$ if $i_1 < i_2$ and $p(i_1) = p(i_2)$ imply
$\sigma(i_1) < \sigma(i_2)$. -/
def IsFiberMonoPerm {m : ℕ} {α : Type*} (p : Fin m → α) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ < i₂ → p i₁ = p i₂ → σ i₁ < σ i₂

theorem isFiberMonoPerm_def {m : ℕ} {α : Type*} (p : Fin m → α) (σ : Equiv.Perm (Fin m)) :
    IsFiberMonoPerm p σ = (∀ i₁ i₂ : Fin m, i₁ < i₂ → p i₁ = p i₂ → σ i₁ < σ i₂) := by
  unfold IsFiberMonoPerm; rfl

@[simp, grind =]
theorem isFiberMonoPerm_iff {m : ℕ} {α : Type*} {p : Fin m → α} {σ : Equiv.Perm (Fin m)} :
    IsFiberMonoPerm p σ ↔ ∀ i₁ i₂ : Fin m, i₁ < i₂ → p i₁ = p i₂ → σ i₁ < σ i₂ := by
  rw [isFiberMonoPerm_def]

/-- For any tuple $p : \mathrm{Fin}\,m \to \alpha$, the map $\sigma \mapsto p \circ \sigma^{-1}$
bijects the set of permutations $\sigma \in \mathcal{S}_m$ that are strictly monotone on every
fiber of $p$ onto $\{q : \mathrm{Fin}\,m \to \alpha \mid \mathrm{ofFn}(q) = \mathrm{ofFn}(p)\}$. -/
theorem bijOn_comp_symm_isFiberMonoPerm {m : ℕ} {α : Type*} (p : Fin m → α) :
    Set.BijOn (fun σ : Equiv.Perm (Fin m) ↦ p ∘ σ.symm)
      { σ : Equiv.Perm (Fin m) | IsFiberMonoPerm p σ }
      { q : Fin m → α | (List.ofFn q : Multiset α) = (List.ofFn p : Multiset α) } := by
  refine ⟨fun σ _ ↦ Multiset.coe_ofFn_comp_perm p σ.symm, ?_, ?_⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    rw [Set.mem_ofPred_eq, isFiberMonoPerm_iff] at hσ₁ hσ₂
    let τ : Equiv.Perm (Fin m) := σ₂.symm * σ₁
    have hpτ : ∀ i : Fin m, p (τ i) = p i := fun i ↦ by
      simpa [τ, Function.comp_apply] using (congr_fun heq (σ₁ i)).symm
    have hmonoτ : ∀ i₁ i₂ : Fin m, i₁ < i₂ → p i₁ = p i₂ → τ i₁ < τ i₂ := by
      intro i₁ i₂ h12 hp12
      have hlt1 : σ₁ i₁ < σ₁ i₂ := hσ₁ i₁ i₂ h12 hp12
      rcases lt_trichotomy (τ i₁) (τ i₂) with hlt | h_eq | hgt
      · exact hlt
      · exact absurd (τ.injective h_eq) h12.ne
      · have hlt2 : σ₂ (τ i₂) < σ₂ (τ i₁) :=
          hσ₂ (τ i₂) (τ i₁) hgt (by rw [hpτ, hpτ, hp12])
        simp only [τ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at hlt2
        exact absurd hlt2 (lt_asymm hlt1)
    have hτ_id : ∀ r : ℕ, ∀ i : Fin m, (i : ℕ) = r → τ i = i := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih =>
        intro i hir
        subst hir
        have ih' : ∀ j : Fin m, j < i → τ j = j := fun j hj ↦ ih j.val hj j rfl
        let k : Fin m := τ.symm i
        have hτk : τ k = i := τ.apply_symm_apply i
        rcases lt_trichotomy k i with hk_lt | hk_eq | hi_lt
        · exact absurd (hτk.symm.trans (ih' k hk_lt)) hk_lt.ne'
        · exact hk_eq ▸ hτk
        · have hτi_lt : τ i < i := hτk ▸ hmonoτ i k hi_lt (hτk ▸ (hpτ k))
          exact absurd (τ.injective (ih' (τ i) hτi_lt)) hτi_lt.ne
    exact Equiv.ext fun i ↦ by
      simpa [τ, Equiv.Perm.mul_apply] using congr_arg σ₂ (hτ_id i.val i rfl)
  · intro q hq
    classical
    obtain ⟨σ₀, hσ₀⟩ := Multiset.coe_ofFn_eq_iff_exists_perm.mp hq.symm
    let S : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter fun σ ↦ q ∘ σ = p
    have hS : S.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀.symm⟩⟩
    let W : Equiv.Perm (Fin m) → ℕ := fun σ ↦ ∑ i : Fin m, (i : ℕ) * (σ i : ℕ)
    obtain ⟨σ, hσ_mem, hσ_max⟩ := Finset.exists_max_image S W hS
    have hqσ : q ∘ σ = p := (Finset.mem_filter.mp hσ_mem).2
    refine ⟨σ, isFiberMonoPerm_iff.mpr fun i₁ i₂ hi hp ↦ ?_,
      funext fun j ↦ by simpa [Function.comp_apply] using (congr_fun hqσ (σ.symm j)).symm⟩
    by_contra hnot
    have hσ_gt : σ i₂ < σ i₁ :=
      lt_of_le_of_ne (not_lt.mp hnot) (σ.injective.ne hi.ne).symm
    let σ' : Equiv.Perm (Fin m) := σ * Equiv.swap i₁ i₂
    have hσ'_mem : σ' ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun k ↦ ?_⟩
      simp only [σ', Function.comp_apply, Equiv.Perm.mul_apply]
      by_cases hk1 : k = i₁
      · subst hk1; rw [Equiv.swap_apply_left]; exact (congr_fun hqσ i₂).trans hp.symm
      · by_cases hk2 : k = i₂
        · subst hk2; rw [Equiv.swap_apply_right]; exact (congr_fun hqσ i₁).trans hp
        · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]; exact congr_fun hqσ k
    have hle := hσ_max σ' hσ'_mem
    let U₁ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).erase i₁
    let U₂ : Finset (Fin m) := U₁.erase i₂
    have hi₂_mem : i₂ ∈ U₁ := Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_univ i₂⟩
    have hsum_eq : ∀ π : Equiv.Perm (Fin m),
        W π = (i₁ : ℕ) * (π i₁ : ℕ) +
          ((i₂ : ℕ) * (π i₂ : ℕ) + ∑ k ∈ U₂, (k : ℕ) * (π k : ℕ)) := fun π ↦ by
      dsimp only [W, U₁, U₂]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), ← Finset.add_sum_erase _ _ hi₂_mem]
    have htail : ∑ k ∈ U₂, (k : ℕ) * (σ' k : ℕ) = ∑ k ∈ U₂, (k : ℕ) * (σ k : ℕ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [σ', Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    have hσ'1 : σ' i₁ = σ i₂ := by simp [σ']
    have hσ'2 : σ' i₂ = σ i₁ := by simp [σ']
    rw [hsum_eq σ', hsum_eq σ, htail, hσ'1, hσ'2] at hle
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_lt (show (i₁ : ℕ) < (i₂ : ℕ) from hi)
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_lt (show (σ i₂ : ℕ) < (σ i₁ : ℕ) from hσ_gt)
    rw [hu, hv] at hle
    simp only [Nat.mul_add, Nat.add_mul, mul_one, one_mul] at hle
    omega

/-- For any tuple $p : \mathrm{Fin}\,m \to \alpha$, the number of permutations
$\sigma \in \mathcal{S}_m$ that are strictly monotone on every fiber $\{i \mid p(i) = S\}$ equals
$\binom{m}{\mathrm{Mult}(\mathrm{ofFn}(p))}$. -/
theorem ncard_isFiberMonoPerm {m : ℕ} {α : Type*} (p : Fin m → α) :
    { σ : Equiv.Perm (Fin m) | IsFiberMonoPerm p σ }.ncard =
      Nat.multisetChoose m (List.ofFn p : Multiset α).multiplicityMultiset := by
  have hb := bijOn_comp_symm_isFiberMonoPerm p
  rw [← Set.ncard_coe_ofFn_eq (List.ofFn p : Multiset α), ← hb.image_eq, hb.injOn.ncard_image]

/-- For any matrix $A \in \mathcal{M}_{m, n}(K)$, the number of row permutations
$\sigma \in \mathcal{S}_m$ preserving the relative order of rows with identical entry multisets
$f(A_i)$ equals $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}$. -/
theorem ncard_rowEntry_isFiberMonoPerm (A : Matrix (Fin m) (Fin n) K) :
    { σ : Equiv.Perm (Fin m) |
        IsFiberMonoPerm (fun i ↦ (List.ofFn (A i) : Multiset K)) σ }.ncard =
      Nat.multisetChoose m (rowEntryMultiset A).multiplicityMultiset := by
  rw [ncard_isFiberMonoPerm, ← rowEntryMultiset_def]

/-- The unweighted row multinomial coefficient $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}$ lifted
to row equivalence classes $[A]_{\mathrm{r}} \in \mathcal{X}/{\overset{\mathrm{r}}{\sim}}$. -/
noncomputable def rowClassMultinomial (m : ℕ) (V : Set (Fin n → K)) :
    Quotient (rowEntrySetoid m V) → ℕ :=
  Quotient.lift (fun a ↦ Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset)
    fun _ _ hab ↦ by rw [rowEntryEquiv_iff.mp (equiv_rowEntrySetoid_iff.mp hab)]

/-- Definitional unfolding identity for `rowClassMultinomial`. -/
theorem rowClassMultinomial_def (m : ℕ) (V : Set (Fin n → K)) :
    rowClassMultinomial m V =
      Quotient.lift (fun a ↦ Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset)
        (fun _ _ hab ↦ by rw [rowEntryEquiv_iff.mp (equiv_rowEntrySetoid_iff.mp hab)]) := by
  unfold rowClassMultinomial; rfl

@[simp, grind =]
theorem rowClassMultinomial_mk {V : Set (Fin n → K)} (a : ↥(rowMatrixSet m V)) :
    rowClassMultinomial m V ⟦a⟧ =
      Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset := by
  rw [rowClassMultinomial_def, Quotient.lift_mk]

/-- The exact weighted row multinomial coefficient
$\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))} \prod_{S \in \mathrm{row}_f(A)}
\binom{n}{\mathrm{Mult}(S)}$ lifted to row equivalence classes
$[A]_{\mathrm{r}} \in \mathcal{X}/{\overset{\mathrm{r}}{\sim}}$. -/
noncomputable def rowClassWeightedMultinomial (m : ℕ) (V : Set (Fin n → K)) :
    Quotient (rowEntrySetoid m V) → ℕ :=
  Quotient.lift
    (fun a ↦
      Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
        ((rowEntryMultiset a.1).map (fun s ↦ Nat.multisetChoose n s.multiplicityMultiset)).prod)
    fun _ _ hab ↦ by rw [rowEntryEquiv_iff.mp (equiv_rowEntrySetoid_iff.mp hab)]

/-- Definitional unfolding identity for `rowClassWeightedMultinomial`. -/
theorem rowClassWeightedMultinomial_def (m : ℕ) (V : Set (Fin n → K)) :
    rowClassWeightedMultinomial m V =
      Quotient.lift
        (fun a ↦
          Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
            ((rowEntryMultiset a.1).map
              (fun s ↦ Nat.multisetChoose n s.multiplicityMultiset)).prod)
        (fun _ _ hab ↦ by rw [rowEntryEquiv_iff.mp (equiv_rowEntrySetoid_iff.mp hab)]) := by
  unfold rowClassWeightedMultinomial; rfl

@[simp, grind =]
theorem rowClassWeightedMultinomial_mk {V : Set (Fin n → K)} (a : ↥(rowMatrixSet m V)) :
    rowClassWeightedMultinomial m V ⟦a⟧ =
      Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
        ∏ i : Fin m,
          Nat.multisetChoose n (List.ofFn (a.1 i) : Multiset K).multiplicityMultiset := by
  rw [rowClassWeightedMultinomial_def, Quotient.lift_mk, rowEntryMultiset_def,
    ← Fin.univ_val_map, Multiset.map_map]
  rfl

private lemma mem_rowMatrixSet_of_rowEntryEquiv {V : Set (Fin n → K)}
    (hV_symm : IsSymmGroupInvariant V) {A B : Matrix (Fin m) (Fin n) K}
    (hA : A ∈ rowMatrixSet m V) (hBA : RowEntryEquiv B A) :
    B ∈ rowMatrixSet m V := by
  obtain ⟨σ, hσ⟩ := rowEntryEquiv_iff_exists_perm.mp hBA
  rw [mem_rowMatrixSet] at hA ⊢
  intro i
  obtain ⟨τ, hτ⟩ := Multiset.coe_ofFn_eq_iff_exists_perm.mp (hσ i)
  rw [hτ]
  exact isSymmGroupInvariant_iff.mp hV_symm (A (σ i)) (hA (σ i)) τ

private lemma ncard_rowEntryMultiset_eq (A : Matrix (Fin m) (Fin n) K) :
    { B : Matrix (Fin m) (Fin n) K | rowEntryMultiset B = rowEntryMultiset A }.ncard =
      Nat.multisetChoose m (rowEntryMultiset A).multiplicityMultiset *
        ∏ i : Fin m, Nat.multisetChoose n (List.ofFn (A i) : Multiset K).multiplicityMultiset := by
  classical
  let T : Set (Fin m → Multiset K) :=
    { p : Fin m → Multiset K | (List.ofFn p : Multiset (Multiset K)) = rowEntryMultiset A }
  have hT_fin : T.Finite := Set.finite_coe_ofFn_eq (rowEntryMultiset A)
  let F : (Fin m → Multiset K) → Set (Matrix (Fin m) (Fin n) K) := fun p ↦
    Matrix.of ''
      Set.pi Set.univ (fun i : Fin m ↦ { r : Fin n → K | (List.ofFn r : Multiset K) = p i })
  have hF_fin : ∀ p, (F p).Finite := fun p ↦
    (Set.Finite.pi fun i ↦ Set.finite_coe_ofFn_eq (p i)).image Matrix.of
  have hF_ncard : ∀ p ∈ T, (F p).ncard =
      ∏ i : Fin m, Nat.multisetChoose n (List.ofFn (A i) : Multiset K).multiplicityMultiset := by
    intro p hp
    have hpi_fin : (Set.pi Set.univ
        (fun i : Fin m ↦ { r : Fin n → K | (List.ofFn r : Multiset K) = p i })).Finite :=
      Set.Finite.pi fun i ↦ Set.finite_coe_ofFn_eq (p i)
    have hpi_ncard : (F p).ncard =
        ∏ i : Fin m, Nat.multisetChoose n (p i).multiplicityMultiset := by
      rw [Set.ncard_image_of_injective _ Matrix.of.injective]
      refine ENat.natCast_inj.mp ?_
      rw [hpi_fin.cast_ncard_eq, Set.encard_pi_eq_prod_encard, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← (Set.finite_coe_ofFn_eq (p i)).cast_ncard_eq, Set.ncard_coe_ofFn_eq]
    rw [hpi_ncard]
    have hpA : (List.ofFn p : Multiset (Multiset K)) =
        (List.ofFn (fun i ↦ (List.ofFn (A i) : Multiset K)) : Multiset (Multiset K)) := by
      simpa only [T, Set.mem_ofPred_eq, rowEntryMultiset_def] using hp
    obtain ⟨σ, rfl⟩ := Multiset.coe_ofFn_eq_iff_exists_perm.mp hpA
    exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  let t : Finset (Fin m → Multiset K) := hT_fin.toFinset
  let f : (Fin m → Multiset K) → Finset (Matrix (Fin m) (Fin n) K) := fun p ↦ (hF_fin p).toFinset
  have hunion :
      (↑(t.biUnion f) : Set (Matrix (Fin m) (Fin n) K)) =
        { B : Matrix (Fin m) (Fin n) K | rowEntryMultiset B = rowEntryMultiset A } := by
    ext B
    simp only [Finset.mem_coe, Finset.mem_biUnion, t, f, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, T, F, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨?_, fun hB ↦ ?_⟩
    · rintro ⟨p, hp, B', hB', rfl⟩
      have heq : (fun i ↦ (List.ofFn ((Matrix.of B') i) : Multiset K)) = p := funext hB'
      rw [rowEntryMultiset_def, heq, hp]
    · refine ⟨fun i ↦ (List.ofFn (B i) : Multiset K), ?_, Matrix.of.symm B, fun _ ↦ rfl,
        Matrix.of.apply_symm_apply B⟩
      rwa [← rowEntryMultiset_def]
  have hdisj : (t : Set (Fin m → Multiset K)).PairwiseDisjoint f := by
    intro p₁ _ p₂ _ hne
    change Disjoint (f p₁) (f p₂)
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    rw [Set.Finite.mem_toFinset] at hB₁ hB₂
    rcases hB₁ with ⟨B₁, hB₁, rfl⟩
    rcases hB₂ with ⟨B₂, hB₂, hB_eq⟩
    have hB₁₂ : B₁ = B₂ := Matrix.of.injective hB_eq.symm
    subst hB₁₂
    exact hne (funext fun i ↦ (hB₁ i (Set.mem_univ i)).symm.trans (hB₂ i (Set.mem_univ i)))
  rw [← hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  have hsum : ∑ p ∈ t, (f p).card =
      ∑ _p ∈ t, ∏ i : Fin m,
        Nat.multisetChoose n (List.ofFn (A i) : Multiset K).multiplicityMultiset := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hF_ncard p (hT_fin.mem_toFinset.mp hp)
  rw [hsum, Finset.sum_const, smul_eq_mul]
  have ht_card : t.card = Nat.multisetChoose m (rowEntryMultiset A).multiplicityMultiset := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact Set.ncard_coe_ofFn_eq (rowEntryMultiset A)
  rw [ht_card]

/-- For an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$, the row equivalence class
$[A]_{\mathrm{r}}$ of any matrix $A \in \mathcal{X}$ has exact cardinality
`rowClassWeightedMultinomial m V ⟦a⟧`. -/
theorem ncard_rowEntrySetoid_class {V : Set (Fin n → K)} (hV_symm : IsSymmGroupInvariant V)
    (a : ↥(rowMatrixSet m V)) :
    { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowEntrySetoid m V)) = ⟦a⟧ }.ncard =
      rowClassWeightedMultinomial m V ⟦a⟧ := by
  have himg :
      Subtype.val ''
          { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowEntrySetoid m V)) = ⟦a⟧ } =
        { B : Matrix (Fin m) (Fin n) K | rowEntryMultiset B = rowEntryMultiset a.1 } := by
    ext B
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, fun hB ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact rowEntryEquiv_iff.mp (equiv_rowEntrySetoid_iff.mp (Quotient.exact hx))
    · have hB_mem : B ∈ rowMatrixSet m V :=
        mem_rowMatrixSet_of_rowEntryEquiv hV_symm a.2 (rowEntryEquiv_iff.mpr hB)
      exact ⟨⟨B, hB_mem⟩,
        Quotient.sound (equiv_rowEntrySetoid_iff.mpr (rowEntryEquiv_iff.mpr hB)), rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, ncard_rowEntryMultiset_eq,
    rowClassWeightedMultinomial_mk]

/-- For any finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$, the power
$s^m$ equals the finitely supported sum of `rowClassWeightedMultinomial m V q` over all row
equivalence classes $q \in \mathcal{X}/{\overset{\mathrm{r}}{\sim}}$. -/
theorem pow_eq_finsum_rowEntrySetoid_weighted {s : ℕ} {V : Set (Fin n → K)} (hV_fin : V.Finite)
    (hV_symm : IsSymmGroupInvariant V) (hs : V.ncard = s) :
    s ^ m = ∑ᶠ q : Quotient (rowEntrySetoid m V), rowClassWeightedMultinomial m V q := by
  rw [pow_eq_finsum_quotient_ncard hV_fin hs (rowEntrySetoid m V)]
  refine finsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn with
  | h a => exact ncard_rowEntrySetoid_class hV_symm a

private lemma multisetChoose_ofFn_multiplicityMultiset (v : Fin n → K) :
    Nat.multisetChoose n (List.ofFn v : Multiset K).multiplicityMultiset =
      (List.ofFn v : Multiset K).multiplicityMultiset.multinomial :=
  Nat.multisetChoose_of_sum_eq (by simp)

private lemma multisetChoose_ofFn_eq_one_iff (v : Fin n → K) :
    Nat.multisetChoose n (List.ofFn v : Multiset K).multiplicityMultiset = 1 ↔
      ∀ j₁ j₂ : Fin n, v j₁ = v j₂ := by
  rw [multisetChoose_ofFn_multiplicityMultiset,
    Multiset.multinomial_multiplicityMultiset_eq_one_iff]
  simp only [Multiset.mem_coe, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

/-- When $V \subseteq K^n$ is $\mathcal{S}_n$-invariant and every vector in $V$ has constant
coordinates, each row equivalence class $[A]_{\mathrm{r}}$ has cardinality equal to the
monotone-within-fiber row-permutation count $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}$. -/
theorem ncard_rowEntrySetoid_class_of_const {V : Set (Fin n → K)}
    (hV_symm : IsSymmGroupInvariant V) (hconst : ∀ r ∈ V, ∀ j₁ j₂ : Fin n, r j₁ = r j₂)
    (a : ↥(rowMatrixSet m V)) :
    { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowEntrySetoid m V)) = ⟦a⟧ }.ncard =
      rowClassMultinomial m V ⟦a⟧ := by
  rw [ncard_rowEntrySetoid_class hV_symm a, rowClassWeightedMultinomial_mk, rowClassMultinomial_mk]
  have hprod :
      (∏ i : Fin m, Nat.multisetChoose n (List.ofFn (a.1 i) : Multiset K).multiplicityMultiset) =
        1 :=
    Finset.prod_eq_one fun i _ ↦
      (multisetChoose_ofFn_eq_one_iff (a.1 i)).mpr (hconst (a.1 i) (mem_rowMatrixSet.mp a.2 i))
  rw [hprod, mul_one]

private lemma pow_eq_finsum_rowEntrySetoid_of_const {s : ℕ} {V : Set (Fin n → K)}
    (hV_fin : V.Finite) (hV_symm : IsSymmGroupInvariant V) (hs : V.ncard = s)
    (hconst : ∀ r ∈ V, ∀ j₁ j₂ : Fin n, r j₁ = r j₂) :
    s ^ m = ∑ᶠ q : Quotient (rowEntrySetoid m V), rowClassMultinomial m V q := by
  rw [pow_eq_finsum_quotient_ncard hV_fin hs (rowEntrySetoid m V)]
  refine finsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn with
  | h a => exact ncard_rowEntrySetoid_class_of_const hV_symm hconst a

/-- For $m > 0$ and any finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$, the unweighted
row multinomial sum equals $|V|^m$ if and only if every vector $r \in V$ has constant
coordinates. -/
theorem pow_eq_finsum_rowEntrySetoid_iff (hm : 0 < m) {V : Set (Fin n → K)} (hV_fin : V.Finite)
    (hV_symm : IsSymmGroupInvariant V) :
    (V.ncard ^ m = ∑ᶠ q : Quotient (rowEntrySetoid m V), rowClassMultinomial m V q) ↔
      ∀ r ∈ V, ∀ j₁ j₂ : Fin n, r j₁ = r j₂ := by
  refine ⟨fun heq r hr ↦ ?_, pow_eq_finsum_rowEntrySetoid_of_const hV_fin hV_symm rfl⟩
  classical
  have : Finite (Quotient (rowEntrySetoid m V)) :=
    finite_quotient_rowMatrixSet hV_fin (rowEntrySetoid m V)
  cases nonempty_fintype (Quotient (rowEntrySetoid m V))
  have hw := pow_eq_finsum_rowEntrySetoid_weighted (m := m) hV_fin hV_symm (s := V.ncard) rfl
  rw [heq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hw
  have hle : ∀ q : Quotient (rowEntrySetoid m V),
      rowClassMultinomial m V q ≤ rowClassWeightedMultinomial m V q := by
    intro q
    induction q using Quotient.inductionOn with
    | h b =>
      rw [rowClassMultinomial_mk, rowClassWeightedMultinomial_mk]
      have hprod_ge : 1 ≤ ∏ i : Fin m,
          Nat.multisetChoose n (List.ofFn (b.1 i) : Multiset K).multiplicityMultiset :=
        Finset.one_le_prod fun i _ ↦ by
          rw [multisetChoose_ofFn_multiplicityMultiset]
          exact Multiset.one_le_multinomial_multiplicityMultiset _
      exact Nat.le_mul_of_pos_right _ hprod_ge
  have hall_eq : ∀ q ∈ (Finset.univ : Finset (Quotient (rowEntrySetoid m V))),
      rowClassMultinomial m V q = rowClassWeightedMultinomial m V q :=
    (Finset.sum_eq_sum_iff_of_le fun q _ ↦ hle q).mp hw
  let A : Matrix (Fin m) (Fin n) K := Matrix.of (fun _ : Fin m ↦ r)
  have hA : A ∈ rowMatrixSet m V := mem_rowMatrixSet.mpr fun _ ↦ hr
  have hq := hall_eq ⟦⟨A, hA⟩⟧ (Finset.mem_univ _)
  rw [rowClassMultinomial_mk, rowClassWeightedMultinomial_mk] at hq
  have hpos : 0 < Nat.multisetChoose m (rowEntryMultiset A).multiplicityMultiset := by
    rw [Nat.multisetChoose_pos_iff, Multiset.sum_multiplicityMultiset, card_rowEntryMultiset]
  have hprod_eq_one :
      (∏ _ : Fin m, Nat.multisetChoose n (List.ofFn r : Multiset K).multiplicityMultiset) = 1 :=
    Nat.eq_of_mul_eq_mul_left hpos (hq.symm.trans (mul_one _).symm)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.pow_eq_one] at hprod_eq_one
  have hone : Nat.multisetChoose n (List.ofFn r : Multiset K).multiplicityMultiset = 1 :=
    hprod_eq_one.resolve_right hm.ne'
  exact (multisetChoose_ofFn_eq_one_iff r).mp hone

private lemma isSymmGroupInvariant_pair_one_zero :
    IsSymmGroupInvariant ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)) := by
  rw [isSymmGroupInvariant_iff]
  intro r hr σ
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hr with rfl | rfl
  · by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := (hfin2 (σ 1)).resolve_left (fun h ↦ h01 (h0.trans h.symm))
      left; ext j; fin_cases j <;> simp [Function.comp_apply, h0, h1]
    · have h0' : σ 0 = 1 := (hfin2 (σ 0)).resolve_left h0
      have h1 : σ 1 = 0 := (hfin2 (σ 1)).resolve_right (fun h ↦ h01 (h0'.trans h.symm))
      right; ext j; fin_cases j <;> simp [Function.comp_apply, h0', h1]
  · by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := (hfin2 (σ 1)).resolve_left (fun h ↦ h01 (h0.trans h.symm))
      right; ext j; fin_cases j <;> simp [Function.comp_apply, h0, h1]
    · have h0' : σ 0 = 1 := (hfin2 (σ 0)).resolve_left h0
      have h1 : σ 1 = 0 := (hfin2 (σ 1)).resolve_right (fun h ↦ h01 (h0'.trans h.symm))
      left; ext j; fin_cases j <;> simp [Function.comp_apply, h0', h1]

/-- Single-class counterexample to the Section 2 proof equality $|[A]_{\mathrm{r}}| =
\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}$: over the finite $\mathcal{S}_2$-invariant set
$V = \{(1, 0), (0, 1)\} \subseteq (\mathrm{Fin}\,2)^2$ of cardinality $2$ at $m = 1$, the matrix
$A = (1, 0)$ satisfies $|[A]_{\mathrm{r}}| = 2$ whereas `rowClassMultinomial 1 V ⟦A⟧ = 1`. -/
theorem not_ncard_rowEntrySetoid_class_eq_rowClassMultinomial :
    ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)).Finite ∧
      IsSymmGroupInvariant ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)) ∧
      ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)).ncard = 2 ∧
      ∃ (hA : (Matrix.of fun (_ : Fin 1) ↦ (![1, 0] : Fin 2 → Fin 2)) ∈
          rowMatrixSet 1 ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2))),
        { x : ↥(rowMatrixSet 1 ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2))) |
            (⟦x⟧ : Quotient (rowEntrySetoid 1 ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)))) =
              ⟦⟨Matrix.of fun (_ : Fin 1) ↦ (![1, 0] : Fin 2 → Fin 2), hA⟩⟧ }.ncard = 2 ∧
        rowClassMultinomial 1 ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2))
          ⟦⟨Matrix.of fun (_ : Fin 1) ↦ (![1, 0] : Fin 2 → Fin 2), hA⟩⟧ = 1 := by
  let V : Set (Fin 2 → Fin 2) := {![1, 0], ![0, 1]}
  let A : Matrix (Fin 1) (Fin 2) (Fin 2) := Matrix.of fun _ ↦ ![1, 0]
  have hfin : V.Finite := Set.toFinite V
  have hsymm : IsSymmGroupInvariant V := isSymmGroupInvariant_pair_one_zero
  have hcard : V.ncard = 2 := by
    refine Set.ncard_pair fun h ↦ ?_
    have h0 := congr_fun h 0
    simp at h0
  have hA : A ∈ rowMatrixSet 1 V := mem_rowMatrixSet.mpr fun _ ↦ Set.mem_insert _ _
  refine ⟨hfin, hsymm, hcard, hA, ?_, ?_⟩
  · rw [ncard_rowEntrySetoid_class hsymm ⟨A, hA⟩, rowClassWeightedMultinomial_mk]
    dsimp only
    have hm1 : (rowEntryMultiset A).multiplicityMultiset = {1} := by
      have hre : rowEntryMultiset A = {({(1 : Fin 2), 0} : Multiset (Fin 2))} := by
        rw [rowEntryMultiset_def, List.ofFn_succ, List.ofFn_zero]
        simp only [A, Matrix.of_apply, List.ofFn_succ, List.ofFn_zero, Fin.isValue]
        rfl
      rw [hre, Multiset.multiplicityMultiset_singleton]
    have hm2 : (List.ofFn (A 0) : Multiset (Fin 2)).multiplicityMultiset = {1, 1} := by
      rw [Multiset.multiplicityMultiset_def]
      decide
    rw [hm1, Nat.multisetChoose_of_sum_eq (by decide), Multiset.multinomial_singleton,
      Finset.univ_unique, Finset.prod_singleton]
    change 1 * Nat.multisetChoose 2 (List.ofFn (A 0) : Multiset (Fin 2)).multiplicityMultiset = 2
    rw [hm2, Nat.multisetChoose_eq_factorial_div (by decide)]
    decide
  · rw [rowClassMultinomial_mk]
    dsimp only
    have hm1 : (rowEntryMultiset A).multiplicityMultiset = {1} := by
      have hre : rowEntryMultiset A = {({(1 : Fin 2), 0} : Multiset (Fin 2))} := by
        rw [rowEntryMultiset_def, List.ofFn_succ, List.ofFn_zero]
        simp only [A, Matrix.of_apply, List.ofFn_succ, List.ofFn_zero, Fin.isValue]
        rfl
      rw [hre, Multiset.multiplicityMultiset_singleton]
    rw [hm1, Nat.multisetChoose_of_sum_eq (by decide), Multiset.multinomial_singleton]

/-- On the finite $\mathcal{S}_2$-invariant subset $V = \{(1, 0), (0, 1)\} \subseteq
(\mathrm{Fin}\,2)^2$ of cardinality $2$, the unweighted row multinomial sum at $m = 1$ differs
from $|V|^1 = 2$. -/
theorem not_pow_eq_finsum_rowEntrySetoid_pair :
    ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)).Finite ∧
      IsSymmGroupInvariant ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)) ∧
      ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)).ncard = 2 ∧
      ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)).ncard ^ 1 ≠
        ∑ᶠ q : Quotient (rowEntrySetoid 1 ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2))),
          rowClassMultinomial 1 ({![1, 0], ![0, 1]} : Set (Fin 2 → Fin 2)) q := by
  let V : Set (Fin 2 → Fin 2) := {![1, 0], ![0, 1]}
  have hfin : V.Finite := Set.toFinite V
  have hsymm : IsSymmGroupInvariant V := isSymmGroupInvariant_pair_one_zero
  have hcard : V.ncard = 2 := by
    refine Set.ncard_pair fun h ↦ ?_
    have h0 := congr_fun h 0
    simp at h0
  have hne : V.ncard ^ 1 ≠
      ∑ᶠ q : Quotient (rowEntrySetoid 1 V), rowClassMultinomial 1 V q := by
    intro heq
    have hconst := (pow_eq_finsum_rowEntrySetoid_iff Nat.zero_lt_one hfin hsymm).mp heq
    have h01 := hconst ![1, 0] (Set.mem_insert _ _) 0 1
    simp at h01
  exact ⟨hfin, hsymm, hcard, hne⟩

/-- Given an embedding $\iota : \mathrm{Fin}\,s \hookrightarrow K$, there exist $n > 0$ and a
finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ such that $s^m$ equals the
unweighted row multinomial sum over $\mathcal{X}/{\overset{\mathrm{r}}{\sim}}$. -/
theorem exists_row_f_identity_of_embedding {m s : ℕ} (ι : Fin s ↪ K) :
    ∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (rowEntrySetoid m V), rowClassMultinomial m V q := by
  let V : Set (Fin 1 → K) := Function.const (Fin 1) '' Set.range ι
  have hV_fin : V.Finite := (Set.finite_range ι).image _
  have hV_symm : IsSymmGroupInvariant V := isSymmGroupInvariant_const_image (Set.range ι)
  have hconst_inj : Function.Injective (Function.const (Fin 1) : K → Fin 1 → K) :=
    fun _ _ h ↦ congr_fun h 0
  have hV_card : V.ncard = s := by
    rw [Set.ncard_image_of_injective _ hconst_inj, ← Set.image_univ,
      Set.ncard_image_of_injective _ ι.injective, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hconst : ∀ r ∈ V, ∀ j₁ j₂ : Fin 1, r j₁ = r j₂ :=
    fun r _ j₁ j₂ ↦ congr_arg r (Subsingleton.elim j₁ j₂)
  exact ⟨1, Nat.zero_lt_one, V, hV_fin, hV_symm, hV_card,
    pow_eq_finsum_rowEntrySetoid_of_const hV_fin hV_symm hV_card hconst⟩

/-- For $m > 0$ and any natural number $s$, there exist $n > 0$ and a finite
$\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ satisfying the unweighted row
multinomial identity for $s^m$ if and only if $\mathrm{Fin}\,s$ embeds into $K$. -/
theorem exists_row_f_identity_iff {m s : ℕ} (hm : 0 < m) :
    (∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (rowEntrySetoid m V), rowClassMultinomial m V q) ↔
      Nonempty (Fin s ↪ K) := by
  refine ⟨?_, fun ⟨ι⟩ ↦ exists_row_f_identity_of_embedding ι⟩
  rintro ⟨n, hn, V, hV_fin, hV_symm, hcard, heq⟩
  rw [← hcard] at heq
  have hconst := (pow_eq_finsum_rowEntrySetoid_iff hm hV_fin hV_symm).mp heq
  let ev : ↥V → K := fun r ↦ r.1 ⟨0, hn⟩
  have hev : Function.Injective ev := fun r₁ r₂ h ↦
    Subtype.ext (funext fun j ↦
      (hconst r₁.1 r₁.2 j ⟨0, hn⟩).trans (h.trans (hconst r₂.1 r₂.2 ⟨0, hn⟩ j)))
  let _ : Fintype ↥V := hV_fin.fintype
  have hcard_coe : Fintype.card ↥V = s := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  exact ⟨(Fintype.equivFinOfCardEq hcard_coe).symm.toEmbedding.trans ⟨ev, hev⟩⟩

/-- Over the nontrivial carrier $K = \mathrm{Fin}\,2$, no positive integer $n$ admits a finite
$\mathcal{S}_n$-invariant subset $V \subseteq K^n$ of cardinality $s = 3$ satisfying the unweighted
row multinomial identity at $m = 1$. -/
theorem not_exists_row_f_identity_fin_two :
    ¬ ∃ n > 0, ∃ V : Set (Fin n → Fin 2), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = 3 ∧
      3 ^ 1 = ∑ᶠ q : Quotient (rowEntrySetoid 1 V), rowClassMultinomial 1 V q := by
  rw [exists_row_f_identity_iff Nat.zero_lt_one]
  rintro ⟨ι⟩
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) :=
    Fintype.card_le_of_injective ι ι.injective
  simp at hle

end RowIdentity

end Papers.arxiv_2603_17332
