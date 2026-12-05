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
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_17332.MatrixSpace

/-!
# Product and Group-Symmetric Multinomial Matrix Identities

This module formalizes the combined row-and-column product multinomial identity and the
group-symmetric row-and-column multinomial identity studied in Sections 3 and 4 of Shoichi Kamada
(`arXiv:2603.17332`), together with exact equivalence-class cardinalities, sharp fixed-$V$ and
existential characterizations, parity obstructions over groups without elements of order $2$, and
concrete counterexamples delimiting the valid domain of each identity, inside
`namespace Papers.arxiv_2603_17332`.

For a subset $V \subseteq K^n$ and $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$, both combined
relations $\overset{\mathrm{r,c}}{\sim}$ (`rowColSetoid`) and $\overset{\mathrm{rs,c}}{\sim}$
(`rowSymColSetoid`) coincide with column-multiset equivalence $\overset{\mathrm{c}}{\sim}$. When
$V$ is $\mathcal{S}_n$-invariant, every equivalence class $[A]_{\mathrm{r,c}}$ or
$[A]_{\mathrm{rs,c}}$ therefore has cardinality $\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$, and we
characterize precisely when the extra factors $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}$ and
$2^{t(A)}$ equal $1$ across $\mathcal{X}$.

## Main declarations

- **Combined row-column product identity**: `rowColClassTerm`, `rowColClassTerm_def`,
  `rowColClassTerm_mk`, `ncard_rowColSetoid_class`, `pow_eq_finsum_rowColSetoid_of_singleOrbit`,
  `pow_eq_finsum_rowColSetoid_iff`, `not_ncard_rowColSetoid_class_eq_rowColClassTerm`,
  `not_pow_eq_finsum_rowColSetoid_int_pair`, `not_exists_row_col_identity_unit`,
  `exists_row_col_identity_of_nontrivial`, `exists_row_col_identity_iff`.
- **Group-symmetric row-column identity**: `rowSymColClassTerm`, `rowSymColClassTerm_def`,
  `rowSymColClassTerm_mk`, `ncard_rowSymColSetoid_class`,
  `pow_eq_finsum_rowSymColSetoid_of_selfInv_singleOrbit`, `pow_eq_finsum_rowSymColSetoid_iff`,
  `even_multinomial_multiplicityMultiset_of_no_orderTwo`,
  `not_exists_row_sym_col_identity_of_no_orderTwo_odd`,
  `not_exists_row_sym_col_identity_zmod_three`,
  `exists_row_sym_col_identity_of_orderTwo`, `exists_row_sym_col_identity_iff`,
  `mem_rowCol_sign_subset_rowSymCol_iff`, `not_rowSymCol_class_eq_biUnion_sign`.

## Source correspondence

- Section 3, `\label{thm:row_col_identity}` and `\label{eq:the_cardinality_r_c}`:
  `rowColClassTerm`, `rowColClassTerm_def`, `rowColClassTerm_mk`, `ncard_rowColSetoid_class`,
  `pow_eq_finsum_rowColSetoid_of_singleOrbit`, `pow_eq_finsum_rowColSetoid_iff`,
  `not_ncard_rowColSetoid_class_eq_rowColClassTerm`, `not_pow_eq_finsum_rowColSetoid_int_pair`,
  `not_exists_row_col_identity_unit`, `exists_row_col_identity_of_nontrivial`,
  `exists_row_col_identity_iff`.
- Section 4, `\label{thm:row_sym_col_identity}` and proof union claim (lines 691--706):
  `rowSymColClassTerm`, `rowSymColClassTerm_def`, `rowSymColClassTerm_mk`,
  `ncard_rowSymColSetoid_class`, `pow_eq_finsum_rowSymColSetoid_of_selfInv_singleOrbit`,
  `pow_eq_finsum_rowSymColSetoid_iff`, `even_multinomial_multiplicityMultiset_of_no_orderTwo`,
  `not_exists_row_sym_col_identity_of_no_orderTwo_odd`,
  `not_exists_row_sym_col_identity_zmod_three`,
  `exists_row_sym_col_identity_of_orderTwo`, `exists_row_sym_col_identity_iff`,
  `mem_rowCol_sign_subset_rowSymCol_iff`, `not_rowSymCol_class_eq_biUnion_sign`.

## Formalization Notes

1. In Section 3, because
   $A \overset{\mathrm{c}}{\sim} B \iff A \overset{\mathrm{r,c}}{\sim} B$, every equivalence class
   satisfies $|[A]_{\mathrm{r,c}}| = |[A]_{\mathrm{c}}| = \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$
   rather than $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}
   \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$ whenever
   $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))} > 1$ (`ncard_rowColSetoid_class`). Thus for
   $m \ge 1$, the product identity holds on a fixed finite $\mathcal{S}_n$-invariant subset
   $V \subseteq K^n$ if and only if $m = 1$ or $V$ consists of a single $\mathcal{S}_n$-orbit
   (`pow_eq_finsum_rowColSetoid_iff`, with multi-orbit witness
   `not_pow_eq_finsum_rowColSetoid_int_pair`); existentially over $n > 0$ and $V \subseteq K^n$, it
   holds if and only if $s = 1$ or $|K| \ge 2$ (`Nontrivial K`, `exists_row_col_identity_iff`),
   failing when $|K| = 1$ and $s \ge 2$ (`not_exists_row_col_identity_unit`).
2. In Section 4, because
   $A \overset{\mathrm{c}}{\sim} B \iff A \overset{\mathrm{rs,c}}{\sim} B$, every equivalence class
   satisfies $|[A]_{\mathrm{rs,c}}| = \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$
   (`ncard_rowSymColSetoid_class`), so for $m \ge 1$ the formula with
   $2^{t(A)}\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$
   holds on a fixed finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ if and only if every
   $\mathbf{r} \in V$ satisfies $f(\mathbf{r}) = f(\mathbf{r}^{-1})$ and either $m = 1$ or $V$
   consists of a single $\mathcal{S}_n$-orbit (`pow_eq_finsum_rowSymColSetoid_iff`). Over any group
   $K$ without elements of order $2$, every inversion-invariant multiset containing a non-identity
   element pairs $\{g, g^{-1}\}$ with equal positive multiplicity $b \ge 1$ and therefore has even
   multinomial coefficient (`even_multinomial_multiplicityMultiset_of_no_orderTwo`), so for
   $m \ge 2$ and odd $s \ge 3$ no $n > 0$ and finite $\mathcal{S}_n$-invariant $V \subseteq K^n$ of
   cardinality $s$ satisfies the identity (`not_exists_row_sym_col_identity_of_no_orderTwo_odd`; in
   particular for $K = \mathrm{Multiplicative}(\mathrm{ZMod}\,3)$, $m = 2$, and $s = 3$,
   `not_exists_row_sym_col_identity_zmod_three`), whereas existence holds for all $m$ and $s > 0$
   whenever $K$ contains an element of order $2$ (`exists_row_sym_col_identity_of_orderTwo`).
-/

public section

namespace Papers.arxiv_2603_17332

open PaperLib
open scoped Matrix Nat

section Helpers

private lemma eq_of_sum_eq_of_le {α : Type*} (s : Finset α) {f g : α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := by
  classical
  induction s using Finset.cons_induction with
  | empty => intro _ hx; exact False.elim (Finset.notMem_empty _ hx)
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.sum_cons] at hsum
    have ha : f a ≤ g a := hle a (Finset.mem_cons_self a t)
    have ht_le : ∑ x ∈ t, f x ≤ ∑ x ∈ t, g x :=
      Finset.sum_le_sum fun x hx ↦ hle x (Finset.mem_cons_of_mem hx)
    have ha_eq : f a = g a := by omega
    have ht_eq : ∑ x ∈ t, f x = ∑ x ∈ t, g x := by omega
    intro x hx
    rcases Finset.mem_cons.mp hx with rfl | hxt
    · exact ha_eq
    · exact ih (fun y hy ↦ hle y (Finset.mem_cons_of_mem hy)) ht_eq x hxt

private lemma ncard_colEquiv_subtype {m n : ℕ} {K : Type*} {V : Set (Fin n → K)}
    (hV_symm : IsSymmGroupInvariant V) (a : ↥(rowMatrixSet m V)) :
    { x : ↥(rowMatrixSet m V) | ColEquiv x.1 a.1 }.ncard =
      Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset := by
  let φ : ↥(rowMatrixSet m V) → (Fin n → Fin m → K) := fun x ↦ x.1ᵀ
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (Matrix.ext fun i j ↦ congr_fun (congr_fun hxy j) i)
  have himg : φ '' { x : ↥(rowMatrixSet m V) | ColEquiv x.1 a.1 } =
      { c : Fin n → Fin m → K | (List.ofFn c : Multiset (Fin m → K)) = colMultiset a.1 } := by
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq, colEquiv_iff]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← colMultiset_def]
      exact hx
    · let B : Matrix (Fin m) (Fin n) K := Matrix.of fun i j ↦ c j i
      have hB_tr : (Bᵀ : Fin n → Fin m → K) = c := rfl
      have hBc : colMultiset B = colMultiset a.1 := by
        rw [colMultiset_def, hB_tr, hc]
      have hB_mem : B ∈ rowMatrixSet m V :=
        mem_rowMatrixSet_of_colEquiv hV_symm a.2 (colEquiv_iff.mpr hBc)
      exact ⟨⟨B, hB_mem⟩, hBc, hB_tr⟩
  rw [← Set.ncard_image_of_injective _ hφ_inj, himg, Set.ncard_coe_ofFn_eq]

private lemma multisetChoose_colMultiset_pos {m n : ℕ} {K : Type*} (A : Matrix (Fin m) (Fin n) K) :
    0 < Nat.multisetChoose n (colMultiset A).multiplicityMultiset := by
  rw [Nat.multisetChoose_pos_iff, Multiset.sum_multiplicityMultiset, card_colMultiset]

private lemma multisetChoose_rowEntryMultiset_eq_multinomial {m n : ℕ} {K : Type*}
    (A : Matrix (Fin m) (Fin n) K) :
    Nat.multisetChoose m (rowEntryMultiset A).multiplicityMultiset =
      (rowEntryMultiset A).multiplicityMultiset.multinomial :=
  Nat.multisetChoose_of_sum_eq
    ((Multiset.sum_multiplicityMultiset _).trans (card_rowEntryMultiset A))

private lemma multisetChoose_rowEntryMultiset_eq_one_of_singleOrbit {m n : ℕ} {K : Type*}
    {V : Set (Fin n → K)}
    (horb : ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K))
    (a : ↥(rowMatrixSet m V)) :
    Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset = 1 := by
  rw [multisetChoose_rowEntryMultiset_eq_multinomial,
    Multiset.multinomial_multiplicityMultiset_eq_one_iff, rowEntryMultiset_def]
  intro s₁ hs₁ s₂ hs₂
  rw [Multiset.mem_coe, List.mem_ofFn] at hs₁ hs₂
  rcases hs₁ with ⟨i₁, rfl⟩
  rcases hs₂ with ⟨i₂, rfl⟩
  exact horb (a.1 i₁) (mem_rowMatrixSet.mp a.2 i₁) (a.1 i₂) (mem_rowMatrixSet.mp a.2 i₂)

private lemma multisetChoose_rowEntryMultiset_eq_one_of_one_or_singleOrbit {m n : ℕ} {K : Type*}
    {V : Set (Fin n → K)}
    (h : m = 1 ∨ ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K))
    (a : ↥(rowMatrixSet m V)) :
    Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset = 1 := by
  rcases h with rfl | horb
  · rw [multisetChoose_rowEntryMultiset_eq_multinomial]
    obtain ⟨s, hs⟩ := Multiset.card_eq_one.mp (card_rowEntryMultiset a.1)
    rw [hs, Multiset.multiplicityMultiset_singleton, Multiset.multinomial_singleton]
  · exact multisetChoose_rowEntryMultiset_eq_one_of_singleOrbit horb a

private lemma singleOrbit_of_multinomial_rowEntryMultiset_eq_one {m n : ℕ} {K : Type*}
    {V : Set (Fin n → K)} (hm : 2 ≤ m)
    (hall : ∀ a : ↥(rowMatrixSet m V),
      (rowEntryMultiset a.1).multiplicityMultiset.multinomial = 1) :
    ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) := by
  intro r₁ hr₁ r₂ hr₂
  let A : Matrix (Fin m) (Fin n) K := Matrix.of fun i : Fin m ↦ if i.1 = 0 then r₁ else r₂
  have hA : A ∈ rowMatrixSet m V := by
    rw [mem_rowMatrixSet]
    intro i
    change (if i.1 = 0 then r₁ else r₂) ∈ V
    split_ifs <;> assumption
  have h1 := (Multiset.multinomial_multiplicityMultiset_eq_one_iff _).mp (hall ⟨A, hA⟩)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hmem₀ : (List.ofFn (A i₀) : Multiset K) ∈ rowEntryMultiset A := by
    rw [rowEntryMultiset_def, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i₀, rfl⟩
  have hmem₁ : (List.ofFn (A i₁) : Multiset K) ∈ rowEntryMultiset A := by
    rw [rowEntryMultiset_def, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i₁, rfl⟩
  have heq := h1 _ hmem₀ _ hmem₁
  have hA₀ : A i₀ = r₁ := rfl
  have hA₁ : A i₁ = r₂ := rfl
  rwa [hA₀, hA₁] at heq

private lemma indicatorOrbit_props {s : ℕ} {K : Type*} {a b : K} (hab : a ≠ b) :
    (Set.range (fun i j : Fin s ↦ if j = i then b else a)).Finite ∧
      IsSymmGroupInvariant (Set.range (fun i j : Fin s ↦ if j = i then b else a)) ∧
      (Set.range (fun i j : Fin s ↦ if j = i then b else a)).ncard = s ∧
      ∀ r₁ ∈ Set.range (fun i j : Fin s ↦ if j = i then b else a),
        ∀ r₂ ∈ Set.range (fun i j : Fin s ↦ if j = i then b else a),
          (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) := by
  let g : Fin s → (Fin s → K) := fun i j ↦ if j = i then b else a
  have hcomp : ∀ (i : Fin s) (σ : Equiv.Perm (Fin s)), g i ∘ σ = g (σ.symm i) := fun i σ ↦ by
    ext j
    simp only [g, Function.comp_apply, ← σ.eq_symm_apply]
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ by
    by_contra hne
    have heval := congr_fun h i₁
    simp only [g, ↓reduceIte, hne] at heval
    exact hab heval.symm
  refine ⟨Set.finite_range g, ?_, ?_, ?_⟩
  · rw [isSymmGroupInvariant_iff]
    rintro _ ⟨i, rfl⟩ σ
    exact ⟨σ.symm i, (hcomp i σ).symm⟩
  · rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hg_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    change (List.ofFn (g i₁) : Multiset K) = (List.ofFn (g i₂) : Multiset K)
    have hswap : g i₁ = g i₂ ∘ Equiv.swap i₁ i₂ := by
      rw [hcomp, Equiv.symm_swap, Equiv.swap_apply_right]
    rw [hswap, Multiset.coe_ofFn_comp_perm]

end Helpers

/-! ### Combined row-column product identity -/

section RowColIdentity

variable {m n : ℕ} {K : Type*}

/-- Product $\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))} \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$
assigned to an equivalence class $[A]_{\mathrm{r,c}} \in
\mathcal{X}/{\overset{\mathrm{r,c}}{\sim}}$ in `Quotient (rowColSetoid m V)`. -/
noncomputable def rowColClassTerm (m : ℕ) (V : Set (Fin n → K)) :
    Quotient (rowColSetoid m V) → ℕ :=
  Quotient.lift
    (fun a ↦ Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
      Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset)
    (fun _ _ h ↦ by
      obtain ⟨hr, hc⟩ := rowColEquiv_iff.mp (rowColSetoid_rel_iff.mp h)
      rw [rowEntryEquiv_iff.mp hr, colEquiv_iff.mp hc])

/-- Unfolding identity for `rowColClassTerm` via `Quotient.lift`. -/
theorem rowColClassTerm_def (m : ℕ) (V : Set (Fin n → K)) (q : Quotient (rowColSetoid m V)) :
    rowColClassTerm m V q =
      Quotient.lift
        (fun a : ↥(rowMatrixSet m V) ↦
          Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
            Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset)
        (fun _ _ h ↦ by
          obtain ⟨hr, hc⟩ := rowColEquiv_iff.mp (rowColSetoid_rel_iff.mp h)
          rw [rowEntryEquiv_iff.mp hr, colEquiv_iff.mp hc])
        q := by
  unfold rowColClassTerm; rfl

@[simp, grind =]
theorem rowColClassTerm_mk {V : Set (Fin n → K)} (a : ↥(rowMatrixSet m V)) :
    rowColClassTerm m V (⟦a⟧ : Quotient (rowColSetoid m V)) =
      Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
        Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset := by
  rw [rowColClassTerm_def]; rfl

/-- For an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$, the equivalence class
$[A]_{\mathrm{r,c}}$ of $A \in \mathcal{X}$ in `Quotient (rowColSetoid m V)` has cardinality
$\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$. -/
theorem ncard_rowColSetoid_class {V : Set (Fin n → K)} (hV_symm : IsSymmGroupInvariant V)
    (a : ↥(rowMatrixSet m V)) :
    { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowColSetoid m V)) = ⟦a⟧ }.ncard =
      Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset := by
  have hset : { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowColSetoid m V)) = ⟦a⟧ } =
      { x : ↥(rowMatrixSet m V) | ColEquiv x.1 a.1 } := by
    ext x
    simp only [Set.mem_ofPred_eq, Quotient.eq, equiv_rowColSetoid_iff, rowColEquiv_iff_colEquiv]
  rw [hset]
  exact ncard_colEquiv_subtype hV_symm a

/-- If $V \subseteq K^n$ is a finite $\mathcal{S}_n$-invariant subset of cardinality $s$ whose
vectors all share the same entry multiset (a single $\mathcal{S}_n$-orbit), then $s^m$ equals the
sum of `rowColClassTerm m V` over `Quotient (rowColSetoid m V)`. -/
theorem pow_eq_finsum_rowColSetoid_of_singleOrbit {s : ℕ} {V : Set (Fin n → K)}
    (hV_fin : V.Finite) (hV_symm : IsSymmGroupInvariant V)
    (horb : ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K))
    (hs : V.ncard = s) :
    s ^ m = ∑ᶠ q : Quotient (rowColSetoid m V), rowColClassTerm m V q := by
  rw [pow_eq_finsum_quotient_ncard hV_fin hs (rowColSetoid m V)]
  refine finsum_congr fun q ↦ Quotient.inductionOn q fun a ↦ ?_
  rw [ncard_rowColSetoid_class hV_symm a, rowColClassTerm_mk,
    multisetChoose_rowEntryMultiset_eq_one_of_singleOrbit horb a, one_mul]

/-- For $m > 0$ and a finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$, the product
formula $|V|^m = \sum_{[A]_{\mathrm{r,c}}} \binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}
\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$ holds if and only if $m = 1$ or all vectors in $V$ have
the same entry multiset. -/
theorem pow_eq_finsum_rowColSetoid_iff (hm : 0 < m) {V : Set (Fin n → K)} (hV_fin : V.Finite)
    (hV_symm : IsSymmGroupInvariant V) :
    (V.ncard ^ m = ∑ᶠ q : Quotient (rowColSetoid m V), rowColClassTerm m V q) ↔
      m = 1 ∨ ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_cases hm1 : m = 1
    · exact Or.inl hm1
    · refine Or.inr (singleOrbit_of_multinomial_rowEntryMultiset_eq_one (m := m) (by omega)
        fun a ↦ ?_)
      classical
      have : Finite (Quotient (rowColSetoid m V)) :=
        finite_quotient_rowMatrixSet hV_fin (rowColSetoid m V)
      cases nonempty_fintype (Quotient (rowColSetoid m V))
      let f : Quotient (rowColSetoid m V) → ℕ :=
        fun q ↦ { x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard
      let g : Quotient (rowColSetoid m V) → ℕ := rowColClassTerm m V
      have hle : ∀ q ∈ (Finset.univ : Finset (Quotient (rowColSetoid m V))), f q ≤ g q :=
        fun q _ ↦ Quotient.inductionOn q fun b ↦ by
          dsimp only [f, g]
          rw [ncard_rowColSetoid_class hV_symm b, rowColClassTerm_mk,
            multisetChoose_rowEntryMultiset_eq_multinomial]
          simpa only [one_mul] using Nat.mul_le_mul_right _
            (Multiset.one_le_multinomial_multiplicityMultiset _)
      have hsum : ∑ q, f q = ∑ q, g q := by
        have hpow := pow_eq_finsum_quotient_ncard hV_fin rfl (rowColSetoid m V)
        rw [hpow, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at heq
        exact heq
      have hfg := eq_of_sum_eq_of_le Finset.univ hle hsum ⟦a⟧ (Finset.mem_univ _)
      dsimp only [f, g] at hfg
      rw [ncard_rowColSetoid_class hV_symm a, rowColClassTerm_mk,
        multisetChoose_rowEntryMultiset_eq_multinomial] at hfg
      exact (Nat.eq_of_mul_eq_mul_right (multisetChoose_colMultiset_pos a.1)
        (by simpa only [one_mul] using hfg)).symm
  · rw [pow_eq_finsum_quotient_ncard hV_fin rfl (rowColSetoid m V)]
    refine finsum_congr fun q ↦ Quotient.inductionOn q fun a ↦ ?_
    rw [ncard_rowColSetoid_class hV_symm a, rowColClassTerm_mk,
      multisetChoose_rowEntryMultiset_eq_one_of_one_or_singleOrbit h a, one_mul]

/-- Multi-orbit counterexample on $K = \mathbb{Z}$ at $n = 1$ and $m = 2$: the two-element
$\mathcal{S}_1$-invariant set $V = \{(-1), (1)\} \subseteq \mathbb{Z}^1$ satisfies $|V| = 2$, yet
$2^2 \ne \sum_{[A]_{\mathrm{r,c}}} \binom{2}{\mathrm{Mult}(\mathrm{row}_f(A))}
\binom{1}{\mathrm{Mult}(\mathrm{col}(A))}$. -/
theorem not_pow_eq_finsum_rowColSetoid_int_pair :
    ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ)).Finite ∧
      IsSymmGroupInvariant ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ)) ∧
      ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ)).ncard = 2 ∧
      2 ^ 2 ≠ ∑ᶠ q : Quotient (rowColSetoid 2 ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ))),
        rowColClassTerm 2 ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ)) q := by
  let V₀ : Set (Fin 1 → ℤ) := {![(-1 : ℤ)], ![(1 : ℤ)]}
  have hfin : V₀.Finite := (Set.finite_singleton _).insert _
  have hsymm : IsSymmGroupInvariant V₀ := by
    rw [isSymmGroupInvariant_iff]
    intro r hr σ
    have hcomp : r ∘ σ = r := funext fun i ↦ congrArg r (Subsingleton.elim (σ i) i)
    rwa [hcomp]
  have hne_vec : (![(-1 : ℤ)] : Fin 1 → ℤ) ≠ ![(1 : ℤ)] := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  have hcard : V₀.ncard = 2 := Set.ncard_pair hne_vec
  refine ⟨hfin, hsymm, hcard, fun heq ↦ ?_⟩
  rw [← hcard] at heq
  rcases (pow_eq_finsum_rowColSetoid_iff (by omega) hfin hsymm).mp heq with h21 | horb
  · omega
  · have hm := horb ![(-1 : ℤ)] (Set.mem_insert _ _) ![(1 : ℤ)]
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmem : (-1 : ℤ) ∈ (List.ofFn ![(1 : ℤ)] : Multiset ℤ) := by
      rw [← hm, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨0, rfl⟩
    rw [Multiset.mem_coe, List.mem_ofFn] at hmem
    rcases hmem with ⟨i, hi⟩
    rw [Subsingleton.elim i 0] at hi
    norm_num at hi

/-- Single-class counterexample to the Section 3 proof formula $|[A]_{\mathrm{r,c}}| =
\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))}\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$: over
the finite $\mathcal{S}_1$-invariant set $V = \{(-1), (1)\} \subseteq \mathbb{Z}^1$ of cardinality
$2$ at $m = 2$, the matrix $A = \bigl(\begin{smallmatrix}-1 \\ 1\end{smallmatrix}\bigr)$ satisfies
$|[A]_{\mathrm{r,c}}| = 1$ whereas `rowColClassTerm 2 V ⟦A⟧ = 2`. -/
theorem not_ncard_rowColSetoid_class_eq_rowColClassTerm :
    ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ)).Finite ∧
      IsSymmGroupInvariant ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ)) ∧
      ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ)).ncard = 2 ∧
      ∃ (hA : (Matrix.of (fun i : Fin 2 ↦ fun _ : Fin 1 ↦ if i = 0 then (-1 : ℤ) else 1)) ∈
          rowMatrixSet 2 ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ))),
        { x : ↥(rowMatrixSet 2 ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ))) |
            (⟦x⟧ : Quotient (rowColSetoid 2 ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ)))) =
              ⟦⟨Matrix.of (fun i : Fin 2 ↦ fun _ : Fin 1 ↦ if i = 0 then (-1 : ℤ) else 1),
                hA⟩⟧ }.ncard = 1 ∧
        rowColClassTerm 2 ({![(-1 : ℤ)], ![(1 : ℤ)]} : Set (Fin 1 → ℤ))
          ⟦⟨Matrix.of (fun i : Fin 2 ↦ fun _ : Fin 1 ↦ if i = 0 then (-1 : ℤ) else 1), hA⟩⟧ =
          2 := by
  let V₀ : Set (Fin 1 → ℤ) := {![(-1 : ℤ)], ![(1 : ℤ)]}
  let A : Matrix (Fin 2) (Fin 1) ℤ :=
    Matrix.of fun i : Fin 2 ↦ fun _ : Fin 1 ↦ if i = 0 then (-1 : ℤ) else 1
  have hfin : V₀.Finite := (Set.finite_singleton _).insert _
  have hA : A ∈ rowMatrixSet 2 V₀ := by
    rw [mem_rowMatrixSet]
    intro i
    fin_cases i
    · left; ext j; simp [A]
    · right; ext j; simp [A]
  have hsymm : IsSymmGroupInvariant V₀ := by
    rw [isSymmGroupInvariant_iff]
    intro r hr σ
    have hcomp : r ∘ σ = r := funext fun i ↦ congrArg r (Subsingleton.elim (σ i) i)
    rwa [hcomp]
  have hne_vec : (![(-1 : ℤ)] : Fin 1 → ℤ) ≠ ![(1 : ℤ)] := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  have hcard : V₀.ncard = 2 := Set.ncard_pair hne_vec
  refine ⟨hfin, hsymm, hcard, hA, ?_, ?_⟩
  · rw [ncard_rowColSetoid_class hsymm ⟨A, hA⟩]
    have hm : (colMultiset A).multiplicityMultiset = {1} := by
      have hc : colMultiset A = {fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1} := by
        rw [colMultiset_def]
        change (List.ofFn A.col : Multiset (Fin 2 → ℤ)) = _
        rw [List.ofFn_succ, List.ofFn_zero]
        rfl
      rw [hc, Multiset.multiplicityMultiset_singleton]
    rw [hm, Nat.multisetChoose_of_sum_eq (by decide), Multiset.multinomial_singleton]
  · rw [rowColClassTerm_mk]
    have hr : (rowEntryMultiset A).multiplicityMultiset = {1, 1} := by
      have hre : rowEntryMultiset A =
          ({({(-1 : ℤ)} : Multiset ℤ), ({(1 : ℤ)} : Multiset ℤ)} : Multiset (Multiset ℤ)) := by
        rw [rowEntryMultiset_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
        change ({(List.ofFn (A 0) : Multiset ℤ), (List.ofFn (A 1) : Multiset ℤ)} :
            Multiset (Multiset ℤ)) = _
        rw [List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]
        simp [A]
      rw [hre, Multiset.multiplicityMultiset_def]
      decide
    have hc : (colMultiset A).multiplicityMultiset = {1} := by
      have hc0 : colMultiset A = {fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1} := by
        rw [colMultiset_def]
        change (List.ofFn A.col : Multiset (Fin 2 → ℤ)) = _
        rw [List.ofFn_succ, List.ofFn_zero]
        rfl
      rw [hc0, Multiset.multiplicityMultiset_singleton]
    rw [hr, hc, Nat.multisetChoose_eq_factorial_div (by decide),
      Nat.multisetChoose_of_sum_eq (by decide), Multiset.multinomial_singleton]
    decide

/-- Singleton-alphabet counterexample: over $K = \mathrm{Unit}$, for $s = 2$ and $m = 1$, there do
not exist $n > 0$ and a finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = 2$
satisfying the combined row-column product identity. -/
theorem not_exists_row_col_identity_unit :
    ¬ ∃ n > 0, ∃ V : Set (Fin n → Unit), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = 2 ∧
      2 ^ 1 = ∑ᶠ q : Quotient (rowColSetoid 1 V), rowColClassTerm 1 V q := by
  rintro ⟨n, -, V, -, -, hcard, -⟩
  obtain ⟨r₀, hr₀⟩ := Set.nonempty_of_ncard_ne_zero (s := V) (by omega)
  have hV : V = {r₀} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hr₀, fun r _ ↦ Subsingleton.elim r r₀⟩
  rw [hV, Set.ncard_singleton] at hcard
  omega

/-- Over any alphabet $K$ with at least two distinct elements (`[Nontrivial K]`), for every
$m \in \mathbb{N}$ and positive integer $s$, there exist $n > 0$ and a finite
$\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ satisfying the combined
row-column product identity. -/
theorem exists_row_col_identity_of_nontrivial [Nontrivial K] (m : ℕ) {s : ℕ} (hs : 0 < s) :
    ∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (rowColSetoid m V), rowColClassTerm m V q := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  obtain ⟨hfin, hsymm, hcard, horb⟩ := indicatorOrbit_props (s := s) hab
  exact ⟨s, hs, _, hfin, hsymm, hcard,
    pow_eq_finsum_rowColSetoid_of_singleOrbit hfin hsymm horb hcard⟩

/-- Sharp existential characterization over a nonempty set $K$: for $m \in \mathbb{N}$ and $s > 0$,
there exist $n > 0$ and a finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$
satisfying the combined row-column product identity if and only if $s = 1$ or $K$ is nontrivial. -/
theorem exists_row_col_identity_iff [Nonempty K] (m : ℕ) {s : ℕ} (hs : 0 < s) :
    (∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (rowColSetoid m V), rowColClassTerm m V q) ↔
      s = 1 ∨ Nontrivial K := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, -, V, -, -, hcard, -⟩
    by_cases hK : Nontrivial K
    · exact Or.inr hK
    · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
      obtain ⟨r₀, hr₀⟩ := Set.nonempty_of_ncard_ne_zero (s := V) (by omega)
      have hV : V = {r₀} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hr₀, fun r _ ↦ Subsingleton.elim r r₀⟩
      rw [hV, Set.ncard_singleton] at hcard
      exact Or.inl hcard.symm
  · rintro (rfl | hK)
    · obtain ⟨a⟩ := ‹Nonempty K›
      let V : Set (Fin 1 → K) := {Function.const (Fin 1) a}
      have hfin : V.Finite := Set.finite_singleton _
      have hsymm : IsSymmGroupInvariant V := by
        rw [isSymmGroupInvariant_iff]
        rintro _ rfl _
        exact Set.mem_singleton _
      have hcard : V.ncard = 1 := Set.ncard_singleton _
      have horb : ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) :=
        by rintro _ rfl _ rfl; rfl
      exact ⟨1, Nat.one_pos, V, hfin, hsymm, hcard,
        pow_eq_finsum_rowColSetoid_of_singleOrbit hfin hsymm horb hcard⟩
    · exact exists_row_col_identity_of_nontrivial m hs

end RowColIdentity

/-! ### Group-symmetric row-column identity -/

section RowSymColIdentity

section InvolutiveInv

variable {m n : ℕ} {K : Type*} [InvolutiveInv K]

/-- Weighted product
$2^{t(A)} \binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))} \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$
assigned to an inversion-symmetric row-and-column equivalence class $[A]_{\mathrm{rs,c}} \in
\mathcal{X}/{\overset{\mathrm{rs,c}}{\sim}}$ in `Quotient (rowSymColSetoid m V)`. -/
noncomputable def rowSymColClassTerm (m : ℕ) (V : Set (Fin n → K)) :
    Quotient (rowSymColSetoid m V) → ℕ :=
  Quotient.lift
    (fun a ↦ 2 ^ asymmInvRowCount a.1 *
      Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
      Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset)
    (fun _ _ h ↦ by
      have hc := rowSymColEquiv_iff_colEquiv.mp (rowSymColSetoid_rel_iff.mp h)
      rw [asymmInvRowCount_eq_of_colEquiv hc,
        rowEntryEquiv_iff.mp (rowEntryEquiv_of_colEquiv hc), colEquiv_iff.mp hc])

/-- Unfolding identity for `rowSymColClassTerm` via `Quotient.lift`. -/
theorem rowSymColClassTerm_def (m : ℕ) (V : Set (Fin n → K))
    (q : Quotient (rowSymColSetoid m V)) :
    rowSymColClassTerm m V q =
      Quotient.lift
        (fun a : ↥(rowMatrixSet m V) ↦
          2 ^ asymmInvRowCount a.1 *
            Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
            Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset)
        (fun _ _ h ↦ by
          have hc := rowSymColEquiv_iff_colEquiv.mp (rowSymColSetoid_rel_iff.mp h)
          rw [asymmInvRowCount_eq_of_colEquiv hc,
            rowEntryEquiv_iff.mp (rowEntryEquiv_of_colEquiv hc), colEquiv_iff.mp hc])
        q := by
  unfold rowSymColClassTerm; rfl

@[simp, grind =]
theorem rowSymColClassTerm_mk {V : Set (Fin n → K)} (a : ↥(rowMatrixSet m V)) :
    rowSymColClassTerm m V (⟦a⟧ : Quotient (rowSymColSetoid m V)) =
      2 ^ asymmInvRowCount a.1 *
        Nat.multisetChoose m (rowEntryMultiset a.1).multiplicityMultiset *
        Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset := by
  rw [rowSymColClassTerm_def]; rfl

/-- For an $\mathcal{S}_n$-invariant subset $V \subseteq K^n$, the equivalence class
$[A]_{\mathrm{rs,c}}$ of $A \in \mathcal{X}$ in `Quotient (rowSymColSetoid m V)` has cardinality
$\binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$. -/
theorem ncard_rowSymColSetoid_class {V : Set (Fin n → K)} (hV_symm : IsSymmGroupInvariant V)
    (a : ↥(rowMatrixSet m V)) :
    { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowSymColSetoid m V)) = ⟦a⟧ }.ncard =
      Nat.multisetChoose n (colMultiset a.1).multiplicityMultiset := by
  have hset : { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowSymColSetoid m V)) = ⟦a⟧ } =
      { x : ↥(rowMatrixSet m V) | ColEquiv x.1 a.1 } := by
    ext x
    simp only [Set.mem_ofPred_eq, Quotient.eq, equiv_rowSymColSetoid_iff,
      rowSymColEquiv_iff_colEquiv]
  rw [hset]
  exact ncard_colEquiv_subtype hV_symm a

/-- If $V \subseteq K^n$ is a finite $\mathcal{S}_n$-invariant subset of cardinality $s$ in which
every vector has the same entry multiset as its pointwise inverse and all vectors lie in a single
$\mathcal{S}_n$-orbit, then $s^m$ equals the sum of `rowSymColClassTerm m V` over
`Quotient (rowSymColSetoid m V)`. -/
theorem pow_eq_finsum_rowSymColSetoid_of_selfInv_singleOrbit {s : ℕ} {V : Set (Fin n → K)}
    (hV_fin : V.Finite) (hV_symm : IsSymmGroupInvariant V)
    (hinv : ∀ r ∈ V, (List.ofFn r : Multiset K) = (List.ofFn (r⁻¹) : Multiset K))
    (horb : ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K))
    (hs : V.ncard = s) :
    s ^ m = ∑ᶠ q : Quotient (rowSymColSetoid m V), rowSymColClassTerm m V q := by
  rw [pow_eq_finsum_quotient_ncard hV_fin hs (rowSymColSetoid m V)]
  refine finsum_congr fun q ↦ Quotient.inductionOn q fun a ↦ ?_
  have ht : asymmInvRowCount a.1 = 0 :=
    asymmInvRowCount_eq_zero_iff.mpr fun i ↦ hinv (a.1 i) (mem_rowMatrixSet.mp a.2 i)
  rw [ncard_rowSymColSetoid_class hV_symm a, rowSymColClassTerm_mk, ht, pow_zero, one_mul,
    multisetChoose_rowEntryMultiset_eq_one_of_singleOrbit horb a, one_mul]

/-- For $m > 0$ and a finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$, the
inversion-symmetric identity $|V|^m = \sum_{[A]_{\mathrm{rs,c}}} 2^{t(A)}
\binom{m}{\mathrm{Mult}(\mathrm{row}_f(A))} \binom{n}{\mathrm{Mult}(\mathrm{col}(A))}$ holds if and
only if every $\mathbf{r} \in V$ satisfies $f(\mathbf{r}) = f(\mathbf{r}^{-1})$ and either $m = 1$
or all vectors in $V$ have the same entry multiset. -/
theorem pow_eq_finsum_rowSymColSetoid_iff (hm : 0 < m) {V : Set (Fin n → K)} (hV_fin : V.Finite)
    (hV_symm : IsSymmGroupInvariant V) :
    (V.ncard ^ m = ∑ᶠ q : Quotient (rowSymColSetoid m V), rowSymColClassTerm m V q) ↔
      (∀ r ∈ V, (List.ofFn r : Multiset K) = (List.ofFn (r⁻¹) : Multiset K)) ∧
        (m = 1 ∨ ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K)) :=
  by
  refine ⟨fun heq ↦ ?_, fun ⟨hinv, horb⟩ ↦ ?_⟩
  · classical
    have : Finite (Quotient (rowSymColSetoid m V)) :=
      finite_quotient_rowMatrixSet hV_fin (rowSymColSetoid m V)
    cases nonempty_fintype (Quotient (rowSymColSetoid m V))
    let f : Quotient (rowSymColSetoid m V) → ℕ :=
      fun q ↦ { x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard
    let g : Quotient (rowSymColSetoid m V) → ℕ := rowSymColClassTerm m V
    have hle : ∀ q ∈ (Finset.univ : Finset (Quotient (rowSymColSetoid m V))), f q ≤ g q :=
      fun q _ ↦ Quotient.inductionOn q fun b ↦ by
        dsimp only [f, g]
        rw [ncard_rowSymColSetoid_class hV_symm b, rowSymColClassTerm_mk,
          multisetChoose_rowEntryMultiset_eq_multinomial]
        have hfac : 1 ≤ 2 ^ asymmInvRowCount b.1 *
            (rowEntryMultiset b.1).multiplicityMultiset.multinomial :=
          Nat.mul_le_mul Nat.one_le_two_pow (Multiset.one_le_multinomial_multiplicityMultiset _)
        simpa only [one_mul] using Nat.mul_le_mul_right _ hfac
    have hsum : ∑ q, f q = ∑ q, g q := by
      have hpow := pow_eq_finsum_quotient_ncard hV_fin rfl (rowSymColSetoid m V)
      rw [hpow, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at heq
      exact heq
    have hall : ∀ a : ↥(rowMatrixSet m V),
        asymmInvRowCount a.1 = 0 ∧
          (rowEntryMultiset a.1).multiplicityMultiset.multinomial = 1 := fun a ↦ by
      have hfg := eq_of_sum_eq_of_le Finset.univ hle hsum ⟦a⟧ (Finset.mem_univ _)
      dsimp only [f, g] at hfg
      rw [ncard_rowSymColSetoid_class hV_symm a, rowSymColClassTerm_mk,
        multisetChoose_rowEntryMultiset_eq_multinomial] at hfg
      have hmul : 2 ^ asymmInvRowCount a.1 *
          (rowEntryMultiset a.1).multiplicityMultiset.multinomial = 1 :=
        (Nat.eq_of_mul_eq_mul_right (multisetChoose_colMultiset_pos a.1)
          (by simpa only [one_mul] using hfg)).symm
      have hpow_ge : 1 ≤ 2 ^ asymmInvRowCount a.1 := Nat.one_le_two_pow
      have hmult_ge : 1 ≤ (rowEntryMultiset a.1).multiplicityMultiset.multinomial :=
        Multiset.one_le_multinomial_multiplicityMultiset _
      have hpow_one : 2 ^ asymmInvRowCount a.1 = 1 := by
        by_contra hne
        have h2 : 2 ≤ 2 ^ asymmInvRowCount a.1 := by omega
        have hpr := Nat.mul_le_mul h2 hmult_ge
        omega
      have hmult_one : (rowEntryMultiset a.1).multiplicityMultiset.multinomial = 1 := by
        rw [hpow_one, one_mul] at hmul
        exact hmul
      have ht0 : asymmInvRowCount a.1 = 0 := by
        by_contra hne
        have hge : 2 ^ 1 ≤ 2 ^ asymmInvRowCount a.1 :=
          Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne)
        omega
      exact ⟨ht0, hmult_one⟩
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · let A : Matrix (Fin m) (Fin n) K := Matrix.of fun _ ↦ r
      have hA : A ∈ rowMatrixSet m V := mem_rowMatrixSet.mpr fun _ ↦ hr
      exact asymmInvRowCount_eq_zero_iff.mp (hall ⟨A, hA⟩).1 ⟨0, hm⟩
    · by_cases hm1 : m = 1
      · exact Or.inl hm1
      · exact Or.inr (singleOrbit_of_multinomial_rowEntryMultiset_eq_one (m := m) (by omega)
          fun a ↦ (hall a).2)
  · rw [pow_eq_finsum_quotient_ncard hV_fin rfl (rowSymColSetoid m V)]
    refine finsum_congr fun q ↦ Quotient.inductionOn q fun a ↦ ?_
    have ht : asymmInvRowCount a.1 = 0 :=
      asymmInvRowCount_eq_zero_iff.mpr fun i ↦ hinv (a.1 i) (mem_rowMatrixSet.mp a.2 i)
    rw [ncard_rowSymColSetoid_class hV_symm a, rowSymColClassTerm_mk, ht, pow_zero, one_mul,
      multisetChoose_rowEntryMultiset_eq_one_of_one_or_singleOrbit horb a, one_mul]

end InvolutiveInv

section Group

variable {K : Type*} [Group K]

/-- Over a group $K$ without elements of order $2$ ($\forall g \in K,\; g^{-1} = g \implies g = 1$),
every inversion-invariant multiset $M = M^{-1}$ containing at least one non-identity element has
even permutation-orbit multinomial coefficient $\binom{|M|}{\mathrm{Mult}(M)}$. -/
theorem even_multinomial_multiplicityMultiset_of_no_orderTwo
    (hno2 : ∀ g : K, g⁻¹ = g → g = 1) {M : Multiset K} (hM : M = M.map Inv.inv)
    (hg : ∃ g ∈ M, g ≠ 1) :
    Even M.multiplicityMultiset.multinomial := by
  classical
  obtain ⟨g, hg_mem, hg_ne⟩ := hg
  have hg_inv_ne : g⁻¹ ≠ g := fun h ↦ hg_ne (hno2 g h)
  have hcount_eq : M.count g⁻¹ = M.count g := by
    conv_lhs => rw [hM]
    exact Multiset.count_map_eq_count' Inv.inv M inv_injective g
  let b := M.count g
  have hb_pos : 0 < b := Multiset.count_pos.mpr hg_mem
  have hg_inv_mem : g⁻¹ ∈ M := Multiset.count_pos.mp (hcount_eq.symm ▸ hb_pos)
  let T : Finset K := (M.toFinset.erase g).erase g⁻¹
  have hginv_notMem_T : g⁻¹ ∉ T := Finset.notMem_erase g⁻¹ _
  have hg_notMem_T : g ∉ T := by simp [T]
  have hg_notMem_ins : g ∉ insert g⁻¹ T := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hg_inv_ne.symm, hg_notMem_T⟩
  have htoFinset : M.toFinset = insert g (insert g⁻¹ T) := by
    have h1 : insert g⁻¹ T = M.toFinset.erase g :=
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hg_inv_ne, Multiset.mem_toFinset.mpr hg_inv_mem⟩)
    rw [h1, Finset.insert_erase (Multiset.mem_toFinset.mpr hg_mem)]
  let R : ℕ := ∑ x ∈ T, M.count x
  let P : ℕ := ∏ x ∈ T, (M.count x)!
  let Q : ℕ := Nat.multinomial T M.count
  have hPQ : P * Q = R ! := Nat.multinomial_spec T M.count
  have hM_card : M.card = R + 2 * b := by
    rw [← M.toFinset_sum_count_eq, htoFinset, Finset.sum_insert hg_notMem_ins,
      Finset.sum_insert hginv_notMem_T, hcount_eq]
    dsimp only [R, b]
    omega
  have hM_prod : ∏ x ∈ M.toFinset, (M.count x)! = P * b ! * b ! := by
    rw [htoFinset, Finset.prod_insert hg_notMem_ins, Finset.prod_insert hginv_notMem_T, hcount_eq]
    dsimp only [P, b]
    ring
  have hspec := Multiset.prod_factorial_mul_multinomial_multiplicityMultiset M
  rw [hM_prod, hM_card] at hspec
  have hfac_ch :
      (P * b ! * b !) * (Q * (R + 2 * b).choose R * (2 * b).choose b) = (R + 2 * b)! := by
    have h1 := Nat.add_choose_mul_factorial_mul_factorial R (2 * b)
    have h2 := Nat.add_choose_mul_factorial_mul_factorial b b
    rw [← two_mul] at h2
    rw [← Nat.choose_symm_add] at h1
    calc
      (P * b ! * b !) * (Q * (R + 2 * b).choose R * (2 * b).choose b)
        = (R + 2 * b).choose R * (P * Q) * ((2 * b).choose b * b ! * b !) := by ring
      _ = (R + 2 * b).choose R * R ! * (2 * b)! := by rw [hPQ, h2]
      _ = (R + 2 * b)! := h1
  have hpos : 0 < P * b ! * b ! :=
    Nat.mul_pos
      (Nat.mul_pos (Finset.prod_pos fun x _ ↦ (M.count x).factorial_pos) b.factorial_pos)
      b.factorial_pos
  have hmult_eq :
      M.multiplicityMultiset.multinomial = Q * (R + 2 * b).choose R * (2 * b).choose b :=
    Nat.eq_of_mul_eq_mul_left hpos (hspec.trans hfac_ch.symm)
  obtain ⟨c, hb_eq⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have heven_cb : (2 * (c + 1)).choose (c + 1) = 2 * (2 * c + 1).choose c := by
    rw [show 2 * (c + 1) = (2 * c + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.succ_eq_add_one,
      Nat.choose_symm_of_eq_add (show 2 * c + 1 = (c + 1) + c by omega), ← two_mul]
  rw [hmult_eq, hb_eq, heven_cb]
  exact ⟨Q * (R + 2 * (c + 1)).choose R * (2 * c + 1).choose c, by ring⟩

/-- Over any group $K$ without elements of order $2$ ($\forall g \in K,\; g^{-1} = g \implies
g = 1$), for every $m \ge 2$ and odd integer $s > 1$, there do not exist $n > 0$ and a finite
$\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ satisfying the group-symmetric
row-column identity. -/
theorem not_exists_row_sym_col_identity_of_no_orderTwo_odd
    (hno2 : ∀ g : K, g⁻¹ = g → g = 1) {m s : ℕ} (hm : 2 ≤ m) (hs_odd : Odd s) (hs_gt : 1 < s) :
    ¬ ∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (rowSymColSetoid m V), rowSymColClassTerm m V q := by
  rintro ⟨n, -, V, hV_fin, hV_symm, hs, heq⟩
  conv at heq => lhs; rw [← hs]
  obtain ⟨hinv, hm_or_horb⟩ := (pow_eq_finsum_rowSymColSetoid_iff (by omega) hV_fin hV_symm).mp heq
  have horb : ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) :=
    hm_or_horb.resolve_left (by omega)
  obtain ⟨r, hr⟩ := Set.nonempty_of_ncard_ne_zero (s := V) (by omega)
  let M : Multiset K := (List.ofFn r : Multiset K)
  have hV_eq : V = { u : Fin n → K | (List.ofFn u : Multiset K) = M } := by
    ext u
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hu ↦ horb u hu r hr, fun hu ↦ ?_⟩
    obtain ⟨σ, rfl⟩ := Multiset.coe_ofFn_eq_iff_exists_perm.mp hu
    exact isSymmGroupInvariant_iff.mp hV_symm r hr σ
  have hM_card : M.card = n := by simp [M]
  have hmult : M.multiplicityMultiset.multinomial = s := by
    have hnc := hs
    rw [hV_eq, Set.ncard_coe_ofFn_eq, ← hM_card, Nat.multisetChoose_multiplicityMultiset] at hnc
    exact hnc
  have hM_inv : M = M.map Inv.inv := by
    have hr_inv := hinv r hr
    rw [Multiset.map_coe, ← List.ofFn_comp']
    exact hr_inv
  have hg : ∃ g ∈ M, g ≠ 1 := by
    by_contra h_all
    push Not at h_all
    have hone : M.multiplicityMultiset.multinomial = 1 :=
      (Multiset.multinomial_multiplicityMultiset_eq_one_iff M).mpr fun a ha b hb ↦
        (h_all a ha).trans (h_all b hb).symm
    omega
  obtain ⟨k, hk⟩ := even_multinomial_multiplicityMultiset_of_no_orderTwo hno2 hM_inv hg
  obtain ⟨l, hl⟩ := hs_odd
  omega

/-- If a group $K$ contains an element $g \ne 1$ of order $2$ ($g^{-1} = g$), then for every
$m \in \mathbb{N}$ and positive integer $s$, there exist $n > 0$ and a finite
$\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with $|V| = s$ satisfying the group-symmetric
row-column identity. -/
theorem exists_row_sym_col_identity_of_orderTwo (hg : ∃ g : K, g ≠ 1 ∧ g⁻¹ = g) (m : ℕ) {s : ℕ}
    (hs : 0 < s) :
    ∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (rowSymColSetoid m V), rowSymColClassTerm m V q := by
  obtain ⟨g, hg_ne, hg_inv⟩ := hg
  obtain ⟨hfin, hsymm, hcard, horb⟩ := indicatorOrbit_props (s := s) (a := (1 : K)) (b := g)
    hg_ne.symm
  refine ⟨s, hs, _, hfin, hsymm, hcard,
    pow_eq_finsum_rowSymColSetoid_of_selfInv_singleOrbit hfin hsymm ?_ horb hcard⟩
  rintro _ ⟨i, rfl⟩
  have hinv_eq : (fun j : Fin s ↦ if j = i then g else 1)⁻¹ =
      fun j : Fin s ↦ if j = i then g else 1 := by
    ext j
    simp only [Pi.inv_apply]
    split_ifs
    · exact hg_inv
    · exact inv_one
  rw [hinv_eq]

/-- Existential characterization of the group-symmetric row-column identity for $m > 0$ over a
group $K$: there exist $n > 0$ and a finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with
$|V| = s$ satisfying the identity if and only if such a subset $V$ exists in which every row has
inversion-invariant entry multiset and either $m = 1$ or $V$ is a single $\mathcal{S}_n$-orbit. -/
theorem exists_row_sym_col_identity_iff {m s : ℕ} (hm : 0 < m) :
    (∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      s ^ m = ∑ᶠ q : Quotient (rowSymColSetoid m V), rowSymColClassTerm m V q) ↔
    ∃ n > 0, ∃ V : Set (Fin n → K), V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = s ∧
      (∀ r ∈ V, (List.ofFn r : Multiset K) = (List.ofFn (r⁻¹) : Multiset K)) ∧
      (m = 1 ∨ ∀ r₁ ∈ V, ∀ r₂ ∈ V, (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K)) :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun hV_fin ↦ and_congr_right fun hV_symm ↦ and_congr_right fun hs ↦ by
      rw [← hs]
      exact pow_eq_finsum_rowSymColSetoid_iff hm hV_fin hV_symm

/-- For a sign-flipped matrix $A^\varepsilon = (A_{i, j}^{\varepsilon_i})$ lying in
$\mathcal{X}$, its $\overset{\mathrm{r,c}}{\sim}$-class is contained in $[A]_{\mathrm{rs,c}}$
if and only if $A^\varepsilon \overset{\mathrm{c}}{\sim} A$. -/
theorem mem_rowCol_sign_subset_rowSymCol_iff {m n : ℕ} {V : Set (Fin n → K)}
    {a : ↥(rowMatrixSet m V)} (ε : Fin m → ℤ)
    (haε : (Matrix.of fun i j ↦ a.1 i j ^ ε i) ∈ rowMatrixSet m V) :
    { x : ↥(rowMatrixSet m V) |
        (⟦x⟧ : Quotient (rowColSetoid m V)) =
          ⟦⟨Matrix.of fun i j ↦ a.1 i j ^ ε i, haε⟩⟧ } ⊆
      { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowSymColSetoid m V)) = ⟦a⟧ } ↔
      ColEquiv (Matrix.of fun i j ↦ a.1 i j ^ ε i) a.1 := by
  refine ⟨fun hsub ↦ ?_, fun hcol x hx ↦ ?_⟩
  · have hmem :
        (⟨Matrix.of fun i j ↦ a.1 i j ^ ε i, haε⟩ : ↥(rowMatrixSet m V)) ∈
          { x : ↥(rowMatrixSet m V) | (⟦x⟧ : Quotient (rowSymColSetoid m V)) = ⟦a⟧ } :=
      hsub (Set.mem_ofPred_eq.mpr rfl)
    rw [Set.mem_ofPred_eq, Quotient.eq, rowSymColSetoid_rel_iff,
      rowSymColEquiv_iff_colEquiv] at hmem
    exact hmem
  · rw [Set.mem_ofPred_eq, Quotient.eq, rowColSetoid_rel_iff,
      rowColEquiv_iff_colEquiv] at hx
    rw [Set.mem_ofPred_eq, Quotient.eq, rowSymColSetoid_rel_iff,
      rowSymColEquiv_iff_colEquiv]
    exact (equivalence_colEquiv m n K).trans hx hcol

end Group

/-- Nontrivial-group counterexample over $K = \mathrm{Multiplicative}(\mathrm{ZMod}\,3)$ at $m = 2$
and $s = 3$: no $n > 0$ and finite $\mathcal{S}_n$-invariant subset $V \subseteq K^n$ with
$|V| = 3$ satisfies the group-symmetric row-column identity. -/
theorem not_exists_row_sym_col_identity_zmod_three :
    ¬ ∃ n > 0, ∃ V : Set (Fin n → Multiplicative (ZMod 3)),
      V.Finite ∧ IsSymmGroupInvariant V ∧ V.ncard = 3 ∧
      3 ^ 2 = ∑ᶠ q : Quotient (rowSymColSetoid 2 V), rowSymColClassTerm 2 V q := by
  have h3 : ∀ x : ZMod 3, -x = x → x = 0 := by decide
  refine not_exists_row_sym_col_identity_of_no_orderTwo_odd (K := Multiplicative (ZMod 3))
    (fun g hg ↦ Multiplicative.toAdd.injective (h3 _ (congrArg Multiplicative.toAdd hg)))
    (by omega) ⟨1, rfl⟩ (by omega)

/-- Counterexample to the Section 4 proof union equality $[A]_{\mathrm{rs,c}} =
\bigcup_{\varepsilon \in \{-1, 1\}^m} [A^\varepsilon]_{\mathrm{r,c}}$: over
$K = \mathrm{Multiplicative}(\mathrm{ZMod}\,3)$ at $m = n = 1$ with the finite
$\mathcal{S}_1$-invariant set $V = \{(\zeta), (\zeta^{-1})\}$ ($\zeta = \mathrm{ofAdd}\,1$) of
cardinality $2$ and $A = (\zeta)$, the inverted matrix $A^{-1} = (\zeta^{-1})$ belongs to the
right-hand union yet not to $[A]_{\mathrm{rs,c}}$. -/
theorem not_rowSymCol_class_eq_biUnion_sign :
    ({![Multiplicative.ofAdd (1 : ZMod 3)], ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
        Set (Fin 1 → Multiplicative (ZMod 3))).Finite ∧
      IsSymmGroupInvariant
        ({![Multiplicative.ofAdd (1 : ZMod 3)], ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
          Set (Fin 1 → Multiplicative (ZMod 3))) ∧
      ({![Multiplicative.ofAdd (1 : ZMod 3)], ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
        Set (Fin 1 → Multiplicative (ZMod 3))).ncard = 2 ∧
      ∃ (hA : (Matrix.of fun (_ _ : Fin 1) ↦ Multiplicative.ofAdd (1 : ZMod 3)) ∈
          rowMatrixSet 1 ({![Multiplicative.ofAdd (1 : ZMod 3)],
            ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
              Set (Fin 1 → Multiplicative (ZMod 3)))),
        { x : ↥(rowMatrixSet 1 ({![Multiplicative.ofAdd (1 : ZMod 3)],
              ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
                Set (Fin 1 → Multiplicative (ZMod 3)))) |
            (⟦x⟧ : Quotient (rowSymColSetoid 1 ({![Multiplicative.ofAdd (1 : ZMod 3)],
                ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
                  Set (Fin 1 → Multiplicative (ZMod 3))))) =
              ⟦⟨Matrix.of fun (_ _ : Fin 1) ↦ Multiplicative.ofAdd (1 : ZMod 3), hA⟩⟧ } ≠
          ⋃ ε ∈ { ε : Fin 1 → ℤ | ∀ i, ε i = 1 ∨ ε i = -1 },
            { x : ↥(rowMatrixSet 1 ({![Multiplicative.ofAdd (1 : ZMod 3)],
                  ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
                    Set (Fin 1 → Multiplicative (ZMod 3)))) |
              ∃ haε : (Matrix.of fun i j ↦
                  (Matrix.of fun (_ _ : Fin 1) ↦
                    Multiplicative.ofAdd (1 : ZMod 3)) i j ^ ε i) ∈
                  rowMatrixSet 1 ({![Multiplicative.ofAdd (1 : ZMod 3)],
                    ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
                      Set (Fin 1 → Multiplicative (ZMod 3))),
                (⟦x⟧ : Quotient (rowColSetoid 1 ({![Multiplicative.ofAdd (1 : ZMod 3)],
                    ![(Multiplicative.ofAdd (1 : ZMod 3))⁻¹]} :
                      Set (Fin 1 → Multiplicative (ZMod 3))))) =
                  ⟦⟨Matrix.of fun i j ↦
                      (Matrix.of fun (_ _ : Fin 1) ↦
                        Multiplicative.ofAdd (1 : ZMod 3)) i j ^ ε i,
                    haε⟩⟧ } := by
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  let V : Set (Fin 1 → Multiplicative (ZMod 3)) := {![g], ![g⁻¹]}
  let A : Matrix (Fin 1) (Fin 1) (Multiplicative (ZMod 3)) := Matrix.of fun _ _ ↦ g
  have hfin : V.Finite := (Set.finite_singleton _).insert _
  have hsymm : IsSymmGroupInvariant V := by
    rw [isSymmGroupInvariant_iff]
    intro r hr σ
    have hcomp : r ∘ σ = r := funext fun i ↦ congrArg r (Subsingleton.elim (σ i) i)
    rwa [hcomp]
  have hne_vec : (![g] : Fin 1 → Multiplicative (ZMod 3)) ≠ ![g⁻¹] := fun h ↦ by
    have h0 := congrArg Multiplicative.toAdd (congr_fun h 0)
    simp only [Matrix.cons_val_zero, toAdd_inv] at h0
    revert h0
    decide
  have hcard : V.ncard = 2 := Set.ncard_pair hne_vec
  have hA : A ∈ rowMatrixSet 1 V := by
    rw [mem_rowMatrixSet]
    intro _
    left
    ext j
    simp [A]
  refine ⟨hfin, hsymm, hcard, hA, fun heq ↦ ?_⟩
  let ε : Fin 1 → ℤ := fun _ ↦ -1
  let B : Matrix (Fin 1) (Fin 1) (Multiplicative (ZMod 3)) := Matrix.of fun i j ↦ A i j ^ ε i
  have hB : B ∈ rowMatrixSet 1 V := by
    rw [mem_rowMatrixSet]
    intro _
    right
    ext j
    simp [B, A, ε]
  have hmem_rhs : (⟨B, hB⟩ : ↥(rowMatrixSet 1 V)) ∈
      ⋃ ε' ∈ { ε' : Fin 1 → ℤ | ∀ i, ε' i = 1 ∨ ε' i = -1 },
        { x : ↥(rowMatrixSet 1 V) |
          ∃ haε : (Matrix.of fun i j ↦ A i j ^ ε' i) ∈ rowMatrixSet 1 V,
            (⟦x⟧ : Quotient (rowColSetoid 1 V)) =
              ⟦⟨Matrix.of fun i j ↦ A i j ^ ε' i, haε⟩⟧ } :=
    Set.mem_iUnion₂.mpr ⟨ε, fun _ ↦ Or.inr rfl, hB, rfl⟩
  rw [← heq, Set.mem_ofPred_eq, Quotient.eq, rowSymColSetoid_rel_iff,
    rowSymColEquiv_iff_colEquiv, colEquiv_iff_exists_perm] at hmem_rhs
  obtain ⟨τ, hτ⟩ := hmem_rhs
  have h0 := congr_fun (congr_fun hτ 0) 0
  have hτ0 : τ 0 = 0 := Subsingleton.elim (τ 0) 0
  simp only [B, A, ε, Matrix.submatrix_apply, id_eq, hτ0, Matrix.of_apply, zpow_neg_one] at h0
  have h12 : (-(1 : ZMod 3)) = 1 := congrArg Multiplicative.toAdd h0
  revert h12
  decide

end RowSymColIdentity

end Papers.arxiv_2603_17332
