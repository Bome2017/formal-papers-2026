module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.ProperPower
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Additive-Square-Free Spectra, Label Realization Lengths, and Summary Witnesses

Formalization of Section 11 (`M-sec:application`), Section 12 (`M-sec:open`, `M-rem:label-length`),
and Technical Supplement Table `S-tab:witnesses` from Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`):
- Additive squares, additive-square-free words, maximum additive-square-free word length `g(T)`
  (`maxSquareFreeLen`), and finite real/integer spectra (`finiteRealSpectrum`, `finiteIntSpectrum`).
- Good transfer of additive squares on `q`-equivalent ordered alphabets up to length `2q + 1`
  (`M-lem:good-transfer`).
- Equality of finite real and integer additive-square-free spectra and explicit ordered primitive
  integer diameter bounds below cutoff `L` (`M-prop:spectrum-transfer`).
- Anisotropic four-letter cofactor diameter bound `μ q` and finiteness/rationality of the failure
  set on the fixed relation line `{0, 1, x, x + 2}` (`M-rem:relation-line`).
- Nathanson's label-level realization length `N(h, k)` (`labelRealizationLen`) and the upper bounds
  `N(h, k) ≤ 1 + H_k(h) ≤ 1 + ∑_{j=0}^{k-2} h^j` and `≤ 1 + ∑_{j=2}^{k-2} h^j` (`k ≥ 5`)
  (`M-rem:label-length`).
- Consolidated verification of all 12 rows of Technical Supplement Table `S-tab:witnesses`
  (`witnesses_table_summary`).

## Main declarations

- `HasAdditiveSquare`, `IsAdditiveSquareFree`, `maxSquareFreeLen`, `finiteRealSpectrum`,
  `finiteIntSpectrum`.
- `hasAdditiveSquare_iff_of_isOrderEquiv`, `isAdditiveSquareFree_iff_of_isOrderEquiv`
  (`M-lem:good-transfer`).
- `finite_spectrum_four`, `finite_spectrum_transfer` (`M-prop:spectrum-transfer`).
- `anisotropic_four_rank_two_bound`, `relationLine`, `relationLineFixedRel`,
  `relationLine_failure_set_finite` (`M-rem:relation-line`).
- `labelRealizationLen`, `labelRealizationLen_bounds` (`M-rem:label-length`).
- `witnesses_table_summary` (`S-tab:witnesses`).

## Source correspondence

- `M-sec:application` definitions (lines 1738–1754): `HasAdditiveSquare`, `IsAdditiveSquareFree`,
  `maxSquareFreeLen`, `finiteRealSpectrum`, `finiteIntSpectrum`.
- `M-lem:good-transfer` (lines 1755–1766): `hasAdditiveSquare_iff_of_isOrderEquiv`,
  `isAdditiveSquareFree_iff_of_isOrderEquiv`.
- `M-prop:spectrum-transfer` (lines 1769–1801): `finite_spectrum_four`,
  `finite_spectrum_transfer`.
- `M-rem:relation-line` (lines 1819–1838): `anisotropic_four_rank_two_bound`,
  `relationLine_failure_set_finite`.
- `M-rem:label-length` (lines 1900–1922): `labelRealizationLen`, `labelRealizationLen_bounds`.
- `S-tab:witnesses` (lines 2280–2303): `witnesses_table_summary`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

open scoped Pointwise

section AdditiveSquaresAndSpectra

/-- A word `W : List α` contains an **additive square** (`lines 1739–1740`) if it factors as
`W = u ++ x ++ y ++ v` with two adjacent nonempty blocks `x, y` of equal length and equal sum. -/
def HasAdditiveSquare {α : Type*} [AddCommMonoid α] (W : List α) : Prop :=
  ∃ u x y v : List α, x ≠ [] ∧ x.length = y.length ∧ W = u ++ x ++ y ++ v ∧ x.sum = y.sum

theorem hasAdditiveSquare_iff {α : Type*} [AddCommMonoid α] (W : List α) :
    HasAdditiveSquare W ↔
      ∃ u x y v : List α, x ≠ [] ∧ x.length = y.length ∧ W = u ++ x ++ y ++ v ∧ x.sum = y.sum :=
  Iff.rfl

/-- A word `W : List α` is **additive-square-free** (`lines 1740–1741`) if it contains no additive
square. -/
def IsAdditiveSquareFree {α : Type*} [AddCommMonoid α] (W : List α) : Prop :=
  ¬ HasAdditiveSquare W

theorem isAdditiveSquareFree_iff {α : Type*} [AddCommMonoid α] (W : List α) :
    IsAdditiveSquareFree W ↔ ¬ HasAdditiveSquare W :=
  Iff.rfl

/-- Maximum length `g(T) ∈ ℕ∞` of an additive-square-free word over the real alphabet `T`
(`lines 1742–1745`), equal to `⊤` (`∞`) when additive-square-free word lengths over `T` are
unbounded. -/
noncomputable def maxSquareFreeLen {m : ℕ} (T : Fin m → ℝ) : ℕ∞ :=
  sSup {(W.length : ℕ∞) | (W : List ℝ) (_ : ∀ a ∈ W, a ∈ Set.range T) (_ : IsAdditiveSquareFree W)}

theorem maxSquareFreeLen_def {m : ℕ} (T : Fin m → ℝ) :
    maxSquareFreeLen T =
      sSup {(W.length : ℕ∞) |
        (W : List ℝ) (_ : ∀ a ∈ W, a ∈ Set.range T) (_ : IsAdditiveSquareFree W)} :=
  rfl

/-- The **finite real additive-square-free spectrum** on `m` letters (`lines 1749–1751`): the set of
finite values `N : ℕ` of `g(T)` over strictly increasing `m`-element real alphabets `T`. -/
def finiteRealSpectrum (m : ℕ) : Set ℕ :=
  {N : ℕ | ∃ T : Fin m → ℝ, StrictMono T ∧ maxSquareFreeLen T = (N : ℕ∞)}

theorem mem_finiteRealSpectrum_iff (m N : ℕ) :
    N ∈ finiteRealSpectrum m ↔ ∃ T : Fin m → ℝ, StrictMono T ∧ maxSquareFreeLen T = (N : ℕ∞) :=
  Iff.rfl

/-- The **finite integer additive-square-free spectrum** on `m` letters (`lines 1749–1751`): the set
of finite values `N : ℕ` of `g(S)` over strictly increasing `m`-element integer alphabets `S`. -/
def finiteIntSpectrum (m : ℕ) : Set ℕ :=
  {N : ℕ | ∃ S : Fin m → ℤ, StrictMono S ∧ maxSquareFreeLen (fun i ↦ (S i : ℝ)) = (N : ℕ∞)}

theorem mem_finiteIntSpectrum_iff (m N : ℕ) :
    N ∈ finiteIntSpectrum m ↔
      ∃ S : Fin m → ℤ, StrictMono S ∧ maxSquareFreeLen (fun i ↦ (S i : ℝ)) = (N : ℕ∞) :=
  Iff.rfl

private lemma exists_map_eq_of_mem_range {m : ℕ} {T : Fin m → ℝ} :
    ∀ {W : List ℝ}, (∀ a ∈ W, a ∈ Set.range T) → ∃ w : List (Fin m), w.map T = W
  | [], _ => ⟨[], rfl⟩
  | a :: W, hW => by
    obtain ⟨i, rfl⟩ := hW a List.mem_cons_self
    obtain ⟨w, rfl⟩ := exists_map_eq_of_mem_range fun b hb ↦ hW b (List.mem_cons_of_mem _ hb)
    exact ⟨i :: w, rfl⟩

/-- Characterization of `HasAdditiveSquare (w.map T)` in terms of labelled factorizations of
`w : List (Fin m)`. -/
theorem hasAdditiveSquare_map_iff {m : ℕ} {α : Type*} [AddCommMonoid α]
    (T : Fin m → α) (w : List (Fin m)) :
    HasAdditiveSquare (w.map T) ↔
      ∃ u x y v : List (Fin m),
        x ≠ [] ∧ x.length = y.length ∧ w = u ++ x ++ y ++ v ∧ (x.map T).sum = (y.map T).sum := by
  constructor
  · rintro ⟨u', x', y', v', hx', hlen', hmap, hsum⟩
    have hmap' : w.map T = ((u' ++ x') ++ y') ++ v' := by simpa [List.append_assoc] using hmap
    obtain ⟨uxy, v, rfl, huxy, rfl⟩ := List.map_eq_append_iff.mp hmap'
    obtain ⟨ux, y, rfl, hux, rfl⟩ := List.map_eq_append_iff.mp huxy
    obtain ⟨u, x, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hux
    refine ⟨u, x, y, v, fun hx0 ↦ hx' (by simp [hx0]), ?_, by simp [List.append_assoc], hsum⟩
    simpa using hlen'
  · rintro ⟨u, x, y, v, hx, hlen, rfl, hsum⟩
    exact ⟨u.map T, x.map T, y.map T, v.map T, fun h0 ↦ hx (List.map_eq_nil_iff.mp h0),
      by simp [hlen], by simp [List.append_assoc], hsum⟩

/-- Labelled-word characterization of `maxSquareFreeLen T` (`lines 1751–1753`). -/
theorem maxSquareFreeLen_eq_sSup_map {m : ℕ} (T : Fin m → ℝ) :
    maxSquareFreeLen T =
      sSup {(w.length : ℕ∞) | (w : List (Fin m)) (_ : IsAdditiveSquareFree (w.map T))} := by
  rw [maxSquareFreeLen_def]
  congr 1; ext n; simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨W, hW_rng, hW_sf, rfl⟩
    obtain ⟨w, rfl⟩ := exists_map_eq_of_mem_range hW_rng
    exact ⟨w, hW_sf, by simp⟩
  · rintro ⟨w, hw_sf, rfl⟩
    refine ⟨w.map T, fun a ha ↦ ?_, hw_sf, by simp⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨i, rfl⟩

/-- Label-multiplicity vector `π(u) : Fin m → ℤ` of a labelled word `u : List (Fin m)`
(`lines 1762–1763`). -/
def wordMult {m : ℕ} (u : List (Fin m)) : Fin m → ℤ :=
  fun i ↦ (u.count i : ℤ)

theorem wordMult_apply {m : ℕ} (u : List (Fin m)) (i : Fin m) :
    wordMult u i = (u.count i : ℤ) :=
  rfl

private lemma sum_count_univ {m : ℕ} :
    ∀ u : List (Fin m), ∑ i : Fin m, u.count i = u.length
  | [] => by simp
  | a :: u => by
    have hcons : ∀ i : Fin m, (a :: u).count i = u.count i + if i = a then 1 else 0 := fun i ↦ by
      simp only [List.count_cons, beq_iff_eq]
      by_cases h : i = a
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun i _ ↦ hcons i, Finset.sum_add_distrib, sum_count_univ u]
    simp

private lemma dotReal_wordMult {m : ℕ} (T : Fin m → ℝ) :
    ∀ u : List (Fin m), dotReal T (wordMult u) = (u.map T).sum
  | [] => by simp [dotReal_def, wordMult]
  | a :: u => by
    have hcons : ∀ i : Fin m,
        (wordMult (a :: u) i : ℝ) * T i =
          (wordMult u i : ℝ) * T i + if i = a then T a else 0 := fun i ↦ by
      simp only [wordMult_apply, List.count_cons, beq_iff_eq]
      by_cases h : i = a
      · subst h; simp only [↓reduceIte]; push_cast; ring
      · simp [h, Ne.symm h]
    rw [dotReal_def, Finset.sum_congr rfl fun i _ ↦ hcons i, Finset.sum_add_distrib,
      ← dotReal_def, dotReal_wordMult T u]
    simp [add_comm]

private lemma isBalanced_wordMult_sub {m : ℕ} {x y : List (Fin m)} (hlen : x.length = y.length) :
    IsBalanced (wordMult x - wordMult y) := by
  rw [isBalanced_iff]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, wordMult_apply]
  rw [← Nat.cast_sum, ← Nat.cast_sum, sum_count_univ x, sum_count_univ y, hlen, sub_self]

private lemma balancedMass_wordMult_sub_le {m : ℕ} (x y : List (Fin m)) :
    balancedMass (wordMult x - wordMult y) ≤ x.length := by
  rw [balancedMass_def, ← sum_count_univ x]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply, wordMult_apply]
  omega

private lemma dotReal_wordMult_sub {m : ℕ} (T : Fin m → ℝ) (x y : List (Fin m)) :
    dotReal T (wordMult x - wordMult y) = (x.map T).sum - (y.map T).sum := by
  rw [dotReal_def, ← dotReal_wordMult T x, ← dotReal_wordMult T y, dotReal_def, dotReal_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul]

/-- **`M-lem:good-transfer` (`lines 1755–1766`)**: if `T₁` and `T₂` are `q`-equivalent ordered
`m`-alphabets, then any labelled word `w : List (Fin m)` of length at most `2 * q + 1` contains an
additive square on `T₁` if and only if it contains an additive square on `T₂`. -/
theorem hasAdditiveSquare_iff_of_isOrderEquiv {m q : ℕ} {T₁ T₂ : Fin m → ℝ}
    (heqv : IsOrderEquiv q T₁ T₂) {w : List (Fin m)} (hw : w.length ≤ 2 * q + 1) :
    HasAdditiveSquare (w.map T₁) ↔ HasAdditiveSquare (w.map T₂) := by
  rw [hasAdditiveSquare_map_iff, hasAdditiveSquare_map_iff]
  have transfer : ∀ {A B : Fin m → ℝ}, IsOrderEquiv q A B →
      (∃ u x y v : List (Fin m),
        x ≠ [] ∧ x.length = y.length ∧ w = u ++ x ++ y ++ v ∧ (x.map A).sum = (y.map A).sum) →
      ∃ u x y v : List (Fin m),
        x ≠ [] ∧ x.length = y.length ∧ w = u ++ x ++ y ++ v ∧ (x.map B).sum = (y.map B).sum := by
    rintro A B hAB ⟨u, x, y, v, hx, hxy, hw_eq, hsumA⟩
    have hx_le_q : x.length ≤ q := by
      have hlen : u.length + x.length + y.length + v.length = w.length := by
        simpa [List.length_append, Nat.add_assoc] using (congrArg List.length hw_eq).symm
      omega
    let γ := wordMult x - wordMult y
    have hbal : IsBalanced γ := isBalanced_wordMult_sub hxy
    have hmass : balancedMass γ ≤ q := (balancedMass_wordMult_sub_le x y).trans hx_le_q
    have hdotA : dotReal A γ = 0 := by rw [dotReal_wordMult_sub, hsumA, sub_self]
    have hdotB : dotReal B γ = 0 := (hAB.2.2 γ hbal hmass).mp hdotA
    rw [dotReal_wordMult_sub, sub_eq_zero] at hdotB
    exact ⟨u, x, y, v, hx, hxy, hw_eq, hdotB⟩
  exact ⟨transfer heqv, transfer heqv.symm⟩

/-- Additive-square-free formulation of `M-lem:good-transfer`. -/
theorem isAdditiveSquareFree_iff_of_isOrderEquiv {m q : ℕ} {T₁ T₂ : Fin m → ℝ}
    (heqv : IsOrderEquiv q T₁ T₂) {w : List (Fin m)} (hw : w.length ≤ 2 * q + 1) :
    IsAdditiveSquareFree (w.map T₁) ↔ IsAdditiveSquareFree (w.map T₂) :=
  not_congr (hasAdditiveSquare_iff_of_isOrderEquiv heqv hw)

private lemma isAdditiveSquareFree_take {α : Type*} [AddCommMonoid α] {W : List α}
    (hW : IsAdditiveSquareFree W) (k : ℕ) :
    IsAdditiveSquareFree (W.take k) := by
  rintro ⟨u, x, y, v, hx, hlen, htake, hsum⟩
  refine hW ⟨u, x, y, v ++ W.drop k, hx, hlen, ?_, hsum⟩
  calc W = W.take k ++ W.drop k := (List.take_append_drop k W).symm
    _ = (u ++ x ++ y ++ v) ++ W.drop k := by rw [htake]
    _ = u ++ x ++ y ++ (v ++ W.drop k) := by simp [List.append_assoc]

/-- Finite-value characterization of `maxSquareFreeLen T = (N : ℕ∞)` (`lines 1790–1793`). -/
theorem maxSquareFreeLen_eq_natCast_iff {m : ℕ} (T : Fin m → ℝ) (N : ℕ) :
    maxSquareFreeLen T = (N : ℕ∞) ↔
      (∃ w : List (Fin m), w.length = N ∧ IsAdditiveSquareFree (w.map T)) ∧
      (∀ w : List (Fin m), w.length = N + 1 → HasAdditiveSquare (w.map T)) := by
  rw [maxSquareFreeLen_eq_sSup_map]
  set A : Set ℕ∞ := {(w.length : ℕ∞) | (w : List (Fin m)) (_ : IsAdditiveSquareFree (w.map T))}
  have h0A : (0 : ℕ∞) ∈ A := by
    refine ⟨[], ?_, rfl⟩
    rintro ⟨u, x, y, v, hx, _, hnil, _⟩
    have hlen : u.length + x.length + y.length + v.length = 0 := by
      simpa [List.length_append, Nat.add_assoc] using (congrArg List.length hnil).symm
    exact hx (List.length_eq_zero_iff.mp (by omega))
  constructor
  · intro hsup
    have hlt_top : sSup A < ⊤ := by rw [hsup]; exact ENat.natCast_lt_top N
    have hmem : (N : ℕ∞) ∈ A :=
      hsup ▸ Set.Nonempty.csSup_mem ⟨0, h0A⟩ (ENat.finite_of_sSup_lt_top hlt_top)
    obtain ⟨w₀, hw₀_sf, hw₀_len⟩ := hmem
    refine ⟨⟨w₀, Nat.cast_injective hw₀_len, hw₀_sf⟩, fun w hw_len ↦ ?_⟩
    by_contra hnot
    have hmem1 : ((N + 1 : ℕ) : ℕ∞) ∈ A := ⟨w, hnot, by simp [hw_len]⟩
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := hsup ▸ le_sSup hmem1
    exact absurd (Nat.cast_le.mp hle) (by omega)
  · rintro ⟨⟨w₀, hw₀_len, hw₀_sf⟩, hall_sq⟩
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨w, hw_sf, rfl⟩
      refine Nat.cast_le.mpr ?_
      by_contra hgt
      have hge : N + 1 ≤ w.length := by omega
      let w' := w.take (N + 1)
      have hw'_len : w'.length = N + 1 := List.length_take_of_le hge
      have hw'_sf : IsAdditiveSquareFree (w'.map T) := by
        dsimp [w']; rw [List.map_take]
        exact isAdditiveSquareFree_take hw_sf (N + 1)
      exact hw'_sf (hall_sq w' hw'_len)
    · exact le_sSup ⟨w₀, hw₀_sf, by simp [hw₀_len]⟩

private lemma maxSquareFreeLen_eq_of_isOrderEquiv {m q N : ℕ} {T₁ T₂ : Fin m → ℝ}
    (heqv : IsOrderEquiv q T₁ T₂) (hT₁ : maxSquareFreeLen T₁ = (N : ℕ∞))
    (hN : N + 1 ≤ 2 * q + 1) :
    maxSquareFreeLen T₂ = (N : ℕ∞) := by
  obtain ⟨⟨w₀, hw₀_len, hw₀_sf⟩, hall⟩ := (maxSquareFreeLen_eq_natCast_iff T₁ N).mp hT₁
  refine (maxSquareFreeLen_eq_natCast_iff T₂ N).mpr ⟨⟨w₀, hw₀_len, ?_⟩, fun w hw_len ↦ ?_⟩
  · exact (isAdditiveSquareFree_iff_of_isOrderEquiv heqv (by omega)).mp hw₀_sf
  · exact (hasAdditiveSquare_iff_of_isOrderEquiv heqv (by omega)).mp (hall w hw_len)

/-- **`M-prop:spectrum-transfer` (2) (`lines 1777–1783`)**: for every `m ≥ 2`, the finite real and
integer additive-square-free spectra on `m` letters coincide (`finiteRealSpectrum m =
finiteIntSpectrum m`), and for every cutoff `L ≥ 4`, any `m`-element real alphabet `T` with
`maxSquareFreeLen T = N < L` admits a primitive `(L / 2)`-model `S` of diameter at most
`universalModelDiam m (L / 2)` realizing the same finite value `maxSquareFreeLen S = N` (with the
explicit five-letter and `m ≥ 5` bounds). -/
theorem finite_spectrum_transfer {m : ℕ} (hm : 2 ≤ m) :
    finiteRealSpectrum m = finiteIntSpectrum m ∧
    (∀ L N : ℕ, 4 ≤ L → N < L →
      ∀ T : Fin m → ℝ, StrictMono T → maxSquareFreeLen T = (N : ℕ∞) →
        ∃ S : Fin m → ℤ,
          IsPrimitiveAlphabet S ∧
          IsOrderModel (L / 2) T S ∧
          alphabetDiam S ≤ universalModelDiam m (L / 2) ∧
          maxSquareFreeLen (fun i ↦ (S i : ℝ)) = (N : ℕ∞)) ∧
    (∀ L : ℕ, 4 ≤ L →
      universalModelDiam 5 (L / 2) = (L / 2) ^ 2 * (L / 2 + 1) ∧
      (5 ≤ m → universalModelDiam m (L / 2) ≤ ∑ j ∈ Finset.Ico 2 (m - 1), (L / 2) ^ j)) := by
  refine ⟨Set.ext fun N ↦ ⟨?_, ?_⟩, fun L N hL hNL T hT hlen ↦ ?_, fun L hL ↦ ?_⟩
  · rintro ⟨T, hT, hlen⟩
    let q : ℕ := max 2 ((N + 1) / 2)
    obtain ⟨S, hS_mod, _, _⟩ :=
      exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam hm (exists_isOrderModel q hT)
    refine ⟨S, hS_mod.strictMono_int, ?_⟩
    exact maxSquareFreeLen_eq_of_isOrderEquiv hS_mod hlen (by dsimp [q]; omega)
  · rintro ⟨S, hS, hlen⟩
    exact ⟨fun i ↦ (S i : ℝ), fun _ _ hij ↦ Int.cast_lt.mpr (hS hij), hlen⟩
  · obtain ⟨S, hS_mod, hS_prim, hS_diam⟩ :=
      exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam hm
        (exists_isOrderModel (L / 2) hT)
    refine ⟨S, hS_prim, hS_mod,
      hS_diam.le.trans (minModelDiam_le_universalModelDiam hT),
      maxSquareFreeLen_eq_of_isOrderEquiv hS_mod hlen (by omega)⟩
  · have hq : 2 ≤ L / 2 := by omega
    exact ⟨universalModelDiam_five_eq hq,
      fun hm5 ↦ (universalModelDiam_le_sum_Ico_of_five_le hm5 hq).2⟩

/-- **`M-prop:spectrum-transfer` (1) (`lines 1772–1776`)**: four-letter spectrum equality
`finiteRealSpectrum 4 = finiteIntSpectrum 4` and explicit `(L / 2) * (L / 2 + 1)` diameter bound
below cutoff `L ≥ 4`. -/
theorem finite_spectrum_four :
    finiteRealSpectrum 4 = finiteIntSpectrum 4 ∧
    (∀ L N : ℕ, 4 ≤ L → N < L →
      ∀ T : Fin 4 → ℝ, StrictMono T → maxSquareFreeLen T = (N : ℕ∞) →
        ∃ S : Fin 4 → ℤ,
          IsPrimitiveAlphabet S ∧
          IsOrderModel (L / 2) T S ∧
          alphabetDiam S ≤ (L / 2) * (L / 2 + 1) ∧
          maxSquareFreeLen (fun i ↦ (S i : ℝ)) = (N : ℕ∞)) := by
  have hmain := finite_spectrum_transfer (m := 4) (by decide)
  refine ⟨hmain.1, fun L N hL hNL T hT hlen ↦ ?_⟩
  obtain ⟨S, hprim, hmod, hdiam, hS_len⟩ := hmain.2.1 L N hL hNL T hT hlen
  rw [universalModelDiam_four_eq (by omega : 2 ≤ L / 2)] at hdiam
  exact ⟨S, hprim, hmod, hdiam, hS_len⟩

end AdditiveSquaresAndSpectra

section FixedRelationLine

/-- **`M-rem:relation-line` (anisotropic four-letter rank-two bound, `lines 1820–1825`)**: if an
ordered four-letter real alphabet `T` satisfies two balanced relations `δ₀, δ₁` of masses at most
`μ` and `q` whose deleted vectors are `ℚ`-linearly independent, then `T` is positively affinely
equivalent to a primitive integer alphabet `S` of diameter at most `μ * q` (which is therefore an
order-preserving `r`-model of `T` for every `r`). -/
theorem anisotropic_four_rank_two_bound {μ q : ℕ} {T : Fin 4 → ℝ} (hT : StrictMono T)
    {δ₀ δ₁ : Fin 4 → ℤ} (hb₀ : IsBalanced δ₀) (hm₀ : balancedMass δ₀ ≤ μ)
    (hd₀ : dotReal T δ₀ = 0) (hb₁ : IsBalanced δ₁) (hm₁ : balancedMass δ₁ ≤ q)
    (hd₁ : dotReal T δ₁ = 0)
    (hli : LinearIndependent ℚ ![fun j ↦ (deleteZero δ₀ j : ℚ), fun j ↦ (deleteZero δ₁ j : ℚ)]) :
    ∃ S : Fin 4 → ℤ,
      S 0 = 0 ∧
      IsPrimitiveAlphabet S ∧
      StrictMono S ∧
      alphabetDiam S ≤ μ * q ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i : Fin 4, T i = T 0 + c * (S i : ℝ)) ∧
      (∀ r : ℕ, IsOrderModel r T S) := by
  let Q := max μ q
  let δ : Fin 2 → (Fin 4 → ℤ) := ![δ₀, δ₁]
  have hδ_mem : ∀ j : Fin 2, δ j ∈ zeroProfile Q T := fun j ↦ by
    fin_cases j
    · exact ⟨hb₀, hm₀.trans (le_max_left μ q), hd₀⟩
    · exact ⟨hb₁, hm₁.trans (le_max_right μ q), hd₁⟩
  have hli' : LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ)) := by
    convert hli using 1
    ext j i; fin_cases j <;> rfl
  have hrank_ge : 2 ≤ shortRelRank Q T := by
    rw [shortRelRank_def]
    calc 2 = Module.finrank ℚ
          (Submodule.span ℚ (Set.range fun j i ↦ (deleteZero (δ j) i : ℚ))) := by
          rw [finrank_span_eq_card hli', Fintype.card_fin]
      _ ≤ Module.finrank ℚ (shortRelSubspace Q T) := Submodule.finrank_mono (by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          exact deleteZero_mem_shortRelSubspace (hδ_mem j))
  have hrank_lt : shortRelRank Q T < 3 := shortRelRank_lt (n := 3) (by decide) Q hT
  have hrank : shortRelRank Q T = 2 := by omega
  obtain ⟨S, hS0, hS_prim, hS_sm, _, haff, hbal_iff, hdiam_prod, _⟩ :=
    max_rank_primitive_model_of_basis (n := 3) (by decide) hT hrank hδ_mem hli'
  have hprod_le : (∏ j : Fin 2, balancedMass (δ j)) ≤ μ * q := by
    rw [Fin.prod_univ_two]
    exact Nat.mul_le_mul hm₀ hm₁
  exact ⟨S, hS0, hS_prim, hS_sm, hdiam_prod.trans hprod_le, haff,
    fun r ↦ isOrderModel_iff_int.mpr ⟨hT, hS_sm, fun γ hγ _ ↦ hbal_iff γ hγ⟩⟩

/-- The one-parameter four-letter relation line `{0, 1, x, x + 2}` (`lines 1833–1834`). -/
def relationLine (x : ℝ) : Fin 4 → ℝ :=
  ![0, 1, x, x + 2]

theorem relationLine_def (x : ℝ) :
    relationLine x = ![0, 1, x, x + 2] :=
  rfl

/-- Fixed primitive mass-`3` balanced relation `(2, -2, -1, 1)` on `relationLine x`
(`line 1834`). -/
def relationLineFixedRel : Fin 4 → ℤ :=
  ![2, -2, -1, 1]

theorem relationLineFixedRel_def :
    relationLineFixedRel = ![2, -2, -1, 1] :=
  rfl

/-- **`M-rem:relation-line` (finiteness and `μ ⌊L/2⌋` rationality on `{0, 1, x, x + 2}`,
`lines 1825–1838`)**:
1. For every `x > 1`, `relationLine x` is strictly increasing and annihilates the primitive
   mass-`3` balanced relation `relationLineFixedRel = ![2, -2, -1, 1]`.
2. If a labelled word `w : List (Fin 4)` of length `L` avoids additive squares at some point
   `x₀ > 1` of the line, then every `x > 1` where `w` contains an additive square on
   `relationLine x` is rational (`x = S 2 / S 1`) and positively affinely equivalent to a primitive
   integer four-alphabet `S` of diameter at most `3 * (L / 2)` (`249` when `L = 167`), and the
   failure set `{x : ℝ | 1 < x ∧ HasAdditiveSquare (w.map (relationLine x))}` is finite. -/
theorem relationLine_failure_set_finite :
    IsBalanced relationLineFixedRel ∧
    alphabetGcd relationLineFixedRel = 1 ∧
    balancedMass relationLineFixedRel = 3 ∧
    (∀ x : ℝ, 1 < x →
      StrictMono (relationLine x) ∧ dotReal (relationLine x) relationLineFixedRel = 0) ∧
    (3 * (167 / 2) = 249) ∧
    (∀ (L : ℕ) (w : List (Fin 4)), w.length = L →
      (∃ x₀ : ℝ, 1 < x₀ ∧ IsAdditiveSquareFree (w.map (relationLine x₀))) →
      (∀ x : ℝ, 1 < x → HasAdditiveSquare (w.map (relationLine x)) →
        ∃ S : Fin 4 → ℤ,
          S 0 = 0 ∧ IsPrimitiveAlphabet S ∧ StrictMono S ∧
          alphabetDiam S ≤ 3 * (L / 2) ∧
          0 < S 1 ∧ x = (S 2 : ℝ) / (S 1 : ℝ) ∧
          ∃ r : ℚ, (r : ℝ) = x) ∧
      {x : ℝ | 1 < x ∧ HasAdditiveSquare (w.map (relationLine x))}.Finite) := by
  have hbal₀ : IsBalanced relationLineFixedRel := by
    rw [isBalanced_iff, Fin.sum_univ_four, relationLineFixedRel_def]; decide
  have hgcd₀ : alphabetGcd relationLineFixedRel = 1 := by
    rw [alphabetGcd_def, relationLineFixedRel_def]; decide
  have hmass₀ : balancedMass relationLineFixedRel = 3 := by
    rw [balancedMass_def, Fin.sum_univ_four, relationLineFixedRel_def]; decide
  have hline : ∀ x : ℝ, 1 < x →
      StrictMono (relationLine x) ∧ dotReal (relationLine x) relationLineFixedRel = 0 :=
    fun x hx ↦ by
      refine ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, ?_⟩
      · fin_cases i
        · change (0 : ℝ) < 1; norm_num
        · change (1 : ℝ) < x; exact hx
        · change x < x + 2; linarith
      · rw [dotReal_def, Fin.sum_univ_four, relationLine_def, relationLineFixedRel_def]
        change ((2 : ℤ) : ℝ) * 0 + (-2 : ℤ) * 1 + (-1 : ℤ) * x + (1 : ℤ) * (x + 2) = 0
        push_cast; ring
  refine ⟨hbal₀, hgcd₀, hmass₀, hline, by decide, fun L w hw_len ⟨x₀, hx₀, hsf₀⟩ ↦ ?_⟩
  have hfail : ∀ x : ℝ, 1 < x → HasAdditiveSquare (w.map (relationLine x)) →
      ∃ S : Fin 4 → ℤ,
        S 0 = 0 ∧ IsPrimitiveAlphabet S ∧ StrictMono S ∧
        alphabetDiam S ≤ 3 * (L / 2) ∧
        0 < S 1 ∧ x = (S 2 : ℝ) / (S 1 : ℝ) ∧
        ∃ r : ℚ, (r : ℝ) = x := by
    intro x hx hsq
    obtain ⟨u, a, b, v, ha_ne, hab_len, hw_eq, hsum_x⟩ :=
      (hasAdditiveSquare_map_iff (relationLine x) w).mp hsq
    have ha_le : a.length ≤ L / 2 := by
      have hlen : u.length + a.length + b.length + v.length = L := by
        rw [← hw_len]
        simpa [List.length_append, Nat.add_assoc] using (congrArg List.length hw_eq).symm
      omega
    let γ := wordMult a - wordMult b
    have hγ_bal : IsBalanced γ := isBalanced_wordMult_sub hab_len
    have hγ_mass : balancedMass γ ≤ L / 2 := (balancedMass_wordMult_sub_le a b).trans ha_le
    have hγ_dot_x : dotReal (relationLine x) γ = 0 := by
      rw [dotReal_wordMult_sub, hsum_x, sub_self]
    have hγ_dot_x₀ : dotReal (relationLine x₀) γ ≠ 0 := fun h0 ↦ by
      rw [dotReal_wordMult_sub, sub_eq_zero] at h0
      exact hsf₀ ((hasAdditiveSquare_map_iff (relationLine x₀) w).mpr
        ⟨u, a, b, v, ha_ne, hab_len, hw_eq, h0⟩)
    have hli : LinearIndependent ℚ
        ![fun j ↦ (deleteZero relationLineFixedRel j : ℚ), fun j ↦ (deleteZero γ j : ℚ)] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hcR : ∀ j : Fin 3,
          (c 0 : ℝ) * (deleteZero relationLineFixedRel j : ℝ) +
            (c 1 : ℝ) * (deleteZero γ j : ℝ) = 0 := fun j ↦ by
        have hj := congrFun hc j
        simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hj
        exact_mod_cast hj
      have heval : (c 0 : ℝ) * dotReal (relationLine x₀) relationLineFixedRel +
          (c 1 : ℝ) * dotReal (relationLine x₀) γ = 0 := by
        rw [hbal₀.dotReal_eq_sum_translateZero, hγ_bal.dotReal_eq_sum_translateZero,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hlin : ((c 0 : ℝ) * (deleteZero relationLineFixedRel j : ℝ) +
            (c 1 : ℝ) * (deleteZero γ j : ℝ)) * translateZero (relationLine x₀) j = 0 := by
          rw [hcR j, zero_mul]
        linarith
      rw [(hline x₀ hx₀).2, mul_zero, zero_add] at heval
      have hc1 : c 1 = 0 := by
        have hc1R : (c 1 : ℝ) = 0 := (mul_eq_zero.mp heval).resolve_right hγ_dot_x₀
        exact_mod_cast hc1R
      have hc0 : c 0 = 0 := by
        have hj2 := congrFun hc 2
        simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, hc1, zero_mul, add_zero, Pi.zero_apply,
          deleteZero_apply, relationLineFixedRel_def] at hj2
        simpa using hj2
      intro k; fin_cases k <;> assumption
    obtain ⟨S, hS0, hS_prim, hS_sm, hS_diam, ⟨c, hc_pos, haff⟩, _⟩ :=
      anisotropic_four_rank_two_bound (hline x hx).1 hbal₀ hmass₀.le (hline x hx).2
        hγ_bal hγ_mass hγ_dot_x hli
    have hS1_pos : 0 < S 1 := hS0 ▸ hS_sm (by decide : (0 : Fin 4) < 1)
    have h1 : 1 = c * (S 1 : ℝ) := by
      simpa [relationLine_def] using haff 1
    have h2 : x = c * (S 2 : ℝ) := by
      simpa [relationLine_def] using haff 2
    have hS1_ne : (S 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hS1_pos.ne'
    have hx_eq : x = (S 2 : ℝ) / (S 1 : ℝ) := by
      rw [eq_div_iff hS1_ne]
      calc x * (S 1 : ℝ) = c * (S 2 : ℝ) * (S 1 : ℝ) := by rw [h2]
        _ = (c * (S 1 : ℝ)) * (S 2 : ℝ) := by ring
        _ = (S 2 : ℝ) := by rw [← h1, one_mul]
    refine ⟨S, hS0, hS_prim, hS_sm, hS_diam, hS1_pos, hx_eq,
      ⟨(S 2 : ℚ) / (S 1 : ℚ), by push_cast; exact hx_eq.symm⟩⟩
  refine ⟨hfail, ?_⟩
  let Bnd : ℤ := (3 * (L / 2) : ℕ)
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc 0 Bnd
  refine (box.finite_toSet.image (fun S : Fin 4 → ℤ ↦ (S 2 : ℝ) / (S 1 : ℝ))).subset ?_
  rintro x ⟨hx1, hsq⟩
  obtain ⟨S, hS0, _, hS_sm, hS_diam, _, hx_eq, _⟩ := hfail x hx1 hsq
  refine ⟨S, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩),
    hx_eq.symm⟩
  · exact hS0 ▸ hS_sm.monotone (Fin.zero_le i)
  · have hlast : S 3 ≤ Bnd := by
      have hd : (alphabetDiam S : ℤ) = S 3 := by
        rw [intCast_alphabetDiam_succ hS_sm.monotone, hS0, sub_zero]; rfl
      rw [← hd]; dsimp [Bnd]; exact_mod_cast hS_diam
    exact (hS_sm.monotone (Fin.le_last i)).trans hlast

end FixedRelationLine

section LabelRealizationLength

/-- Nathanson's label-level realization length `N(h, k)` (`M-rem:label-length`, `lines 1901–1903`):
the least `N : ℕ` such that every `h`-fold sumset size `|h • A|` of a `k`-element integer set `A`
is attained by a `k`-element integer set `B ⊆ [0, N - 1]`. -/
noncomputable def labelRealizationLen (h k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ A : Finset ℤ, A.card = k →
    ∃ B : Finset ℤ, B.card = k ∧ (∀ b ∈ B, 0 ≤ b ∧ b < (N : ℤ)) ∧ (h • B).card = (h • A).card}

theorem labelRealizationLen_def (h k : ℕ) :
    labelRealizationLen h k =
      sInf {N : ℕ | ∀ A : Finset ℤ, A.card = k →
        ∃ B : Finset ℤ, B.card = k ∧ (∀ b ∈ B, 0 ≤ b ∧ b < (N : ℤ)) ∧
          (h • B).card = (h • A).card} :=
  rfl

private lemma multiset_sum_map_intCast (u : Multiset ℤ) :
    (u.map (Int.cast : ℤ → ℝ)).sum = (u.sum : ℝ) := by
  induction u using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, Multiset.sum_zero, Multiset.sum_zero, Int.cast_zero]
  | @cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Int.cast_add, ih]

/-- **`M-rem:label-length` (`lines 1900–1916`)**: for `h ≥ 2` and `k ≥ 3`,
`labelRealizationLen h k ≤ 1 + universalModelDiam k h ≤ 1 + ∑_{j=0}^{k-2} h^j`, and for `k ≥ 5`,
`labelRealizationLen h k ≤ 1 + ∑_{j=2}^{k-2} h^j`. -/
theorem labelRealizationLen_bounds {h k : ℕ} (hh : 2 ≤ h) (hk : 3 ≤ k) :
    labelRealizationLen h k ≤ 1 + universalModelDiam k h ∧
    1 + universalModelDiam k h ≤ 1 + ∑ j ∈ Finset.range (k - 1), h ^ j ∧
    (5 ≤ k → labelRealizationLen h k ≤ 1 + ∑ j ∈ Finset.Ico 2 (k - 1), h ^ j) := by
  have hmem : 1 + universalModelDiam k h ∈
      {N : ℕ | ∀ A : Finset ℤ, A.card = k →
        ∃ B : Finset ℤ, B.card = k ∧ (∀ b ∈ B, 0 ≤ b ∧ b < (N : ℤ)) ∧
          (h • B).card = (h • A).card} := by
    intro A hA
    let emb : Fin k ↪o ℤ := A.orderEmbOfFin hA
    let T : Fin k → ℝ := fun i ↦ ((emb i : ℤ) : ℝ)
    have hT_sm : StrictMono T := fun i j hij ↦ Int.cast_lt.mpr (emb.strictMono hij)
    obtain ⟨S, hS_mod, hS_prim, hS_diam⟩ :=
      exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam (by omega : 2 ≤ k)
        (exists_isOrderModel h hT_sm)
    have hS_sm : StrictMono S := hS_mod.strictMono_int
    have hdiam_le : alphabetDiam S ≤ universalModelDiam k h :=
      hS_diam.le.trans (minModelDiam_le_universalModelDiam hT_sm)
    let B : Finset ℤ := Finset.univ.image S
    have hB_card : B.card = k := by
      rw [Finset.card_image_of_injective _ hS_sm.injective, Finset.card_fin]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hS0 : S 0 = 0 := (isPrimitiveAlphabet_iff S).mp hS_prim |>.1
    have hSl : S (Fin.last k') = (alphabetDiam S : ℤ) := by
      rw [intCast_alphabetDiam_succ hS_sm.monotone, hS0, sub_zero]
    have hB_bd : ∀ b ∈ B, 0 ≤ b ∧ b < ((1 + universalModelDiam (k' + 1) h : ℕ) : ℤ) := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨hS0 ▸ hS_sm.monotone (Fin.zero_le i), ?_⟩
      have hi_le : S i ≤ (alphabetDiam S : ℤ) := hSl ▸ hS_sm.monotone (Fin.le_last i)
      have hH_le : (alphabetDiam S : ℤ) ≤ (universalModelDiam (k' + 1) h : ℤ) := by
        exact_mod_cast hdiam_le
      push_cast; omega
    let AR : Finset ℝ := A.image (Int.cast : ℤ → ℝ)
    have hAR_coe : (AR : Set ℝ) = Set.range T := by
      have hrng : Set.range emb = (A : Set ℤ) := Finset.range_orderEmbOfFin A hA
      ext x; simp only [AR, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range, T]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨i, hi⟩ := hrng.symm.subset hz
        exact ⟨i, by rw [hi]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨emb i, hrng.subset ⟨i, rfl⟩, rfl⟩
    have hiso_cast : IsAddFreimanIso h (A : Set ℤ) (AR : Set ℝ) (Int.cast : ℤ → ℝ) := by
      refine ⟨⟨fun a ha ↦ ?_, fun a _ b _ hab ↦ Int.cast_injective hab, ?_⟩,
        fun u v _ _ _ _ ↦ ?_⟩
      · simp only [AR, Finset.coe_image, Set.mem_image]; exact ⟨a, ha, rfl⟩
      · rintro x hx; simp only [AR, Finset.coe_image, Set.mem_image] at hx; exact hx
      · rw [multiset_sum_map_intCast, multiset_sum_map_intCast, Int.cast_inj]
    have hiso_mod : IsAddFreimanIso h (AR : Set ℝ) (B : Set ℤ) (orderMap T S) := by
      rw [hAR_coe, show (B : Set ℤ) = Set.range S by simp [B]]
      exact (isOrderModel_iff_isAddFreimanIso_orderMap.mp hS_mod).2.2
    have hcard_eq : (h • B).card = (h • A).card :=
      (card_nsmul_eq_of_isAddFreimanIso hiso_mod).trans
        (card_nsmul_eq_of_isAddFreimanIso hiso_cast)
    exact ⟨B, hB_card, hB_bd, hcard_eq⟩
  have hle_H : labelRealizationLen h k ≤ 1 + universalModelDiam k h :=
    Nat.sInf_le hmem
  exact ⟨hle_H, Nat.add_le_add_left (universalModelDiam_two_sided hk hh).2.2 1,
    fun hk5 ↦ hle_H.trans
      (Nat.add_le_add_left (universalModelDiam_le_sum_Ico_of_five_le hk5 hh).2 1)⟩

end LabelRealizationLength

section WitnessesTable

/-- **`S-tab:witnesses` (`lines 2280–2303`)**: consolidated formal verification of all 12 explicit
constructions, extremal witnesses, and equality models in Technical Supplement Table 2. -/
theorem witnesses_table_summary :
    -- Row 1: Thm. A, rank 0 (`rankZeroFourModel q`, diameter `L_4(q)`)
    (∀ q : ℕ, 2 ≤ q →
      IsPrimitiveAlphabet (rankZeroFourModel q) ∧
      HasNoShortRelInt q (rankZeroFourModel q) ∧
      alphabetDiam (rankZeroFourModel q) = minRelFreeDiam 4 q) ∧
    -- Row 2: Thm. A, rank 1 (`corankTwoWitness 1 q θ`, model `![0, 1, q + 1, q * (q + 1)]`)
    (∀ (q : ℕ) (θ : ℝ), 2 ≤ q → 0 < θ → θ < 1 → Irrational θ →
      IsPrimitiveAlphabet (corankTwoModel 1 q) ∧
      IsOrderModel q (corankTwoWitness 1 q θ) (corankTwoModel 1 q) ∧
      minModelDiam q (corankTwoWitness 1 q θ) = q * (q + 1) ∧
      alphabetDiam (corankTwoModel 1 q) = q * (q + 1)) ∧
    -- Row 3: Thm. A, rank 2 (`![0, q, q + 1, q^2]`, diameter `q^2`)
    (∀ q : ℕ, 2 ≤ q →
      shortRelRank q ![0, (q : ℝ), (q : ℝ) + 1, (q : ℝ) ^ 2] = 2 ∧
      minModelDiam q ![0, (q : ℝ), (q : ℝ) + 1, (q : ℝ) ^ 2] = q ^ 2) ∧
    -- Rows 4 & 5: Thm. B, rank 0 (`fiveRankZeroModel q` for `q ≥ 3` and `q = 2`)
    (∀ q : ℕ, 3 ≤ q →
      IsPrimitiveAlphabet (fiveRankZeroModel q) ∧
      HasNoShortRelInt q (fiveRankZeroModel q) ∧
      alphabetDiam (fiveRankZeroModel q) = q * minRelFreeDiam 4 q + 1) ∧
    (IsPrimitiveAlphabet fiveRelFreeTwo ∧
      HasNoShortRelInt 2 fiveRelFreeTwo ∧
      alphabetDiam fiveRelFreeTwo = 11 ∧
      minRelFreeDiam 5 2 = 11) ∧
    -- Row 6: Thm. B, rank 2 (`corankTwoWitness 2 q θ`, diameter `q^2 * (q + 1)`)
    (∀ (q : ℕ) (θ : ℝ), 2 ≤ q → 0 < θ → θ < 1 → Irrational θ →
      IsPrimitiveAlphabet (corankTwoModel 2 q) ∧
      IsOrderModel q (corankTwoWitness 2 q θ) (corankTwoModel 2 q) ∧
      minModelDiam q (corankTwoWitness 2 q θ) = q ^ 2 * (q + 1) ∧
      alphabetDiam (corankTwoModel 2 q) = q ^ 2 * (q + 1)) ∧
    -- Row 7: Thm. E / corank-two extremal family (`diameter q^(m - 3) * (q + 1)`)
    (∀ (k q : ℕ) (θ : ℝ), 2 ≤ q → 0 < θ → θ < 1 → Irrational θ →
      IsPrimitiveAlphabet (corankTwoModel k q) ∧
      IsOrderModel q (corankTwoWitness k q θ) (corankTwoModel k q) ∧
      minModelDiam q (corankTwoWitness k q θ) = q ^ k * (q + 1) ∧
      alphabetDiam (corankTwoModel k q) = q ^ k * (q + 1)) ∧
    -- Row 8: Thm. C (`![0, θ, 1, 2, 4, 8]` modeled by `![0, 1, 3, 6, 12, 24]`, diameter `24`)
    (corankTwoModel 3 2 = ![0, 1, 3, 6, 12, 24] ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → Irrational θ →
        IsOrderModel 2 (corankTwoWitness 3 2 θ) ![0, 1, 3, 6, 12, 24] ∧
        minModelDiam 2 (corankTwoWitness 3 2 θ) = 24 ∧
        alphabetDiam (![0, 1, 3, 6, 12, 24] : Fin 6 → ℤ) = 24) ∧
    -- Rows 9 & 10: Cor. M-thm:cluster-model at `q = 2` (`12`) and `q = 3` (`33`)
    (∀ θ η : ℝ, 0 < θ → θ < η → η < 1 → LinearIndependent ℚ ![1, θ, η] →
      (IsPrimitiveAlphabet ![0, 6, 7, 10, 12] ∧
        IsOrderModel 2 ![0, 1, 1 + θ, 1 + η, 2] ![0, 6, 7, 10, 12] ∧
        alphabetDiam (![0, 6, 7, 10, 12] : Fin 5 → ℤ) = 12) ∧
      (IsPrimitiveAlphabet ![0, 22, 23, 29, 33] ∧
        IsOrderModel 3 ![0, 2, 2 + θ, 2 + η, 3] ![0, 22, 23, 29, 33] ∧
        alphabetDiam (![0, 22, 23, 29, 33] : Fin 5 → ℤ) = 33)) ∧
    -- Rows 11 & 12: Prop. M-prop:proper-power at `q = 4` (`48`) and `q = 6` (`150`)
    (∀ θ η : ℝ, 0 < θ → θ < η → η < 1 → LinearIndependent ℚ ![1, θ, η] →
      (properPowerAlphabet 2 = ![0, 1, 10, 16, 48] ∧
        IsOrderModel 4 (properPowerReal 2 θ η) ![0, 1, 10, 16, 48] ∧
        alphabetDiam (![0, 1, 10, 16, 48] : Fin 5 → ℤ) = 48) ∧
      (properPowerAlphabet 3 = ![0, 2, 21, 30, 150] ∧
        IsOrderModel 6 (properPowerReal 3 θ η) ![0, 2, 21, 30, 150] ∧
        alphabetDiam (![0, 2, 21, 30, 150] : Fin 5 → ℤ) = 150)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨isPrimitiveAlphabet_rankZeroFourModel q, hasNoShortRelInt_rankZeroFourModel hq,
      (alphabetDiam_rankZeroFourModel q).trans (minRelFreeDiam_four_eq hq).symm⟩
  · intro q θ hq hθ0 hθ1 hθ
    have hsh := corankTwoWitness_sharp 1 hq hθ0 hθ1 hθ
    simpa [pow_one] using
      show IsPrimitiveAlphabet (corankTwoModel 1 q) ∧
        IsOrderModel q (corankTwoWitness 1 q θ) (corankTwoModel 1 q) ∧
        minModelDiam q (corankTwoWitness 1 q θ) = q ^ 1 * (q + 1) ∧
        alphabetDiam (corankTwoModel 1 q) = q ^ 1 * (q + 1) from
        ⟨isPrimitiveAlphabet_corankTwoModel 1 q, isOrderModel_corankTwoModel hq hθ0 hθ1 hθ,
          hsh.2.2.2.2.2, alphabetDiam_corankTwoModel 1 q⟩
  · intro q hq
    have h2 := four_rank_two_sharp q hq
    exact ⟨h2.2.1, h2.2.2⟩
  · intro q hq3
    have hq2 : 2 ≤ q := by omega
    have hne2 : q ≠ 2 := by omega
    obtain ⟨hp, hno, _, _⟩ := five_rank_zero_explicit hq2
    refine ⟨hp, hno, ?_⟩
    rw [fiveRankZeroModel_def]; simp only [hne2, ↓reduceIte]
    have hc_eq : rankZeroFourModel q 3 = ((minRelFreeDiam 4 q : ℕ) : ℤ) := by
      have h1 := alphabetDiam_rankZeroFourModel q
      have h2 := minRelFreeDiam_four_eq hq2
      rw [alphabetDiam_succ, show (Fin.last 3 : Fin 4) = 3 from rfl,
        rankZeroFourModel_zero, sub_zero] at h1
      have hc_nn : 0 ≤ rankZeroFourModel q 3 := by
        have := (hasNoShortRelInt_rankZeroFourModel hq2).1.monotone (Fin.zero_le 3)
        simpa using this
      omega
    rw [alphabetDiam_snoc_of_nonneg (by decide : 1 ≤ 4) (by simp)
      (by rw [hc_eq]; positivity), hc_eq]
    have hcast :
        (q : ℤ) * (minRelFreeDiam 4 q : ℤ) + 1 = ((q * minRelFreeDiam 4 q + 1 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, Int.toNat_natCast]
  · obtain ⟨hp, hno, hd⟩ := hasNoShortRelInt_fiveRelFreeTwo
    exact ⟨hp, hno, hd, minRelFreeDiam_five_two⟩
  · intro q θ hq hθ0 hθ1 hθ
    exact ⟨isPrimitiveAlphabet_corankTwoModel 2 q, isOrderModel_corankTwoModel hq hθ0 hθ1 hθ,
      (corankTwoWitness_sharp 2 hq hθ0 hθ1 hθ).2.2.2.2.2, alphabetDiam_corankTwoModel 2 q⟩
  · intro k q θ hq hθ0 hθ1 hθ
    exact ⟨isPrimitiveAlphabet_corankTwoModel k q, isOrderModel_corankTwoModel hq hθ0 hθ1 hθ,
      (corankTwoWitness_sharp k hq hθ0 hθ1 hθ).2.2.2.2.2, alphabetDiam_corankTwoModel k q⟩
  · have hm_eq : corankTwoModel 3 2 = ![0, 1, 3, 6, 12, 24] := by
      ext i; fin_cases i
      · exact corankTwoModel_zero 3 2
      · exact corankTwoModel_one 3 2
      · exact (corankTwoModel_succ_succ 3 2 0).trans (by decide)
      · exact (corankTwoModel_succ_succ 3 2 1).trans (by decide)
      · exact (corankTwoModel_succ_succ 3 2 2).trans (by decide)
      · exact (corankTwoModel_succ_succ 3 2 3).trans (by decide)
    refine ⟨hm_eq, fun θ hθ0 hθ1 hθ ↦ ?_⟩
    rw [← hm_eq]
    exact ⟨isOrderModel_corankTwoModel (q := 2) (by decide) hθ0 hθ1 hθ,
      (corankTwoWitness_sharp 3 (q := 2) (by decide) hθ0 hθ1 hθ).2.2.2.2.2,
      alphabetDiam_corankTwoModel 3 2⟩
  · intro θ η hθ0 hθη hη1 hli
    have hc := cluster_five_exact (q := 2) (by decide) hθ0 hθη hη1 hli
    exact ⟨hc.2.2.2.1.2, hc.2.2.2.2.2⟩
  · intro θ η hθ0 hθη hη1 hli
    have hp2 := proper_power_family (r := 2) (by decide) (by decide) hθ0 hθη hη1 hli
    have hp3 := proper_power_family (r := 3) (by decide) (by decide) hθ0 hθη hη1 hli
    have hs := proper_power_scope
    exact ⟨⟨hs.2.1.1, hs.2.1.1 ▸ hp2.2.1, hs.2.1.1 ▸ hs.2.1.2⟩,
      ⟨hs.2.2.1.1, hs.2.2.1.1 ▸ hp3.2.1, hs.2.2.1.1 ▸ hs.2.2.1.2⟩⟩

end WitnessesTable

end Papers.arxiv_2609_08915
