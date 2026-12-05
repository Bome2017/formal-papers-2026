module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2608_22291.Defs

import PaperLib.Combinatorics.Young.BoxGeneratingSeries
import PaperLib.Combinatorics.Young.HookSum
import PaperLib.NumberTheory.QSeries.A2Bailey
import Mathlib.FieldTheory.RatFunc.Basic
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Pairing Index-Width Theorem and Gaussian $q$-Binomial Generating Function

This module formalizes the residual-span generating function, the pairing index-width theorem, and
its Gaussian $q$-binomial generating function from *The Partition Pairing Theorems I*, via the gap
bijection for distinct-part partitions and the finite $q$-Vandermonde identity.

## Main declarations

- `gapList`, `unGapList`, `distinctGapEquiv`: gap bijection between distinct-part partitions of
  length `ℓ` and `Fin ℓ → ℕ`, with exact weight (`eq_gap_weight`), alternating-sum (`eq_gap_alt`),
  and residual-span (`eq_gap_res`) formulas.
- `sum_pow_sq_mul_qBinom_mul_qBinom`, `qBinom_series_mul_qPochhammer`, `residual_span_gf`: finite
  $q$-Vandermonde identity, formal $q$-binomial series inversion, and generating function for
  distinct-part partitions with bounded residual span `residualSpan p ≤ 2 * h + 1`.
- `width_bounded_pairing_gf`, `card_filter_pairingIndex_le_pairingWidth`,
  `card_filter_pairingIndex_pairingWidth`, `pairing_width_gaussian_gf`: width-bounded pairing
  generating function `(x q; q)_B⁻¹`, the pairing index-width equidistribution for `N_{a,b}(n)`,
  and its Gaussian $q$-binomial generating function.

## Source correspondence

Formalizes the residual-span lemma, the pairing index--width theorem, and the Gaussian
$q$-binomial generating function for `N_{a,b}(n)` from Section "The partition pairing theorem" of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2608_22291

/-! ### Gap Bijection for Distinct-Part Partitions -/

/-- The gap sequence `(u₀ - u₁ - 1, …, u_{ℓ-2} - u_{ℓ-1} - 1, u_{ℓ-1} - 1)` of a list `l` of
positive strictly decreasing parts. -/
def gapList : List ℕ → List ℕ
  | [] => []
  | [u] => [u - 1]
  | u :: v :: t => (u - v - 1) :: gapList (v :: t)

/-- Definitional unfolding of `gapList` on the empty list. -/
@[simp, grind =] theorem gapList_nil : gapList [] = [] := rfl

/-- Definitional unfolding of `gapList` on a singleton list. -/
@[simp, grind =] theorem gapList_singleton (u : ℕ) : gapList [u] = [u - 1] := rfl

/-- Definitional unfolding of `gapList` on a list of length at least `2`. -/
@[simp, grind =] theorem gapList_cons_cons (u v : ℕ) (t : List ℕ) :
    gapList (u :: v :: t) = (u - v - 1) :: gapList (v :: t) := rfl

/-- `gapList` preserves list length. -/
@[simp, grind =] theorem gapList_length (l : List ℕ) : (gapList l).length = l.length := by
  match l with
  | [] => simp
  | [u] => simp
  | u :: v :: t => simpa using gapList_length (v :: t)

/-- Inverse of `gapList` reconstructing a strictly decreasing positive list from its gaps. -/
def unGapList : List ℕ → List ℕ
  | [] => []
  | g :: gs =>
    let rest := unGapList gs
    (rest.headD 0 + g + 1) :: rest

/-- Definitional unfolding of `unGapList` on the empty list. -/
@[simp, grind =] theorem unGapList_nil : unGapList [] = [] := rfl

/-- Definitional unfolding of `unGapList` on `g :: gs`. -/
@[simp, grind =] theorem unGapList_cons (g : ℕ) (gs : List ℕ) :
    unGapList (g :: gs) = ((unGapList gs).headD 0 + g + 1) :: unGapList gs := rfl

/-- `unGapList` preserves list length. -/
@[simp, grind =] theorem unGapList_length (gs : List ℕ) : (unGapList gs).length = gs.length := by
  induction gs with | nil => simp | cons g gs ih => simp [ih]

/-- The head (with default `0`) of `unGapList gs` equals `gs.length + gs.sum`. -/
theorem headD_unGapList (gs : List ℕ) : (unGapList gs).headD 0 = gs.length + gs.sum := by
  induction gs with
  | nil => simp
  | cons g gs ih => rw [unGapList_cons, List.headD_cons, ih, List.length_cons, List.sum_cons]; omega

/-- Every entry of `unGapList gs` is strictly positive. -/
theorem pos_of_mem_unGapList {gs : List ℕ} {x : ℕ} (hx : x ∈ unGapList gs) : 0 < x := by
  induction gs with
  | nil => simp at hx
  | cons g gs ih =>
    rw [unGapList_cons, List.mem_cons] at hx
    rcases hx with rfl | hx' <;> [omega; exact ih hx']

/-- Every entry of `unGapList gs` is at most `(unGapList gs).headD 0`. -/
theorem le_headD_unGapList {gs : List ℕ} {x : ℕ} (hx : x ∈ unGapList gs) :
    x ≤ (unGapList gs).headD 0 := by
  induction gs with
  | nil => simp at hx
  | cons g gs ih =>
    rw [unGapList_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact le_rfl
    · rw [unGapList_cons, List.headD_cons]; exact (ih hx').trans (by omega)

/-- `unGapList gs` is strictly decreasing (`List.Pairwise (· > ·)`). -/
theorem pairwise_gt_unGapList (gs : List ℕ) : (unGapList gs).Pairwise (· > ·) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [unGapList_cons, List.pairwise_cons]
    exact ⟨fun y hy ↦ Nat.lt_of_le_of_lt (le_headD_unGapList hy) (by omega), ih⟩

/-- Left inverse `gapList (unGapList gs) = gs` for every gap list `gs`. -/
@[simp] theorem gapList_unGapList (gs : List ℕ) : gapList (unGapList gs) = gs := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    cases gs with
    | nil => simp
    | cons g' gs' =>
      rw [unGapList_cons, unGapList_cons] at *
      simp only [List.headD_cons, gapList_cons_cons] at *
      exact congrArg₂ List.cons (by omega) ih

/-- Right inverse `unGapList (gapList l) = l` for every strictly decreasing list of positive
integers `l`. -/
theorem unGapList_gapList {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hgt : l.Pairwise (· > ·)) :
    unGapList (gapList l) = l := by
  match l with
  | [] => simp
  | [u] => have hu : 0 < u := hpos u (by simp); simp; omega
  | u :: v :: t =>
    have huv : u > v := List.rel_of_pairwise_cons hgt (by simp)
    have ih := unGapList_gapList (fun x hx ↦ hpos x (List.mem_cons_of_mem u hx))
      (List.pairwise_cons.mp hgt).2
    rw [gapList_cons_cons, unGapList_cons, ih, List.headD_cons]; congr 1; omega

private lemma sum_ofFn_gapList_aux (gs : List ℕ) :
    (unGapList gs).sum = gs.length * (gs.length + 1) / 2 +
      ∑ i : Fin gs.length, (i.1 + 1) * gs[i] := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [unGapList_cons, List.sum_cons, headD_unGapList, ih]
    have hsum_step : ∑ i : Fin (g :: gs).length, (i.1 + 1) * (g :: gs)[i] =
        g + ∑ i : Fin gs.length, (i.1 + 1 + 1) * gs[i] := by
      simpa [Fin.val_zero, Fin.val_succ, List.length_cons] using
        Fin.sum_univ_succ (f := fun i : Fin (gs.length + 1) ↦ (i.1 + 1) * (g :: gs)[i.1])
    have hsucc : ∑ i : Fin gs.length, (i.1 + 1 + 1) * gs[i] =
        ∑ i : Fin gs.length, (i.1 + 1) * gs[i] + ∑ i : Fin gs.length, gs[i] := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hgs : gs.sum = ∑ i : Fin gs.length, gs[i] := by simp
    have htri : (g :: gs).length * ((g :: gs).length + 1) / 2 =
        gs.length * (gs.length + 1) / 2 + (gs.length + 1) := by
      rw [List.length_cons]
      have : gs.length * (gs.length + 1) + 2 * (gs.length + 1) =
          (gs.length + 1) * (gs.length + 1 + 1) := by ring
      omega
    rw [hsum_step, hsucc, htri, ← hgs]; omega

private lemma altSumList_unGapList_aux (gs : List ℕ) :
    altSumList (unGapList gs) = (gs.length + 1) / 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦ Even i.1), gs[i] ∧
      (unGapList gs).headD 0 - altSumList (unGapList gs) = gs.length / 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦ Odd i.1), gs[i] := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have heven :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (g :: gs).length ↦ Even i.1), (g :: gs)[i] =
          g + ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦ Odd i.1), gs[i] := by
      simp_rw [Finset.sum_filter]
      simpa [Nat.even_add_one] using Fin.sum_univ_succ
        (f := fun i : Fin (gs.length + 1) ↦ if Even i.1 then (g :: gs)[i.1] else 0)
    have hodd :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (g :: gs).length ↦ Odd i.1), (g :: gs)[i] =
          ∑ i ∈ Finset.univ.filter (fun i : Fin gs.length ↦ Even i.1), gs[i] := by
      simp_rw [Finset.sum_filter]
      simpa [Nat.odd_add_one] using Fin.sum_univ_succ
        (f := fun i : Fin (gs.length + 1) ↦ if Odd i.1 then (g :: gs)[i.1] else 0)
    have hle : altSumList (unGapList gs) ≤ (unGapList gs).headD 0 := altSumList_le_headD _
    have hdiv : ((g :: gs).length + 1) / 2 = gs.length / 2 + 1 := by rw [List.length_cons]; omega
    have hdiv2 : (g :: gs).length / 2 = (gs.length + 1) / 2 := by rw [List.length_cons]
    rw [unGapList_cons, List.headD_cons, altSumList_cons, heven, hodd, hdiv, hdiv2]; omega

private lemma distinct_parts_eq_unpairedPartsList {k : ℕ} {δ : Nat.Partition k}
    (hδ : δ ∈ Nat.Partition.distincts k) :
    ((unpairedPartsList δ : List ℕ) : Multiset ℕ) = δ.parts := by
  have hnodup : δ.parts.Nodup := (Finset.mem_filter.mp hδ).2
  rw [unpairedPartsList_def, unpairedFinset_distincts hδ, Finset.sort_eq]; exact hnodup.dedup

private lemma distinct_parts_sum_eq_unpairedPartsList_sum {k : ℕ} {δ : Nat.Partition k}
    (hδ : δ ∈ Nat.Partition.distincts k) : (unpairedPartsList δ).sum = k := by
  simpa using (congrArg Multiset.sum (distinct_parts_eq_unpairedPartsList hδ)).trans δ.parts_sum

private lemma distinct_parts_card_eq_unpairedPartsList_length {k : ℕ} {δ : Nat.Partition k}
    (hδ : δ ∈ Nat.Partition.distincts k) : (unpairedPartsList δ).length = δ.parts.card := by
  simpa using congrArg Multiset.card (distinct_parts_eq_unpairedPartsList hδ)

private lemma sigma_partition_ext {k₁ k₂ : ℕ} {p₁ : Nat.Partition k₁} {p₂ : Nat.Partition k₂}
    (hk : k₁ = k₂) (hp : p₁.parts = p₂.parts) :
    (⟨k₁, p₁⟩ : Σ k, Nat.Partition k) = ⟨k₂, p₂⟩ := by
  subst hk; exact congrArg (Sigma.mk k₁) (Nat.Partition.ext hp)

private lemma unpairedPartsList_of_unGapList {ℓ : ℕ} (g : Fin ℓ → ℕ)
    (hpos : ∀ x ∈ ((unGapList (List.ofFn g) : List ℕ) : Multiset ℕ), 0 < x) :
    unpairedPartsList ({ parts := (unGapList (List.ofFn g) : Multiset ℕ)
                         parts_pos := fun hx ↦ hpos _ hx, parts_sum := by simp } :
        Nat.Partition (unGapList (List.ofFn g)).sum) = unGapList (List.ofFn g) := by
  set l := unGapList (List.ofFn g)
  let δ : Nat.Partition l.sum := ⟨(l : Multiset ℕ), fun hx ↦ hpos _ hx, by simp⟩
  have hnodup : l.Nodup := (pairwise_gt_unGapList (List.ofFn g)).nodup
  have hdist : δ ∈ Nat.Partition.distincts l.sum :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnodup⟩
  rw [unpairedPartsList_def, unpairedFinset_distincts hdist]
  change (δ.parts.toFinset.sort (· ≥ ·)) = l
  rw [show δ.parts = (l : Multiset ℕ) from rfl, show ((l : Multiset ℕ).toFinset : Finset ℕ) =
    l.toFinset from by ext a; simp]
  exact (List.toFinset_sort (· ≥ ·) hnodup).mpr
    ((pairwise_gt_unGapList (List.ofFn g)).imp fun {_ _} h ↦ le_of_lt h)

private lemma unGapList_ofFn_gapList {ℓ : ℕ}
    (δ : {δ : Σ k, Nat.Partition k // δ.2 ∈ Nat.Partition.distincts δ.1 ∧ δ.2.parts.card = ℓ}) :
    unGapList (List.ofFn fun i : Fin ℓ ↦ (gapList (unpairedPartsList δ.1.2))[i.1]'(by
      rw [gapList_length, distinct_parts_card_eq_unpairedPartsList_length δ.2.1, δ.2.2]
      exact i.2)) = unpairedPartsList δ.1.2 := by
  have hlen : (gapList (unpairedPartsList δ.1.2)).length = ℓ := by
    rw [gapList_length, distinct_parts_card_eq_unpairedPartsList_length δ.2.1, δ.2.2]
  have hofFn : List.ofFn (fun i : Fin ℓ ↦ (gapList (unpairedPartsList δ.1.2))[i.1]'(by omega)) =
      gapList (unpairedPartsList δ.1.2) :=
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp
  rw [hofFn]
  exact unGapList_gapList (fun _ hx ↦ pos_of_mem_unpairedPartsList hx)
    (pairwise_gt_unpairedPartsList δ.1.2)

/-- The gap bijection between distinct-part partitions `δ` with `ℓ` parts and arbitrary tuples
`g : Fin ℓ → ℕ`. -/
def distinctGapEquiv (ℓ : ℕ) :
    {δ : Σ k, Nat.Partition k // δ.2 ∈ Nat.Partition.distincts δ.1 ∧ δ.2.parts.card = ℓ} ≃
      (Fin ℓ → ℕ) where
  toFun δ i := (gapList (unpairedPartsList δ.1.2))[i.1]'(by
    rw [gapList_length, distinct_parts_card_eq_unpairedPartsList_length δ.2.1, δ.2.2]; exact i.2)
  invFun g :=
    let l := unGapList (List.ofFn g)
    let δ : Nat.Partition l.sum :=
      { parts := (l : Multiset ℕ)
        parts_pos := fun hx ↦ pos_of_mem_unGapList (Multiset.mem_coe.mp hx)
        parts_sum := by simp }
    ⟨⟨l.sum, δ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (pairwise_gt_unGapList (List.ofFn g)).nodup⟩, by simp [δ, l]⟩
  left_inv δ := by
    apply Subtype.ext; apply sigma_partition_ext <;> dsimp only
    · rw [unGapList_ofFn_gapList δ]; exact distinct_parts_sum_eq_unpairedPartsList_sum δ.2.1
    · rw [unGapList_ofFn_gapList δ]; exact distinct_parts_eq_unpairedPartsList δ.2.1
  right_inv g := by
    ext i; dsimp only
    have h := unpairedPartsList_of_unGapList g fun _ hx ↦
      pos_of_mem_unGapList (Multiset.mem_coe.mp hx)
    have hget : ∀ {l₁ l₂ : List ℕ}, l₁ = l₂ → ∀ {hi₁ : i.1 < (gapList l₁).length}
        {hi₂ : i.1 < (gapList l₂).length}, (gapList l₁)[i.1]'hi₁ = (gapList l₂)[i.1]'hi₂ := by
      rintro l₁ _ rfl _ _; rfl
    rw [hget h (hi₂ := by rw [gapList_length, unGapList_length, List.length_ofFn]; exact i.2)]
    simp only [gapList_unGapList, List.getElem_ofFn]

/-- Definitional unfolding of `distinctGapEquiv`. -/
theorem distinctGapEquiv_def (ℓ : ℕ)
    (δ : {δ : Σ k, Nat.Partition k // δ.2 ∈ Nat.Partition.distincts δ.1 ∧ δ.2.parts.card = ℓ})
    (i : Fin ℓ) :
    distinctGapEquiv ℓ δ i = (gapList (unpairedPartsList δ.1.2))[i.1]'(by
      rw [gapList_length, distinct_parts_card_eq_unpairedPartsList_length δ.2.1, δ.2.2]
      exact i.2) := rfl

/-- Under `(distinctGapEquiv ℓ).symm g`, `unpairedPartsList` equals `unGapList (List.ofFn g)`. -/
@[simp, grind =] theorem unpairedPartsList_distinctGapEquiv_symm (ℓ : ℕ) (g : Fin ℓ → ℕ) :
    unpairedPartsList ((distinctGapEquiv ℓ).symm g).1.2 = unGapList (List.ofFn g) :=
  unpairedPartsList_of_unGapList g (fun _ hx ↦ pos_of_mem_unGapList (Multiset.mem_coe.mp hx))

private lemma sum_cast_ofFn {ℓ : ℕ} (f : Fin ℓ → ℕ) (h : ℕ → ℕ → ℕ) :
    ∑ i : Fin (List.ofFn f).length, h i.1 (List.ofFn f)[i] = ∑ i : Fin ℓ, h i.1 (f i) :=
  Finset.sum_nbij' (fun i ↦ Fin.cast (List.length_ofFn (f := f)) i)
    (fun j ↦ Fin.cast (List.length_ofFn (f := f)).symm j)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) fun i _ ↦ by
      rw [Fin.getElem_fin, List.getElem_ofFn]; rfl

/-- Weight formula under the gap bijection: `|δ| = ℓ * (ℓ + 1) / 2 + ∑ i : Fin ℓ, (i + 1) * g i`.
-/
theorem eq_gap_weight (ℓ : ℕ)
    (δ : {δ : Σ k, Nat.Partition k // δ.2 ∈ Nat.Partition.distincts δ.1 ∧ δ.2.parts.card = ℓ}) :
    δ.1.1 = ℓ * (ℓ + 1) / 2 + ∑ i : Fin ℓ, (i.1 + 1) * distinctGapEquiv ℓ δ i := by
  rw [← distinct_parts_sum_eq_unpairedPartsList_sum δ.2.1, ← unGapList_ofFn_gapList δ,
    sum_ofFn_gapList_aux]
  change (List.ofFn (distinctGapEquiv ℓ δ)).length *
      ((List.ofFn (distinctGapEquiv ℓ δ)).length + 1) / 2 +
      ∑ i : Fin (List.ofFn (distinctGapEquiv ℓ δ)).length,
        (i.1 + 1) * (List.ofFn (distinctGapEquiv ℓ δ))[i] = _
  rw [sum_cast_ofFn (distinctGapEquiv ℓ δ) fun i v ↦ (i + 1) * v, List.length_ofFn]

/-- Alternating-sum formula under the gap bijection:
`pairingS δ = (ℓ + 1) / 2 + ∑ i even, g i`. -/
theorem eq_gap_alt (ℓ : ℕ)
    (δ : {δ : Σ k, Nat.Partition k // δ.2 ∈ Nat.Partition.distincts δ.1 ∧ δ.2.parts.card = ℓ}) :
    pairingS δ.1.2 = (ℓ + 1) / 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Even i.1), distinctGapEquiv ℓ δ i := by
  rw [pairingS_def, ← unGapList_ofFn_gapList δ]
  change altSumList (unGapList (List.ofFn (distinctGapEquiv ℓ δ))) = _
  rw [(altSumList_unGapList_aux _).1, Finset.sum_filter, Finset.sum_filter,
    sum_cast_ofFn (distinctGapEquiv ℓ δ) fun i v ↦ if Even i then v else 0, List.length_ofFn]

/-- Residual-span formula under the gap bijection for `0 < ℓ`:
`max' δ - pairingS δ = ℓ / 2 + ∑ i odd, g i`. -/
theorem eq_gap_res {ℓ : ℕ} (_hℓ : 0 < ℓ)
    (δ : {δ : Σ k, Nat.Partition k // δ.2 ∈ Nat.Partition.distincts δ.1 ∧ δ.2.parts.card = ℓ})
    (hne : δ.1.2.parts.toFinset.Nonempty) :
    δ.1.2.parts.toFinset.max' hne - pairingS δ.1.2 = ℓ / 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Odd i.1), distinctGapEquiv ℓ δ i := by
  have hunp_ne : (unpairedFinset δ.1.2).Nonempty := by rwa [unpairedFinset_distincts δ.2.1]
  have hmax : δ.1.2.parts.toFinset.max' hne = (unpairedPartsList δ.1.2).headD 0 := by
    rw [headD_unpairedPartsList_eq_max' hunp_ne]
    congr 1; exact (unpairedFinset_distincts δ.2.1).symm
  rw [hmax, pairingS_def, ← unGapList_ofFn_gapList δ]
  change (unGapList (List.ofFn (distinctGapEquiv ℓ δ))).headD 0 -
      altSumList (unGapList (List.ofFn (distinctGapEquiv ℓ δ))) = _
  rw [(altSumList_unGapList_aux _).2, Finset.sum_filter, Finset.sum_filter,
    sum_cast_ofFn (distinctGapEquiv ℓ δ) fun i v ↦ if Odd i then v else 0, List.length_ofFn]

/-! ### Finite q-Vandermonde Identity and Residual-Span Generating Function -/

/-- **Finite $q$-Vandermonde identity** over any commutative ring `R`:
`∑ j ∈ range (min t h + 1), q ^ (j ^ 2) * qBinom q t j * qBinom q h j = qBinom q (t + h) t`. -/
theorem sum_pow_sq_mul_qBinom_mul_qBinom {R : Type*} [CommRing R] (q : R) (t h : ℕ) :
    ∑ j ∈ Finset.range (min t h + 1),
        q ^ (j ^ 2) * QAnalogue.qBinom q t j * QAnalogue.qBinom q h j =
      QAnalogue.qBinom q (t + h) t := by
  let x : RatFunc ℤ := algebraMap (Polynomial ℤ) (RatFunc ℤ) Polynomial.X
  have hx0 : x ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hx_one_sub : ∀ n : ℕ, 1 - x ^ (n + 1) ≠ 0 := fun n ↦ by
    have hpoly : (1 - Polynomial.X ^ (n + 1) : Polynomial ℤ) ≠ 0 := fun heq ↦ by
      have h0 := congrArg (Polynomial.eval (0 : ℤ)) heq; simp at h0
    simpa [x] using RatFunc.algebraMap_ne_zero hpoly
  have hmul := congrArg (· * (TauCeti.qPochhammer x x t * TauCeti.qPochhammer x x h))
    (QSeries.A2Bailey.qChuVandermonde_invQPoch hx0 hx_one_sub t h 0)
  have hrhs :
      (TauCeti.qPochhammer x x (t + h) * QSeries.A2Bailey.invQPoch x t *
          QSeries.A2Bailey.invQPoch x h * QSeries.A2Bailey.invQPoch x ((t : ℤ) + 0) *
          QSeries.A2Bailey.invQPoch x ((h : ℤ) - 0)) *
        (TauCeti.qPochhammer x x t * TauCeti.qPochhammer x x h) =
      QAnalogue.qBinom x (t + h) t := by
    rw [QSeries.A2Bailey.qBinom_eq_qPochhammer_mul_invQPoch hx_one_sub (t + h) t,
      show ((t + h : ℕ) : ℤ) - (t : ℤ) = (h : ℤ) by omega,
      add_zero, sub_zero, QSeries.A2Bailey.invQPoch_natCast, QSeries.A2Bailey.invQPoch_natCast]
    have ht0 := QSeries.A2Bailey.qPochhammer_self_ne_zero hx_one_sub t
    have hh0 := QSeries.A2Bailey.qPochhammer_self_ne_zero hx_one_sub h
    calc _ = TauCeti.qPochhammer x x (t + h) * (TauCeti.qPochhammer x x t)⁻¹ *
          (TauCeti.qPochhammer x x h)⁻¹ *
          ((TauCeti.qPochhammer x x t)⁻¹ * TauCeti.qPochhammer x x t) *
          ((TauCeti.qPochhammer x x h)⁻¹ * TauCeti.qPochhammer x x h) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ht0, inv_mul_cancel₀ hh0, mul_one, mul_one]
  have hlhs_Icc :
      (∑ j ∈ Finset.Icc (0 : ℤ) t,
          x ^ (j * (j + 0)) * QSeries.A2Bailey.invQPoch x j * QSeries.A2Bailey.invQPoch x (j + 0) *
            QSeries.A2Bailey.invQPoch x ((t : ℤ) - j) *
            QSeries.A2Bailey.invQPoch x ((h : ℤ) - 0 - j)) *
        (TauCeti.qPochhammer x x t * TauCeti.qPochhammer x x h) =
      ∑ j ∈ Finset.range (min t h + 1),
        x ^ (j ^ 2) * QAnalogue.qBinom x t j * QAnalogue.qBinom x h j := by
    rw [Finset.sum_mul]
    have hnat :
        ∑ j ∈ Finset.Icc (0 : ℤ) t,
          x ^ (j * (j + 0)) * QSeries.A2Bailey.invQPoch x j * QSeries.A2Bailey.invQPoch x (j + 0) *
            QSeries.A2Bailey.invQPoch x ((t : ℤ) - j) *
            QSeries.A2Bailey.invQPoch x ((h : ℤ) - 0 - j) *
            (TauCeti.qPochhammer x x t * TauCeti.qPochhammer x x h) =
        ∑ j ∈ Finset.range (t + 1),
          x ^ (j ^ 2) * QAnalogue.qBinom x t j * QAnalogue.qBinom x h j := by
      refine Finset.sum_nbij' (fun j ↦ j.toNat) (fun j ↦ (j : ℤ))
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun j _ ↦ by omega) fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) := ⟨j.toNat, by omega⟩
      simp only [Int.toNat_natCast]
      rw [QSeries.A2Bailey.qBinom_eq_qPochhammer_mul_invQPoch hx_one_sub t k,
        QSeries.A2Bailey.qBinom_eq_qPochhammer_mul_invQPoch hx_one_sub h k,
        add_zero, sub_zero, show (k : ℤ) * (k : ℤ) = ((k ^ 2 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]; ring
    rw [hnat]
    refine (Finset.sum_subset (Finset.range_mono (by omega : min t h + 1 ≤ t + 1)) ?_).symm
    intro j hj1 hj2; rw [Finset.mem_range] at hj1 hj2
    rw [QAnalogue.qBinom_eq_zero_of_lt x (by omega : h < j), mul_zero]
  have hrat :
      ∑ j ∈ Finset.range (min t h + 1),
          x ^ (j ^ 2) * QAnalogue.qBinom x t j * QAnalogue.qBinom x h j =
        QAnalogue.qBinom x (t + h) t := by rw [← hlhs_Icc, ← hrhs, hmul]
  have hpoly :
      ∑ j ∈ Finset.range (min t h + 1),
          (Polynomial.X : Polynomial ℤ) ^ (j ^ 2) * QAnalogue.polyQBinom ℤ t j *
            QAnalogue.polyQBinom ℤ h j =
        QAnalogue.polyQBinom ℤ (t + h) t :=
    RatFunc.algebraMap_injective ℤ <| by
      simpa only [x, map_sum, map_mul, map_pow, QAnalogue.polyQBinom_def,
        QAnalogue.map_qBinom] using hrat
  let φ : Polynomial ℤ →+* R :=
    (Polynomial.evalRingHom q).comp (Polynomial.mapRingHom (Int.castRingHom R))
  have hφX : φ Polynomial.X = q := by simp [φ]
  simpa only [φ, map_sum, map_mul, map_pow, QAnalogue.polyQBinom_def,
    QAnalogue.map_qBinom, hφX] using congrArg φ hpoly

/-- Universal $q$-binomial series inversion identity in `R⟦X⟧`: whenever `constantCoeff a = 0`,
`∑_{t ≥ 0} a^t * qBinom q (t + m) t` is the formal inverse of `TauCeti.qPochhammer a q (m + 1)`. -/
theorem qBinom_series_mul_qPochhammer {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (q : R⟦X⟧) (m : ℕ) :
    PowerSeries.mk (fun k ↦ ∑ t ∈ Finset.range (k + 1),
        PowerSeries.coeff k (a ^ t * QAnalogue.qBinom q (t + m) t)) *
      TauCeti.qPochhammer a q (m + 1) = 1 := by
  let S : ℕ → R⟦X⟧ := fun n ↦
    PowerSeries.mk fun k ↦ ∑ t ∈ Finset.range (k + 1),
      PowerSeries.coeff k (a ^ t * QAnalogue.qBinom q (t + n) t)
  let P : ℕ → ℕ → R⟦X⟧ := fun n N ↦
    ∑ t ∈ Finset.range (N + 1), a ^ t * QAnalogue.qBinom q (t + n) t
  have hXa : (PowerSeries.X : R⟦X⟧) ∣ a := PowerSeries.X_dvd_iff.mpr ha
  have hsub_dvd : ∀ n k, (PowerSeries.X : R⟦X⟧) ^ (k + 1) ∣ S n - P n k := by
    intro n k; rw [PowerSeries.X_pow_dvd_iff]; intro r hr; dsimp only [S, P]
    rw [map_sub, PowerSeries.coeff_mk, map_sum, sub_eq_zero]
    refine Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ k + 1)) ?_
    intro t ht1 ht2; rw [Finset.mem_range] at ht1 ht2
    exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
      ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : r + 1 ≤ t)).trans
        (pow_dvd_pow_of_dvd hXa t)) _)) r (Nat.lt_succ_self r)
  have hstep : ∀ n, S (n + 1) * (1 - a * q ^ (n + 1)) = S n := by
    intro n; ext k
    have hd1 : (PowerSeries.X : R⟦X⟧) ^ (k + 1) ∣
        S (n + 1) * (1 - a * q ^ (n + 1)) - P (n + 1) k * (1 - a * q ^ (n + 1)) := by
      rw [← sub_mul]; exact dvd_mul_of_dvd_left (hsub_dvd (n + 1) k) _
    have hP_eq : P (n + 1) k * (1 - a * q ^ (n + 1)) =
        P n k - a ^ (k + 1) * q ^ (n + 1) * QAnalogue.qBinom q (k + (n + 1)) k := by
      dsimp only [P]; rw [mul_sub, mul_one, Finset.sum_mul]
      conv_lhs => enter [1]; rw [Finset.sum_range_succ'
        (fun t ↦ a ^ t * QAnalogue.qBinom q (t + (n + 1)) t) k]
      conv_lhs => enter [2]; rw [Finset.sum_range_succ
        (fun t ↦ a ^ t * QAnalogue.qBinom q (t + (n + 1)) t * (a * q ^ (n + 1))) k]
      conv_rhs => enter [1]; rw [Finset.sum_range_succ'
        (fun t ↦ a ^ t * QAnalogue.qBinom q (t + n) t) k]
      have h1 :
          ∑ t ∈ Finset.range k, a ^ (t + 1) * QAnalogue.qBinom q (t + 1 + (n + 1)) (t + 1) -
            ∑ t ∈ Finset.range k,
              a ^ t * QAnalogue.qBinom q (t + (n + 1)) t * (a * q ^ (n + 1)) =
          ∑ t ∈ Finset.range k, a ^ (t + 1) * QAnalogue.qBinom q (t + 1 + n) (t + 1) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hrec := QAnalogue.qBinom_succ_succ' q (t + (n + 1)) t
        rw [show t + (n + 1) + 1 = t + 1 + (n + 1) by omega,
          show t + (n + 1) - t = n + 1 by omega] at hrec
        rw [hrec, show t + (n + 1) = t + 1 + n by omega]; ring
      rw [show a ^ k * QAnalogue.qBinom q (k + (n + 1)) k * (a * q ^ (n + 1)) =
        a ^ (k + 1) * q ^ (n + 1) * QAnalogue.qBinom q (k + (n + 1)) k by rw [pow_succ]; ring,
        show a ^ 0 * QAnalogue.qBinom q (0 + (n + 1)) 0 =
          a ^ 0 * QAnalogue.qBinom q (0 + n) 0 by simp]
      linear_combination h1
    have hcoeff_P :
        PowerSeries.coeff k (P (n + 1) k * (1 - a * q ^ (n + 1))) = PowerSeries.coeff k (S n) := by
      have hd_tail : (PowerSeries.X : R⟦X⟧) ^ (k + 1) ∣
          a ^ (k + 1) * q ^ (n + 1) * QAnalogue.qBinom q (k + (n + 1)) k :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXa (k + 1)) _) _
      rw [hP_eq, map_sub, (PowerSeries.X_pow_dvd_iff.mp hd_tail) k (Nat.lt_succ_self k), sub_zero]
      have hs := (PowerSeries.X_pow_dvd_iff.mp (hsub_dvd n k)) k (Nat.lt_succ_self k)
      rw [map_sub, sub_eq_zero] at hs; exact hs.symm
    have hs1 := (PowerSeries.X_pow_dvd_iff.mp hd1) k (Nat.lt_succ_self k)
    rw [map_sub, sub_eq_zero] at hs1; exact hs1.trans hcoeff_P
  induction m with
  | zero =>
    change S 0 * TauCeti.qPochhammer a q 1 = 1; rw [TauCeti.qPochhammer_one]; ext k
    have hd1 : (PowerSeries.X : R⟦X⟧) ^ (k + 1) ∣ S 0 * (1 - a) - P 0 k * (1 - a) := by
      rw [← sub_mul]; exact dvd_mul_of_dvd_left (hsub_dvd 0 k) _
    have hP0 : P 0 k * (1 - a) = 1 - a ^ (k + 1) := by
      dsimp only [P]
      have hsimp : ∑ t ∈ Finset.range (k + 1), a ^ t * QAnalogue.qBinom q (t + 0) t =
          ∑ t ∈ Finset.range (k + 1), a ^ t := Finset.sum_congr rfl fun t _ ↦ by simp
      rw [hsimp, geom_sum_mul_neg]
    have hs1 := (PowerSeries.X_pow_dvd_iff.mp hd1) k (Nat.lt_succ_self k)
    rw [map_sub, sub_eq_zero, hP0, map_sub,
      (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hXa (k + 1))) k (Nat.lt_succ_self k),
      sub_zero] at hs1
    exact hs1
  | succ m ih =>
    change S (m + 1) * TauCeti.qPochhammer a q (m + 2) = 1
    rw [TauCeti.qPochhammer_succ, mul_comm (TauCeti.qPochhammer a q (m + 1)) _, ← mul_assoc,
      hstep m, ih]

private abbrev TupleLe (K H : ℕ) := {b : Fin K → Fin (H + 1) // ∑ r : Fin K, (b r).1 ≤ H}

private lemma rowLen_zero_of_colLen_le {μ : YoungDiagram} {K : ℕ} (hK : μ.colLen 0 ≤ K) {i : ℕ}
    (hi : K ≤ i) : μ.rowLen i = 0 := by
  by_contra h0
  have h1 := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0)
  have h2 := YoungDiagram.mem_iff_lt_colLen.mp h1; omega

private def tupleLeRowLens {K H : ℕ} (b : TupleLe K H) (i : Fin K) : ℕ :=
  ∑ j : Fin K, if i.1 ≤ j.1 then (b.1 j).1 else 0

private lemma tupleLeRowLens_anti {K H : ℕ} (b : TupleLe K H) : Antitone (tupleLeRowLens b) :=
  fun _ _ h ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega

private lemma rowLen_diff_sum (μ : YoungDiagram) (k : ℕ) :
    ∑ r : Fin k, (μ.rowLen r.1 - μ.rowLen (r.1 + 1)) = μ.rowLen 0 - μ.rowLen k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    have := μ.rowLen_anti 0 k (Nat.zero_le k); have := μ.rowLen_anti k (k + 1) (Nat.le_succ k)
    omega

private def tupleLeEquivBoxDiagram (K H : ℕ) : TupleLe K H ≃ YoungDiagram.BoxDiagram K H where
  toFun b := ⟨YoungDiagram.ofRowLensFin (tupleLeRowLens b) (tupleLeRowLens_anti b),
    YoungDiagram.fitsInBox_iff.mpr ⟨YoungDiagram.colLen_zero_ofRowLensFin_le _ _, by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]; exact Nat.zero_le _
      · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, hK⟩]
        exact (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega).trans b.2⟩⟩
  invFun μ := ⟨fun r ↦ ⟨μ.1.rowLen r.1 - μ.1.rowLen (r.1 + 1), by
      have := μ.1.rowLen_anti 0 r.1 r.1.zero_le
      have := (YoungDiagram.fitsInBox_iff.mp μ.2).2; omega⟩, by
    rw [rowLen_diff_sum μ.1 K, rowLen_zero_of_colLen_le μ.colLen_zero_le le_rfl, Nat.sub_zero]
    exact (YoungDiagram.fitsInBox_iff.mp μ.2).2⟩
  left_inv b := Subtype.ext <| funext fun r ↦ Fin.ext <| by
    dsimp only; rw [YoungDiagram.rowLen_ofRowLensFin _ _ r]
    rcases lt_or_ge (r.1 + 1) K with hr1 | hr1
    · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨r.1 + 1, hr1⟩]
      have hd : ∀ j : Fin K, (if r.1 ≤ j.1 then (b.1 j).1 else 0) =
          (if r.1 + 1 ≤ j.1 then (b.1 j).1 else 0) + (if j = r then (b.1 r).1 else 0) :=
        fun j ↦ by
          by_cases hj : j = r
          · subst hj; simp
          · have hne : j.1 ≠ r.1 := fun h ↦ hj (Fin.ext h)
            split_ifs <;> omega
      simp_rw [tupleLeRowLens, hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]; omega
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hr1, Nat.sub_zero]
      dsimp only [tupleLeRowLens]; rw [Finset.sum_eq_single r
        (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (Fin.ext (by omega))))
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left le_rfl]
  right_inv μ := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    dsimp only; rcases lt_or_ge i K with hi | hi
    · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
      have ht : ∀ m (hm : i + m ≤ K),
          (∑ j : Fin K, if i ≤ j.1 ∧ j.1 < i + m then
            (μ.1.rowLen j.1 - μ.1.rowLen (j.1 + 1)) else 0) =
          μ.1.rowLen i - μ.1.rowLen (i + m) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          intro hm
          have hs : ∀ j : Fin K, (if i ≤ j.1 ∧ j.1 < i + (m + 1) then
                (μ.1.rowLen j.1 - μ.1.rowLen (j.1 + 1)) else 0) =
              (if i ≤ j.1 ∧ j.1 < i + m then (μ.1.rowLen j.1 - μ.1.rowLen (j.1 + 1)) else 0) +
                if j = ⟨i + m, by omega⟩ then
                  (μ.1.rowLen (i + m) - μ.1.rowLen (i + m + 1)) else 0 := fun j ↦ by
            by_cases hj : j = ⟨i + m, by omega⟩
            · subst hj; simp
            · have hne : j.1 ≠ i + m := fun h ↦ hj (Fin.ext h)
              split_ifs <;> omega
          simp_rw [hs, Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
          have h1 := μ.1.rowLen_anti i (i + m) (by omega)
          have h2 := μ.1.rowLen_anti (i + m) (i + m + 1) (Nat.le_succ _)
          rw [← add_assoc]; omega
      have hK := ht (K - i) (by omega)
      rw [show i + (K - i) = K by omega, rowLen_zero_of_colLen_le μ.colLen_zero_le le_rfl,
        Nat.sub_zero] at hK
      simpa [tupleLeRowLens, Fin.is_lt] using hK
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi,
        rowLen_zero_of_colLen_le μ.colLen_zero_le hi]

private lemma sum_weighted_tupleLe_eq_qBinom {R : Type*} [CommRing R] (q : R) (K H : ℕ) :
    ∑ b : TupleLe K H, q ^ (∑ r : Fin K, (r.1 + 1) * (b.1 r).1) =
      QAnalogue.qBinom q (H + K) K := by
  rw [← YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom q K H]
  refine Fintype.sum_equiv (tupleLeEquivBoxDiagram K H)
    (fun b ↦ q ^ (∑ r : Fin K, (r.1 + 1) * (b.1 r).1))
    (fun μ ↦ q ^ μ.1.card) fun b ↦ congrArg (q ^ ·) ?_
  dsimp only [tupleLeEquivBoxDiagram, Equiv.coe_fn_mk]
  rw [YoungDiagram.card_ofRowLensFin (tupleLeRowLens b) (tupleLeRowLens_anti b)]
  simp_rw [tupleLeRowLens]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
    show (Finset.univ.filter fun i : Fin K ↦ i.1 ≤ j.1).card = j.1 + 1 from by
      rw [← Finset.card_range (j.1 + 1)]
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ Finset.mem_range.mpr
        (by rw [Finset.mem_filter] at hi; omega)) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, by rw [Finset.mem_range] at ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Finset.mem_range] at ha; dsimp only; omega⟩, rfl⟩)]

private def sumTupleEqEquiv (K H : ℕ) :
    {a : Fin (K + 1) → ℕ // ∑ r : Fin (K + 1), a r = H} ≃ TupleLe K H where
  toFun a := ⟨fun r ↦ ⟨a.1 r.succ, by
    have h := a.2; rw [Fin.sum_univ_succ] at h
    have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a.1 i.succ)) (Finset.mem_univ r)
    omega⟩, by have h := a.2; rw [Fin.sum_univ_succ] at h; dsimp only at h ⊢; omega⟩
  invFun a' := ⟨Fin.cons (H - ∑ r : Fin K, (a'.1 r).1) (fun r ↦ (a'.1 r).1), by
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; have := a'.2; omega⟩
  left_inv a := Subtype.ext <| funext fun i ↦ Fin.cases (by
    have h := a.2; rw [Fin.sum_univ_succ] at h; dsimp only
    rw [Fin.cons_zero]; exact Nat.sub_eq_of_eq_add h.symm) (fun j ↦ by simp) i
  right_inv a' := Subtype.ext <| funext fun i ↦ by simp

private lemma sum_weighted_tuple_eq {K H : ℕ}
    (a : {a : Fin (K + 1) → ℕ // ∑ r : Fin (K + 1), a r = H}) :
    ∑ r : Fin (K + 1), r.1 * a.1 r =
      ∑ r : Fin K, (r.1 + 1) * ((sumTupleEqEquiv K H a).1 r).1 := by
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ]; rfl

private lemma sum_filter_even_eq {ℓ : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Even i.1), f i =
      ∑ r : Fin (((ℓ + 1) / 2 - 1) + 1), f ⟨2 * r.1, by omega⟩ :=
  Finset.sum_nbij' (fun i ↦ ⟨i.1 / 2, by omega⟩) (fun r ↦ ⟨2 * r.1, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.1, by dsimp only; omega⟩⟩)
    (fun i hi ↦ by obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hi).2; exact Fin.ext (by dsimp; omega))
    (fun r _ ↦ Fin.ext (by dsimp only; omega))
    (fun i hi ↦ by
      obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hi).2; exact congrArg f (Fin.ext (by dsimp; omega)))

private lemma sum_filter_odd_eq {ℓ : ℕ} (f : Fin ℓ → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Odd i.1), f i =
      ∑ r : Fin (ℓ / 2), f ⟨2 * r.1 + 1, by omega⟩ :=
  Finset.sum_bij' (fun i hi ↦ ⟨i.1 / 2, by obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hi).2; omega⟩)
    (fun r _ ↦ ⟨2 * r.1 + 1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.1, rfl⟩⟩)
    (fun i hi ↦ by obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hi).2; exact Fin.ext (by dsimp; omega))
    (fun r _ ↦ Fin.ext (by dsimp only; omega))
    (fun i hi ↦ by
      obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hi).2; exact congrArg f (Fin.ext (by dsimp; omega)))

private def gapSplitEquiv (ℓ t h : ℕ) (hℓ : 0 < ℓ) (ht : (ℓ + 1) / 2 ≤ t) (hh : ℓ / 2 ≤ h) :
    {g : Fin ℓ → ℕ //
        (ℓ + 1) / 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Even i.1), g i = t ∧
        ℓ / 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Odd i.1), g i ≤ h} ≃
      TupleLe ((ℓ + 1) / 2 - 1) (t - (ℓ + 1) / 2) × TupleLe (ℓ / 2) (h - ℓ / 2) :=
  let e_parity : (Fin ℓ → ℕ) ≃ (Fin (((ℓ + 1) / 2 - 1) + 1) → ℕ) × (Fin (ℓ / 2) → ℕ) :=
    { toFun := fun g ↦ (fun r ↦ g ⟨2 * r.1, by omega⟩, fun r ↦ g ⟨2 * r.1 + 1, by omega⟩)
      invFun := fun p i ↦
        if he : i.1 % 2 = 0 then p.1 ⟨i.1 / 2, by omega⟩ else p.2 ⟨i.1 / 2, by omega⟩
      left_inv := fun g ↦ funext fun i ↦ by
        dsimp only; split_ifs with he <;> [congr 1; congr 1] <;>
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext
        (funext fun r ↦ by
          dsimp only; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega))
        (funext fun r ↦ by
          dsimp only; rw [dite_eq_right (by omega)]; congr 1
          exact Fin.ext (by dsimp only; omega)) }
  let e_sub :
      {g : Fin ℓ → ℕ //
          (ℓ + 1) / 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Even i.1), g i = t ∧
          ℓ / 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Odd i.1), g i ≤ h} ≃
        {a : Fin (((ℓ + 1) / 2 - 1) + 1) → ℕ // ∑ r, a r = t - (ℓ + 1) / 2} ×
          TupleLe (ℓ / 2) (h - ℓ / 2) :=
    { toFun := fun g ↦
        (⟨(e_parity g.1).1, by
            have h1 := g.2.1; rw [sum_filter_even_eq hℓ] at h1
            change (ℓ + 1) / 2 + ∑ r, (e_parity g.1).1 r = t at h1; omega⟩,
         ⟨fun r ↦ ⟨(e_parity g.1).2 r, by
            have h2 := g.2.2; rw [sum_filter_odd_eq] at h2
            have hle := Finset.single_le_sum (fun r' _ ↦ Nat.zero_le (g.1 ⟨2 * r'.1 + 1, by omega⟩))
              (Finset.mem_univ r)
            have hval : (e_parity g.1).2 r = g.1 ⟨2 * r.1 + 1, by omega⟩ := rfl
            change _ ≤ _ at hle; omega⟩, by
          have h2 := g.2.2; rw [sum_filter_odd_eq] at h2
          change ∑ r : Fin (ℓ / 2), g.1 ⟨2 * r.1 + 1, by omega⟩ ≤ h - ℓ / 2; omega⟩)
      invFun := fun ⟨a, b⟩ ↦
        ⟨e_parity.symm (a.1, fun r ↦ (b.1 r).1), by
          rw [sum_filter_even_eq hℓ, sum_filter_odd_eq]
          change (ℓ + 1) / 2 + ∑ r, (e_parity (e_parity.symm (a.1, fun r ↦ (b.1 r).1))).1 r = t ∧
            ℓ / 2 + ∑ r, (e_parity (e_parity.symm (a.1, fun r ↦ (b.1 r).1))).2 r ≤ h
          rw [e_parity.apply_symm_apply]; dsimp only
          refine ⟨?_, ?_⟩ <;> [have := a.2; have := b.2] <;> omega⟩
      left_inv := fun g ↦ Subtype.ext (e_parity.symm_apply_apply g.1)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst (e_parity.apply_symm_apply (a.1, fun r ↦ (b.1 r).1))))
        (Subtype.ext (funext fun r ↦ Fin.ext (congrFun
          (congrArg Prod.snd (e_parity.apply_symm_apply (a.1, fun r ↦ (b.1 r).1))) r))) }
  e_sub.trans (Equiv.prodCongr (sumTupleEqEquiv ((ℓ + 1) / 2 - 1) (t - (ℓ + 1) / 2)) (Equiv.refl _))

private lemma weight_gapSplitEquiv (ℓ t h : ℕ) (hℓ : 0 < ℓ) (ht : (ℓ + 1) / 2 ≤ t) (hh : ℓ / 2 ≤ h)
    (g : {g : Fin ℓ → ℕ //
        (ℓ + 1) / 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Even i.1), g i = t ∧
        ℓ / 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Odd i.1), g i ≤ h}) :
    ℓ * (ℓ + 1) / 2 + ∑ i : Fin ℓ, (i.1 + 1) * g.1 i =
      t + 2 * ((ℓ + 1) / 2 * (ℓ / 2) +
        (∑ r : Fin ((ℓ + 1) / 2 - 1), (r.1 + 1) * ((gapSplitEquiv ℓ t h hℓ ht hh g).1.1 r).1) +
        (∑ r : Fin (ℓ / 2), (r.1 + 1) * ((gapSplitEquiv ℓ t h hℓ ht hh g).2.1 r).1)) := by
  have hα : ∑ r : Fin ((ℓ + 1) / 2 - 1), (r.1 + 1) * ((gapSplitEquiv ℓ t h hℓ ht hh g).1.1 r).1 =
      ∑ r : Fin (((ℓ + 1) / 2 - 1) + 1), r.1 * g.1 ⟨2 * r.1, by omega⟩ := by
    let a : {a : Fin (((ℓ + 1) / 2 - 1) + 1) → ℕ // ∑ r, a r = t - (ℓ + 1) / 2} :=
      ⟨fun r ↦ g.1 ⟨2 * r.1, by omega⟩, by
        have hgt := g.2.1; rw [sum_filter_even_eq hℓ] at hgt; dsimp only; omega⟩
    exact (sum_weighted_tuple_eq a).symm
  have hβ : ∑ r : Fin (ℓ / 2), (r.1 + 1) * ((gapSplitEquiv ℓ t h hℓ ht hh g).2.1 r).1 =
      ∑ r : Fin (ℓ / 2), (r.1 + 1) * g.1 ⟨2 * r.1 + 1, by omega⟩ := rfl
  have hsplit_all :
      ∑ i : Fin ℓ, (i.1 + 1) * g.1 i =
        ∑ r : Fin (((ℓ + 1) / 2 - 1) + 1), (2 * r.1 + 1) * g.1 ⟨2 * r.1, by omega⟩ +
          ∑ r : Fin (ℓ / 2), (2 * r.1 + 2) * g.1 ⟨2 * r.1 + 1, by omega⟩ := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin ℓ))
      (fun i : Fin ℓ ↦ Even i.1) (fun i ↦ (i.1 + 1) * g.1 i)
    have hnot : (Finset.univ.filter fun i : Fin ℓ ↦ ¬ Even i.1) =
        Finset.univ.filter fun i : Fin ℓ ↦ Odd i.1 := by ext i; simp [Nat.not_even_iff_odd]
    rw [← hpart, hnot, sum_filter_even_eq hℓ, sum_filter_odd_eq]
  have heven_eq :
      ∑ r : Fin (((ℓ + 1) / 2 - 1) + 1), (2 * r.1 + 1) * g.1 ⟨2 * r.1, by omega⟩ =
        (∑ r : Fin (((ℓ + 1) / 2 - 1) + 1), g.1 ⟨2 * r.1, by omega⟩) +
          2 * ∑ r : Fin (((ℓ + 1) / 2 - 1) + 1), r.1 * g.1 ⟨2 * r.1, by omega⟩ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hodd_eq :
      ∑ r : Fin (ℓ / 2), (2 * r.1 + 2) * g.1 ⟨2 * r.1 + 1, by omega⟩ =
        2 * ∑ r : Fin (ℓ / 2), (r.1 + 1) * g.1 ⟨2 * r.1 + 1, by omega⟩ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have he_t : ∑ r : Fin (((ℓ + 1) / 2 - 1) + 1), g.1 ⟨2 * r.1, by omega⟩ = t - (ℓ + 1) / 2 := by
    have hgt := g.2.1; rw [sum_filter_even_eq hℓ] at hgt; omega
  have htri : ℓ * (ℓ + 1) / 2 = (ℓ + 1) / 2 + 2 * ((ℓ + 1) / 2 * (ℓ / 2)) := by
    rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m + 1) / 2 = m by omega, show (m + m) / 2 = m by omega]
      have hp : (m + m) * (m + m + 1) = 2 * (m + 2 * (m * m)) := by ring
      omega
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
      have hp : (2 * m + 1) * (2 * m + 1 + 1) = 2 * (m + 1 + 2 * ((m + 1) * m)) := by ring
      omega
  rw [hsplit_all, heven_eq, hodd_eq, hα, hβ, he_t, htri]; omega

private lemma residualSpan_distinct_le_iff {k h : ℕ} {δ : Nat.Partition k}
    (hδ : δ ∈ Nat.Partition.distincts k) :
    residualSpan δ ≤ 2 * h + 1 ↔
      ∀ hne : δ.parts.toFinset.Nonempty, δ.parts.toFinset.max' hne - pairingS δ ≤ h := by
  have hunp : unpairedFinset δ = δ.parts.toFinset := unpairedFinset_distincts hδ
  rw [residualSpan_le_iff (by omega : 0 < 2 * h + 1), show (2 * h + 1 - 1) / 2 = h by omega]
  constructor <;> [intro H hne; intro H hne']
  · simpa only [hunp] using H (hunp ▸ hne)
  · simpa only [hunp] using H (hunp ▸ hne')

private lemma card_filter_distinct_card_eq (k h t ℓ ke ko : ℕ) (hℓ : 0 < ℓ)
    (hke : ke = (ℓ + 1) / 2) (hko : ko = ℓ / 2) (ht : ke ≤ t) (hh : ko ≤ h) :
    #((Nat.Partition.distincts k).filter
        (fun δ ↦ (residualSpan δ ≤ 2 * h + 1 ∧ pairingS δ = t) ∧ δ.parts.card = ℓ)) =
      #{p : TupleLe (ke - 1) (t - ke) × TupleLe ko (h - ko) |
          t + 2 * (ke * ko +
            (∑ r : Fin (ke - 1), (r.1 + 1) * (p.1.1 r).1) +
            (∑ r : Fin ko, (r.1 + 1) * (p.2.1 r).1)) = k} := by
  subst hke hko; classical
  let S := (Nat.Partition.distincts k).filter
    fun δ ↦ (residualSpan δ ≤ 2 * h + 1 ∧ pairingS δ = t) ∧ δ.parts.card = ℓ
  let dOf : ∀ δ ∈ S,
      {d : Σ m, Nat.Partition m // d.2 ∈ Nat.Partition.distincts d.1 ∧ d.2.parts.card = ℓ} :=
    fun δ hδ ↦ ⟨⟨k, δ⟩, (Finset.mem_filter.mp hδ).1, (Finset.mem_filter.mp hδ).2.2⟩
  let gOf : ∀ δ ∈ S,
      {g : Fin ℓ → ℕ //
        (ℓ + 1) / 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Even i.1), g i = t ∧
        ℓ / 2 + ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ Odd i.1), g i ≤ h} := fun δ hδ ↦
    let hδ' := Finset.mem_filter.mp hδ
    let hne : δ.parts.toFinset.Nonempty :=
      Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp (by omega))
    ⟨distinctGapEquiv ℓ (dOf δ hδ),
      by rw [← eq_gap_alt ℓ (dOf δ hδ)]; exact hδ'.2.1.2,
      by rw [← eq_gap_res hℓ (dOf δ hδ) hne]
         exact (residualSpan_distinct_le_iff hδ'.1).mp hδ'.2.1.1 hne⟩
  refine Finset.card_bij
    (fun δ hδ ↦ gapSplitEquiv ℓ t h hℓ ht hh (gOf δ hδ))
    (fun δ hδ ↦ ?_) (fun δ₁ hδ₁ δ₂ hδ₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hw := weight_gapSplitEquiv ℓ t h hℓ ht hh (gOf δ hδ)
    have hw0 := eq_gap_weight ℓ (dOf δ hδ); change k = _ at hw0
    change t + 2 * ((ℓ + 1) / 2 * (ℓ / 2) +
      (∑ r : Fin ((ℓ + 1) / 2 - 1),
        (r.1 + 1) * ((gapSplitEquiv ℓ t h hℓ ht hh (gOf δ hδ)).1.1 r).1) +
      (∑ r : Fin (ℓ / 2), (r.1 + 1) * ((gapSplitEquiv ℓ t h hℓ ht hh (gOf δ hδ)).2.1 r).1)) = k
    have : ∑ i : Fin ℓ, (i.1 + 1) * (gOf δ hδ).1 i =
        ∑ i : Fin ℓ, (i.1 + 1) * distinctGapEquiv ℓ (dOf δ hδ) i := rfl; omega
  · exact eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val ((distinctGapEquiv ℓ).injective
      (congrArg Subtype.val ((gapSplitEquiv ℓ t h hℓ ht hh).injective heq))))).2
  · rw [Finset.mem_filter] at hp
    set g := (gapSplitEquiv ℓ t h hℓ ht hh).symm p; set d := (distinctGapEquiv ℓ).symm g.1
    have hw := weight_gapSplitEquiv ℓ t h hℓ ht hh g; rw [Equiv.apply_symm_apply] at hw
    have hd_k : d.1.1 = k := by
      have hw0 := eq_gap_weight ℓ d; rw [Equiv.apply_symm_apply] at hw0; omega
    let δ : Nat.Partition k := hd_k ▸ d.1.2
    have hδ_mem : δ ∈ S := by
      have hdist : δ ∈ Nat.Partition.distincts k := by subst hd_k; exact d.2.1
      have hcard : δ.parts.card = ℓ := by subst hd_k; exact d.2.2
      have halt : pairingS δ = t := by
        have := eq_gap_alt ℓ d; rw [Equiv.apply_symm_apply] at this
        have hs : pairingS δ = pairingS d.1.2 := by subst hd_k; rfl
        rw [hs, this, g.2.1]
      have hres : residualSpan δ ≤ 2 * h + 1 := by
        rw [residualSpan_distinct_le_iff hdist]; intro hne'
        have hne_d : d.1.2.parts.toFinset.Nonempty := by subst hd_k; exact hne'
        have hgres := eq_gap_res hℓ d hne_d; rw [Equiv.apply_symm_apply] at hgres
        have hdiff : δ.parts.toFinset.max' hne' - pairingS δ =
            d.1.2.parts.toFinset.max' hne_d - pairingS d.1.2 := by subst hd_k; rfl
        rw [hdiff, hgres]; exact g.2.2
      exact Finset.mem_filter.mpr ⟨hdist, ⟨hres, halt⟩, hcard⟩
    refine ⟨δ, hδ_mem, ?_⟩
    have hdeq : dOf δ hδ_mem = d := by
      apply Subtype.ext; refine sigma_partition_ext hd_k.symm ?_; subst hd_k; rfl
    have hgf_val : (gOf δ hδ_mem).1 = g.1 := by
      change distinctGapEquiv ℓ (dOf δ hδ_mem) = g.1
      rw [hdeq]; exact (distinctGapEquiv ℓ).apply_symm_apply g.1
    exact (congrArg (gapSplitEquiv ℓ t h hℓ ht hh) (Subtype.ext hgf_val)).trans
      ((gapSplitEquiv ℓ t h hℓ ht hh).apply_symm_apply p)

private lemma card_filter_distinct_residual_pairingS_eq (k h t : ℕ) (ht : 1 ≤ t) :
    #{δ ∈ Nat.Partition.distincts k | residualSpan δ ≤ 2 * h + 1 ∧ pairingS δ = t} =
      (∑ j ∈ Finset.Icc 1 (min t h),
          #{p : TupleLe (j - 1) (t - j) × TupleLe j (h - j) |
              t + 2 * (j ^ 2 +
                (∑ r : Fin (j - 1), (r.1 + 1) * (p.1.1 r).1) +
                (∑ r : Fin j, (r.1 + 1) * (p.2.1 r).1)) = k}) +
        ∑ j ∈ Finset.range (min (t - 1) h + 1),
          #{p : TupleLe j (t - 1 - j) × TupleLe j (h - j) |
              t + 2 * (j * (j + 1) +
                (∑ r : Fin j, (r.1 + 1) * (p.1.1 r).1) +
                (∑ r : Fin j, (r.1 + 1) * (p.2.1 r).1)) = k} := by
  classical
  set S := (Nat.Partition.distincts k).filter fun δ ↦ residualSpan δ ≤ 2 * h + 1 ∧ pairingS δ = t
  have hS_split : S.card = #{δ ∈ S | Even δ.parts.card} + #{δ ∈ S | Odd δ.parts.card} := by
    simpa [Nat.not_even_iff_odd] using
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun δ ↦ Even δ.parts.card)).symm
  have hbounds : ∀ δ ∈ S, ∀ ℓ, 0 < ℓ → δ.parts.card = ℓ → (ℓ + 1) / 2 ≤ t ∧ ℓ / 2 ≤ h :=
    fun δ hδ ℓ hℓ hc ↦ by
      have hδ' := Finset.mem_filter.mp hδ
      let δ' : {d : Σ m, Nat.Partition m //
          d.2 ∈ Nat.Partition.distincts d.1 ∧ d.2.parts.card = ℓ} := ⟨⟨k, δ⟩, hδ'.1, hc⟩
      have halt := eq_gap_alt ℓ δ'; change pairingS δ = _ at halt
      have hne : δ.parts.toFinset.Nonempty :=
        Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp (by omega))
      have hres' := (residualSpan_distinct_le_iff hδ'.1).mp hδ'.2.1 hne
      have hgres := eq_gap_res hℓ δ' hne; change δ.parts.toFinset.max' _ - pairingS δ = _ at hgres
      rw [hδ'.2.2] at halt hres' hgres; exact ⟨by omega, by omega⟩
  rw [hS_split]; congr 1
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun δ ↦ δ.parts.card / 2)
        (t := Finset.Icc 1 (min t h)) fun δ hδ ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hδ; rcases hδ.2 with ⟨j, _⟩
      have hjpos : 1 ≤ j := by
        by_contra! hj0; have hc0 : δ.parts.card = 0 := by omega
        have hk0 : k = 0 := by rw [← δ.parts_sum, Multiset.card_eq_zero.mp hc0, Multiset.sum_zero]
        subst hk0; have hs0 := (Finset.mem_filter.mp hδ.1).2.2; rw [pairingS_zero] at hs0; omega
      have hb := hbounds δ hδ.1 (2 * j) (by omega) (by omega)
      dsimp only; rw [Finset.mem_coe, Finset.mem_Icc, show δ.parts.card / 2 = j by omega]
      exact ⟨hjpos, le_min (by omega) (by omega)⟩]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
    rw [show ((S.filter fun δ ↦ Even δ.parts.card).filter fun δ ↦ δ.parts.card / 2 = j) =
        (Nat.Partition.distincts k).filter
          (fun δ ↦ (residualSpan δ ≤ 2 * h + 1 ∧ pairingS δ = t) ∧ δ.parts.card = 2 * j) from by
        ext δ; simp only [Finset.mem_filter, S]; constructor
        · rintro ⟨⟨⟨h1, h2⟩, ⟨m, hm⟩⟩, hdiv⟩; exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, hc⟩; exact ⟨⟨⟨h1, h2⟩, ⟨j, by omega⟩⟩, by omega⟩]
    simpa only [show j * j = j ^ 2 by ring] using
      card_filter_distinct_card_eq k h t (2 * j) j j (by omega) (by omega) (by omega)
        (hj.2.trans (min_le_left t h)) (hj.2.trans (min_le_right t h))
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun δ ↦ δ.parts.card / 2)
        (t := Finset.range (min (t - 1) h + 1)) fun δ hδ ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hδ; rcases hδ.2 with ⟨j, _⟩
      have hb := hbounds δ hδ.1 (2 * j + 1) (by omega) ‹_›
      dsimp only; rw [Finset.mem_coe, Finset.mem_range, show δ.parts.card / 2 = j by omega]; omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    rw [show ((S.filter fun δ ↦ Odd δ.parts.card).filter fun δ ↦ δ.parts.card / 2 = j) =
        (Nat.Partition.distincts k).filter
          (fun δ ↦ (residualSpan δ ≤ 2 * h + 1 ∧ pairingS δ = t) ∧ δ.parts.card = 2 * j + 1) from by
        ext δ; simp only [Finset.mem_filter, S]; constructor
        · rintro ⟨⟨⟨h1, h2⟩, ⟨m, hm⟩⟩, hdiv⟩; exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, hc⟩; exact ⟨⟨⟨h1, h2⟩, ⟨j, hc⟩⟩, by omega⟩]
    have h1 := card_filter_distinct_card_eq k h t (2 * j + 1) (j + 1) j (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [show t - (j + 1) = t - 1 - j by omega, show j + 1 - 1 = j by omega] at h1
    simpa only [show (j + 1) * j = j * (j + 1) by ring] using h1

private lemma coeff_X_pow_mul_tupleLe_prod {R : Type*} [CommRing R] (t s K₁ H₁ K₂ H₂ k : ℕ) :
    (#{p : TupleLe K₁ H₁ × TupleLe K₂ H₂ |
        t + 2 * (s + (∑ r : Fin K₁, (r.1 + 1) * (p.1.1 r).1) +
          (∑ r : Fin K₂, (r.1 + 1) * (p.2.1 r).1)) = k} : R) =
      PowerSeries.coeff k ((PowerSeries.X : R⟦X⟧) ^ t *
        ((PowerSeries.X ^ 2 : R⟦X⟧) ^ s *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (H₁ + K₁) K₁ *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (H₂ + K₂) K₂)) := by
  rw [← sum_weighted_tupleLe_eq_qBinom (PowerSeries.X ^ 2 : R⟦X⟧) K₁ H₁,
    ← sum_weighted_tupleLe_eq_qBinom (PowerSeries.X ^ 2 : R⟦X⟧) K₂ H₂]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum]; rw [Finset.card_filter, Nat.cast_sum]
  conv_rhs => rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  have hpow : (PowerSeries.X : R⟦X⟧) ^ t *
      ((PowerSeries.X ^ 2 : R⟦X⟧) ^ s *
        (PowerSeries.X ^ 2 : R⟦X⟧) ^ (∑ r : Fin K₁, (r.1 + 1) * (p.1.1 r).1) *
        (PowerSeries.X ^ 2 : R⟦X⟧) ^ (∑ r : Fin K₂, (r.1 + 1) * (p.2.1 r).1)) =
      (PowerSeries.X : R⟦X⟧) ^ (t + 2 * (s + (∑ r : Fin K₁, (r.1 + 1) * (p.1.1 r).1) +
        (∑ r : Fin K₂, (r.1 + 1) * (p.2.1 r).1))) := by
    simp_rw [← pow_mul]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  rw [hpow, PowerSeries.coeff_X_pow]
  by_cases hk : k = t + 2 * (s + (∑ r : Fin K₁, (r.1 + 1) * (p.1.1 r).1) +
      (∑ r : Fin K₂, (r.1 + 1) * (p.2.1 r).1)) <;> simp [hk, Ne.symm]

/-- **Residual-span generating function**: for any commutative ring `R`, `x : R`, and `h : ℕ`,
the generating function of distinct-part partitions `δ` with `residualSpan δ ≤ 2 * h + 1`
weighted by `x ^ pairingS δ` is the formal inverse of `(x q; q^2)_{h+1}`. -/
theorem residual_span_gf {R : Type*} [CommRing R] (x : R) (h : ℕ) :
    PowerSeries.mk (fun k ↦ ∑ δ ∈ (Nat.Partition.distincts k).filter
        (fun p ↦ residualSpan p ≤ 2 * h + 1), x ^ pairingS δ) *
      TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X) (PowerSeries.X ^ 2 : R⟦X⟧) (h + 1) =
      1 := by
  have heq :
      PowerSeries.mk (fun k ↦ ∑ δ ∈ (Nat.Partition.distincts k).filter
          (fun p ↦ residualSpan p ≤ 2 * h + 1), x ^ pairingS δ) =
        PowerSeries.mk (fun k ↦ ∑ t ∈ Finset.range (k + 1),
          PowerSeries.coeff k ((PowerSeries.C x * PowerSeries.X) ^ t *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (t + h) t)) := by
    ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hsplit_t :
        ∑ δ ∈ (Nat.Partition.distincts k).filter (fun p ↦ residualSpan p ≤ 2 * h + 1),
            x ^ pairingS δ =
          ∑ t ∈ Finset.range (k + 1), x ^ t *
            (#{δ ∈ Nat.Partition.distincts k |
              residualSpan δ ≤ 2 * h + 1 ∧ pairingS δ = t} : R) := by
      have hpart :
          ∑ t ∈ Finset.range (k + 1),
              ∑ δ ∈ ((Nat.Partition.distincts k).filter (fun p ↦ residualSpan p ≤ 2 * h + 1)).filter
                (fun δ ↦ pairingS δ = t), x ^ pairingS δ =
            ∑ δ ∈ (Nat.Partition.distincts k).filter (fun p ↦ residualSpan p ≤ 2 * h + 1),
              x ^ pairingS δ :=
        Finset.sum_fiberwise_of_maps_to
          (fun δ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (pairingS_le δ))) _
      rw [← hpart]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_congr rfl fun δ hδ ↦ by rw [(Finset.mem_filter.mp hδ).2]]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2; exact congrArg Finset.card (by ext δ; simp only [Finset.mem_filter]; tauto)
    rw [hsplit_t]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_pow, ← map_pow PowerSeries.C x t, mul_assoc, PowerSeries.coeff_C_mul]; congr 1
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp only [pow_zero, one_mul, zero_add, QAnalogue.qBinom_zero_right, PowerSeries.coeff_one]
      by_cases hk : k = 0
      · subst hk; simp [Nat.Partition.distincts]
      · have hempty : (Nat.Partition.distincts k).filter
            (fun δ ↦ residualSpan δ ≤ 2 * h + 1 ∧ pairingS δ = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro δ hδ hcond
          have h0 := pairingS_eq_zero_iff.mp hcond.2; rw [unpairedFinset_distincts hδ] at h0
          exact hk (by rw [← δ.parts_sum, Multiset.toFinset_eq_empty.mp h0, Multiset.sum_zero])
        rw [ite_eq_right hk, hempty, Finset.card_empty, Nat.cast_zero]
    · rw [card_filter_distinct_residual_pairingS_eq k h t htpos, Nat.cast_add, Nat.cast_sum,
        Nat.cast_sum, ← sum_pow_sq_mul_qBinom_mul_qBinom (PowerSeries.X ^ 2 : R⟦X⟧) t h,
        Finset.mul_sum, map_sum]
      let A : ℕ → R := fun j ↦ PowerSeries.coeff k ((PowerSeries.X : R⟦X⟧) ^ t *
        ((PowerSeries.X ^ 2 : R⟦X⟧) ^ (j ^ 2) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (t - 1) (j - 1) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) h j))
      let B : ℕ → R := fun j ↦ PowerSeries.coeff k ((PowerSeries.X : R⟦X⟧) ^ t *
        ((PowerSeries.X ^ 2 : R⟦X⟧) ^ (j * (j + 1)) *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (t - 1) j *
          QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) h j))
      have hterm_succ : ∀ j : ℕ, PowerSeries.coeff k ((PowerSeries.X : R⟦X⟧) ^ t *
          ((PowerSeries.X ^ 2 : R⟦X⟧) ^ ((j + 1) ^ 2) *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) t (j + 1) *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) h (j + 1))) =
          A (j + 1) + B (j + 1) := fun j ↦ by
        have hq := QAnalogue.qBinom_succ_succ (PowerSeries.X ^ 2 : R⟦X⟧) (t - 1) j
        rw [Nat.sub_add_cancel htpos] at hq
        have hexp : (PowerSeries.X ^ 2 : R⟦X⟧) ^ ((j + 1) ^ 2) *
            (PowerSeries.X ^ 2 : R⟦X⟧) ^ (j + 1) =
            (PowerSeries.X ^ 2 : R⟦X⟧) ^ ((j + 1) * (j + 1 + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [hq, ← map_add]; congr 1; rw [Nat.add_sub_cancel, ← hexp]; ring
      have hsplit_j :
          ∑ j ∈ Finset.range (min t h + 1), PowerSeries.coeff k ((PowerSeries.X : R⟦X⟧) ^ t *
              ((PowerSeries.X ^ 2 : R⟦X⟧) ^ (j ^ 2) *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) t j *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) h j)) =
            ∑ j ∈ Finset.Icc 1 (min t h), A j +
              ∑ j ∈ Finset.range (min (t - 1) h + 1), B j := by
        rw [Finset.sum_range_succ', show (0 : ℕ) ^ 2 = 0 by decide,
          show PowerSeries.coeff k ((PowerSeries.X : R⟦X⟧) ^ t * ((PowerSeries.X ^ 2 : R⟦X⟧) ^ 0 *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) t 0 *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) h 0)) = B 0 by simp [B]]
        simp_rw [hterm_succ, Finset.sum_add_distrib]
        have hIcc : ∑ j ∈ Finset.range (min t h), A (j + 1) =
            ∑ j ∈ Finset.Icc 1 (min t h), A j :=
          Finset.sum_nbij' (fun j ↦ j + 1) (fun j ↦ j - 1)
            (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
            (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
            (fun _ _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)
        have hB : ∑ j ∈ Finset.range (min t h), B (j + 1) + B 0 =
            ∑ j ∈ Finset.range (min (t - 1) h + 1), B j := by
          rw [← Finset.sum_range_succ' B (min t h)]
          by_cases hle : t ≤ h
          · rw [show min t h + 1 = t + 1 by omega, show min (t - 1) h + 1 = t by omega,
              Finset.sum_range_succ,
              show B t = 0 by simp [B, QAnalogue.qBinom_eq_zero_of_lt _ (by omega : t - 1 < t)],
              add_zero]
          · rw [show min t h = min (t - 1) h by omega]
        rw [hIcc, add_assoc, hB]
      rw [hsplit_j]; congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
        have hjt : j ≤ t := hj.2.trans (min_le_left t h)
        have hjh : j ≤ h := hj.2.trans (min_le_right t h)
        have hq := coeff_X_pow_mul_tupleLe_prod (R := R) t (j ^ 2) (j - 1) (t - j) j (h - j) k
        rwa [show t - j + (j - 1) = t - 1 by omega, show h - j + j = h by omega] at hq
      · refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        have hjt : j + 1 ≤ t := by omega
        have hjh : j ≤ h := by omega
        have hq := coeff_X_pow_mul_tupleLe_prod (R := R) t (j * (j + 1)) j (t - 1 - j) j (h - j) k
        rwa [show t - 1 - j + j = t - 1 by omega, show h - j + j = h by omega] at hq
  rw [heq]; exact qBinom_series_mul_qPochhammer (by simp) (PowerSeries.X ^ 2 : R⟦X⟧) h

/-! ### Pairing Index-Width Theorem and Gaussian q-Binomial Generating Function -/

private lemma card_filter_parts_card_eq_largestPart_le (n a B : ℕ) (ha : 1 ≤ a) (hB : 1 ≤ B) :
    #{π : Nat.Partition n | π.parts.card ≤ B ∧ π.largestPart = a} =
      #{ν : YoungDiagram.BoxDiagram (B - 1) a | ν.1.card + a = n} := by
  classical
  refine Finset.card_bij
    (fun π hπ ↦ ⟨(YoungDiagram.ofPartition π).eraseFirstRow, YoungDiagram.fitsInBox_iff.mpr ⟨by
      rw [YoungDiagram.colLen_eraseFirstRow, YoungDiagram.colLen_zero_ofPartition]
      have := (Finset.mem_filter.mp hπ).2.1; omega, by
      rw [YoungDiagram.rowLen_eraseFirstRow, ← (Finset.mem_filter.mp hπ).2.2,
        Nat.Partition.largestPart_eq_rowLen_zero]
      exact (YoungDiagram.ofPartition π).rowLen_anti 0 1 (Nat.zero_le 1)⟩⟩)
    (fun π hπ ↦ by
      have hc := YoungDiagram.card_eraseFirstRow_add_rowLen_zero (YoungDiagram.ofPartition π)
      rw [← Nat.Partition.largestPart_eq_rowLen_zero, (Finset.mem_filter.mp hπ).2.2,
        YoungDiagram.card_ofPartition] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    (fun π₁ hπ₁ π₂ hπ₂ heq ↦ by
      have hins := congrArg (·.insertRow a) (congrArg Subtype.val heq)
      have hi1 := YoungDiagram.insertRow_eraseFirstRow (YoungDiagram.ofPartition π₁)
      have hi2 := YoungDiagram.insertRow_eraseFirstRow (YoungDiagram.ofPartition π₂)
      rw [← Nat.Partition.largestPart_eq_rowLen_zero, (Finset.mem_filter.mp hπ₁).2.2] at hi1
      rw [← Nat.Partition.largestPart_eq_rowLen_zero, (Finset.mem_filter.mp hπ₂).2.2] at hi2
      rw [hi1, hi2] at hins; exact YoungDiagram.ofPartition_injective hins)
    (fun ν hν ↦ by
      have hν' := (Finset.mem_filter.mp hν).2
      let μ := ν.1.insertRow a
      have hcard : μ.card = n := by rw [YoungDiagram.card_insertRow, hν']
      let π := μ.toPartition hcard
      have hπ_mem : π ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
          p.parts.card ≤ B ∧ p.largestPart = a) := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition,
            YoungDiagram.colLen_insertRow]; split_ifs <;> have := ν.colLen_zero_le <;> omega
        · rw [Nat.Partition.largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_toPartition]
          exact YoungDiagram.rowLen_insertRow_zero_of_le (ν.rowLen_le 0)
      refine ⟨π, hπ_mem, Subtype.ext ?_⟩
      dsimp only [π]; rw [YoungDiagram.ofPartition_toPartition]
      exact YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le (ν.rowLen_le 0))

private lemma paired_bounded_gf {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    PowerSeries.mk (fun k ↦ ∑ π ∈ Finset.univ.filter (fun π : Nat.Partition k ↦ π.parts.card ≤ m),
        x ^ π.largestPart) *
      TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X) PowerSeries.X m = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [TauCeti.qPochhammer_zero, mul_one]; ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases k with
    | zero =>
      rw [ite_eq_left rfl, show Finset.univ.filter (fun π : Nat.Partition 0 ↦ π.parts.card ≤ 0) =
        Finset.univ from by ext π; simp, Finset.univ_unique, Finset.sum_singleton]; simp
    | succ r =>
      have he : Finset.univ.filter (fun π : Nat.Partition (r + 1) ↦ π.parts.card ≤ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro π _ hc
        have h0 := π.parts_sum
        rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp hc), Multiset.sum_zero] at h0; omega
      rw [ite_eq_right (Nat.succ_ne_zero r), he, Finset.sum_empty]
  · have heq :
        PowerSeries.mk (fun k ↦ ∑ π ∈ Finset.univ.filter
            (fun π : Nat.Partition k ↦ π.parts.card ≤ m), x ^ π.largestPart) =
          PowerSeries.mk (fun k ↦ ∑ a ∈ Finset.range (k + 1),
            PowerSeries.coeff k ((PowerSeries.C x * PowerSeries.X) ^ a *
              QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + (m - 1)) a)) := by
      ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hsplit :
          ∑ π ∈ Finset.univ.filter (fun π : Nat.Partition k ↦ π.parts.card ≤ m), x ^ π.largestPart =
            ∑ a ∈ Finset.range (k + 1), x ^ a *
              (#{π : Nat.Partition k | π.parts.card ≤ m ∧ π.largestPart = a} : R) := by
        have hpart :
            ∑ a ∈ Finset.range (k + 1), ∑ π ∈ (Finset.univ.filter
                (fun π : Nat.Partition k ↦ π.parts.card ≤ m)).filter (fun π ↦ π.largestPart = a),
                x ^ π.largestPart =
              ∑ π ∈ Finset.univ.filter (fun π : Nat.Partition k ↦ π.parts.card ≤ m),
                x ^ π.largestPart :=
          Finset.sum_fiberwise_of_maps_to
            (fun π _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le π.largestPart_le)) _
        rw [← hpart]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 2; exact congrArg Finset.card (by ext π; simp only [Finset.mem_filter]; tauto)
      rw [hsplit]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_pow, ← map_pow PowerSeries.C x a, mul_assoc, PowerSeries.coeff_C_mul]; congr 1
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · simp only [pow_zero, one_mul, zero_add, QAnalogue.qBinom_zero_right, PowerSeries.coeff_one]
        cases k with
        | zero => simp
        | succ r =>
          have he : Finset.univ.filter (fun π : Nat.Partition (r + 1) ↦
              π.parts.card ≤ m ∧ π.largestPart = 0) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro π _ hπ
            exact Nat.succ_ne_zero r (Nat.Partition.largestPart_eq_zero_iff.mp hπ.2)
          rw [ite_eq_right (Nat.succ_ne_zero r), he, Finset.card_empty, Nat.cast_zero]
      · have hqsym := QAnalogue.qBinom_sub_self (PowerSeries.X : R⟦X⟧) (Nat.le_add_left (m - 1) a)
        rw [Nat.add_sub_cancel] at hqsym
        rw [card_filter_parts_card_eq_largestPart_le k a m hapos hmpos, hqsym,
          ← YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom (PowerSeries.X : R⟦X⟧) (m - 1) a,
          Finset.mul_sum, map_sum, Finset.card_filter, Nat.cast_sum]
        refine Fintype.sum_congr _ _ fun ν ↦ ?_
        rw [← pow_add, add_comm a ν.1.card, PowerSeries.coeff_X_pow]
        by_cases hk : k = ν.1.card + a <;> simp [hk, Ne.symm]
    rw [heq, show m = (m - 1) + 1 by omega]
    exact qBinom_series_mul_qPochhammer (by simp) PowerSeries.X (m - 1)

private lemma qPochhammer_even_odd_split {R : Type*} [CommRing R] (x : R) {B : ℕ} (hB : 1 ≤ B) :
    TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X) (PowerSeries.X : R⟦X⟧) B =
      TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X ^ 2) (PowerSeries.X ^ 2 : R⟦X⟧)
          (B / 2) *
        TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X) (PowerSeries.X ^ 2 : R⟦X⟧)
          ((B - 1) / 2 + 1) := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, mul_comm
    (∏ k ∈ Finset.range (B / 2), _), ← Finset.prod_filter_mul_prod_filter_not (Finset.range B)
    (fun i ↦ Even i)]
  congr 1
  · refine Finset.prod_bij (fun i _ ↦ i / 2)
      (fun i hi ↦ Finset.mem_range.mpr (by
        obtain ⟨hiB, ⟨m, _⟩⟩ := Finset.mem_filter.mp hi; rw [Finset.mem_range] at hiB; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        obtain ⟨_, ⟨m₁, _⟩⟩ := Finset.mem_filter.mp hi₁
        obtain ⟨_, ⟨m₂, _⟩⟩ := Finset.mem_filter.mp hi₂; omega)
      (fun j hj ↦ ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by rw [Finset.mem_range] at hj; omega), ⟨j, two_mul j⟩⟩, by omega⟩)
      (fun i hi ↦ by
        obtain ⟨_, ⟨m, _⟩⟩ := Finset.mem_filter.mp hi
        congr 1; rw [← pow_mul, show 2 * (i / 2) = i by omega])
  · refine Finset.prod_bij (fun i _ ↦ i / 2)
      (fun i hi ↦ Finset.mem_range.mpr (by
        obtain ⟨hiB, hno⟩ := Finset.mem_filter.mp hi
        obtain ⟨m, _⟩ := Nat.not_even_iff_odd.mp hno; rw [Finset.mem_range] at hiB; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        obtain ⟨m₁, _⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi₁).2
        obtain ⟨m₂, _⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi₂).2; omega)
      (fun j hj ↦ ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by rw [Finset.mem_range] at hj; omega), Nat.not_even_iff_odd.mpr ⟨j, rfl⟩⟩, by omega⟩)
      (fun i hi ↦ by
        obtain ⟨m, _⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2
        congr 1
        rw [← pow_mul, show 2 * (i / 2) = i - 1 by omega, mul_assoc, mul_assoc,
          ← pow_succ', ← pow_add, show 2 + (i - 1) = i + 1 by omega])

private lemma residualSpan_le_iff_le_odd {n B : ℕ} (hB : 1 ≤ B) (p : Nat.Partition n) :
    residualSpan p ≤ B ↔ residualSpan p ≤ 2 * ((B - 1) / 2) + 1 := by
  rw [residualSpan_le_iff hB, residualSpan_le_iff (by omega : 0 < 2 * ((B - 1) / 2) + 1),
    show (2 * ((B - 1) / 2) + 1 - 1) / 2 = (B - 1) / 2 by omega]

/-- **Width-bounded pairing generating function**: for any commutative ring `R`, `x : R`, and
`B : ℕ`, the generating function of partitions `p` with `pairingWidth p ≤ B` weighted by
`x ^ pairingIndex p` is the formal inverse of `(x q; q)_B`. -/
theorem width_bounded_pairing_gf {R : Type*} [CommRing R] (x : R) (B : ℕ) :
    PowerSeries.mk (fun n ↦ ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
        pairingWidth p ≤ B), x ^ pairingIndex p) *
      TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X) (PowerSeries.X : R⟦X⟧) B = 1 := by
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · rw [TauCeti.qPochhammer_zero, mul_one]; ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero =>
      rw [ite_eq_left rfl, show Finset.univ.filter (fun p : Nat.Partition 0 ↦ pairingWidth p ≤ 0) =
        Finset.univ from by ext p; simp, Finset.univ_unique, Finset.sum_singleton]; simp
    | succ r =>
      have he : Finset.univ.filter (fun p : Nat.Partition (r + 1) ↦ pairingWidth p ≤ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ hw
        exact Nat.succ_ne_zero r (pairingWidth_eq_zero_iff.mp (Nat.le_zero.mp hw))
      rw [ite_eq_right (Nat.succ_ne_zero r), he, Finset.sum_empty]
  · let P : R⟦X⟧ := PowerSeries.mk fun m ↦
      ∑ π ∈ Finset.univ.filter (fun π : Nat.Partition m ↦ π.parts.card ≤ B / 2), x ^ π.largestPart
    let Q : R⟦X⟧ := PowerSeries.mk fun k ↦
      ∑ δ ∈ (Nat.Partition.distincts k).filter (fun δ ↦ residualSpan δ ≤ 2 * ((B - 1) / 2) + 1),
        x ^ pairingS δ
    have hPQ :
        PowerSeries.mk (fun n ↦ ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
            pairingWidth p ≤ B), x ^ pairingIndex p) =
          PowerSeries.expand 2 (by decide) P * Q := by
      ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ PowerSeries.coeff a (PowerSeries.expand 2 (by decide) P) *
            PowerSeries.coeff b Q) n]
      have hev :
          ∑ a ∈ Finset.range (n + 1),
              PowerSeries.coeff a (PowerSeries.expand 2 (by decide) P) *
                PowerSeries.coeff (n - a) Q =
            ∑ m ∈ Finset.range (n / 2 + 1),
              PowerSeries.coeff m P * PowerSeries.coeff (n - 2 * m) Q := by
        rw [Finset.sum_congr rfl fun a _ ↦ by
          rw [PowerSeries.coeff_expand 2 (by decide), ite_mul, zero_mul]]
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun m _ ↦ 2 * m)
          (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (by rw [Finset.mem_range] at hm; omega), dvd_mul_right 2 m⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun a ha ↦ by
            obtain ⟨ha1, m, rfl⟩ := Finset.mem_filter.mp ha
            rw [Finset.mem_range] at ha1; exact ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
          (fun m _ ↦ by simp only [Nat.mul_div_right _ (by decide : 0 < 2)])).symm
      rw [hev]; dsimp only [P, Q]; simp_rw [PowerSeries.coeff_mk, Finset.sum_mul, Finset.mul_sum]
      classical
      have hbij :
          ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ pairingWidth p ≤ B),
              x ^ pairingIndex p =
            ∑ z ∈ (Finset.range (n / 2 + 1)).sigma (fun m ↦
                (Finset.univ.filter (fun π : Nat.Partition m ↦ π.parts.card ≤ B / 2)) ×ˢ
                ((Nat.Partition.distincts (n - 2 * m)).filter
                  (fun δ ↦ residualSpan δ ≤ 2 * ((B - 1) / 2) + 1))),
              x ^ z.2.1.largestPart * x ^ pairingS z.2.2 := by
        refine Finset.sum_bij'
          (fun p _ ↦ ⟨(pairingDecompEquiv n p).1.1,
            ((pairingDecompEquiv n p).2.1, (pairingDecompEquiv n p).2.2.1)⟩)
          (fun z hz ↦ (pairingDecompEquiv n).symm ⟨⟨z.1, by
            have := (Finset.mem_sigma.mp hz).1; rw [Finset.mem_range] at this; omega⟩,
            (z.2.1, ⟨z.2.2, by
              have := (Finset.mem_product.mp (Finset.mem_sigma.mp hz).2).2
              exact (Finset.mem_filter.mp this).1⟩)⟩)
          (fun p hp ↦ by
            have hw := (Finset.mem_filter.mp hp).2
            rw [← (pairingDecompEquiv n).symm_apply_apply p, pairingWidth_pairingDecompEquiv_symm,
              max_le_iff, residualSpan_le_iff_le_odd hBpos] at hw
            have hm := (pairingDecompEquiv n p).1.2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                  Finset.mem_filter.mpr ⟨(pairingDecompEquiv n p).2.2.2, hw.2⟩⟩⟩)
          (fun z hz ↦ by
            have h1 := (Finset.mem_product.mp (Finset.mem_sigma.mp hz).2).1
            have h2 := (Finset.mem_product.mp (Finset.mem_sigma.mp hz).2).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [pairingWidth_pairingDecompEquiv_symm, max_le_iff, residualSpan_le_iff_le_odd hBpos]
            dsimp only
            exact ⟨by have := (Finset.mem_filter.mp h1).2; omega,
              (Finset.mem_filter.mp h2).2⟩)
          (fun p _ ↦ by exact (pairingDecompEquiv n).symm_apply_apply p)
          (fun z hz ↦ by
            let x : Σ m : {m : ℕ // 2 * m ≤ n},
                Nat.Partition m ×
                  {δ : Nat.Partition (n - 2 * m) //
                    δ ∈ Nat.Partition.distincts (n - 2 * m)} :=
              ⟨⟨z.1, by
                  have := (Finset.mem_sigma.mp hz).1; rw [Finset.mem_range] at this; omega⟩,
               (z.2.1, ⟨z.2.2, by
                 have := (Finset.mem_product.mp (Finset.mem_sigma.mp hz).2).2
                 exact (Finset.mem_filter.mp this).1⟩)⟩
            have h : ∀ y, y = x →
                (⟨y.1.1, (y.2.1, y.2.2.1)⟩ :
                  Σ m : ℕ, Nat.Partition m × Nat.Partition (n - 2 * m)) = z := by
              rintro y rfl; rfl
            exact h _ ((pairingDecompEquiv n).apply_symm_apply x))
          (fun p _ ↦ by
            rw [← (pairingDecompEquiv n).symm_apply_apply p, pairingIndex_pairingDecompEquiv_symm,
              pow_add, Equiv.apply_symm_apply])
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only
      exact Finset.sum_product' _ _ fun π δ ↦
        x ^ Nat.Partition.largestPart π * x ^ pairingS δ
    have hP_exp : PowerSeries.expand 2 (by decide) P *
        TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X ^ 2) (PowerSeries.X ^ 2 : R⟦X⟧)
          (B / 2) = 1 := by
      have h1 := congrArg (PowerSeries.expand 2 (by decide)) (paired_bounded_gf x (B / 2))
      rw [map_mul, map_one, ← AlgHom.coe_toRingHom, TauCeti.map_qPochhammer] at h1
      simpa [PowerSeries.expand_C, PowerSeries.expand_X] using h1
    rw [hPQ, qPochhammer_even_odd_split x hBpos]
    calc PowerSeries.expand 2 (by decide) P * Q *
          (TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X ^ 2) (PowerSeries.X ^ 2 : R⟦X⟧)
              (B / 2) *
            TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X) (PowerSeries.X ^ 2 : R⟦X⟧)
              ((B - 1) / 2 + 1))
        = (PowerSeries.expand 2 (by decide) P *
            TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X ^ 2) (PowerSeries.X ^ 2 : R⟦X⟧)
              (B / 2)) *
          (Q * TauCeti.qPochhammer (PowerSeries.C x * PowerSeries.X) (PowerSeries.X ^ 2 : R⟦X⟧)
            ((B - 1) / 2 + 1)) := by ring
      _ = 1 * 1 := by rw [hP_exp, residual_span_gf x ((B - 1) / 2)]
      _ = 1 := one_mul 1

private lemma coeff_sum_X_pow_partition {n a : ℕ} (P : Nat.Partition n → Prop)
    [DecidablePred P] (f : Nat.Partition n → ℕ) :
    (∑ p ∈ Finset.univ.filter P, (Polynomial.X : Polynomial ℤ) ^ f p).coeff a =
      (#{p : Nat.Partition n | P p ∧ f p = a} : ℤ) := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  exact congrArg (Nat.cast : ℕ → ℤ) (congrArg Finset.card (Finset.ext fun p ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ ↦ eq_comm))

/-- For every `n a B : ℕ`, partitions of `n` with `pairingIndex p = a` and `pairingWidth p ≤ B`
are equinumerous with partitions of `n` having `a` parts each at most `B`. -/
theorem card_filter_pairingIndex_le_pairingWidth (n a B : ℕ) :
    #{p : Nat.Partition n | pairingIndex p = a ∧ pairingWidth p ≤ B} =
      #{p : Nat.Partition n | p.parts.card = a ∧ p.largestPart ≤ B} := by
  let q : (Polynomial ℤ)⟦X⟧ :=
    TauCeti.qPochhammer (PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X)
      PowerSeries.X B
  let F : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk fun k ↦
    ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition k ↦ pairingWidth p ≤ B),
      (Polynomial.X : Polynomial ℤ) ^ pairingIndex p
  let G : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk fun k ↦
    ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition k ↦ p.largestPart ≤ B),
      (Polynomial.X : Polynomial ℤ) ^ p.parts.card
  have hG_eq : G = PowerSeries.mk (fun k ↦ ∑ π ∈ Finset.univ.filter
      (fun π : Nat.Partition k ↦ π.parts.card ≤ B),
        (Polynomial.X : Polynomial ℤ) ^ π.largestPart) :=
    PowerSeries.ext fun k ↦ by
      dsimp only [G]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact Finset.sum_bij (fun (p : Nat.Partition k) _ ↦ p.conjugate)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Nat.Partition.card_conjugate_parts]; exact (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h ↦ by simpa using congrArg Nat.Partition.conjugate h)
        (fun π hπ ↦ ⟨π.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Nat.Partition.largestPart_conjugate]; exact (Finset.mem_filter.mp hπ).2⟩,
          Nat.Partition.conjugate_conjugate π⟩)
        (fun p _ ↦ by rw [Nat.Partition.largestPart_conjugate])
  have hu : IsUnit q := PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    dsimp only [q]; rw [TauCeti.qPochhammer_def, map_prod,
      Finset.prod_eq_one fun i _ ↦ by simp]; exact isUnit_one
  obtain ⟨u, hu_eq⟩ := hu
  have hFG : F = G := by
    have h1 := congrArg (· * (u⁻¹ : ((Polynomial ℤ)⟦X⟧)ˣ).val)
      (width_bounded_pairing_gf (Polynomial.X : Polynomial ℤ) B)
    have h2 := congrArg (· * (u⁻¹ : ((Polynomial ℤ)⟦X⟧)ˣ).val)
      (hG_eq ▸ paired_bounded_gf (Polynomial.X : Polynomial ℤ) B)
    change F * q * _ = _ at h1; change G * q * _ = _ at h2
    rw [← hu_eq, mul_assoc, Units.mul_inv, mul_one, one_mul] at h1 h2
    exact h1.trans h2.symm
  have hcoeff : ((F.coeff n).coeff a : ℤ) = ((G.coeff n).coeff a : ℤ) := by rw [hFG]
  dsimp only [F, G] at hcoeff
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    coeff_sum_X_pow_partition (fun p : Nat.Partition n ↦ pairingWidth p ≤ B) pairingIndex,
    coeff_sum_X_pow_partition (fun p : Nat.Partition n ↦ p.largestPart ≤ B)
      (·.parts.card)] at hcoeff
  have heq_nat : #{p : Nat.Partition n | pairingWidth p ≤ B ∧ pairingIndex p = a} =
      #{p : Nat.Partition n | p.largestPart ≤ B ∧ p.parts.card = a} := by exact_mod_cast hcoeff
  rw [show #{p : Nat.Partition n | pairingIndex p = a ∧ pairingWidth p ≤ B} =
      #{p : Nat.Partition n | pairingWidth p ≤ B ∧ pairingIndex p = a} from
      congrArg Finset.card (Finset.ext fun p ↦ by simp only [Finset.mem_filter]; tauto),
    show #{p : Nat.Partition n | p.parts.card = a ∧ p.largestPart ≤ B} =
      #{p : Nat.Partition n | p.largestPart ≤ B ∧ p.parts.card = a} from
      congrArg Finset.card (Finset.ext fun p ↦ by simp only [Finset.mem_filter]; tauto)]
  exact heq_nat

/-- **Pairing index-width theorem**: `N_{a,b}(n)` equals the number of partitions of `n` into `a`
parts with largest part `b`. -/
theorem card_filter_pairingIndex_pairingWidth (n a b : ℕ) :
    pairingCountN a b n = #{p : Nat.Partition n | p.parts.card = a ∧ p.largestPart = b} := by
  rw [pairingCountN_def]
  cases b with
  | zero =>
    by_cases hn : n = 0
    · subst hn; congr 1; ext p; simp
    · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [pairingWidth_eq_zero_iff, Nat.Partition.largestPart_eq_zero_iff]; simp [hn]
  | succ b =>
    have h1 := card_filter_pairingIndex_le_pairingWidth n a (b + 1)
    have h2 := card_filter_pairingIndex_le_pairingWidth n a b
    have hs1 : #{p : Nat.Partition n | pairingIndex p = a ∧ pairingWidth p ≤ b + 1} =
        #{p : Nat.Partition n | pairingIndex p = a ∧ pairingWidth p ≤ b} +
          #{p : Nat.Partition n | pairingIndex p = a ∧ pairingWidth p = b + 1} := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [Finset.mem_filter] at hp1 hp2; omega)]
      congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hs2 : #{p : Nat.Partition n | p.parts.card = a ∧ p.largestPart ≤ b + 1} =
        #{p : Nat.Partition n | p.parts.card = a ∧ p.largestPart ≤ b} +
          #{p : Nat.Partition n | p.parts.card = a ∧ p.largestPart = b + 1} := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [Finset.mem_filter] at hp1 hp2; omega)]
      congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    omega

/-- **Gaussian $q$-binomial generating function for `N_{a,b}(n)`**: for `1 ≤ a` and `1 ≤ b` over
any commutative ring `R`, `∑ n, N_{a,b}(n) q^n = q^(a + b - 1) * qBinom q (a + b - 2) (a - 1)`. -/
theorem pairing_width_gaussian_gf {R : Type*} [CommRing R] (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PowerSeries.mk (fun n ↦ (pairingCountN a b n : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (a + b - 1) *
        QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b - 2) (a - 1) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, card_filter_pairingIndex_pairingWidth]
  have hconj : #{p : Nat.Partition n | p.parts.card = a ∧ p.largestPart = b} =
      #{p : Nat.Partition n | p.parts.card = b ∧ p.largestPart = a} :=
    Finset.card_bij (fun (p : Nat.Partition n) _ ↦ p.conjugate)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Nat.Partition.card_conjugate_parts, Nat.Partition.largestPart_conjugate]
           exact (Finset.mem_filter.mp hp).2.symm⟩)
      (fun p₁ _ p₂ _ h ↦ by simpa using congrArg Nat.Partition.conjugate h)
      (fun π hπ ↦ ⟨π.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Nat.Partition.card_conjugate_parts, Nat.Partition.largestPart_conjugate]
           exact (Finset.mem_filter.mp hπ).2.symm⟩, Nat.Partition.conjugate_conjugate π⟩)
  rw [hconj]
  have h1 := card_filter_parts_card_eq_largestPart_le n a b ha hb
  have hs : #{p : Nat.Partition n | p.parts.card ≤ b ∧ p.largestPart = a} =
      #{p : Nat.Partition n | p.parts.card ≤ b - 1 ∧ p.largestPart = a} +
        #{p : Nat.Partition n | p.parts.card = b ∧ p.largestPart = a} := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [Finset.mem_filter] at hp1 hp2; omega)]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have heq_box : ∀ m : ℕ, (#{ν : YoungDiagram.BoxDiagram m a | ν.1.card + a = n} : R) =
      PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ a *
        QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + m) a) := fun m ↦ by
    have hqsym := QAnalogue.qBinom_sub_self (PowerSeries.X : R⟦X⟧) (Nat.le_add_left m a)
    rw [Nat.add_sub_cancel] at hqsym
    rw [hqsym, ← YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom (PowerSeries.X : R⟦X⟧) m a,
      Finset.mul_sum, map_sum, Finset.card_filter, Nat.cast_sum]
    refine Fintype.sum_congr _ _ fun ν ↦ ?_
    rw [← pow_add, add_comm a ν.1.card, PowerSeries.coeff_X_pow]
    by_cases hk : n = ν.1.card + a <;> simp [hk, Ne.symm]
  have hrec := QAnalogue.qBinom_succ_succ' (PowerSeries.X : R⟦X⟧) (a + b - 2) (a - 1)
  rw [show a + b - 2 + 1 = a + (b - 1) by omega, show a - 1 + 1 = a by omega,
    show a + b - 2 - (a - 1) = b - 1 by omega] at hrec
  rcases eq_or_lt_of_le hb with rfl | hb2
  · have he0 : Finset.univ.filter (fun p : Nat.Partition n ↦
        p.parts.card ≤ 1 - 1 ∧ p.largestPart = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p _ hp
      have hm0 : p.parts.card = 0 := by omega
      have hn0 : n = 0 := by rw [← p.parts_sum, Multiset.card_eq_zero.mp hm0, Multiset.sum_zero]
      subst hn0; simp at hp; omega
    rw [he0, Finset.card_empty, zero_add] at hs
    rw [← hs, h1, heq_box 0]
    rw [show (1 - 1 : ℕ) = 0 by simp] at hrec
    have hq0 := QAnalogue.qBinom_eq_zero_of_lt (PowerSeries.X : R⟦X⟧) (by omega : a + 1 - 2 < a)
    rw [hrec, hq0, pow_zero, one_mul, zero_add, show a + 1 - 1 = a by omega]
  · have h2 := card_filter_parts_card_eq_largestPart_le n a (b - 1) ha (by omega)
    have hcast : (#{p : Nat.Partition n | p.parts.card = b ∧ p.largestPart = a} : R) +
        (#{p : Nat.Partition n | p.parts.card ≤ b - 1 ∧ p.largestPart = a} : R) =
        (#{p : Nat.Partition n | p.parts.card ≤ b ∧ p.largestPart = a} : R) := by
      rw [← Nat.cast_add, add_comm, ← hs]
    have heq_sub : (#{p : Nat.Partition n | p.parts.card = b ∧ p.largestPart = a} : R) =
        (#{p : Nat.Partition n | p.parts.card ≤ b ∧ p.largestPart = a} : R) -
          (#{p : Nat.Partition n | p.parts.card ≤ b - 1 ∧ p.largestPart = a} : R) :=
      eq_sub_of_add_eq hcast
    rw [heq_sub, h1, h2, heq_box (b - 1), heq_box (b - 1 - 1),
      show a + (b - 1 - 1) = a + b - 2 by omega, hrec, ← map_sub,
      show (PowerSeries.X : R⟦X⟧) ^ a * _ - (PowerSeries.X : R⟦X⟧) ^ a * _ =
        (PowerSeries.X : R⟦X⟧) ^ (a + b - 1) *
          QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) (a + b - 2) (a - 1) by
        rw [show a + b - 1 = a + (b - 1) by omega, pow_add]; ring]

end Papers.arxiv_2608_22291
