module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Ian M. Wanless,
   "Avoiding a partial Latin square with an isotope of a given Latin square",
   arXiv:2610.20008 (v1), https://arxiv.org/abs/2610.20008v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Avoidance

/-!
# Concluding Remarks: Small-Order Obstructions, Isotope-Avoidance Conjectures, and Cuboid Layers

Formalization under standard Lean axioms of Section 4 (*Concluding remarks*, lines 287–317) of
Stijn Cambie and Ian M. Wanless, *Avoiding a partial Latin square with an isotope of a given Latin
square* (`main_CW.tex`, `arXiv:2610.20008v1`):

1. **Order-$3$ unavoidable partial Latin square (`orderThreeUnavoidablePartial`)**:
   the $7$-cell $3 \times 3$ partial Latin square on `Fin 3` (`0`-indexed counterpart of
   $\bigl[\begin{smallmatrix} 1 & 2 & \cdot \\ 2 & 1 & 3 \\ \cdot & 3 & 1 \end{smallmatrix}\bigr]$)
   is avoided by *no* Latin square of order $3$, demonstrating that the large-order hypothesis in
   Theorem 1 (`\label{thm:main}`) cannot be omitted.
2. **Principal isotope avoidance conjecture (`CambieWanlessPrincipalIsotopeConjecture`,
   Conjecture 4, `\label{cj:alln}`)**:
   sharpness of `1 < n` at `n = 1`, cyclic-row self-avoidance (`L' = L`), principal-isotope class
   self-avoidance, complete proof for all $1 < n \le 3$, and sufficiency of testing strictly
   ordered pairs `a < b` in any complete list of principal isotopism class representatives.
3. **Bounded forbidden-list principal isotope conjecture
   (`CambieWanlessSparseListIsotopeConjecture`, Conjecture 5, `\label{cj:genACM}`)**:
   unconditional $t = 0$ base case, conditional $(t + 1)$-layer Latin cuboid stacking with freely
   chosen isotopism classes, and the $3$-cell / $1$-singleton restricted-completion obstruction in
   the isotopism class of the elementary abelian $2$-group of order $n = 2^k$ ($k \ge 1$).

## Main declarations

- `orderThreeUnavoidablePartial`, `isPartialLatinSquare_orderThreeUnavoidablePartial`,
  `card_filled_orderThreeUnavoidablePartial`,
  `not_exists_latinSquare_avoidsPartial_orderThreeUnavoidablePartial`,
  `not_exists_perm_row_sym_avoids_orderThreeUnavoidablePartial_of_latinSquare`,
  `not_exists_perm_row_sym_avoids_orderThreeUnavoidablePartial`
- `not_exists_principalIsotope_avoids_fin_one`, `exists_cyclic_row_perm_avoids_self`,
  `exists_principalIsotope_avoids_of_principallyIsotopic`,
  `cambieWanlessPrincipalIsotope_of_le_three`,
  `LatinSquare.exists_principalIsotope_avoids_comm`,
  `LatinSquare.PrincipallyIsotopic.exists_principalIsotope_avoids_iff`,
  `forall_exists_principalIsotope_avoids_iff_lt_of_representatives`
- `exists_principalIsotope_avoidsArray_of_isBoundedForbiddenArray_zero`,
  `CambieWanlessSparseListIsotopeConjecture.exists_cuboid_layers_in_isotopism_classes`,
  `card_filled_elemAbelianTwoObstructionPartialFin`,
  `existsUnique_nonempty_elemAbelianTwoObstructionArrayFin`,
  `exists_three_cell_obstruction_elemAbelianTwoFin`

## Source correspondence

Section 4 (*Concluding remarks*, `main_CW.tex`, lines 287–317):
- Order-$3$ unavoidable partial Latin square (`lines 289–298`):
  `orderThreeUnavoidablePartial`, `isPartialLatinSquare_orderThreeUnavoidablePartial`,
  `card_filled_orderThreeUnavoidablePartial`,
  `not_exists_latinSquare_avoidsPartial_orderThreeUnavoidablePartial`,
  `not_exists_perm_row_sym_avoids_orderThreeUnavoidablePartial_of_latinSquare`,
  `not_exists_perm_row_sym_avoids_orderThreeUnavoidablePartial`.
- Conjecture 4 (`\label{cj:alln}`, `lines 300–305`):
  `CambieWanlessPrincipalIsotopeConjecture`, `not_exists_principalIsotope_avoids_fin_one`,
  `exists_cyclic_row_perm_avoids_self`,
  `exists_principalIsotope_avoids_of_principallyIsotopic`,
  `cambieWanlessPrincipalIsotope_of_le_three`,
  `LatinSquare.exists_principalIsotope_avoids_comm`,
  `LatinSquare.PrincipallyIsotopic.exists_principalIsotope_avoids_iff`,
  `forall_exists_principalIsotope_avoids_iff_lt_of_representatives`.
- Conjecture 5 (`\label{cj:genACM}`, cuboid layers, and elementary abelian $2$-group obstruction,
  `lines 306–317`):
  `CambieWanlessSparseListIsotopeConjecture`,
  `exists_principalIsotope_avoidsArray_of_isBoundedForbiddenArray_zero`,
  `CambieWanlessSparseListIsotopeConjecture.exists_cuboid_layers_in_isotopism_classes`,
  `card_filled_elemAbelianTwoObstructionPartialFin`,
  `existsUnique_nonempty_elemAbelianTwoObstructionArrayFin`,
  `exists_three_cell_obstruction_elemAbelianTwoFin`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2610_20008

/-! ### Order-$3$ unavoidable partial Latin square (`lines 289–298`) -/

section OrderThreeObstruction

/-- The $7$-cell $3 \times 3$ partial Latin square on `Fin 3` (`0`-indexed counterpart of
$\bigl[\begin{smallmatrix} 1 & 2 & \cdot \\ 2 & 1 & 3 \\ \cdot & 3 & 1 \end{smallmatrix}\bigr]$),
which is avoided by no Latin square of order $3$. -/
def orderThreeUnavoidablePartial (r c : Fin 3) : Option (Fin 3) :=
  match r.1, c.1 with
  | 0, 0 => some 0
  | 0, 1 => some 1
  | 1, 0 => some 1
  | 1, 1 => some 0
  | 1, 2 => some 2
  | 2, 1 => some 2
  | 2, 2 => some 0
  | _, _ => none

/-- Definitional unfolding of `orderThreeUnavoidablePartial`. -/
lemma orderThreeUnavoidablePartial_def (r c : Fin 3) :
    orderThreeUnavoidablePartial r c =
      match r.1, c.1 with
      | 0, 0 => some 0
      | 0, 1 => some 1
      | 1, 0 => some 1
      | 1, 1 => some 0
      | 1, 2 => some 2
      | 2, 1 => some 2
      | 2, 2 => some 0
      | _, _ => none := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_zero_zero :
    orderThreeUnavoidablePartial 0 0 = some 0 := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_zero_one :
    orderThreeUnavoidablePartial 0 1 = some 1 := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_zero_two :
    orderThreeUnavoidablePartial 0 2 = none := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_one_zero :
    orderThreeUnavoidablePartial 1 0 = some 1 := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_one_one :
    orderThreeUnavoidablePartial 1 1 = some 0 := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_one_two :
    orderThreeUnavoidablePartial 1 2 = some 2 := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_two_zero :
    orderThreeUnavoidablePartial 2 0 = none := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_two_one :
    orderThreeUnavoidablePartial 2 1 = some 2 := rfl

@[simp, grind =] lemma orderThreeUnavoidablePartial_two_two :
    orderThreeUnavoidablePartial 2 2 = some 0 := rfl

/-- `orderThreeUnavoidablePartial` is a valid partial Latin square on `Fin 3`. -/
theorem isPartialLatinSquare_orderThreeUnavoidablePartial :
    IsPartialLatinSquare orderThreeUnavoidablePartial := by
  rw [isPartialLatinSquare_iff]
  decide

/-- `orderThreeUnavoidablePartial` has exactly `7` filled cells. -/
theorem card_filled_orderThreeUnavoidablePartial :
    #{rc : Fin 3 × Fin 3 | (orderThreeUnavoidablePartial rc.1 rc.2).isSome} = 7 := by
  decide

private lemma finThree_eq_zero {x : Fin 3} (h1 : x ≠ 1) (h2 : x ≠ 2) : x = 0 :=
  Fin.ext <| by
    have := x.2
    have : x.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    have : x.1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
    omega

private lemma finThree_eq_one {x : Fin 3} (h0 : x ≠ 0) (h2 : x ≠ 2) : x = 1 :=
  Fin.ext <| by
    have := x.2
    have : x.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have : x.1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
    omega

private lemma finThree_eq_two {x : Fin 3} (h0 : x ≠ 0) (h1 : x ≠ 1) : x = 2 :=
  Fin.ext <| by
    have := x.2
    have : x.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have : x.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    omega

private lemma finThree_eq_zero_or_one {x : Fin 3} (h2 : x ≠ 2) : x = 0 ∨ x = 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  · exact Or.inr (finThree_eq_one h0 h2)

/-- No Latin square of order `3` avoids `orderThreeUnavoidablePartial` (by Row-`1` case
analysis). -/
theorem not_exists_latinSquare_avoidsPartial_orderThreeUnavoidablePartial :
    ¬ ∃ L : LatinSquare (Fin 3), L.AvoidsPartial orderThreeUnavoidablePartial := by
  rintro ⟨L, hAv⟩
  rw [LatinSquare.avoidsPartial_iff] at hAv
  have h00 : L 0 0 ≠ 0 := hAv 0 0 0 rfl
  have h01 : L 0 1 ≠ 1 := hAv 0 1 1 rfl
  have h10 : L 1 0 ≠ 1 := hAv 1 0 1 rfl
  have h11 : L 1 1 ≠ 0 := hAv 1 1 0 rfl
  have h12 : L 1 2 ≠ 2 := hAv 1 2 2 rfl
  have h21 : L 2 1 ≠ 2 := hAv 2 1 2 rfl
  have h22 : L 2 2 ≠ 0 := hAv 2 2 0 rfl
  rcases finThree_eq_zero_or_one h12 with h12_0 | h12_1
  · -- Case 1: `L 1 2 = 0`, forcing Row `1` to be `(2, 1, 0)`.
    have h10_eq : L 1 0 = 2 := finThree_eq_two
      (fun h ↦ absurd (L.row_injective 1 (h.trans h12_0.symm)) (by decide)) h10
    have h11_eq : L 1 1 = 1 := finThree_eq_one
      h11 (fun h ↦ absurd (L.row_injective 1 (h.trans h10_eq.symm)) (by decide))
    have h21_eq : L 2 1 = 0 := finThree_eq_zero
      (fun h ↦ absurd (L.col_injective 1 (h.trans h11_eq.symm)) (by decide)) h21
    have h01_eq : L 0 1 = 2 := finThree_eq_two
      (fun h ↦ absurd (L.col_injective 1 (h.trans h21_eq.symm)) (by decide)) h01
    have h00_eq : L 0 0 = 1 := finThree_eq_one
      h00 (fun h ↦ absurd (L.row_injective 0 (h.trans h01_eq.symm)) (by decide))
    have h02_eq : L 0 2 = 0 := finThree_eq_zero
      (fun h ↦ absurd (L.row_injective 0 (h.trans h00_eq.symm)) (by decide))
      (fun h ↦ absurd (L.row_injective 0 (h.trans h01_eq.symm)) (by decide))
    exact absurd (L.col_injective 2 (h02_eq.trans h12_0.symm)) (by decide)
  · -- Case 2: `L 1 2 = 1`, forcing Row `1` to be `(0, 2, 1)`.
    have h11_eq : L 1 1 = 2 := finThree_eq_two
      h11 (fun h ↦ absurd (L.row_injective 1 (h.trans h12_1.symm)) (by decide))
    have h10_eq : L 1 0 = 0 := finThree_eq_zero
      (fun h ↦ absurd (L.row_injective 1 (h.trans h12_1.symm)) (by decide))
      (fun h ↦ absurd (L.row_injective 1 (h.trans h11_eq.symm)) (by decide))
    have h01_eq : L 0 1 = 0 := finThree_eq_zero
      h01 (fun h ↦ absurd (L.col_injective 1 (h.trans h11_eq.symm)) (by decide))
    have h21_eq : L 2 1 = 1 := finThree_eq_one
      (fun h ↦ absurd (L.col_injective 1 (h.trans h01_eq.symm)) (by decide)) h21
    have h22_eq : L 2 2 = 2 := finThree_eq_two
      h22 (fun h ↦ absurd (L.row_injective 2 (h.trans h21_eq.symm)) (by decide))
    have h20_eq : L 2 0 = 0 := finThree_eq_zero
      (fun h ↦ absurd (L.row_injective 2 (h.trans h21_eq.symm)) (by decide))
      (fun h ↦ absurd (L.row_injective 2 (h.trans h22_eq.symm)) (by decide))
    exact absurd (L.col_injective 0 (h10_eq.trans h20_eq.symm)) (by decide)

/-- For *every* Latin square `L` of order `3`, no row permutation `π` and symbol permutation `σ`
make `(i, j) ↦ σ (L (π i) j)` avoid `orderThreeUnavoidablePartial`. -/
theorem not_exists_perm_row_sym_avoids_orderThreeUnavoidablePartial_of_latinSquare
    (L : LatinSquare (Fin 3)) :
    ¬ ∃ π σ : Equiv.Perm (Fin 3),
      ∀ i j s, orderThreeUnavoidablePartial i j = some s → σ (L (π i) j) ≠ s :=
  fun ⟨π, σ, hAv⟩ ↦ not_exists_latinSquare_avoidsPartial_orderThreeUnavoidablePartial
    ⟨L.isotopicMap π⁻¹ 1 σ, LatinSquare.avoidsPartial_iff.mpr fun i j s hp ↦ hAv i j s hp⟩

/-- Sharpness of the large-order threshold in Theorem 1 at `n = 3`: there exist a partial Latin
square `P` and a Latin square `L` of order `3` admitting no row permutation `π` and symbol
permutation `σ` with `σ (L (π i) j) ≠ s` on all filled cells `P i j = some s`. -/
theorem not_exists_perm_row_sym_avoids_orderThreeUnavoidablePartial :
    ∃ P : Fin 3 → Fin 3 → Option (Fin 3), IsPartialLatinSquare P ∧
      ∃ L : LatinSquare (Fin 3),
        ¬ ∃ π σ : Equiv.Perm (Fin 3), ∀ i j s, P i j = some s → σ (L (π i) j) ≠ s :=
  ⟨orderThreeUnavoidablePartial, isPartialLatinSquare_orderThreeUnavoidablePartial,
    LatinSquare.add (Fin 3),
    not_exists_perm_row_sym_avoids_orderThreeUnavoidablePartial_of_latinSquare _⟩

end OrderThreeObstruction

/-! ### Conjecture 4 and upper-triangular representative reduction (`lines 300–305`) -/

section PrincipalIsotopeConjectureCases

/-- Sharpness of the hypothesis `1 < n` in `CambieWanlessPrincipalIsotopeConjecture`: at `n = 1`,
no principal isotope of `L'` avoids `L`. -/
theorem not_exists_principalIsotope_avoids_fin_one (L L' : LatinSquare (Fin 1)) :
    ¬ ∃ π τ : Equiv.Perm (Fin 1), (L'.principalIsotope π τ).Avoids L := by
  rintro ⟨π, τ, hAv⟩
  exact LatinSquare.avoids_iff.mp hAv 0 0 (Subsingleton.elim _ _)

/-- Self-avoidance case `L' = L` of `CambieWanlessPrincipalIsotopeConjecture`: for every `n > 1`
and `L : LatinSquare (Fin n)`, some cyclic permutation `π` on the rows makes
`L.principalIsotope π 1` avoid `L`. -/
theorem exists_cyclic_row_perm_avoids_self {n : ℕ} (hn : 1 < n) (L : LatinSquare (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), π.IsCycle ∧ (L.principalIsotope π 1).Avoids L :=
  L.exists_isCycle_avoids_principalIsotope hn

/-- Principal-isotope case of `CambieWanlessPrincipalIsotopeConjecture`: when `1 < n` and `L'` is a
principal isotope of `L` (`L.PrincipallyIsotopic L'`), some principal isotope of `L'` avoids `L`. -/
theorem exists_principalIsotope_avoids_of_principallyIsotopic {n : ℕ} (hn : 1 < n)
    {L L' : LatinSquare (Fin n)} (h : L.PrincipallyIsotopic L') :
    ∃ π τ : Equiv.Perm (Fin n), (L'.principalIsotope π τ).Avoids L :=
  h.exists_principalIsotope_avoids hn

/-- Complete proof of `CambieWanlessPrincipalIsotopeConjecture` for all orders `1 < n ≤ 3`,
contrasting Latin squares with partial Latin squares at `n = 3`. -/
theorem cambieWanlessPrincipalIsotope_of_le_three {n : ℕ} (h1 : 1 < n) (h3 : n ≤ 3)
    (L L' : LatinSquare (Fin n)) :
    ∃ π τ : Equiv.Perm (Fin n), (L'.principalIsotope π τ).Avoids L :=
  LatinSquare.exists_principalIsotope_avoids_of_le_three h1 h3 L L'

namespace LatinSquare

private lemma exists_principalIsotope_avoids_symm {α : Type*} {L L' : LatinSquare α}
    (h : ∃ π τ : Equiv.Perm α, (L'.principalIsotope π τ).Avoids L) :
    ∃ π τ : Equiv.Perm α, (L.principalIsotope π τ).Avoids L' := by
  rcases h with ⟨π, τ, hAv⟩
  refine ⟨π⁻¹, τ⁻¹, _root_.LatinSquare.avoids_iff.mpr fun r c heq ↦ ?_⟩
  have hne := _root_.LatinSquare.avoids_iff.mp hAv (π.symm r) (τ.symm c)
  rw [_root_.LatinSquare.principalIsotope_apply, π.apply_symm_apply, τ.apply_symm_apply] at hne
  exact hne heq.symm

/-- Existence of an avoiding principal isotope is symmetric in `(L, L')` via `(π⁻¹, τ⁻¹)`. -/
theorem exists_principalIsotope_avoids_comm {α : Type*} {L L' : LatinSquare α} :
    (∃ π τ : Equiv.Perm α, (L'.principalIsotope π τ).Avoids L) ↔
      ∃ π τ : Equiv.Perm α, (L.principalIsotope π τ).Avoids L' :=
  ⟨exists_principalIsotope_avoids_symm, exists_principalIsotope_avoids_symm⟩

private lemma exists_principalIsotope_avoids_congr_right {α : Type*} {L L₁' L₂' : LatinSquare α}
    (h : L₁'.PrincipallyIsotopic L₂') :
    (∃ π τ : Equiv.Perm α, (L₁'.principalIsotope π τ).Avoids L) ↔
      ∃ π τ : Equiv.Perm α, (L₂'.principalIsotope π τ).Avoids L := by
  rcases _root_.LatinSquare.principallyIsotopic_iff_exists_principalIsotope.mp h with
    ⟨π₀, τ₀, rfl⟩
  refine ⟨fun ⟨π, τ, hAv⟩ ↦ ⟨π₀⁻¹ * π, τ₀⁻¹ * τ, ?_⟩,
    fun ⟨π, τ, hAv⟩ ↦ ⟨π₀ * π, τ₀ * τ, ?_⟩⟩
  · rwa [_root_.LatinSquare.principalIsotope_comp, mul_inv_cancel_left, mul_inv_cancel_left]
  · rwa [← _root_.LatinSquare.principalIsotope_comp]

/-- Existence of an avoiding principal isotope depends only on the principal isotopy classes of
both `L₁` and `L₁'`. -/
theorem PrincipallyIsotopic.exists_principalIsotope_avoids_iff {α : Type*}
    {L₁ L₂ L₁' L₂' : LatinSquare α}
    (hL : L₁.PrincipallyIsotopic L₂) (hL' : L₁'.PrincipallyIsotopic L₂') :
    (∃ π τ : Equiv.Perm α, (L₁'.principalIsotope π τ).Avoids L₁) ↔
      ∃ π τ : Equiv.Perm α, (L₂'.principalIsotope π τ).Avoids L₂ :=
  (exists_principalIsotope_avoids_congr_right hL').trans <|
    exists_principalIsotope_avoids_comm.trans <|
      (exists_principalIsotope_avoids_congr_right hL).trans exists_principalIsotope_avoids_comm

end LatinSquare

/-- Representative-list reduction for Conjecture 4: for any `n > 1` and any list
`R : Fin m → LatinSquare (Fin n)` containing a representative of every principal isotopism class on
`Fin n`, every ordered pair `(L, L')` of Latin squares of order `n` admits an avoiding principal
isotope if and only if `(R a, R b)` admits an avoiding principal isotope whenever `a < b`. -/
theorem forall_exists_principalIsotope_avoids_iff_lt_of_representatives
    {n m : ℕ} (hn : 1 < n) (R : Fin m → LatinSquare (Fin n))
    (hR : ∀ L : LatinSquare (Fin n), ∃ a : Fin m, L.PrincipallyIsotopic (R a)) :
    (∀ L L' : LatinSquare (Fin n),
      ∃ π τ : Equiv.Perm (Fin n), (L'.principalIsotope π τ).Avoids L) ↔
    ∀ a b : Fin m, a < b →
      ∃ π τ : Equiv.Perm (Fin n), ((R b).principalIsotope π τ).Avoids (R a) := by
  refine ⟨fun hall a b _ ↦ hall (R a) (R b), fun hlt L L' ↦ ?_⟩
  obtain ⟨a, ha⟩ := hR L
  obtain ⟨b, hb⟩ := hR L'
  rw [LatinSquare.PrincipallyIsotopic.exists_principalIsotope_avoids_iff ha hb]
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt a b hab
  · obtain ⟨π, _, hAv⟩ := exists_cyclic_row_perm_avoids_self hn (R a)
    exact ⟨π, 1, hAv⟩
  · exact LatinSquare.exists_principalIsotope_avoids_comm.mp (hlt b a hba)

end PrincipalIsotopeConjectureCases

/-! ### Conjecture 5, cuboid stacking, and $2$-group obstruction (`lines 306–317`) -/

section SparseListConjectureAndObstruction

/-- Unconditional `t = 0` base case of `CambieWanlessSparseListIsotopeConjecture`: for every
`n : ℕ`, every `L : LatinSquare (Fin n)`, and every `0`-bounded forbidden-symbol array `A`, `L`
itself (`L.principalIsotope 1 1`) avoids `A`. -/
theorem exists_principalIsotope_avoidsArray_of_isBoundedForbiddenArray_zero
    {n : ℕ} (L : LatinSquare (Fin n)) {A : Fin n → Fin n → Finset (Fin n)}
    (hA : IsBoundedForbiddenArray 0 A) :
    ∃ π τ : Equiv.Perm (Fin n), (L.principalIsotope π τ).AvoidsArray A := by
  refine ⟨1, 1, _root_.LatinSquare.avoidsArray_iff.mpr fun r c hm ↦ ?_⟩
  have hcard0 : #(A r c) = 0 := Nat.eq_zero_of_le_zero ((isBoundedForbiddenArray_iff.mp hA).1 r c)
  exact Finset.notMem_empty _ (Finset.card_eq_zero.mp hcard0 ▸ hm)

/-- Layer-by-layer Latin cuboid consequence of `CambieWanlessSparseListIsotopeConjecture`:
assuming Conjecture 5, for every `t : ℕ` and all sufficiently large orders `n`, given any `t + 1`
prescribed Latin squares `C : Fin (t + 1) → LatinSquare (Fin n)`, there exist pairwise avoiding
layers `F : Fin (t + 1) → LatinSquare (Fin n)` with `F m` principally isotopic (and hence isotopic)
to `C m` for every `m`. -/
theorem CambieWanlessSparseListIsotopeConjecture.exists_cuboid_layers_in_isotopism_classes
    (h : CambieWanlessSparseListIsotopeConjecture) (t : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Fin (t + 1) → LatinSquare (Fin n),
      ∃ F : Fin (t + 1) → LatinSquare (Fin n),
        (∀ m, (C m).PrincipallyIsotopic (F m)) ∧
        (∀ m, (C m).Isotopic (F m)) ∧
        Pairwise fun m₁ m₂ ↦ (F m₁).Avoids (F m₂) := by
  obtain ⟨N, hN⟩ := h.exists_layers_principallyIsotopic t
  exact ⟨N, fun n hn C ↦ let ⟨F, hP, hPair⟩ := hN n hn C
    ⟨F, hP, fun m ↦ (hP m).isotopic, hPair⟩⟩

private lemma elemAbelianTwoObstructionPartialFin_apply_eq (k : ℕ) (r c : Fin (2 ^ k)) :
    elemAbelianTwoObstructionPartialFin k r c =
      (elemAbelianTwoObstructionPartial k
        ((elemAbelianTwoEquivFin k).symm r) ((elemAbelianTwoEquivFin k).symm c)).map
          (elemAbelianTwoEquivFin k) := rfl

private lemma elemAbelianTwoObstructionArrayFin_apply_eq (k : ℕ) (r c : Fin (2 ^ k)) :
    elemAbelianTwoObstructionArrayFin k r c =
      (elemAbelianTwoObstructionArray k
        ((elemAbelianTwoEquivFin k).symm r) ((elemAbelianTwoEquivFin k).symm c)).map
          (elemAbelianTwoEquivFin k).toEmbedding := rfl

private lemma allOnes_ne_zero_zmodTwo {k : ℕ} (hk : 1 ≤ k) :
    (fun _ : Fin k ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ by
  have h0 : (1 : ZMod 2) = 0 := congrFun h ⟨0, hk⟩
  exact absurd h0 (by decide)

/-- For `1 ≤ k`, `elemAbelianTwoObstructionPartialFin k` has exactly `3` filled cells on
`Fin (2 ^ k) × Fin (2 ^ k)`. -/
theorem card_filled_elemAbelianTwoObstructionPartialFin {k : ℕ} (hk : 1 ≤ k) :
    #{rc : Fin (2 ^ k) × Fin (2 ^ k) |
      (elemAbelianTwoObstructionPartialFin k rc.1 rc.2).isSome} = 3 := by
  let e := elemAbelianTwoEquivFin k
  let u : Fin k → ZMod 2 := fun _ ↦ 1
  have hu : u ≠ 0 := allOnes_ne_zero_zmodTwo hk
  have hset : ({rc : Fin (2 ^ k) × Fin (2 ^ k) |
      (elemAbelianTwoObstructionPartialFin k rc.1 rc.2).isSome} :
        Finset (Fin (2 ^ k) × Fin (2 ^ k))) =
      {(e 0, e 0), (e u, e u), (e 0, e u)} := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      elemAbelianTwoObstructionPartialFin_apply_eq, Option.isSome_map,
      elemAbelianTwoObstructionPartial_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    change (if e.symm r = 0 ∧ e.symm c = 0 then some (0 : Fin k → ZMod 2)
      else if e.symm r = u ∧ e.symm c = u then some 0
      else if e.symm r = 0 ∧ e.symm c = u then some u else none).isSome = true ↔ _
    have hr0 : e.symm r = 0 ↔ r = e 0 := e.symm_apply_eq
    have hc0 : e.symm c = 0 ↔ c = e 0 := e.symm_apply_eq
    have hru : e.symm r = u ↔ r = e u := e.symm_apply_eq
    have hcu : e.symm c = u ↔ c = e u := e.symm_apply_eq
    split_ifs with ha hb hc
    · simp [hr0.mp ha.1, hc0.mp ha.2]
    · simp [hru.mp hb.1, hcu.mp hb.2]
    · simp [hr0.mp hc.1, hcu.mp hc.2]
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ha ⟨hr0.mpr rfl, hc0.mpr rfl⟩
      · exact hb ⟨hru.mpr rfl, hcu.mpr rfl⟩
      · exact hc ⟨hr0.mpr rfl, hcu.mpr rfl⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hu]
  · simp [hu.symm]

/-- `elemAbelianTwoObstructionArrayFin k` has a unique nonempty cell on `Fin (2 ^ k) × Fin (2 ^ k)`,
and that cell is a singleton. -/
theorem existsUnique_nonempty_elemAbelianTwoObstructionArrayFin (k : ℕ) :
    (∃! rc : Fin (2 ^ k) × Fin (2 ^ k), elemAbelianTwoObstructionArrayFin k rc.1 rc.2 ≠ ∅) ∧
      ∀ rc : Fin (2 ^ k) × Fin (2 ^ k),
        elemAbelianTwoObstructionArrayFin k rc.1 rc.2 ≠ ∅ →
          #(elemAbelianTwoObstructionArrayFin k rc.1 rc.2) = 1 := by
  let e := elemAbelianTwoEquivFin k
  let u : Fin k → ZMod 2 := fun _ ↦ 1
  have hcell : ∀ r c : Fin (2 ^ k),
      elemAbelianTwoObstructionArrayFin k r c = if r = e u ∧ c = e 0 then {e u} else ∅ := by
    intro r c
    rw [elemAbelianTwoObstructionArrayFin_apply_eq, elemAbelianTwoObstructionArray_def]
    change (if e.symm r = u ∧ e.symm c = 0 then ({u} : Finset _) else ∅).map e.toEmbedding = _
    split_ifs with h1 h2 h2
    · simp
    · exact (h2 ⟨e.symm_apply_eq.mp h1.1, e.symm_apply_eq.mp h1.2⟩).elim
    · exact (h1 ⟨e.symm_apply_eq.mpr h2.1, e.symm_apply_eq.mpr h2.2⟩).elim
    · simp
  refine ⟨⟨(e u, e 0), ?_, fun ⟨r, c⟩ hne ↦ ?_⟩, fun ⟨r, c⟩ hne ↦ ?_⟩
  · dsimp only; rw [hcell]; simp
  · dsimp only at hne; rw [hcell] at hne
    split_ifs at hne with hrc
    exacts [Prod.ext hrc.1 hrc.2, (hne rfl).elim]
  · dsimp only at hne ⊢; rw [hcell] at hne ⊢
    split_ifs at hne ⊢
    exacts [Finset.card_singleton _, (hne rfl).elim]

/-- Elementary abelian $2$-group isotopy-class obstruction (`main_CW.tex`, lines 315–317): for every
`k ≥ 1`, there exist a partial Latin square `P` of order `2 ^ k` with exactly `3` filled cells and
a compatible `1`-bounded forbidden-symbol array `A` of order `2 ^ k` with a unique nonempty cell (of
size `1`) such that no completion of `P` avoiding `A` lies in the isotopism class of the elementary
abelian $2$-group table `elemAbelianTwoSquareFin k`. -/
theorem exists_three_cell_obstruction_elemAbelianTwoFin {k : ℕ} (hk : 1 ≤ k) :
    ∃ (P : Fin (2 ^ k) → Fin (2 ^ k) → Option (Fin (2 ^ k)))
      (A : Fin (2 ^ k) → Fin (2 ^ k) → Finset (Fin (2 ^ k))),
      IsPartialLatinSquare P ∧
      #{rc : Fin (2 ^ k) × Fin (2 ^ k) | (P rc.1 rc.2).isSome} = 3 ∧
      IsBoundedForbiddenArray 1 A ∧
      (∃! rc : Fin (2 ^ k) × Fin (2 ^ k), A rc.1 rc.2 ≠ ∅) ∧
      (∀ rc : Fin (2 ^ k) × Fin (2 ^ k), A rc.1 rc.2 ≠ ∅ → #(A rc.1 rc.2) = 1) ∧
      IsCompatiblePartialArray P A ∧
      ¬ ∃ L' : LatinSquare (Fin (2 ^ k)),
        (elemAbelianTwoSquareFin k).Isotopic L' ∧
        PartialExtends P L' ∧
        L'.AvoidsArray A := by
  obtain ⟨huniq, hcard1⟩ := existsUnique_nonempty_elemAbelianTwoObstructionArrayFin k
  exact ⟨elemAbelianTwoObstructionPartialFin k, elemAbelianTwoObstructionArrayFin k,
    isPartialLatinSquare_elemAbelianTwoObstructionPartialFin hk,
    card_filled_elemAbelianTwoObstructionPartialFin hk,
    isBoundedForbiddenArray_elemAbelianTwoObstructionArrayFin k,
    huniq, hcard1,
    isCompatiblePartialArray_elemAbelianTwoObstructionFin hk,
    not_exists_isotopic_finTwoPow_extends_and_avoidsArray hk⟩

end SparseListConjectureAndObstruction

end Papers.arxiv_2610_20008
