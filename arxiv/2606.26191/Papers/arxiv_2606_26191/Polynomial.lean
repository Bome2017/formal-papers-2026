module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On Boolean polynomials and
   the Union-Closed Conjecture", arXiv:2606.26191, https://arxiv.org/abs/2606.26191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2606_26191.Conjecture

/-!
# The Boolean Polynomial $\mathrm{ICC}_{m,n}(X)$ (`arXiv:2606.26191`, Section 2)

This module formalizes Section 2 of Mario DeFranco, *On Boolean polynomials and the Union-Closed
Conjecture* (`arXiv:2606.26191`):

- The Boolean algebra `BoolPolyAlg σ := CommRingCat.Booleanization (MvPolynomial σ (ZMod 2))`,
  generators `boolPolyVar`, and specialization homomorphisms `evalSpec S : BoolPolyAlg σ →+* ZMod 2`
  together with the bijection `specEquivSets` identifying `Fin m × Fin n → ZMod 2` with
  `Fin m → Finset (Fin n)`.
- The Boolean polynomials `pairwiseDistinct`, `distinct`, `member`, `interVec` (`u ∩ v`),
  `intersectionClosed`, `HalfMatching m`, `matchingTerm` (`H_{M,j}`), `halfMembership`, and
  `iccPoly` (`ICC_{m,n}(X)`), defined over any `[BooleanRing R]` so that evaluation at `boolVarMat`
  and specialization via `evalSpec S` share the same formulas and `RingHom` functoriality.
- Exact equivalence characterizations of `pairwiseDistinct`, `distinct`, `member`,
  `intersectionClosed`, `matchingTerm`, and `halfMembership` on specializations in `ZMod 2`.
- The main theorem `icc_iff_iccPoly_eq_zero`: for `m, n : ℕ`, `ICC m n` holds if and only if
  `iccPoly (boolVarMat m n) = 0` in `BoolPolyAlg (Fin m × Fin n)`.
- Concrete realizations of `HalfMatching` on `Fin 2` and `Fin 3`, together with the polynomial
  vanishing checks `iccPoly_fin_two_eq_zero` and `iccPoly_fin_three_two_eq_zero`.

## Main declarations

* `Papers.arxiv_2606_26191.BoolPolyAlg`, `Papers.arxiv_2606_26191.boolPolyVar`,
  `Papers.arxiv_2606_26191.boolVarMat`, `Papers.arxiv_2606_26191.evalSpec`,
  `Papers.arxiv_2606_26191.specEquivSets`
* `Papers.arxiv_2606_26191.pairwiseDistinct`, `Papers.arxiv_2606_26191.distinct`,
  `Papers.arxiv_2606_26191.member`, `Papers.arxiv_2606_26191.interVec`,
  `Papers.arxiv_2606_26191.intersectionClosed`
* `Papers.arxiv_2606_26191.IsHalfMatching`, `Papers.arxiv_2606_26191.HalfMatching`,
  `Papers.arxiv_2606_26191.matchingTerm`, `Papers.arxiv_2606_26191.halfMembership`,
  `Papers.arxiv_2606_26191.iccPoly`
* `Papers.arxiv_2606_26191.SpecializationsICC`
* `Papers.arxiv_2606_26191.exists_halfMatching_eval_eq_one_of_card_le`
* `Papers.arxiv_2606_26191.icc_iff_iccPoly_eq_zero`
* `Papers.arxiv_2606_26191.iccPoly_fin_two_eq_zero`,
  `Papers.arxiv_2606_26191.iccPoly_fin_three_two_eq_zero`

## Source correspondence

* `ICC.tex`, Section 2:
  - Definition 1 (`B = F_2[{x_{i,j}}]`, specializations `S`, `X_i|_S`): `BoolPolyAlg`,
    `boolVarMat`, `evalSpec`, `specEquivSets`.
  - Definition 2 (`PairwiseDistinct(u, v)`): `pairwiseDistinct`, `pairwiseDistinct_eq_one_iff`.
  - Definition 3 (`Distinct(X)`): `distinct`, `distinct_eq_one_iff`.
  - Definition 4 (`Member(X, u)`): `member`, `member_eq_one_iff`.
  - Definition 5 (`u ∩ v`, `IntersectionClosed(X)`): `interVec`, `intersectionClosed`,
    `intersectionClosed_eq_one_iff`.
  - Definition 6 (`Matchings(m)`, `H_{M,j}(X)`, `H(S, j)`): `IsHalfMatching`, `HalfMatching`,
    `isHalfMatching_iff_even`, `isHalfMatching_iff_odd`, `matchingTerm`, `matchingTerm_odd`.
  - Remark 1 & converse: `exists_halfMatching_eval_eq_one_of_card_le`,
    `card_le_of_matchingTerm_eq_one`.
  - Definition 7 (`HalfMembership(X)`): `halfMembership`, `halfMembership_eq_zero_iff`.
  - Definition 8 (`Specializations_ICC(m, n)`, `ICC(m, n)`): `SpecializationsICC`,
    `mem_specializationsICC_iff`.
  - Theorem 1 (`ICC(m, n) ↔ ICC_{m,n}(X) = 0`): `iccPoly`, `icc_iff_iccPoly_eq_zero`.

## Formalization Notes

None in Section 2 statements. (Typographical corrections in `ICC.tex`: `X_j|_S` for `X_i|_S` on
line 176 and `zoo` for `zero` on line 181.)
-/

@[expose] public section

namespace Papers.arxiv_2606_26191

section BooleanAlgebraAndSpecs

/-- The Boolean polynomial algebra `F_2[{x_s | s ∈ σ}] / ⟨x_s^2 - x_s⟩`. -/
abbrev BoolPolyAlg (σ : Type*) : Type _ :=
  CommRingCat.Booleanization (MvPolynomial σ (ZMod 2))

/-- Canonical generator variable `x_s` in `BoolPolyAlg σ`. -/
noncomputable def boolPolyVar (σ : Type*) (s : σ) : BoolPolyAlg σ :=
  CommRingCat.Booleanization.mk (MvPolynomial σ (ZMod 2)) (MvPolynomial.X s)

lemma boolPolyVar_def (σ : Type*) (s : σ) :
    boolPolyVar σ s =
      CommRingCat.Booleanization.mk (MvPolynomial σ (ZMod 2)) (MvPolynomial.X s) := rfl

/-- The `m × n` matrix of Boolean variables `x_{i, j}` in `BoolPolyAlg (Fin m × Fin n)`. -/
noncomputable def boolVarMat (m n : ℕ) : Fin m → Fin n → BoolPolyAlg (Fin m × Fin n) :=
  fun i j ↦ boolPolyVar (Fin m × Fin n) (i, j)

lemma boolVarMat_def (m n : ℕ) (i : Fin m) (j : Fin n) :
    boolVarMat m n i j = boolPolyVar (Fin m × Fin n) (i, j) := rfl

/-- Specialization evaluation homomorphism `BoolPolyAlg σ →+* ZMod 2` at an assignment
`S : σ → ZMod 2`. -/
noncomputable def evalSpec {σ : Type*} (S : σ → ZMod 2) : BoolPolyAlg σ →+* ZMod 2 :=
  CommRingCat.Booleanization.lift
    ((Pi.evalRingHom (fun _ : σ → ZMod 2 ↦ ZMod 2) S).comp BooleanFunction.mvPolynomialEvalRingHom)

lemma evalSpec_def {σ : Type*} (S : σ → ZMod 2) :
    evalSpec S =
      CommRingCat.Booleanization.lift
        ((Pi.evalRingHom (fun _ : σ → ZMod 2 ↦ ZMod 2) S).comp
          BooleanFunction.mvPolynomialEvalRingHom) :=
  rfl

@[simp, grind =]
lemma evalSpec_boolPolyVar {σ : Type*} (S : σ → ZMod 2) (s : σ) :
    evalSpec S (boolPolyVar σ s) = S s := by
  rw [evalSpec_def, boolPolyVar_def, CommRingCat.Booleanization.lift_mk]
  simp

@[simp, grind =]
lemma evalSpec_boolVarMat {m n : ℕ} (S : Fin m × Fin n → ZMod 2) (i : Fin m) (j : Fin n) :
    evalSpec S (boolVarMat m n i j) = S (i, j) :=
  evalSpec_boolPolyVar S (i, j)

/-- A Boolean polynomial in `BoolPolyAlg σ` (`[Finite σ]`) vanishes identically if and only if it
vanishes on every `ZMod 2`-valued specialization. -/
theorem boolPolyAlg_eq_zero_iff_forall_evalSpec {σ : Type*} [Finite σ] (p : BoolPolyAlg σ) :
    p = 0 ↔ ∀ S : σ → ZMod 2, evalSpec S p = 0 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  constructor
  · intro hp S
    rw [hp, map_zero]
  · intro h
    apply BooleanFunction.booleanizationMvPolynomialEquiv.injective
    rw [map_zero]
    ext S
    obtain ⟨q, rfl⟩ := CommRingCat.Booleanization.mk_surjective (MvPolynomial σ (ZMod 2)) p
    have hq := h S
    rw [evalSpec_def, CommRingCat.Booleanization.lift_mk] at hq
    simpa [BooleanFunction.booleanizationMvPolynomialEquiv_apply_mk] using hq

private lemma zmod2_eq_zero_or_one (p : ZMod 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Equivalence between `F_2`-specializations `Fin m × Fin n → ZMod 2` and indexed families of
subsets `Fin m → Finset (Fin n)`. -/
def specEquivSets (m n : ℕ) : (Fin m × Fin n → ZMod 2) ≃ (Fin m → Finset (Fin n)) where
  toFun S i := Finset.univ.filter fun j ↦ S (i, j) = 1
  invFun A p := if p.2 ∈ A p.1 then 1 else 0
  left_inv S := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (S (i, j)) with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv A := by
    ext i j
    simp

@[simp, grind =]
lemma mem_specEquivSets_iff {m n : ℕ} (S : Fin m × Fin n → ZMod 2) (i : Fin m) (j : Fin n) :
    j ∈ specEquivSets m n S i ↔ S (i, j) = 1 := by
  simp [specEquivSets]

@[simp, grind =]
lemma specEquivSets_symm_apply {m n : ℕ} (A : Fin m → Finset (Fin n)) (i : Fin m) (j : Fin n) :
    (specEquivSets m n).symm A (i, j) = if j ∈ A i then 1 else 0 := rfl

/-- Equivalence between `ZMod 2`-vectors `Fin n → ZMod 2` and subsets `Finset (Fin n)`. -/
def vecEquivSet (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun u := Finset.univ.filter fun j ↦ u j = 1
  invFun s j := if j ∈ s then 1 else 0
  left_inv u := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (u j) with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv s := by
    ext j
    simp

@[simp, grind =]
lemma mem_vecEquivSet_iff {n : ℕ} (u : Fin n → ZMod 2) (j : Fin n) :
    j ∈ vecEquivSet n u ↔ u j = 1 := by
  simp [vecEquivSet]

@[simp, grind =]
lemma vecEquivSet_symm_apply {n : ℕ} (s : Finset (Fin n)) (j : Fin n) :
    (vecEquivSet n).symm s j = if j ∈ s then 1 else 0 := rfl

end BooleanAlgebraAndSpecs

section PolynomialConstructions

section GeneralBooleanRing

variable {R : Type*} [BooleanRing R]

/-- `PairwiseDistinct(u, v) := 1 + ∏ j, (1 + u j + v j)` in any Boolean ring `R`. -/
def pairwiseDistinct {n : ℕ} (u v : Fin n → R) : R :=
  1 + ∏ j : Fin n, (1 + u j + v j)

lemma pairwiseDistinct_def {n : ℕ} (u v : Fin n → R) :
    pairwiseDistinct u v = 1 + ∏ j : Fin n, (1 + u j + v j) := rfl

/-- `Distinct(X) := ∏_{i₁ < i₂} PairwiseDistinct(X i₁, X i₂)` in any Boolean ring `R`. -/
def distinct {m n : ℕ} (X : Fin m → Fin n → R) : R :=
  ∏ i₁ : Fin m, ∏ i₂ : Fin m, if i₁ < i₂ then pairwiseDistinct (X i₁) (X i₂) else 1

lemma distinct_def {m n : ℕ} (X : Fin m → Fin n → R) :
    distinct X =
      ∏ i₁ : Fin m, ∏ i₂ : Fin m, if i₁ < i₂ then pairwiseDistinct (X i₁) (X i₂) else 1 := rfl

/-- `Member(X, u) := 1 + ∏ i, PairwiseDistinct(u, X i)` in any Boolean ring `R`. -/
def member {m n : ℕ} (X : Fin m → Fin n → R) (u : Fin n → R) : R :=
  1 + ∏ i : Fin m, pairwiseDistinct u (X i)

lemma member_def {m n : ℕ} (X : Fin m → Fin n → R) (u : Fin n → R) :
    member X u = 1 + ∏ i : Fin m, pairwiseDistinct u (X i) := rfl

/-- Coordinatewise intersection `u ∩ v := (u j * v j)_{j}` in any Boolean ring `R`. -/
def interVec {n : ℕ} (u v : Fin n → R) : Fin n → R := fun j ↦ u j * v j

@[simp, grind =]
lemma interVec_apply {n : ℕ} (u v : Fin n → R) (j : Fin n) :
    interVec u v j = u j * v j := rfl

/-- `IntersectionClosed(X) := ∏_{i₁ < i₂} Member(X, X i₁ ∩ X i₂)` in any Boolean ring `R`. -/
def intersectionClosed {m n : ℕ} (X : Fin m → Fin n → R) : R :=
  ∏ i₁ : Fin m, ∏ i₂ : Fin m, if i₁ < i₂ then member X (interVec (X i₁) (X i₂)) else 1

lemma intersectionClosed_def {m n : ℕ} (X : Fin m → Fin n → R) :
    intersectionClosed X =
      ∏ i₁ : Fin m, ∏ i₂ : Fin m, if i₁ < i₂ then member X (interVec (X i₁) (X i₂)) else 1 :=
  rfl

/-- Predicate identifying matchings on `[1, m]` (`Fin m`): partitions of `Finset.univ` into blocks
of size `2` (when `m` is even) or one singleton block and blocks of size `2` (when `m` is odd). -/
def IsHalfMatching (m : ℕ) (M : Finpartition (Finset.univ : Finset (Fin m))) : Prop :=
  (∀ p ∈ M.parts, p.card = 1 ∨ p.card = 2) ∧ (M.parts.filter fun p ↦ p.card = 1).card = m % 2

lemma isHalfMatching_def (m : ℕ) (M : Finpartition (Finset.univ : Finset (Fin m))) :
    IsHalfMatching m M =
      ((∀ p ∈ M.parts, p.card = 1 ∨ p.card = 2) ∧
        (M.parts.filter fun p ↦ p.card = 1).card = m % 2) := rfl

/-- Decidability instance for `IsHalfMatching m`. -/
instance instDecidablePredIsHalfMatching (m : ℕ) :
    DecidablePred (IsHalfMatching m) := fun M ↦ by
  unfold IsHalfMatching
  infer_instance

/-- The finite subtype of matchings of `Fin m` (`Matchings(m)`). -/
abbrev HalfMatching (m : ℕ) : Type :=
  { M : Finpartition (Finset.univ : Finset (Fin m)) // IsHalfMatching m M }

/-- For even `m`, a partition satisfies `IsHalfMatching m` iff every part has size `2`. -/
lemma isHalfMatching_iff_even {m : ℕ} (hm : Even m)
    (M : Finpartition (Finset.univ : Finset (Fin m))) :
    IsHalfMatching m M ↔ ∀ p ∈ M.parts, p.card = 2 := by
  rw [isHalfMatching_def, Nat.even_iff.mp hm]
  constructor
  · rintro ⟨h12, hfilt⟩ p hp
    rcases h12 p hp with h1 | h2
    · exfalso
      have hmem : p ∈ M.parts.filter fun q ↦ q.card = 1 := Finset.mem_filter.mpr ⟨hp, h1⟩
      have hpos : 0 < (M.parts.filter fun q ↦ q.card = 1).card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    · exact h2
  · intro h2
    refine ⟨fun p hp ↦ Or.inr (h2 p hp), ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    have := h2 p hp
    omega

/-- For odd `m`, a partition satisfies `IsHalfMatching m` iff it has a unique singleton part and
every other part has size `2`. -/
lemma isHalfMatching_iff_odd {m : ℕ} (hm : Odd m)
    (M : Finpartition (Finset.univ : Finset (Fin m))) :
    IsHalfMatching m M ↔
      ∃ p₀ ∈ M.parts, p₀.card = 1 ∧ ∀ p ∈ M.parts, p ≠ p₀ → p.card = 2 := by
  rw [isHalfMatching_def, Nat.odd_iff.mp hm]
  constructor
  · rintro ⟨h12, hfilt⟩
    obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hfilt
    have hp₀_mem : p₀ ∈ M.parts.filter fun q ↦ q.card = 1 := hp₀ ▸ Finset.mem_singleton_self p₀
    obtain ⟨hp₀_parts, hp₀_card⟩ := Finset.mem_filter.mp hp₀_mem
    refine ⟨p₀, hp₀_parts, hp₀_card, fun p hp hne ↦ ?_⟩
    rcases h12 p hp with h1 | h2
    · exfalso
      have hmem : p ∈ M.parts.filter fun q ↦ q.card = 1 := Finset.mem_filter.mpr ⟨hp, h1⟩
      rw [hp₀, Finset.mem_singleton] at hmem
      exact hne hmem
    · exact h2
  · rintro ⟨p₀, hp₀_parts, hp₀_card, h2⟩
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · by_cases hpeq : p = p₀
      · left; exact hpeq ▸ hp₀_card
      · right; exact h2 p hp hpeq
    · have hfilt : (M.parts.filter fun q ↦ q.card = 1) = {p₀} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp, hp1⟩
          by_contra hne
          have := h2 p hp hne
          omega
        · rintro rfl
          exact ⟨hp₀_parts, hp₀_card⟩
      rw [hfilt, Finset.card_singleton]

/-- The matching polynomial `H_{M,j}(X) := ∏_{p ∈ M} (1 + ∏_{i ∈ p} x_{i, j})` in `R`. -/
def matchingTerm {m n : ℕ} (M : HalfMatching m) (j : Fin n) (X : Fin m → Fin n → R) : R :=
  ∏ p ∈ M.1.parts, (1 + ∏ i ∈ p, X i j)

lemma matchingTerm_def {m n : ℕ} (M : HalfMatching m) (j : Fin n) (X : Fin m → Fin n → R) :
    matchingTerm M j X = ∏ p ∈ M.1.parts, (1 + ∏ i ∈ p, X i j) := rfl

/-- Explicit piecewise formula for `matchingTerm` when `m` is odd: the singleton block `{i₀}`
contributes `1 + x_{i₀, j}` and every pair block contributes `1 + x_{i₁, j} * x_{i₂, j}`. -/
lemma matchingTerm_odd {m n : ℕ} (hm : Odd m) (M : HalfMatching m) (j : Fin n)
    (X : Fin m → Fin n → R) :
    ∃ p₀ ∈ M.1.parts, p₀.card = 1 ∧
      matchingTerm M j X =
        (1 + ∏ i ∈ p₀, X i j) * ∏ p ∈ M.1.parts.erase p₀, (1 + ∏ i ∈ p, X i j) := by
  obtain ⟨p₀, hp₀, hp₀1, _⟩ := (isHalfMatching_iff_odd hm M.1).mp M.2
  refine ⟨p₀, hp₀, hp₀1, ?_⟩
  rw [matchingTerm_def, ← Finset.mul_prod_erase M.1.parts _ hp₀]

/-- `HalfMembership(X) := ∏_{j} ∏_{M ∈ Matchings(m)} (1 + H_{M,j}(X))` in any Boolean ring `R`. -/
def halfMembership {m n : ℕ} (X : Fin m → Fin n → R) : R :=
  ∏ j : Fin n, ∏ M : HalfMatching m, (1 + matchingTerm M j X)

lemma halfMembership_def {m n : ℕ} (X : Fin m → Fin n → R) :
    halfMembership X = ∏ j : Fin n, ∏ M : HalfMatching m, (1 + matchingTerm M j X) := rfl

/-- The Intersection-Closed Conjecture polynomial
`ICC_{m,n}(X) := Distinct(X) * IntersectionClosed(X) * HalfMembership(X)`. -/
def iccPoly {m n : ℕ} (X : Fin m → Fin n → R) : R :=
  distinct X * intersectionClosed X * halfMembership X

lemma iccPoly_def {m n : ℕ} (X : Fin m → Fin n → R) :
    iccPoly X = distinct X * intersectionClosed X * halfMembership X := rfl

end GeneralBooleanRing

section RingHomPreservation

variable {R₁ R₂ : Type*} [BooleanRing R₁] [BooleanRing R₂] (f : R₁ →+* R₂)

@[simp]
lemma map_pairwiseDistinct {n : ℕ} (u v : Fin n → R₁) :
    f (pairwiseDistinct u v) = pairwiseDistinct (fun j ↦ f (u j)) (fun j ↦ f (v j)) := by
  simp [pairwiseDistinct_def]

@[simp]
lemma map_distinct {m n : ℕ} (X : Fin m → Fin n → R₁) :
    f (distinct X) = distinct (fun i j ↦ f (X i j)) := by
  simp only [distinct_def, map_prod]
  refine Finset.prod_congr rfl fun i₁ _ ↦ Finset.prod_congr rfl fun i₂ _ ↦ ?_
  split_ifs <;> simp

@[simp]
lemma map_member {m n : ℕ} (X : Fin m → Fin n → R₁) (u : Fin n → R₁) :
    f (member X u) = member (fun i j ↦ f (X i j)) (fun j ↦ f (u j)) := by
  simp [member_def]

@[simp]
lemma map_intersectionClosed {m n : ℕ} (X : Fin m → Fin n → R₁) :
    f (intersectionClosed X) = intersectionClosed (fun i j ↦ f (X i j)) := by
  simp only [intersectionClosed_def, map_prod]
  refine Finset.prod_congr rfl fun i₁ _ ↦ Finset.prod_congr rfl fun i₂ _ ↦ ?_
  split_ifs with h
  · rw [map_member]
    congr 1
    ext j
    simp [interVec_apply]
  · simp

@[simp]
lemma map_matchingTerm {m n : ℕ} (M : HalfMatching m) (j : Fin n) (X : Fin m → Fin n → R₁) :
    f (matchingTerm M j X) = matchingTerm M j (fun i j' ↦ f (X i j')) := by
  simp [matchingTerm_def]

@[simp]
lemma map_halfMembership {m n : ℕ} (X : Fin m → Fin n → R₁) :
    f (halfMembership X) = halfMembership (fun i j ↦ f (X i j)) := by
  simp [halfMembership_def]

@[simp]
lemma map_iccPoly {m n : ℕ} (X : Fin m → Fin n → R₁) :
    f (iccPoly X) = iccPoly (fun i j ↦ f (X i j)) := by
  simp [iccPoly_def]

end RingHomPreservation

end PolynomialConstructions

section SpecializationEvaluations

private lemma zmod2_prod_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ x ∈ s, f x = 1 ↔ ∀ x ∈ s, f x = 1 := by
  constructor
  · intro hp x hx
    rcases zmod2_eq_zero_or_one (f x) with h0 | h1
    · exfalso
      have hzero : ∏ y ∈ s, f y = 0 := Finset.prod_eq_zero hx h0
      rw [hp] at hzero
      exact one_ne_zero hzero
    · exact h1
  · intro h
    exact Finset.prod_eq_one h

private lemma zmod2_prod_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ x ∈ s, f x = 0 ↔ ∃ x ∈ s, f x = 0 := by
  constructor
  · intro hp
    by_contra hall
    push Not at hall
    have h1 : ∀ x ∈ s, f x = 1 := fun x hx ↦ by
      rcases zmod2_eq_zero_or_one (f x) with h0 | h1
      · exact absurd h0 (hall x hx)
      · exact h1
    have hp1 : ∏ x ∈ s, f x = 1 := Finset.prod_eq_one h1
    rw [hp] at hp1
    exact zero_ne_one hp1
  · rintro ⟨x, hx, hx0⟩
    exact Finset.prod_eq_zero hx hx0

/-- `PairwiseDistinct(u, v) = 1` in `ZMod 2` iff `u ≠ v`. -/
theorem pairwiseDistinct_eq_one_iff {n : ℕ} (u v : Fin n → ZMod 2) :
    pairwiseDistinct u v = 1 ↔ u ≠ v := by
  rw [pairwiseDistinct_def]
  have hz : ∀ j : Fin n, (1 + u j + v j) = if u j = v j then (1 : ZMod 2) else 0 := fun j ↦ by
    rcases zmod2_eq_zero_or_one (u j) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v j) with hv | hv <;>
      rw [hu, hv] <;> decide
  by_cases huv : u = v
  · subst huv
    have hprod : ∏ j : Fin n, (1 + u j + u j) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [hz j]
    rw [hprod]
    simp
  · have hex : ∃ j : Fin n, u j ≠ v j := by
      by_contra h
      push Not at h
      exact huv (funext h)
    obtain ⟨j, hj⟩ := hex
    have hprod : ∏ j' : Fin n, (1 + u j' + v j') = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz j, hj])
    rw [hprod, add_zero]
    exact ⟨fun _ ↦ huv, fun _ ↦ rfl⟩

/-- `PairwiseDistinct(u, v) = 0` in `ZMod 2` iff `u = v`. -/
theorem pairwiseDistinct_eq_zero_iff {n : ℕ} (u v : Fin n → ZMod 2) :
    pairwiseDistinct u v = 0 ↔ u = v := by
  have h1 := pairwiseDistinct_eq_one_iff u v
  rcases zmod2_eq_zero_or_one (pairwiseDistinct u v) with h0 | h1p
  · constructor
    · intro _
      by_contra hne
      have h1' := h1.mpr hne
      rw [h0] at h1'
      exact zero_ne_one h1'
    · intro _; exact h0
  · constructor
    · intro hp; rw [h1p] at hp; exact absurd hp one_ne_zero
    · intro heq; exact absurd heq (h1.mp h1p)

/-- Set-family characterization of `PairwiseDistinct`: `pairwiseDistinct` evaluates to `1` on
`specEquivSets`-encoded vectors iff the two subsets are distinct. -/
theorem pairwiseDistinct_vecEquivSet_symm_eq_one_iff {n : ℕ} (s t : Finset (Fin n)) :
    pairwiseDistinct ((vecEquivSet n).symm s) ((vecEquivSet n).symm t) = 1 ↔ s ≠ t := by
  rw [pairwiseDistinct_eq_one_iff, (vecEquivSet n).symm.injective.ne_iff]

/-- `Distinct(X) = 1` in `ZMod 2` iff `X : Fin m → Fin n → ZMod 2` is injective. -/
theorem distinct_eq_one_iff {m n : ℕ} (X : Fin m → Fin n → ZMod 2) :
    distinct X = 1 ↔ Function.Injective X := by
  rw [distinct_def, zmod2_prod_eq_one_iff]
  simp only [Finset.mem_univ, forall_true_left, zmod2_prod_eq_one_iff]
  constructor
  · intro h i₁ i₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hlt' := h i₁ i₂
      simp only [hlt, ite_true, pairwiseDistinct_eq_one_iff] at hlt'
      exact absurd heq hlt'
    · rfl
    · have hgt' := h i₂ i₁
      simp only [hgt, ite_true, pairwiseDistinct_eq_one_iff] at hgt'
      exact absurd heq.symm hgt'
  · intro hinj i₁ i₂
    split_ifs with hlt
    · exact (pairwiseDistinct_eq_one_iff _ _).mpr (hinj.ne hlt.ne)
    · rfl

/-- `Member(X, u) = 1` in `ZMod 2` iff `u` equals some row `X i`. -/
theorem member_eq_one_iff {m n : ℕ} (X : Fin m → Fin n → ZMod 2) (u : Fin n → ZMod 2) :
    member X u = 1 ↔ ∃ i : Fin m, u = X i := by
  rw [member_def]
  have h1 : (1 + ∏ i : Fin m, pairwiseDistinct u (X i)) = 1 ↔
      ∏ i : Fin m, pairwiseDistinct u (X i) = 0 := by
    rcases zmod2_eq_zero_or_one (∏ i : Fin m, pairwiseDistinct u (X i)) with hz0 | hz1
    · rw [hz0]; decide
    · rw [hz1]; decide
  rw [h1, zmod2_prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, pairwiseDistinct_eq_zero_iff]

/-- Set-family interpretation of `interVec`: `vecEquivSet` converts `interVec u v` to set
intersection. -/
@[simp]
lemma vecEquivSet_interVec {n : ℕ} (u v : Fin n → ZMod 2) :
    vecEquivSet n (interVec u v) = vecEquivSet n u ∩ vecEquivSet n v := by
  ext j
  simp only [Finset.mem_inter, mem_vecEquivSet_iff, interVec_apply]
  rcases zmod2_eq_zero_or_one (u j) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (v j) with hv | hv <;>
    rw [hu, hv] <;> decide

/-- `IntersectionClosed(X) = 1` in `ZMod 2` iff `specEquivSets`-associated family is pairwise
intersection-closed. -/
theorem intersectionClosed_eq_one_iff {m n : ℕ} (S : Fin m × Fin n → ZMod 2) :
    intersectionClosed (fun i j ↦ S (i, j)) = 1 ↔
      IsPairwiseIntersectionClosed (specEquivSets m n S) := by
  rw [intersectionClosed_def, isPairwiseIntersectionClosed_iff, zmod2_prod_eq_one_iff]
  simp only [Finset.mem_univ, forall_true_left, zmod2_prod_eq_one_iff]
  refine forall_congr' fun i₁ ↦ forall_congr' fun i₂ ↦ ?_
  split_ifs with hlt
  · simp only [hlt, true_imp_iff, member_eq_one_iff]
    refine exists_congr fun i ↦ ?_
    have h1 : interVec (fun j ↦ S (i₁, j)) (fun j ↦ S (i₂, j)) =
        (vecEquivSet n).symm (specEquivSets m n S i₁ ∩ specEquivSets m n S i₂) := by
      ext j
      simp only [interVec_apply, vecEquivSet_symm_apply, Finset.mem_inter, mem_specEquivSets_iff]
      rcases zmod2_eq_zero_or_one (S (i₁, j)) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (S (i₂, j)) with hb | hb <;>
        rw [ha, hb] <;> decide
    have h2 : (fun j ↦ S (i, j)) = (vecEquivSet n).symm (specEquivSets m n S i) := by
      ext j
      simp only [vecEquivSet_symm_apply, mem_specEquivSets_iff]
      rcases zmod2_eq_zero_or_one (S (i, j)) with ha | ha <;> rw [ha] <;> decide
    rw [h1, h2, (vecEquivSet n).symm.injective.eq_iff, eq_comm]
  · simp [hlt]

end SpecializationEvaluations

section HalfMatchingCharacterization

private lemma card_sdiff_filter_eq_one {m : ℕ} (s : Finset (Fin m)) (hs : s.card ≤ m / 2) :
    s.card ≤ (Finset.univ \ s).card := by
  have hcard : s.card + (Finset.univ \ s).card = m := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
      (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  omega

private lemma exists_inj_from_le {α β : Type*}
    (s : Finset α) (t : Finset β) (h : s.card ≤ t.card) :
    ∃ f : s → t, Function.Injective f := by
  classical
  let e1 : s ≃ Fin s.card :=
    (Fintype.equivFin s).trans (Fin.castOrderIso (Fintype.card_coe s)).toEquiv
  let e2 : Fin t.card ≃ t :=
    (Fin.castOrderIso (Fintype.card_coe t).symm).toEquiv.trans (Fintype.equivFin t).symm
  refine ⟨fun x ↦ e2 (Fin.castLE h (e1 x)), ?_⟩
  intro x y hxy
  exact e1.injective (Fin.castLE_injective h (e2.injective hxy))

private lemma zmod2_eq_zero_of_not_one {p : ZMod 2} (h : p ≠ 1) : p = 0 := by
  rcases zmod2_eq_zero_or_one p with h0 | h1
  · exact h0
  · exact absurd h1 h

private def halfMatchingPairs1 {m : ℕ} {ones zeros : Finset (Fin m)} (f : ones → zeros) :
    Finset (Finset (Fin m)) :=
  Finset.univ.image fun x : ones ↦ ({x.1, (f x).1} : Finset (Fin m))

private def halfMatchingPairs2 {m : ℕ} {rem : Finset (Fin m)}
    (eRem : Fin rem.card ≃ rem) : Finset (Finset (Fin m)) :=
  Finset.univ.image fun a : Fin (rem.card / 2) ↦
    ({(eRem ⟨2 * a.1, by omega⟩).1, (eRem ⟨2 * a.1 + 1, by omega⟩).1} : Finset (Fin m))

private def halfMatchingSinglePart {m : ℕ} {rem : Finset (Fin m)}
    (hrem_mod : rem.card % 2 = m % 2) (eRem : Fin rem.card ≃ rem) :
    Finset (Finset (Fin m)) :=
  if _hodd : m % 2 = 1 then
    {({(eRem ⟨2 * (rem.card / 2), by omega⟩).1} : Finset (Fin m))}
  else ∅

private lemma halfMatching_parts_disjoint {m : ℕ} {ones zeros pairedZeros rem : Finset (Fin m)}
    (hdisj_oz : Disjoint ones zeros) (hrem_def : rem = zeros \ pairedZeros)
    (hrem_mod : rem.card % 2 = m % 2) (f : ones → zeros) (hf : Function.Injective f)
    (hpz_def : pairedZeros = Finset.univ.image fun x : ones ↦ (f x).1)
    (eRem : Fin rem.card ≃ rem) :
    ((halfMatchingPairs1 f ∪ halfMatchingPairs2 eRem ∪
      halfMatchingSinglePart hrem_mod eRem : Finset (Finset (Fin m))) :
      Set (Finset (Fin m))).PairwiseDisjoint id := by
  intro p hp q hq hpq
  rw [Finset.mem_coe] at hp hq
  simp only [Function.onFun, id_eq, Finset.disjoint_left]
  intro u hup huq
  have hne_oz : ∀ (x : ones) (z : zeros), x.1 ≠ z.1 :=
    fun x z h ↦ Finset.disjoint_left.mp hdisj_oz x.2 (h ▸ z.2)
  have hdisj_or : Disjoint ones rem :=
    Finset.disjoint_of_subset_right (hrem_def ▸ Finset.sdiff_subset) hdisj_oz
  have hdisj_pr : Disjoint pairedZeros rem := by rw [hrem_def]; exact Finset.disjoint_sdiff
  have hp_loc : ∀ r, r ∈ halfMatchingPairs2 eRem ∨ r ∈ halfMatchingSinglePart hrem_mod eRem →
      ∀ a ∈ r, a ∈ rem := by
    rintro r (hr2 | hr3) a ha
    · rw [halfMatchingPairs2, Finset.mem_image] at hr2
      obtain ⟨b, _, rfl⟩ := hr2
      rcases Finset.mem_insert.mp ha with rfl | hb
      · exact (eRem _).2
      · rw [Finset.mem_singleton.mp hb]; exact (eRem _).2
    · rw [halfMatchingSinglePart] at hr3
      split_ifs at hr3 with hodd
      · rw [Finset.mem_singleton.mp hr3, Finset.mem_singleton] at ha
        subst ha; exact (eRem _).2
      · exact (Finset.notMem_empty r hr3).elim
  have hp_or : p ∈ halfMatchingPairs1 f ∨ p ∈ halfMatchingPairs2 eRem ∨
      p ∈ halfMatchingSinglePart hrem_mod eRem := by
    simpa [Finset.mem_union] using hp
  have hq_or : q ∈ halfMatchingPairs1 f ∨ q ∈ halfMatchingPairs2 eRem ∨
      q ∈ halfMatchingSinglePart hrem_mod eRem := by
    simpa [Finset.mem_union] using hq
  have h_p1_rem : ∀ (x : ones) {v r},
      r ∈ halfMatchingPairs2 eRem ∨ r ∈ halfMatchingSinglePart hrem_mod eRem →
      v ∈ ({x.1, (f x).1} : Finset (Fin m)) → v ∈ r → False := by
    intro x v r hr hv1 hvr
    have hvr_rem := hp_loc r hr v hvr
    rcases Finset.mem_insert.mp hv1 with rfl | hv2
    · exact Finset.disjoint_left.mp hdisj_or x.2 hvr_rem
    · rw [Finset.mem_singleton.mp hv2] at hvr_rem
      have hv_pz : (f x).1 ∈ pairedZeros := by
        rw [hpz_def]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
      exact Finset.disjoint_left.mp hdisj_pr hv_pz hvr_rem
  rcases hp_or with hp1 | hp2 | hp3
  · rw [halfMatchingPairs1, Finset.mem_image] at hp1
    obtain ⟨x, _, rfl⟩ := hp1
    rcases hq_or with hq1 | hq2 | hq3
    · rw [halfMatchingPairs1, Finset.mem_image] at hq1
      obtain ⟨y, _, rfl⟩ := hq1
      rcases Finset.mem_insert.mp hup with rfl | hu1 <;>
        rcases Finset.mem_insert.mp huq with hq_eq | hq_eq
      · have hxy : x = y := Subtype.ext hq_eq
        subst hxy; exact hpq rfl
      · exact hne_oz x (f y) (Finset.mem_singleton.mp hq_eq)
      · exact hne_oz y (f x) (hq_eq.symm.trans (Finset.mem_singleton.mp hu1))
      · have hfx_eq : f x = f y :=
          Subtype.ext ((Finset.mem_singleton.mp hu1).symm.trans (Finset.mem_singleton.mp hq_eq))
        have hxy : x = y := hf hfx_eq
        subst hxy; exact hpq rfl
    · exact h_p1_rem x (Or.inl hq2) hup huq
    · exact h_p1_rem x (Or.inr hq3) hup huq
  · rcases hq_or with hq1 | hq2 | hq3
    · rw [halfMatchingPairs1, Finset.mem_image] at hq1
      obtain ⟨y, _, rfl⟩ := hq1
      exact h_p1_rem y (Or.inl hp2) huq hup
    · rw [halfMatchingPairs2, Finset.mem_image] at hp2 hq2
      obtain ⟨a, _, rfl⟩ := hp2
      obtain ⟨b, _, rfl⟩ := hq2
      rcases Finset.mem_insert.mp hup with rfl | hu1 <;>
        rcases Finset.mem_insert.mp huq with hq_eq | hq_eq
      · have h_eq := eRem.injective (Subtype.ext hq_eq)
        simp only [Fin.mk.injEq] at h_eq
        have hab : a = b := Fin.ext (by omega)
        subst hab; exact hpq rfl
      · have h_eq := eRem.injective (Subtype.ext (Finset.mem_singleton.mp hq_eq))
        simp only [Fin.mk.injEq] at h_eq
        omega
      · have h_eq := eRem.injective (Subtype.ext (hq_eq.symm.trans (Finset.mem_singleton.mp hu1)))
        simp only [Fin.mk.injEq] at h_eq
        omega
      · have h_eq := eRem.injective
          (Subtype.ext ((Finset.mem_singleton.mp hu1).symm.trans (Finset.mem_singleton.mp hq_eq)))
        simp only [Fin.mk.injEq] at h_eq
        have hab : a = b := Fin.ext (by omega)
        subst hab; exact hpq rfl
    · rw [halfMatchingPairs2, Finset.mem_image] at hp2
      obtain ⟨a, _, rfl⟩ := hp2
      rw [halfMatchingSinglePart] at hq3
      split_ifs at hq3 with hodd
      · rw [Finset.mem_singleton.mp hq3, Finset.mem_singleton] at huq
        rcases Finset.mem_insert.mp hup with rfl | hu1
        · have h_eq := eRem.injective (Subtype.ext huq)
          simp only [Fin.mk.injEq] at h_eq
          omega
        · have h_eq := eRem.injective (Subtype.ext ((Finset.mem_singleton.mp hu1).symm.trans huq))
          simp only [Fin.mk.injEq] at h_eq
          omega
      · exact (Finset.notMem_empty q hq3).elim
  · rcases hq_or with hq1 | hq2 | hq3
    · rw [halfMatchingPairs1, Finset.mem_image] at hq1
      obtain ⟨y, _, rfl⟩ := hq1
      exact h_p1_rem y (Or.inr hp3) huq hup
    · rw [halfMatchingSinglePart] at hp3
      split_ifs at hp3 with hodd
      · rw [Finset.mem_singleton.mp hp3, Finset.mem_singleton] at hup
        rw [halfMatchingPairs2, Finset.mem_image] at hq2
        obtain ⟨b, _, rfl⟩ := hq2
        rcases Finset.mem_insert.mp huq with hq_eq | hq_eq
        · have h_eq := eRem.injective (Subtype.ext (hup.symm.trans hq_eq))
          simp only [Fin.mk.injEq] at h_eq
          omega
        · have h_eq := eRem.injective (Subtype.ext (hup.symm.trans (Finset.mem_singleton.mp hq_eq)))
          simp only [Fin.mk.injEq] at h_eq
          omega
      · exact (Finset.notMem_empty p hp3).elim
    · rw [halfMatchingSinglePart] at hp3 hq3
      split_ifs at hp3 hq3 with hodd
      · exact hpq ((Finset.mem_singleton.mp hp3).trans (Finset.mem_singleton.mp hq3).symm)
      · exact (Finset.notMem_empty p hp3).elim

private lemma halfMatching_parts_sup {m : ℕ} {ones zeros pairedZeros rem : Finset (Fin m)}
    (hrem_def : rem = zeros \ pairedZeros) (hrem_mod : rem.card % 2 = m % 2)
    (hcompl_oz : ∀ i : Fin m, i ∉ ones → i ∈ zeros) (f : ones → zeros)
    (hpz_def : pairedZeros = Finset.univ.image fun x : ones ↦ (f x).1)
    (eRem : Fin rem.card ≃ rem) :
    (halfMatchingPairs1 f ∪ halfMatchingPairs2 eRem ∪
      halfMatchingSinglePart hrem_mod eRem).sup id = (Finset.univ : Finset (Fin m)) := by
  apply Finset.Subset.antisymm (Finset.sup_le fun _ _ ↦ Finset.subset_univ _)
  intro i _
  rw [Finset.mem_sup]
  by_cases hi1 : i ∈ ones
  · refine ⟨{i, (f ⟨i, hi1⟩).1}, Finset.mem_union_left _ (Finset.mem_union_left _ ?_),
      Finset.mem_insert_self _ _⟩
    rw [halfMatchingPairs1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, hi1⟩ : ones))
  · have hiz : i ∈ zeros := hcompl_oz i hi1
    by_cases hip : i ∈ pairedZeros
    · rw [hpz_def, Finset.mem_image] at hip
      obtain ⟨x, _, hxi⟩ := hip
      refine ⟨{x.1, (f x).1}, Finset.mem_union_left _ (Finset.mem_union_left _ ?_), ?_⟩
      · rw [halfMatchingPairs1]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
      · rw [← hxi]; simp
    · have hir : i ∈ rem := by rw [hrem_def]; exact Finset.mem_sdiff.mpr ⟨hiz, hip⟩
      let idx := eRem.symm ⟨i, hir⟩
      have hidx_eq : (eRem idx).1 = i := congrArg Subtype.val (eRem.apply_symm_apply ⟨i, hir⟩)
      by_cases hlt : idx.1 < 2 * (rem.card / 2)
      · let a : Fin (rem.card / 2) := ⟨idx.1 / 2, by omega⟩
        refine ⟨{(eRem ⟨2 * a.1, by omega⟩).1, (eRem ⟨2 * a.1 + 1, by omega⟩).1},
          Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ?_⟩
        · rw [halfMatchingPairs2]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
        · rcases Nat.even_or_odd' idx.1 with ⟨q, hq | hq⟩
          · have heq : (⟨2 * a.1, by omega⟩ : Fin rem.card) = idx :=
              Fin.ext (by dsimp [a]; omega)
            rw [heq, hidx_eq]; exact Finset.mem_insert_self _ _
          · have heq : (⟨2 * a.1 + 1, by omega⟩ : Fin rem.card) = idx :=
              Fin.ext (by dsimp [a]; omega)
            rw [heq, hidx_eq]; simp
      · have hodd : m % 2 = 1 := by omega
        have hidx_last : idx = ⟨2 * (rem.card / 2), by omega⟩ := by
          apply Fin.ext
          change idx.1 = 2 * (rem.card / 2)
          have := idx.2
          omega
        refine ⟨{(eRem ⟨2 * (rem.card / 2), by omega⟩).1}, Finset.mem_union_right _ ?_, ?_⟩
        · rw [halfMatchingSinglePart]; simp only [hodd, ↓reduceDIte, Finset.mem_singleton]
        · rw [← hidx_last, hidx_eq]; exact Finset.mem_singleton_self _

/-- Construct a `HalfMatching m` witnessing `matchingTerm M j X = 1` from a coordinate `j`
appearing in at most `m / 2` sets of `X`. -/
theorem exists_halfMatching_eval_eq_one_of_card_le {m n : ℕ} (S : Fin m × Fin n → ZMod 2)
    (j : Fin n) (hle : (Finset.univ.filter fun i : Fin m ↦ S (i, j) = 1).card ≤ m / 2) :
    ∃ M : HalfMatching m, matchingTerm M j (fun i j' ↦ S (i, j')) = 1 := by
  let ones : Finset (Fin m) := Finset.univ.filter fun i ↦ S (i, j) = 1
  let zeros : Finset (Fin m) := Finset.univ \ ones
  have hle_z : ones.card ≤ zeros.card := card_sdiff_filter_eq_one ones hle
  obtain ⟨f, hf⟩ := exists_inj_from_le ones zeros hle_z
  let pairedZeros : Finset (Fin m) := Finset.univ.image (fun x : ones ↦ (f x).1)
  have hpaired_sub : pairedZeros ⊆ zeros := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact (f x).2
  let rem : Finset (Fin m) := zeros \ pairedZeros
  have hdisj_oz : Disjoint ones zeros := Finset.disjoint_sdiff
  have hcard_paired : pairedZeros.card = ones.card := by
    rw [Finset.card_image_of_injective _ fun x y h ↦ hf (Subtype.ext h), Finset.card_univ,
      Fintype.card_coe]
  have hcard_rem : rem.card = zeros.card - ones.card := by
    rw [Finset.card_sdiff_of_subset hpaired_sub, hcard_paired]
  have hsum_all : ones.card + zeros.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj_oz, Finset.union_sdiff_of_subset
      (Finset.subset_univ ones), Finset.card_univ, Fintype.card_fin]
  have hrem_mod : rem.card % 2 = m % 2 := by
    have : rem.card + 2 * ones.card = m := by omega
    omega
  let eRem : Fin rem.card ≃ rem :=
    (Fin.castOrderIso (Fintype.card_coe rem).symm).toEquiv.trans (Fintype.equivFin rem).symm
  let pairs1 : Finset (Finset (Fin m)) := halfMatchingPairs1 f
  let pairs2 : Finset (Finset (Fin m)) := halfMatchingPairs2 eRem
  let singlePart : Finset (Finset (Fin m)) := halfMatchingSinglePart hrem_mod eRem
  let allParts : Finset (Finset (Fin m)) := pairs1 ∪ pairs2 ∪ singlePart
  have hpairs1_card : ∀ p ∈ pairs1, p.card = 2 := by
    intro p hp
    dsimp only [pairs1] at hp
    rw [halfMatchingPairs1, Finset.mem_image] at hp
    obtain ⟨x, _, rfl⟩ := hp
    exact Finset.card_pair fun h ↦ Finset.disjoint_left.mp hdisj_oz x.2 (h ▸ (f x).2)
  have hpairs2_card : ∀ p ∈ pairs2, p.card = 2 := by
    intro p hp
    dsimp only [pairs2] at hp
    rw [halfMatchingPairs2, Finset.mem_image] at hp
    obtain ⟨a, _, rfl⟩ := hp
    refine Finset.card_pair fun heq ↦ ?_
    have := eRem.injective (Subtype.ext heq)
    simp only [Fin.mk.injEq] at this
    omega
  have hsingle_card : ∀ p ∈ singlePart, p.card = 1 := by
    intro p hp
    dsimp only [singlePart] at hp
    rw [halfMatchingSinglePart] at hp
    split_ifs at hp with hodd
    · rw [Finset.mem_singleton.mp hp]; simp
    · exact (Finset.notMem_empty p hp).elim
  have hdisj_parts := halfMatching_parts_disjoint hdisj_oz rfl hrem_mod f hf rfl eRem
  have hsup := halfMatching_parts_sup rfl hrem_mod
    (fun i hi1 ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi1⟩) f rfl eRem
  have hbot : (⊥ : Finset (Fin m)) ∉ allParts := by
    intro hmem
    have hmem' : (⊥ : Finset (Fin m)) ∈ pairs1 ∨ (⊥ : Finset (Fin m)) ∈ pairs2 ∨
        (⊥ : Finset (Fin m)) ∈ singlePart := by
      simpa [allParts, Finset.mem_union] using hmem
    have hcard_mem : (⊥ : Finset (Fin m)).card = 1 ∨ (⊥ : Finset (Fin m)).card = 2 := by
      rcases hmem' with h1 | h2 | h3
      · exact Or.inr (hpairs1_card _ h1)
      · exact Or.inr (hpairs2_card _ h2)
      · exact Or.inl (hsingle_card _ h3)
    simp at hcard_mem
  let P : Finpartition (Finset.univ : Finset (Fin m)) :=
    { parts := allParts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj_parts
      sup_parts := hsup
      bot_notMem := hbot }
  have hP_match : IsHalfMatching m P := by
    rw [isHalfMatching_def]
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · have hp' : p ∈ pairs1 ∨ p ∈ pairs2 ∨ p ∈ singlePart := by
        simpa [P, allParts, Finset.mem_union] using hp
      rcases hp' with h1 | h2 | h3
      · exact Or.inr (hpairs1_card _ h1)
      · exact Or.inr (hpairs2_card _ h2)
      · exact Or.inl (hsingle_card _ h3)
    · have hfilt : (P.parts.filter fun q ↦ q.card = 1) = singlePart := by
        ext p
        simp only [P, allParts, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hp1⟩
          have hp' : p ∈ pairs1 ∨ p ∈ pairs2 ∨ p ∈ singlePart := by
            simpa [Finset.mem_union] using hp
          rcases hp' with h1 | h2 | h3
          · have := hpairs1_card _ h1; omega
          · have := hpairs2_card _ h2; omega
          · exact h3
        · intro h3
          exact ⟨Finset.mem_union_right _ h3, hsingle_card _ h3⟩
      rw [hfilt]
      dsimp only [singlePart]
      rw [halfMatchingSinglePart]
      split_ifs with hodd
      · rw [Finset.card_singleton, hodd]
      · rw [Finset.card_empty]; omega
  have hS_zero_of_zero : ∀ {i : Fin m}, i ∈ zeros → S (i, j) = 0 := fun {i} hiz ↦
    zmod2_eq_zero_of_not_one fun h1 ↦
      (Finset.mem_sdiff.mp hiz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
  refine ⟨⟨P, hP_match⟩, ?_⟩
  rw [matchingTerm_def]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hprod0 : ∏ i ∈ p, S (i, j) = 0 := by
    have hp' : p ∈ pairs1 ∨ p ∈ pairs2 ∨ p ∈ singlePart := by
      simpa [P, allParts, Finset.mem_union] using hp
    rcases hp' with h1 | h2 | h3
    · dsimp only [pairs1] at h1
      rw [halfMatchingPairs1, Finset.mem_image] at h1
      obtain ⟨x, _, rfl⟩ := h1
      exact Finset.prod_eq_zero (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (hS_zero_of_zero (f x).2)
    · dsimp only [pairs2] at h2
      rw [halfMatchingPairs2, Finset.mem_image] at h2
      obtain ⟨a, _, rfl⟩ := h2
      exact Finset.prod_eq_zero (Finset.mem_insert_self _ _)
        (hS_zero_of_zero (Finset.mem_sdiff.mp (eRem _).2).1)
    · dsimp only [singlePart] at h3
      rw [halfMatchingSinglePart] at h3
      split_ifs at h3 with hodd
      · rw [Finset.mem_singleton.mp h3]
        exact Finset.prod_eq_zero (Finset.mem_singleton_self _)
          (hS_zero_of_zero (Finset.mem_sdiff.mp (eRem _).2).1)
      · exact (Finset.notMem_empty p h3).elim
  rw [hprod0, add_zero]

/-- If `matchingTerm M j S = 1` for some `M : HalfMatching m`, then coordinate `j` belongs to at
most `m / 2` sets of `S`. -/
theorem card_le_of_matchingTerm_eq_one {m n : ℕ} (S : Fin m × Fin n → ZMod 2)
    (j : Fin n) (M : HalfMatching m)
    (hM : matchingTerm M j (fun i j' ↦ S (i, j')) = 1) :
    (Finset.univ.filter fun i : Fin m ↦ S (i, j) = 1).card ≤ m / 2 := by
  let ones : Finset (Fin m) := Finset.univ.filter fun i ↦ S (i, j) = 1
  have hblock : ∀ p ∈ M.1.parts, (1 + ∏ i ∈ p, S (i, j)) = 1 := by
    intro p hp
    rcases zmod2_eq_zero_or_one (1 + ∏ i ∈ p, S (i, j)) with h0 | h1
    · exfalso
      have hzero : matchingTerm M j (fun i j' ↦ S (i, j')) = 0 := by
        rw [matchingTerm_def]
        exact Finset.prod_eq_zero hp h0
      rw [hM] at hzero
      exact one_ne_zero hzero
    · exact h1
  have hnot_all_one : ∀ p ∈ M.1.parts, ∃ i ∈ p, S (i, j) = 0 := by
    intro p hp
    have hb := hblock p hp
    have hprod0 : ∏ i ∈ p, S (i, j) = 0 := by
      rcases zmod2_eq_zero_or_one (∏ i ∈ p, S (i, j)) with hz0 | hz1
      · exact hz0
      · exfalso
        rw [hz1] at hb
        exact (by decide : (1 + 1 : ZMod 2) ≠ 1) hb
    exact (zmod2_prod_eq_zero_iff p (fun i ↦ S (i, j))).mp hprod0
  have heach_le : ∀ p ∈ M.1.parts, (p ∩ ones).card ≤ p.card / 2 := by
    intro p hp
    obtain ⟨i, hip, hi0⟩ := hnot_all_one p hp
    have hino : i ∉ ones := by simp [ones, hi0]
    have hsub : p ∩ ones ⊆ p.erase i := Finset.subset_erase.mpr
      ⟨Finset.inter_subset_left, fun h ↦ hino (Finset.mem_inter.mp h).2⟩
    have hle_erase : (p ∩ ones).card ≤ p.card - 1 := by
      rw [← Finset.card_erase_of_mem hip]
      exact Finset.card_le_card hsub
    rcases M.2.1 p hp with h1 | h2
    · omega
    · omega
  have hsum_inter : ones.card = ∑ p ∈ M.1.parts, (p ∩ ones).card := by
    have hunion : ones = M.1.parts.biUnion fun p ↦ p ∩ ones := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hi
        obtain ⟨p, hp, hip⟩ := M.1.exists_mem (Finset.mem_univ i)
        exact ⟨p, hp, hip, hi⟩
      · rintro ⟨p, _, _, hi⟩
        exact hi
    conv_lhs => rw [hunion]
    rw [Finset.card_biUnion]
    intro p hp q hq hpq
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (M.1.disjoint hp hq hpq))
  have hsum_parts : ∑ p ∈ M.1.parts, p.card / 2 ≤ m / 2 := by
    have h2 : ∑ p ∈ M.1.parts, 2 * (p.card / 2) ≤ ∑ p ∈ M.1.parts, p.card := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rcases M.2.1 p hp with h1 | h2 <;> omega
    have hsum_eq : ∑ p ∈ M.1.parts, p.card = m := by
      simpa using M.1.sum_card_parts
    rw [← Finset.mul_sum, hsum_eq] at h2
    omega
  calc ones.card = ∑ p ∈ M.1.parts, (p ∩ ones).card := hsum_inter
    _ ≤ ∑ p ∈ M.1.parts, p.card / 2 := Finset.sum_le_sum fun p hp ↦ heach_le p hp
    _ ≤ m / 2 := hsum_parts

/-- `HalfMembership(X) = 0` in `ZMod 2` iff there exists some coordinate `j : Fin n` belonging to
at most `m / 2` sets. -/
theorem halfMembership_eq_zero_iff {m n : ℕ} (S : Fin m × Fin n → ZMod 2) :
    halfMembership (fun i j ↦ S (i, j)) = 0 ↔
      ∃ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ S (i, j) = 1).card ≤ m / 2 := by
  rw [halfMembership_def, zmod2_prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, zmod2_prod_eq_zero_iff]
  constructor
  · rintro ⟨j, M, hM⟩
    have h1 : matchingTerm M j (fun i j' ↦ S (i, j')) = 1 := by
      rcases zmod2_eq_zero_or_one (matchingTerm M j (fun i j' ↦ S (i, j'))) with hz0 | hz1
      · exfalso; rw [hz0] at hM; exact (by decide : (1 + 0 : ZMod 2) ≠ 0) hM
      · exact hz1
    exact ⟨j, card_le_of_matchingTerm_eq_one S j M h1⟩
  · rintro ⟨j, hj⟩
    obtain ⟨M, hM⟩ := exists_halfMatching_eval_eq_one_of_card_le S j hj
    exact ⟨j, M, by rw [hM]; decide⟩

end HalfMatchingCharacterization

section MainEquivalence

/-- The set `Specializations_ICC(m, n)` of `ZMod 2`-specializations `S` whose associated family
`specEquivSets m n S` consists of `m` distinct subsets closed under pairwise intersection. -/
def SpecializationsICC (m n : ℕ) : Set (Fin m × Fin n → ZMod 2) :=
  { S | Function.Injective (specEquivSets m n S) ∧
    IsPairwiseIntersectionClosed (specEquivSets m n S) }

lemma mem_specializationsICC_iff {m n : ℕ} (S : Fin m × Fin n → ZMod 2) :
    S ∈ SpecializationsICC m n ↔
      Function.Injective (specEquivSets m n S) ∧
        IsPairwiseIntersectionClosed (specEquivSets m n S) := Iff.rfl

/-- Characterization of `SpecializationsICC m n` via `distinct` and `intersectionClosed`
evaluating to `1`. -/
theorem mem_specializationsICC_iff_eval {m n : ℕ} (S : Fin m × Fin n → ZMod 2) :
    S ∈ SpecializationsICC m n ↔
      distinct (fun i j ↦ S (i, j)) = 1 ∧ intersectionClosed (fun i j ↦ S (i, j)) = 1 := by
  rw [mem_specializationsICC_iff, distinct_eq_one_iff, intersectionClosed_eq_one_iff]
  have hinj : Function.Injective (fun i j ↦ S (i, j)) ↔
      Function.Injective (specEquivSets m n S) := by
    have heq : (fun i j ↦ S (i, j)) = fun i ↦ (vecEquivSet n).symm (specEquivSets m n S i) := by
      ext i j
      simp only [vecEquivSet_symm_apply, mem_specEquivSets_iff]
      rcases zmod2_eq_zero_or_one (S (i, j)) with hz0 | hz1
      · simp [hz0]
      · simp [hz1]
    rw [heq]
    exact Function.Injective.of_comp_iff (vecEquivSet n).symm.injective (specEquivSets m n S)
  rw [hinj]

/-- For any `m, n : ℕ`, statement `ICC m n` holds if and only if `iccPoly (boolVarMat m n)` is
the zero polynomial in `BoolPolyAlg (Fin m × Fin n)`. -/
theorem icc_iff_iccPoly_eq_zero (m n : ℕ) :
    ICC m n ↔ iccPoly (boolVarMat m n) = 0 := by
  rw [boolPolyAlg_eq_zero_iff_forall_evalSpec, icc_iff]
  have heval : ∀ S : Fin m × Fin n → ZMod 2,
      evalSpec S (iccPoly (boolVarMat m n)) = iccPoly (fun i j ↦ S (i, j)) := fun S ↦ by
    rw [map_iccPoly]
    congr 1
    ext i j
    exact evalSpec_boolVarMat S i j
  simp_rw [heval]
  constructor
  · intro hicc S
    by_cases hS : S ∈ SpecializationsICC m n
    · obtain ⟨hSinj, hSic⟩ := hS
      obtain ⟨j, hj⟩ := hicc (specEquivSets m n S) hSinj hSic
      have hj' : (Finset.univ.filter fun i : Fin m ↦ S (i, j) = 1).card ≤ m / 2 := by
        simpa [mem_specEquivSets_iff] using hj
      have hhm : halfMembership (fun i j' ↦ S (i, j')) = 0 :=
        (halfMembership_eq_zero_iff S).mpr ⟨j, hj'⟩
      rw [iccPoly_def, hhm, mul_zero]
    · rw [mem_specializationsICC_iff_eval] at hS
      rw [iccPoly_def]
      by_cases hd : distinct (fun i j ↦ S (i, j)) = 1
      · have hic0 : intersectionClosed (fun i j ↦ S (i, j)) = 0 := by
          rcases zmod2_eq_zero_or_one (intersectionClosed (fun i j ↦ S (i, j))) with h0 | h1
          · exact h0
          · exact absurd ⟨hd, h1⟩ hS
        rw [hic0, mul_zero, zero_mul]
      · have hd0 : distinct (fun i j ↦ S (i, j)) = 0 := by
          rcases zmod2_eq_zero_or_one (distinct (fun i j ↦ S (i, j))) with h0 | h1
          · exact h0
          · exact absurd h1 hd
        rw [hd0, zero_mul, zero_mul]
  · intro hzero A hAinj hAic
    let S : Fin m × Fin n → ZMod 2 := (specEquivSets m n).symm A
    have hSA : specEquivSets m n S = A := (specEquivSets m n).apply_symm_apply A
    have hS : S ∈ SpecializationsICC m n := by
      rw [mem_specializationsICC_iff, hSA]
      exact ⟨hAinj, hAic⟩
    obtain ⟨hd, hic⟩ := (mem_specializationsICC_iff_eval S).mp hS
    have hprod := hzero S
    rw [iccPoly_def, hd, hic, one_mul, one_mul] at hprod
    obtain ⟨j, hj⟩ := (halfMembership_eq_zero_iff S).mp hprod
    refine ⟨j, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ j ∈ A i) =
        Finset.univ.filter fun i : Fin m ↦ S (i, j) = 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hSA, mem_specEquivSets_iff]
    rwa [hfilt]

end MainEquivalence

section ConcreteChecks

/-- Concrete polynomial verification: `iccPoly (boolVarMat 2 2) = 0` in
`BoolPolyAlg (Fin 2 × Fin 2)`. -/
theorem iccPoly_fin_two_eq_zero :
    iccPoly (boolVarMat 2 2) = 0 :=
  (icc_iff_iccPoly_eq_zero 2 2).mp (icc_of_fin_two (by decide))

/-- Concrete polynomial verification: `iccPoly (boolVarMat 3 2) = 0` in
`BoolPolyAlg (Fin 3 × Fin 2)`. -/
theorem iccPoly_fin_three_two_eq_zero :
    iccPoly (boolVarMat 3 2) = 0 :=
  (icc_iff_iccPoly_eq_zero 3 2).mp (icc_of_fin_two (by decide))

/-- Joint non-vacuity check: for `(m, n) = (2, 2)`, there exists a specialization `S` where both
`distinct` and `intersectionClosed` evaluate to `1` and `halfMembership` evaluates to `0`. -/
theorem exists_specializationsICC_fin_two_two :
    ∃ S : Fin 2 × Fin 2 → ZMod 2,
      S ∈ SpecializationsICC 2 2 ∧
        distinct (fun i j ↦ S (i, j)) = 1 ∧
        intersectionClosed (fun i j ↦ S (i, j)) = 1 ∧
        halfMembership (fun i j ↦ S (i, j)) = 0 := by
  obtain ⟨A, hAinj, hAic⟩ := exists_intersectionClosed_fin_two_two
  let S : Fin 2 × Fin 2 → ZMod 2 := (specEquivSets 2 2).symm A
  have hS : S ∈ SpecializationsICC 2 2 := by
    rw [mem_specializationsICC_iff, (specEquivSets 2 2).apply_symm_apply A]
    exact ⟨hAinj, hAic⟩
  obtain ⟨hd, hic⟩ := (mem_specializationsICC_iff_eval S).mp hS
  have hicc := (icc_iff_iccPoly_eq_zero 2 2).mpr iccPoly_fin_two_eq_zero
  obtain ⟨j, hj⟩ := (icc_iff 2 2).mp hicc A hAinj hAic
  have hhm : halfMembership (fun i j' ↦ S (i, j')) = 0 := by
    rw [halfMembership_eq_zero_iff]
    refine ⟨j, ?_⟩
    have hSA : specEquivSets 2 2 S = A := (specEquivSets 2 2).apply_symm_apply A
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ S (i, j) = 1) =
        Finset.univ.filter fun i : Fin 2 ↦ j ∈ A i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hSA, mem_specEquivSets_iff]
    rwa [hfilt]
  exact ⟨S, hS, hd, hic, hhm⟩

end ConcreteChecks

end Papers.arxiv_2606_26191
