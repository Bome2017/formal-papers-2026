module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.HalfSubfield

/-!
# Frobenius-Linear Equations `x ^ √q + α x + β = 0` over Square-Cardinality Finite Fields

This module formalizes the complete solvability and root-counting theory for Frobenius-linear
equations `X ^ √q + α X + β = 0` (`α ≠ 0`) over a finite field `F` of square cardinality `q`:

1. **Norm-one case (`Nm(α) = 1`)**: solvability criterion
   `β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ √q)` (equivalently `β = 0 ∨ α ^ √q = β ^ (√q - 1)`), exact root
   count `sqrtCard F`, separability, and splitting into linear factors over `F`.
2. **Non-unit-norm case (`Nm(α) ≠ 1`)**: unique solvability `∃! x : F, x ^ √q + α x + β = 0` and
   exact solution count `1`.
3. **Trace specialization (`α = -1`)**: solvability criterion
   `Algebra.trace (halfSubfield hq) F β = 0` and exact solution count `sqrtCard F`.
4. **Intended-domain benchmark witnesses**: `GaloisField p (2 * m)` (`m > 0`) satisfies
   `IsSquare (Fintype.card (GaloisField p (2 * m)))` with `sqrtCard = p ^ m`.

## Main declarations

* `Papers.«arxiv-2610.09672».exists_root_pow_sqrtCard_add_mul_iff`,
  `Papers.«arxiv-2610.09672».eq_div_pow_sqrtCard_iff_pow_sqrtCard_eq`,
  `Papers.«arxiv-2610.09672».ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard`,
  `Papers.«arxiv-2610.09672».separable_X_pow_sqrtCard_add_C_mul_X_add_C`,
  `Papers.«arxiv-2610.09672».card_roots_X_pow_sqrtCard_add_C_mul_X_add_C`,
  `Papers.«arxiv-2610.09672».splits_X_pow_sqrtCard_add_C_mul_X_add_C`
* `Papers.«arxiv-2610.09672».existsUnique_root_pow_sqrtCard_add_mul`,
  `Papers.«arxiv-2610.09672».ncard_root_pow_sqrtCard_add_mul_eq_one`,
  `Papers.«arxiv-2610.09672».exists_root_pow_sqrtCard_sub_iff`,
  `Papers.«arxiv-2610.09672».ncard_root_pow_sqrtCard_sub_eq_sqrtCard`
* `Papers.«arxiv-2610.09672».isSquare_card_galoisField_even`,
  `Papers.«arxiv-2610.09672».sqrtCard_galoisField_even`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`, lines 198--216):
  * Proposition (`\label{degsqrtq}`, `\label{sq10}`):
    `exists_root_pow_sqrtCard_add_mul_iff`, `eq_div_pow_sqrtCard_iff_pow_sqrtCard_eq`,
    `ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard`,
    `splits_X_pow_sqrtCard_add_C_mul_X_add_C`, `card_roots_X_pow_sqrtCard_add_C_mul_X_add_C`,
    `existsUnique_root_pow_sqrtCard_add_mul`, `ncard_root_pow_sqrtCard_add_mul_eq_one`,
    `exists_root_pow_sqrtCard_sub_iff`, `ncard_root_pow_sqrtCard_sub_eq_sqrtCard`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2610_09672

/-! ### 1. Frobenius-Linear Equations `x ^ √q + α x + β = 0` -/

section FrobeniusLinearEq

variable {F : Type*} [Field F] [Fintype F]

private lemma exists_ker_halfFrobenius_mul (hq : IsSquare (Fintype.card F)) {α : F}
    (hNm : Algebra.norm (halfSubfield hq) α = 1) :
    ∃ γ : F, γ ≠ 0 ∧ γ ^ sqrtCard F = -α * γ := by
  have hneg : Algebra.norm (halfSubfield hq) (-α) = 1 := by
    rw [norm_halfSubfield_neg hq, hNm]
  have hmem : -α ∈ {x : F | Algebra.norm (halfSubfield hq) x = 1} := hneg
  rw [setOf_norm_halfSubfield_eq_one hq] at hmem
  rcases hmem with ⟨ρ, hρ0, hρα⟩
  have hρs0 : ρ ^ sqrtCard F ≠ 0 := pow_ne_zero _ hρ0
  refine ⟨ρ⁻¹, inv_ne_zero hρ0, ?_⟩
  rw [inv_pow]
  have hmul : -α * ρ ^ sqrtCard F = ρ := by
    rw [hρα]
    exact div_mul_cancel₀ ρ hρs0
  field_simp [hρ0, hρs0]
  linear_combination -hmul

/-- **Solvability criterion for `x ^ √q + α x + β = 0` when `Nm(α) = 1`**: for `α ≠ 0` with
`Algebra.norm (halfSubfield hq) α = 1`, the equation `x ^ √q + α x + β = 0` has a solution in `F`
if and only if `β = 0` or `β ≠ 0 ∧ α = β / β ^ √q`. -/
theorem exists_root_pow_sqrtCard_add_mul_iff (hq : IsSquare (Fintype.card F)) {α β : F}
    (hα : α ≠ 0) (hNm : Algebra.norm (halfSubfield hq) α = 1) :
    (∃ x : F, x ^ sqrtCard F + α * x + β = 0) ↔
      (β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ sqrtCard F)) := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hβ : β = 0
    · exact Or.inl hβ
    · refine Or.inr ⟨hβ, ?_⟩
      have hNm_pow : α ^ (sqrtCard F + 1) = 1 := (norm_halfSubfield_eq_one_iff hq).mp hNm
      have hx' : x + α ^ sqrtCard F * x ^ sqrtCard F + β ^ sqrtCard F = 0 := by
        have hmap := congrArg (halfFrobenius hq) hx
        simpa only [map_add, map_mul, map_zero, halfFrobenius_apply,
          pow_sqrtCard_pow_sqrtCard hq] using hmap
      have hα_pow : α ^ sqrtCard F * α = 1 := by rwa [← pow_succ]
      have hβ_rel : β ^ sqrtCard F = α ^ sqrtCard F * β := by
        linear_combination hx' - α ^ sqrtCard F * hx + x * hα_pow
      have hmul : α * β ^ sqrtCard F = β := by
        calc
          α * β ^ sqrtCard F = α * (α ^ sqrtCard F * β) := by rw [hβ_rel]
          _ = (α ^ sqrtCard F * α) * β := by ring
          _ = β := by rw [hα_pow, one_mul]
      exact eq_div_of_mul_eq (pow_ne_zero _ hβ) hmul
  · rintro (rfl | ⟨hβ0, hαβ⟩)
    · have hs0 : sqrtCard F ≠ 0 := by
        have h2 := two_le_sqrtCard hq
        omega
      exact ⟨0, by simp [zero_pow hs0]⟩
    · obtain ⟨γ, hγ0, hγ⟩ := exists_ker_halfFrobenius_mul hq hNm
      have hNm_pow : α ^ (sqrtCard F + 1) = 1 := (norm_halfSubfield_eq_one_iff hq).mp hNm
      have hα_pow : α ^ sqrtCard F * α = 1 := by rwa [← pow_succ]
      have hβs0 : β ^ sqrtCard F ≠ 0 := pow_ne_zero _ hβ0
      have hβ_eq : β ^ sqrtCard F * α = β := by
        rw [hαβ]
        exact mul_div_cancel₀ β hβs0
      have hTr_zero : Algebra.trace (halfSubfield hq) F (β / (α * γ)) = 0 := by
        rw [trace_halfSubfield_eq_zero_iff hq, div_pow, mul_pow, hγ]
        have hαγ : α ^ sqrtCard F * (-α * γ) = -γ := by
          calc
            α ^ sqrtCard F * (-α * γ) = -(α ^ sqrtCard F * α) * γ := by ring
            _ = -γ := by rw [hα_pow, neg_one_mul]
        rw [hαγ]
        field_simp [hα, hγ0]
        linear_combination -hβ_eq
      have hker : β / (α * γ) ∈ (LinearMap.ker (Algebra.trace (halfSubfield hq) F) : Set F) :=
        hTr_zero
      rw [ker_trace_halfSubfield hq, Set.mem_range] at hker
      rcases hker with ⟨u, hu⟩
      let z : F := -u
      have hz : z ^ sqrtCard F - z = β / (α * γ) := by
        dsimp [z]
        rw [neg_pow_sqrtCard hq, ← hu]
        ring
      refine ⟨γ * z, ?_⟩
      rw [mul_pow, hγ]
      have hstep : -α * γ * z ^ sqrtCard F + α * (γ * z) + β =
          -(α * γ) * (z ^ sqrtCard F - z) + β := by ring
      rw [hstep, hz]
      field_simp [hα, hγ0]
      ring

/-- Equivalence between `β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ √q)` and `β = 0 ∨ α ^ √q = β ^ (√q - 1)`
when `α ≠ 0` and `Algebra.norm (halfSubfield hq) α = 1`. -/
theorem eq_div_pow_sqrtCard_iff_pow_sqrtCard_eq (hq : IsSquare (Fintype.card F)) {α β : F}
    (hα : α ≠ 0) (hNm : Algebra.norm (halfSubfield hq) α = 1) :
    (β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ sqrtCard F)) ↔
      (β = 0 ∨ α ^ sqrtCard F = β ^ (sqrtCard F - 1)) := by
  have h1 : 1 ≤ sqrtCard F := by
    have h2 := two_le_sqrtCard hq
    omega
  have hs1 : sqrtCard F - 1 ≠ 0 := by
    have h2 := two_le_sqrtCard hq
    omega
  have hα_inv : α ^ sqrtCard F = α⁻¹ :=
    pow_sqrtCard_eq_inv_of_pow_sqrtCard_add_one_eq_one ((norm_halfSubfield_eq_one_iff hq).mp hNm)
  constructor
  · rintro (rfl | ⟨hβ0, hαβ⟩)
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [hα_inv, hαβ, inv_div]
      have hpow : β ^ sqrtCard F = β ^ (sqrtCard F - 1) * β := by
        conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
      rw [hpow, mul_div_cancel_right₀ _ hβ0]
  · rintro (rfl | hpow_eq)
    · exact Or.inl rfl
    · have hβ0 : β ≠ 0 := by
        intro h0
        rw [h0, zero_pow hs1] at hpow_eq
        exact (pow_ne_zero _ hα) hpow_eq
      refine Or.inr ⟨hβ0, ?_⟩
      have hβs0 : β ^ sqrtCard F ≠ 0 := pow_ne_zero _ hβ0
      have hmul : α ^ sqrtCard F * β = β ^ sqrtCard F := by
        rw [hpow_eq]
        conv_rhs => rw [← Nat.sub_add_cancel h1, pow_succ]
      rw [hα_inv, inv_mul_eq_iff_eq_mul₀ hα] at hmul
      exact (eq_div_iff hβs0).mpr hmul.symm

private lemma root_set_eq_range_add_mul (hq : IsSquare (Fintype.card F)) {α β x₀ γ : F}
    (hα : α ≠ 0) (hγ0 : γ ≠ 0) (hx₀ : x₀ ^ sqrtCard F + α * x₀ + β = 0)
    (hγ : γ ^ sqrtCard F = -α * γ) :
    {x : F | x ^ sqrtCard F + α * x + β = 0} =
      Set.range (fun c : halfSubfield hq ↦ x₀ + (c : F) * γ) := by
  ext x
  change x ^ sqrtCard F + α * x + β = 0 ↔ ∃ c : halfSubfield hq, x₀ + (c : F) * γ = x
  constructor
  · intro hx
    let cVal : F := (x - x₀) / γ
    have hc_mem : cVal ∈ halfSubfield hq := by
      rw [mem_halfSubfield_iff]
      dsimp [cVal]
      rw [div_pow, sub_pow_sqrtCard hq, hγ]
      have hdiff : x ^ sqrtCard F - x₀ ^ sqrtCard F = -α * (x - x₀) := by
        linear_combination hx - hx₀
      rw [hdiff]
      field_simp [hα, hγ0]
    refine ⟨⟨cVal, hc_mem⟩, ?_⟩
    dsimp [cVal]
    have hmul : (x - x₀) / γ * γ = x - x₀ := div_mul_cancel₀ _ hγ0
    linear_combination hmul
  · rintro ⟨c, rfl⟩
    have hc : (c : F) ^ sqrtCard F = c := (mem_halfSubfield_iff hq).mp c.2
    have hadd : (x₀ + (c : F) * γ) ^ sqrtCard F = x₀ ^ sqrtCard F + (c : F) * γ ^ sqrtCard F := by
      rw [add_pow_sqrtCard hq, mul_pow, hc]
    rw [hadd, hγ]
    linear_combination hx₀

/-- Exact root count in the norm-one solvable case: when `α ≠ 0`, `Nm(α) = 1`, and
`β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ √q)`, the equation `x ^ √q + α x + β = 0` has exactly `√q`
solutions in `F`. -/
theorem ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard (hq : IsSquare (Fintype.card F)) {α β : F}
    (hα : α ≠ 0) (hNm : Algebra.norm (halfSubfield hq) α = 1)
    (hβ : β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ sqrtCard F)) :
    {x : F | x ^ sqrtCard F + α * x + β = 0}.ncard = sqrtCard F := by
  obtain ⟨x₀, hx₀⟩ := (exists_root_pow_sqrtCard_add_mul_iff hq hα hNm).mpr hβ
  obtain ⟨γ, hγ0, hγ⟩ := exists_ker_halfFrobenius_mul hq hNm
  rw [root_set_eq_range_add_mul hq hα hγ0 hx₀ hγ]
  have hinj : Function.Injective (fun c : halfSubfield hq ↦ x₀ + (c : F) * γ) := by
    intro c₁ c₂ heq
    have hc : (c₁ : F) = (c₂ : F) := mul_right_cancel₀ hγ0 (add_left_cancel heq)
    exact Subtype.ext hc
  rw [Set.ncard_range_of_injective hinj, natCard_halfSubfield hq]

private lemma natDegree_X_pow_sqrtCard_add_C_mul_X_add_C (hq : IsSquare (Fintype.card F))
    (α β : F) :
    (Polynomial.X ^ sqrtCard F + Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree =
      sqrtCard F := by
  have h2 : 2 ≤ sqrtCard F := two_le_sqrtCard hq
  have hlt : (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree <
      (Polynomial.X ^ sqrtCard F : F[X]).natDegree := by
    have hdeg_mul : (Polynomial.C α * Polynomial.X).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      simp
    have hdeg1 : (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simpa using hdeg_mul
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- The polynomial `X ^ √q + α X + β` is separable whenever `α ≠ 0`. -/
theorem separable_X_pow_sqrtCard_add_C_mul_X_add_C (hq : IsSquare (Fintype.card F))
    (α β : F) (hα : α ≠ 0) :
    Polynomial.Separable (Polynomial.X ^ sqrtCard F + Polynomial.C α * Polynomial.X +
      Polynomial.C β) := by
  obtain ⟨m, hm, _, hsqrt, _⟩ := exists_prime_pow_sqrtCard hq
  have hdvd : ringChar F ∣ sqrtCard F := hsqrt ▸ dvd_pow_self _ hm.ne'
  have hcast : (sqrtCard F : F) = 0 := (ringChar.spec F (sqrtCard F)).mpr hdvd
  have hderiv_pow : Polynomial.derivative (Polynomial.X ^ sqrtCard F : F[X]) = 0 := by
    rw [Polynomial.derivative_X_pow, hcast, map_zero, zero_mul]
  have hderiv : Polynomial.derivative
      (Polynomial.X ^ sqrtCard F + Polynomial.C α * Polynomial.X + Polynomial.C β) =
      Polynomial.C α := by
    simp [hderiv_pow]
  rw [Polynomial.separable_def']
  refine ⟨0, Polynomial.C α⁻¹, ?_⟩
  rw [hderiv, zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hα, Polynomial.C_1]

/-- The roots multiset of `X ^ √q + α X + β` in `F` has no duplicates whenever `α ≠ 0`. -/
theorem nodup_roots_X_pow_sqrtCard_add_C_mul_X_add_C (hq : IsSquare (Fintype.card F))
    (α β : F) (hα : α ≠ 0) :
    (Polynomial.X ^ sqrtCard F + Polynomial.C α * Polynomial.X + Polynomial.C β).roots.Nodup :=
  Polynomial.nodup_roots (separable_X_pow_sqrtCard_add_C_mul_X_add_C hq α β hα)

/-- When `α ≠ 0`, `Nm(α) = 1`, and `β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ √q)`, the polynomial
`X ^ √q + α X + β` has `√q` roots in `F`. -/
theorem card_roots_X_pow_sqrtCard_add_C_mul_X_add_C (hq : IsSquare (Fintype.card F)) {α β : F}
    (hα : α ≠ 0) (hNm : Algebra.norm (halfSubfield hq) α = 1)
    (hβ : β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ sqrtCard F)) :
    (Polynomial.X ^ sqrtCard F + Polynomial.C α * Polynomial.X + Polynomial.C β).roots.card =
      sqrtCard F := by
  classical
  let P : F[X] := Polynomial.X ^ sqrtCard F + Polynomial.C α * Polynomial.X + Polynomial.C β
  have hdeg : P.natDegree = sqrtCard F := natDegree_X_pow_sqrtCard_add_C_mul_X_add_C hq α β
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0)
    (by rw [hdeg]; have := two_le_sqrtCard hq; omega)
  have hnodup : P.roots.Nodup := nodup_roots_X_pow_sqrtCard_add_C_mul_X_add_C hq α β hα
  have hset : (P.roots.toFinset : Set F) = {x : F | x ^ sqrtCard F + α * x + β = 0} := by
    ext x
    simp [P, Polynomial.mem_roots hP0]
  rw [← Multiset.toFinset_card_of_nodup hnodup, ← Set.ncard_coe_finset, hset]
  exact ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard hq hα hNm hβ

/-- When `α ≠ 0`, `Nm(α) = 1`, and `β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ √q)`, the polynomial
`X ^ √q + α X + β` splits into linear factors over `F`. -/
theorem splits_X_pow_sqrtCard_add_C_mul_X_add_C (hq : IsSquare (Fintype.card F)) {α β : F}
    (hα : α ≠ 0) (hNm : Algebra.norm (halfSubfield hq) α = 1)
    (hβ : β = 0 ∨ (β ≠ 0 ∧ α = β / β ^ sqrtCard F)) :
    Polynomial.Splits
      (Polynomial.X ^ sqrtCard F + Polynomial.C α * Polynomial.X + Polynomial.C β) := by
  rw [Polynomial.splits_iff_card_roots,
    card_roots_X_pow_sqrtCard_add_C_mul_X_add_C hq hα hNm hβ,
    natDegree_X_pow_sqrtCard_add_C_mul_X_add_C hq α β]

/-- **Unique solvability when `Nm(α) ≠ 1`**: when `α ≠ 0` and
`Algebra.norm (halfSubfield hq) α ≠ 1`, the equation `x ^ √q + α x + β = 0` has a unique solution
in `F` for every `β : F`. -/
theorem existsUnique_root_pow_sqrtCard_add_mul (hq : IsSquare (Fintype.card F)) {α : F}
    (hα : α ≠ 0) (hNm : Algebra.norm (halfSubfield hq) α ≠ 1) (β : F) :
    ∃! x : F, x ^ sqrtCard F + α * x + β = 0 := by
  let T : F → F := fun x ↦ x ^ sqrtCard F + α * x
  have hT_inj : Function.Injective T := by
    intro x y hxy
    have hdiff : (x - y) ^ sqrtCard F = -α * (x - y) := by
      rw [sub_pow_sqrtCard hq]
      dsimp [T] at hxy
      linear_combination hxy
    by_contra hne
    have hd0 : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hd_eq : x - y = -((x - y) ^ sqrtCard F) / α :=
      (eq_div_iff hα).mpr (by linear_combination hdiff)
    have hpow : (x - y) ^ sqrtCard F = -(x - y) / α ^ sqrtCard F := by
      conv_lhs => rw [hd_eq]
      rw [div_pow, neg_pow_sqrtCard hq, pow_sqrtCard_pow_sqrtCard hq]
    have hNm_pow : α ^ (sqrtCard F + 1) = 1 := by
      have hmul : (x - y) * α ^ (sqrtCard F + 1) = (x - y) * 1 := by
        have hαs0 : α ^ sqrtCard F ≠ 0 := pow_ne_zero _ hα
        have hcross : -α * (x - y) = -(x - y) / α ^ sqrtCard F := hdiff.symm.trans hpow
        rw [eq_div_iff hαs0] at hcross
        rw [pow_succ']
        linear_combination -hcross
      exact mul_left_cancel₀ hd0 hmul
    exact hNm ((norm_halfSubfield_eq_one_iff hq).mpr hNm_pow)
  have hT_bij : Function.Bijective T := Finite.injective_iff_bijective.mp hT_inj
  obtain ⟨x, hx⟩ := hT_bij.surjective (-β)
  refine ⟨x, ?_, ?_⟩
  · dsimp [T] at hx
    linear_combination hx
  · intro y hy
    apply hT_inj
    dsimp [T]
    linear_combination hy - hx

/-- When `α ≠ 0` and `Algebra.norm (halfSubfield hq) α ≠ 1`, the solution set of
`x ^ √q + α x + β = 0` in `F` has cardinality `1`. -/
theorem ncard_root_pow_sqrtCard_add_mul_eq_one (hq : IsSquare (Fintype.card F)) {α : F}
    (hα : α ≠ 0) (hNm : Algebra.norm (halfSubfield hq) α ≠ 1) (β : F) :
    {x : F | x ^ sqrtCard F + α * x + β = 0}.ncard = 1 := by
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_root_pow_sqrtCard_add_mul hq hα hNm β
  have hset : {x : F | x ^ sqrtCard F + α * x + β = 0} = {x₀} := by
    ext x
    exact ⟨fun hx ↦ huniq x hx, fun hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hx₀⟩
  rw [hset, Set.ncard_singleton]

/-- **Trace criterion for `x ^ √q - x + β = 0`**: the equation `x ^ √q - x + β = 0` has a
solution in `F` if and only if `Algebra.trace (halfSubfield hq) F β = 0`. -/
theorem exists_root_pow_sqrtCard_sub_iff (hq : IsSquare (Fintype.card F)) (β : F) :
    (∃ x : F, x ^ sqrtCard F - x + β = 0) ↔ Algebra.trace (halfSubfield hq) F β = 0 := by
  rw [← LinearMap.mem_ker, ← SetLike.mem_coe, ker_trace_halfSubfield hq, Set.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by linear_combination -hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by linear_combination -hx⟩

/-- When `Algebra.trace (halfSubfield hq) F β = 0`, the equation `x ^ √q - x + β = 0` has `√q`
solutions in `F`. -/
theorem ncard_root_pow_sqrtCard_sub_eq_sqrtCard (hq : IsSquare (Fintype.card F)) {β : F}
    (hTr : Algebra.trace (halfSubfield hq) F β = 0) :
    {x : F | x ^ sqrtCard F - x + β = 0}.ncard = sqrtCard F := by
  have hneg1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hsub : ∀ x : F, x ^ sqrtCard F - x + β = x ^ sqrtCard F + (-1) * x + β := by
    intro x
    ring
  simp_rw [hsub]
  have hex : ∃ x : F, x ^ sqrtCard F + (-1) * x + β = 0 := by
    simpa only [← hsub] using (exists_root_pow_sqrtCard_sub_iff hq β).mpr hTr
  have hβ := (exists_root_pow_sqrtCard_add_mul_iff hq hneg1
    (norm_halfSubfield_neg_one hq)).mp hex
  exact ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard hq hneg1
    (norm_halfSubfield_neg_one hq) hβ

end FrobeniusLinearEq

/-! ### 2. Intended-Domain Benchmark Witnesses -/

section Witnesses

/-- Every even-degree Galois field `GaloisField p (2 * m)` (`m > 0`) has square cardinality. -/
theorem isSquare_card_galoisField_even (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    [Fintype (GaloisField p (2 * m))] :
    IsSquare (Fintype.card (GaloisField p (2 * m))) := by
  rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * m) (by omega), two_mul, pow_add]
  exact ⟨p ^ m, rfl⟩

/-- The integer square root of the cardinality of `GaloisField p (2 * m)` (`m > 0`) is `p ^ m`. -/
theorem sqrtCard_galoisField_even (p m : ℕ) [Fact p.Prime] (hm : 0 < m)
    [Fintype (GaloisField p (2 * m))] :
    sqrtCard (GaloisField p (2 * m)) = p ^ m := by
  rw [sqrtCard_def, Fintype.card_eq_nat_card, GaloisField.card p (2 * m) (by omega),
    mul_comm 2 m, pow_mul, Nat.sqrt_eq']

end Witnesses

end Papers.arxiv_2610_09672
