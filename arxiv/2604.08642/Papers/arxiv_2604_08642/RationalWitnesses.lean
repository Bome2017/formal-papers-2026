module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii, "A necessary condition
   for solvability by radicals", arXiv:2604.08642, https://arxiv.org/abs/2604.08642. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08642.SolvabilityByRadicals

/-!
# Rational Non-Degenerate Witnesses for Solvability by Radicals

Explicit non-degenerate witnesses over `ℚ` instantiating the radical-chain, normalization, and
solvability-by-radicals theorems formalized from Askold Khovanskii's "A necessary condition for
solvability by radicals" (`arXiv:2604.08642`).

## Main declarations
- `Papers.arxiv_2604_08642.witnessNestedRadicalChainRat`: explicit 2-step radical chain
  `ℚ ⊂ ℚ(√2) ⊂ ℚ(√2, √(1 + √2))` inside `AlgebraicClosure ℚ`.
- `Papers.arxiv_2604_08642.witnessNestedRadicalChainRat_strictMono`: strict monotonicity of the
  tower `ℚ ⊂ ℚ(√2) ⊂ ℚ(√2, √(1 + √2))`.
- `Papers.arxiv_2604_08642.witness_exists_normalization_rat` and
  `Papers.arxiv_2604_08642.witness_normalization_solvable_rat`: existence of a normalization of
  `witnessNestedRadicalChainRat` with cyclotomic exponent `2` and solvable top Galois group.
- `Papers.arxiv_2604_08642.isSolvableByRadicals_X_pow_three_sub_two_rat`,
  `Papers.arxiv_2604_08642.isSolvable_galoisGroup_X_pow_three_sub_two_rat`,
  `Papers.arxiv_2604_08642.finrank_splittingField_X_pow_three_sub_two_rat`, and
  `Papers.arxiv_2604_08642.not_isMulCommutative_galoisGroup_X_pow_three_sub_two_rat`:
  solvability by radicals of `X ^ 3 - C (2 : ℚ)` and proof that its splitting field has degree `6`
  and non-abelian solvable Galois group (isomorphic to `S_3`).

## Source correspondence
Companion intended-domain witnesses over `ℚ` instantiating Sections 6, 7, and 9 of
`Some_results_of_Galois_theory.tex` (`arXiv:2604.08642`).

## Formalization Notes
None.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_08642

/-! ### Non-Degenerate Intended-Domain Witnesses over `ℚ` -/

private noncomputable def sqrtTwoAlg : AlgebraicClosure ℚ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) Nat.zero_lt_two)

private theorem sqrtTwoAlg_sq : sqrtTwoAlg ^ 2 = 2 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) Nat.zero_lt_two)

private noncomputable def sqrtOnePlusSqrtTwoAlg : AlgebraicClosure ℚ :=
  Classical.choose
    (IsAlgClosed.exists_pow_nat_eq (1 + sqrtTwoAlg) Nat.zero_lt_two)

private theorem sqrtOnePlusSqrtTwoAlg_sq : sqrtOnePlusSqrtTwoAlg ^ 2 = 1 + sqrtTwoAlg :=
  Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (1 + sqrtTwoAlg) Nat.zero_lt_two)

/-- Explicit 2-step radical chain `ℚ ⊂ ℚ(√2) ⊂ ℚ(√2, √(1 + √2))` inside `AlgebraicClosure ℚ`
with characteristic degrees `![2, 2]`. -/
noncomputable def witnessNestedRadicalChainRat : RadicalChain ℚ (AlgebraicClosure ℚ) 2 where
  field := ![⊥, ⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg},
    (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg}) ⊔
      IntermediateField.adjoin ℚ {sqrtOnePlusSqrtTwoAlg}]
  deg := ![2, 2]
  gen := ![sqrtTwoAlg, sqrtOnePlusSqrtTwoAlg]
  base_eq := rfl
  deg_pos := fun i ↦ by fin_cases i <;> decide
  pow_mem := fun i ↦ by
    fin_cases i
    · change sqrtTwoAlg ^ 2 ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      rw [sqrtTwoAlg_sq]
      exact IntermediateField.mem_bot.mpr ⟨2, by simp⟩
    · change sqrtOnePlusSqrtTwoAlg ^ 2 ∈
          (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg} :
            IntermediateField ℚ (AlgebraicClosure ℚ))
      rw [sqrtOnePlusSqrtTwoAlg_sq]
      refine add_mem (one_mem _) ?_
      exact (le_sup_right :
        IntermediateField.adjoin ℚ {sqrtTwoAlg} ≤
          ⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg})
        (IntermediateField.subset_adjoin ℚ {sqrtTwoAlg} rfl)
  step_eq := fun i ↦ by fin_cases i <;> rfl

/-- The 2-step radical chain `witnessNestedRadicalChainRat` admits a normalization inside
`AlgebraicClosure ℚ` along `AlgHom.id ℚ (AlgebraicClosure ℚ)`. -/
theorem witness_exists_normalization_rat :
    ∃ E : NestedNormalRadicalExt ℚ (AlgebraicClosure ℚ) 2,
      IsNormalization (AlgHom.id ℚ (AlgebraicClosure ℚ)) witnessNestedRadicalChainRat E :=
  exists_normalization_self ℚ (AlgebraicClosure ℚ) witnessNestedRadicalChainRat

/-- Every normalization `E` of `witnessNestedRadicalChainRat` has cyclotomic exponent `2` and
solvable top Galois group `E.top ≃ₐ[ℚ] E.top`. -/
theorem witness_normalization_solvable_rat
    (E : NestedNormalRadicalExt ℚ (AlgebraicClosure ℚ) 2)
    (hN : IsNormalization (AlgHom.id ℚ (AlgebraicClosure ℚ)) witnessNestedRadicalChainRat E) :
    E.cyclotomicDeg = 2 ∧ Group.IsSolvable (E.top ≃ₐ[ℚ] E.top) := by
  refine ⟨?_, E.isSolvable_top⟩
  rw [hN.cyclotomicDeg_eq]
  decide

private theorem not_exists_rat_sq_eq_two : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  have hnum : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq' : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    rw [← hq', div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hq
    exact hq
  have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hnum
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have h2_num : 2 ∣ q.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 2, hnat⟩
  have h2_num' := h2_num
  obtain ⟨k, hk⟩ := h2_num'
  have h2_den : 2 ∣ q.den := by
    have h4 : 2 * q.den ^ 2 = 2 * (2 * k ^ 2) := by
      rw [← hnat, hk]
      ring
    have h2 : q.den ^ 2 = 2 * k ^ 2 := Nat.mul_left_cancel (by decide : 0 < 2) h4
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, h2⟩
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2_num h2_den
  rw [q.reduced] at hgcd
  exact absurd hgcd (by decide)

private theorem sqrtTwoAlg_not_mem_bot :
    sqrtTwoAlg ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
  intro h
  rw [IntermediateField.mem_bot] at h
  obtain ⟨q, hq⟩ := h
  have hq2 : algebraMap ℚ (AlgebraicClosure ℚ) (q ^ 2) =
      algebraMap ℚ (AlgebraicClosure ℚ) 2 := by
    rw [map_pow, hq, sqrtTwoAlg_sq]
    simp
  exact not_exists_rat_sq_eq_two ⟨q, (algebraMap ℚ (AlgebraicClosure ℚ)).injective hq2⟩

private theorem mem_adjoin_sqrtTwoAlg_iff (x : AlgebraicClosure ℚ) :
    x ∈ (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg} :
        IntermediateField ℚ (AlgebraicClosure ℚ)) ↔
      ∃ a b : ℚ,
        x = algebraMap ℚ (AlgebraicClosure ℚ) a +
          algebraMap ℚ (AlgebraicClosure ℚ) b * sqrtTwoAlg := by
  let L := AlgebraicClosure ℚ
  let S : Subalgebra ℚ L :=
    { carrier := {y | ∃ a b : ℚ, y = algebraMap ℚ L a + algebraMap ℚ L b * sqrtTwoAlg}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + 2 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        calc
          (algebraMap ℚ L a₁ + algebraMap ℚ L b₁ * sqrtTwoAlg) *
              (algebraMap ℚ L a₂ + algebraMap ℚ L b₂ * sqrtTwoAlg)
            = algebraMap ℚ L a₁ * algebraMap ℚ L a₂ +
                algebraMap ℚ L b₁ * algebraMap ℚ L b₂ * sqrtTwoAlg ^ 2 +
                (algebraMap ℚ L a₁ * algebraMap ℚ L b₂ +
                  algebraMap ℚ L b₁ * algebraMap ℚ L a₂) * sqrtTwoAlg := by ring
          _ = algebraMap ℚ L (a₁ * a₂ + 2 * b₁ * b₂) +
                algebraMap ℚ L (a₁ * b₂ + b₁ * a₂) * sqrtTwoAlg := by
              rw [sqrtTwoAlg_sq]
              simp only [map_add, map_mul, map_ofNat]
              ring
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
        simp only [map_add]
        ring
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun c ↦ ⟨c, 0, by simp⟩ }
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hsup : (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg} : IntermediateField ℚ L) =
        IntermediateField.adjoin ℚ {sqrtTwoAlg} := sup_of_le_right bot_le
    rw [hsup] at hx
    have hint : IsIntegral ℚ sqrtTwoAlg :=
      ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 two_ne_zero, by simp [sqrtTwoAlg_sq]⟩
    have hadj_sub : (IntermediateField.adjoin ℚ ({sqrtTwoAlg} : Set L)).toSubalgebra =
        Algebra.adjoin ℚ ({sqrtTwoAlg} : Set L) :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy
        exact hy ▸ hint.isAlgebraic
    have hx_alg : x ∈ Algebra.adjoin ℚ ({sqrtTwoAlg} : Set L) := by
      rw [← hadj_sub]
      exact hx
    have hle : Algebra.adjoin ℚ ({sqrtTwoAlg} : Set L) ≤ S :=
      Algebra.adjoin_le fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy
        exact hy ▸ ⟨0, 1, by simp⟩
    exact hle hx_alg
  · rintro ⟨a, b, rfl⟩
    have ha : algebraMap ℚ L a ∈
        (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg} : IntermediateField ℚ L) :=
      algebraMap_mem _ a
    have hb : algebraMap ℚ L b ∈
        (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg} : IntermediateField ℚ L) :=
      algebraMap_mem _ b
    have hs : sqrtTwoAlg ∈
        (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg} : IntermediateField ℚ L) :=
      (le_sup_right :
        IntermediateField.adjoin ℚ {sqrtTwoAlg} ≤
          ⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg})
        (IntermediateField.subset_adjoin ℚ {sqrtTwoAlg} rfl)
    exact add_mem ha (mul_mem hb hs)

/-- The intermediate fields of `witnessNestedRadicalChainRat` form a strictly increasing tower
`ℚ ⊂ ℚ(√2) ⊂ ℚ(√2, √(1 + √2))`. -/
theorem witnessNestedRadicalChainRat_strictMono :
    StrictMono witnessNestedRadicalChainRat.field := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  refine lt_of_le_of_ne (witnessNestedRadicalChainRat.monotone (Fin.castSucc_le_succ i)) ?_
  fin_cases i
  · dsimp
    intro heq
    have hmem : sqrtTwoAlg ∈ witnessNestedRadicalChainRat.field 0 := by
      rw [heq]
      exact (le_sup_right :
        IntermediateField.adjoin ℚ {sqrtTwoAlg} ≤
          ⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg})
        (IntermediateField.subset_adjoin ℚ {sqrtTwoAlg} rfl)
    exact sqrtTwoAlg_not_mem_bot hmem
  · dsimp
    intro heq
    have hmem : sqrtOnePlusSqrtTwoAlg ∈
        (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg} :
          IntermediateField ℚ (AlgebraicClosure ℚ)) := by
      change sqrtOnePlusSqrtTwoAlg ∈ witnessNestedRadicalChainRat.field 1
      rw [heq]
      exact (le_sup_right :
        IntermediateField.adjoin ℚ {sqrtOnePlusSqrtTwoAlg} ≤
          (⊥ ⊔ IntermediateField.adjoin ℚ {sqrtTwoAlg}) ⊔
            IntermediateField.adjoin ℚ {sqrtOnePlusSqrtTwoAlg})
        (IntermediateField.subset_adjoin ℚ {sqrtOnePlusSqrtTwoAlg} rfl)
    obtain ⟨a, b, hab⟩ := (mem_adjoin_sqrtTwoAlg_iff sqrtOnePlusSqrtTwoAlg).mp hmem
    let L := AlgebraicClosure ℚ
    have hsq : algebraMap ℚ L (2 * a * b - 1) * sqrtTwoAlg =
        algebraMap ℚ L (1 - a ^ 2 - 2 * b ^ 2) := by
      have h1 : (1 + sqrtTwoAlg : L) =
          (algebraMap ℚ L a + algebraMap ℚ L b * sqrtTwoAlg) ^ 2 := by
        rw [← hab, sqrtOnePlusSqrtTwoAlg_sq]
      have h2 : (algebraMap ℚ L a + algebraMap ℚ L b * sqrtTwoAlg) ^ 2 =
          algebraMap ℚ L (a ^ 2 + 2 * b ^ 2) + algebraMap ℚ L (2 * a * b) * sqrtTwoAlg := by
        calc
          (algebraMap ℚ L a + algebraMap ℚ L b * sqrtTwoAlg) ^ 2
            = algebraMap ℚ L a ^ 2 + algebraMap ℚ L b ^ 2 * sqrtTwoAlg ^ 2 +
                2 * algebraMap ℚ L a * algebraMap ℚ L b * sqrtTwoAlg := by ring
          _ = algebraMap ℚ L (a ^ 2 + 2 * b ^ 2) +
                algebraMap ℚ L (2 * a * b) * sqrtTwoAlg := by
              rw [sqrtTwoAlg_sq]
              simp only [map_add, map_mul, map_pow, map_ofNat]
              ring
      have h3 : 1 + sqrtTwoAlg =
          algebraMap ℚ L (a ^ 2 + 2 * b ^ 2) + algebraMap ℚ L (2 * a * b) * sqrtTwoAlg :=
        h1.trans h2
      calc
        algebraMap ℚ L (2 * a * b - 1) * sqrtTwoAlg
          = (algebraMap ℚ L (a ^ 2 + 2 * b ^ 2) + algebraMap ℚ L (2 * a * b) * sqrtTwoAlg) -
              sqrtTwoAlg - algebraMap ℚ L (a ^ 2 + 2 * b ^ 2) := by
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
            ring
        _ = (1 + sqrtTwoAlg) - sqrtTwoAlg - algebraMap ℚ L (a ^ 2 + 2 * b ^ 2) := by
            rw [← h3]
        _ = algebraMap ℚ L (1 - a ^ 2 - 2 * b ^ 2) := by
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]
            ring
    have h2ab : 2 * a * b = 1 := by
      by_contra hne
      have hne' : 2 * a * b - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hbot : sqrtTwoAlg ∈ (⊥ : IntermediateField ℚ L) := by
        rw [IntermediateField.mem_bot]
        refine ⟨(1 - a ^ 2 - 2 * b ^ 2) / (2 * a * b - 1), ?_⟩
        have hdiv : algebraMap ℚ L (1 - a ^ 2 - 2 * b ^ 2) =
            sqrtTwoAlg * algebraMap ℚ L (2 * a * b - 1) :=
          hsq.symm.trans (mul_comm _ _)
        rw [map_div₀, div_eq_iff ((map_ne_zero_iff (algebraMap ℚ L)
          (algebraMap ℚ L).injective).mpr hne')]
        convert hdiv using 2
      exact sqrtTwoAlg_not_mem_bot hbot
    have h0 : algebraMap ℚ L (1 - a ^ 2 - 2 * b ^ 2) = 0 := by
      rw [← hsq, h2ab, sub_self, map_zero, zero_mul]
    have ha2b2 : a ^ 2 + 2 * b ^ 2 = 1 := by
      have hrat : 1 - a ^ 2 - 2 * b ^ 2 = 0 :=
        (algebraMap ℚ L).injective (h0.trans (map_zero _).symm)
      linarith
    have hneg : (a ^ 2 - 2 * b ^ 2) ^ 2 = -1 := by
      calc
        (a ^ 2 - 2 * b ^ 2) ^ 2 = (a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2 := by ring
        _ = 1 ^ 2 - 2 * 1 ^ 2 := by rw [ha2b2, h2ab]
        _ = -1 := by norm_num
    linarith [sq_nonneg (a ^ 2 - 2 * b ^ 2)]

/-- The polynomial `X ^ 3 - C (2 : ℚ)` is solvable by radicals over `ℚ`. -/
theorem isSolvableByRadicals_X_pow_three_sub_two_rat :
    IsSolvableByRadicals ℚ (X ^ 3 - C (2 : ℚ)) := by
  let L := AlgebraicClosure ℚ
  let P : ℚ[X] := X ^ 3 - C (2 : ℚ)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : L) Nat.zero_lt_two
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : L) (by decide : 0 < 3)
  let ζ : L := (-1 + s) / 2
  have hζ_quad : ζ ^ 2 + ζ + 1 = 0 := by
    calc
      ζ ^ 2 + ζ + 1 = ((-1 + s) / 2) ^ 2 + (-1 + s) / 2 + 1 := rfl
      _ = (s ^ 2 + 3) / 4 := by ring
      _ = 0 := by rw [hs]; norm_num
  have hζ_cube : ζ ^ 3 = 1 := by
    calc
      ζ ^ 3 = (ζ - 1) * (ζ ^ 2 + ζ + 1) + 1 := by ring
      _ = 1 := by rw [hζ_quad, mul_zero, zero_add]
  have hP_fac : P.map (algebraMap ℚ L) =
      (X - C r) * (X - C (r * ζ)) * (X - C (r * ζ ^ 2)) := by
    have hmap : P.map (algebraMap ℚ L) = X ^ 3 - C (2 : L) := by
      simp [P]
    rw [hmap]
    have h1 : (1 + ζ + ζ ^ 2 : L) = ζ ^ 2 + ζ + 1 := by ring
    have h2 : (ζ + ζ ^ 2 + 1 : L) = ζ ^ 2 + ζ + 1 := by ring
    have hc1 : r * (1 + ζ + ζ ^ 2) = 0 := by
      rw [h1, hζ_quad, mul_zero]
    have hc2 : r ^ 2 * (ζ + ζ ^ 2 + ζ ^ 3) = 0 := by
      rw [hζ_cube, h2, hζ_quad, mul_zero]
    have hc3 : r ^ 3 * ζ ^ 3 = 2 := by
      rw [hr, hζ_cube, mul_one]
    calc
      X ^ 3 - C (2 : L)
        = X ^ 3 - C (r * (1 + ζ + ζ ^ 2)) * X ^ 2 +
            C (r ^ 2 * (ζ + ζ ^ 2 + ζ ^ 3)) * X - C (r ^ 3 * ζ ^ 3) := by
          rw [hc1, hc2, hc3, C_0, zero_mul, zero_mul, sub_zero, add_zero]
      _ = (X - C r) * (X - C (r * ζ)) * (X - C (r * ζ ^ 2)) := by
          simp only [map_add, map_mul, map_pow, map_one]
          ring
  let R : RadicalChain ℚ L 2 :=
    { field := ![⊥, ⊥ ⊔ IntermediateField.adjoin ℚ {s},
        (⊥ ⊔ IntermediateField.adjoin ℚ {s}) ⊔ IntermediateField.adjoin ℚ {r}]
      deg := ![2, 3]
      gen := ![s, r]
      base_eq := rfl
      deg_pos := fun i ↦ by fin_cases i <;> decide
      pow_mem := fun i ↦ by
        fin_cases i
        · change s ^ 2 ∈ (⊥ : IntermediateField ℚ L)
          rw [hs]
          exact IntermediateField.mem_bot.mpr ⟨-3, by simp⟩
        · change r ^ 3 ∈ (⊥ ⊔ IntermediateField.adjoin ℚ {s} : IntermediateField ℚ L)
          rw [hr]
          exact (le_sup_left : (⊥ : IntermediateField ℚ L) ≤
            ⊥ ⊔ IntermediateField.adjoin ℚ {s}) (IntermediateField.mem_bot.mpr ⟨2, by simp⟩)
      step_eq := fun i ↦ by fin_cases i <;> rfl }
  have hs_top : s ∈ R.top := R.gen_mem_top 0
  have hr_top : r ∈ R.top := R.gen_mem_top 1
  have h2_top : (2 : L) ∈ R.top := by
    have h2eq : (2 : L) = 1 + 1 := by norm_num
    rw [h2eq]
    exact add_mem (one_mem R.top) (one_mem R.top)
  have hζ_top : ζ ∈ R.top :=
    div_mem (add_mem (neg_mem (one_mem R.top)) hs_top) h2_top
  have hroots_top : P.rootSet L ⊆ R.top := by
    intro x hx
    have hP_ne : P ≠ 0 := X_pow_sub_C_ne_zero (by decide : 0 < 3) (2 : ℚ)
    rw [mem_rootSet_of_ne hP_ne, aeval_def, eval₂_eq_eval_map, hP_fac] at hx
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hx
    rcases hx with (rfl | rfl) | rfl
    · exact hr_top
    · exact mul_mem hr_top hζ_top
    · rw [sq]
      exact mul_mem hr_top (mul_mem hζ_top hζ_top)
  let S : IntermediateField ℚ L := IntermediateField.adjoin ℚ (P.rootSet L)
  have hS_le : S ≤ R.top := IntermediateField.adjoin_le_iff.mpr hroots_top
  have hS_split : IsSplittingField ℚ S P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let e : P.SplittingField ≃ₐ[ℚ] S := (IsSplittingField.algEquiv S P).symm
  rw [isSolvableByRadicals_def, isSolvableByRadicalsIn_def]
  exact ⟨2, R, ⟨(IntermediateField.inclusion hS_le).comp e.toAlgHom⟩⟩

/-- The Galois group `(X ^ 3 - C (2 : ℚ)).SplittingField ≃ₐ[ℚ] (X ^ 3 - C (2 : ℚ)).SplittingField`
is solvable. -/
theorem isSolvable_galoisGroup_X_pow_three_sub_two_rat :
    Group.IsSolvable
      ((X ^ 3 - C (2 : ℚ)).SplittingField ≃ₐ[ℚ] (X ^ 3 - C (2 : ℚ)).SplittingField) :=
  isSolvable_galoisGroup_of_isSolvableByRadicals ℚ (X ^ 3 - C (2 : ℚ))
    isSolvableByRadicals_X_pow_three_sub_two_rat (X ^ 3 - C (2 : ℚ)).SplittingField

private theorem not_exists_rat_cube_eq_two : ¬ ∃ q : ℚ, q ^ 3 = 2 := by
  rintro ⟨q, hq⟩
  have hnum : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq' : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    rw [← hq', div_pow, div_eq_iff (pow_ne_zero 3 hden)] at hq
    exact hq
  have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by
    exact_mod_cast hnum
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have h2_num : 2 ∣ q.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 3, hnat⟩
  have h2_num' := h2_num
  obtain ⟨k, hk⟩ := h2_num'
  have h2_den : 2 ∣ q.den := by
    have h8 : 2 * q.den ^ 3 = 2 * (4 * k ^ 3) := by
      rw [← hnat, hk]
      ring
    have h4 : q.den ^ 3 = 4 * k ^ 3 := Nat.mul_left_cancel (by decide : 0 < 2) h8
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * k ^ 3, by rw [h4]; ring⟩
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2_num h2_den
  rw [q.reduced] at hgcd
  exact absurd hgcd (by decide)

private theorem isUnit_of_natDegree_eq_zero_rat {g : ℚ[X]} (hg0 : g ≠ 0)
    (hg : g.natDegree = 0) : IsUnit g := by
  have hge : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hg
  have hc0 : g.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, C_0] at hge
    exact hg0 hge
  rw [hge]
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)

private theorem irreducible_of_monic_natDegree_le_three {f : ℚ[X]} (hf_mon : f.Monic)
    (hf1 : 1 ≤ f.natDegree) (hf3 : f.natDegree ≤ 3) (hroot : ∀ q : ℚ, ¬ f.IsRoot q) :
    Irreducible f := by
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf_mon.ne_zero)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf_mon.ne_zero)
    have hdeg : a.natDegree + b.natDegree = f.natDegree := by
      rw [← natDegree_mul ha0 hb0, ← hab]
    by_cases ha : a.natDegree = 0
    · exact Or.inl (isUnit_of_natDegree_eq_zero_rat ha0 ha)
    · by_cases hb : b.natDegree = 0
      · exact Or.inr (isUnit_of_natDegree_eq_zero_rat hb0 hb)
      · have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        have has_root : ∀ g : ℚ[X], g.natDegree = 1 → ∃ q : ℚ, g.IsRoot q := by
          intro g hg
          have hge : g = C (g.coeff 1) * X + C (g.coeff 0) :=
            eq_X_add_C_of_natDegree_le_one (by omega)
          have hg1 : g.coeff 1 ≠ 0 := by
            intro h0
            rw [h0, C_0, zero_mul, zero_add] at hge
            have hdeg0 := congrArg natDegree hge
            rw [natDegree_C] at hdeg0
            omega
          refine ⟨-g.coeff 0 / g.coeff 1, ?_⟩
          rw [IsRoot.def]
          conv_lhs =>
            arg 2
            rw [hge]
          rw [eval_add, eval_mul, eval_C, eval_X, eval_C, mul_div_cancel₀ _ hg1, neg_add_cancel]
        rcases h1 with ha1 | hb1
        · obtain ⟨q, hq⟩ := has_root a ha1
          exact False.elim (hroot q (by
            rw [IsRoot.def, hab, eval_mul, IsRoot.def.mp hq, zero_mul]))
        · obtain ⟨q, hq⟩ := has_root b hb1
          exact False.elim (hroot q (by
            rw [IsRoot.def, hab, eval_mul, IsRoot.def.mp hq, mul_zero]))

private theorem irreducible_X_pow_three_sub_two : Irreducible (X ^ 3 - C (2 : ℚ)) := by
  have hdeg : (X ^ 3 - C (2 : ℚ)).natDegree = 3 :=
    natDegree_X_pow_sub_C (n := 3) (a := (2 : ℚ))
  refine irreducible_of_monic_natDegree_le_three (monic_X_pow_sub_C 2 (by decide : 3 ≠ 0))
    (by omega) (by omega) fun q hq ↦ ?_
  rw [IsRoot.def, eval_sub, eval_X_pow, eval_C, sub_eq_zero] at hq
  exact not_exists_rat_cube_eq_two ⟨q, hq⟩

private theorem monic_cyclotomic_three_rat : (X ^ 2 + X + 1 : ℚ[X]).Monic := by
  rw [Monic, leadingCoeff]
  have hdeg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hdeg]
  simp [coeff_X_pow, coeff_X, coeff_one]

private theorem irreducible_cyclotomic_three_rat : Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_monic_natDegree_le_three monic_cyclotomic_three_rat
    (by omega) (by omega) fun q hq ↦ ?_
  rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one] at hq
  have hsq : (2 * q + 1) ^ 2 = -3 := by
    linear_combination 4 * hq
  linarith [sq_nonneg (2 * q + 1)]

private theorem splittingField_X_pow_three_sub_two_data :
    Module.finrank ℚ (X ^ 3 - C (2 : ℚ)).SplittingField = 6 ∧
      ¬ IsMulCommutative
        ((X ^ 3 - C (2 : ℚ)).SplittingField ≃ₐ[ℚ] (X ^ 3 - C (2 : ℚ)).SplittingField) := by
  let P : ℚ[X] := X ^ 3 - C (2 : ℚ)
  let E := P.SplittingField
  have hP_splits : (P.map (algebraMap ℚ E)).Splits := SplittingField.splits P
  have hP_deg : (P.map (algebraMap ℚ E)).degree ≠ 0 := by
    rw [degree_map, degree_X_pow_sub_C (by decide : 0 < 3) (2 : ℚ)]
    decide
  obtain ⟨rE, hrE_eval⟩ := Splits.exists_eval_eq_zero hP_splits hP_deg
  have hrE : rE ^ 3 = algebraMap ℚ E 2 := by
    have h := hrE_eval
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
    exact h
  have hcyc_splits : ((X ^ 3 - 1 : ℚ[X]).map (algebraMap ℚ E)).Splits :=
    splits_X_pow_sub_one_of_X_pow_sub_C (algebraMap ℚ E) 3 (by norm_num) hP_splits
  have hquad_splits : ((X ^ 2 + X + 1 : ℚ[X]).map (algebraMap ℚ E)).Splits := by
    have hdvd : (X ^ 2 + X + 1 : ℚ[X]) ∣ (X ^ 3 - 1 : ℚ[X]) :=
      ⟨X - 1, by ring⟩
    exact Splits.of_dvd hcyc_splits
      (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero (by decide : 0 < 3) (1 : ℚ)))
      (Polynomial.map_dvd (algebraMap ℚ E) hdvd)
  have hquad_deg : ((X ^ 2 + X + 1 : ℚ[X]).map (algebraMap ℚ E)).degree ≠ 0 := by
    rw [degree_map]
    have hne : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := monic_cyclotomic_three_rat.ne_zero
    have hdeg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree hne, hdeg]
    decide
  obtain ⟨ζE, hζE_eval⟩ := Splits.exists_eval_eq_zero hquad_splits hquad_deg
  have hζE : ζE ^ 2 + ζE + 1 = 0 := by
    simpa [eval_add, eval_pow, eval_X, eval_one] using hζE_eval
  have hζE_cube : ζE ^ 3 = 1 := by
    calc
      ζE ^ 3 = (ζE - 1) * (ζE ^ 2 + ζE + 1) + 1 := by ring
      _ = 1 := by rw [hζE, mul_zero, zero_add]
  have hmin_r : minpoly ℚ rE = P := by
    refine (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_three_sub_two ?_
      (monic_X_pow_sub_C 2 (by decide : 3 ≠ 0))).symm
    simp [P, hrE]
  have hmin_ζ : minpoly ℚ ζE = X ^ 2 + X + 1 := by
    refine (minpoly.eq_of_irreducible_of_monic irreducible_cyclotomic_three_rat ?_
      monic_cyclotomic_three_rat).symm
    simp [hζE]
  let Fr : IntermediateField ℚ E := IntermediateField.adjoin ℚ {rE}
  let Fζ : IntermediateField ℚ E := IntermediateField.adjoin ℚ {ζE}
  have hfin_r : Module.finrank ℚ Fr = 3 := by
    rw [IntermediateField.adjoin.finrank ⟨P, monic_X_pow_sub_C 2 (by decide : 3 ≠ 0),
      by simp [P, hrE]⟩, hmin_r, natDegree_X_pow_sub_C]
  have hfin_ζ : Module.finrank ℚ Fζ = 2 := by
    rw [IntermediateField.adjoin.finrank ⟨X ^ 2 + X + 1, monic_cyclotomic_three_rat,
      by simp [hζE]⟩, hmin_ζ]
    compute_degree!
  have h3_dvd : 3 ∣ Module.finrank ℚ E := by
    rw [← hfin_r]
    exact ⟨Module.finrank Fr E, (Module.finrank_mul_finrank ℚ Fr E).symm⟩
  have h2_dvd : 2 ∣ Module.finrank ℚ E := by
    rw [← hfin_ζ]
    exact ⟨Module.finrank Fζ E, (Module.finrank_mul_finrank ℚ Fζ E).symm⟩
  have hP_fac : P.map (algebraMap ℚ E) =
      (X - C rE) * (X - C (rE * ζE)) * (X - C (rE * ζE ^ 2)) := by
    have hmap : P.map (algebraMap ℚ E) = X ^ 3 - C (algebraMap ℚ E 2) := by
      simp [P]
    rw [hmap]
    have h1 : (1 + ζE + ζE ^ 2 : E) = ζE ^ 2 + ζE + 1 := by ring
    have h2 : (ζE + ζE ^ 2 + 1 : E) = ζE ^ 2 + ζE + 1 := by ring
    have hc1 : rE * (1 + ζE + ζE ^ 2) = 0 := by
      rw [h1, hζE, mul_zero]
    have hc2 : rE ^ 2 * (ζE + ζE ^ 2 + ζE ^ 3) = 0 := by
      rw [hζE_cube, h2, hζE, mul_zero]
    have hc3 : rE ^ 3 * ζE ^ 3 = algebraMap ℚ E 2 := by
      rw [hrE, hζE_cube, mul_one]
    calc
      X ^ 3 - C (algebraMap ℚ E 2)
        = X ^ 3 - C (rE * (1 + ζE + ζE ^ 2)) * X ^ 2 +
            C (rE ^ 2 * (ζE + ζE ^ 2 + ζE ^ 3)) * X - C (rE ^ 3 * ζE ^ 3) := by
          rw [hc1, hc2, hc3, C_0, zero_mul, zero_mul, sub_zero, add_zero]
      _ = (X - C rE) * (X - C (rE * ζE)) * (X - C (rE * ζE ^ 2)) := by
          simp only [map_add, map_mul, map_pow, map_one]
          ring
  have hsup_top : Fr ⊔ Fζ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Algebra.adjoin ℚ (P.rootSet E) :=
      (IsSplittingField.adjoin_rootSet E P) ▸ (Algebra.mem_top : y ∈ (⊤ : Subalgebra ℚ E))
    have hle : Algebra.adjoin ℚ (P.rootSet E) ≤ (Fr ⊔ Fζ).toSubalgebra := by
      refine Algebra.adjoin_le fun x hx ↦ ?_
      rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by decide : 0 < 3) (2 : ℚ)),
        aeval_def, eval₂_eq_eval_map, hP_fac] at hx
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hx
      have hr_mem : rE ∈ Fr ⊔ Fζ :=
        (le_sup_left : Fr ≤ Fr ⊔ Fζ) (IntermediateField.subset_adjoin ℚ {rE} rfl)
      have hζ_mem : ζE ∈ Fr ⊔ Fζ :=
        (le_sup_right : Fζ ≤ Fr ⊔ Fζ) (IntermediateField.subset_adjoin ℚ {ζE} rfl)
      rcases hx with (rfl | rfl) | rfl
      · exact hr_mem
      · exact mul_mem hr_mem hζ_mem
      · rw [sq]
        exact mul_mem hr_mem (mul_mem hζ_mem hζ_mem)
    exact hle hy
  have hfin_le : Module.finrank ℚ E ≤ 6 := by
    have htop1 : Module.finrank ↥(Fr ⊔ Fζ) E = 1 := by
      rw [hsup_top]
      exact IntermediateField.finrank_top
    have h1 : Module.finrank ℚ E = Module.finrank ℚ ↥(Fr ⊔ Fζ) := by
      rw [← Module.finrank_mul_finrank ℚ ↥(Fr ⊔ Fζ) E, htop1, mul_one]
    have h2 : Module.finrank ℚ ↥(Fr ⊔ Fζ) ≤ 3 * 2 := by
      simpa [hfin_r, hfin_ζ] using IntermediateField.finrank_sup_le Fr Fζ
    omega
  have hfin_pos : 0 < Module.finrank ℚ E := Module.finrank_pos
  have hfin_eq : Module.finrank ℚ E = 6 := by omega
  refine ⟨hfin_eq, fun hcomm ↦ ?_⟩
  have hint_r : IsIntegral ℚ rE := Algebra.IsIntegral.isIntegral rE
  let pb : PowerBasis ℚ Fr := IntermediateField.adjoin.powerBasis hint_r
  have hpb_aeval : aeval pb.gen P = 0 := by
    have hval := (aeval_algHom_apply Fr.val pb.gen P).symm
    have hr_aeval : aeval (Fr.val pb.gen) P = 0 := by
      change aeval rE P = 0
      simp [P, hrE]
    exact Fr.val.injective (hval.trans (hr_aeval.trans (map_zero Fr.val).symm))
  have hmin_pb : minpoly ℚ pb.gen = P :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_three_sub_two hpb_aeval
      (monic_X_pow_sub_C 2 (by decide : 3 ≠ 0))).symm
  have haeval_rζ : aeval (rE * ζE) (minpoly ℚ pb.gen) = 0 := by
    rw [hmin_pb]
    have hpow : (rE * ζE) ^ 3 = algebraMap ℚ E 2 := by
      rw [mul_pow, hrE, hζE_cube, mul_one]
    simp [P, hpow]
  let gHom : E →ₐ[ℚ] E := AlgHom.liftNormal (pb.lift (rE * ζE) haeval_rζ) E
  have hsurj : Function.Surjective gHom.toLinearMap :=
    LinearMap.injective_iff_surjective.mp gHom.toRingHom.injective
  let g : E ≃ₐ[ℚ] E := AlgEquiv.ofBijective gHom ⟨gHom.injective, hsurj⟩
  have hgr : gHom rE = rE * ζE := by
    have hr_gen : rE = algebraMap Fr E pb.gen := rfl
    rw [hr_gen, AlgHom.liftNormal_commutes]
    exact pb.lift_gen (rE * ζE) haeval_rζ
  have hE_norm : IsNormalExt ℚ E :=
    (isNormalExt_def ℚ E).mpr
      ⟨IsSplittingField.finiteDimensional E P, P,
        irreducible_X_pow_three_sub_two.separable, inferInstance⟩
  have hfix_eq : (Fr.map g.toAlgHom).fixingSubgroup = Fr.fixingSubgroup := by
    ext h
    simp only [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun hh b hb ↦ ?_, fun hh b hb ↦ ?_⟩
    · have hcom : g * h = h * g := hcomm.1.comm g h
      have hgh : g (h b) = g b := by
        calc
          g (h b) = (g * h) b := rfl
          _ = (h * g) b := by rw [hcom]
          _ = h (g b) := rfl
          _ = g b := hh b hb
      exact g.injective hgh
    · have hcom : h * g = g * h := hcomm.1.comm h g
      calc
        h (g b) = (h * g) b := rfl
        _ = (g * h) b := by rw [hcom]
        _ = g (h b) := rfl
        _ = g b := by rw [hh b hb]
  have hmap_eq : Fr.map g.toAlgHom = Fr :=
    fixingSubgroup_injective_of_isNormalExt ℚ E hE_norm hfix_eq
  have hrζ_mem : rE * ζE ∈ Fr := by
    rw [← hmap_eq, IntermediateField.mem_map]
    exact ⟨rE, IntermediateField.subset_adjoin ℚ {rE} rfl, hgr⟩
  have hr_ne : rE ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hrE
    have h2 : (2 : ℚ) = 0 := (algebraMap ℚ E).injective (hrE.symm.trans (map_zero _).symm)
    norm_num at h2
  have hζ_mem : ζE ∈ Fr := by
    have hinv : rE⁻¹ ∈ Fr := inv_mem (IntermediateField.subset_adjoin ℚ {rE} rfl)
    have hmul : rE⁻¹ * (rE * ζE) ∈ Fr := mul_mem hinv hrζ_mem
    rwa [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul] at hmul
  have hle : Fζ ≤ Fr :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζ_mem)
  have hdvd23 : 2 ∣ 3 := by
    rw [← hfin_ζ, ← hfin_r]
    exact IntermediateField.finrank_dvd_of_le_right hle
  exact absurd hdvd23 (by decide)

/-- The splitting field of `X ^ 3 - C (2 : ℚ)` over `ℚ` has degree `6`. -/
theorem finrank_splittingField_X_pow_three_sub_two_rat :
    Module.finrank ℚ (X ^ 3 - C (2 : ℚ)).SplittingField = 6 :=
  splittingField_X_pow_three_sub_two_data.1

/-- The Galois group `(X ^ 3 - C (2 : ℚ)).SplittingField ≃ₐ[ℚ] (X ^ 3 - C (2 : ℚ)).SplittingField`
is non-abelian (isomorphic to `S_3`). -/
theorem not_isMulCommutative_galoisGroup_X_pow_three_sub_two_rat :
    ¬ IsMulCommutative
      ((X ^ 3 - C (2 : ℚ)).SplittingField ≃ₐ[ℚ] (X ^ 3 - C (2 : ℚ)).SplittingField) :=
  splittingField_X_pow_three_sub_two_data.2

end Papers.arxiv_2604_08642
