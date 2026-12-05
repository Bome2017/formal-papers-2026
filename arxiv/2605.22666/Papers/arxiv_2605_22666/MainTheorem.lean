module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2605_22666.Examples

import Papers.arxiv_2605_22666.HoloToPoly
import Papers.arxiv_2605_22666.IdenticalSampling
import Papers.arxiv_2605_22666.NNToHolo
import Papers.arxiv_2605_22666.PolyToNN

/-!
# Qualitative and Quantitative Equivalence of Holographic, Polynomial, and Neural Complexity

Synthesis of the cyclic quantitative conversions and pairwise qualitative equivalences among
holography, identically sampled holography, bounded-degree polynomial structure in coordinate linear
forms, and bounded-Lipschitz neural-network representability for fuzzy Boolean functions
$f : \{0, 1\}^n \to [0, 1]$, together with dimension-independent nonlinear positive witnesses and
end-to-end parity impossibility lower bounds across all complexity regimes.

## Main declarations

- **Cyclic qualitative implications (`BooleanFunction`)**:
  - `BooleanFunction.qualitativelyImplies_isHolographic_hasPolynomialProperty`
  - `BooleanFunction.qualitativelyImplies_hasPolynomialProperty_hasBoundedNNProperty`
  - `BooleanFunction.qualitativelyImplies_isHolographic_hasBoundedNNProperty`
  - `BooleanFunction.qualitativelyImplies_hasPolynomialProperty_isHolographic`
  - `BooleanFunction.qualitativelyImplies_hasBoundedNNProperty_hasPolynomialProperty`
- **Pairwise qualitative equivalences (`BooleanFunction`)**:
  - `BooleanFunction.qualitativelyEquivalent_isHolographic_hasPolynomialProperty`
  - `BooleanFunction.qualitativelyEquivalent_hasPolynomialProperty_hasBoundedNNProperty`
  - `BooleanFunction.qualitativelyEquivalent_isHolographic_hasBoundedNNProperty`
  - `BooleanFunction.qualitativelyEquivalent_isIdSampledHolographic_hasPolynomialProperty`
  - `BooleanFunction.qualitativelyEquivalent_isIdSampledHolographic_hasBoundedNNProperty`
- **Main theorem (`BooleanFunction`)**:
  - `BooleanFunction.holographic_polynomial_neural_main`: combined qualitative equivalence and
    explicit quantitative three-way cycle among holography, the polynomial property, and the bounded
    neural-network property.
- **Dimension-independent nonlinear positive family (`BooleanFunction`)**:
  - `BooleanFunction.squaredAvgFun`, `BooleanFunction.squaredAvgFun_def`,
    `BooleanFunction.squaredAvgFun_zero`, `BooleanFunction.squaredAvgFun_false`,
    `BooleanFunction.squaredAvgFun_true`, `BooleanFunction.squaredAvgFun_update_false_true`,
    `BooleanFunction.squaredAvgFun_comp_equiv`, `BooleanFunction.isFuzzyBoolean_squaredAvgFun`.
  - `BooleanFunction.hasPolynomialProperty_squaredAvgFun`,
    `BooleanFunction.exists_hasBoundedNNProperty_squaredAvgFun`,
    `BooleanFunction.exists_isIdSampledHolographic_squaredAvgFun`,
    `BooleanFunction.squaredAvgFun_intended_domain`.
- **End-to-end parity lower bounds (`BooleanFunction`)**:
  - `BooleanFunction.not_isIdSampledHolographic_parityFun`,
    `BooleanFunction.exists_not_hasBoundedNNProperty_parityFun`,
    `BooleanFunction.exists_not_hasPolynomialProperty_parityFun`.

## Source correspondence

Formalized from Balázs Szegedy, *"Holographic functions and neural networks"*,
`arXiv:2605.22666v1` (`holoarxiv.tex`):

- Section 1 (`\label{thm:main}`, lines 211–235):
  - Cyclic qualitative implications:
    `BooleanFunction.qualitativelyImplies_isHolographic_hasPolynomialProperty`,
    `BooleanFunction.qualitativelyImplies_hasPolynomialProperty_hasBoundedNNProperty`,
    `BooleanFunction.qualitativelyImplies_isHolographic_hasBoundedNNProperty`,
    `BooleanFunction.qualitativelyImplies_hasPolynomialProperty_isHolographic`,
    `BooleanFunction.qualitativelyImplies_hasBoundedNNProperty_hasPolynomialProperty`.
  - Pairwise qualitative equivalences and combined quantitative theorem:
    `BooleanFunction.qualitativelyEquivalent_isHolographic_hasPolynomialProperty`,
    `BooleanFunction.qualitativelyEquivalent_hasPolynomialProperty_hasBoundedNNProperty`,
    `BooleanFunction.qualitativelyEquivalent_isHolographic_hasBoundedNNProperty`,
    `BooleanFunction.holographic_polynomial_neural_main`.
- Section 7 combined
  with Section 1:
  `BooleanFunction.qualitativelyEquivalent_isIdSampledHolographic_hasPolynomialProperty`,
  `BooleanFunction.qualitativelyEquivalent_isIdSampledHolographic_hasBoundedNNProperty`.
- Section 2 (`Elementary examples`, parity non-example) combined with `\label{thm:main}`:
  `BooleanFunction.not_isIdSampledHolographic_parityFun`,
  `BooleanFunction.exists_not_hasBoundedNNProperty_parityFun`,
  `BooleanFunction.exists_not_hasPolynomialProperty_parityFun`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace BooleanFunction

open scoped BigOperators

/-! ### 1. Cyclic Qualitative Implications -/

section QualitativeImplications

/-- The holographic property qualitatively implies the polynomial property on fuzzy Boolean
functions. -/
theorem qualitativelyImplies_isHolographic_hasPolynomialProperty :
    QualitativelyImplies IsHolographic HasPolynomialProperty := by
  rw [qualitativelyImplies_def]
  intro ε hε
  let δ : ℝ := min (ε / 3) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have h3δ_le : 3 * δ ≤ ε := by
    have hle : δ ≤ ε / 3 := min_le_left (ε / 3) (1 / 2)
    linarith
  refine ⟨δ, hδ_pos, fun K ↦ ⟨holoPolyBound K δ, ?_⟩⟩
  intro _ _ _ hf hholo
  exact (hholo.hasPolynomialProperty hδ_pos hf).mono le_rfl h3δ_le

/-- The polynomial property qualitatively implies the bounded neural-network property on fuzzy
Boolean functions. -/
theorem qualitativelyImplies_hasPolynomialProperty_hasBoundedNNProperty :
    QualitativelyImplies HasPolynomialProperty HasBoundedNNProperty := by
  rw [qualitativelyImplies_def]
  intro ε hε
  refine ⟨ε, hε, fun K ↦ ?_⟩
  obtain ⟨K', hK'⟩ := exists_hasBoundedNNProperty_of_hasPolynomialProperty K
  exact ⟨K', fun {_} _ {_} hf hpoly ↦ hK' hf hpoly⟩

/-- The holographic property qualitatively implies the bounded neural-network property on fuzzy
Boolean functions. -/
theorem qualitativelyImplies_isHolographic_hasBoundedNNProperty :
    QualitativelyImplies IsHolographic HasBoundedNNProperty :=
  qualitativelyImplies_isHolographic_hasPolynomialProperty.trans
    qualitativelyImplies_hasPolynomialProperty_hasBoundedNNProperty

/-- The polynomial property qualitatively implies the holographic property on fuzzy Boolean
functions. -/
theorem qualitativelyImplies_hasPolynomialProperty_isHolographic :
    QualitativelyImplies HasPolynomialProperty IsHolographic :=
  qualitativelyImplies_hasPolynomialProperty_hasBoundedNNProperty.trans
    qualitativelyImplies_hasBoundedNNProperty_isHolographic

/-- The bounded neural-network property qualitatively implies the polynomial property on fuzzy
Boolean functions. -/
theorem qualitativelyImplies_hasBoundedNNProperty_hasPolynomialProperty :
    QualitativelyImplies HasBoundedNNProperty HasPolynomialProperty :=
  qualitativelyImplies_hasBoundedNNProperty_isHolographic.trans
    qualitativelyImplies_isHolographic_hasPolynomialProperty

end QualitativeImplications

/-! ### 2. Pairwise Qualitative Equivalences -/

section QualitativeEquivalences

/-- Qualitative equivalence between the holographic property and the polynomial property on fuzzy
Boolean functions. -/
theorem qualitativelyEquivalent_isHolographic_hasPolynomialProperty :
    QualitativelyEquivalent IsHolographic HasPolynomialProperty := by
  rw [qualitativelyEquivalent_def]
  exact ⟨qualitativelyImplies_isHolographic_hasPolynomialProperty,
    qualitativelyImplies_hasPolynomialProperty_isHolographic⟩

/-- Qualitative equivalence between the polynomial property and the bounded neural-network property
on fuzzy Boolean functions. -/
theorem qualitativelyEquivalent_hasPolynomialProperty_hasBoundedNNProperty :
    QualitativelyEquivalent HasPolynomialProperty HasBoundedNNProperty := by
  rw [qualitativelyEquivalent_def]
  exact ⟨qualitativelyImplies_hasPolynomialProperty_hasBoundedNNProperty,
    qualitativelyImplies_hasBoundedNNProperty_hasPolynomialProperty⟩

/-- Qualitative equivalence between the holographic property and the bounded neural-network property
on fuzzy Boolean functions. -/
theorem qualitativelyEquivalent_isHolographic_hasBoundedNNProperty :
    QualitativelyEquivalent IsHolographic HasBoundedNNProperty :=
  qualitativelyEquivalent_isHolographic_hasPolynomialProperty.trans
    qualitativelyEquivalent_hasPolynomialProperty_hasBoundedNNProperty

/-- Qualitative equivalence between identically sampled holography and the polynomial property on
fuzzy Boolean functions. -/
theorem qualitativelyEquivalent_isIdSampledHolographic_hasPolynomialProperty :
    QualitativelyEquivalent IsIdSampledHolographic HasPolynomialProperty :=
  qualitativelyEquivalent_isIdSampledHolographic_isHolographic.trans
    qualitativelyEquivalent_isHolographic_hasPolynomialProperty

/-- Qualitative equivalence between identically sampled holography and the bounded neural-network
property on fuzzy Boolean functions. -/
theorem qualitativelyEquivalent_isIdSampledHolographic_hasBoundedNNProperty :
    QualitativelyEquivalent IsIdSampledHolographic HasBoundedNNProperty :=
  qualitativelyEquivalent_isIdSampledHolographic_isHolographic.trans
    qualitativelyEquivalent_isHolographic_hasBoundedNNProperty

end QualitativeEquivalences

/-! ### 3. Combined Quantitative and Qualitative Main Theorem -/

section MainTheorem

/-- **Main equivalence theorem for fuzzy Boolean complexity**: the holographic property, the
polynomial property, and the bounded neural-network property are pairwise qualitatively equivalent,
with explicit dimension-independent quantitative conversions:
1. every `(k, ε)`-holographic fuzzy Boolean function (`ε ∈ (0, 1)`) has the `(K₁, 3 * ε)`-polynomial
   property for a bound `K₁ = K₁(k, ε)`;
2. every fuzzy Boolean function with the `(K, ε)`-polynomial property has the `(K₂, ε)`-bounded
   neural-network property for a bound `K₂ = K₂(K)`;
3. every function on `{0, 1}^n` (`0 < n`) with the `(K, ε)`-bounded neural-network property
   (`ε ∈ (0, 1)`) is `(K₃, 3 * ε)`-holographic for a bound `K₃ = K₃(K, ε)`. -/
theorem holographic_polynomial_neural_main :
    QualitativelyEquivalent IsHolographic HasPolynomialProperty ∧
      QualitativelyEquivalent HasPolynomialProperty HasBoundedNNProperty ∧
      QualitativelyEquivalent IsHolographic HasBoundedNNProperty ∧
      (∀ (k : ℕ) {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ K₁ : ℕ, ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ},
          IsFuzzyBoolean f → IsHolographic k ε f → HasPolynomialProperty K₁ (3 * ε) f) ∧
      (∀ K : ℕ,
        ∃ K₂ : ℕ, ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ} {ε : ℝ},
          IsFuzzyBoolean f → HasPolynomialProperty K ε f → HasBoundedNNProperty K₂ ε f) ∧
      (∀ (K : ℕ) {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ K₃ : ℕ, ∀ {n : ℕ}, 0 < n → ∀ {f : (Fin n → Bool) → ℝ},
          HasBoundedNNProperty K ε f → IsHolographic K₃ (3 * ε) f) :=
  ⟨qualitativelyEquivalent_isHolographic_hasPolynomialProperty,
    qualitativelyEquivalent_hasPolynomialProperty_hasBoundedNNProperty,
    qualitativelyEquivalent_isHolographic_hasBoundedNNProperty,
    fun k {_} hε ↦ exists_hasPolynomialProperty_of_isHolographic k hε,
    exists_hasBoundedNNProperty_of_hasPolynomialProperty,
    fun K {_} hε ↦ exists_isHolographic_of_hasBoundedNNProperty K hε⟩

end MainTheorem

/-! ### 4. Dimension-Independent Nonlinear Positive Family (`squaredAvgFun`) -/

section SquaredAvgFun

/-- Dimension-independent nonlinear symmetric fuzzy Boolean family
`squaredAvgFun n x = ((n : ℝ)⁻¹ * ∑ i, boolToReal (x i)) ^ 2` on `{0, 1}^n` (`0` when `n = 0`). -/
def squaredAvgFun (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if n = 0 then 0 else ((n : ℝ)⁻¹ * ∑ i : Fin n, boolToReal (x i)) ^ 2

/-- Unfolding lemma for `squaredAvgFun`. -/
lemma squaredAvgFun_def (n : ℕ) (x : Fin n → Bool) :
    squaredAvgFun n x =
      if n = 0 then 0 else ((n : ℝ)⁻¹ * ∑ i : Fin n, boolToReal (x i)) ^ 2 := by rfl

@[simp, grind =]
lemma squaredAvgFun_zero (x : Fin 0 → Bool) : squaredAvgFun 0 x = 0 := by
  rw [squaredAvgFun_def]
  simp only [↓reduceIte]

@[simp, grind =]
lemma squaredAvgFun_false (n : ℕ) : squaredAvgFun n (fun _ ↦ false) = 0 := by
  rw [squaredAvgFun_def]
  split_ifs
  · rfl
  · simp only [boolToReal_false, Finset.sum_const_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]

/-- In positive dimension `0 < n`, `squaredAvgFun n` evaluates to `1` on the all-`true` input. -/
theorem squaredAvgFun_true {n : ℕ} (hn : 0 < n) : squaredAvgFun n (fun _ ↦ true) = 1 := by
  have hn0 : n ≠ 0 := hn.ne'
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [squaredAvgFun_def]
  simp only [hn0, ↓reduceIte, boolToReal_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hnr, one_pow]

/-- Evaluating `squaredAvgFun n` at the indicator of a single `true` coordinate `i : Fin n` yields
`1 / (n : ℝ) ^ 2`. -/
theorem squaredAvgFun_update_false_true {n : ℕ} (i : Fin n) :
    squaredAvgFun n (Function.update (fun _ ↦ false) i true) = 1 / (n : ℝ) ^ 2 := by
  have hn0 : n ≠ 0 := i.pos.ne'
  rw [squaredAvgFun_def]
  simp only [hn0, ↓reduceIte]
  have hsum : (∑ j : Fin n, boolToReal (Function.update (fun _ : Fin n ↦ false) i true j)) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp only [Function.update_self, boolToReal_true]
    · intro j _ hji
      simp only [Function.update_of_ne hji, boolToReal_false]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hsum, mul_one, inv_pow, one_div]

/-- `squaredAvgFun n` is invariant under arbitrary coordinate permutations
`σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem squaredAvgFun_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    squaredAvgFun n (x ∘ σ) = squaredAvgFun n x := by
  rw [squaredAvgFun_def, squaredAvgFun_def]
  split_ifs
  · rfl
  · congr 2
    exact Equiv.sum_comp σ (fun i ↦ boolToReal (x i))

/-- `squaredAvgFun n` is fuzzy Boolean in every dimension `n : ℕ`. -/
theorem isFuzzyBoolean_squaredAvgFun (n : ℕ) : IsFuzzyBoolean (squaredAvgFun n) := by
  rw [isFuzzyBoolean_iff]
  intro x
  rw [squaredAvgFun_def]
  split_ifs with hn
  · exact ⟨le_rfl, zero_le_one⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have havg_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, boolToReal (x i) :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ boolToReal_nonneg (x i))
    have hsum_le : ∑ i : Fin n, boolToReal (x i) ≤ (n : ℝ) := by
      calc ∑ i : Fin n, boolToReal (x i)
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ boolToReal_le_one (x i)
        _ = (n : ℝ) := by simp
    have havg_le_one : (n : ℝ)⁻¹ * ∑ i : Fin n, boolToReal (x i) ≤ 1 := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, boolToReal (x i)
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
    exact ⟨sq_nonneg _, by nlinarith⟩

/-- Exact degree-`2` polynomial representation of `squaredAvgFun n`: for every `n : ℕ` and
`0 ≤ ε`, `squaredAvgFun n` satisfies `HasPolynomialProperty 2 ε` via a single uniform coordinate
linear form `L(x) = (1 / n) ∑_i x_i` and `p(y) = y ^ 2`. -/
theorem hasPolynomialProperty_squaredAvgFun (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    HasPolynomialProperty 2 ε (squaredAvgFun n) := by
  rw [hasPolynomialProperty_def]
  let w : Fin 1 → Fin n → ℝ := fun _ _ ↦ (n : ℝ)⁻¹
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2
  refine ⟨1, ⟨le_rfl, by omega⟩, w, p, ?_, ?_, ?_, fun x ↦ ?_⟩
  · intro _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum : ∑ _j : Fin n, |(n : ℝ)⁻¹| = 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr hn_pos.le), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
      dsimp only [w]
      rw [hsum]
      norm_num
  · calc (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).totalDegree
        ≤ 2 * (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ = 2 := by rw [MvPolynomial.totalDegree_X, mul_one]
  · calc mvPolyL1Norm (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ)
        ≤ mvPolyL1Norm (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2 :=
          mvPolyL1Norm_pow_le _ _
      _ = 1 := by rw [mvPolyL1Norm_X, one_pow]
      _ ≤ 2 := by norm_num
  · have heval : MvPolynomial.eval (fun i ↦ coordLinearForm (w i) x) p = squaredAvgFun n x := by
      dsimp only [p, w]
      rw [map_pow, MvPolynomial.eval_X, coordLinearForm_def, ← Finset.mul_sum, squaredAvgFun_def]
      split_ifs with hn
      · subst hn
        simp
      · rfl
    rw [heval, sub_self, abs_zero]
    exact hε

/-- Uniform neural-network complexity bound for `squaredAvgFun`: there exists a single constant
`K_nn : ℕ` (independent of both `n` and `ε`) such that `squaredAvgFun n` satisfies
`HasBoundedNNProperty K_nn ε` for all `n ≥ 2` and `ε > 0`. -/
theorem exists_hasBoundedNNProperty_squaredAvgFun :
    ∃ K_nn : ℕ, ∀ n ≥ 2, ∀ ε > 0, HasBoundedNNProperty K_nn ε (squaredAvgFun n) := by
  obtain ⟨K_nn, hK_nn⟩ := exists_hasBoundedNNProperty_of_hasPolynomialProperty 2
  exact ⟨K_nn, fun n _ ε hε ↦
    hK_nn (isFuzzyBoolean_squaredAvgFun n) (hasPolynomialProperty_squaredAvgFun n hε.le)⟩

/-- Dimension-independent holographic sample bound for `squaredAvgFun`: for every `ε ∈ (0, 1)`,
there exists `k_holo : ℕ` (depending only on `ε`, independent of `n`) such that `squaredAvgFun n`
is both identically sampled `(k_holo, ε)`-holographic and `(k_holo, ε)`-holographic for every
`n ≥ 2`. -/
theorem exists_isIdSampledHolographic_squaredAvgFun {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k_holo : ℕ, ∀ n ≥ 2,
      IsIdSampledHolographic k_holo ε (squaredAvgFun n) ∧
        IsHolographic k_holo ε (squaredAvgFun n) := by
  have hImp : QualitativelyImplies HasPolynomialProperty IsIdSampledHolographic :=
    qualitativelyImplies_hasPolynomialProperty_isHolographic.trans
      qualitativelyImplies_isHolographic_isIdSampledHolographic
  rw [qualitativelyImplies_def] at hImp
  obtain ⟨δ, hδ_pos, hK⟩ := hImp ε hε.1
  obtain ⟨k_holo, hk_holo⟩ := hK 2
  refine ⟨k_holo, fun n hn ↦ ?_⟩
  have hid : IsIdSampledHolographic k_holo ε (squaredAvgFun n) :=
    hk_holo (by omega) (isFuzzyBoolean_squaredAvgFun n)
      (hasPolynomialProperty_squaredAvgFun n hδ_pos.le)
  exact ⟨hid, hid.isHolographic⟩

/-- Joint intended-domain benchmark for `squaredAvgFun n` (`2 ≤ n`, `ε ∈ (0, 1)`): `squaredAvgFun n`
is fuzzy Boolean, symmetric under all coordinate permutations, attains at least three strictly
separated values `0 < 1 / n ^ 2 < 1` in `[0, 1]`, and satisfies `HasPolynomialProperty 2 ε`. -/
theorem squaredAvgFun_intended_domain {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsFuzzyBoolean (squaredAvgFun n) ∧
      squaredAvgFun n (fun _ ↦ false) = 0 ∧
      squaredAvgFun n (fun _ ↦ true) = 1 ∧
      squaredAvgFun n (Function.update (fun _ ↦ false) ⟨0, by omega⟩ true) =
        1 / (n : ℝ) ^ 2 ∧
      0 < 1 / (n : ℝ) ^ 2 ∧
      1 / (n : ℝ) ^ 2 < 1 ∧
      (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool),
        squaredAvgFun n (x ∘ σ) = squaredAvgFun n x) ∧
      HasPolynomialProperty 2 ε (squaredAvgFun n) := by
  have hn_pos : 0 < n := by omega
  have hn_two : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsq_gt_one : (1 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
  exact ⟨isFuzzyBoolean_squaredAvgFun n,
    squaredAvgFun_false n,
    squaredAvgFun_true hn_pos,
    squaredAvgFun_update_false_true ⟨0, by omega⟩,
    by positivity,
    (div_lt_one (by positivity)).mpr hsq_gt_one,
    squaredAvgFun_comp_equiv,
    hasPolynomialProperty_squaredAvgFun n hε.1.le⟩

end SquaredAvgFun

/-! ### 5. End-to-End Parity Impossibility Transfer -/

section ParityLowerBounds

/-- Whenever `k < n` and `ε < 1 / 2`, the parity function `parityFun n` is not identically sampled
`(k, ε)`-holographic. -/
theorem not_isIdSampledHolographic_parityFun {k n : ℕ} {ε : ℝ}
    (hkn : k < n) (hε : ε < 1 / 2) :
    ¬ IsIdSampledHolographic k ε (parityFun n) :=
  fun h ↦ not_isHolographic_parityFun hkn hε h.isHolographic

/-- **Parity impossibility for bounded Lipschitz neural networks**: for every complexity bound
`K : ℕ` and accuracy `ε ∈ (0, 1 / 6)`, there exists a dimension threshold `N₀ : ℕ` such that for
all `n ≥ N₀`, `parityFun n` does not satisfy `HasBoundedNNProperty K ε`. -/
theorem exists_not_hasBoundedNNProperty_parityFun (K : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ HasBoundedNNProperty K ε (parityFun n) := by
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  have h3ε : 3 * ε < 1 / 2 := by linarith [hε.2]
  obtain ⟨k, hk⟩ := exists_isHolographic_of_hasBoundedNNProperty K hε_Ioo
  refine ⟨k + 1, fun n hn hnn ↦ ?_⟩
  exact not_isHolographic_parityFun (by omega) h3ε (hk (by omega) hnn)

/-- **Parity impossibility for bounded-degree polynomials of coordinate linear forms**: for every
complexity bound `K : ℕ` and accuracy `ε ∈ (0, 1 / 6)`, there exists a dimension threshold `N₀ : ℕ`
such that for all `n ≥ N₀`, `parityFun n` does not satisfy `HasPolynomialProperty K ε`. -/
theorem exists_not_hasPolynomialProperty_parityFun (K : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ HasPolynomialProperty K ε (parityFun n) := by
  obtain ⟨K', hK'⟩ := exists_hasBoundedNNProperty_of_hasPolynomialProperty K
  obtain ⟨N₀, hN₀⟩ := exists_not_hasBoundedNNProperty_parityFun K' hε
  exact ⟨N₀, fun n hn hpoly ↦ hN₀ n hn (hK' (isFuzzyBoolean_parityFun n) hpoly)⟩

end ParityLowerBounds

end BooleanFunction

end
