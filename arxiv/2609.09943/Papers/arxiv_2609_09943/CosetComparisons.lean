module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_09943.QuantumFamilies

/-!
# Comparison with Multiplicative-Coset Constructions (R5–R16)

This module formalizes Section 4.4 (Proposition 4.9 and Corollary 4.10) and families R5–R16 of
Appendix A of Naihong Hu and Hong Ji, *"Quantum MDS codes from complements of unions of
finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_09943.propagation_window_length_bounds`,
  `Papers.arxiv_2609_09943.existsPureQuantumMDS_propagation_window`,
  `Papers.arxiv_2609_09943.congruenceDelta`, `Papers.arxiv_2609_09943.congruenceDelta_nonneg`,
  `Papers.arxiv_2609_09943.propagation_window_congruence_bound`: propagation window and
  half-order congruence bound (Proposition 4.9).
* `Papers.arxiv_2609_09943.IsCosetFamilyR5ToR16Origin`,
  `Papers.arxiv_2609_09943.IsCosetFamilyR5ToR16Params`,
  `Papers.arxiv_2609_09943.IsCosetFamilyR5ToR16Origin.congruence_and_dist_le`,
  `Papers.arxiv_2609_09943.IsCosetFamilyR5ToR16Params.dist_le_congruenceDelta`,
  `Papers.arxiv_2609_09943.coset_explicit_improvement_pos`,
  `Papers.arxiv_2609_09943.coset_explicit_improvement_neg`,
  `Papers.arxiv_2609_09943.IsAdmissibleTable1Params.coset_explicit_improvement`: R5–R16 parameter
  predicates, congruence verification, and explicit distance-gain bounds (Corollary 4.10).

## Source correspondence

* `hu-ji-2026.tex`, Section 4.4 (lines 1025–1118) and Appendix A
  (Table A.1, lines 1233–1248):
  Proposition 4.9 (`\label{prop:propagation-window}`, lines 1029–1062) ↔
  `propagation_window_length_bounds`, `existsPureQuantumMDS_propagation_window`, `congruenceDelta`,
  `congruenceDelta_nonneg`, `propagation_window_congruence_bound`;
  Appendix A R5–R16 (lines 1064–1069, 1233–1248) ↔ `IsCosetFamilyR5ToR16Origin`,
  `IsCosetFamilyR5ToR16Params`, `IsCosetFamilyR5ToR16Origin.congruence_and_dist_le`,
  `IsCosetFamilyR5ToR16Params.dist_le_congruenceDelta`;
  Corollary 4.10 (`\label{cor:coset-explicit-improvement}`, lines 1071–1117) ↔
  `coset_explicit_improvement_pos`, `coset_explicit_improvement_neg`,
  `IsAdmissibleTable1Params.coset_explicit_improvement`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09943

/-! ### 1. Propagation window and half-order congruence bound -/

/-- Shortening an original code `(n₀, d₀)` (`d₀ ≤ D₀`) by `ℓ` coordinates to `(n, d)` gives
`n ≤ n₀ ≤ n + D₀ - d`. -/
theorem propagation_window_length_bounds {n₀ d₀ D₀ n d ℓ : ℕ}
    (hD : d₀ ≤ D₀) (hn : n₀ = n + ℓ) (hd : d₀ = d + ℓ) :
    n ≤ n₀ ∧ n₀ ≤ n + D₀ - d := by omega

/-- Shortening a pure `[[n₀, n₀ + 2 - 2 d₀, d₀]]_q` quantum MDS code (`2 ≤ d₀ ≤ D₀`) by
`ℓ ≤ d₀ - 2` coordinates yields a pure `[[n, n + 2 - 2 d, d]]_q` quantum MDS code satisfying
`n ≤ n₀ ≤ n + D₀ - d`. -/
theorem existsPureQuantumMDS_propagation_window
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hK : Fintype.card K = q ^ 2) {n₀ d₀ D₀ n d ℓ : ℕ}
    (hd₀ : 2 ≤ d₀) (hD : d₀ ≤ D₀) (hℓ : ℓ ≤ d₀ - 2) (hn : n₀ = n + ℓ) (hd : d₀ = d + ℓ)
    (h₀ : ExistsPureQuantumMDS K hK n₀ (n₀ + 2 - 2 * d₀) d₀) :
    ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d ∧ n ≤ n₀ ∧ n₀ ≤ n + D₀ - d := by
  have hprop := existsPureQuantumMDS_propagation hK hd₀ hℓ h₀
  rw [show n₀ - ℓ = n by omega, show n₀ + ℓ + 2 - 2 * d₀ = n + 2 - 2 * d by omega,
    show d₀ - ℓ = d by omega] at hprop
  exact ⟨hprop, propagation_window_length_bounds hD hn hd⟩

/-- Least nonnegative residue quantity
`δ(q, n) = min_{h ∈ {(q - 1) / 2, (q + 1) / 2}, r ∈ {0, 1}} ((r - n) mod h)`. -/
def congruenceDelta (q : ℕ) (n : ℤ) : ℤ :=
  min (min ((-n) % (((q - 1) / 2 : ℕ) : ℤ)) ((1 - n) % (((q - 1) / 2 : ℕ) : ℤ)))
    (min ((-n) % (((q + 1) / 2 : ℕ) : ℤ)) ((1 - n) % (((q + 1) / 2 : ℕ) : ℤ)))

/-- Defining equation for `congruenceDelta`. -/
theorem congruenceDelta_def (q : ℕ) (n : ℤ) :
    congruenceDelta q n =
      min (min ((-n) % (((q - 1) / 2 : ℕ) : ℤ)) ((1 - n) % (((q - 1) / 2 : ℕ) : ℤ)))
        (min ((-n) % (((q + 1) / 2 : ℕ) : ℤ)) ((1 - n) % (((q + 1) / 2 : ℕ) : ℤ))) := (rfl)

/-- For `3 ≤ q`, both moduli `(q - 1) / 2` and `(q + 1) / 2` are positive, so
`0 ≤ congruenceDelta q n`. -/
theorem congruenceDelta_nonneg {q : ℕ} (hq3 : 3 ≤ q) (n : ℤ) :
    0 ≤ congruenceDelta q n := by
  have hm0 : (((q - 1) / 2 : ℕ) : ℤ) ≠ 0 := by omega
  have hp0 : (((q + 1) / 2 : ℕ) : ℤ) ≠ 0 := by omega
  rw [congruenceDelta_def]
  exact le_min (le_min (Int.emod_nonneg _ hm0) (Int.emod_nonneg _ hm0))
    (le_min (Int.emod_nonneg _ hp0) (Int.emod_nonneg _ hp0))

private lemma emod_sub_le_of_mod_eq {h n₀ n ℓ r : ℕ} (hh : 0 < h)
    (hn : n₀ = n + ℓ) (hmod : n₀ % h = r) :
    ((r : ℤ) - (n : ℤ)) % (h : ℤ) ≤ (ℓ : ℤ) := by
  have hdiv := Nat.div_add_mod n₀ h; rw [hmod] at hdiv
  have hdiv' : (h : ℤ) * ((n₀ / h : ℕ) : ℤ) + (r : ℤ) = (n : ℤ) + (ℓ : ℤ) := by
    exact_mod_cast hdiv.trans hn
  have heq : (r : ℤ) - (n : ℤ) = (ℓ : ℤ) + (h : ℤ) * (-((n₀ / h : ℕ) : ℤ)) := by linarith
  rw [heq, Int.add_mul_emod_self_left]
  have hh_pos : (0 : ℤ) < (h : ℤ) := Nat.cast_pos.mpr hh
  have hmul : 0 ≤ (h : ℤ) * ((ℓ : ℤ) / (h : ℤ)) :=
    mul_nonneg hh_pos.le (Int.ediv_nonneg (Int.natCast_nonneg ℓ) hh_pos.le)
  have hdecomp := Int.emod_add_mul_ediv (ℓ : ℤ) (h : ℤ)
  linarith

/-- If an original code `(n₀, d₀)` (`3 ≤ q`, `d₀ ≤ q + 1`) satisfies `n₀ ≡ r (mod h)` for some
`h ∈ {(q - 1) / 2, (q + 1) / 2}` and `r ∈ {0, 1}`, then any code `(n, d)` derived from it via
`n₀ = n + ℓ`, `d₀ = d + ℓ` satisfies `(d : ℤ) ≤ q + 1 - congruenceDelta q n`. -/
theorem propagation_window_congruence_bound {q n₀ d₀ n d ℓ : ℕ}
    (hq3 : 3 ≤ q) (hD : d₀ ≤ q + 1) (hn : n₀ = n + ℓ) (hd : d₀ = d + ℓ)
    (hcong : n₀ % ((q - 1) / 2) = 0 ∨ n₀ % ((q - 1) / 2) = 1 ∨
      n₀ % ((q + 1) / 2) = 0 ∨ n₀ % ((q + 1) / 2) = 1) :
    (d : ℤ) ≤ (q : ℤ) + 1 - congruenceDelta q (n : ℤ) := by
  have hh_minus : 0 < (q - 1) / 2 := by omega
  have hh_plus : 0 < (q + 1) / 2 := by omega
  have hδ_le : congruenceDelta q (n : ℤ) ≤ (ℓ : ℤ) := by
    rw [congruenceDelta_def]
    rcases hcong with h1 | h2 | h3 | h4
    · have hle := emod_sub_le_of_mod_eq hh_minus hn h1
      simp only [Nat.cast_zero, zero_sub] at hle
      exact (min_le_left _ _).trans ((min_le_left _ _).trans hle)
    · have hle := emod_sub_le_of_mod_eq hh_minus hn h2
      simp only [Nat.cast_one] at hle
      exact (min_le_left _ _).trans ((min_le_right _ _).trans hle)
    · have hle := emod_sub_le_of_mod_eq hh_plus hn h3
      simp only [Nat.cast_zero, zero_sub] at hle
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hle)
    · have hle := emod_sub_le_of_mod_eq hh_plus hn h4
      simp only [Nat.cast_one] at hle
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hle)
  omega

/-! ### 2. Multiplicative-coset families R5–R16 and their congruence distance bound -/

/-- Original length and minimum-distance parameter predicate `(n₀, d₀)` for the twelve
multiplicative-coset quantum MDS constructions (due to Wang–Luo, Barbero-Lucas et al.,
Wan–Zheng–Zhu, and Wan–Lian–Zhu). -/
def IsCosetFamilyR5ToR16Origin (q n₀ d₀ : ℕ) : Prop :=
  (∃ s m lam : ℕ, Odd s ∧ 1 ≤ s ∧ q = s * m + 1 ∧ 1 ≤ lam ∧ lam ≤ s ∧
    n₀ = lam * ((q ^ 2 - 1) / s) ∧ 2 ≤ d₀ ∧ d₀ ≤ ((s + 1) / 2) * m + 1) ∨
  (∃ s : ℕ, 1 ≤ s ∧ s ≤ (q - 1) / 2 ∧ n₀ = q ^ 2 - s * (q + 1) ∧ 2 ≤ d₀ ∧ d₀ ≤ q - s) ∨
  (∃ lam : ℕ, 1 ≤ lam ∧ lam ∣ q - 1 ∧ n₀ = lam * (q + 1) ∧ 2 ≤ d₀ ∧ d₀ ≤ (q + 3) / 2) ∨
  (∃ h r : ℕ, h ∣ q - 1 ∧ Odd h ∧ 1 ≤ r ∧ r ≤ h ∧ n₀ = r * ((q ^ 2 - 1) / h) ∧
    2 ≤ d₀ ∧ d₀ ≤ r * ((q - 1) / h) + 1) ∨
  (∃ h r : ℕ, 2 ∣ h ∧ h ∣ q - 1 ∧ 1 ≤ r ∧ r ≤ h / 2 ∧ n₀ = r * ((q ^ 2 - 1) / h) ∧
    2 ≤ d₀ ∧ d₀ ≤ (q + 1) / 2 + r * ((q - 1) / h)) ∨
  (∃ h r : ℕ, 2 ∣ h ∧ h ∣ q - 1 ∧ h / 2 < r ∧ r ≤ h ∧ n₀ = r * ((q ^ 2 - 1) / h) ∧
    2 ≤ d₀ ∧ d₀ ≤ ((h + r) / 2) * ((q - 1) / h) + 1) ∨
  (∃ h r : ℕ, h ∣ q + 1 ∧ 1 < r ∧ r < min q h ∧ Odd (r + h) ∧
    n₀ = 1 + r * ((q ^ 2 - 1) / h) ∧ 2 ≤ d₀ ∧ d₀ ≤ ((r + h - 1) / 2) * ((q + 1) / h)) ∨
  (∃ h r : ℕ, 2 ∣ h ∧ h ∣ q + 1 ∧ 1 < r ∧ r < h ∧ Odd (r + h) ∧
    n₀ = r * ((q ^ 2 - 1) / h) ∧ 2 ≤ d₀ ∧ d₀ ≤ ((r + h + 1) / 2) * ((q + 1) / h) - 1) ∨
  (∃ h τ r : ℕ, 0 < h ∧ Even h ∧ 1 ≤ τ ∧ q - 1 = h * (2 * τ + 1) ∧
    n₀ = 1 + r * ((q ^ 2 - 1) / (2 * h)) ∧ 2 ≤ d₀ ∧
    ((h / 2 + 1 ≤ r ∧ r ≤ h ∧ 2 * d₀ ≤ (h + 1) * (2 * τ + 1) + 3) ∨
      (h < r ∧ r < 2 * h ∧ Odd r ∧ 2 * d₀ ≤ r * (2 * τ + 1) + 3))) ∨
  (∃ h τ r : ℕ, 0 < h ∧ Even h ∧ 1 ≤ τ ∧ q - 1 = h * (2 * τ + 1) ∧
    n₀ = r * ((q ^ 2 - 1) / (2 * h)) ∧ 2 ≤ d₀ ∧
    ((h / 2 + 1 < r ∧ r ≤ h ∧ Odd r ∧ 2 * d₀ ≤ (h + 2) * (2 * τ + 1) + 2) ∨
      (h < r ∧ r < 2 * h ∧ Odd r ∧ 2 * d₀ ≤ r * (2 * τ + 1) + 1))) ∨
  (∃ h τ r : ℕ, 0 < h ∧ Even h ∧ 1 ≤ τ ∧ q + 1 = h * (2 * τ + 1) ∧
    n₀ = 1 + r * ((q ^ 2 - 1) / (2 * h)) ∧ Odd r ∧ 2 ≤ d₀ ∧
    ((h < r ∧ 2 * r < 3 * h ∧ 2 * d₀ ≤ (r + 1) * (2 * τ + 1)) ∨
      (3 * h < 2 * r ∧ r < 2 * h ∧ 2 * d₀ ≤ r * (2 * τ + 1) - 1))) ∨
  (∃ h τ r : ℕ, 0 < h ∧ Even h ∧ 1 ≤ τ ∧ q + 1 = h * (2 * τ + 1) ∧
    n₀ = r * ((q ^ 2 - 1) / (2 * h)) ∧ Odd r ∧ 2 ≤ d₀ ∧
    ((h ≤ 2 * r ∧ r ≤ h ∧ 2 * d₀ ≤ (h + 1) * (2 * τ + 1) - 1) ∨
      (h < r ∧ 2 * r < 3 * h ∧ 2 * d₀ ≤ (r + 2) * (2 * τ + 1) - 1) ∨
      (3 * h ≤ 2 * r ∧ r < 2 * h ∧ 2 * d₀ ≤ (r + 1) * (2 * τ + 1) - 2)))

/-- Defining 12-way disjunction for `IsCosetFamilyR5ToR16Origin`. -/
theorem isCosetFamilyR5ToR16Origin_def (q n₀ d₀ : ℕ) :
    IsCosetFamilyR5ToR16Origin q n₀ d₀ ↔
      (∃ s m lam : ℕ, Odd s ∧ 1 ≤ s ∧ q = s * m + 1 ∧ 1 ≤ lam ∧ lam ≤ s ∧
        n₀ = lam * ((q ^ 2 - 1) / s) ∧ 2 ≤ d₀ ∧ d₀ ≤ ((s + 1) / 2) * m + 1) ∨
      (∃ s : ℕ, 1 ≤ s ∧ s ≤ (q - 1) / 2 ∧ n₀ = q ^ 2 - s * (q + 1) ∧ 2 ≤ d₀ ∧ d₀ ≤ q - s) ∨
      (∃ lam : ℕ, 1 ≤ lam ∧ lam ∣ q - 1 ∧ n₀ = lam * (q + 1) ∧ 2 ≤ d₀ ∧ d₀ ≤ (q + 3) / 2) ∨
      (∃ h r : ℕ, h ∣ q - 1 ∧ Odd h ∧ 1 ≤ r ∧ r ≤ h ∧ n₀ = r * ((q ^ 2 - 1) / h) ∧
        2 ≤ d₀ ∧ d₀ ≤ r * ((q - 1) / h) + 1) ∨
      (∃ h r : ℕ, 2 ∣ h ∧ h ∣ q - 1 ∧ 1 ≤ r ∧ r ≤ h / 2 ∧ n₀ = r * ((q ^ 2 - 1) / h) ∧
        2 ≤ d₀ ∧ d₀ ≤ (q + 1) / 2 + r * ((q - 1) / h)) ∨
      (∃ h r : ℕ, 2 ∣ h ∧ h ∣ q - 1 ∧ h / 2 < r ∧ r ≤ h ∧ n₀ = r * ((q ^ 2 - 1) / h) ∧
        2 ≤ d₀ ∧ d₀ ≤ ((h + r) / 2) * ((q - 1) / h) + 1) ∨
      (∃ h r : ℕ, h ∣ q + 1 ∧ 1 < r ∧ r < min q h ∧ Odd (r + h) ∧
        n₀ = 1 + r * ((q ^ 2 - 1) / h) ∧ 2 ≤ d₀ ∧ d₀ ≤ ((r + h - 1) / 2) * ((q + 1) / h)) ∨
      (∃ h r : ℕ, 2 ∣ h ∧ h ∣ q + 1 ∧ 1 < r ∧ r < h ∧ Odd (r + h) ∧
        n₀ = r * ((q ^ 2 - 1) / h) ∧ 2 ≤ d₀ ∧ d₀ ≤ ((r + h + 1) / 2) * ((q + 1) / h) - 1) ∨
      (∃ h τ r : ℕ, 0 < h ∧ Even h ∧ 1 ≤ τ ∧ q - 1 = h * (2 * τ + 1) ∧
        n₀ = 1 + r * ((q ^ 2 - 1) / (2 * h)) ∧ 2 ≤ d₀ ∧
        ((h / 2 + 1 ≤ r ∧ r ≤ h ∧ 2 * d₀ ≤ (h + 1) * (2 * τ + 1) + 3) ∨
          (h < r ∧ r < 2 * h ∧ Odd r ∧ 2 * d₀ ≤ r * (2 * τ + 1) + 3))) ∨
      (∃ h τ r : ℕ, 0 < h ∧ Even h ∧ 1 ≤ τ ∧ q - 1 = h * (2 * τ + 1) ∧
        n₀ = r * ((q ^ 2 - 1) / (2 * h)) ∧ 2 ≤ d₀ ∧
        ((h / 2 + 1 < r ∧ r ≤ h ∧ Odd r ∧ 2 * d₀ ≤ (h + 2) * (2 * τ + 1) + 2) ∨
          (h < r ∧ r < 2 * h ∧ Odd r ∧ 2 * d₀ ≤ r * (2 * τ + 1) + 1))) ∨
      (∃ h τ r : ℕ, 0 < h ∧ Even h ∧ 1 ≤ τ ∧ q + 1 = h * (2 * τ + 1) ∧
        n₀ = 1 + r * ((q ^ 2 - 1) / (2 * h)) ∧ Odd r ∧ 2 ≤ d₀ ∧
        ((h < r ∧ 2 * r < 3 * h ∧ 2 * d₀ ≤ (r + 1) * (2 * τ + 1)) ∨
          (3 * h < 2 * r ∧ r < 2 * h ∧ 2 * d₀ ≤ r * (2 * τ + 1) - 1))) ∨
      (∃ h τ r : ℕ, 0 < h ∧ Even h ∧ 1 ≤ τ ∧ q + 1 = h * (2 * τ + 1) ∧
        n₀ = r * ((q ^ 2 - 1) / (2 * h)) ∧ Odd r ∧ 2 ≤ d₀ ∧
        ((h ≤ 2 * r ∧ r ≤ h ∧ 2 * d₀ ≤ (h + 1) * (2 * τ + 1) - 1) ∨
          (h < r ∧ 2 * r < 3 * h ∧ 2 * d₀ ≤ (r + 2) * (2 * τ + 1) - 1) ∨
          (3 * h ≤ 2 * r ∧ r < 2 * h ∧ 2 * d₀ ≤ (r + 1) * (2 * τ + 1) - 2))) := Iff.rfl

/-- Parameter predicate `(n, d)` for codes obtainable from the twelve multiplicative-coset
constructions directly (`ℓ = 0`) or via the propagation rule (`ℓ ≤ d₀ - 2`, `n₀ = n + ℓ`,
`d₀ = d + ℓ`). -/
def IsCosetFamilyR5ToR16Params (q n d : ℕ) : Prop :=
  ∃ n₀ d₀ ℓ : ℕ, IsCosetFamilyR5ToR16Origin q n₀ d₀ ∧ ℓ ≤ d₀ - 2 ∧ n₀ = n + ℓ ∧ d₀ = d + ℓ

/-- Defining existential characterization for `IsCosetFamilyR5ToR16Params`. -/
theorem isCosetFamilyR5ToR16Params_def (q n d : ℕ) :
    IsCosetFamilyR5ToR16Params q n d ↔
      ∃ n₀ d₀ ℓ : ℕ, IsCosetFamilyR5ToR16Origin q n₀ d₀ ∧ ℓ ≤ d₀ - 2 ∧ n₀ = n + ℓ ∧ d₀ = d + ℓ :=
  Iff.rfl

private lemma one_add_mul_mod_zero_or_one {a h : ℕ} (hh : 0 < h) :
    (1 + a * h) % h = 0 ∨ (1 + a * h) % h = 1 := by
  rw [Nat.add_mul_mod_self_right]
  by_cases hh1 : h = 1
  · subst hh1; exact Or.inl (Nat.mod_one 1)
  · exact Or.inr (Nat.mod_eq_of_lt (by omega))

private lemma mul_sq_sub_one_div_mod_add_one {q h r : ℕ} (hq : Odd q)
    (hdvd : h ∣ q - 1) (hh : 0 < h) :
    (r * ((q ^ 2 - 1) / h)) % ((q + 1) / 2) = 0 := by
  obtain ⟨m, hm⟩ := hdvd
  have h2p : q + 1 = 2 * ((q + 1) / 2) := by obtain ⟨k, rfl⟩ := hq; omega
  have hsq : q ^ 2 - 1 = h * (2 * m * ((q + 1) / 2)) := by
    conv_lhs => rw [← one_pow 2, Nat.sq_sub_sq, h2p, hm]
    ring
  rw [hsq, Nat.mul_div_right _ hh, ← mul_assoc]; exact Nat.mul_mod_left _ _

private lemma sq_sub_one_div_eq_mul_sub_one {q h : ℕ} (hq : Odd q)
    (hdvd : h ∣ q + 1) (hh : 0 < h) :
    ∃ t : ℕ, (q ^ 2 - 1) / h = t * ((q - 1) / 2) := by
  obtain ⟨m, hm⟩ := hdvd
  have h2m : q - 1 = 2 * ((q - 1) / 2) := by obtain ⟨k, rfl⟩ := hq; omega
  have hsq : q ^ 2 - 1 = h * (2 * m * ((q - 1) / 2)) := by
    conv_lhs => rw [← one_pow 2, Nat.sq_sub_sq, hm, h2m]
    ring
  exact ⟨2 * m, by rw [hsq, Nat.mul_div_right _ hh]⟩

private lemma sq_sub_one_div_two_mul_of_sub_one {q h τ : ℕ} (hq : Odd q)
    (hh : 0 < h) (heq : q - 1 = h * (2 * τ + 1)) :
    (q ^ 2 - 1) / (2 * h) = (2 * τ + 1) * ((q + 1) / 2) := by
  have h2p : q + 1 = 2 * ((q + 1) / 2) := by obtain ⟨k, rfl⟩ := hq; omega
  have hsq : q ^ 2 - 1 = (2 * h) * ((2 * τ + 1) * ((q + 1) / 2)) := by
    conv_lhs => rw [← one_pow 2, Nat.sq_sub_sq, h2p, heq]
    ring
  rw [hsq, Nat.mul_div_right _ (by omega)]

private lemma sq_sub_one_div_two_mul_of_add_one {q h τ : ℕ} (hq : Odd q)
    (hh : 0 < h) (heq : q + 1 = h * (2 * τ + 1)) :
    (q ^ 2 - 1) / (2 * h) = (2 * τ + 1) * ((q - 1) / 2) := by
  have h2m : q - 1 = 2 * ((q - 1) / 2) := by obtain ⟨k, rfl⟩ := hq; omega
  have hsq : q ^ 2 - 1 = (2 * h) * ((2 * τ + 1) * ((q - 1) / 2)) := by
    conv_lhs => rw [← one_pow 2, Nat.sq_sub_sq, heq, h2m]
    ring
  rw [hsq, Nat.mul_div_right _ (by omega)]

/-- Every original code `(n₀, d₀)` in the twelve multiplicative-coset constructions over odd
`q ≥ 3` satisfies `d₀ ≤ q + 1` and `n₀ ≡ r (mod h)` for some `h ∈ {(q - 1) / 2, (q + 1) / 2}` and
`r ∈ {0, 1}`. -/
theorem IsCosetFamilyR5ToR16Origin.congruence_and_dist_le {q n₀ d₀ : ℕ}
    (hq : Odd q) (hq3 : 3 ≤ q) (h : IsCosetFamilyR5ToR16Origin q n₀ d₀) :
    d₀ ≤ q + 1 ∧
      (n₀ % ((q - 1) / 2) = 0 ∨ n₀ % ((q - 1) / 2) = 1 ∨
        n₀ % ((q + 1) / 2) = 0 ∨ n₀ % ((q + 1) / 2) = 1) := by
  have hm_pos : 0 < (q - 1) / 2 := by omega
  have hp_pos : 0 < (q + 1) / 2 := by omega
  rcases h with
    ⟨s, m, lam, hs_odd, hs1, hq_eq, -, -, rfl, -, hd₀⟩ | ⟨s, hs1, hs_ub, rfl, -, hd₀⟩ |
    ⟨lam, -, -, rfl, -, hd₀⟩ | ⟨h, r, hdvd, _, hr1, hr_ub, rfl, -, hd₀⟩ |
    ⟨h, r, h2h, hdvd, hr1, hr_ub, rfl, -, hd₀⟩ | ⟨h, r, _, hdvd, hr_lb, hr_ub, rfl, -, hd₀⟩ |
    ⟨h, r, hdvd, hr1, hr_lt, _, rfl, -, hd₀⟩ | ⟨h, r, _, hdvd, hr1, hr_lt, _, rfl, -, hd₀⟩ |
    ⟨h, τ, r, hh_pos, hh_even, hτ1, hq_eq, rfl, -, hcases⟩ |
    ⟨h, τ, r, hh_pos, hh_even, hτ1, hq_eq, rfl, -, hcases⟩ |
    ⟨h, τ, r, hh_pos, hh_even, hτ1, hq_eq, rfl, _, -, hcases⟩ |
    ⟨h, τ, r, hh_pos, hh_even, hτ1, hq_eq, rfl, _, -, hcases⟩
  · have hs_half : (s + 1) / 2 ≤ s := by obtain ⟨u, rfl⟩ := hs_odd; omega
    have hmul : ((s + 1) / 2) * m ≤ s * m := Nat.mul_le_mul_right m hs_half
    exact ⟨by omega, Or.inr (Or.inr (Or.inl (mul_sq_sub_one_div_mod_add_one hq ⟨m, by omega⟩ hs1)))⟩
  · refine ⟨by omega, Or.inr (Or.inr (Or.inr ?_))⟩
    obtain ⟨k, rfl⟩ := hq
    have h2k : s ≤ 2 * k := by omega
    have hadd : (1 + (2 * (2 * k - s)) * (k + 1)) + s * (2 * k + 1 + 1) = (2 * k + 1) ^ 2 := by
      zify [h2k]; ring
    rw [(Nat.eq_sub_of_add_eq hadd).symm, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨by omega, Or.inr (Or.inr (Or.inl ?_))⟩
    obtain ⟨k, rfl⟩ := hq
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show lam * (2 * k + 1 + 1) = (2 * lam) * (k + 1) by ring]
    exact Nat.mul_mod_left _ _
  · have hh_pos : 0 < h := by omega
    have hmul : r * ((q - 1) / h) ≤ q - 1 :=
      (Nat.mul_le_mul_right _ hr_ub).trans (Nat.mul_div_le (q - 1) h)
    exact ⟨by omega, Or.inr (Or.inr (Or.inl (mul_sq_sub_one_div_mod_add_one hq hdvd hh_pos)))⟩
  · obtain ⟨u, rfl⟩ := h2h; obtain ⟨m, hm⟩ := hdvd
    have hrm : r * ((q - 1) / (2 * u)) ≤ u * m := by
      rw [hm, Nat.mul_div_right m (by omega)]; exact Nat.mul_le_mul_right m (by omega)
    have hum : 2 * (u * m) = q - 1 := by linarith
    exact ⟨by omega,
      Or.inr (Or.inr (Or.inl (mul_sq_sub_one_div_mod_add_one hq ⟨m, hm⟩ (by omega))))⟩
  · have hh_pos : 0 < h := by omega
    have hmul : ((h + r) / 2) * ((q - 1) / h) ≤ q - 1 :=
      (Nat.mul_le_mul_right _ (by omega : (h + r) / 2 ≤ h)).trans (Nat.mul_div_le (q - 1) h)
    exact ⟨by omega, Or.inr (Or.inr (Or.inl (mul_sq_sub_one_div_mod_add_one hq hdvd hh_pos)))⟩
  · have hr_h : r < h := lt_of_lt_of_le hr_lt (min_le_right q h)
    have hh_pos : 0 < h := by omega
    have hmul : ((r + h - 1) / 2) * ((q + 1) / h) ≤ q + 1 :=
      (Nat.mul_le_mul_right _ (by omega : (r + h - 1) / 2 ≤ h)).trans (Nat.mul_div_le (q + 1) h)
    obtain ⟨t, ht⟩ := sq_sub_one_div_eq_mul_sub_one hq hdvd hh_pos
    rw [ht, ← mul_assoc]
    exact (one_add_mul_mod_zero_or_one (a := r * t) hm_pos).elim
      (fun h0 ↦ ⟨by omega, Or.inl h0⟩) (fun h1 ↦ ⟨by omega, Or.inr (Or.inl h1)⟩)
  · have hh_pos : 0 < h := by omega
    have hmul : ((r + h + 1) / 2) * ((q + 1) / h) ≤ q + 1 :=
      (Nat.mul_le_mul_right _ (by omega : (r + h + 1) / 2 ≤ h)).trans (Nat.mul_div_le (q + 1) h)
    obtain ⟨t, ht⟩ := sq_sub_one_div_eq_mul_sub_one hq hdvd hh_pos
    rw [ht, ← mul_assoc]; exact ⟨by omega, Or.inl (Nat.mul_mod_left _ _)⟩
  · have hh2 : 2 ≤ h := by obtain ⟨u, rfl⟩ := hh_even; omega
    have hd_le : d₀ ≤ q + 1 := by
      rcases hcases with ⟨-, -, h2d⟩ | ⟨-, hr2h, -, h2d⟩
      · have : (h + 1) * (2 * τ + 1) + 3 ≤ 2 * (h * (2 * τ + 1)) := by nlinarith
        omega
      · have : r * (2 * τ + 1) + 3 ≤ 2 * (h * (2 * τ + 1)) + 2 := by nlinarith
        omega
    refine ⟨hd_le, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [sq_sub_one_div_two_mul_of_sub_one hq hh_pos hq_eq, ← mul_assoc,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · have hh2 : 2 ≤ h := by obtain ⟨u, rfl⟩ := hh_even; omega
    have hd_le : d₀ ≤ q + 1 := by
      rcases hcases with ⟨-, -, -, h2d⟩ | ⟨-, hr2h, -, h2d⟩
      · have : (h + 2) * (2 * τ + 1) + 2 ≤ 2 * (h * (2 * τ + 1)) + 2 := by nlinarith
        omega
      · have : r * (2 * τ + 1) + 1 ≤ 2 * (h * (2 * τ + 1)) := by nlinarith
        omega
    rw [sq_sub_one_div_two_mul_of_sub_one hq hh_pos hq_eq, ← mul_assoc]
    exact ⟨hd_le, Or.inr (Or.inr (Or.inl (Nat.mul_mod_left _ _)))⟩
  · have hd_le : d₀ ≤ q + 1 := by
      rcases hcases with ⟨-, hr3, h2d⟩ | ⟨-, hr2h, h2d⟩
      · have : (r + 1) * (2 * τ + 1) ≤ 2 * (h * (2 * τ + 1)) := by nlinarith
        omega
      · have : r * (2 * τ + 1) ≤ 2 * (h * (2 * τ + 1)) := by nlinarith
        omega
    rw [sq_sub_one_div_two_mul_of_add_one hq hh_pos hq_eq, ← mul_assoc]
    exact (one_add_mul_mod_zero_or_one (a := r * (2 * τ + 1)) hm_pos).elim
      (fun h0 ↦ ⟨hd_le, Or.inl h0⟩) (fun h1 ↦ ⟨hd_le, Or.inr (Or.inl h1)⟩)
  · have hh2 : 2 ≤ h := by obtain ⟨u, rfl⟩ := hh_even; omega
    have hd_le : d₀ ≤ q + 1 := by
      rcases hcases with ⟨-, -, h2d⟩ | ⟨hr_gt, hr3, h2d⟩ | ⟨-, hr2h, h2d⟩
      · have : (h + 1) * (2 * τ + 1) ≤ 2 * (h * (2 * τ + 1)) := by nlinarith
        omega
      · have : (r + 2) * (2 * τ + 1) ≤ 2 * (h * (2 * τ + 1)) := by nlinarith
        omega
      · have : (r + 1) * (2 * τ + 1) ≤ 2 * (h * (2 * τ + 1)) := by nlinarith
        omega
    rw [sq_sub_one_div_two_mul_of_add_one hq hh_pos hq_eq, ← mul_assoc]
    exact ⟨hd_le, Or.inl (Nat.mul_mod_left _ _)⟩

/-- Every code of length `n` and distance `d` obtained directly or via the propagation rule from
the twelve multiplicative-coset constructions over odd `q ≥ 3` satisfies
`(d : ℤ) ≤ q + 1 - congruenceDelta q n`. -/
theorem IsCosetFamilyR5ToR16Params.dist_le_congruenceDelta {q n d : ℕ}
    (hq : Odd q) (hq3 : 3 ≤ q) (h : IsCosetFamilyR5ToR16Params q n d) :
    (d : ℤ) ≤ (q : ℤ) + 1 - congruenceDelta q (n : ℤ) := by
  obtain ⟨n₀, d₀, ℓ, horig, -, hn, hd⟩ := h
  obtain ⟨hd₀, hcong⟩ := horig.congruence_and_dist_le hq hq3
  exact propagation_window_congruence_bound hq3 hd₀ hn hd hcong

/-! ### 3. Explicit improvement criteria over families R5–R16 -/

private lemma emod_half_add_one_of_odd {q S : ℕ} {θ : ℤ} (hq : Odd q)
    (h1 : 1 ≤ (S : ℤ) + θ) (h2 : 2 * ((S : ℤ) + θ) + 1 < (q : ℤ)) :
    (-((q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ)) % (((q + 1) / 2 : ℕ) : ℤ) =
      ((q - 1) / 2 : ℕ) - (S : ℤ) - θ ∧
    (1 - ((q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ)) % (((q + 1) / 2 : ℕ) : ℤ) =
      ((q - 1) / 2 : ℕ) + 1 - (S : ℤ) - θ := by
  obtain ⟨k, hqk⟩ := hq
  let hm : ℤ := ((q - 1) / 2 : ℕ)
  let hp : ℤ := ((q + 1) / 2 : ℕ)
  have hqm : (q : ℤ) = 2 * hm + 1 := by dsimp [hm]; omega
  have hpm : hp = hm + 1 := by dsimp [hm, hp]; omega
  let n : ℤ := (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ
  have heq1 : -n = (hm - (S : ℤ) - θ) + hp * (-(4 * hm + 1 - 2 * (S : ℤ))) := by
    dsimp [n]; rw [hqm, hpm]; ring
  have heq2 : 1 - n = (hm + 1 - (S : ℤ) - θ) + hp * (-(4 * hm + 1 - 2 * (S : ℤ))) := by
    dsimp [n]; rw [hqm, hpm]; ring
  exact ⟨by rw [heq1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)],
    by rw [heq2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]⟩

/-- First explicit congruence evaluation and improvement criterion over the twelve
multiplicative-coset constructions: when `q` is odd, `2 ≤ S < θ`, and `2 θ + 4 S + 1 < q`, the
residue quantity at `n = q^2 - S q + θ` equals `congruenceDelta q n = (q - 1) / 2 - S - θ`, giving
`(d : ℤ) ≤ (q + 3) / 2 + S + θ` and positive gain `(q - 1) / 2 - 2 S - θ > 0` below `q - S + 1`.
-/
theorem coset_explicit_improvement_pos {q S : ℕ} {θ : ℤ}
    (hq : Odd q) (hS : 2 ≤ S) (hθ : (S : ℤ) < θ)
    (hq_bound : 2 * θ + 4 * (S : ℤ) + 1 < (q : ℤ)) :
    congruenceDelta q ((q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ) =
      ((q - 1) / 2 : ℕ) - (S : ℤ) - θ ∧
    0 < (((q - 1) / 2 : ℕ) : ℤ) - 2 * (S : ℤ) - θ ∧
    ∀ d : ℕ,
      (d : ℤ) ≤ (q : ℤ) + 1 -
        congruenceDelta q ((q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ) →
      (d : ℤ) ≤ ((q + 3) / 2 : ℕ) + (S : ℤ) + θ ∧
      (((q - 1) / 2 : ℕ) : ℤ) - 2 * (S : ℤ) - θ ≤
        ((q - S + 1 : ℕ) : ℤ) - (d : ℤ) := by
  obtain ⟨hp1, hp2⟩ := emod_half_add_one_of_odd (S := S) (θ := θ) hq (by omega) (by omega)
  obtain ⟨k, hqk⟩ := hq
  let hm : ℤ := ((q - 1) / 2 : ℕ)
  have hqm : (q : ℤ) = 2 * hm + 1 := by dsimp [hm]; omega
  let n : ℤ := (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ
  have hm1 : (-n) % hm = hm - 1 + (S : ℤ) - θ := by
    have heq : -n = (hm - 1 + (S : ℤ) - θ) + hm * (-(4 * hm + 5 - 2 * (S : ℤ))) := by
      dsimp [n]; rw [hqm]; ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hm2 : (1 - n) % hm = hm + (S : ℤ) - θ := by
    have heq : 1 - n = (hm + (S : ℤ) - θ) + hm * (-(4 * hm + 5 - 2 * (S : ℤ))) := by
      dsimp [n]; rw [hqm]; ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hδ : congruenceDelta q n = hm - (S : ℤ) - θ := by
    rw [congruenceDelta_def, hm1, hm2, hp1, hp2]; dsimp [hm]; omega
  refine ⟨hδ, by omega, fun d hd ↦ ?_⟩; rw [hδ] at hd; omega

/-- Second explicit congruence evaluation and improvement criterion over the twelve
multiplicative-coset constructions: when `q` is odd, `-S < θ ≤ -2`, and `4 S < q`, the residue
quantity at `n = q^2 - S q + θ` equals `congruenceDelta q n = S - θ - 1`, giving
`(d : ℤ) ≤ q - S + θ + 2` and positive gain `-θ - 1 > 0` below `q - S + 1`. -/
theorem coset_explicit_improvement_neg {q S : ℕ} {θ : ℤ}
    (hq : Odd q) (hθ1 : -(S : ℤ) < θ) (hθ2 : θ ≤ -2) (hq_bound : 4 * S < q) :
    congruenceDelta q ((q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ) =
      (S : ℤ) - θ - 1 ∧
    0 < -θ - 1 ∧
    ∀ d : ℕ,
      (d : ℤ) ≤ (q : ℤ) + 1 -
        congruenceDelta q ((q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ) →
      (d : ℤ) ≤ (q : ℤ) - (S : ℤ) + θ + 2 ∧
      -θ - 1 ≤ ((q - S + 1 : ℕ) : ℤ) - (d : ℤ) := by
  obtain ⟨hp1, hp2⟩ := emod_half_add_one_of_odd (S := S) (θ := θ) hq (by omega) (by omega)
  obtain ⟨k, hqk⟩ := hq
  let hm : ℤ := ((q - 1) / 2 : ℕ)
  have hqm : (q : ℤ) = 2 * hm + 1 := by dsimp [hm]; omega
  let n : ℤ := (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ
  have hm1 : (-n) % hm = (S : ℤ) - θ - 1 := by
    have heq : -n = ((S : ℤ) - θ - 1) + hm * (-(4 * hm + 4 - 2 * (S : ℤ))) := by
      dsimp [n]; rw [hqm]; ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hm2 : (1 - n) % hm = (S : ℤ) - θ := by
    have heq : 1 - n = ((S : ℤ) - θ) + hm * (-(4 * hm + 4 - 2 * (S : ℤ))) := by
      dsimp [n]; rw [hqm]; ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hδ : congruenceDelta q n = (S : ℤ) - θ - 1 := by
    rw [congruenceDelta_def, hm1, hm2, hp1, hp2]; dsimp [hm]; omega
  refine ⟨hδ, by omega, fun d hd ↦ ?_⟩; rw [hδ] at hd; omega

/-- Unified multiplicative-coset comparison over `K` (`|K| = q ^ 2`, `q` odd): for any admissible
parameter tuple `hadm : IsAdmissibleTable1Params K q S θ n` with `2 ≤ S`, a pure
`[[n, n + 2 - 2 d_*, d_*]]_q` quantum MDS code (`d_* = q - S + 1`) exists at `n = q^2 - S q + θ`,
and every code of length `n` and distance `d` from the twelve multiplicative-coset constructions
satisfies the positive-`θ` and negative-`θ` upper bounds and distance-gain inequalities. -/
theorem IsAdmissibleTable1Params.coset_explicit_improvement
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q S : ℕ} {θ : ℤ} {n : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    (hadm : IsAdmissibleTable1Params K q S θ n) (hS : 2 ≤ S) :
    ExistsPureQuantumMDS K hK n (n + 2 - 2 * (q - S + 1)) (q - S + 1) ∧
    ((S : ℤ) < θ → 2 * θ + 4 * (S : ℤ) + 1 < (q : ℤ) →
      0 < (((q - 1) / 2 : ℕ) : ℤ) - 2 * (S : ℤ) - θ ∧
      ∀ d : ℕ, IsCosetFamilyR5ToR16Params q n d →
        (d : ℤ) ≤ ((q + 3) / 2 : ℕ) + (S : ℤ) + θ ∧
        (((q - 1) / 2 : ℕ) : ℤ) - 2 * (S : ℤ) - θ ≤
          ((q - S + 1 : ℕ) : ℤ) - (d : ℤ)) ∧
    (-(S : ℤ) < θ → θ ≤ -2 → 4 * S < q →
      0 < -θ - 1 ∧
      ∀ d : ℕ, IsCosetFamilyR5ToR16Params q n d →
        (d : ℤ) ≤ (q : ℤ) - (S : ℤ) + θ + 2 ∧
        -θ - 1 ≤ ((q - S + 1 : ℕ) : ℤ) - (d : ℤ)) := by
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  obtain ⟨_, hSq1, _⟩ := hadm.bounds hK
  obtain ⟨hlen, hex⟩ := hadm.existsPureQuantumMDS hq hK
  refine ⟨hex (q - S + 1) (by omega) le_rfl, fun hθ hqb ↦ ?_, fun hθ1 hθ2 hqb ↦ ?_⟩
  · obtain ⟨_, hpos, hbound⟩ := coset_explicit_improvement_pos hq hS hθ hqb
    exact ⟨hpos, fun d hd ↦ hbound d (hlen ▸ hd.dist_le_congruenceDelta hq hq3)⟩
  · obtain ⟨_, hpos, hbound⟩ := coset_explicit_improvement_neg hq hθ1 hθ2 hqb
    exact ⟨hpos, fun d hd ↦ hbound d (hlen ▸ hd.dist_le_congruenceDelta hq hq3)⟩

end Papers.arxiv_2609_09943

