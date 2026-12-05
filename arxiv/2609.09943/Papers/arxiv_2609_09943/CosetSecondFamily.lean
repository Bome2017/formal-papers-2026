module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2609_09943.CosetComparisons

/-!
# Length Bounds for R17–R20, Cyclic-Generator Coset Improvement, and Finite-Field Benchmarks

This module formalizes the remainder of Section 4.4 (the length upper bounds for Appendix A
families R17–R20 and Corollary 4.11) of Naihong Hu and Hong Ji, *"Quantum MDS codes from
complements of unions of finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard
Lean axioms, together with concrete `GaloisField p 2` joint non-vacuity benchmarks.

## Main declarations

* `Papers.arxiv_2609_09943.r17_length_le_half_sq_sub_one`,
  `Papers.arxiv_2609_09943.r18_length_le_quarter_sq_sub_one`,
  `Papers.arxiv_2609_09943.r19_length_le_half_sq_sub_one`,
  `Papers.arxiv_2609_09943.r20_length_le_half_sq_sub_one`,
  `Papers.arxiv_2609_09943.IsCosetFamilyR17ToR20Params`,
  `Papers.arxiv_2609_09943.not_isCosetFamilyR17ToR20Params_of_gt_half`: R17–R20 length bounds.
* `Papers.arxiv_2609_09943.isAdmissibleTable1Params_second_family_of_le`,
  `Papers.arxiv_2609_09943.second_coset_family_improvement`: Corollary 4.11.
* `Papers.arxiv_2609_09943.card_galoisField_two`,
  `Papers.arxiv_2609_09943.galoisField_11_sq_quantum_mds_benchmark`,
  `Papers.arxiv_2609_09943.galoisField_13_sq_neg_theta_coset_benchmark`,
  `Papers.arxiv_2609_09943.galoisField_37_sq_second_coset_benchmark`,
  `Papers.arxiv_2609_09943.galoisField_11_sq_fwf_trace_norm_witness`,
  `Papers.arxiv_2609_09943.galoisField_11_sq_r17_coset_witness`: concrete
  `GaloisField p 2` joint non-vacuity benchmarks.

## Source correspondence

* `hu-ji-2026.tex`, Section 4.4 (lines 1119–1177) and Appendix A
  (Table A.1, lines 1249–1280):
  R17–R20 length bounds (lines 1119–1140, 1249–1280) ↔ `r17_length_le_half_sq_sub_one`,
  `r18_length_le_quarter_sq_sub_one`, `r19_length_le_half_sq_sub_one`,
  `r20_length_le_half_sq_sub_one`, `IsCosetFamilyR17ToR20Params`,
  `not_isCosetFamilyR17ToR20Params_of_gt_half`;
  Corollary 4.11 (`\label{cor:second-coset-family}`, lines 1144–1176) ↔
  `isAdmissibleTable1Params_second_family_of_le`, `second_coset_family_improvement`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09943

/-! ### 1. Length upper bounds and non-attainability for families R17–R20 -/

/-- Campion–Hernando–McGuire multiplicative-coset length upper bound: for odd `q ≥ 3`, if
`lam ∣ q - 1`, `τ ∣ q + 1`, `ρ ∣ q + 1`, `Nat.Coprime lam τ`, and
`σ * (Nat.gcd lam ρ * Nat.gcd τ ρ) ≤ ρ`, then `lam * τ * σ ≤ (q ^ 2 - 1) / 2`. -/
theorem r17_length_le_half_sq_sub_one {q lam τ ρ σ : ℕ}
    (hq : Odd q) (hq3 : 3 ≤ q) (hlam : lam ∣ q - 1) (hτ : τ ∣ q + 1) (hρ : ρ ∣ q + 1)
    (hcop : Nat.Coprime lam τ) (hσ : σ * (Nat.gcd lam ρ * Nat.gcd τ ρ) ≤ ρ) :
    lam * τ * σ ≤ (q ^ 2 - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hq
  have hk1 : 1 ≤ k := by omega
  let L : ℕ := ((2 * k + 1) ^ 2 - 1) / 2
  have hL_eq : L = 2 * k * (k + 1) := by
    dsimp [L]
    have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
    rw [show (2 * k + 1) ^ 2 - 1 = 2 * (2 * k * (k + 1)) by omega, Nat.mul_div_right _ (by decide)]
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hlamL : lam ∣ L := hlam.trans ⟨k + 1, by rw [Nat.add_sub_cancel, hL_eq]⟩
  have hτL : τ ∣ L := hτ.trans ⟨k, by rw [hL_eq]; ring⟩
  have hρL : ρ ∣ L := hρ.trans ⟨k, by rw [hL_eq]; ring⟩
  have hlcm_le : Nat.lcm (lam * τ) ρ ≤ L :=
    Nat.le_of_dvd hL_pos (Nat.lcm_dvd (hcop.mul_dvd_of_dvd_of_dvd hlamL hτL) hρL)
  let g : ℕ := Nat.gcd (lam * τ) ρ
  let κ : ℕ := Nat.gcd lam ρ * Nat.gcd τ ρ
  have hκ_pos : 0 < κ := Nat.mul_pos
    (Nat.gcd_pos_of_pos_left ρ (Nat.pos_of_dvd_of_pos hlamL hL_pos))
    (Nat.gcd_pos_of_pos_left ρ (Nat.pos_of_dvd_of_pos hτL hL_pos))
  have hg_dvd_κ : g ∣ κ := by
    have hg1 : g ∣ g.gcd lam * g.gcd τ :=
      Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_left (lam * τ) ρ)
    have hg2 : g.gcd lam ∣ Nat.gcd lam ρ := Nat.dvd_gcd (Nat.gcd_dvd_right g lam)
      ((Nat.gcd_dvd_left g lam).trans (Nat.gcd_dvd_right _ _))
    have hg3 : g.gcd τ ∣ Nat.gcd τ ρ :=
      Nat.dvd_gcd (Nat.gcd_dvd_right g τ) ((Nat.gcd_dvd_left g τ).trans (Nat.gcd_dvd_right _ _))
    exact hg1.trans (Nat.mul_dvd_mul hg2 hg3)
  have hmul_le : (lam * τ * σ) * κ ≤ L * κ := by
    calc (lam * τ * σ) * κ = (lam * τ) * (σ * κ) := by ring
      _ ≤ (lam * τ) * ρ := Nat.mul_le_mul_left (lam * τ) hσ
      _ = g * Nat.lcm (lam * τ) ρ := (Nat.gcd_mul_lcm (lam * τ) ρ).symm
      _ ≤ κ * L := Nat.mul_le_mul (Nat.le_of_dvd hκ_pos hg_dvd_κ) hlcm_le
      _ = L * κ := mul_comm κ L
  exact Nat.le_of_mul_le_mul_right hmul_le hκ_pos

/-- Length upper bound for the first Li–Tian–Cao–Liu coset family: `4 * (μ + 1) ≤ γ` implies
`(μ + 1) * ((q ^ 2 - 1) / γ) ≤ (q ^ 2 - 1) / 4`. -/
theorem r18_length_le_quarter_sq_sub_one {q γ μ : ℕ} (hμ : 4 * (μ + 1) ≤ γ) :
    (μ + 1) * ((q ^ 2 - 1) / γ) ≤ (q ^ 2 - 1) / 4 := by
  calc (μ + 1) * ((q ^ 2 - 1) / γ)
      ≤ (μ + 1) * ((q ^ 2 - 1) / (4 * (μ + 1))) :=
        Nat.mul_le_mul_left (μ + 1) (Nat.div_le_div_left hμ (by positivity))
    _ = (μ + 1) * (((q ^ 2 - 1) / 4) / (μ + 1)) := by rw [Nat.div_div_eq_div_mul]
    _ ≤ (q ^ 2 - 1) / 4 := Nat.mul_div_le ((q ^ 2 - 1) / 4) (μ + 1)

/-- Length upper bound for the second Li–Tian–Cao–Liu coset family: `2 * (2 * μ + 1) ≤ γ` implies
`(2 * μ + 1) * ((q ^ 2 - 1) / γ) ≤ (q ^ 2 - 1) / 2`. -/
theorem r19_length_le_half_sq_sub_one {q γ μ : ℕ} (hμ : 2 * (2 * μ + 1) ≤ γ) :
    (2 * μ + 1) * ((q ^ 2 - 1) / γ) ≤ (q ^ 2 - 1) / 2 := by
  calc (2 * μ + 1) * ((q ^ 2 - 1) / γ)
      ≤ (2 * μ + 1) * ((q ^ 2 - 1) / (2 * (2 * μ + 1))) :=
        Nat.mul_le_mul_left (2 * μ + 1) (Nat.div_le_div_left hμ (by positivity))
    _ = (2 * μ + 1) * (((q ^ 2 - 1) / 2) / (2 * μ + 1)) := by rw [Nat.div_div_eq_div_mul]
    _ ≤ (q ^ 2 - 1) / 2 := Nat.mul_div_le ((q ^ 2 - 1) / 2) (2 * μ + 1)

/-- Length upper bound for the He–Wang–Huang–Chen coset family: `2 ≤ m` implies
`(q ^ 2 - 1) / m ≤ (q ^ 2 - 1) / 2`. -/
theorem r20_length_le_half_sq_sub_one {q m : ℕ} (hm : 2 ≤ m) :
    (q ^ 2 - 1) / m ≤ (q ^ 2 - 1) / 2 :=
  Nat.div_le_div_left hm (by decide)

/-- Parameter predicate `(n, d)` for codes obtainable directly (`ℓ = 0`) or via the propagation
rule (`ℓ ≤ d₀ - 2`, `n₀ = n + ℓ`, `d₀ = d + ℓ`) from the four length-bounded multiplicative-coset
families (Campion–Hernando–McGuire, the two Li–Tian–Cao–Liu families, and He–Wang–Huang–Chen). -/
def IsCosetFamilyR17ToR20Params (q n d : ℕ) : Prop :=
  ∃ n₀ d₀ ℓ : ℕ,
    ((∃ lam τ ρ σ : ℕ, 1 < lam ∧ 1 < τ ∧ 1 < ρ ∧ lam ∣ q - 1 ∧ τ ∣ q + 1 ∧ ρ ∣ q + 1 ∧
        Nat.Coprime lam τ ∧ 2 ≤ σ ∧ σ ≤ ρ / (Nat.gcd lam ρ * Nat.gcd τ ρ) ∧ n₀ = lam * τ * σ ∧
        2 ≤ d₀ ∧ ((2 ∣ lam ∧ 2 * d₀ ≤ lam + 4 * τ) ∨
          (Odd lam ∧ (lam < τ ∨ 2 ∣ τ ∨ ρ = 2) ∧ d₀ ≤ lam + τ) ∨
          (Odd lam ∧ τ < lam ∧ Odd τ ∧ ρ ≠ 2 ∧ 2 * d₀ ≤ lam + 3 * τ))) ∨
      (∃ γ μ : ℕ, q % 4 = 3 ∧ γ ∣ 2 * (q - 1) ∧ ¬ (γ ∣ q - 1) ∧ 4 * (μ + 1) ≤ γ ∧
        n₀ = (μ + 1) * ((q ^ 2 - 1) / γ) ∧ 2 ≤ d₀ ∧
        4 * γ * (d₀ - 1) ≤ (γ + 4 + 8 * μ) * (q - 1)) ∨
      (∃ γ μ : ℕ, 2 ∣ γ ∧ γ ∣ q + 1 ∧ γ % 4 = 2 ∧ 2 * (2 * μ + 1) ≤ γ ∧
        n₀ = (2 * μ + 1) * ((q ^ 2 - 1) / γ) ∧ 2 ≤ d₀ ∧
        d₀ ≤ (q + 1) / 2 + (μ + 1) * ((q + 1) / γ) - 1) ∨
      (∃ m m₁ m₂ : ℕ, 2 ≤ m ∧ 0 < m₁ ∧ 0 < m₂ ∧ Even m₁ ∧ Even m₂ ∧ m₁ ∣ q - 1 ∧ m₂ ∣ q + 1 ∧
        Nat.gcd m₁ m₂ = 2 ∧ m * (m₁ + m₂ - 2) = m₁ * m₂ ∧ ¬ (m ∣ q - 1) ∧ ¬ (m ∣ q + 1) ∧
        n₀ = (q ^ 2 - 1) / m ∧ 2 ≤ d₀ ∧ q < 2 * d₀)) ∧
    ℓ ≤ d₀ - 2 ∧ n₀ = n + ℓ ∧ d₀ = d + ℓ

/-- Defining characterization for `IsCosetFamilyR17ToR20Params`. -/
theorem isCosetFamilyR17ToR20Params_def (q n d : ℕ) :
    IsCosetFamilyR17ToR20Params q n d ↔
      ∃ n₀ d₀ ℓ : ℕ,
        ((∃ lam τ ρ σ : ℕ, 1 < lam ∧ 1 < τ ∧ 1 < ρ ∧ lam ∣ q - 1 ∧ τ ∣ q + 1 ∧ ρ ∣ q + 1 ∧
            Nat.Coprime lam τ ∧ 2 ≤ σ ∧ σ ≤ ρ / (Nat.gcd lam ρ * Nat.gcd τ ρ) ∧ n₀ = lam * τ * σ ∧
            2 ≤ d₀ ∧ ((2 ∣ lam ∧ 2 * d₀ ≤ lam + 4 * τ) ∨
              (Odd lam ∧ (lam < τ ∨ 2 ∣ τ ∨ ρ = 2) ∧ d₀ ≤ lam + τ) ∨
              (Odd lam ∧ τ < lam ∧ Odd τ ∧ ρ ≠ 2 ∧ 2 * d₀ ≤ lam + 3 * τ))) ∨
          (∃ γ μ : ℕ, q % 4 = 3 ∧ γ ∣ 2 * (q - 1) ∧ ¬ (γ ∣ q - 1) ∧ 4 * (μ + 1) ≤ γ ∧
            n₀ = (μ + 1) * ((q ^ 2 - 1) / γ) ∧ 2 ≤ d₀ ∧
            4 * γ * (d₀ - 1) ≤ (γ + 4 + 8 * μ) * (q - 1)) ∨
          (∃ γ μ : ℕ, 2 ∣ γ ∧ γ ∣ q + 1 ∧ γ % 4 = 2 ∧ 2 * (2 * μ + 1) ≤ γ ∧
            n₀ = (2 * μ + 1) * ((q ^ 2 - 1) / γ) ∧ 2 ≤ d₀ ∧
            d₀ ≤ (q + 1) / 2 + (μ + 1) * ((q + 1) / γ) - 1) ∨
          (∃ m m₁ m₂ : ℕ, 2 ≤ m ∧ 0 < m₁ ∧ 0 < m₂ ∧ Even m₁ ∧ Even m₂ ∧ m₁ ∣ q - 1 ∧ m₂ ∣ q + 1 ∧
            Nat.gcd m₁ m₂ = 2 ∧ m * (m₁ + m₂ - 2) = m₁ * m₂ ∧ ¬ (m ∣ q - 1) ∧ ¬ (m ∣ q + 1) ∧
            n₀ = (q ^ 2 - 1) / m ∧ 2 ≤ d₀ ∧ q < 2 * d₀)) ∧
        ℓ ≤ d₀ - 2 ∧ n₀ = n + ℓ ∧ d₀ = d + ℓ := Iff.rfl

/-- For odd `q ≥ 3` and `n > (q ^ 2 - 1) / 2`, no code from the four length-bounded
multiplicative-coset families (directly or via the propagation rule) attains length `n`. -/
theorem not_isCosetFamilyR17ToR20Params_of_gt_half {q n d : ℕ}
    (hq : Odd q) (hq3 : 3 ≤ q) (hn : (q ^ 2 - 1) / 2 < n) :
    ¬ IsCosetFamilyR17ToR20Params q n d := by
  rintro ⟨n₀, d₀, ℓ, horig, -, hn_eq, -⟩
  have hle : n₀ ≤ (q ^ 2 - 1) / 2 := by
    rcases horig with
      ⟨lam, τ, ρ, σ, hlam1, hτ1, _, hlam_dvd, hτ_dvd, hρ_dvd, hcop, -, hσ_div, rfl, -, -⟩ |
      ⟨γ, μ, -, -, -, hμ, rfl, -, -⟩ | ⟨γ, μ, -, -, -, hμ, rfl, -, -⟩ |
      ⟨m, _, _, hm2, -, -, -, -, -, -, -, -, -, -, rfl, -, -⟩
    · have hκ_pos : 0 < Nat.gcd lam ρ * Nat.gcd τ ρ :=
        Nat.mul_pos (Nat.gcd_pos_of_pos_left ρ (by omega)) (Nat.gcd_pos_of_pos_left ρ (by omega))
      exact r17_length_le_half_sq_sub_one hq hq3 hlam_dvd hτ_dvd hρ_dvd hcop
        ((Nat.le_div_iff_mul_le hκ_pos).mp hσ_div)
    · exact (r18_length_le_quarter_sq_sub_one hμ).trans
        (Nat.div_le_div_left (by decide) (by decide))
    · exact r19_length_le_half_sq_sub_one hμ
    · exact r20_length_le_half_sq_sub_one hm2
  omega

/-! ### 2. Explicit cyclic-generator subsets for the second family and coset comparison -/

/-- Explicit cyclic-generator realization of the second complement family over `K`
(`|K| = q ^ 2`, `q` odd): whenever `1 ≤ R`, `1 ≤ b`, `R + b ≤ q - 1`, and `b ≤ (q + 1) / 2`,
choosing primitive powers `C₁ = {ξ ^ j : 0 ≤ j < R - 1} ⊆ fqUnitSet K q` (`ξ = g ^ (q + 1)`) and
`D = {ρ ^ j : 0 ≤ j < b} ⊆ unitNormSet K q \ {-1}` (`ρ = g ^ (q - 1)`) yields
`IsAdmissibleTable1Params K q (R + b) ((R : ℤ) * (b : ℤ)) ((q - R) * (q - b))`. -/
theorem isAdmissibleTable1Params_second_family_of_le
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q R b : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    (hR : 1 ≤ R) (hb : 1 ≤ b) (hS_ub : R + b ≤ q - 1) (hb_half : b ≤ (q + 1) / 2) :
    IsAdmissibleTable1Params K q (R + b) ((R : ℤ) * (b : ℤ)) ((q - R) * (q - b)) := by
  obtain ⟨g, hg⟩ := exists_primitive_generator hK
  let ξ : K := (g : K) ^ (q + 1)
  let ρ : K := (g : K) ^ (q - 1)
  have hξ_ord : orderOf ξ = q - 1 := orderOf_pow_q_add_one hg
  have hρ_ord : orderOf ρ = q + 1 := orderOf_pow_q_sub_one hK hg
  have hρ_half : ρ ^ ((q + 1) / 2) = -1 := neg_one_eq_pow_half_of_orderOf hq hK hg
  let C₁ : Finset K := (Finset.range (R - 1)).image (fun j ↦ ξ ^ j)
  let D : Finset K := (Finset.range b).image (fun j ↦ ρ ^ j)
  have hC₁_card : C₁.card = R - 1 :=
    (Finset.card_image_of_injOn (pow_injOn_Iio_orderOf.mono fun j hj ↦ by
      rw [Set.mem_Iio, hξ_ord]; have := Finset.mem_range.mp hj; omega)).trans (Finset.card_range _)
  have hD_card : D.card = b :=
    (Finset.card_image_of_injOn (pow_injOn_Iio_orderOf.mono fun j hj ↦ by
      rw [Set.mem_Iio, hρ_ord]; have := Finset.mem_range.mp hj; omega)).trans (Finset.card_range _)
  have hC₁_sub : C₁ ⊆ fqUnitSet K q := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_fqUnitSet_iff_pow_sub_one hK, ← pow_mul, mul_comm, pow_mul, ← hξ_ord,
      pow_orderOf_eq_one, one_pow]
  have hD_sub : D ⊆ unitNormSet K q \ {-1} := fun z hz ↦ by
    obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hz
    have hj_lt : j < b := Finset.mem_range.mp hj_mem
    rw [Finset.mem_sdiff, mem_unitNormSet, Finset.mem_singleton, ← hρ_half]
    refine ⟨by rw [← pow_mul, mul_comm, pow_mul, ← hρ_ord, pow_orderOf_eq_one, one_pow],
      fun heq ↦ ?_⟩
    have := pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hρ_ord]; omega)
      (by rw [Set.mem_Iio, hρ_ord]; omega) heq
    omega
  rw [isAdmissibleTable1Params_def]
  refine Or.inr (Or.inl ⟨C₁, D, hC₁_sub, hD_sub, by omega, by omega, by omega, ?_, ?_⟩)
  · rw [hC₁_card, hD_card, Nat.sub_add_cancel hR]
  · rw [secondLengthN2_def, hC₁_card, hD_card, Nat.sub_sub, Nat.sub_add_cancel hR]

/-- Two-parameter coset-comparison family at length `n = (q - R)(q - b)` over `K` (`|K| = q ^ 2`,
`q` odd): for `R, b ≥ 2`, `R + b ≥ 5`, and `2 R b + 4(R + b) + 1 < q`, pure
`[[n, n + 2 - 2 d, d]]_q` quantum MDS codes exist for all `2 ≤ d ≤ d_* = q - (R + b) + 1` with
`d_* > q / 2 + 1`, strictly outperforming the twelve congruence-constrained coset families by at
least `(q - 1) / 2 - R b - 2(R + b) > 0`, while no code from the four length-bounded coset
families attains length `n`. -/
theorem second_coset_family_improvement
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q R b : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    (hR : 2 ≤ R) (hb : 2 ≤ b) (hS : 5 ≤ R + b)
    (hq_bound : 2 * R * b + 4 * (R + b) + 1 < q) :
    (∀ d : ℕ, 2 ≤ d → d ≤ q - (R + b) + 1 →
      ExistsPureQuantumMDS K hK ((q - R) * (q - b)) ((q - R) * (q - b) + 2 - 2 * d) d) ∧
    (q : ℝ) / 2 + 1 < ((q - (R + b) + 1 : ℕ) : ℝ) ∧
    0 < (((q - 1) / 2 : ℕ) : ℤ) - ((R * b : ℕ) : ℤ) - 2 * ((R + b : ℕ) : ℤ) ∧
    (∀ d : ℕ, IsCosetFamilyR5ToR16Params q ((q - R) * (q - b)) d →
      (d : ℤ) ≤ ((q + 3) / 2 : ℕ) + ((R + b : ℕ) : ℤ) + ((R * b : ℕ) : ℤ) ∧
      (((q - 1) / 2 : ℕ) : ℤ) - ((R * b : ℕ) : ℤ) - 2 * ((R + b : ℕ) : ℤ) ≤
        ((q - (R + b) + 1 : ℕ) : ℤ) - (d : ℤ)) ∧
    (∀ d : ℕ, ¬ IsCosetFamilyR17ToR20Params q ((q - R) * (q - b)) d) := by
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  have hadm : IsAdmissibleTable1Params K q (R + b) ((R : ℤ) * (b : ℤ)) ((q - R) * (q - b)) :=
    isAdmissibleTable1Params_second_family_of_le hq hK (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_, hex⟩ := hadm.existsPureQuantumMDS hq hK
  have hθ_gt : ((R + b : ℕ) : ℤ) < (R : ℤ) * (b : ℤ) := by
    have hnn : (0 : ℤ) ≤ ((R : ℤ) - 2) * ((b : ℤ) - 2) := mul_nonneg (by omega) (by omega)
    have hS5 : (5 : ℤ) ≤ (R : ℤ) + (b : ℤ) := by exact_mod_cast hS
    rw [Nat.cast_add]; linarith
  have hqb_int : 2 * ((R : ℤ) * (b : ℤ)) + 4 * ((R + b : ℕ) : ℤ) + 1 < (q : ℤ) := by
    have hcast : ((2 * R * b + 4 * (R + b) + 1 : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast hq_bound
    push_cast at hcast; rw [Nat.cast_add]; linarith
  obtain ⟨_, hcoset_pos, -⟩ := hadm.coset_explicit_improvement hq hK (by omega)
  obtain ⟨hgain_pos, hcoset⟩ := hcoset_pos hθ_gt hqb_int
  have hn_gt_half : (q ^ 2 - 1) / 2 < (q - R) * (q - b) := by
    have hprod : q ^ 2 < 2 * ((q - R) * (q - b)) := by
      zify [show R ≤ q by omega, show b ≤ q by omega]; nlinarith
    omega
  refine ⟨hex, half_add_one_lt_max_dist_of_le_half hq (by omega),
    by rw [Nat.cast_mul]; linarith, fun d hd ↦ ?_,
    fun d ↦ not_isCosetFamilyR17ToR20Params_of_gt_half hq hq3 hn_gt_half⟩
  obtain ⟨hub, hdiff⟩ := hcoset d hd
  exact ⟨by rw [Nat.cast_mul]; exact hub, by rw [Nat.cast_mul]; linarith⟩

/-! ### 3. Concrete intended-domain joint non-vacuity benchmarks on `GaloisField p 2` -/

/-- The quadratic Galois field `GaloisField p 2` has cardinality `p ^ 2`. -/
theorem card_galoisField_two (p : ℕ) [Fact p.Prime] [Fintype (GaloisField p 2)] :
    Fintype.card (GaloisField p 2) = p ^ 2 :=
  (Nat.card_eq_fintype_card (α := GaloisField p 2)).symm.trans (GaloisField.card p 2 (by decide))

/-- Unconditional `GaloisField 11 2` (`q = 11`) benchmark at `(R, b) = (2, 3)` (`n = 72`,
`d_* = 7`): pure `[[72, 72 + 2 - 2 d, d]]_{11}` quantum MDS codes exist for `2 ≤ d ≤ 7`, strictly
improving on the Fang–Wen–Fu trace–subspace and trace–norm constructions at length `72`, while no
code from the four length-bounded coset families attains length `72`. -/
theorem galoisField_11_sq_quantum_mds_benchmark :
    ∃ (hp : Fact (Nat.Prime 11)) (instF : Fintype (@GaloisField 11 hp 2))
      (instD : DecidableEq (@GaloisField 11 hp 2)),
      (∀ d : ℕ, 2 ≤ d → d ≤ 7 →
        @ExistsPureQuantumMDS (@GaloisField 11 hp 2) _ instF instD 11
          (@card_galoisField_two 11 hp instF) 72 (72 + 2 - 2 * d) d) ∧
      (∀ d : ℕ, IsFWFTraceSubspaceParams 11 72 d → d < 7) ∧
      (∀ d : ℕ, @IsFWFTraceNormParams (@GaloisField 11 hp 2) _ instF instD 11 72 d → d < 7) ∧
      (∀ d : ℕ, ¬ IsCosetFamilyR17ToR20Params 11 72 d) := by
  classical
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  let instF : Fintype (GaloisField 11 2) := Fintype.ofFinite (GaloisField 11 2)
  have hq : Odd 11 := ⟨5, rfl⟩
  have hK := card_galoisField_two 11
  have hadm := isAdmissibleTable1Params_second_family_of_le (K := GaloisField 11 2)
    (q := 11) (R := 2) (b := 3) hq hK (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, hex⟩ := hadm.existsPureQuantumMDS hq hK
  obtain ⟨_, hR3, hR4⟩ := hadm.trace_comparison_improvement hq hK (by decide) (by decide)
  exact ⟨hp, instF, inferInstance, hex, fun d hd ↦ (hR3 d hd).1, fun d hd ↦ (hR4 d hd).1,
    fun d ↦ not_isCosetFamilyR17ToR20Params_of_gt_half hq (by decide) (by decide)⟩

/-- Unconditional `GaloisField 13 2` (`q = 13`) benchmark for the negative-`θ` coset regime
(`S = 3`, `θ = -2`, `n = 128`, `d_* = 11`): pure `[[128, 108, 11]]_{13}` quantum MDS existence
jointly with strict improvements over the Fang–Wen–Fu trace–subspace, trace–norm, and twelve
congruence-constrained coset families (`d ≤ 10 < 11`), and non-attainability by the four
length-bounded coset families. -/
theorem galoisField_13_sq_neg_theta_coset_benchmark :
    ∃ (hp : Fact (Nat.Prime 13)) (instF : Fintype (@GaloisField 13 hp 2))
      (instD : DecidableEq (@GaloisField 13 hp 2)),
      @ExistsPureQuantumMDS (@GaloisField 13 hp 2) _ instF instD 13
        (@card_galoisField_two 13 hp instF) 128 108 11 ∧
      (∀ d : ℕ, IsFWFTraceSubspaceParams 13 128 d → d < 11) ∧
      (∀ d : ℕ, @IsFWFTraceNormParams (@GaloisField 13 hp 2) _ instF instD 13 128 d → d < 11) ∧
      (∀ d : ℕ, IsCosetFamilyR5ToR16Params 13 128 d → d ≤ 10) ∧
      (∀ d : ℕ, ¬ IsCosetFamilyR17ToR20Params 13 128 d) := by
  classical
  have hp : Fact (Nat.Prime 13) := ⟨by decide⟩
  let instF : Fintype (GaloisField 13 2) := Fintype.ofFinite (GaloisField 13 2)
  have hq : Odd 13 := ⟨6, rfl⟩
  have hK := card_galoisField_two 13
  have hN₁_card : (fqNonsquareUnits (GaloisField 13 2) 13).card = 6 := card_fqNonsquareUnits hq hK
  obtain ⟨N₁, hN₁_sub, hN₁_2⟩ := Finset.exists_subset_card_eq (s := fqNonsquareUnits _ 13)
    (by omega : 2 ≤ (fqNonsquareUnits (GaloisField 13 2) 13).card)
  have h1_even : (1 : GaloisField 13 2) ∈ unitNormEven (GaloisField 13 2) 13 :=
    mem_unitNormEven.mpr ⟨one_mem_unitNormSet, 1, one_mem_unitNormSet, one_pow 2⟩
  have hadm : IsAdmissibleTable1Params (GaloisField 13 2) 13 3 (-2) 128 := by
    rw [isAdmissibleTable1Params_def]
    exact Or.inl ⟨∅, N₁, {1}, ∅, Finset.empty_subset _, hN₁_sub,
      Finset.singleton_subset_iff.mpr h1_even, Finset.empty_subset _, by simp, by simp [hN₁_2],
      by simp [hN₁_2], by simp [hN₁_2], by simp [firstLengthN1_def, hN₁_2]⟩
  obtain ⟨hmul_mds, _, hneg⟩ := hadm.coset_explicit_improvement hq hK (by decide)
  obtain ⟨_, hcoset⟩ := hneg (by decide) (by decide) (by decide)
  obtain ⟨_, hR3, hR4⟩ := hadm.trace_comparison_improvement hq hK (by decide) (by decide)
  refine ⟨hp, instF, inferInstance, hmul_mds, fun d hd ↦ (hR3 d hd).1, fun d hd ↦ (hR4 d hd).1,
    fun d hd ↦ ?_, fun d ↦ not_isCosetFamilyR17ToR20Params_of_gt_half hq (by decide) (by decide)⟩
  have hub := (hcoset d hd).1; omega

/-- Unconditional `GaloisField 37 2` (`q = 37`) joint benchmark at `(R, b) = (2, 3)` (`S = 5`,
`θ = 6`, `n = 1190`, `d_* = 33 > 37 / 2 + 1`): pure `[[1190, 1190 + 2 - 2 d, d]]_{37}` quantum MDS
codes exist for `2 ≤ d ≤ 33`, both a trace–subspace code (`d = 15`) and a congruence-constrained
coset code (`d = 25`) are inhabited at length `1190`, and `d_* = 33` strictly beats every
trace–subspace, trace–norm, and congruence-constrained coset (`d ≤ 31`) code at length `1190` while
no code from the four length-bounded coset families attains length `1190`. -/
theorem galoisField_37_sq_second_coset_benchmark :
    ∃ (hp : Fact (Nat.Prime 37)) (instF : Fintype (@GaloisField 37 hp 2))
      (instD : DecidableEq (@GaloisField 37 hp 2)),
      (∀ d : ℕ, 2 ≤ d → d ≤ 33 →
        @ExistsPureQuantumMDS (@GaloisField 37 hp 2) _ instF instD 37
          (@card_galoisField_two 37 hp instF) 1190 (1190 + 2 - 2 * d) d) ∧
      IsFWFTraceSubspaceParams 37 1190 15 ∧
      IsCosetFamilyR5ToR16Params 37 1190 25 ∧
      (∀ d : ℕ, IsFWFTraceSubspaceParams 37 1190 d → d < 33) ∧
      (∀ d : ℕ, @IsFWFTraceNormParams (@GaloisField 37 hp 2) _ instF instD 37 1190 d → d < 33) ∧
      (∀ d : ℕ, IsCosetFamilyR5ToR16Params 37 1190 d → d ≤ 31) ∧
      (∀ d : ℕ, ¬ IsCosetFamilyR17ToR20Params 37 1190 d) := by
  classical
  have hp : Fact (Nat.Prime 37) := ⟨by decide⟩
  let instF : Fintype (GaloisField 37 2) := Fintype.ofFinite (GaloisField 37 2)
  have hq : Odd 37 := ⟨18, rfl⟩
  have hK := card_galoisField_two 37
  obtain ⟨hex, -, -, hcoset, hR17⟩ :=
    second_coset_family_improvement (K := GaloisField 37 2) (q := 37) (R := 2) (b := 3)
      hq hK (by decide) (by decide) (by decide) (by decide)
  have hadm := isAdmissibleTable1Params_second_family_of_le (K := GaloisField 37 2)
    (q := 37) (R := 2) (b := 3) hq hK (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, hR3, hR4⟩ := hadm.trace_comparison_improvement hq hK (by decide) (by decide)
  have hinh_R3 : IsFWFTraceSubspaceParams 37 1190 15 := by
    rw [isFWFTraceSubspaceParams_def]
    exact ⟨24, 24, 25, 10, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  have hinh_R14 : IsCosetFamilyR5ToR16Params 37 1190 25 := by
    rw [isCosetFamilyR5ToR16Params_def]
    refine ⟨1197, 32, 7, ?_, by decide, by decide, by decide⟩
    rw [isCosetFamilyR5ToR16Origin_def]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨12, 1, 21, by decide, ⟨6, rfl⟩, by decide, by decide, by decide, by decide,
        Or.inr ⟨by decide, by decide, ⟨10, rfl⟩, by decide⟩⟩)))))))))
  refine ⟨hp, instF, inferInstance, hex, hinh_R3, hinh_R14, fun d hd ↦ (hR3 d hd).1,
    fun d hd ↦ (hR4 d hd).1, fun d hd ↦ ?_, hR17⟩
  have hub := (hcoset d hd).1; omega

/-- Concrete joint non-vacuity witness for `IsFWFTraceNormParams` over `GaloisField 11 2`
(`q = 11`): choosing `C = {0}` and `N = {1}` produces an admissible trace–norm parameter pair
`(n, 2)` with `1 ≤ n < 11 ^ 2`. -/
theorem galoisField_11_sq_fwf_trace_norm_witness :
    ∃ (hp : Fact (Nat.Prime 11)) (instF : Fintype (@GaloisField 11 hp 2))
      (instD : DecidableEq (@GaloisField 11 hp 2)) (n d : ℕ),
      2 ≤ d ∧ 1 ≤ n ∧ n < 11 ^ 2 ∧
      @IsFWFTraceNormParams (@GaloisField 11 hp 2) _ instF instD 11 n d := by
  classical
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  let instF : Fintype (GaloisField 11 2) := Fintype.ofFinite (GaloisField 11 2)
  have hq : Odd 11 := ⟨5, rfl⟩
  have hK := card_galoisField_two 11
  let C : Finset (GaloisField 11 2) := {0}
  let N : Finset (GaloisField 11 2) := {1}
  have hC : C ⊆ fqSet (GaloisField 11 2) 11 :=
    Finset.singleton_subset_iff.mpr (zero_mem_fqSet hK)
  have hN : N ⊆ fqUnitSet (GaloisField 11 2) 11 :=
    Finset.singleton_subset_iff.mpr (mem_fqUnitSet.mpr ⟨one_ne_zero, one_pow 11⟩)
  let A₁ := C.biUnion (traceFiberL (GaloisField 11 2) 11)
  let A₂ := insert (0 : GaloisField 11 2) (N.biUnion (normFiberU (GaloisField 11 2) 11))
  let n : ℕ := 1 + C.card * 11 + N.card * 12 - (A₁ ∩ A₂).card
  have h_witness : IsFWFTraceNormParams (GaloisField 11 2) 11 n 2 := by
    rw [isFWFTraceNormParams_def]
    exact ⟨C, N, 2, 0, hC, hN, by simp [C], by simp [C], by simp [N], by simp [N],
      le_rfl, by simp [C, N], le_rfl, by simp [n, A₁, A₂], rfl⟩
  have hlt : n < 11 ^ 2 := by
    have hsub_le : (A₁ ∩ A₂).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
    have hcard1 : A₁.card = 11 := by
      simpa [A₁, C] using card_biUnion_traceFiberL hq hK hC
    dsimp [n]
    simp only [C, N, Finset.card_singleton]
    omega
  exact ⟨hp, instF, inferInstance, n, 2, le_rfl, h_witness.one_le_length hq hK, hlt, h_witness⟩

/-- Concrete non-vacuity witness for `IsCosetFamilyR17ToR20Params` at `q = 11`: the first
length-bounded coset branch (`λ = 5`, `τ = 3`, `ρ = 4`, `σ = 2`) yields an admissible
`[[30, 28, 2]]_{11}` parameter pair `(30, 2)` with `30 ≤ (11 ^ 2 - 1) / 2`. -/
theorem galoisField_11_sq_r17_coset_witness :
    IsCosetFamilyR17ToR20Params 11 30 2 := by
  rw [isCosetFamilyR17ToR20Params_def]
  refine ⟨30, 2, 0, Or.inl ⟨5, 3, 4, 2, ?_⟩, ?_⟩
  · decide
  · decide

end Papers.arxiv_2609_09943
