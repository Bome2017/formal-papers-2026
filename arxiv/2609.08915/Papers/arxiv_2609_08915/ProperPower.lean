module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.ExactFamilies

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Six-Letter Explanations and the Proper-Power Rank-One Family

Proofs of the six-letter explanations at order two including `L_5(2) = 11`
(`M-cor:six-explanations`), the rank-one mass-comparison range (`M-rem:mass-range`), and the
proper-power rank-one family of mass `q - 1` (`M-prop:proper-power`, `M-rem:proper-power-scope`)
from Sections 9.4 and 10 (`M-sec:cluster`, `M-sec:rank-sensitive`) of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `minRelFreeDiam_five_two`, `clusterTowerFamily`, `six_explanations` (`M-cor:six-explanations`).
- `mass_range_comparison` (`M-rem:mass-range`).
- `properPowerAlphabet`, `properPowerReal`, `properPowerRel`, `proper_power_family`
  (`M-prop:proper-power`), `proper_power_scope` (`M-rem:proper-power-scope`).

## Source correspondence

- `M-cor:six-explanations` (lines 1553–1586): `minRelFreeDiam_five_two`, `six_explanations`.
- `M-rem:mass-range` (lines 1602–1614): `mass_range_comparison`.
- `M-prop:proper-power` (lines 1618–1720): `proper_power_family`.
- `M-rem:proper-power-scope` (lines 1722–1734): `proper_power_scope`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

section SixExplanations

/-- **`M-cor:six-explanations` (1) (`L_5(2) = 11`, lines 1556–1560)**: the exact minimum diameter of
a five-element `2`-relation-free integer alphabet is `minRelFreeDiam 5 2 = 11`, attained by
`fiveRelFreeTwo = ![0, 1, 4, 9, 11]`. -/
theorem minRelFreeDiam_five_two : minRelFreeDiam 5 2 = 11 := by
  obtain ⟨θ, hθ_sm, hθ_bd, hθ_li⟩ := exists_rationally_independent_strictMono_Ioo 3
  have hcl := cluster_family_exact (q := 2) (by decide) hθ_sm hθ_bd hθ_li
  have hrel_eq : clusterRel 3 2 = sixHypRows 3 := by
    ext y; fin_cases y <;> decide
  have hprof_eq : zeroProfile 2 (clusterFamily 2 θ) = flatZeroProfile 8 := by
    ext γ
    rw [hcl.2.2.2.1 γ]
    change (γ = 0 ∨ γ = clusterRel 3 2 ∨ γ = -clusterRel 3 2) ↔
      (γ = 0 ∨ ∃ k : Fin 35, (8 : ℕ).testBit k.val = true ∧
        (γ = sixHypRows k ∨ γ = -sixHypRows k))
    rw [hrel_eq]
    constructor
    · rintro (rfl | h | h)
      · exact Or.inl rfl
      · exact Or.inr ⟨3, by decide, Or.inl h⟩
      · exact Or.inr ⟨3, by decide, Or.inr h⟩
    · rintro (rfl | ⟨k, hk, h⟩)
      · exact Or.inl rfl
      · have hk3 : k = 3 := by fin_cases k <;> revert hk <;> decide
        subst hk3; exact Or.inr h
  have h8_feas : (8 : ℕ) ∈ feasibleFlats := by decide
  have hmask : zeroMask2 (clusterFamily 2 θ) = 8 := by
    have hprof2 := zeroProfile_eq_flatZeroProfile hcl.1
    rw [hprof_eq] at hprof2
    exact ((flatZeroProfile_eq_iff_of_lt (by decide : 8 < 2 ^ 35) (zeroMask2_lt _)).mp
      hprof2).symm
  have hrec8 : recordedDiam 8 = 22 := by
    have hd := (six_classification_prop.2.2.2.1 8 h8_feas).2.2.1.symm
    rw [hd, show (8 : ℕ) = 2 ^ 3 from rfl, extremal_models_six_two.2.1.2.2.1]
    decide
  have hdiam22 : minModelDiam 2 (clusterFamily 2 θ) = 22 :=
    (minModelDiam_eq_recordedDiam hcl.1 h8_feas hmask).trans hrec8
  have h2L : 2 * minRelFreeDiam 5 2 = 22 := hcl.2.2.2.2.2.symm.trans hdiam22
  omega

/-- Iterated power-appending tower `clusterTowerFamily q θ s : Fin (4 + s + 1) → ℝ` starting from
the five-letter cluster alphabet `clusterFamily q θ` (`M-cor:six-explanations` (3)). -/
def clusterTowerFamily (q : ℕ) (θ : Fin 2 → ℝ) : ∀ s : ℕ, Fin (4 + s + 1) → ℝ
  | 0 => clusterFamily q θ
  | s + 1 => appendQMax q (clusterTowerFamily q θ s)

/-- **`M-cor:six-explanations` (`lines 1553–1586`)**:
1. `minRelFreeDiam 5 2 = 11` (attained by `fiveRelFreeTwo = ![0, 1, 4, 9, 11]`), and the six-letter
   cluster family (`k = 5, q = 2`) has exact minimum diameter `22` attained by
   `clusterModel 2 fiveRelFreeTwo = ![0, 11, 12, 15, 20, 22] = recordedModel 8`.
2. Appending `q ^ 2` to the five-letter cluster alphabet gives short-relation rank `2` and exact
   minimum diameter `q ^ 2 * minRelFreeDiam 4 q` (`24` at `q = 2` with model
   `![0, 6, 7, 10, 12, 24] = recordedModel (flatMask2 2 9)`, and `99 < 108` at `q = 3`).
3. Iterating `appendQMax` `s` times (`m = 5 + s ≥ 5`) gives short-relation rank `s + 1 = m - 4` and
   exact minimum diameter `q ^ (s + 1) * minRelFreeDiam 4 q` (`3 * 2 ^ (s + 2) = 3 * 2 ^ (m - 3)` at
   `q = 2`). -/
theorem six_explanations :
    (minRelFreeDiam 5 2 = 11 ∧
      clusterModel 2 fiveRelFreeTwo = ![0, 11, 12, 15, 20, 22] ∧
      clusterModel 2 fiveRelFreeTwo = recordedModel 8 ∧
      ∀ θ : Fin 3 → ℝ, StrictMono θ → (∀ i, 0 < θ i ∧ θ i < 1) →
        LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) →
        minModelDiam 2 (clusterFamily 2 θ) = 22 ∧
        IsOrderModel 2 (clusterFamily 2 θ) ![0, 11, 12, 15, 20, 22]) ∧
    (∀ (q : ℕ) (θ : Fin 2 → ℝ), 2 ≤ q → StrictMono θ → (∀ i, 0 < θ i ∧ θ i < 1) →
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) →
        shortRelRank q (appendQMax q (clusterFamily q θ)) = 2 ∧
        minModelDiam q (appendQMax q (clusterFamily q θ)) = q ^ 2 * minRelFreeDiam 4 q) ∧
    (appendQMaxInt 2 (clusterModel 2 (rankZeroFourModel 2)) = ![0, 6, 7, 10, 12, 24] ∧
      ![0, 6, 7, 10, 12, 24] = recordedModel (flatMask2 2 9) ∧
      2 ^ 2 * minRelFreeDiam 4 2 = 24 ∧
      3 ^ 2 * minRelFreeDiam 4 3 = 99 ∧ 99 < 3 ^ 4 + 3 ^ 3) ∧
    (∀ (s q : ℕ) (θ : Fin 2 → ℝ), 2 ≤ q → StrictMono θ → (∀ i, 0 < θ i ∧ θ i < 1) →
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) →
        StrictMono (clusterTowerFamily q θ s) ∧
        shortRelRank q (clusterTowerFamily q θ s) = s + 1 ∧
        minModelDiam q (clusterTowerFamily q θ s) = q ^ (s + 1) * minRelFreeDiam 4 q ∧
        (q = 2 → minModelDiam 2 (clusterTowerFamily 2 θ s) = 3 * 2 ^ (s + 2))) := by
  have hm5_eq : clusterModel 2 fiveRelFreeTwo = ![0, 11, 12, 15, 20, 22] := by
    rw [fiveRelFreeTwo_def]; ext y; fin_cases y <;> decide
  have hm5_rec : clusterModel 2 fiveRelFreeTwo = recordedModel 8 := by
    rw [hm5_eq, (show (8 : ℕ) = 2 ^ 3 from rfl), extremal_models_six_two.2.1.2.2.1]
  have hpart1 : ∀ θ : Fin 3 → ℝ, StrictMono θ → (∀ i, 0 < θ i ∧ θ i < 1) →
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) →
        minModelDiam 2 (clusterFamily 2 θ) = 22 ∧
        IsOrderModel 2 (clusterFamily 2 θ) ![0, 11, 12, 15, 20, 22] := by
    intro θ hsm hbd hli
    have hcl := cluster_family_exact (q := 2) (by decide) hsm hbd hli
    have hd22 : minModelDiam 2 (clusterFamily 2 θ) = 22 := by
      rw [hcl.2.2.2.2.2, minRelFreeDiam_five_two]
    have hmod22 := (hcl.2.2.2.2.1 fiveRelFreeTwo hasNoShortRelInt_fiveRelFreeTwo.1
      hasNoShortRelInt_fiveRelFreeTwo.2.1).2.1
    exact ⟨hd22, hm5_eq ▸ hmod22⟩
  have hpart2 : ∀ (q : ℕ) (θ : Fin 2 → ℝ), 2 ≤ q → StrictMono θ → (∀ i, 0 < θ i ∧ θ i < 1) →
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) →
        shortRelRank q (appendQMax q (clusterFamily q θ)) = 2 ∧
        minModelDiam q (appendQMax q (clusterFamily q θ)) = q ^ 2 * minRelFreeDiam 4 q := by
    intro q θ hq hsm hbd hli
    have hcl' := cluster_family_exact hq hsm hbd hli
    have happ := append_qmax_exact (n := 4) (by decide) hq hcl'.1 rfl
    refine ⟨happ.2.2.2.1.trans (by rw [hcl'.2.1]), ?_⟩
    rw [happ.2.2.2.2.2, hcl'.2.2.2.2.2]; ring
  obtain ⟨h4_2, _, _, _, _, _, _⟩ := rankZeroFourModel_table
  have hm6_24 : appendQMaxInt 2 (clusterModel 2 (rankZeroFourModel 2)) =
      ![0, 6, 7, 10, 12, 24] := by
    rw [h4_2]; ext y; fin_cases y <;> decide
  have hL4_2 : minRelFreeDiam 4 2 = 6 := minRelFreeDiam_four_table.1
  have hL4_3 : minRelFreeDiam 4 3 = 11 := minRelFreeDiam_four_table.2.1
  have hpart4 : ∀ (s q : ℕ) (θ : Fin 2 → ℝ), 2 ≤ q → StrictMono θ → (∀ i, 0 < θ i ∧ θ i < 1) →
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) →
        StrictMono (clusterTowerFamily q θ s) ∧
        clusterTowerFamily q θ s 0 = 0 ∧
        shortRelRank q (clusterTowerFamily q θ s) = s + 1 ∧
        minModelDiam q (clusterTowerFamily q θ s) = q ^ (s + 1) * minRelFreeDiam 4 q := by
    intro s q θ hq hsm hbd hli
    induction s with
    | zero =>
      have hcl := cluster_family_exact hq hsm hbd hli
      simpa [clusterTowerFamily] using ⟨hcl.1, rfl, hcl.2.1, hcl.2.2.2.2.2⟩
    | succ s ih =>
      obtain ⟨hsm_s, h0_s, hrk_s, hdm_s⟩ := ih
      have happ := append_qmax_exact (n := 4 + s) (by omega) hq hsm_s h0_s
      have h0_next : appendQMax q (clusterTowerFamily q θ s) 0 = 0 := by
        rw [appendQMax_zero, h0_s]
      exact ⟨happ.1, h0_next, happ.2.2.2.1.trans (by rw [hrk_s]),
        happ.2.2.2.2.2.trans (by rw [hdm_s]; ring)⟩
  refine ⟨⟨minRelFreeDiam_five_two, hm5_eq, hm5_rec, hpart1⟩, hpart2,
    ⟨hm6_24, extremal_models_six_two.2.2.2.1.2.2.1.symm,
      by rw [hL4_2]; decide, by rw [hL4_3]; decide, by decide⟩,
    fun s q θ hq hsm hbd hli ↦ ?_⟩
  obtain ⟨hsm_s, _, hrk_s, hdm_s⟩ := hpart4 s q θ hq hsm hbd hli
  refine ⟨hsm_s, hrk_s, hdm_s, fun hq2 ↦ ?_⟩
  subst hq2
  have hdm2 := (hpart4 s 2 θ (by decide) hsm hbd hli).2.2.2
  rw [hdm2, hL4_2]; ring

end SixExplanations

section MassRangeAndProperPower

/-- **`M-rem:mass-range` (`lines 1602–1614`)**: for `2 ≤ q` and `1 ≤ μ`, the rank-one mass bound
`μ * q * (q + 1)` from `M-prop:rank-one-mass` is at most `q * minRelFreeDiam 4 q` iff
`μ ≤ q / 2 + 1`, with exact equality at `μ = q / 2 + 1` when `q` is even. -/
theorem mass_range_comparison {q μ : ℕ} (hq : 2 ≤ q) :
    (μ * q * (q + 1) ≤ q * minRelFreeDiam 4 q ↔ μ ≤ q / 2 + 1) ∧
    (q % 2 = 0 → (q / 2 + 1) * q * (q + 1) = q * minRelFreeDiam 4 q) := by
  rw [minRelFreeDiam_four_eq hq]
  have hq_pos : 0 < q := by omega
  constructor
  · rw [show μ * q * (q + 1) = q * (μ * (q + 1)) by ring, Nat.mul_le_mul_left_iff hq_pos]
    by_cases hp : q % 2 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
      simp only [show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte]
      have hdiv : (2 * k + 1 + 1) * (2 * k + 1 + 2) / 2 = (k + 1) * (2 * k + 3) := by
        rw [show (2 * k + 1 + 1) * (2 * k + 1 + 2) = 2 * ((k + 1) * (2 * k + 3)) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have hq2 : (2 * k + 1) / 2 = k := by omega
      rw [hdiv, hq2]
      constructor <;> intro h <;> nlinarith
    · simp only [hp, ↓reduceIte, add_zero]
      obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
      have hdiv : (2 * k + 1) * (2 * k + 2) / 2 = (2 * k + 1) * (k + 1) := by
        rw [show (2 * k + 1) * (2 * k + 2) = 2 * ((2 * k + 1) * (k + 1)) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have hq2 : (2 * k) / 2 = k := by omega
      rw [hdiv, hq2]
      constructor <;> intro h <;> nlinarith
  · intro heven
    have hp : q % 2 ≠ 1 := by omega
    simp only [hp, ↓reduceIte, add_zero]
    obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
    have hdiv : (2 * k + 1) * (2 * k + 2) / 2 = (2 * k + 1) * (k + 1) := by
      rw [show (2 * k + 1) * (2 * k + 2) = 2 * ((2 * k + 1) * (k + 1)) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hq2 : (2 * k) / 2 = k := by omega
    rw [hdiv, hq2]; ring

/-- Five-letter proper-power integer alphabet
`{0, r - 1, r (2r + 1), r (2r + 4), (2r - 1) r (2r + 4)}` for `q = 2r` (`M-prop:proper-power`,
`M-eq:proper-power-alphabet`). -/
def properPowerAlphabet (r : ℕ) : Fin 5 → ℤ :=
  let q : ℤ := 2 * (r : ℤ)
  ![0, (r : ℤ) - 1, (r : ℤ) * (q + 1), (r : ℤ) * (q + 4), (q - 1) * (r : ℤ) * (q + 4)]

/-- Definitional unfolding of `properPowerAlphabet`. -/
theorem properPowerAlphabet_def (r : ℕ) :
    properPowerAlphabet r =
      ![0, (r : ℤ) - 1, (r : ℤ) * (2 * (r : ℤ) + 1), (r : ℤ) * (2 * (r : ℤ) + 4),
        (2 * (r : ℤ) - 1) * (r : ℤ) * (2 * (r : ℤ) + 4)] := rfl

/-- Real target alphabet `{0, θ, η, 1, 2r - 1}` of `M-prop:proper-power`. -/
def properPowerReal (r : ℕ) (θ η : ℝ) : Fin 5 → ℝ :=
  ![0, θ, η, 1, 2 * (r : ℝ) - 1]

/-- Definitional unfolding of `properPowerReal`. -/
theorem properPowerReal_def (r : ℕ) (θ η : ℝ) :
    properPowerReal r θ η = ![0, θ, η, 1, 2 * (r : ℝ) - 1] := rfl

/-- Primitive short relation `(2r - 2, 0, 0, -(2r - 1), 1)` of mass `2r - 1`
(`M-prop:proper-power`). -/
def properPowerRel (r : ℕ) : Fin 5 → ℤ :=
  ![2 * (r : ℤ) - 2, 0, 0, -(2 * (r : ℤ) - 1), 1]

/-- Definitional unfolding of `properPowerRel`. -/
theorem properPowerRel_def (r : ℕ) :
    properPowerRel r = ![2 * (r : ℤ) - 2, 0, 0, -(2 * (r : ℤ) - 1), 1] := rfl

private lemma eq_zero_of_mul_B_add_mul_C {r : ℕ} (hr : 2 ≤ r) (hmod : r % 3 ≠ 1)
    {X Y : ℤ} (hX : X.natAbs ≤ 2 * r)
    (heq : X * (2 * (r : ℤ) + 1) + Y * (2 * (r : ℤ) + 4) = 0) :
    X = 0 ∧ Y = 0 := by
  have h3X : 3 * X = (2 * (r : ℤ) + 4) * (X + Y) := by linarith
  have hdvd3 : (3 : ℤ) ∣ X + Y := by
    obtain ⟨kr, rfl | rfl⟩ : ∃ kr : ℕ, r = 3 * kr ∨ r = 3 * kr + 2 := ⟨r / 3, by omega⟩
    · exact ⟨X - (2 * (kr : ℤ) + 1) * (X + Y), by push_cast at h3X; linarith⟩
    · exact ⟨(2 * (kr : ℤ) + 3) * (X + Y) - X, by push_cast at h3X; linarith⟩
  obtain ⟨m, hm⟩ := hdvd3
  have hX_eq : X = (2 * (r : ℤ) + 4) * m := by rw [hm] at h3X; linarith
  have hm0 : m = 0 := by
    rcases (by omega : m ≤ -1 ∨ m = 0 ∨ 1 ≤ m) with hmn | rfl | hmp
    · have : X ≤ -(2 * (r : ℤ) + 4) := by nlinarith
      omega
    · rfl
    · have : 2 * (r : ℤ) + 4 ≤ X := by nlinarith
      omega
  have hX0 : X = 0 := by rw [hX_eq, hm0, mul_zero]
  have hY0 : Y = 0 := by rw [hX0, hm0] at hm; linarith
  exact ⟨hX0, hY0⟩

private lemma properPower_no_pos_free {r : ℕ} (hr : 2 ≤ r) (hmod : r % 3 ≠ 1)
    {ν : Fin 5 → ℤ} (hνb : IsBalanced ν) (hνm : balancedMass ν ≤ 2 * r)
    (hνd : ν 1 * ((r : ℤ) - 1) +
      (r : ℤ) * (ν 2 * (2 * (r : ℤ) + 1) + ν 3 * (2 * (r : ℤ) + 4) +
        ν 4 * ((2 * (r : ℤ) - 1) * (2 * (r : ℤ) + 4))) = 0)
    {kf : ℤ} (hν1 : ν 1 = (r : ℤ) * kf) (hkf1 : 1 ≤ kf) : False := by
  have no_mod3 : ∀ (y u : ℤ), (u = 0 ∨ u = -1 ∨ u = -3) →
      3 * y - (2 * (r : ℤ) + 4) * u ≠ (r : ℤ) - 1 := by
    clear * - hmod
    obtain ⟨kr, rfl | rfl⟩ : ∃ kr : ℕ, r = 3 * kr ∨ r = 3 * kr + 2 := ⟨r / 3, by omega⟩
    · rintro y u (rfl | rfl | rfl) heq <;> push_cast at heq <;> omega
    · rintro y u (rfl | rfl | rfl) heq <;> push_cast at heq <;> omega
  let B : ℤ := 2 * (r : ℤ) + 1
  let C : ℤ := 2 * (r : ℤ) + 4
  let D : ℤ := (2 * (r : ℤ) - 1) * C
  have hν1_abs : (ν 1).natAbs ≤ 2 * r := (hνb.natAbs_le_balancedMass 1).trans hνm
  have hkf_le2 : kf ≤ 2 := by
    by_contra hgt
    have : 3 * (r : ℤ) ≤ ν 1 := by nlinarith
    omega
  have hm_pos : (ν 1).toNat + (ν 2).toNat + (ν 3).toNat + (ν 4).toNat ≤ 2 * r := by
    have h := hνm
    rw [balancedMass_def, Fin.sum_univ_five] at h
    omega
  have hm_neg : (-ν 2).toNat + (-ν 3).toNat ≤ 2 * r := by
    have h := hνb.balancedMass_neg_eq ▸ hνm
    rw [balancedMass_def, Fin.sum_univ_five] at h
    simp only [Pi.neg_apply] at h
    clear * - h; omega
  have hdiv_r : kf * ((r : ℤ) - 1) + ν 2 * B + ν 3 * C + ν 4 * D = 0 := by
    apply mul_left_cancel₀ (show (r : ℤ) ≠ 0 by clear * - hr; omega)
    dsimp [B, C, D]; rw [hν1] at hνd; linarith
  rcases (by clear * - hkf1 hkf_le2; omega : kf = 1 ∨ kf = 2) with rfl | rfl
  · rw [mul_one] at hν1; rw [one_mul] at hdiv_r
    let y := ν 2; let z := ν 3; let t := ν 4
    let v : ℤ := y + z + (2 * (r : ℤ) - 1) * t
    have hres : 3 * y - C * v = (r : ℤ) - 1 := by
      dsimp [v, y, z, t, B, C, D] at hdiv_r ⊢; linarith
    have hy_hi : y ≤ (r : ℤ) := by
      have hp := hm_pos; rw [hν1] at hp; dsimp [y]; clear * - hp; omega
    have hy_lo : -(2 * (r : ℤ)) ≤ y := by
      have hn := hm_neg; dsimp [y]; clear * - hn; omega
    have hv_lt1 : v ≤ 0 := by
      by_contra hv1
      have : 1 ≤ v := Int.lt_iff_add_one_le.mp (not_le.mp hv1)
      dsimp [C] at hres; nlinarith
    have hv_ge_m3 : -3 ≤ v := by
      by_contra hv4
      have : v ≤ -4 := by linarith
      dsimp [C] at hres; nlinarith
    have hv_eq_m2 : v = -2 := by
      have hv_cases : v = 0 ∨ v = -1 ∨ v = -2 ∨ v = -3 := by
        have h1 := hv_lt1; have h2 := hv_ge_m3; dsimp [v, y, z, t] at h1 h2 ⊢
        clear * - h1 h2; omega
      rcases hv_cases with hv | hv | hv | hv
      · exact absurd hres (no_mod3 y v (Or.inl hv))
      · exact absurd hres (no_mod3 y v (Or.inr (Or.inl hv)))
      · exact hv
      · exact absurd hres (no_mod3 y v (Or.inr (Or.inr hv)))
    have hy_val : y = -(r : ℤ) - 3 := by rw [hv_eq_m2] at hres; dsimp [C] at hres; linarith
    have hzt_val : z + (2 * (r : ℤ) - 1) * t = (r : ℤ) + 1 := by
      dsimp [v] at hv_eq_m2; linarith
    by_cases ht_pos : 1 ≤ t
    · have hz_np : z ≤ 2 - (r : ℤ) := by nlinarith
      have hn := hm_neg; dsimp [y, z] at hy_val hz_np
      clear * - hr hy_val hz_np hn; omega
    · have hz_ge : (r : ℤ) + 1 ≤ z := by nlinarith
      have hp := hm_pos; rw [hν1] at hp; dsimp [z] at hz_ge
      clear * - hr hz_ge hp; omega
  · have hν1_2r : ν 1 = 2 * (r : ℤ) := by linarith
    have hnp : ν 2 ≤ 0 ∧ ν 3 ≤ 0 ∧ ν 4 ≤ 0 := by
      have hp := hm_pos; rw [hν1_2r] at hp; clear * - hp; omega
    have hB_pos : 2 * (r : ℤ) + 1 ≤ B := le_rfl
    have hC_pos : 2 * (r : ℤ) + 4 ≤ C := le_rfl
    have hD_pos : 2 * (r : ℤ) + 4 ≤ D := by dsimp [D, C]; nlinarith
    have hnp_cases : (ν 2 = 0 ∧ ν 3 = 0 ∧ ν 4 = 0) ∨ ν 2 ≤ -1 ∨ ν 3 ≤ -1 ∨ ν 4 ≤ -1 := by
      clear * - hnp; omega
    rcases hnp_cases with ⟨h20, h30, h40⟩ | h2n | h3n | h4n
    · rw [h20, h30, h40] at hdiv_r; dsimp [B, C, D] at hdiv_r; clear * - hr hdiv_r; omega
    · nlinarith
    · nlinarith
    · nlinarith

private lemma properPower_anchor_pos {r : ℕ} (hr : 2 ≤ r) (hmod : r % 3 ≠ 1)
    {ν : Fin 5 → ℤ} (hνb : IsBalanced ν) (hνm : balancedMass ν ≤ 2 * r)
    (hν1 : ν 1 = 0)
    (hνa : ν 2 * (2 * (r : ℤ) + 1) + ν 3 * (2 * (r : ℤ) + 4) +
      ν 4 * ((2 * (r : ℤ) - 1) * (2 * (r : ℤ) + 4)) = 0)
    (hν4_ge1 : 1 ≤ ν 4) : ν = properPowerRel r := by
  let B : ℤ := 2 * (r : ℤ) + 1
  let C : ℤ := 2 * (r : ℤ) + 4
  let D : ℤ := (2 * (r : ℤ) - 1) * C
  have hm_neg : (-ν 0).toNat + (-ν 1).toNat + (-ν 2).toNat + (-ν 3).toNat + (-ν 4).toNat ≤
      2 * r := by
    have := hνb.balancedMass_neg_eq ▸ hνm
    simpa [balancedMass_def, Fin.sum_univ_five, add_assoc] using this
  have hν4_eq1 : ν 4 = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ ν 4 := by omega
    have hneg23 : (-ν 2).toNat + (-ν 3).toNat ≤ 2 * r := by omega
    have hlhs : ν 4 * D ≤ ((-ν 2).toNat : ℤ) * B + ((-ν 3).toNat : ℤ) * C := by
      have h2 : -ν 2 ≤ ((-ν 2).toNat : ℤ) := by omega
      have h3 : -ν 3 ≤ ((-ν 3).toNat : ℤ) := by omega
      have hB0 : 0 ≤ B := by dsimp [B]; omega
      have hC0 : 0 ≤ C := by dsimp [C]; omega
      dsimp [B, C, D]; nlinarith
    have hrhs : ((-ν 2).toNat : ℤ) * B + ((-ν 3).toNat : ℤ) * C ≤ (2 * (r : ℤ)) * C := by
      have hBC : B ≤ C := by dsimp [B, C]; omega
      have hsumZ : ((-ν 2).toNat : ℤ) + ((-ν 3).toNat : ℤ) ≤ 2 * (r : ℤ) := by omega
      have hC0 : 0 ≤ C := by dsimp [C]; omega
      nlinarith
    have hC_pos : 0 < C := by dsimp [C]; omega
    have hle' : ν 4 * (2 * (r : ℤ) - 1) ≤ 2 * (r : ℤ) :=
      le_of_mul_le_mul_right (by simpa [D, mul_assoc] using hlhs.trans hrhs) hC_pos
    have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    nlinarith
  have hXY : ν 2 * (2 * (r : ℤ) + 1) + (ν 3 + (2 * (r : ℤ) - 1)) * (2 * (r : ℤ) + 4) = 0 := by
    rw [hν4_eq1] at hνa; linarith
  obtain ⟨hν2, hν3_add⟩ := eq_zero_of_mul_B_add_mul_C hr hmod
    ((hνb.natAbs_le_balancedMass 2).trans hνm) hXY
  have hν3 : ν 3 = -(2 * (r : ℤ) - 1) := by omega
  have hν0 : ν 0 = 2 * (r : ℤ) - 2 := by
    have hs := (isBalanced_iff ν).mp hνb
    rw [Fin.sum_univ_five, hν1, hν2, hν3, hν4_eq1] at hs; omega
  ext i; fin_cases i <;> simp [properPowerRel_def, hν0, hν1, hν2, hν3, hν4_eq1]

/-- **Proposition (`M-prop:proper-power`, lines 1618–1720)**: for `2 ≤ r` (`q = 2 * r ≥ 4`) with
`r % 3 ≠ 1` (`q ≡ 0` or `4 (mod 6)`) and `0 < θ < η < 1` with `(1, θ, η)` `ℚ`-linearly independent,
`properPowerAlphabet r` is a primitive strictly increasing `(2 * r)`-model of
`properPowerReal r θ η`, with sole `(2 * r)`-relation `±properPowerRel r` of mass `2 * r - 1`, and
diameter `(2 * r - 1) * r * (2 * r + 4) = (2 * r) * minRelFreeDiam 4 (2 * r) - 3 * (2 * r)`. -/
theorem proper_power_family {r : ℕ} (hr : 2 ≤ r) (hmod : r % 3 ≠ 1)
    {θ η : ℝ} (hθ0 : 0 < θ) (hθη : θ < η) (hη1 : η < 1) (hli : LinearIndependent ℚ ![1, θ, η]) :
    IsPrimitiveAlphabet (properPowerAlphabet r) ∧
    IsOrderModel (2 * r) (properPowerReal r θ η) (properPowerAlphabet r) ∧
    balancedMass (properPowerRel r) = 2 * r - 1 ∧
    alphabetGcd (properPowerRel r) = 1 ∧
    (∀ γ, γ ∈ zeroProfile (2 * r) (properPowerReal r θ η) ↔
      γ = 0 ∨ γ = properPowerRel r ∨ γ = -properPowerRel r) ∧
    alphabetDiam (properPowerAlphabet r) = (2 * r - 1) * r * (2 * r + 4) ∧
    alphabetDiam (properPowerAlphabet r) =
      (2 * r) * minRelFreeDiam 4 (2 * r) - 3 * (2 * r) := by
  have hS_sm : StrictMono (properPowerAlphabet r) := by
    have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · change (0 : ℤ) < (r : ℤ) - 1; omega
    · change (r : ℤ) - 1 < (r : ℤ) * (2 * (r : ℤ) + 1); nlinarith
    · change (r : ℤ) * (2 * (r : ℤ) + 1) < (r : ℤ) * (2 * (r : ℤ) + 4); nlinarith
    · change (r : ℤ) * (2 * (r : ℤ) + 4) < (2 * (r : ℤ) - 1) * (r : ℤ) * (2 * (r : ℤ) + 4)
      have hpos : 0 < (r : ℤ) * (2 * (r : ℤ) + 4) := by nlinarith
      rw [mul_assoc]
      exact lt_mul_of_one_lt_left hpos (by omega)
  have hT_sm : StrictMono (properPowerReal r θ η) := by
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · change (0 : ℝ) < θ; exact hθ0
    · change θ < η; exact hθη
    · change η < 1; exact hη1
    · change (1 : ℝ) < 2 * (r : ℝ) - 1; linarith
  have hprim : IsPrimitiveAlphabet (properPowerAlphabet r) := by
    rw [isPrimitiveAlphabet_iff]
    refine ⟨rfl, Nat.dvd_one.mp ?_⟩
    set g := Finset.univ.gcd fun i : Fin 5 ↦ (properPowerAlphabet r i).natAbs
    have hg1 : (g : ℤ) ∣ (r : ℤ) - 1 := Int.ofNat_dvd_left.mpr
      (Finset.gcd_dvd (f := fun i : Fin 5 ↦ (properPowerAlphabet r i).natAbs) (Finset.mem_univ 1))
    have hg2 : (g : ℤ) ∣ (r : ℤ) * (2 * (r : ℤ) + 1) := Int.ofNat_dvd_left.mpr
      (Finset.gcd_dvd (f := fun i : Fin 5 ↦ (properPowerAlphabet r i).natAbs) (Finset.mem_univ 2))
    have hg3 : (g : ℤ) ∣ 3 := by
      have hid3 : (3 : ℤ) = (r : ℤ) * (2 * (r : ℤ) + 1) - (2 * (r : ℤ) + 3) * ((r : ℤ) - 1) := by
        ring
      rw [hid3]; exact dvd_sub hg2 (dvd_mul_of_dvd_right hg1 _)
    have hg_nat3 : g ∣ 3 := Int.ofNat_dvd.mp hg3
    have hg_le3 : g ≤ 3 := Nat.le_of_dvd (by decide) hg_nat3
    rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3) with hg | hg | hg | hg
    · rw [hg] at hg_nat3; simp at hg_nat3
    · rw [hg]
    · rw [hg] at hg_nat3; norm_num at hg_nat3
    · exfalso; rw [hg] at hg1; obtain ⟨k, hk⟩ := hg1; omega
  have hbal_rel : IsBalanced (properPowerRel r) := by
    rw [isBalanced_iff, Fin.sum_univ_five]; simp [properPowerRel_def]
  have hmass_rel : balancedMass (properPowerRel r) = 2 * r - 1 := by
    rw [balancedMass_def, Fin.sum_univ_five]; simp [properPowerRel_def]; omega
  have hgcd_rel : alphabetGcd (properPowerRel r) = 1 := by
    rw [alphabetGcd_def]
    exact Nat.dvd_one.mp (by
      simpa [properPowerRel_def] using
        Finset.gcd_dvd (f := fun i : Fin 5 ↦ (properPowerRel r i).natAbs) (Finset.mem_univ 4))
  have hdotR_rel : dotReal (properPowerReal r θ η) (properPowerRel r) = 0 := by
    rw [dotReal_def, Fin.sum_univ_five]; simp [properPowerReal_def, properPowerRel_def]
  have hdotI_rel : dotInt (properPowerAlphabet r) (properPowerRel r) = 0 := by
    rw [dotInt_def, Fin.sum_univ_five]; simp [properPowerAlphabet_def, properPowerRel_def]; ring
  have hprof_real : ∀ γ : Fin 5 → ℤ, γ ∈ zeroProfile (2 * r) (properPowerReal r θ η) ↔
      γ = 0 ∨ γ = properPowerRel r ∨ γ = -properPowerRel r := by
    intro γ
    constructor
    · rintro ⟨hbal, hmass, hdot⟩
      rw [dotReal_def, Fin.sum_univ_five] at hdot
      simp only [properPowerReal_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_add, mul_one] at hdot
      have hlin : ∑ k : Fin 3,
          (![((γ 3 + (2 * (r : ℤ) - 1) * γ 4 : ℤ) : ℚ), (γ 1 : ℚ), (γ 2 : ℚ)] k) •
            (![1, θ, η] k) = 0 := by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def,
          Rat.cast_intCast, mul_one]
        push_cast at hdot ⊢; linarith
      have hc0 := Fintype.linearIndependent_iff.mp hli _ hlin
      have hγ1 : γ 1 = 0 := by simpa using hc0 1
      have hγ2 : γ 2 = 0 := by simpa using hc0 2
      have hγ3 : γ 3 = -((2 * (r : ℤ) - 1) * γ 4) := by
        have h0Q : ((γ 3 + (2 * (r : ℤ) - 1) * γ 4 : ℤ) : ℚ) = 0 := by simpa using hc0 0
        have h0Z : γ 3 + (2 * (r : ℤ) - 1) * γ 4 = 0 := Int.cast_eq_zero.mp h0Q
        omega
      have hγ0 : γ 0 = (2 * (r : ℤ) - 2) * γ 4 := by
        have hs := (isBalanced_iff γ).mp hbal
        rw [Fin.sum_univ_five, hγ1, hγ2, hγ3] at hs; linarith
      have hγ4_bd : γ 4 = 0 ∨ γ 4 = 1 ∨ γ 4 = -1 := by
        have hm5 : (γ 0).toNat + (γ 1).toNat + (γ 2).toNat + (γ 3).toNat + (γ 4).toNat ≤ 2 * r := by
          simpa [balancedMass_def, Fin.sum_univ_five, add_assoc] using hmass
        rcases (by omega : γ 4 ≤ -2 ∨ γ 4 = -1 ∨ γ 4 = 0 ∨ γ 4 = 1 ∨ 2 ≤ γ 4) with
            h_le | h_m1 | h_0 | h_1 | h_ge
        · have : 2 * (2 * (r : ℤ) - 1) ≤ γ 3 := by nlinarith
          omega
        · exact Or.inr (Or.inr h_m1)
        · exact Or.inl h_0
        · exact Or.inr (Or.inl h_1)
        · have : 2 * (2 * (r : ℤ) - 2) + 2 ≤ γ 0 + γ 4 := by nlinarith
          omega
      rcases hγ4_bd with h4 | h4 | h4
      · left; ext i; fin_cases i <;> simp [hγ0, hγ1, hγ2, hγ3, h4]
      · right; left; ext i; fin_cases i <;> simp [properPowerRel_def, hγ0, hγ1, hγ2, hγ3, h4]
      · right; right; ext i; fin_cases i <;> simp [properPowerRel_def, hγ0, hγ1, hγ2, hγ3, h4]
    · have hmem : properPowerRel r ∈ zeroProfile (2 * r) (properPowerReal r θ η) :=
        ⟨hbal_rel, by omega, hdotR_rel⟩
      rintro (rfl | rfl | rfl)
      · exact ⟨(isBalanced_iff 0).mpr (by simp), by simp, by simp⟩
      · exact hmem
      · exact ⟨hmem.1.neg, by rw [hmem.1.balancedMass_neg_eq]; exact hmem.2.1,
          by rw [dotReal_neg_right, hmem.2.2, neg_zero]⟩
  have hint_to_rel : ∀ γ : Fin 5 → ℤ, IsBalanced γ → balancedMass γ ≤ 2 * r →
      dotInt (properPowerAlphabet r) γ = 0 →
      γ = 0 ∨ γ = properPowerRel r ∨ γ = -properPowerRel r := by
    intro γ hbal hmass hdot
    let B : ℤ := 2 * (r : ℤ) + 1
    let C : ℤ := 2 * (r : ℤ) + 4
    let D : ℤ := (2 * (r : ℤ) - 1) * C
    have hdot_eq : γ 1 * ((r : ℤ) - 1) + (r : ℤ) * (γ 2 * B + γ 3 * C + γ 4 * D) = 0 := by
      rw [dotInt_def, Fin.sum_univ_five] at hdot
      simp only [properPowerAlphabet_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, zero_add] at hdot
      dsimp [B, C, D]; linarith
    let k_free : ℤ := γ 1 + γ 2 * B + γ 3 * C + γ 4 * D
    have hγ1_mul : γ 1 = (r : ℤ) * k_free := by dsimp [k_free]; linarith
    have hkf0 : k_free = 0 := by
      rcases lt_trichotomy k_free 0 with hlt | h0 | hgt
      · exfalso
        exact properPower_no_pos_free hr hmod hbal.neg (by rwa [hbal.balancedMass_neg_eq])
          (by dsimp [B, C, D] at hdot_eq; simp only [Pi.neg_apply]; linarith) (kf := -k_free)
          (by simp only [Pi.neg_apply]; linarith) (by omega)
      · exact h0
      · exfalso
        exact properPower_no_pos_free hr hmod hbal hmass
          (by dsimp [B, C, D] at hdot_eq; exact hdot_eq) hγ1_mul hgt
    have hγ1 : γ 1 = 0 := by rw [hγ1_mul, hkf0, mul_zero]
    have hanchor : γ 2 * B + γ 3 * C + γ 4 * D = 0 := by
      dsimp [k_free] at hkf0; linarith
    rcases lt_trichotomy (γ 4) 0 with h4_neg | h4_0 | h4_pos
    · right; right
      have heq := properPower_anchor_pos hr hmod hbal.neg (by rwa [hbal.balancedMass_neg_eq])
        (by simp [hγ1]) (by dsimp [B, C, D] at hanchor; simp only [Pi.neg_apply]; linarith)
        (by simp; omega)
      ext i; simpa using congrArg Neg.neg (congrFun heq i)
    · left
      rw [h4_0, zero_mul, add_zero] at hanchor
      obtain ⟨hγ2, hγ3⟩ := eq_zero_of_mul_B_add_mul_C hr hmod
        ((hbal.natAbs_le_balancedMass 2).trans hmass) hanchor
      have hγ0 : γ 0 = 0 := by
        have hs := (isBalanced_iff γ).mp hbal
        rw [Fin.sum_univ_five, hγ1, hγ2, hγ3, h4_0] at hs; omega
      ext i; fin_cases i <;> simp [hγ0, hγ1, hγ2, hγ3, h4_0]
    · right; left
      exact properPower_anchor_pos hr hmod hbal hmass hγ1
        (by dsimp [B, C, D] at hanchor; exact hanchor) h4_pos
  have hmod_prop : IsOrderModel (2 * r) (properPowerReal r θ η) (properPowerAlphabet r) := by
    refine isOrderModel_iff_int.mpr ⟨hT_sm, hS_sm, fun γ hbal hmass ↦ ⟨fun hdR ↦ ?_, fun hdI ↦ ?_⟩⟩
    · rcases (hprof_real γ).mp ⟨hbal, hmass, hdR⟩ with rfl | rfl | rfl
      · simp
      · exact hdotI_rel
      · rw [dotInt_neg_right, hdotI_rel, neg_zero]
    · rcases hint_to_rel γ hbal hmass hdI with rfl | rfl | rfl
      · simp
      · exact hdotR_rel
      · rw [dotReal_neg_right, hdotR_rel, neg_zero]
  have hdiam1 : alphabetDiam (properPowerAlphabet r) = (2 * r - 1) * r * (2 * r + 4) := by
    rw [alphabetDiam_succ]
    change ((2 * (r : ℤ) - 1) * (r : ℤ) * (2 * (r : ℤ) + 4) - 0).toNat =
      (2 * r - 1) * r * (2 * r + 4)
    rw [sub_zero]
    have hZ : (2 * (r : ℤ) - 1) * (r : ℤ) * (2 * (r : ℤ) + 4) =
        (((2 * r - 1) * r * (2 * r + 4) : ℕ) : ℤ) := by
      zify [show 1 ≤ 2 * r by omega]
    rw [hZ, Int.toNat_natCast]
  have hdiam2 : alphabetDiam (properPowerAlphabet r) =
      (2 * r) * minRelFreeDiam 4 (2 * r) - 3 * (2 * r) := by
    rw [hdiam1, minRelFreeDiam_four_eq (by omega : 2 ≤ 2 * r), Nat.mul_mod_right]
    simp only [Nat.zero_ne_one, ↓reduceIte, add_zero]
    have hdiv : (2 * r + 1) * (2 * r + 2) / 2 = (2 * r + 1) * (r + 1) := by
      rw [show (2 * r + 1) * (2 * r + 2) = 2 * ((2 * r + 1) * (r + 1)) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [hdiv]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
    rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega]
    refine eq_tsub_of_add_eq ?_
    ring
  exact ⟨hprim, hmod_prop, hmass_rel, hgcd_rel, hprof_real, hdiam1, hdiam2⟩

/-- **`M-rem:proper-power-scope` (`lines 1722–1734`)**:
1. When `r % 3 = 1` (`q = 2r ≡ 2 (mod 6)`), `properPowerAlphabet r` satisfies the extra short
   balanced relation `!(-1, 0, (2r + 4)/3, -(2r + 1)/3, 0)` of mass `(2r + 4)/3 ≤ 2r`, which does
   not vanish on `properPowerReal r θ η` for `(1, θ, η)` rationally independent (so
   `properPowerAlphabet r` is NOT a `(2r)`-model).
2. At `q = 4` (`r = 2`) and `q = 6` (`r = 3`), `properPowerAlphabet r` equals
   `![0, 1, 10, 16, 48]` (diameter `48`) and `![0, 2, 21, 30, 150]` (diameter `150`).
3. For `r ≥ 3` (`q ≥ 6`), `2 * r - 1 > (2 * r) / 2 + 1`, lying strictly above `M-rem:mass-range`. -/
theorem proper_power_scope :
    (∀ r : ℕ, 2 ≤ r → r % 3 = 1 →
      let γ_bad : Fin 5 → ℤ :=
        ![-1, 0, (2 * (r : ℤ) + 4) / 3, -((2 * (r : ℤ) + 1) / 3), 0]
      IsBalanced γ_bad ∧ balancedMass γ_bad ≤ 2 * r ∧
        dotInt (properPowerAlphabet r) γ_bad = 0 ∧
        ∀ θ η : ℝ, LinearIndependent ℚ ![1, θ, η] →
          ¬ IsOrderModel (2 * r) (properPowerReal r θ η) (properPowerAlphabet r)) ∧
    (properPowerAlphabet 2 = ![0, 1, 10, 16, 48] ∧
      alphabetDiam (properPowerAlphabet 2) = 48) ∧
    (properPowerAlphabet 3 = ![0, 2, 21, 30, 150] ∧
      alphabetDiam (properPowerAlphabet 3) = 150) ∧
    (∀ r : ℕ, 3 ≤ r → (2 * r) / 2 + 1 < 2 * r - 1) := by
  refine ⟨fun r hr hmod ↦ ?_, ?_, ?_, fun r hr ↦ by omega⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = 3 * k + 1 := ⟨r / 3, by omega⟩
    have hk1 : 1 ≤ k := by omega
    intro γ_bad
    have hdiv1 : (2 * ((3 * k + 1 : ℕ) : ℤ) + 4) / 3 = 2 * (k : ℤ) + 2 := by push_cast; omega
    have hdiv2 : (2 * ((3 * k + 1 : ℕ) : ℤ) + 1) / 3 = 2 * (k : ℤ) + 1 := by push_cast; omega
    have hγ_eq : γ_bad = ![-1, 0, 2 * (k : ℤ) + 2, -(2 * (k : ℤ) + 1), 0] := by
      dsimp only [γ_bad]; rw [hdiv1, hdiv2]
    have hbal : IsBalanced γ_bad := by
      rw [hγ_eq, isBalanced_iff, Fin.sum_univ_five]; simp; ring
    have hmass : balancedMass γ_bad ≤ 2 * (3 * k + 1) := by
      rw [hγ_eq, balancedMass_def, Fin.sum_univ_five]; simp; omega
    have hdotI : dotInt (properPowerAlphabet (3 * k + 1)) γ_bad = 0 := by
      rw [hγ_eq, dotInt_def, Fin.sum_univ_five, properPowerAlphabet_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    have hdotR_ne : ∀ θ η : ℝ, LinearIndependent ℚ ![1, θ, η] →
        dotReal (properPowerReal (3 * k + 1) θ η) γ_bad ≠ 0 :=
      fun θ η hli hdot0 ↦ by
        rw [hγ_eq, dotReal_def, Fin.sum_univ_five, properPowerReal_def] at hdot0
        have hlin : ∑ j : Fin 3,
            (![-(2 * (k : ℚ) + 1), 0, 2 * (k : ℚ) + 2] j) • (![1, θ, η] j) = 0 := by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Rat.smul_def] at hdot0 ⊢
          push_cast at hdot0 ⊢
          linarith
        have hc2 := Fintype.linearIndependent_iff.mp hli _ hlin 2
        have hne : (2 * (k : ℚ) + 2 : ℚ) ≠ 0 := by positivity
        exact hne (by simpa using hc2)
    refine ⟨hbal, hmass, hdotI, fun θ η hli hmod_bad ↦ hdotR_ne θ η hli ?_⟩
    exact ((isOrderModel_iff_int.mp hmod_bad).2.2 γ_bad hbal hmass).mpr hdotI
  · refine ⟨by ext i; fin_cases i <;> decide, by decide⟩
  · refine ⟨by ext i; fin_cases i <;> decide, by decide⟩

end MassRangeAndProperPower

end Papers.arxiv_2609_08915
