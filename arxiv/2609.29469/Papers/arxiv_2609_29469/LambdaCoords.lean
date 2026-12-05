module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Papers.arxiv_2609_29469.MinkowskiEmbedding
public import Papers.arxiv_2609_29469.Multiplier

import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Positive Multiplier Units and Logarithmic Deviations

Formalization of the torsion order `2` of real number fields, the positive multiplier unit
subgroup `P = {u ∈ Z_Λˣ | u > 0}`, injectivity and surjectivity of the Dirichlet logarithmic
embedding on `P`, and the logarithmic deviation functions `λ_k(u)` with their weighted zero-sum
identity and dependent-coordinate bound from Section 2 of Dhanda, Flynn, and Haynes, *A geometric
proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.torsionOrder_eq_two`: a real number field `K ⊆ ℝ` has torsion
  order `2`.
* `Papers.arxiv_2609_29469.posMultiplierUnits`: the subgroup `P = {u ∈ Z_Λˣ | u > 0}` with
  `Papers.arxiv_2609_29469.logEmbedding_injOn_posMultiplierUnits` and
  `Papers.arxiv_2609_29469.image_logEmbedding_posMultiplierUnits`.
* `Papers.arxiv_2609_29469.lambdaCoord`, `Papers.arxiv_2609_29469.sum_lambdaCoord_eq_zero`,
  `Papers.arxiv_2609_29469.abs_lambdaCoord_last_le`: the logarithmic deviations `λ_k(u)`, their
  weighted zero-sum identity, and the bound on the dependent coordinate `λ_{r+z}(u)`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 2 (`lem.Balance`, lines 250–265):
  `torsionOrder_eq_two`, `posMultiplierUnits`, `lambdaCoord`, `sum_lambdaCoord_eq_zero`,
  `abs_lambdaCoord_last_le`, `abs_lambdaCoord_le_of_forall`.

## Formalization Notes

None.
-/

@[expose] public section

open Module NumberField NumberField.InfinitePlace NumberField.Units

namespace Papers.arxiv_2609_29469

section PositiveUnits

/-- A real number field `K ⊆ ℝ` has unit torsion order `2` (roots of unity `±1`). -/
theorem torsionOrder_eq_two (K : IntermediateField ℚ ℝ) [NumberField K] :
    NumberField.Units.torsionOrder K = 2 :=
  TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal (isReal_realPlace K)

/-- The subgroup `P = {u ∈ Z_Λˣ | (u : ℝ) > 0}` of positive units of the multiplier ring `Z_Λ`. -/
def posMultiplierUnits {K : IntermediateField ℚ ℝ} (Λ : Submodule ℤ K) :
    Subgroup (multiplierRing Λ)ˣ where
  carrier := {u : (multiplierRing Λ)ˣ | (0 : ℝ) < (u : K)}
  one_mem' := by
    change (0 : ℝ) < ((1 : (multiplierRing Λ)ˣ) : K)
    rw [multiplierRing_unit_coe_one, IntermediateField.coe_one]
    exact zero_lt_one
  mul_mem' {u v} hu hv := by
    change (0 : ℝ) < ((u * v : (multiplierRing Λ)ˣ) : K)
    rw [multiplierRing_unit_coe_mul, IntermediateField.coe_mul]
    exact mul_pos hu hv
  inv_mem' {u} hu := by
    change (0 : ℝ) < ((u⁻¹ : (multiplierRing Λ)ˣ) : K)
    rw [multiplierRing_unit_coe_inv, IntermediateField.coe_inv]
    exact inv_pos.mpr hu

/-- Carrier characterization of `posMultiplierUnits`. -/
theorem posMultiplierUnits_def {K : IntermediateField ℚ ℝ} (Λ : Submodule ℤ K) :
    (posMultiplierUnits Λ : Set (multiplierRing Λ)ˣ) =
      {u : (multiplierRing Λ)ˣ | (0 : ℝ) < (u : K)} := rfl

@[simp, grind =]
theorem mem_posMultiplierUnits {K : IntermediateField ℚ ℝ} {Λ : Submodule ℤ K}
    {u : (multiplierRing Λ)ˣ} :
    u ∈ posMultiplierUnits Λ ↔ (0 : ℝ) < (u : K) := Iff.rfl

theorem multiplierRing_unit_coe_neg {K : IntermediateField ℚ ℝ} {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) : ((-u : (multiplierRing Λ)ˣ) : K) = -(u : K) := by
  simp only [multiplierRing_unit_coe_def, Units.val_neg, Subring.coe_neg, map_neg]

theorem multiplierRing_unit_coe_zpow {K : IntermediateField ℚ ℝ} {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) (n : ℤ) : ((u ^ n : (multiplierRing Λ)ˣ) : K) = (u : K) ^ n := by
  let f : (multiplierRing Λ)ˣ →* K :=
    (Units.coeHom K).comp (Units.map
      ((IsScalarTower.toAlgHom ℤ (𝓞 K) K).toMonoidHom.comp
        (multiplierRing Λ).subtype.toMonoidHom))
  exact map_zpow f u n

theorem multiplierRing_unit_coe_ne_zero {K : IntermediateField ℚ ℝ}
    {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) : (u : K) ≠ 0 := by
  intro h
  have h1 : ((u⁻¹ : (multiplierRing Λ)ˣ) : K) * (u : K) = 1 := by
    rw [← multiplierRing_unit_coe_mul, inv_mul_cancel, multiplierRing_unit_coe_one]
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem multiplierRing_unit_coe_injective {K : IntermediateField ℚ ℝ}
    (Λ : Submodule ℤ K) : Function.Injective (fun u : (multiplierRing Λ)ˣ ↦ (u : K)) := by
  intro u v huv
  have h' : ((multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) : K) =
      ((multiplierUnitsEquiv Λ v : (𝓞 K)ˣ) : K) := by
    rwa [coe_coe_multiplierUnitsEquiv, coe_coe_multiplierUnitsEquiv]
  exact (multiplierUnitsEquiv Λ).injective
    (Subtype.ext (NumberField.Units.coe_injective K h'))

/-- Every unit `u ∈ Z_Λˣ` satisfies `u ∈ P` or `-u ∈ P`. -/
theorem posMultiplierUnits_or_neg {K : IntermediateField ℚ ℝ} (Λ : Submodule ℤ K)
    (u : (multiplierRing Λ)ˣ) :
    u ∈ posMultiplierUnits Λ ∨ -u ∈ posMultiplierUnits Λ := by
  have hne : ((u : K) : ℝ) ≠ 0 := by exact_mod_cast multiplierRing_unit_coe_ne_zero u
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    rw [mem_posMultiplierUnits, multiplierRing_unit_coe_neg, IntermediateField.coe_neg]
    exact neg_pos.mpr hlt
  · exact Or.inl hgt

/-- The Dirichlet logarithmic embedding is injective on the positive multiplier units `P`. -/
theorem logEmbedding_injOn_posMultiplierUnits {K : IntermediateField ℚ ℝ} [NumberField K]
    (Λ : Submodule ℤ K) :
    Set.InjOn
      (fun u : (multiplierRing Λ)ˣ ↦
        NumberField.Units.logEmbedding K (Additive.ofMul (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ)))
      (posMultiplierUnits Λ) := by
  intro u hu v hv huv
  let eu := (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ)
  let ev := (multiplierUnitsEquiv Λ v : (𝓞 K)ˣ)
  have hlog : NumberField.Units.logEmbedding K (Additive.ofMul (eu * ev⁻¹)) = 0 := by
    rw [ofMul_mul, ofMul_inv, map_add, map_neg]
    dsimp only at huv
    change NumberField.Units.logEmbedding K (Additive.ofMul eu) -
      NumberField.Units.logEmbedding K (Additive.ofMul ev) = 0
    rw [huv, sub_self]
  have htor : eu * ev⁻¹ ∈ NumberField.Units.torsion K :=
    NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mp hlog
  rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
      (torsionOrder_eq_two K) ⟨_, htor⟩ with h1 | hm1
  · exact (multiplierUnitsEquiv Λ).injective (Subtype.ext (eq_of_mul_inv_eq_one h1))
  · have heq : eu = -ev := by simpa using eq_mul_of_mul_inv_eq hm1
    have hcoe : ((eu : K) : ℝ) = -((ev : K) : ℝ) := by
      simpa using congrArg (fun w : (𝓞 K)ˣ ↦ ((w : K) : ℝ)) heq
    have hEu : (0 : ℝ) < ((eu : K) : ℝ) := by
      simpa [eu, coe_coe_multiplierUnitsEquiv] using (mem_posMultiplierUnits.mp hu)
    have hEv : (0 : ℝ) < ((ev : K) : ℝ) := by
      simpa [ev, coe_coe_multiplierUnitsEquiv] using (mem_posMultiplierUnits.mp hv)
    linarith

/-- The logarithmic embedding maps `P` onto `multiplierUnitLattice Λ`. -/
theorem image_logEmbedding_posMultiplierUnits {K : IntermediateField ℚ ℝ} [NumberField K]
    (Λ : Submodule ℤ K) :
    (fun u : (multiplierRing Λ)ˣ ↦
        NumberField.Units.logEmbedding K (Additive.ofMul (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ))) ''
      (posMultiplierUnits Λ : Set (multiplierRing Λ)ˣ) =
      (multiplierUnitLattice Λ : Set (dirichletUnitTheorem.logSpace K)) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, mem_posMultiplierUnits, mem_multiplierUnitLattice]
  constructor
  · rintro ⟨u, -, rfl⟩
    exact ⟨_, (multiplierUnitsEquiv Λ u).2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    let u := (multiplierUnitsEquiv Λ).symm ⟨w, hw⟩
    rcases posMultiplierUnits_or_neg Λ u with hu | hneg
    · exact ⟨u, hu, by simp [u]⟩
    · refine ⟨-u, hneg, ?_⟩
      have hmul : (multiplierUnitsEquiv Λ (-u) : (𝓞 K)ˣ) = (-1 : (𝓞 K)ˣ) * w := by
        ext1
        have hcoe : ((multiplierUnitsEquiv Λ (-u) : (𝓞 K)ˣ) : 𝓞 K) =
            -((multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) : 𝓞 K) := by
          rw [coe_multiplierUnitsEquiv, coe_multiplierUnitsEquiv, Units.coe_map, Units.coe_map,
            Units.val_neg]
          exact map_neg (multiplierRing Λ).subtype (u : multiplierRing Λ)
        have huw : (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) = w := by simp [u]
        rw [hcoe, huw]; simp
      have hm1 : NumberField.Units.logEmbedding K (Additive.ofMul (-1 : (𝓞 K)ˣ)) = 0 :=
        NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr
          _root_.neg_one_mem_torsion
      rw [hmul, ofMul_mul, map_add, hm1, zero_add]

end PositiveUnits

section LambdaCoordinates

/-- For `0 < d`, a real number field `K ⊆ ℝ` of degree `d + 1` has unit rank `r + z ≥ 1`. -/
theorem one_le_rank_places {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) :
    1 ≤ (nrRealPlaces K - 1) + nrComplexPlaces K := by
  have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
  omega

/-- The unit rank `NumberField.Units.rank K` of `K ⊆ ℝ` equals
`(nrRealPlaces K - 1) + nrComplexPlaces K`. -/
theorem units_rank_eq (K : IntermediateField ℚ ℝ) [NumberField K] :
    NumberField.Units.rank K = (nrRealPlaces K - 1) + nrComplexPlaces K := by
  have h1 := one_le_nrRealPlaces K
  have hcard := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  rw [NumberField.Units.rank, hcard]
  omega

/-- The logarithmic deviation `λ_k(u) = log |σ_k(u)| + (1 / d) log u` for
`k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K)`. -/
noncomputable def lambdaCoord {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ)
    (k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K)) : ℝ :=
  let idx : Fin d := ⟨k.val, by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
    omega⟩
  Real.log ‖sigmaConj hdim idx (u : K)‖ + (1 / (d : ℝ)) * Real.log ((u : K) : ℝ)

/-- Definitional unfolding of `lambdaCoord`. -/
theorem lambdaCoord_def {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ)
    (k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K)) :
    lambdaCoord hdim u k =
      Real.log ‖sigmaConj hdim ⟨k.val, by
        have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
        omega⟩ (u : K)‖ + (1 / (d : ℝ)) * Real.log ((u : K) : ℝ) := rfl

@[simp]
theorem lambdaCoord_castAdd {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ)
    (k : Fin (nrRealPlaces K - 1)) :
    lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) k) =
      Real.log ‖sigmaConj hdim (realIdx hdim k) (u : K)‖ +
        (1 / (d : ℝ)) * Real.log ((u : K) : ℝ) := by
  rw [lambdaCoord_def]
  have hidx : (⟨(Fin.castAdd (nrComplexPlaces K) k).val, by
      have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩ : Fin d) =
      realIdx hdim k := by ext; simp
  rw [hidx]

@[simp]
theorem lambdaCoord_natAdd {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ)
    (j : Fin (nrComplexPlaces K)) :
    lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) =
      Real.log ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ +
        (1 / (d : ℝ)) * Real.log ((u : K) : ℝ) := by
  rw [lambdaCoord_def]
  have hidx : (⟨(Fin.natAdd (nrRealPlaces K - 1) j).val, by
      have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩ : Fin d) =
      complexPosIdx hdim j := by ext; simp
  rw [hidx]

@[simp]
theorem lambdaCoord_one {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K)
    (k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K)) :
    lambdaCoord hdim (1 : (multiplierRing Λ)ˣ) k = 0 := by
  simp [lambdaCoord_def]

theorem lambdaCoord_mul {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u v : (multiplierRing Λ)ˣ)
    (k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K)) :
    lambdaCoord hdim (u * v) k = lambdaCoord hdim u k + lambdaCoord hdim v k := by
  rw [lambdaCoord_def, lambdaCoord_def, lambdaCoord_def]
  have hu0 : ((u : K) : ℝ) ≠ 0 := by exact_mod_cast multiplierRing_unit_coe_ne_zero u
  have hv0 : ((v : K) : ℝ) ≠ 0 := by exact_mod_cast multiplierRing_unit_coe_ne_zero v
  have hsu : ‖sigmaConj hdim ⟨k.val, by
      have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩ (u : K)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero u))
  have hsv : ‖sigmaConj hdim ⟨k.val, by
      have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim; omega⟩ (v : K)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero v))
  rw [multiplierRing_unit_coe_mul, map_mul, Complex.norm_mul, Real.log_mul hsu hsv,
    IntermediateField.coe_mul, Real.log_mul hu0 hv0]
  ring

theorem lambdaCoord_zpow {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) (n : ℤ)
    (k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K)) :
    lambdaCoord hdim (u ^ n) k = (n : ℝ) * lambdaCoord hdim u k := by
  rw [lambdaCoord_def, lambdaCoord_def, multiplierRing_unit_coe_zpow,
    map_zpow₀ (sigmaConj hdim _), norm_zpow, Real.log_zpow,
    show (((u : K) ^ n : K) : ℝ) = ((u : K) : ℝ) ^ n from map_zpow₀ K.val.toRingHom (u : K) n,
    Real.log_zpow]
  ring

/-- Canonical partition of `Fin d` into `r` real embeddings, `z` complex embeddings, and `z`
conjugate complex embeddings. -/
noncomputable def sigmaTailEquiv {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) :
    Fin (nrRealPlaces K - 1) ⊕ (Fin (nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K)) ≃ Fin d :=
  let hsum : (nrRealPlaces K - 1) + (nrComplexPlaces K + nrComplexPlaces K) = d := by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
    omega
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr hsum))

@[simp]
theorem sigmaTailEquiv_inl {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (k : Fin (nrRealPlaces K - 1)) :
    sigmaTailEquiv hdim (Sum.inl k) = realIdx hdim k := by
  ext; simp [sigmaTailEquiv, finSumFinEquiv_apply_left]

@[simp]
theorem sigmaTailEquiv_inr_inl {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (j : Fin (nrComplexPlaces K)) :
    sigmaTailEquiv hdim (Sum.inr (Sum.inl j)) = complexPosIdx hdim j := by
  ext; simp [sigmaTailEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

@[simp]
theorem sigmaTailEquiv_inr_inr {d : ℕ} {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (j : Fin (nrComplexPlaces K)) :
    sigmaTailEquiv hdim (Sum.inr (Sum.inr j)) = complexConjIdx hdim j := by
  ext; simp [sigmaTailEquiv, finSumFinEquiv_apply_right]; omega

/-- Weighted zero-sum identity for the logarithmic deviations:
`∑ k, λ_k(u) + 2 ∑ j, λ_{r+j}(u) = 0`. -/
theorem sum_lambdaCoord_eq_zero {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    ∑ k : Fin (nrRealPlaces K - 1), lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) k) +
      2 * ∑ j : Fin (nrComplexPlaces K),
        lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) = 0 := by
  have hnorm_unit : |(Algebra.norm ℚ (u : K) : ℝ)| = 1 := by
    have h1 := NumberField.Units.norm K (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ)
    rw [coe_coe_multiplierUnitsEquiv] at h1
    exact_mod_cast h1
  have hprod : |((u : K) : ℝ)| * ∏ i : Fin d, ‖sigmaConj hdim i (u : K)‖ = 1 := by
    rw [← abs_norm_eq_abs_coe_mul_prod_sigmaConj hdim (u : K), hnorm_unit]
  have hu0 : |((u : K) : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (by exact_mod_cast multiplierRing_unit_coe_ne_zero u)
  have hsi0 : ∀ i : Fin d, ‖sigmaConj hdim i (u : K)‖ ≠ 0 := fun i ↦
    norm_ne_zero_iff.mpr ((map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero u))
  have hlog_prod : Real.log ((u : K) : ℝ) +
      ∑ i : Fin d, Real.log ‖sigmaConj hdim i (u : K)‖ = 0 := by
    have h := congrArg Real.log hprod
    rw [Real.log_mul hu0 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hsi0 i), Real.log_abs,
      Real.log_prod fun i _ ↦ hsi0 i, Real.log_one] at h
    exact h
  have hsplit : ∑ i : Fin d, Real.log ‖sigmaConj hdim i (u : K)‖ =
      ∑ k : Fin (nrRealPlaces K - 1), Real.log ‖sigmaConj hdim (realIdx hdim k) (u : K)‖ +
        2 * ∑ j : Fin (nrComplexPlaces K),
          Real.log ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ := by
    rw [← Equiv.sum_comp (sigmaTailEquiv hdim)]
    simp only [Fintype.sum_sum_type, sigmaTailEquiv_inl, sigmaTailEquiv_inr_inl,
      sigmaTailEquiv_inr_inr, sigmaConj_conj, ComplexEmbedding.conjugate_coe_eq,
      Complex.norm_conj]
    ring
  have hrz := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
  have hrzR : ((nrRealPlaces K - 1 : ℕ) : ℝ) + 2 * (nrComplexPlaces K : ℝ) = d := by
    exact_mod_cast hrz
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [lambdaCoord_castAdd, lambdaCoord_natAdd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  calc
    (∑ k : Fin (nrRealPlaces K - 1), Real.log ‖sigmaConj hdim (realIdx hdim k) (u : K)‖ +
        (nrRealPlaces K - 1 : ℕ) * ((1 / (d : ℝ)) * Real.log ((u : K) : ℝ))) +
      2 * (∑ j : Fin (nrComplexPlaces K),
        Real.log ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ +
        (nrComplexPlaces K : ℕ) * ((1 / (d : ℝ)) * Real.log ((u : K) : ℝ)))
      = (∑ k : Fin (nrRealPlaces K - 1), Real.log ‖sigmaConj hdim (realIdx hdim k) (u : K)‖ +
          2 * ∑ j : Fin (nrComplexPlaces K),
            Real.log ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖) +
          (((nrRealPlaces K - 1 : ℕ) : ℝ) + 2 * (nrComplexPlaces K : ℝ)) *
            (1 / (d : ℝ)) * Real.log ((u : K) : ℝ) := by ring
    _ = ∑ i : Fin d, Real.log ‖sigmaConj hdim i (u : K)‖ +
          ((d : ℝ) * (1 / (d : ℝ))) * Real.log ((u : K) : ℝ) := by rw [← hsplit, hrzR]
    _ = Real.log ((u : K) : ℝ) + ∑ i : Fin d, Real.log ‖sigmaConj hdim i (u : K)‖ := by
        rw [mul_one_div_cancel hd_ne, one_mul, add_comm]
    _ = 0 := hlog_prod

/-- When the unit rank `r + z = 1`, the single logarithmic deviation `λ_{r+z}(u)` vanishes. -/
theorem lambdaCoord_last_eq_zero {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ)
    (hrz : (nrRealPlaces K - 1) + nrComplexPlaces K = 1) :
    lambdaCoord hdim u (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
      (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1))) = 0 := by
  have hsum := sum_lambdaCoord_eq_zero hd hdim u
  rcases (by omega : nrRealPlaces K - 1 = 0 ∨ nrRealPlaces K - 1 = 1) with hr0 | hr1
  · have hz1 : nrComplexPlaces K = 1 := by omega
    have h0 : ∑ k : Fin (nrRealPlaces K - 1),
        lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (hr0 ▸ k)
    rw [h0, zero_add] at hsum
    have huniq : Unique (Fin (nrComplexPlaces K)) := by rw [hz1]; infer_instance
    rw [Fintype.sum_unique] at hsum
    have hidx : Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
        (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) =
        Fin.natAdd (nrRealPlaces K - 1) default := by
      ext; have : (default : Fin (nrComplexPlaces K)) = ⟨0, by omega⟩ := Subsingleton.elim _ _
      simp [hr0, hz1, this]
    rw [hidx]; linarith
  · have hz0 : nrComplexPlaces K = 0 := by omega
    have h0 : ∑ j : Fin (nrComplexPlaces K),
        lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hz0 ▸ j)
    rw [h0, mul_zero, add_zero] at hsum
    have huniq : Unique (Fin (nrRealPlaces K - 1)) := by rw [hr1]; infer_instance
    rw [Fintype.sum_unique] at hsum
    have hidx : Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
        (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) =
        Fin.castAdd (nrComplexPlaces K) default := by
      ext; have : (default : Fin (nrRealPlaces K - 1)) = ⟨0, by omega⟩ := Subsingleton.elim _ _
      simp [hr1, hz0, this]
    rw [hidx]; exact hsum

/-- Bound on the dependent coordinate `λ_{r+z}(u)` in terms of the preceding `r + z - 1`
coordinates: `|λ_{r+z}(u)| ≤ d * max_{k < r + z} |λ_k(u)|`. -/
theorem abs_lambdaCoord_last_le {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    |lambdaCoord hdim u (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
        (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)))| ≤
      (d : ℝ) * ‖fun k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) ↦
        lambdaCoord hdim u (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
          k.castSucc)‖ := by
  let r := nrRealPlaces K - 1
  let z := nrComplexPlaces K
  let M : ℝ := ‖fun k : Fin (r + z - 1) ↦
    lambdaCoord hdim u (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc)‖
  have hM : ∀ m : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K), m.val < r + z - 1 →
      |lambdaCoord hdim u m| ≤ M := fun m hm ↦ by
    have h := norm_le_pi_norm (fun k : Fin (r + z - 1) ↦
      lambdaCoord hdim u (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc))
      ⟨m.val, hm⟩
    simpa [M, Real.norm_eq_abs, Fin.cast] using h
  have hsum := sum_lambdaCoord_eq_zero hd hdim u
  have hrz_dim := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
  have hM0 : 0 ≤ M := norm_nonneg _
  by_cases hz : z = 0
  · have hr_pos : 1 ≤ nrRealPlaces K - 1 := by have := one_le_rank_places hd hdim; omega
    have h2 : ∑ j : Fin z, lambdaCoord hdim u (Fin.natAdd r j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hz ▸ j)
    have hsplit : ∑ k : Fin (nrRealPlaces K - 1), lambdaCoord hdim u (Fin.castAdd z k) =
        (∑ k : Fin (nrRealPlaces K - 1 - 1), lambdaCoord hdim u
          (Fin.castAdd z (Fin.cast (Nat.sub_add_cancel hr_pos) k.castSucc))) +
          lambdaCoord hdim u (Fin.castAdd z
            (Fin.cast (Nat.sub_add_cancel hr_pos) (Fin.last (nrRealPlaces K - 1 - 1)))) := by
      rw [← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hr_pos)), Fin.sum_univ_castSucc]
      rfl
    rw [h2, mul_zero, add_zero, hsplit] at hsum
    have hlast_eq : lambdaCoord hdim u (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
          (Fin.last (r + z - 1))) =
        -∑ k : Fin (nrRealPlaces K - 1 - 1), lambdaCoord hdim u
          (Fin.castAdd z (Fin.cast (Nat.sub_add_cancel hr_pos) k.castSucc)) := by
      have heq : Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
          (Fin.last (r + z - 1)) =
          Fin.castAdd z (Fin.cast (Nat.sub_add_cancel hr_pos)
            (Fin.last (nrRealPlaces K - 1 - 1))) :=
        Fin.ext (by simp [r, z, hz])
      rw [heq]; linarith
    rw [hlast_eq, abs_neg]
    have hrd_nat : nrRealPlaces K - 1 - 1 ≤ d := by omega
    calc |∑ k : Fin (nrRealPlaces K - 1 - 1), lambdaCoord hdim u
          (Fin.castAdd z (Fin.cast (Nat.sub_add_cancel hr_pos) k.castSucc))|
        ≤ ∑ k : Fin (nrRealPlaces K - 1 - 1), |lambdaCoord hdim u
          (Fin.castAdd z (Fin.cast (Nat.sub_add_cancel hr_pos) k.castSucc))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (nrRealPlaces K - 1 - 1), M :=
          Finset.sum_le_sum fun k _ ↦ hM _ (by simp [r, z, hz])
      _ = ((nrRealPlaces K - 1 - 1 : ℕ) : ℝ) * M := by simp
      _ ≤ (d : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hrd_nat) hM0
  · have hz_pos : 1 ≤ nrComplexPlaces K := Nat.pos_of_ne_zero hz
    have hsplit : ∑ j : Fin (nrComplexPlaces K), lambdaCoord hdim u (Fin.natAdd r j) =
        (∑ j : Fin (nrComplexPlaces K - 1), lambdaCoord hdim u
          (Fin.natAdd r (Fin.cast (Nat.sub_add_cancel hz_pos) j.castSucc))) +
          lambdaCoord hdim u (Fin.natAdd r
            (Fin.cast (Nat.sub_add_cancel hz_pos) (Fin.last (nrComplexPlaces K - 1)))) := by
      rw [← Equiv.sum_comp (finCongr (Nat.sub_add_cancel hz_pos)), Fin.sum_univ_castSucc]
      rfl
    rw [hsplit] at hsum
    have heq : Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) (Fin.last (r + z - 1)) =
        Fin.natAdd r (Fin.cast (Nat.sub_add_cancel hz_pos) (Fin.last (nrComplexPlaces K - 1))) :=
      Fin.ext (by simp [r, z]; omega)
    have htwo : 2 * lambdaCoord hdim u
          (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) (Fin.last (r + z - 1))) =
        -(∑ k : Fin r, lambdaCoord hdim u (Fin.castAdd z k) +
          2 * ∑ j : Fin (nrComplexPlaces K - 1), lambdaCoord hdim u
            (Fin.natAdd r (Fin.cast (Nat.sub_add_cancel hz_pos) j.castSucc))) := by
      rw [heq]; linarith
    have h2abs : 2 * |lambdaCoord hdim u
          (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) (Fin.last (r + z - 1)))| ≤
        ∑ k : Fin r, |lambdaCoord hdim u (Fin.castAdd z k)| +
          2 * ∑ j : Fin (nrComplexPlaces K - 1), |lambdaCoord hdim u
            (Fin.natAdd r (Fin.cast (Nat.sub_add_cancel hz_pos) j.castSucc))| := by
      rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul, htwo, abs_neg]
      refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have h1 : ∑ k : Fin r, |lambdaCoord hdim u (Fin.castAdd z k)| ≤ (r : ℝ) * M :=
      (Finset.sum_le_sum fun k _ ↦ hM _ (by simp [r, z]; omega)).trans (by simp)
    have h2 : ∑ j : Fin (nrComplexPlaces K - 1), |lambdaCoord hdim u
          (Fin.natAdd r (Fin.cast (Nat.sub_add_cancel hz_pos) j.castSucc))| ≤
        ((nrComplexPlaces K - 1 : ℕ) : ℝ) * M :=
      (Finset.sum_le_sum fun j _ ↦ hM _ (by simp [r, z]; omega)).trans (by simp)
    have hcoeff_nat : r + 2 * (nrComplexPlaces K - 1) ≤ 2 * d := by omega
    have hcoeff : (r : ℝ) + 2 * ((nrComplexPlaces K - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
      exact_mod_cast hcoeff_nat
    nlinarith

/-- Uniform coordinatewise bound on all `λ_k(u)` (`0 ≤ k < r + z`) from a bound `ε` on the
first `r + z - 1` coordinates. -/
theorem abs_lambdaCoord_le_of_forall {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
      |lambdaCoord hdim u
        (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc)| ≤ ε)
    (k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K)) :
    |lambdaCoord hdim u k| ≤ (d : ℝ) * ε := by
  have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_cases hk : k.val < (nrRealPlaces K - 1) + nrComplexPlaces K - 1
  · have hk' := h ⟨k.val, hk⟩
    have heq : Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
        (⟨k.val, hk⟩ : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)).castSucc = k := by
      ext; simp
    rw [heq] at hk'
    exact hk'.trans (le_mul_of_one_le_left hε h1d)
  · have hlast : k = Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
        (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) := by
      ext; simp; omega
    rw [hlast]
    refine (abs_lambdaCoord_last_le hd hdim u).trans ?_
    gcongr
    rw [pi_norm_le_iff_of_nonneg hε]
    intro m
    simpa [Real.norm_eq_abs] using h m

end LambdaCoordinates

end Papers.arxiv_2609_29469
