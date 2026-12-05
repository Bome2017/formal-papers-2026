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

public import Papers.arxiv_2609_29469.LambdaCoords

/-!
# Logarithmic-Angular Unit Lattices

Formalization of the logarithmic-angular lattices `Γ_U ≤ Γ ⊆ ℝ^d` associated with subgroups
`U ≤ Z_Λˣ`, the angular zero-period criterion, and the linear identification `logLinearEquiv`
between `logSpace K` and the independent `Γ`-coordinates from Sections 2 and 4 of Dhanda, Flynn,
and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.gammaIndexEquiv`: coordinate identification
  `Unit ⊕ (Fin (r + z - 1) ⊕ Fin z) ≃ Fin d`.
* `Papers.arxiv_2609_29469.gammaSublattice`, `Papers.arxiv_2609_29469.gammaLattice`:
  the logarithmic-angular lattices `Γ_U ≤ Γ ⊆ Fin d → ℝ`.
* `Papers.arxiv_2609_29469.IsGammaWitness`, `Papers.arxiv_2609_29469.logToGammaBase`,
  `Papers.arxiv_2609_29469.logLinearEquiv`: witness predicate and linear isomorphism from
  `dirichletUnitTheorem.logSpace K` onto the logarithmic coordinates of `Γ`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 2 (`lem.Balance`, lines 250–267):
  `gammaIndexEquiv`, `gammaLattice`, `angle_eq_zero_of_exp_eq_one`, `logLinearEquiv`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 4 (lines 336–339):
  `gammaSublattice`, `gammaSublattice_le_gammaLattice`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units

namespace Papers.arxiv_2609_29469

section GammaLattice

/-- Identification of `Fin d` with `Unit ⊕ (Fin (r + z - 1) ⊕ Fin z)`, separating the `log u`
coordinate, the `r + z - 1` independent `λ_k(u)` coordinates, and the `z` angular coordinates. -/
noncomputable def gammaIndexEquiv {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) :
    Unit ⊕ (Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) ⊕ Fin (nrComplexPlaces K)) ≃
      Fin d :=
  let e1 : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl,
      right_inv := fun i ↦ Subsingleton.elim _ i }
  let hsum : 1 + (((nrRealPlaces K - 1) + nrComplexPlaces K - 1) + nrComplexPlaces K) = d := by
    have h1 := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
    have h2 := one_le_rank_places hd hdim
    omega
  (Equiv.sumCongr e1 finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr hsum))

@[simp]
theorem gammaIndexEquiv_inl {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (u : Unit) :
    gammaIndexEquiv hd hdim (Sum.inl u) = ⟨0, hd⟩ := by
  ext; simp [gammaIndexEquiv, finSumFinEquiv_apply_left]

@[simp]
theorem gammaIndexEquiv_inr_inl_val {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1)
    (k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)) :
    (gammaIndexEquiv hd hdim (Sum.inr (Sum.inl k))).val = 1 + k.val := by
  simp [gammaIndexEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

@[simp]
theorem gammaIndexEquiv_inr_inr_val {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (j : Fin (nrComplexPlaces K)) :
    (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))).val =
      ((nrRealPlaces K - 1) + nrComplexPlaces K) + j.val := by
  have := one_le_rank_places hd hdim
  simp [gammaIndexEquiv, finSumFinEquiv_apply_right]; omega

/-- Witness relation stating that `x : Fin d → ℝ` records the `log u`, `λ_k(u)`, and
`Arg σ_{r+j}(u)` coordinates of a multiplier unit `u ∈ Z_Λˣ`. -/
def IsGammaWitness {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (x : Fin d → ℝ)
    (u : (multiplierRing Λ)ˣ) : Prop :=
  x (gammaIndexEquiv hd hdim (Sum.inl ())) = Real.log ((u : K) : ℝ) ∧
  (∀ k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
    x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inl k))) =
      lambdaCoord hdim u
        (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc)) ∧
  (∀ j : Fin (nrComplexPlaces K),
    Complex.exp ((x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ) * Complex.I) =
      sigmaConj hdim (complexPosIdx hdim j) (u : K) /
        ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖)

/-- Zero vector witnesses the identity unit `1`. -/
theorem isGammaWitness_zero {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) :
    IsGammaWitness hd hdim (0 : Fin d → ℝ) (1 : (multiplierRing Λ)ˣ) :=
  ⟨by simp, fun k ↦ by simp, fun j ↦ by simp⟩

/-- Witness relation is additive under vector addition and unit multiplication. -/
theorem isGammaWitness_add {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} {x y : Fin d → ℝ}
    {u v : (multiplierRing Λ)ˣ} (hx : IsGammaWitness hd hdim x u)
    (hy : IsGammaWitness hd hdim y v) :
    IsGammaWitness hd hdim (x + y) (u * v) := by
  refine ⟨?_, fun k ↦ ?_, fun j ↦ ?_⟩
  · have hu0 : ((u : K) : ℝ) ≠ 0 := by exact_mod_cast multiplierRing_unit_coe_ne_zero u
    have hv0 : ((v : K) : ℝ) ≠ 0 := by exact_mod_cast multiplierRing_unit_coe_ne_zero v
    simp only [Pi.add_apply, hx.1, hy.1, multiplierRing_unit_coe_mul, IntermediateField.coe_mul]
    exact (Real.log_mul hu0 hv0).symm
  · simp only [Pi.add_apply, hx.2.1 k, hy.2.1 k, lambdaCoord_mul]
  · simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add, hx.2.2 j, hy.2.2 j,
      multiplierRing_unit_coe_mul, map_mul, Complex.norm_mul, Complex.ofReal_mul]
    ring

private lemma isGammaWitness_zsmul {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} (c : ℤ) {x : Fin d → ℝ}
    {u : (multiplierRing Λ)ˣ} (hx : IsGammaWitness hd hdim x u) :
    IsGammaWitness hd hdim (c • x) (u ^ c) := by
  refine ⟨?_, fun k ↦ ?_, fun j ↦ ?_⟩
  · simp only [Pi.smul_apply, zsmul_eq_mul, hx.1, multiplierRing_unit_coe_zpow]
    rw [show (((u : K) ^ c : K) : ℝ) = ((u : K) : ℝ) ^ c from map_zpow₀ K.val.toRingHom (u : K) c,
      Real.log_zpow]
  · simp only [Pi.smul_apply, zsmul_eq_mul, hx.2.1 k, lambdaCoord_zpow]
  · simp only [Pi.smul_apply, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [show ((c : ℂ) * (x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ)) * Complex.I =
        (c : ℤ) * ((x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ) * Complex.I) by ring,
      Complex.exp_int_mul, hx.2.2 j, multiplierRing_unit_coe_zpow,
      map_zpow₀ (sigmaConj hdim (complexPosIdx hdim j)), norm_zpow, Complex.ofReal_zpow, div_zpow]

/-- The logarithmic-angular sublattice `Γ_U ≤ Fin d → ℝ` associated with any subgroup
`U ≤ Z_Λˣ`. -/
noncomputable def gammaSublattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (U : Subgroup (multiplierRing Λ)ˣ) : Submodule ℤ (Fin d → ℝ) where
  carrier := {x | ∃ u ∈ posMultiplierUnits Λ ⊓ U,
    x (gammaIndexEquiv hd hdim (Sum.inl ())) = Real.log ((u : K) : ℝ) ∧
    (∀ k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
      x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inl k))) =
        lambdaCoord hdim u
          (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc)) ∧
    (∀ j : Fin (nrComplexPlaces K),
      Complex.exp ((x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ) * Complex.I) =
        sigmaConj hdim (complexPosIdx hdim j) (u : K) /
          ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖)}
  zero_mem' := ⟨1, (posMultiplierUnits Λ ⊓ U).one_mem, by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨u, hu, hxu1, hxu2, hxu3⟩
    rcases hy with ⟨v, hv, hyv1, hyv2, hyv3⟩
    refine ⟨u * v, (posMultiplierUnits Λ ⊓ U).mul_mem hu hv, ?_, fun k ↦ ?_, fun j ↦ ?_⟩
    · have hu0 : ((u : K) : ℝ) ≠ 0 := by exact_mod_cast multiplierRing_unit_coe_ne_zero u
      have hv0 : ((v : K) : ℝ) ≠ 0 := by exact_mod_cast multiplierRing_unit_coe_ne_zero v
      simp only [Pi.add_apply, hxu1, hyv1, multiplierRing_unit_coe_mul, IntermediateField.coe_mul]
      exact (Real.log_mul hu0 hv0).symm
    · simp only [Pi.add_apply, hxu2 k, hyv2 k, lambdaCoord_mul]
    · simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add, hxu3 j, hyv3 j,
        multiplierRing_unit_coe_mul, map_mul, Complex.norm_mul, Complex.ofReal_mul]
      ring
  smul_mem' c {x} hx := by
    rcases hx with ⟨u, hu, hxu1, hxu2, hxu3⟩
    refine ⟨u ^ c, (posMultiplierUnits Λ ⊓ U).zpow_mem hu c, ?_, fun k ↦ ?_, fun j ↦ ?_⟩
    · simp only [Pi.smul_apply, zsmul_eq_mul, hxu1, multiplierRing_unit_coe_zpow]
      rw [show (((u : K) ^ c : K) : ℝ) = ((u : K) : ℝ) ^ c from
          map_zpow₀ K.val.toRingHom (u : K) c,
        Real.log_zpow]
    · simp only [Pi.smul_apply, zsmul_eq_mul, hxu2 k, lambdaCoord_zpow]
    · simp only [Pi.smul_apply, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [show ((c : ℂ) * (x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ)) * Complex.I =
          (c : ℤ) * ((x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ) * Complex.I) by ring,
        Complex.exp_int_mul, hxu3 j, multiplierRing_unit_coe_zpow,
        map_zpow₀ (sigmaConj hdim (complexPosIdx hdim j)), norm_zpow, Complex.ofReal_zpow, div_zpow]

/-- Definitional characterization of membership in `gammaSublattice`. -/
theorem gammaSublattice_def {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (U : Subgroup (multiplierRing Λ)ˣ) :
    (gammaSublattice hd hdim U : Set (Fin d → ℝ)) =
      {x | ∃ u ∈ posMultiplierUnits Λ ⊓ U,
        x (gammaIndexEquiv hd hdim (Sum.inl ())) = Real.log ((u : K) : ℝ) ∧
        (∀ k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
          x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inl k))) =
            lambdaCoord hdim u
              (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc)) ∧
        (∀ j : Fin (nrComplexPlaces K),
          Complex.exp ((x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ) * Complex.I) =
            sigmaConj hdim (complexPosIdx hdim j) (u : K) /
              ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖)} := rfl

@[simp]
theorem mem_gammaSublattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    {U : Subgroup (multiplierRing Λ)ˣ} {x : Fin d → ℝ} :
    x ∈ gammaSublattice hd hdim U ↔
      ∃ u ∈ posMultiplierUnits Λ ⊓ U,
        x (gammaIndexEquiv hd hdim (Sum.inl ())) = Real.log ((u : K) : ℝ) ∧
        (∀ k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
          x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inl k))) =
            lambdaCoord hdim u
              (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc)) ∧
        (∀ j : Fin (nrComplexPlaces K),
          Complex.exp ((x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ) * Complex.I) =
            sigmaConj hdim (complexPosIdx hdim j) (u : K) /
              ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖) := Iff.rfl

/-- The full logarithmic-angular lattice `Γ = Γ_⊤ ≤ Fin d → ℝ` for `Z_Λˣ`. -/
noncomputable def gammaLattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) : Submodule ℤ (Fin d → ℝ) :=
  gammaSublattice hd hdim (⊤ : Subgroup (multiplierRing Λ)ˣ)

/-- Definitional unfolding of `gammaLattice`. -/
theorem gammaLattice_def {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) :
    gammaLattice hd hdim Λ = gammaSublattice hd hdim (⊤ : Subgroup (multiplierRing Λ)ˣ) := rfl

@[simp]
theorem mem_gammaLattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} {x : Fin d → ℝ} :
    x ∈ gammaLattice hd hdim Λ ↔
      ∃ u ∈ posMultiplierUnits Λ,
        x (gammaIndexEquiv hd hdim (Sum.inl ())) = Real.log ((u : K) : ℝ) ∧
        (∀ k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
          x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inl k))) =
            lambdaCoord hdim u
              (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc)) ∧
        (∀ j : Fin (nrComplexPlaces K),
          Complex.exp ((x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j))) : ℂ) * Complex.I) =
            sigmaConj hdim (complexPosIdx hdim j) (u : K) /
              ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖) := by
  simp [gammaLattice_def]

/-- Every subgroup lattice `Γ_U` is contained in `Γ`. -/
theorem gammaSublattice_le_gammaLattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (U : Subgroup (multiplierRing Λ)ˣ) :
    gammaSublattice hd hdim U ≤ gammaLattice hd hdim Λ := by
  intro x hx
  rcases (mem_gammaSublattice hd hdim).mp hx with ⟨u, hu, hx1, hx2, hx3⟩
  exact (mem_gammaLattice hd hdim).mpr ⟨u, hu.1, hx1, hx2, hx3⟩

/-- If `|θ| < 2π` and `exp(i θ) = 1`, then `θ = 0`. -/
theorem angle_eq_zero_of_exp_eq_one {θ : ℝ} (hθ : |θ| < 2 * Real.pi)
    (hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1) : θ = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have him : θ = n * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.im hn
  rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at hθ
  have hn0 : |(n : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have hn_int : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hn0)
  simp [him, hn_int]

/-- Partition of `InfinitePlace K` into `realPlace K`, `otherRealEquiv K`, and `complexEquiv K`. -/
noncomputable def infinitePlaceSumEquiv (K : IntermediateField ℚ ℝ) [NumberField K] :
    Unit ⊕ (Fin (nrRealPlaces K - 1) ⊕ Fin (nrComplexPlaces K)) ≃ InfinitePlace K := by
  classical
  exact
    { toFun := Sum.elim (fun _ ↦ realPlace K)
        (Sum.elim (fun k ↦ (otherRealEquiv K k).1) (fun j ↦ (complexEquiv K j).1))
      invFun := fun w ↦
        if h : w.IsReal then
          if h0 : w = realPlace K then Sum.inl ()
          else Sum.inr (Sum.inl ((otherRealEquiv K).symm ⟨w, h, h0⟩))
        else Sum.inr (Sum.inr ((complexEquiv K).symm
          ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩))
      left_inv := fun
        | Sum.inl () => by simp [isReal_realPlace]
        | Sum.inr (Sum.inl k) => by
          simp [(otherRealEquiv K k).2.1, (otherRealEquiv K k).2.2]
        | Sum.inr (Sum.inr j) => by
          simp [InfinitePlace.not_isReal_iff_isComplex.mpr (complexEquiv K j).2]
      right_inv := fun w ↦ by
        by_cases h : w.IsReal
        · by_cases h0 : w = realPlace K <;> simp [h, h0, isReal_realPlace]
        · simp [h] }

/-- Evaluation of `infinitePlaceSumEquiv` at `Sum.inl ()`. -/
theorem infinitePlaceSumEquiv_inl (K : IntermediateField ℚ ℝ) [NumberField K] :
    infinitePlaceSumEquiv K (Sum.inl ()) = realPlace K := rfl

/-- Evaluation of `infinitePlaceSumEquiv` at `Sum.inr (Sum.inl k)`. -/
theorem infinitePlaceSumEquiv_inr_inl (K : IntermediateField ℚ ℝ) [NumberField K]
    (k : Fin (nrRealPlaces K - 1)) :
    infinitePlaceSumEquiv K (Sum.inr (Sum.inl k)) = (otherRealEquiv K k).1 := rfl

/-- Evaluation of `infinitePlaceSumEquiv` at `Sum.inr (Sum.inr j)`. -/
theorem infinitePlaceSumEquiv_inr_inr (K : IntermediateField ℚ ℝ) [NumberField K]
    (j : Fin (nrComplexPlaces K)) :
    infinitePlaceSumEquiv K (Sum.inr (Sum.inr j)) = (complexEquiv K j).1 := rfl

/-- Canonical embedding of `dirichletUnitTheorem.logSpace K` into `InfinitePlace K → ℝ`. -/
noncomputable def logSpaceExtend {K : IntermediateField ℚ ℝ} [NumberField K] :
    dirichletUnitTheorem.logSpace K →ₗ[ℝ] (InfinitePlace K → ℝ) where
  toFun y w := by
    classical
    exact if h : w = dirichletUnitTheorem.w₀ then -∑ v, y v else y ⟨w, h⟩
  map_add' y z := by
    classical
    ext w
    by_cases h : w = dirichletUnitTheorem.w₀ <;> simp [h, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    classical
    ext w
    by_cases h : w = dirichletUnitTheorem.w₀ <;> simp [h, Finset.mul_sum]

private lemma sum_logSpaceExtend {K : IntermediateField ℚ ℝ} [NumberField K]
    (y : dirichletUnitTheorem.logSpace K) :
    ∑ w : InfinitePlace K, logSpaceExtend y w = 0 := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ dirichletUnitTheorem.w₀]
  have h0 : logSpaceExtend y dirichletUnitTheorem.w₀ = -∑ v, y v := by simp [logSpaceExtend]
  have h1 : ∀ w : {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀},
      logSpaceExtend y w.1 = y w := fun w ↦ by simp [logSpaceExtend, w.2]
  simp [h0, h1]

private lemma logSpaceExtend_logEmbedding {K : IntermediateField ℚ ℝ} [NumberField K]
    (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    logSpaceExtend (NumberField.Units.logEmbedding K (Additive.ofMul u)) w =
      (w.mult : ℝ) * Real.log (w (u : K)) := by
  classical
  by_cases hw : w = dirichletUnitTheorem.w₀
  · subst hw
    have hs := dirichletUnitTheorem.sum_logEmbedding_component u
    simp only [dirichletUnitTheorem.logEmbedding_component] at hs
    have hneg := congrArg Neg.neg hs
    simp only [neg_mul, neg_neg] at hneg
    simpa [logSpaceExtend] using hneg
  · simp [logSpaceExtend, hw]

/-- Linear map from `dirichletUnitTheorem.logSpace K` to `(log u, λ₁, ..., λ_{r+z-1})`. -/
noncomputable def logToGammaBase {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) :
    dirichletUnitTheorem.logSpace K →ₗ[ℝ]
      (Unit ⊕ Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ) where
  toFun y s := match s with
    | Sum.inl () => logSpaceExtend y (realPlace K)
    | Sum.inr m =>
      let m' : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) :=
        Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc
      match finSumFinEquiv.symm m' with
      | Sum.inl k =>
        logSpaceExtend y (otherRealEquiv K k).1 + (1 / (d : ℝ)) * logSpaceExtend y (realPlace K)
      | Sum.inr j =>
        (1 / 2 : ℝ) * logSpaceExtend y (complexEquiv K j).1 +
          (1 / (d : ℝ)) * logSpaceExtend y (realPlace K)
  map_add' y z := by
    ext s; rcases s with ⟨⟩ | m
    · simp
    · dsimp
      cases finSumFinEquiv.symm
          (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc) <;>
        (simp; ring)
  map_smul' c y := by
    ext s; rcases s with ⟨⟩ | m
    · simp
    · dsimp
      cases finSumFinEquiv.symm
          (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc) <;>
        (simp; ring)

/-- Image of `logEmbedding` under `logToGammaBase` recovers `(log u, λ_k(u))`. -/
theorem logToGammaBase_logEmbedding {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) :
    logToGammaBase hd hdim
        (NumberField.Units.logEmbedding K (Additive.ofMul (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ))) =
      fun s ↦ match s with
        | Sum.inl () => Real.log ((u : K) : ℝ)
        | Sum.inr m => lambdaCoord hdim u
            (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc) := by
  ext s
  have hreal0 : realPlace K ((multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) : K) = |((u : K) : ℝ)| := by
    rw [← InfinitePlace.norm_embedding_eq, embedding_realPlace, RingHom.comp_apply,
      coe_coe_multiplierUnitsEquiv]
    simp [Real.norm_eq_abs]
  have hmult0 : ((realPlace K).mult : ℝ) = 1 := by
    rw [(isReal_realPlace K).mult_eq_one, Nat.cast_one]
  rcases s with ⟨⟩ | m
  · simp only [logToGammaBase, LinearMap.coe_mk, AddHom.coe_mk, logSpaceExtend_logEmbedding,
      hmult0, one_mul, hreal0, Real.log_abs]
  · dsimp only [logToGammaBase, LinearMap.coe_mk, AddHom.coe_mk]
    let m' : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) :=
      Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc
    have hm' : m' = finSumFinEquiv (finSumFinEquiv.symm m') := (Equiv.apply_symm_apply _ _).symm
    cases hcase : finSumFinEquiv.symm m' with
    | inl k =>
      have hk_eq : m' = Fin.castAdd (nrComplexPlaces K) k := by rw [hm', hcase]; rfl
      have hmultk : ((otherRealEquiv K k).1.mult : ℝ) = 1 := by
        rw [(otherRealEquiv K k).2.1.mult_eq_one, Nat.cast_one]
      have hnormk : (otherRealEquiv K k).1 ((multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) : K) =
          ‖sigmaConj hdim (realIdx hdim k) (u : K)‖ := by
        rw [← InfinitePlace.norm_embedding_eq, ← sigmaConj_real hdim k,
          coe_coe_multiplierUnitsEquiv]
      change logSpaceExtend _ (otherRealEquiv K k).1 +
          (1 / (d : ℝ)) * logSpaceExtend _ (realPlace K) = lambdaCoord hdim u m'
      rw [hk_eq, lambdaCoord_castAdd, logSpaceExtend_logEmbedding,
        logSpaceExtend_logEmbedding, hmult0, hmultk, one_mul, one_mul, hreal0, hnormk, Real.log_abs]
    | inr j =>
      have hj_eq : m' = Fin.natAdd (nrRealPlaces K - 1) j := by rw [hm', hcase]; rfl
      have hmultj : ((complexEquiv K j).1.mult : ℝ) = 2 := by
        rw [(complexEquiv K j).2.mult_eq_two, Nat.cast_ofNat]
      have hnormj : (complexEquiv K j).1 ((multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) : K) =
          ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ := by
        rw [← InfinitePlace.norm_embedding_eq, ← sigmaConj_complex_pos hdim j,
          coe_coe_multiplierUnitsEquiv]
      change (1 / 2 : ℝ) * logSpaceExtend _ (complexEquiv K j).1 +
          (1 / (d : ℝ)) * logSpaceExtend _ (realPlace K) = lambdaCoord hdim u m'
      rw [hj_eq, lambdaCoord_natAdd, logSpaceExtend_logEmbedding,
        logSpaceExtend_logEmbedding, hmult0, hmultj, one_mul, hreal0, hnormj, Real.log_abs]
      ring

/-- Injectivity of `logToGammaBase`. -/
theorem logToGammaBase_injective {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) :
    Function.Injective (logToGammaBase hd hdim) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hy0 : logSpaceExtend y (realPlace K) = 0 := by
    simpa [logToGammaBase] using congrFun hy (Sum.inl ())
  have hsum : logSpaceExtend y (realPlace K) +
      ∑ q : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K),
        logSpaceExtend y (infinitePlaceSumEquiv K (Sum.inr (finSumFinEquiv.symm q))) = 0 := by
    have hs := sum_logSpaceExtend y
    rw [← Equiv.sum_comp (infinitePlaceSumEquiv K), Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, infinitePlaceSumEquiv_inl,
      ← Equiv.sum_comp finSumFinEquiv.symm] at hs
    exact hs
  have hcoord : ∀ m : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
      logSpaceExtend y (infinitePlaceSumEquiv K (Sum.inr (finSumFinEquiv.symm
        (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc)))) = 0 := by
    intro m
    have hm := congrFun hy (Sum.inr m)
    dsimp [logToGammaBase] at hm
    cases hcase : finSumFinEquiv.symm
        (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc) with
    | inl k =>
      rw [hcase] at hm
      dsimp only at hm
      rw [hy0, mul_zero, add_zero] at hm
      rw [infinitePlaceSumEquiv_inr_inl]
      exact hm
    | inr j =>
      rw [hcase] at hm
      dsimp only at hm
      rw [hy0, mul_zero, add_zero] at hm
      rw [infinitePlaceSumEquiv_inr_inr]
      linarith [hm]
  have hlast : logSpaceExtend y (infinitePlaceSumEquiv K (Sum.inr (finSumFinEquiv.symm
      (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
        (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)))))) = 0 := by
    have hsplit : ∑ q : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K),
          logSpaceExtend y (infinitePlaceSumEquiv K (Sum.inr (finSumFinEquiv.symm q))) =
        (∑ m : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
          logSpaceExtend y (infinitePlaceSumEquiv K (Sum.inr (finSumFinEquiv.symm
            (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc))))) +
          logSpaceExtend y (infinitePlaceSumEquiv K (Sum.inr (finSumFinEquiv.symm
            (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim))
              (Fin.last ((nrRealPlaces K - 1) + nrComplexPlaces K - 1)))))) := by
      rw [← Equiv.sum_comp (finCongr (Nat.sub_add_cancel (one_le_rank_places hd hdim))),
        Fin.sum_univ_castSucc]
      rfl
    have hfirst : ∑ m : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1),
        logSpaceExtend y (infinitePlaceSumEquiv K (Sum.inr (finSumFinEquiv.symm
          (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc)))) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ hcoord m
    rw [hsplit, hfirst, zero_add, hy0, zero_add] at hsum
    exact hsum
  have hall : ∀ w : InfinitePlace K, logSpaceExtend y w = 0 := fun w ↦ by
    obtain ⟨s, rfl⟩ := (infinitePlaceSumEquiv K).surjective w
    rcases s with ⟨⟩ | s
    · exact hy0
    · obtain ⟨q, hq⟩ := finSumFinEquiv.symm.surjective s
      rw [← hq]
      obtain ⟨q', rfl⟩ := (finCongr (Nat.sub_add_cancel (one_le_rank_places hd hdim))).surjective q
      exact Fin.lastCases hlast hcoord q'
  ext w
  simpa [logSpaceExtend, w.2] using hall w.1

/-- Linear isomorphism from `dirichletUnitTheorem.logSpace K` onto the independent logarithmic
coordinates `(log u, λ₁, ..., λ_{r+z-1})`. -/
noncomputable def logLinearEquiv {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) :
    dirichletUnitTheorem.logSpace K ≃ₗ[ℝ]
      (Unit ⊕ Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ) :=
  (logToGammaBase hd hdim).linearEquivOfInjective (logToGammaBase_injective hd hdim) (by
    rw [NumberField.Units.finrank_eq_rank, units_rank_eq, finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    have := one_le_rank_places hd hdim
    omega)

end GammaLattice

end Papers.arxiv_2609_29469
