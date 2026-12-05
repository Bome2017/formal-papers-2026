module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19717.FourierSpaces

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Spatial Pairings, Pseudo-Differential Operators, and Symbol Ratios for `arXiv:2608.19717v1`

Defines the spatial `L²` inner product pairing `l2Pairing`, the slicewise time-measurable
pseudo-differential operator `pseudoDiffOp`, its Plancherel and `MemPsiOneTwoLoc` norm identities,
and the extended-nonnegative symbol ratio `symbolRatioENorm` with `0 / 0 = 0`.

## Main declarations

* `Papers.«arxiv-2608.19717».l2Pairing`: spatial `L²(E)` inner product `(u, φ)_{L²(E)}`.
* `Papers.«arxiv-2608.19717».pseudoDiffOp`: time-measurable pseudo-differential operator
  `ψ(t, -i∇) u` (`\eqref{20230522 01}`).
* `Papers.«arxiv-2608.19717».MemPsiOneTwoLoc.weightedMixedELpNorm_pseudoDiffOp_eq`: Plancherel
  identity `‖ψ(-i∇) u‖_{L^{1,2}} = ‖u‖_{H^ψ_{1,2}}`.
* `Papers.«arxiv-2608.19717».symbolRatioENorm`: extended symbol ratio `|ψ(t, ξ) / φ(ξ)|` with
  `0 / 0 = 0` (`\eqref{20260403 10}`).

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{20230522 01}`: `pseudoDiffOp`.
  * `\label{space weak solution}` inner product: `l2Pairing`.
  * `\label{20260403 10}`, `\label{20260406 10}` symbol ratio: `symbolRatioENorm`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2608_19717

section PairingAndOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spatial `L²(E)` inner product `(u, φ)_{L²(E)} = ∫ x, u x * star (φ x)`. -/
@[expose]
def l2Pairing (u φ : E → ℂ) : ℂ := ∫ x : E, u x * star (φ x)

/-- Definitional unfolding of `l2Pairing`. -/
theorem l2Pairing_def (u φ : E → ℂ) : l2Pairing u φ = ∫ x : E, u x * star (φ x) := rfl

/-- Pointwise inner-product expression `l2Pairing u φ = ∫ x, ⟪φ x, u x⟫_ℂ`. -/
theorem l2Pairing_eq_integral_inner (u φ : E → ℂ) :
    l2Pairing u φ = ∫ x : E, ⟪φ x, u x⟫_ℂ := by
  rw [l2Pairing_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [inner])

/-- Hilbert-space `L²` inner product identity `l2Pairing u φ = ⟪hφ.toLp φ, hu.toLp u⟫_ℂ`. -/
theorem l2Pairing_eq_inner_toLp {u φ : E → ℂ} (hu : MemLp u 2 volume) (hφ : MemLp φ 2 volume) :
    l2Pairing u φ = ⟪hφ.toLp φ, hu.toLp u⟫_ℂ := by
  rw [l2Pairing_eq_integral_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hu.coeFn_toLp] with x hxφ hxu
  rw [hxφ, hxu]

@[simp, grind =]
theorem l2Pairing_zero_left (φ : E → ℂ) : l2Pairing (0 : E → ℂ) φ = 0 := by
  simp [l2Pairing_def]

/-- Congruence of `l2Pairing` under `volume`-a.e. equality in the first argument. -/
theorem l2Pairing_congr_ae_left {u₁ u₂ φ : E → ℂ} (h : u₁ =ᵐ[volume] u₂) :
    l2Pairing u₁ φ = l2Pairing u₂ φ :=
  integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Congruence of `l2Pairing` under `volume`-a.e. equality in the second argument. -/
theorem l2Pairing_congr_ae_right {u φ₁ φ₂ : E → ℂ} (h : φ₁ =ᵐ[volume] φ₂) :
    l2Pairing u φ₁ = l2Pairing u φ₂ :=
  integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Left additivity of `l2Pairing` on `L²` functions. -/
theorem l2Pairing_add_left {u₁ u₂ φ : E → ℂ}
    (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume) (hφ : MemLp φ 2 volume) :
    l2Pairing (u₁ + u₂) φ = l2Pairing u₁ φ + l2Pairing u₂ φ := by
  rw [l2Pairing_eq_inner_toLp (hu₁.add hu₂) hφ, l2Pairing_eq_inner_toLp hu₁ hφ,
    l2Pairing_eq_inner_toLp hu₂ hφ, ← inner_add_right,
    Lp.ext_iff.mpr ((hu₁.add hu₂).coeFn_toLp.trans
      (((hu₁.coeFn_toLp.add hu₂.coeFn_toLp).symm).trans (Lp.coeFn_add _ _).symm))]

/-- Left subtraction on `l2Pairing` for `L²` functions. -/
theorem l2Pairing_sub_left {u₁ u₂ φ : E → ℂ}
    (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume) (hφ : MemLp φ 2 volume) :
    l2Pairing (u₁ - u₂) φ = l2Pairing u₁ φ - l2Pairing u₂ φ := by
  rw [l2Pairing_eq_inner_toLp (hu₁.sub hu₂) hφ, l2Pairing_eq_inner_toLp hu₁ hφ,
    l2Pairing_eq_inner_toLp hu₂ hφ, ← inner_sub_right,
    Lp.ext_iff.mpr ((hu₁.sub hu₂).coeFn_toLp.trans
      (((hu₁.coeFn_toLp.sub hu₂.coeFn_toLp).symm).trans (Lp.coeFn_sub _ _).symm))]

/-- Cauchy–Schwarz bound for `l2Pairing` on `L²(E)`. -/
theorem norm_l2Pairing_le {u φ : E → ℂ} (hu : MemLp u 2 volume) (hφ : MemLp φ 2 volume) :
    ‖l2Pairing u φ‖ ≤ ‖hu.toLp u‖ * ‖hφ.toLp φ‖ := by
  rw [l2Pairing_eq_inner_toLp hu hφ, mul_comm]
  exact norm_inner_le_norm _ _

/-- Parseval identity for `l2Pairing` under `Lp.bochnerPlancherelEquiv`. -/
theorem l2Pairing_bochnerPlancherelEquiv_eq {u φ : E → ℂ}
    (hu : MemLp u 2 volume) (hφ : MemLp φ 2 volume) :
    l2Pairing (⇑(Lp.bochnerPlancherelEquiv E ℂ (hu.toLp u)))
        (⇑(Lp.bochnerPlancherelEquiv E ℂ (hφ.toLp φ))) = l2Pairing u φ := by
  rw [l2Pairing_eq_inner_toLp (Lp.memLp _) (Lp.memLp _), l2Pairing_eq_inner_toLp hu hφ,
    Lp.toLp_coeFn, Lp.toLp_coeFn, Lp.inner_bochnerPlancherelEquiv]

/-- Parseval identity for `l2Pairing` under `(Lp.bochnerPlancherelEquiv E ℂ).symm`. -/
theorem l2Pairing_bochnerPlancherelEquiv_symm_eq {u φ : E → ℂ}
    (hu : MemLp u 2 volume) (hφ : MemLp φ 2 volume) :
    l2Pairing (⇑((Lp.bochnerPlancherelEquiv E ℂ).symm (hu.toLp u)))
        (⇑((Lp.bochnerPlancherelEquiv E ℂ).symm (hφ.toLp φ))) = l2Pairing u φ := by
  rw [l2Pairing_eq_inner_toLp (Lp.memLp _) (Lp.memLp _), l2Pairing_eq_inner_toLp hu hφ,
    Lp.toLp_coeFn, Lp.toLp_coeFn, (Lp.bochnerPlancherelEquiv E ℂ).symm.inner_map_map]

/-- Slicewise time-measurable pseudo-differential operator
`ψ(t, -i∇) u(t, x) = ℱ⁻¹ [ψ(t, ·) ℱ[u(t, ·)]](x)` on `(0, T) × E`, defined via
`sliceBochnerFourier` and `sliceBochnerFourierInv`. -/
@[expose]
def pseudoDiffOp (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) : ℝ × E → ℂ :=
  sliceBochnerFourierInv (volume.restrict (IooENN T))
    (fun p ↦ ψ p * sliceBochnerFourier (volume.restrict (IooENN T)) u p)

/-- Definitional unfolding of `pseudoDiffOp`. -/
theorem pseudoDiffOp_def (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) :
    pseudoDiffOp T ψ u =
      sliceBochnerFourierInv (volume.restrict (IooENN T))
        (fun p ↦ ψ p * sliceBochnerFourier (volume.restrict (IooENN T)) u p) := rfl

/-- `pseudoDiffOp T ψ u` is unconditionally jointly `AEStronglyMeasurable` on `(0, T) × E`. -/
theorem aestronglyMeasurable_pseudoDiffOp (T : ℝ≥0∞) (ψ u : ℝ × E → ℂ) :
    AEStronglyMeasurable (pseudoDiffOp T ψ u) ((volume.restrict (IooENN T)).prod volume) :=
  aestronglyMeasurable_sliceBochnerFourierInv _ _

/-- Whenever `ψ * ℱ[u]` has `L²(E)` slices for a.e. `t ∈ (0, T)`, `ℱ[ψ(-i∇) u]` agrees a.e. with
`ψ * ℱ[u]`. -/
theorem sliceBochnerFourier_pseudoDiffOp_ae_eq {T : ℝ≥0∞} {ψ u : ℝ × E → ℂ}
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψu_mem : ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ))
        2 volume) :
    sliceBochnerFourier (volume.restrict (IooENN T)) (pseudoDiffOp T ψ u)
      =ᵐ[(volume.restrict (IooENN T)).prod volume]
      fun p ↦ ψ p * sliceBochnerFourier (volume.restrict (IooENN T)) u p := by
  let μT := volume.restrict (IooENN T)
  have hprod_meas : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p)
      (μT.prod volume) :=
    hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  rw [pseudoDiffOp_def]
  exact sliceBochnerFourier_sliceBochnerFourierInv hprod_meas hψu_mem

/-- Slicewise Plancherel `eLpNorm` identity for `pseudoDiffOp`. -/
theorem eLpNorm_pseudoDiffOp_two_ae_eq {T : ℝ≥0∞} {ψ u : ℝ × E → ℂ}
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψu_mem : ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ))
        2 volume) :
    ∀ᵐ t ∂volume.restrict (IooENN T),
      eLpNorm (fun x : E ↦ pseudoDiffOp T ψ u (t, x)) 2 volume =
        eLpNorm (fun ξ : E ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ))
          2 volume := by
  let μT := volume.restrict (IooENN T)
  have hprod_meas : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p)
      (μT.prod volume) :=
    hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  filter_upwards [sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hprod_meas hψu_mem,
    hψu_mem] with t ht_eq ht_mem
  rw [pseudoDiffOp_def, eLpNorm_congr_ae ht_eq, ← Lp.eNorm_def]
  have hnorm : ‖(Lp.bochnerPlancherelEquiv E ℂ).symm
      (sliceToLp 2 volume (fun p ↦ ψ p * sliceBochnerFourier μT u p) t)‖ₑ =
      ‖sliceToLp 2 volume (fun p ↦ ψ p * sliceBochnerFourier μT u p) t‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  rw [hnorm, Lp.eNorm_def, eLpNorm_sliceToLp ht_mem]

/-- Additivity of `pseudoDiffOp` when both factors yield `L²` frequency slices. -/
theorem pseudoDiffOp_add_ae_eq {T : ℝ≥0∞} {ψ u v : ℝ × E → ℂ}
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hu_meas : AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume))
    (hu_mem : ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x ↦ u (t, x)) 2 volume)
    (hv_meas : AEStronglyMeasurable v ((volume.restrict (IooENN T)).prod volume))
    (hv_mem : ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x ↦ v (t, x)) 2 volume)
    (hψu_mem : ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ))
        2 volume)
    (hψv_mem : ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) v (t, ξ))
        2 volume) :
    pseudoDiffOp T ψ (u + v) =ᵐ[(volume.restrict (IooENN T)).prod volume]
      pseudoDiffOp T ψ u + pseudoDiffOp T ψ v := by
  let μT := volume.restrict (IooENN T)
  have hF_add := sliceBochnerFourier_add hu_meas hu_mem hv_meas hv_mem
  have hmul_eq : (fun p ↦ ψ p * sliceBochnerFourier μT (u + v) p) =ᵐ[μT.prod volume]
      (fun p ↦ ψ p * sliceBochnerFourier μT u p) + (fun p ↦ ψ p * sliceBochnerFourier μT v p) :=
    hF_add.mono fun p hp ↦ by dsimp only [Pi.add_apply]; rw [hp, Pi.add_apply, mul_add]
  have hm1 : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p) (μT.prod volume) :=
    hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  have hm2 : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT v p) (μT.prod volume) :=
    hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT v)
  rw [pseudoDiffOp_def, pseudoDiffOp_def, pseudoDiffOp_def]
  exact (sliceBochnerFourierInv_congr_ae hmul_eq).trans
    (sliceBochnerFourierInv_add hm1 hψu_mem hm2 hψv_mem)

/-- Subtraction for `pseudoDiffOp` when both factors yield `L²` frequency slices. -/
theorem pseudoDiffOp_sub_ae_eq {T : ℝ≥0∞} {ψ u v : ℝ × E → ℂ}
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hu_meas : AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume))
    (hu_mem : ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x ↦ u (t, x)) 2 volume)
    (hv_meas : AEStronglyMeasurable v ((volume.restrict (IooENN T)).prod volume))
    (hv_mem : ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x ↦ v (t, x)) 2 volume)
    (hψu_mem : ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ))
        2 volume)
    (hψv_mem : ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) v (t, ξ))
        2 volume) :
    pseudoDiffOp T ψ (u - v) =ᵐ[(volume.restrict (IooENN T)).prod volume]
      pseudoDiffOp T ψ u - pseudoDiffOp T ψ v := by
  let μT := volume.restrict (IooENN T)
  have hF_sub := sliceBochnerFourier_sub hu_meas hu_mem hv_meas hv_mem
  have hmul_eq : (fun p ↦ ψ p * sliceBochnerFourier μT (u - v) p) =ᵐ[μT.prod volume]
      (fun p ↦ ψ p * sliceBochnerFourier μT u p) - (fun p ↦ ψ p * sliceBochnerFourier μT v p) :=
    hF_sub.mono fun p hp ↦ by dsimp only [Pi.sub_apply]; rw [hp, Pi.sub_apply, mul_sub]
  have hm1 : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p) (μT.prod volume) :=
    hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  have hm2 : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT v p) (μT.prod volume) :=
    hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT v)
  rw [pseudoDiffOp_def, pseudoDiffOp_def, pseudoDiffOp_def]
  exact (sliceBochnerFourierInv_congr_ae hmul_eq).trans
    (sliceBochnerFourierInv_sub hm1 hψu_mem hm2 hψv_mem)

/-- Complex scalar homogeneity for `pseudoDiffOp` when `ψ * ℱ[u]` yields `L²` slices. -/
theorem pseudoDiffOp_smul_ae_eq {T : ℝ≥0∞} (c : ℂ) {ψ u : ℝ × E → ℂ}
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hu_meas : AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume))
    (hu_mem : ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x ↦ u (t, x)) 2 volume)
    (hψu_mem : ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ ↦ ψ (t, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ))
        2 volume) :
    pseudoDiffOp T ψ (c • u) =ᵐ[(volume.restrict (IooENN T)).prod volume]
      c • pseudoDiffOp T ψ u := by
  let μT := volume.restrict (IooENN T)
  have hF_smul := sliceBochnerFourier_smul c hu_meas hu_mem
  have hmul_eq : (fun p ↦ ψ p * sliceBochnerFourier μT (c • u) p) =ᵐ[μT.prod volume]
      c • fun p ↦ ψ p * sliceBochnerFourier μT u p :=
    hF_smul.mono fun p hp ↦ by dsimp only [Pi.smul_apply]; rw [hp, Pi.smul_apply, smul_eq_mul]; ring
  have hm1 : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p) (μT.prod volume) :=
    hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  rw [pseudoDiffOp_def, pseudoDiffOp_def]
  exact (sliceBochnerFourierInv_congr_ae hmul_eq).trans (sliceBochnerFourierInv_smul c hm1 hψu_mem)

/-- On `H^ψ_{1,2,loc}`, the `L^{1,2}` seminorm of `pseudoDiffOp T ψ u` equals the `H^ψ_{1,2}`
seminorm of `u`. -/
theorem MemPsiOneTwoLoc.weightedMixedELpNorm_pseudoDiffOp_eq {T : ℝ≥0∞} {ψ u : ℝ × E → ℂ}
    (hu : MemPsiOneTwoLoc T ψ u)
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    {T' : ℝ} (hT' : T' ∈ IooENN T) :
    weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 T')) (fun _ ↦ 1) (pseudoDiffOp T ψ u) =
      weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ ‖ψ p‖ ^ 2)
        (sliceBochnerFourier (volume.restrict (IooENN T)) u) := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hmem := hu.ae_memLp_two_mul_fourier hψ
  have hpl := ae_mono hμ_le (eLpNorm_pseudoDiffOp_two_ae_eq hψ hmem)
  have hm_mul : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p) (μT'.prod volume) :=
    (hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT u)).mono_measure
      (Measure.prod_mono hμ_le le_rfl)
  rw [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap, eMixedLpNorm_swap,
    weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top
      ((hψ.norm.aemeasurable.pow_const 2).mono_measure (Measure.prod_mono hμ_le le_rfl))
      ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
        (Measure.prod_mono hμ_le le_rfl))]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hpl, hm_mul.prodMk_left] with t hpt htm
  rw [hpt, ← eLpNorm_eNorm _ htm]
  refine eLpNorm_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [max_eq_left (sq_nonneg _), ENNReal.toReal_ofNat, one_div,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast ‖ψ (t, ξ)‖ 2, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one, ofReal_norm, eNorm_mul]

end PairingAndOperators

section SymbolRatio

section Bare

variable {E : Type*}

/-- Extended symbol ratio `|ψ(t, ξ) / φ(ξ)|` taking values in `[0, ∞]`, with the convention
`0` when `ψ p = 0` and `‖ψ p‖ₑ / ‖φ p.2‖ₑ` otherwise (so `a / 0 = ⊤` for `a ≠ 0`). -/
@[expose]
def symbolRatioENorm (φ : E → ℂ) (ψ : ℝ × E → ℂ) (p : ℝ × E) : ℝ≥0∞ :=
  if ψ p = 0 then 0 else ‖ψ p‖ₑ / ‖φ p.2‖ₑ

/-- Definitional unfolding of `symbolRatioENorm`. -/
theorem symbolRatioENorm_def (φ : E → ℂ) (ψ : ℝ × E → ℂ) (p : ℝ × E) :
    symbolRatioENorm φ ψ p = if ψ p = 0 then 0 else ‖ψ p‖ₑ / ‖φ p.2‖ₑ := rfl

@[simp, grind =]
theorem symbolRatioENorm_of_eq_zero {φ : E → ℂ} {ψ : ℝ × E → ℂ} {p : ℝ × E} (h : ψ p = 0) :
    symbolRatioENorm φ ψ p = 0 := by
  simp [symbolRatioENorm_def, h]

/-- Evaluation of `symbolRatioENorm φ ψ p` as `‖ψ p‖ₑ / ‖φ p.2‖ₑ` when `ψ p ≠ 0`. -/
theorem symbolRatioENorm_of_ne_zero {φ : E → ℂ} {ψ : ℝ × E → ℂ} {p : ℝ × E} (h : ψ p ≠ 0) :
    symbolRatioENorm φ ψ p = ‖ψ p‖ₑ / ‖φ p.2‖ₑ := by
  simp [symbolRatioENorm_def, h]

/-- Whenever `symbolRatioENorm φ ψ p < ⊤`, the product bound
`‖ψ p‖ₑ ≤ symbolRatioENorm φ ψ p * ‖φ p.2‖ₑ` holds unconditionally. -/
theorem enorm_le_mul_enorm_of_symbolRatioENorm_ne_top {φ : E → ℂ} {ψ : ℝ × E → ℂ} {p : ℝ × E}
    (hfin : symbolRatioENorm φ ψ p ≠ ⊤) :
    ‖ψ p‖ₑ ≤ symbolRatioENorm φ ψ p * ‖φ p.2‖ₑ := by
  by_cases h0 : ψ p = 0
  · simp [h0]
  · rw [symbolRatioENorm_of_ne_zero h0] at hfin ⊢
    have hφ0 : ‖φ p.2‖ₑ ≠ 0 := by
      intro h
      rw [h, ENNReal.div_zero (eNorm_ne_zero.mpr h0)] at hfin
      exact hfin rfl
    rw [ENNReal.div_mul_cancel hφ0 eNorm_ne_top]

end Bare

/-- Measurability of `symbolRatioENorm φ ψ` on `μ.prod volume`. -/
theorem aemeasurable_symbolRatioENorm {E : Type*} [MeasureSpace E] {μ : Measure ℝ}
    {φ : E → ℂ} {ψ : ℝ × E → ℂ}
    (hφ : AEStronglyMeasurable φ volume) (hψ : AEStronglyMeasurable ψ (μ.prod volume)) :
    AEMeasurable (symbolRatioENorm φ ψ) (μ.prod volume) := by
  let ψ₀ := hψ.mk ψ
  let φ₀ := hφ.mk φ
  have hψ₀_m : Measurable ψ₀ := hψ.stronglyMeasurable_mk.measurable
  have hφ₀_m : Measurable φ₀ := hφ.stronglyMeasurable_mk.measurable
  refine ⟨symbolRatioENorm φ₀ ψ₀, ?_, ?_⟩
  · refine Measurable.ite (measurableSet_eq_fun hψ₀_m measurable_const) measurable_const
      (hψ₀_m.eNorm.div (hφ₀_m.comp measurable_snd).eNorm)
  · have hφ_snd : (fun p : ℝ × E ↦ φ p.2) =ᵐ[μ.prod volume] fun p : ℝ × E ↦ φ₀ p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := (volume : Measure E))).ae hφ.ae_eq_mk
    filter_upwards [hψ.ae_eq_mk, hφ_snd] with p hpψ hpφ
    have hpψ' : ψ p = ψ₀ p := hpψ
    have hpφ' : φ p.2 = φ₀ p.2 := hpφ
    simp only [symbolRatioENorm_def, hpψ', hpφ']

end SymbolRatio

end Papers.arxiv_2608_19717
