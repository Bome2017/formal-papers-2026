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

public import Papers.arxiv_2608_19717.Operators

/-!
# Truncated Symbols and Solution Notions for `arXiv:2608.19717v1`

Defines the spectral truncation `truncatedSymbol` (`ψ_n`), strong solutions `IsStrongSolution`,
spatial Fourier weak solutions `IsSpatialFourierWeakSolution`, and spectral-limit solutions
`IsSpectralLimitSolution`, together with their definitional unfoldings, bounds, and a.e.-congruence
lemmas.

## Main declarations

* `Papers.«arxiv-2608.19717».truncatedSymbol`: componentwise symbol truncation `ψ_n`.
* `Papers.«arxiv-2608.19717».IsStrongSolution`: strong solution (`Definition \ref{strong solution}`,
  `\eqref{20230213 30}`).
* `Papers.«arxiv-2608.19717».IsSpatialFourierWeakSolution`: spatial Fourier weak solution
  (`Definition \ref{space weak solution}`, `\eqref{weak formulation}`).
* `Papers.«arxiv-2608.19717».IsSpectralLimitSolution`: spectral-limit solution
  (`Definition \ref{spectral-limit soluion}`).

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{strong solution}`, `\label{20230213 30}`: `IsStrongSolution`.
  * `\label{space weak solution}`, `\label{weak formulation}`: `IsSpatialFourierWeakSolution`.
  * `\label{spectral-limit soluion}`: `truncatedSymbol`, `IsSpectralLimitSolution`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal SchwartzMap

namespace Papers.arxiv_2608_19717

section TruncatedSymbol

variable {E : Type*}

/-- Componentwise truncated symbol
`ψₙ(s, ξ) = max (-n) (min (Re ψ(s, ξ)) n) + i max (-n) (min (Im ψ(s, ξ)) n)`. -/
@[expose]
def truncatedSymbol (n : ℕ) (ψ : ℝ × E → ℂ) (p : ℝ × E) : ℂ :=
  ⟨max (-(n : ℝ)) (min (ψ p).re (n : ℝ)), max (-(n : ℝ)) (min (ψ p).im (n : ℝ))⟩

/-- Definitional unfolding of `truncatedSymbol`. -/
theorem truncatedSymbol_def (n : ℕ) (ψ : ℝ × E → ℂ) (p : ℝ × E) :
    truncatedSymbol n ψ p =
      ⟨max (-(n : ℝ)) (min (ψ p).re (n : ℝ)), max (-(n : ℝ)) (min (ψ p).im (n : ℝ))⟩ := rfl

/-- If `(ψ p).re ≤ 0`, then `(truncatedSymbol n ψ p).re ≤ 0`. -/
theorem re_truncatedSymbol_nonpos (n : ℕ) {ψ : ℝ × E → ℂ} {p : ℝ × E} (h : (ψ p).re ≤ 0) :
    (truncatedSymbol n ψ p).re ≤ 0 := by
  rw [truncatedSymbol_def]
  exact max_le (by simp) ((min_le_left _ _).trans h)

/-- Uniform pointwise bound `‖truncatedSymbol n ψ p‖ ≤ √2 * n`. -/
theorem norm_truncatedSymbol_le (n : ℕ) (ψ : ℝ × E → ℂ) (p : ℝ × E) :
    ‖truncatedSymbol n ψ p‖ ≤ Real.sqrt 2 * (n : ℝ) := by
  have hre : |(truncatedSymbol n ψ p).re| ≤ (n : ℝ) := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have him : |(truncatedSymbol n ψ p).im| ≤ (n : ℝ) := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  have hsq : (truncatedSymbol n ψ p).re * (truncatedSymbol n ψ p).re +
      (truncatedSymbol n ψ p).im * (truncatedSymbol n ψ p).im ≤ (Real.sqrt 2 * (n : ℝ)) ^ 2 := by
    have h1 : (truncatedSymbol n ψ p).re * (truncatedSymbol n ψ p).re ≤ (n : ℝ) ^ 2 := by
      calc (truncatedSymbol n ψ p).re * (truncatedSymbol n ψ p).re
          = |(truncatedSymbol n ψ p).re| ^ 2 := by rw [sq_abs, sq]
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : (truncatedSymbol n ψ p).im * (truncatedSymbol n ψ p).im ≤ (n : ℝ) ^ 2 := by
      calc (truncatedSymbol n ψ p).im * (truncatedSymbol n ψ p).im
          = |(truncatedSymbol n ψ p).im| ^ 2 := by rw [sq_abs, sq]
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Pointwise dominance `‖truncatedSymbol n ψ p‖ ≤ ‖ψ p‖`. -/
theorem norm_truncatedSymbol_le_norm (n : ℕ) (ψ : ℝ × E → ℂ) (p : ℝ × E) :
    ‖truncatedSymbol n ψ p‖ ≤ ‖ψ p‖ := by
  have hre : |(truncatedSymbol n ψ p).re| ≤ |(ψ p).re| := abs_le.mpr
    ⟨le_max_of_le_right (le_min (neg_abs_le _)
        ((neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg n))),
     max_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (abs_nonneg _))
      ((min_le_left _ _).trans (le_abs_self _))⟩
  have him : |(truncatedSymbol n ψ p).im| ≤ |(ψ p).im| := abs_le.mpr
    ⟨le_max_of_le_right (le_min (neg_abs_le _)
        ((neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg n))),
     max_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (abs_nonneg _))
      ((min_le_left _ _).trans (le_abs_self _))⟩
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (ψ p)), Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · simpa only [← sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
  · simpa only [← sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2

/-- Pointwise convergence `truncatedSymbol n ψ p → ψ p` as `n → ∞`. -/
theorem tendsto_truncatedSymbol (ψ : ℝ × E → ℂ) (p : ℝ × E) :
    Tendsto (fun n : ℕ ↦ truncatedSymbol n ψ p) atTop (𝓝 (ψ p)) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge |(ψ p).re|
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge |(ψ p).im|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
  have hn1 : |(ψ p).re| ≤ (n : ℝ) := hN₁.trans (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hn))
  have hn2 : |(ψ p).im| ≤ (n : ℝ) := hN₂.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn))
  have hre := abs_le.mp hn1
  have him := abs_le.mp hn2
  apply Complex.ext
  · simp [truncatedSymbol_def, min_eq_left hre.2, max_eq_right hre.1]
  · simp [truncatedSymbol_def, min_eq_left him.2, max_eq_right him.1]

/-- Joint measurability of `truncatedSymbol n ψ`. -/
theorem aestronglyMeasurable_truncatedSymbol [MeasureSpace E] {μ : Measure ℝ} (n : ℕ)
    {ψ : ℝ × E → ℂ} (hψ : AEStronglyMeasurable ψ (μ.prod volume)) :
    AEStronglyMeasurable (truncatedSymbol n ψ) (μ.prod volume) := by
  let τ : ℂ → ℂ := fun z ↦
    ((max (-(n : ℝ)) (min z.re (n : ℝ)) : ℝ) : ℂ) +
      ((max (-(n : ℝ)) (min z.im (n : ℝ)) : ℝ) : ℂ) * Complex.I
  have hτ_cont : Continuous τ :=
    (Complex.continuous_ofReal.comp
      (continuous_const.max (Complex.continuous_re.min continuous_const))).add
      ((Complex.continuous_ofReal.comp
        (continuous_const.max (Complex.continuous_im.min continuous_const))).mul_const Complex.I)
  exact (hτ_cont.comp_aestronglyMeasurable hψ).congr (.of_forall fun p ↦ by
    apply Complex.ext <;> simp [τ, truncatedSymbol_def])

end TruncatedSymbol

section SolutionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strong solution**: `u ∈ L_{2,loc}((0, T) × E)` such that for a.e. `s ∈ (0, T)`,
`ψ(s, ·) ℱ[u(s, ·)] ∈ L¹ + L²`, and there exists a jointly measurable representative `g` of
`ψ(-i∇) u` such that `s ↦ g(s, x) + f(s, x)` is locally integrable on `(0, T)` for a.e.
`x ∈ E` and `u(t, x) = ∫_0^t (g(s, x) + f(s, x)) ds` a.e. on `(0, T) × E`. -/
@[expose]
def IsStrongSolution (T : ℝ≥0∞) (ψ f u : ℝ × E → ℂ) : Prop :=
  let μT := volume.restrict (IooENN T)
  MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) u ∧
  (∀ᵐ s ∂μT, MemL1AddL2 (fun ξ : E ↦
    ψ (s, ξ) * sliceBochnerFourier μT u (s, ξ)) volume) ∧
  ∃ g : ℝ × E → ℂ,
    AEStronglyMeasurable g (μT.prod volume) ∧
    (∀ᵐ s ∂μT, (fun x : E ↦ g (s, x)) =ᵐ[volume]
      bochnerFourierInvL1L2 (fun ξ : E ↦ ψ (s, ξ) * sliceBochnerFourier μT u (s, ξ))) ∧
    (∀ T' : ℝ, T' ∈ IooENN T →
      ∀ᵐ x : E ∂volume, IntegrableOn (fun s : ℝ ↦ g (s, x) + f (s, x)) (Ioo 0 T') volume) ∧
    (∀ᵐ p ∂(μT.prod volume), u p = ∫ s in Ioo 0 p.1, (g (s, p.2) + f (s, p.2)))

/-- Definitional unfolding of `IsStrongSolution`. -/
theorem isStrongSolution_def (T : ℝ≥0∞) (ψ f u : ℝ × E → ℂ) :
    IsStrongSolution T ψ f u =
      (let μT := volume.restrict (IooENN T)
      MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) u ∧
      (∀ᵐ s ∂μT, MemL1AddL2 (fun ξ : E ↦
        ψ (s, ξ) * sliceBochnerFourier μT u (s, ξ)) volume) ∧
      ∃ g : ℝ × E → ℂ,
        AEStronglyMeasurable g (μT.prod volume) ∧
        (∀ᵐ s ∂μT, (fun x : E ↦ g (s, x)) =ᵐ[volume]
          bochnerFourierInvL1L2 (fun ξ : E ↦ ψ (s, ξ) * sliceBochnerFourier μT u (s, ξ))) ∧
        (∀ T' : ℝ, T' ∈ IooENN T →
          ∀ᵐ x : E ∂volume, IntegrableOn (fun s : ℝ ↦ g (s, x) + f (s, x)) (Ioo 0 T') volume) ∧
        (∀ᵐ p ∂(μT.prod volume), u p = ∫ s in Ioo 0 p.1, (g (s, p.2) + f (s, p.2)))) := rfl

/-- `IsStrongSolution` is invariant under `(volume.restrict (IooENN T)).prod volume`-a.e. equality
of `u`. -/
theorem IsStrongSolution.congr_ae {T : ℝ≥0∞} {ψ f u v : ℝ × E → ℂ}
    (hu : IsStrongSolution T ψ f u)
    (huv : u =ᵐ[(volume.restrict (IooENN T)).prod volume] v) :
    IsStrongSolution T ψ f v := by
  let μT := volume.restrict (IooENN T)
  obtain ⟨hu_loc, hu_l1l2, g, hg_meas, hg_inv, hg_int, hg_eq⟩ := hu
  have hF_eq : sliceBochnerFourier μT u =ᵐ[μT.prod volume] sliceBochnerFourier μT v :=
    sliceBochnerFourier_congr_ae huv
  have hF_sec := Measure.ae_ae_of_ae_prod hF_eq
  refine ⟨hu_loc.congr_ae huv, ?_, g, hg_meas, ?_, hg_int, ?_⟩
  · filter_upwards [hu_l1l2, hF_sec] with s hs_mem hs_eq
    exact hs_mem.of_ae_eq (hs_eq.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  · filter_upwards [hu_l1l2, hg_inv, hF_sec] with s hs_mem hs_inv hs_eq
    exact hs_inv.trans (bochnerFourierInvL1L2_congr_ae hs_mem
      (hs_eq.mono fun ξ hξ ↦ by dsimp only; rw [hξ]))
  · filter_upwards [huv, hg_eq] with p hp1 hp2
    exact hp1.symm.trans hp2

/-- When `u ∈ H^ψ_{1,2,loc}`, any witness `g` of `ψ(-i∇) u` in `IsStrongSolution` agrees
`(μT ⊗ volume)`-a.e. with `pseudoDiffOp T ψ u`. -/
theorem IsStrongSolution.ae_eq_pseudoDiffOp_of_memPsiOneTwoLoc {T : ℝ≥0∞} {ψ u g : ℝ × E → ℂ}
    (hψ : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hu_mem : MemPsiOneTwoLoc T ψ u)
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (IooENN T)).prod volume))
    (hg_inv : ∀ᵐ s ∂volume.restrict (IooENN T), (fun x : E ↦ g (s, x)) =ᵐ[volume]
      bochnerFourierInvL1L2 (fun ξ : E ↦
        ψ (s, ξ) * sliceBochnerFourier (volume.restrict (IooENN T)) u (s, ξ))) :
    g =ᵐ[(volume.restrict (IooENN T)).prod volume] pseudoDiffOp T ψ u := by
  let μT := volume.restrict (IooENN T)
  have hψu_mem := hu_mem.ae_memLp_two_mul_fourier hψ
  have hprod_meas : AEStronglyMeasurable (fun p ↦ ψ p * sliceBochnerFourier μT u p)
      (μT.prod volume) := hψ.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  refine ae_prod_eq_of_ae_slice_eq hg_meas (aestronglyMeasurable_pseudoDiffOp T ψ u) ?_
  filter_upwards [hg_inv, hψu_mem,
    sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hprod_meas hψu_mem] with
    s hs_inv hs_l2 hs_op
  have h1 := bochnerFourierInvL1L2_ae_eq_bochnerPlancherelEquiv_symm hs_l2
  have h2 : sliceToLp 2 volume (fun p ↦ ψ p * sliceBochnerFourier μT u p) s = hs_l2.toLp _ :=
    sliceToLp_of_memLp hs_l2
  rw [h2] at hs_op
  exact hs_inv.trans (h1.trans hs_op.symm)

/-- **Spatial Fourier weak solution**: `u ∈ L_{2,loc}((0, T) × E)` such that for every
Schwartz test function `φ` with compact Fourier support, `star (ψ(s, ·)) * ℱ[φ]` lies in
`L¹ + L²` for a.e. `s ∈ (0, T)`, the paired time integrands are locally integrable on `(0, T)`,
and `(u(t, ·), φ) = ∫_0^t (u(s, ·), ℱ⁻¹[star (ψ(s, ·)) ℱ[φ]]) ds + ∫_0^t (f(s, ·), φ) ds`
for a.e. `t ∈ (0, T)`. -/
@[expose]
def IsSpatialFourierWeakSolution (T : ℝ≥0∞) (ψ f u : ℝ × E → ℂ) : Prop :=
  MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) u ∧
  ∀ φ : 𝓢(E, ℂ), φ.HasCompactFourierSupport →
    (∀ᵐ s ∂volume.restrict (IooENN T),
      MemL1AddL2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ) volume) ∧
    (∀ T' : ℝ, T' ∈ IooENN T →
      IntegrableOn (fun s : ℝ ↦ l2Pairing (fun x : E ↦ u (s, x))
        (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)))
        (Ioo 0 T') volume) ∧
    (∀ T' : ℝ, T' ∈ IooENN T →
      IntegrableOn (fun s : ℝ ↦ l2Pairing (fun x : E ↦ f (s, x)) (φ : E → ℂ)) (Ioo 0 T') volume) ∧
    ∀ᵐ t ∂volume.restrict (IooENN T),
      l2Pairing (fun x : E ↦ u (t, x)) (φ : E → ℂ) =
        (∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ u (s, x))
          (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ))) +
        ∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ f (s, x)) (φ : E → ℂ)

/-- Definitional unfolding of `IsSpatialFourierWeakSolution`. -/
theorem isSpatialFourierWeakSolution_def (T : ℝ≥0∞) (ψ f u : ℝ × E → ℂ) :
    IsSpatialFourierWeakSolution T ψ f u =
      (MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) u ∧
      ∀ φ : 𝓢(E, ℂ), φ.HasCompactFourierSupport →
        (∀ᵐ s ∂volume.restrict (IooENN T),
          MemL1AddL2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ) volume) ∧
        (∀ T' : ℝ, T' ∈ IooENN T →
          IntegrableOn (fun s : ℝ ↦ l2Pairing (fun x : E ↦ u (s, x))
            (bochnerFourierInvL1L2 (fun ξ : E ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)))
            (Ioo 0 T') volume) ∧
        (∀ T' : ℝ, T' ∈ IooENN T →
          IntegrableOn (fun s : ℝ ↦ l2Pairing (fun x : E ↦ f (s, x)) (φ : E → ℂ))
            (Ioo 0 T') volume) ∧
        ∀ᵐ t ∂volume.restrict (IooENN T),
          l2Pairing (fun x : E ↦ u (t, x)) (φ : E → ℂ) =
            (∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ u (s, x))
              (bochnerFourierInvL1L2 (fun ξ : E ↦
                star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ))) +
            ∫ s in Ioo 0 t, l2Pairing (fun x : E ↦ f (s, x)) (φ : E → ℂ)) := rfl

/-- `IsSpatialFourierWeakSolution` is invariant under
`(volume.restrict (IooENN T)).prod volume`-a.e. equality of `u`. -/
theorem IsSpatialFourierWeakSolution.congr_ae {T : ℝ≥0∞} {ψ f u v : ℝ × E → ℂ}
    (hu : IsSpatialFourierWeakSolution T ψ f u)
    (huv : u =ᵐ[(volume.restrict (IooENN T)).prod volume] v) :
    IsSpatialFourierWeakSolution T ψ f v := by
  refine ⟨hu.1.congr_ae huv, fun φ hφ ↦ ?_⟩
  obtain ⟨hm_l12, hint_u, hint_f, hid⟩ := hu.2 φ hφ
  have hsec := Measure.ae_ae_of_ae_prod huv
  have hpair : ∀ᵐ s ∂volume.restrict (IooENN T),
      l2Pairing (fun x ↦ u (s, x)) (φ : E → ℂ) = l2Pairing (fun x ↦ v (s, x)) (φ : E → ℂ) :=
    hsec.mono fun _ h ↦ l2Pairing_congr_ae_left h
  have hpair_op : ∀ᵐ s ∂volume.restrict (IooENN T),
      l2Pairing (fun x ↦ u (s, x))
        (bochnerFourierInvL1L2 (fun ξ ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)) =
      l2Pairing (fun x ↦ v (s, x))
        (bochnerFourierInvL1L2 (fun ξ ↦ star (ψ (s, ξ)) * bochnerFourier (φ : E → ℂ) ξ)) :=
    hsec.mono fun _ h ↦ l2Pairing_congr_ae_left h
  refine ⟨hm_l12, fun T' hT' ↦ ?_, hint_f, ?_⟩
  · have hμ_le : volume.restrict (Ioo 0 T') ≤ volume.restrict (IooENN T) :=
      Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    exact (hint_u T' hT').congr (ae_mono hμ_le hpair_op)
  · filter_upwards [ae_restrict_mem (measurableSet_IooENN T), hpair, hid] with t ht ht_p ht_id
    have hμ_le : volume.restrict (Ioo 0 t) ≤ volume.restrict (IooENN T) :=
      Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
    rw [← ht_p, ht_id, integral_congr_ae (ae_mono hμ_le hpair_op)]

/-- **Spectral-limit solution**: `u ∈ L_{2,loc}((0, T) × E)` approximated in
`L_{2,loc}((0, T) × E)` by a sequence `uSeq` where each `uSeq n` is a spatial Fourier weak
solution for the truncated symbol `truncatedSymbol n ψ`. -/
@[expose]
def IsSpectralLimitSolution (T : ℝ≥0∞) (ψ f u : ℝ × E → ℂ) : Prop :=
  MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) u ∧
  ∃ uSeq : ℕ → ℝ × E → ℂ,
    (∀ n : ℕ, IsSpatialFourierWeakSolution T (truncatedSymbol n ψ) f (uSeq n)) ∧
    TendstoWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) uSeq u

/-- Definitional unfolding of `IsSpectralLimitSolution`. -/
theorem isSpectralLimitSolution_def (T : ℝ≥0∞) (ψ f u : ℝ × E → ℂ) :
    IsSpectralLimitSolution T ψ f u =
      (MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) u ∧
      ∃ uSeq : ℕ → ℝ × E → ℂ,
        (∀ n : ℕ, IsSpatialFourierWeakSolution T (truncatedSymbol n ψ) f (uSeq n)) ∧
        TendstoWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) uSeq u) := rfl

/-- `IsSpectralLimitSolution` is invariant under `(volume.restrict (IooENN T)).prod volume`-a.e.
equality of `u`. -/
theorem IsSpectralLimitSolution.congr_ae {T : ℝ≥0∞} {ψ f u v : ℝ × E → ℂ}
    (hu : IsSpectralLimitSolution T ψ f u)
    (huv : u =ᵐ[(volume.restrict (IooENN T)).prod volume] v) :
    IsSpectralLimitSolution T ψ f v := by
  obtain ⟨hu_loc, uSeq, hu_weak, hu_tend⟩ := hu
  refine ⟨hu_loc.congr_ae huv, uSeq, hu_weak, hu_loc.congr_ae huv, hu_tend.2.1, fun T' hT' ↦ ?_⟩
  have hμ_le : (volume.restrict (Ioo 0 T')).prod (volume : Measure E) ≤
      (volume.restrict (IooENN T)).prod volume :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl) le_rfl
  refine (hu_tend.2.2 T' hT').congr fun n ↦ ?_
  refine weightedMixedELpNorm_congr_ae (ae_mono hμ_le (huv.mono fun p hp ↦ ?_))
  simp only [Pi.sub_apply, hp]

end SolutionDefs

end Papers.arxiv_2608_19717
