module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, "Characterizations of
   extremal hyperbolic rates via Herglotz measures and Koenigs linearization", arXiv:2608.18781,
   https://arxiv.org/abs/2608.18781. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HyperbolicDomain.DeckLimitSet
public import PaperLib.Analysis.Complex.WolffDenjoy.ExtremalRate
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2608_18781.DiskGeometry
public import Papers.arxiv_2608_18781.HerglotzCriterion

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Topology.Covering.Homeomorph

/-!
# Koenigs Characterization and Extensions to Simply and Multiply Connected Hyperbolic Domains

Formalization of the Koenigs boundary-regularity characterization of extremal hyperbolic rates,
the linear-fractional model example, the extension to simply connected hyperbolic domains with
Riemann-map invariance, the covering-distance comparison and extension to multiply connected
hyperbolic domains at ordinary boundary points, and a concrete multiply-connected witness on the
punctured unit disk from Rahim Kargar, *Characterizations of extremal hyperbolic rates via
Herglotz measures and Koenigs linearization*, `arXiv:2608.18781` (verified under standard Lean
axioms).
-/

public section

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2608_18781

/-! ### Section 1: Koenigs Characterization on the Unit Disk -/

section KoenigsCharacterization

private lemma rotCayley_eq_cayleyDiskToUhp {τ z : ℂ} (hτ : ‖τ‖ = 1) :
    Complex.I * (τ + z) / (τ - z) = cayleyDiskToUhp (conj τ * z) := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hmul : τ * conj τ = 1 := by rw [Complex.mul_conj', hτ]; norm_num
  rw [cayleyDiskToUhp_def,
    ← show τ * (1 + conj τ * z) = τ + z by linear_combination z * hmul,
    ← show τ * (1 - conj τ * z) = τ - z by linear_combination -z * hmul]
  field_simp [hτ0]

/-- For every boundary point `τ ∈ sphere 0 1`, the rotated Cayley chart
`z ↦ i * (τ + z) / (τ - z)` is a conformal map from `ball 0 1` onto `{w : ℂ | 0 < w.im}`
sending `τ` to infinity. -/
theorem isConformalDiskToUhpAt_rotCayley {τ : ℂ} (hτ : τ ∈ sphere (0 : ℂ) 1) :
    IsConformalDiskToUhpAt (fun z : ℂ ↦ Complex.I * (τ + z) / (τ - z)) τ := by
  have hτn : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hmul : conj τ * τ = 1 := by rw [Complex.conj_mul', hτn]; norm_num
  have hmul' : τ * conj τ = 1 := by rw [mul_comm, hmul]
  have hrot_bij : BijOn (fun z : ℂ ↦ conj τ * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ h ↦ ?_, fun w hw ↦ ⟨τ * w, ?_, ?_⟩⟩
    · rw [mem_ball_zero_iff, norm_mul, RCLike.norm_conj, hτn, one_mul]
      exact mem_ball_zero_iff.mp hz
    · have h' := congrArg (τ * ·) h
      rwa [← mul_assoc, ← mul_assoc, hmul', one_mul, one_mul] at h'
    · rw [mem_ball_zero_iff, norm_mul, hτn, one_mul]; exact mem_ball_zero_iff.mp hw
    · dsimp only; rw [← mul_assoc, hmul, one_mul]
  rw [isConformalDiskToUhpAt_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hτz : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      linarith [h ▸ hτn, mem_ball_zero_iff.mp hz]
    exact (((differentiableAt_const τ).add differentiableAt_id).const_mul Complex.I |>.div
      ((differentiableAt_const τ).sub differentiableAt_id) hτz).differentiableWithinAt
  · exact (cayleyDiskToUhp_bijOn.comp hrot_bij).congr fun z _ ↦
      (rotCayley_eq_cayleyDiskToUhp hτn).symm
  · have hrot_tend : Tendsto (fun z : ℂ ↦ conj τ * z) (𝓝[ball (0 : ℂ) 1] τ) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun z : ℂ ↦ conj τ * z) := continuous_const.mul continuous_id
        simpa [hmul] using (hcont.tendsto τ).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz h1
        have hlt : ‖conj τ * z‖ < 1 := by
          rw [norm_mul, RCLike.norm_conj, hτn, one_mul]; exact mem_ball_zero_iff.mp hz
        rw [h1, norm_one] at hlt
        exact lt_irrefl 1 hlt
    exact (TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.comp hrot_tend).congr fun z ↦ by
      dsimp only [Function.comp_apply]
      rw [← cayleyDiskToUhp_def, ← rotCayley_eq_cayleyDiskToUhp hτn]

/-- The standard Cayley transform `cayleyDiskToUhp` is a conformal chart from `ball 0 1` onto
`{w : ℂ | 0 < w.im}` sending `1` to infinity. -/
theorem isConformalDiskToUhpAt_cayleyDiskToUhp :
    IsConformalDiskToUhpAt cayleyDiskToUhp 1 := by
  have hfun : (fun z : ℂ ↦ Complex.I * (1 + z) / (1 - z)) = cayleyDiskToUhp :=
    funext fun z ↦ (cayleyDiskToUhp_def z).symm
  rw [← hfun]
  exact isConformalDiskToUhpAt_rotCayley (τ := 1) (by simp)

/-- Change of conformal reference chart in the Koenigs boundary-ratio limit: if `h / φ_τ` has
non-tangential limit `L` at `τ ∈ sphere 0 1`, then for any other conformal chart `ψ_τ` from
`ball 0 1` onto `{w | 0 < w.im}` sending `τ` to infinity, there exists `a > 0` such that
`h / ψ_τ` has non-tangential limit `L / a` at `τ`. -/
theorem koenigs_boundary_ratio_change_chart {φ_τ ψ_τ h : ℂ → ℂ} {τ L : ℂ}
    (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hφ : IsConformalDiskToUhpAt φ_τ τ) (hψ : IsConformalDiskToUhpAt ψ_τ τ)
    (hlim : Complex.HasNontangentialLimit (fun z ↦ h z / φ_τ z) τ L) :
    ∃ a : ℝ, 0 < a ∧
      Complex.HasNontangentialLimit (fun z ↦ h z / ψ_τ z) τ (L / (a : ℂ)) := by
  rw [isConformalDiskToUhpAt_iff] at hφ hψ
  obtain ⟨a₁, b₁, ha₁, hφ_eq⟩ :=
    Complex.biholomorph_ball_uhp_eq_affine_cayley_of_tendsto_cobounded hτ hφ.1 hφ.2.1 hφ.2.2
  obtain ⟨a₂, b₂, ha₂, hψ_eq⟩ :=
    Complex.biholomorph_ball_uhp_eq_affine_cayley_of_tendsto_cobounded hτ hψ.1 hψ.2.1 hψ.2.2
  set a : ℝ := a₂ / a₁
  set c : ℝ := b₂ - a * b₁
  have ha : 0 < a := div_pos ha₂ ha₁
  have hrel : ∀ z ∈ ball (0 : ℂ) 1, ψ_τ z = (a : ℂ) * φ_τ z + (c : ℂ) := fun z hz ↦ by
    rw [hφ_eq z hz, hψ_eq z hz]
    simp only [a, c]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha₁.ne']
    ring
  refine ⟨a, ha, Complex.hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
  have hlim_M := Complex.hasNontangentialLimit_iff.mp hlim M hM
  have hφ_inf : Tendsto φ_τ (𝓝[Complex.stolzRegion τ M] τ) (cobounded ℂ) :=
    hφ.2.2.mono_left (nhdsWithin_mono τ (Complex.stolzRegion_subset_ball τ M))
  have hinv_zero : Tendsto (fun z ↦ (c : ℂ) / φ_τ z) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (c : ℂ))).mul (tendsto_inv₀_cobounded.comp hφ_inf)
  have hden_lim : Tendsto (fun z ↦ (a : ℂ) + (c : ℂ) / φ_τ z)
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 (a : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (a : ℂ))).add hinv_zero
  have hquot := hlim_M.div hden_lim (Complex.ofReal_ne_zero.mpr ha.ne')
  refine hquot.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have hzb : z ∈ ball (0 : ℂ) 1 := (Complex.mem_stolzRegion_iff.mp hz).1
  have hφ_ne : φ_τ z ≠ 0 := fun h0 ↦ by
    have him : 0 < (φ_τ z).im := hφ.2.1.mapsTo hzb
    simp [h0] at him
  have hden_eq : (a : ℂ) + (c : ℂ) / φ_τ z = ψ_τ z / φ_τ z := by
    rw [hrel z hzb, add_div, mul_div_cancel_right₀ _ hφ_ne]
  simp only [Pi.div_apply]
  rw [hden_eq, div_div_div_cancel_right₀ hφ_ne]

/-- **Koenigs characterization of extremal hyperbolic rates**: for a hyperbolic disk self-map `g`
with Denjoy--Wolff point `τ ∈ sphere 0 1` and multiplier `α ∈ (0, 1)`, and any holomorphic Koenigs
linearizer `h : ball 0 1 → {w | 0 < w.im}` satisfying `h (g z) = α⁻¹ * h z`, the following are
equivalent:
1. `g` has an extremal hyperbolic rate;
2. there exists a conformal chart `φ_τ` sending `τ` to infinity such that `h / φ_τ` has a finite
   nonzero non-tangential limit at `τ`;
3. for every conformal chart `φ_τ` sending `τ` to infinity, `h / φ_τ` has a finite nonzero
   non-tangential limit at `τ`. -/
theorem koenigs_criterion_tfae {g h : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α)
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_maps : MapsTo h (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im})
    (hh_eq : ∀ z ∈ ball (0 : ℂ) 1, h (g z) = (α⁻¹ : ℂ) * h z) :
    List.TFAE
      [Complex.HasExtremalHyperbolicRate g α,
       ∃ φ_τ : ℂ → ℂ, IsConformalDiskToUhpAt φ_τ τ ∧
         ∃ L : ℂ, L ≠ 0 ∧ Complex.HasNontangentialLimit (fun z ↦ h z / φ_τ z) τ L,
       ∀ φ_τ : ℂ → ℂ, IsConformalDiskToUhpAt φ_τ τ →
         ∃ L : ℂ, L ≠ 0 ∧ Complex.HasNontangentialLimit (fun z ↦ h z / φ_τ z) τ L] := by
  let φ₀ : ℂ → ℂ := fun z ↦ Complex.I * (τ + z) / (τ - z)
  have hφ₀ : IsConformalDiskToUhpAt φ₀ τ := isConformalDiskToUhpAt_rotCayley hg.mem_sphere
  have hbase : Complex.HasExtremalHyperbolicRate g α ↔
      ∃ L : ℂ, L ≠ 0 ∧ Complex.HasNontangentialLimit (fun z ↦ h z / φ₀ z) τ L := by
    rw [Complex.disk_koenigs_extremalRate_iff_nontangentialLimit hg hh_diff hh_maps hh_eq]
    simp only [Complex.hasNontangentialLimit_iff, φ₀]
  tfae_have 1 → 3 := by
    intro hext ψ_τ hψ
    obtain ⟨L, hL, hlim⟩ := hbase.mp hext
    obtain ⟨a, ha, hlim'⟩ := koenigs_boundary_ratio_change_chart hg.mem_sphere hφ₀ hψ hlim
    exact ⟨L / (a : ℂ), div_ne_zero hL (Complex.ofReal_ne_zero.mpr ha.ne'), hlim'⟩
  tfae_have 3 → 2 := fun hall ↦ ⟨φ₀, hφ₀, hall φ₀ hφ₀⟩
  tfae_have 2 → 1 := by
    rintro ⟨φ_τ, hφ, L, hL, hlim⟩
    obtain ⟨a, ha, hlim'⟩ := koenigs_boundary_ratio_change_chart hg.mem_sphere hφ hφ₀ hlim
    exact hbase.mpr ⟨L / (a : ℂ), div_ne_zero hL (Complex.ofReal_ne_zero.mpr ha.ne'), hlim'⟩
  tfae_finish

/-- Convenience equivalence form of `koenigs_criterion_tfae` for any fixed conformal reference chart
`φ_τ` sending `τ` to infinity. -/
theorem koenigs_criterion_iff {g h φ_τ : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hg : Complex.IsHyperbolicDiskMap g τ α)
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh_maps : MapsTo h (ball (0 : ℂ) 1) {w : ℂ | 0 < w.im})
    (hh_eq : ∀ z ∈ ball (0 : ℂ) 1, h (g z) = (α⁻¹ : ℂ) * h z)
    (hφ : IsConformalDiskToUhpAt φ_τ τ) :
    Complex.HasExtremalHyperbolicRate g α ↔
      ∃ L : ℂ, L ≠ 0 ∧ Complex.HasNontangentialLimit (fun z ↦ h z / φ_τ z) τ L := by
  have htfae := koenigs_criterion_tfae hg hh_diff hh_maps hh_eq
  have h13 : Complex.HasExtremalHyperbolicRate g α ↔
      ∀ ψ : ℂ → ℂ, IsConformalDiskToUhpAt ψ τ →
        ∃ L : ℂ, L ≠ 0 ∧ Complex.HasNontangentialLimit (fun z ↦ h z / ψ z) τ L :=
    htfae.out 1 3
  have h21 : (∃ ψ : ℂ → ℂ, IsConformalDiskToUhpAt ψ τ ∧
        ∃ L : ℂ, L ≠ 0 ∧ Complex.HasNontangentialLimit (fun z ↦ h z / ψ z) τ L) ↔
      Complex.HasExtremalHyperbolicRate g α :=
    htfae.out 2 1
  exact ⟨fun hext ↦ h13.mp hext φ_τ hφ, fun hex ↦ h21.mp ⟨φ_τ, hφ, hex⟩⟩

end KoenigsCharacterization

/-! ### Section 2: Linear Fractional Koenigs Model -/

section LinearFractionalModel

/-- The standard Cayley transform `cayleyDiskToUhp` solves the Koenigs functional equation for
`sharpnessAutomorph α` with factor `α⁻¹`. -/
theorem cayleyDiskToUhp_comp_sharpnessAutomorph {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cayleyDiskToUhp (sharpnessAutomorph α z) = (α⁻¹ : ℂ) * cayleyDiskToUhp z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    linarith [h ▸ (norm_one : ‖(1 : ℂ)‖ = 1), mem_ball_zero_iff.mp hz]
  have hden : ((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have heq : ‖((1 - α : ℝ) : ℂ) * z‖ = ‖((1 + α : ℝ) : ℂ)‖ := by
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hα.2.le),
      Real.norm_of_nonneg (by linarith [hα.1])] at heq
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [hα.1, hα.2, norm_nonneg z]
  set d : ℂ := ((1 - α : ℝ) : ℂ) * z + ((1 + α : ℝ) : ℂ)
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.1.ne'
  have hplus : (1 : ℂ) + sharpnessAutomorph α z = 2 * (1 + z) / d := by
    rw [sharpnessAutomorph_def, one_add_div hden]
    congr 1
    dsimp only [d]
    push_cast
    ring
  have hminus : (1 : ℂ) - sharpnessAutomorph α z = 2 * (α : ℂ) * (1 - z) / d := by
    rw [sharpnessAutomorph_def, one_sub_div hden]
    congr 1
    dsimp only [d]
    push_cast
    ring
  rw [cayleyDiskToUhp_def, cayleyDiskToUhp_def, hplus, hminus, mul_div_assoc,
    div_div_div_cancel_right₀ hden]
  field_simp [h1z, hαc]

/-- Conjugation of `sharpnessAutomorph α` by the Cayley transform is the dilation `w ↦ α⁻¹ * w`
on the upper half-plane. -/
theorem sharpnessAutomorph_uhp_conj {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : 0 < w.im) :
    cayleyDiskToUhp (sharpnessAutomorph α (cayleyUhpToDisk w)) = (α⁻¹ : ℂ) * w := by
  rw [cayleyDiskToUhp_comp_sharpnessAutomorph hα (cayleyUhpToDisk_mapsTo hw),
    cayleyDiskToUhp_cayleyUhpToDisk hw]

/-- Explicit iterate formula for `sharpnessAutomorph α` via the Cayley transform. -/
theorem sharpnessAutomorph_iterate_eq_cayley {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (sharpnessAutomorph α)^[n] z = cayleyUhpToDisk ((α⁻¹ : ℂ) ^ n * cayleyDiskToUhp z) := by
  induction n with
  | zero => simp [cayleyUhpToDisk_cayleyDiskToUhp hz]
  | succ n ih =>
    have hw_im : 0 < ((α⁻¹ : ℂ) ^ n * cayleyDiskToUhp z).im := by
      have hpow : (α⁻¹ : ℂ) ^ n = (((α⁻¹) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow, Complex.im_ofReal_mul]
      exact mul_pos (pow_pos (inv_pos.mpr hα.1) n) (cayleyDiskToUhp_mapsTo hz)
    have hstep_mem : sharpnessAutomorph α ((sharpnessAutomorph α)^[n] z) ∈ ball (0 : ℂ) 1 :=
      (bijOn_sharpnessAutomorph hα).mapsTo ((bijOn_sharpnessAutomorph hα).mapsTo.iterate n hz)
    rw [Function.iterate_succ_apply', ← cayleyUhpToDisk_cayleyDiskToUhp hstep_mem, ih,
      sharpnessAutomorph_uhp_conj hα hw_im]
    congr 1
    rw [pow_succ']
    ring

/-- The Koenigs boundary ratio `cayleyDiskToUhp z / cayleyDiskToUhp z` has non-tangential limit
`1` at `1`. -/
theorem sharpnessAutomorph_koenigs_ratio_limit :
    Complex.HasNontangentialLimit (fun z ↦ cayleyDiskToUhp z / cayleyDiskToUhp z) 1 1 := by
  rw [Complex.hasNontangentialLimit_iff]
  intro M _
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have him : 0 < (cayleyDiskToUhp z).im :=
    cayleyDiskToUhp_mapsTo (Complex.mem_stolzRegion_iff.mp hz).1
  have hne : cayleyDiskToUhp z ≠ 0 := fun h0 ↦ by simp [h0] at him
  exact (div_self hne).symm

/-- For any conformal chart `ψ_τ : ball 0 1 → {w | 0 < w.im}` sending `1` to infinity, the
Koenigs ratio `cayleyDiskToUhp / ψ_τ` has a finite positive real non-tangential limit `a⁻¹`
at `1`. -/
theorem sharpnessAutomorph_koenigs_ratio_limit_any_chart {ψ_τ : ℂ → ℂ}
    (hψ : IsConformalDiskToUhpAt ψ_τ 1) :
    ∃ a : ℝ, 0 < a ∧
      Complex.HasNontangentialLimit (fun z ↦ cayleyDiskToUhp z / ψ_τ z) 1 ((a⁻¹ : ℝ) : ℂ) := by
  obtain ⟨a, ha, hlim⟩ := koenigs_boundary_ratio_change_chart (by simp)
    isConformalDiskToUhpAt_cayleyDiskToUhp hψ sharpnessAutomorph_koenigs_ratio_limit
  exact ⟨a, ha, by simpa [one_div, Complex.ofReal_inv] using hlim⟩

/-- Every hyperbolic linear-fractional automorphism `sharpnessAutomorph α` (`α ∈ Ioo 0 1`) has
an extremal hyperbolic rate, witnessed via the Koenigs characterization. -/
theorem sharpnessAutomorph_hasExtremalHyperbolicRate {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Complex.HasExtremalHyperbolicRate (sharpnessAutomorph α) α :=
  (koenigs_criterion_iff (isHyperbolicDiskMap_sharpnessAutomorph hα)
    cayleyDiskToUhp_differentiableOn cayleyDiskToUhp_mapsTo
    (fun _ hz ↦ cayleyDiskToUhp_comp_sharpnessAutomorph hα hz)
    isConformalDiskToUhpAt_cayleyDiskToUhp).mpr
    ⟨1, one_ne_zero, sharpnessAutomorph_koenigs_ratio_limit⟩

end LinearFractionalModel

/-! ### Section 3: Simply Connected Hyperbolic Domains -/

section SimplyConnectedDomains

/-- Any open planar set biholomorphic to `ball (0 : ℂ) 1` is a hyperbolic domain. -/
theorem isHyperbolicDomain_of_biholomorph_ball {Ω : Set ℂ} {ψ : ℂ → ℂ}
    (hΩ_open : IsOpen Ω) (hψ_diff : DifferentiableOn ℂ ψ Ω)
    (hψ_bij : BijOn ψ Ω (ball (0 : ℂ) 1)) :
    Complex.IsHyperbolicDomain Ω := by
  let ψInv : ℂ → ℂ := Function.invFunOn ψ Ω
  have hψInv_diff : DifferentiableOn ℂ ψInv (ball (0 : ℂ) 1) := by
    have h := hψ_diff.invFunOn hΩ_open hψ_bij.injOn
    rwa [hψ_bij.image_eq] at h
  have hψInv_maps : MapsTo ψInv (ball (0 : ℂ) 1) Ω := fun _ hw ↦
    Function.invFunOn_mem (show _ ∈ ψ '' Ω from hψ_bij.image_eq.symm ▸ hw)
  have hψInv_img : ψInv '' ball (0 : ℂ) 1 = Ω := by
    refine Subset.antisymm hψInv_maps.image_subset fun z hz ↦ ?_
    exact ⟨ψ z, hψ_bij.mapsTo hz, hψ_bij.injOn.leftInvOn_invFunOn hz⟩
  have hΩ_conn : IsConnected Ω := by
    rw [← hψInv_img]
    exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image ψInv
      hψInv_diff.continuousOn
  let e : ball (0 : ℂ) 1 ≃ₜ Ω :=
    { toFun := fun w ↦ ⟨ψInv w.1, hψInv_maps w.2⟩
      invFun := fun z ↦ ⟨ψ z.1, hψ_bij.mapsTo z.2⟩
      left_inv := fun w ↦
        Subtype.ext (Function.invFunOn_eq (show w.1 ∈ ψ '' Ω from hψ_bij.image_eq.symm ▸ w.2))
      right_inv := fun z ↦ Subtype.ext (hψ_bij.injOn.leftInvOn_invFunOn z.2)
      continuous_toFun := Continuous.subtype_mk
        (hψInv_diff.continuousOn.comp_continuous continuous_subtype_val (·.2)) _
      continuous_invFun := Continuous.subtype_mk
        (hψ_diff.continuousOn.comp_continuous continuous_subtype_val (·.2)) _ }
  exact ⟨hΩ_open, hΩ_conn, ψInv, hψInv_maps, hψInv_diff, e.isCoveringMap⟩

/-- **Simply connected hyperbolic-domain characterization of extremal hyperbolic rate**: under
conjugation by a Riemann map `ψ : Ω → ball 0 1`, extremal hyperbolic rate on `Ω`, uniform
basepoint/initial-point extremal rate on `Ω`, extremal hyperbolic rate of the conjugated disk
map `gtilde`, and logarithmic integrability of the Herglotz measure of `gtilde` are equivalent. -/
theorem simply_connected_extremal_rate_tfae {Ω : Set ℂ} {ψ g gtilde : ℂ → ℂ}
    {τ : ℂ} {α b : ℝ} {σ : Measure Circle}
    (hΩ : Complex.IsHyperbolicDomain Ω)
    (hψ_diff : DifferentiableOn ℂ ψ Ω) (hψ_bij : BijOn ψ Ω (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g Ω) (hg_maps : MapsTo g Ω Ω)
    (hconj : ∀ z ∈ Ω, ψ (g z) = gtilde (ψ z))
    (hgtilde : Complex.IsHyperbolicDiskMap gtilde τ α)
    (hrep : HasDiskHerglotzRep gtilde τ α b σ) :
    List.TFAE
      [Complex.HasExtremalHyperbolicRateOn Ω g α,
       ∀ z ∈ Ω, ∀ w ∈ Ω, ∃ C : ℝ, ∀ n : ℕ,
         |(Complex.domainHyperbolicDist Ω (g^[n] z) w).toReal - n * Real.log (1 / α)| ≤ C,
       Complex.HasExtremalHyperbolicRate gtilde α,
       Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ‖)) σ] := by
  tfae_have 1 ↔ 2 := Complex.hasExtremalHyperbolicRateOn_iff_forall hΩ hg_diff hg_maps
  tfae_have 1 ↔ 3 := by
    rw [Complex.hasExtremalHyperbolicRate_iff]
    exact Complex.hasExtremalHyperbolicRateOn_iff_of_biholomorph hΩ
      Complex.isHyperbolicDomain_ball_zero_one hψ_diff hψ_bij hg_maps hconj
  tfae_have 3 ↔ 4 := herglotz_criterion_of_rep hgtilde hrep
  tfae_finish

/-- **Riemann-mapping invariance**: if two Riemann mappings `ψ₁, ψ₂ : Ω → ball 0 1` conjugate `g`
to hyperbolic disk self-maps `g₁` (multiplier `α₁`) and `g₂` (multiplier `α₂`), then `α₁ = α₂`,
extremal hyperbolic rates coincide, and logarithmic integrability of their Herglotz measures is
equivalent. -/
theorem simply_connected_multiplier_eq_of_biholomorph {Ω : Set ℂ}
    {ψ₁ ψ₂ g g₁ g₂ : ℂ → ℂ} {τ₁ τ₂ : ℂ} {α₁ α₂ : ℝ}
    (hΩ : Complex.IsHyperbolicDomain Ω)
    (hψ₁_diff : DifferentiableOn ℂ ψ₁ Ω) (hψ₁_bij : BijOn ψ₁ Ω (ball (0 : ℂ) 1))
    (hψ₂_diff : DifferentiableOn ℂ ψ₂ Ω) (hψ₂_bij : BijOn ψ₂ Ω (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g Ω Ω)
    (hconj₁ : ∀ z ∈ Ω, ψ₁ (g z) = g₁ (ψ₁ z))
    (hconj₂ : ∀ z ∈ Ω, ψ₂ (g z) = g₂ (ψ₂ z))
    (hg₁ : Complex.IsHyperbolicDiskMap g₁ τ₁ α₁)
    (hg₂ : Complex.IsHyperbolicDiskMap g₂ τ₂ α₂) :
    α₁ = α₂ ∧
      (Complex.HasExtremalHyperbolicRate g₁ α₁ ↔ Complex.HasExtremalHyperbolicRate g₂ α₂) ∧
      ∀ {b₁ b₂ : ℝ} {σ₁ σ₂ : Measure Circle},
        HasDiskHerglotzRep g₁ τ₁ α₁ b₁ σ₁ →
        HasDiskHerglotzRep g₂ τ₂ α₂ b₂ σ₂ →
        (Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ₁‖)) σ₁ ↔
          Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ₂‖)) σ₂) := by
  obtain ⟨z₀, hz₀⟩ := hΩ.nonempty
  have hit₁ : ∀ n : ℕ, ψ₁ (g^[n] z₀) = g₁^[n] (ψ₁ z₀) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hconj₁ _ (hg_maps.iterate n hz₀), ih]
  have hit₂ : ∀ n : ℕ, ψ₂ (g^[n] z₀) = g₂^[n] (ψ₂ z₀) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hconj₂ _ (hg_maps.iterate n hz₀), ih]
  have hdist_eq : ∀ n : ℕ,
      diskHyperbolicDist (g₁^[n] (ψ₁ z₀)) (ψ₁ z₀) =
        diskHyperbolicDist (g₂^[n] (ψ₂ z₀)) (ψ₂ z₀) := fun n ↦ by
    rw [diskHyperbolicDist_eq_domainHyperbolicDist_toReal
        (hg₁.mapsTo.iterate n (hψ₁_bij.mapsTo hz₀)) (hψ₁_bij.mapsTo hz₀),
      diskHyperbolicDist_eq_domainHyperbolicDist_toReal
        (hg₂.mapsTo.iterate n (hψ₂_bij.mapsTo hz₀)) (hψ₂_bij.mapsTo hz₀),
      ← hit₁ n, ← hit₂ n,
      Complex.domainHyperbolicDist_eq_of_biholomorph hΩ Complex.isHyperbolicDomain_ball_zero_one
        hψ₁_diff hψ₁_bij (hg_maps.iterate n hz₀) hz₀,
      Complex.domainHyperbolicDist_eq_of_biholomorph hΩ Complex.isHyperbolicDomain_ball_zero_one
        hψ₂_diff hψ₂_bij (hg_maps.iterate n hz₀) hz₀]
  have ht₁ := tendsto_diskHyperbolicDist_div_nat hg₁ (hψ₁_bij.mapsTo hz₀) (hψ₁_bij.mapsTo hz₀)
  have ht₂ := tendsto_diskHyperbolicDist_div_nat hg₂ (hψ₂_bij.mapsTo hz₀) (hψ₂_bij.mapsTo hz₀)
  simp_rw [hdist_eq] at ht₁
  have hlog : Real.log (1 / α₁) = Real.log (1 / α₂) := tendsto_nhds_unique ht₁ ht₂
  have hinv_eq : 1 / α₁ = 1 / α₂ :=
    Real.log_injOn_pos (one_div_pos.mpr hg₁.alpha_pos) (one_div_pos.mpr hg₂.alpha_pos) hlog
  have hα : α₁ = α₂ := by
    have := congrArg Inv.inv hinv_eq
    simpa only [one_div, inv_inv] using this
  have hext : Complex.HasExtremalHyperbolicRate g₁ α₁ ↔
      Complex.HasExtremalHyperbolicRate g₂ α₂ := by
    rw [← hα, Complex.hasExtremalHyperbolicRate_iff, Complex.hasExtremalHyperbolicRate_iff]
    exact (Complex.hasExtremalHyperbolicRateOn_iff_of_biholomorph hΩ
      Complex.isHyperbolicDomain_ball_zero_one hψ₁_diff hψ₁_bij hg_maps hconj₁).symm.trans
      (Complex.hasExtremalHyperbolicRateOn_iff_of_biholomorph hΩ
        Complex.isHyperbolicDomain_ball_zero_one hψ₂_diff hψ₂_bij hg_maps hconj₂)
  refine ⟨hα, hext, fun hrep₁ hrep₂ ↦ ?_⟩
  exact (herglotz_criterion_of_rep hg₁ hrep₁).symm.trans
    (hext.trans (herglotz_criterion_of_rep hg₂ hrep₂))

end SimplyConnectedDomains

/-! ### Section 4: Multiply Connected Hyperbolic Domains -/

section MultiplyConnectedDomains

/-- **Covering-distance comparison at ordinary boundary points**: along any sequence
`z n ∈ ball 0 1` converging to an ordinary point `τ ∈ sphere 0 1 \ deckLimitSet`, the hyperbolic
distance on `Ω` between `p (z n)` and `p w` differs from `diskHyperbolicDist (z n) w` by at most
a uniform additive constant for all sufficiently large `n`. -/
theorem covering_distance_comparison {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {z₀ : ball (0 : ℂ) 1} {τ w : ℂ}
    (hτ_sphere : τ ∈ sphere (0 : ℂ) 1)
    (hτ_ord : τ ∉ Complex.deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀)
    (hw : w ∈ ball (0 : ℂ) 1)
    {z : ℕ → ℂ} (hz_mem : ∀ n : ℕ, z n ∈ ball (0 : ℂ) 1)
    (hz_tend : Tendsto z atTop (𝓝 τ)) :
    ∃ C > 0, ∀ᶠ n in atTop,
      |(Complex.domainHyperbolicDist Ω (p (z n)) (p w)).toReal -
        diskHyperbolicDist (z n) w| ≤ C := by
  simpa only [diskHyperbolicDist_def] using
    Complex.abs_domainHyperbolicDist_sub_hyperbolicDist_le_of_notMem_deckLimitSet hΩ hp_diff
      hp_cov hτ_sphere hτ_ord ⟨w, hw⟩ (z := fun n ↦ ⟨z n, hz_mem n⟩) hz_tend

/-- **Multiply connected extremal-rate transfer**: if `g` lifts along a holomorphic universal
covering `p : ball 0 1 → Ω` to a hyperbolic disk self-map `gtilde` whose Denjoy--Wolff point `τ`
is an ordinary point (`τ ∉ deckLimitSet`), then `g` has an extremal hyperbolic rate on `Ω` if and
only if `gtilde` has an extremal hyperbolic rate on `ball 0 1`. -/
theorem multiply_connected_extremal_rate_iff {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    {p g gtilde : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (hg_diff : DifferentiableOn ℂ g Ω) (hg_maps : MapsTo g Ω Ω)
    (hlift : ∀ z ∈ ball (0 : ℂ) 1, p (gtilde z) = g (p z))
    {z₀ : ball (0 : ℂ) 1} {τ : ℂ} {α : ℝ}
    (hgtilde : Complex.IsHyperbolicDiskMap gtilde τ α)
    (hτ_ord : τ ∉ Complex.deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀) :
    Complex.HasExtremalHyperbolicRateOn Ω g α ↔ Complex.HasExtremalHyperbolicRate gtilde α := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hit : ∀ n : ℕ, p (gtilde^[n] 0) = g^[n] (p 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hlift _ (hgtilde.mapsTo.iterate n h0), ih]
  obtain ⟨C₀, hC₀_pos, hcomp⟩ := covering_distance_comparison hΩ hp_diff hp_cov
    hgtilde.mem_sphere hτ_ord h0 (fun n ↦ hgtilde.mapsTo.iterate n h0)
    (hgtilde.tendsto_iterate h0)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcomp
  constructor
  · intro hext
    obtain ⟨C₁, hC₁⟩ :=
      (Complex.hasExtremalHyperbolicRateOn_iff_forall hΩ hg_diff hg_maps).mp hext
        (p 0) (hmaps h0) (p 0) (hmaps h0)
    refine (hasExtremalHyperbolicRate_iff_eventually hgtilde.differentiableOn hgtilde.mapsTo
      h0 h0).mpr ⟨max (C₀ + C₁) 1, lt_of_lt_of_le one_pos (le_max_right _ _), N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [hit n] at h1
    have h2 := hC₁ n
    have htri : |diskHyperbolicDist (gtilde^[n] 0) 0 - n * Real.log (1 / α)| ≤ C₀ + C₁ := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    exact htri.trans (le_max_left _ _)
  · intro hext
    obtain ⟨C₁, hC₁⟩ :=
      (hasExtremalHyperbolicRate_iff_forall hgtilde.differentiableOn hgtilde.mapsTo).mp hext
        0 h0 0 h0
    let a : ℕ → ℝ := fun n ↦
      |(Complex.domainHyperbolicDist Ω (g^[n] (p 0)) (p 0)).toReal - n * Real.log (1 / α)|
    let M_fin : ℝ := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ a
    rw [Complex.hasExtremalHyperbolicRateOn_iff]
    refine ⟨p 0, hmaps h0, p 0, hmaps h0, max (C₀ + C₁) M_fin, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [hit n] at h1
      have h2 := hC₁ n
      have htri : |(Complex.domainHyperbolicDist Ω (g^[n] (p 0)) (p 0)).toReal -
          n * Real.log (1 / α)| ≤ C₀ + C₁ := by
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      exact htri.trans (le_max_left _ _)
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- **Multiply connected hyperbolic-domain characterization of extremal hyperbolic rate**: under
a holomorphic universal covering `p : ball 0 1 → Ω` and a hyperbolic lift `gtilde` whose
Denjoy--Wolff point `τ` lies outside the deck limit set, extremality on `Ω`, extremality of
`gtilde` on `ball 0 1`, and logarithmic integrability of the Herglotz measure of `gtilde` are
equivalent. -/
theorem multiply_connected_extremal_rate_tfae {Ω : Set ℂ} (hΩ : Complex.IsHyperbolicDomain Ω)
    {p g gtilde : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (hg_diff : DifferentiableOn ℂ g Ω) (hg_maps : MapsTo g Ω Ω)
    (hlift : ∀ z ∈ ball (0 : ℂ) 1, p (gtilde z) = g (p z))
    {z₀ : ball (0 : ℂ) 1} {τ : ℂ} {α b : ℝ} {σ : Measure Circle}
    (hgtilde : Complex.IsHyperbolicDiskMap gtilde τ α)
    (hτ_ord : τ ∉ Complex.deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀)
    (hrep : HasDiskHerglotzRep gtilde τ α b σ) :
    List.TFAE
      [Complex.HasExtremalHyperbolicRateOn Ω g α,
       Complex.HasExtremalHyperbolicRate gtilde α,
       Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - τ‖)) σ] := by
  tfae_have 1 ↔ 2 := multiply_connected_extremal_rate_iff hΩ hp_diff hp_cov hg_diff hg_maps
    hlift hgtilde hτ_ord
  tfae_have 2 ↔ 3 := herglotz_criterion_of_rep hgtilde hrep
  tfae_finish

end MultiplyConnectedDomains

/-! ### Section 5: Multiply-Connected Punctured-Disk Infrastructure and Witness -/

section PuncturedDiskWitness

private lemma ballToLhp_re {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (-(1 + z) / (1 - z)).re < 0 := by
  have h1 : -(1 + z) / (1 - z) = Complex.I * cayleyDiskToUhp z := by
    rw [cayleyDiskToUhp_def, ← mul_div_assoc, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have him : 0 < (cayleyDiskToUhp z).im := cayleyDiskToUhp_mapsTo hz
  rw [h1, Complex.I_mul_re]
  linarith

private lemma lhpToBall_den_ne_zero {u : ℂ} (hu : u.re < 0) : u - 1 ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp at hre
  linarith

private lemma lhpToBall_mapsTo {u : ℂ} (hu : u.re < 0) :
    (u + 1) / (u - 1) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (lhpToBall_den_ne_zero hu)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  linarith

private lemma lhpToBall_ballToLhp {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((-(1 + z) / (1 - z)) + 1) / ((-(1 + z) / (1 - z)) - 1) = z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    linarith [h ▸ (norm_one : ‖(1 : ℂ)‖ = 1), mem_ball_zero_iff.mp hz]
  have hden := lhpToBall_den_ne_zero (ballToLhp_re hz)
  rw [div_eq_iff hden]
  field_simp [h1z]
  ring

private lemma ballToLhp_lhpToBall {u : ℂ} (hu : u.re < 0) :
    -(1 + (u + 1) / (u - 1)) / (1 - (u + 1) / (u - 1)) = u := by
  have hu1 := lhpToBall_den_ne_zero hu
  have hden : 1 - (u + 1) / (u - 1) ≠ 0 := by
    rw [show 1 - (u + 1) / (u - 1) = (-2 : ℂ) / (u - 1) by field_simp [hu1]; ring]
    exact div_ne_zero (neg_ne_zero.mpr two_ne_zero) hu1
  rw [div_eq_iff hden]
  field_simp [hu1]
  ring

/-- The punctured open unit disk `ball (0 : ℂ) 1 \ {0}`. -/
noncomputable def puncturedUnitDisk : Set ℂ :=
  ball (0 : ℂ) 1 \ {0}

/-- Defining formula for `puncturedUnitDisk`. -/
theorem puncturedUnitDisk_def : puncturedUnitDisk = ball (0 : ℂ) 1 \ {0} := by rfl

/-- Membership characterization for `puncturedUnitDisk`. -/
@[simp, grind =]
theorem mem_puncturedUnitDisk_iff {w : ℂ} :
    w ∈ puncturedUnitDisk ↔ ‖w‖ < 1 ∧ w ≠ 0 := by
  rw [puncturedUnitDisk_def, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]

/-- `puncturedUnitDisk` is open in `ℂ`. -/
theorem isOpen_puncturedUnitDisk : IsOpen puncturedUnitDisk :=
  isOpen_ball.sdiff isClosed_singleton

/-- Standard holomorphic universal covering map `z ↦ exp (-(1 + z) / (1 - z))` from `ball 0 1`
onto `puncturedUnitDisk`. -/
noncomputable def puncturedDiskCover (z : ℂ) : ℂ :=
  Complex.exp (-(1 + z) / (1 - z))

/-- Defining formula for `puncturedDiskCover`. -/
theorem puncturedDiskCover_def (z : ℂ) :
    puncturedDiskCover z = Complex.exp (-(1 + z) / (1 - z)) := by rfl

/-- `puncturedDiskCover` maps `ball (0 : ℂ) 1` into `puncturedUnitDisk`. -/
theorem puncturedDiskCover_mapsTo :
    MapsTo puncturedDiskCover (ball (0 : ℂ) 1) puncturedUnitDisk := fun z hz ↦ by
  rw [mem_puncturedUnitDisk_iff, puncturedDiskCover_def, Complex.norm_exp]
  exact ⟨Real.exp_lt_one_iff.mpr (ballToLhp_re hz), Complex.exp_ne_zero _⟩

/-- `puncturedDiskCover` is holomorphic on `ball (0 : ℂ) 1`. -/
theorem puncturedDiskCover_differentiableOn :
    DifferentiableOn ℂ puncturedDiskCover (ball (0 : ℂ) 1) := fun z hz ↦ by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    linarith [h ▸ (norm_one : ‖(1 : ℂ)‖ = 1), mem_ball_zero_iff.mp hz]
  have harg : DifferentiableAt ℂ (fun ζ : ℂ ↦ -(1 + ζ) / (1 - ζ)) z :=
    (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).neg).div
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1z
  exact (Complex.differentiable_exp.differentiableAt.comp z harg).differentiableWithinAt

/-- `puncturedDiskCover` is a covering map from `ball (0 : ℂ) 1` onto `puncturedUnitDisk`. -/
theorem puncturedDiskCover_isCoveringMap :
    IsCoveringMap
      (puncturedDiskCover_mapsTo.restrict puncturedDiskCover (ball (0 : ℂ) 1)
        puncturedUnitDisk) := by
  have hsub : puncturedUnitDisk ⊆ ({0}ᶜ : Set ℂ) := fun _ hw ↦ hw.2
  have hcov_exp : IsCoveringMap (puncturedUnitDisk.restrictPreimage Complex.exp) :=
    (Complex.isCoveringMapOn_exp.mono hsub).isCoveringMap_restrictPreimage
  have hpre_iff : ∀ u : ℂ, u ∈ Complex.exp ⁻¹' puncturedUnitDisk ↔ u.re < 0 := fun u ↦ by
    simp only [mem_preimage, mem_puncturedUnitDisk_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Complex.exp_ne_zero u⟩⟩
  have hball_cont : ContinuousOn (fun z : ℂ ↦ -(1 + z) / (1 - z)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        linarith [h ▸ (norm_one : ‖(1 : ℂ)‖ = 1), mem_ball_zero_iff.mp hz]
      exact ((((continuousAt_const.add continuousAt_id).neg).div
        (continuousAt_const.sub continuousAt_id) h1z)).continuousWithinAt
  have hlhp_cont : ContinuousOn (fun u : ℂ ↦ (u + 1) / (u - 1))
      (Complex.exp ⁻¹' puncturedUnitDisk) := fun u hu ↦
    ((continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (lhpToBall_den_ne_zero ((hpre_iff u).mp hu))).continuousWithinAt
  let e : ball (0 : ℂ) 1 ≃ₜ (Complex.exp ⁻¹' puncturedUnitDisk : Set ℂ) :=
    { toFun := fun z ↦ ⟨-(1 + z.1) / (1 - z.1), (hpre_iff _).mpr (ballToLhp_re z.2)⟩
      invFun := fun u ↦ ⟨(u.1 + 1) / (u.1 - 1), lhpToBall_mapsTo ((hpre_iff u.1).mp u.2)⟩
      left_inv := fun z ↦ Subtype.ext (lhpToBall_ballToLhp z.2)
      right_inv := fun u ↦ Subtype.ext (ballToLhp_lhpToBall ((hpre_iff u.1).mp u.2))
      continuous_toFun := Continuous.subtype_mk
        (hball_cont.comp_continuous continuous_subtype_val (·.2)) _
      continuous_invFun := Continuous.subtype_mk
        (hlhp_cont.comp_continuous continuous_subtype_val (·.2)) _ }
  exact hcov_exp.comp_homeomorph e

/-- `puncturedUnitDisk` is connected. -/
theorem isConnected_puncturedUnitDisk : IsConnected puncturedUnitDisk := by
  have himg : puncturedDiskCover '' ball (0 : ℂ) 1 = puncturedUnitDisk := by
    refine Subset.antisymm puncturedDiskCover_mapsTo.image_subset fun w hw ↦ ?_
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw.2
    have hlog_re : (Complex.log w).re < 0 := by
      rw [Complex.log_re]
      exact Real.log_neg hw_pos (mem_ball_zero_iff.mp hw.1)
    refine ⟨(Complex.log w + 1) / (Complex.log w - 1), lhpToBall_mapsTo hlog_re, ?_⟩
    rw [puncturedDiskCover_def, ballToLhp_lhpToBall hlog_re, Complex.exp_log hw.2]
  rw [← himg]
  exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _
    puncturedDiskCover_differentiableOn.continuousOn

/-- The punctured unit disk `puncturedUnitDisk` is a hyperbolic domain. -/
theorem isHyperbolicDomain_puncturedUnitDisk : Complex.IsHyperbolicDomain puncturedUnitDisk :=
  ⟨isOpen_puncturedUnitDisk, isConnected_puncturedUnitDisk, puncturedDiskCover,
    puncturedDiskCover_mapsTo, puncturedDiskCover_differentiableOn,
    puncturedDiskCover_isCoveringMap⟩

/-- Explicit deck transformation of `puncturedDiskCover` corresponding to the vertical translation
`u ↦ u + 2π i k` on the left half-plane. -/
noncomputable def puncturedDiskDeckShift (k : ℤ) (z : ℂ) : ℂ :=
  ((-(1 + z) / (1 - z) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) + 1) /
    ((-(1 + z) / (1 - z) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) - 1)

/-- Defining formula for `puncturedDiskDeckShift`. -/
theorem puncturedDiskDeckShift_def (k : ℤ) (z : ℂ) :
    puncturedDiskDeckShift k z =
      ((-(1 + z) / (1 - z) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) + 1) /
        ((-(1 + z) / (1 - z) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) - 1) := by rfl

private lemma puncturedDiskDeckShift_mapsTo (k : ℤ) :
    MapsTo (puncturedDiskDeckShift k) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [puncturedDiskDeckShift_def]
  refine lhpToBall_mapsTo ?_
  simpa [Complex.add_re, Complex.mul_re] using ballToLhp_re hz

private lemma puncturedDiskDeckShift_continuousOn (k : ℤ) :
    ContinuousOn (puncturedDiskDeckShift k) (ball (0 : ℂ) 1) := fun z hz ↦ by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    linarith [h ▸ (norm_one : ‖(1 : ℂ)‖ = 1), mem_ball_zero_iff.mp hz]
  have hu : (-(1 + z) / (1 - z) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I).re < 0 := by
    simpa [Complex.add_re, Complex.mul_re] using ballToLhp_re hz
  have harg : ContinuousAt (fun ζ : ℂ ↦
      -(1 + ζ) / (1 - ζ) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) z :=
    (((continuousAt_const.add continuousAt_id).neg).div
      (continuousAt_const.sub continuousAt_id) h1z).add continuousAt_const
  exact ((harg.add continuousAt_const).div (harg.sub continuousAt_const)
    (lhpToBall_den_ne_zero hu)).continuousWithinAt

private lemma puncturedDiskDeckShift_inv (k : ℤ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    puncturedDiskDeckShift (-k) (puncturedDiskDeckShift k z) = z := by
  have hu : (-(1 + z) / (1 - z) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I).re < 0 := by
    simpa [Complex.add_re, Complex.mul_re] using ballToLhp_re hz
  rw [puncturedDiskDeckShift_def (-k), puncturedDiskDeckShift_def k, ballToLhp_lhpToBall hu]
  have hcancel :
      -(1 + z) / (1 - z) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I +
          ((2 * Real.pi * (-k : ℤ) : ℝ) : ℂ) * Complex.I =
        -(1 + z) / (1 - z) := by
    push_cast
    ring
  rw [hcancel, lhpToBall_ballToLhp hz]

private lemma puncturedDiskCover_comp_deckShift (k : ℤ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    puncturedDiskCover (puncturedDiskDeckShift k z) = puncturedDiskCover z := by
  have hu : (-(1 + z) / (1 - z) + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I).re < 0 := by
    simpa [Complex.add_re, Complex.mul_re] using ballToLhp_re hz
  rw [puncturedDiskCover_def, puncturedDiskDeckShift_def, ballToLhp_lhpToBall hu,
    Complex.exp_add, show ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, ← puncturedDiskCover_def]

/-- `puncturedDiskCover` has a nontrivial deck transformation sending `0` to
`i * π / (-1 + i * π)`, confirming that `puncturedUnitDisk` is multiply connected. -/
theorem puncturedDiskCover_exists_nontrivial_deck :
    ∃ γ : deck (puncturedDiskCover_mapsTo.restrict puncturedDiskCover (ball (0 : ℂ) 1)
        puncturedUnitDisk),
      γ ≠ 1 ∧
      ((γ • (⟨0, mem_ball_self one_pos⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) =
        (Complex.I * Real.pi) / (-1 + Complex.I * Real.pi) := by
  let h1 : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := fun z ↦ ⟨puncturedDiskDeckShift 1 z.1, puncturedDiskDeckShift_mapsTo 1 z.2⟩
      invFun := fun z ↦ ⟨puncturedDiskDeckShift (-1) z.1, puncturedDiskDeckShift_mapsTo (-1) z.2⟩
      left_inv := fun z ↦ Subtype.ext (puncturedDiskDeckShift_inv 1 z.2)
      right_inv := fun z ↦ Subtype.ext <| by
        simpa using puncturedDiskDeckShift_inv (-1) z.2
      continuous_toFun := Continuous.subtype_mk
        ((puncturedDiskDeckShift_continuousOn 1).comp_continuous continuous_subtype_val (·.2)) _
      continuous_invFun := Continuous.subtype_mk
        ((puncturedDiskDeckShift_continuousOn (-1)).comp_continuous continuous_subtype_val (·.2))
        _ }
  let γ : deck (puncturedDiskCover_mapsTo.restrict puncturedDiskCover (ball (0 : ℂ) 1)
      puncturedUnitDisk) :=
    ⟨h1, deck.mem_iff.mpr <| by
      ext z
      exact puncturedDiskCover_comp_deckShift 1 z.2⟩
  have hval : ((γ • (⟨0, mem_ball_self one_pos⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) =
      (Complex.I * Real.pi) / (-1 + Complex.I * Real.pi) := by
    change puncturedDiskDeckShift 1 0 = _
    rw [puncturedDiskDeckShift_def]
    have hsimp : -((1 : ℂ) + 0) / (1 - 0) + ((2 * Real.pi * (1 : ℤ) : ℝ) : ℂ) * Complex.I =
        -1 + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsimp]
    have hden1 : (-1 : ℂ) + Complex.I * Real.pi ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre
    have hden2 : (-1 : ℂ) + 2 * Real.pi * Complex.I - 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre
      norm_num at hre
    rw [div_eq_div_iff hden2 hden1]
    ring
  have hne : γ ≠ 1 := by
    intro h1eq
    have h0eq :
        ((γ • (⟨0, mem_ball_self one_pos⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) = 0 := by
      rw [h1eq, one_smul]
    rw [hval] at h0eq
    have hden1 : (-1 : ℂ) + Complex.I * Real.pi ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre
    have hnum : Complex.I * (Real.pi : ℂ) = 0 := (div_eq_zero_iff.mp h0eq).resolve_right hden1
    rcases mul_eq_zero.mp hnum with hI | hpi
    · exact Complex.I_ne_zero hI
    · exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  exact ⟨γ, hne, hval⟩

/-- `-1` is an ordinary boundary point for `puncturedDiskCover`: every deck translate of `0`
stays at Euclidean distance at least `1` from `-1`. -/
theorem neg_one_notMem_deckLimitSet_puncturedDiskCover :
    (-1 : ℂ) ∉ Complex.deckLimitSet
      (puncturedDiskCover_mapsTo.restrict puncturedDiskCover (ball (0 : ℂ) 1) puncturedUnitDisk)
      ⟨0, mem_ball_self one_pos⟩ := by
  rw [Complex.mem_deckLimitSet_iff, not_and]
  intro _ hcl
  obtain ⟨w, ⟨γ, -, rfl⟩, hw_lt⟩ := Metric.mem_closure_iff.mp hcl 1 one_pos
  set z : ℂ := ((γ • (⟨0, mem_ball_self one_pos⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ)
  have hz_ball : z ∈ ball (0 : ℂ) 1 := (γ • (⟨0, mem_ball_self one_pos⟩ : ball (0 : ℂ) 1)).2
  have hp_eq : puncturedDiskCover z = puncturedDiskCover 0 :=
    congrArg Subtype.val (deck.proj_smul γ ⟨0, mem_ball_self one_pos⟩)
  rw [puncturedDiskCover_def, puncturedDiskCover_def,
    show -(1 + (0 : ℂ)) / (1 - 0) = -1 by norm_num,
    Complex.exp_eq_exp_iff_exists_int] at hp_eq
  obtain ⟨k, hk⟩ := hp_eq
  have hz_eq : z = (k * (2 * Real.pi * Complex.I)) / (-2 + k * (2 * Real.pi * Complex.I)) := by
    have h := lhpToBall_ballToLhp hz_ball
    rw [hk] at h
    rw [← h]
    congr 1 <;> ring
  have hden : (-1 : ℂ) + (k : ℂ) * (Real.pi * Complex.I) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
  have hden2 : (-2 : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
  have hz_add : z + 1 = (-1 + 2 * (k : ℂ) * (Real.pi * Complex.I)) /
      (-1 + (k : ℂ) * (Real.pi * Complex.I)) := by
    rw [hz_eq, div_add_one hden2, div_eq_div_iff hden2 hden]
    ring
  have hge : 1 ≤ ‖z + 1‖ := by
    rw [hz_add, norm_div, one_le_div (norm_pos_iff.mpr hden),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    nlinarith [sq_nonneg ((k : ℝ) * Real.pi)]
  have hdist : dist (-1 : ℂ) z = ‖z + 1‖ := by
    rw [Complex.dist_eq, norm_sub_rev, sub_neg_eq_add]
  linarith [hdist ▸ hw_lt]

/-- Holomorphic self-map `w ↦ (1 + w) / 2` of `puncturedUnitDisk` with no fixed points. -/
noncomputable def puncturedDiskMap (w : ℂ) : ℂ :=
  (1 + w) / 2

/-- Defining formula for `puncturedDiskMap`. -/
theorem puncturedDiskMap_def (w : ℂ) : puncturedDiskMap w = (1 + w) / 2 := by rfl

/-- `puncturedDiskMap` maps `ball (0 : ℂ) 1` into the right half-plane `{v | 0 < v.re}`. -/
theorem puncturedDiskMap_re_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (puncturedDiskMap w).re := by
  have hre : |w.re| < 1 := (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.mp hw)
  rw [puncturedDiskMap_def]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
  linarith [(abs_lt.mp hre).1]

/-- `puncturedDiskMap` maps `puncturedUnitDisk` into itself. -/
theorem puncturedDiskMap_mapsTo :
    MapsTo puncturedDiskMap puncturedUnitDisk puncturedUnitDisk := fun w hw ↦ by
  rw [mem_puncturedUnitDisk_iff]
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [puncturedDiskMap_def, norm_div, Complex.norm_ofNat]
    have hle : ‖(1 : ℂ) + w‖ ≤ 1 + ‖w‖ := by simpa using norm_add_le (1 : ℂ) w
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
    linarith
  · have hre := puncturedDiskMap_re_pos hw.1
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre

/-- `puncturedDiskMap` is holomorphic on `puncturedUnitDisk`. -/
theorem puncturedDiskMap_differentiableOn :
    DifferentiableOn ℂ puncturedDiskMap puncturedUnitDisk :=
  (((differentiable_const (1 : ℂ)).add differentiable_id).div_const 2).differentiableOn

/-- `puncturedDiskMap` has no fixed points in `puncturedUnitDisk`. -/
theorem puncturedDiskMap_ne_self {w : ℂ} (hw : w ∈ puncturedUnitDisk) :
    puncturedDiskMap w ≠ w := fun hfix ↦ by
  rw [puncturedDiskMap_def] at hfix
  have hw1 : w = 1 := by linear_combination -2 * hfix
  have := mem_ball_zero_iff.mp hw.1
  rw [hw1, norm_one] at this
  exact lt_irrefl 1 this

/-- Canonical holomorphic lift of `puncturedDiskMap` along `puncturedDiskCover` fixing `-1` with
derivative `1 / 2`. -/
noncomputable def puncturedDiskLift (z : ℂ) : ℂ :=
  (Complex.log (puncturedDiskMap (puncturedDiskCover z)) + 1) /
    (Complex.log (puncturedDiskMap (puncturedDiskCover z)) - 1)

/-- Defining formula for `puncturedDiskLift`. -/
theorem puncturedDiskLift_def (z : ℂ) :
    puncturedDiskLift z =
      (Complex.log (puncturedDiskMap (puncturedDiskCover z)) + 1) /
        (Complex.log (puncturedDiskMap (puncturedDiskCover z)) - 1) := by rfl

private lemma log_puncturedDiskMap_cover_re_neg {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (Complex.log (puncturedDiskMap (puncturedDiskCover z))).re < 0 := by
  have hv := puncturedDiskMap_mapsTo (puncturedDiskCover_mapsTo hz)
  rw [Complex.log_re]
  exact Real.log_neg (norm_pos_iff.mpr hv.2) (mem_ball_zero_iff.mp hv.1)

/-- `puncturedDiskLift` maps `ball (0 : ℂ) 1` into itself. -/
theorem puncturedDiskLift_mapsTo :
    MapsTo puncturedDiskLift (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ hz ↦
  lhpToBall_mapsTo (log_puncturedDiskMap_cover_re_neg hz)

/-- `puncturedDiskLift` is holomorphic on `ball (0 : ℂ) 1`. -/
theorem puncturedDiskLift_differentiableOn :
    DifferentiableOn ℂ puncturedDiskLift (ball (0 : ℂ) 1) := fun z hz ↦ by
  have hp_at : DifferentiableAt ℂ puncturedDiskCover z :=
    puncturedDiskCover_differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hmp_at : DifferentiableAt ℂ (fun ζ ↦ puncturedDiskMap (puncturedDiskCover ζ)) z :=
    (((differentiableAt_const (1 : ℂ)).add hp_at).div_const 2)
  have hslit : puncturedDiskMap (puncturedDiskCover z) ∈ Complex.slitPlane :=
    Or.inl (puncturedDiskMap_re_pos (puncturedDiskCover_mapsTo hz).1)
  have hlog_at : DifferentiableAt ℂ
      (fun ζ ↦ Complex.log (puncturedDiskMap (puncturedDiskCover ζ))) z :=
    hmp_at.clog hslit
  have hden := lhpToBall_den_ne_zero (log_puncturedDiskMap_cover_re_neg hz)
  exact ((hlog_at.add (differentiableAt_const 1)).div
    (hlog_at.sub (differentiableAt_const 1)) hden).differentiableWithinAt

/-- Lifting relation `puncturedDiskCover (puncturedDiskLift z) =
puncturedDiskMap (puncturedDiskCover z)` on `ball (0 : ℂ) 1`. -/
theorem puncturedDiskCover_comp_puncturedDiskLift {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    puncturedDiskCover (puncturedDiskLift z) = puncturedDiskMap (puncturedDiskCover z) := by
  have hv := puncturedDiskMap_mapsTo (puncturedDiskCover_mapsTo hz)
  rw [puncturedDiskCover_def, puncturedDiskLift_def,
    ballToLhp_lhpToBall (log_puncturedDiskMap_cover_re_neg hz), Complex.exp_log hv.2]

/-- `puncturedDiskLift` fixes `-1`. -/
theorem puncturedDiskLift_neg_one : puncturedDiskLift (-1) = -1 := by
  have hp : puncturedDiskCover (-1) = 1 := by
    rw [puncturedDiskCover_def]
    norm_num
  have hmp : puncturedDiskMap (puncturedDiskCover (-1)) = 1 := by
    rw [hp, puncturedDiskMap_def]
    norm_num
  rw [puncturedDiskLift_def, hmp, Complex.log_one]
  norm_num

/-- `puncturedDiskLift` is complex-differentiable at `-1` with derivative `1 / 2`. -/
theorem hasDerivAt_puncturedDiskLift_neg_one :
    HasDerivAt puncturedDiskLift (1 / 2) (-1) := by
  have hu : HasDerivAt (fun z : ℂ ↦ -(1 + z) / (1 - z)) (-(1 / 2)) (-1) := by
    have hnum : HasDerivAt (fun z : ℂ ↦ -(1 + z)) (-1) (-1) :=
      ((hasDerivAt_id (-1 : ℂ)).const_add (1 : ℂ)).neg
    have hden : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) (-1) :=
      (hasDerivAt_id (-1 : ℂ)).const_sub (1 : ℂ)
    have hq := hnum.div hden (by norm_num : (1 : ℂ) - (-1) ≠ 0)
    have hval : ((-1 : ℂ) * (1 - (-1)) - -(1 + (-1)) * (-1)) / (1 - (-1)) ^ 2 = -(1 / 2) := by
      norm_num
    rwa [hval] at hq
  have hp : HasDerivAt puncturedDiskCover (-(1 / 2)) (-1) := by
    have hexp := hu.cexp
    have hval : -(1 + (-1 : ℂ)) / (1 - (-1)) = 0 := by norm_num
    rw [hval, Complex.exp_zero, one_mul] at hexp
    exact hexp
  have hmp : HasDerivAt (fun z : ℂ ↦ puncturedDiskMap (puncturedDiskCover z)) (-(1 / 4)) (-1) := by
    have h := (hp.const_add (1 : ℂ)).div_const (2 : ℂ)
    have hval : -(1 / 2 : ℂ) / 2 = -(1 / 4) := by norm_num
    rw [hval] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ puncturedDiskMap_def _)
  have hmp_val : puncturedDiskMap (puncturedDiskCover (-1)) = 1 := by
    rw [puncturedDiskCover_def, puncturedDiskMap_def]
    norm_num
  have hlog : HasDerivAt (fun z : ℂ ↦ Complex.log (puncturedDiskMap (puncturedDiskCover z)))
      (-(1 / 4)) (-1) := by
    have h := hmp.clog (by rw [hmp_val]; exact Or.inl zero_lt_one)
    rwa [hmp_val, div_one] at h
  have hquot := (hlog.add_const (1 : ℂ)).div (hlog.sub_const (1 : ℂ))
    (by rw [hmp_val, Complex.log_one]; norm_num)
  have hval : (-(1 / 4 : ℂ) * (Complex.log (puncturedDiskMap (puncturedDiskCover (-1))) - 1) -
      (Complex.log (puncturedDiskMap (puncturedDiskCover (-1))) + 1) * -(1 / 4)) /
      (Complex.log (puncturedDiskMap (puncturedDiskCover (-1))) - 1) ^ 2 = 1 / 2 := by
    rw [hmp_val, Complex.log_one]
    norm_num
  rw [hval] at hquot
  exact hquot.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ puncturedDiskLift_def z)

/-- `puncturedDiskLift` is a hyperbolic disk self-map with Denjoy--Wolff point `-1` and angular
multiplier `1 / 2`. -/
theorem isHyperbolicDiskMap_puncturedDiskLift :
    Complex.IsHyperbolicDiskMap puncturedDiskLift (-1) (1 / 2) := by
  rw [Complex.isHyperbolicDiskMap_iff_hasAngularDerivAt puncturedDiskLift_differentiableOn
    puncturedDiskLift_mapsTo]
  refine ⟨?_, by norm_num⟩
  rw [Complex.hasAngularDerivAt_iff, Complex.hasNontangentialLimit_iff]
  refine ⟨by simp, by simp, fun M _ ↦ ?_⟩
  have hslope := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_puncturedDiskLift_neg_one
  have hle : 𝓝[Complex.stolzRegion (-1) M] (-1 : ℂ) ≤ 𝓝[≠] (-1 : ℂ) :=
    nhdsWithin_mono (-1) fun z hz hneg ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (Complex.mem_stolzRegion_iff.mp hz).1
      rw [hneg, norm_neg, norm_one] at hz1
      exact lt_irrefl 1 hz1
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hcast]
  refine (hslope.mono_left hle).congr' (eventually_nhdsWithin_of_forall fun z _ ↦ ?_)
  simp only [slope_def_field, puncturedDiskLift_neg_one]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- Explicit extremal hyperbolic rate for `puncturedDiskLift` with multiplier `1 / 2`. -/
theorem hasExtremalHyperbolicRate_puncturedDiskLift :
    Complex.HasExtremalHyperbolicRate puncturedDiskLift (1 / 2) := by
  let w : ℕ → ℝ := fun n ↦ 1 - (1 - Real.exp (-1)) * (1 / 2 : ℝ) ^ n
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp_lt
  have hw_ge : ∀ n : ℕ, Real.exp (-1) ≤ w n := fun n ↦ by
    dsimp only [w]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hw_lt : ∀ n : ℕ, w n < 1 := fun n ↦ by
    dsimp only [w]
    have hpow : 0 < (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ lt_of_lt_of_le hexp_pos (hw_ge n)
  have hcov_it : ∀ n : ℕ, puncturedDiskCover (puncturedDiskLift^[n] 0) = (w n : ℂ) := fun n ↦ by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, puncturedDiskCover_def, w, pow_zero, mul_one,
        sub_sub_cancel]
      rw [show -(1 + (0 : ℂ)) / (1 - 0) = ((-1 : ℝ) : ℂ) by norm_num, Complex.ofReal_exp]
    | succ n ih =>
      rw [Function.iterate_succ_apply',
        puncturedDiskCover_comp_puncturedDiskLift
          (puncturedDiskLift_mapsTo.iterate n (mem_ball_self one_pos)),
        ih, puncturedDiskMap_def]
      dsimp only [w]
      push_cast
      rw [pow_succ]
      ring
  have hlift_it : ∀ n : ℕ, puncturedDiskLift^[n] 0 =
      (((Real.log (w n) + 1) / (Real.log (w n) - 1) : ℝ) : ℂ) := fun n ↦ by
    cases n with
    | zero =>
      simp [w, Real.log_exp]
    | succ n =>
      rw [Function.iterate_succ_apply', puncturedDiskLift_def, hcov_it n]
      have hstep : puncturedDiskMap (w n : ℂ) = (w (n + 1) : ℂ) := by
        rw [puncturedDiskMap_def]
        dsimp only [w]
        push_cast
        rw [pow_succ]
        ring
      rw [hstep, ← Complex.ofReal_log (hw_pos (n + 1)).le]
      push_cast
      rfl
  rw [Complex.hasExtremalHyperbolicRate_iff, Complex.hasExtremalHyperbolicRateOn_iff]
  refine ⟨0, mem_ball_self one_pos, 0, mem_ball_self one_pos,
    1 + |Real.log (1 - Real.exp (-1))|, fun n ↦ ?_⟩
  have hmem := puncturedDiskLift_mapsTo.iterate n (mem_ball_self one_pos)
  rw [← diskHyperbolicDist_eq_domainHyperbolicDist_toReal hmem (mem_ball_self one_pos),
    diskHyperbolicDist_eq_log hmem (mem_ball_self one_pos)]
  simp only [sub_zero, map_zero, zero_mul, div_one]
  set t : ℝ := -Real.log (w n)
  have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg (hw_pos n) (hw_lt n))
  have ht_le : t ≤ 1 := by
    have hlog := Real.log_le_log hexp_pos (hw_ge n)
    rw [Real.log_exp] at hlog
    linarith
  have hnorm_it : ‖puncturedDiskLift^[n] 0‖ = (1 - t) / (1 + t) := by
    rw [hlift_it n, Complex.norm_real, Real.norm_eq_abs,
      show (Real.log (w n) + 1) / (Real.log (w n) - 1) = -((1 - t) / (1 + t)) by
        dsimp only [t]
        rw [← neg_div, div_eq_div_iff (show Real.log (w n) - 1 ≠ 0 by linarith)
          (show 1 + -Real.log (w n) ≠ 0 by linarith)]
        ring,
      abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
  have hratio : (1 + ‖puncturedDiskLift^[n] 0‖) / (1 - ‖puncturedDiskLift^[n] 0‖) = 1 / t := by
    rw [hnorm_it]
    field_simp [show (1 : ℝ) + t ≠ 0 by linarith, ht_pos.ne']
    ring
  rw [hratio]
  have h1w : 1 - w n = (1 - Real.exp (-1)) * (1 / 2 : ℝ) ^ n := by dsimp only [w]; ring
  have h1w_pos : 0 < 1 - w n := sub_pos.mpr (hw_lt n)
  have ht_lo : 1 - w n ≤ t := by
    have := Real.log_le_sub_one_of_pos (hw_pos n)
    dsimp only [t]
    linarith
  have ht_hi : t ≤ (1 - w n) / Real.exp (-1) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (hw_pos n))
    rw [Real.log_inv] at hinv
    have h1 : (w n)⁻¹ - 1 = (1 - w n) / w n := by field_simp [(hw_pos n).ne']
    exact (hinv.trans_eq h1).trans (div_le_div_of_nonneg_left h1w_pos.le hexp_pos (hw_ge n))
  have hlog_ub : Real.log (1 / t) ≤
      (n : ℝ) * Real.log (1 / (1 / 2)) - Real.log (1 - Real.exp (-1)) := by
    have hle := Real.log_le_log (one_div_pos.mpr ht_pos) (one_div_le_one_div_of_le h1w_pos ht_lo)
    refine hle.trans_eq ?_
    rw [h1w,
      show 1 / ((1 - Real.exp (-1)) * (1 / 2 : ℝ) ^ n) = (2 : ℝ) ^ n / (1 - Real.exp (-1)) by
        rw [one_div_pow]; field_simp [hc_pos.ne'],
      Real.log_div (by positivity) hc_pos.ne', Real.log_pow, one_div_one_div]
  have hlog_lb : (n : ℝ) * Real.log (1 / (1 / 2)) - Real.log (1 - Real.exp (-1)) - 1 ≤
      Real.log (1 / t) := by
    have hle := Real.log_le_log (by positivity)
      (one_div_le_one_div_of_le ht_pos ht_hi)
    refine le_trans ?_ hle
    rw [h1w,
      show 1 / ((1 - Real.exp (-1)) * (1 / 2 : ℝ) ^ n / Real.exp (-1)) =
        Real.exp (-1) * (2 : ℝ) ^ n / (1 - Real.exp (-1)) by
          rw [one_div_pow]; field_simp [hc_pos.ne', hexp_pos.ne'],
      Real.log_div (by positivity) hc_pos.ne', Real.log_mul hexp_pos.ne' (by positivity),
      Real.log_exp, Real.log_pow, one_div_one_div]
    linarith
  rw [abs_le]
  exact ⟨by linarith [le_abs_self (Real.log (1 - Real.exp (-1)))],
    by linarith [neg_abs_le (Real.log (1 - Real.exp (-1)))]⟩

/-- `puncturedDiskMap` has an extremal hyperbolic rate with multiplier `1 / 2` on
`puncturedUnitDisk`. -/
theorem hasExtremalHyperbolicRateOn_puncturedDiskMap :
    Complex.HasExtremalHyperbolicRateOn puncturedUnitDisk puncturedDiskMap (1 / 2) :=
  (multiply_connected_extremal_rate_iff isHyperbolicDomain_puncturedUnitDisk
    puncturedDiskCover_differentiableOn puncturedDiskCover_isCoveringMap
    puncturedDiskMap_differentiableOn puncturedDiskMap_mapsTo
    (fun _ hz ↦ puncturedDiskCover_comp_puncturedDiskLift hz)
    isHyperbolicDiskMap_puncturedDiskLift
    neg_one_notMem_deckLimitSet_puncturedDiskCover).mpr
    hasExtremalHyperbolicRate_puncturedDiskLift

/-- Concrete multiply-connected witness for the punctured unit disk `ball 0 1 \ {0}`: bundles
hyperbolicity, nontrivial deck group, ordinary boundary point `-1`, holomorphic self-map
`puncturedDiskMap` without fixed points, hyperbolic lift `puncturedDiskLift` with derivative `1 / 2`
at `-1`, and extremal hyperbolic rate `1 / 2` both on `puncturedUnitDisk` and on `ball 0 1`. -/
theorem witness_multiply_connected_puncturedDisk :
    Complex.IsHyperbolicDomain puncturedUnitDisk ∧
    DifferentiableOn ℂ puncturedDiskMap puncturedUnitDisk ∧
    MapsTo puncturedDiskMap puncturedUnitDisk puncturedUnitDisk ∧
    (∀ w ∈ puncturedUnitDisk, puncturedDiskMap w ≠ w) ∧
    (∀ z ∈ ball (0 : ℂ) 1,
      puncturedDiskCover (puncturedDiskLift z) = puncturedDiskMap (puncturedDiskCover z)) ∧
    Complex.IsHyperbolicDiskMap puncturedDiskLift (-1) (1 / 2) ∧
    (-1 : ℂ) ∉ Complex.deckLimitSet
      (puncturedDiskCover_mapsTo.restrict puncturedDiskCover (ball (0 : ℂ) 1) puncturedUnitDisk)
      ⟨0, mem_ball_self one_pos⟩ ∧
    HasDerivAt puncturedDiskLift (1 / 2) (-1) ∧
    Complex.HasExtremalHyperbolicRateOn puncturedUnitDisk puncturedDiskMap (1 / 2) ∧
    Complex.HasExtremalHyperbolicRate puncturedDiskLift (1 / 2) :=
  ⟨isHyperbolicDomain_puncturedUnitDisk, puncturedDiskMap_differentiableOn,
    puncturedDiskMap_mapsTo, fun _ hw ↦ puncturedDiskMap_ne_self hw,
    fun _ hz ↦ puncturedDiskCover_comp_puncturedDiskLift hz,
    isHyperbolicDiskMap_puncturedDiskLift, neg_one_notMem_deckLimitSet_puncturedDiskCover,
    hasDerivAt_puncturedDiskLift_neg_one, hasExtremalHyperbolicRateOn_puncturedDiskMap,
    hasExtremalHyperbolicRate_puncturedDiskLift⟩

end PuncturedDiskWitness

end Papers.arxiv_2608_18781
