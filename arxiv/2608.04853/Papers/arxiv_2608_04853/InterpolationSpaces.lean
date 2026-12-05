module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_04853.SpectralRKHSEmb

/-!
# Weighted Fourier Interpolation Spaces

This module formalizes the family of weighted Fourier interpolation Hilbert spaces
`\mathcal{N}(A)_\theta` (`0 ≤ θ ≤ 1`) between the stationary reproducing kernel Hilbert space
`\mathcal{N}(A)` and `L^2(A)` from Section 2.2 of
Daniel Winkle, *"Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact
Abelian Groups and Gaussian Conditioning"* (`arXiv:2608.04853v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_04853.InterpolationRKHS`: weighted Fourier Hilbert space
  `\mathcal{N}(A)_\theta` with norm `‖f‖² = ∫ ‖f̂(ξ)‖² / |k̂(ξ)|^(1 - θ) dξ`.
- `Papers.arxiv_2608_04853.InterpolationRKHS.equivZero`,
  `Papers.arxiv_2608_04853.InterpolationRKHS.equivOne`: isometric identifications at `θ = 0`
  (`StationaryRKHS hk`) and `θ = 1` (`Lp ℝ 2 sys.μA`).
- `Papers.arxiv_2608_04853.InterpolationRKHS.ofStationaryRKHS`,
  `Papers.arxiv_2608_04853.InterpolationRKHS.toLpCLM`: continuous linear embeddings
  `StationaryRKHS hk →L[ℝ] InterpolationRKHS hk θ →L[ℝ] Lp ℝ 2 sys.μA` for `θ ∈ [0, 1]`.

## Source correspondence

- `prelim.tex` lines 127–133: `InterpolationRKHS`, `InterpolationRKHS.norm_sq_eq_integral`,
  `InterpolationRKHS.equivZero`, `InterpolationRKHS.equivOne`,
  `InterpolationRKHS.ofStationaryRKHS`, `InterpolationRKHS.toLpCLM`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2608_04853

/-! ### 1. Weighted Fourier Interpolation Space `InterpolationRKHS` -/

section InterpolationSpace

universe u v

variable {A : Type u} {Dual : Type v}
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
  [MeasurableSpace Dual] [BorelSpace Dual]
  {pair : A → Dual → Circle} {sys : FourierDualityPair A Dual pair}
  {k : A → A → ℝ} {kHat : Dual → ℝ}

/-- Weighted Fourier interpolation space `\mathcal{N}(A)_\theta` associated with a stationary
kernel `hk : IsStationaryKernel sys k kHat` and parameter `θ : ℝ`, consisting of functions
`f ∈ L²(A)` whose Plancherel transform vanishes almost everywhere on `{kHat = 0}` whenever
`θ ≠ 1` and satisfies `∫ ‖f̂(ξ)‖² / |kHat(ξ)| ^ (1 - θ) dξ < ∞`. -/
structure InterpolationRKHS (hk : IsStationaryKernel sys k kHat) (θ : ℝ) where
  /-- Underlying real-valued `L²(A)` function. -/
  toLp : Lp ℝ 2 sys.μA
  /-- Almost-everywhere vanishing of the Plancherel transform on `{kHat = 0}` when `θ ≠ 1`. -/
  vanish_ae : θ ≠ 1 → ∀ᵐ ξ ∂sys.μDual, kHat ξ = 0 →
    (sys.plancherelReal toLp : Dual → ℂ) ξ = 0
  /-- Integrability of `ξ ↦ ‖f̂(ξ)‖² / |kHat(ξ)| ^ (1 - θ)` against `sys.μDual`. -/
  integrable_div : Integrable
    (fun ξ ↦ ‖(sys.plancherelReal toLp : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ))
    sys.μDual

namespace InterpolationRKHS

variable {hk : IsStationaryKernel sys k kHat} {θ : ℝ}

@[ext]
theorem ext_toLp {f g : InterpolationRKHS hk θ} (h : f.toLp = g.toLp) : f = g := by
  cases f; cases g; cases h; rfl

theorem toLp_injective : Function.Injective (toLp (hk := hk) (θ := θ)) :=
  fun _ _ h ↦ ext_toLp h

/-- For `θ < 1`, the Plancherel transform of `f : InterpolationRKHS hk θ` vanishes almost
everywhere on `{kHat = 0}`. -/
theorem vanish_ae_of_lt_one (f : InterpolationRKHS hk θ) (hθ : θ < 1) :
    ∀ᵐ ξ ∂sys.μDual, kHat ξ = 0 → (sys.plancherelReal f.toLp : Dual → ℂ) ξ = 0 :=
  f.vanish_ae hθ.ne

/-- Complex Plancherel Fourier transform representative of `f : InterpolationRKHS hk θ`. -/
def fHat (f : InterpolationRKHS hk θ) : Dual → ℂ :=
  (sys.plancherelReal f.toLp : Dual → ℂ)

theorem fHat_def (f : InterpolationRKHS hk θ) :
    f.fHat = (sys.plancherelReal f.toLp : Dual → ℂ) := by rfl

@[simp]
theorem fHat_apply (f : InterpolationRKHS hk θ) (ξ : Dual) :
    f.fHat ξ = (sys.plancherelReal f.toLp : Dual → ℂ) ξ := by rfl

/-- Weighted frequency-domain representative `f̂(ξ) / |kHat(ξ)| ^ ((1 - θ) / 2)`. -/
def weightedFun (f : InterpolationRKHS hk θ) (ξ : Dual) : ℂ :=
  f.fHat ξ / ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ)

theorem weightedFun_def (f : InterpolationRKHS hk θ) :
    f.weightedFun = fun ξ ↦ f.fHat ξ / ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ) := by rfl

@[simp]
theorem weightedFun_apply (f : InterpolationRKHS hk θ) (ξ : Dual) :
    f.weightedFun ξ = f.fHat ξ / ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ) := by rfl

private lemma rpow_half_sq (x : ℝ) (θ : ℝ) :
    (|x| ^ ((1 - θ) / 2)) ^ 2 = |x| ^ (1 - θ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  congr 1
  ring

private lemma memLp_weightedFun (f : InterpolationRKHS hk θ) :
    MemLp f.weightedFun 2 sys.μDual := by
  have hw_meas : AEStronglyMeasurable
      (fun ξ ↦ ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ)) sys.μDual := by
    have h1 : AEMeasurable (fun ξ ↦ |kHat ξ| ^ ((1 - θ) / 2)) sys.μDual :=
      (continuous_abs.measurable.comp_aemeasurable
        hk.memLp_one.aestronglyMeasurable.aemeasurable).pow_const _
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable h1.aestronglyMeasurable
  have hw_inv : AEStronglyMeasurable
      (fun ξ ↦ (((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ))⁻¹) sys.μDual :=
    ((measurable_id.inv : Measurable (Inv.inv : ℂ → ℂ)).comp_aemeasurable
      hw_meas.aemeasurable).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable f.weightedFun sys.μDual :=
    ((Lp.aestronglyMeasurable (sys.plancherelReal f.toLp)).mul hw_inv).congr
      (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [Pi.mul_apply]
        rw [weightedFun_apply, fHat_apply, ← div_eq_mul_inv])
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine f.integrable_div.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [weightedFun_apply, fHat_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), div_pow, rpow_half_sq]

/-- Canonical `L²(μDual; ℂ)` representative `f̂ / |kHat| ^ ((1 - θ) / 2)` of
`f : InterpolationRKHS hk θ`. -/
def toWeightedLp (f : InterpolationRKHS hk θ) : Lp ℂ 2 sys.μDual :=
  (memLp_weightedFun f).toLp f.weightedFun

theorem toWeightedLp_ae_eq (f : InterpolationRKHS hk θ) :
    (f.toWeightedLp : Dual → ℂ) =ᵐ[sys.μDual] f.weightedFun :=
  MemLp.coeFn_toLp _

/-- Zero element of `InterpolationRKHS hk θ`. -/
instance instZero : Zero (InterpolationRKHS hk θ) where
  zero :=
    { toLp := 0
      vanish_ae _ := by
        filter_upwards [Lp.coeFn_zero ℂ 2 sys.μDual] with ξ hξ _
        rw [map_zero, hξ]; rfl
      integrable_div := by
        refine (integrable_zero Dual ℝ sys.μDual).congr ?_
        filter_upwards [Lp.coeFn_zero ℂ 2 sys.μDual] with ξ hξ
        rw [map_zero, hξ]
        simp }

@[simp]
theorem toLp_zero : ((0 : InterpolationRKHS hk θ).toLp) = 0 := by rfl

/-- Addition on `InterpolationRKHS hk θ`. -/
instance instAdd : Add (InterpolationRKHS hk θ) where
  add f g :=
    { toLp := f.toLp + g.toLp
      vanish_ae hθ := by
        filter_upwards [Lp.coeFn_add (sys.plancherelReal f.toLp) (sys.plancherelReal g.toLp),
          f.vanish_ae hθ, g.vanish_ae hθ] with ξ hsum hf hg hk0
        rw [map_add, hsum, Pi.add_apply, hf hk0, hg hk0, add_zero]
      integrable_div := by
        let r : Dual → ℝ := fun ξ ↦
          ‖f.fHat ξ + g.fHat ξ‖ ^ 2 / (‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2)
        have hnum : AEStronglyMeasurable (fun ξ ↦ ‖f.fHat ξ + g.fHat ξ‖ ^ 2) sys.μDual := by
          simp_rw [fHat_apply]
          exact ((Lp.aestronglyMeasurable _).add (Lp.aestronglyMeasurable _)).norm.pow 2
        have hdenm : AEStronglyMeasurable (fun ξ ↦ ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2) sys.μDual := by
          simp_rw [fHat_apply]
          exact ((Lp.aestronglyMeasurable _).norm.pow 2).add
            ((Lp.aestronglyMeasurable _).norm.pow 2)
        have hdiv : Measurable (fun p : ℝ × ℝ ↦ p.1 / p.2) := measurable_fst.div measurable_snd
        have hr_meas : AEStronglyMeasurable r sys.μDual :=
          (hdiv.comp_aemeasurable (hnum.prodMk hdenm).aemeasurable).aestronglyMeasurable
        have hr_bdd : ∀ᵐ ξ ∂sys.μDual, ‖r ξ‖ ≤ 2 := Filter.Eventually.of_forall fun ξ ↦ by
          have hden : 0 ≤ ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden)]
          by_cases h0 : ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2 = 0
          · change ‖f.fHat ξ + g.fHat ξ‖ ^ 2 / (‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2) ≤ 2
            rw [h0, div_zero]
            norm_num
          · have hpos : 0 < ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2 := lt_of_le_of_ne hden (Ne.symm h0)
            rw [div_le_iff₀ hpos]
            have h1 : ‖f.fHat ξ + g.fHat ξ‖ ≤ ‖f.fHat ξ‖ + ‖g.fHat ξ‖ := norm_add_le _ _
            have h2 : (‖f.fHat ξ‖ + ‖g.fHat ξ‖) ^ 2 ≤ 2 * (‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2) := by
              nlinarith [sq_nonneg (‖f.fHat ξ‖ - ‖g.fHat ξ‖)]
            exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
        refine ((f.integrable_div.add g.integrable_div).bdd_mul hr_meas hr_bdd).congr ?_
        filter_upwards [Lp.coeFn_add (sys.plancherelReal f.toLp) (sys.plancherelReal g.toLp)]
          with ξ hsum
        have heq : (sys.plancherelReal (f.toLp + g.toLp) : Dual → ℂ) ξ =
            f.fHat ξ + g.fHat ξ := by
          rw [map_add, hsum, Pi.add_apply, fHat_apply, fHat_apply]
        rw [heq]
        by_cases h0 : ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2 = 0
        · have hf0 : f.fHat ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            (le_antisymm (by linarith [sq_nonneg ‖g.fHat ξ‖]) (sq_nonneg _)))
          have hg0 : g.fHat ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            (le_antisymm (by linarith [sq_nonneg ‖f.fHat ξ‖]) (sq_nonneg _)))
          dsimp only [r, Pi.add_apply]
          rw [hf0, hg0]
          simp
        · change ‖f.fHat ξ + g.fHat ξ‖ ^ 2 / (‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2) *
            (‖f.fHat ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ) + ‖g.fHat ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ)) =
            ‖f.fHat ξ + g.fHat ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ)
          simp_rw [fHat_apply] at h0 ⊢
          rw [← add_div, div_mul_div_cancel₀ h0] }

@[simp]
theorem toLp_add (f g : InterpolationRKHS hk θ) : (f + g).toLp = f.toLp + g.toLp := by rfl

/-- Negation on `InterpolationRKHS hk θ`. -/
instance instNeg : Neg (InterpolationRKHS hk θ) where
  neg f :=
    { toLp := -f.toLp
      vanish_ae hθ := by
        filter_upwards [Lp.coeFn_neg (sys.plancherelReal f.toLp), f.vanish_ae hθ] with ξ hneg hf hk0
        rw [map_neg, hneg, Pi.neg_apply, hf hk0, neg_zero]
      integrable_div := by
        refine f.integrable_div.congr ?_
        filter_upwards [Lp.coeFn_neg (sys.plancherelReal f.toLp)] with ξ hneg
        rw [map_neg, hneg, Pi.neg_apply, norm_neg] }

@[simp]
theorem toLp_neg (f : InterpolationRKHS hk θ) : (-f).toLp = -f.toLp := by rfl

/-- Subtraction on `InterpolationRKHS hk θ`. -/
instance instSub : Sub (InterpolationRKHS hk θ) where
  sub f g := f + -g

@[simp]
theorem toLp_sub (f g : InterpolationRKHS hk θ) : (f - g).toLp = f.toLp - g.toLp :=
  (sub_eq_add_neg f.toLp g.toLp).symm

/-- Real scalar multiplication on `InterpolationRKHS hk θ`. -/
instance instSMul : SMul ℝ (InterpolationRKHS hk θ) where
  smul c f :=
    { toLp := c • f.toLp
      vanish_ae hθ := by
        filter_upwards [Lp.coeFn_smul c (sys.plancherelReal f.toLp), f.vanish_ae hθ]
          with ξ hsmul hf hk0
        rw [map_smul, hsmul, Pi.smul_apply, hf hk0, smul_zero]
      integrable_div := by
        refine (f.integrable_div.const_mul (‖c‖ ^ 2)).congr ?_
        filter_upwards [Lp.coeFn_smul c (sys.plancherelReal f.toLp)] with ξ hsmul
        rw [map_smul, hsmul, Pi.smul_apply, norm_smul, mul_pow, mul_div_assoc] }

@[simp]
theorem toLp_smul (c : ℝ) (f : InterpolationRKHS hk θ) : (c • f).toLp = c • f.toLp := by rfl

/-- Additive abelian group structure on `InterpolationRKHS hk θ`. -/
instance instAddCommGroup : AddCommGroup (InterpolationRKHS hk θ) where
  add_assoc a b c := ext_toLp (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := ext_toLp (zero_add a.toLp)
  add_zero a := ext_toLp (add_zero a.toLp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext_toLp (neg_add_cancel a.toLp)
  add_comm a b := ext_toLp (add_comm a.toLp b.toLp)
  sub_eq_add_neg _ _ := rfl

/-- Real module structure on `InterpolationRKHS hk θ`. -/
instance instModule : Module ℝ (InterpolationRKHS hk θ) where
  one_smul a := ext_toLp (one_smul ℝ a.toLp)
  mul_smul c d a := ext_toLp (mul_smul c d a.toLp)
  smul_zero c := ext_toLp (smul_zero c)
  smul_add c a b := ext_toLp (smul_add c a.toLp b.toLp)
  add_smul c d a := ext_toLp (add_smul c d a.toLp)
  zero_smul a := ext_toLp (zero_smul ℝ a.toLp)

private lemma toWeightedLp_injective :
    Function.Injective (toWeightedLp (hk := hk) (θ := θ)) := by
  intro f g hfg
  have hae : f.weightedFun =ᵐ[sys.μDual] g.weightedFun := by
    filter_upwards [f.toWeightedLp_ae_eq, g.toWeightedLp_ae_eq] with ξ hf hg
    rw [← hf, ← hg, hfg]
  have hhat : sys.plancherelReal f.toLp = sys.plancherelReal g.toLp := by
    ext1
    by_cases hθ1 : θ = 1
    · filter_upwards [hae] with ξ hξ
      simpa [weightedFun_apply, hθ1] using hξ
    · filter_upwards [hae, f.vanish_ae hθ1, g.vanish_ae hθ1] with ξ hξ hvf hvg
      by_cases hk0 : kHat ξ = 0
      · exact (hvf hk0).trans (hvg hk0).symm
      · have hpos : 0 < |kHat ξ| ^ ((1 - θ) / 2) :=
          Real.rpow_pos_of_pos (abs_pos.mpr hk0) _
        have hc : ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hpos.ne'
        exact div_left_inj₀ hc |>.mp hξ
  exact ext_toLp (sys.plancherelReal.injective hhat)

/-- `ℝ`-linear embedding of `InterpolationRKHS hk θ` into `Lp ℂ 2 sys.μDual` via
`f̂ / |kHat| ^ ((1 - θ) / 2)`. -/
def toWeightedLpLinear : InterpolationRKHS hk θ →ₗ[ℝ] Lp ℂ 2 sys.μDual where
  toFun := toWeightedLp
  map_add' f g := by
    ext1
    filter_upwards [(f + g).toWeightedLp_ae_eq,
      Lp.coeFn_add f.toWeightedLp g.toWeightedLp,
      f.toWeightedLp_ae_eq, g.toWeightedLp_ae_eq,
      Lp.coeFn_add (sys.plancherelReal f.toLp) (sys.plancherelReal g.toLp)]
      with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    simp only [weightedFun_apply, fHat_apply, toLp_add, map_add, h5, Pi.add_apply, add_div]
  map_smul' c f := by
    ext1
    filter_upwards [(c • f).toWeightedLp_ae_eq,
      Lp.coeFn_smul c f.toWeightedLp,
      f.toWeightedLp_ae_eq,
      Lp.coeFn_smul c (sys.plancherelReal f.toLp)] with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    simp only [weightedFun_apply, fHat_apply, toLp_smul, map_smul, h4, Pi.smul_apply,
      mul_div_assoc, Complex.real_smul]

@[simp]
theorem toWeightedLpLinear_apply (f : InterpolationRKHS hk θ) :
    toWeightedLpLinear (hk := hk) (θ := θ) f = f.toWeightedLp := by rfl

/-- Real Hilbert inner product core on `InterpolationRKHS hk θ` induced by `toWeightedLp`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (InterpolationRKHS hk θ) where
  inner f g := RCLike.re ⟪f.toWeightedLp, g.toWeightedLp⟫_ℂ
  conj_inner_symm f g := by
    simp only [conj_trivial]
    rw [← inner_conj_symm]
    exact Complex.conj_re _
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact sq_nonneg _
  definite f hf := by
    have hnorm0 : ‖f.toWeightedLp‖ = 0 := by
      have hsq : ‖f.toWeightedLp‖ ^ 2 = 0 := by rwa [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact sq_eq_zero_iff.mp hsq
    have hzero : f.toWeightedLp = (0 : InterpolationRKHS hk θ).toWeightedLp := by
      rw [norm_eq_zero.mp hnorm0, ← toWeightedLpLinear_apply, toWeightedLpLinear.map_zero]
    exact toWeightedLp_injective hzero
  add_left f g h := by
    simp only [← toWeightedLpLinear_apply, map_add, inner_add_left]
  smul_left f g c := by
    simp only [← toWeightedLpLinear_apply, map_smul, RCLike.re_to_complex, conj_trivial]
    have hc : c • toWeightedLpLinear f = (c : ℂ) • toWeightedLpLinear f := by
      rw [← algebraMap_smul ℂ c]; rfl
    rw [hc, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- Normed additive group structure on `InterpolationRKHS hk θ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (InterpolationRKHS hk θ) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `InterpolationRKHS hk θ`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (InterpolationRKHS hk θ) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

theorem inner_def (f g : InterpolationRKHS hk θ) :
    ⟪f, g⟫_ℝ = RCLike.re ⟪f.toWeightedLp, g.toWeightedLp⟫_ℂ := by rfl

theorem norm_eq_toWeightedLp (f : InterpolationRKHS hk θ) :
    ‖f‖ = ‖f.toWeightedLp‖ := by
  have hsq : ‖f‖ ^ 2 = ‖f.toWeightedLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_def, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Linear isometric embedding of `InterpolationRKHS hk θ` into `Lp ℂ 2 sys.μDual`. -/
def toWeightedLpIsometry : InterpolationRKHS hk θ →ₗᵢ[ℝ] Lp ℂ 2 sys.μDual where
  toLinearMap := toWeightedLpLinear
  norm_map' f := (norm_eq_toWeightedLp f).symm

@[simp]
theorem toWeightedLpIsometry_apply (f : InterpolationRKHS hk θ) :
    toWeightedLpIsometry (hk := hk) (θ := θ) f = f.toWeightedLp := by rfl

/-- Spectral integral formula `‖f‖² = ∫ ‖f̂(ξ)‖² / |kHat(ξ)| ^ (1 - θ) dξ` for the squared norm on
`InterpolationRKHS hk θ`. -/
theorem norm_sq_eq_integral (f : InterpolationRKHS hk θ) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f.fHat ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ) ∂sys.μDual := by
  rw [norm_eq_toWeightedLp, norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [f.toWeightedLp_ae_eq] with ξ hξ
  rw [hξ, ← norm_sq_eq_re_inner (𝕜 := ℂ), weightedFun_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), div_pow, rpow_half_sq]

private lemma memLp_mulWeight (hk : IsStationaryKernel sys k kHat) {θ : ℝ} (hθ : θ ≤ 1)
    (g : Lp ℂ 2 sys.μDual) :
    MemLp (fun ξ ↦ ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ) * (g : Dual → ℂ) ξ) 2 sys.μDual := by
  obtain ⟨C, hC0, hC_ae⟩ := hk.exists_ae_le
  let B : ℝ := (C + 1) ^ ((1 - θ) / 2)
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  have hm_w : AEStronglyMeasurable
      (fun ξ ↦ ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ)) sys.μDual :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuous_abs.measurable.comp_aemeasurable
        hk.memLp_one.aestronglyMeasurable.aemeasurable).pow_const _).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm (hm_w.mul (Lp.aestronglyMeasurable g))).mpr ?_
  have hg_int : Integrable (fun ξ ↦ ‖(g : Dual → ℂ) ξ‖ ^ 2) sys.μDual :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  refine (hg_int.const_mul (B ^ 2)).mono' ((hm_w.mul (Lp.aestronglyMeasurable g)).norm.pow 2) ?_
  filter_upwards [hC_ae, hk.ae_nonneg] with ξ hle hnn
  rw [Pi.zero_apply] at hnn
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.mul_apply]
  rw [norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have habs : |kHat ξ| ≤ C + 1 := by
    rw [abs_of_nonneg hnn]; linarith
  have hw_le : |kHat ξ| ^ ((1 - θ) / 2) ≤ B :=
    Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hw_le 2) (sq_nonneg _)

/-- Completeness of `InterpolationRKHS hk θ` for `θ ≤ 1`. -/
theorem completeSpace_of_le_one (hθ : θ ≤ 1) : CompleteSpace (InterpolationRKHS hk θ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hwc : CauchySeq (fun n ↦ toWeightedLpIsometry (hk := hk) (θ := θ) (f n)) :=
    toWeightedLpIsometry.isometry.uniformContinuous.comp_cauchySeq hf
  obtain ⟨ψ, hψ_lim⟩ := cauchySeq_tendsto_of_complete hwc
  obtain ⟨C, hC0, hC_ae⟩ := hk.exists_ae_le
  let B : ℝ := (C + 1) ^ ((1 - θ) / 2)
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  let mulWFun (g : Lp ℂ 2 sys.μDual) : Lp ℂ 2 sys.μDual := (memLp_mulWeight hk hθ g).toLp _
  let mulW : Lp ℂ 2 sys.μDual →L[ℝ] Lp ℂ 2 sys.μDual :=
    LinearMap.mkContinuous
      { toFun := mulWFun
        map_add' g₁ g₂ := by
          ext1
          filter_upwards [(memLp_mulWeight hk hθ (g₁ + g₂)).coeFn_toLp,
            Lp.coeFn_add (mulWFun g₁) (mulWFun g₂),
            (memLp_mulWeight hk hθ g₁).coeFn_toLp, (memLp_mulWeight hk hθ g₂).coeFn_toLp,
            Lp.coeFn_add g₁ g₂] with ξ h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, mul_add, h2, Pi.add_apply, h3, h4]
        map_smul' c g := by
          ext1
          filter_upwards [(memLp_mulWeight hk hθ (c • g)).coeFn_toLp,
            Lp.coeFn_smul c (mulWFun g),
            (memLp_mulWeight hk hθ g).coeFn_toLp, Lp.coeFn_smul c g] with ξ h1 h2 h3 h4
          rw [RingHom.id_apply, h1, h4, Pi.smul_apply, Complex.real_smul, mul_left_comm, h2,
            Pi.smul_apply, h3, Complex.real_smul] }
      B (fun g ↦ by
        have hsq : ‖mulWFun g‖ ^ 2 ≤ (B * ‖g‖) ^ 2 := by
          rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
            MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
            ← integral_re (MeasureTheory.L2.integrable_inner _ _),
            ← integral_re (MeasureTheory.L2.integrable_inner _ _), ← integral_const_mul]
          refine integral_mono_ae (MeasureTheory.L2.integrable_inner _ _).re
            ((MeasureTheory.L2.integrable_inner _ _).re.const_mul (B ^ 2)) ?_
          filter_upwards [(memLp_mulWeight hk hθ g).coeFn_toLp, hC_ae, hk.ae_nonneg]
            with ξ hξ hle hnn
          rw [Pi.zero_apply] at hnn
          rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)]
          change ‖(mulWFun g : Dual → ℂ) ξ‖ ^ 2 ≤ B ^ 2 * ‖(g : Dual → ℂ) ξ‖ ^ 2
          rw [hξ, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have habs : |kHat ξ| ≤ C + 1 := by rw [abs_of_nonneg hnn]; linarith
          have hw_le : |kHat ξ| ^ ((1 - θ) / 2) ≤ B :=
            Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hw_le 2) (sq_nonneg _)
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).mp hsq)
  have hmul_lim : Filter.Tendsto (fun n ↦ mulW (toWeightedLpIsometry (hk := hk) (θ := θ) (f n)))
      Filter.atTop (𝓝 (mulW ψ)) :=
    (mulW.continuous.tendsto ψ).comp hψ_lim
  have hmul_eq (n : ℕ) : mulW (toWeightedLpIsometry (hk := hk) (θ := θ) (f n)) =
      sys.plancherelReal (f n).toLp := by
    ext1
    change (mulWFun (toWeightedLpIsometry (hk := hk) (θ := θ) (f n)) : Dual → ℂ) =ᵐ[sys.μDual] _
    by_cases hθ1 : θ = 1
    · have h10 : 1 - θ = 0 := sub_eq_zero.mpr hθ1.symm
      filter_upwards [(memLp_mulWeight hk hθ (toWeightedLpIsometry (f n))).coeFn_toLp,
        (f n).toWeightedLp_ae_eq] with ξ h1 h2
      rw [h1, toWeightedLpIsometry_apply, h2, weightedFun_apply, fHat_apply, h10]
      simp
    · filter_upwards [(memLp_mulWeight hk hθ (toWeightedLpIsometry (f n))).coeFn_toLp,
        (f n).toWeightedLp_ae_eq, (f n).vanish_ae hθ1] with ξ h1 h2 hvan
      rw [h1, toWeightedLpIsometry_apply, h2, weightedFun_apply, fHat_apply]
      by_cases hk0 : kHat ξ = 0
      · have hexp : (1 - θ) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hθ1)) two_ne_zero
        rw [hk0, abs_zero, Real.zero_rpow hexp, Complex.ofReal_zero, zero_mul, hvan hk0]
      · have hpos : 0 < |kHat ξ| ^ ((1 - θ) / 2) :=
          Real.rpow_pos_of_pos (abs_pos.mpr hk0) _
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
  simp_rw [hmul_eq] at hmul_lim
  obtain ⟨ns, -, hns_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hmul_lim).exists_seq_tendsto_ae
  let _ := sys.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys.μDual sys.μDual :=
    Measure.measurePreserving_inv sys.μDual
  have hns_inv_ae : ∀ᵐ ξ ∂sys.μDual,
      Filter.Tendsto (fun k ↦ (sys.plancherelReal (f (ns k)).toLp : Dual → ℂ) ξ⁻¹)
        Filter.atTop (𝓝 ((mulW ψ : Dual → ℂ) ξ⁻¹)) :=
    hmp.quasiMeasurePreserving.tendsto_ae.eventually hns_ae
  have hinv_symm : (fun ξ ↦ (mulW ψ : Dual → ℂ) ξ⁻¹) =ᵐ[sys.μDual]
      fun ξ ↦ star ((mulW ψ : Dual → ℂ) ξ) := by
    have hae_step : ∀ᵐ ξ ∂sys.μDual, ∀ k : ℕ,
        (sys.plancherelReal (f (ns k)).toLp : Dual → ℂ) ξ⁻¹ =
          star ((sys.plancherelReal (f (ns k)).toLp : Dual → ℂ) ξ) :=
      ae_all_iff.mpr fun k ↦ sys.plancherelReal_inv_ae_eq_star (f (ns k)).toLp
    filter_upwards [hns_ae, hns_inv_ae, hae_step] with ξ h1 h2 hk_eq
    have h2' : Filter.Tendsto
        (fun k ↦ star ((sys.plancherelReal (f (ns k)).toLp : Dual → ℂ) ξ))
        Filter.atTop (𝓝 ((mulW ψ : Dual → ℂ) ξ⁻¹)) := by
      simpa only [hk_eq] using h2
    exact tendsto_nhds_unique h2' ((continuous_star.tendsto _).comp h1)
  obtain ⟨ms, -, hms_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hψ_lim).exists_seq_tendsto_ae
  have hvan_ψ : θ ≠ 1 → ∀ᵐ ξ ∂sys.μDual, kHat ξ = 0 → (ψ : Dual → ℂ) ξ = 0 := fun hθ1 ↦ by
    have hae_v : ∀ᵐ ξ ∂sys.μDual, ∀ k : ℕ,
        kHat ξ = 0 → (toWeightedLpIsometry (hk := hk) (θ := θ) (f (ms k)) : Dual → ℂ) ξ = 0 :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [(f (ms k)).toWeightedLp_ae_eq, (f (ms k)).vanish_ae hθ1]
          with ξ hξ hv hk0
        rw [toWeightedLpIsometry_apply, hξ, weightedFun_apply, fHat_apply, hv hk0, zero_div]
    filter_upwards [hms_ae, hae_v] with ξ h1 h2 hk0
    have h0 : (fun k ↦ (toWeightedLpIsometry (hk := hk) (θ := θ) (f (ms k)) : Dual → ℂ) ξ) =
        fun _ ↦ 0 := funext fun k ↦ h2 k hk0
    rw [h0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨u, hu⟩ := sys.exists_plancherelReal_eq_of_inv_ae_eq_star (mulW ψ) hinv_symm
  have hvan : θ ≠ 1 → ∀ᵐ ξ ∂sys.μDual, kHat ξ = 0 →
      (sys.plancherelReal u : Dual → ℂ) ξ = 0 := fun hθ1 ↦ by
    have hexp : (1 - θ) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hθ1)) two_ne_zero
    filter_upwards [(memLp_mulWeight hk hθ ψ).coeFn_toLp] with ξ hξ hk0
    rw [hu]
    change (mulWFun ψ : Dual → ℂ) ξ = 0
    rw [hξ, hk0, abs_zero, Real.zero_rpow hexp, Complex.ofReal_zero, zero_mul]
  have hdiv : Integrable
      (fun ξ ↦ ‖(sys.plancherelReal u : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ)) sys.μDual := by
    have hψ_sq : Integrable (fun ξ ↦ ‖(ψ : Dual → ℂ) ξ‖ ^ 2) sys.μDual :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
    refine hψ_sq.congr ?_
    by_cases hθ1 : θ = 1
    · filter_upwards [(memLp_mulWeight hk hθ ψ).coeFn_toLp] with ξ hξ
      rw [hu]
      change ‖(ψ : Dual → ℂ) ξ‖ ^ 2 = ‖(mulWFun ψ : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ)
      rw [hξ, hθ1]
      simp
    · filter_upwards [(memLp_mulWeight hk hθ ψ).coeFn_toLp, hvan_ψ hθ1] with ξ hξ hv
      rw [hu]
      change ‖(ψ : Dual → ℂ) ξ‖ ^ 2 = ‖(mulWFun ψ : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ)
      rw [hξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_pow, rpow_half_sq]
      by_cases hk0 : kHat ξ = 0
      · have hexp : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ1)
        simp [hk0, hv hk0, Real.zero_rpow hexp]
      · have hpos : 0 < |kHat ξ| ^ (1 - θ) := Real.rpow_pos_of_pos (abs_pos.mpr hk0) _
        rw [mul_div_cancel_left₀ _ hpos.ne']
  let f₀ : InterpolationRKHS hk θ := ⟨u, hvan, hdiv⟩
  have hf₀_w : toWeightedLpIsometry (hk := hk) (θ := θ) f₀ = ψ := by
    ext1
    by_cases hθ1 : θ = 1
    · filter_upwards [f₀.toWeightedLp_ae_eq, (memLp_mulWeight hk hθ ψ).coeFn_toLp] with ξ h1 h2
      rw [toWeightedLpIsometry_apply, h1, weightedFun_apply, fHat_apply]
      change (sys.plancherelReal u : Dual → ℂ) ξ / ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ) =
        (ψ : Dual → ℂ) ξ
      rw [hu]
      change (mulWFun ψ : Dual → ℂ) ξ / ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ) = (ψ : Dual → ℂ) ξ
      rw [h2, hθ1]
      simp
    · filter_upwards [f₀.toWeightedLp_ae_eq, (memLp_mulWeight hk hθ ψ).coeFn_toLp, hvan_ψ hθ1]
        with ξ h1 h2 hv
      rw [toWeightedLpIsometry_apply, h1, weightedFun_apply, fHat_apply]
      change (sys.plancherelReal u : Dual → ℂ) ξ / ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ) =
        (ψ : Dual → ℂ) ξ
      rw [hu]
      change (mulWFun ψ : Dual → ℂ) ξ / ((|kHat ξ| ^ ((1 - θ) / 2) : ℝ) : ℂ) = (ψ : Dual → ℂ) ξ
      rw [h2]
      by_cases hk0 : kHat ξ = 0
      · have hexp : (1 - θ) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hθ1)) two_ne_zero
        rw [hk0, abs_zero, Real.zero_rpow hexp, Complex.ofReal_zero, div_zero, hv hk0]
      · have hpos : 0 < |kHat ξ| ^ ((1 - θ) / 2) :=
          Real.rpow_pos_of_pos (abs_pos.mpr hk0) _
        rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  refine ⟨f₀, ?_⟩
  simpa only [Metric.tendsto_nhds, dist_eq_norm, ← map_sub,
    toWeightedLpIsometry.norm_map, ← hf₀_w] using hψ_lim

/-- Completeness of `InterpolationRKHS hk θ` for `θ ∈ [0, 1]`. -/
theorem completeSpace (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : CompleteSpace (InterpolationRKHS hk θ) :=
  completeSpace_of_le_one hθ.2

/-- Typeclass completeness instance for `InterpolationRKHS hk θ` when `[Fact (θ ≤ 1)]`. -/
instance instCompleteSpace [Fact (θ ≤ 1)] : CompleteSpace (InterpolationRKHS hk θ) :=
  completeSpace_of_le_one Fact.out

/-- Completeness of the `θ = 0` endpoint `InterpolationRKHS hk 0`. -/
instance instCompleteSpaceZero : CompleteSpace (InterpolationRKHS hk 0) :=
  completeSpace_of_le_one zero_le_one

/-- Completeness of the `θ = 1` endpoint `InterpolationRKHS hk 1`. -/
instance instCompleteSpaceOne : CompleteSpace (InterpolationRKHS hk 1) :=
  completeSpace_of_le_one le_rfl

private def equivZeroToFun (f : InterpolationRKHS hk 0) : StationaryRKHS hk :=
  ⟨{ toLp := f.toLp
     vanish_ae := f.vanish_ae zero_ne_one
     integrable_div := f.integrable_div.congr <| by
       filter_upwards [hk.ae_nonneg] with ξ hnn
       rw [Pi.zero_apply] at hnn
       rw [sub_zero, Real.rpow_one, abs_of_nonneg hnn] }⟩

private def equivZeroInvFun (g : StationaryRKHS hk) : InterpolationRKHS hk 0 where
  toLp := g.toSpectral.toLp
  vanish_ae _ := g.toSpectral.vanish_ae
  integrable_div := g.toSpectral.integrable_div.congr <| by
    filter_upwards [hk.ae_nonneg] with ξ hnn
    rw [Pi.zero_apply] at hnn
    rw [sub_zero, Real.rpow_one, abs_of_nonneg hnn]

/-- Linear isometric equivalence between the `θ = 0` interpolation space `InterpolationRKHS hk 0`
and `StationaryRKHS hk`. -/
def equivZero : InterpolationRKHS hk 0 ≃ₗᵢ[ℝ] StationaryRKHS hk :=
  LinearIsometryEquiv.ofBounds
    { toFun := equivZeroToFun
      invFun := equivZeroInvFun
      left_inv f := ext_toLp rfl
      right_inv g := StationaryRKHS.ext_toSpectral (SpectralRKHS.ext_toLp rfl)
      map_add' f g := StationaryRKHS.ext_toSpectral (SpectralRKHS.ext_toLp rfl)
      map_smul' c f := StationaryRKHS.ext_toSpectral (SpectralRKHS.ext_toLp rfl) }
    (fun f ↦ by
      have hsq : ‖equivZeroToFun f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [StationaryRKHS.norm_sq_eq_integral, norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hk.ae_nonneg] with ξ hnn
        rw [Pi.zero_apply] at hnn
        rw [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, fHat_apply, sub_zero, Real.rpow_one,
          abs_of_nonneg hnn]
        rfl
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)
    (fun g ↦ by
      have hsq : ‖equivZeroInvFun g‖ ^ 2 = ‖g‖ ^ 2 := by
        rw [norm_sq_eq_integral, StationaryRKHS.norm_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hk.ae_nonneg] with ξ hnn
        rw [Pi.zero_apply] at hnn
        rw [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, fHat_apply, sub_zero, Real.rpow_one,
          abs_of_nonneg hnn]
        rfl
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)

@[simp]
theorem equivZero_toLp (f : InterpolationRKHS hk 0) :
    (equivZero f).toLp = f.toLp := by
  rw [StationaryRKHS.toLp_def]
  rfl

@[simp]
theorem equivZero_symm_toLp (f : StationaryRKHS hk) :
    (equivZero.symm f).toLp = f.toLp :=
  (StationaryRKHS.toLp_def f).symm

private def equivOneInvFun (u : Lp ℝ 2 sys.μA) : InterpolationRKHS hk 1 where
  toLp := u
  vanish_ae h := False.elim (h rfl)
  integrable_div := by
    have h2 : Integrable (fun ξ ↦ ‖(sys.plancherelReal u : Dual → ℂ) ξ‖ ^ 2) sys.μDual :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
        (Lp.memLp (sys.plancherelReal u))
    exact h2.congr (Filter.Eventually.of_forall fun ξ ↦ by simp)

/-- Linear isometric equivalence between the `θ = 1` interpolation space `InterpolationRKHS hk 1`
and `Lp ℝ 2 sys.μA`. -/
def equivOne : InterpolationRKHS hk 1 ≃ₗᵢ[ℝ] Lp ℝ 2 sys.μA :=
  LinearIsometryEquiv.ofBounds
    { toFun f := f.toLp
      invFun := equivOneInvFun
      left_inv f := ext_toLp rfl
      right_inv u := rfl
      map_add' f g := rfl
      map_smul' c f := rfl }
    (fun f ↦ by
      have hsq : ‖f.toLp‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [← sys.plancherelReal.norm_map f.toLp, norm_sq_eq_re_inner (𝕜 := ℂ),
          MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _),
          norm_sq_eq_integral]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [← norm_sq_eq_re_inner (𝕜 := ℂ), fHat_apply, sub_self, Real.rpow_zero, div_one]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)
    (fun u ↦ by
      have hsq : ‖(equivOneInvFun (hk := hk) u)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_sq_eq_integral, ← sys.plancherelReal.norm_map u, norm_sq_eq_re_inner (𝕜 := ℂ),
          MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [← norm_sq_eq_re_inner (𝕜 := ℂ), fHat_apply, sub_self, Real.rpow_zero, div_one]
        rfl
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)

@[simp]
theorem equivOne_apply (f : InterpolationRKHS hk 1) :
    equivOne f = f.toLp := by rfl

@[simp]
theorem equivOne_symm_toLp (u : Lp ℝ 2 sys.μA) :
    ((equivOne (hk := hk)).symm u).toLp = u := by rfl

private lemma essSup_ae_le (hk : IsStationaryKernel sys k kHat) :
    ∀ᵐ ξ ∂sys.μDual, kHat ξ ≤ (eLpNormEssSup kHat sys.μDual).toReal := by
  have hlt : eLpNormEssSup kHat sys.μDual < ⊤ := by
    rw [← eLpNorm_exponent_top hk.memLp_one.aestronglyMeasurable]
    exact hk.memLp_top.eLpNorm_lt_top
  filter_upwards [ae_le_eLpNormEssSup (f := kHat) (μ := sys.μDual)] with ξ hξ
  exact (le_abs_self (kHat ξ)).trans
    ((ENNReal.toReal_le_toReal (ne_of_lt (hξ.trans_lt hlt)) hlt.ne).mpr hξ)

private lemma rpow_half_mul_self {C : ℝ} (hC : 0 ≤ C) (s : ℝ) :
    (C ^ (s / 2)) ^ 2 = C ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
  congr 1
  ring

private lemma ofStationaryRKHS_integrable_and_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (f : StationaryRKHS hk) :
    Integrable (fun ξ ↦ ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ))
      sys.μDual ∧
    ∫ ξ, ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ) ∂sys.μDual ≤
      ((eLpNormEssSup kHat sys.μDual).toReal ^ (θ / 2) * ‖f‖) ^ 2 := by
  let C : ℝ := (eLpNormEssSup kHat sys.μDual).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hdom : Integrable
      (fun ξ ↦ C ^ θ * (‖(sys.plancherelReal f.toSpectral.toLp : Dual → ℂ) ξ‖ ^ 2 / kHat ξ))
      sys.μDual :=
    f.toSpectral.integrable_div.const_mul (C ^ θ)
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ))
      sys.μDual := by
    have hnum : AEStronglyMeasurable
        (fun ξ ↦ ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2) sys.μDual :=
      (Lp.aestronglyMeasurable _).norm.pow 2
    have hden : AEMeasurable (fun ξ ↦ |kHat ξ| ^ (1 - θ)) sys.μDual :=
      (continuous_abs.measurable.comp_aemeasurable
        hk.memLp_one.aestronglyMeasurable.aemeasurable).pow_const _
    exact ((measurable_fst.div measurable_snd).comp_aemeasurable
      (hnum.aemeasurable.prodMk hden)).aestronglyMeasurable
  have hae_le : ∀ᵐ ξ ∂sys.μDual,
      ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ) ≤
        C ^ θ * (‖(sys.plancherelReal f.toSpectral.toLp : Dual → ℂ) ξ‖ ^ 2 / kHat ξ) := by
    filter_upwards [essSup_ae_le hk, hk.ae_nonneg, f.toSpectral.vanish_ae] with ξ hle hnn hvan
    rw [Pi.zero_apply] at hnn
    rw [← StationaryRKHS.toLp_def]
    by_cases hk0 : kHat ξ = 0
    · rw [StationaryRKHS.toLp_def, hvan hk0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        mul_zero, le_refl]
    · have hkpos : 0 < kHat ξ := lt_of_le_of_ne hnn (Ne.symm hk0)
      rw [abs_of_pos hkpos]
      have hpow : kHat ξ ^ θ * kHat ξ ^ (1 - θ) = kHat ξ := by
        rw [← Real.rpow_add hkpos, add_sub_cancel, Real.rpow_one]
      have heq : ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / kHat ξ ^ (1 - θ) =
          kHat ξ ^ θ * (‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / kHat ξ) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hkpos _).ne', mul_right_comm, hpow,
          mul_div_cancel₀ _ hkpos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hkpos.le hle hθ.1)
        (div_nonneg (sq_nonneg _) hkpos.le)
  have hint : Integrable
      (fun ξ ↦ ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ)) sys.μDual :=
    hdom.mono' hmeas (hae_le.mono fun ξ hξ ↦ by
      rwa [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))])
  refine ⟨hint, ?_⟩
  calc ∫ ξ, ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / |kHat ξ| ^ (1 - θ) ∂sys.μDual
      ≤ ∫ ξ, C ^ θ * (‖(sys.plancherelReal f.toSpectral.toLp : Dual → ℂ) ξ‖ ^ 2 / kHat ξ)
          ∂sys.μDual := integral_mono_ae hint hdom hae_le
    _ = C ^ θ * ‖f‖ ^ 2 := by
        rw [integral_const_mul, StationaryRKHS.norm_sq_eq_integral]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        rw [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def]
    _ = (C ^ (θ / 2) * ‖f‖) ^ 2 := by rw [mul_pow, rpow_half_mul_self hC0]

private def ofStationaryRKHSFun (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : StationaryRKHS hk) :
    InterpolationRKHS hk θ where
  toLp := f.toLp
  vanish_ae _ := by
    rw [StationaryRKHS.toLp_def]
    exact f.toSpectral.vanish_ae
  integrable_div := (ofStationaryRKHS_integrable_and_le hθ f).1

/-- Continuous linear inclusion `StationaryRKHS hk →L[ℝ] InterpolationRKHS hk θ` for
`θ ∈ [0, 1]`. -/
def ofStationaryRKHS (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    StationaryRKHS hk →L[ℝ] InterpolationRKHS hk θ :=
  LinearMap.mkContinuous
    { toFun := ofStationaryRKHSFun hθ
      map_add' f g := ext_toLp (StationaryRKHS.toLp_add f g)
      map_smul' c f := ext_toLp (StationaryRKHS.toLp_smul c f) }
    ((eLpNormEssSup kHat sys.μDual).toReal ^ (θ / 2))
    (fun f ↦ by
      have hC0 : 0 ≤ (eLpNormEssSup kHat sys.μDual).toReal ^ (θ / 2) :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      have hsq : ‖ofStationaryRKHSFun hθ f‖ ^ 2 ≤
          ((eLpNormEssSup kHat sys.μDual).toReal ^ (θ / 2) * ‖f‖) ^ 2 := by
        have htoLp : (ofStationaryRKHSFun hθ f).toLp = f.toLp := rfl
        rw [norm_sq_eq_integral]
        simp_rw [fHat_apply, htoLp]
        exact (ofStationaryRKHS_integrable_and_le hθ f).2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp hsq)

@[simp]
theorem ofStationaryRKHS_toLp (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : StationaryRKHS hk) :
    (ofStationaryRKHS hθ f).toLp = f.toLp := by rfl

/-- Pointwise norm bound for the inclusion `StationaryRKHS hk →L[ℝ] InterpolationRKHS hk θ`. -/
theorem norm_ofStationaryRKHS_apply_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : StationaryRKHS hk) :
    ‖ofStationaryRKHS hθ f‖ ≤ (eLpNormEssSup kHat sys.μDual).toReal ^ (θ / 2) * ‖f‖ :=
  (ofStationaryRKHS hθ).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg ENNReal.toReal_nonneg _) _) f

/-- Operator norm bound for the inclusion `StationaryRKHS hk →L[ℝ] InterpolationRKHS hk θ`. -/
theorem norm_ofStationaryRKHS_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖ofStationaryRKHS (hk := hk) hθ‖ ≤ (eLpNormEssSup kHat sys.μDual).toReal ^ (θ / 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg ENNReal.toReal_nonneg _) _

/-- Pointwise `L²(A)` norm bound for `f : InterpolationRKHS hk θ` when `θ ∈ [0, 1]`. -/
theorem norm_toLp_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : InterpolationRKHS hk θ) :
    ‖f.toLp‖ ≤ (eLpNormEssSup kHat sys.μDual).toReal ^ ((1 - θ) / 2) * ‖f‖ := by
  let C : ℝ := (eLpNormEssSup kHat sys.μDual).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hCR : 0 ≤ C ^ ((1 - θ) / 2) := Real.rpow_nonneg hC0 _
  have hsq : ‖f.toLp‖ ^ 2 ≤ (C ^ ((1 - θ) / 2) * ‖f‖) ^ 2 := by
    rw [mul_pow, rpow_half_mul_self hC0, ← sys.plancherelReal.norm_map f.toLp,
      norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _), norm_sq_eq_integral]
    simp_rw [fHat_apply]
    rw [← integral_const_mul]
    refine integral_mono_ae (MeasureTheory.L2.integrable_inner _ _).re
      (f.integrable_div.const_mul (C ^ (1 - θ))) ?_
    by_cases hθ1 : θ = 1
    · have h10 : 1 - θ = 0 := sub_eq_zero.mpr hθ1.symm
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      dsimp only
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ), h10, Real.rpow_zero, Real.rpow_zero, one_mul, div_one]
    · filter_upwards [essSup_ae_le hk, hk.ae_nonneg, f.vanish_ae hθ1] with ξ hle hnn hvan
      rw [Pi.zero_apply] at hnn
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
      by_cases hk0 : kHat ξ = 0
      · rw [hvan hk0]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          mul_zero, le_refl]
      · have hkpos : 0 < kHat ξ := lt_of_le_of_ne hnn (Ne.symm hk0)
        rw [abs_of_pos hkpos]
        have heq : ‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 =
            kHat ξ ^ (1 - θ) *
              (‖(sys.plancherelReal f.toLp : Dual → ℂ) ξ‖ ^ 2 / kHat ξ ^ (1 - θ)) := by
          rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hkpos _).ne']
        conv_lhs => rw [heq]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hkpos.le hle (sub_nonneg.mpr hθ.2))
          (div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hkpos _).le)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCR (norm_nonneg _))).mp hsq

/-- Continuous linear inclusion `InterpolationRKHS hk θ →L[ℝ] Lp ℝ 2 sys.μA` for `θ ∈ [0, 1]`. -/
def toLpCLM (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    InterpolationRKHS hk θ →L[ℝ] Lp ℝ 2 sys.μA :=
  LinearMap.mkContinuous
    { toFun := toLp
      map_add' := toLp_add
      map_smul' := toLp_smul }
    ((eLpNormEssSup kHat sys.μDual).toReal ^ ((1 - θ) / 2))
    (norm_toLp_le hθ)

@[simp]
theorem toLpCLM_apply (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : InterpolationRKHS hk θ) :
    toLpCLM hθ f = f.toLp := by rfl

/-- Pointwise norm bound for `toLpCLM`. -/
theorem norm_toLpCLM_apply_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : InterpolationRKHS hk θ) :
    ‖toLpCLM hθ f‖ ≤ (eLpNormEssSup kHat sys.μDual).toReal ^ ((1 - θ) / 2) * ‖f‖ :=
  norm_toLp_le hθ f

/-- Operator norm bound for `toLpCLM`. -/
theorem norm_toLpCLM_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖toLpCLM (hk := hk) hθ‖ ≤ (eLpNormEssSup kHat sys.μDual).toReal ^ ((1 - θ) / 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg ENNReal.toReal_nonneg _) _

end InterpolationRKHS

end InterpolationSpace

end Papers.arxiv_2608_04853
