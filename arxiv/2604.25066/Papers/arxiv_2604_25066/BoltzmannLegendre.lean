module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Cedeño-Pérez, Alexis E.
   López-Velázquez, "Invariant Measures in Hamiltonian Systems: The Analytical Foundations of
   Statistical Physics", arXiv:2604.25066 (v2), https://arxiv.org/abs/2604.25066. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.LaplaceMethod
public import Papers.arxiv_2604_25066.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Boltzmann's Principle, Legendre Transform Identities, and Laplace Asymptotics

This module formalizes Section 3 of `arXiv:2604.25066v2` (*Invariant Measures in Hamiltonian
Systems: The Analytical Foundations of Statistical Physics* by Luis A. Cedeño-Pérez and Alexis E.
López-Velázquez):

1. **Smooth Legendre evaluation** (`\label{EqLegendreEvaluada}`): evaluating the concave and convex
   Legendre transforms at a point `x₀ ∈ A` where `f'(x₀) = p`.
2. **Scaling and inversion of the Legendre transform** (Theorem 3.1): scaling by `a > 0`
   (`L_{xp}(f ∘ M_a)(p) = L_{x,p/a} f(p/a)`) and repaired inversion identities for `p > 0` and
   `p < 0`, together with convexity/concavity of strictly monotone inverses.
3. **Transformation of Boltzmann's Principle** (`\label{trans_feo}`, `\label{feo=ln(sup)}`):
   relating the concave Legendre transform of `S / k_B` at `β = (k_B T)⁻¹` to `-β F(T)` and
   `ln(sup_E Ω(E) e^{-β E})`.
4. **Half-line Laplace approximation** (Theorem 3.2, repaired): leading-order asymptotics on
   `(0, ∞)` for both nondegenerate boundary maxima (`E₀ = 0`, order `1`) and interior maxima
   (`E₀ > 0`, order `2`), built on `PaperLib.Analysis.Asymptotics.LaplaceMethod`.
5. **Asymptotic free energy equivalence and Gibbs factor rescaling**: proving `ln(β) / β → 0`,
   the asymptotic vanishing of `-(1/β) ln M(β) - (-(1/β) ln Z(β))`, its boundary instantiation for
   the canonical partition integral, and invariance under positive constant Gibbs rescalings.

## Main declarations

- `Papers.«arxiv-2604.25066».concaveLegendre_eq_of_hasDerivAt`,
  `Papers.«arxiv-2604.25066».convexLegendre_eq_of_hasDerivAt`
- `Papers.«arxiv-2604.25066».concaveLegendre_comp_mul`,
  `Papers.«arxiv-2604.25066».convexLegendre_comp_mul`,
  `Papers.«arxiv-2604.25066».concaveOn_preimage_mul_iff`,
  `Papers.«arxiv-2604.25066».legendreTransform_comp_mul`
- `Papers.«arxiv-2604.25066».convexOn_inv_of_concaveOn_strictMonoOn`,
  `Papers.«arxiv-2604.25066».concaveOn_inv_of_convexOn_strictMonoOn`,
  `Papers.«arxiv-2604.25066».convexLegendre_inv_of_pos`,
  `Papers.«arxiv-2604.25066».concaveLegendre_inv_of_pos`,
  `Papers.«arxiv-2604.25066».concaveLegendre_inv_of_neg`,
  `Papers.«arxiv-2604.25066».convexLegendre_inv_of_neg`,
  `Papers.«arxiv-2604.25066».legendreTransform_inv_of_strictMonoOn_concaveOn`
- `Papers.«arxiv-2604.25066».boltzmann_legendre_freeEnergy`,
  `Papers.«arxiv-2604.25066».neg_beta_mul_helmholtzFreeEnergy_eq_log_sSup`
- `Papers.«arxiv-2604.25066».tendsto_laplaceIntegral_div_boundary_orderOne`,
  `Papers.«arxiv-2604.25066».tendsto_laplaceIntegral_div_interior_orderTwo`
- `Papers.«arxiv-2604.25066».tendsto_log_div_self_atTop`,
  `Papers.«arxiv-2604.25066».tendsto_freeEnergy_sub_neg_log_partition_zero`,
  `Papers.«arxiv-2604.25066».tendsto_freeEnergy_sub_neg_log_canonicalPartition_of_boundary`,
  `Papers.«arxiv-2604.25066».gibbsFactor_rescale`

## Source correspondence

- Section 3.1 (`\label{EqLegendreEvaluada}`, Eq. (9)): smooth Legendre evaluation
- Section 3.2, Theorem 3.1: scaling and inversion of the Legendre transform
- Section 3.2 (`\label{trans_feo}`, `\label{feo=ln(sup)}`, Eqs. (11)–(12)): Boltzmann's
  Principle transformation
- Section 3.2, Theorem 3.2: half-line Laplace approximation (repaired boundary and interior
  cases)
- Section 3.2–3.3: asymptotic free energy equivalence and Gibbs factor rescaling
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2604_25066

/-! ### 1. Smooth Legendre Evaluation Formula -/

section SmoothLegendre

private lemma concaveOn_le_add_deriv {A : Set ℝ} {f : ℝ → ℝ} {x₀ p : ℝ}
    (hf : ConcaveOn ℝ A f) (hx₀ : x₀ ∈ A) (hd : HasDerivAt f p x₀) {x : ℝ} (hx : x ∈ A) :
    f x ≤ f x₀ + p * (x - x₀) := by
  let g : ℝ → ℝ := fun t ↦ f (x₀ + t * (x - x₀))
  have hg_deriv : HasDerivAt g (p * (x - x₀)) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ x₀ + t * (x - x₀)) (x - x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x - x₀)).const_add x₀
    have hd' : HasDerivAt f p (x₀ + 0 * (x - x₀)) := by simpa using hd
    exact hd'.comp (0 : ℝ) haff
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - f x₀)) (𝓝[>] (0 : ℝ)) (𝓝 (p * (x - x₀))) := by
    simpa [g, slope_def_field, div_eq_inv_mul] using hg_deriv.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f x - f x₀ ≤ t⁻¹ * (g t - f x₀) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconc := hf.2 hx₀ hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hpt : (1 - t) • x₀ + t • x = x₀ + t * (x - x₀) := by simp only [smul_eq_mul]; ring
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconc
    have hmul : t * (f x - f x₀) ≤ g t - f x₀ := by dsimp [g]; linarith
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr ht.1).le
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hinv
  have hbound : f x - f x₀ ≤ p * (x - x₀) := ge_of_tendsto hlim hle
  linarith

/-- **Smooth concave Legendre evaluation**: if `f` is concave on `A` and differentiable at
`x₀ ∈ A` with `f'(x₀) = p`, then the supremum defining `concaveLegendre A f p` is attained at
`x₀`. -/
theorem concaveLegendre_eq_of_hasDerivAt {A : Set ℝ} {f : ℝ → ℝ} {x₀ p : ℝ}
    (hf : ConcaveOn ℝ A f) (hx₀ : x₀ ∈ A) (hd : HasDerivAt f p x₀) :
    concaveLegendre A f p = f x₀ - p * x₀ := by
  rw [concaveLegendre_def]
  have hmem : f x₀ - p * x₀ ∈ (fun x ↦ f x - p * x) '' A := ⟨x₀, hx₀, rfl⟩
  have hupper : ∀ y ∈ (fun x ↦ f x - p * x) '' A, y ≤ f x₀ - p * x₀ := by
    rintro _ ⟨x, hx, rfl⟩
    linarith [concaveOn_le_add_deriv hf hx₀ hd hx]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨f x₀ - p * x₀, hupper⟩ hmem)

/-- **Smooth convex Legendre evaluation**: if `f` is convex on `A` and differentiable at `x₀ ∈ A`
with `f'(x₀) = p`, then the infimum defining `convexLegendre A f p` is attained at `x₀`. -/
theorem convexLegendre_eq_of_hasDerivAt {A : Set ℝ} {f : ℝ → ℝ} {x₀ p : ℝ}
    (hf : ConvexOn ℝ A f) (hx₀ : x₀ ∈ A) (hd : HasDerivAt f p x₀) :
    convexLegendre A f p = f x₀ - p * x₀ := by
  rw [convexLegendre_def]
  have hmem : f x₀ - p * x₀ ∈ (fun x ↦ f x - p * x) '' A := ⟨x₀, hx₀, rfl⟩
  have hlower : ∀ y ∈ (fun x ↦ f x - p * x) '' A, f x₀ - p * x₀ ≤ y := by
    rintro _ ⟨x, hx, rfl⟩
    have hneg := concaveOn_le_add_deriv hf.neg hx₀ hd.neg hx
    simp only [Pi.neg_apply] at hneg
    linarith
  exact le_antisymm (csInf_le ⟨f x₀ - p * x₀, hlower⟩ hmem) (le_csInf ⟨_, hmem⟩ hlower)

end SmoothLegendre

/-! ### 2. Scaling and Inversion of the Legendre Transform -/

section ScalingAndInversion

private lemma image_comp_mul_sub_eq {A : Set ℝ} {f : ℝ → ℝ} {a p : ℝ} (ha : a ≠ 0) :
    (fun x ↦ f (a * x) - p * x) '' ((a * ·) ⁻¹' A) = (fun y ↦ f y - (p / a) * y) '' A := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨a * x, hx, ?_⟩
    field_simp [ha]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y / a, ?_, ?_⟩
    · change a * (y / a) ∈ A
      rwa [mul_div_cancel₀ y ha]
    · dsimp only
      rw [mul_div_cancel₀ y ha]
      field_simp [ha]

/-- **Scaling of the concave Legendre transform**: for `a > 0`,
`L^+_{xp}(f ∘ M_a)(p) = L^+_{x, p/a} f(p / a)`. -/
theorem concaveLegendre_comp_mul {A : Set ℝ} {f : ℝ → ℝ} {a p : ℝ} (ha : 0 < a) :
    concaveLegendre ((a * ·) ⁻¹' A) (fun x ↦ f (a * x)) p = concaveLegendre A f (p / a) := by
  rw [concaveLegendre_def, concaveLegendre_def, image_comp_mul_sub_eq ha.ne']

/-- **Scaling of the convex Legendre transform**: for `a > 0`,
`L^-_{xp}(f ∘ M_a)(p) = L^-_{x, p/a} f(p / a)`. -/
theorem convexLegendre_comp_mul {A : Set ℝ} {f : ℝ → ℝ} {a p : ℝ} (ha : 0 < a) :
    convexLegendre ((a * ·) ⁻¹' A) (fun x ↦ f (a * x)) p = convexLegendre A f (p / a) := by
  rw [convexLegendre_def, convexLegendre_def, image_comp_mul_sub_eq ha.ne']

/-- Scaling the argument by `a > 0` preserves concavity on the preimage domain. -/
theorem concaveOn_preimage_mul_iff {A : Set ℝ} {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    ConcaveOn ℝ ((a * ·) ⁻¹' A) (fun x ↦ f (a * x)) ↔ ConcaveOn ℝ A f := by
  constructor
  · intro hf
    refine ⟨fun x hx y hy u v hu hv huv ↦ ?_, fun x hx y hy u v hu hv huv ↦ ?_⟩
    · have hx' : x / a ∈ (a * ·) ⁻¹' A := by
        change a * (x / a) ∈ A; rwa [mul_div_cancel₀ x ha.ne']
      have hy' : y / a ∈ (a * ·) ⁻¹' A := by
        change a * (y / a) ∈ A; rwa [mul_div_cancel₀ y ha.ne']
      have hcomb : a * (u • (x / a) + v • (y / a)) ∈ A := hf.1 hx' hy' hu hv huv
      have hpt : a * (u • (x / a) + v • (y / a)) = u • x + v • y := by
        simp only [smul_eq_mul]; field_simp [ha.ne']
      rwa [hpt] at hcomb
    · have hx' : x / a ∈ (a * ·) ⁻¹' A := by
        change a * (x / a) ∈ A; rwa [mul_div_cancel₀ x ha.ne']
      have hy' : y / a ∈ (a * ·) ⁻¹' A := by
        change a * (y / a) ∈ A; rwa [mul_div_cancel₀ y ha.ne']
      have hineq := hf.2 hx' hy' hu hv huv
      dsimp only at hineq
      have hpt : a * (u • (x / a) + v • (y / a)) = u • x + v • y := by
        simp only [smul_eq_mul]; field_simp [ha.ne']
      rwa [hpt, mul_div_cancel₀ x ha.ne', mul_div_cancel₀ y ha.ne'] at hineq
  · intro hf
    refine ⟨fun x hx y hy u v hu hv huv ↦ ?_, fun x hx y hy u v hu hv huv ↦ ?_⟩
    · change a * (u • x + v • y) ∈ A
      have hpt : a * (u • x + v • y) = u • (a * x) + v • (a * y) := by
        simp only [smul_eq_mul]; ring
      rw [hpt]
      exact hf.1 hx hy hu hv huv
    · dsimp only
      have hpt : a * (u • x + v • y) = u • (a * x) + v • (a * y) := by
        simp only [smul_eq_mul]; ring
      rw [hpt]
      exact hf.2 hx hy hu hv huv

/-- **Scaling of the Legendre transform**: for any `a > 0`,
`L_{xp}(f ∘ M_a)(p) = L_{x, p/a} f(p / a)`. -/
theorem legendreTransform_comp_mul {A : Set ℝ} {f : ℝ → ℝ} {a p : ℝ} (ha : 0 < a) :
    legendreTransform ((a * ·) ⁻¹' A) (fun x ↦ f (a * x)) p = legendreTransform A f (p / a) := by
  by_cases hf : ConcaveOn ℝ A f
  · have hf' : ConcaveOn ℝ ((a * ·) ⁻¹' A) (fun x ↦ f (a * x)) :=
      (concaveOn_preimage_mul_iff ha).mpr hf
    rw [legendreTransform_of_concaveOn hf', legendreTransform_of_concaveOn hf]
    exact concaveLegendre_comp_mul ha
  · have hf' : ¬ ConcaveOn ℝ ((a * ·) ⁻¹' A) (fun x ↦ f (a * x)) :=
      fun h ↦ hf ((concaveOn_preimage_mul_iff ha).mp h)
    rw [legendreTransform_of_not_concaveOn hf', legendreTransform_of_not_concaveOn hf]
    exact convexLegendre_comp_mul ha

/-- The left inverse of a strictly increasing concave function on `A` is convex on `f '' A`
whenever `f '' A` is convex. -/
theorem convexOn_inv_of_concaveOn_strictMonoOn {A : Set ℝ} {f g : ℝ → ℝ}
    (hf : ConcaveOn ℝ A f) (hmono : StrictMonoOn f A) (hconv : Convex ℝ (f '' A))
    (hinv : ∀ x ∈ A, g (f x) = x) :
    ConvexOn ℝ (f '' A) g := by
  refine ⟨hconv, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ u v hu hv huv
  have hmem : u • f x₁ + v • f x₂ ∈ f '' A :=
    hconv ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hu hv huv
  rcases hmem with ⟨x, hx, hfx⟩
  have hcomb_mem : u • x₁ + v • x₂ ∈ A := hf.1 hx₁ hx₂ hu hv huv
  have hfle : f x ≤ f (u • x₁ + v • x₂) := by
    rw [hfx]
    exact hf.2 hx₁ hx₂ hu hv huv
  have hxle : x ≤ u • x₁ + v • x₂ := by
    by_contra hlt
    exact (not_lt_of_ge hfle) (hmono hcomb_mem hx (lt_of_not_ge hlt))
  rw [← hfx, hinv x hx, hinv x₁ hx₁, hinv x₂ hx₂]
  exact hxle

/-- The left inverse of a strictly increasing convex function on `A` is concave on `f '' A`
whenever `f '' A` is convex. -/
theorem concaveOn_inv_of_convexOn_strictMonoOn {A : Set ℝ} {f g : ℝ → ℝ}
    (hf : ConvexOn ℝ A f) (hmono : StrictMonoOn f A) (hconv : Convex ℝ (f '' A))
    (hinv : ∀ x ∈ A, g (f x) = x) :
    ConcaveOn ℝ (f '' A) g := by
  refine ⟨hconv, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ u v hu hv huv
  have hmem : u • f x₁ + v • f x₂ ∈ f '' A :=
    hconv ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hu hv huv
  rcases hmem with ⟨x, hx, hfx⟩
  have hcomb_mem : u • x₁ + v • x₂ ∈ A := hf.1 hx₁ hx₂ hu hv huv
  have hfle : f (u • x₁ + v • x₂) ≤ f x := by
    rw [hfx]
    exact hf.2 hx₁ hx₂ hu hv huv
  have hxle : u • x₁ + v • x₂ ≤ x := by
    by_contra hlt
    exact (not_lt_of_ge hfle) (hmono hx hcomb_mem (lt_of_not_ge hlt))
  rw [← hfx, hinv x hx, hinv x₁ hx₁, hinv x₂ hx₂]
  exact hxle

private lemma sInf_mul_image_of_neg {S : Set ℝ} {c : ℝ} (hc : c < 0) (hS : S.Nonempty)
    (hbdd : BddAbove S) :
    sInf ((c * ·) '' S) = c * sSup S := by
  have hne : ((c * ·) '' S).Nonempty := hS.image _
  have hlb : c * sSup S ∈ lowerBounds ((c * ·) '' S) := by
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonpos_left (le_csSup hbdd hy) hc.le
  refine le_antisymm ?_ (le_csInf hne hlb)
  have hub : sInf ((c * ·) '' S) / c ∈ upperBounds S := by
    intro y hy
    have hle : sInf ((c * ·) '' S) ≤ c * y := csInf_le ⟨c * sSup S, hlb⟩ ⟨y, hy, rfl⟩
    exact (le_div_iff_of_neg' hc).mpr hle
  have hsup_le : sSup S ≤ sInf ((c * ·) '' S) / c := csSup_le hS hub
  have hmul := mul_le_mul_of_nonpos_left hsup_le hc.le
  rwa [mul_div_cancel₀ _ hc.ne] at hmul

private lemma sSup_mul_image_of_neg {S : Set ℝ} {c : ℝ} (hc : c < 0) (hS : S.Nonempty)
    (hbdd : BddBelow S) :
    sSup ((c * ·) '' S) = c * sInf S := by
  have hne : ((c * ·) '' S).Nonempty := hS.image _
  have hub : c * sInf S ∈ upperBounds ((c * ·) '' S) := by
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonpos_left (csInf_le hbdd hy) hc.le
  refine le_antisymm (csSup_le hne hub) ?_
  have hlb : sSup ((c * ·) '' S) / c ∈ lowerBounds S := by
    intro y hy
    have hle : c * y ≤ sSup ((c * ·) '' S) := le_csSup ⟨c * sInf S, hub⟩ ⟨y, hy, rfl⟩
    exact (div_le_iff_of_neg' hc).mpr hle
  have hle_inf : sSup ((c * ·) '' S) / c ≤ sInf S := le_csInf hS hlb
  have hmul := mul_le_mul_of_nonpos_left hle_inf hc.le
  rwa [mul_div_cancel₀ _ hc.ne] at hmul

private lemma sSup_mul_image_of_pos {S : Set ℝ} {c : ℝ} (hc : 0 < c) (hS : S.Nonempty)
    (hbdd : BddAbove S) :
    sSup ((c * ·) '' S) = c * sSup S := by
  have hne : ((c * ·) '' S).Nonempty := hS.image _
  have hub : c * sSup S ∈ upperBounds ((c * ·) '' S) := by
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hc.le
  refine le_antisymm (csSup_le hne hub) ?_
  have hub' : sSup ((c * ·) '' S) / c ∈ upperBounds S := by
    intro y hy
    have hle : c * y ≤ sSup ((c * ·) '' S) := le_csSup ⟨c * sSup S, hub⟩ ⟨y, hy, rfl⟩
    exact (le_div_iff₀' hc).mpr hle
  have hsup_le : sSup S ≤ sSup ((c * ·) '' S) / c := csSup_le hS hub'
  have hmul := mul_le_mul_of_nonneg_left hsup_le hc.le
  rwa [mul_div_cancel₀ _ hc.ne'] at hmul

private lemma sInf_mul_image_of_pos {S : Set ℝ} {c : ℝ} (hc : 0 < c) (hS : S.Nonempty)
    (hbdd : BddBelow S) :
    sInf ((c * ·) '' S) = c * sInf S := by
  have hne : ((c * ·) '' S).Nonempty := hS.image _
  have hlb : c * sInf S ∈ lowerBounds ((c * ·) '' S) := by
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd hy) hc.le
  refine le_antisymm ?_ (le_csInf hne hlb)
  have hlb' : sInf ((c * ·) '' S) / c ∈ lowerBounds S := by
    intro y hy
    have hle : sInf ((c * ·) '' S) ≤ c * y := csInf_le ⟨c * sInf S, hlb⟩ ⟨y, hy, rfl⟩
    exact (div_le_iff₀' hc).mpr hle
  have hle_inf : sInf ((c * ·) '' S) / c ≤ sInf S := le_csInf hS hlb'
  have hmul := mul_le_mul_of_nonneg_left hle_inf hc.le
  rwa [mul_div_cancel₀ _ hc.ne'] at hmul

private lemma image_inv_sub_eq {A : Set ℝ} {f g : ℝ → ℝ} {p : ℝ} (hp : p ≠ 0)
    (hinv : ∀ x ∈ A, g (f x) = x) :
    (fun y ↦ g y - p * y) '' (f '' A) = (-p * ·) '' ((fun x ↦ f x - (1 / p) * x) '' A) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨f x - (1 / p) * x, ⟨x, hx, rfl⟩, ?_⟩
    dsimp only
    rw [hinv x hx]
    field_simp [hp]
    ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    dsimp only
    rw [hinv x hx]
    field_simp [hp]
    ring

/-- **Legendre inversion (convex-from-concave, `p > 0`)**:
for `p > 0` and a left inverse `g` of `f` on `A`,
`L^-_{yp} g(p) = -p * L^+_{x, 1/p} f(1 / p)`. -/
theorem convexLegendre_inv_of_pos {A : Set ℝ} {f g : ℝ → ℝ} {p : ℝ}
    (hA : A.Nonempty) (hp : 0 < p)
    (hbdd : BddAbove ((fun x ↦ f x - (1 / p) * x) '' A))
    (hinv : ∀ x ∈ A, g (f x) = x) :
    convexLegendre (f '' A) g p = -p * concaveLegendre A f (1 / p) := by
  rw [convexLegendre_def, concaveLegendre_def, image_inv_sub_eq hp.ne' hinv]
  exact sInf_mul_image_of_neg (neg_lt_zero.mpr hp) (hA.image _) hbdd

/-- **Legendre inversion (concave-from-convex, `p > 0`)**:
for `p > 0` and a left inverse `g` of `f` on `A`,
`L^+_{yp} g(p) = -p * L^-_{x, 1/p} f(1 / p)`. -/
theorem concaveLegendre_inv_of_pos {A : Set ℝ} {f g : ℝ → ℝ} {p : ℝ}
    (hA : A.Nonempty) (hp : 0 < p)
    (hbdd : BddBelow ((fun x ↦ f x - (1 / p) * x) '' A))
    (hinv : ∀ x ∈ A, g (f x) = x) :
    concaveLegendre (f '' A) g p = -p * convexLegendre A f (1 / p) := by
  rw [concaveLegendre_def, convexLegendre_def, image_inv_sub_eq hp.ne' hinv]
  exact sSup_mul_image_of_neg (neg_lt_zero.mpr hp) (hA.image _) hbdd

/-- **Legendre inversion (concave-from-concave, `p < 0`)**:
when `p < 0`, `-p > 0` preserves suprema rather than swapping them with infima, yielding
`L^+_{yp} g(p) = -p * L^+_{x, 1/p} f(1 / p)`. -/
theorem concaveLegendre_inv_of_neg {A : Set ℝ} {f g : ℝ → ℝ} {p : ℝ}
    (hA : A.Nonempty) (hp : p < 0)
    (hbdd : BddAbove ((fun x ↦ f x - (1 / p) * x) '' A))
    (hinv : ∀ x ∈ A, g (f x) = x) :
    concaveLegendre (f '' A) g p = -p * concaveLegendre A f (1 / p) := by
  rw [concaveLegendre_def, concaveLegendre_def, image_inv_sub_eq hp.ne hinv]
  exact sSup_mul_image_of_pos (neg_pos.mpr hp) (hA.image _) hbdd

/-- **Legendre inversion (convex-from-convex, `p < 0`)**:
when `p < 0`, `-p > 0` preserves infima, yielding
`L^-_{yp} g(p) = -p * L^-_{x, 1/p} f(1 / p)`. -/
theorem convexLegendre_inv_of_neg {A : Set ℝ} {f g : ℝ → ℝ} {p : ℝ}
    (hA : A.Nonempty) (hp : p < 0)
    (hbdd : BddBelow ((fun x ↦ f x - (1 / p) * x) '' A))
    (hinv : ∀ x ∈ A, g (f x) = x) :
    convexLegendre (f '' A) g p = -p * convexLegendre A f (1 / p) := by
  rw [convexLegendre_def, convexLegendre_def, image_inv_sub_eq hp.ne hinv]
  exact sInf_mul_image_of_pos (neg_pos.mpr hp) (hA.image _) hbdd

/-- **Inversion of `legendreTransform` (`p > 0`)**:
for `p > 0`, a concave function `f` on `A` whose left inverse `g` on `f '' A` is not concave
(e.g. a strictly convex inverse of a strictly increasing concave function) satisfies
`L_{yp} g(p) = -p * L_{x, 1/p} f(1 / p)`. -/
theorem legendreTransform_inv_of_strictMonoOn_concaveOn {A : Set ℝ} {f g : ℝ → ℝ} {p : ℝ}
    (hA : A.Nonempty) (hf_conc : ConcaveOn ℝ A f) (hg_not_conc : ¬ ConcaveOn ℝ (f '' A) g)
    (hp : 0 < p) (hbdd : BddAbove ((fun x ↦ f x - (1 / p) * x) '' A))
    (hinv : ∀ x ∈ A, g (f x) = x) :
    legendreTransform (f '' A) g p = -p * legendreTransform A f (1 / p) := by
  rw [legendreTransform_of_not_concaveOn hg_not_conc, legendreTransform_of_concaveOn hf_conc]
  exact convexLegendre_inv_of_pos hA hp hbdd hinv

end ScalingAndInversion

/-! ### 3. Boltzmann's Principle Transformation -/

section BoltzmannTransformation

/-- **Boltzmann's Principle transformation**:
with `β = 1 / (k_B T)` (`k_B, T > 0`) and `U(S(E)) = E` on `A`, the concave Legendre transform of
`S / k_B` at `β` equals `-β F(T)`, where `F(T) = helmholtzFreeEnergy (S '' A) U T`. -/
theorem boltzmann_legendre_freeEnergy {kB T β : ℝ} {S U : ℝ → ℝ} {A : Set ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hβ : β = 1 / (kB * T))
    (hA : A.Nonempty) (hinv : ∀ E ∈ A, U (S E) = E)
    (hbdd : BddAbove ((fun E ↦ S E / kB - β * E) '' A)) :
    concaveLegendre A (fun E ↦ S E / kB) β = -β * helmholtzFreeEnergy (S '' A) U T := by
  have hβ_pos : 0 < β := by rw [hβ]; positivity
  let As : Set ℝ := (kB * ·) ⁻¹' (S '' A)
  let U_scaled : ℝ → ℝ := fun s ↦ U (kB * s)
  have hAs_ne : As.Nonempty := by
    rcases hA with ⟨E, hE⟩
    refine ⟨S E / kB, ?_⟩
    change kB * (S E / kB) ∈ S '' A
    rw [mul_div_cancel₀ _ hkB.ne']
    exact ⟨E, hE, rfl⟩
  have hU_img : U_scaled '' As = A := by
    ext E
    constructor
    · rintro ⟨s, ⟨E', hE', hSE'⟩, rfl⟩
      dsimp only at hSE'
      change U (kB * s) ∈ A
      rw [← hSE', hinv E' hE']
      exact hE'
    · intro hE
      refine ⟨S E / kB, ?_, ?_⟩
      · change kB * (S E / kB) ∈ S '' A
        rw [mul_div_cancel₀ _ hkB.ne']
        exact ⟨E, hE, rfl⟩
      · change U (kB * (S E / kB)) = E
        rw [mul_div_cancel₀ _ hkB.ne', hinv E hE]
  have hU_inv : ∀ s ∈ As, S (U_scaled s) / kB = s := by
    rintro s ⟨E, hE, hSE⟩
    dsimp only at hSE
    change S (U (kB * s)) / kB = s
    rw [← hSE, hinv E hE, hSE, mul_div_cancel_left₀ s hkB.ne']
  have hbdd_below : BddBelow ((fun s ↦ U_scaled s - (1 / β) * s) '' As) := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨-(1 / β) * M, ?_⟩
    rintro _ ⟨s, ⟨E, hE, hSE⟩, rfl⟩
    dsimp only at hSE ⊢
    have hE_le : S E / kB - β * E ≤ M := hM ⟨E, hE, rfl⟩
    have hs_eq : s = S E / kB := by
      field_simp [hkB.ne']
      linarith
    have hU_eq : U_scaled s = E := by
      change U (kB * s) = E
      rw [← hSE, hinv E hE]
    have hident : U_scaled s - (1 / β) * s = -(1 / β) * (S E / kB - β * E) := by
      rw [hU_eq, hs_eq]
      field_simp [hβ_pos.ne']
      ring
    rw [hident]
    exact mul_le_mul_of_nonpos_left hE_le (neg_nonpos.mpr (by positivity))
  have hT_eq : (1 / β) / kB = T := by
    rw [hβ]
    field_simp [hkB.ne', hT.ne']
  calc concaveLegendre A (fun E ↦ S E / kB) β
      = concaveLegendre (U_scaled '' As) (fun E ↦ S E / kB) β := by rw [hU_img]
    _ = -β * convexLegendre As U_scaled (1 / β) :=
        concaveLegendre_inv_of_pos hAs_ne hβ_pos hbdd_below hU_inv
    _ = -β * convexLegendre (S '' A) U ((1 / β) / kB) := by
        rw [convexLegendre_comp_mul hkB]
    _ = -β * helmholtzFreeEnergy (S '' A) U T := by
        rw [hT_eq, helmholtzFreeEnergy_def]

/-- **Free energy as logarithm of the supremum**:
under Boltzmann's Principle `S(E) = k_B ln Ω(E)` with `Ω(E) > 0` on `A` and `U(S(E)) = E`,
`-β F(T) = ln(sup_{E ∈ A} Ω(E) e^{-β E})`. -/
theorem neg_beta_mul_helmholtzFreeEnergy_eq_log_sSup {kB T β : ℝ} {Ω U : ℝ → ℝ} {A : Set ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hβ : β = 1 / (kB * T))
    (hA : A.Nonempty) (hΩ_pos : ∀ E ∈ A, 0 < Ω E)
    (hinv : ∀ E ∈ A, U (boltzmannEntropy kB Ω E) = E)
    (hbdd : BddAbove ((fun E ↦ Ω E * Real.exp (-(β * E))) '' A)) :
    -β * helmholtzFreeEnergy (boltzmannEntropy kB Ω '' A) U T =
      Real.log (sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' A)) := by
  let W : Set ℝ := (fun E ↦ Ω E * Real.exp (-(β * E))) '' A
  have hW_ne : W.Nonempty := hA.image _
  have hW_pos : ∀ y ∈ W, 0 < y := by
    rintro _ ⟨E, hE, rfl⟩
    exact mul_pos (hΩ_pos E hE) (Real.exp_pos _)
  have hsup_pos : 0 < sSup W := by
    rcases hW_ne with ⟨y₀, hy₀⟩
    exact (hW_pos y₀ hy₀).trans_le (le_csSup hbdd hy₀)
  have hlog_eq : ∀ E ∈ A,
      boltzmannEntropy kB Ω E / kB - β * E = Real.log (Ω E * Real.exp (-(β * E))) := by
    intro E hE
    rw [boltzmannEntropy_def, mul_div_cancel_left₀ _ hkB.ne',
      Real.log_mul (hΩ_pos E hE).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have himg_eq : (fun E ↦ boltzmannEntropy kB Ω E / kB - β * E) '' A = Real.log '' W := by
    ext z
    constructor
    · rintro ⟨E, hE, rfl⟩
      exact ⟨Ω E * Real.exp (-(β * E)), ⟨E, hE, rfl⟩, (hlog_eq E hE).symm⟩
    · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
      exact ⟨E, hE, hlog_eq E hE⟩
  have hlog_bdd : BddAbove (Real.log '' W) := by
    refine ⟨Real.log (sSup W), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Real.log_le_log (hW_pos y hy) (le_csSup hbdd hy)
  have hbdd_S : BddAbove ((fun E ↦ boltzmannEntropy kB Ω E / kB - β * E) '' A) := by
    rwa [himg_eq]
  rw [← boltzmann_legendre_freeEnergy hkB hT hβ hA hinv hbdd_S, concaveLegendre_def, himg_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hW_ne.image Real.log) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact Real.log_le_log (hW_pos y hy) (le_csSup hbdd hy)
  · rw [Real.log_le_iff_le_exp hsup_pos]
    refine csSup_le hW_ne fun y hy ↦ ?_
    have hle : Real.log y ≤ sSup (Real.log '' W) := le_csSup hlog_bdd ⟨y, hy, rfl⟩
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log (hW_pos y hy)] at hexp

end BoltzmannTransformation

/-! ### 4. Half-Line Laplace's Approximation -/

section HalfLineLaplace

/-- **Half-line Laplace approximation (boundary maximum, order 1)**:
if `φ` attains its strict global maximum on `[0, b]` at `0` with `φ'_+(0) = φ' < 0` and stays at
least `η > 0` below `φ 0` on `(b, ∞)`, and `f` is right-continuous at `0` with `f 0 ≠ 0`, then
`laplaceIntegral f φ β / (-(1 / (β * φ')) * (f 0 * exp (β * φ 0))) → 1` as `β → ∞`. -/
theorem tendsto_laplaceIntegral_div_boundary_orderOne {f φ : ℝ → ℝ} {b φ' η : ℝ}
    (hb : 0 < b) (hφ' : φ' < 0) (hη : 0 < η)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 b))
    (hφ_max : ∀ E ∈ Set.Ioc 0 b, φ E < φ 0)
    (hφ_deriv : HasDerivWithinAt φ φ' (Set.Ici 0) 0)
    (hφ_tail : ∀ E ∈ Set.Ioi b, φ E ≤ φ 0 - η)
    (hφ_meas : AEMeasurable φ (volume.restrict (Set.Ioi b)))
    (hf_int : IntegrableOn (fun E ↦ f E * Real.exp (φ E)) (Set.Ioi 0) volume)
    (hf_int_loc : IntervalIntegrable f volume 0 b)
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hf0 : f 0 ≠ 0) :
    Tendsto
      (fun β ↦ laplaceIntegral f φ β / (-(1 / (β * φ')) * (f 0 * Real.exp (β * φ 0))))
      atTop (𝓝 1) := by
  let ϕ : ℝ → ℝ := -φ
  let D : ℝ → ℝ := fun β ↦ -(1 / (β * φ')) * (f 0 * Real.exp (β * φ 0))
  have hϕ_cont : ContinuousOn ϕ (Icc 0 b) := hφ_cont.neg
  have hϕ_min : ∀ E ∈ Ioc (0 : ℝ) b, ϕ 0 < ϕ E := fun E hE ↦ neg_lt_neg (hφ_max E hE)
  have hϕ_deriv : HasDerivWithinAt ϕ (-φ') (Ici 0) 0 := hφ_deriv.neg
  have hϕ'_pos : 0 < -φ' := neg_pos.mpr hφ'
  have hequiv := Asymptotics.isEquivalent_laplace_boundary_min hb hϕ_cont hϕ_min hϕ_deriv hϕ'_pos
    hf_int_loc hf_cont hf0
  have hD_eq : ∀ β : ℝ, (f 0 / (-φ')) * Real.exp (-β * ϕ 0) * β⁻¹ = D β := fun β ↦ by
    dsimp only [ϕ, D, Pi.neg_apply]
    rw [show -β * (-φ 0) = β * φ 0 by ring]
    ring
  have hD_ne : ∀ᶠ β : ℝ in atTop, D β ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ by
      dsimp only [D]
      exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero hβ.ne' hφ'.ne)))
        (mul_ne_zero hf0 (Real.exp_pos _).ne')
  have hhead_lim : Tendsto (fun β : ℝ ↦ (∫ E in (0 : ℝ)..b, Real.exp (-β * ϕ E) * f E) / D β)
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hD_ne).mp
      (hequiv.congr_right (Eventually.of_forall hD_eq))
  have htail_int1 : IntegrableOn (fun E ↦ Real.exp (-1 * ϕ E) • f E) (Ioi b) volume := by
    have hfun : (fun E ↦ Real.exp (-1 * ϕ E) • f E) = fun E ↦ f E * Real.exp (φ E) := by
      ext E; simp [ϕ, mul_comm]
    rw [hfun]
    exact hf_int.mono_set (Ioi_subset_Ioi hb.le)
  have htail_bound : ∀ E ∈ Ioi b, ϕ 0 + η ≤ ϕ E := fun E hE ↦ by
    dsimp only [ϕ, Pi.neg_apply]; linarith [hφ_tail E hE]
  have htail_o := Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg measurableSet_Ioi
    hφ_meas.neg hη htail_bound htail_int1 (1 : ℝ)
  have htail_lim : Tendsto (fun β : ℝ ↦ (∫ E in Ioi b, Real.exp (-β * ϕ E) * f E) / D β)
      atTop (𝓝 0) := by
    have h0 := (htail_o.tendsto_div_nhds_zero).const_mul (-φ' / f 0)
    rw [mul_zero] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ ?_)
    dsimp only [D, ϕ, Pi.neg_apply, smul_eq_mul]
    rw [Real.rpow_neg hβ.le, Real.rpow_one, show β * (-φ 0) = -(β * φ 0) by ring, Real.exp_neg]
    field_simp [hβ.ne', hφ'.ne, hf0, (Real.exp_pos (β * φ 0)).ne']
  have hsum : Tendsto (fun β : ℝ ↦
      (∫ E in (0 : ℝ)..b, Real.exp (-β * ϕ E) * f E) / D β +
        (∫ E in Ioi b, Real.exp (-β * ϕ E) * f E) / D β) atTop (𝓝 1) := by
    simpa only [add_zero] using hhead_lim.add htail_lim
  refine hsum.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun β hβ ↦ ?_)
  dsimp only
  rw [← add_div, laplaceIntegral_def]
  congr 1
  have hfun_eq : (fun E ↦ f E * Real.exp (β * φ E)) = fun E ↦ Real.exp (-β * ϕ E) * f E := by
    ext E; simp [ϕ, mul_comm]
  rw [hfun_eq]
  have hint_head : IntegrableOn (fun E ↦ Real.exp (-β * ϕ E) * f E) (Ioc 0 b) volume := by
    have hcont_exp : ContinuousOn (fun E ↦ Real.exp (-β * ϕ E)) (uIcc 0 b) := by
      rw [uIcc_of_le hb.le]
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hϕ_cont)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (hf_int_loc.continuousOn_smul hcont_exp)
  have hint_tail : IntegrableOn (fun E ↦ Real.exp (-β * ϕ E) * f E) (Ioi b) volume := by
    simpa only [smul_eq_mul] using Asymptotics.integrableOn_exp_neg_mul_smul_of_le
      measurableSet_Ioi hφ_meas.neg htail_bound htail_int1 hβ
  rw [intervalIntegral.integral_of_le hb.le,
    ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_head hint_tail,
    Ioc_union_Ioi_eq_Ioi hb.le]

/-- **Half-line Laplace approximation (interior maximum, order 2)**:
if `φ` is `C²` at an interior point `E₀ ∈ (a, b) ⊆ [0, ∞)` with `φ'(E₀) = 0`, `φ''(E₀) < 0`,
strict maximum on `[a, b]` at `E₀`, and stays at least `η > 0` below `φ E₀` on `(0, ∞) \ (a, b]`,
and `f` is continuous at `E₀` with `f E₀ ≠ 0`, then
`laplaceIntegral f φ β / (f E₀ * exp (β * φ E₀) * √(2π / (-(β * φ''(E₀))))) → 1` as `β → ∞`. -/
theorem tendsto_laplaceIntegral_div_interior_orderTwo {f φ : ℝ → ℝ} {a E₀ b η : ℝ}
    (ha0 : 0 ≤ a) (ha : a < E₀) (hb : E₀ < b) (hη : 0 < η)
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_max : ∀ E ∈ Set.Icc a b, E ≠ E₀ → φ E < φ E₀)
    (hφ_c2 : ContDiffAt ℝ 2 φ E₀)
    (hφ_d1 : deriv φ E₀ = 0)
    (hφ_d2 : iteratedDeriv 2 φ E₀ < 0)
    (hφ_tail : ∀ E ∈ Set.Ioi (0 : ℝ) \ Set.Ioc a b, φ E ≤ φ E₀ - η)
    (hφ_meas : AEMeasurable φ (volume.restrict (Set.Ioi (0 : ℝ) \ Set.Ioc a b)))
    (hf_int : IntegrableOn (fun E ↦ f E * Real.exp (φ E)) (Set.Ioi 0) volume)
    (hf_int_loc : IntervalIntegrable f volume a b)
    (hf_cont : ContinuousAt f E₀)
    (hf0 : f E₀ ≠ 0) :
    Tendsto
      (fun β ↦ laplaceIntegral f φ β /
        (f E₀ * Real.exp (β * φ E₀) *
          Real.sqrt (2 * Real.pi / (-(β * iteratedDeriv 2 φ E₀)))))
      atTop (𝓝 1) := by
  have hab : a < b := ha.trans hb
  let ϕ : ℝ → ℝ := -φ
  let h : ℝ := -iteratedDeriv 2 φ E₀
  have hh_pos : 0 < h := neg_pos.mpr hφ_d2
  let D : ℝ → ℝ := fun β ↦
    f E₀ * Real.exp (β * φ E₀) * Real.sqrt (2 * Real.pi / (-(β * iteratedDeriv 2 φ E₀)))
  have hϕ_cont : ContinuousOn ϕ (Icc a b) := hφ_cont.neg
  have hϕ_min : ∀ E ∈ Icc a b, E ≠ E₀ → ϕ E₀ < ϕ E := fun E hE hne ↦ neg_lt_neg (hφ_max E hE hne)
  have hϕ_c2 : ContDiffAt ℝ 2 ϕ E₀ := hφ_c2.neg
  have hϕ_d1 : deriv ϕ E₀ = 0 := by
    dsimp only [ϕ]
    rw [deriv.neg, hφ_d1, neg_zero]
  have hϕ_d2_eq : iteratedDeriv 2 ϕ E₀ = h := by
    dsimp only [ϕ, h]
    rw [iteratedDeriv_neg]
  have hϕ_d2 : 0 < iteratedDeriv 2 ϕ E₀ := hϕ_d2_eq.symm ▸ hh_pos
  have hequiv := Asymptotics.isEquivalent_laplace_interior_min_of_contDiffAt ha hb hϕ_cont hϕ_min
    hϕ_c2 hϕ_d1 hϕ_d2 hf_int_loc hf_cont hf0
  have hD_eq : ∀ β : ℝ,
      f E₀ * Real.sqrt (2 * Real.pi / (β * iteratedDeriv 2 ϕ E₀)) * Real.exp (-β * ϕ E₀) =
        D β := fun β ↦ by
    dsimp only [D, ϕ, Pi.neg_apply]
    rw [hϕ_d2_eq]
    dsimp only [h]
    rw [show -β * (-φ E₀) = β * φ E₀ by ring, show β * (-iteratedDeriv 2 φ E₀) =
      -(β * iteratedDeriv 2 φ E₀) by ring]
    ring
  have hD_ne : ∀ᶠ β : ℝ in atTop, D β ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ by
      dsimp only [D]
      have hpos : 0 < 2 * Real.pi / (-(β * iteratedDeriv 2 φ E₀)) := by
        rw [show -(β * iteratedDeriv 2 φ E₀) = β * h by dsimp only [h]; ring]
        exact div_pos (mul_pos zero_lt_two Real.pi_pos) (mul_pos hβ hh_pos)
      exact mul_ne_zero (mul_ne_zero hf0 (Real.exp_pos _).ne') (Real.sqrt_pos.mpr hpos).ne'
  have hhead_lim : Tendsto (fun β : ℝ ↦ (∫ E in a..b, Real.exp (-β * ϕ E) * f E) / D β)
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hD_ne).mp
      (hequiv.congr_right (Eventually.of_forall hD_eq))
  let Tset : Set ℝ := Ioi (0 : ℝ) \ Ioc a b
  have hTset_meas : MeasurableSet Tset := measurableSet_Ioi.diff measurableSet_Ioc
  have htail_int1 : IntegrableOn (fun E ↦ Real.exp (-1 * ϕ E) • f E) Tset volume := by
    have hfun : (fun E ↦ Real.exp (-1 * ϕ E) • f E) = fun E ↦ f E * Real.exp (φ E) := by
      ext E; simp [ϕ, mul_comm]
    rw [hfun]
    exact hf_int.mono_set sdiff_subset
  have htail_bound : ∀ E ∈ Tset, ϕ E₀ + η ≤ ϕ E := fun E hE ↦ by
    dsimp only [ϕ, Pi.neg_apply]; linarith [hφ_tail E hE]
  have htail_o := Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg hTset_meas
    hφ_meas.neg hη htail_bound htail_int1 (1 / 2 : ℝ)
  let c0 : ℝ := Real.sqrt (2 * Real.pi / h)
  have hc0_pos : 0 < c0 := Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two Real.pi_pos) hh_pos)
  have htail_lim : Tendsto (fun β : ℝ ↦ (∫ E in Tset, Real.exp (-β * ϕ E) * f E) / D β)
      atTop (𝓝 0) := by
    have h0 := (htail_o.tendsto_div_nhds_zero).const_mul ((f E₀ * c0)⁻¹)
    rw [mul_zero] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ ?_)
    dsimp only [D, ϕ, Pi.neg_apply, smul_eq_mul]
    have hsqrt_eq : Real.sqrt (2 * Real.pi / (-(β * iteratedDeriv 2 φ E₀))) =
        c0 / Real.sqrt β := by
      rw [show -(β * iteratedDeriv 2 φ E₀) = β * h by dsimp only [h]; ring,
        show 2 * Real.pi / (β * h) = (2 * Real.pi / h) / β by ring,
        Real.sqrt_div (div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hh_pos.le)]
    rw [hsqrt_eq, Real.rpow_neg hβ.le, ← Real.sqrt_eq_rpow,
      show β * (-φ E₀) = -(β * φ E₀) by ring, Real.exp_neg]
    field_simp [hf0, hc0_pos.ne', (Real.sqrt_pos.mpr hβ).ne', (Real.exp_pos (β * φ E₀)).ne']
  have hsum : Tendsto (fun β : ℝ ↦
      (∫ E in a..b, Real.exp (-β * ϕ E) * f E) / D β +
        (∫ E in Tset, Real.exp (-β * ϕ E) * f E) / D β) atTop (𝓝 1) := by
    simpa only [add_zero] using hhead_lim.add htail_lim
  refine hsum.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun β hβ ↦ ?_)
  dsimp only
  rw [← add_div, laplaceIntegral_def]
  congr 1
  have hfun_eq : (fun E ↦ f E * Real.exp (β * φ E)) = fun E ↦ Real.exp (-β * ϕ E) * f E := by
    ext E; simp [ϕ, mul_comm]
  rw [hfun_eq]
  have hint_head : IntegrableOn (fun E ↦ Real.exp (-β * ϕ E) * f E) (Ioc a b) volume := by
    have hcont_exp : ContinuousOn (fun E ↦ Real.exp (-β * ϕ E)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hϕ_cont)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (hf_int_loc.continuousOn_smul hcont_exp)
  have hint_tail : IntegrableOn (fun E ↦ Real.exp (-β * ϕ E) * f E) Tset volume := by
    simpa only [smul_eq_mul] using Asymptotics.integrableOn_exp_neg_mul_smul_of_le
      hTset_meas hφ_meas.neg htail_bound htail_int1 hβ
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun x hx ↦ ha0.trans_lt hx.1
  rw [intervalIntegral.integral_of_le hab.le,
    ← setIntegral_union disjoint_sdiff_self_right hTset_meas hint_head hint_tail,
    union_sdiff_cancel hsub]

end HalfLineLaplace

/-! ### 5. Asymptotic Free Energy Equivalence and Gibbs Factor Rescaling -/

section FreeEnergyEquivalence

/-- `ln(β) / β → 0` as `β → ∞`. -/
theorem tendsto_log_div_self_atTop :
    Tendsto (fun β : ℝ ↦ Real.log β / β) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β _ ↦ ?_)
  simp [Real.rpow_one]

/-- **Asymptotic equivalence of free energies**:
if `Z(β), M(β) > 0` eventually and `β^α Z(β) / M(β) → C > 0` as `β → ∞`, then the free energy
approximations `-(1/β) ln M(β)` and `-(1/β) ln Z(β)` have difference tending to `0`. -/
theorem tendsto_freeEnergy_sub_neg_log_partition_zero {Z M : ℝ → ℝ} {C α : ℝ} (hC : 0 < C)
    (hZ : ∀ᶠ β in atTop, 0 < Z β) (hM : ∀ᶠ β in atTop, 0 < M β)
    (hlim : Tendsto (fun β ↦ β ^ α * Z β / M β) atTop (𝓝 C)) :
    Tendsto (fun β ↦ (-(1 / β) * Real.log (M β)) - (-(1 / β) * Real.log (Z β)))
      atTop (𝓝 0) := by
  have hlog_C : Tendsto (fun β ↦ Real.log (β ^ α * Z β / M β)) atTop (𝓝 (Real.log C)) :=
    (Real.continuousAt_log hC.ne').tendsto.comp hlim
  have hterm1 : Tendsto (fun β ↦ Real.log (β ^ α * Z β / M β) / β) atTop (𝓝 0) :=
    hlog_C.div_atTop tendsto_id
  have hterm2 : Tendsto (fun β ↦ α * (Real.log β / β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_log_div_self_atTop.const_mul α
  have hdiff : Tendsto (fun β ↦ Real.log (β ^ α * Z β / M β) / β - α * (Real.log β / β))
      atTop (𝓝 0) := by
    simpa only [sub_zero] using hterm1.sub hterm2
  refine hdiff.congr' ((eventually_gt_atTop (0 : ℝ)).and (hZ.and hM) |>.mono ?_)
  rintro β ⟨hβ, hZβ, hMβ⟩
  dsimp only
  have hpow_pos : 0 < β ^ α := Real.rpow_pos_of_pos hβ α
  rw [Real.log_div (mul_pos hpow_pos hZβ).ne' hMβ.ne',
    Real.log_mul hpow_pos.ne' hZβ.ne', Real.log_rpow hβ]
  ring

/-- **Asymptotic equivalence of the supremum and canonical partition free energies (boundary
maximum case)**: instantiating `tendsto_laplaceIntegral_div_boundary_orderOne` with `φ(E) = -β₀ E`
shows that when `Ω` is positive and right-continuous at `0`, `E ↦ Ω(E) e^{-β₀ E}` is integrable on
`(0, ∞)`, and `sup_{E ≥ 0} Ω(E) e^{-β E} = Ω(0)` for large `β`, the difference between
`-(1/β) ln(sup_{E ≥ 0} Ω(E) e^{-β E})` and `-(1/β) ln(∫₀^∞ Ω(E) e^{-β E} dE)` tends to `0`. -/
theorem tendsto_freeEnergy_sub_neg_log_canonicalPartition_of_boundary {Ω : ℝ → ℝ} {β₀ : ℝ}
    (hβ₀ : 0 < β₀) (hΩ0 : 0 < Ω 0)
    (hΩ_cont : ContinuousWithinAt Ω (Set.Ici 0) 0)
    (hΩ_int : IntegrableOn (fun E ↦ Ω E * Real.exp (-(β₀ * E))) (Set.Ioi 0) volume)
    (hsup : ∀ᶠ β in atTop,
      sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ici 0) = Ω 0) :
    Tendsto
      (fun β ↦
        (-(1 / β) * Real.log (sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ici 0))) -
          (-(1 / β) * Real.log (∫ E in Set.Ioi (0 : ℝ), Ω E * Real.exp (-(β * E)))))
      atTop (𝓝 0) := by
  let φ : ℝ → ℝ := fun E ↦ -(β₀ * E)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuous_const.mul continuous_id).neg.continuousOn
  have hφ_max : ∀ E ∈ Ioc (0 : ℝ) 1, φ E < φ 0 := fun E hE ↦ by
    dsimp only [φ]; nlinarith [hE.1]
  have hφ_deriv : HasDerivWithinAt φ (-β₀) (Ici 0) 0 := by
    have hd : HasDerivAt (fun E : ℝ ↦ (-β₀) * E) (-β₀) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-β₀)
    have hfun : (fun E : ℝ ↦ (-β₀) * E) = φ := by ext E; dsimp only [φ]; ring
    exact (hfun ▸ hd).hasDerivWithinAt
  have hφ_tail : ∀ E ∈ Ioi (1 : ℝ), φ E ≤ φ 0 - β₀ := fun E hE ↦ by
    dsimp only [φ]; nlinarith [Set.mem_Ioi.mp hE]
  have hφ_meas : AEMeasurable φ (volume.restrict (Ioi 1)) :=
    (continuous_const.mul continuous_id).neg.measurable.aemeasurable
  have hΩ_loc : IntervalIntegrable Ω volume 0 1 := by
    have h1 : IntervalIntegrable (fun E ↦ Ω E * Real.exp (-(β₀ * E))) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hΩ_int.mono_set Ioc_subset_Ioi_self)
    have hcont : ContinuousOn (fun E ↦ Real.exp (β₀ * E)) (uIcc 0 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have h2 := h1.continuousOn_smul hcont
    refine h2.congr fun E _ ↦ ?_
    simp only [smul_eq_mul]
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hlap := tendsto_laplaceIntegral_div_boundary_orderOne (f := Ω) (φ := φ)
    zero_lt_one (neg_lt_zero.mpr hβ₀) hβ₀ hφ_cont hφ_max hφ_deriv hφ_tail hφ_meas
    hΩ_int hΩ_loc hΩ_cont hΩ0.ne'
  have hscale : Tendsto (fun β : ℝ ↦ β / β₀) atTop atTop :=
    tendsto_id.atTop_div_const hβ₀
  have hratio0 : Tendsto
      (fun β : ℝ ↦ β ^ (1 : ℝ) * (∫ E in Ioi (0 : ℝ), Ω E * Real.exp (-(β * E))) / Ω 0)
      atTop (𝓝 1) := by
    refine (hlap.comp hscale).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ ?_)
    dsimp only [Function.comp_apply, φ]
    rw [laplaceIntegral_def, Real.rpow_one]
    have hexp_eq : (fun E ↦ Ω E * Real.exp (β / β₀ * -(β₀ * E))) =
        fun E ↦ Ω E * Real.exp (-(β * E)) := by
      ext E; congr 2; field_simp [hβ₀.ne']
    rw [hexp_eq, mul_zero, neg_zero, mul_zero, Real.exp_zero, mul_one]
    field_simp [hβ.ne', hβ₀.ne', hΩ0.ne']
  have hZ_pos : ∀ᶠ β : ℝ in atTop, 0 < ∫ E in Ioi (0 : ℝ), Ω E * Real.exp (-(β * E)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hratio0.eventually (lt_mem_nhds zero_lt_one)] with β hβ hpos
    rw [Real.rpow_one] at hpos
    have hmul : 0 < β * ∫ E in Ioi (0 : ℝ), Ω E * Real.exp (-(β * E)) :=
      (div_pos_iff_of_pos_right hΩ0).mp hpos
    exact pos_of_mul_pos_right hmul hβ.le
  have hM_pos : ∀ᶠ β : ℝ in atTop,
      0 < sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ici 0) :=
    hsup.mono fun β hβ ↦ hβ.symm ▸ hΩ0
  have hratio : Tendsto
      (fun β : ℝ ↦ β ^ (1 : ℝ) * (∫ E in Ioi (0 : ℝ), Ω E * Real.exp (-(β * E))) /
        sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ici 0))
      atTop (𝓝 1) :=
    hratio0.congr' (hsup.mono fun β hβ ↦ by dsimp only; rw [hβ])
  exact tendsto_freeEnergy_sub_neg_log_partition_zero zero_lt_one hZ_pos hM_pos hratio

/-- **Gibbs factor rescaling**:
for any positive constant `c > 0` (such as `c = (N! h^{3N})⁻¹`),
1. rescaling a measure `μ` to `ENNReal.ofReal c • μ` preserves the normalized measure
   `(μ Set.univ)⁻¹ • μ`,
2. rescaling preserves `IsFlowInvariantOn`, and
3. rescaling `Ω` to `fun E ↦ c * Ω E` pulls `c` out of the canonical partition integral. -/
theorem gibbsFactor_rescale {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {Φ : ℝ → E → E} {D : Set (ℝ × E)} {S : Set E}
    (Ω : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (β : ℝ) :
    ((ENNReal.ofReal c • μ) Set.univ)⁻¹ • (ENNReal.ofReal c • μ) = (μ Set.univ)⁻¹ • μ ∧
      (IsFlowInvariantOn Φ D S μ → IsFlowInvariantOn Φ D S (ENNReal.ofReal c • μ)) ∧
      (∫ u in Set.Ioi (0 : ℝ), (c * Ω u) * Real.exp (-(β * u))) =
        c * ∫ u in Set.Ioi (0 : ℝ), Ω u * Real.exp (-(β * u)) := by
  have ha0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hatop : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul,
      ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop), smul_smul, mul_comm (ENNReal.ofReal c)⁻¹,
      mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, mul_one]
  · intro hinv
    rw [isFlowInvariantOn_iff] at hinv ⊢
    intro t A hA hD hmA hmPhi
    simp only [smul_apply, smul_eq_mul]
    rw [hinv t A hA hD hmA hmPhi]
  · simp_rw [mul_assoc]
    exact integral_const_mul c (fun u ↦ Ω u * Real.exp (-(β * u)))

end FreeEnergyEquivalence

end Papers.arxiv_2604_25066
