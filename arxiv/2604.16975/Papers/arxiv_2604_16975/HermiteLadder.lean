module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahya Saleh,
"Convergence theory for Hermite approximations under adaptive coordinate transformations",
arXiv:2604.16975 (v1), https://arxiv.org/abs/2604.16975. Original paper copyright (c) 2026
Yahya Saleh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Algebraic Hermite Convergence on `L²(ℝ)` and Counterexamples

Functional-analytic convergence theory for truncated Hermite expansions on `L²(ℝ)` (Section 3 of
Yahya Saleh, `arXiv:2604.16975v1`): truncated projections `hermiteProjCLM`, unbounded annihilation
`hermiteAnnihilationPMap` and iterates `hermiteAnnihilationIter`, the sharp `c = 1` ladder
estimate `‖f - P_N f‖ ≤ (√(N.descFactorial l))⁻¹ * ‖A^l f‖`, non-symmetry of `A`, the exponent
`hermiteEntireExponent`, and the counterexamples `oscillatoryEntireGaussian` and `h_0` showing why
the unrestricted complex-extension statement in `\label{thm:asymptotic_entire_gaussian}` fails.
The repaired complex-analytic convergence theory is in
`Papers.«arxiv-2604.16975».HermiteConvergence`.

## Main declarations

- `MeasureTheory.hermiteProjCLM`, `MeasureTheory.hermiteProjCLM_idem`,
  `MeasureTheory.inner_hermiteProjCLM_left`, `MeasureTheory.norm_sub_hermiteProjCLM_sq_eq_tsum`,
  `MeasureTheory.tendsto_hermiteProjCLM`
- `MeasureTheory.hermiteAnnihilationPMap`, `MeasureTheory.hermiteAnnihilationIter`,
  `MeasureTheory.schwartz_toLp_mem_hermiteAnnihilationIter_domain`,
  `MeasureTheory.hermiteAnnihilationPMap_schwartz_toLp`,
  `MeasureTheory.mem_hermiteAnnihilationPMap_domain_of_contDiff`,
  `MeasureTheory.hermiteAnnihilationPMap_toLp_of_contDiff`,
  `MeasureTheory.hermiteAnnihilationPMap_hermiteFunctionLp_zero`,
  `MeasureTheory.hermiteAnnihilationPMap_hermiteFunctionLp_pos`,
  `MeasureTheory.mem_hermiteAnnihilationIter_domain_iff_summable`,
  `MeasureTheory.norm_hermiteAnnihilationIter_sq_eq_tsum`
- `MeasureTheory.cast_descFactorial_eq_prod_range`, `MeasureTheory.norm_sub_hermiteProjCLM_le`,
  `MeasureTheory.exists_const_norm_sub_hermiteProjCLM_le`,
  `MeasureTheory.not_isSymmetric_hermiteAnnihilationPMap`,
  `MeasureTheory.not_isSelfAdjoint_hermiteAnnihilationPMap`
- `MeasureTheory.hermiteEntireExponent`, `MeasureTheory.oscillatoryEntireGaussian`,
  `MeasureTheory.oscillatoryEntireGaussianComplex`,
  `MeasureTheory.oscillatoryEntireGaussian_toLp_not_mem_hermiteAnnihilationPMap_domain`,
  `MeasureTheory.not_exists_exp_hermite_coeff_bound_oscillatoryEntireGaussian`,
  `MeasureTheory.hermiteFunctionLp_zero_coeff_eq_zero_of_pos`,
  `MeasureTheory.not_exists_tendsto_ratio_hermiteFunctionLp_zero`
-/

public section

noncomputable section

namespace Papers.arxiv_2604_16975

open Filter MeasureTheory Set Topology InnerProductSpace
open scoped Real ENNReal NNReal SchwartzMap

/-! ### 1. Truncated Hermite Projection `P_N` -/

/-- Orthogonal projection `P_N` onto `span {h_0, …, h_{N-1}}` in `L²(ℝ)`. -/
def hermiteProjCLM (N : ℕ) : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ∑ n ∈ Finset.range N,
    ((innerSL ℝ).flip (TauCeti.hermiteFunctionLp ℝ n)).smulRight (TauCeti.hermiteFunctionLp ℝ n)

/-- Definitional equation for `MeasureTheory.hermiteProjCLM`. -/
theorem hermiteProjCLM_def (N : ℕ) : hermiteProjCLM N = ∑ n ∈ Finset.range N,
    ((innerSL ℝ).flip (TauCeti.hermiteFunctionLp ℝ n)).smulRight
      (TauCeti.hermiteFunctionLp ℝ n) := by rfl

@[simp, grind =] theorem hermiteProjCLM_apply (N : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    hermiteProjCLM N f = ∑ n ∈ Finset.range N,
      ⟪f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ • TauCeti.hermiteFunctionLp ℝ n := by
  simp only [hermiteProjCLM_def, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply]

@[simp] theorem hermiteProjCLM_zero : hermiteProjCLM 0 = 0 := by simp [hermiteProjCLM_def]

private lemma inner_hermiteFunctionLp_eq_ite (m n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℝ m, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ = if m = n then 1 else 0 :=
  orthonormal_iff_ite.mp (by
    simpa [TauCeti.coe_hermiteHilbertBasis] using (TauCeti.hermiteHilbertBasis ℝ).orthonormal) m n

theorem inner_hermiteProjCLM_hermiteFunctionLp (N m : ℕ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) : ⟪hermiteProjCLM N f, TauCeti.hermiteFunctionLp ℝ m⟫_ℝ =
      if m < N then ⟪f, TauCeti.hermiteFunctionLp ℝ m⟫_ℝ else 0 := by
  rw [hermiteProjCLM_apply, sum_inner]
  simp_rw [real_inner_smul_left, inner_hermiteFunctionLp_eq_ite]
  by_cases hm : m < N
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro n _ hnm; simp [hnm]
    · intro hm'; exact False.elim (hm' (Finset.mem_range.mpr hm))
  · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun n hn ↦ by
      have hnm : n ≠ m := fun h ↦ hm (h ▸ Finset.mem_range.mp hn); simp [hnm]

/-- The truncated Hermite projection `hermiteProjCLM N` is idempotent. -/
theorem hermiteProjCLM_idem (N : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    hermiteProjCLM N (hermiteProjCLM N f) = hermiteProjCLM N f := by
  conv_lhs => rw [hermiteProjCLM_apply]
  conv_rhs => rw [hermiteProjCLM_apply]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [inner_hermiteProjCLM_hermiteFunctionLp, ite_eq_left (Finset.mem_range.mp hn)]

/-- Symmetry of `hermiteProjCLM N` with respect to the `L²(ℝ)` inner product. -/
theorem inner_hermiteProjCLM_left (N : ℕ) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪hermiteProjCLM N f, g⟫_ℝ = ⟪f, hermiteProjCLM N g⟫_ℝ := by
  rw [hermiteProjCLM_apply, hermiteProjCLM_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (TauCeti.hermiteFunctionLp ℝ n) g, mul_comm]

/-- Exact Parseval tail formula: `‖f - P_N f‖² = ∑'_{k=0}^∞ ‖⟪f, h_{N+k}⟫_ℝ‖²`. -/
theorem norm_sub_hermiteProjCLM_sq_eq_tsum (N : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f - hermiteProjCLM N f‖ ^ 2 = ∑' k : ℕ, ‖⟪f, TauCeti.hermiteFunctionLp ℝ (N + k)⟫_ℝ‖ ^ 2 := by
  have hsum := TauCeti.summable_norm_sq_inner_hermiteFunctionLp (f - hermiteProjCLM N f)
  rw [← TauCeti.tsum_norm_sq_inner_hermiteFunctionLp (f - hermiteProjCLM N f),
    ← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ n ∈ Finset.range N,
      ‖⟪TauCeti.hermiteFunctionLp ℝ n, f - hermiteProjCLM N f⟫_ℝ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [real_inner_comm, inner_sub_left, inner_hermiteProjCLM_hermiteFunctionLp,
        ite_eq_left (Finset.mem_range.mp hn), sub_self, norm_zero, sq, mul_zero]
  rw [hhead, zero_add]; exact tsum_congr fun k ↦ by
    rw [real_inner_comm, inner_sub_left, inner_hermiteProjCLM_hermiteFunctionLp,
      ite_eq_right (by omega), sub_zero, add_comm k N]

/-- Strong `L²(ℝ)` convergence of truncated Hermite expansions: `P_N f → f` as `N → ∞`. -/
theorem tendsto_hermiteProjCLM (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun N ↦ hermiteProjCLM N f) atTop (𝓝 f) := by
  refine (TauCeti.hasSum_hermiteFunctionLp_expansion f).tendsto_sum_nat.congr fun N ↦ ?_
  rw [hermiteProjCLM_apply]; exact Finset.sum_congr rfl fun n _ ↦ by rw [real_inner_comm]

/-! ### 2. Unbounded Dirac Annihilation Operator `A` and Iterated Powers `A^l` -/

@[simp] theorem hermiteSchwartzMap_toLp (n : ℕ) :
    (TauCeti.hermiteSchwartzMap n).toLp 2 volume = TauCeti.hermiteFunctionLp ℝ n := by
  refine Lp.ext ?_; filter_upwards [(TauCeti.hermiteSchwartzMap n).coeFn_toLp 2 volume,
    TauCeti.coeFn_hermiteFunctionLp_real n] with x hx1 hx2
  rw [hx1, TauCeti.hermiteSchwartzMap_apply, hx2]

private lemma eq_of_forall_inner_schwartz_toLp_eq {g₁ g₂ : Lp ℝ 2 (volume : Measure ℝ)}
    (h : ∀ φ : 𝓢(ℝ, ℝ), ⟪g₁, φ.toLp 2 volume⟫_ℝ = ⟪g₂, φ.toLp 2 volume⟫_ℝ) : g₁ = g₂ := by
  refine (TauCeti.hermiteHilbertBasis ℝ).repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply,
    real_inner_comm, real_inner_comm g₂ (TauCeti.hermiteFunctionLp ℝ n),
    ← hermiteSchwartzMap_toLp n]; exact h (TauCeti.hermiteSchwartzMap n)

private def hermiteAnnihilationDomain : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {f | ∃ g : Lp ℝ 2 (volume : Measure ℝ),
    ∀ φ : 𝓢(ℝ, ℝ), ⟪g, φ.toLp 2 volume⟫_ℝ = ⟪f, (TauCeti.hermiteCreationCLM φ).toLp 2 volume⟫_ℝ}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦
    ⟨g₁ + g₂, fun φ ↦ by rw [inner_add_left, inner_add_left, hg₁ φ, hg₂ φ]⟩
  smul_mem' := fun c _ ⟨g, hg⟩ ↦
    ⟨c • g, fun φ ↦ by rw [real_inner_smul_left, real_inner_smul_left, hg φ]⟩

/-- The unbounded Dirac annihilation operator `A = (x + d/dx) / √2` on `L²(ℝ)`, defined via
duality against `TauCeti.hermiteCreationCLM` on `𝓢(ℝ, ℝ)`. -/
def hermiteAnnihilationPMap : Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  domain := hermiteAnnihilationDomain
  toFun :=
    { toFun := fun f ↦ f.2.choose
      map_add' := fun f₁ f₂ ↦ eq_of_forall_inner_schwartz_toLp_eq fun φ ↦ by
        rw [(f₁ + f₂).2.choose_spec φ, inner_add_left, Submodule.coe_add, inner_add_left,
          f₁.2.choose_spec φ, f₂.2.choose_spec φ]
      map_smul' := fun c f ↦ eq_of_forall_inner_schwartz_toLp_eq fun φ ↦ by
        rw [(c • f).2.choose_spec φ, RingHom.id_apply, real_inner_smul_left, Submodule.coe_smul,
          real_inner_smul_left, f.2.choose_spec φ] }

/-- Definitional characterization of `hermiteAnnihilationPMap` via distributional duality. -/
theorem hermiteAnnihilationPMap_def (f : hermiteAnnihilationPMap.domain) (φ : 𝓢(ℝ, ℝ)) :
    ⟪hermiteAnnihilationPMap f, φ.toLp 2 volume⟫_ℝ =
      ⟪(f : Lp ℝ 2 (volume : Measure ℝ)), (TauCeti.hermiteCreationCLM φ).toLp 2 volume⟫_ℝ :=
  f.2.choose_spec φ

@[simp, grind =] theorem mem_hermiteAnnihilationPMap_domain_iff {f : Lp ℝ 2 (volume : Measure ℝ)} :
    f ∈ hermiteAnnihilationPMap.domain ↔ ∃ g : Lp ℝ 2 (volume : Measure ℝ), ∀ φ : 𝓢(ℝ, ℝ),
      ⟪g, φ.toLp 2 volume⟫_ℝ = ⟪f, (TauCeti.hermiteCreationCLM φ).toLp 2 volume⟫_ℝ := Iff.rfl

/-- Uniqueness characterization of `hermiteAnnihilationPMap ⟨f, hf⟩ = g` against `𝓢(ℝ, ℝ)`. -/
theorem hermiteAnnihilationPMap_eq_iff {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : f ∈ hermiteAnnihilationPMap.domain) {g : Lp ℝ 2 (volume : Measure ℝ)} :
    hermiteAnnihilationPMap ⟨f, hf⟩ = g ↔ ∀ φ : 𝓢(ℝ, ℝ),
      ⟪g, φ.toLp 2 volume⟫_ℝ = ⟪f, (TauCeti.hermiteCreationCLM φ).toLp 2 volume⟫_ℝ :=
  ⟨fun h φ ↦ h ▸ hermiteAnnihilationPMap_def ⟨f, hf⟩ φ, fun hg ↦ eq_of_forall_inner_schwartz_toLp_eq
    fun φ ↦ (hermiteAnnihilationPMap_def ⟨f, hf⟩ φ).trans (hg φ).symm⟩

private def pMapComp {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (g f : E →ₗ.[R] E) : E →ₗ.[R] E where
  domain := (g.domain.comap f.toFun).map f.domain.subtype
  toFun := g.toFun.comp <|
    (f.toFun.comp (Submodule.inclusion (Submodule.map_subtype_le f.domain _))).codRestrict
      g.domain fun x ↦ by
        obtain ⟨y, hy, hxy⟩ := x.2
        have heq : (Submodule.inclusion (Submodule.map_subtype_le f.domain _) x : f.domain) = y :=
          Subtype.ext hxy.symm
        rw [LinearMap.comp_apply, heq]; exact hy

/-- Iterated powers `A^l` (`l : ℕ`) of `hermiteAnnihilationPMap`. -/
def hermiteAnnihilationIter : ℕ → (Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ))
  | 0 => (LinearMap.id : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)).toPMap ⊤
  | l + 1 => pMapComp hermiteAnnihilationPMap (hermiteAnnihilationIter l)

/-- Base case `hermiteAnnihilationIter 0` is the identity operator on `⊤`. -/
theorem hermiteAnnihilationIter_zero : hermiteAnnihilationIter 0 =
    (LinearMap.id : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure ℝ)).toPMap ⊤ := by rfl

@[simp] theorem hermiteAnnihilationIter_zero_domain :
    (hermiteAnnihilationIter 0).domain = ⊤ := by rfl

@[simp, grind =] theorem hermiteAnnihilationIter_zero_apply
    (f : (hermiteAnnihilationIter 0).domain) :
    hermiteAnnihilationIter 0 f = (f : Lp ℝ 2 (volume : Measure ℝ)) := by rfl

@[simp, grind =] theorem mem_hermiteAnnihilationIter_domain_succ {l : ℕ}
    {f : Lp ℝ 2 (volume : Measure ℝ)} : f ∈ (hermiteAnnihilationIter (l + 1)).domain ↔
      ∃ hf : f ∈ (hermiteAnnihilationIter l).domain,
        hermiteAnnihilationIter l ⟨f, hf⟩ ∈ hermiteAnnihilationPMap.domain := by
  change f ∈ (hermiteAnnihilationPMap.domain.comap (hermiteAnnihilationIter l).toFun).map
      (hermiteAnnihilationIter l).domain.subtype ↔ _
  exact ⟨fun ⟨⟨_, hg⟩, hAg, rfl⟩ ↦ ⟨hg, hAg⟩, fun ⟨hf, hAf⟩ ↦ ⟨⟨f, hf⟩, hAf, rfl⟩⟩

@[simp, grind =] theorem hermiteAnnihilationIter_succ_apply (l : ℕ)
    (f : (hermiteAnnihilationIter (l + 1)).domain) :
    hermiteAnnihilationIter (l + 1) f = hermiteAnnihilationPMap
      ⟨hermiteAnnihilationIter l ⟨f.1, (mem_hermiteAnnihilationIter_domain_succ.mp f.2).choose⟩,
        (mem_hermiteAnnihilationIter_domain_succ.mp f.2).choose_spec⟩ := by rfl

@[simp] theorem hermiteAnnihilationIter_one :
    hermiteAnnihilationIter 1 = hermiteAnnihilationPMap := by
  ext f hf₁ hf₂ <;>
    simp [mem_hermiteAnnihilationIter_domain_succ, hermiteAnnihilationIter_succ_apply]

/-- Integrability and `L²(ℝ)` inner product formula for two `MemLp 2` functions. -/
theorem integrable_and_inner_toLp_eq {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume : Measure ℝ)) (hv : MemLp v 2 (volume : Measure ℝ)) :
    Integrable (fun x ↦ u x * v x) volume ∧ ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ x : ℝ, u x * v x := by
  have hcongr : (fun x : ℝ ↦ ⟪(hu.toLp u : ℝ → ℝ) x, (hv.toLp v : ℝ → ℝ) x⟫_ℝ) =ᵐ[volume]
      fun x ↦ u x * v x := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
      RCLike.re_to_real, mul_comm]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr hcongr,
    (L2.inner_def (hu.toLp u) (hv.toLp v)).trans (integral_congr_ae hcongr)⟩

private lemma duality_of_differentiable {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : MemLp f 2 (volume : Measure ℝ))
    (hAf : MemLp (fun x ↦ (Real.sqrt 2)⁻¹ * (x * f x + deriv f x)) 2 (volume : Measure ℝ))
    (φ : 𝓢(ℝ, ℝ)) : ⟪hAf.toLp (fun x ↦ (Real.sqrt 2)⁻¹ * (x * f x + deriv f x)),
      φ.toLp 2 volume⟫_ℝ = ⟪hf.toLp f, (TauCeti.hermiteCreationCLM φ).toLp 2 volume⟫_ℝ := by
  obtain ⟨hlhs_int, hlhs_eq⟩ := integrable_and_inner_toLp_eq hAf (φ.memLp 2 volume)
  obtain ⟨hrhs_int, hrhs_eq⟩ :=
    integrable_and_inner_toLp_eq hf ((TauCeti.hermiteCreationCLM φ).memLp 2 volume)
  obtain ⟨hfφ_int, _⟩ := integrable_and_inner_toLp_eq hf (φ.memLp 2 volume)
  let H : ℝ → ℝ := fun x ↦ (Real.sqrt 2)⁻¹ * (f x * φ x)
  let H' : ℝ → ℝ := fun x ↦ (Real.sqrt 2)⁻¹ * (deriv f x * φ x + f x * deriv φ x)
  have hH_deriv : ∀ x : ℝ, HasDerivAt H (H' x) x := fun x ↦
    ((hf_diff x).hasDerivAt.mul (φ.differentiableAt (x := x)).hasDerivAt).const_mul _
  have hH'_eq : H' = fun x ↦ ((Real.sqrt 2)⁻¹ * (x * f x + deriv f x)) * φ x -
      f x * TauCeti.hermiteCreationCLM φ x := by
    ext x; dsimp only [H']; rw [TauCeti.hermiteCreationCLM_apply_apply]; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hH_deriv
    (hH'_eq ▸ hlhs_int.sub hrhs_int) (hfφ_int.const_mul (Real.sqrt 2)⁻¹)
  rw [hH'_eq, integral_sub hlhs_int hrhs_int, sub_eq_zero] at hzero
  exact hlhs_eq.trans (hzero.trans hrhs_eq.symm)

/-- Classical `C¹` membership criterion for `hermiteAnnihilationPMap.domain`. -/
theorem mem_hermiteAnnihilationPMap_domain_of_contDiff {f : ℝ → ℝ} (hf_diff : ContDiff ℝ 1 f)
    (hf : MemLp f 2 (volume : Measure ℝ))
    (hAf : MemLp (fun x ↦ (Real.sqrt 2)⁻¹ * (x * f x + deriv f x)) 2 (volume : Measure ℝ)) :
    hf.toLp f ∈ hermiteAnnihilationPMap.domain :=
  ⟨hAf.toLp _, duality_of_differentiable (hf_diff.differentiable one_ne_zero) hf hAf⟩

/-- Classical `C¹` differential action of `hermiteAnnihilationPMap`. -/
theorem hermiteAnnihilationPMap_toLp_of_contDiff {f : ℝ → ℝ} (hf_diff : ContDiff ℝ 1 f)
    (hf : MemLp f 2 (volume : Measure ℝ))
    (hAf : MemLp (fun x ↦ (Real.sqrt 2)⁻¹ * (x * f x + deriv f x)) 2 (volume : Measure ℝ)) :
    hermiteAnnihilationPMap ⟨hf.toLp f,
        mem_hermiteAnnihilationPMap_domain_of_contDiff hf_diff hf hAf⟩ =
      hAf.toLp (fun x ↦ (Real.sqrt 2)⁻¹ * (x * f x + deriv f x)) :=
  (hermiteAnnihilationPMap_eq_iff _).mpr
    (duality_of_differentiable (hf_diff.differentiable one_ne_zero) hf hAf)

/-- Every Schwartz function `φ : 𝓢(ℝ, ℝ)` lies in `hermiteAnnihilationPMap.domain`. -/
theorem schwartz_toLp_mem_hermiteAnnihilationPMap_domain (φ : 𝓢(ℝ, ℝ)) :
    φ.toLp 2 volume ∈ hermiteAnnihilationPMap.domain :=
  mem_hermiteAnnihilationPMap_domain_of_contDiff (φ.smooth 1) (φ.memLp 2 volume)
    ((funext fun x ↦ (TauCeti.hermiteAnnihilationCLM_apply_apply φ x).symm) ▸
      (TauCeti.hermiteAnnihilationCLM φ).memLp 2 volume)

/-- On `𝓢(ℝ, ℝ)`, `hermiteAnnihilationPMap` coincides with `TauCeti.hermiteAnnihilationCLM`. -/
@[simp, grind =] theorem hermiteAnnihilationPMap_schwartz_toLp (φ : 𝓢(ℝ, ℝ)) :
    hermiteAnnihilationPMap ⟨φ.toLp 2 volume, schwartz_toLp_mem_hermiteAnnihilationPMap_domain φ⟩ =
      (TauCeti.hermiteAnnihilationCLM φ).toLp 2 volume := by
  have hAf : MemLp (fun x : ℝ ↦ (Real.sqrt 2)⁻¹ * (x * φ x + deriv φ x)) 2 volume :=
    (funext fun x ↦ (TauCeti.hermiteAnnihilationCLM_apply_apply φ x).symm) ▸
      (TauCeti.hermiteAnnihilationCLM φ).memLp 2 volume
  refine (hermiteAnnihilationPMap_toLp_of_contDiff (φ.smooth 1) (φ.memLp 2 volume) hAf).trans
    (Lp.ext ?_)
  filter_upwards [hAf.coeFn_toLp, (TauCeti.hermiteAnnihilationCLM φ).coeFn_toLp 2 volume]
    with x hx1 hx2; rw [hx1, hx2, TauCeti.hermiteAnnihilationCLM_apply_apply]

/-- Iterated `hermiteAnnihilationIter l` preserves `𝓢(ℝ, ℝ)` and agrees with
`(TauCeti.hermiteAnnihilationCLM)^[l]`. -/
theorem schwartz_toLp_mem_hermiteAnnihilationIter_domain_and_eq :
    ∀ (l : ℕ) (φ : 𝓢(ℝ, ℝ)), ∃ hφ : φ.toLp 2 volume ∈ (hermiteAnnihilationIter l).domain,
      hermiteAnnihilationIter l ⟨φ.toLp 2 volume, hφ⟩ =
        ((TauCeti.hermiteAnnihilationCLM^[l] φ)).toLp 2 volume
  | 0, _ => ⟨trivial, rfl⟩
  | l + 1, φ => by
    obtain ⟨hφl, heql⟩ := schwartz_toLp_mem_hermiteAnnihilationIter_domain_and_eq l φ
    have hmem : φ.toLp 2 volume ∈ (hermiteAnnihilationIter (l + 1)).domain :=
      mem_hermiteAnnihilationIter_domain_succ.mpr
        ⟨hφl, heql ▸ schwartz_toLp_mem_hermiteAnnihilationPMap_domain _⟩
    refine ⟨hmem, ?_⟩; rw [hermiteAnnihilationIter_succ_apply]
    have hsub : (⟨hermiteAnnihilationIter l
          ⟨φ.toLp 2 volume, (mem_hermiteAnnihilationIter_domain_succ.mp hmem).choose⟩,
          (mem_hermiteAnnihilationIter_domain_succ.mp hmem).choose_spec⟩ :
          hermiteAnnihilationPMap.domain) =
        ⟨((TauCeti.hermiteAnnihilationCLM^[l] φ)).toLp 2 volume,
          schwartz_toLp_mem_hermiteAnnihilationPMap_domain _⟩ := Subtype.ext heql
    rw [hsub, hermiteAnnihilationPMap_schwartz_toLp, Function.iterate_succ_apply']

/-- Every Schwartz function `φ : 𝓢(ℝ, ℝ)` lies in `(hermiteAnnihilationIter l).domain`. -/
theorem schwartz_toLp_mem_hermiteAnnihilationIter_domain (l : ℕ) (φ : 𝓢(ℝ, ℝ)) :
    φ.toLp 2 volume ∈ (hermiteAnnihilationIter l).domain :=
  (schwartz_toLp_mem_hermiteAnnihilationIter_domain_and_eq l φ).choose

/-- Every Hermite function `hermiteFunctionLp ℝ n` belongs to `hermiteAnnihilationPMap.domain`. -/
theorem hermiteFunctionLp_mem_hermiteAnnihilationPMap_domain (n : ℕ) :
    TauCeti.hermiteFunctionLp ℝ n ∈ hermiteAnnihilationPMap.domain :=
  (hermiteSchwartzMap_toLp n) ▸
    schwartz_toLp_mem_hermiteAnnihilationPMap_domain (TauCeti.hermiteSchwartzMap n)

/-- Every Hermite function `hermiteFunctionLp ℝ n` belongs to
`(hermiteAnnihilationIter l).domain`. -/
theorem hermiteFunctionLp_mem_hermiteAnnihilationIter_domain (l n : ℕ) :
    TauCeti.hermiteFunctionLp ℝ n ∈ (hermiteAnnihilationIter l).domain :=
  (hermiteSchwartzMap_toLp n) ▸
    schwartz_toLp_mem_hermiteAnnihilationIter_domain l (TauCeti.hermiteSchwartzMap n)

private lemma schwartz_toLp_smul (c : ℝ) (φ : 𝓢(ℝ, ℝ)) :
    (c • φ).toLp 2 volume = c • φ.toLp 2 volume := by
  refine Lp.ext ?_; filter_upwards [(c • φ).coeFn_toLp 2 volume,
    Lp.coeFn_smul c (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, smul_apply]

/-- The unbounded annihilation operator annihilates the zeroth Hermite function: `A h_0 = 0`. -/
@[simp, grind =] theorem hermiteAnnihilationPMap_hermiteFunctionLp_zero :
    hermiteAnnihilationPMap ⟨TauCeti.hermiteFunctionLp ℝ 0,
      hermiteFunctionLp_mem_hermiteAnnihilationPMap_domain 0⟩ = 0 := by
  have hsub : (⟨TauCeti.hermiteFunctionLp ℝ 0,
      hermiteFunctionLp_mem_hermiteAnnihilationPMap_domain 0⟩ :
        hermiteAnnihilationPMap.domain) = ⟨(TauCeti.hermiteSchwartzMap 0).toLp 2 volume,
        schwartz_toLp_mem_hermiteAnnihilationPMap_domain _⟩ :=
    Subtype.ext (hermiteSchwartzMap_toLp 0).symm
  rw [hsub, hermiteAnnihilationPMap_schwartz_toLp,
    TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap, schwartz_toLp_smul]; simp

/-- Ladder action of `hermiteAnnihilationPMap`: for `1 ≤ n`, `A h_n = √n • h_{n - 1}`. -/
@[simp, grind =] theorem hermiteAnnihilationPMap_hermiteFunctionLp_pos {n : ℕ} (_hn : 1 ≤ n) :
    hermiteAnnihilationPMap ⟨TauCeti.hermiteFunctionLp ℝ n,
      hermiteFunctionLp_mem_hermiteAnnihilationPMap_domain n⟩ =
      Real.sqrt (n : ℝ) • TauCeti.hermiteFunctionLp ℝ (n - 1) := by
  have hsub : (⟨TauCeti.hermiteFunctionLp ℝ n,
      hermiteFunctionLp_mem_hermiteAnnihilationPMap_domain n⟩ :
        hermiteAnnihilationPMap.domain) = ⟨(TauCeti.hermiteSchwartzMap n).toLp 2 volume,
        schwartz_toLp_mem_hermiteAnnihilationPMap_domain _⟩ :=
    Subtype.ext (hermiteSchwartzMap_toLp n).symm
  rw [hsub, hermiteAnnihilationPMap_schwartz_toLp,
    TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap, schwartz_toLp_smul,
    hermiteSchwartzMap_toLp]

/-- Coordinate shift identity: `⟪A f, h_n⟫_ℝ = √(n + 1) * ⟪f, h_{n + 1}⟫_ℝ`. -/
theorem inner_hermiteAnnihilationPMap_hermiteFunctionLp
    (f : hermiteAnnihilationPMap.domain) (n : ℕ) :
    ⟪hermiteAnnihilationPMap f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ = Real.sqrt ((n : ℝ) + 1) *
      ⟪(f : Lp ℝ 2 (volume : Measure ℝ)), TauCeti.hermiteFunctionLp ℝ (n + 1)⟫_ℝ := by
  rw [← hermiteSchwartzMap_toLp n, hermiteAnnihilationPMap_def,
    TauCeti.hermiteCreationCLM_apply_hermiteSchwartzMap, schwartz_toLp_smul,
    hermiteSchwartzMap_toLp, real_inner_smul_right]

/-- Iterated coordinate shift: `⟪A^l f, h_n⟫_ℝ = √((n + l).descFactorial l) * ⟪f, h_{n + l}⟫_ℝ`. -/
theorem inner_hermiteAnnihilationIter_hermiteFunctionLp :
    ∀ (l : ℕ) (f : (hermiteAnnihilationIter l).domain) (n : ℕ),
      ⟪hermiteAnnihilationIter l f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ =
        Real.sqrt (Nat.descFactorial (n + l) l : ℝ) *
          ⟪(f : Lp ℝ 2 (volume : Measure ℝ)), TauCeti.hermiteFunctionLp ℝ (n + l)⟫_ℝ
  | 0, _, _ => by simp
  | l + 1, f, n => by
    rw [hermiteAnnihilationIter_succ_apply, inner_hermiteAnnihilationPMap_hermiteFunctionLp,
      inner_hermiteAnnihilationIter_hermiteFunctionLp l]
    have hidx : n + 1 + l = n + (l + 1) := by omega
    rw [show Nat.descFactorial (n + (l + 1)) (l + 1) =
        (n + 1) * Nat.descFactorial (n + 1 + l) l by
      rw [Nat.descFactorial_succ, show n + (l + 1) - l = n + 1 by omega, hidx], hidx,
      Nat.cast_mul, Real.sqrt_mul (by positivity), Nat.cast_add, Nat.cast_one, mul_assoc]

private lemma mem_hermiteAnnihilationPMap_domain_of_summable {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hs : Summable fun m : ℕ ↦ (m : ℝ) * ‖⟪f, TauCeti.hermiteFunctionLp ℝ m⟫_ℝ‖ ^ 2) :
    f ∈ hermiteAnnihilationPMap.domain := by
  let c : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) + 1) * ⟪f, TauCeti.hermiteFunctionLp ℝ (n + 1)⟫_ℝ
  have hc_sum : Summable fun n : ℕ ↦ ‖c n‖ ^ 2 := ((summable_nat_add_iff 1).mpr hs).congr fun n ↦ by
    dsimp only [c]; rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
  let g := (TauCeti.hermiteHilbertBasis ℝ).repr.symm ⟨c, memℓp_gen (by simpa using hc_sum)⟩
  have hg_coord : ∀ n : ℕ, ⟪g, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ = c n := fun n ↦ by
    rw [real_inner_comm, ← TauCeti.hermiteHilbertBasis_repr_apply,
      LinearIsometryEquiv.apply_symm_apply]
  refine ⟨g, fun φ ↦ ?_⟩; let Cφ := (TauCeti.hermiteCreationCLM φ).toLp 2 volume
  rw [← TauCeti.tsum_inner_mul_inner_hermiteFunctionLp g (φ.toLp 2 volume),
    ← TauCeti.tsum_inner_mul_inner_hermiteFunctionLp f Cφ]
  have hterm : ∀ m : ℕ, ⟪TauCeti.hermiteFunctionLp ℝ m, Cφ⟫_ℝ =
      Real.sqrt (m : ℝ) * ⟪TauCeti.hermiteFunctionLp ℝ (m - 1), φ.toLp 2 volume⟫_ℝ := fun m ↦ by
    rw [← hermiteSchwartzMap_toLp m, ← hermiteAnnihilationPMap_def ⟨_,
        schwartz_toLp_mem_hermiteAnnihilationPMap_domain (TauCeti.hermiteSchwartzMap m)⟩ φ,
      hermiteAnnihilationPMap_schwartz_toLp,
      TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap, schwartz_toLp_smul,
      hermiteSchwartzMap_toLp, real_inner_smul_left]
  have hsum_rhs' : Summable fun m : ℕ ↦ ⟪f, TauCeti.hermiteFunctionLp ℝ m⟫_ℝ *
      ⟪TauCeti.hermiteFunctionLp ℝ m, Cφ⟫_ℝ := by
    simpa using (TauCeti.hermiteHilbertBasis ℝ).summable_inner_mul_inner f Cφ
  rw [← hsum_rhs'.sum_add_tsum_nat_add 1, Finset.sum_range_one, hterm 0, Nat.cast_zero,
    Real.sqrt_zero, zero_mul, mul_zero, zero_add]
  exact tsum_congr fun n ↦ by
    rw [hg_coord n, hterm (n + 1), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    dsimp only [c]; ring

/-- Spectral characterization of the iterated annihilation domain `D(A^l)`:
`f ∈ D(A^l) ↔ Summable (fun n ↦ n.descFactorial l * ‖⟪f, h_n⟫_ℝ‖²)`. -/
theorem mem_hermiteAnnihilationIter_domain_iff_summable (l : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    f ∈ (hermiteAnnihilationIter l).domain ↔ Summable fun n : ℕ ↦
      (Nat.descFactorial n l : ℝ) * ‖⟪f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ‖ ^ 2 := by
  constructor
  · intro hf; rw [← summable_nat_add_iff l]
    exact (TauCeti.summable_norm_sq_inner_hermiteFunctionLp
      (hermiteAnnihilationIter l ⟨f, hf⟩)).congr fun k ↦ by
      rw [real_inner_comm, inner_hermiteAnnihilationIter_hermiteFunctionLp, norm_mul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  · induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hs
      have hsl : Summable fun n : ℕ ↦
          (Nat.descFactorial n l : ℝ) * ‖⟪f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ‖ ^ 2 := by
        rw [← summable_nat_add_iff (l + 1)] at hs ⊢
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
        have hle : Nat.descFactorial (k + (l + 1)) l ≤ Nat.descFactorial (k + (l + 1)) (l + 1) := by
          rw [Nat.descFactorial_succ, show k + (l + 1) - l = k + 1 by omega]
          exact Nat.le_mul_of_pos_left _ (by omega)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
      refine mem_hermiteAnnihilationIter_domain_succ.mpr
        ⟨ih hsl, mem_hermiteAnnihilationPMap_domain_of_summable ?_⟩
      exact ((summable_nat_add_iff l).mpr hs).congr fun n ↦ by
        rw [inner_hermiteAnnihilationIter_hermiteFunctionLp, norm_mul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          ← mul_assoc, ← Nat.cast_mul, Nat.descFactorial_succ, show n + l - l = n by omega]

/-- Parseval identity for `hermiteAnnihilationIter l`:
`‖A^l f‖² = ∑'_{n=0}^∞ n.descFactorial l * ‖⟪f, h_n⟫_ℝ‖²`. -/
theorem norm_hermiteAnnihilationIter_sq_eq_tsum (l : ℕ) (f : (hermiteAnnihilationIter l).domain) :
    ‖hermiteAnnihilationIter l f‖ ^ 2 = ∑' n : ℕ, (Nat.descFactorial n l : ℝ) *
      ‖⟪(f : Lp ℝ 2 (volume : Measure ℝ)), TauCeti.hermiteFunctionLp ℝ n⟫_ℝ‖ ^ 2 := by
  have hs := (mem_hermiteAnnihilationIter_domain_iff_summable l f.1).mp f.2
  rw [← hs.sum_add_tsum_nat_add l, ← TauCeti.tsum_norm_sq_inner_hermiteFunctionLp
    (hermiteAnnihilationIter l f)]
  have hhead : ∑ n ∈ Finset.range l, (Nat.descFactorial n l : ℝ) *
      ‖⟪(f : Lp ℝ 2 (volume : Measure ℝ)), TauCeti.hermiteFunctionLp ℝ n⟫_ℝ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hn), Nat.cast_zero, zero_mul]
  rw [hhead, zero_add]; exact tsum_congr fun k ↦ by
    rw [real_inner_comm, inner_hermiteAnnihilationIter_hermiteFunctionLp, norm_mul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      add_comm k l]

/-! ### 3. Algebraic Ladder Error Estimate and Non-Symmetry of `A` -/

/-- Real product formula for the falling factorial: for `l ≤ N`,
`(N.descFactorial l : ℝ) = ∏ j ∈ Finset.range l, ((N : ℝ) - j)`. -/
theorem cast_descFactorial_eq_prod_range {l N : ℕ} (hlN : l ≤ N) :
    (Nat.descFactorial N l : ℝ) = ∏ j ∈ Finset.range l, ((N : ℝ) - (j : ℝ)) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih (by omega), Nat.cast_mul,
      Nat.cast_sub (by omega), mul_comm]

private lemma descFactorial_mono_left (l : ℕ) {a b : ℕ} (hab : a ≤ b) :
    Nat.descFactorial a l ≤ Nat.descFactorial b l := by
  induction l with
  | zero => simp
  | succ _ ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]; exact Nat.mul_le_mul (by omega) ih

/-- Sharp `c = 1` Hermite truncation error bound in terms of `A^l`: for `1 ≤ l ≤ N` and
`f ∈ D(A^l)`, `‖f - P_N f‖ ≤ (√(N.descFactorial l))⁻¹ * ‖A^l f‖`. -/
theorem norm_sub_hermiteProjCLM_le {l N : ℕ} (_hl : 1 ≤ l) (hlN : l ≤ N)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (hf : f ∈ (hermiteAnnihilationIter l).domain) :
    ‖f - hermiteProjCLM N f‖ ≤
      (Real.sqrt (Nat.descFactorial N l : ℝ))⁻¹ * ‖hermiteAnnihilationIter l ⟨f, hf⟩‖ := by
  have hd_pos : (0 : ℝ) < (Nat.descFactorial N l : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hlN)
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hd_pos)]
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt hd_pos.le, norm_sub_hermiteProjCLM_sq_eq_tsum,
    norm_hermiteAnnihilationIter_sq_eq_tsum, ← tsum_mul_left]
  have hs_full := (mem_hermiteAnnihilationIter_domain_iff_summable l f).mp hf
  have hs_tail : Summable fun k : ℕ ↦
      (Nat.descFactorial (N + k) l : ℝ) * ‖⟪f, TauCeti.hermiteFunctionLp ℝ (N + k)⟫_ℝ‖ ^ 2 := by
    simpa only [add_comm N] using (summable_nat_add_iff N).mpr hs_full
  have hs_sub : Summable fun k : ℕ ↦ ‖⟪f, TauCeti.hermiteFunctionLp ℝ (N + k)⟫_ℝ‖ ^ 2 := by
    simpa only [real_inner_comm f, add_comm N] using
      (summable_nat_add_iff N).mpr (TauCeti.summable_norm_sq_inner_hermiteFunctionLp f)
  calc ∑' k : ℕ, (Nat.descFactorial N l : ℝ) * ‖⟪f, TauCeti.hermiteFunctionLp ℝ (N + k)⟫_ℝ‖ ^ 2
      ≤ ∑' k : ℕ, (Nat.descFactorial (N + k) l : ℝ) *
          ‖⟪f, TauCeti.hermiteFunctionLp ℝ (N + k)⟫_ℝ‖ ^ 2 := (hs_sub.mul_left _).tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast descFactorial_mono_left l (Nat.le_add_right N k)) (sq_nonneg _))
          hs_tail
    _ = ∑' k : ℕ, (Nat.descFactorial (k + N) l : ℝ) *
          ‖⟪f, TauCeti.hermiteFunctionLp ℝ (k + N)⟫_ℝ‖ ^ 2 :=
        tsum_congr fun k ↦ by rw [add_comm N k]
    _ ≤ ∑' n : ℕ, (Nat.descFactorial n l : ℝ) * ‖⟪f, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ‖ ^ 2 := by
        rw [← hs_full.sum_add_tsum_nat_add N]; exact le_add_of_nonneg_left
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Existential form of the Hermite truncation error estimate. -/
theorem exists_const_norm_sub_hermiteProjCLM_le : ∃ c > 0, ∀ ⦃l N : ℕ⦄, 1 ≤ l → l ≤ N →
    ∀ (f : Lp ℝ 2 (volume : Measure ℝ)) (hf : f ∈ (hermiteAnnihilationIter l).domain),
      ‖f - hermiteProjCLM N f‖ ≤ c * (Real.sqrt (Nat.descFactorial N l : ℝ))⁻¹ *
        ‖hermiteAnnihilationIter l ⟨f, hf⟩‖ :=
  ⟨1, zero_lt_one, fun _ _ hl hlN f hf ↦ by
    simpa only [one_mul] using norm_sub_hermiteProjCLM_le hl hlN f hf⟩

/-- `hermiteAnnihilationPMap` is not formally symmetric:
`⟪A h_1, h_0⟫_ℝ = 1 ≠ 0 = ⟪h_1, A h_0⟫_ℝ`. -/
theorem not_isSymmetric_hermiteAnnihilationPMap :
    ¬ hermiteAnnihilationPMap.IsFormalAdjoint hermiteAnnihilationPMap := by
  intro hsym; have h := hsym
    ⟨TauCeti.hermiteFunctionLp ℝ 1, hermiteFunctionLp_mem_hermiteAnnihilationPMap_domain 1⟩
    ⟨TauCeti.hermiteFunctionLp ℝ 0, hermiteFunctionLp_mem_hermiteAnnihilationPMap_domain 0⟩
  rw [hermiteAnnihilationPMap_hermiteFunctionLp_pos le_rfl,
    hermiteAnnihilationPMap_hermiteFunctionLp_zero] at h
  simp only [Nat.cast_one, Real.sqrt_one, Nat.sub_self, one_smul, inner_zero_right,
    TauCeti.inner_hermiteFunctionLp_zero_zero] at h; exact one_ne_zero h

/-- The Dirac annihilation operator `hermiteAnnihilationPMap` is not self-adjoint on `L²(ℝ)`. -/
theorem not_isSelfAdjoint_hermiteAnnihilationPMap : ¬ IsSelfAdjoint hermiteAnnihilationPMap := by
  intro hsa; have hfa := LinearPMap.adjoint_isFormalAdjoint hsa.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hsa] at hfa; exact not_isSymmetric_hermiteAnnihilationPMap hfa

/-! ### 4. Convergence Exponent and Counterexamples to the Unrestricted Statement -/

/-- Exponential convergence exponent `κ(γ)` for entire functions with real-axis decay
`exp(-α |x|^γ)`: `γ / 2` for `γ < 2`, `γ / (2 * (γ - 1))` for `2 < γ`, and `1` at `γ = 2`. -/
def hermiteEntireExponent (γ : ℝ) : ℝ :=
  if γ < 2 then γ / 2 else if 2 < γ then γ / (2 * (γ - 1)) else 1

/-- Definitional equation for `MeasureTheory.hermiteEntireExponent`. -/
theorem hermiteEntireExponent_def (γ : ℝ) : hermiteEntireExponent γ =
    if γ < 2 then γ / 2 else if 2 < γ then γ / (2 * (γ - 1)) else 1 := by rfl

@[simp, grind =] theorem hermiteEntireExponent_of_lt_two {γ : ℝ} (hγ : γ < 2) :
    hermiteEntireExponent γ = γ / 2 := by rw [hermiteEntireExponent_def, ite_eq_left hγ]

@[simp, grind =] theorem hermiteEntireExponent_two : hermiteEntireExponent 2 = 1 := by
  rw [hermiteEntireExponent_def]; norm_num

@[simp, grind =] theorem hermiteEntireExponent_of_two_lt {γ : ℝ} (hγ : 2 < γ) :
    hermiteEntireExponent γ = γ / (2 * (γ - 1)) := by
  rw [hermiteEntireExponent_def, ite_eq_right (not_lt_of_gt hγ), ite_eq_left hγ]

/-- Positivity of `hermiteEntireExponent γ` for every `0 < γ`. -/
theorem hermiteEntireExponent_pos {γ : ℝ} (hγ : 0 < γ) : 0 < hermiteEntireExponent γ := by
  rcases lt_trichotomy γ 2 with hlt | rfl | hgt
  · rw [hermiteEntireExponent_of_lt_two hlt]; linarith
  · rw [hermiteEntireExponent_two]; exact zero_lt_one
  · rw [hermiteEntireExponent_of_two_lt hgt]; exact div_pos hγ (by linarith)

/-- Polynomial-versus-stretched-exponential bound: for `p ≥ 0`, `μ > 0`, and `κ > 0`,
`t^p * exp(-μ * t^κ)` is bounded on `[1, ∞)`. -/
theorem rpow_mul_exp_neg_le_const (p : ℝ) (_hp : 0 ≤ p) (μ κ : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) :
    ∃ B > 0, ∀ t : ℝ, 1 ≤ t → t ^ p * Real.exp (-μ * t ^ κ) ≤ B := by
  let M : ℕ := ⌈p / κ⌉₊ + 1
  have hMκ : p ≤ (M : ℝ) * κ := by
    dsimp only [M]; push_cast; linarith [(div_le_iff₀ hκ).mp (Nat.le_ceil (p / κ))]
  refine ⟨(M.factorial : ℝ) / μ ^ M + 1, by positivity, fun t ht ↦ ?_⟩
  have hpow : t ^ p ≤ (t ^ κ) ^ M := by
    rw [← Real.rpow_natCast (t ^ κ) M, ← Real.rpow_mul (zero_lt_one.trans_le ht).le, mul_comm κ]
    exact Real.rpow_le_rpow_of_exponent_le ht hMκ
  have hexp := Real.pow_div_factorial_le_exp (μ * t ^ κ) (by positivity) M
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr M.factorial_pos)] at hexp
  have hprod : (t ^ κ) ^ M * Real.exp (-μ * t ^ κ) ≤ (M.factorial : ℝ) / μ ^ M := by
    rw [le_div_iff₀ (pow_pos hμ M)]
    calc ((t ^ κ) ^ M * Real.exp (-μ * t ^ κ)) * μ ^ M
        = (μ ^ M * (t ^ κ) ^ M) * Real.exp (-μ * t ^ κ) := by ring
      _ ≤ (Real.exp (μ * t ^ κ) * (M.factorial : ℝ)) * Real.exp (-μ * t ^ κ) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = (M.factorial : ℝ) := by rw [mul_assoc, mul_comm (M.factorial : ℝ), ← mul_assoc,
          ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
    (hprod.trans (le_add_of_nonneg_right zero_le_one))

/-- Summability of `n^d * exp(-μ * n^κ)` over `n : ℕ` for `μ > 0` and `κ > 0`. -/
theorem summable_nat_pow_mul_exp_neg_rpow (d : ℕ) {μ κ : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-μ * (n : ℝ) ^ κ) := by
  obtain ⟨B, _, hB⟩ := rpow_mul_exp_neg_le_const ((d : ℝ) + 2) (by positivity) μ κ hμ hκ
  rw [← summable_nat_add_iff 1]
  have hp2 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hp2.mul_left B)
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hBn := hB ((n + 1 : ℕ) : ℝ) hn1
  rw [Real.rpow_add (zero_lt_one.trans_le hn1), Real.rpow_natCast, Real.rpow_two, mul_assoc] at hBn
  calc ((n + 1 : ℕ) : ℝ) ^ d * Real.exp (-μ * ((n + 1 : ℕ) : ℝ) ^ κ)
      = (((n + 1 : ℕ) : ℝ) ^ d * (((n + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-μ * ((n + 1 : ℕ) : ℝ) ^ κ))) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by field_simp
    _ ≤ B * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hBn (by positivity)

/-- Rapidly oscillating real Gaussian `f(x) = exp(-x²) cos(exp(2x²))`. -/
def oscillatoryEntireGaussian (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2))

/-- Definitional equation for `MeasureTheory.oscillatoryEntireGaussian`. -/
theorem oscillatoryEntireGaussian_def (x : ℝ) :
    oscillatoryEntireGaussian x = Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2)) := by rfl

@[simp, grind =] theorem oscillatoryEntireGaussian_apply (x : ℝ) :
    oscillatoryEntireGaussian x = Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2)) := by rfl

/-- Entire complex extension `F(z) = exp(-z²) cos(exp(2z²))` of `oscillatoryEntireGaussian`. -/
def oscillatoryEntireGaussianComplex (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ 2)) * Complex.cos (Complex.exp (2 * z ^ 2))

/-- Definitional equation for `MeasureTheory.oscillatoryEntireGaussianComplex`. -/
theorem oscillatoryEntireGaussianComplex_def (z : ℂ) : oscillatoryEntireGaussianComplex z =
    Complex.exp (-(z ^ 2)) * Complex.cos (Complex.exp (2 * z ^ 2)) := by rfl

@[simp, grind =] theorem oscillatoryEntireGaussianComplex_apply (z : ℂ) :
    oscillatoryEntireGaussianComplex z =
      Complex.exp (-(z ^ 2)) * Complex.cos (Complex.exp (2 * z ^ 2)) := by rfl

/-- `oscillatoryEntireGaussianComplex` is an entire function on `ℂ`. -/
theorem differentiable_oscillatoryEntireGaussianComplex :
    Differentiable ℂ oscillatoryEntireGaussianComplex := by
  change Differentiable ℂ fun z : ℂ ↦ Complex.exp (-(z ^ 2)) * Complex.cos (Complex.exp (2 * z ^ 2))
  fun_prop

/-- `oscillatoryEntireGaussianComplex` restricts to `oscillatoryEntireGaussian` on `ℝ`. -/
@[grind =] theorem oscillatoryEntireGaussianComplex_ofReal (x : ℝ) :
    oscillatoryEntireGaussianComplex x = oscillatoryEntireGaussian x := by
  rw [oscillatoryEntireGaussianComplex_apply, oscillatoryEntireGaussian_apply]; push_cast; rfl

/-- Real-axis Gaussian decay `|oscillatoryEntireGaussian x| ≤ 1 * exp(-1 * |x|²)`. -/
theorem abs_oscillatoryEntireGaussian_le (x : ℝ) :
    |oscillatoryEntireGaussian x| ≤ 1 * Real.exp (-1 * |x| ^ (2 : ℝ)) := by
  rw [oscillatoryEntireGaussian_apply, abs_mul, abs_of_pos (Real.exp_pos _), one_mul,
    Real.rpow_two, sq_abs, neg_one_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- `oscillatoryEntireGaussian` belongs to `L²(ℝ)`. -/
theorem memLp_oscillatoryEntireGaussian :
    MemLp oscillatoryEntireGaussian 2 (volume : Measure ℝ) := by
  have hcont : Continuous oscillatoryEntireGaussian := by
    change Continuous fun x : ℝ ↦ Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2)); fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr <|
    (integrable_exp_neg_mul_sq (b := 2) zero_lt_two).mono'
      (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_oscillatoryEntireGaussian_le x) 2).trans_eq ?_
  rw [one_mul, Real.rpow_two, sq_abs, ← Real.exp_nat_mul]; congr 1; ring

/-- The `L²(ℝ)` class of `oscillatoryEntireGaussian` is nonzero. -/
theorem oscillatoryEntireGaussian_toLp_ne_zero :
    memLp_oscillatoryEntireGaussian.toLp oscillatoryEntireGaussian ≠ 0 := by
  intro hzero
  have hcont : Continuous oscillatoryEntireGaussian := by
    change Continuous fun x : ℝ ↦ Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2)); fun_prop
  have hae : oscillatoryEntireGaussian =ᵐ[volume] (0 : ℝ → ℝ) :=
    memLp_oscillatoryEntireGaussian.coeFn_toLp.symm.trans
      ((congrArg (fun u : Lp ℝ 2 (volume : Measure ℝ) ↦ (u : ℝ → ℝ)) hzero).eventuallyEq.trans
        (Lp.coeFn_zero ℝ 2 volume))
  let x₀ : ℝ := Real.sqrt (Real.log (2 * Real.pi) / 2)
  have hx₀ := congrFun ((Continuous.ae_eq_iff_eq volume hcont continuous_zero).mp hae) x₀
  have h2pi_gt1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hx₀_sq : 2 * x₀ ^ 2 = Real.log (2 * Real.pi) := by
    dsimp only [x₀]; rw [Real.sq_sqrt (div_nonneg (Real.log_nonneg h2pi_gt1.le) zero_le_two)]; ring
  rw [oscillatoryEntireGaussian_apply, hx₀_sq, Real.exp_log (by positivity),
    Real.cos_two_pi, mul_one] at hx₀; exact (Real.exp_pos _).ne' hx₀

private lemma hasDerivAt_oscillatoryEntireGaussian (x : ℝ) :
    HasDerivAt oscillatoryEntireGaussian
      (-2 * x * Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2)) -
        4 * x * Real.exp (x ^ 2) * Real.sin (Real.exp (2 * x ^ 2))) x := by
  have hneg : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x :=
    (((hasDerivAt_neg (x ^ 2)).comp x (hasDerivAt_pow 2 x)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have h1 := hneg.exp.congr_deriv (by ring : Real.exp (-(x ^ 2)) * -(2 * x) =
    -2 * x * Real.exp (-(x ^ 2)))
  have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x :=
    ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.exp (2 * t ^ 2)))
      (-(Real.sin (Real.exp (2 * x ^ 2)) * (4 * x * Real.exp (2 * x ^ 2)))) x :=
    (h2x.exp.cos).congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  have hexp_prod : Real.exp (-(x ^ 2)) * Real.exp (2 * x ^ 2) = Real.exp (x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination -4 * x * Real.sin (Real.exp (2 * x ^ 2)) * hexp_prod

private noncomputable def oscAraw (x : ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * (x * oscillatoryEntireGaussian x + deriv oscillatoryEntireGaussian x)

private lemma oscAraw_contDiff : ContDiff ℝ (⊤ : ℕ∞) oscAraw := by
  have hfun : oscAraw = fun x ↦ (Real.sqrt 2)⁻¹ *
      (x * (Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2))) +
        (-2 * x * Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2)) -
          4 * x * Real.exp (x ^ 2) * Real.sin (Real.exp (2 * x ^ 2)))) := by
    ext x
    rw [oscAraw, (hasDerivAt_oscillatoryEntireGaussian x).deriv, oscillatoryEntireGaussian_apply]
  rw [hfun]; fun_prop

private lemma osc_interval_setup {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (k : ℕ)
    (hk : Real.exp (2 * A₀ ^ 2) / (2 * Real.pi) + 2 < (k : ℝ)) :
    ∃ a b : ℝ, A₀ < a ∧ a < b ∧ 1 / (36 * (k : ℝ) * a) ≤ b - a ∧
      ∀ x ∈ Set.Icc a b, Real.sqrt ((k : ℝ) * Real.pi) * a ≤ -oscAraw x := by
  let U := (2 * (k : ℝ) + 1 / 4) * Real.pi; let V := (2 * (k : ℝ) + 3 / 4) * Real.pi
  let a := Real.sqrt (Real.log U / 2); let b := Real.sqrt (Real.log V / 2)
  have hpos_div : 0 < Real.exp (2 * A₀ ^ 2) / (2 * Real.pi) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk, hpos_div]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by linarith only [hk, hpos_div]
  have hU_exp : Real.exp (2 * A₀ ^ 2) < U := by
    have hmul := (div_lt_iff₀ (mul_pos zero_lt_two Real.pi_pos)).mp
      (by linarith only [hk] : Real.exp (2 * A₀ ^ 2) / (2 * Real.pi) < (k : ℝ))
    dsimp only [U]; linarith only [hmul, Real.pi_pos]
  have ha_gt : A₀ < a := Real.lt_sqrt_of_sq_lt (by
    have hlog := (Real.lt_log_iff_exp_lt (by positivity)).mpr hU_exp
    linarith only [hlog])
  have hUV : U < V := by dsimp only [U, V]; nlinarith [Real.pi_pos]
  have hlogU : 2 ≤ Real.log U := by
    have hA : 2 ≤ 2 * A₀ ^ 2 := by nlinarith only [hA₀]
    have hlog := (Real.lt_log_iff_exp_lt (by positivity)).mpr hU_exp
    linarith only [hA, hlog]
  have hlogV : 2 < Real.log V := hlogU.trans_lt (Real.log_lt_log (by positivity) hUV)
  have hab : a < b := Real.sqrt_lt_sqrt (by linarith only [hlogU])
    (div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hUV) zero_lt_two)
  have hb_le : b ≤ 2 * a := by
    have hU2 : 2 < U := by dsimp only [U]; nlinarith only [hk2, Real.two_le_pi]
    have hV2U : V ≤ 2 * U := by dsimp only [U, V]; nlinarith only [Real.pi_pos, hk2]
    have hlogV_le : Real.log V ≤ 2 * Real.log U :=
      (Real.log_le_log (by positivity) (by nlinarith only [hU2, hV2U] : V ≤ U ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_; dsimp only [a, b]
    rw [mul_pow, Real.sq_sqrt (by linarith only [hlogV]), Real.sq_sqrt (by linarith only [hlogU])]
    norm_num; linarith only [hlogV_le, hlogV]
  have hwidth : 1 / (36 * (k : ℝ) * a) ≤ b - a := by
    have hexp := Real.add_one_le_exp (Real.log U - Real.log V)
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
    have hV_pos : 0 < V := by positivity
    have hd : 1 / (6 * (k : ℝ)) ≤ 1 - U / V := by
      rw [one_sub_div hV_pos.ne', div_le_div_iff₀ (by positivity) hV_pos]; dsimp only [U, V]
      nlinarith only [Real.pi_pos, hk2]
    have hlog_diff : 1 / (6 * (k : ℝ)) ≤ Real.log V - Real.log U :=
      hd.trans (sub_le_iff_le_add.mpr (by linarith only [hexp]))
    have hsq : b ^ 2 - a ^ 2 = (Real.log V - Real.log U) / 2 := by
      dsimp only [a, b]
      rw [Real.sq_sqrt (by linarith only [hlogV]), Real.sq_sqrt (by linarith only [hlogU])]; ring
    have hba3a : b + a ≤ 3 * a := by
      have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
      linarith only [hb_le, ha_nn]
    have hprod : 1 / (12 * (k : ℝ)) ≤ (b - a) * (3 * a) := calc
      1 / (12 * (k : ℝ)) = (1 / (6 * (k : ℝ))) / 2 := by ring
      _ ≤ (Real.log V - Real.log U) / 2 := div_le_div_of_nonneg_right hlog_diff zero_le_two
      _ = (b - a) * (b + a) := by rw [← hsq]; ring
      _ ≤ (b - a) * (3 * a) := mul_le_mul_of_nonneg_left hba3a (sub_nonneg.mpr hab.le)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 36 * (k : ℝ) * a)]
    calc (1 : ℝ) = (1 / (12 * (k : ℝ))) * (12 * (k : ℝ)) := by field_simp [hk_pos.ne']
      _ ≤ ((b - a) * (3 * a)) * (12 * (k : ℝ)) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (b - a) * (36 * (k : ℝ) * a) := by ring
  refine ⟨a, b, ha_gt, hab, hwidth, fun x ⟨hx_lo, hx_hi⟩ ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (zero_lt_one.trans_le (hA₀.trans ha_gt.le)) hx_lo
  have hxa : a ^ 2 ≤ x ^ 2 := sq_le_sq₀ (Real.sqrt_nonneg _) hx_pos.le |>.mpr hx_lo
  have hxb : x ^ 2 ≤ b ^ 2 := sq_le_sq₀ hx_pos.le (Real.sqrt_nonneg _) |>.mpr hx_hi
  have hexp_lo : U ≤ Real.exp (2 * x ^ 2) := by
    rw [← Real.exp_log (by positivity : 0 < U)]; exact Real.exp_le_exp.mpr (by
      have h1 := hxa; dsimp only [a] at h1; rw [Real.sq_sqrt (by linarith)] at h1; linarith)
  have hexp_hi : Real.exp (2 * x ^ 2) ≤ V := by
    rw [← Real.exp_log (by positivity : 0 < V)]; exact Real.exp_le_exp.mpr (by
      have h1 := hxb; dsimp only [b] at h1; rw [Real.sq_sqrt (by linarith)] at h1; linarith)
  let θ : ℝ := Real.exp (2 * x ^ 2) - 2 * (k : ℝ) * Real.pi
  have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin θ := by
    rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs, ← Real.cos_pi_div_four]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      (abs_le.mpr ?_)
    dsimp only [θ, U, V] at hexp_lo hexp_hi ⊢; constructor <;> linarith [Real.pi_pos]
  have hs2 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hbig : 2 * x * Real.exp (x ^ 2) ≤ 4 * x * Real.exp (x ^ 2) * Real.sin θ :=
    (le_mul_of_one_le_right (by positivity) hs2).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_left hsin_ge (by positivity))
  have hsmall : |x * Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2))| ≤
      x * Real.exp (x ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx_pos.le)
  have hneg_araw : -oscAraw x = (Real.sqrt 2)⁻¹ * (4 * x * Real.exp (x ^ 2) * Real.sin θ +
      x * Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2))) := by
    rw [oscAraw, (hasDerivAt_oscillatoryEntireGaussian x).deriv, oscillatoryEntireGaussian_apply,
      show Real.sin (Real.exp (2 * x ^ 2)) = Real.sin θ by
        rw [show Real.exp (2 * x ^ 2) = θ + (k : ℤ) * (2 * Real.pi) by
          dsimp only [θ]; push_cast; ring, Real.sin_add_int_mul_two_pi]]; ring
  have hsum_ge : x * Real.exp (x ^ 2) ≤ 4 * x * Real.exp (x ^ 2) * Real.sin θ +
      x * Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2)) := by
    linarith [neg_abs_le (x * Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2)))]
  have hnonneg : 0 ≤ -oscAraw x := by
    rw [hneg_araw]; exact mul_nonneg (by positivity) (le_trans (by positivity) hsum_ge)
  refine (sq_le_sq₀ (by positivity) hnonneg).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), hneg_araw, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
  have hUk_ge : 2 * (k : ℝ) * Real.pi ≤ Real.exp (2 * x ^ 2) := by
    dsimp only [U] at hexp_lo; linarith [Real.pi_pos]
  calc (k : ℝ) * Real.pi * a ^ 2 = (1 / 2) * a ^ 2 * (2 * (k : ℝ) * Real.pi) := by ring
    _ ≤ (1 / 2) * x ^ 2 * Real.exp (2 * x ^ 2) := mul_le_mul
        (mul_le_mul_of_nonneg_left hxa (by positivity)) hUk_ge (by positivity) (by positivity)
    _ = 2⁻¹ * (x * Real.exp (x ^ 2)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_comm (2 : ℝ)]; ring
    _ ≤ 2⁻¹ * _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_ge 2)
        (by positivity)

private lemma osc_bump_contradiction {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hg : ∀ φ : 𝓢(ℝ, ℝ), ⟪g, φ.toLp 2 volume⟫_ℝ =
      ⟪memLp_oscillatoryEntireGaussian.toLp oscillatoryEntireGaussian,
        (TauCeti.hermiteCreationCLM φ).toLp 2 volume⟫_ℝ)
    {k : ℕ} {a b : ℝ} (hab : a < b)
    (hpt : ∀ x ∈ Set.Icc a b, Real.sqrt ((k : ℝ) * Real.pi) * a ≤ -oscAraw x) (ha0 : 0 ≤ a) :
    ((b - a) * (k : ℝ) * Real.pi * a ^ 2) / 4 ≤ ‖g‖ ^ 2 := by
  let c := (a + b) / 2
  let χ : ContDiffBump c := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  let φS : 𝓢(ℝ, ℝ) := χ.hasCompactSupport.toSchwartzMap (χ.contDiff (n := (⊤ : ℕ∞)))
  have hφS_coe : ∀ x : ℝ, φS x = χ x := χ.hasCompactSupport.toSchwartzMap_toFun _
  have hχ_supp : ∀ x ∉ Set.Icc a b, χ x = 0 := fun x hx ↦ χ.zero_of_le_dist <| by
    rw [Real.dist_eq]; by_contra hlt; rw [not_le] at hlt; apply hx; have := abs_lt.mp hlt
    exact ⟨by dsimp only [c, χ] at this ⊢; linarith, by dsimp only [c, χ] at this ⊢; linarith⟩
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) oscillatoryEntireGaussian := by
    change ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ Real.exp (-(x ^ 2)) * Real.cos (Real.exp (2 * x ^ 2))
    fun_prop
  have hχ_cont : Continuous (χ : ℝ → ℝ) := (χ.contDiff (n := (⊤ : ℕ∞))).continuous
  let H := fun x ↦ (Real.sqrt 2)⁻¹ * (oscillatoryEntireGaussian x * χ x)
  let H' := fun x ↦ (Real.sqrt 2)⁻¹ *
    (deriv oscillatoryEntireGaussian x * χ x + oscillatoryEntireGaussian x * deriv χ x)
  have hH_d : ∀ x : ℝ, HasDerivAt H (H' x) x := fun x ↦ (((hf_sm.differentiable (by simp))
    x).hasDerivAt.mul (((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp))
      x).hasDerivAt).const_mul _
  have hH_int : Integrable H volume := ((hf_sm.continuous.mul hχ_cont).const_mul
    _).integrable_of_hasCompactSupport ((χ.hasCompactSupport.mul_left).comp_left (mul_zero _))
  have hlhs_int : Integrable (fun x ↦ oscAraw x * χ x) volume :=
    (oscAraw_contDiff.continuous.mul hχ_cont).integrable_of_hasCompactSupport
      χ.hasCompactSupport.mul_left
  obtain ⟨hrhs_int, hrhs_in⟩ := integrable_and_inner_toLp_eq memLp_oscillatoryEntireGaussian
    ((TauCeti.hermiteCreationCLM φS).memLp 2 volume)
  have hH'_eq : H' = fun x ↦ oscAraw x * χ x -
      oscillatoryEntireGaussian x * TauCeti.hermiteCreationCLM φS x := by
    ext x; dsimp only [H']
    rw [oscAraw, TauCeti.hermiteCreationCLM_apply_apply, show (φS : ℝ → ℝ) = χ from funext hφS_coe]
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hH_d (hH'_eq ▸ hlhs_int.sub hrhs_int)
    hH_int
  rw [hH'_eq, integral_sub hlhs_int hrhs_int, sub_eq_zero] at hzero
  have hin_eq : ⟪g, φS.toLp 2 volume⟫_ℝ = ∫ x : ℝ, oscAraw x * χ x := by
    rw [hg φS, show (TauCeti.hermiteCreationCLM φS).toLp 2 volume =
      ((TauCeti.hermiteCreationCLM φS).memLp 2 volume).toLp _ from rfl, hrhs_in, ← hzero]
  let J := (b - a) / 2 * (Real.sqrt ((k : ℝ) * Real.pi) * a)
  have hns : 0 ≤ Real.sqrt ((k : ℝ) * Real.pi) * a := mul_nonneg (Real.sqrt_nonneg _) ha0
  have hinner_lb : J ≤ -⟪g, φS.toLp 2 volume⟫_ℝ := by
    rw [hin_eq, ← integral_neg]
    have hsub_in : Set.Icc (c - (b - a) / 4) (c + (b - a) / 4) ⊆ Set.Icc a b := fun x ⟨h1, h2⟩ ↦
      ⟨by dsimp only [c] at h1; linarith, by dsimp only [c] at h2; linarith⟩
    calc J = ∫ _ in Set.Icc (c - (b - a) / 4) (c + (b - a) / 4),
          Real.sqrt ((k : ℝ) * Real.pi) * a := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; dsimp only [J]; ring_nf
      _ ≤ ∫ x in Set.Icc (c - (b - a) / 4) (c + (b - a) / 4), -(oscAraw x * χ x) :=
          setIntegral_mono_on (integrableOn_const (by simp)) hlhs_int.neg.integrableOn
            measurableSet_Icc fun x hx ↦ by
            have hb : x ∈ Metric.closedBall c χ.rIn := by rw [Real.closedBall_eq_Icc]; exact hx
            rw [χ.one_of_mem_closedBall hb, mul_one]; exact hpt x (hsub_in hx)
      _ ≤ ∫ x : ℝ, -(oscAraw x * χ x) := setIntegral_le_integral hlhs_int.neg (.of_forall fun x ↦ by
          dsimp only; rw [Pi.zero_apply]; by_cases hx : x ∈ Set.Icc a b
          · rw [← neg_mul]; exact mul_nonneg (by linarith [hpt x hx, hns]) χ.nonneg
          · rw [hχ_supp x hx, mul_zero, neg_zero])
  obtain ⟨_, hφ_in⟩ := integrable_and_inner_toLp_eq (φS.memLp 2 volume) (φS.memLp 2 volume)
  have heq_toLp : (φS.memLp 2 volume).toLp φS = φS.toLp 2 volume := rfl
  have hnorm_le : ‖φS.toLp 2 volume‖ ^ 2 ≤ b - a := by
    rw [← real_inner_self_eq_norm_sq, ← heq_toLp, hφ_in]
    have hχ2 : Integrable (fun x : ℝ ↦ χ x * χ x) volume :=
      (hχ_cont.mul hχ_cont).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
    calc ∫ x : ℝ, φS x * φS x = ∫ x : ℝ, χ x * χ x :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hφS_coe])
      _ = ∫ x in Set.Icc a b, χ x * χ x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hχ_supp x hx]).symm
      _ ≤ ∫ _ in Set.Icc a b, (1 : ℝ) := setIntegral_mono_on hχ2.integrableOn
          (integrableOn_const (by simp)) measurableSet_Icc fun x _ ↦ by
            nlinarith [χ.nonneg (x := x), χ.le_one (x := x)]
      _ = b - a := by rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
  have hcs : J ^ 2 ≤ ‖g‖ ^ 2 * (b - a) := calc
    J ^ 2 ≤ (-⟪g, φS.toLp 2 volume⟫_ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hinner_lb 2
    _ = |⟪g, φS.toLp 2 volume⟫_ℝ| ^ 2 := by rw [neg_sq, sq_abs]
    _ ≤ (‖g‖ * ‖φS.toLp 2 volume‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm g (φS.toLp 2 volume)) 2
    _ = ‖g‖ ^ 2 * ‖φS.toLp 2 volume‖ ^ 2 := mul_pow _ _ 2
    _ ≤ ‖g‖ ^ 2 * (b - a) := mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg _)
  rw [show J ^ 2 = ((b - a) * (b - a) * (k : ℝ) * Real.pi * a ^ 2) / 4 by
    dsimp only [J]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring] at hcs
  exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr hab)

/-- Despite extending to an entire function on `ℂ` and satisfying `|f(x)| ≤ exp(-|x|²)` on `ℝ`,
`oscillatoryEntireGaussian` does not belong to `hermiteAnnihilationPMap.domain`. -/
theorem oscillatoryEntireGaussian_toLp_not_mem_hermiteAnnihilationPMap_domain :
    memLp_oscillatoryEntireGaussian.toLp oscillatoryEntireGaussian ∉
      hermiteAnnihilationPMap.domain := by
  rintro ⟨g, hg⟩
  obtain ⟨A₀, hA₀, hA₀_rhs⟩ : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ 144 * (‖g‖ ^ 2 + 1) / Real.pi ≤ A₀ :=
    ⟨max 1 (144 * (‖g‖ ^ 2 + 1) / Real.pi), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (2 * A₀ ^ 2) / (2 * Real.pi) + 2)
  obtain ⟨a, b, ha_gt, hab, hwidth, hpt⟩ := osc_interval_setup hA₀ k hk
  have hpos_div : 0 < Real.exp (2 * A₀ ^ 2) / (2 * Real.pi) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hle := osc_bump_contradiction hg hab hpt (zero_le_one.trans (hA₀.trans ha_gt.le))
  have h1 : a * Real.pi / 36 ≤ (b - a) * (k : ℝ) * Real.pi * a ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hwidth (by positivity : 0 ≤ (k : ℝ) * Real.pi * a ^ 2)
    have ha_ne : a ≠ 0 := (zero_lt_one.trans_le (hA₀.trans ha_gt.le)).ne'
    have heq : (1 / (36 * (k : ℝ) * a)) * ((k : ℝ) * Real.pi * a ^ 2) = a * Real.pi / 36 := by
      field_simp [hk_pos.ne', ha_ne]
    linarith [heq, hm]
  linarith [hle, h1, (div_lt_iff₀ Real.pi_pos).mp (hA₀_rhs.trans_lt ha_gt)]

/-- The Hermite coefficients of `oscillatoryEntireGaussian` admit no stretched-exponential upper
bound `c' * exp(-ν * n^κ)` with `c' > 0`, `ν > 0`, and `κ > 0`. -/
theorem not_exists_exp_hermite_coeff_bound_oscillatoryEntireGaussian :
    ¬ ∃ c' > 0, ∃ ν > 0, ∃ κ > (0 : ℝ), ∀ n : ℕ,
        |⟪memLp_oscillatoryEntireGaussian.toLp oscillatoryEntireGaussian,
            TauCeti.hermiteFunctionLp ℝ n⟫_ℝ| ≤ c' * Real.exp (-ν * (n : ℝ) ^ κ) := by
  rintro ⟨c', _, ν, hν, κ, hκ, hbound⟩
  have hdom : Summable fun n : ℕ ↦ c' ^ 2 * ((n : ℝ) ^ 1 * Real.exp (-(2 * ν) * (n : ℝ) ^ κ)) :=
    (summable_nat_pow_mul_exp_neg_rpow 1 (by positivity) hκ).mul_left (c' ^ 2)
  have h1 : Summable fun n : ℕ ↦ (Nat.descFactorial n 1 : ℝ) *
      ‖⟪memLp_oscillatoryEntireGaussian.toLp oscillatoryEntireGaussian,
          TauCeti.hermiteFunctionLp ℝ n⟫_ℝ‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    rw [Nat.descFactorial_one, Real.norm_eq_abs]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hbound n) 2
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-ν * (n : ℝ) ^ κ) = -(2 * ν) * (n : ℝ) ^ κ by push_cast; ring] at hb
    calc (n : ℝ) * |⟪memLp_oscillatoryEntireGaussian.toLp oscillatoryEntireGaussian,
            TauCeti.hermiteFunctionLp ℝ n⟫_ℝ| ^ 2
        ≤ (n : ℝ) * (c' ^ 2 * Real.exp (-(2 * ν) * (n : ℝ) ^ κ)) :=
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
      _ = c' ^ 2 * ((n : ℝ) ^ 1 * Real.exp (-(2 * ν) * (n : ℝ) ^ κ)) := by rw [pow_one]; ring
  have hmem := (mem_hermiteAnnihilationIter_domain_iff_summable 1
    (memLp_oscillatoryEntireGaussian.toLp oscillatoryEntireGaussian)).mpr h1
  rw [hermiteAnnihilationIter_one] at hmem
  exact oscillatoryEntireGaussian_toLp_not_mem_hermiteAnnihilationPMap_domain hmem

/-- All Hermite expansion coefficients of `hermiteFunctionLp ℝ 0` with `n ≥ 1` vanish. -/
theorem hermiteFunctionLp_zero_coeff_eq_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ⟪TauCeti.hermiteFunctionLp ℝ 0, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ = 0 := by
  rw [inner_hermiteFunctionLp_eq_ite, ite_eq_right (by omega)]

/-- No choice of `c' > 0` and `ν > 0` makes `|⟪h_0, h_n⟫_ℝ| / (c' * exp(-ν * n)) → 1`. -/
theorem not_exists_tendsto_ratio_hermiteFunctionLp_zero :
    ¬ ∃ c' > 0, ∃ ν > 0, Tendsto (fun n : ℕ ↦
        |⟪TauCeti.hermiteFunctionLp ℝ 0, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ| /
          (c' * Real.exp (-ν * (n : ℝ)))) atTop (𝓝 1) := by
  rintro ⟨c', _, ν, _, htend⟩
  have hzero : Tendsto (fun n : ℕ ↦
      |⟪TauCeti.hermiteFunctionLp ℝ 0, TauCeti.hermiteFunctionLp ℝ n⟫_ℝ| /
        (c' * Real.exp (-ν * (n : ℝ)))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only; rw [hermiteFunctionLp_zero_coeff_eq_zero_of_pos hn, abs_zero, zero_div]
  exact one_ne_zero (tendsto_nhds_unique htend hzero)

end Papers.arxiv_2604_16975
