module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Papers.arxiv_2604_20988.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Optimality, Local Reduction, Polyhedral AVI KKT, and Branchwise Stationarity for MPECs

This module formalizes the self-contained optimality, sensitivity reduction, affine variational
inequality (AVI) KKT equivalence, and branchwise tangent-cone results of the workshop notes:

1. **Pseudoconvexity**: definition of `IsPseudoconvexOn`, sufficiency of global convexity and
   differentiability on any (possibly nonconvex) feasible set `ℱ`, and a smooth nonconvex cubic
   witness demonstrating strictness beyond convexity.
2. **Local single-valued reduction and directional necessary conditions**: equivalence of local
   minimizers of the MPEC and the reduced problem `f̃(x) = f(x, y(x))` under local
   single-valuedness, directional chain rule for `f̃`, exact Bouligand tangent-cone representation
   and stationarity equivalence under `IsBasicImplicitFunctionAt` / `HasBasicImplicitFunctionProp`,
   a concrete non-vacuity witness for `HasBasicImplicitFunctionProp`, and first-order directional
   necessary conditions over `posTangentConeAt X xBar`.
3. **AVI KKT sufficiency**: on a polyhedral lower-level feasible set
   `C(x) = {y : D x + E y + b ≤ 0}`, existence of nonnegative KKT multipliers `λ` satisfying
   `P x + Q y + q + Eᵀ λ = 0` and complementarity implies `y` solves the lower-level AVI.
4. **Finite unions of closed pieces and branchwise stationarity**: exact Bouligand tangent cone
   of a finite union of closed sets after discarding pieces missing `zBar`, and equivalence of
   single-cone and branchwise first-order necessary conditions.

## Main declarations

- `Papers.arxiv_2604_20988.IsPseudoconvexOn`,
  `Papers.arxiv_2604_20988.isPseudoconvexOn_def`,
  `Papers.arxiv_2604_20988.isPseudoconvexOn_iff_inner_gradient`,
  `Papers.arxiv_2604_20988.IsPseudoconvexOn.of_convexOn_univ`,
  `Papers.arxiv_2604_20988.exists_strictlyPseudoconvex_not_convexOn`: pseudoconvexity,
  Hilbert-space gradient equivalence, differentiable-convex producer on arbitrary sets, and
  nonconvex cubic witness.
- `Papers.arxiv_2604_20988.isLocalMinOn_reduced_of_isLocalMinOn_mpec`,
  `Papers.arxiv_2604_20988.isLocalMinOn_mpec_of_isLocalMinOn_reduced`,
  `Papers.arxiv_2604_20988.hasDirDerivAt_reduced_comp`,
  `Papers.arxiv_2604_20988.posTangentConeAt_mpecFeasibleSet_of_bif`,
`Papers.arxiv_2604_20988.exists_posTangentConeAt_mpecFeasibleSet_of_hasBasicImplicitFunctionProp`,
  `Papers.arxiv_2604_20988.mpec_stationary_iff_reduced_stationary_of_bif`,
  `Papers.arxiv_2604_20988.mpec_grad_stationary_iff_reduced_stationary_of_bif`,
  `Papers.arxiv_2604_20988.exists_witness_hasBasicImplicitFunctionProp`,
  `Papers.arxiv_2604_20988.reduced_dirDeriv_nonneg_of_isLocalMinOn`: local implicit reduction,
  BIF tangent-cone representation, Fréchet and partial-gradient stationarity equivalences,
  BIF non-vacuity witness, and directional necessary conditions.
- `Papers.arxiv_2604_20988.isVariationalInequalitySol_polyhedral_of_kkt`: sufficiency of the
  lower-level KKT system for affine variational inequalities over polyhedral sets.
- `Papers.arxiv_2604_20988.posTangentConeAt_iUnion`,
  `Papers.arxiv_2604_20988.posTangentConeAt_iUnion_active`,
  `Papers.arxiv_2604_20988.branchwise_stationarity_iff`: tangent cones of finite unions of
  closed sets and branchwise first-order stationarity.
- `Papers.arxiv_2604_20988.IsLocallyExactPenalty`,
  `Papers.arxiv_2604_20988.isLocalMinOn_constrained_of_isLocalMinOn_penalized`: local exact
  penalization predicate and penalized-to-constrained local minimizer implication.

## Source correspondence

- `ch4.tex`: `\label{ass:BIF}`, `\label{eq:reduced}`

## Formalization notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2604_20988

/-! ### 1. Pseudoconvexity -/

section Pseudoconvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` is **pseudoconvex** on `ℱ : Set E` if for all `zBar, z ∈ ℱ`,
`0 ≤ fderiv ℝ f zBar (z - zBar)` implies `f zBar ≤ f z`. -/
def IsPseudoconvexOn (f : E → ℝ) (ℱ : Set E) : Prop :=
  ∀ zBar ∈ ℱ, ∀ z ∈ ℱ, 0 ≤ fderiv ℝ f zBar (z - zBar) → f zBar ≤ f z

/-- Definitional unfolding of `IsPseudoconvexOn`. -/
theorem isPseudoconvexOn_def (f : E → ℝ) (ℱ : Set E) :
    IsPseudoconvexOn f ℱ =
      (∀ zBar ∈ ℱ, ∀ z ∈ ℱ, 0 ≤ fderiv ℝ f zBar (z - zBar) → f zBar ≤ f z) := rfl

/-- On a real Hilbert space, pseudoconvexity of a function differentiable on `ℱ` is equivalent to
the gradient inner-product condition `0 ≤ ⟪∇ f zBar, z - zBar⟫ → f zBar ≤ f z`. -/
theorem isPseudoconvexOn_iff_inner_gradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {ℱ : Set H} (hdiff : ∀ z ∈ ℱ, DifferentiableAt ℝ f z) :
    IsPseudoconvexOn f ℱ ↔
      ∀ zBar ∈ ℱ, ∀ z ∈ ℱ, 0 ≤ inner ℝ (∇ f zBar) (z - zBar) → f zBar ≤ f z := by
  have hfg : ∀ zBar ∈ ℱ, ∀ z ∈ ℱ,
      fderiv ℝ f zBar (z - zBar) = inner ℝ (∇ f zBar) (z - zBar) := by
    intro zBar hzBar z _
    have hg : HasFDerivAt f (InnerProductSpace.toDual ℝ H (∇ f zBar)) zBar :=
      hasGradientAt_iff_hasFDerivAt.mp (hdiff zBar hzBar).hasGradientAt
    have happ := DFunLike.congr_fun hg.fderiv (z - zBar)
    rw [InnerProductSpace.toDual_apply_apply] at happ
    exact happ
  constructor <;> intro h zBar hzBar z hz hge
  · exact h zBar hzBar z hz (by rwa [hfg zBar hzBar z hz])
  · exact h zBar hzBar z hz (by rwa [← hfg zBar hzBar z hz])

/-- Every convex function `f : E → ℝ` that is differentiable at every point of `ℱ` is
pseudoconvex on `ℱ` (for any subset `ℱ ⊆ E`, convex or nonconvex). -/
theorem IsPseudoconvexOn.of_convexOn_univ {f : E → ℝ} {ℱ : Set E}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : ∀ z ∈ ℱ, DifferentiableAt ℝ f z) :
    IsPseudoconvexOn f ℱ := by
  intro zBar hzBar z _ hderiv
  have hdir : HasDirDerivAt f (fderiv ℝ f zBar (z - zBar)) zBar (z - zBar) :=
    HasFDerivAt.hasDirDerivAt (hdiff zBar hzBar).hasFDerivAt (z - zBar)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (f (zBar + t • (z - zBar)) - f zBar) ≤ f z - f zBar := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with t ⟨ht0, ht1⟩
    have hcomb : zBar + t • (z - zBar) = (1 - t) • zBar + t • z := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hle := hconv.2 (mem_univ zBar) (mem_univ z)
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hle
    have hsub : f (zBar + t • (z - zBar)) - f zBar ≤ t * (f z - f zBar) := by linarith
    rw [smul_eq_mul]
    calc t⁻¹ * (f (zBar + t • (z - zBar)) - f zBar)
      _ ≤ t⁻¹ * (t * (f z - f zBar)) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht0.le)
      _ = f z - f zBar := inv_mul_cancel_left₀ ht0.ne' _
  have hle : fderiv ℝ f zBar (z - zBar) ≤ f z - f zBar := le_of_tendsto hdir hev
  linarith

/-- Concrete non-vacuity and strictness witness for `IsPseudoconvexOn`: the smooth strictly
increasing cubic `f(x) = x ^ 3 + x` is pseudoconvex on `Set.univ` (in fact strictly
pseudoconvex, since `0 ≤ ⟪∇ f zBar, z - zBar⟫` with `z ≠ zBar` implies `f zBar < f z`), yet
fails to be convex on `Set.univ`. -/
theorem exists_strictlyPseudoconvex_not_convexOn :
    ∃ f : ℝ → ℝ,
      IsPseudoconvexOn f Set.univ ∧
      (∀ zBar z : ℝ, z ≠ zBar → 0 ≤ inner ℝ (∇ f zBar) (z - zBar) → f zBar < f z) ∧
      ¬ ConvexOn ℝ Set.univ f := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + x
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ f x := fun x ↦ by
    have hd := (hasDerivAt_pow 3 x).add (hasDerivAt_id x)
    exact hd.differentiableAt
  have hgrad : ∀ x : ℝ, ∇ f x = 3 * x ^ 2 + 1 := fun x ↦ by
    have hg := ((hasDerivAt_pow 3 x).add (hasDerivAt_id x)).hasGradientAt
    have hfn : ((fun t : ℝ ↦ t ^ 3) + id) = f := rfl
    rw [hfn] at hg
    simpa using hg.gradient
  have hstrict : ∀ zBar z : ℝ, z ≠ zBar → 0 ≤ inner ℝ (∇ f zBar) (z - zBar) → f zBar < f z := by
    intro zBar z hne hge
    rw [hgrad, RCLike.inner_apply, conj_trivial] at hge
    have hpos : 0 < 3 * zBar ^ 2 + 1 := by positivity
    have hle : zBar ≤ z := by nlinarith [hpos]
    have hlt : zBar < z := lt_of_le_of_ne hle hne.symm
    have hquad : 0 < (z + zBar / 2) ^ 2 + (3 / 4 : ℝ) * zBar ^ 2 + 1 := by positivity
    have hdiff_eq : f z - f zBar =
        (z - zBar) * ((z + zBar / 2) ^ 2 + (3 / 4 : ℝ) * zBar ^ 2 + 1) := by
      dsimp [f]; ring
    nlinarith [hquad, hdiff_eq]
  refine ⟨f, ?_, hstrict, ?_⟩
  · rw [isPseudoconvexOn_iff_inner_gradient (fun z _ ↦ hdiff z)]
    intro zBar _ z _ hge
    rcases eq_or_ne z zBar with rfl | hne
    · exact le_rfl
    · exact (hstrict zBar z hne hge).le
  · intro hconv
    have hmid := hconv.2 (mem_univ (-2 : ℝ)) (mem_univ (0 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f, smul_eq_mul] at hmid
    norm_num at hmid

end Pseudoconvexity

/-! ### 2. Local Reduction and First-Order Directional Necessary Conditions -/

section LocalReduction

variable {E_x E_y : Type*}

/-- If `S` is locally single-valued near `(xBar, yBar)` with continuous selection `y : E_x → E_y`,
then any local minimizer `(xBar, yBar)` of `f` on `mpecFeasibleSet X S` yields a local minimizer
`xBar` of the reduced objective `x ↦ f (x, y x)` on `X`. -/
theorem isLocalMinOn_reduced_of_isLocalMinOn_mpec [TopologicalSpace E_x] [TopologicalSpace E_y]
    {X : Set E_x} {S : E_x → Set E_y} {f : E_x × E_y → ℝ} {xBar : E_x} {y : E_x → E_y}
    (hy_cont : ContinuousAt y xBar)
    (hy_mem : ∀ᶠ x in 𝓝 xBar, y x ∈ S x)
    (hmin : IsLocalMinOn f (mpecFeasibleSet X S) (xBar, y xBar)) :
    IsLocalMinOn (fun x ↦ f (x, y x)) X xBar := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  have hmap : Tendsto (fun x ↦ (x, y x)) (𝓝 xBar) (𝓝 (xBar, y xBar)) :=
    tendsto_id.prodMk_nhds hy_cont
  filter_upwards [hmap.eventually hmin, hy_mem] with x hx_min hx_S hx_X
  exact hx_min ⟨hx_X, hx_S⟩

/-- Converse local reduction equivalence: if `S(x) ∩ V = {y(x)}` near `xBar` for a neighborhood
`V` of `yBar = y(xBar)`, then a local minimizer `xBar` of `x ↦ f (x, y x)` on `X` lifts to a
local minimizer `(xBar, yBar)` of `f` on `mpecFeasibleSet X S`. -/
theorem isLocalMinOn_mpec_of_isLocalMinOn_reduced [TopologicalSpace E_x] [TopologicalSpace E_y]
    {X : Set E_x} {S : E_x → Set E_y} {f : E_x × E_y → ℝ} {xBar : E_x} {y : E_x → E_y}
    {V : Set E_y} (hV : V ∈ 𝓝 (y xBar))
    (hy_uniq : ∀ᶠ x in 𝓝 xBar, ∀ z ∈ S x, z ∈ V → z = y x)
    (hmin : IsLocalMinOn (fun x ↦ f (x, y x)) X xBar) :
    IsLocalMinOn f (mpecFeasibleSet X S) (xBar, y xBar) := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  have h1 : ∀ᶠ p : E_x × E_y in 𝓝 (xBar, y xBar),
      p.1 ∈ X → f (xBar, y xBar) ≤ f (p.1, y p.1) :=
    (continuousAt_fst : ContinuousAt Prod.fst (xBar, y xBar)).eventually hmin
  have h2 : ∀ᶠ p : E_x × E_y in 𝓝 (xBar, y xBar),
      ∀ z ∈ S p.1, z ∈ V → z = y p.1 :=
    (continuousAt_fst : ContinuousAt Prod.fst (xBar, y xBar)).eventually hy_uniq
  have h3 : ∀ᶠ p : E_x × E_y in 𝓝 (xBar, y xBar), p.2 ∈ V :=
    (continuousAt_snd : ContinuousAt Prod.snd (xBar, y xBar)).eventually hV
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 ⟨hpX, hpS⟩
  have hpy : p.2 = y p.1 := hp2 p.2 hpS hp3
  have hle := hp1 hpX
  rwa [← hpy] at hle

/-- Directional chain rule for the reduced composite map `x ↦ f (x, y x)` when `f` is Fréchet
differentiable at `(xBar, y xBar)` and `y` has directional derivative `dy` at `xBar` along `d`. -/
theorem hasDirDerivAt_reduced_comp [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    {f : E_x × E_y → ℝ} {df : (E_x × E_y) →L[ℝ] ℝ} {y : E_x → E_y}
    {xBar d : E_x} {dy : E_y}
    (hf : HasFDerivAt f df (xBar, y xBar)) (hy : HasDirDerivAt y dy xBar d) :
    HasDirDerivAt (fun x ↦ f (x, y x)) (df (d, dy)) xBar d := by
  have hy_diff : Tendsto (fun t : ℝ ↦ y (xBar + t • d) - y xBar) (𝓝[>] 0) (𝓝 0) := by
    have hmul := (tendsto_id.mono_left nhdsWithin_le_nhds).smul hy
    have h0 : (0 : ℝ) • dy = 0 := zero_smul ℝ dy
    rw [h0] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [smul_smul, mul_inv_cancel₀ ht.ne']
  have hy_lim : Tendsto (fun t : ℝ ↦ y (xBar + t • d)) (𝓝[>] 0) (𝓝 (y xBar)) := by
    simpa using hy_diff.add_const (y xBar)
  have hx_lim : Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝[>] 0) (𝓝 xBar) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add
      ((tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).smul_const d)
  have hp_lim : Tendsto (fun t : ℝ ↦ (xBar + t • d, y (xBar + t • d))) (𝓝[>] 0)
      (𝓝 (xBar, y xBar)) := hx_lim.prodMk_nhds hy_lim
  have hsec : Tendsto (fun t : ℝ ↦ t⁻¹ • ((xBar + t • d, y (xBar + t • d)) - (xBar, y xBar)))
      (𝓝[>] 0) (𝓝 (d, dy)) := by
    have hfst : Tendsto (fun t : ℝ ↦ t⁻¹ • ((xBar + t • d) - xBar)) (𝓝[>] 0) (𝓝 d) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
    exact hfst.prodMk_nhds hy
  rw [hasDirDerivAt_def, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖df‖ + ‖(d, dy)‖ + 1
  have hM : 0 < M := by positivity
  have hε1 : 0 < ε / (2 * M) := div_pos hε (by positivity)
  have hlo := hp_lim.eventually (hf.isLittleO.def hε1)
  have hsec_bound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖t⁻¹ • ((xBar + t • d, y (xBar + t • d)) - (xBar, y xBar))‖ ≤ M := by
    have hnorm := (Metric.tendsto_nhds.mp hsec.norm) 1 zero_lt_one
    filter_upwards [hnorm] with t ht
    rw [Real.dist_eq] at ht
    have hlt := (abs_lt.mp ht).2
    have hnorm_df : 0 ≤ ‖df‖ := norm_nonneg df
    have hle1 :
        ‖t⁻¹ • ((xBar + t • d, y (xBar + t • d)) - (xBar, y xBar))‖ ≤ ‖(d, dy)‖ + 1 := by
      linarith only [hlt]
    simp only [M, Prod.norm_def] at hle1 ⊢
    linarith only [hle1, hnorm_df]
  have hdf_close : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖df (t⁻¹ • ((xBar + t • d, y (xBar + t • d)) - (xBar, y xBar))) - df (d, dy)‖ < ε / 2 :=
    (Metric.tendsto_nhds.mp ((df.continuous.tendsto (d, dy)).comp hsec)) (ε / 2) (half_pos hε)
  filter_upwards [hlo, hsec_bound, hdf_close, self_mem_nhdsWithin] with t hlo_t hsec_t hdf_t
    (ht_pos : 0 < t)
  set δp : E_x × E_y := (xBar + t • d, y (xBar + t • d)) - (xBar, y xBar)
  have hnorm_δp : ‖δp‖ = t * ‖t⁻¹ • δp‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), ← mul_assoc,
      mul_inv_cancel₀ ht_pos.ne', one_mul]
  rw [dist_eq_norm]
  have hsplit : t⁻¹ • (f (xBar + t • d, y (xBar + t • d)) - f (xBar, y xBar)) - df (d, dy) =
      t⁻¹ • (f (xBar + t • d, y (xBar + t • d)) - f (xBar, y xBar) - df δp) +
        (df (t⁻¹ • δp) - df (d, dy)) := by
    rw [smul_eq_mul, smul_eq_mul, df.map_smul, smul_eq_mul]
    ring
  calc ‖t⁻¹ • (f (xBar + t • d, y (xBar + t • d)) - f (xBar, y xBar)) - df (d, dy)‖
    _ ≤ ‖t⁻¹ • (f (xBar + t • d, y (xBar + t • d)) - f (xBar, y xBar) - df δp)‖ +
          ‖df (t⁻¹ • δp) - df (d, dy)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ hdf_t
        rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
        calc t⁻¹ * ‖f (xBar + t • d, y (xBar + t • d)) - f (xBar, y xBar) - df δp‖
          _ ≤ t⁻¹ * (ε / (2 * M) * ‖δp‖) :=
              mul_le_mul_of_nonneg_left hlo_t (inv_nonneg.mpr ht_pos.le)
          _ = ε / (2 * M) * ‖t⁻¹ • δp‖ := by
              rw [hnorm_δp]; field_simp [ht_pos.ne']
          _ ≤ ε / (2 * M) * M :=
              mul_le_mul_of_nonneg_left hsec_t (le_of_lt hε1)
          _ = ε / 2 := by field_simp [hM.ne']
    _ = ε := add_halves ε

/-- Tangent cone characterization for the MPEC feasible region under `IsBasicImplicitFunctionAt`:
the Bouligand tangent cone of `mpecFeasibleSet X S` at `(xBar, yBar)` equals
`{(dx, y' dx) | dx ∈ posTangentConeAt X xBar}`. -/
theorem posTangentConeAt_mpecFeasibleSet_of_bif
    [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    {X : Set E_x} {C : E_x → Set E_y} {F : E_x × E_y → E_y}
    {xBar : E_x} {yBar : E_y} {y y' : E_x → E_y}
    (hy : IsBasicImplicitFunctionAt X C F xBar yBar y y') :
    posTangentConeAt
      (mpecFeasibleSet X
        (fun x ↦ {z | GameTheory.IsVariationalInequalitySol (C x) (fun w ↦ F (x, w)) z}))
      (xBar, yBar) =
      {p | p.1 ∈ posTangentConeAt X xBar ∧ p.2 = y' p.1} := by
  rcases hy with ⟨U, V, _, hU, hV, _, hy0, hdir, hsol⟩
  ext ⟨dx, dy⟩
  simp only [mem_ofPred_eq]
  constructor
  · intro hp
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hp with
      ⟨c, w, hc_pos, hc_lim, hw_lim, hw_mem⟩
    have hu_lim : Tendsto (fun n ↦ (w n).1) atTop (𝓝 dx) :=
      (continuous_fst.tendsto (dx, dy)).comp hw_lim
    have hv_lim : Tendsto (fun n ↦ (w n).2) atTop (𝓝 dy) :=
      (continuous_snd.tendsto (dx, dy)).comp hw_lim
    have hdx : dx ∈ posTangentConeAt X xBar :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨c, fun n ↦ (w n).1, hc_pos, hc_lim, hu_lim, fun n ↦ (hw_mem n).1⟩
    refine ⟨hdx, ?_⟩
    have hxu_lim : Tendsto (fun n ↦ xBar + c n • (w n).1) atTop (𝓝 xBar) := by
      simpa using tendsto_const_nhds.add (hc_lim.smul hu_lim)
    have hyv_lim : Tendsto (fun n ↦ yBar + c n • (w n).2) atTop (𝓝 yBar) := by
      simpa using tendsto_const_nhds.add (hc_lim.smul hv_lim)
    have hev_eq : ∀ᶠ n in atTop,
        (w n).2 = (c n)⁻¹ • (y (xBar + c n • (w n).1) - y xBar) := by
      filter_upwards [hxu_lim.eventually hU, hyv_lim.eventually hV] with n hxuU hyvV
      have hy_eq : yBar + c n • (w n).2 = y (xBar + c n • (w n).1) :=
        (hsol _ ⟨hxuU, (hw_mem n).1⟩).2.2 _ hyvV (hw_mem n).2
      calc (w n).2 = (c n)⁻¹ • (c n • (w n).2) := by
            rw [smul_smul, inv_mul_cancel₀ (hc_pos n).ne', one_smul]
        _ = (c n)⁻¹ • ((yBar + c n • (w n).2) - yBar) := by rw [add_sub_cancel_left]
        _ = (c n)⁻¹ • (y (xBar + c n • (w n).1) - y xBar) := by rw [hy_eq, hy0]
    have hsec_w : Tendsto (fun n ↦ (c n)⁻¹ • (y (xBar + c n • (w n).1) - y xBar)) atTop
        (𝓝 (y' dx)) :=
      hdir dx hdx c (fun n ↦ (w n).1) hc_pos hc_lim hu_lim (fun n ↦ (hw_mem n).1)
    exact tendsto_nhds_unique hv_lim (hsec_w.congr' (hev_eq.mono fun _ h ↦ h.symm))
  · rintro ⟨hdx, rfl⟩
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hdx with
      ⟨c, u, hc_pos, hc_lim, hu_lim, hu_mem⟩
    have hxu_lim : Tendsto (fun n ↦ xBar + c n • u n) atTop (𝓝 xBar) := by
      simpa using tendsto_const_nhds.add (hc_lim.smul hu_lim)
    rcases eventually_atTop.mp (hxu_lim.eventually hU) with ⟨N, hN⟩
    let c' : ℕ → ℝ := fun n ↦ c (n + N)
    let u' : ℕ → E_x := fun n ↦ u (n + N)
    let v' : ℕ → E_y := fun n ↦ (c' n)⁻¹ • (y (xBar + c' n • u' n) - y xBar)
    have hc'_pos : ∀ n, 0 < c' n := fun n ↦ hc_pos (n + N)
    have hc'_lim : Tendsto c' atTop (𝓝 0) := hc_lim.comp (tendsto_add_atTop_nat N)
    have hu'_lim : Tendsto u' atTop (𝓝 dx) := hu_lim.comp (tendsto_add_atTop_nat N)
    have hu'_mem : ∀ n, xBar + c' n • u' n ∈ X := fun n ↦ hu_mem (n + N)
    have hv'_lim : Tendsto v' atTop (𝓝 (y' dx)) :=
      hdir dx hdx c' u' hc'_pos hc'_lim hu'_lim hu'_mem
    refine VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨c', fun n ↦ (u' n, v' n), hc'_pos, hc'_lim, hu'_lim.prodMk_nhds hv'_lim, fun n ↦ ?_⟩
    have hxU : xBar + c' n • u' n ∈ U := hN (n + N) (Nat.le_add_left N n)
    have hy_step : yBar + c' n • v' n = y (xBar + c' n • u' n) := by
      simp only [v', smul_smul, mul_inv_cancel₀ (hc'_pos n).ne', one_smul, hy0, add_sub_cancel]
    change (xBar + c' n • u' n, yBar + c' n • v' n) ∈ mpecFeasibleSet X _
    rw [mem_mpecFeasibleSet_iff, hy_step]
    exact ⟨hu'_mem n, (hsol _ ⟨hxU, hu'_mem n⟩).2.1⟩

/-- Tangent cone characterization consuming `HasBasicImplicitFunctionProp` directly: if BIF holds
at `(xBar, yBar)`, then there exist a local implicit response map `y` and directional derivative
`y'` witnessing `IsBasicImplicitFunctionAt` such that the Bouligand tangent cone of the MPEC
feasible region at `(xBar, yBar)` equals `{(dx, y' dx) | dx ∈ posTangentConeAt X xBar}`. -/
theorem exists_posTangentConeAt_mpecFeasibleSet_of_hasBasicImplicitFunctionProp
    [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    {X : Set E_x} {C : E_x → Set E_y} {F : E_x × E_y → E_y}
    {xBar : E_x} {yBar : E_y}
    (hBIF : HasBasicImplicitFunctionProp X C F xBar yBar) :
    ∃ y y' : E_x → E_y,
      IsBasicImplicitFunctionAt X C F xBar yBar y y' ∧
      posTangentConeAt
        (mpecFeasibleSet X
          (fun x ↦ {z | GameTheory.IsVariationalInequalitySol (C x) (fun w ↦ F (x, w)) z}))
        (xBar, yBar) =
        {p | p.1 ∈ posTangentConeAt X xBar ∧ p.2 = y' p.1} := by
  rcases hBIF with ⟨y, y', hy⟩
  exact ⟨y, y', hy, posTangentConeAt_mpecFeasibleSet_of_bif hy⟩

/-- Equivalence of first-order MPEC stationarity on `mpecFeasibleSet X S` and reduced
stationarity along `posTangentConeAt X xBar` under the basic implicit function property
(`HasFDerivAt` formulation). -/
theorem mpec_stationary_iff_reduced_stationary_of_bif
    [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y]
    {X : Set E_x} {C : E_x → Set E_y} {F : E_x × E_y → E_y}
    {f : E_x × E_y → ℝ} {df : (E_x × E_y) →L[ℝ] ℝ}
    {xBar : E_x} {yBar : E_y} {y y' : E_x → E_y}
    (hf : HasFDerivAt f df (xBar, yBar))
    (hy : IsBasicImplicitFunctionAt X C F xBar yBar y y') :
    (∀ p ∈ posTangentConeAt
        (mpecFeasibleSet X
          (fun x ↦ {z | GameTheory.IsVariationalInequalitySol (C x) (fun w ↦ F (x, w)) z}))
        (xBar, yBar),
      0 ≤ fderiv ℝ f (xBar, yBar) p) ↔
      ∀ dx ∈ posTangentConeAt X xBar, 0 ≤ df (dx, y' dx) := by
  rw [posTangentConeAt_mpecFeasibleSet_of_bif hy, hf.fderiv]
  constructor
  · intro hstat dx hdx
    exact hstat (dx, y' dx) ⟨hdx, rfl⟩
  · rintro hred ⟨dx, dy⟩ ⟨hdx, hdy⟩
    dsimp only at hdx hdy
    rw [hdy]
    exact hred dx hdx

/-- Partial-gradient inner-product form of first-order MPEC stationarity under BIF (matching
`ch4.tex` eq. `\label{eq:stationarity-implicit}`): when `f : E_x × E_y → ℝ` is differentiable at
`(xBar, yBar)` on real Hilbert spaces `E_x` and `E_y`, stationarity on the MPEC feasible region is
equivalent to `0 ≤ ⟪∇_x f(xBar, yBar), dx⟫ + ⟪∇_y f(xBar, yBar), y' dx⟫` for all
`dx ∈ posTangentConeAt X xBar`. -/
theorem mpec_grad_stationary_iff_reduced_stationary_of_bif
    [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
    [NormedAddCommGroup E_y] [InnerProductSpace ℝ E_y] [CompleteSpace E_y]
    {X : Set E_x} {C : E_x → Set E_y} {F : E_x × E_y → E_y}
    {f : E_x × E_y → ℝ}
    {xBar : E_x} {yBar : E_y} {y y' : E_x → E_y}
    (hf : DifferentiableAt ℝ f (xBar, yBar))
    (hy : IsBasicImplicitFunctionAt X C F xBar yBar y y') :
    (∀ p ∈ posTangentConeAt
        (mpecFeasibleSet X
          (fun x ↦ {z | GameTheory.IsVariationalInequalitySol (C x) (fun w ↦ F (x, w)) z}))
        (xBar, yBar),
      0 ≤ fderiv ℝ f (xBar, yBar) p) ↔
      ∀ dx ∈ posTangentConeAt X xBar,
        0 ≤ inner ℝ (∇ (fun u ↦ f (u, yBar)) xBar) dx +
          inner ℝ (∇ (fun v ↦ f (xBar, v)) yBar) (y' dx) := by
  have hdf := hf.hasFDerivAt
  have hpart : ∀ (dx : E_x) (dy : E_y),
      fderiv ℝ f (xBar, yBar) (dx, dy) =
        inner ℝ (∇ (fun u ↦ f (u, yBar)) xBar) dx +
          inner ℝ (∇ (fun v ↦ f (xBar, v)) yBar) dy := by
    intro dx dy
    have hx : HasFDerivAt (fun u : E_x ↦ f (u, yBar))
        ((fderiv ℝ f (xBar, yBar)).comp (ContinuousLinearMap.inl ℝ E_x E_y)) xBar := by
      have hpair : HasFDerivAt (fun u : E_x ↦ (u, yBar))
          (ContinuousLinearMap.inl ℝ E_x E_y) xBar :=
        (hasFDerivAt_id xBar).prodMk (hasFDerivAt_const yBar xBar)
      exact hdf.comp xBar hpair
    have hvy : HasFDerivAt (fun v : E_y ↦ f (xBar, v))
        ((fderiv ℝ f (xBar, yBar)).comp (ContinuousLinearMap.inr ℝ E_x E_y)) yBar := by
      have hpair : HasFDerivAt (fun v : E_y ↦ (xBar, v))
          (ContinuousLinearMap.inr ℝ E_x E_y) yBar :=
        (hasFDerivAt_const xBar yBar).prodMk (hasFDerivAt_id yBar)
      exact hdf.comp yBar hpair
    have hgx : inner ℝ (∇ (fun u ↦ f (u, yBar)) xBar) dx =
        fderiv ℝ f (xBar, yBar) (dx, 0) := by
      have hg := hasGradientAt_iff_hasFDerivAt.mp hx.differentiableAt.hasGradientAt
      have heq := hg.unique hx
      have happ := DFunLike.congr_fun heq dx
      simpa [InnerProductSpace.toDual_apply_apply] using happ
    have hgy : inner ℝ (∇ (fun v ↦ f (xBar, v)) yBar) dy =
        fderiv ℝ f (xBar, yBar) (0, dy) := by
      have hg := hasGradientAt_iff_hasFDerivAt.mp hvy.differentiableAt.hasGradientAt
      have heq := hg.unique hvy
      have happ := DFunLike.congr_fun heq dy
      simpa [InnerProductSpace.toDual_apply_apply] using happ
    rw [hgx, hgy, ← map_add]
    simp
  rw [mpec_stationary_iff_reduced_stationary_of_bif hdf hy]
  constructor <;> intro h dx hdx
  · rw [← hpart dx (y' dx)]
    exact h dx hdx
  · rw [hpart dx (y' dx)]
    exact h dx hdx

/-- Concrete non-vacuity witness for `HasBasicImplicitFunctionProp`: on the half-line
`X = [0, ∞)` with lower-level feasible set `C(x) = [0, ∞)` and affine VI operator
`F(x, y) = x + y - 1`, the feasible point `(0, 1)` satisfies both `IsBasicImplicitFunctionAt`
(with local implicit selection `y(x) = 1 - x` and directional derivative `y'(d) = -d`) and
`HasBasicImplicitFunctionProp`. -/
theorem exists_witness_hasBasicImplicitFunctionProp :
    IsBasicImplicitFunctionAt (Set.Ici (0 : ℝ)) (fun _ ↦ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ p.1 + p.2 - 1) 0 1 (fun x ↦ 1 - x) (fun d ↦ -d) ∧
    HasBasicImplicitFunctionProp (Set.Ici (0 : ℝ)) (fun _ ↦ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ p.1 + p.2 - 1) 0 1 := by
  have hBIF : IsBasicImplicitFunctionAt (Set.Ici (0 : ℝ)) (fun _ ↦ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ p.1 + p.2 - 1) 0 1 (fun x ↦ 1 - x) (fun d ↦ -d) := by
    refine ⟨Set.Iio (1 : ℝ), Set.univ, 1, isOpen_Iio.mem_nhds (by norm_num), Filter.univ_mem,
      ?_, by norm_num, ?_, ?_⟩
    · intro x _ z _
      simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
      have habs : |1 - x - (1 - z)| = |x - z| := by
        rw [show 1 - x - (1 - z) = -(x - z) by ring, abs_neg]
      rw [habs]
    · intro d _ c u hc_pos _ hu_lim _
      refine hu_lim.neg.congr fun n ↦ ?_
      simp only [zero_add, smul_eq_mul]
      field_simp [(hc_pos n).ne']
      ring
    · intro x ⟨hx1, _⟩
      have hx1' : x < 1 := hx1
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [GameTheory.isVariationalInequalitySol_iff]
        refine ⟨show (0 : ℝ) ≤ 1 - x by linarith, fun v _ ↦ ?_⟩
        simp only [RCLike.inner_apply, conj_trivial]
        have hzero : x + (1 - x) - 1 = 0 := by ring
        rw [hzero, mul_zero]
      · intro z _ hvi
        rw [GameTheory.isVariationalInequalitySol_iff] at hvi
        rcases hvi with ⟨hz0, hvi⟩
        have hz0' : (0 : ℝ) ≤ z := hz0
        have h0 := hvi 0 le_rfl
        have h2 := hvi (z + 1) (show (0 : ℝ) ≤ z + 1 by linarith)
        simp only [RCLike.inner_apply, conj_trivial] at h0 h2
        have hnonneg : 0 ≤ x + z - 1 := by linarith
        have hcompl : z * (x + z - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hcompl with rfl | heq
        · linarith
        · linarith
  exact ⟨hBIF, ⟨fun x ↦ 1 - x, fun d ↦ -d, hBIF⟩⟩

/-- First-order necessary optimality condition for the reduced objective `φ(x) = f(x, y(x))`:
if `xBar` is a local minimizer of `φ` on `X`, then `φ' ≥ 0` whenever `φ'` is the sequential
directional limit along a feasible tangent sequence `(c_n, w_n)` for `d ∈ posTangentConeAt X xBar`.
-/
theorem reduced_dirDeriv_nonneg_of_isLocalMinOn [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    {X : Set E_x} {φ : E_x → ℝ} {xBar d : E_x} {φ' : ℝ}
    (hmin : IsLocalMinOn φ X xBar) (hd : d ∈ posTangentConeAt X xBar)
    (hdir : ∀ (c : ℕ → ℝ) (w : ℕ → E_x),
      Tendsto c atTop (𝓝[>] 0) → Tendsto w atTop (𝓝 d) →
      Tendsto (fun n ↦ (c n)⁻¹ * (φ (xBar + c n • w n) - φ xBar)) atTop (𝓝 φ')) :
    0 ≤ φ' := by
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd with
    ⟨c, w, hc_pos, hc_lim, hw_lim, hw_mem⟩
  have hc_nhds : Tendsto c atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_lim, Eventually.of_forall hc_pos⟩
  have hlim := hdir c w hc_nhds hw_lim
  have hshift : Tendsto (fun n ↦ xBar + c n • w n) atTop (𝓝 xBar) := by
    have : Tendsto (fun n ↦ c n • w n) atTop (𝓝 ((0 : ℝ) • d)) := hc_lim.smul hw_lim
    simpa using tendsto_const_nhds.add this
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  have hev : ∀ᶠ n in atTop, 0 ≤ (c n)⁻¹ * (φ (xBar + c n • w n) - φ xBar) := by
    filter_upwards [hshift.eventually hmin] with n hn
    have hle := hn (hw_mem n)
    exact mul_nonneg (inv_nonneg.mpr (hc_pos n).le) (sub_nonneg.mpr hle)
  exact ge_of_tendsto hlim hev

end LocalReduction

/-! ### 3. Polyhedral Affine Variational Inequality KKT Sufficiency -/

section PolyhedralAVIKKT

/-- Sufficiency of the KKT complementarity system for a parametric affine variational inequality:
if `y` satisfies `D x + E y + b ≤ 0`, `0 ≤ lam`, `P x + Q y + q + Eᵀ lam = 0`, and
`lam ⬝ᵥ (D x + E y + b) = 0`, then `y` solves the Stampacchia variational inequality
for `w ↦ P x + Q w + q` on `{y' | ∀ i, (D x + E y' + b) i ≤ 0}`. -/
theorem isVariationalInequalitySol_polyhedral_of_kkt {n m ℓ : ℕ}
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin ℓ → ℝ)
    (hfeas : ∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i ≤ 0)
    (hlam : ∀ i, 0 ≤ lam i)
    (hstat : Matrix.mulVec P x.ofLp + Matrix.mulVec Q y.ofLp + q +
      Matrix.mulVec E.transpose lam = 0)
    (hcomp : lam ⬝ᵥ (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) = 0) :
    GameTheory.IsVariationalInequalitySol
      {y' : EuclideanSpace ℝ (Fin m) |
        ∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y'.ofLp + b) i ≤ 0}
      (fun w ↦ WithLp.toLp 2 (Matrix.mulVec P x.ofLp + Matrix.mulVec Q w.ofLp + q)) y := by
  refine ⟨hfeas, fun y' hy' ↦ ?_⟩
  rw [PiLp.inner_apply]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
  have hF_eq : Matrix.mulVec P x.ofLp + Matrix.mulVec Q y.ofLp + q =
      -(Matrix.mulVec E.transpose lam) :=
    eq_neg_of_add_eq_zero_left hstat
  have hsum_eq :
      ∑ i : Fin m, (y'.ofLp i - y.ofLp i) *
          (Matrix.mulVec P x.ofLp + Matrix.mulVec Q y.ofLp + q) i =
        -(lam ⬝ᵥ Matrix.mulVec E (y'.ofLp - y.ofLp)) := by
    change (y'.ofLp - y.ofLp) ⬝ᵥ (Matrix.mulVec P x.ofLp + Matrix.mulVec Q y.ofLp + q) = _
    rw [hF_eq, dotProduct_neg, dotProduct_comm, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec]
  have hE_diff : Matrix.mulVec E (y'.ofLp - y.ofLp) =
      (Matrix.mulVec D x.ofLp + Matrix.mulVec E y'.ofLp + b) -
        (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [hsum_eq, hE_diff, dotProduct_sub, hcomp, sub_zero, neg_nonneg]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hy' i)

end PolyhedralAVIKKT

/-! ### 4. Finite Unions of Closed Sets and Branchwise Stationarity -/

section BranchwiseTangentCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The Bouligand tangent cone of a finite union `⋃ i : Fin r, P i` is the union of the
Bouligand tangent cones of the pieces `P i`. -/
theorem posTangentConeAt_iUnion [ContinuousAdd E] {r : ℕ} (P : Fin r → Set E) (z : E) :
    posTangentConeAt (⋃ i : Fin r, P i) z = ⋃ i : Fin r, posTangentConeAt (P i) z := by
  induction r with
  | zero =>
    simp only [iUnion_of_empty]
    exact VariationalAnalysis.posTangentConeAt_of_notMem_closure (by simp)
  | succ k ih =>
    have hunion : (⋃ i : Fin (k + 1), P i) = (⋃ i : Fin k, P i.castSucc) ∪ P (Fin.last k) := by
      ext x
      simp [Fin.exists_fin_succ']
    rw [hunion, VariationalAnalysis.posTangentConeAt_union, ih (fun i ↦ P i.castSucc)]
    ext x
    simp [Fin.exists_fin_succ']

/-- Local exclusion of closed pieces not containing `z`: for closed sets `P i`, only the pieces
with `z ∈ P i` contribute to `posTangentConeAt (⋃ i : Fin r, P i) z`. -/
theorem posTangentConeAt_iUnion_active [ContinuousAdd E] {r : ℕ} {P : Fin r → Set E}
    (hclosed : ∀ i, IsClosed (P i)) (z : E) :
    posTangentConeAt (⋃ i : Fin r, P i) z =
      ⋃ i ∈ {i : Fin r | z ∈ P i}, posTangentConeAt (P i) z := by
  rw [posTangentConeAt_iUnion]
  ext v
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, hi⟩
    by_contra hnot
    have hnot_cl : z ∉ closure (P i) := by rwa [(hclosed i).closure_eq]
    rw [VariationalAnalysis.posTangentConeAt_of_notMem_closure hnot_cl] at hi
    exact hi
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

end BranchwiseTangentCone

section BranchwiseStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Equivalence between single-cone first-order stationarity on `Γ₁ ∪ Γ₂` and branchwise
stationarity on `Γ₁` and `Γ₂`. -/
theorem branchwise_stationarity_iff (f : E → ℝ) (Γ₁ Γ₂ : Set E) (zBar : E) :
    (∀ d ∈ posTangentConeAt (Γ₁ ∪ Γ₂) zBar, 0 ≤ inner ℝ (∇ f zBar) d) ↔
      (∀ d ∈ posTangentConeAt Γ₁ zBar, 0 ≤ inner ℝ (∇ f zBar) d) ∧
      (∀ d ∈ posTangentConeAt Γ₂ zBar, 0 ≤ inner ℝ (∇ f zBar) d) := by
  rw [VariationalAnalysis.posTangentConeAt_union]
  simp only [mem_union, or_imp, forall_and]

end BranchwiseStationarity

/-! ### 5. Local Exact Penalization -/

section LocalExactPenalization

variable {E : Type*} [TopologicalSpace E]

/-- A penalty function `φ : E → ℝ` is locally exact at `zBar` for `min_{z ∈ Z} f(z)` subject
to `φ(z) = 0` if there exists `ρStar > 0` such that for all `ρ ≥ ρStar`, local minimizers of
`f` on `Z ∩ {z | φ z = 0}` coincide with local minimizers of `z ↦ f z + ρ * φ z` on `Z`. -/
def IsLocallyExactPenalty (f φ : E → ℝ) (Z : Set E) (zBar : E) : Prop :=
  ∃ ρStar > 0, ∀ ρ ≥ ρStar,
    IsLocalMinOn f (Z ∩ {z | φ z = 0}) zBar ↔ IsLocalMinOn (fun z ↦ f z + ρ * φ z) Z zBar

/-- Any local minimizer `zBar` of the penalized objective `z ↦ f z + ρ * φ z` on `Z` with
`φ zBar = 0` is automatically a local minimizer of `f` on the constrained feasible set
`Z ∩ {z | φ z = 0}`. -/
theorem isLocalMinOn_constrained_of_isLocalMinOn_penalized {f φ : E → ℝ} {Z : Set E}
    {zBar : E} {ρ : ℝ} (hzBar : φ zBar = 0)
    (hmin : IsLocalMinOn (fun z ↦ f z + ρ * φ z) Z zBar) :
    IsLocalMinOn f (Z ∩ {z | φ z = 0}) zBar := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [hmin] with z hz ⟨hzZ, hzφ⟩
  have hle := hz hzZ
  have hzφ' : φ z = 0 := hzφ
  simp only [hzBar, hzφ', mul_zero, add_zero] at hle
  exact hle

end LocalExactPenalization

end Papers.arxiv_2604_20988
