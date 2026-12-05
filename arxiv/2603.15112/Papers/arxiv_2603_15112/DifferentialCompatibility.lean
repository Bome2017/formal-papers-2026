module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Generalized Tadmor Conditions and Structure-Preserving
   Numerical Fluxes for the Compressible Flow of Real Gases", arXiv:2603.15112 (v1),
   https://arxiv.org/abs/2603.15112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15112.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differential Secondary Compatibility and Null-Consistency

Formalization of the differential theory of convex entropy pairs, non-conservative secondary
structures, primal/dual compatibility equivalence, smooth balance laws, and differential
null-consistency from `arXiv:2603.15112v1` (Section 2) under standard Lean axioms.

## Main declarations

- `inner_sub_gradient_pos_of_strictConvexOn`, `injOn_gradient_of_strictConvexOn`,
  `EntropyPair.injOn_gradient`: strict monotonicity and injectivity of entropy variables.
- `fderiv_inner_gradient_flux`, `satisfiesEntropyPrimalCompatibility_iff_dual`,
  `satisfiesEntropyPrimalCompatibility_of_dual`, `EntropyPair.satisfiesEntropyDualCompatibility`:
  product-rule identity and primal/dual entropy compatibility equivalence.
- `EntropyPair.toSecondaryStructure`, `EntropyPair.isConservative_toSecondaryStructure`,
  `SecondaryStructure.satisfiesSecondaryBalanceLaw_iff_entropy`: conservative embedding.
- `satisfiesGeneralizedPrimalCompatibility_iff_dual`,
  `SecondaryStructure.satisfiesGeneralizedDualCompatibility`, `secondaryBalanceLaw_dual_identity`,
  `SecondaryStructure.satisfiesSecondaryBalanceLaw`, `satisfiesSecondaryBalanceLaw_of_dual`,
  `EntropyPair.satisfiesEntropyConservationLaw`, `satisfiesEntropyConservationLaw_of_dual`,
  `general_secondary_balance_law`: generalized compatibility and smooth balance laws.
- `hessian_selfAdjoint`, `satisfiesNullConsistency_of_dual`,
  `SecondaryStructure.satisfiesNullConsistency`, `SatisfiesNullConsistency.unit_dir`,
  `hessian_coord_eq_inner_gradient`, `inner_gradient_coord_eq_zero_of_mem_ker_hessian`,
  `sum_flux_smul_gradient_coord_eq_of_dual`: Hessian symmetry, null-consistency, and geometry.

## Source correspondence

- `shortened_sections/differential.tex`: Section 2.1, Section 2.2 (`\label{eq:pcondq}`, Remark
  1), Section 2.3.

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15112

open scoped InnerProductSpace Topology

variable {d n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
variable {f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {s q : EuclideanSpace ℝ (Fin n) → ℝ}
variable {F Fq Gq cq psi : Fin d → EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### 1. Strict Convexity and Injectivity of Entropy Variables -/

/-- Strict convexity of a differentiable scalar function `s` on an open set `U` implies strict
monotonicity of its gradient: `0 < ⟪gradient s v - gradient s u, v - u⟫_ℝ` for distinct
`u, v ∈ U`. -/
theorem inner_sub_gradient_pos_of_strictConvexOn
    (hU : IsOpen U) (hs : StrictConvexOn ℝ U s) (hd : DifferentiableOn ℝ s U)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) :
    0 < ⟪gradient s v - gradient s u, v - u⟫_ℝ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ u + t • (v - u)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    rw [show γ t = (1 - t) • u + t • v by dsimp [γ]; module]
    exact hs.1 hu hv (by linarith [ht.2]) ht.1 (by ring)
  have hγ_inj : Set.InjOn γ (Set.Icc (0 : ℝ) 1) := fun a _ b _ hab ↦ by
    have hsub : (a - b) • (v - u) = 0 := by
      rw [← show γ a - γ b = (a - b) • (v - u) by dsimp [γ]; module, sub_eq_zero.mpr hab]
    exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp fun h ↦
      False.elim (huv (sub_eq_zero.mp h).symm)
  have hg_conv : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (s ∘ γ) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have haff : γ (a • x + b • y) = a • γ x + b • γ y := by
      dsimp [γ]
      calc u + (a * x + b * y) • (v - u)
            = (a + b) • u + (a * x + b * y) • (v - u) := by rw [hab, one_smul]
        _ = a • (u + x • (v - u)) + b • (u + y • (v - u)) := by module
    change s (γ (a • x + b • y)) < a • s (γ x) + b • s (γ y)
    rw [haff]
    exact hs.2 (hγ_mem x hx) (hγ_mem y hy) (fun h ↦ hxy (hγ_inj hx hy h)) ha hb hab
  have hderiv : ∀ t : ℝ, γ t ∈ U → HasDerivAt (s ∘ γ) ⟪gradient s (γ t), v - u⟫_ℝ t := by
    intro t ht
    have hγ' : HasDerivAt γ (v - u) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (v - u)).const_add u
    have hcomp := (hd.differentiableAt (hU.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt t hγ'
    rwa [(hd.hasGradientAt (hU.mem_nhds ht)).fderiv_apply] at hcomp
  have hγ0 : γ 0 = u := by dsimp [γ]; module
  have hγ1 : γ 1 = v := by dsimp [γ]; module
  have h0 := hderiv 0 (by rwa [hγ0]); rw [hγ0] at h0
  have h1 := hderiv 1 (by rwa [hγ1]); rw [hγ1] at h1
  have hlt0 := hg_conv.lt_slope_of_hasDerivAt (by simp) (by simp) zero_lt_one h0
  have hlt1 := hg_conv.slope_lt_of_hasDerivAt (by simp) (by simp) zero_lt_one h1
  rw [inner_sub_left]; linarith

/-- The gradient map `u ↦ ∇s(u)` of a strictly convex differentiable function `s` on an open set
`U` is injective on `U`. -/
theorem injOn_gradient_of_strictConvexOn
    (hU : IsOpen U) (hs : StrictConvexOn ℝ U s) (hd : DifferentiableOn ℝ s U) :
    Set.InjOn (gradient s) U := fun u hu v hv hgrad ↦ by
  by_contra huv
  have hpos := inner_sub_gradient_pos_of_strictConvexOn hU hs hd hu hv huv
  rw [hgrad, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- The entropy variable map `u ↦ ∇s(u)` of an entropy pair on an open set `U` is injective on
`U`. -/
theorem EntropyPair.injOn_gradient (E : EntropyPair U f) (hU : IsOpen U) :
    Set.InjOn (gradient E.s) U :=
  injOn_gradient_of_strictConvexOn hU E.strictConvexOn_s
    (E.contDiffOn_s.differentiableOn (by simp))

/-! ### 2. Internal Calculus Helpers -/

private lemma contDiffOn_gradient (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U) :
    ContDiffOn ℝ 1 (gradient q) U := by
  have hlin : ContDiff ℝ 1
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap) :=
    ContinuousLinearMap.contDiff _
  exact (hlin.comp_contDiffOn (hq.fderiv_of_isOpen (m := 1) hU (by norm_num))).congr fun _ _ ↦ rfl

private lemma differentiableAt_gradient (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) : DifferentiableAt ℝ (gradient q) u :=
  ((contDiffOn_gradient hU hq).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)

private lemma fderiv_inner_pair_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g h : E → F} {x v : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ (fun w ↦ ⟪g w, h w⟫_ℝ) x v =
      ⟪g x, fderiv ℝ h x v⟫_ℝ + ⟪h x, fderiv ℝ g x v⟫_ℝ := by
  rw [(hg.hasFDerivAt.inner ℝ hh.hasFDerivAt).fderiv]
  simp [fderivInnerCLM_apply, real_inner_comm]

private lemma fderiv_coord_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → EuclideanSpace ℝ (Fin n)} {x v : E} (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    fderiv ℝ (fun w ↦ g w k) x v = (fderiv ℝ g x v) k := by
  have hfun : (fun w ↦ g w k) = fun w ↦ ⟪g w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ :=
    funext fun w ↦ by rw [EuclideanSpace.inner_single_right]; simp
  rw [hfun, fderiv_inner_pair_apply hg (differentiableAt_const _)]
  simp [EuclideanSpace.inner_single_left]

private lemma differentiableAt_space {tf : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsSmoothSpacetimeField U tf u) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) : DifferentiableAt ℝ (fun y ↦ u y t) x :=
  have hcd := ((isSmoothSpacetimeField_iff U tf u).mp hu).2.1
  ((hcd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ _ ↦ ⟨trivial, ht⟩).differentiableOn (by simp)).differentiableAt Filter.univ_mem

private lemma partialTimeWithin_comp {tf : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hq : DifferentiableOn ℝ q U) (hu : IsSmoothSpacetimeField U tf u)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    partialTimeWithin tf (fun τ ↦ q (u x τ)) t =
      ⟪gradient q (u x t), partialTimeWithin tf (fun τ ↦ u x τ) t⟫_ℝ := by
  have hu_raw := (isSmoothSpacetimeField_iff U tf u).mp hu
  have hu_t : DifferentiableWithinAt ℝ (fun τ ↦ u x τ) (Set.Icc 0 tf) t :=
    ((hu_raw.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hτ ↦ ⟨trivial, hτ⟩).differentiableOn (by simp)) t ht
  have hq' := hq.differentiableAt (hU.mem_nhds (hu_raw.2.2 x t ht))
  rw [partialTimeWithin_apply, partialTimeWithin_apply]
  change derivWithin (q ∘ fun τ ↦ u x τ) (Set.Icc 0 tf) t = _
  rw [(hq'.hasFDerivAt.comp_hasDerivWithinAt t hu_t.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hu_raw.1 t ht), hq'.hasGradientAt.fderiv_apply]

private lemma partialSpace_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tf : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → E} (hU : IsOpen U) (hg : DifferentiableOn ℝ g U)
    (hu : IsSmoothSpacetimeField U tf u) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    partialSpace i (fun y ↦ g (u y t)) x =
      fderiv ℝ g (u x t) (partialSpace i (fun y ↦ u y t) x) := by
  have hmem := ((isSmoothSpacetimeField_iff U tf u).mp hu).2.2 x t ht
  rw [partialSpace_apply, partialSpace_apply]
  change fderiv ℝ (g ∘ fun y ↦ u y t) x (EuclideanSpace.single i 1) = _
  simp [fderiv_comp (g := g) (f := fun y ↦ u y t) x (hg.differentiableAt (hU.mem_nhds hmem))
    (differentiableAt_space hu x ht)]

private lemma contDiffOn_fluxResidual (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hFq : ∀ i : Fin d, ContDiffOn ℝ 1 (Fq i) U)
    (i : Fin d) : ContDiffOn ℝ 1 (fluxResidual q f Fq i) U := by
  rw [show fluxResidual q f Fq i = fun w ↦ ⟪gradient q w, f i w⟫_ℝ - Fq i w from
    funext fun w ↦ fluxResidual_apply q f Fq i w]
  exact ((contDiffOn_gradient hU hq).inner ℝ (hf i)).sub (hFq i)

private lemma fderiv_fluxResidual (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hFq : ∀ i : Fin d, ContDiffOn ℝ 1 (Fq i) U)
    (i : Fin d) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) (δu : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fluxResidual q f Fq i) u δu =
      ⟪gradient q u, fderiv ℝ (f i) u δu⟫_ℝ +
        ⟪f i u, fderiv ℝ (gradient q) u δu⟫_ℝ - fderiv ℝ (Fq i) u δu := by
  have hf' := ((hf i).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
  have h1 := ((differentiableAt_gradient hU hq hu).hasFDerivAt.inner ℝ
    hf'.hasFDerivAt).differentiableAt
  have h2 := ((hFq i).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu)
  rw [show fluxResidual q f Fq i = fun w ↦ ⟪gradient q w, f i w⟫_ℝ - Fq i w from
    funext fun w ↦ fluxResidual_apply q f Fq i w, fderiv_fun_sub h1 h2, sub_apply,
    fderiv_inner_pair_apply (differentiableAt_gradient hU hq hu) hf']

private lemma partialTime_add_sum_inner_eq_zero {tf : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hq : DifferentiableOn ℝ q U) (hu : IsConservationLawSolution U f tf u)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioc 0 tf) :
    partialTimeWithin tf (fun τ ↦ q (u x τ)) t +
      ∑ i : Fin d, ⟪gradient q (u x t), partialSpace i (fun y ↦ f i (u y t)) x⟫_ℝ = 0 := by
  have ⟨hu_sm, hu_pde⟩ := (isConservationLawSolution_iff U f tf u).mp hu
  have hcl : ⟪gradient q (u x t), partialTimeWithin tf (fun τ ↦ u x τ) t +
      ∑ i : Fin d, partialSpace i (fun y ↦ f i (u y t)) x⟫_ℝ = 0 := by
    rw [hu_pde x t ht, inner_zero_right]
  rwa [inner_add_right, inner_sum,
    ← partialTimeWithin_comp hU hq hu_sm x (Set.Ioc_subset_Icc_self ht)] at hcl

/-! ### 3. Product Rule and Equivalence of Primal and Dual Entropy Compatibility -/

/-- Product-rule identity for the inner product of the gradient `∇s` with a `C^1` flux `f^i` on an
open set `U`. -/
theorem fderiv_inner_gradient_flux (hU : IsOpen U) (hs : ContDiffOn ℝ 2 s U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (i : Fin d) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ U) (δu : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun w ↦ ⟪gradient s w, f i w⟫_ℝ) u δu =
      ⟪gradient s u, fderiv ℝ (f i) u δu⟫_ℝ + ⟪f i u, fderiv ℝ (gradient s) u δu⟫_ℝ :=
  fderiv_inner_pair_apply (differentiableAt_gradient hU hs hu)
    (((hf i).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hu))

/-- On an open state set `U`, primal entropy compatibility for `(s, F)` is equivalent to dual
entropy compatibility for `(s, entropyFluxPotential s f F)`. -/
theorem satisfiesEntropyPrimalCompatibility_iff_dual (hU : IsOpen U) (hs : ContDiffOn ℝ 2 s U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hF : ∀ i : Fin d, ContDiffOn ℝ 1 (F i) U) :
    SatisfiesEntropyPrimalCompatibility U f s F ↔
      SatisfiesEntropyDualCompatibility U f s (entropyFluxPotential s f F) := by
  rw [satisfiesEntropyPrimalCompatibility_iff, satisfiesEntropyDualCompatibility_iff]
  have hpot : ∀ i, entropyFluxPotential s f F i = fluxResidual s f F i :=
    fun i ↦ funext fun w ↦ by simp [entropyFluxPotential_apply, fluxResidual_apply]
  refine ⟨fun hprimal i u hu δu ↦ ?_, fun hdual i u hu δu ↦ ?_⟩
  · rw [hpot i, fderiv_fluxResidual hU hs hf hF i hu δu, hprimal i u hu δu]; ring
  · have h := hdual i u hu δu; rw [hpot i, fderiv_fluxResidual hU hs hf hF i hu δu] at h; linarith

/-- Recovering primal entropy compatibility from dual compatibility for `ψ` by setting
`F^i(u) := ⟪∇s(u), f^i(u)⟫_ℝ - ψ^i(u)`. -/
theorem satisfiesEntropyPrimalCompatibility_of_dual (hU : IsOpen U) (hs : ContDiffOn ℝ 2 s U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hpsi : ∀ i : Fin d, ContDiffOn ℝ 1 (psi i) U)
    (hdual : SatisfiesEntropyDualCompatibility U f s psi) :
    SatisfiesEntropyPrimalCompatibility U f s (fun i u ↦ ⟪gradient s u, f i u⟫_ℝ - psi i u) := by
  have hF : ∀ i : Fin d, ContDiffOn ℝ 1 (fun u ↦ ⟪gradient s u, f i u⟫_ℝ - psi i u) U :=
    fun i ↦ ((contDiffOn_gradient hU hs).inner ℝ (hf i)).sub (hpsi i)
  rw [satisfiesEntropyPrimalCompatibility_iff_dual hU hs hf hF,
    show entropyFluxPotential s f (fun i u ↦ ⟪gradient s u, f i u⟫_ℝ - psi i u) = psi by
      funext i u; simp [entropyFluxPotential_apply]]
  exact hdual

/-- Every entropy pair on an open set `U` with `C^1` fluxes satisfies dual entropy compatibility
with its entropy flux potential. -/
theorem EntropyPair.satisfiesEntropyDualCompatibility (E : EntropyPair U f) (hU : IsOpen U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) :
    SatisfiesEntropyDualCompatibility U f E.s (entropyFluxPotential E.s f E.F) :=
  (satisfiesEntropyPrimalCompatibility_iff_dual hU E.contDiffOn_s hf E.contDiffOn_F).mp
    E.primal_compat

/-! ### 4. Conservative Embedding and Generalized Compatibility -/

/-- Embedding an entropy pair `(s, F)` as a conservative secondary structure with `G_q = 0` and
`c_q = 0`. -/
def EntropyPair.toSecondaryStructure (E : EntropyPair U f) : SecondaryStructure U f where
  q := E.s
  Fq := E.F
  Gq := 0
  cq := 0
  contDiffOn_q := E.contDiffOn_s
  contDiffOn_Fq := E.contDiffOn_F
  contDiffOn_Gq := fun _ ↦ contDiffOn_const
  primal_compat := by
    rw [satisfiesGeneralizedPrimalCompatibility_iff]; intro i u hu δu
    simpa using (satisfiesEntropyPrimalCompatibility_iff U f E.s E.F).mp E.primal_compat i u hu δu

/-- Secondary quantity projection of `EntropyPair.toSecondaryStructure`. -/
@[simp, grind =] theorem EntropyPair.toSecondaryStructure_q (E : EntropyPair U f) :
    E.toSecondaryStructure.q = E.s := by rfl

/-- Conservative flux projection of `EntropyPair.toSecondaryStructure`. -/
@[simp, grind =] theorem EntropyPair.toSecondaryStructure_Fq (E : EntropyPair U f) :
    E.toSecondaryStructure.Fq = E.F := by rfl

/-- Non-conservative flux projection of `EntropyPair.toSecondaryStructure`. -/
@[simp, grind =] theorem EntropyPair.toSecondaryStructure_Gq (E : EntropyPair U f) :
    E.toSecondaryStructure.Gq = 0 := by rfl

/-- Non-conservative coefficient projection of `EntropyPair.toSecondaryStructure`. -/
@[simp, grind =] theorem EntropyPair.toSecondaryStructure_cq (E : EntropyPair U f) :
    E.toSecondaryStructure.cq = 0 := by rfl

/-- Every entropy pair forms a conservative secondary structure. -/
theorem EntropyPair.isConservative_toSecondaryStructure (E : EntropyPair U f) :
    E.toSecondaryStructure.IsConservative := by
  rw [SecondaryStructure.isConservative_iff]; intro i u _; simp

/-- For a conservative secondary structure and a smooth spacetime field taking values in `U`, the
secondary balance law reduces to the entropy conservation law. -/
theorem SecondaryStructure.satisfiesSecondaryBalanceLaw_iff_entropy (S : SecondaryStructure U f)
    {tf : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hcons : S.IsConservative) (hu : IsSmoothSpacetimeField U tf u) :
    SatisfiesSecondaryBalanceLaw S.q S.Fq S.Gq S.cq tf u ↔
      SatisfiesEntropyConservationLaw S.q S.Fq tf u := by
  rw [satisfiesSecondaryBalanceLaw_iff, satisfiesEntropyConservationLaw_iff]
  have hcons' := (SecondaryStructure.isConservative_iff S).mp hcons
  have hu' := (isSmoothSpacetimeField_iff U tf u).mp hu
  refine forall₂_congr fun x t ↦ imp_congr_right fun ht ↦ ?_
  have hwork : ∑ i : Fin d, S.cq i (u x t) * partialSpace i (fun y ↦ S.Gq i (u y t)) x = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp [(hcons' i (u x t) (hu'.2.2 x t (Set.Ioc_subset_Icc_self ht))).2]
  rw [hwork, add_zero]

/-- On an open state set `U`, generalized primal compatibility for `(q, F_q, G_q, c_q)` is
equivalent to generalized dual compatibility for `(q, fluxResidual q f F_q, G_q, c_q)`. -/
theorem satisfiesGeneralizedPrimalCompatibility_iff_dual (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hFq : ∀ i : Fin d, ContDiffOn ℝ 1 (Fq i) U) :
    SatisfiesGeneralizedPrimalCompatibility U f q Fq Gq cq ↔
      SatisfiesGeneralizedDualCompatibility U f q (fluxResidual q f Fq) Gq cq := by
  rw [satisfiesGeneralizedPrimalCompatibility_iff, satisfiesGeneralizedDualCompatibility_iff]
  refine ⟨fun hprimal i u hu δu ↦ ?_, fun hdual i u hu δu ↦ ?_⟩
  · rw [fderiv_fluxResidual hU hq hf hFq i hu δu, hprimal i u hu δu]; ring
  · have h := hdual i u hu δu; rw [fderiv_fluxResidual hU hq hf hFq i hu δu] at h; linarith

/-- Every secondary structure on an open set `U` with `C^1` fluxes satisfies generalized dual
compatibility with its conservative flux residual. -/
theorem SecondaryStructure.satisfiesGeneralizedDualCompatibility (S : SecondaryStructure U f)
    (hU : IsOpen U) (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) :
    SatisfiesGeneralizedDualCompatibility U f S.q (fluxResidual S.q f S.Fq) S.Gq S.cq :=
  (satisfiesGeneralizedPrimalCompatibility_iff_dual hU S.contDiffOn_q hf S.contDiffOn_Fq).mp
    S.primal_compat

/-! ### 5. Smooth Conservation-Law Solutions and Balance Laws -/

section BalanceLaws

variable {tf : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}

/-- Dual product-rule expansion of the secondary balance operator for a smooth conservation-law
solution in terms of a conservative flux `F_q` and flux residual `ψ_q = fluxResidual q f F_q`. -/
theorem secondaryBalanceLaw_dual_identity (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hFq : ∀ i : Fin d, ContDiffOn ℝ 1 (Fq i) U)
    (hu : IsConservationLawSolution U f tf u)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioc 0 tf) :
    partialTimeWithin tf (fun τ ↦ q (u x τ)) t +
      ∑ i : Fin d, partialSpace i (fun y ↦ Fq i (u y t)) x +
      ∑ i : Fin d,
        (fderiv ℝ (fluxResidual q f Fq i) (u x t) (partialSpace i (fun y ↦ u y t) x) -
          ⟪f i (u x t),
            fderiv ℝ (gradient q) (u x t) (partialSpace i (fun y ↦ u y t) x)⟫_ℝ) = 0 := by
  have hu_sm := ((isConservationLawSolution_iff U f tf u).mp hu).1
  have htIcc := Set.Ioc_subset_Icc_self ht
  have hmem := ((isSmoothSpacetimeField_iff U tf u).mp hu_sm).2.2 x t htIcc
  have hcl := partialTime_add_sum_inner_eq_zero hU (hq.differentiableOn (by simp)) hu x ht
  have hsum : ∑ i : Fin d, ⟪gradient q (u x t), partialSpace i (fun y ↦ f i (u y t)) x⟫_ℝ =
      ∑ i : Fin d, partialSpace i (fun y ↦ Fq i (u y t)) x +
        ∑ i : Fin d,
          (fderiv ℝ (fluxResidual q f Fq i) (u x t) (partialSpace i (fun y ↦ u y t) x) -
            ⟪f i (u x t),
              fderiv ℝ (gradient q) (u x t) (partialSpace i (fun y ↦ u y t) x)⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialSpace_comp hU ((hf i).differentiableOn (by simp)) hu_sm i x htIcc,
      partialSpace_comp hU ((hFq i).differentiableOn (by simp)) hu_sm i x htIcc,
      fderiv_fluxResidual hU hq hf hFq i hmem]; ring
  linarith

/-- Smooth conservation-law solutions satisfy the secondary balance law via generalized dual
compatibility, setting `F_q^i(u) := ⟪∇q(u), f^i(u)⟫_ℝ - ψ_q^i(u)`. -/
theorem satisfiesSecondaryBalanceLaw_of_dual (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hpsi : ∀ i : Fin d, ContDiffOn ℝ 1 (psi i) U)
    (hGq : ∀ i : Fin d, ContDiffOn ℝ 1 (Gq i) U)
    (hdual : SatisfiesGeneralizedDualCompatibility U f q psi Gq cq)
    (hu : IsConservationLawSolution U f tf u) :
    SatisfiesSecondaryBalanceLaw q (fun i w ↦ ⟪gradient q w, f i w⟫_ℝ - psi i w) Gq cq tf u := by
  let Fq' : Fin d → EuclideanSpace ℝ (Fin n) → ℝ := fun i w ↦ ⟪gradient q w, f i w⟫_ℝ - psi i w
  have hFq' : ∀ i : Fin d, ContDiffOn ℝ 1 (Fq' i) U :=
    fun i ↦ ((contDiffOn_gradient hU hq).inner ℝ (hf i)).sub (hpsi i)
  have hres : fluxResidual q f Fq' = psi := by funext i w; simp [Fq', fluxResidual_apply]
  rw [satisfiesSecondaryBalanceLaw_iff]; intro x t ht
  have hu_sm := ((isConservationLawSolution_iff U f tf u).mp hu).1
  have htIcc := Set.Ioc_subset_Icc_self ht
  have hmem := ((isSmoothSpacetimeField_iff U tf u).mp hu_sm).2.2 x t htIcc
  have hid := secondaryBalanceLaw_dual_identity hU hq hf hFq' hu x ht
  rw [hres] at hid
  have hwork : ∑ i : Fin d, (fderiv ℝ (psi i) (u x t) (partialSpace i (fun y ↦ u y t) x) -
        ⟪f i (u x t), fderiv ℝ (gradient q) (u x t) (partialSpace i (fun y ↦ u y t) x)⟫_ℝ) =
      ∑ i : Fin d, cq i (u x t) * partialSpace i (fun y ↦ Gq i (u y t)) x :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [(satisfiesGeneralizedDualCompatibility_iff U f q psi Gq cq).mp hdual i (u x t) hmem
        (partialSpace i (fun y ↦ u y t) x),
        partialSpace_comp hU ((hGq i).differentiableOn (by simp)) hu_sm i x htIcc]
  rwa [hwork] at hid

/-- Every smooth conservation-law solution satisfies the secondary balance law associated with any
secondary structure on an open state set `U`. -/
theorem SecondaryStructure.satisfiesSecondaryBalanceLaw (S : SecondaryStructure U f)
    (hU : IsOpen U) (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U)
    (hu : IsConservationLawSolution U f tf u) :
    SatisfiesSecondaryBalanceLaw S.q S.Fq S.Gq S.cq tf u := by
  rw [satisfiesSecondaryBalanceLaw_iff]; intro x t ht
  have hu_sm := ((isConservationLawSolution_iff U f tf u).mp hu).1
  have htIcc := Set.Ioc_subset_Icc_self ht
  have hmem := ((isSmoothSpacetimeField_iff U tf u).mp hu_sm).2.2 x t htIcc
  have hcl := partialTime_add_sum_inner_eq_zero hU (S.contDiffOn_q.differentiableOn (by simp))
    hu x ht
  have hsum : ∑ i : Fin d, ⟪gradient S.q (u x t), partialSpace i (fun y ↦ f i (u y t)) x⟫_ℝ =
      ∑ i : Fin d, partialSpace i (fun y ↦ S.Fq i (u y t)) x +
        ∑ i : Fin d, S.cq i (u x t) * partialSpace i (fun y ↦ S.Gq i (u y t)) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialSpace_comp hU ((hf i).differentiableOn (by simp)) hu_sm i x htIcc,
      (satisfiesGeneralizedPrimalCompatibility_iff U f S.q S.Fq S.Gq S.cq).mp S.primal_compat i
        (u x t) hmem (partialSpace i (fun y ↦ u y t) x),
      ← partialSpace_comp hU ((S.contDiffOn_Fq i).differentiableOn (by simp)) hu_sm i x htIcc,
      ← partialSpace_comp hU ((S.contDiffOn_Gq i).differentiableOn (by simp)) hu_sm i x htIcc]
  linarith

/-- Smooth conservation-law solutions satisfy the entropy conservation law associated with an
entropy pair on an open state set `U`. -/
theorem EntropyPair.satisfiesEntropyConservationLaw (E : EntropyPair U f)
    (hU : IsOpen U) (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U)
    (hu : IsConservationLawSolution U f tf u) :
    SatisfiesEntropyConservationLaw E.s E.F tf u :=
  (E.toSecondaryStructure.satisfiesSecondaryBalanceLaw_iff_entropy
    E.isConservative_toSecondaryStructure
    ((isConservationLawSolution_iff U f tf u).mp hu).1).mp
    (E.toSecondaryStructure.satisfiesSecondaryBalanceLaw hU hf hu)

/-- Dual derivation of the entropy conservation law: if `(s, ψ)` satisfies dual entropy
compatibility on open `U`, then every smooth conservation-law solution satisfies the entropy
conservation law with flux `F^i(u) = ⟪∇s(u), f^i(u)⟫_ℝ - ψ^i(u)`. -/
theorem satisfiesEntropyConservationLaw_of_dual (hU : IsOpen U) (hs : ContDiffOn ℝ 2 s U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hpsi : ∀ i : Fin d, ContDiffOn ℝ 1 (psi i) U)
    (hdual : SatisfiesEntropyDualCompatibility U f s psi)
    (hu : IsConservationLawSolution U f tf u) :
    SatisfiesEntropyConservationLaw s (fun i w ↦ ⟪gradient s w, f i w⟫_ℝ - psi i w) tf u := by
  have hgdual : SatisfiesGeneralizedDualCompatibility U f s psi 0 0 := by
    rw [satisfiesGeneralizedDualCompatibility_iff]; intro i w hw δu
    simp [(satisfiesEntropyDualCompatibility_iff U f s psi).mp hdual i w hw δu]
  have hbal := (satisfiesSecondaryBalanceLaw_iff _ _ _ _ _ _).mp
    (satisfiesSecondaryBalanceLaw_of_dual hU hs hf hpsi (fun _ ↦ contDiffOn_const) hgdual hu)
  rw [satisfiesEntropyConservationLaw_iff]; intro x t ht; simpa using hbal x t ht

/-- Any `C^2` scalar function `q` of a smooth conservation-law solution satisfies a multi-term
secondary balance law with conservative flux `F_q^i(u) = ⟪∇q(u), f^i(u)⟫_ℝ` and `n`-component work
sum `∑_i ∑_j (-f^i_j(u)) ∂_{x_i}((∇q(u))_j)`. -/
theorem general_secondary_balance_law (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) (hu : IsConservationLawSolution U f tf u)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Ioc 0 tf) :
    partialTimeWithin tf (fun τ ↦ q (u x τ)) t +
      ∑ i : Fin d, partialSpace i (fun y ↦ ⟪gradient q (u y t), f i (u y t)⟫_ℝ) x +
      ∑ i : Fin d, ∑ j : Fin n,
        (-f i (u x t) j) * partialSpace i (fun y ↦ gradient q (u y t) j) x = 0 := by
  have hu_sm := ((isConservationLawSolution_iff U f tf u).mp hu).1
  have htIcc := Set.Ioc_subset_Icc_self ht
  have hmem := ((isSmoothSpacetimeField_iff U tf u).mp hu_sm).2.2 x t htIcc
  let Fq' : Fin d → EuclideanSpace ℝ (Fin n) → ℝ := fun i w ↦ ⟪gradient q w, f i w⟫_ℝ
  have hres0 : ∀ i : Fin d, fluxResidual q f Fq' i = fun _ ↦ 0 :=
    fun i ↦ funext fun w ↦ by simp [Fq', fluxResidual_apply]
  have hid := secondaryBalanceLaw_dual_identity hU hq hf
    (fun i ↦ (contDiffOn_gradient hU hq).inner ℝ (hf i)) hu x ht
  have hgrad_x : DifferentiableAt ℝ (fun y ↦ gradient q (u y t)) x :=
    DifferentiableAt.comp (g := gradient q) x
      (differentiableAt_gradient hU hq hmem) (differentiableAt_space hu_sm x htIcc)
  have hwork :
      ∑ i : Fin d, (fderiv ℝ (fluxResidual q f Fq' i) (u x t) (partialSpace i (fun y ↦ u y t) x) -
          ⟪f i (u x t), fderiv ℝ (gradient q) (u x t) (partialSpace i (fun y ↦ u y t) x)⟫_ℝ) =
        ∑ i : Fin d, ∑ j : Fin n,
          (-f i (u x t) j) * partialSpace i (fun y ↦ gradient q (u y t) j) x :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hres0 i, fderiv_const_apply, zero_apply, zero_sub,
        ← partialSpace_comp hU ((contDiffOn_gradient hU hq).differentiableOn (by simp))
          hu_sm i x htIcc, PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialSpace_apply, partialSpace_apply, fderiv_coord_apply hgrad_x j]; simp [mul_comm]
  rwa [hwork] at hid

end BalanceLaws

/-! ### 6. Hessian Symmetry, Differential Null-Consistency, and Row-Gradient Geometry -/

/-- Symmetry (self-adjointness) of the Hessian operator `H_q(u) = D(∇q)(u)` of a `C^2` function
`q` on an open set `U`. -/
theorem hessian_selfAdjoint (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪hessian q u v, w⟫_ℝ = ⟪v, hessian q u w⟫_ℝ := by
  have hfd := ((hq.fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn
    (by simp)).differentiableAt (hU.mem_nhds hu)
  have hhes : ∀ a b : EuclideanSpace ℝ (Fin n),
      ⟪hessian q u a, b⟫_ℝ = fderiv ℝ (fderiv ℝ q) u a b := fun a b ↦ by
    have heq : (fun z ↦ ⟪gradient q z, b⟫_ℝ) =ᶠ[𝓝 u] fun z ↦ fderiv ℝ q z b := by
      filter_upwards [hU.mem_nhds hu] with z hz
      exact (((hq.differentiableOn (by simp)).hasGradientAt (hU.mem_nhds hz)).fderiv_apply).symm
    have hlhs : fderiv ℝ (fun z ↦ ⟪gradient q z, b⟫_ℝ) u a = ⟪hessian q u a, b⟫_ℝ := by
      rw [fderiv_inner_pair_apply (differentiableAt_gradient hU hq hu) (differentiableAt_const _)]
      simp [hessian_apply, real_inner_comm]
    have hrhs : fderiv ℝ (fun z ↦ fderiv ℝ q z b) u a = fderiv ℝ (fderiv ℝ q) u a b :=
      congrArg (fun L ↦ L a)
        ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp u hfd.hasFDerivAt).fderiv
    rw [← hlhs, heq.fderiv_eq, hrhs]
  rw [hhes v w, real_inner_comm, hhes w v]
  exact (hq.contDiffAt (hU.mem_nhds hu)).isSymmSndFDerivAt (by simp) v w

/-- Generalized dual compatibility implies differential null-consistency on an open set `U`. -/
theorem satisfiesNullConsistency_of_dual (hU : IsOpen U)
    (hpsi : ∀ i : Fin d, DifferentiableOn ℝ (psi i) U)
    (hGq : ∀ i : Fin d, DifferentiableOn ℝ (Gq i) U)
    (hdual : SatisfiesGeneralizedDualCompatibility U f q psi Gq cq) :
    SatisfiesNullConsistency U q psi Gq cq := by
  rw [satisfiesNullConsistency_iff]; intro i us hus δu hδu
  have hker : fderiv ℝ (gradient q) us δu = 0 := by
    simpa [LinearMap.mem_ker, hessian_apply] using hδu
  have h := (satisfiesGeneralizedDualCompatibility_iff U f q psi Gq cq).mp hdual i us hus δu
  rwa [hker, inner_zero_right, sub_zero,
    ((hpsi i).hasGradientAt (hU.mem_nhds hus)).fderiv_apply,
    ((hGq i).hasGradientAt (hU.mem_nhds hus)).fderiv_apply] at h

/-- Every secondary structure on an open state set `U` with `C^1` fluxes satisfies differential
null-consistency with its conservative flux residual. -/
theorem SecondaryStructure.satisfiesNullConsistency (S : SecondaryStructure U f) (hU : IsOpen U)
    (hf : ∀ i : Fin d, ContDiffOn ℝ 1 (f i) U) :
    SatisfiesNullConsistency U S.q (fluxResidual S.q f S.Fq) S.Gq S.cq :=
  satisfiesNullConsistency_of_dual hU
    (fun i ↦ (contDiffOn_fluxResidual hU S.contDiffOn_q hf S.contDiffOn_Fq i).differentiableOn
      (by simp))
    (fun i ↦ (S.contDiffOn_Gq i).differentiableOn (by simp))
    (S.satisfiesGeneralizedDualCompatibility hU hf)

/-- Unit-normalized directional form of differential null-consistency: for any nonzero kernel
vector `δu ∈ ker(H_q(u_s))`, the unit vector `‖δu‖⁻¹ • δu` satisfies proportional directional
derivatives of `ψ_q^i` and `G_q^i` with factor `c_q^i(u_s)`. -/
theorem SatisfiesNullConsistency.unit_dir (hnc : SatisfiesNullConsistency U q psi Gq cq)
    {i : Fin d} {us δu : EuclideanSpace ℝ (Fin n)} (hus : us ∈ U)
    (hδu : δu ∈ LinearMap.ker (hessian q us).toLinearMap) (hδu_ne : δu ≠ 0) :
    ‖‖δu‖⁻¹ • δu‖ = 1 ∧
      ⟪gradient (psi i) us, ‖δu‖⁻¹ • δu⟫_ℝ =
        cq i us * ⟪gradient (Gq i) us, ‖δu‖⁻¹ • δu⟫_ℝ := by
  refine ⟨?_, (satisfiesNullConsistency_iff U q psi Gq cq).mp hnc i us hus (‖δu‖⁻¹ • δu)
    (Submodule.smul_mem _ _ hδu)⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hδu_ne)]

/-- Each row `k` of the Hessian `H_q(u_s)` is given by the gradient of the `k`-th component
`w ↦ (∇q(w))_k`. -/
theorem hessian_coord_eq_inner_gradient (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    {us : EuclideanSpace ℝ (Fin n)} (hus : us ∈ U) (δu : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    hessian q us δu k = ⟪gradient (fun w ↦ gradient q w k) us, δu⟫_ℝ := by
  have hgrad := differentiableAt_gradient hU hq hus
  have hcoord : DifferentiableAt ℝ (fun w ↦ gradient q w k) us := by
    rw [show (fun w ↦ gradient q w k) = fun w ↦ ⟪gradient q w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ
      from funext fun w ↦ by rw [EuclideanSpace.inner_single_right]; simp]
    exact (hgrad.hasFDerivAt.inner ℝ (differentiableAt_const _).hasFDerivAt).differentiableAt
  rw [← hcoord.hasGradientAt.fderiv_apply, fderiv_coord_apply hgrad k, hessian_apply]

/-- Every vector `δu ∈ ker(H_q(u_s))` is orthogonal to each coordinate-component gradient
`∇((∇q)_k)(u_s)`. -/
theorem inner_gradient_coord_eq_zero_of_mem_ker_hessian (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    {us δu : EuclideanSpace ℝ (Fin n)} (hus : us ∈ U)
    (hδu : δu ∈ LinearMap.ker (hessian q us).toLinearMap) (k : Fin n) :
    ⟪gradient (fun w ↦ gradient q w k) us, δu⟫_ℝ = 0 := by
  rw [← hessian_coord_eq_inner_gradient hU hq hus δu k]
  simp [show hessian q us δu = 0 by simpa [LinearMap.mem_ker] using hδu]

/-- Vector form of generalized dual compatibility in terms of coordinate-component gradients
`∇((∇q)_k)`: `∑_k f^i_k(u_s) ∇((∇q)_k)(u_s) = ∇ψ_q^i(u_s) - c_q^i(u_s) ∇G_q^i(u_s)`. -/
theorem sum_flux_smul_gradient_coord_eq_of_dual (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U)
    (hpsi : ∀ i : Fin d, DifferentiableOn ℝ (psi i) U)
    (hGq : ∀ i : Fin d, DifferentiableOn ℝ (Gq i) U)
    (hdual : SatisfiesGeneralizedDualCompatibility U f q psi Gq cq)
    (i : Fin d) {us : EuclideanSpace ℝ (Fin n)} (hus : us ∈ U) :
    ∑ k : Fin n, f i us k • gradient (fun w ↦ gradient q w k) us =
      gradient (psi i) us - cq i us • gradient (Gq i) us := by
  refine ext_inner_right ℝ fun δu ↦ ?_
  rw [sum_inner, inner_sub_left, inner_smul_left,
    show ∑ k : Fin n, ⟪f i us k • gradient (fun w ↦ gradient q w k) us, δu⟫_ℝ =
        ⟪f i us, hessian q us δu⟫_ℝ by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, ← hessian_coord_eq_inner_gradient hU hq hus δu k]; simp [mul_comm]]
  have h := (satisfiesGeneralizedDualCompatibility_iff U f q psi Gq cq).mp hdual i us hus δu
  rw [((hpsi i).hasGradientAt (hU.mem_nhds hus)).fderiv_apply,
    ((hGq i).hasGradientAt (hU.mem_nhds hus)).fderiv_apply] at h
  simp only [hessian_apply, RCLike.conj_to_real] at h ⊢; linarith

end Papers.arxiv_2603_15112
