module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "Relative Invariants from
   Moving Frames on an Extended Manifold", arXiv:2601.06660, https://arxiv.org/abs/2601.06660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MovingFrame.Basic
public import PaperLib.Geometry.Lie.MovingFrame.FelsOlver
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2601_06660.Defs

/-!
# Moving Frames on the Extended Manifold and Structure of Relative Invariants

This file formalizes Theorem 1 (`\label{mt}`, Section 1.1) and the general extended-manifold
theory of Section 2.2 (Theorems 3–6, lines 504–895) of Leonid Bedratyuk, *Relative Invariants from
Moving Frames on an Extended Manifold* (`arXiv:2601.06660`):

1. **Theorem 1 (`\label{mt}`, Section 1.1)**: specialization of the Fels–Olver existence and
   necessity theorem (`MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularNear` and
   `.existsSmoothMovingFrameNear_iff_free_and_regularAt`) to the local moving-frame setting.
2. **Twisted action and Theorem 3 (`\label{twisted-action}`, Section 2.2)**: the twisted `SMul`
   and `MulAction` of `G` on `ExtendedManifold μ`, smoothness (`ContMDiffSMul`) for any smooth
   multiplier `μ`, equivariance of the canonical projection `proj`, and preservation of freeness,
   regularity, and existence of local smooth moving frames near every fiber point `p ∈ proj⁻¹(x₀)`.
3. **Theorem 4 (`\label{rho}`, Section 2.2)**: lifting a local or global right moving frame `ρ` on
   `M` to `liftMovingFrame ρ := ρ ∘ proj` on `ExtendedManifold μ`, gauge preservation along orbits,
   sharp uniqueness via the preimage cross-section `K̂ = proj⁻¹(K)`, and the obstruction showing
   why the naive slice `K ∩ {x_{m+1} = 1}` is overdetermined off the gauge locus.
4. **Theorem 5 (`\label{inv-jak}`, Section 2.2)**: the invariantized multiplier
   `invMultiplier μ ρ x = (μ (ρ x) x : ℝ)` is a relative invariant of weight `-1`, is smooth when
   `μ` and `ρ` are smooth, and satisfies `MovingFrame.invariantization ρ (invMultiplier μ ρ) = 1`.
5. **Theorem 6 (`\label{gt}`, Section 2.2)**: the unconditional fixed-weight bijection between
   weight-`w` relative invariants on `M` and `w`-homogeneous `G`-absolute invariants on
   `ExtendedManifold μ`; invariance and factorization through `(orbitNormalize ρ, invWeightCoord)`;
   the algebraic characterization showing polynomial evaluation at `invMultiplier μ ρ` over
   `absInvSubring G M` is injective iff `invMultiplier μ ρ` is transcendental over
   `absInvSubring G M` (whereas evaluation on `ExtendedManifold μ` at `invWeightCoord μ ρ` is
   always injective); and the canonical normal form `A x = (invMultiplier μ ρ x)⁻¹ ^ w * B x`
   and factorization through any complete system of absolute invariants.
6. **Non-vacuity witnesses**: explicit verification on `(G, M) = (ℝˣ, ℝˣ)` with the nontrivial
   multiplier `μ g x = g` (where `invMultiplier` is transcendental) versus `μ ≡ 1`.

## Main declarations

* `Papers.arxiv_2601_06660.theorem_one_fels_olver`,
  `Papers.arxiv_2601_06660.theorem_one_fels_olver_at`
* `Papers.arxiv_2601_06660.twistedExtendedSMul`,
  `Papers.arxiv_2601_06660.twistedExtendedMulAction`,
  `Papers.arxiv_2601_06660.twistedExtended_isSmooth`,
  `Papers.arxiv_2601_06660.proj_smul_equivariant`,
  `Papers.arxiv_2601_06660.theorem_three_iii`
* `Papers.arxiv_2601_06660.liftMovingFrame`,
  `Papers.arxiv_2601_06660.isSmoothRightMovingFrameOn_liftMovingFrame`,
  `Papers.arxiv_2601_06660.liftMovingFrame_unique_of_section`,
  `Papers.arxiv_2601_06660.liftMovingFrame_gauge_preserved`
* `Papers.arxiv_2601_06660.invMultiplierUnit`,
  `Papers.arxiv_2601_06660.invMultiplier`,
  `Papers.arxiv_2601_06660.invMultiplier_smul_on`,
  `Papers.arxiv_2601_06660.isWeightedRelativeInvariant_invMultiplier`,
  `Papers.arxiv_2601_06660.invariantization_invMultiplier_on`,
  `Papers.arxiv_2601_06660.invariantization_invMultiplier`
* `Papers.arxiv_2601_06660.liftWeighted`,
  `Papers.arxiv_2601_06660.evalAtOne`,
  `Papers.arxiv_2601_06660.isAbsoluteInvariant_liftWeighted_iff`,
  `Papers.arxiv_2601_06660.weightedRelativeInvariantEquiv`,
  `Papers.arxiv_2601_06660.absInvSubring`,
  `Papers.arxiv_2601_06660.evalPolyOnExtended_injective`,
  `Papers.arxiv_2601_06660.evalPolyAt_injective_iff`,
  `Papers.arxiv_2601_06660.weightedRelativeInvariant_eq_invMultiplier_mul_invariantization`,
  `Papers.arxiv_2601_06660.weightedRelativeInvariant_factors_through`,
  `Papers.arxiv_2601_06660.posRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization`,
  `Papers.arxiv_2601_06660.posRatWeightedRelativeInvariant_factors_through`,
  `Papers.arxiv_2601_06660.algRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization`,
  `Papers.arxiv_2601_06660.algRatWeightedRelativeInvariant_factors_through`

## Source correspondence

* `arXiv:2601.06660`, Section 1.1, Theorem 1: `theorem_one_fels_olver`,
  `theorem_one_fels_olver_at`.
* `arXiv:2601.06660`, Section 2.2, Theorem 3: `twistedExtendedSMul`,
  `twistedExtendedMulAction`, `twistedExtended_isSmooth`, `proj_smul_equivariant`,
  `isFreeActionOn_proj_preimage`, `isFreeActionNear_extended`, `theorem_three_iii`.
* `arXiv:2601.06660`, Section 2.2, Theorem 4: `liftMovingFrame`,
  `isRightMovingFrameOn_liftMovingFrame`, `isSmoothRightMovingFrameOn_liftMovingFrame`,
  `liftMovingFrame_unique_of_section`, `liftMovingFrame_gauge_preserved`.
* `arXiv:2601.06660`, Section 2.2, Theorem 5: `invMultiplier`,
  `invMultiplier_smul_on`, `isWeightedRelativeInvariant_invMultiplier`,
  `invariantization_invMultiplier_on`, `invariantization_invMultiplier`.
* `arXiv:2601.06660`, Section 2.2, Theorem 6: `liftWeighted`, `evalAtOne`,
  `isAbsoluteInvariant_liftWeighted_iff`, `weightedRelativeInvariantEquiv`,
  `invWeightCoord`, `extended_invariant_factors_through_orbitNormalize`,
  `absInvSubring`, `evalPolyOnExtended`, `evalPolyAt_injective_iff`,
  `weightedRelativeInvariant_eq_invMultiplier_mul_invariantization`,
  `weightedRelativeInvariant_factors_through`,
  `posRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization`,
  `posRatWeightedRelativeInvariant_factors_through`,
  `algRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization`,
  `algRatWeightedRelativeInvariant_factors_through`.

## Formalization Notes

* Proof of Theorem `\ref{rho}` (`Relative_invariant_by_moving_frames_eng.tex:657–660`, `:712–718`):
  the naive lifted slice `K ∩ {x_{m+1} = 1}` is overdetermined off the gauge locus
  (`not_mem_section_weight_one_of_ne`); taking `K̂ = proj⁻¹(K)` yields unconditional uniqueness
  (`liftMovingFrame_unique_of_section`) and orbit gauge invariance
  (`liftMovingFrame_gauge_preserved`).
* Theorem `\ref{gt}`(i) (`Relative_invariant_by_moving_frames_eng.tex:804–807`, `:858–878`):
  `invWeightCoord` depends genuinely on the fiber coordinate `x_{m+1}`, and polynomial evaluation
  on `M` at `invMultiplier μ ρ` is injective iff `invMultiplier μ ρ` is transcendental over
  `absInvSubring G M` (`evalPolyAt_injective_iff`, `not_transcendental_invMultiplier_const_one`).
-/

public section

namespace Papers.arxiv_2601_06660

open scoped Manifold ContDiff

/-! ### 1. Theorem 1: Fels–Olver Existence Criterion -/

section TheoremOne

/-- Neighborhood regularity form of the Fels–Olver criterion: a smooth local right moving frame
exists in a neighborhood of `x₀ ∈ M` if and only if `G` acts freely and regularly in a
neighborhood of `x₀`. -/
theorem theorem_one_fels_olver
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} :
    MovingFrame.ExistsSmoothMovingFrameNear I J G M x₀ ↔
      MovingFrame.IsFreeActionNear G x₀ ∧ MovingFrame.IsRegularActionNear G x₀ :=
  MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularNear

/-- Pointwise regularity form of the Fels–Olver criterion: a smooth local right moving frame
exists in a neighborhood of `x₀ ∈ M` if and only if `G` acts freely near `x₀` and regularly at
`x₀`. -/
theorem theorem_one_fels_olver_at
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {x₀ : M} :
    MovingFrame.ExistsSmoothMovingFrameNear I J G M x₀ ↔
      MovingFrame.IsFreeActionNear G x₀ ∧ MovingFrame.IsRegularActionAt G x₀ :=
  MovingFrame.existsSmoothMovingFrameNear_iff_free_and_regularAt

end TheoremOne

/-! ### 2. Twisted Action on `ExtendedManifold μ` -/

section TwistedAction

/-- The twisted scalar action of `G` on `ExtendedManifold μ` defined by
`g • ⟨x, u⟩ = ⟨g • x, u * μ g x⟩`. -/
@[expose, instance_reducible]
def twistedExtendedSMul (G M : Type*) [SMul G M] (μ : G → M → ℝˣ) :
    SMul G (ExtendedManifold μ) where
  smul g p := ⟨g • p.base, p.weight * μ g p.base⟩

/-- Scoped `SMul` instance on `ExtendedManifold μ` given by `twistedExtendedSMul`. -/
@[instance_reducible]
scoped instance instSMulExtendedManifold {G M : Type*} [SMul G M] {μ : G → M → ℝˣ} :
    SMul G (ExtendedManifold μ) :=
  twistedExtendedSMul G M μ

theorem twistedExtendedSMul_def {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) :
    (instSMulExtendedManifold (G := G) (M := M) (μ := μ)) = twistedExtendedSMul G M μ := by
  rfl

@[simp]
theorem twistedExtendedSMul_apply {G M : Type*} [SMul G M] {μ : G → M → ℝˣ}
    (g : G) (p : ExtendedManifold μ) :
    g • p = ⟨g • p.base, p.weight * μ g p.base⟩ := by
  rfl

theorem twistedExtendedSMul_base {G M : Type*} [SMul G M] {μ : G → M → ℝˣ}
    (g : G) (p : ExtendedManifold μ) :
    (g • p).base = g • p.base := by
  rfl

theorem twistedExtendedSMul_weight {G M : Type*} [SMul G M] {μ : G → M → ℝˣ}
    (g : G) (p : ExtendedManifold μ) :
    (g • p).weight = p.weight * μ g p.base := by
  rfl

theorem proj_eq_base {G M : Type*} {μ : G → M → ℝˣ} (p : ExtendedManifold μ) :
    p.proj = p.base :=
  ExtendedManifold.proj_mk p.base p.weight

theorem toProd_eq_pair {G M : Type*} {μ : G → M → ℝˣ} (p : ExtendedManifold μ) :
    p.toProd = (p.base, p.weight) :=
  ExtendedManifold.toProd_mk p.base p.weight

/-- Equivariance of the canonical projection `proj : M̂ → M` under the twisted `G`-action. -/
theorem proj_smul {G M : Type*} [SMul G M] {μ : G → M → ℝˣ}
    (g : G) (p : ExtendedManifold μ) :
    (g • p).proj = g • p.proj := by
  simp [proj_eq_base]

/-- The canonical projection `proj` semiconjugates the twisted action of `g` on
`ExtendedManifold μ` to the base action of `g` on `M`. -/
theorem proj_smul_equivariant {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (g : G) :
    Function.Semiconj (ExtendedManifold.proj (μ := μ)) (g • ·) (g • ·) :=
  fun p ↦ proj_smul g p

theorem toProd_smul {G M : Type*} [SMul G M] {μ : G → M → ℝˣ}
    (g : G) (p : ExtendedManifold μ) :
    (g • p).toProd = twistedProdAction μ g p.toProd := by
  simp [toProd_eq_pair]

/-- Algebraic twisted group action: whenever `μ` is a multiplier, `twistedExtendedSMul` defines
a genuine `MulAction` of `G` on `ExtendedManifold μ`. -/
@[expose, instance_reducible]
def twistedExtendedMulAction {G M : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ}
    (hμ : IsMultiplier G M μ) : MulAction G (ExtendedManifold μ) where
  toSMul := twistedExtendedSMul G M μ
  one_smul p := by
    ext
    · simp
    · simp [hμ.map_one]
  mul_smul g h p := by
    ext
    · simp [mul_smul]
    · simp only [twistedExtendedSMul_weight, twistedExtendedSMul_base, hμ.map_mul]
      ac_rfl

/-- Scoped `MulAction` instance on `ExtendedManifold μ` from a bundled `Fact (IsMultiplier ...)`. -/
@[instance_reducible]
scoped instance instMulActionExtendedManifold {G M : Type*} [Group G] [MulAction G M]
    (μ : G → M → ℝˣ) [Fact (IsMultiplier G M μ)] :
    MulAction G (ExtendedManifold μ) :=
  twistedExtendedMulAction (Fact.out : IsMultiplier G M μ)

/-- Smoothness of the twisted action: for a smooth multiplier `μ`, the twisted action of `G` on
`ExtendedManifold μ` is `C^∞`. -/
theorem twistedExtended_isSmooth
    {E H F H' G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ) :
    ContMDiffSMul I (J.prod 𝓘(ℝ, ℝ)) ∞ G (ExtendedManifold μ) where
  contMDiff_smul := by
    have hproj_snd :
        ContMDiff (I.prod (J.prod 𝓘(ℝ, ℝ))) J ∞
          (fun q : G × ExtendedManifold μ ↦ q.2.base) := by
      simp_rw [← proj_eq_base]
      exact (ExtendedManifold.contMDiff_proj (J := J) (μ := μ)).comp contMDiff_snd
    have hbase :
        ContMDiff (I.prod (J.prod 𝓘(ℝ, ℝ))) J ∞
          (fun q : G × ExtendedManifold μ ↦ q.1 • q.2.base) :=
      contMDiff_fst.smul hproj_snd
    have hw :
        ContMDiff (I.prod (J.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun q : G × ExtendedManifold μ ↦ q.2.weight) :=
      ExtendedManifold.contMDiff_weight.comp contMDiff_snd
    have hmult :
        ContMDiff (I.prod (J.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun q : G × ExtendedManifold μ ↦ μ q.1 q.2.base) :=
      hμ.contMDiff.comp (contMDiff_fst.prodMk hproj_snd)
    have hunit :
        ContMDiff (I.prod (J.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun q : G × ExtendedManifold μ ↦ q.2.weight * μ q.1 q.2.base) :=
      hw.mul hmult
    exact ExtendedManifold.contMDiff_mk hbase hunit

/-- Scoped `ContMDiffSMul` instance on `ExtendedManifold μ` from `Fact (IsSmoothMultiplier ...)`. -/
scoped instance instContMDiffSMulExtendedManifold
    {E H F H' G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    (μ : G → M → ℝˣ) [Fact (IsSmoothMultiplier I J G M μ)] :
    ContMDiffSMul I (J.prod 𝓘(ℝ, ℝ)) ∞ G (ExtendedManifold μ) :=
  twistedExtended_isSmooth (Fact.out : IsSmoothMultiplier I J G M μ)

/-- Every stabilizer of `p : ExtendedManifold μ` under the twisted action is contained in the
stabilizer of `p.proj`. -/
theorem stabilizer_extended_le {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) (p : ExtendedManifold μ) :
    let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
    MulAction.stabilizer G p ≤ MulAction.stabilizer G p.proj := by
  let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
  dsimp only
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  calc
    g • p.proj = (g • p).proj := (proj_smul g p).symm
    _ = p.proj := congrArg ExtendedManifold.proj hg

/-- Preservation of freeness on subsets: if `G` acts freely on `U ⊆ M`, then the twisted action
of `G` is free on `proj⁻¹(U)`. -/
theorem isFreeActionOn_proj_preimage {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M}
    (hfree : MovingFrame.IsFreeActionOn G U) :
    let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
    MovingFrame.IsFreeActionOn G (ExtendedManifold.proj (μ := μ) ⁻¹' U) := by
  let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
  rw [MovingFrame.isFreeActionOn_iff] at hfree ⊢
  intro p hp
  exact le_bot_iff.mp ((stabilizer_extended_le hμ p).trans (le_of_eq (hfree p.proj hp)))

/-- Local freeness on fibers: if `G` acts freely near `x₀ ∈ M`, then the twisted action of `G` is
free near every `p ∈ proj⁻¹({x₀})`. -/
theorem isFreeActionNear_extended {G M : Type*} [TopologicalSpace M] [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {x₀ : M}
    (hfree : MovingFrame.IsFreeActionNear G x₀)
    {p : ExtendedManifold μ} (hp : p.proj = x₀) :
    let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
    MovingFrame.IsFreeActionNear G p := by
  let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
  rcases MovingFrame.isFreeActionNear_iff.mp hfree with ⟨U, hU_open, hx₀U, hfreeU⟩
  have hproj_cont : Continuous (ExtendedManifold.proj (μ := μ)) := by
    have h : (ExtendedManifold.proj (μ := μ)) =
        Prod.fst ∘ ⇑(ExtendedManifold.homeomorphProd (μ := μ)) := by
      ext q
      simp [ExtendedManifold.coe_homeomorphProd]
    rw [h]
    exact continuous_fst.comp ExtendedManifold.homeomorphProd.continuous
  refine MovingFrame.isFreeActionNear_iff.mpr
    ⟨ExtendedManifold.proj ⁻¹' U, hU_open.preimage hproj_cont, ?_,
      isFreeActionOn_proj_preimage hμ hfreeU⟩
  rw [Set.mem_preimage, hp]
  exact hx₀U

end TwistedAction

/-! ### 3. Theorem 4: Lifting Moving Frames and Theorem 3(iii) Regularity -/

section LiftMovingFrame

/-- The lifted moving frame `ρ̂ : ExtendedManifold μ → G` given by `ρ̂(p) = ρ(p.proj)`. -/
def liftMovingFrame {G M : Type*} {μ : G → M → ℝˣ} (ρ : M → G)
    (p : ExtendedManifold μ) : G :=
  ρ p.proj

theorem liftMovingFrame_def {G M : Type*} {μ : G → M → ℝˣ} (ρ : M → G) :
    liftMovingFrame (μ := μ) ρ = fun p ↦ ρ p.proj := by
  rfl

@[simp]
theorem liftMovingFrame_apply {G M : Type*} {μ : G → M → ℝˣ} (ρ : M → G)
    (p : ExtendedManifold μ) :
    liftMovingFrame (μ := μ) ρ p = ρ p.proj := by
  rfl

theorem liftMovingFrame_mk {G M : Type*} {μ : G → M → ℝˣ} (ρ : M → G)
    (x : M) (u : ℝˣ) :
    liftMovingFrame (μ := μ) ρ ⟨x, u⟩ = ρ x := by
  simp

/-- Local algebraic lift of a moving frame: if `ρ` is a local right moving frame on `U ⊆ M`,
then `liftMovingFrame ρ` is a local right moving frame on `proj⁻¹(U)`. -/
theorem isRightMovingFrameOn_liftMovingFrame {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) :
    let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
    MovingFrame.IsRightMovingFrameOn G (ExtendedManifold.proj (μ := μ) ⁻¹' U)
      (liftMovingFrame ρ) := by
  let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
  rw [MovingFrame.isRightMovingFrameOn_iff] at hρ ⊢
  intro g p hp hgp
  have hgp' : g • p.proj ∈ U := by simpa [proj_smul, proj_eq_base] using hgp
  simp only [liftMovingFrame_apply, proj_smul]
  exact hρ g p.proj hp hgp'

/-- Global algebraic lift of a moving frame: if `ρ` is a global right moving frame on `M`, then
`liftMovingFrame ρ` is a global right moving frame on `ExtendedManifold μ`. -/
theorem isRightMovingFrame_liftMovingFrame {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) :
    let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
    MovingFrame.IsRightMovingFrame G (liftMovingFrame (μ := μ) ρ) := by
  let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
  rw [MovingFrame.isRightMovingFrame_iff] at hρ ⊢
  intro g p
  simp only [liftMovingFrame_apply, proj_smul]
  exact hρ g p.proj

/-- Smooth lift of a local moving frame: if `ρ` is a smooth local right moving frame on
`U ⊆ M`, then `liftMovingFrame ρ` is a smooth local right moving frame on `proj⁻¹(U)`. -/
theorem isSmoothRightMovingFrameOn_liftMovingFrame
    {E H F H' G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsSmoothRightMovingFrameOn I J U ρ) :
    let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
    MovingFrame.IsSmoothRightMovingFrameOn I (J.prod 𝓘(ℝ, ℝ))
      (ExtendedManifold.proj (μ := μ) ⁻¹' U) (liftMovingFrame ρ) := by
  let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
  refine MovingFrame.isSmoothRightMovingFrameOn_iff.mpr
    ⟨hρ.isOpen.preimage (ExtendedManifold.contMDiff_proj (J := J) (μ := μ)).continuous, ?_,
      isRightMovingFrameOn_liftMovingFrame hμ hρ.isRightMovingFrameOn⟩
  have hcomp :
      liftMovingFrame (μ := μ) ρ = ρ ∘ ExtendedManifold.proj := by
    rfl
  rw [hcomp]
  exact hρ.contMDiffOn.comp (ExtendedManifold.contMDiff_proj (J := J) (μ := μ)).contMDiffOn
    (Set.mapsTo_preimage _ _)

/-- Full smooth extension property: under the Fels–Olver hypotheses on `(G, I)` and `(M, J)` and
for any smooth multiplier `μ`, if `G` acts freely near `x₀` and regularly at `x₀`, then near
every fiber point `p ∈ proj⁻¹({x₀})` the twisted action is free and regular and admits a smooth
local right moving frame. -/
theorem theorem_three_iii
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] [SecondCountableTopology G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] [BoundarylessManifold J M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ)
    {x₀ : M} (hfree : MovingFrame.IsFreeActionNear G x₀)
    (hreg : MovingFrame.IsRegularActionAt G x₀)
    {p : ExtendedManifold μ} (hp : p.proj = x₀) :
    let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ.isMultiplier
    MovingFrame.IsFreeActionNear G p ∧
      MovingFrame.IsRegularActionNear G p ∧
      MovingFrame.ExistsSmoothMovingFrameNear I (J.prod 𝓘(ℝ, ℝ)) G (ExtendedManifold μ) p := by
  let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ.isMultiplier
  have : ContMDiffSMul I (J.prod 𝓘(ℝ, ℝ)) ∞ G (ExtendedManifold μ) :=
    twistedExtended_isSmooth hμ
  obtain ⟨U, hU_open, hx₀U, ρ, hρ⟩ := MovingFrame.existsSmoothMovingFrameNear_iff.mp
    (MovingFrame.existsSmoothMovingFrameNear_of_free_of_regularAt (I := I) (J := J) hfree hreg)
  have hρ_hat := isSmoothRightMovingFrameOn_liftMovingFrame hμ.isMultiplier hρ
  have hpU : p ∈ ExtendedManifold.proj (μ := μ) ⁻¹' U := by
    rw [Set.mem_preimage, hp]
    exact hx₀U
  refine ⟨hρ_hat.isFreeActionNear hpU, hρ_hat.isRegularActionNear hpU, ?_⟩
  exact MovingFrame.existsSmoothMovingFrameNear_iff.mpr
    ⟨ExtendedManifold.proj ⁻¹' U, hρ_hat.isOpen, hpU, liftMovingFrame ρ, hρ_hat⟩

/-- Sharp cross-section uniqueness on the preimage slice: with respect to `K̂ = proj⁻¹(K)`, any
local right moving frame `ρ₂` on `proj⁻¹(U)` normalizing to `1` on `proj⁻¹(U) ∩ proj⁻¹(K)`
agrees identically with `liftMovingFrame ρ`. -/
theorem liftMovingFrame_unique_of_section {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U K : Set M}
    {ρ : M → G} {ρ₂ : ExtendedManifold μ → G}
    (h₂ : let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
      MovingFrame.IsRightMovingFrameOn G (ExtendedManifold.proj (μ := μ) ⁻¹' U) ρ₂)
    (hK₂ : ∀ q ∈ ExtendedManifold.proj (μ := μ) ⁻¹' U ∩ ExtendedManifold.proj (μ := μ) ⁻¹' K,
      ρ₂ q = 1)
    (hnorm : ∀ x ∈ U, ρ x • x ∈ U ∩ K)
    {p : ExtendedManifold μ} (hp : p ∈ ExtendedManifold.proj (μ := μ) ⁻¹' U) :
    liftMovingFrame (μ := μ) ρ p = ρ₂ p := by
  let : MulAction G (ExtendedManifold μ) := twistedExtendedMulAction hμ
  refine h₂.unique_of_section hK₂ hp ?_
  have hmem := hnorm p.proj hp
  simpa [Set.mem_preimage, Set.mem_inter_iff, proj_smul, proj_eq_base,
    liftMovingFrame_apply] using hmem

/-- Orbit normalization of `p` under `liftMovingFrame ρ` projects to `orbitNormalize ρ p.proj`
and scales the weight by `μ (ρ p.proj) p.proj`. -/
theorem liftMovingFrame_orbitNormalize {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} (ρ : M → G) (p : ExtendedManifold μ) :
    MovingFrame.orbitNormalize (liftMovingFrame (μ := μ) ρ) p =
      ⟨MovingFrame.orbitNormalize ρ p.proj, p.weight * μ (ρ p.proj) p.proj⟩ := by
  rw [MovingFrame.orbitNormalize_def, MovingFrame.orbitNormalize_def, liftMovingFrame_apply,
    twistedExtendedSMul_apply, proj_eq_base]

/-- Gauge preservation along local orbits: the normalized fiber coordinate
`p.weight * μ (liftMovingFrame ρ p) p.proj` is invariant under local `G`-actions inside `U`. -/
theorem liftMovingFrame_gauge_preserved {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {g : G} {p : ExtendedManifold μ}
    (hx : p.proj ∈ U) (hgx : g • p.proj ∈ U) :
    (g • p).weight * μ (liftMovingFrame ρ (g • p)) (g • p).proj =
      p.weight * μ (liftMovingFrame ρ p) p.proj := by
  simp only [twistedExtendedSMul_weight, liftMovingFrame_apply, proj_smul]
  rw [(MovingFrame.isRightMovingFrameOn_iff.mp hρ) g p.proj hx hgx, proj_eq_base,
    hμ.map_mul_inv (ρ p.base) g p.base, mul_assoc, mul_left_comm (μ g p.base),
    mul_inv_cancel, mul_one]

/-- **Obstruction to the naive slice `K ∩ {x_{m+1} = 1}`**: if `ρ` is a local right moving
frame on `U` equal to `1` on `U ∩ K`, then for any `x ∈ U` and any `u ≠ (μ (ρ x) x)⁻¹`, no
element `g ∈ G` with `g • x ∈ U ∩ K` can move `⟨x, u⟩` onto `{q | q.weight = 1}`. -/
theorem not_mem_section_weight_one_of_ne {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} {U K : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ)
    (hK : ∀ y ∈ U ∩ K, ρ y = 1)
    {x : M} (hx : x ∈ U) {u : ℝˣ} (hu : u ≠ (μ (ρ x) x)⁻¹)
    {g : G} (hgx : g • x ∈ U ∩ K) :
    (g • (⟨x, u⟩ : ExtendedManifold μ)).weight ≠ 1 := by
  intro hw
  have hg : g = ρ x := hρ.eq_of_eq_one hx hgx.1 (hK (g • x) hgx)
  simp only [twistedExtendedSMul_weight, hg] at hw
  exact hu (eq_inv_of_mul_eq_one_left hw)

end LiftMovingFrame

/-! ### 4. Theorem 5: Invariantized Multiplier -/

section InvariantizedMultiplier

/-- The unit-valued invariantized multiplier `x ↦ μ (ρ x) x`. -/
def invMultiplierUnit {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) (x : M) : ℝˣ :=
  μ (ρ x) x

/-- The real-valued invariantized multiplier `x ↦ (μ (ρ x) x : ℝ)`. -/
def invMultiplier {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) (x : M) : ℝ :=
  (μ (ρ x) x : ℝ)

theorem invMultiplierUnit_def {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) :
    invMultiplierUnit μ ρ = fun x ↦ μ (ρ x) x := by
  rfl

@[simp]
theorem invMultiplierUnit_apply {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) (x : M) :
    invMultiplierUnit μ ρ x = μ (ρ x) x := by
  rfl

theorem invMultiplier_def {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) :
    invMultiplier μ ρ = fun x ↦ (μ (ρ x) x : ℝ) := by
  rfl

@[simp]
theorem invMultiplier_apply {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) (x : M) :
    invMultiplier μ ρ x = (μ (ρ x) x : ℝ) := by
  rfl

theorem invMultiplierUnit_val {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) (x : M) :
    (invMultiplierUnit μ ρ x : ℝ) = invMultiplier μ ρ x := by
  rfl

theorem invMultiplier_ne_zero {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) (x : M) :
    invMultiplier μ ρ x ≠ 0 :=
  Units.ne_zero _

/-- Local weight-`-1` transformation of the unit-valued invariantized multiplier on a
moving-frame domain `U`. -/
theorem invMultiplierUnit_smul_on {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {g : G} {x : M}
    (hx : x ∈ U) (hgx : g • x ∈ U) :
    invMultiplierUnit μ ρ (g • x) = (μ g x)⁻¹ * invMultiplierUnit μ ρ x := by
  simp only [invMultiplierUnit_apply]
  rw [(MovingFrame.isRightMovingFrameOn_iff.mp hρ) g x hx hgx, hμ.map_mul_inv, mul_comm]

/-- Local weight-`-1` transformation law on a moving-frame domain `U`:
`invMultiplier μ ρ (g • x) = (μ g x : ℝ) ^ (-1 : ℤ) * invMultiplier μ ρ x`. -/
theorem invMultiplier_smul_on {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {g : G} {x : M}
    (hx : x ∈ U) (hgx : g • x ∈ U) :
    invMultiplier μ ρ (g • x) = (μ g x : ℝ) ^ (-1 : ℤ) * invMultiplier μ ρ x := by
  have hu := congrArg Units.val (invMultiplierUnit_smul_on hμ hρ hx hgx)
  simpa [zpow_neg_one] using hu

/-- Global weight-`-1` invariance: for a global right moving frame `ρ`, `invMultiplier μ ρ` is
a relative invariant of weight `-1`. -/
theorem isWeightedRelativeInvariant_invMultiplier {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) :
    IsWeightedRelativeInvariant G μ (-1) (invMultiplier μ ρ) :=
  isWeightedRelativeInvariant_iff.mpr fun _ _ ↦
    invMultiplier_smul_on hμ (hρ.isRightMovingFrameOn Set.univ)
      (Set.mem_univ _) (Set.mem_univ _)

/-- Smoothness of `invMultiplier μ ρ` on `U` when `μ` and `ρ` are smooth. -/
theorem invMultiplier_contMDiffOn
    {E H F H' G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsSmoothMultiplier I J G M μ)
    {U : Set M} {ρ : M → G} (hρ : MovingFrame.IsSmoothRightMovingFrameOn I J U ρ) :
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (invMultiplier μ ρ) U :=
  (Units.contMDiff_val (𝕜 := ℝ) (R := ℝ)).comp_contMDiffOn
    (hμ.contMDiff.comp_contMDiffOn (hρ.contMDiffOn.prodMk contMDiffOn_id))

/-- Local idempotence for the unit-valued invariantized multiplier: repeated invariantization
equals `1`. -/
theorem invariantization_invMultiplierUnit_on {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {x : M}
    (hx : x ∈ U) (hnx : MovingFrame.orbitNormalize ρ x ∈ U) :
    MovingFrame.invariantization ρ (invMultiplierUnit μ ρ) x = 1 := by
  rw [MovingFrame.invariantization_apply, invMultiplierUnit_apply,
    ← MovingFrame.orbitNormalize_def, hρ.orbitNormalize_eq_one hx hnx, hμ.map_one]

/-- Local idempotence of invariantization: repeated invariantization of `invMultiplier μ ρ`
equals `1`. -/
theorem invariantization_invMultiplier_on {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {x : M}
    (hx : x ∈ U) (hnx : ρ x • x ∈ U) :
    MovingFrame.invariantization ρ (invMultiplier μ ρ) x = 1 := by
  rw [← MovingFrame.orbitNormalize_def] at hnx
  have hu := congrArg Units.val (invariantization_invMultiplierUnit_on hμ hρ hx hnx)
  simpa using hu

/-- Global idempotence for the unit-valued invariantized multiplier: for a global right moving
frame `ρ`, `MovingFrame.invariantization ρ (invMultiplierUnit μ ρ) = fun _ ↦ 1`. -/
theorem invariantization_invMultiplierUnit {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) :
    MovingFrame.invariantization ρ (invMultiplierUnit μ ρ) = fun _ ↦ 1 :=
  funext fun x ↦ invariantization_invMultiplierUnit_on hμ (hρ.isRightMovingFrameOn Set.univ)
    (Set.mem_univ x) (Set.mem_univ _)

/-- Global idempotence of the invariantized multiplier: for a global right moving frame `ρ`,
`MovingFrame.invariantization ρ (invMultiplier μ ρ) = fun _ ↦ 1`. -/
theorem invariantization_invMultiplier {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) :
    MovingFrame.invariantization ρ (invMultiplier μ ρ) = fun _ ↦ 1 :=
  funext fun x ↦ invariantization_invMultiplier_on hμ (hρ.isRightMovingFrameOn Set.univ)
    (Set.mem_univ x) (Set.mem_univ _)

end InvariantizedMultiplier

/-! ### 5. Theorem 6: Correspondence, Algebraicity/Transcendence, and Normal Form -/

section TheoremSix

/-- Lift of a function `A : M → ℝ` to a weight-`w` homogeneous function on `ExtendedManifold μ`,
given by `⟨x, u⟩ ↦ (u : ℝ) ^ (-w) * A x`. -/
noncomputable def liftWeighted {G M : Type*} {μ : G → M → ℝˣ} (w : ℤ) (A : M → ℝ)
    (p : ExtendedManifold μ) : ℝ :=
  (p.weight : ℝ) ^ (-w) * A p.proj

theorem liftWeighted_def {G M : Type*} {μ : G → M → ℝˣ} (w : ℤ) (A : M → ℝ) :
    liftWeighted (μ := μ) w A = fun p ↦ (p.weight : ℝ) ^ (-w) * A p.proj := by
  rfl

@[simp]
theorem liftWeighted_apply {G M : Type*} {μ : G → M → ℝˣ} (w : ℤ) (A : M → ℝ)
    (p : ExtendedManifold μ) :
    liftWeighted (μ := μ) w A p = (p.weight : ℝ) ^ (-w) * A p.proj := by
  rfl

/-- Evaluation of a function `F : ExtendedManifold μ → ℝ` along the unit slice `weight = 1`. -/
def evalAtOne {G M : Type*} {μ : G → M → ℝˣ} (F : ExtendedManifold μ → ℝ) (x : M) : ℝ :=
  F ⟨x, 1⟩

theorem evalAtOne_def {G M : Type*} {μ : G → M → ℝˣ} (F : ExtendedManifold μ → ℝ) :
    evalAtOne F = fun x ↦ F ⟨x, 1⟩ := by
  rfl

@[simp]
theorem evalAtOne_apply {G M : Type*} {μ : G → M → ℝˣ} (F : ExtendedManifold μ → ℝ) (x : M) :
    evalAtOne F x = F ⟨x, 1⟩ := by
  rfl

@[simp]
theorem evalAtOne_liftWeighted {G M : Type*} {μ : G → M → ℝˣ} (w : ℤ) (A : M → ℝ) :
    evalAtOne (liftWeighted (μ := μ) w A) = A := by
  funext x
  simp

/-- Local fixed-weight correspondence: `liftWeighted w A` is locally `G`-invariant on
`proj⁻¹(U)` if and only if `A` is locally a `μ`-relative invariant of weight `w` on `U`. -/
theorem liftWeighted_smul_iff_on {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} (U : Set M) (w : ℤ) (A : M → ℝ) :
    (∀ g : G, ∀ p ∈ ExtendedManifold.proj (μ := μ) ⁻¹' U,
        g • p ∈ ExtendedManifold.proj (μ := μ) ⁻¹' U →
          liftWeighted (μ := μ) w A (g • p) = liftWeighted (μ := μ) w A p) ↔
      (∀ g : G, ∀ x ∈ U, g • x ∈ U → A (g • x) = (μ g x : ℝ) ^ w * A x) := by
  constructor
  · intro hF g x hx hgx
    have hp : (⟨x, 1⟩ : ExtendedManifold μ) ∈ ExtendedManifold.proj ⁻¹' U := by
      simpa using hx
    have hgp : g • (⟨x, 1⟩ : ExtendedManifold μ) ∈ ExtendedManifold.proj ⁻¹' U := by
      simpa [proj_smul] using hgx
    have heq := hF g ⟨x, 1⟩ hp hgp
    simp only [liftWeighted_apply, twistedExtendedSMul_weight, one_mul, proj_smul,
      ExtendedManifold.proj_mk, Units.val_one, one_zpow] at heq
    have hne : (μ g x : ℝ) ≠ 0 := Units.ne_zero _
    calc
      A (g • x) = (μ g x : ℝ) ^ w * ((μ g x : ℝ) ^ (-w) * A (g • x)) := by
        rw [← mul_assoc, ← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]
      _ = (μ g x : ℝ) ^ w * A x := by rw [heq]
  · intro hA g p hp hgp
    have hgp' : g • p.proj ∈ U := by simpa [proj_smul, proj_eq_base] using hgp
    simp only [liftWeighted_apply, twistedExtendedSMul_weight, proj_smul, Units.val_mul]
    rw [hA g p.proj hp hgp', proj_eq_base, mul_zpow, mul_assoc,
      ← mul_assoc ((μ g p.base : ℝ) ^ (-w)), ← zpow_add₀ (Units.ne_zero _),
      neg_add_cancel, zpow_zero, one_mul]

/-- Global fixed-weight correspondence: `liftWeighted w A` is an absolute `G`-invariant on
`ExtendedManifold μ` if and only if `A` is a `μ`-relative invariant of weight `w`. -/
theorem isAbsoluteInvariant_liftWeighted_iff {G M : Type*} [SMul G M]
    {μ : G → M → ℝˣ} (w : ℤ) (A : M → ℝ) :
    IsAbsoluteInvariant G (liftWeighted (μ := μ) w A) ↔
      IsWeightedRelativeInvariant G μ w A := by
  have h := liftWeighted_smul_iff_on (μ := μ) Set.univ w A
  simp only [Set.preimage_univ, Set.mem_univ, forall_true_left] at h
  rw [isAbsoluteInvariant_iff, isWeightedRelativeInvariant_iff]
  exact h

/-- Sharp fixed-weight bijection: for each integer weight `w`, `liftWeighted w` and `evalAtOne`
form an explicit bijection between weight-`w` relative invariants on `M` and `G`-invariant
functions `F : M̂ → ℝ` satisfying the weight-`w` homogeneity law
`F ⟨x, u⟩ = (u : ℝ) ^ (-w) * F ⟨x, 1⟩`. -/
noncomputable def weightedRelativeInvariantEquiv (G : Type*) {M : Type*} [SMul G M]
    (μ : G → M → ℝˣ) (w : ℤ) :
    { A : M → ℝ // IsWeightedRelativeInvariant G μ w A } ≃
      { F : ExtendedManifold μ → ℝ //
        IsAbsoluteInvariant G F ∧
          ∀ (x : M) (u : ℝˣ), F ⟨x, u⟩ = (u : ℝ) ^ (-w) * F ⟨x, 1⟩ } where
  toFun A :=
    ⟨liftWeighted w A.1, (isAbsoluteInvariant_liftWeighted_iff w A.1).mpr A.2, fun x u ↦ by simp⟩
  invFun F :=
    ⟨evalAtOne F.1, isWeightedRelativeInvariant_iff.mpr fun g x ↦ by
      have hinv := (isAbsoluteInvariant_iff.mp F.2.1 g ⟨x, 1⟩).symm
      rw [twistedExtendedSMul_apply, one_mul, F.2.2 (g • x) (μ g x)] at hinv
      simp only [evalAtOne_apply]
      have hne : (μ g x : ℝ) ≠ 0 := Units.ne_zero _
      calc
        F.1 ⟨g • x, 1⟩ = (μ g x : ℝ) ^ w * ((μ g x : ℝ) ^ (-w) * F.1 ⟨g • x, 1⟩) := by
          rw [← mul_assoc, ← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]
        _ = (μ g x : ℝ) ^ w * F.1 ⟨x, 1⟩ := by rw [← hinv]⟩
  left_inv A := by
    ext x
    simp
  right_inv F := by
    ext p
    rcases p with ⟨x, u⟩
    simp [F.2.2 x u]

/-- The unit-valued invariantized weight coordinate `p ↦ p.weight * μ (ρ p.proj) p.proj` on
`ExtendedManifold μ`. -/
def invWeightCoordUnit {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G)
    (p : ExtendedManifold μ) : ℝˣ :=
  p.weight * invMultiplierUnit μ ρ p.proj

/-- The real-valued invariantized weight coordinate
`p ↦ (p.weight : ℝ) * invMultiplier μ ρ p.proj` on `ExtendedManifold μ`. -/
def invWeightCoord {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G)
    (p : ExtendedManifold μ) : ℝ :=
  (p.weight : ℝ) * invMultiplier μ ρ p.proj

theorem invWeightCoordUnit_def {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) :
    invWeightCoordUnit μ ρ = fun p ↦ p.weight * invMultiplierUnit μ ρ p.proj := by
  rfl

@[simp]
theorem invWeightCoordUnit_apply {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G)
    (p : ExtendedManifold μ) :
    invWeightCoordUnit μ ρ p = p.weight * invMultiplierUnit μ ρ p.proj := by
  rfl

theorem invWeightCoord_def {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) :
    invWeightCoord μ ρ = fun p ↦ (p.weight : ℝ) * invMultiplier μ ρ p.proj := by
  rfl

@[simp]
theorem invWeightCoord_apply {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G)
    (p : ExtendedManifold μ) :
    invWeightCoord μ ρ p = (p.weight : ℝ) * invMultiplier μ ρ p.proj := by
  rfl

theorem invWeightCoordUnit_val {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G)
    (p : ExtendedManifold μ) :
    (invWeightCoordUnit μ ρ p : ℝ) = invWeightCoord μ ρ p := by
  rfl

theorem invWeightCoord_mk_one {G M : Type*} (μ : G → M → ℝˣ) (ρ : M → G) (x : M) :
    invWeightCoord μ ρ ⟨x, 1⟩ = invMultiplier μ ρ x := by
  simp

/-- Locally on `proj⁻¹(U)`, `invWeightCoordUnit μ ρ` is `G`-invariant. -/
theorem invWeightCoordUnit_smul_on {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {g : G} {p : ExtendedManifold μ}
    (hx : p.proj ∈ U) (hgx : g • p.proj ∈ U) :
    invWeightCoordUnit μ ρ (g • p) = invWeightCoordUnit μ ρ p :=
  liftMovingFrame_gauge_preserved hμ hρ hx hgx

/-- Locally on `proj⁻¹(U)`, `invWeightCoord μ ρ` is `G`-invariant. -/
theorem invWeightCoord_smul_on {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {g : G} {p : ExtendedManifold μ}
    (hx : p.proj ∈ U) (hgx : g • p.proj ∈ U) :
    invWeightCoord μ ρ (g • p) = invWeightCoord μ ρ p :=
  congrArg Units.val (invWeightCoordUnit_smul_on hμ hρ hx hgx)

/-- Globally, `invWeightCoord μ ρ` is an absolute `G`-invariant on `ExtendedManifold μ`. -/
theorem isAbsoluteInvariant_invWeightCoord {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) :
    IsAbsoluteInvariant G (invWeightCoord μ ρ) :=
  isAbsoluteInvariant_iff.mpr fun _ _ ↦
    invWeightCoord_smul_on hμ (hρ.isRightMovingFrameOn Set.univ)
      (Set.mem_univ _) (Set.mem_univ _)

/-- Every `G`-invariant function `F : ExtendedManifold μ → α` factors through the normalized
base point `orbitNormalize ρ p.proj` and the invariantized weight coordinate
`invWeightCoordUnit μ ρ p`. -/
theorem extended_invariant_factors_through_orbitNormalize {G M α : Type*} [SMul G M]
    {μ : G → M → ℝˣ} (ρ : M → G) {F : ExtendedManifold μ → α}
    (hF : IsAbsoluteInvariant G F) (p : ExtendedManifold μ) :
    F p = F ⟨MovingFrame.orbitNormalize ρ p.proj, invWeightCoordUnit μ ρ p⟩ := by
  have hinv := (isAbsoluteInvariant_iff.mp hF (ρ p.proj) p).symm
  simpa [MovingFrame.orbitNormalize_def, invWeightCoordUnit_apply, invMultiplierUnit_apply,
    proj_eq_base] using hinv

/-- The subring of real-valued absolute `G`-invariants on `M`. -/
def absInvSubring (G M : Type*) [SMul G M] : Subring (M → ℝ) where
  carrier := { f : M → ℝ | IsAbsoluteInvariant G f }
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := isAbsoluteInvariant_const G 1
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isAbsoluteInvariant_const G 0
  neg_mem' hf := isAbsoluteInvariant_iff.mpr fun g x ↦ by
    simp only [Pi.neg_apply]
    rw [isAbsoluteInvariant_iff.mp hf g x]

@[simp]
theorem mem_absInvSubring {G M : Type*} [SMul G M] {f : M → ℝ} :
    f ∈ absInvSubring G M ↔ IsAbsoluteInvariant G f := by
  rfl

/-- Pullback ring homomorphism `(M → ℝ) →+* (ExtendedManifold μ → ℝ)` along `proj`. -/
def pullbackProjRingHom {G M : Type*} (μ : G → M → ℝˣ) :
    (M → ℝ) →+* (ExtendedManifold μ → ℝ) :=
  RingHom.pi fun p ↦ Pi.evalRingHom (fun _ : M ↦ ℝ) p.proj

@[simp]
theorem pullbackProjRingHom_apply {G M : Type*} (μ : G → M → ℝˣ) (f : M → ℝ)
    (p : ExtendedManifold μ) :
    pullbackProjRingHom μ f p = f p.proj := by
  rfl

/-- Evaluation of a polynomial over `absInvSubring G M` on `M` at `invMultiplier μ ρ`. -/
noncomputable def evalPolyAt {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (ρ : M → G) :
    Polynomial (absInvSubring G M) →+* (M → ℝ) :=
  Polynomial.eval₂RingHom (absInvSubring G M).subtype (invMultiplier μ ρ)

theorem evalPolyAt_eq_aeval {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (ρ : M → G)
    (P : Polynomial (absInvSubring G M)) :
    evalPolyAt μ ρ P = Polynomial.aeval (invMultiplier μ ρ) P := by
  rfl

/-- Evaluation of a polynomial over `absInvSubring G M` on `ExtendedManifold μ` at the
invariantized weight coordinate `invWeightCoord μ ρ`. -/
noncomputable def evalPolyOnExtended {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (ρ : M → G) :
    Polynomial (absInvSubring G M) →+* (ExtendedManifold μ → ℝ) :=
  Polynomial.eval₂RingHom ((pullbackProjRingHom μ).comp (absInvSubring G M).subtype)
    (invWeightCoord μ ρ)

theorem evalPolyOnExtended_coeff_sum {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (ρ : M → G)
    (P : Polynomial (absInvSubring G M)) (p : ExtendedManifold μ) :
    evalPolyOnExtended μ ρ P p =
      P.sum fun k c ↦ (c : M → ℝ) p.proj * (invWeightCoord μ ρ p) ^ k := by
  rw [evalPolyOnExtended, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum,
    Polynomial.sum_def, Polynomial.sum_def]
  simp

/-- Evaluating at `weight = 1` recovers polynomial evaluation at `invMultiplier μ ρ` on `M`. -/
@[simp]
theorem evalAtOne_evalPolyOnExtended {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (ρ : M → G)
    (P : Polynomial (absInvSubring G M)) :
    evalAtOne (evalPolyOnExtended μ ρ P) = evalPolyAt μ ρ P := by
  funext x
  rw [evalAtOne_apply, evalPolyOnExtended_coeff_sum, evalPolyAt, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  simp

/-- Every polynomial in `invWeightCoord μ ρ` over `absInvSubring G M` is a genuine absolute
`G`-invariant on `ExtendedManifold μ`. -/
theorem evalPolyOnExtended_isAbsoluteInvariant {G M : Type*} [Group G] [MulAction G M]
    {μ : G → M → ℝˣ} (hμ : IsMultiplier G M μ) {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (P : Polynomial (absInvSubring G M)) :
    IsAbsoluteInvariant G (evalPolyOnExtended μ ρ P) := by
  rw [isAbsoluteInvariant_iff]
  intro g p
  rw [evalPolyOnExtended_coeff_sum, evalPolyOnExtended_coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinv_c : ((P.coeff k : absInvSubring G M) : M → ℝ) (g • p.proj) =
      ((P.coeff k : absInvSubring G M) : M → ℝ) p.proj :=
    isAbsoluteInvariant_iff.mp (P.coeff k).2 g p.proj
  have hinv_w : invWeightCoord μ ρ (g • p) = invWeightCoord μ ρ p :=
    isAbsoluteInvariant_iff.mp (isAbsoluteInvariant_invWeightCoord hμ hρ) g p
  simp only [proj_smul, hinv_c, hinv_w]

/-- Unconditional injectivity on `ExtendedManifold μ`: evaluation of polynomials over
`absInvSubring G M` at `invWeightCoord μ ρ` on `ExtendedManifold μ` is always injective. -/
theorem evalPolyOnExtended_injective {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (ρ : M → G) :
    Function.Injective (evalPolyOnExtended μ ρ) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext k x
  let Q : Polynomial ℝ :=
    P.sum fun j c ↦ Polynomial.C (((c : M → ℝ) x) * (invMultiplier μ ρ x) ^ j) *
      Polynomial.X ^ j
  have hQ_roots : ∀ u : ℝˣ, Polynomial.eval (u : ℝ) Q = 0 := by
    intro u
    have hpx := congrFun hP ⟨x, u⟩
    rw [evalPolyOnExtended_coeff_sum, Polynomial.sum_def] at hpx
    simp only [Pi.zero_apply, ExtendedManifold.proj_mk, invWeightCoord_apply,
      invMultiplier_apply] at hpx
    dsimp only [Q]
    rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hpx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [invMultiplier_apply, mul_pow]
    ring
  have hQ_zero : Q = 0 := by
    by_contra hne
    have hinf : (Set.range (Units.val : ℝˣ → ℝ)).Infinite := by
      have hset : Set.range (Units.val : ℝˣ → ℝ) = Set.univ \ ({0} : Set ℝ) := by
        ext r
        exact ⟨fun ⟨u, hu⟩ ↦ ⟨Set.mem_univ _, hu ▸ u.ne_zero⟩,
          fun ⟨_, hr⟩ ↦ ⟨Units.mk0 r hr, rfl⟩⟩
      rw [hset]
      exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
    have hsub : Set.range (Units.val : ℝˣ → ℝ) ⊆ (Q.roots : Multiset ℝ).toFinset := by
      rintro r ⟨u, rfl⟩
      simp [Polynomial.mem_roots hne, hQ_roots u]
    exact hinf ((Finset.finite_toSet _).subset hsub)
  by_cases hk : P.coeff k = 0
  · simp [hk]
  · have hsupp : k ∈ P.support := Polynomial.mem_support_iff.mpr hk
    have hcoeff := congrArg (fun R : Polynomial ℝ ↦ R.coeff k) hQ_zero
    dsimp only [Q] at hcoeff
    rw [Polynomial.coeff_zero, Polynomial.sum_def, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single k] at hcoeff
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcoeff
      simpa using (mul_eq_zero.mp hcoeff).resolve_right
        (pow_ne_zero k (invMultiplier_ne_zero μ ρ x))
    · intro j _ hjk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk, mul_zero]
    · intro hk_not
      exact False.elim (hk_not hsupp)

/-- Sharp algebraic criterion for polynomial evaluation on `M`: evaluation of polynomials over
`absInvSubring G M` at `invMultiplier μ ρ` on `M` is injective if and only if
`invMultiplier μ ρ` is transcendental over `absInvSubring G M`. -/
theorem evalPolyAt_injective_iff {G M : Type*} [SMul G M] (μ : G → M → ℝˣ) (ρ : M → G) :
    Function.Injective (evalPolyAt μ ρ) ↔
      Transcendental (absInvSubring G M) (invMultiplier μ ρ) := by
  rw [injective_iff_map_eq_zero, transcendental_iff]
  rfl

/-- For the trivial multiplier `μ ≡ 1` on a nonempty manifold `M`, `invMultiplier μ ρ = 1` is
not transcendental over `absInvSubring G M`, so `evalPolyAt` fails to be injective. -/
theorem not_transcendental_invMultiplier_const_one {G M : Type*} [SMul G M] [Nonempty M]
    (ρ : M → G) :
    ¬ Transcendental (absInvSubring G M) (invMultiplier (fun _ _ ↦ (1 : ℝˣ)) ρ) := by
  rw [transcendental_iff]
  push Not
  refine ⟨Polynomial.X - 1, ?_, ?_⟩
  · simp only [map_sub, map_one, Polynomial.aeval_X]
    have h1 : invMultiplier (fun (_ : G) (_ : M) ↦ (1 : ℝˣ)) ρ = 1 := by rfl
    rw [h1, sub_self]
  · intro h0
    have hc := congrArg (fun P : Polynomial (absInvSubring G M) ↦ P.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_one,
      Polynomial.coeff_zero] at hc
    have hval := congrFun (congrArg Subtype.val hc) (Classical.arbitrary M)
    norm_num at hval

/-- Local canonical decomposition: locally on `U`, every weight-`w` relative invariant `A`
decomposes as `(invMultiplier μ ρ x) ^ (-w) * MovingFrame.invariantization ρ A x`, where
`MovingFrame.invariantization ρ A` is locally `G`-invariant on `U`. -/
theorem weightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    {G M : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {w : ℤ} {A : M → ℝ}
    (hA : ∀ g : G, ∀ x ∈ U, g • x ∈ U → A (g • x) = (μ g x : ℝ) ^ w * A x)
    {x : M} (hx : x ∈ U) (hnx : ρ x • x ∈ U) :
    A x = (invMultiplier μ ρ x) ^ (-w) * MovingFrame.invariantization ρ A x ∧
      (∀ g : G, ∀ y ∈ U, g • y ∈ U →
        MovingFrame.invariantization ρ A (g • y) = MovingFrame.invariantization ρ A y) := by
  refine ⟨?_, fun g y hy hgy ↦ hρ.invariantization_smul A hy hgy⟩
  have hinv : MovingFrame.invariantization ρ A x = (invMultiplier μ ρ x) ^ w * A x := by
    rw [MovingFrame.invariantization_apply, invMultiplier_apply]
    exact hA (ρ x) x hx hnx
  have hne : invMultiplier μ ρ x ≠ 0 := invMultiplier_ne_zero μ ρ x
  rw [hinv, ← mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, one_mul]

/-- Global canonical decomposition: every weight-`w` relative invariant `A` equals
`(invMultiplier μ ρ x) ^ (-w) * MovingFrame.invariantization ρ A x`, where
`MovingFrame.invariantization ρ A` is an absolute `G`-invariant. -/
theorem weightedRelativeInvariant_eq_invMultiplier_mul_invariantization
    {G M : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) {w : ℤ} {A : M → ℝ}
    (hA : IsWeightedRelativeInvariant G μ w A) (x : M) :
    A x = (invMultiplier μ ρ x) ^ (-w) * MovingFrame.invariantization ρ A x ∧
      IsAbsoluteInvariant G (MovingFrame.invariantization ρ A) := by
  have h := weightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    (hρ.isRightMovingFrameOn Set.univ)
    (fun g y _ _ ↦ isWeightedRelativeInvariant_iff.mp hA g y)
    (Set.mem_univ x) (Set.mem_univ _)
  exact ⟨h.1, isAbsoluteInvariant_iff.mpr fun g y ↦ h.2 g y (Set.mem_univ y) (Set.mem_univ _)⟩

/-- Local generator factorization: if `I : M → α` generates all local `G`-invariants on `U`
(in the sense that every locally `G`-invariant function on `U` agrees on `U` with `Φ ∘ I`), then
every local weight-`w` relative invariant `A` has the normal form
`A x = (invMultiplier μ ρ x) ^ (-w) * Φ (I x)` on `{x ∈ U | ρ x • x ∈ U}`. -/
theorem weightedRelativeInvariant_factors_through_on
    {G M α : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) (I : M → α)
    (hI : ∀ B : M → ℝ, (∀ g : G, ∀ x ∈ U, g • x ∈ U → B (g • x) = B x) →
      ∃ Φ : α → ℝ, ∀ x ∈ U, B x = Φ (I x))
    {w : ℤ} {A : M → ℝ}
    (hA : ∀ g : G, ∀ x ∈ U, g • x ∈ U → A (g • x) = (μ g x : ℝ) ^ w * A x) :
    ∃ Φ : α → ℝ, ∀ x ∈ U, ρ x • x ∈ U →
      A x = (invMultiplier μ ρ x) ^ (-w) * Φ (I x) := by
  obtain ⟨Φ, hΦ⟩ := hI (MovingFrame.invariantization ρ A)
    (fun g y hy hgy ↦ hρ.invariantization_smul A hy hgy)
  refine ⟨Φ, fun x hx hnx ↦ ?_⟩
  rw [← hΦ x hx]
  exact (weightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    hρ hA hx hnx).1

/-- Global generator factorization: if `I : M → α` generates all absolute `G`-invariants on `M`,
then every weight-`w` relative invariant `A` has the exact normal form
`A x = (invMultiplier μ ρ x) ^ (-w) * Φ (I x)`. -/
theorem weightedRelativeInvariant_factors_through
    {G M α : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (I : M → α)
    (hI : ∀ B : M → ℝ, IsAbsoluteInvariant G B → ∃ Φ : α → ℝ, B = Φ ∘ I)
    {w : ℤ} {A : M → ℝ} (hA : IsWeightedRelativeInvariant G μ w A) :
    ∃ Φ : α → ℝ, ∀ x : M, A x = (invMultiplier μ ρ x) ^ (-w) * Φ (I x) := by
  obtain ⟨Φ, hΦ⟩ := hI (MovingFrame.invariantization ρ A)
    (isAbsoluteInvariant_iff.mpr fun g y ↦ hρ.invariantization_smul A g y)
  refine ⟨Φ, fun x ↦ ?_⟩
  have hBx : MovingFrame.invariantization ρ A x = Φ (I x) := congrFun hΦ x
  rw [← hBx]
  exact (weightedRelativeInvariant_eq_invMultiplier_mul_invariantization hρ hA x).1

/-- Local canonical decomposition for rational weights `w : ℚ` when `μ` is positive on `U`:
every local `w`-weighted relative invariant decomposes as
`(invMultiplier μ ρ x) ^ (-w : ℝ) * MovingFrame.invariantization ρ A x`, where
`MovingFrame.invariantization ρ A` is locally `G`-invariant on `U`. -/
theorem posRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    {G M : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ)
    (hμ : ∀ g : G, ∀ y ∈ U, g • y ∈ U → 0 < (μ g y : ℝ))
    {w : ℚ} {A : M → ℝ}
    (hA : ∀ g : G, ∀ x ∈ U, g • x ∈ U → A (g • x) = (μ g x : ℝ) ^ (w : ℝ) * A x)
    {x : M} (hx : x ∈ U) (hnx : ρ x • x ∈ U) :
    A x = (invMultiplier μ ρ x) ^ ((-w : ℚ) : ℝ) * MovingFrame.invariantization ρ A x ∧
      (∀ g : G, ∀ y ∈ U, g • y ∈ U →
        MovingFrame.invariantization ρ A (g • y) = MovingFrame.invariantization ρ A y) := by
  refine ⟨?_, fun g y hy hgy ↦ hρ.invariantization_smul A hy hgy⟩
  have hinv : MovingFrame.invariantization ρ A x =
      (invMultiplier μ ρ x) ^ (w : ℝ) * A x := by
    rw [MovingFrame.invariantization_apply, invMultiplier_apply]
    exact hA (ρ x) x hx hnx
  have hpos : 0 < invMultiplier μ ρ x := by
    rw [invMultiplier_apply]
    exact hμ (ρ x) x hx hnx
  rw [hinv, ← mul_assoc, ← Real.rpow_add hpos,
    show ((-w : ℚ) : ℝ) + (w : ℝ) = 0 by push_cast; ring, Real.rpow_zero, one_mul]

/-- Global canonical decomposition for rational weights `w : ℚ` when `μ` is positive:
every `IsPosRatWeightedRelativeInvariant G μ w A` decomposes as
`(invMultiplier μ ρ x) ^ (-w : ℝ) * MovingFrame.invariantization ρ A x`. -/
theorem posRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization
    {G M : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ)
    (hμ : ∀ g : G, ∀ y : M, 0 < (μ g y : ℝ))
    {w : ℚ} {A : M → ℝ} (hA : IsPosRatWeightedRelativeInvariant G μ w A) (x : M) :
    A x = (invMultiplier μ ρ x) ^ ((-w : ℚ) : ℝ) * MovingFrame.invariantization ρ A x ∧
      IsAbsoluteInvariant G (MovingFrame.invariantization ρ A) := by
  have h := posRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    (hρ.isRightMovingFrameOn Set.univ)
    (fun g y _ _ ↦ hμ g y)
    (fun g y _ _ ↦ isPosRatWeightedRelativeInvariant_iff.mp hA g y)
    (Set.mem_univ x) (Set.mem_univ _)
  exact ⟨h.1, isAbsoluteInvariant_iff.mpr fun g y ↦ h.2 g y (Set.mem_univ y) (Set.mem_univ _)⟩

/-- Local generator factorization for rational weights `w : ℚ` when `μ` is positive on `U`:
every local `w`-weighted relative invariant factors as
`(invMultiplier μ ρ x) ^ (-w : ℝ) * Φ (I x)`. -/
theorem posRatWeightedRelativeInvariant_factors_through_on
    {G M α : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) (I : M → α)
    (hI : ∀ B : M → ℝ, (∀ g : G, ∀ x ∈ U, g • x ∈ U → B (g • x) = B x) →
      ∃ Φ : α → ℝ, ∀ x ∈ U, B x = Φ (I x))
    (hμ : ∀ g : G, ∀ y ∈ U, g • y ∈ U → 0 < (μ g y : ℝ))
    {w : ℚ} {A : M → ℝ}
    (hA : ∀ g : G, ∀ x ∈ U, g • x ∈ U → A (g • x) = (μ g x : ℝ) ^ (w : ℝ) * A x) :
    ∃ Φ : α → ℝ, ∀ x ∈ U, ρ x • x ∈ U →
      A x = (invMultiplier μ ρ x) ^ ((-w : ℚ) : ℝ) * Φ (I x) := by
  obtain ⟨Φ, hΦ⟩ := hI (MovingFrame.invariantization ρ A)
    (fun g y hy hgy ↦ hρ.invariantization_smul A hy hgy)
  refine ⟨Φ, fun x hx hnx ↦ ?_⟩
  rw [← hΦ x hx]
  exact (posRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    hρ hμ hA hx hnx).1

/-- Global generator factorization for rational weights `w : ℚ` when `μ` is positive:
if `I : M → α` generates all absolute `G`-invariants on `M`, then every
`IsPosRatWeightedRelativeInvariant G μ w A` has the form
`A x = (invMultiplier μ ρ x) ^ (-w : ℝ) * Φ (I x)`. -/
theorem posRatWeightedRelativeInvariant_factors_through
    {G M α : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (I : M → α)
    (hI : ∀ B : M → ℝ, IsAbsoluteInvariant G B → ∃ Φ : α → ℝ, B = Φ ∘ I)
    (hμ : ∀ g : G, ∀ y : M, 0 < (μ g y : ℝ))
    {w : ℚ} {A : M → ℝ} (hA : IsPosRatWeightedRelativeInvariant G μ w A) :
    ∃ Φ : α → ℝ, ∀ x : M, A x = (invMultiplier μ ρ x) ^ ((-w : ℚ) : ℝ) * Φ (I x) := by
  obtain ⟨Φ, hΦ⟩ := hI (MovingFrame.invariantization ρ A)
    (isAbsoluteInvariant_iff.mpr fun g y ↦ hρ.invariantization_smul A g y)
  refine ⟨Φ, fun x ↦ ?_⟩
  have hBx : MovingFrame.invariantization ρ A x = Φ (I x) := congrFun hΦ x
  rw [← hBx]
  exact (posRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization
    hρ hμ hA x).1

/-- Local canonical decomposition for algebraic rational weights `p / q` (`p : ℤ`, `q : ℕ`),
valid for arbitrary signed multipliers `μ`: `A x ^ q = invMultiplier μ ρ x ^ (-p) * B x ^ q`
where `B = MovingFrame.invariantization ρ A` is locally `G`-invariant on `U`. -/
theorem algRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    {G M : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) {p : ℤ} {q : ℕ} {A : M → ℝ}
    (hA : ∀ g : G, ∀ x ∈ U, g • x ∈ U → A (g • x) ^ q = (μ g x : ℝ) ^ p * A x ^ q)
    {x : M} (hx : x ∈ U) (hnx : ρ x • x ∈ U) :
    A x ^ q = (invMultiplier μ ρ x) ^ (-p) * (MovingFrame.invariantization ρ A x) ^ q ∧
      (∀ g : G, ∀ y ∈ U, g • y ∈ U →
        MovingFrame.invariantization ρ A (g • y) = MovingFrame.invariantization ρ A y) := by
  refine ⟨?_, fun g y hy hgy ↦ hρ.invariantization_smul A hy hgy⟩
  have hinv : (MovingFrame.invariantization ρ A x) ^ q =
      (invMultiplier μ ρ x) ^ p * A x ^ q := by
    rw [MovingFrame.invariantization_apply, invMultiplier_apply]
    exact hA (ρ x) x hx hnx
  have hne : invMultiplier μ ρ x ≠ 0 := invMultiplier_ne_zero μ ρ x
  rw [hinv, ← mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, one_mul]

/-- Global canonical decomposition for algebraic rational weights `p / q` (`p : ℤ`, `q : ℕ`),
valid for arbitrary signed multipliers `μ`. -/
theorem algRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization
    {G M : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) {p : ℤ} {q : ℕ} {A : M → ℝ}
    (hA : IsAlgRatWeightedRelativeInvariant G μ p q A) (x : M) :
    A x ^ q = (invMultiplier μ ρ x) ^ (-p) * (MovingFrame.invariantization ρ A x) ^ q ∧
      IsAbsoluteInvariant G (MovingFrame.invariantization ρ A) := by
  have h := algRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    (hρ.isRightMovingFrameOn Set.univ)
    (fun g y _ _ ↦ isAlgRatWeightedRelativeInvariant_iff.mp hA g y)
    (Set.mem_univ x) (Set.mem_univ _)
  exact ⟨h.1, isAbsoluteInvariant_iff.mpr fun g y ↦ h.2 g y (Set.mem_univ y) (Set.mem_univ _)⟩

/-- Local generator factorization for algebraic rational weights `p / q` (`p : ℤ`, `q : ℕ`):
for any complete system `I : M → α` of local `G`-invariants on `U`,
`A x ^ q = (invMultiplier μ ρ x) ^ (-p) * (Φ (I x)) ^ q` on `{x ∈ U | ρ x • x ∈ U}`. -/
theorem algRatWeightedRelativeInvariant_factors_through_on
    {G M α : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {U : Set M} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrameOn G U ρ) (I : M → α)
    (hI : ∀ B : M → ℝ, (∀ g : G, ∀ x ∈ U, g • x ∈ U → B (g • x) = B x) →
      ∃ Φ : α → ℝ, ∀ x ∈ U, B x = Φ (I x))
    {p : ℤ} {q : ℕ} {A : M → ℝ}
    (hA : ∀ g : G, ∀ x ∈ U, g • x ∈ U → A (g • x) ^ q = (μ g x : ℝ) ^ p * A x ^ q) :
    ∃ Φ : α → ℝ, ∀ x ∈ U, ρ x • x ∈ U →
      A x ^ q = (invMultiplier μ ρ x) ^ (-p) * (Φ (I x)) ^ q := by
  obtain ⟨Φ, hΦ⟩ := hI (MovingFrame.invariantization ρ A)
    (fun g y hy hgy ↦ hρ.invariantization_smul A hy hgy)
  refine ⟨Φ, fun x hx hnx ↦ ?_⟩
  rw [← hΦ x hx]
  exact (algRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization_on
    hρ hA hx hnx).1

/-- Global generator factorization for algebraic rational weights `p / q` (`p : ℤ`, `q : ℕ`),
valid for arbitrary signed multipliers `μ`. -/
theorem algRatWeightedRelativeInvariant_factors_through
    {G M α : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (I : M → α)
    (hI : ∀ B : M → ℝ, IsAbsoluteInvariant G B → ∃ Φ : α → ℝ, B = Φ ∘ I)
    {p : ℤ} {q : ℕ} {A : M → ℝ} (hA : IsAlgRatWeightedRelativeInvariant G μ p q A) :
    ∃ Φ : α → ℝ, ∀ x : M, A x ^ q = (invMultiplier μ ρ x) ^ (-p) * (Φ (I x)) ^ q := by
  obtain ⟨Φ, hΦ⟩ := hI (MovingFrame.invariantization ρ A)
    (isAbsoluteInvariant_iff.mpr fun g y ↦ hρ.invariantization_smul A g y)
  refine ⟨Φ, fun x ↦ ?_⟩
  have hBx : MovingFrame.invariantization ρ A x = Φ (I x) := congrFun hΦ x
  rw [← hBx]
  exact (algRatWeightedRelativeInvariant_eq_invMultiplier_mul_invariantization
    hρ hA x).1

/-- Under positivity of `μ` and `A` with `q ≠ 0`, an algebraic rational-weight invariant factors
directly in real-power normal form with rational weight `p / q`. -/
theorem algRatWeightedRelativeInvariant_factors_through_of_pos
    {G M α : Type*} [Group G] [MulAction G M] {μ : G → M → ℝˣ} {ρ : M → G}
    (hρ : MovingFrame.IsRightMovingFrame G ρ) (I : M → α)
    (hI : ∀ B : M → ℝ, IsAbsoluteInvariant G B → ∃ Φ : α → ℝ, B = Φ ∘ I)
    {p : ℤ} {q : ℕ} (hq : q ≠ 0) (hμ : ∀ g : G, ∀ y : M, 0 < (μ g y : ℝ))
    {A : M → ℝ} (hApos : ∀ x : M, 0 < A x) (hA : IsAlgRatWeightedRelativeInvariant G μ p q A) :
    ∃ Φ : α → ℝ, ∀ x : M,
      A x = (invMultiplier μ ρ x) ^ ((-((p : ℚ) / (q : ℚ)) : ℚ) : ℝ) * Φ (I x) :=
  posRatWeightedRelativeInvariant_factors_through hρ I hI hμ
    ((isPosRatWeightedRelativeInvariant_iff_isAlgRatWeightedRelativeInvariant
      hq hμ hApos).mpr hA)

end TheoremSix

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- **Nontrivial witness (`G = ℝˣ` acting on `M = ℝˣ` with multiplier `μ g x = g`)**:
1. `μ` is a `C^∞` multiplier;
2. `ρ x = x⁻¹` is a global smooth right moving frame lifting to `ExtendedManifold μ`;
3. `invMultiplier μ ρ x = (x : ℝ)⁻¹` is a weight `-1` relative invariant transcendental over
   `absInvSubring ℝˣ ℝˣ`, so `evalPolyAt` is injective;
4. for the trivial multiplier `μ₁ ≡ 1`, `evalPolyAt` is not injective. -/
theorem witness_units_real_twisted_extended :
    let μ : ℝˣ → ℝˣ → ℝˣ := fun g _ ↦ g
    let ρ : ℝˣ → ℝˣ := fun x ↦ x⁻¹
    IsSmoothMultiplier 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝˣ ℝˣ μ ∧
      MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ ρ ∧
      IsWeightedRelativeInvariant ℝˣ μ (-1) (invMultiplier μ ρ) ∧
      Function.Injective (evalPolyAt μ ρ) ∧
      ¬ Function.Injective (evalPolyAt (fun _ _ : ℝˣ ↦ (1 : ℝˣ)) ρ) := by
  intro μ ρ
  have hμ_alg : IsMultiplier ℝˣ ℝˣ μ := isMultiplier_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hμ_smooth : IsSmoothMultiplier 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝˣ ℝˣ μ :=
    isSmoothMultiplier_iff.mpr ⟨hμ_alg, contMDiff_fst⟩
  have hρ_rf : MovingFrame.IsRightMovingFrame ℝˣ ρ :=
    MovingFrame.isRightMovingFrame_iff.mpr fun g x ↦ by simp [ρ]
  have hρ_smooth : MovingFrame.IsSmoothRightMovingFrameOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Set.univ ρ :=
    MovingFrame.isSmoothRightMovingFrameOn_iff.mpr
      ⟨isOpen_univ, (contMDiff_inv (I := 𝓘(ℝ, ℝ)) (n := ∞) (G := ℝˣ)).contMDiffOn,
        hρ_rf.isRightMovingFrameOn Set.univ⟩
  have hinv_wt : IsWeightedRelativeInvariant ℝˣ μ (-1) (invMultiplier μ ρ) :=
    isWeightedRelativeInvariant_invMultiplier hμ_alg hρ_rf
  have hinj : Function.Injective (evalPolyAt μ ρ) := by
    rw [evalPolyAt_injective_iff, transcendental_iff]
    intro P hP
    ext k x
    have hconst : ∀ c : absInvSubring ℝˣ ℝˣ, ∀ y : ℝˣ, (c : ℝˣ → ℝ) y = (c : ℝˣ → ℝ) 1 := by
      intro c y
      simpa using isAbsoluteInvariant_iff.mp c.2 y 1
    let Q : Polynomial ℝ :=
      P.sum fun j c ↦ Polynomial.C ((c : ℝˣ → ℝ) 1) * Polynomial.X ^ j
    have hQ_roots : ∀ u : ℝˣ, Polynomial.eval (u : ℝ) Q = 0 := by
      intro u
      have hu := congrFun hP u⁻¹
      rw [← evalPolyAt_eq_aeval, evalPolyAt, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hu
      dsimp only [Q]
      rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      simpa [invMultiplier_apply, μ, ρ, hconst] using hu
    have hQ_zero : Q = 0 := by
      by_contra hne
      have hinf : (Set.range (Units.val : ℝˣ → ℝ)).Infinite := by
        have hset : Set.range (Units.val : ℝˣ → ℝ) = Set.univ \ ({0} : Set ℝ) := by
          ext r
          exact ⟨fun ⟨u, hu⟩ ↦ ⟨Set.mem_univ _, hu ▸ u.ne_zero⟩,
            fun ⟨_, hr⟩ ↦ ⟨Units.mk0 r hr, rfl⟩⟩
        rw [hset]
        exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
      have hsub : Set.range (Units.val : ℝˣ → ℝ) ⊆ (Q.roots : Multiset ℝ).toFinset := by
        rintro r ⟨u, rfl⟩
        simp [Polynomial.mem_roots hne, hQ_roots u]
      exact hinf ((Finset.finite_toSet _).subset hsub)
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · have hsupp : k ∈ P.support := Polynomial.mem_support_iff.mpr hk
      have hcoeff := congrArg (fun R : Polynomial ℝ ↦ R.coeff k) hQ_zero
      dsimp only [Q] at hcoeff
      rw [Polynomial.coeff_zero, Polynomial.sum_def, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single k] at hcoeff
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcoeff
        rw [hconst (P.coeff k) x]
        simpa using hcoeff
      · intro j _ hjk
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk, mul_zero]
      · intro hk_not
        exact False.elim (hk_not hsupp)
  have hninj : ¬ Function.Injective (evalPolyAt (fun _ _ : ℝˣ ↦ (1 : ℝˣ)) ρ) := by
    rw [evalPolyAt_injective_iff]
    exact not_transcendental_invMultiplier_const_one ρ
  exact ⟨hμ_smooth, hρ_smooth, hinv_wt, hinj, hninj⟩

end Witnesses

end Papers.arxiv_2601_06660
