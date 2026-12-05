module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "First-order approximations of
   multifunctions defined implicitly by "split" feasibility problems with applications to
   optimization", arXiv:2608.28319, https://arxiv.org/abs/2608.28319. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28319.SplitFeasibility
public import PaperLib.Optimization.VariationalAnalysis.InteriorDisplacementCone
public import PaperLib.Optimization.VariationalAnalysis.RobinsonUrsescu
public import PaperLib.Optimization.VariationalAnalysis.AubinPrimalCriterion
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# First-Order Approximations and Aubin Property of Split Feasibility Solution Maps

Formalization of Section 3 of Amos Uderzo's paper *"First-order approximations of multifunctions
defined implicitly by 'split' feasibility problems with applications to optimization"*
(`arXiv:2608.28319`):

1. Sublinearity of support functions and concavity / positive homogeneity of
   `u ↦ σ(x^*, F(u))` for convex multifunctions (`Remark 2.1`).
2. Graph closedness, convexity, and graphical derivative chain rule for `(A⁻¹ ∘ Q)(p) = A⁻¹(Q(p))`
   under surjectivity (`Lemma 2.3`).
3. Value-wise Bouligand tangent cone formula for `S(p̄)` under Robinson's qualification condition
   (`Proposition 3.1`).
4. Exact graphical derivative representation and protodifferentiability of `S` in the convex
   parameter-independent operator setting (`Theorem 3.2` and `Remark 3.3`).
5. General outer approximation of `D_T S(p̄ | x̄)(u)` under Fréchet differentiability
   (`Theorem 3.4`) and its Bouligand-derivative generalization (`Remark 3.5`), together with the
   1-dimensional exactness-failure example (`Example 3.6`).
6. Two inner approximations of `D_T S(p̄ | x̄)(u)` via interior displacement graphical derivatives
   under the dual regularity condition (`Theorem 3.7`) and their closure refinements
   (`Remark 3.8`).
7. Persistence of `DRC` near `(p̄, x̄)` and the data-derivative sufficient criterion for the
   Aubin property of `S` (`Corollary 3.9`).

All declarations are proved constructively or classically under standard Lean axioms.
-/

namespace Papers.arxiv_2608_28319

open Asymptotics Filter Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise

public section

/-! ### 1. Support Functions of Convex Sets and Multifunctions -/

/-- Sublinearity of the support function `x* ↦ σ(x*, Ω)` on a real seminormed space: positive
homogeneity for `c > 0` and convexity of its real epigraph. -/
theorem supportFun_sublinear {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) :
    (∀ {c : ℝ}, 0 < c → ∀ xStar : StrongDual ℝ E,
      supportFun (evalPairing E) Ω (c • xStar) =
        (c : EReal) * supportFun (evalPairing E) Ω xStar) ∧
      Convex ℝ {p : StrongDual ℝ E × ℝ |
        supportFun (evalPairing E) Ω p.1 ≤ (p.2 : EReal)} :=
  ⟨fun hc xStar ↦ supportFun_smul_pos (evalPairing E) hc Ω xStar,
    convex_epigraph_supportFun (evalPairing E) Ω⟩

/-- If `F : P → Set X` has convex graph, then `u ↦ σ(x*, F(u))` is concave on `dom F`. -/
theorem concave_supportFun_setValued {P X : Type*}
    [AddCommMonoid P] [Module ℝ P]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {F : P → Set X} (hF : Convex ℝ (SetValuedMap.graph F))
    (xStar : StrongDual ℝ X)
    {u₁ u₂ : P} (hu₁ : u₁ ∈ SetValuedMap.dom F) (hu₂ : u₂ ∈ SetValuedMap.dom F)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : EReal) * supportFun (evalPairing X) (F u₁) xStar +
        (b : EReal) * supportFun (evalPairing X) (F u₂) xStar ≤
      supportFun (evalPairing X) (F (a • u₁ + b • u₂)) xStar := by
  rcases hu₁ with ⟨x₁₀, hx₁₀⟩
  rcases hu₂ with ⟨x₂₀, hx₂₀⟩
  have hcomb_mem : ∀ {x₁ x₂ : X}, x₁ ∈ F u₁ → x₂ ∈ F u₂ →
      a • x₁ + b • x₂ ∈ F (a • u₁ + b • u₂) := by
    intro x₁ x₂ hx₁ hx₂
    have h1 : (u₁, x₁) ∈ SetValuedMap.graph F := hx₁
    have h2 : (u₂, x₂) ∈ SetValuedMap.graph F := hx₂
    simpa [Prod.smul_mk, Prod.mk_add_mk] using hF h1 h2 ha hb hab
  have hpair_le : ∀ {x₁ x₂ : X}, x₁ ∈ F u₁ → x₂ ∈ F u₂ →
      ((a * xStar x₁ + b * xStar x₂ : ℝ) : EReal) ≤
        supportFun (evalPairing X) (F (a • u₁ + b • u₂)) xStar := by
    intro x₁ x₂ hx₁ hx₂
    have heq : evalPairing X (a • x₁ + b • x₂) xStar = a * xStar x₁ + b * xStar x₂ := by
      simp [evalPairing_apply, smul_eq_mul]
    rw [← heq]
    exact le_supportFun (evalPairing X) (hcomb_mem hx₁ hx₂) xStar
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [EReal.coe_zero, zero_mul, zero_add, EReal.coe_one, one_mul]
    refine (supportFun_le_iff (evalPairing X)).2 fun x₂ hx₂ ↦ ?_
    simpa using hpair_le hx₁₀ hx₂
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp only [EReal.coe_one, one_mul, EReal.coe_zero, zero_mul, add_zero]
      refine (supportFun_le_iff (evalPairing X)).2 fun x₁ hx₁ ↦ ?_
      simpa using hpair_le hx₁ hx₂₀
    · set s₁ := supportFun (evalPairing X) (F u₁) xStar
      set s₂ := supportFun (evalPairing X) (F u₂) xStar
      set s₃ := supportFun (evalPairing X) (F (a • u₁ + b • u₂)) xStar
      have hs₁_ne_bot : s₁ ≠ ⊥ := by
        intro hbot
        have hle : (evalPairing X x₁₀ xStar : EReal) ≤ ⊥ :=
          hbot ▸ le_supportFun (evalPairing X) hx₁₀ xStar
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
      have hs₂_ne_bot : s₂ ≠ ⊥ := by
        intro hbot
        have hle : (evalPairing X x₂₀ xStar : EReal) ≤ ⊥ :=
          hbot ▸ le_supportFun (evalPairing X) hx₂₀ xStar
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
      cases h3 : s₃ with
      | bot =>
        exfalso
        have hle := hpair_le hx₁₀ hx₂₀
        rw [h3] at hle
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
      | top => exact le_top
      | coe r₃ =>
        have hbound : ∀ x₁ ∈ F u₁, ∀ x₂ ∈ F u₂, a * xStar x₁ + b * xStar x₂ ≤ r₃ := by
          intro x₁ hx₁ x₂ hx₂
          have hle := hpair_le hx₁ hx₂
          rw [h3, EReal.coe_le_coe_iff] at hle
          exact hle
        have hs₁_le : s₁ ≤ (((r₃ - b * xStar x₂₀) / a : ℝ) : EReal) := by
          refine (supportFun_le_iff (evalPairing X)).2 fun x₁ hx₁ ↦ ?_
          rw [evalPairing_apply, EReal.coe_le_coe_iff, le_div_iff₀ ha_pos]
          linarith [hbound x₁ hx₁ x₂₀ hx₂₀]
        cases h1 : s₁ with
        | bot => exact absurd h1 hs₁_ne_bot
        | top =>
          rw [h1] at hs₁_le
          exact absurd hs₁_le (not_le_of_gt (EReal.coe_lt_top _))
        | coe r₁ =>
          have h1_le : ∀ x₂ ∈ F u₂, a * r₁ + b * xStar x₂ ≤ r₃ := by
            intro x₂ hx₂
            have hs₁_le' : s₁ ≤ (((r₃ - b * xStar x₂) / a : ℝ) : EReal) := by
              refine (supportFun_le_iff (evalPairing X)).2 fun x₁ hx₁ ↦ ?_
              rw [evalPairing_apply, EReal.coe_le_coe_iff, le_div_iff₀ ha_pos]
              linarith [hbound x₁ hx₁ x₂ hx₂]
            rw [h1, EReal.coe_le_coe_iff, le_div_iff₀ ha_pos] at hs₁_le'
            linarith
          have hs₂_le : s₂ ≤ (((r₃ - a * r₁) / b : ℝ) : EReal) := by
            refine (supportFun_le_iff (evalPairing X)).2 fun x₂ hx₂ ↦ ?_
            rw [evalPairing_apply, EReal.coe_le_coe_iff, le_div_iff₀ hb_pos]
            linarith [h1_le x₂ hx₂]
          cases h2 : s₂ with
          | bot => exact absurd h2 hs₂_ne_bot
          | top =>
            rw [h2] at hs₂_le
            exact absurd hs₂_le (not_le_of_gt (EReal.coe_lt_top _))
          | coe r₂ =>
            rw [h2, EReal.coe_le_coe_iff, le_div_iff₀ hb_pos] at hs₂_le
            rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith

/-- If `F : P → Set X` is positively homogeneous (`F (t • u) = t • F u` for `t > 0`), then so is
`u ↦ σ(x*, F(u))`. -/
theorem posHom_supportFun_setValued {P X : Type*}
    [AddCommMonoid P] [Module ℝ P]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {F : P → Set X}
    (hF_hom : ∀ {t : ℝ}, 0 < t → ∀ u : P, F (t • u) = t • F u)
    (xStar : StrongDual ℝ X) {t : ℝ} (ht : 0 < t) (u : P) :
    supportFun (evalPairing X) (F (t • u)) xStar =
      (t : EReal) * supportFun (evalPairing X) (F u) xStar := by
  rw [hF_hom ht u, ← supportFun_smul_pos (evalPairing X) ht (F u) xStar]
  refine le_antisymm ?_ ?_
  · refine (supportFun_le_iff (evalPairing X)).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have heq : evalPairing X (t • x) xStar = evalPairing X x (t • xStar) := by
      simp [evalPairing_apply, smul_eq_mul]
    rw [heq]
    exact le_supportFun (evalPairing X) hx (t • xStar)
  · refine (supportFun_le_iff (evalPairing X)).2 fun x hx ↦ ?_
    have heq : evalPairing X x (t • xStar) = evalPairing X (t • x) xStar := by
      simp [evalPairing_apply, smul_eq_mul]
    rw [heq]
    exact le_supportFun (evalPairing X) (Set.smul_mem_smul_set hx) xStar

/-! ### 2. Preimage Composition Calculus (`A⁻¹ ∘ Q`) -/

/-- Preimage composition `(A⁻¹ ∘ Q)(p) = A⁻¹(Q(p))` of a continuous linear operator `A` and a
set-valued map `Q : P → Set Y`. -/
@[expose] def preimageComp {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (Q : P → Set Y) (p : P) : Set X :=
  A ⁻¹' Q p

theorem preimageComp_def {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (Q : P → Set Y) (p : P) :
    preimageComp A Q p = A ⁻¹' Q p := rfl

@[simp, grind =]
theorem mem_preimageComp_iff {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X →L[ℝ] Y} {Q : P → Set Y} {p : P} {x : X} :
    x ∈ preimageComp A Q p ↔ A x ∈ Q p := Iff.rfl

private def prodLiftCLM {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) : P × X →L[ℝ] P × Y :=
  (ContinuousLinearMap.fst ℝ P X).prod (A.comp (ContinuousLinearMap.snd ℝ P X))

private theorem graph_preimageComp_eq_preimage {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (Q : P → Set Y) :
    SetValuedMap.graph (preimageComp A Q) = prodLiftCLM A ⁻¹' SetValuedMap.graph Q := by
  ext ⟨p, x⟩
  rfl

/-- If `graph Q` is closed, then `graph (A⁻¹ ∘ Q)` is closed. -/
theorem isClosed_graph_preimageComp {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {Q : P → Set Y} (hQ_closed : IsClosed (SetValuedMap.graph Q)) :
    IsClosed (SetValuedMap.graph (preimageComp A Q)) := by
  rw [graph_preimageComp_eq_preimage]
  exact hQ_closed.preimage (prodLiftCLM A).continuous

/-- If `graph Q` is convex, then `graph (A⁻¹ ∘ Q)` is convex. -/
theorem convex_graph_preimageComp {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {Q : P → Set Y} (hQ_conv : Convex ℝ (SetValuedMap.graph Q)) :
    Convex ℝ (SetValuedMap.graph (preimageComp A Q)) := by
  rw [graph_preimageComp_eq_preimage]
  exact hQ_conv.linear_preimage (prodLiftCLM A).toLinearMap

/-- Graphical derivative chain rule for `A⁻¹ ∘ Q`: when `Q` has closed convex graph in real
Banach spaces and `A` is surjective with `A x₀ = y₀`,
`D(A⁻¹ ∘ Q)(p₀ | x₀)(u) = A⁻¹(DQ(p₀ | y₀)(u))`. -/
theorem graphicalDeriv_preimageComp_eq {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {Q : P → Set Y}
    (hQ_closed : IsClosed (SetValuedMap.graph Q))
    (hQ_conv : Convex ℝ (SetValuedMap.graph Q))
    {p₀ : P} {x₀ : X} {y₀ : Y}
    (hgraph : (p₀, y₀) ∈ SetValuedMap.graph Q)
    (hA_surj : Function.Surjective A) (hAx₀ : A x₀ = y₀) (u : P) :
    graphicalDeriv (preimageComp A Q) p₀ x₀ u = A ⁻¹' graphicalDeriv Q p₀ y₀ u := by
  let 𝒜 : P × X →L[ℝ] P × Y := prodLiftCLM A
  have h𝒜_surj : Function.Surjective 𝒜 := by
    rintro ⟨p, y⟩
    rcases hA_surj y with ⟨x, rfl⟩
    exact ⟨(p, x), rfl⟩
  have hqual : (0 : P × Y) ∈ interior (Set.range 𝒜 - SetValuedMap.graph Q) := by
    have huniv : Set.range 𝒜 - SetValuedMap.graph Q = Set.univ := by
      rw [h𝒜_surj.range_eq]
      exact Set.eq_univ_of_forall fun z ↦
        Set.mem_sub.mpr ⟨z + (p₀, y₀), Set.mem_univ _, (p₀, y₀), hgraph,
          add_sub_cancel_right z (p₀, y₀)⟩
    rw [huniv, interior_univ]
    exact Set.mem_univ 0
  have h𝒜₀ : 𝒜 (p₀, x₀) ∈ SetValuedMap.graph Q := by
    change (p₀, A x₀) ∈ SetValuedMap.graph Q
    rwa [hAx₀]
  have htan := posTangentConeAt_preimage_eq_of_robinson 𝒜 hQ_closed hQ_conv h𝒜₀ hqual
  rw [← graph_preimageComp_eq_preimage A Q] at htan
  ext v
  simp only [mem_graphicalDeriv_iff, Set.mem_preimage]
  rw [htan, Set.mem_preimage]
  change (u, A v) ∈ posTangentConeAt (SetValuedMap.graph Q) (p₀, A x₀) ↔
    (u, A v) ∈ posTangentConeAt (SetValuedMap.graph Q) (p₀, y₀)
  rw [hAx₀]

/-! ### 3. Value-Wise Tangential Approximation -/

/-- Value-wise Bouligand tangent cone formula for `S(p̄)` under Robinson's qualification
condition `0 ∈ interior (A(p̄, ·)(C(p̄)) - Q(p̄))`. -/
theorem posTangentConeAt_solutionMap_eq {P X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hqual : (0 : Y) ∈ interior (A pBar '' C pBar - Q pBar)) :
    posTangentConeAt (solutionMap A C Q pBar) xBar =
      posTangentConeAt (C pBar) xBar ∩
        (A pBar) ⁻¹' posTangentConeAt (Q pBar) (A pBar xBar) := by
  have hpre_closed : IsClosed ((A pBar) ⁻¹' Q pBar) :=
    (hdata.2 pBar).2.1.preimage (A pBar).continuous
  have hpre_conv : Convex ℝ ((A pBar) ⁻¹' Q pBar) :=
    (hdata.2 pBar).2.2.linear_preimage (A pBar).toLinearMap
  have hqual_Y : (0 : Y) ∈ interior (Set.range (A pBar) - Q pBar) :=
    interior_mono (Set.sub_subset_sub_right (Set.image_subset_range (A pBar) (C pBar))) hqual
  have hqual_X : (0 : X) ∈ interior (C pBar - (A pBar) ⁻¹' Q pBar) := by
    rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hqual) with ⟨r, hr, hr_sub⟩
    have hcont0 : ContinuousAt (A pBar) 0 := (A pBar).continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    rcases hcont0 r hr with ⟨δ, hδ, hδ_map⟩
    refine mem_interior.mpr ⟨Metric.ball (0 : X) δ, fun u hu ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hδ⟩
    have hAu_ball : A pBar u ∈ Metric.ball (0 : Y) r := by
      simpa [map_zero] using hδ_map (Metric.mem_ball.mp hu)
    rcases Set.mem_sub.mp (interior_subset (hr_sub hAu_ball)) with ⟨_, ⟨c, hcC, rfl⟩, q, hqQ, hdiff⟩
    refine Set.mem_sub.mpr ⟨c, hcC, c - u, ?_, sub_sub_cancel c u⟩
    rw [Set.mem_preimage, map_sub]
    have hq_eq : A pBar c - A pBar u = q := by
      rw [← hdiff]
      abel
    rwa [hq_eq]
  rw [solutionMap_eq_inter_preimage,
    posTangentConeAt_inter_eq_of_robinson (hdata.1 pBar).2.1 (hdata.1 pBar).2.2
      hpre_closed hpre_conv hgraph hqual_X,
    posTangentConeAt_preimage_eq_of_robinson (A pBar) (hdata.2 pBar).2.1 (hdata.2 pBar).2.2
      hgraph.2 hqual_Y]

/-! ### 4. Exact Graphical Derivative and Protodifferentiability in the Convex Case -/

private theorem graph_solutionMap_const_eq_inter {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (C : P → Set X) (Q : P → Set Y) :
    SetValuedMap.graph (solutionMap (fun _ ↦ A) C Q) =
      SetValuedMap.graph C ∩ SetValuedMap.graph (preimageComp A Q) := by
  ext ⟨p, x⟩
  rfl

/-- Closedness of `graph S` when `C`, `Q` have closed graphs and `A` is parameter-independent. -/
theorem isClosed_graph_solutionMap_const {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {C : P → Set X} {Q : P → Set Y}
    (hC_closed : IsClosed (SetValuedMap.graph C))
    (hQ_closed : IsClosed (SetValuedMap.graph Q)) :
    IsClosed (SetValuedMap.graph (solutionMap (fun _ ↦ A) C Q)) := by
  rw [graph_solutionMap_const_eq_inter]
  exact hC_closed.inter (isClosed_graph_preimageComp A hQ_closed)

/-- Convexity of `graph S` when `C`, `Q` have convex graphs and `A` is parameter-independent. -/
theorem convex_graph_solutionMap_const {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {C : P → Set X} {Q : P → Set Y}
    (hC_conv : Convex ℝ (SetValuedMap.graph C))
    (hQ_conv : Convex ℝ (SetValuedMap.graph Q)) :
    Convex ℝ (SetValuedMap.graph (solutionMap (fun _ ↦ A) C Q)) := by
  rw [graph_solutionMap_const_eq_inter]
  exact hC_conv.inter (convex_graph_preimageComp A hQ_conv)

/-- Exact graphical derivative representation `D_T S(p̄ | x̄)(u) = D_T C(p̄ | x̄)(u) ∩
A⁻¹(D_T Q(p̄ | A x̄)(u))` in the convex parameter-independent operator setting. -/
theorem graphicalDeriv_solutionMap_const_eq {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {C : P → Set X} {Q : P → Set Y}
    (hC_closed : IsClosed (SetValuedMap.graph C))
    (hC_conv : Convex ℝ (SetValuedMap.graph C))
    (hQ_closed : IsClosed (SetValuedMap.graph Q))
    (hQ_conv : Convex ℝ (SetValuedMap.graph Q))
    (hA_surj : Function.Surjective A)
    {pBar : P} {xBar : X}
    (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap (fun _ ↦ A) C Q))
    (hqual : (0 : P × X) ∈
      interior (SetValuedMap.graph C - SetValuedMap.graph (preimageComp A Q)))
    (u : P) :
    graphicalDeriv (solutionMap (fun _ ↦ A) C Q) pBar xBar u =
      graphicalDeriv C pBar xBar u ∩ A ⁻¹' graphicalDeriv Q pBar (A xBar) u := by
  have hAQ_closed := isClosed_graph_preimageComp A hQ_closed
  have hAQ_conv := convex_graph_preimageComp A hQ_conv
  have hgraph' : (pBar, xBar) ∈ SetValuedMap.graph C ∩ SetValuedMap.graph (preimageComp A Q) := by
    rwa [← graph_solutionMap_const_eq_inter A C Q]
  have htan := posTangentConeAt_inter_eq_of_robinson hC_closed hC_conv hAQ_closed hAQ_conv
    hgraph' hqual
  rw [← graph_solutionMap_const_eq_inter A C Q] at htan
  have hchain := graphicalDeriv_preimageComp_eq hQ_closed hQ_conv hgraph.2 hA_surj rfl u
  ext v
  simp only [mem_graphicalDeriv_iff, Set.mem_inter_iff, Set.mem_preimage]
  change (u, v) ∈ posTangentConeAt (SetValuedMap.graph (solutionMap (fun _ ↦ A) C Q)) (pBar, xBar) ↔
    v ∈ graphicalDeriv C pBar xBar u ∧ v ∈ A ⁻¹' graphicalDeriv Q pBar (A xBar) u
  rw [htan, ← hchain]
  rfl

private lemma exists_curve_of_forall_pos_eventually
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x v : E} (hx : x ∈ S)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ S, ‖t⁻¹ • (y - x) - v‖ < ε) :
    ∃ ε > (0 : ℝ), ∃ ξ : ℝ → E, ξ 0 = x ∧ (∀ t ∈ Set.Ico (0 : ℝ) ε, ξ t ∈ S) ∧
      Tendsto (fun t ↦ t⁻¹ • (ξ t - x)) (𝓝[>] 0) (𝓝 v) := by
  classical
  have hr_ex : ∀ k : ℕ, ∃ r > (0 : ℝ),
      ∀ t ∈ Set.Ioo (0 : ℝ) r, ∃ y ∈ S, ‖t⁻¹ • (y - x) - v‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    rcases (Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
      h (1 / ((k : ℝ) + 1)) (by positivity)) with ⟨r, hr, hrt⟩
    exact ⟨r, hr, fun t ht ↦ hrt (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1⟩
  choose r hr_pos hr using hr_ex
  let δ : ℕ → ℝ := Nat.rec (min (r 0) 1) (fun k prev ↦ min (r (k + 1)) (prev / 2))
  have hδ_pos : ∀ k, 0 < δ k :=
    Nat.rec (lt_min (hr_pos 0) one_pos) fun _ ih ↦ lt_min (hr_pos _) (half_pos ih)
  have hδ_anti : Antitone δ :=
    antitone_nat_of_succ_le fun k ↦ (min_le_right _ _).trans (by linarith [hδ_pos k])
  have hδ_le : ∀ k : ℕ, δ k ≤ (1 / 2 : ℝ) ^ k :=
    Nat.rec (by simp [δ]) fun k ih ↦
      (min_le_right _ (δ k / 2)).trans (by rw [pow_succ]; linarith)
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) := squeeze_zero (fun k ↦ (hδ_pos k).le) hδ_le
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hchoice : ∀ t : ℝ, ∃ y : E, (t = 0 → y = x) ∧ (t ∈ Set.Ico (0 : ℝ) (δ 0) → y ∈ S) ∧
      (∀ K : ℕ, t ∈ Set.Ioo (0 : ℝ) (δ K) → ‖t⁻¹ • (y - x) - v‖ < 1 / ((K : ℝ) + 1)) := fun t ↦ by
    rcases em (t ∈ Set.Ioo (0 : ℝ) (δ 0)) with ht | ht
    · have hex_m : ∃ m : ℕ, δ m ≤ t :=
        let ⟨m, hm⟩ := (hδ_lim.eventually (Iio_mem_nhds ht.1)).exists; ⟨m, hm.le⟩
      let m := @Nat.find (fun m ↦ δ m ≤ t) (Classical.decPred _) hex_m
      have hm_spec : δ m ≤ t := @Nat.find_spec (fun m ↦ δ m ≤ t) (Classical.decPred _) hex_m
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ not_lt_of_ge (h0 ▸ hm_spec) ht.2
      have hlt : t < δ (m - 1) := lt_of_not_ge (@Nat.find_min (fun m ↦ δ m ≤ t)
        (Classical.decPred _) hex_m (m - 1) (Nat.sub_lt hm_pos Nat.one_pos))
      have hδr : δ (m - 1) ≤ r (m - 1) := by cases m - 1 <;> exact min_le_left _ _
      rcases hr (m - 1) t ⟨ht.1, hlt.trans_le hδr⟩ with ⟨y, hyS, hy_err⟩
      refine ⟨y, fun h0 ↦ absurd h0 ht.1.ne', fun _ ↦ hyS, fun K hK ↦
        hy_err.trans_le (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (not_lt.mp fun hgt ↦ not_lt_of_ge
            (((Nat.sub_add_cancel hm_pos).symm ▸ hm_spec).trans'
              (hδ_anti (Nat.succ_le_of_lt hgt))) hK.2) 1))⟩
    · exact ⟨x, fun _ ↦ rfl, fun _ ↦ hx, fun K hK ↦
        absurd ⟨hK.1, hK.2.trans_le (hδ_anti (Nat.zero_le K))⟩ ht⟩
  choose ξ hξ0 hξS hξ_err using hchoice
  refine ⟨δ 0, hδ_pos 0, ξ, hξ0 0 rfl, hξS, Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  rcases exists_nat_one_div_lt hη with ⟨K, hK⟩
  filter_upwards [Ioo_mem_nhdsGT (hδ_pos K)] with t ht
  rw [dist_eq_norm]
  exact (hξ_err t K ht).trans hK

private theorem isDerivableAt_of_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {z₀ : E} (hz₀ : z₀ ∈ S) :
    IsDerivableAt S z₀ := by
  intro v hv
  rw [posTangentConeAt_eq_closure_cone_of_convex hS hz₀] at hv
  refine exists_curve_of_forall_pos_eventually hz₀ fun ε hε ↦ ?_
  rcases Metric.mem_closure_iff.mp hv (ε / 2) (half_pos hε) with ⟨_, ⟨r, hr, z, hzS, rfl⟩, hdist⟩
  rw [dist_comm, dist_eq_norm] at hdist
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · refine Filter.Eventually.mono self_mem_nhdsWithin fun t _ ↦ ?_
    refine ⟨z₀, hz₀, ?_⟩
    simpa using lt_trans hdist (half_lt_self hε)
  · refine Filter.Eventually.mono (Ioo_mem_nhdsGT (inv_pos.mpr hr_pos)) fun t ht ↦ ?_
    have htr_pos : 0 < t * r := mul_pos ht.1 hr_pos
    have htr_lt1 : t * r < 1 := (lt_div_iff₀ hr_pos).mp (one_div r ▸ ht.2)
    let y : E := (1 - t * r) • z₀ + (t * r) • z
    have hyS : y ∈ S := hS hz₀ hzS (sub_nonneg.mpr htr_lt1.le) htr_pos.le (sub_add_cancel 1 _)
    have hsec : t⁻¹ • (y - z₀) = r • (z - z₀) := by
      have hdiff : y - z₀ = t • (r • (z - z₀)) := by
        calc (1 - t * r) • z₀ + (t * r) • z - z₀
            = (t * r) • (z - z₀) := by rw [sub_smul, one_smul, smul_sub]; abel
          _ = t • (r • (z - z₀)) := mul_smul t r (z - z₀)
      rw [hdiff, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
    refine ⟨y, hyS, ?_⟩
    rw [hsec]
    exact lt_trans hdist (half_lt_self hε)

/-- Protodifferentiability of `S` at `(p̄, x̄)` in the convex parameter-independent operator
setting (`Remark 3.3`). -/
theorem isProtodifferentiableAt_solutionMap_of_convex {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X →L[ℝ] Y} {C : P → Set X} {Q : P → Set Y}
    (hC_conv : Convex ℝ (SetValuedMap.graph C))
    (hQ_conv : Convex ℝ (SetValuedMap.graph Q))
    {pBar : P} {xBar : X}
    (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap (fun _ ↦ A) C Q)) :
    IsProtodifferentiableAt (solutionMap (fun _ ↦ A) C Q) pBar xBar :=
  ⟨hgraph, isDerivableAt_of_convex (convex_graph_solutionMap_const A hC_conv hQ_conv) hgraph⟩

/-! ### 5. Outer Approximation and Bouligand-Derivative Generalization -/

/-- General outer approximation of `D_T S(p̄ | x̄)(u)` when `(p, x) ↦ A(p, x)` is Bouligand
differentiable at `(p̄, x̄)` with continuous positively homogeneous derivative `B` (`Remark 3.5`).
-/
theorem graphicalDeriv_solutionMap_subset_of_bDeriv {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    {pBar : P} {xBar : X}
    (_hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    {B : P × X → Y} (hB_cont : Continuous B)
    (hB_hom : ∀ (t : ℝ), 0 ≤ t → ∀ w : P × X, B (t • w) = t • B w)
    (hB_diff : Asymptotics.IsLittleO (𝓝 (0 : P × X))
      (fun w : P × X ↦ A (pBar + w.1) (xBar + w.2) - A pBar xBar - B w) id)
    (u : P) :
    graphicalDeriv (solutionMap A C Q) pBar xBar u ⊆
      graphicalDeriv C pBar xBar u ∩
        {v : X | B (u, v) ∈ graphicalDeriv Q pBar (A pBar xBar) u} := by
  intro v hv
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with
    ⟨h, w, hh_pos, hh_lim, hw_lim, hmem⟩
  let uSeq : ℕ → P := fun n ↦ (w n).1
  let vSeq : ℕ → X := fun n ↦ (w n).2
  have hu_lim : Tendsto uSeq atTop (𝓝 u) := (continuous_fst.tendsto (u, v)).comp hw_lim
  have hv_lim : Tendsto vSeq atTop (𝓝 v) := (continuous_snd.tendsto (u, v)).comp hw_lim
  refine ⟨mem_posTangentConeAt_iff_exists_seq_pos.mpr
    ⟨h, fun n ↦ (uSeq n, vSeq n), hh_pos, hh_lim, hu_lim.prodMk_nhds hv_lim,
      fun n ↦ (hmem n).1⟩, ?_⟩
  let r : P × X → Y := fun z ↦ A (pBar + z.1) (xBar + z.2) - A pBar xBar - B z
  let ySeq : ℕ → Y := fun n ↦ B (w n) + (h n)⁻¹ • r (h n • w n)
  have hr_lim : Tendsto (fun n ↦ (h n)⁻¹ • r (h n • w n)) atTop (𝓝 (0 : Y)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hw_norm_lim : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 ‖(u, v)‖) := hw_lim.norm
    have hhw_lim : Tendsto (fun n ↦ h n • w n) atTop (𝓝 (0 : P × X)) := by
      simpa using hh_lim.smul hw_lim
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := ‖(u, v)‖ + 1
    have hM_pos : 0 < M := by positivity
    have hεM_pos : 0 < ε / M := div_pos hε hM_pos
    have hbound := hB_diff.bound hεM_pos
    filter_upwards [hhw_lim.eventually hbound,
      hw_norm_lim.eventually (Iio_mem_nhds (lt_add_one ‖(u, v)‖))] with n hn_r hn_w
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hh_pos n).le)]
    have hr_le : ‖r (h n • w n)‖ ≤ (ε / M) * (h n * ‖w n‖) := by
      have h1 : ‖r (h n • w n)‖ ≤ (ε / M) * ‖h n • w n‖ := hn_r
      rwa [norm_smul, Real.norm_of_nonneg (hh_pos n).le] at h1
    calc (h n)⁻¹ * ‖r (h n • w n)‖
        ≤ (h n)⁻¹ * ((ε / M) * (h n * ‖w n‖)) :=
          mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr (hh_pos n).le)
      _ = (ε / M) * ‖w n‖ := by field_simp [(hh_pos n).ne']
      _ < (ε / M) * M := mul_lt_mul_of_pos_left hn_w hεM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hy_lim : Tendsto ySeq atTop (𝓝 (B (u, v))) := by
    simpa [ySeq] using ((hB_cont.tendsto (u, v)).comp hw_lim).add hr_lim
  refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
    ⟨h, fun n ↦ (uSeq n, ySeq n), hh_pos, hh_lim, hu_lim.prodMk_nhds hy_lim, fun n ↦ ?_⟩
  change A pBar xBar + h n • ySeq n ∈ Q (pBar + h n • uSeq n)
  have hpt : A pBar xBar + h n • ySeq n = A (pBar + h n • uSeq n) (xBar + h n • vSeq n) := by
    dsimp only [ySeq, r, uSeq, vSeq]
    rw [smul_add, smul_smul, mul_inv_cancel₀ (hh_pos n).ne', one_smul,
      ← hB_hom (h n) (hh_pos n).le (w n), Prod.smul_fst, Prod.smul_snd]
    abel
  rw [hpt]
  exact (hmem n).2

private theorem fderiv_comp_zero_isLittleO {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {pBar : P} {xBar : X} {DA : P × X →L[ℝ] Y}
    (hA_fderiv : HasFDerivAt (fun z : P × X ↦ A z.1 z.2) DA (pBar, xBar)) :
    Asymptotics.IsLittleO (𝓝 (0 : P × X))
      (fun w : P × X ↦ A (pBar + w.1) (xBar + w.2) - A pBar xBar - DA w) id := by
  have hshift : Tendsto (fun w : P × X ↦ (pBar + w.1, xBar + w.2)) (𝓝 (0 : P × X))
      (𝓝 (pBar, xBar)) := by
    have hcont : Continuous (fun w : P × X ↦ (pBar + w.1, xBar + w.2)) :=
      (continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd)
    simpa using hcont.tendsto (0 : P × X)
  refine (hA_fderiv.isLittleO.comp_tendsto hshift).congr'
    (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun w ↦ ?_)
  · dsimp only [Function.comp_def]; congr 1; congr 1; ext <;> simp
  · dsimp only [Function.comp_def, id_eq]; ext <;> simp

/-- Outer approximation of `D_T S(p̄ | x̄)(u)` under Fréchet differentiability of `(p, x) ↦ A(p, x)`
at `(p̄, x̄)` (`Theorem 3.4`). -/
theorem graphicalDeriv_solutionMap_subset {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    {pBar : P} {xBar : X}
    (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    {DA : P × X →L[ℝ] Y}
    (hA_fderiv : HasFDerivAt (fun z : P × X ↦ A z.1 z.2) DA (pBar, xBar))
    (u : P) :
    graphicalDeriv (solutionMap A C Q) pBar xBar u ⊆
      graphicalDeriv C pBar xBar u ∩
        {v : X | DA (u, v) ∈ graphicalDeriv Q pBar (A pBar xBar) u} :=
  graphicalDeriv_solutionMap_subset_of_bDeriv hgraph DA.continuous
    (fun t _ w ↦ DA.map_smul t w) (fderiv_comp_zero_isLittleO hA_fderiv) u

/-! ### 6. Exactness Failure Example -/

/-- Exact solution formula in `Example 3.6` (`C(p) = (-∞, -p²]`, `Q(p) = [p², +∞)`,
`A(p, x) = p x` on `ℝ`): `S(p) = ∅` for `p > 0` and `S(p) = (-∞, min(-p², p)]` for `p ≤ 0`. -/
theorem solutionMap_exactnessFailure_eq (p : ℝ) :
    solutionMap (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ)
      (fun r : ℝ ↦ Set.Iic (-r ^ 2)) (fun r : ℝ ↦ Set.Ici (r ^ 2)) p =
      if 0 < p then ∅ else Set.Iic (min (-p ^ 2) p) := by
  split_ifs with hp_pos
  · ext x
    simp only [mem_solutionMap_iff, mem_Iic, mem_Ici, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx2
    have hpx : p ≤ x := (mul_le_mul_iff_of_pos_left hp_pos).mp (by nlinarith)
    nlinarith
  · push Not at hp_pos
    ext x
    simp only [mem_solutionMap_iff, mem_Iic, mem_Ici, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, le_min_iff]
    refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, ?_⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, ?_⟩⟩
    · rcases eq_or_lt_of_le hp_pos with rfl | hp_neg
      · exact hx1.trans (by norm_num)
      · have hneg : 0 < -p := neg_pos.mpr hp_neg
        have hmul : (-p) * (-p) ≤ (-p) * (-x) := by nlinarith
        have hle : -p ≤ -x := (mul_le_mul_iff_of_pos_left hneg).mp hmul
        linarith
    · nlinarith

/-- In `Example 3.6`, `D_T S(0 | 0)(1) = ∅`. -/
theorem graphicalDeriv_solutionMap_exactnessFailure_one :
    graphicalDeriv (fun r : ℝ ↦ if 0 < r then ∅ else Set.Iic (min (-r ^ 2) r)) 0 0 1 = ∅ := by
  ext v
  simp only [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos,
    mem_empty_iff_false, iff_false]
  rintro ⟨h, w, hh_pos, -, hw_lim, hmem⟩
  have hw1 : Tendsto (fun n ↦ (w n).1) atTop (𝓝 (1 : ℝ)) :=
    (continuous_fst.tendsto (1, v)).comp hw_lim
  rcases eventually_atTop.mp (hw1.eventually (Ioi_mem_nhds zero_lt_one)) with ⟨N, hN⟩
  have hm := hmem N
  change 0 + h N • (w N).2 ∈
    (if 0 < 0 + h N • (w N).1 then ∅ else Set.Iic (min (-(0 + h N • (w N).1) ^ 2)
      (0 + h N • (w N).1))) at hm
  have hpos : 0 < 0 + h N • (w N).1 := by
    rw [zero_add, smul_eq_mul]
    exact mul_pos (hh_pos N) (hN N le_rfl)
  simp only [hpos, ↓reduceIte, mem_empty_iff_false] at hm

/-- In `Example 3.6`, `D_T C(0 | 0)(1) = (-∞, 0]` for `C(p) = (-∞, -p²]`. -/
theorem graphicalDeriv_C_exactnessFailure_one :
    graphicalDeriv (fun p : ℝ ↦ Set.Iic (-p ^ 2)) (0 : ℝ) 0 1 = Set.Iic 0 := by
  ext v
  simp only [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos, mem_Iic]
  constructor
  · rintro ⟨h, w, hh_pos, -, hw_lim, hmem⟩
    refine isClosed_Iic.mem_of_tendsto ((continuous_snd.tendsto (1, v)).comp hw_lim)
      (Eventually.of_forall fun n ↦ ?_)
    have hm := hmem n
    change 0 + h n • (w n).2 ≤ -(0 + h n • (w n).1) ^ 2 at hm
    simp only [zero_add, smul_eq_mul] at hm
    exact nonpos_of_mul_nonpos_right (hm.trans (neg_nonpos.mpr (sq_nonneg _))) (hh_pos n)
  · intro hv
    refine ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ (1, v - 1 / ((n : ℝ) + 1)),
      fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, ?_, fun n ↦ ?_⟩
    · have hsub : Tendsto (fun n : ℕ ↦ v - 1 / ((n : ℝ) + 1)) atTop (𝓝 (v - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hsub
      exact tendsto_const_nhds.prodMk_nhds hsub
    · change 0 + (1 / ((n : ℝ) + 1)) • (v - 1 / ((n : ℝ) + 1)) ≤
        -(0 + (1 / ((n : ℝ) + 1)) • (1 : ℝ)) ^ 2
      simp only [zero_add, smul_eq_mul]
      have ht_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith

/-- In `Example 3.6`, `D_T Q(0 | 0)(1) = [0, +∞)` for `Q(p) = [p², +∞)`. -/
theorem graphicalDeriv_Q_exactnessFailure_one :
    graphicalDeriv (fun p : ℝ ↦ Set.Ici (p ^ 2)) (0 : ℝ) 0 1 = Set.Ici 0 := by
  ext v
  simp only [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos, mem_Ici]
  constructor
  · rintro ⟨h, w, hh_pos, -, hw_lim, hmem⟩
    refine isClosed_Ici.mem_of_tendsto ((continuous_snd.tendsto (1, v)).comp hw_lim)
      (Eventually.of_forall fun n ↦ ?_)
    have hm := hmem n
    change (0 + h n • (w n).1) ^ 2 ≤ 0 + h n • (w n).2 at hm
    simp only [zero_add, smul_eq_mul] at hm
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hm) (hh_pos n)
  · intro hv
    refine ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ (1, v + 1 / ((n : ℝ) + 1)),
      fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, ?_, fun n ↦ ?_⟩
    · have hadd : Tendsto (fun n : ℕ ↦ v + 1 / ((n : ℝ) + 1)) atTop (𝓝 (v + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hadd
      exact tendsto_const_nhds.prodMk_nhds hadd
    · change (0 + (1 / ((n : ℝ) + 1)) • (1 : ℝ)) ^ 2 ≤
        0 + (1 / ((n : ℝ) + 1)) • (v + 1 / ((n : ℝ) + 1))
      simp only [zero_add, smul_eq_mul]
      have ht_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith

/-- Strict inclusion in `Example 3.6` at `u = 1`: `D_T S(0 | 0)(1) = ∅ ⊂ (-∞, 0] =
D_T C(0 | 0)(1) ∩ ∇A(0, 0)(1, ·)⁻¹(D_T Q(0 | 0)(1))`. -/
theorem graphicalDeriv_solutionMap_exactnessFailure_ssubset :
    graphicalDeriv (solutionMap (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ)
      (fun r : ℝ ↦ Set.Iic (-r ^ 2)) (fun r : ℝ ↦ Set.Ici (r ^ 2))) 0 0 1 ⊂
      graphicalDeriv (fun r : ℝ ↦ Set.Iic (-r ^ 2)) (0 : ℝ) 0 1 ∩
        {v : ℝ | (0 : (ℝ × ℝ) →L[ℝ] ℝ) (1, v) ∈
          graphicalDeriv (fun r : ℝ ↦ Set.Ici (r ^ 2)) (0 : ℝ) 0 1} := by
  have hS_eq : solutionMap (fun r : ℝ ↦ r • ContinuousLinearMap.id ℝ ℝ)
      (fun r : ℝ ↦ Set.Iic (-r ^ 2)) (fun r : ℝ ↦ Set.Ici (r ^ 2)) =
      fun r : ℝ ↦ if 0 < r then ∅ else Set.Iic (min (-r ^ 2) r) :=
    funext solutionMap_exactnessFailure_eq
  rw [hS_eq, graphicalDeriv_solutionMap_exactnessFailure_one,
    graphicalDeriv_C_exactnessFailure_one, graphicalDeriv_Q_exactnessFailure_one]
  refine ⟨Set.empty_subset _, fun hsub ↦ ?_⟩
  have h0 :
      (0 : ℝ) ∈ Set.Iic (0 : ℝ) ∩ {v : ℝ | (0 : (ℝ × ℝ) →L[ℝ] ℝ) (1, v) ∈ Set.Ici (0 : ℝ)} :=
    ⟨le_rfl, by simp⟩
  exact Set.mem_empty_iff_false 0 |>.mp (hsub h0)

/-! ### 7. Inner Approximations and Closure Refinements -/

private theorem frequently_le_of_liminf_eq_zero {α : Type*} {l : Filter α}
    {g : α → ℝ≥0∞} (hg : Filter.liminf g l = 0) {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ᶠ x in l, g x ≤ b := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hle : b ≤ Filter.liminf g l :=
    Filter.le_liminf_of_le (by isBoundedDefault) (hnot.mono fun _ h ↦ (not_le.mp h).le)
  rw [hg] at hle
  exact not_lt_of_ge hle hb

private theorem liminf_add_eq_zero_of_tendsto_zero {α : Type*} {l : Filter α}
    {f g : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (hg : Filter.liminf g l = 0) :
    Filter.liminf (fun x ↦ f x + g x) l = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  let ε2 : ℝ≥0 := ε / 2
  have hε2 : 0 < ε2 := half_pos hε
  have hf_ev : ∀ᶠ x in l, f x < (ε2 : ℝ≥0∞) :=
    hf.eventually (Iio_mem_nhds (ENNReal.coe_pos.mpr hε2))
  have hg_freq : ∃ᶠ x in l, g x ≤ (ε2 : ℝ≥0∞) :=
    frequently_le_of_liminf_eq_zero hg (ENNReal.coe_pos.mpr hε2)
  have hfreq : ∃ᶠ x in l, f x + g x ≤ (ε : ℝ≥0∞) := by
    refine (hg_freq.and_eventually hf_ev).mono fun x ⟨hgx, hfx⟩ ↦ ?_
    calc f x + g x ≤ (ε2 : ℝ≥0∞) + (ε2 : ℝ≥0∞) := add_le_add hfx.le hgx
      _ = ((ε2 + ε2 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_add ε2 ε2).symm
      _ = (ε : ℝ≥0∞) := by simp [ε2, add_halves]
  exact Filter.liminf_le_of_frequently_le' hfreq

private theorem liminf_const_mul_eq_zero {α : Type*} {l : Filter α} [l.NeBot]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {g : α → ℝ≥0∞} (hg : Filter.liminf g l = 0) :
    Filter.liminf (fun x ↦ c * g x) l = 0 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_mul]
    exact le_antisymm
      (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun _ ↦ le_rfl)) zero_le
  · refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hdiv_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / c :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hc
    exact Filter.liminf_le_of_frequently_le'
      ((frequently_le_of_liminf_eq_zero hg hdiv_pos).mono fun _ hgx ↦
        (mul_le_mul_of_nonneg_left hgx zero_le).trans ENNReal.mul_div_le)

private theorem liminf_const_add_le {α : Type*} {l : Filter α}
    (c : ℝ≥0∞) {g : α → ℝ≥0∞} (hg : Filter.liminf g l = 0) :
    Filter.liminf (fun x ↦ c + g x) l ≤ c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  exact Filter.liminf_le_of_frequently_le'
    ((frequently_le_of_liminf_eq_zero hg (ENNReal.coe_pos.mpr hε)).mono fun _ hgx ↦
      add_le_add le_rfl hgx)

private theorem prod_nhdsGT_projections {P : Type*} [TopologicalSpace P] (u : P) :
    Tendsto (fun q : P × ℝ ↦ q.1) (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 u) ∧
      Tendsto (fun q : P × ℝ ↦ q.2) (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
      ∀ᶠ q : P × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ), 0 < q.2 := by
  have hl_le : 𝓝 u ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (u, (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
  exact ⟨(continuous_fst.tendsto (u, (0 : ℝ))).mono_left hl_le,
    (continuous_snd.tendsto (u, (0 : ℝ))).mono_left hl_le,
    Filter.mem_prod_iff.mpr ⟨Set.univ, Filter.univ_mem, Set.Ioi (0 : ℝ),
      self_mem_nhdsWithin, fun _ h ↦ h.2⟩⟩

private theorem fderiv_quotient_eventually_le {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {Q : P → Set Y} {pBar : P} {xBar : X}
    {DA : P × X →L[ℝ] Y}
    (hA_fderiv : HasFDerivAt (fun z : P × X ↦ A z.1 z.2) DA (pBar, xBar))
    (u : P) (v : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : P × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ),
      Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
          ENNReal.ofReal q.2 ≤
        ENNReal.ofReal ε +
          Metric.infEDist (A pBar xBar + q.2 • DA (u, v)) (Q (pBar + q.2 • q.1)) /
            ENNReal.ofReal q.2 := by
  let l : Filter (P × ℝ) := 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)
  obtain ⟨hu'_lim, ht_lim, ht_pos⟩ := prod_nhdsGT_projections u
  let r : P × X → Y := fun w ↦ A (pBar + w.1) (xBar + w.2) - A pBar xBar - DA w
  have hr_o : Asymptotics.IsLittleO (𝓝 (0 : P × X)) r id := fderiv_comp_zero_isLittleO hA_fderiv
  let M : ℝ := ‖(u, v)‖ + 1
  have hM_pos : 0 < M := by positivity
  let η₁ : ℝ := (ε / 2) / M
  have hη₁_pos : 0 < η₁ := div_pos (half_pos hε) hM_pos
  have hhw_lim : Tendsto (fun q : P × ℝ ↦ q.2 • (q.1, v)) l (𝓝 (0 : P × X)) := by
    simpa using ht_lim.smul (hu'_lim.prodMk_nhds (tendsto_const_nhds (x := v)))
  have hnorm_lim : Tendsto (fun q : P × ℝ ↦ ‖(q.1, v)‖) l (𝓝 ‖(u, v)‖) :=
    (hu'_lim.prodMk_nhds (tendsto_const_nhds (x := v))).norm
  have hdu_lim : Tendsto (fun q : P × ℝ ↦ ‖DA‖ * ‖q.1 - u‖) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hu'_lim)
  filter_upwards [ht_pos, hhw_lim.eventually (hr_o.bound hη₁_pos),
    hnorm_lim.eventually (Iio_mem_nhds (lt_add_one ‖(u, v)‖)),
    hdu_lim.eventually (Iio_mem_nhds (half_pos hε))] with q hq_pos hq_r hq_norm hq_du
  have htri : Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) ≤
      edist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (A pBar xBar + q.2 • DA (u, v)) +
        Metric.infEDist (A pBar xBar + q.2 • DA (u, v)) (Q (pBar + q.2 • q.1)) :=
    Metric.infEDist_le_edist_add_infEDist
  have hdiff_eq : A (pBar + q.2 • q.1) (xBar + q.2 • v) - (A pBar xBar + q.2 • DA (u, v)) =
      r (q.2 • (q.1, v)) + q.2 • DA (q.1 - u, 0) := by
    have hDA : DA (q.1, v) - DA (u, v) = DA (q.1 - u, 0) := by rw [← map_sub]; simp
    dsimp only [r]
    rw [Prod.smul_fst, Prod.smul_snd, DA.map_smul, ← hDA, smul_sub]
    abel
  have hnorm_diff : ‖A (pBar + q.2 • q.1) (xBar + q.2 • v) - (A pBar xBar + q.2 • DA (u, v))‖ ≤
      q.2 * ε := by
    have hr_le : ‖r (q.2 • (q.1, v))‖ ≤ q.2 * (ε / 2) := by
      have h1 : ‖r (q.2 • (q.1, v))‖ ≤ η₁ * ‖q.2 • (q.1, v)‖ := hq_r
      rw [norm_smul, Real.norm_of_nonneg hq_pos.le] at h1
      have h2 : η₁ * ‖(q.1, v)‖ < ε / 2 :=
        (mul_lt_mul_of_pos_left hq_norm hη₁_pos).trans_eq (div_mul_cancel₀ _ hM_pos.ne')
      nlinarith
    have hDA_le : ‖q.2 • DA (q.1 - u, 0)‖ ≤ q.2 * (ε / 2) := by
      rw [norm_smul, Real.norm_of_nonneg hq_pos.le]
      have h1 : ‖DA (q.1 - u, 0)‖ ≤ ‖DA‖ * ‖(q.1 - u, (0 : X))‖ := DA.le_opNorm _
      have h2 : ‖(q.1 - u, (0 : X))‖ = ‖q.1 - u‖ := by simp [Prod.norm_def]
      rw [h2] at h1
      nlinarith
    rw [hdiff_eq]
    calc ‖r (q.2 • (q.1, v)) + q.2 • DA (q.1 - u, 0)‖
        ≤ ‖r (q.2 • (q.1, v))‖ + ‖q.2 • DA (q.1 - u, 0)‖ := norm_add_le _ _
      _ ≤ q.2 * (ε / 2) + q.2 * (ε / 2) := add_le_add hr_le hDA_le
      _ = q.2 * ε := by ring
  have hedist_le : edist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (A pBar xBar + q.2 • DA (u, v)) ≤
      ENNReal.ofReal q.2 * ENNReal.ofReal ε := by
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hq_pos.le]
    exact ENNReal.ofReal_le_ofReal hnorm_diff
  have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal q.2 := ENNReal.ofReal_pos.mpr hq_pos
  calc Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
          ENNReal.ofReal q.2
      ≤ (ENNReal.ofReal q.2 * ENNReal.ofReal ε +
          Metric.infEDist (A pBar xBar + q.2 • DA (u, v)) (Q (pBar + q.2 • q.1))) /
          ENNReal.ofReal q.2 :=
        ENNReal.div_le_div_right (htri.trans (add_le_add hedist_le le_rfl)) _
    _ = (ENNReal.ofReal q.2 * ENNReal.ofReal ε) / ENNReal.ofReal q.2 +
          Metric.infEDist (A pBar xBar + q.2 • DA (u, v)) (Q (pBar + q.2 • q.1)) /
            ENNReal.ofReal q.2 := ENNReal.add_div
    _ = ENNReal.ofReal ε +
          Metric.infEDist (A pBar xBar + q.2 • DA (u, v)) (Q (pBar + q.2 • q.1)) /
            ENNReal.ofReal q.2 := by
        rw [mul_comm, ENNReal.mul_div_cancel_right hpos_e.ne' ENNReal.ofReal_ne_top]

private theorem mem_graphicalDeriv_solutionMap_of_quotient_liminf {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : IsLowerSemicontinuousAtPt C pBar xBar)
    (hQ_lsc : IsLowerSemicontinuousAtPt Q pBar (A pBar xBar))
    {DA : P × X →L[ℝ] Y}
    (hA_fderiv : HasFDerivAt (fun z : P × X ↦ A z.1 z.2) DA (pBar, xBar))
    (hdrc : SatisfiesDRC A C Q pBar xBar) {u : P} {v : X}
    (hsum_liminf : Filter.liminf
      (fun q : P × ℝ ↦
        Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
            ENNReal.ofReal q.2 +
          Metric.infEDist (xBar + q.2 • v) (C (pBar + q.2 • q.1)) / ENNReal.ofReal q.2)
      (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) = 0) :
    v ∈ graphicalDeriv (solutionMap A C Q) pBar xBar u := by
  have hA_cont : ContinuousAt (fun p ↦ A p xBar) pBar :=
    ContinuousAt.comp (g := fun z : P × X ↦ A z.1 z.2) (f := fun p : P ↦ (p, xBar))
      hA_fderiv.continuousAt (continuous_id.prodMk (continuous_const (y := xBar))).continuousAt
  rcases hdrc with ⟨δ, hδ, hτ⟩
  obtain ⟨η, hη, _, ζ, hζ, _, herr, _⟩ :=
    errorBound_solutionMap hdata hgraph hC_lsc hQ_lsc hA_cont hδ hτ
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ : ∃ c₀ > (0 : ℝ),
      ENNReal.ofReal c₀ ≤ dualRegTau A C Q pBar xBar δ := by
    rcases eq_top_or_lt_top (dualRegTau A C Q pBar xBar δ) with htop | hlt
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · refine ⟨(dualRegTau A C Q pBar xBar δ).toReal, ENNReal.toReal_pos hτ.ne' hlt.ne, ?_⟩
      rw [ENNReal.ofReal_toReal hlt.ne]
  let l : Filter (P × ℝ) := 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)
  obtain ⟨hu'_lim, ht_lim, ht_pos⟩ := prod_nhdsGT_projections u
  have hp_lim : Tendsto (fun q : P × ℝ ↦ pBar + q.2 • q.1) l (𝓝 pBar) := by
    simpa using (tendsto_const_nhds (x := pBar)).add (ht_lim.smul hu'_lim)
  have hx_lim : Tendsto (fun q : P × ℝ ↦ xBar + q.2 • v) l (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul (tendsto_const_nhds (x := v)))
  have hc₀_e_pos : (0 : ℝ≥0∞) < ENNReal.ofReal c₀ := ENNReal.ofReal_pos.mpr hc₀_pos
  have herr_ev : ∀ᶠ q : P × ℝ in l,
      Metric.infEDist (xBar + q.2 • v) (solutionMap A C Q (pBar + q.2 • q.1)) /
          ENNReal.ofReal q.2 ≤
        (ENNReal.ofReal c₀)⁻¹ *
          (Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
              ENNReal.ofReal q.2 +
            Metric.infEDist (xBar + q.2 • v) (C (pBar + q.2 • q.1)) / ENNReal.ofReal q.2) := by
    filter_upwards [ht_pos, hp_lim.eventually (Metric.closedBall_mem_nhds pBar hζ),
      hx_lim.eventually (Metric.closedBall_mem_nhds xBar hη)] with q hq_pos hp_ball hx_ball
    let p := pBar + q.2 • q.1
    let x := xBar + q.2 • v
    have h1 := (mul_le_mul_of_nonneg_right hc₀_le zero_le).trans (herr p hp_ball x hx_ball)
    have hmerit_eq : ENNReal.ofReal (meritFun A C Q p x) =
        Metric.infEDist (A p x) (Q p) + Metric.infEDist x (C p) := by
      rw [meritFun_apply, meritAQ_apply, meritC_apply,
        ENNReal.ofReal_add Metric.infDist_nonneg Metric.infDist_nonneg,
        Metric.infDist, Metric.infDist,
        ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hdata.2 p).1),
        ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hdata.1 p).1)]
    rw [hmerit_eq] at h1
    have hdiv : (ENNReal.ofReal c₀ * Metric.infEDist x (solutionMap A C Q p)) / ENNReal.ofReal q.2 ≤
        (Metric.infEDist (A p x) (Q p) + Metric.infEDist x (C p)) / ENNReal.ofReal q.2 :=
      ENNReal.div_le_div_right h1 _
    rw [mul_div_assoc, ENNReal.add_div] at hdiv
    calc Metric.infEDist x (solutionMap A C Q p) / ENNReal.ofReal q.2
        = (ENNReal.ofReal c₀)⁻¹ *
            (ENNReal.ofReal c₀ *
              (Metric.infEDist x (solutionMap A C Q p) / ENNReal.ofReal q.2)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀_e_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal c₀)⁻¹ *
            (Metric.infEDist (A p x) (Q p) / ENNReal.ofReal q.2 +
              Metric.infEDist x (C p) / ENNReal.ofReal q.2) :=
          mul_le_mul_of_nonneg_left hdiv zero_le
  have hc₀_ne_top : (ENNReal.ofReal c₀)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc₀_e_pos.ne'
  rw [mem_graphicalDeriv_iff_liminf_infEDist_eq_zero]
  exact le_antisymm
    ((Filter.liminf_le_liminf herr_ev).trans_eq (liminf_const_mul_eq_zero hc₀_ne_top hsum_liminf))
    zero_le

/-- First inner approximation of `D_T S(p̄ | x̄)(u)` (`Theorem 3.7`, inclusion `(27)`):
`D_T C(p̄ | x̄)(u) ∩ ∇A(p̄, x̄)(u, ·)⁻¹(D°Q(p̄ | A(p̄, x̄))(u)) ⊆ D_T S(p̄ | x̄)(u)`. -/
theorem graphicalDeriv_inter_interiorGraphicalDeriv_subset_solutionMap {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : IsLowerSemicontinuousAtPt C pBar xBar)
    (hQ_lsc : IsLowerSemicontinuousAtPt Q pBar (A pBar xBar))
    {DA : P × X →L[ℝ] Y}
    (hA_fderiv : HasFDerivAt (fun z : P × X ↦ A z.1 z.2) DA (pBar, xBar))
    (hdrc : SatisfiesDRC A C Q pBar xBar) (u : P) :
    graphicalDeriv C pBar xBar u ∩
        {v : X | DA (u, v) ∈ interiorGraphicalDeriv Q pBar (A pBar xBar) u} ⊆
      graphicalDeriv (solutionMap A C Q) pBar xBar u := by
  rintro v ⟨hvC, hvQ⟩
  let l : Filter (P × ℝ) := 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)
  have hQ_lim : Tendsto
      (fun q : P × ℝ ↦
        Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
          ENNReal.ofReal q.2) l (𝓝 0) := by
    have hinner := tendsto_infEDist_div_of_mem_interiorGraphicalDeriv hvQ
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
      rcases eq_top_or_lt_top ε with rfl | hlt
      · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
      · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hlt.ne), ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal hlt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hlt.ne)).2
          (half_lt_self (ENNReal.toReal_pos hε.ne' hlt.ne))
    have hr2 : 0 < r / 2 := half_pos hr_pos
    filter_upwards [fderiv_quotient_eventually_le (Q := Q) hA_fderiv u v hr2,
      hinner.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hr2))] with q hq1 hq2
    calc Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
            ENNReal.ofReal q.2
        ≤ ENNReal.ofReal (r / 2) +
            Metric.infEDist (A pBar xBar + q.2 • DA (u, v)) (Q (pBar + q.2 • q.1)) /
              ENNReal.ofReal q.2 := hq1
      _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add le_rfl hq2.le
      _ = ENNReal.ofReal r := by rw [← ENNReal.ofReal_add hr2.le hr2.le, add_halves]
      _ ≤ ε := hr_lt.le
  exact mem_graphicalDeriv_solutionMap_of_quotient_liminf hdata hgraph hC_lsc hQ_lsc hA_fderiv hdrc
    (liminf_add_eq_zero_of_tendsto_zero hQ_lim
      (mem_graphicalDeriv_iff_liminf_infEDist_eq_zero.mp hvC))

/-- Second inner approximation of `D_T S(p̄ | x̄)(u)` (`Theorem 3.7`, inclusion `(28)`):
`D°C(p̄ | x̄)(u) ∩ ∇A(p̄, x̄)(u, ·)⁻¹(D_T Q(p̄ | A(p̄, x̄))(u)) ⊆ D_T S(p̄ | x̄)(u)`. -/
theorem interiorGraphicalDeriv_inter_graphicalDeriv_subset_solutionMap {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : IsLowerSemicontinuousAtPt C pBar xBar)
    (hQ_lsc : IsLowerSemicontinuousAtPt Q pBar (A pBar xBar))
    {DA : P × X →L[ℝ] Y}
    (hA_fderiv : HasFDerivAt (fun z : P × X ↦ A z.1 z.2) DA (pBar, xBar))
    (hdrc : SatisfiesDRC A C Q pBar xBar) (u : P) :
    interiorGraphicalDeriv C pBar xBar u ∩
        {v : X | DA (u, v) ∈ graphicalDeriv Q pBar (A pBar xBar) u} ⊆
      graphicalDeriv (solutionMap A C Q) pBar xBar u := by
  rintro v ⟨hvC, hvQ⟩
  let l : Filter (P × ℝ) := 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)
  have hQ0_liminf := mem_graphicalDeriv_iff_liminf_infEDist_eq_zero.mp hvQ
  have hQ_liminf : Filter.liminf
      (fun q : P × ℝ ↦
        Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
          ENNReal.ofReal q.2) l = 0 := by
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hq_ev := fderiv_quotient_eventually_le (Q := Q) hA_fderiv u v (NNReal.coe_pos.mpr hε)
    have hle1 : Filter.liminf
        (fun q : P × ℝ ↦
          Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
            ENNReal.ofReal q.2) l ≤
        Filter.liminf
          (fun q : P × ℝ ↦
            (ε : ℝ≥0∞) +
              Metric.infEDist (A pBar xBar + q.2 • DA (u, v)) (Q (pBar + q.2 • q.1)) /
                ENNReal.ofReal q.2) l :=
      Filter.liminf_le_liminf (hq_ev.mono fun q hq ↦ by simpa using hq)
    exact hle1.trans (liminf_const_add_le (ε : ℝ≥0∞) hQ0_liminf)
  have hsum := liminf_add_eq_zero_of_tendsto_zero
    (tendsto_infEDist_div_of_mem_interiorGraphicalDeriv hvC) hQ_liminf
  have hsum_comm : Filter.liminf
      (fun q : P × ℝ ↦
        Metric.infEDist (A (pBar + q.2 • q.1) (xBar + q.2 • v)) (Q (pBar + q.2 • q.1)) /
            ENNReal.ofReal q.2 +
          Metric.infEDist (xBar + q.2 • v) (C (pBar + q.2 • q.1)) / ENNReal.ofReal q.2) l = 0 := by
    simpa only [add_comm] using hsum
  exact mem_graphicalDeriv_solutionMap_of_quotient_liminf hdata hgraph hC_lsc hQ_lsc
    hA_fderiv hdrc hsum_comm

/-- Closure refinement of the first inner approximation (`Remark 3.8`). -/
theorem closure_graphicalDeriv_inter_interiorGraphicalDeriv_subset_solutionMap {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : IsLowerSemicontinuousAtPt C pBar xBar)
    (hQ_lsc : IsLowerSemicontinuousAtPt Q pBar (A pBar xBar))
    {DA : P × X →L[ℝ] Y}
    (hA_fderiv : HasFDerivAt (fun z : P × X ↦ A z.1 z.2) DA (pBar, xBar))
    (hdrc : SatisfiesDRC A C Q pBar xBar) (u : P) :
    closure (graphicalDeriv C pBar xBar u ∩
        {v : X | DA (u, v) ∈ interiorGraphicalDeriv Q pBar (A pBar xBar) u}) ⊆
      graphicalDeriv (solutionMap A C Q) pBar xBar u :=
  (isClosed_graphicalDeriv (solutionMap A C Q) pBar xBar u).closure_subset_iff.mpr
    (graphicalDeriv_inter_interiorGraphicalDeriv_subset_solutionMap
      hdata hgraph hC_lsc hQ_lsc hA_fderiv hdrc u)

/-- Closure refinement of the second inner approximation (`Remark 3.8`). -/
theorem closure_interiorGraphicalDeriv_inter_graphicalDeriv_subset_solutionMap {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : IsLowerSemicontinuousAtPt C pBar xBar)
    (hQ_lsc : IsLowerSemicontinuousAtPt Q pBar (A pBar xBar))
    {DA : P × X →L[ℝ] Y}
    (hA_fderiv : HasFDerivAt (fun z : P × X ↦ A z.1 z.2) DA (pBar, xBar))
    (hdrc : SatisfiesDRC A C Q pBar xBar) (u : P) :
    closure (interiorGraphicalDeriv C pBar xBar u ∩
        {v : X | DA (u, v) ∈ graphicalDeriv Q pBar (A pBar xBar) u}) ⊆
      graphicalDeriv (solutionMap A C Q) pBar xBar u :=
  (isClosed_graphicalDeriv (solutionMap A C Q) pBar xBar u).closure_subset_iff.mpr
    (interiorGraphicalDeriv_inter_graphicalDeriv_subset_solutionMap
      hdata hgraph hC_lsc hQ_lsc hA_fderiv hdrc u)

/-! ### 8. Aubin Property Criterion via Problem Data Derivatives -/

/-- Openness/persistence of the Dual Regularity Condition (`DRC`): if `DRC` holds near `(p̄, x̄)`,
then `DRC` holds at every `(p, x)` in a neighborhood of `(p̄, x̄)`. -/
theorem satisfiesDRC_eventually_of_satisfiesDRC {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    {pBar : P} {xBar : X}
    (hdrc : SatisfiesDRC A C Q pBar xBar) :
    ∀ᶠ q : P × X in 𝓝 (pBar, xBar), SatisfiesDRC A C Q q.1 q.2 := by
  rcases hdrc with ⟨δ, hδ, hτ⟩
  have hnhds : Metric.ball pBar (δ / 2) ×ˢ Metric.ball xBar (δ / 2) ∈ 𝓝 (pBar, xBar) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self (half_pos hδ), Metric.mem_ball_self (half_pos hδ)⟩
  refine Filter.mem_of_superset hnhds fun ⟨p, x⟩ ⟨hp, hx⟩ ↦ ?_
  have hsubP : Metric.ball p (δ / 2) ⊆ Metric.ball pBar δ := fun p' hp' ↦ by
    rw [Metric.mem_ball] at hp hp' ⊢
    calc dist p' pBar ≤ dist p' p + dist p pBar := dist_triangle p' p pBar
      _ < δ / 2 + δ / 2 := add_lt_add hp' hp
      _ = δ := add_halves δ
  have hsubX : Metric.ball x (δ / 2) ⊆ Metric.ball xBar δ := fun x' hx' ↦ by
    rw [Metric.mem_ball] at hx hx' ⊢
    calc dist x' xBar ≤ dist x' x + dist x xBar := dist_triangle x' x xBar
      _ < δ / 2 + δ / 2 := add_lt_add hx' hx
      _ = δ := add_halves δ
  have hle_AQ : dualRegTauAQ A C Q pBar xBar δ ≤ dualRegTauAQ A C Q p x (δ / 2) := by
    refine sInf_le_sInf ?_
    rintro q ⟨p', x', yStar, xStarC, h1, hp', hx', h2, h3, h4, h5, rfl⟩
    exact ⟨p', x', yStar, xStarC, h1, hsubP hp', hsubX hx', h2, h3, h4, h5, rfl⟩
  have hle_C : dualRegTauC A C Q pBar xBar δ ≤ dualRegTauC A C Q p x (δ / 2) := by
    refine sInf_le_sInf ?_
    rintro q ⟨p', x', yStar, xStarC, h1, h2, hp', hx', h3, h4, h5, h6, rfl⟩
    exact ⟨p', x', yStar, xStarC, h1, h2, hsubP hp', hsubX hx', h3, h4, h5, h6, rfl⟩
  exact ⟨δ / 2, half_pos hδ, lt_of_lt_of_le hτ (min_le_min hle_AQ hle_C)⟩

/-- The problem-data derivative modulus `ℓ_{C, A, Q}(p̄, x̄)` in `Corollary 3.9`. -/
@[expose] noncomputable def dataDerivBound {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) : ℝ≥0∞ :=
  Filter.limsup
    (fun q : P × X ↦
      innerRadiusNorm (fun u : P ↦
        graphicalDeriv C q.1 q.2 u ∩
          {v : X | fderiv ℝ (fun z : P × X ↦ A z.1 z.2) (q.1, q.2) (u, v) ∈
            interiorGraphicalDeriv Q q.1 (A q.1 q.2) u}))
    (𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar))

theorem dataDerivBound_def {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) :
    dataDerivBound A C Q pBar xBar =
      Filter.limsup
        (fun q : P × X ↦
          innerRadiusNorm (fun u : P ↦
            graphicalDeriv C q.1 q.2 u ∩
              {v : X | fderiv ℝ (fun z : P × X ↦ A z.1 z.2) (q.1, q.2) (u, v) ∈
                interiorGraphicalDeriv Q q.1 (A q.1 q.2) u}))
        (𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar)) := rfl

@[simp, grind =]
theorem dataDerivBound_apply {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) :
    dataDerivBound A C Q pBar xBar =
      Filter.limsup
        (fun q : P × X ↦
          innerRadiusNorm (fun u : P ↦
            graphicalDeriv C q.1 q.2 u ∩
              {v : X | fderiv ℝ (fun z : P × X ↦ A z.1 z.2) (q.1, q.2) (u, v) ∈
                interiorGraphicalDeriv Q q.1 (A q.1 q.2) u}))
        (𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar)) := rfl

/-- Upper bound `lip S(p̄ | x̄) ≤ ℓ_{C, A, Q}(p̄, x̄)` on the Aubin Lipschitz modulus of `S`
(`Corollary 3.9`, inequality `(30)`). -/
theorem aubinBound_solutionMap_le {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : ∀ᶠ q : P × X in 𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar),
      IsLowerSemicontinuousAtPt C q.1 q.2)
    (hQ_lsc : ∀ᶠ q : P × X in 𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar),
      IsLowerSemicontinuousAtPt Q q.1 (A q.1 q.2))
    (hA_diff : ∀ᶠ q : P × X in 𝓝 (pBar, xBar),
      DifferentiableAt ℝ (fun z : P × X ↦ A z.1 z.2) q)
    (hdrc : SatisfiesDRC A C Q pBar xBar)
    (hclosed : ∃ W ∈ 𝓝 (pBar, xBar), IsClosed (SetValuedMap.graph (solutionMap A C Q) ∩ W)) :
    aubinBound (solutionMap A C Q) pBar xBar ≤ dataDerivBound A C Q pBar xBar := by
  have hev_inner : ∀ᶠ q : P × X in 𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar),
      innerRadiusNorm (graphicalDeriv (solutionMap A C Q) q.1 q.2) ≤
        innerRadiusNorm (fun u : P ↦
          graphicalDeriv C q.1 q.2 u ∩
            {v : X | fderiv ℝ (fun z : P × X ↦ A z.1 z.2) (q.1, q.2) (u, v) ∈
              interiorGraphicalDeriv Q q.1 (A q.1 q.2) u}) := by
    have hA_diff_w : ∀ᶠ q : P × X in 𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar),
        DifferentiableAt ℝ (fun z : P × X ↦ A z.1 z.2) q :=
      nhdsWithin_le_nhds hA_diff
    have hdrc_w : ∀ᶠ q : P × X in 𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar),
        SatisfiesDRC A C Q q.1 q.2 :=
      nhdsWithin_le_nhds (satisfiesDRC_eventually_of_satisfiesDRC hdrc)
    filter_upwards [self_mem_nhdsWithin, hC_lsc, hQ_lsc, hA_diff_w, hdrc_w] with
      q hq_graph hqC hqQ hqA hqdrc
    exact innerRadiusNorm_anti fun u _ ↦
      graphicalDeriv_inter_interiorGraphicalDeriv_subset_solutionMap
        hdata hq_graph hqC hqQ hqA.hasFDerivAt hqdrc u
  exact (aubinBound_le_liminf_innerRadiusNorm hgraph hclosed).trans
    (Filter.limsup_le_limsup hev_inner)

/-- Sufficient data-derivative condition for `S` to have the Aubin property at `(p̄, x̄)`:
if `ℓ_{C, A, Q}(p̄, x̄) < +∞`, then `HasAubinPropertyAt S p̄ x̄` (`Corollary 3.9`). -/
theorem hasAubinPropertyAt_solutionMap_of_derivBound {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : ∀ᶠ q : P × X in 𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar),
      IsLowerSemicontinuousAtPt C q.1 q.2)
    (hQ_lsc : ∀ᶠ q : P × X in 𝓝[SetValuedMap.graph (solutionMap A C Q)] (pBar, xBar),
      IsLowerSemicontinuousAtPt Q q.1 (A q.1 q.2))
    (hA_diff : ∀ᶠ q : P × X in 𝓝 (pBar, xBar),
      DifferentiableAt ℝ (fun z : P × X ↦ A z.1 z.2) q)
    (hdrc : SatisfiesDRC A C Q pBar xBar)
    (hclosed : ∃ W ∈ 𝓝 (pBar, xBar), IsClosed (SetValuedMap.graph (solutionMap A C Q) ∩ W))
    (hlt : dataDerivBound A C Q pBar xBar < ⊤) :
    HasAubinPropertyAt (solutionMap A C Q) pBar xBar :=
  hasAubinPropertyAt_of_aubinBound_lt_top hgraph hclosed
    ((aubinBound_solutionMap_le hdata hgraph hC_lsc hQ_lsc hA_diff hdrc hclosed).trans_lt hlt)

end

end Papers.arxiv_2608_28319
