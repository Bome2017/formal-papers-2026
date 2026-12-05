module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.CocycleCLT
public import PaperLib.Probability.RandomWalk.ProjectiveStationary
public import Papers.arxiv_2602_10949.Defs
public import Papers.arxiv_2602_10949.Moments
public import Papers.arxiv_2602_10949.SphericalStationary

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# General Cocycle and Leaky ReLU Limit Theorems

1-to-1 formalization of the abstract cocycle and positively homogeneous limit theorems in
Sections `section:CocycleLLN`, `section:CocyleCLT`, `Section:LLNPosHom`, `section:ProofExplicitLLN`,
and `section:ProofExplicitCLT` of `arXiv:2602.10949v2` (Kogler, Schwarz, Kittle, 2026), together
with a sharpness witness showing that zero CLT variance `γ = 0` is attained in `\label{GeneralCLT}`
for linear scaled-orthogonal weights (`not_generalCLT_pos_variance_orthogonal_linear`), proved
under standard Lean axioms.

- **Main declarations**: `semigroupPrefixProd`, `CocycleGeneralResult`, `StandardMatrixLLN`,
  `StandardMatrixLLN_mat`, `StandardLLNUniqueStat`, `StandardLLNUniqueStat_mat`,
  `CLTCocycleGeneral`, `posHomWalk`, `PositivelyHomLLN`, `UniqueStatLeakyReLULLN`,
  `UniqueStatLeakyReLULLN_mat`, `LemmaGeneralCLT`, `GeneralCLT`, `GeneralCLT_mat`,
  `GeneralCLT_variance_pos_of_exists_ne`, `not_generalCLT_pos_variance_orthogonal_linear`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{CocycleGeneralResult}`
  (`LLNandCLTProof.tex:121-133`), `\label{StandardMatrixLLN}` (`LLNandCLTProof.tex:140-147`),
  `\label{StandardLLNUniqueStat}` (`LLNandCLTProof.tex:160-161`), `\label{CLTCocycleGeneral}`
  (`LLNandCLTProof.tex:177-186`), `\label{PositivelyHomLLN}` (`LLNandCLTProof.tex:219-233`),
  `\label{UniqueStatLeakyReLULLN}` (`LLNandCLTProof.tex:261-272`), `\label{GeneralCLT}`
  (`LLNandCLTProof.tex:610-614`), `\label{LemmaGeneralCLT}` (`LLNandCLTProof.tex:624-629`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter
open scoped ENNReal NNReal Matrix MatrixGroups LinearAlgebra.Projectivization
  Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ
local notation "USphere[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. General Cocycle LLN, Linear Matrix LLN, and General Cocycle CLT -/

/-- Left-multiplied prefix product `ω (l - 1) * ⋯ * ω 0` in a semigroup `G` for `l ≥ 1`
(taking value `ω 0` at `l = 0`, as a general semigroup need not possess an identity). -/
@[expose] def semigroupPrefixProd {G : Type*} [Semigroup G] (ω : ℕ → G) : ℕ → G
  | 0 => ω 0
  | 1 => ω 0
  | l + 2 => ω (l + 1) * semigroupPrefixProd ω (l + 1)

theorem semigroupPrefixProd_zero {G : Type*} [Semigroup G] (ω : ℕ → G) :
    semigroupPrefixProd ω 0 = ω 0 := rfl

@[simp, grind =] theorem semigroupPrefixProd_one {G : Type*} [Semigroup G] (ω : ℕ → G) :
    semigroupPrefixProd ω 1 = ω 0 := rfl

@[simp, grind =] theorem semigroupPrefixProd_succ_succ {G : Type*} [Semigroup G] (ω : ℕ → G)
    (l : ℕ) : semigroupPrefixProd ω (l + 2) = ω (l + 1) * semigroupPrefixProd ω (l + 1) := rfl

theorem semigroupPrefixProd_add_one {G : Type*} [Semigroup G] (ω : ℕ → G) {l : ℕ}
    (hl : 1 ≤ l) : semigroupPrefixProd ω (l + 1) = ω l * semigroupPrefixProd ω l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rfl

theorem semigroupPrefixProd_eq_prefixProd {G : Type*} [Monoid G] (ω : ℕ → G) {l : ℕ}
    (hl : 1 ≤ l) : semigroupPrefixProd ω l = prefixProd ω l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [semigroupPrefixProd_succ_succ, ih (Nat.le_add_left 1 k)]; rfl

theorem continuous_semigroupPrefixProd {G : Type*} [Semigroup G] [TopologicalSpace G]
    [ContinuousMul G] : ∀ l : ℕ, Continuous (fun ω : ℕ → G ↦ semigroupPrefixProd ω l)
  | 0 => continuous_apply 0
  | 1 => continuous_apply 0
  | l + 2 => (continuous_apply (l + 1)).mul (continuous_semigroupPrefixProd (l + 1))

section SemigroupBridge

private inductive AdjoinOne (G : Type*)
  | one : AdjoinOne G
  | of : G → AdjoinOne G

private def adjoinOneToSum {G : Type*} : AdjoinOne G → Unit ⊕ G
  | .one => Sum.inl ()
  | .of g => Sum.inr g

private local instance instTopologicalSpaceAdjoinOne {G : Type*} [TopologicalSpace G] :
    TopologicalSpace (AdjoinOne G) :=
  TopologicalSpace.induced adjoinOneToSum inferInstance

private def adjoinOneOfSum {G : Type*} : Unit ⊕ G → AdjoinOne G
  | Sum.inl () => .one
  | Sum.inr g => .of g

private def adjoinOneHomeomorphSum (G : Type*) [TopologicalSpace G] :
    AdjoinOne G ≃ₜ Unit ⊕ G where
  toFun := adjoinOneToSum
  invFun := adjoinOneOfSum
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | g <;> rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    have h : adjoinOneToSum ∘ (adjoinOneOfSum (G := G)) = id := by
      ext x; rcases x with ⟨⟩ | g <;> rfl
    rw [h]; exact continuous_id

private lemma continuous_adjoinOne_of {G : Type*} [TopologicalSpace G] :
    Continuous (AdjoinOne.of : G → AdjoinOne G) :=
  (adjoinOneHomeomorphSum G).symm.continuous.comp continuous_inr

private lemma continuous_adjoinOne_prod {G Y Z : Type*} [TopologicalSpace G]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : AdjoinOne G × Y → Z}
    (h1 : Continuous fun y : Y ↦ f (.one, y))
    (h2 : Continuous fun p : G × Y ↦ f (.of p.1, p.2)) : Continuous f := by
  let e : AdjoinOne G × Y ≃ₜ (Unit × Y) ⊕ (G × Y) :=
    ((adjoinOneHomeomorphSum G).prodCongr (Homeomorph.refl Y)).trans
      Homeomorph.sumProdDistrib
  have heq : f = (f ∘ e.symm) ∘ e := funext fun p ↦ congrArg f (e.symm_apply_apply p).symm
  rw [heq]
  exact (continuous_sum_dom.mpr ⟨h1.comp continuous_snd, h2⟩).comp e.continuous

private local instance instMeasurableSpaceAdjoinOne {G : Type*} [TopologicalSpace G] :
    MeasurableSpace (AdjoinOne G) := borel (AdjoinOne G)

private local instance instBorelSpaceAdjoinOne {G : Type*} [TopologicalSpace G] :
    BorelSpace (AdjoinOne G) := ⟨rfl⟩

private local instance instMonoidAdjoinOne {G : Type*} [Semigroup G] : Monoid (AdjoinOne G) where
  mul | .one, b => b | a, .one => a | .of g₁, .of g₂ => .of (g₁ * g₂)
  one := .one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> try rfl
    exact congrArg AdjoinOne.of (mul_assoc _ _ _)

private local instance instMulActionAdjoinOne {G X : Type*} [Semigroup G] [SMul G X]
    [IsScalarTower G G X] : MulAction (AdjoinOne G) X where
  smul | .one, x => x | .of g, x => g • x
  one_smul _ := rfl
  mul_smul a b x := by
    cases a with
    | one => rfl
    | of g₁ => cases b with | one => rfl | of g₂ => exact smul_assoc g₁ g₂ x

private local instance instContinuousSMulAdjoinOne {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] [IsScalarTower G G X] [ContinuousSMul G X] :
    ContinuousSMul (AdjoinOne G) X where
  continuous_smul := continuous_adjoinOne_prod continuous_id continuous_smul

private lemma prefixProd_adjoinOne_of {G : Type*} [Semigroup G] (ω : ℕ → G) {l : ℕ}
    (hl : 1 ≤ l) :
    prefixProd (fun k ↦ AdjoinOne.of (ω k)) l = AdjoinOne.of (semigroupPrefixProd ω l) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixProd_succ, ih (Nat.le_add_left 1 k), semigroupPrefixProd_succ_succ]; rfl

private lemma measurePreserving_adjoinOnePi {G : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (ω : ℕ → G) (k : ℕ) ↦ AdjoinOne.of (ω k))
      (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ μ.map (AdjoinOne.of : G → AdjoinOne G)) := by
  have hof_meas : Measurable (AdjoinOne.of : G → AdjoinOne G) := continuous_adjoinOne_of.measurable
  let _ : IsProbabilityMeasure (μ.map (AdjoinOne.of : G → AdjoinOne G)) :=
    (Measure.isProbabilityMeasure_map_iff hof_meas.aemeasurable).2 inferInstance
  let φ : (ℕ → G) → (ℕ → AdjoinOne G) := fun ω k ↦ AdjoinOne.of (ω k)
  have hmeas : Measurable φ := Measurable.of_eval fun k ↦ hof_meas.comp (measurable_pi_apply k)
  refine ⟨hmeas, Measure.eq_infinitePi (fun _ ↦ μ.map AdjoinOne.of) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  have hpre : φ ⁻¹' (Set.pi (s : Set ℕ) t) =
      Set.pi (s : Set ℕ) (fun k ↦ AdjoinOne.of ⁻¹' t k) := by ext ω; simp [φ]
  rw [hpre, Measure.infinitePi_pi (fun _ ↦ μ) fun k _ ↦ hof_meas (ht k)]
  exact Finset.prod_congr rfl fun k _ ↦ (Measure.map_apply hof_meas (ht k)).symm

private lemma actionConv_adjoinOne_map {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [IsScalarTower G G X] [ContinuousSMul G X]
    (μ : Measure G) (ν : Measure X) [IsProbabilityMeasure ν] :
    actionConv (μ.map (AdjoinOne.of : G → AdjoinOne G)) ν = actionConv μ ν := by
  have hof_meas : Measurable (AdjoinOne.of : G → AdjoinOne G) := continuous_adjoinOne_of.measurable
  rw [actionConv_def, actionConv_def]
  have hprod : (μ.map (AdjoinOne.of : G → AdjoinOne G)).prod ν =
      (μ.prod ν).map (Prod.map (AdjoinOne.of : G → AdjoinOne G) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map (μa := μ) (μc := ν) hof_meas
      measurable_id
  rw [hprod, Measure.map_map measurable_action_uncurry (hof_meas.prodMap measurable_id)]; rfl

private lemma hasUniqueActionStationaryProb_adjoinOne_iff {G X : Type*} [Semigroup G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [SMul G X]
    [IsScalarTower G G X] [ContinuousSMul G X] (μ : Measure G) :
    HasUniqueActionStationaryProb (μ.map (AdjoinOne.of : G → AdjoinOne G)) X ↔
      HasUniqueActionStationaryProb μ X := by
  simp_rw [hasUniqueActionStationaryProb_iff, isActionStationary_iff]
  constructor
  · rintro ⟨ν, hν_prob, hν_stat, hunique⟩
    have _ : IsProbabilityMeasure ν := hν_prob
    refine ⟨ν, hν_prob, (actionConv_adjoinOne_map μ ν).symm.trans hν_stat, fun ν' hp hs ↦ ?_⟩
    have _ : IsProbabilityMeasure ν' := hp
    exact hunique ν' hp ((actionConv_adjoinOne_map μ ν').trans hs)
  · rintro ⟨ν, hν_prob, hν_stat, hunique⟩
    have _ : IsProbabilityMeasure ν := hν_prob
    refine ⟨ν, hν_prob, (actionConv_adjoinOne_map μ ν).trans hν_stat, fun ν' hp hs ↦ ?_⟩
    have _ : IsProbabilityMeasure ν' := hp
    exact hunique ν' hp ((actionConv_adjoinOne_map μ ν').symm.trans hs)

private def extendCocycle {G X : Type*} (c : G → X → ℝ) : AdjoinOne G → X → ℝ
  | .one, _ => 0
  | .of g, x => c g x

private lemma isAdditiveCocycle_extendCocycle {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] [IsScalarTower G G X] {c : G → X → ℝ}
    (hc : IsAdditiveCocycle c) : IsAdditiveCocycle (extendCocycle c) where
  continuous_uncurry := continuous_adjoinOne_prod continuous_const hc.continuous_uncurry
  map_mul g₁ g₂ x := by
    cases g₁ with
    | one =>
      cases g₂ with
      | one => change (0 : ℝ) = 0 + 0; rw [add_zero]
      | of h₂ => change c h₂ x = 0 + c h₂ x; rw [zero_add]
    | of h₁ =>
      cases g₂ with
      | one => change c h₁ x = c h₁ x + 0; rw [add_zero]
      | of h₂ => exact hc.map_mul h₁ h₂ x

private lemma continuous_cocycleSupNorm {G X : Type*} [Mul G] [SMul G X] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] {c : G → X → ℝ} (hc : IsAdditiveCocycle c) :
    Continuous (cocycleSupNorm c) := by
  have hcomp : cocycleSupNorm c = fun g ↦ ⨆ x : X, |c g x| := funext (cocycleSupNorm_def _)
  rw [hcomp]
  simpa only [image_univ, sSup_range] using isCompact_univ.continuous_sSup hc.continuous_uncurry.abs

private lemma cocycleAverage_extendCocycle {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SMul G X] [IsScalarTower G G X]
    (μ : Measure G) {c : G → X → ℝ} (hc : IsAdditiveCocycle c) (x : X) :
    cocycleAverage (μ.map (AdjoinOne.of : G → AdjoinOne G)) (extendCocycle c) x =
      cocycleAverage μ c x := by
  have hc' := isAdditiveCocycle_extendCocycle hc
  rw [cocycleAverage_def, cocycleAverage_def,
    integral_map continuous_adjoinOne_of.measurable.aemeasurable
      (hc'.continuous_left x).measurable.aestronglyMeasurable]
  rfl

/-- **Theorem `\label{CocycleGeneralResult}` (`LLNandCLTProof.tex:121-133`)**: Benoist–Quint Law of
Large Numbers for continuous additive cocycles of a topological semigroup action with `L¹(μ)`
supremum norm and unique stationary measure. -/
theorem CocycleGeneralResult {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [IsScalarTower G G X] [ContinuousSMul G X]
    {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (hint : Integrable (cocycleSupNorm c) μ) :
    let lam := cocycleLyapunovExponent μ ν c
    (∀ x : X, ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
      Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * c (semigroupPrefixProd ω l) x) atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x : X, ∫ ω,
        |(1 / (l : ℝ)) * c (semigroupPrefixProd ω l) x - lam|
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) atTop (𝓝 0) := by
  intro lam
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  let μ' : Measure (AdjoinOne G) := μ.map AdjoinOne.of
  have hof_meas : Measurable (AdjoinOne.of : G → AdjoinOne G) := continuous_adjoinOne_of.measurable
  have _ : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff hof_meas.aemeasurable).2 inferInstance
  have hc' : IsAdditiveCocycle (extendCocycle c) := isAdditiveCocycle_extendCocycle hc
  have hunique' : HasUniqueActionStationaryProb μ' X :=
    (hasUniqueActionStationaryProb_adjoinOne_iff μ).mpr hunique
  have hν' : IsActionStationary μ' ν := by
    rw [isActionStationary_iff, actionConv_adjoinOne_map]; exact hν
  have hint' : Integrable (cocycleSupNorm (extendCocycle c)) μ' := (integrable_map_measure
    (continuous_cocycleSupNorm hc').measurable.aestronglyMeasurable hof_meas.aemeasurable).mpr hint
  have hlln := cocycle_lln_ae_and_iSup_L1 hunique' hν' hc' hint'
  have hlam : cocycleLyapunovExponent μ' ν (extendCocycle c) = lam := by
    simp only [lam, cocycleLyapunovExponent_def]
    exact integral_congr_ae (.of_forall fun x ↦ cocycleAverage_extendCocycle μ hc x)
  have hmp := measurePreserving_adjoinOnePi μ
  refine ⟨fun x ↦ ?_, ?_⟩
  · filter_upwards [hmp.quasiMeasurePreserving.ae (hlln.1 x)] with ω hω
    rw [← hlam]
    refine hω.congr' (eventually_ge_atTop 1 |>.mono fun l hl ↦ ?_)
    dsimp only; rw [one_div, prefixProd_adjoinOne_of ω hl]; rfl
  · rw [← hlam]
    refine hlln.2.congr' (eventually_ge_atTop 1 |>.mono fun l hl ↦ ?_)
    dsimp only; congr 1; funext x
    have hm_int : Measurable (fun ω' : ℕ → AdjoinOne G ↦
        |(l : ℝ)⁻¹ * extendCocycle c (prefixProd ω' l) x -
          cocycleLyapunovExponent μ' ν (extendCocycle c)|) :=
      ((measurable_const.mul (hc'.measurable_comp_prefixProd x l)).sub measurable_const).norm
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_int.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [one_div, prefixProd_adjoinOne_of ω hl]; rfl

private lemma matrixNormMax_eq_matrixBidirNorm {d : ℕ} (W : GLMat[d]) :
    matrixNormMax W = matrixBidirNorm W := by
  rw [matrixNormMax_def, matrixBidirNorm_def, euclidOpNorm_def, euclidOpNorm_def]
  congr 1

private lemma matrixPrefixProd_gl {d : ℕ} (ω : ℕ → GLMat[d]) (l : ℕ) :
    matrixPrefixProd (fun k ↦ (ω k : Mat[d])) l = ((prefixProd ω l : GLMat[d]) : Mat[d]) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change (ω l : Mat[d]) * matrixPrefixProd (fun k ↦ (ω k : Mat[d])) l = _
    rw [ih, prefixProd_succ, Units.val_mul]

private lemma linearMatrixWalk_ne_zero {d : ℕ} {x₀ : Euc[d]} (hx₀ : x₀ ≠ 0)
    (ω : ℕ → GLMat[d]) (l : ℕ) :
    linearMatrixWalk x₀ (fun k ↦ (ω k : Mat[d])) l ≠ 0 := by
  rw [linearMatrixWalk_apply, matrixPrefixProd_gl]
  exact matAct_generalLinearGroup_ne_zero (prefixProd ω l) hx₀

private lemma nonempty_projective_fin (d : ℕ) [NeZero d] : Nonempty (ℙ ℝ (Fin d → ℝ)) :=
  ⟨Projectivization.mk ℝ (Pi.single (0 : Fin d) (1 : ℝ)) fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (0 : Fin d))⟩

private lemma projectiveNormCocycle_prefixProd_eq {d : ℕ} {x₀ : Euc[d]} (hx₀ : x₀ ≠ 0)
    (ω : ℕ → GLMat[d]) (l : ℕ) :
    projectiveNormCocycle d (prefixProd ω l)
      (Projectivization.mk ℝ x₀.ofLp (by simpa [WithLp.ofLp_eq_zero] using hx₀)) =
      Real.log ‖linearMatrixWalk x₀ (fun k ↦ (ω k : Mat[d])) l‖ - Real.log ‖x₀‖ := by
  have hY_ne : linearMatrixWalk x₀ (fun k ↦ (ω k : Mat[d])) l ≠ 0 :=
    linearMatrixWalk_ne_zero hx₀ ω l
  rw [projectiveNormCocycle_mk, linearMatrixWalk_apply, matrixPrefixProd_gl]
  have heq : WithLp.toLp 2 (((prefixProd ω l : GLMat[d]) : Mat[d]) *ᵥ x₀.ofLp) =
      matAct ((prefixProd ω l : GLMat[d]) : Mat[d]) x₀ := by
    ext i; rfl
  have htoLp : WithLp.toLp 2 x₀.ofLp = x₀ := rfl
  rw [heq, htoLp]
  have hact_ne : matAct ((prefixProd ω l : GLMat[d]) : Mat[d]) x₀ ≠ 0 :=
    matAct_generalLinearGroup_ne_zero (prefixProd ω l) hx₀
  exact Real.log_div (norm_ne_zero_iff.mpr hact_ne) (norm_ne_zero_iff.mpr hx₀)

private lemma continuous_matAct_pair (d : ℕ) :
    Continuous (fun p : Mat[d] × Euc[d] ↦ matAct p.1 p.2) := by
  have h : Continuous (fun p : Mat[d] × Euc[d] ↦ WithLp.toLp 2 fun i : Fin d ↦
      ∑ j : Fin d, p.1 i j * p.2.ofLp j) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)
  have heq : (fun p : Mat[d] × Euc[d] ↦ matAct p.1 p.2) =
      fun p : Mat[d] × Euc[d] ↦
        WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, p.1 i j * p.2.ofLp j := by
    ext p i; rfl
  rwa [heq]

private lemma measurable_linearMatrixWalk {d : ℕ} (x₀ : Euc[d]) (l : ℕ) :
    Measurable (fun ω : ℕ → Mat[d] ↦ linearMatrixWalk x₀ ω l) := by
  have hprod : Measurable (fun ω : ℕ → Mat[d] ↦ matrixPrefixProd ω l) := by
    induction l with
    | zero => exact measurable_const
    | succ l ih => exact (measurable_pi_apply l).mul ih
  have hm : Measurable (fun ω : ℕ → Mat[d] ↦ WithLp.toLp 2 fun i : Fin d ↦
      ∑ j : Fin d, matrixPrefixProd ω l i j * x₀.ofLp j) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum _ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hprod).mul measurable_const)
  have heq : (fun ω : ℕ → Mat[d] ↦ linearMatrixWalk x₀ ω l) =
      fun ω : ℕ → Mat[d] ↦
        WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, matrixPrefixProd ω l i j * x₀.ofLp j := by
    ext ω i; rfl
  rwa [heq]

private lemma measurePreserving_glPath {d : ℕ} {μ : Measure Mat[d]}
    [IsProbabilityMeasure μ] (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0) :
    MeasurePreserving (fun (ω : ℕ → GLMat[d]) (k : ℕ) ↦ (ω k : Mat[d]))
      (Measure.infinitePi fun _ : ℕ ↦ matrixToGLMeasure μ) (matrixPathMeasure μ) := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
    isProbabilityMeasure_matrixToGLMeasure hae
  let φ : (ℕ → GLMat[d]) → (ℕ → Mat[d]) := fun ω k ↦ (ω k : Mat[d])
  have hmeas : Measurable φ :=
    Measurable.of_eval fun k ↦ Units.continuous_val.measurable.comp (measurable_pi_apply k)
  refine ⟨hmeas, ?_⟩
  rw [matrixPathMeasure_def]
  refine Measure.eq_infinitePi (fun _ ↦ μ) fun s t ht ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  have hpre : φ ⁻¹' (Set.pi (s : Set ℕ) t) =
      Set.pi (s : Set ℕ) (fun k ↦ (Units.val : GLMat[d] → Mat[d]) ⁻¹' t k) := by
    ext ω; simp [φ]
  rw [hpre, Measure.infinitePi_pi (fun _ ↦ matrixToGLMeasure μ) fun k _ ↦
    Units.continuous_val.measurable (ht k)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Measure.map_apply Units.continuous_val.measurable (ht k), matrixToGLMeasure_map_val hae]

/-- **Corollary `\label{StandardMatrixLLN}` (`LLNandCLTProof.tex:140-147`)**: Law of Large
Numbers for linear random matrix products `Y_l = W_l ⋯ W_1 x₀` when `log N(W) ∈ L¹(μ)` and
`μ` admits a unique stationary measure on `ℙℝ^d`. -/
theorem StandardMatrixLLN {d : ℕ} [NeZero d] (μ : Measure GLMat[d]) [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ (ℙ ℝ (Fin d → ℝ)))
    (hint : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) μ) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖linearMatrixWalk x₀ (fun k ↦ (ω k : Mat[d])) l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk x₀.1 (fun k ↦ (ω k : Mat[d])) l‖ -
          Real.log ‖x₀.1‖) - lam|
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) atTop (𝓝 0) := by
  have : Nonempty (ℙ ℝ (Fin d → ℝ)) := nonempty_projective_fin d
  have h_un := hunique
  obtain ⟨ν, hν_prob, hν_stat, _⟩ := hunique
  have hint' : Integrable (cocycleSupNorm (projectiveNormCocycle d)) μ :=
    integrable_cocycleSupNorm_projectiveNormCocycle
      (hint.congr (.of_forall fun W ↦ congrArg Real.log (matrixNormMax_eq_matrixBidirNorm W)))
  have hlln := cocycle_lln_ae_and_iSup_L1 h_un hν_stat
    (isAdditiveCocycle_projectiveNormCocycle d) hint'
  refine ⟨cocycleLyapunovExponent μ ν (projectiveNormCocycle d), fun x₀ hx₀ ↦ ?_, ?_⟩
  · have hx0_lp : x₀.ofLp ≠ 0 := by simpa [WithLp.ofLp_eq_zero] using hx₀
    let p : ℙ ℝ (Fin d → ℝ) := Projectivization.mk ℝ x₀.ofLp hx0_lp
    have hae := hlln.1 p
    have hconst : Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖x₀‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log ‖x₀‖)
    filter_upwards [hae] with ω hω
    have hadd := hω.add hconst
    rw [add_zero] at hadd
    refine hadd.congr (fun l ↦ ?_)
    rw [one_div, projectiveNormCocycle_prefixProd_eq hx₀ ω l]
    ring
  · refine hlln.2.congr fun l ↦ ?_
    refine congrArg sSup (Set.ext fun y ↦ ?_)
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨WithLp.toLp 2 p.rep,
        by simpa [WithLp.toLp_eq_zero] using p.rep_ne_zero⟩, ?_⟩
      have hmk : Projectivization.mk ℝ (WithLp.toLp 2 p.rep).ofLp
          (by simpa [WithLp.toLp_eq_zero] using p.rep_ne_zero) = p := Projectivization.mk_rep p
      have hcoc (ω : ℕ → GLMat[d]) : projectiveNormCocycle d (prefixProd ω l) p =
          Real.log ‖linearMatrixWalk (WithLp.toLp 2 p.rep) (fun k ↦ (ω k : Mat[d])) l‖ -
            Real.log ‖WithLp.toLp 2 p.rep‖ := by
        conv_lhs => rw [← hmk]
        exact projectiveNormCocycle_prefixProd_eq
          (by simpa [WithLp.toLp_eq_zero] using p.rep_ne_zero) ω l
      dsimp only; congr 1; funext ω; rw [one_div, hcoc]
    · rintro ⟨x₀, rfl⟩
      refine ⟨Projectivization.mk ℝ x₀.1.ofLp (by simpa [WithLp.ofLp_eq_zero] using x₀.2), ?_⟩
      dsimp only; congr 1; funext ω; rw [one_div, projectiveNormCocycle_prefixProd_eq x₀.2 ω l]

/-- `Mat[d]`-measure wrapper for `StandardMatrixLLN`. -/
theorem StandardMatrixLLN_mat {d : ℕ} [NeZero d] (μ : Measure Mat[d]) [IsProbabilityMeasure μ]
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0)
    (hunique : HasUniqueActionStationaryProb (matrixToGLMeasure μ) (ℙ ℝ (Fin d → ℝ)))
    (hint : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) (matrixToGLMeasure μ)) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖linearMatrixWalk x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|
        ∂(matrixPathMeasure μ)) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
    isProbabilityMeasure_matrixToGLMeasure hae
  obtain ⟨lam, hae_gl, hL1_gl⟩ := StandardMatrixLLN (matrixToGLMeasure μ) hunique hint
  have hmp := measurePreserving_glPath hae
  refine ⟨lam, fun x₀ hx₀ ↦ ?_, ?_⟩
  · have hmeas_tend : MeasurableSet {ω : ℕ → Mat[d] |
        Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖linearMatrixWalk x₀ ω l‖)
          atTop (𝓝 lam)} :=
      measurableSet_tendsto_fun (fun l ↦
        measurable_const.mul ((measurable_linearMatrixWalk x₀ l).norm.log)) measurable_const
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hmeas_tend]
    exact hae_gl x₀ hx₀
  · refine hL1_gl.congr fun l ↦ ?_
    congr 1; funext x₀
    have hm_int : Measurable (fun ω : ℕ → Mat[d] ↦
        |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|) :=
      ((measurable_const.mul
        (((measurable_linearMatrixWalk x₀.1 l).norm.log).sub measurable_const)).sub
        measurable_const).norm
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_int.aestronglyMeasurable]

/-- **Proposition `\label{StandardLLNUniqueStat}` (`LLNandCLTProof.tex:160-161`)**: if `μ` on
`GL_d(ℝ)` has `μ.map Units.val ≪ volume`, then `μ` has a unique stationary probability measure on
`ℙℝ^d`, and if `log N(W) ∈ L¹(μ)`, then the conclusion of `StandardMatrixLLN` holds. -/
theorem StandardLLNUniqueStat {d : ℕ} [NeZero d] (μ : Measure GLMat[d]) [IsProbabilityMeasure μ]
    (hAC : μ.map (Units.val : GLMat[d] → Mat[d]) ≪ (volume : Measure Mat[d])) :
    HasUniqueActionStationaryProb μ (ℙ ℝ (Fin d → ℝ)) ∧
      (Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) μ →
        ∃ lam : ℝ,
          (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
            Tendsto (fun l : ℕ ↦
              (1 / (l : ℝ)) * Real.log ‖linearMatrixWalk x₀ (fun k ↦ (ω k : Mat[d])) l‖)
              atTop (𝓝 lam)) ∧
          Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
            |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk x₀.1 (fun k ↦ (ω k : Mat[d])) l‖ -
              Real.log ‖x₀.1‖) - lam|
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) atTop (𝓝 0)) :=
  let hu := hasUniqueActionStationaryProb_projective_of_absolutelyContinuous hAC
  ⟨hu, fun hint ↦ StandardMatrixLLN μ hu hint⟩

/-- `Mat[d]`-measure wrapper for `StandardLLNUniqueStat`. -/
theorem StandardLLNUniqueStat_mat {d : ℕ} [NeZero d] (μ : Measure Mat[d]) [IsProbabilityMeasure μ]
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0)
    (hAC : μ ≪ (volume : Measure Mat[d]))
    (hint : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) (matrixToGLMeasure μ)) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖linearMatrixWalk x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖linearMatrixWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|
        ∂(matrixPathMeasure μ)) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
    isProbabilityMeasure_matrixToGLMeasure hae
  have hAC_gl : (matrixToGLMeasure μ).map (Units.val : GLMat[d] → Mat[d]) ≪
      (volume : Measure Mat[d]) := by
    rw [matrixToGLMeasure_map_val hae]; exact hAC
  exact StandardMatrixLLN_mat μ hae
    (hasUniqueActionStationaryProb_projective_of_absolutelyContinuous hAC_gl) hint

/-- **Theorem `\label{CLTCocycleGeneral}` (`LLNandCLTProof.tex:177-186`)**: Benoist–Quint
Central Limit Theorem for centerable continuous additive cocycles of a topological semigroup
action with `L²(μ)` supremum norm. -/
theorem CLTCocycleGeneral {G X : Type*} [Semigroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [IsScalarTower G G X] [ContinuousSMul G X]
    {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {c : G → X → ℝ} (hc : IsAdditiveCocycle c)
    {lam : ℝ} (hcent : IsCenterableWith μ c lam)
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c g ^ 2) μ) :
    ∃ γ : ℝ≥0, ∀ x : X, TendstoInDistribution
      (fun (l : ℕ) (ω : ℕ → G) ↦
        (c (semigroupPrefixProd ω l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ))
      atTop (id : ℝ → ℝ) (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ))
      (gaussianReal 0 γ) := by
  have ⟨ν, hν_prob, hν_stat, _⟩ := hunique
  have _ : IsProbabilityMeasure ν := hν_prob
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  obtain ⟨c₀, ψ, hc₀, hdrift, hdecomp⟩ := hcent
  let μ' : Measure (AdjoinOne G) := μ.map AdjoinOne.of
  have hof_meas : Measurable (AdjoinOne.of : G → AdjoinOne G) := continuous_adjoinOne_of.measurable
  have _ : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff hof_meas.aemeasurable).2 inferInstance
  have hc' : IsAdditiveCocycle (extendCocycle c) := isAdditiveCocycle_extendCocycle hc
  have hc₀' : IsAdditiveCocycle (extendCocycle c₀) := isAdditiveCocycle_extendCocycle hc₀
  have hunique' : HasUniqueActionStationaryProb μ' X :=
    (hasUniqueActionStationaryProb_adjoinOne_iff μ).mpr hunique
  have hν' : IsActionStationary μ' ν := by
    rw [isActionStationary_iff, actionConv_adjoinOne_map]; exact hν_stat
  have hdrift' : HasConstantDrift μ' (extendCocycle c₀) lam := fun x ↦ by
    rw [cocycleAverage_extendCocycle μ hc₀ x]; exact hdrift x
  have hdecomp' : ∀ g' x, extendCocycle c g' x = extendCocycle c₀ g' x + ψ x - ψ (g' • x) :=
    fun g' x ↦ match g' with
    | .one => by change (0 : ℝ) = 0 + ψ x - ψ x; ring
    | .of g => hdecomp g x
  have hint2' : Integrable (fun g' ↦ cocycleSupNorm (extendCocycle c) g' ^ 2) μ' :=
    (integrable_map_measure
      ((continuous_cocycleSupNorm hc').pow 2).measurable.aestronglyMeasurable
      hof_meas.aemeasurable).mpr hint2
  let v : ℝ≥0 := ⟨cocycleCenterVariance μ' ν (extendCocycle c₀) lam,
    cocycleCenterVariance_nonneg μ' ν (extendCocycle c₀) lam⟩
  refine ⟨v, fun x ↦ ?_⟩
  have hclt' : TendstoInDistribution _ atTop (id : ℝ → ℝ) _ (gaussianReal 0 v) :=
    cocycle_clt_of_centerable_decomp hunique' hν' hc' hc₀' hdrift' ψ hdecomp' hint2' x
  have hmp := measurePreserving_adjoinOnePi μ
  let φ : (ℕ → G) → (ℕ → AdjoinOne G) := fun ω k ↦ AdjoinOne.of (ω k)
  let F : ℕ → (ℕ → G) → ℝ := fun l ω ↦
    (c (semigroupPrefixProd ω l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ)
  let F' : ℕ → (ℕ → AdjoinOne G) → ℝ := fun l ω' ↦
    (extendCocycle c (prefixProd ω' l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ)
  have hF_eq (l : ℕ) : F l = F' l ∘ φ := by
    funext ω; cases l with
    | zero => simp only [F, F', Function.comp_apply, Nat.cast_zero, Real.sqrt_zero, div_zero]
    | succ k =>
      change (c (semigroupPrefixProd ω (k + 1)) x - ((k + 1 : ℕ) : ℝ) * lam) /
          Real.sqrt ((k + 1 : ℕ) : ℝ) =
        (extendCocycle c (prefixProd (fun m ↦ AdjoinOne.of (ω m)) (k + 1)) x -
          ((k + 1 : ℕ) : ℝ) * lam) / Real.sqrt ((k + 1 : ℕ) : ℝ)
      rw [prefixProd_adjoinOne_of ω (Nat.succ_pos k)]; rfl
  have hF'_meas (l : ℕ) : Measurable (F' l) :=
    ((hc'.measurable_comp_prefixProd x l).sub measurable_const).div_const _
  have hF_aemeas (l : ℕ) : AEMeasurable (F l) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    rw [hF_eq l]; exact ((hF'_meas l).comp hmp.measurable).aemeasurable
  refine ⟨hF_aemeas, hclt'.aemeasurable_limit, hclt'.tendsto.congr fun l ↦ Subtype.ext ?_⟩
  change (Measure.infinitePi fun _ : ℕ ↦ μ').map (F' l) =
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (F l)
  rw [hF_eq l, ← hmp.map_eq, Measure.map_map (hF'_meas l) hmp.measurable]

end SemigroupBridge

/-! ### 2. Law of Large Numbers for Positively Homogeneous Maps and Leaky ReLU Networks -/

/-- Recursive trajectory `X_l = ω (l - 1) (⋯ (ω 0 x₀))` of a sequence of `PosHomMap d` maps. -/
@[expose] def posHomWalk {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → PosHomMap d) : ℕ → Euc[d]
  | 0 => x₀
  | l + 1 => ω l (posHomWalk x₀ ω l)

@[simp, grind =] theorem posHomWalk_zero {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → PosHomMap d) :
    posHomWalk x₀ ω 0 = x₀ := rfl

@[simp, grind =] theorem posHomWalk_succ {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → PosHomMap d) (l : ℕ) :
    posHomWalk x₀ ω (l + 1) = ω l (posHomWalk x₀ ω l) := rfl

theorem posHomWalk_def {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → PosHomMap d) :
    posHomWalk x₀ ω = fun l ↦ Nat.rec x₀ (fun k prev ↦ ω k prev) l := by
  funext l; induction l with
  | zero => rfl
  | succ l ih => rw [posHomWalk_succ, ih]

theorem posHomWalk_eq_prefixProd_apply {d : ℕ} (x₀ : Euc[d]) (ω : ℕ → PosHomMap d) (l : ℕ) :
    posHomWalk x₀ ω l = (prefixProd ω l) x₀ := by
  induction l with
  | zero => simp
  | succ l ih => rw [posHomWalk_succ, ih, prefixProd_succ, PosHomMap.mul_apply]

private lemma posHomWalk_ne_zero {d : ℕ} {x₀ : Euc[d]} (hx₀ : x₀ ≠ 0)
    (ω : ℕ → PosHomMap d) (l : ℕ) : posHomWalk x₀ ω l ≠ 0 := by
  rw [posHomWalk_eq_prefixProd_apply]; exact (prefixProd ω l).map_ne_zero hx₀

private lemma measurable_posHomWalk {d : ℕ} (x₀ : Euc[d]) (l : ℕ) :
    Measurable (fun ω : ℕ → PosHomMap d ↦ posHomWalk x₀ ω l) := by
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    exact PosHomMap.continuous_eval.measurable.comp
      ((measurable_pi_apply l : Measurable fun ω : ℕ → PosHomMap d ↦ ω l).prodMk ih)

/-- `homCocycle` is a continuous additive cocycle on `PosHomMap d × RaySpace d`. -/
theorem isAdditiveCocycle_homCocycle (d : ℕ) : IsAdditiveCocycle (homCocycle (d := d)) where
  continuous_uncurry := continuous_homCocycle
  map_mul := homCocycle_mul

/-- **Theorem `\label{PositivelyHomLLN}` (`LLNandCLTProof.tex:219-233`)**: Law of Large Numbers
for compositions of i.i.d. positively homogeneous maps in `PosHomMap d`. -/
theorem PositivelyHomLLN {d : ℕ} [NeZero d] (η : Measure (PosHomMap d))
    [IsProbabilityMeasure η] (hunique : HasUniqueActionStationaryProb η (RaySpace d))
    (hint : Integrable (cocycleSupNorm (homCocycle (d := d))) η) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ η),
        Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖posHomWalk x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) * (Real.log ‖posHomWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|
        ∂(Measure.infinitePi fun _ : ℕ ↦ η)) atTop (𝓝 0) ∧
      (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν → IsActionStationary η ν →
        lam = ∫ r, ∫ f, homCocycle f r ∂η ∂ν) := by
  have h_un := hunique
  obtain ⟨ν, hν_prob, hν_stat, hunique_ν⟩ := hunique
  have hlln := cocycle_lln_ae_and_iSup_L1 h_un hν_stat (isAdditiveCocycle_homCocycle d) hint
  refine ⟨cocycleLyapunovExponent η ν (homCocycle (d := d)), fun x₀ hx₀ ↦ ?_, ?_,
    fun ν' hν'_prob hν'_stat ↦ ?_⟩
  · have hae := hlln.1 (rayMk x₀ hx₀)
    have hconst : Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ * Real.log ‖x₀‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log ‖x₀‖)
    filter_upwards [hae] with ω hω
    have hadd := hω.add hconst
    rw [add_zero] at hadd
    refine hadd.congr fun l ↦ ?_
    have hpos : 0 < ‖posHomWalk x₀ ω l‖ := norm_pos_iff.mpr (posHomWalk_ne_zero hx₀ ω l)
    rw [one_div, homCocycle_rayMk _ hx₀, ← posHomWalk_eq_prefixProd_apply,
      Real.log_div hpos.ne' (norm_pos_iff.mpr hx₀).ne']
    ring
  · refine hlln.2.congr fun l ↦ ?_
    refine congrArg sSup (Set.ext fun y ↦ ?_)
    constructor
    · rintro ⟨r, rfl⟩
      let u := (sphereHomeomorphRaySpace d).symm r
      have hu_ne : u.1 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
      refine ⟨⟨u.1, hu_ne⟩, ?_⟩
      have hr : rayMk u.1 hu_ne = r := (sphereHomeomorphRaySpace d).apply_symm_apply r
      dsimp only; congr 1; funext ω
      rw [one_div, ← hr, homCocycle_rayMk _ hu_ne, ← posHomWalk_eq_prefixProd_apply,
        Real.log_div (norm_pos_iff.mpr (posHomWalk_ne_zero hu_ne ω l)).ne'
          (norm_pos_iff.mpr hu_ne).ne']
    · rintro ⟨x₀, rfl⟩
      refine ⟨rayMk x₀.1 x₀.2, ?_⟩
      dsimp only; congr 1; funext ω
      rw [one_div, homCocycle_rayMk _ x₀.2, ← posHomWalk_eq_prefixProd_apply,
        Real.log_div (norm_pos_iff.mpr (posHomWalk_ne_zero x₀.2 ω l)).ne'
          (norm_pos_iff.mpr x₀.2).ne']
  · have : IsProbabilityMeasure ν' := hν'_prob
    rw [hunique_ν ν' hν'_prob hν'_stat]
    rfl

private lemma networkActivation_genLeakyReLU_eq_posHomWalk {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) (x₀ : Euc[d]) (ω : ℕ → GLMat[d]) (l : ℕ) :
    networkActivation (genLeakyReLU α₁ α₂) x₀ (fun k ↦ (ω k : Mat[d])) l =
      posHomWalk x₀ (fun k ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ (ω k)) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [networkActivation_succ, ih, posHomWalk_succ, genLeakyReLUPosHom_apply]

private lemma measurable_networkActivation_genLeakyReLU {d : ℕ} (α₁ α₂ : ℝ) (x₀ : Euc[d])
    (l : ℕ) :
    Measurable (fun ω : ℕ → Mat[d] ↦ networkActivation (genLeakyReLU α₁ α₂) x₀ ω l) := by
  have hphi : Measurable (applyActivation (d := d) (genLeakyReLU α₁ α₂)) :=
    (continuous_applyActivation (continuous_genLeakyReLU α₁ α₂)).measurable
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    refine hphi.comp ?_
    have hm : Measurable (fun ω : ℕ → Mat[d] ↦ WithLp.toLp 2 fun i : Fin d ↦
        ∑ j : Fin d, ω l i j *
          (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l).ofLp j) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
        Finset.measurable_sum _ fun j _ ↦
          ((Matrix.measurable_apply (i := i) (j := j)).comp
            (measurable_pi_apply l : Measurable fun ω : ℕ → Mat[d] ↦ ω l)).mul
            ((measurable_pi_apply j).comp ((PiLp.continuous_ofLp 2 _).measurable.comp ih)))
    have heq : (fun ω : ℕ → Mat[d] ↦
          matAct (ω l) (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l)) =
        fun ω : ℕ → Mat[d] ↦ WithLp.toLp 2 fun i : Fin d ↦
          ∑ j : Fin d, ω l i j *
            (networkActivation (genLeakyReLU α₁ α₂) x₀ ω l).ofLp j := by
      ext ω i; rfl
    rwa [heq]

private lemma measurePreserving_posHomPath {d : ℕ} (μ : Measure GLMat[d]) [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    MeasurePreserving (fun (ω : ℕ → GLMat[d]) (k : ℕ) ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ (ω k))
      (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) := by
  let g := genLeakyReLUPosHom (d := d) α₁ α₂ h₁ h₂
  have hg_meas : Measurable g := (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable
  let _ : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).2 inferInstance
  let φ : (ℕ → GLMat[d]) → (ℕ → PosHomMap d) := fun ω k ↦ g (ω k)
  have hmeas : Measurable φ := Measurable.of_eval fun k ↦ hg_meas.comp (measurable_pi_apply k)
  refine ⟨hmeas, Measure.eq_infinitePi (fun _ ↦ μ.map g) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  have hpre : φ ⁻¹' (Set.pi (s : Set ℕ) t) = Set.pi (s : Set ℕ) (fun k ↦ g ⁻¹' t k) := by
    ext ω; simp [φ]
  rw [hpre, Measure.infinitePi_pi (fun _ ↦ μ) fun k _ ↦ hg_meas (ht k)]
  exact Finset.prod_congr rfl fun k _ ↦ (Measure.map_apply hg_meas (ht k)).symm

private lemma integral_homCocycle_map_genLeakyReLUPosHom {d : ℕ} (μ : Measure GLMat[d])
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (r : RaySpace d) :
    ∫ f, homCocycle f r ∂(μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) =
      ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ :=
  integral_map (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable
    (continuous_homCocycle.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable

/-- **Equivalence of unique spherical stationarity** between `μ` on `GL_d(ℝ)` (under
`genLeakyReLUSMul`) and `μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)` on `PosHomMap d`. -/
theorem hasUniqueActionStationaryProb_gl_iff_map {d : ℕ} (α₁ α₂ : ℝ) (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) (μ : Measure GLMat[d]) :
    let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
    HasUniqueActionStationaryProb μ (RaySpace d) ↔
      HasUniqueActionStationaryProb (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) (RaySpace d) := by
  let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
  let _ : ContinuousSMul GLMat[d] (RaySpace d) := continuousSMul_genLeakyReLUSMul α₁ α₂ h₁ h₂
  have hconv_eq (ν : Measure (RaySpace d)) [IsProbabilityMeasure ν] :
      actionConv μ ν = actionConv (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ν := by
    rw [actionConv_def, actionConv_def]
    have hprod : (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)).prod ν =
        (μ.prod ν).map (Prod.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂) id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map (μa := μ) (μc := ν)
        (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable measurable_id
    rw [hprod, Measure.map_map measurable_action_uncurry
      ((continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.prodMap measurable_id)]
    rfl
  simp_rw [hasUniqueActionStationaryProb_iff, isActionStationary_iff]
  constructor
  · rintro ⟨ν, hν_prob, hν_stat, hunique⟩
    refine ⟨ν, hν_prob, (hconv_eq ν).symm.trans hν_stat, fun ν' hν'_prob hν'_stat ↦ ?_⟩
    have : IsProbabilityMeasure ν' := hν'_prob
    exact hunique ν' hν'_prob ((hconv_eq ν').trans hν'_stat)
  · rintro ⟨ν, hν_prob, hν_stat, hunique⟩
    refine ⟨ν, hν_prob, (hconv_eq ν).trans hν_stat, fun ν' hν'_prob hν'_stat ↦ ?_⟩
    have : IsProbabilityMeasure ν' := hν'_prob
    exact hunique ν' hν'_prob ((hconv_eq ν').symm.trans hν'_stat)

/-- **Theorem `\label{UniqueStatLeakyReLULLN}` (`LLNandCLTProof.tex:261-272`)**: Law of Large
Numbers for generalized Leaky ReLU networks under unique spherical stationarity and finite
first logarithmic moment. -/
theorem UniqueStatLeakyReLULLN {d : ℕ} [NeZero d] (μ : Measure GLMat[d]) [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hunique : HasUniqueActionStationaryProb
      (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) (RaySpace d))
    (hint : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) μ) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log
            ‖networkActivation (genLeakyReLU α₁ α₂) x₀ (fun k ↦ (ω k : Mat[d])) l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) *
          (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 (fun k ↦ (ω k : Mat[d])) l‖ -
            Real.log ‖x₀.1‖) - lam|
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) atTop (𝓝 0) ∧
      (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
        IsActionStationary (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ν →
        lam = ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ ∂ν) := by
  let η := μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)
  have _ : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
  have hint_sup : Integrable (cocycleSupNorm (homCocycle (d := d))) η := by
    simpa only [pow_one] using integrable_cocycleSupNorm_pow_genLeakyReLU h₁ h₂ (k := 1)
      (by simpa only [pow_one] using hint)
  obtain ⟨lam, hae, hL1, hlam_eq⟩ := PositivelyHomLLN η hunique hint_sup
  have hmp := measurePreserving_posHomPath μ h₁ h₂
  refine ⟨lam, fun x₀ hx₀ ↦ ?_, ?_, fun ν hν_prob hν_stat ↦ ?_⟩
  · have hmeas_tend : MeasurableSet {ω : ℕ → PosHomMap d |
        Tendsto (fun l : ℕ ↦ (1 / (l : ℝ)) * Real.log ‖posHomWalk x₀ ω l‖) atTop (𝓝 lam)} :=
      measurableSet_tendsto_fun (fun l ↦
        measurable_const.mul ((measurable_posHomWalk x₀ l).norm.log)) measurable_const
    have hae' := (ae_map_iff hmp.measurable.aemeasurable hmeas_tend).mp
      (hmp.map_eq.symm ▸ hae x₀ hx₀)
    filter_upwards [hae'] with ω hω
    simpa only [networkActivation_genLeakyReLU_eq_posHomWalk _ _ h₁ h₂] using hω
  · refine hL1.congr fun l ↦ ?_
    congr 1; funext x₀
    have hm_int : Measurable (fun ω : ℕ → PosHomMap d ↦
        |(1 / (l : ℝ)) * (Real.log ‖posHomWalk x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|) :=
      ((measurable_const.mul
        (((measurable_posHomWalk x₀.1 l).norm.log).sub measurable_const)).sub
        measurable_const).norm
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_int.aestronglyMeasurable]
    simp_rw [networkActivation_genLeakyReLU_eq_posHomWalk _ _ h₁ h₂]
  · rw [hlam_eq ν hν_prob hν_stat]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    exact integral_homCocycle_map_genLeakyReLUPosHom μ h₁ h₂ r

/-- `Mat[d]`-measure wrapper for `UniqueStatLeakyReLULLN` on `matrixPathMeasure μ`. -/
theorem UniqueStatLeakyReLULLN_mat {d : ℕ} [NeZero d] (μ : Measure Mat[d])
    [IsProbabilityMeasure μ] (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0)
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hunique : HasUniqueActionStationaryProb (leakyActionMeasure α₁ α₂ h₁ h₂ μ) (RaySpace d))
    (hint : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) (matrixToGLMeasure μ)) :
    ∃ lam : ℝ,
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ),
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam)) ∧
      Tendsto (fun l : ℕ ↦ ⨆ x₀ : NonzeroEuclidean d, ∫ ω,
        |(1 / (l : ℝ)) *
          (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ - Real.log ‖x₀.1‖) - lam|
        ∂(matrixPathMeasure μ)) atTop (𝓝 0) ∧
      (∀ ν : Measure (RaySpace d), IsProbabilityMeasure ν →
        IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν →
        lam = ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r
          ∂(matrixToGLMeasure μ) ∂ν) := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
    isProbabilityMeasure_matrixToGLMeasure hae
  obtain ⟨lam, hae_gl, hL1_gl, hlam_eq⟩ :=
    UniqueStatLeakyReLULLN (matrixToGLMeasure μ) h₁ h₂ hunique hint
  have hmp := measurePreserving_glPath hae
  refine ⟨lam, fun x₀ hx₀ ↦ ?_, ?_, hlam_eq⟩
  · have hmeas_tend : MeasurableSet {ω : ℕ → Mat[d] |
        Tendsto (fun l : ℕ ↦
          (1 / (l : ℝ)) * Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖)
          atTop (𝓝 lam)} :=
      measurableSet_tendsto_fun (fun l ↦
        measurable_const.mul ((measurable_networkActivation_genLeakyReLU α₁ α₂ x₀ l).norm.log))
        measurable_const
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hmeas_tend]
    exact hae_gl x₀ hx₀
  · refine hL1_gl.congr fun l ↦ ?_
    congr 1; funext x₀
    have hm_int : Measurable (fun ω : ℕ → Mat[d] ↦
        |(1 / (l : ℝ)) *
          (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀.1 ω l‖ - Real.log ‖x₀.1‖) -
          lam|) :=
      ((measurable_const.mul
        (((measurable_networkActivation_genLeakyReLU α₁ α₂ x₀.1 l).norm.log).sub
          measurable_const)).sub measurable_const).norm
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_int.aestronglyMeasurable]

/-! ### 3. General CLT, Poisson Equation, and Zero-Variance Sharpness Witness -/

private lemma integrable_log_matrixNormMax_of_sq {d : ℕ} (μ : Measure GLMat[d])
    [IsProbabilityMeasure μ]
    (hint2 : Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ 2) μ) :
    Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) μ := by
  have hm : Measurable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) :=
    ((continuous_euclidOpNorm.comp Units.continuous_val).max
      (continuous_euclidOpNorm.comp (Units.continuous_val.comp continuous_inv))).measurable.log
  refine ((integrable_const (1 : ℝ)).add hint2).mono' hm.aestronglyMeasurable
    (.of_forall fun W ↦ ?_)
  change ‖Real.log (matrixNormMax W)‖ ≤ 1 + (Real.log (matrixNormMax W)) ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|Real.log (matrixNormMax W)| - 1), sq_abs (Real.log (matrixNormMax W))]

/-- **Lemma `\label{LemmaGeneralCLT}` (`LLNandCLTProof.tex:624-629`)**: under multi-step Doeblin
minorization on `RaySpace d` and `L²(μ)` second logarithmic moment, the Neumann series solves
the cohomological Poisson equation `ψ(r) - P_μ ψ(r) = c̄_hom(r) - λ` continuously on
`RaySpace d`. -/
theorem LemmaGeneralCLT {d : ℕ} [NeZero d] (μ : Measure GLMat[d]) [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hdoeb : ∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure (RaySpace d),
      IsDoeblinMinorized (actionKernel (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ^ n₀) δ ϕ)
    (hint2 : Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ 2) μ) :
    let η := μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)
    ∃ ν : Measure (RaySpace d), IsProbabilityMeasure ν ∧ IsActionStationary η ν ∧
      (∀ ν' : Measure (RaySpace d), IsProbabilityMeasure ν' → IsActionStationary η ν' → ν' = ν) ∧
      let lam := ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ ∂ν
      ∃ ψ : C(RaySpace d, ℝ),
        (∀ r : RaySpace d, ψ r - ∫ W, ψ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r) ∂μ =
          (∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ) - lam) ∧
        ∫ r, ψ r ∂ν = 0 := by
  let η := μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)
  have _ : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
  obtain ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩ := hdoeb
  obtain ⟨ν, hν_prob, hν_inv, hunique_inv, _⟩ :=
    (doeblin_uniform_ergodicity_iff (actionKernel η)).mp ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩
  have _ : IsProbabilityMeasure ν := hν_prob
  have hν_stat : IsActionStationary η ν := (invariant_actionKernel_iff η ν).mp hν_inv
  have hunique_stat : ∀ ν' : Measure (RaySpace d),
      IsProbabilityMeasure ν' → IsActionStationary η ν' → ν' = ν :=
    fun ν' hν'_prob hν'_stat ↦ by
      have _ : IsProbabilityMeasure ν' := hν'_prob
      exact hunique_inv ν' hν'_prob ((invariant_actionKernel_iff η ν').mpr hν'_stat)
  have hint1_μ : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) μ :=
    integrable_log_matrixNormMax_of_sq μ hint2
  have hint1_η : Integrable (cocycleSupNorm (homCocycle (d := d))) η := by
    simpa only [pow_one] using integrable_cocycleSupNorm_pow_genLeakyReLU h₁ h₂ (k := 1)
      (by simpa only [pow_one] using hint1_μ)
  obtain ⟨ψ, hψ_poisson, hψ_zero⟩ :=
    (isAdditiveCocycle_homCocycle d).exists_continuous_poisson_cocycleAverage
      hint1_η hD hn₀ hδ hν_stat
  refine ⟨ν, hν_prob, hν_stat, hunique_stat, ψ, fun r ↦ ?_, hψ_zero⟩
  have h_lhs : ∫ f, ψ (f • r) ∂η = ∫ W, ψ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r) ∂μ :=
    integral_map (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable
      (ψ.continuous.comp (continuous_id.smul continuous_const)).aestronglyMeasurable
  have h_rhs : cocycleAverage η (homCocycle (d := d)) r =
      ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ := by
    rw [cocycleAverage_def]; exact integral_homCocycle_map_genLeakyReLUPosHom μ h₁ h₂ r
  have h_lam : cocycleLyapunovExponent η ν (homCocycle (d := d)) =
      ∫ r', ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r' ∂μ ∂ν := by
    rw [cocycleLyapunovExponent_def]
    refine integral_congr_ae (.of_forall fun r' ↦ ?_)
    exact integral_homCocycle_map_genLeakyReLUPosHom μ h₁ h₂ r'
  rw [← h_lhs, ← h_rhs, ← h_lam]
  exact hψ_poisson r

private lemma tendstoInDistribution_posHomPath {d : ℕ} (μ : Measure GLMat[d])
    [IsProbabilityMeasure μ] {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (lam : ℝ)
    (x₀ : Euc[d]) (hx₀ : x₀ ≠ 0) (γ : ℝ≥0)
    (htend : TendstoInDistribution
      (fun (l : ℕ) (ω : ℕ → PosHomMap d) ↦
        (homCocycle (prefixProd ω l) (rayMk x₀ hx₀) - (l : ℝ) * lam) / Real.sqrt (l : ℝ))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂))
      (gaussianReal 0 γ)) :
    TendstoInDistribution
      (fun (l : ℕ) (ω : ℕ → GLMat[d]) ↦
        (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ (fun k ↦ (ω k : Mat[d])) l‖ -
          (l : ℝ) * lam) / Real.sqrt (l : ℝ))
      atTop (id : ℝ → ℝ) (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ μ) (gaussianReal 0 γ) := by
  let P : Measure (ℕ → GLMat[d]) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmp := measurePreserving_posHomPath μ h₁ h₂
  have hX_meas (l : ℕ) : Measurable (fun ω : ℕ → GLMat[d] ↦
      (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ (fun k ↦ (ω k : Mat[d])) l‖ -
        (l : ℝ) * lam) / Real.sqrt (l : ℝ)) :=
    (((measurable_networkActivation_genLeakyReLU α₁ α₂ x₀ l).comp
      (Measurable.of_eval fun k ↦ Units.continuous_val.measurable.comp
        (measurable_pi_apply k))).norm.log.sub measurable_const).div_const _
  let Z : ℕ → (ℕ → GLMat[d]) → ℝ := fun l ω ↦
    (homCocycle (prefixProd (fun k ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ (ω k)) l)
      (rayMk x₀ hx₀) - (l : ℝ) * lam) / Real.sqrt (l : ℝ)
  have hZ_tend : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 γ) := by
    refine ⟨fun l ↦ (((isAdditiveCocycle_homCocycle d).measurable_comp_prefixProd
        (rayMk x₀ hx₀) l).comp hmp.measurable |>.sub measurable_const).div_const _ |>.aemeasurable,
      htend.aemeasurable_limit, ?_⟩
    have hmap_eq (l : ℕ) : P.map (Z l) =
        (Measure.infinitePi fun _ : ℕ ↦ μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)).map
          (fun ω : ℕ → PosHomMap d ↦
            (homCocycle (prefixProd ω l) (rayMk x₀ hx₀) - (l : ℝ) * lam) / Real.sqrt (l : ℝ)) := by
      have hm_hom : Measurable (fun ω : ℕ → PosHomMap d ↦
          (homCocycle (prefixProd ω l) (rayMk x₀ hx₀) - (l : ℝ) * lam) / Real.sqrt (l : ℝ)) :=
        (((isAdditiveCocycle_homCocycle d).measurable_comp_prefixProd (rayMk x₀ hx₀) l).sub
          measurable_const).div_const _
      rw [← hmp.map_eq, Measure.map_map hm_hom hmp.measurable]
      rfl
    simpa only [hmap_eq] using htend.tendsto
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hZ_tend
    (fun l ↦ (hX_meas l).aemeasurable) fun ε hε ↦ ?_
  have hshift : Tendsto (fun l : ℕ ↦ |Real.log ‖x₀‖| / Real.sqrt (l : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul |Real.log ‖x₀‖|
  refine tendsto_const_nhds.congr'
    (((hshift.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).mono
      fun l ⟨hlt, hl⟩ ↦ ?_)
  have hsqrt_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hl)
  have hemp : {ω : ℕ → GLMat[d] | ε ≤ dist
      ((Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ (fun k ↦ (ω k : Mat[d])) l‖ -
        (l : ℝ) * lam) / Real.sqrt (l : ℝ)) (Z l ω)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hlog_eq : Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀
        (fun k ↦ (ω k : Mat[d])) l‖ -
        homCocycle (prefixProd (fun k ↦ genLeakyReLUPosHom α₁ α₂ h₁ h₂ (ω k)) l)
          (rayMk x₀ hx₀) = Real.log ‖x₀‖ := by
      rw [homCocycle_rayMk _ hx₀, ← posHomWalk_eq_prefixProd_apply,
        ← networkActivation_genLeakyReLU_eq_posHomWalk _ _ h₁ h₂,
        Real.log_div (norm_pos_iff.mpr (by
          rw [networkActivation_genLeakyReLU_eq_posHomWalk _ _ h₁ h₂]
          exact posHomWalk_ne_zero hx₀ _ l)).ne' (norm_pos_iff.mpr hx₀).ne']
      ring
    rw [Real.dist_eq]
    calc |((Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀
              (fun k ↦ (ω k : Mat[d])) l‖ - (l : ℝ) * lam) / Real.sqrt (l : ℝ)) - Z l ω|
        = |Real.log ‖x₀‖ / Real.sqrt (l : ℝ)| := by
            dsimp only [Z]
            congr 1
            rw [← sub_div, sub_sub_sub_cancel_right, hlog_eq]
      _ = |Real.log ‖x₀‖| / Real.sqrt (l : ℝ) := by rw [abs_div, abs_of_pos hsqrt_pos]
      _ < ε := hlt
  dsimp only
  rw [hemp, measureReal_empty]

/-- **Theorem `\label{GeneralCLT}` (`LLNandCLTProof.tex:610-614`)**: General Central Limit
Theorem for generalized Leaky ReLU networks under multi-step Doeblin minorization and `L²(μ)`
second logarithmic moment. The variance parameter `γ ≥ 0` can vanish in the deterministic-modulus
case (see `not_generalCLT_pos_variance_orthogonal_linear`). -/
theorem GeneralCLT {d : ℕ} [NeZero d] (μ : Measure GLMat[d]) [IsProbabilityMeasure μ]
    {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hdoeb : ∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure (RaySpace d),
      IsDoeblinMinorized (actionKernel (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ^ n₀) δ ϕ)
    (hint2 : Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ 2) μ) :
    let η := μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)
    ∃ ν : Measure (RaySpace d), IsProbabilityMeasure ν ∧ IsActionStationary η ν ∧
      (∀ ν' : Measure (RaySpace d), IsProbabilityMeasure ν' → IsActionStationary η ν' → ν' = ν) ∧
      let lam := ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ ∂ν
      IsCenterableWith η (homCocycle (d := d)) lam ∧
        ∃ γ : ℝ≥0,
          (∃ ψ : C(RaySpace d, ℝ),
            (∀ r : RaySpace d, ψ r - ∫ W, ψ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r) ∂μ =
              (∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ) - lam) ∧
            (γ : ℝ) = cocycleCenterVariance η ν (cocycleCoboundaryShift homCocycle ψ) lam) ∧
          (∀ x₀ : Euc[d], x₀ ≠ 0 → TendstoInDistribution
            (fun (l : ℕ) (ω : ℕ → GLMat[d]) ↦
              (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ (fun k ↦ (ω k : Mat[d])) l‖ -
                (l : ℝ) * lam) / Real.sqrt (l : ℝ))
            atTop (id : ℝ → ℝ) (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ))
            (gaussianReal 0 γ)) := by
  let η := μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)
  have _ : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
  obtain ⟨ν, hν_prob, hν_stat, hunique_stat, ψ, hψ_poisson, _⟩ :=
    LemmaGeneralCLT μ h₁ h₂ hdoeb hint2
  have _ : IsProbabilityMeasure ν := hν_prob
  have hunique : HasUniqueActionStationaryProb η (RaySpace d) :=
    ⟨ν, hν_prob, hν_stat, hunique_stat⟩
  let lam : ℝ := ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ ∂ν
  have hint1_μ : Integrable (fun W : GLMat[d] ↦ Real.log (matrixNormMax W)) μ :=
    integrable_log_matrixNormMax_of_sq μ hint2
  have hint1_η : Integrable (cocycleSupNorm (homCocycle (d := d))) η := by
    simpa only [pow_one] using integrable_cocycleSupNorm_pow_genLeakyReLU h₁ h₂ (k := 1)
      (by simpa only [pow_one] using hint1_μ)
  have hint2_η : Integrable (fun f ↦ cocycleSupNorm (homCocycle (d := d)) f ^ 2) η :=
    integrable_cocycleSupNorm_pow_genLeakyReLU h₁ h₂ (k := 2) hint2
  have hpoisson_η : ∀ r : RaySpace d,
      ψ r - ∫ f, ψ (f • r) ∂η = cocycleAverage η (homCocycle (d := d)) r - lam := by
    intro r
    have h_lhs : ∫ f, ψ (f • r) ∂η = ∫ W, ψ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r) ∂μ :=
      integral_map (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable
        (ψ.continuous.comp (continuous_id.smul continuous_const)).aestronglyMeasurable
    have h_rhs : cocycleAverage η (homCocycle (d := d)) r =
        ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂μ := by
      rw [cocycleAverage_def]; exact integral_homCocycle_map_genLeakyReLUPosHom μ h₁ h₂ r
    rw [h_lhs, h_rhs]; exact hψ_poisson r
  obtain ⟨hdrift, hcent⟩ :=
    (isAdditiveCocycle_homCocycle d).isCenterableWith_of_poissonEquation hint1_η hpoisson_η
  let c₀ := cocycleCoboundaryShift (homCocycle (d := d)) ψ
  let γ : ℝ≥0 := ⟨cocycleCenterVariance η ν c₀ lam, cocycleCenterVariance_nonneg η ν c₀ lam⟩
  refine ⟨ν, hν_prob, hν_stat, hunique_stat, hcent, γ, ⟨ψ, hψ_poisson, rfl⟩, fun x₀ hx₀ ↦ ?_⟩
  have hclt_hom := cocycle_clt_of_centerable_decomp hunique hν_stat (isAdditiveCocycle_homCocycle d)
    ((isAdditiveCocycle_homCocycle d).coboundaryShift ψ) hdrift ψ
    (fun f r ↦ by simp only [cocycleCoboundaryShift_apply]; ring) hint2_η (rayMk x₀ hx₀)
  exact tendstoInDistribution_posHomPath μ h₁ h₂ lam x₀ hx₀ γ hclt_hom

/-- `Mat[d]`-measure wrapper for `GeneralCLT` on `matrixPathMeasure μ`. -/
theorem GeneralCLT_mat {d : ℕ} [NeZero d] (μ : Measure Mat[d]) [IsProbabilityMeasure μ]
    (hae : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hdoeb : ∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure (RaySpace d),
      let _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
        isProbabilityMeasure_matrixToGLMeasure hae
      IsDoeblinMinorized (actionKernel (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ^ n₀) δ ϕ)
    (hint2 : Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ 2)
      (matrixToGLMeasure μ)) :
    let η := leakyActionMeasure α₁ α₂ h₁ h₂ μ
    ∃ ν : Measure (RaySpace d), IsProbabilityMeasure ν ∧ IsActionStationary η ν ∧
      (∀ ν' : Measure (RaySpace d), IsProbabilityMeasure ν' → IsActionStationary η ν' → ν' = ν) ∧
      let lam := ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r
        ∂(matrixToGLMeasure μ) ∂ν
      IsCenterableWith η (homCocycle (d := d)) lam ∧
        ∃ γ : ℝ≥0,
          (∃ ψ : C(RaySpace d, ℝ),
            (∀ r : RaySpace d, ψ r - ∫ W, ψ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • r)
                ∂(matrixToGLMeasure μ) =
              (∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r
                ∂(matrixToGLMeasure μ)) - lam) ∧
            (γ : ℝ) = cocycleCenterVariance η ν (cocycleCoboundaryShift homCocycle ψ) lam) ∧
          (∀ x₀ : Euc[d], x₀ ≠ 0 → TendstoInDistribution
            (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
              (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖ - (l : ℝ) * lam) /
                Real.sqrt (l : ℝ))
            atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ)) := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
    isProbabilityMeasure_matrixToGLMeasure hae
  have _ : IsProbabilityMeasure (leakyActionMeasure α₁ α₂ h₁ h₂ μ) :=
    instIsProbabilityMeasureLeakyActionMeasure α₁ α₂ h₁ h₂ μ
  obtain ⟨ν, hν_prob, hν_stat, hunique_stat, hcent, γ, hγ_var, hclt⟩ :=
    GeneralCLT (matrixToGLMeasure μ) h₁ h₂ hdoeb hint2
  have hmp := measurePreserving_glPath hae
  refine ⟨ν, hν_prob, hν_stat, hunique_stat, hcent, γ, hγ_var, fun x₀ hx₀ ↦ ?_⟩
  let lam := ∫ r, ∫ W, homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W) r ∂(matrixToGLMeasure μ) ∂ν
  have hX_meas (l : ℕ) : Measurable (fun ω : ℕ → Mat[d] ↦
      (Real.log ‖networkActivation (genLeakyReLU α₁ α₂) x₀ ω l‖ - (l : ℝ) * lam) /
        Real.sqrt (l : ℝ)) :=
    (((measurable_networkActivation_genLeakyReLU α₁ α₂ x₀ l).norm.log).sub
      measurable_const).div_const _
  refine ⟨fun l ↦ (hX_meas l).aemeasurable, (hclt x₀ hx₀).aemeasurable_limit, ?_⟩
  refine (hclt x₀ hx₀).tendsto.congr fun l ↦ ?_
  apply Subtype.ext
  change (Measure.infinitePi fun _ : ℕ ↦ matrixToGLMeasure μ).map _ =
    (matrixPathMeasure μ).map _
  rw [← hmp.map_eq, Measure.map_map (hX_meas l) hmp.measurable]
  rfl

/-- Support-point criterion for strict positivity `0 < (γ : ℝ)` in `GeneralCLT`. -/
theorem GeneralCLT_variance_pos_of_exists_ne {d : ℕ} [NeZero d] (μ : Measure GLMat[d])
    [IsProbabilityMeasure μ] {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hint2 : Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ 2) μ)
    {ν : Measure (RaySpace d)} [IsProbabilityMeasure ν] (ψ : C(RaySpace d, ℝ)) (lam : ℝ)
    (hne : ∃ r₀ ∈ ν.support, ∃ W₀ ∈ μ.support,
      homCocycle (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₀) r₀ - ψ r₀ +
        ψ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₀ • r₀) ≠ lam) :
    0 < cocycleCenterVariance (μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ν
      (cocycleCoboundaryShift homCocycle ψ) lam := by
  let η := μ.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)
  have _ : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
  have hc₀ := (isAdditiveCocycle_homCocycle d).coboundaryShift ψ
  have hint2_η : Integrable (fun f ↦ cocycleSupNorm (homCocycle (d := d)) f ^ 2) η :=
    integrable_cocycleSupNorm_pow_genLeakyReLU h₁ h₂ (k := 2) hint2
  obtain ⟨Mψ, hMψ⟩ := (isCompact_range ψ.continuous.abs).bddAbove
  have hint2_c₀ : Integrable (fun f ↦ cocycleSupNorm (cocycleCoboundaryShift homCocycle ψ) f ^ 2)
      η := by
    have hcont_sup : Continuous (cocycleSupNorm (cocycleCoboundaryShift (homCocycle (d := d)) ψ)) :=
      by
      have hcomp : cocycleSupNorm (cocycleCoboundaryShift (homCocycle (d := d)) ψ) =
          fun g ↦ ⨆ r : RaySpace d, |cocycleCoboundaryShift homCocycle ψ g r| :=
        funext (cocycleSupNorm_def _)
      rw [hcomp]
      simpa only [image_univ, sSup_range] using
        isCompact_univ.continuous_sSup hc₀.continuous_uncurry.abs
    have hS_bdd (g : PosHomMap d) :
        cocycleSupNorm (cocycleCoboundaryShift (homCocycle (d := d)) ψ) g ≤
          cocycleSupNorm homCocycle g + 2 * Mψ := by
      rw [cocycleSupNorm_def]
      refine ciSup_le fun r ↦ ?_
      have h1 : |homCocycle g r| ≤ cocycleSupNorm homCocycle g :=
        (isAdditiveCocycle_homCocycle d).abs_apply_le_cocycleSupNorm g r
      have h2 : |ψ r| ≤ Mψ := hMψ ⟨r, rfl⟩
      have h3 : |ψ (g • r)| ≤ Mψ := hMψ ⟨g • r, rfl⟩
      simp only [cocycleCoboundaryShift_apply]
      linarith [abs_sub (homCocycle g r) (ψ r),
        abs_add_le (homCocycle g r - ψ r) (ψ (g • r))]
    refine ((hint2_η.const_mul 2).add (integrable_const (2 * (2 * Mψ) ^ 2))).mono'
      (hcont_sup.measurable.pow_const 2).aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc cocycleSupNorm (cocycleCoboundaryShift homCocycle ψ) g ^ 2
        ≤ (cocycleSupNorm homCocycle g + 2 * Mψ) ^ 2 :=
          pow_le_pow_left₀ (hc₀.cocycleSupNorm_nonneg g) (hS_bdd g) 2
      _ ≤ 2 * cocycleSupNorm homCocycle g ^ 2 + 2 * (2 * Mψ) ^ 2 := by
          nlinarith [sq_nonneg (cocycleSupNorm homCocycle g - 2 * Mψ)]
  obtain ⟨r₀, hr₀, W₀, hW₀, hne_val⟩ := hne
  have hmem_supp : genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₀ ∈ η.support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU
    have hpre_open : IsOpen (genLeakyReLUPosHom α₁ α₂ h₁ h₂ ⁻¹' V) :=
      hV_open.preimage (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂)
    have hpos : 0 < μ (genLeakyReLUPosHom α₁ α₂ h₁ h₂ ⁻¹' V) :=
      (Measure.mem_support_iff_forall W₀).mp hW₀ _ (hpre_open.mem_nhds hV_mem)
    rw [← Measure.map_apply (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable
      hV_open.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hV_sub)
  exact cocycleCenterVariance_pos_of_exists_ne ν hc₀ hint2_c₀
    ⟨r₀, hr₀, genLeakyReLUPosHom α₁ α₂ h₁ h₂ W₀, hmem_supp, hne_val⟩

private lemma exists_orth_map_uSphere {d : ℕ} [NeZero d] (u₁ u₂ : USphere[d]) :
    ∃ Q₀ : Orth[d], matAct (Q₀ : Mat[d]) u₁.1 = u₂.1 := by
  let s : Set (Fin d) := {0}
  have hs_orth (u : USphere[d]) : Orthonormal ℝ (s.domRestrict (fun _ : Fin d ↦ u.1)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := i.2
    have hj : j.1 = 0 := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [Set.domRestrict_apply, norm_eq_of_mem_sphere u]
  have hcard : Module.finrank ℝ Euc[d] = Fintype.card (Fin d) := by
    simp [Fintype.card_fin]
  obtain ⟨b₁, hb₁⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard
    (hs_orth u₁)
  obtain ⟨b₂, hb₂⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard
    (hs_orth u₂)
  let L : Euc[d] ≃ₗᵢ[ℝ] Euc[d] := b₁.equiv b₂ (Equiv.refl (Fin d))
  obtain ⟨Q₀, hQ₀⟩ := orthToLinearIsometryEquiv_surjective d L
  refine ⟨Q₀, ?_⟩
  have h01 : b₁ 0 = u₁.1 := hb₁ 0 (Set.mem_singleton 0)
  have h02 : b₂ 0 = u₂.1 := hb₂ 0 (Set.mem_singleton 0)
  have hLQ : orthToLinearIsometryEquiv Q₀ u₁.1 = u₂.1 := by
    rw [hQ₀, ← h01]; exact (b₁.equiv_apply_basis b₂ (Equiv.refl (Fin d)) 0).trans h02
  have hlin : matAct (Q₀ : Mat[d]) u₁.1 = orthToLinearIsometryEquiv Q₀ u₁.1 := by
    ext i; simp [orthToLinearIsometryEquiv_apply, matAct_apply]
  exact hlin.trans hLQ

private def scaledOrthGL {d : ℕ} {η : ℝ} (hη : η ≠ 0) (Q : Orth[d]) : GLMat[d] :=
  ⟨η • (Q : Mat[d]), η⁻¹ • ((Q⁻¹ : Orth[d]) : Mat[d]),
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ hη, one_smul, ← Submonoid.coe_mul,
      mul_inv_cancel, Submonoid.coe_one],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hη, one_smul, ← Submonoid.coe_mul,
      inv_mul_cancel, Submonoid.coe_one]⟩

private lemma continuous_scaledOrthGL {d : ℕ} {η : ℝ} (hη : η ≠ 0) :
    Continuous (scaledOrthGL (d := d) hη) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_subtype_val.const_smul η,
    (continuous_subtype_val.comp continuous_inv).const_smul η⁻¹⟩

private lemma matrixToGLMeasure_scaledOrthogonalHaar {d : ℕ} {η : ℝ} (hη : η ≠ 0) :
    matrixToGLMeasure (scaledOrthogonalHaar d η) =
      (orthogonalHaarProbMeasure d).map (scaledOrthGL hη) := by
  ext S hS
  have hm_orth : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
    (continuous_subtype_val.const_smul η).measurable
  rw [matrixToGLMeasure_apply, Measure.map_apply (continuous_scaledOrthGL hη).measurable hS,
    scaledOrthogonalHaar_def, Measure.map_apply hm_orth
      ((IsOpenUnits.isOpenEmbedding_unitsVal
        (M := Mat[d])).measurableEmbedding.measurableSet_image.mpr hS)]
  congr 1; ext Q
  change (η • (Q : Mat[d])) ∈ Units.val '' S ↔ scaledOrthGL hη Q ∈ S
  exact ⟨fun ⟨W, hWS, hW⟩ ↦ (Units.ext hW : W = scaledOrthGL hη Q) ▸ hWS,
    fun hQ ↦ ⟨scaledOrthGL hη Q, hQ, rfl⟩⟩

private lemma doeblin_scaledOrthogonalHaar_linear {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η) :
    let μ := scaledOrthogonalHaar d η
    let _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
      isProbabilityMeasure_matrixToGLMeasure
        (scaledOrthogonalHaar_orthogonalDensityAssumptions d hη).ae_isUnit_det
    ∃ δ > 0, ∃ ϕ : Measure (RaySpace d),
      IsDoeblinMinorized
        (actionKernel (leakyActionMeasure 1 1 one_ne_zero one_ne_zero μ) ^ 1) δ ϕ := by
  intro μ _
  have _ : IsProbabilityMeasure (leakyActionMeasure 1 1 one_ne_zero one_ne_zero μ) :=
    instIsProbabilityMeasureLeakyActionMeasure 1 1 one_ne_zero one_ne_zero μ
  let κ : Kernel (RaySpace d) (RaySpace d) :=
    actionKernel (leakyActionMeasure 1 1 one_ne_zero one_ne_zero μ)
  obtain ⟨r₀⟩ := instNonemptyRaySpace d
  have hconst_ker : ∀ r : RaySpace d, κ r = κ r₀ := by
    intro r
    let u : USphere[d] := (sphereHomeomorphRaySpace d).symm r
    let u₀ : USphere[d] := (sphereHomeomorphRaySpace d).symm r₀
    obtain ⟨Q₀, hQ₀⟩ := exists_orth_map_uSphere u₀ u
    have hκ_eq (s : RaySpace d) (us : USphere[d]) (hus : sphereHomeomorphRaySpace d us = s) :
        κ s = (orthogonalHaarProbMeasure d).map
          (fun Q : Orth[d] ↦ sphereHomeomorphRaySpace d
            ⟨orthToLinearIsometryEquiv Q us.1, by
              rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
                norm_eq_of_mem_sphere us]⟩) := by
      dsimp only [κ]
      rw [actionKernel_apply, leakyActionMeasure_def, matrixToGLMeasure_scaledOrthogonalHaar hη.ne',
        Measure.map_map (continuous_genLeakyReLUPosHom 1 1 one_ne_zero one_ne_zero).measurable
          (continuous_scaledOrthGL hη.ne').measurable,
        Measure.map_map (measurable_smul_const (G := PosHomMap d) (X := RaySpace d) s)
          ((continuous_genLeakyReLUPosHom 1 1 one_ne_zero one_ne_zero).comp
            (continuous_scaledOrthGL hη.ne')).measurable]
      congr 1; ext Q
      have hus_ne : us.1 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere us]; exact one_ne_zero)
      have hQ_ne : orthToLinearIsometryEquiv Q us.1 ≠ 0 :=
        (orthToLinearIsometryEquiv Q).map_ne_zero_iff.mpr hus_ne
      have hgen : genLeakyReLUPosHom 1 1 one_ne_zero one_ne_zero (scaledOrthGL hη.ne' Q) us.1 =
          η • orthToLinearIsometryEquiv Q us.1 := by
        ext i
        simp [genLeakyReLUPosHom_apply, applyActivation_ofLp, genLeakyReLU_apply,
          orthToLinearIsometryEquiv_apply, matAct_apply, scaledOrthGL]
      change genLeakyReLUPosHom 1 1 one_ne_zero one_ne_zero (scaledOrthGL hη.ne' Q) • s = _
      rw [← hus]
      change genLeakyReLUPosHom 1 1 one_ne_zero one_ne_zero (scaledOrthGL hη.ne' Q) •
          rayMk us.1 hus_ne = rayMk (orthToLinearIsometryEquiv Q us.1) hQ_ne
      rw [posHomMap_smul_rayMk, rayMk_eq_iff]
      exact ⟨η, hη, hgen⟩
    rw [hκ_eq r u ((sphereHomeomorphRaySpace d).apply_symm_apply r),
      hκ_eq r₀ u₀ ((sphereHomeomorphRaySpace d).apply_symm_apply r₀)]
    have hright : (orthogonalHaarProbMeasure d).map (fun Q : Orth[d] ↦ Q * Q₀) =
        orthogonalHaarProbMeasure d :=
      map_mul_right_eq_self (orthogonalHaarProbMeasure d) Q₀
    nth_rw 2 [← hright]
    have hmeas_act : Measurable (fun Q : Orth[d] ↦ sphereHomeomorphRaySpace d
        ⟨orthToLinearIsometryEquiv Q u₀.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
            norm_eq_of_mem_sphere u₀]⟩) :=
      ((sphereHomeomorphRaySpace d).continuous.comp <|
        Continuous.subtype_mk
          ((continuous_orthToLinearIsometryEquiv d).clm_apply continuous_const) _).measurable
    have hmap_comp :
        Measure.map (fun Q : Orth[d] ↦ sphereHomeomorphRaySpace d
            ⟨orthToLinearIsometryEquiv Q u₀.1, by
              rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
                norm_eq_of_mem_sphere u₀]⟩)
          (Measure.map (fun Q : Orth[d] ↦ Q * Q₀) (orthogonalHaarProbMeasure d)) =
        Measure.map (fun Q : Orth[d] ↦ sphereHomeomorphRaySpace d
            ⟨orthToLinearIsometryEquiv (Q * Q₀) u₀.1, by
              rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
                norm_eq_of_mem_sphere u₀]⟩)
          (orthogonalHaarProbMeasure d) :=
      Measure.map_map hmeas_act (continuous_id.mul continuous_const).measurable
    rw [hmap_comp]
    congr 1; ext Q
    have hQ₀' : orthToLinearIsometryEquiv Q₀ u₀.1 = u.1 := by
      ext i
      simpa [orthToLinearIsometryEquiv_apply, matAct_apply] using
        congrArg (fun v : Euc[d] ↦ v.ofLp i) hQ₀
    congr 1; apply Subtype.ext
    change orthToLinearIsometryEquiv Q u.1 =
      (orthToLinearIsometryEquiv (Q * Q₀)) u₀.1
    rw [map_mul]; exact congrArg (orthToLinearIsometryEquiv Q) hQ₀'.symm
  refine ⟨1, zero_lt_one, κ r₀, isDoeblinMinorized_iff.mpr ⟨zero_le_one, inferInstance, ?_⟩⟩
  intro r B _
  rw [pow_one, ENNReal.ofReal_one, one_mul, hconst_ker r]

private lemma ae_norm_scaledOrthogonalHaar_linear {d : ℕ} {η : ℝ} (hη : 0 < η) (x₀ : Euc[d]) :
    ∀ᵐ ω ∂(matrixPathMeasure (scaledOrthogonalHaar d η)), ∀ l : ℕ,
      ‖networkActivation (leakyReLU 1) x₀ ω l‖ = η ^ l * ‖x₀‖ := by
  have hae_step : ∀ᵐ W : Mat[d] ∂(scaledOrthogonalHaar d η),
      ∃ Q : Orth[d], W = η • (Q : Mat[d]) := by
    rw [ae_iff]
    have hset : MeasurableSet {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])} := by
      have heq : {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])} =
          range (fun Q : Orth[d] ↦ η • (Q : Mat[d])) := by ext W; simp [eq_comm]
      rw [heq]; exact (isCompact_range (continuous_subtype_val.const_smul η)).isClosed.measurableSet
    have hm_orth : Measurable (fun Q : Orth[d] ↦ η • (Q : Mat[d])) :=
      (continuous_subtype_val.const_smul η).measurable
    change (scaledOrthogonalHaar d η) {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])}ᶜ = 0
    rw [scaledOrthogonalHaar_def, Measure.map_apply hm_orth hset.compl]
    have hemp : ((fun Q : Orth[d] ↦ η • (Q : Mat[d])) ⁻¹'
        {W : Mat[d] | ∃ Q : Orth[d], W = η • (Q : Mat[d])}ᶜ) = ∅ := by
      ext Q; simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_not]
      exact ⟨Q, rfl⟩
    rw [hemp, measure_empty]
  have hall : ∀ k : ℕ, ∀ᵐ ω : ℕ → Mat[d] ∂(matrixPathMeasure (scaledOrthogonalHaar d η)),
      ∃ Q : Orth[d], ω k = η • (Q : Mat[d]) := fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ scaledOrthogonalHaar d η)
      k).quasiMeasurePreserving.ae hae_step
  filter_upwards [ae_all_iff.mpr hall] with ω hω l
  have hleaky1 : leakyReLU 1 = id := by ext x; simp [leakyReLU_apply, one_mul, max_self]
  induction l with
  | zero => simp [hleaky1]
  | succ l ih =>
    obtain ⟨Q, hQ⟩ := hω l
    rw [networkActivation_succ, hleaky1, applyActivation_id, hQ]
    have hact : matAct (η • (Q : Mat[d])) (networkActivation (leakyReLU 1) x₀ ω l) =
        η • orthToLinearIsometryEquiv Q (networkActivation (leakyReLU 1) x₀ ω l) := by
      ext i; simp [orthToLinearIsometryEquiv_apply, matAct_apply]
    rw [← hleaky1, hact, norm_smul, Real.norm_of_nonneg hη.le,
      LinearIsometryEquiv.norm_map, ih]
    ring

/-- **Zero-variance sharpness witness for `\label{GeneralCLT}`**: for `d ≥ 1`, `η > 0`,
`α₁ = α₂ = 1` (`leakyReLU 1 = id`), and `μ = scaledOrthogonalHaar d η`, `μ` satisfies
`OrthogonalDensityAssumptions d η μ`, 1-step Doeblin minorization on `RaySpace d`, and finite
second logarithmic moment, yet `‖X_l‖ = η^l ‖x₀‖` almost surely, so `(log ‖X_l‖ - l log η)/√l → 0`
in distribution (`gaussianReal 0 0`); hence no strictly positive `γ > 0` works and `γ = 0` is
attained, matching the `γ ≥ 0` conclusion of `\label{GeneralCLT}`. -/
theorem not_generalCLT_pos_variance_orthogonal_linear {d : ℕ} [NeZero d] {η : ℝ}
    (hη : 0 < η) :
    let μ : Measure Mat[d] := scaledOrthogonalHaar d η
    let _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
      isProbabilityMeasure_matrixToGLMeasure
        (scaledOrthogonalHaar_orthogonalDensityAssumptions d hη).ae_isUnit_det
    OrthogonalDensityAssumptions d η μ ∧
      (∃ δ > 0, ∃ ϕ : Measure (RaySpace d),
        IsDoeblinMinorized
          (actionKernel (leakyActionMeasure 1 1 one_ne_zero one_ne_zero μ) ^ 1) δ ϕ) ∧
      Integrable (fun W : GLMat[d] ↦ (Real.log (matrixNormMax W)) ^ 2)
        (matrixToGLMeasure μ) ∧
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ∀ᵐ ω ∂(matrixPathMeasure μ), ∀ l : ℕ,
        ‖networkActivation (leakyReLU 1) x₀ ω l‖ = η ^ l * ‖x₀‖) ∧
      (∀ x₀ : Euc[d], x₀ ≠ 0 → ¬ ∃ γ : ℝ≥0, 0 < (γ : ℝ) ∧
        TendstoInDistribution
          (fun (l : ℕ) (ω : ℕ → Mat[d]) ↦
            (Real.log ‖networkActivation (leakyReLU 1) x₀ ω l‖ - (l : ℝ) * Real.log η) /
              Real.sqrt (l : ℝ))
          atTop (id : ℝ → ℝ) (fun _ ↦ matrixPathMeasure μ) (gaussianReal 0 γ)) := by
  intro μ _
  have hOrth : OrthogonalDensityAssumptions d η μ :=
    scaledOrthogonalHaar_orthogonalDensityAssumptions d hη
  have hprob : IsProbabilityMeasure μ := hOrth.isProbabilityMeasure
  have hae_det : μ {W : Mat[d] | IsUnit W.det}ᶜ = 0 := hOrth.ae_isUnit_det
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) :=
    isProbabilityMeasure_matrixToGLMeasure hae_det
  refine ⟨hOrth, doeblin_scaledOrthogonalHaar_linear hη,
    integrable_log_matrixNormMax_pow_of_orthogonalDensity hOrth 2,
    fun x₀ _ ↦ ae_norm_scaledOrthogonalHaar_linear hη x₀, ?_⟩
  intro x₀ hx₀ ⟨γ, hγ_pos, hclt⟩
  let P := matrixPathMeasure μ
  let X : ℕ → (ℕ → Mat[d]) → ℝ := fun l ω ↦
    (Real.log ‖networkActivation (leakyReLU 1) x₀ ω l‖ - (l : ℝ) * Real.log η) /
      Real.sqrt (l : ℝ)
  have hX_ae : ∀ᵐ ω ∂P, Tendsto (fun l : ℕ ↦ X l ω) atTop (𝓝 0) := by
    filter_upwards [ae_norm_scaledOrthogonalHaar_linear hη x₀] with ω hω
    have hconst : Tendsto (fun l : ℕ ↦ Real.log ‖x₀‖ / Real.sqrt (l : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (Real.log ‖x₀‖)
    refine hconst.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l _
    dsimp only [X]
    rw [hω l, Real.log_mul (pow_pos hη l).ne' (norm_pos_iff.mpr hx₀).ne', Real.log_pow]
    ring
  have hX_meas (l : ℕ) : Measurable (X l) := by
    have hleaky1 : leakyReLU 1 = id := by ext x; simp [leakyReLU_apply, one_mul, max_self]
    simp only [X, hleaky1, networkActivation_id_eq_linearMatrixWalk]
    exact (((measurable_linearMatrixWalk x₀ l).norm.log).sub measurable_const).div_const _
  have hX_dirac : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 0) := by
    have hm : TendstoInMeasure P X atTop (0 : (ℕ → Mat[d]) → ℝ) :=
      tendstoInMeasure_of_tendsto_ae (fun l ↦ (hX_meas l).aestronglyMeasurable) hX_ae
    have htd := hm.tendstoInDistribution (fun l ↦ (hX_meas l).aemeasurable)
    have hid_map : P.map (0 : (ℕ → Mat[d]) → ℝ) = Measure.dirac 0 := by
      rw [show (0 : (ℕ → Mat[d]) → ℝ) = fun _ ↦ 0 from rfl, Measure.map_const, measure_univ,
        one_smul]
    have _ : IsProbabilityMeasure (P.map (0 : (ℕ → Mat[d]) → ℝ)) :=
      ⟨by rw [hid_map]; exact measure_univ⟩
    have h_eq :
        (⟨gaussianReal (0 : ℝ) 0, inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨P.map (0 : (ℕ → Mat[d]) → ℝ), inferInstance⟩ := by
      apply Subtype.ext
      change gaussianReal (0 : ℝ) 0 = P.map (0 : (ℕ → Mat[d]) → ℝ)
      rw [gaussianReal_zero_var, hid_map]
    have htd' := htd.tendsto
    rw [← h_eq] at htd'
    refine ⟨fun l ↦ (hX_meas l).aemeasurable, aemeasurable_id, ?_⟩
    simpa only [Measure.map_id] using htd'
  have ht0 := hX_dirac.tendsto_charFun 1
  have ht1 := hclt.tendsto_charFun 1
  rw [Measure.map_id] at ht0 ht1
  have hcf := tendsto_nhds_unique ht0 ht1
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_zero,
    Complex.ofReal_one, one_pow, zero_sub, zero_div, mul_one,
    Complex.exp_eq_exp_iff_exists_int] at hcf
  obtain ⟨k, hk⟩ := hcf
  have him : (0 : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    have him0 := congrArg Complex.im hk
    simpa [Complex.neg_im, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im] using him0
  have hk0 : k = 0 := by
    by_contra hkne
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkne
    exact mul_ne_zero hkR h2pi him.symm
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  have hγ0 : (γ : ℝ) = 0 := by
    simpa [Complex.neg_re, Complex.div_ofReal_re] using congrArg Complex.re hk
  linarith [hγ_pos]

end Papers.arxiv_2602_10949
end
