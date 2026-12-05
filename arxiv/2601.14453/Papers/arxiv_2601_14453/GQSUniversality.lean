module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, Aaron
   Mutchler, "Universality of Neural Network Field Theory", arXiv:2601.14453 (v1),
   https://arxiv.org/abs/2601.14453. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14453.Defs
public import PaperLib.MeasureTheory.Constructions.LusinSpace
public import Mathlib.MeasureTheory.Category.MeasCat

import Mathlib.Analysis.Real.Cardinality

/-!
# General GQS Universality and Neural Network Duality

This module formalizes the lattice kinetic scaling heuristics, neural network / stochastic
process duality and categorical factorization in `MeasCat`, and general exact and almost-sure
generalized quantum system (GQS) universality theorems via Borel isomorphism to `ℕ → ℝ` and
`[0, 1]`, all proved under standard Lean axioms.

## Main declarations

- Lattice kinetic scaling: `latticeKineticTerm`, `latticeKineticTerm_def`,
  `latticeKineticTerm_apply`, `latticeKineticTerm_eq_rpow`, `latticeKineticTerm_eq_one_iff`,
  `latticeKineticTerm_one_eq_one_iff`, `latticeKineticTerm_two_eq_one_iff`,
  `latticeKineticTerm_eq_one_neg_of_three_le`.
- Duality and `MeasCat` factorization: `isStochasticProcess_comp_of_measurable`,
  `nnRepresentation_comp_of_measurable`, `paramCorrelator_comp_eq_outputCorrelator`,
  `jointMarginalLaw_comp_eq`, `isStochasticProcess_of_architecture`,
  `paramCorrelator_eq_outputCorrelator_self`,
  `hasNNRepresentation_trivial_of_isStochasticProcess`, `uncountable_Icc_of_lt`,
  `uncountable_pi_real_of_real`, `uncountable_pi_real_of_Icc`,
  `trivial_nnRep_real_uncountable`, `trivial_nnRep_Icc_uncountable`,
  `NNRepresentation.thetaHom`, `NNRepresentation.phiHom`,
  `NNRepresentation.thetaHom_comp_phiHom`, `hasNNRepresentation_iff_measCat_factorizes`.
- General GQS universality: `isExactGQS_of_polishSpace`, `isExactGQS_of_isLusinSpace`,
  `borelEquivPiReal_of_standardBorel`, `borelEquivUnitIcc_of_standardBorel`,
  `borelEquivReal_of_standardBorel`, `nnRepPiReal`, `nnRepUnitIcc`,
  `hasBijectiveMeasurableNNRep_piReal_of_isExactGQS`, `hasCountableParamNNRep_of_isExactGQS`,
  `hasBijectiveMeasurableNNRep_unitIcc_of_isExactGQS`, `hasUnitIntervalNNRep_of_isExactGQS`,
  `jointMarginalLaw_parameterMeasure_eq`, `jointMarginalLaw_nnRepPiReal_eq`,
  `paramCorrelator_nnRepPiReal_eq_outputCorrelator`,
  `paramCorrelator_nnRepUnitIcc_eq_outputCorrelator`, `aeThetaPiReal`, `aePhiPiReal`,
  `aeThetaUnitIcc`, `aePhiUnitIcc`, `measurable_aeThetaPiReal`, `measurable_aePhiPiReal`,
  `measurable_aeThetaUnitIcc`, `measurable_aePhiUnitIcc`, `aePhiPiReal_aeThetaPiReal_ae_eq`,
  `aePhiUnitIcc_aeThetaUnitIcc_ae_eq`, `hasAENNRepresentation_piReal_of_isAlmostSureGQS`,
  `hasAENNRepresentation_unitIcc_of_isAlmostSureGQS`,
  `paramCorrelator_aeThetaPiReal_eq_outputCorrelator`,
  `paramCorrelator_aeThetaUnitIcc_eq_outputCorrelator`.

## Source correspondence

Source file: `letter.tex` (`arXiv:2601.14453v1`).

- Lattice kinetic scaling (, lattice scaling display):
  `latticeKineticTerm`, `latticeKineticTerm_eq_one_iff`, `latticeKineticTerm_one_eq_one_iff`,
  `latticeKineticTerm_two_eq_one_iff`, `latticeKineticTerm_eq_one_neg_of_three_le`.
- NN-QM duality, trivial representations, and `MeasCat` commuting triangle:
  `isStochasticProcess_comp_of_measurable`,
  `isStochasticProcess_of_architecture`, `uncountable_pi_real_of_real`,
  `uncountable_pi_real_of_Icc`, `NNRepresentation.thetaHom_comp_phiHom`,
  `hasNNRepresentation_iff_measCat_factorizes`.
- General exact and almost-sure GQS universality:
  `isExactGQS_of_polishSpace`, `isExactGQS_of_isLusinSpace`,
  `hasCountableParamNNRep_of_isExactGQS`, `hasUnitIntervalNNRep_of_isExactGQS`,
  `hasAENNRepresentation_piReal_of_isAlmostSureGQS`,
  `hasAENNRepresentation_unitIcc_of_isAlmostSureGQS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_14453

open MeasureTheory Set Filter Function CategoryTheory

section LatticeKineticScaling

/-- Effective contribution `a^d * (a^α / a)^2` of a discrete gradient kinetic term on a
`d`-dimensional lattice with spacing `a` and increment scaling `φ(x + a n) - φ(x) ~ a^α`. -/
noncomputable def latticeKineticTerm (d : ℕ) (a α : ℝ) : ℝ :=
  a ^ (d : ℝ) * (a ^ α / a) ^ 2

/-- Definitional expansion of `latticeKineticTerm`. -/
theorem latticeKineticTerm_def (d : ℕ) :
    latticeKineticTerm d = fun a α ↦ a ^ (d : ℝ) * (a ^ α / a) ^ 2 := (rfl)

@[simp, grind =]
theorem latticeKineticTerm_apply (d : ℕ) (a α : ℝ) :
    latticeKineticTerm d a α = a ^ (d : ℝ) * (a ^ α / a) ^ 2 := (rfl)

/-- Power-law simplification of `latticeKineticTerm` for positive lattice spacing `a > 0`. -/
theorem latticeKineticTerm_eq_rpow (d : ℕ) {a : ℝ} (ha : 0 < a) (α : ℝ) :
    latticeKineticTerm d a α = a ^ ((d : ℝ) + 2 * α - 2) := by
  rw [latticeKineticTerm_apply]
  have h1 : a ^ α / a = a ^ (α - 1) := by
    nth_rw 2 [← Real.rpow_one a]
    rw [← Real.rpow_sub ha α 1]
  have h2 : (a ^ (α - 1)) ^ 2 = a ^ ((α - 1) * (2 : ℕ)) := by
    rw [← Real.rpow_natCast (a ^ (α - 1)) 2, ← Real.rpow_mul ha.le]
  rw [h1, h2, ← Real.rpow_add ha]
  congr 1
  norm_num
  ring

/-- For `a > 0` with `a ≠ 1`, the lattice kinetic term equals `1` identically in `a` if and only if
the field increment exponent satisfies `α = 1 - d / 2`. -/
theorem latticeKineticTerm_eq_one_iff (d : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (α : ℝ) :
    latticeKineticTerm d a α = 1 ↔ α = 1 - (d : ℝ) / 2 := by
  rw [latticeKineticTerm_eq_rpow d ha α, Real.rpow_def_of_pos ha, Real.exp_eq_one_iff,
    mul_eq_zero]
  have hlog : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
  constructor
  · rintro (h | h)
    · exact (hlog h).elim
    · linarith
  · intro h
    right
    linarith

/-- In dimension `d = 1` (quantum mechanics), finite kinetic scaling yields `α = 1 / 2`, the
characteristic Hölder exponent of Brownian motion. -/
theorem latticeKineticTerm_one_eq_one_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (α : ℝ) :
    latticeKineticTerm 1 a α = 1 ↔ α = 1 / 2 := by
  rw [latticeKineticTerm_eq_one_iff 1 ha ha1 α]
  norm_num

/-- In dimension `d = 2`, finite kinetic scaling yields logarithmic/scale-invariant `α = 0`. -/
theorem latticeKineticTerm_two_eq_one_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (α : ℝ) :
    latticeKineticTerm 2 a α = 1 ↔ α = 0 := by
  rw [latticeKineticTerm_eq_one_iff 2 ha ha1 α]
  norm_num

/-- In dimensions `d ≥ 3`, finite kinetic scaling forces `α < 0`, signaling distributional field
configurations rather than pointwise functions. -/
theorem latticeKineticTerm_eq_one_neg_of_three_le {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≠ 1) {α : ℝ} (h : latticeKineticTerm d a α = 1) : α < 0 := by
  rw [latticeKineticTerm_eq_one_iff d ha ha1 α] at h
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

end LatticeKineticScaling

section DualityAndMeasCat

variable {Ω Υ T E : Type*}

/-- Any pair of measurable parameter and architecture maps `(θ, φ)` determines a stochastic process
`φ ∘ θ`. -/
theorem isStochasticProcess_comp_of_measurable [MeasurableSpace Ω] [MeasurableSpace Υ]
    [MeasurableSpace E] {θ : Ω → Υ} {φ : Υ → (T → E)}
    (hθ : Measurable θ) (hφ : Measurable φ) :
    IsStochasticProcess (φ ∘ θ) := by
  rw [isStochasticProcess_iff]
  exact hφ.comp hθ

/-- Any measurable pair `(θ, φ)` canonically forms an `NNRepresentation` of `φ ∘ θ`. -/
def nnRepresentation_comp_of_measurable [MeasurableSpace Ω] [MeasurableSpace Υ] [MeasurableSpace E]
    (θ : Ω → Υ) (φ : Υ → (T → E)) (hθ : Measurable θ) (hφ : Measurable φ) :
    NNRepresentation (φ ∘ θ) Υ where
  theta := θ
  phi := φ
  measurable_theta := hθ
  measurable_phi := hφ
  factorizes := rfl

/-- For a measurable pair `(θ, φ)` into real-valued paths, the induced parameter-space correlators
under `Measure.map θ P` coincide with the output-space correlators of `φ ∘ θ` under `P`. -/
theorem paramCorrelator_comp_eq_outputCorrelator [MeasurableSpace Ω] [MeasurableSpace Υ]
    (P : Measure Ω) (θ : Ω → Υ) (φ : Υ → (T → ℝ)) (hθ : Measurable θ) (hφ : Measurable φ)
    {n : ℕ} (t : Fin n → T) :
    paramCorrelator (Measure.map θ P) φ t = outputCorrelator P (φ ∘ θ) t :=
  paramCorrelator_eq_outputCorrelator_of_factorizes P (φ ∘ θ) θ φ hθ hφ rfl t

/-- For a measurable pair `(θ, φ)`, the joint marginal laws of `φ ∘ θ` under `P` equal the joint
marginal laws of `φ` under the parameter measure `Measure.map θ P`. -/
theorem jointMarginalLaw_comp_eq [MeasurableSpace Ω] [MeasurableSpace Υ] [MeasurableSpace E]
    (P : Measure Ω) (θ : Ω → Υ) (φ : Υ → (T → E)) (hθ : Measurable θ) (hφ : Measurable φ)
    {n : ℕ} (t : Fin n → T) :
    jointMarginalLaw P (φ ∘ θ) t = jointMarginalLaw (Measure.map θ P) φ t := by
  rw [jointMarginalLaw_eq_map_law P (isStochasticProcess_comp_of_measurable hθ hφ),
    jointMarginalLaw_eq_map_law (Measure.map θ P) ((isStochasticProcess_iff φ).mpr hφ),
    Measure.map_map hφ hθ]

/-- Conversely, every measurable architecture `φ : Υ → (T → E)` equipped with any parameter measure
`Q` determines a stochastic process `φ` on `(Υ, Q)`, realized by the identity-parameter NN
representation with parameter measure `Q`. -/
theorem isStochasticProcess_of_architecture [MeasurableSpace Υ] [MeasurableSpace E]
    (Q : Measure Υ) {φ : Υ → (T → E)} (hφ : Measurable φ) :
    IsStochasticProcess φ ∧
      ∃ rep : NNRepresentation φ Υ,
        rep = nnRepresentation_comp_of_measurable id φ measurable_id hφ ∧
          rep.parameterMeasure Q = Q := by
  refine ⟨(isStochasticProcess_iff φ).mpr hφ,
    nnRepresentation_comp_of_measurable id φ measurable_id hφ, rfl, ?_⟩
  rw [NNRepresentation.parameterMeasure_def]
  exact Measure.map_id

/-- For any measurable real-valued architecture `(Q, φ)`, parameter correlators equal output
correlators of the stochastic process `φ` on `(Υ, Q)`. -/
theorem paramCorrelator_eq_outputCorrelator_self [MeasurableSpace Υ]
    (Q : Measure Υ) (φ : Υ → (T → ℝ)) {n : ℕ} (t : Fin n → T) :
    paramCorrelator Q φ t = outputCorrelator Q φ t := by
  rw [paramCorrelator_def, outputCorrelator_def]

/-- Every stochastic process `x : Ω → (T → E)` admits the trivial NN representation on path space
`T → E`. -/
theorem hasNNRepresentation_trivial_of_isStochasticProcess [MeasurableSpace Ω] [MeasurableSpace E]
    {x : Ω → (T → E)} (hx : IsStochasticProcess x) :
    HasNNRepresentation x (T → E) := by
  rw [hasNNRepresentation_iff]
  exact ⟨NNRepresentation.trivial hx.measurable⟩

/-- Any non-degenerate closed interval `[a, b]` with `a < b` is uncountable. -/
theorem uncountable_Icc_of_lt {a b : ℝ} (hab : a < b) : Uncountable (Set.Icc a b) := by
  rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_Icc_real hab]
  exact Cardinal.aleph0_lt_continuum

/-- The path space `ℝ → ℝ` (and hence the parameter space of the trivial NN representation on
`T = ℝ`) is uncountable. -/
theorem uncountable_pi_real_of_real : Uncountable (ℝ → ℝ) :=
  Function.Injective.uncountable (f := fun r : ℝ ↦ fun _ : ℝ ↦ r) fun _ _ h ↦ congrFun h 0

/-- For `a < b`, the path space `Set.Icc a b → ℝ` (and hence the parameter space of the trivial NN
representation on `T = [a, b]`) is uncountable. -/
theorem uncountable_pi_real_of_Icc {a b : ℝ} (hab : a < b) : Uncountable (Set.Icc a b → ℝ) :=
  Function.Injective.uncountable (f := fun r : ℝ ↦ fun _ : Set.Icc a b ↦ r)
    fun _ _ h ↦ congrFun h ⟨a, left_mem_Icc.mpr hab.le⟩

/-- For any stochastic process on `T = ℝ`, the trivial NN representation has uncountable index set
and uncountable parameter space `ℝ → ℝ`. -/
theorem trivial_nnRep_real_uncountable [MeasurableSpace Ω] {x : Ω → (ℝ → ℝ)}
    (hx : IsStochasticProcess x) :
    Uncountable ℝ ∧ Uncountable (ℝ → ℝ) ∧ Nonempty (NNRepresentation x (ℝ → ℝ)) :=
  ⟨inferInstance, uncountable_pi_real_of_real, ⟨NNRepresentation.trivial hx.measurable⟩⟩

/-- For any stochastic process on `T = [a, b]` with `a < b`, the trivial NN representation has
uncountable index set and uncountable parameter space `Set.Icc a b → ℝ`. -/
theorem trivial_nnRep_Icc_uncountable [MeasurableSpace Ω] {a b : ℝ} (hab : a < b)
    {x : Ω → (Set.Icc a b → ℝ)} (hx : IsStochasticProcess x) :
    Uncountable (Set.Icc a b) ∧ Uncountable (Set.Icc a b → ℝ) ∧
      Nonempty (NNRepresentation x (Set.Icc a b → ℝ)) :=
  ⟨uncountable_Icc_of_lt hab, uncountable_pi_real_of_Icc hab,
    ⟨NNRepresentation.trivial hx.measurable⟩⟩

section MeasCatTriangle

universe u

variable {Ω' X' Υ' : Type u} [MeasurableSpace Ω'] [MeasurableSpace X'] [MeasurableSpace Υ']

/-- The parameter morphism `Θ : MeasCat.of Ω' ⟶ MeasCat.of Υ'` of an `NNRepresentation`. -/
def NNRepresentation.thetaHom {x : Ω' → X'} (rep : NNRepresentation x Υ') :
    MeasCat.of Ω' ⟶ MeasCat.of Υ' :=
  ⟨rep.theta, rep.measurable_theta⟩

/-- The architecture morphism `φ : MeasCat.of Υ' ⟶ MeasCat.of X'` of an `NNRepresentation`. -/
def NNRepresentation.phiHom {x : Ω' → X'} (rep : NNRepresentation x Υ') :
    MeasCat.of Υ' ⟶ MeasCat.of X' :=
  ⟨rep.phi, rep.measurable_phi⟩

/-- Commuting triangle in `MeasCat`: for any neural network representation of `x`, the composition
`thetaHom ≫ phiHom` equals the morphism `x` in `MeasCat`. -/
theorem NNRepresentation.thetaHom_comp_phiHom {x : Ω' → X'} (rep : NNRepresentation x Υ') :
    rep.thetaHom ≫ rep.phiHom = ⟨x, rep.measurable⟩ :=
  Subtype.ext rep.factorizes

/-- Categorical characterization: `x : Ω' → X'` admits a neural network representation with
parameter space `Υ'` if and only if `x` is measurable and factors in `MeasCat` through
`MeasCat.of Υ'`. -/
theorem hasNNRepresentation_iff_measCat_factorizes (x : Ω' → X') (Υ'' : Type u)
    [MeasurableSpace Υ''] :
    HasNNRepresentation x Υ'' ↔
      ∃ hx : Measurable x, ∃ (θ : MeasCat.of Ω' ⟶ MeasCat.of Υ'')
        (φ : MeasCat.of Υ'' ⟶ MeasCat.of X'), θ ≫ φ = ⟨x, hx⟩ := by
  rw [hasNNRepresentation_iff]
  constructor
  · rintro ⟨rep⟩
    exact ⟨rep.measurable, rep.thetaHom, rep.phiHom, rep.thetaHom_comp_phiHom⟩
  · rintro ⟨_, θ, φ, hfac⟩
    exact ⟨⟨θ.1, φ.1, θ.2, φ.2, congrArg Subtype.val hfac⟩⟩

end MeasCatTriangle

end DualityAndMeasCat

section GeneralGQSUniversality

variable {Ω X S T E Υ : Type*}

/-- Every measurable map into an uncountable Polish Borel space is an exact GQS. -/
theorem isExactGQS_of_polishSpace [MeasurableSpace Ω] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [Uncountable X] {x : Ω → X} (hx : Measurable x) :
    IsExactGQS x := by
  rw [isExactGQS_iff]
  exact ⟨hx, inferInstance, inferInstance⟩

/-- Every measurable map into an uncountable Lusin Borel space is an exact GQS. -/
theorem isExactGQS_of_isLusinSpace [MeasurableSpace Ω] [TopologicalSpace X] [IsLusinSpace X]
    [MeasurableSpace X] [BorelSpace X] [Uncountable X] {x : Ω → X} (hx : Measurable x) :
    IsExactGQS x := by
  rw [isExactGQS_iff]
  exact ⟨hx, MeasureTheory.IsLusinSpace.standardBorelSpace X, inferInstance⟩

/-- Borel isomorphism between any uncountable standard Borel space and `ℕ → ℝ`. -/
noncomputable def borelEquivPiReal_of_standardBorel (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] [Uncountable X] : X ≃ᵐ (ℕ → ℝ) :=
  have hncX : ¬ Countable X := Uncountable.not_countable
  have hncPi : ¬ Countable (ℕ → ℝ) :=
    (Function.Injective.uncountable (f := fun r : ℝ ↦ fun _ : ℕ ↦ r)
      fun _ _ h ↦ congrFun h 0).not_countable
  PolishSpace.measurableEquivOfNotCountable hncX hncPi

/-- Borel isomorphism between any uncountable standard Borel space and `[0, 1]`. -/
noncomputable def borelEquivUnitIcc_of_standardBorel (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] [Uncountable X] : X ≃ᵐ Set.Icc (0 : ℝ) 1 :=
  have : PolishSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.polishSpace
  have hncX : ¬ Countable X := Uncountable.not_countable
  have hncIcc : ¬ Countable (Set.Icc (0 : ℝ) 1) := (uncountable_Icc_of_lt zero_lt_one).not_countable
  PolishSpace.measurableEquivOfNotCountable hncX hncIcc

/-- Borel isomorphism between any uncountable standard Borel space and `ℝ`. -/
noncomputable def borelEquivReal_of_standardBorel (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] [Uncountable X] : X ≃ᵐ ℝ :=
  PolishSpace.measurableEquivOfNotCountable Uncountable.not_countable Uncountable.not_countable

/-- Canonical countable-parameter (`ℕ → ℝ`) neural network representation of an exact GQS. -/
noncomputable def nnRepPiReal [MeasurableSpace Ω] [MeasurableSpace X] {x : Ω → X}
    (hx : IsExactGQS x) : NNRepresentation x (ℕ → ℝ) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  NNRepresentation.ofMeasurableEquiv hx.measurable (borelEquivPiReal_of_standardBorel X)

/-- Canonical single-parameter (`[0, 1]`) neural network representation of an exact GQS. -/
noncomputable def nnRepUnitIcc [MeasurableSpace Ω] [MeasurableSpace X] {x : Ω → X}
    (hx : IsExactGQS x) : NNRepresentation x (Set.Icc (0 : ℝ) 1) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  NNRepresentation.ofMeasurableEquiv hx.measurable (borelEquivUnitIcc_of_standardBorel X)

/-- Every exact GQS admits a Borel-invertible countable-parameter NN representation in `ℕ → ℝ`. -/
theorem hasBijectiveMeasurableNNRep_piReal_of_isExactGQS [MeasurableSpace Ω] [MeasurableSpace X]
    {x : Ω → X} (hx : IsExactGQS x) : HasBijectiveMeasurableNNRep x (ℕ → ℝ) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  hasBijectiveMeasurableNNRep_of_measurableEquiv hx.measurable (borelEquivPiReal_of_standardBorel X)

/-- Every exact GQS admits a countable-parameter NN representation in `ℕ → ℝ`. -/
theorem hasCountableParamNNRep_of_isExactGQS [MeasurableSpace Ω] [MeasurableSpace X]
    {x : Ω → X} (hx : IsExactGQS x) : HasCountableParamNNRep x := by
  rw [hasCountableParamNNRep_iff]
  exact ⟨nnRepPiReal hx⟩

/-- Every exact GQS admits a Borel-invertible single-parameter NN representation in `[0, 1]`. -/
theorem hasBijectiveMeasurableNNRep_unitIcc_of_isExactGQS [MeasurableSpace Ω] [MeasurableSpace X]
    {x : Ω → X} (hx : IsExactGQS x) : HasBijectiveMeasurableNNRep x (Set.Icc (0 : ℝ) 1) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  hasBijectiveMeasurableNNRep_of_measurableEquiv hx.measurable
    (borelEquivUnitIcc_of_standardBorel X)

/-- Every exact GQS admits a single-parameter NN representation in `[0, 1]`. -/
theorem hasUnitIntervalNNRep_of_isExactGQS [MeasurableSpace Ω] [MeasurableSpace X]
    {x : Ω → X} (hx : IsExactGQS x) : HasUnitIntervalNNRep x := by
  rw [hasUnitIntervalNNRep_iff]
  exact ⟨nnRepUnitIcc hx⟩

/-- For any neural network representation of a stochastic process `x : Ω → (T → E)`, the joint
marginal laws of `rep.phi` under `rep.parameterMeasure P` equal the joint marginal laws of `x`
under `P`. -/
theorem jointMarginalLaw_parameterMeasure_eq [MeasurableSpace Ω] [MeasurableSpace Υ]
    [MeasurableSpace E] (P : Measure Ω) {x : Ω → (T → E)} (rep : NNRepresentation x Υ)
    {n : ℕ} (t : Fin n → T) :
    jointMarginalLaw (rep.parameterMeasure P) rep.phi t = jointMarginalLaw P x t := by
  rw [jointMarginalLaw_eq_map_law (rep.parameterMeasure P)
        ((isStochasticProcess_iff _).mpr rep.measurable_phi),
    rep.map_phi_parameterMeasure P,
    jointMarginalLaw_eq_map_law P rep.isStochasticProcess]

/-- Joint marginal law equality for the canonical countable-parameter representation
`nnRepPiReal`. -/
theorem jointMarginalLaw_nnRepPiReal_eq [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    {x : Ω → (T → E)} (hx : IsExactGQS x) {n : ℕ} (t : Fin n → T) :
    jointMarginalLaw ((nnRepPiReal hx).parameterMeasure P) (nnRepPiReal hx).phi t =
      jointMarginalLaw P x t :=
  jointMarginalLaw_parameterMeasure_eq P (nnRepPiReal hx) t

/-- Correlator equality for the canonical countable-parameter representation `nnRepPiReal`. -/
theorem paramCorrelator_nnRepPiReal_eq_outputCorrelator [MeasurableSpace Ω] (P : Measure Ω)
    {x : Ω → (T → ℝ)} (hx : IsExactGQS x) {n : ℕ} (t : Fin n → T) :
    paramCorrelator ((nnRepPiReal hx).parameterMeasure P) (nnRepPiReal hx).phi t =
      outputCorrelator P x t :=
  (nnRepPiReal hx).paramCorrelator_parameterMeasure_eq_outputCorrelator P t

/-- Correlator equality for the canonical unit-interval representation `nnRepUnitIcc`. -/
theorem paramCorrelator_nnRepUnitIcc_eq_outputCorrelator [MeasurableSpace Ω] (P : Measure Ω)
    {x : Ω → (T → ℝ)} (hx : IsExactGQS x) {n : ℕ} (t : Fin n → T) :
    paramCorrelator ((nnRepUnitIcc hx).parameterMeasure P) (nnRepUnitIcc hx).phi t =
      outputCorrelator P x t :=
  (nnRepUnitIcc hx).paramCorrelator_parameterMeasure_eq_outputCorrelator P t

private noncomputable def liftToSupport [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) : Ω → X := by
  classical
  exact fun ω ↦ ⟨if x ω ∈ X then x ω else (hx.nonempty.some : S), by
    split_ifs with h
    · exact h
    · exact hx.nonempty.some.property⟩

private theorem measurable_liftToSupport [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    Measurable (liftToSupport hx) := by
  classical
  exact (Measurable.ite (hx.measurable hx.measurableSet)
    hx.measurable measurable_const).subtype_mk

private theorem liftToSupport_ae_eq [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    (fun ω ↦ (liftToSupport hx ω : S)) =ᵐ[P] x := by
  classical
  filter_upwards [hx.ae_mem] with ω hω
  simp [liftToSupport, hω]

/-- Measurable piecewise countable-parameter map `Θ : Ω → (ℕ → ℝ)` for an almost-sure GQS. -/
noncomputable def aeThetaPiReal [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) : Ω → (ℕ → ℝ) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  borelEquivPiReal_of_standardBorel X ∘ liftToSupport hx

/-- Measurable architecture `φ : (ℕ → ℝ) → S` for an almost-sure GQS. -/
noncomputable def aePhiPiReal [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) : (ℕ → ℝ) → S :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  Subtype.val ∘ (borelEquivPiReal_of_standardBorel X).symm

/-- Measurable piecewise unit-interval parameter map `Θ : Ω → [0, 1]` for an almost-sure GQS. -/
noncomputable def aeThetaUnitIcc [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) : Ω → Set.Icc (0 : ℝ) 1 :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  borelEquivUnitIcc_of_standardBorel X ∘ liftToSupport hx

/-- Measurable unit-interval architecture `φ : [0, 1] → S` for an almost-sure GQS. -/
noncomputable def aePhiUnitIcc [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    Set.Icc (0 : ℝ) 1 → S :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  Subtype.val ∘ (borelEquivUnitIcc_of_standardBorel X).symm

theorem measurable_aeThetaPiReal [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    Measurable (aeThetaPiReal hx) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  (borelEquivPiReal_of_standardBorel X).measurable.comp (measurable_liftToSupport hx)

theorem measurable_aePhiPiReal [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    Measurable (aePhiPiReal hx) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  measurable_subtype_coe.comp (borelEquivPiReal_of_standardBorel X).symm.measurable

theorem measurable_aeThetaUnitIcc [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    Measurable (aeThetaUnitIcc hx) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  (borelEquivUnitIcc_of_standardBorel X).measurable.comp (measurable_liftToSupport hx)

theorem measurable_aePhiUnitIcc [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    Measurable (aePhiUnitIcc hx) :=
  have := hx.standardBorelSpace
  have := hx.uncountable
  measurable_subtype_coe.comp (borelEquivUnitIcc_of_standardBorel X).symm.measurable

theorem aePhiPiReal_aeThetaPiReal_ae_eq [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    (fun ω ↦ aePhiPiReal hx (aeThetaPiReal hx ω)) =ᵐ[P] x := by
  have := hx.standardBorelSpace
  have := hx.uncountable
  filter_upwards [liftToSupport_ae_eq hx] with ω hω
  simpa [aePhiPiReal, aeThetaPiReal] using hω

theorem aePhiUnitIcc_aeThetaUnitIcc_ae_eq [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    (fun ω ↦ aePhiUnitIcc hx (aeThetaUnitIcc hx ω)) =ᵐ[P] x := by
  have := hx.standardBorelSpace
  have := hx.uncountable
  filter_upwards [liftToSupport_ae_eq hx] with ω hω
  simpa [aePhiUnitIcc, aeThetaUnitIcc] using hω

/-- Every almost-sure GQS admits a countable-parameter almost-everywhere NN representation. -/
theorem hasAENNRepresentation_piReal_of_isAlmostSureGQS [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    HasAENNRepresentation P x (ℕ → ℝ) := by
  rw [hasAENNRepresentation_iff]
  exact ⟨aeThetaPiReal hx, aePhiPiReal hx, measurable_aeThetaPiReal hx,
    measurable_aePhiPiReal hx, aePhiPiReal_aeThetaPiReal_ae_eq hx⟩

/-- Every almost-sure GQS admits a unit-interval almost-everywhere NN representation. -/
theorem hasAENNRepresentation_unitIcc_of_isAlmostSureGQS [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {x : Ω → S} {X : Set S} (hx : IsAlmostSureGQS P x X) :
    HasAENNRepresentation P x (Set.Icc (0 : ℝ) 1) := by
  rw [hasAENNRepresentation_iff]
  exact ⟨aeThetaUnitIcc hx, aePhiUnitIcc hx, measurable_aeThetaUnitIcc hx,
    measurable_aePhiUnitIcc hx, aePhiUnitIcc_aeThetaUnitIcc_ae_eq hx⟩

/-- Correlator equality for the countable-parameter almost-everywhere NN representation of an
almost-sure GQS valued in `T → ℝ`. -/
theorem paramCorrelator_aeThetaPiReal_eq_outputCorrelator [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → (T → ℝ)} {X : Set (T → ℝ)} (hx : IsAlmostSureGQS P x X)
    {n : ℕ} (t : Fin n → T) :
    paramCorrelator (Measure.map (aeThetaPiReal hx) P) (aePhiPiReal hx) t =
      outputCorrelator P x t :=
  paramCorrelator_eq_outputCorrelator_of_ae_factorizes P x (aeThetaPiReal hx) (aePhiPiReal hx)
    (measurable_aeThetaPiReal hx) (measurable_aePhiPiReal hx)
    (aePhiPiReal_aeThetaPiReal_ae_eq hx) t

/-- Correlator equality for the unit-interval almost-everywhere NN representation of an almost-sure
GQS valued in `T → ℝ`. -/
theorem paramCorrelator_aeThetaUnitIcc_eq_outputCorrelator [MeasurableSpace Ω]
    {P : Measure Ω} {x : Ω → (T → ℝ)} {X : Set (T → ℝ)} (hx : IsAlmostSureGQS P x X)
    {n : ℕ} (t : Fin n → T) :
    paramCorrelator (Measure.map (aeThetaUnitIcc hx) P) (aePhiUnitIcc hx) t =
      outputCorrelator P x t :=
  paramCorrelator_eq_outputCorrelator_of_ae_factorizes P x (aeThetaUnitIcc hx) (aePhiUnitIcc hx)
    (measurable_aeThetaUnitIcc hx) (measurable_aePhiUnitIcc hx)
    (aePhiUnitIcc_aeThetaUnitIcc_ae_eq hx) t

end GeneralGQSUniversality

end Papers.arxiv_2601_14453
