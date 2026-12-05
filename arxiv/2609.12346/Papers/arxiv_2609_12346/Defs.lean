module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Nengkun Yu, Tianrun Zhao, "The
   Low-Individual-Degree Test Without the Diagonal-Lines Test Is Not Quantum-Sound",
   arXiv:2609.12346, https://arxiv.org/abs/2609.12346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree
public import CslibFrontier.Foundations.Quantum.Algebra.Measurement
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi

/-!
# Definitions for the Reduced Low-Individual-Degree Test and Projective Strategies

This module formalizes Section 2 (Definitions 1–4) of Honghao Fu, Nengkun Yu, and Tianrun Zhao,
*"The Low-Individual-Degree Test Without the Diagonal-Lines Test Is Not Quantum-Sound"*
(`arXiv:2609.12346`, `FormalLargeQ.tex`), built directly on top of the `Cslib.PCP` two-prover game
and `Cslib.Quantum` measurement infrastructure under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2609_12346.IsAxisParallelLine`, `AxisParallelLine`, `LinePoly`: axis-parallel
  lines `ℓ = {u + t e_i : t ∈ F} ⊆ F^m` and univariate polynomial answers `f : ℓ → F` of degree at
  most `d` (`FormalLargeQ.tex`, Definitions 1 and 4).
* `Papers.arxiv_2609_12346.axisParallelLinesTest`, `selfConsistencyTest`,
  `reducedLowIndividualDegreeTest`: the axis-parallel lines test, self-consistency test, and
  reduced low-individual-degree test omitting diagonal lines (`FormalLargeQ.tex`, Definitions 1–3).
* `Papers.arxiv_2609_12346.ProjectiveStrategy` and `ProjectiveStrategy.toQuantumStrategy`:
  bipartite projective strategies for the reduced low-individual-degree test and their canonical
  embedding as `Cslib.PCP.QuantumStrategy` instances (`FormalLargeQ.tex`, Definition 4).
-/

public section

namespace Papers.arxiv_2609_12346

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum Matrix Finset
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

/-- A subset `ℓ ⊆ F^m` is an axis-parallel line if `ℓ = {u + t e_i : t ∈ F}` for some base point
`u ∈ F^m` and coordinate direction `i ∈ Fin m` (`FormalLargeQ.tex`, Definition 1). -/
def IsAxisParallelLine {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (ℓ : Finset (Point F m)) : Prop :=
  ∃ (u : Point F m) (i : Fin m), ℓ = linePoints u (Pi.single i 1)

theorem isAxisParallelLine_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {ℓ : Finset (Point F m)} :
    IsAxisParallelLine m ℓ ↔ ∃ (u : Point F m) (i : Fin m), ℓ = linePoints u (Pi.single i 1) :=
  Iff.rfl

/-- Every coordinate line `linePoints u (Pi.single i 1)` is an axis-parallel line. -/
theorem isAxisParallelLine_linePoints {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (u : Point F m) (i : Fin m) :
    IsAxisParallelLine m (linePoints u (Pi.single i 1)) :=
  ⟨u, i, rfl⟩

/-- Bundled axis-parallel line `ℓ ⊆ F^m` (`FormalLargeQ.tex`, Definitions 1 and 4). -/
@[ext]
structure AxisParallelLine (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) where
  /-- Point set of the axis-parallel line in `F^m`. -/
  points : Finset (Point F m)
  /-- Proof that `points` is of the form `{u + t e_i : t ∈ F}`. -/
  isAxisParallel : IsAxisParallelLine m points

section AxisParallelLineInstances

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

instance {m : ℕ} : DecidableEq (AxisParallelLine F m) :=
  fun ℓ₁ ℓ₂ ↦ decidable_of_iff (ℓ₁.points = ℓ₂.points) AxisParallelLine.ext_iff.symm

instance {m : ℕ} : Finite (AxisParallelLine F m) :=
  Finite.of_injective AxisParallelLine.points fun _ _ ↦ AxisParallelLine.ext

noncomputable instance {m : ℕ} : Fintype (AxisParallelLine F m) :=
  Fintype.ofFinite _

end AxisParallelLineInstances

/-- A univariate polynomial function `f : ℓ → F` of degree at most `d` on a line `ℓ ⊆ F^m`
(`FormalLargeQ.tex`, Definitions 1 and 4). -/
@[ext]
structure LinePoly (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (ℓ : Finset (Point F m)) (d : ℕ) where
  /-- Underlying function `ℓ → F` on the points of the line. -/
  toFun : ↥ℓ → F
  /-- Degree bound `deg(toFun) ≤ d` in affine line coordinates. -/
  hasDegree : LineHasDegree toFun d

section LinePolyAPI

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

instance {m d : ℕ} {ℓ : Finset (Point F m)} : FunLike (LinePoly F ℓ d) ↥ℓ F where
  coe := LinePoly.toFun
  coe_injective _ _ := LinePoly.ext

@[simp]
theorem LinePoly.coe_mk {m d : ℕ} {ℓ : Finset (Point F m)} (f : ↥ℓ → F)
    (hf : LineHasDegree f d) : ⇑(LinePoly.mk f hf) = f := by rfl

@[simp]
theorem LinePoly.toFun_eq_coe {m d : ℕ} {ℓ : Finset (Point F m)} (f : LinePoly F ℓ d) :
    f.toFun = ⇑f := by rfl

instance {m d : ℕ} {ℓ : Finset (Point F m)} : DecidableEq (LinePoly F ℓ d) :=
  fun f g ↦ decidable_of_iff (f.toFun = g.toFun) LinePoly.ext_iff.symm

instance {m d : ℕ} {ℓ : Finset (Point F m)} : Finite (LinePoly F ℓ d) :=
  Finite.of_injective LinePoly.toFun fun _ _ ↦ LinePoly.ext

noncomputable instance {m d : ℕ} {ℓ : Finset (Point F m)} : Fintype (LinePoly F ℓ d) :=
  Fintype.ofFinite _

/-- Constant zero polynomial on any line `ℓ ⊆ F^m`, witnessing nonemptiness of `LinePoly F ℓ d`. -/
def LinePoly.zero {m d : ℕ} {ℓ : Finset (Point F m)} (u v : Point F m)
    (hℓ : linePoints u v = ℓ) : LinePoly F ℓ d where
  toFun := 0
  hasDegree := ⟨u, v, hℓ, 0, by simp, fun _ ↦ by simp⟩

end LinePolyAPI

/-- **Axis-parallel lines test** (`FormalLargeQ.tex:389-406`, Definition 1) in ambient dimension
`m = n + 1` with degree bound `d`: sample a player role uniformly, sample `u ∈ F^{n+1}` and
`i ∈ Fin (n + 1)` independently and uniformly, send `ℓ = {u + t e_i : t ∈ F}` to the line player
and `u` to the point player, and accept iff the returned degree-`≤ d` polynomial `f : ℓ → F` and
value `a ∈ F` satisfy `f(u) = a`. -/
noncomputable abbrev axisParallelLinesTest (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    TwoProverGame (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) :=
  Cslib.PCP.LowIndividualDegree.branchGame (F := F) n d .axis

theorem axisParallelLinesTest_questions {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    (axisParallelLinesTest F n d).questions = axisQuestions (F := F) n := by
  simp [axisParallelLinesTest, branchGame_questions, branchQuestions_axis]

theorem axisParallelLinesTest_accepts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    (axisParallelLinesTest F n d).accepts = accepts d := by
  simp [axisParallelLinesTest, branchGame_accepts]

/-- **Self-consistency test** (`FormalLargeQ.tex:408-412`, Definition 2) in ambient dimension
`m = n + 1`: sample `u ∈ F^{n+1}` uniformly, send `u` to both Alice and Bob, and accept iff their
returned field values `a, b ∈ F` satisfy `a = b`. -/
noncomputable abbrev selfConsistencyTest (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    TwoProverGame (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) :=
  Cslib.PCP.LowIndividualDegree.branchGame (F := F) n d .consistency

theorem selfConsistencyTest_questions {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    (selfConsistencyTest F n d).questions = consistencyQuestions (F := F) (m := n + 1) := by
  simp [selfConsistencyTest, branchGame_questions, branchQuestions_consistency]

theorem selfConsistencyTest_accepts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    (selfConsistencyTest F n d).accepts = accepts d := by
  simp [selfConsistencyTest, branchGame_accepts]

/-- Question distribution of the **reduced low-individual-degree test** (`FormalLargeQ.tex:414-418`,
Definition 3), choosing the axis-parallel lines test or the self-consistency test each with
probability `1/2` and omitting the diagonal-lines test. -/
noncomputable def reducedLowIndividualDegreeQuestions (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) : PMF (Question F (n + 1) × Question F (n + 1)) :=
  (uniformOfFintype Bool).bind fun b ↦
    if b then axisQuestions (F := F) n else consistencyQuestions (F := F) (m := n + 1)

/-- Real-valued question weight of `reducedLowIndividualDegreeQuestions` as the equal-weight
average of `axisQuestions` and `consistencyQuestions`. -/
theorem reducedLowIndividualDegreeQuestions_toReal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) (x y : Question F (n + 1)) :
    (reducedLowIndividualDegreeQuestions F n (x, y)).toReal =
      ((axisQuestions (F := F) n (x, y)).toReal +
        (consistencyQuestions (F := F) (m := n + 1) (x, y)).toReal) / 2 := by
  simp only [reducedLowIndividualDegreeQuestions, PMF.bind_apply, tsum_fintype,
    Fintype.sum_bool, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **Reduced low-individual-degree test** (`FormalLargeQ.tex:414-418`, Definition 3) in ambient
dimension `m = n + 1` with degree bound `d`: run `axisParallelLinesTest` or `selfConsistencyTest`
with probability `1/2` each, omitting the diagonal-lines test. -/
noncomputable def reducedLowIndividualDegreeTest (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    TwoProverGame (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) where
  questions := reducedLowIndividualDegreeQuestions F n
  accepts := accepts d

theorem reducedLowIndividualDegreeTest_questions {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    (reducedLowIndividualDegreeTest F n d).questions = reducedLowIndividualDegreeQuestions F n := by
  rfl

theorem reducedLowIndividualDegreeTest_accepts {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    (reducedLowIndividualDegreeTest F n d).accepts = accepts d := by
  rfl

/-- **Projective strategy** (`FormalLargeQ.tex:420-444`, Definition 4) for the reduced
low-individual-degree test over `F^m` with degree bound `d` on finite-dimensional Hilbert spaces
`ℂ^ι` (Alice) and `ℂ^κ` (Bob). -/
@[ext]
structure ProjectiveStrategy (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ)
    (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  /-- Shared bipartite quantum state `|ψ⟩ ∈ ℂ^ι ⊗ ℂ^κ`. -/
  state : EuclideanSpace ℂ (ι × κ)
  /-- Unit-norm condition `‖|ψ⟩‖ = 1`. -/
  norm_state : ‖state‖ = 1
  /-- Alice's point measurements `A^{Alice, u} = {A^{Alice, u}_a}_{a ∈ F}` for `u ∈ F^m`. -/
  alicePoint : Point F m → POVM F ι
  /-- Projectivity of Alice's point measurements. -/
  alicePoint_isProjective : ∀ u, (alicePoint u).toMeasurement.IsProjective
  /-- Alice's axis-parallel line measurements `B^{Alice, ℓ} = {B^{Alice, ℓ}_f}_f`. -/
  aliceLine : (ℓ : AxisParallelLine F m) → POVM (LinePoly F ℓ.points d) ι
  /-- Projectivity of Alice's axis-parallel line measurements. -/
  aliceLine_isProjective : ∀ ℓ, (aliceLine ℓ).toMeasurement.IsProjective
  /-- Bob's point measurements `A^{Bob, u} = {A^{Bob, u}_a}_{a ∈ F}` for `u ∈ F^m`. -/
  bobPoint : Point F m → POVM F κ
  /-- Projectivity of Bob's point measurements. -/
  bobPoint_isProjective : ∀ u, (bobPoint u).toMeasurement.IsProjective
  /-- Bob's axis-parallel line measurements `B^{Bob, ℓ} = {B^{Bob, ℓ}_f}_f`. -/
  bobLine : (ℓ : AxisParallelLine F m) → POVM (LinePoly F ℓ.points d) κ
  /-- Projectivity of Bob's axis-parallel line measurements. -/
  bobLine_isProjective : ∀ ℓ, (bobLine ℓ).toMeasurement.IsProjective

namespace ProjectiveStrategy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem const_isProjective {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (a₀ : α) : (POVM.const a₀ : POVM α β).toMeasurement.IsProjective := by
  intro a
  simp only [POVM.toMeasurement_effect, POVM.const]
  split_ifs <;> simp

private theorem isProjective_map_of_injective {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] {M : POVM α γ}
    (hM : M.toMeasurement.IsProjective) {g : α → β} (hg : Function.Injective g) :
    (M.toMeasurement.map g).toPOVM.toMeasurement.IsProjective := by
  intro b
  simp only [POVM.toMeasurement_effect, Measurement.toPOVM_effect, Measurement.map_effect]
  by_cases hb : ∃ a, g a = b
  · obtain ⟨a, rfl⟩ := hb
    have hsub : (univ.filter fun a' ↦ g a' = g a) = {a} := by
      ext a'
      simp [hg.eq_iff]
    rw [hsub, sum_singleton]
    exact hM a
  · push Not at hb
    have hsub : (univ.filter fun a' ↦ g a' = b) = ∅ := by
      ext a'
      simp [hb a']
    rw [hsub, sum_empty, mul_zero]

private theorem encodeLinePoly_injective {ℓ : Finset (Point F m)} :
    Function.Injective (fun f : LinePoly F ℓ d ↦ (Sum.inr ⟨ℓ, f.toFun⟩ : Answer F m)) := by
  intro f₁ f₂ h
  injection h with h'
  exact LinePoly.ext (eq_of_heq (Sigma.mk.inj h').2)

/-- Alice's question-indexed `POVM` on `Question F m` induced by a `ProjectiveStrategy`. -/
noncomputable def aliceQuestionPOVM (S : ProjectiveStrategy F m d ι κ) :
    Question F m → POVM (Answer F m) ι
  | .point u => ((S.alicePoint u).toMeasurement.map Sum.inl).toPOVM
  | .axis ℓ => by
      classical
      exact if hℓ : IsAxisParallelLine m ℓ then
        ((S.aliceLine ⟨ℓ, hℓ⟩).toMeasurement.map fun f ↦ Sum.inr ⟨ℓ, f.toFun⟩).toPOVM
      else
        POVM.const (Sum.inl 0)
  | .diagonal _ => POVM.const (Sum.inl 0)

/-- Bob's question-indexed `POVM` on `Question F m` induced by a `ProjectiveStrategy`. -/
noncomputable def bobQuestionPOVM (S : ProjectiveStrategy F m d ι κ) :
    Question F m → POVM (Answer F m) κ
  | .point u => ((S.bobPoint u).toMeasurement.map Sum.inl).toPOVM
  | .axis ℓ => by
      classical
      exact if hℓ : IsAxisParallelLine m ℓ then
        ((S.bobLine ⟨ℓ, hℓ⟩).toMeasurement.map fun f ↦ Sum.inr ⟨ℓ, f.toFun⟩).toPOVM
      else
        POVM.const (Sum.inl 0)
  | .diagonal _ => POVM.const (Sum.inl 0)

/-- Canonical embedding of a `ProjectiveStrategy` into `Cslib.PCP.QuantumStrategy`. -/
noncomputable def toQuantumStrategy (S : ProjectiveStrategy F m d ι κ) :
    QuantumStrategy (Question F m) (Question F m) (Answer F m) (Answer F m) ι κ where
  state := S.state
  norm_state := S.norm_state
  alice := S.aliceQuestionPOVM
  bob := S.bobQuestionPOVM

/-- Every question measurement of Alice in `S.toQuantumStrategy` is projective. -/
theorem toQuantumStrategy_alice_isProjective (S : ProjectiveStrategy F m d ι κ)
    (q : Question F m) : (S.toQuantumStrategy.alice q).toMeasurement.IsProjective := by
  cases q with
  | point u =>
    exact isProjective_map_of_injective (S.alicePoint_isProjective u) Sum.inl_injective
  | axis ℓ =>
    classical
    dsimp only [toQuantumStrategy, aliceQuestionPOVM]
    split_ifs with hℓ
    · exact isProjective_map_of_injective (S.aliceLine_isProjective ⟨ℓ, hℓ⟩)
        encodeLinePoly_injective
    · exact const_isProjective _
  | diagonal _ =>
    exact const_isProjective _

/-- Every question measurement of Bob in `S.toQuantumStrategy` is projective. -/
theorem toQuantumStrategy_bob_isProjective (S : ProjectiveStrategy F m d ι κ)
    (q : Question F m) : (S.toQuantumStrategy.bob q).toMeasurement.IsProjective := by
  cases q with
  | point u =>
    exact isProjective_map_of_injective (S.bobPoint_isProjective u) Sum.inl_injective
  | axis ℓ =>
    classical
    dsimp only [toQuantumStrategy, bobQuestionPOVM]
    split_ifs with hℓ
    · exact isProjective_map_of_injective (S.bobLine_isProjective ⟨ℓ, hℓ⟩)
        encodeLinePoly_injective
    · exact const_isProjective _
  | diagonal _ =>
    exact const_isProjective _

@[simp]
theorem toQuantumStrategy_state (S : ProjectiveStrategy F m d ι κ) :
    S.toQuantumStrategy.state = S.state := by rfl

theorem toQuantumStrategy_alice_point_effect (S : ProjectiveStrategy F m d ι κ)
    (u : Point F m) (a : F) :
    (S.toQuantumStrategy.alice (.point u)).effect (Sum.inl a) = (S.alicePoint u).effect a := by
  simp [toQuantumStrategy, aliceQuestionPOVM, Measurement.map_effect, sum_filter]

theorem toQuantumStrategy_alice_point_effect_inr (S : ProjectiveStrategy F m d ι κ)
    (u : Point F m) (g : Σ L : Finset (Point F m), ↥L → F) :
    (S.toQuantumStrategy.alice (.point u)).effect (Sum.inr g) = 0 := by
  simp [toQuantumStrategy, aliceQuestionPOVM, Measurement.map_effect]

theorem toQuantumStrategy_bob_point_effect (S : ProjectiveStrategy F m d ι κ)
    (u : Point F m) (b : F) :
    (S.toQuantumStrategy.bob (.point u)).effect (Sum.inl b) = (S.bobPoint u).effect b := by
  simp [toQuantumStrategy, bobQuestionPOVM, Measurement.map_effect, sum_filter]

theorem toQuantumStrategy_bob_point_effect_inr (S : ProjectiveStrategy F m d ι κ)
    (u : Point F m) (g : Σ L : Finset (Point F m), ↥L → F) :
    (S.toQuantumStrategy.bob (.point u)).effect (Sum.inr g) = 0 := by
  simp [toQuantumStrategy, bobQuestionPOVM, Measurement.map_effect]

theorem toQuantumStrategy_alice_axis_effect (S : ProjectiveStrategy F m d ι κ)
    (ℓ : AxisParallelLine F m) (ans : Answer F m) :
    (S.toQuantumStrategy.alice (.axis ℓ.points)).effect ans =
      ∑ f : LinePoly F ℓ.points d with (Sum.inr ⟨ℓ.points, f.toFun⟩ : Answer F m) = ans,
        (S.aliceLine ℓ).effect f := by
  classical
  simp [toQuantumStrategy, aliceQuestionPOVM, ℓ.isAxisParallel, Measurement.map_effect]

theorem toQuantumStrategy_bob_axis_effect (S : ProjectiveStrategy F m d ι κ)
    (ℓ : AxisParallelLine F m) (ans : Answer F m) :
    (S.toQuantumStrategy.bob (.axis ℓ.points)).effect ans =
      ∑ f : LinePoly F ℓ.points d with (Sum.inr ⟨ℓ.points, f.toFun⟩ : Answer F m) = ans,
        (S.bobLine ℓ).effect f := by
  classical
  simp [toQuantumStrategy, bobQuestionPOVM, ℓ.isAxisParallel, Measurement.map_effect]

end ProjectiveStrategy

end Papers.arxiv_2609_12346
