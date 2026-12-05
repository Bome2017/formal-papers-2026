module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Mazzoncini, Hugo Defienne, Romain
   Alléaume, Sylvain Gigan, "Reconfigurable Optical Platform for One-way Quantum Communication
   Complexity", arXiv:2607.27181, https://arxiv.org/abs/2607.27181. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for One-Way Communication Complexity Benchmarks (`arXiv:2607.27181`)

This module defines the mathematical objects from Francesco Mazzoncini, Hugo Defienne,
Romain Alléaume, and Sylvain Gigan, *Reconfigurable Optical Platform for One-way Quantum
Communication Complexity* (`arXiv:2607.27181`), formulated on canonical `Mathlib`, `TauCeti`,
`Cslib`, and `CslibFrontier` carriers under standard Lean axioms.

## Main definitions

* `OneWayPublicCoinProtocol`: a `d`-bit one-way public-coin communication protocol over a
  probability space `(Ω, coinMeasure)`, together with its bridge `toCslibProtocol` to
  `Cslib.Communication.Protocol`.
* `BetaMatching`, `BetaPMValid`, `BetaPMRelation`, `epsBetaPM`: the `β`-Partial Matching
  (`βPM`) one-way communication problem and its classical error-probability bound
  (Main text §2.1.1, Theorem 1, `main.tex:251-259`).
* `permMatchingMatrix`, `hadamardBlockMatrix`, `swapOmegaMatrix`, `reorgMatrix`,
  `permOmegaMatrix`, `betaPMOperator`, `aliceAmplitudeVec`: Bob's linear decoding operator
  `L_{βPM}(y) = P^(ω) H P^(M)` and Alice's coherent-state amplitude vector
  (Supplementary Material §2, `main.tex:821-896`).
* `VSPromise`, `VSRelation`, `vsGaussianVecMeasure`, `vsPublicMeasure`, `argmaxFin`,
  `vsProtocol`, `vsThreshold`, `vsAdmissibleSet`, `vsXParam`, `epsVS`: the Vector in a
  Subspace (`VS`) problem, the explicit one-way public-coin classical protocol `π_VS`, and its
  error-probability upper bound `ε_VS(d, n)` (Main text §2.1.2, Theorem 2, `main.tex:279-306`;
  Supplementary Material §4, `main.tex:958-1006`).
* `vsClosedT`, `vsClosedU`, `vsClosedX`, `vsClosedA`, `vsClosedB`: closed-form auxiliary
  parameters for Supplementary Corollary 1 (`main.tex:1239-1275`).
-/

public section

namespace Papers.arxiv_2607_27181

open Cslib Cslib.Communication MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace MatrixOrder

/-! ### One-way public-coin communication protocols -/

/-- A one-way public-coin communication protocol with communication cost `d` bits from Alice
(holding `x : X`) to Bob (holding `y : Y`), producing an output in `Z` using shared public
randomness drawn from `(Ω, coinMeasure)`. -/
@[ext]
structure OneWayPublicCoinProtocol (d : ℕ) (Ω X Y Z : Type*) [MeasurableSpace Ω] where
  /-- Public-coin probability distribution. -/
  coinMeasure : Measure Ω
  /-- The public-coin distribution is a probability measure. -/
  isProb : IsProbabilityMeasure coinMeasure
  /-- Alice's `d`-bit message computed from the public coin and her input. -/
  alice : Ω → X → BitString d
  /-- Bob's local output computed from the public coin, Alice's `d`-bit message, and his input. -/
  bob : Ω → BitString d → Y → Z

namespace OneWayPublicCoinProtocol

variable {d : ℕ} {Ω X Y Z : Type*} [MeasurableSpace Ω]

/-- Execute a one-way public-coin protocol on a fixed public-coin realization `ω` and inputs
`(x, y)`. -/
@[expose]
def run (π : OneWayPublicCoinProtocol d Ω X Y Z) (ω : Ω) (x : X) (y : Y) : Z :=
  π.bob ω (π.alice ω x) y

/-- The probability (with respect to the public coin) that the protocol fails to satisfy
relation `R` on inputs `(x, y)`. -/
@[expose]
noncomputable def errorProb (π : OneWayPublicCoinProtocol d Ω X Y Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  π.coinMeasure.real {ω | ¬ R x y (π.run ω x y)}

/-- Every `d`-bit one-way Boolean protocol induces a deterministic `Cslib.Communication.Protocol`
for each coin outcome `ω`, where Alice sends `d` bits and Bob announces the 1-bit output. -/
def toCslibProtocol (π : OneWayPublicCoinProtocol d Ω X Y Bool) (ω : Ω) :
    Cslib.Communication.Protocol X Y Bool :=
  Protocol.aliceSend d (π.alice ω) fun m ↦ Protocol.bob (π.bob ω m) (.output false) (.output true)

/-- Running the induced `Cslib.Communication.Protocol` produces the same output as `run`. -/
@[simp]
theorem run_toCslibProtocol (π : OneWayPublicCoinProtocol d Ω X Y Bool) (ω : Ω) (x : X) (y : Y) :
    (π.toCslibProtocol ω).run x y = π.run ω x y := by
  simp only [toCslibProtocol, run, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output]
  cases π.bob ω (π.alice ω x) y <;> rfl

/-- The induced `Cslib.Communication.Protocol` has depth at most `d + 1` (Alice sends `d` bits,
Bob announces the 1-bit decision). -/
theorem depth_toCslibProtocol_le (π : OneWayPublicCoinProtocol d Ω X Y Bool) (ω : Ω) :
    (π.toCslibProtocol ω).depth ≤ d + 1 := by
  refine Protocol.depth_aliceSend_le fun _ ↦ ?_
  simp only [Protocol.depth_bob, Protocol.depth_output, max_self, le_refl]

/-- The error probability is always nonnegative. -/
theorem errorProb_nonneg (π : OneWayPublicCoinProtocol d Ω X Y Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    0 ≤ π.errorProb R x y :=
  MeasureTheory.measureReal_nonneg

/-- The error probability is at most `1`. -/
theorem errorProb_le_one (π : OneWayPublicCoinProtocol d Ω X Y Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    π.errorProb R x y ≤ 1 := by
  have : IsProbabilityMeasure π.coinMeasure := π.isProb
  exact MeasureTheory.measureReal_le_one

/-- Express the error probability as the `ENNReal.toReal` measure of the failure event. -/
theorem errorProb_eq_toReal (π : OneWayPublicCoinProtocol d Ω X Y Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    π.errorProb R x y = (π.coinMeasure {ω | ¬ R x y (π.run ω x y)}).toReal :=
  rfl

/-- Upper-bound the error probability by the measure of any event containing the failure event. -/
theorem errorProb_le_measureReal_of_subset (π : OneWayPublicCoinProtocol d Ω X Y Z)
    {R : X → Y → Z → Prop} {x : X} {y : Y} {S : Set Ω}
    (hsub : {ω | ¬ R x y (π.run ω x y)} ⊆ S) :
    π.errorProb R x y ≤ π.coinMeasure.real S := by
  have : IsProbabilityMeasure π.coinMeasure := π.isProb
  exact measureReal_mono hsub

end OneWayPublicCoinProtocol

/-! ### β-Partial Matching (`βPM`) problem and quantum linear operator -/

/-- A `β`-partial matching on `n` vertices consisting of `m = β n` pairwise disjoint edges
`(fst r, snd r)` with distinct endpoints (`main.tex:242-243`). -/
@[ext]
structure BetaMatching (n m : ℕ) where
  /-- First endpoint `i_r` of the `r`-th matched edge. -/
  fst : Fin m → Fin n
  /-- Second endpoint `j_r` of the `r`-th matched edge. -/
  snd : Fin m → Fin n
  /-- First endpoints of distinct edges are distinct. -/
  fst_injective : Function.Injective fst
  /-- Second endpoints of distinct edges are distinct. -/
  snd_injective : Function.Injective snd
  /-- Every first endpoint is distinct from every second endpoint. -/
  disjoint_endpoints : ∀ r s : Fin m, fst r ≠ snd s

namespace BetaMatching

variable {n m : ℕ}

/-- The two endpoints of each edge are distinct. -/
theorem fst_ne_snd (M : BetaMatching n m) (r : Fin m) : M.fst r ≠ M.snd r :=
  M.disjoint_endpoints r r

/-- The map placing all `2m` matched endpoints into `Fin n` via `Fin m ⊕ Fin m`. -/
def endpointMap (M : BetaMatching n m) : Fin m ⊕ Fin m → Fin n
  | .inl r => M.fst r
  | .inr r => M.snd r

/-- All `2m` endpoints of a `BetaMatching` are pairwise distinct. -/
theorem endpointMap_injective (M : BetaMatching n m) : Function.Injective M.endpointMap := by
  intro a b hab
  cases a with
  | inl r =>
    cases b with
    | inl s => exact congrArg Sum.inl (M.fst_injective hab)
    | inr s => exact absurd hab (M.disjoint_endpoints r s)
  | inr r =>
    cases b with
    | inl s => exact absurd hab.symm (M.disjoint_endpoints s r)
    | inr s => exact congrArg Sum.inr (M.snd_injective hab)

/-- The `Finset` of `2m` vertices covered by the matching `M`. -/
def vertices (M : BetaMatching n m) : Finset (Fin n) :=
  Finset.univ.image M.endpointMap

/-- A `BetaMatching n m` covers exactly `2 * m` vertices. -/
theorem card_vertices (M : BetaMatching n m) : M.vertices.card = 2 * m := by
  rw [vertices, Finset.card_image_of_injective _ M.endpointMap_injective]
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Membership in `M.vertices` holds iff a vertex is some `fst r` or `snd r`. -/
theorem mem_vertices_iff (M : BetaMatching n m) (v : Fin n) :
    v ∈ M.vertices ↔ (∃ r, M.fst r = v) ∨ (∃ r, M.snd r = v) := by
  simp only [vertices, Finset.mem_image, Finset.mem_univ, true_and, Sum.exists, endpointMap]

/-- Every `BetaMatching n m` satisfies `2 * m ≤ n`. -/
theorem two_mul_le (M : BetaMatching n m) : 2 * m ≤ n := by
  calc
    2 * m = M.vertices.card := M.card_vertices.symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- The `m`-bit parity string `z(x, M)` defined by `z_r = x_{i_r} ⊕ x_{j_r}`
(`main.tex:245-247`). -/
@[expose]
def parityString (M : BetaMatching n m) (x : BitString n) : BitString m :=
  fun r ↦ xor (x (M.fst r)) (x (M.snd r))

/-- Coordinate evaluation of `BetaMatching.parityString`. -/
theorem parityString_apply (M : BetaMatching n m) (x : BitString n) (r : Fin m) :
    M.parityString x r = xor (x (M.fst r)) (x (M.snd r)) :=
  rfl

end BetaMatching

/-- Promise condition for the `βPM` problem: Bob's string `ω` equals either `z(x, M)` or its
bitwise complement `¬z(x, M)` (`main.tex:249`). -/
@[expose]
def BetaPMValid {n m : ℕ} (x : BitString n) (y : BetaMatching n m × BitString m) : Prop :=
  y.2 = y.1.parityString x ∨ y.2 = fun r ↦ !(y.1.parityString x r)

/-- Correct Boolean output relation for the `βPM` problem: `false` (`0`) when `ω = z(x, M)` and
`true` (`1`) when `ω = ¬z(x, M)` (`main.tex:249,268`). -/
@[expose]
def BetaPMRelation {n m : ℕ} (x : BitString n) (y : BetaMatching n m × BitString m)
    (b : Bool) : Prop :=
  (y.2 = y.1.parityString x → b = false) ∧
    (y.2 = (fun r ↦ !(y.1.parityString x r)) → b = true)

/-- On any valid `βPM` instance with `m ≥ 1`, `BetaPMRelation` uniquely selects the Boolean answer
`decide (ω ≠ M.parityString x)`. -/
theorem betaPMRelation_iff_of_valid {n m : ℕ} (hm : 1 ≤ m) {x : BitString n}
    {M : BetaMatching n m} {ω : BitString m} (hvalid : BetaPMValid x (M, ω)) (b : Bool) :
    BetaPMRelation x (M, ω) b ↔ b = decide (ω ≠ M.parityString x) := by
  have hne : M.parityString x ≠ fun r ↦ !(M.parityString x r) := by
    intro h
    have h0 := congrFun h ⟨0, hm⟩
    cases hb : M.parityString x ⟨0, hm⟩ <;> simp [hb] at h0
  dsimp only [BetaPMValid] at hvalid
  rcases hvalid with hω | hω
  · rw [hω]
    simp only [BetaPMRelation, true_imp_iff, hne, false_imp_iff, and_true, ne_eq,
      not_true_eq_false, decide_false]
  · rw [hω]
    simp only [BetaPMRelation, hne.symm, false_imp_iff, true_imp_iff, true_and, ne_eq,
      not_false_eq_true, decide_true]

/-- Classical one-way error-probability upper bound `ε_{βPM}(d)` from Main text Theorem 1
(`main.tex:255-258`), parameterized by `n`, `m = β n`, and communication budget `d`. -/
@[expose]
noncomputable def epsBetaPM (n m d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    (((2 * m).choose k : ℝ) * ((n - 2 * m).choose (d - k) : ℝ)) /
      (2 * (n.choose d : ℝ)) *
      Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ)))

/-- Nonnegativity of `epsBetaPM`. -/
theorem epsBetaPM_nonneg (n m d : ℕ) : 0 ≤ epsBetaPM n m d := by
  unfold epsBetaPM
  refine Finset.sum_nonneg fun k _ ↦ ?_
  positivity

/-- Termwise comparison criterion for upper-bounding a `Finset.range (d + 1)` sum by
`epsBetaPM n m d`. -/
theorem sum_le_epsBetaPM {n m d : ℕ} {f : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.range (d + 1),
      f k ≤ (((2 * m).choose k : ℝ) * ((n - 2 * m).choose (d - k) : ℝ)) /
        (2 * (n.choose d : ℝ)) *
        Real.exp (-((k : ℝ) * ((k : ℝ) - 1)) / (4 * (m : ℝ)))) :
    ∑ k ∈ Finset.range (d + 1), f k ≤ epsBetaPM n m d :=
  Finset.sum_le_sum hf

/-! ### Supplementary §2: Bob's `βPM` quantum linear decoding operator -/

/-- Alice's coherent-state amplitude vector `(α / √n) (-1)^{x_i}` across `n` optical modes
(`main.tex:365`, Supplementary Material §2, `main.tex:827`). -/
@[expose]
noncomputable def aliceAmplitudeVec {n : ℕ} (α : ℂ) (x : BitString n) : Fin n → ℂ :=
  fun i ↦ α / (Real.sqrt n : ℂ) * (if x i then -1 else 1)

/-- Coordinate evaluation of `aliceAmplitudeVec`. -/
theorem aliceAmplitudeVec_apply {n : ℕ} (α : ℂ) (x : BitString n) (i : Fin n) :
    aliceAmplitudeVec α x i = α / (Real.sqrt n : ℂ) * (if x i then -1 else 1) :=
  rfl

/-- The `2m × n` matching selection/permutation matrix `P^(M)` mapping each edge `(i_k, j_k)`
to the adjacent mode pair `(2k, 2k+1)` (0-indexed version of `main.tex:835-837`). -/
@[expose]
def permMatchingMatrix {n m : ℕ} (M : BetaMatching n m) : Matrix (Fin (2 * m)) (Fin n) ℂ :=
  Matrix.of fun r c ↦
    if h : (r : ℕ) % 2 = 0 then
      if M.fst ⟨(r : ℕ) / 2, by omega⟩ = c then 1 else 0
    else
      if M.snd ⟨(r : ℕ) / 2, by omega⟩ = c then 1 else 0

/-- Entry evaluation of `permMatchingMatrix`. -/
theorem permMatchingMatrix_apply {n m : ℕ} (M : BetaMatching n m) (r : Fin (2 * m)) (c : Fin n) :
    permMatchingMatrix M r c =
      if (r : ℕ) % 2 = 0 then
        if M.fst ⟨(r : ℕ) / 2, by omega⟩ = c then 1 else 0
      else
        if M.snd ⟨(r : ℕ) / 2, by omega⟩ = c then 1 else 0 := by
  simp only [permMatchingMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- The `2m × 2m` block-Hadamard interference matrix `H = I_m ⊗ H_2` (`main.tex:847-849`). -/
@[expose]
noncomputable def hadamardBlockMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun r c ↦
    if (r : ℕ) / 2 = (c : ℕ) / 2 then
      if (r : ℕ) % 2 = 1 ∧ (c : ℕ) % 2 = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹
    else 0

/-- Entry evaluation of `hadamardBlockMatrix`. -/
theorem hadamardBlockMatrix_apply (m : ℕ) (r c : Fin (2 * m)) :
    hadamardBlockMatrix m r c =
      if (r : ℕ) / 2 = (c : ℕ) / 2 then
        if (r : ℕ) % 2 = 1 ∧ (c : ℕ) % 2 = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹
      else 0 :=
  rfl

/-- The `2m × 2m` pairwise swap matrix `P̃^(ω)` swapping mode pair `(2k, 2k+1)` iff `ω_k = true`
(`main.tex:873-879`). -/
@[expose]
def swapOmegaMatrix {m : ℕ} (ω : BitString m) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun r c ↦
    if h : (r : ℕ) / 2 = (c : ℕ) / 2 then
      if ω ⟨(r : ℕ) / 2, by omega⟩ then
        if (r : ℕ) % 2 ≠ (c : ℕ) % 2 then 1 else 0
      else
        if (r : ℕ) % 2 = (c : ℕ) % 2 then 1 else 0
    else 0

/-- Entry evaluation of `swapOmegaMatrix`. -/
theorem swapOmegaMatrix_apply {m : ℕ} (ω : BitString m) (r c : Fin (2 * m)) :
    swapOmegaMatrix ω r c =
      if (r : ℕ) / 2 = (c : ℕ) / 2 then
        if ω ⟨(r : ℕ) / 2, by omega⟩ then
          if (r : ℕ) % 2 ≠ (c : ℕ) % 2 then 1 else 0
        else
          if (r : ℕ) % 2 = (c : ℕ) % 2 then 1 else 0
      else 0 := by
  simp only [swapOmegaMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- The `2m × 2m` reorganization permutation matrix `G` placing even 0-indexed modes (odd
1-indexed modes) into the `H` region `{0, …, m - 1}` and odd 0-indexed modes into the `V` region
`{m, …, 2m - 1}` (`main.tex:883-889`). -/
@[expose]
def reorgMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun r c ↦
    if (r : ℕ) < m then
      if (c : ℕ) = 2 * (r : ℕ) then 1 else 0
    else
      if (c : ℕ) = 2 * ((r : ℕ) - m) + 1 then 1 else 0

/-- Entry evaluation of `reorgMatrix`. -/
theorem reorgMatrix_apply (m : ℕ) (r c : Fin (2 * m)) :
    reorgMatrix m r c =
      if (r : ℕ) < m then
        if (c : ℕ) = 2 * (r : ℕ) then 1 else 0
      else
        if (c : ℕ) = 2 * ((r : ℕ) - m) + 1 then 1 else 0 :=
  rfl

/-- Combined output permutation `P^(ω) = G P̃^(ω)` (`main.tex:892`). -/
@[expose]
def permOmegaMatrix {m : ℕ} (ω : BitString m) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  reorgMatrix m * swapOmegaMatrix ω

/-- Factor the action of `permOmegaMatrix ω` as `reorgMatrix m` applied to `swapOmegaMatrix ω`. -/
theorem permOmegaMatrix_mulVec {m : ℕ} (ω : BitString m) (v : Fin (2 * m) → ℂ) :
    (permOmegaMatrix ω).mulVec v = (reorgMatrix m).mulVec ((swapOmegaMatrix ω).mulVec v) := by
  rw [permOmegaMatrix, Matrix.mulVec_mulVec]

/-- Full `2m × n` linear decoding operator `L_{βPM}(M, ω) = P^(ω) H P^(M)` (`main.tex:830`). -/
@[expose]
noncomputable def betaPMOperator {n m : ℕ} (M : BetaMatching n m) (ω : BitString m) :
    Matrix (Fin (2 * m)) (Fin n) ℂ :=
  permOmegaMatrix ω * hadamardBlockMatrix m * permMatchingMatrix M

/-- Factor the action of `betaPMOperator M ω` through `permOmegaMatrix ω` and
`hadamardBlockMatrix m * permMatchingMatrix M`. -/
theorem betaPMOperator_mulVec {n m : ℕ} (M : BetaMatching n m) (ω : BitString m)
    (v : Fin n → ℂ) :
    (betaPMOperator M ω).mulVec v =
      (permOmegaMatrix ω).mulVec ((hadamardBlockMatrix m * permMatchingMatrix M).mulVec v) := by
  rw [betaPMOperator, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-! ### Vector in a Subspace (`VS`) problem, protocol `π_VS`, and bounds -/

/-- Valid input promise for the `n`-dimensional Vector in a Subspace (`VS`) problem:
`x ∈ S^{n-1}`, `dim H = ⌊n/2⌋`, and either `x ∈ H` or `x ∈ Hᗮ` (`main.tex:273`). -/
@[expose]
def VSPromise (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ‖x‖ = 1 ∧ Module.finrank ℝ H = n / 2 ∧ (x ∈ H ∨ x ∈ Hᗮ)

/-- Correct Boolean output relation for the `VS` problem: `false` (`0`) when `x ∈ H` and
`true` (`1`) when `x ∈ Hᗮ` (`main.tex:273`). -/
@[expose]
def VSRelation (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (b : Bool) : Prop :=
  (x ∈ H → b = false) ∧ (x ∈ Hᗮ → b = true)

/-- When `‖x‖ = 1` and `x ∈ H`, `VSRelation n x H b` holds iff `b = false`. -/
theorem vsRelation_iff_of_mem {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hx : ‖x‖ = 1) (hxH : x ∈ H) (b : Bool) :
    VSRelation n x H b ↔ b = false := by
  have hx_not_Hp : x ∉ Hᗮ := by
    intro hxHp
    have h0 : ⟪x, x⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hxH hxHp
    rw [real_inner_self_eq_norm_sq, hx, one_pow] at h0
    norm_num at h0
  simp only [VSRelation, hxH, hx_not_Hp, true_imp_iff, false_imp_iff, and_true]

/-- When `‖x‖ = 1` and `x ∈ Hᗮ`, `VSRelation n x H b` holds iff `b = true`. -/
theorem vsRelation_iff_of_mem_orthogonal {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hx : ‖x‖ = 1) (hxHp : x ∈ Hᗮ) (b : Bool) :
    VSRelation n x H b ↔ b = true := by
  have hx_not_H : x ∉ H := by
    intro hxH
    have h0 : ⟪x, x⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hxH hxHp
    rw [real_inner_self_eq_norm_sq, hx, one_pow] at h0
    norm_num at h0
  simp only [VSRelation, hx_not_H, hxHp, false_imp_iff, true_imp_iff, true_and]

/-- Centered isotropic Gaussian vector distribution `N(0, (1/n) I_n)` on `ℝ^n`
(`main.tex:966`). -/
@[expose]
noncomputable def vsGaussianVecMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- `vsGaussianVecMeasure n` is a probability measure. -/
instance isProbabilityMeasure_vsGaussianVecMeasure (n : ℕ) :
    IsProbabilityMeasure (vsGaussianVecMeasure n) := by
  unfold vsGaussianVecMeasure
  infer_instance

/-- Rescaling identity: `N(0, (1/n) I_n)` equals the pushforward of `stdGaussian (ℝ^n)` by
`(√n)⁻¹ • ·`. -/
theorem vsGaussianVecMeasure_eq_map_stdGaussian (n : ℕ) :
    vsGaussianVecMeasure n =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun v : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (n : ℝ))⁻¹ • v) := by
  unfold vsGaussianVecMeasure multivariateGaussian
  have hsqrt : CFC.sqrt ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (Real.sqrt (n : ℝ))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine CFC.sqrt_unique ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg n)]
    · rw [Matrix.nonneg_iff_posSemidef]
      exact Matrix.PosSemidef.one.smul (by positivity)
  rw [hsqrt]
  congr 1
  ext v i
  simp

/-- Public-coin product distribution of `2^d` independent Gaussian vectors
`z^1, …, z^{2^d} ~ N(0, (1/n) I_n)` (`main.tex:964-966`). -/
@[expose]
noncomputable def vsPublicMeasure (n d : ℕ) :
    Measure (Fin (2 ^ d) → EuclideanSpace ℝ (Fin n)) :=
  Measure.pi fun _ : Fin (2 ^ d) ↦ vsGaussianVecMeasure n

/-- `vsPublicMeasure n d` is a probability measure. -/
instance isProbabilityMeasure_vsPublicMeasure (n d : ℕ) :
    IsProbabilityMeasure (vsPublicMeasure n d) := by
  unfold vsPublicMeasure
  infer_instance

/-- Pushforward of `vsPublicMeasure n d` by a coordinatewise measurable family of maps. -/
theorem vsPublicMeasure_map_pi {n d : ℕ} {β : Type*} [MeasurableSpace β]
    {f : Fin (2 ^ d) → EuclideanSpace ℝ (Fin n) → β}
    (hf : ∀ j, AEMeasurable (f j) (vsGaussianVecMeasure n)) :
    (vsPublicMeasure n d).map (fun z j ↦ f j (z j)) =
      Measure.pi fun j : Fin (2 ^ d) ↦ (vsGaussianVecMeasure n).map (f j) := by
  unfold vsPublicMeasure
  exact Measure.pi_map_pi hf

/-- Deterministic tie-breaking argmax on `Fin k` (`k > 0`), selecting the smallest index
achieving `max_{j} f j`. -/
noncomputable def argmaxFin : {k : ℕ} → 0 < k → (Fin k → ℝ) → Fin k
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, _ => 0
  | k + 2, _, f =>
    let j := argmaxFin (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ f i.castSucc)
    if f j.castSucc < f (Fin.last (k + 1)) then Fin.last (k + 1) else j.castSucc

/-- `argmaxFin` attains the maximum value over all indices in `Fin k`. -/
theorem le_apply_argmaxFin :
    ∀ {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) (i : Fin k), f i ≤ f (argmaxFin hk f)
  | 0, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, f, i => by
    rw [Fin.eq_zero i]
    exact le_rfl
  | k + 2, _, f, i => by
    dsimp only [argmaxFin]
    set j := argmaxFin (Nat.succ_pos k) (fun r : Fin (k + 1) ↦ f r.castSucc)
    have ih : ∀ r : Fin (k + 1), f r.castSucc ≤ f j.castSucc :=
      le_apply_argmaxFin (Nat.succ_pos k) (fun r : Fin (k + 1) ↦ f r.castSucc)
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · split_ifs with hlt
      · exact le_rfl
      · exact le_of_not_gt hlt
    · split_ifs with hlt
      · exact (ih r).trans hlt.le
      · exact ih r

/-- The value at `argmaxFin` equals `Finset.univ.sup'`. -/
theorem apply_argmaxFin_eq_sup' {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    f (argmaxFin hk f) =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f := by
  apply le_antisymm
  · exact Finset.le_sup' f (Finset.mem_univ (argmaxFin hk f))
  · exact Finset.sup'_le _ _ fun i _ ↦ le_apply_argmaxFin hk f i

/-- `argmaxFin` is measurable as a function from `Fin k → ℝ` to `Fin k`. -/
@[fun_prop]
theorem measurable_argmaxFin : ∀ {k : ℕ} (hk : 0 < k), Measurable (argmaxFin hk)
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | 1, _ => measurable_const
  | k + 2, _ => by
    have hrec : Measurable fun f : Fin (k + 2) → ℝ ↦
        argmaxFin (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ f i.castSucc) :=
      (measurable_argmaxFin (Nat.succ_pos k)).comp
        (Measurable.of_eval fun i : Fin (k + 1) ↦ measurable_pi_apply i.castSucc)
    have hcast : Measurable (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) :=
      measurable_of_countable _
    have hidx : Measurable fun f : Fin (k + 2) → ℝ ↦
        (argmaxFin (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ f i.castSucc)).castSucc :=
      hcast.comp hrec
    have hval1 : Measurable fun f : Fin (k + 2) → ℝ ↦
        f (argmaxFin (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ f i.castSucc)).castSucc := by
      have heq : (fun f : Fin (k + 2) → ℝ ↦
          f (argmaxFin (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ f i.castSucc)).castSucc) =
          fun f ↦ ∑ i : Fin (k + 2),
            if (argmaxFin (Nat.succ_pos k) (fun r : Fin (k + 1) ↦ f r.castSucc)).castSucc = i then
              f i
            else 0 := by
        ext f
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact Measurable.ite (hidx (measurableSet_singleton i))
        (measurable_pi_apply i) measurable_const
    have hval2 : Measurable fun f : Fin (k + 2) → ℝ ↦ f (Fin.last (k + 1)) :=
      measurable_pi_apply (Fin.last (k + 1))
    change Measurable fun f : Fin (k + 2) → ℝ ↦
      if f (argmaxFin (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ f i.castSucc)).castSucc <
          f (Fin.last (k + 1)) then
        Fin.last (k + 1)
      else
        (argmaxFin (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ f i.castSucc)).castSucc
    exact Measurable.ite (measurableSet_lt hval1 hval2) measurable_const hidx

/-- The explicit `d`-bit one-way public-coin classical protocol `π_VS` for the `n`-dimensional
Vector in a Subspace problem (`main.tex:960-975`). -/
noncomputable def vsProtocol (n d : ℕ) :
    OneWayPublicCoinProtocol d (Fin (2 ^ d) → EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (Submodule ℝ (EuclideanSpace ℝ (Fin n))) Bool where
  coinMeasure := vsPublicMeasure n d
  isProb := inferInstance
  alice z x := (BitString.equivFin d).symm (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫)
  bob z msg H :=
    decide (‖H.starProjection (z (BitString.equivFin d msg))‖ ^ 2 <
      ‖Hᗮ.starProjection (z (BitString.equivFin d msg))‖ ^ 2)

/-- Running `vsProtocol n d` selects the argmax Gaussian vector and compares its squared
orthogonal projection norms onto `H` and `Hᗮ`. -/
theorem vsProtocol_run (n d : ℕ) (z : Fin (2 ^ d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (H : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (vsProtocol n d).run z x H =
      decide (‖H.starProjection (z (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫))‖ ^ 2 <
        ‖Hᗮ.starProjection (z (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫))‖ ^ 2) := by
  simp only [OneWayPublicCoinProtocol.run, vsProtocol, Equiv.apply_symm_apply]

/-- The public-coin measure of `vsProtocol n d` is `vsPublicMeasure n d`. -/
theorem vsProtocol_coinMeasure (n d : ℕ) :
    (vsProtocol n d).coinMeasure = vsPublicMeasure n d := by
  rfl

/-- Threshold `T_{t,u}` appearing on the right-hand side of Eq. (4) / Supp Eq. (17)
(`main.tex:303,1003,1184`). -/
@[expose]
noncomputable def vsThreshold (n d : ℕ) (t u : ℝ) : ℝ :=
  (Real.sqrt ((d : ℝ) / Real.pi) - t) ^ 2 /
    ((n : ℝ) / ((n : ℝ) - 1) + 2 * u * (n : ℝ) / Real.sqrt ((n : ℝ) - 1))

/-- Normalized form of `vsThreshold n d t u` separating the `1 / n` factor. -/
theorem vsThreshold_eq_div_inv {n d : ℕ} (hn : 2 ≤ n) (t u : ℝ) :
    vsThreshold n d t u =
      ((Real.sqrt ((d : ℝ) / Real.pi) - t) ^ 2 / (n : ℝ)) /
        (1 / ((n : ℝ) - 1) + 2 * u / Real.sqrt ((n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsq1_ne : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
  unfold vsThreshold
  field_simp [hn_pos.ne', hn1_pos.ne', hsq1_ne]

/-- The set of nonnegative real numbers `x` satisfying the chi-square inequality in
Theorem 2 (`main.tex:298-304,998-1004`). -/
@[expose]
def vsAdmissibleSet (n d : ℕ) (t u : ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧
    ((n : ℝ) - 1 + 2 * Real.sqrt (((n : ℝ) - 1) * x) + 2 * x) / (n : ℝ) ≤
      vsThreshold n d t u}

/-- The parameter `x_{t,u}` from Theorem 2 (`main.tex:298-305,998-1005`): the largest element
of `vsAdmissibleSet n d t u` when nonempty, and `0` otherwise. -/
noncomputable def vsXParam (n d : ℕ) (t u : ℝ) : ℝ :=
  @ite ℝ (vsAdmissibleSet n d t u).Nonempty (Classical.propDecidable _)
    (sSup (vsAdmissibleSet n d t u)) 0

/-- Value of `vsXParam` when the admissible set is nonempty. -/
theorem vsXParam_of_nonempty {n d : ℕ} {t u : ℝ} (hne : (vsAdmissibleSet n d t u).Nonempty) :
    vsXParam n d t u = sSup (vsAdmissibleSet n d t u) := by
  unfold vsXParam
  exact ite_eq_left hne

/-- Value of `vsXParam` when the admissible set is empty. -/
theorem vsXParam_of_empty {n d : ℕ} {t u : ℝ} (he : ¬ (vsAdmissibleSet n d t u).Nonempty) :
    vsXParam n d t u = 0 := by
  unfold vsXParam
  exact ite_eq_right he

/-- The admissible parameter region `{(t, u) | 0 < t < √(d/π), u > 0}` for `ε_VS(d, n)`
(`main.tex:286-289,986-989`). -/
@[expose]
def vsParamRegion (d : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < Real.sqrt ((d : ℝ) / Real.pi) ∧ 0 < p.2}

/-- The objective function `e^{-t^2/2} + 2 e^{-u^2/2} + e^{-x_{t,u}}` minimized in `ε_VS(d, n)`. -/
@[expose]
noncomputable def vsObjective (d n : ℕ) (t u : ℝ) : ℝ :=
  Real.exp (-(t ^ 2) / 2) + 2 * Real.exp (-(u ^ 2) / 2) + Real.exp (-(vsXParam n d t u))

/-- Evaluation formula for `vsObjective`. -/
theorem vsObjective_apply (d n : ℕ) (t u : ℝ) :
    vsObjective d n t u =
      Real.exp (-(t ^ 2) / 2) + 2 * Real.exp (-(u ^ 2) / 2) + Real.exp (-(vsXParam n d t u)) :=
  rfl

/-- The error-probability upper bound `ε_VS(d, n)` from Theorem 2
(`main.tex:284-296,984-996`). -/
@[expose]
noncomputable def epsVS (d n : ℕ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ vsObjective d n p.1 p.2) '' vsParamRegion d)

/-- `vsAdmissibleSet n d t u` is bounded above whenever `n ≥ 1`. -/
theorem bddAbove_vsAdmissibleSet {n d : ℕ} (hn : 1 ≤ n) (t u : ℝ) :
    BddAbove (vsAdmissibleSet n d t u) := by
  refine ⟨max 0 ((n : ℝ) * vsThreshold n d t u / 2), ?_⟩
  intro x hx
  rcases hx with ⟨hx0, hle⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hsq : 0 ≤ Real.sqrt (((n : ℝ) - 1) * x) := Real.sqrt_nonneg _
  have hmul : (n : ℝ) - 1 + 2 * Real.sqrt (((n : ℝ) - 1) * x) + 2 * x ≤
      vsThreshold n d t u * (n : ℝ) := (div_le_iff₀ hn_pos).mp hle
  have hx_le : x ≤ (n : ℝ) * vsThreshold n d t u / 2 := by nlinarith
  exact le_trans hx_le (le_max_right _ _)

/-- `vsXParam n d t u` is always nonnegative. -/
theorem vsXParam_nonneg {n d : ℕ} (hn : 1 ≤ n) (t u : ℝ) : 0 ≤ vsXParam n d t u := by
  by_cases hne : (vsAdmissibleSet n d t u).Nonempty
  · rw [vsXParam_of_nonempty hne]
    rcases hne with ⟨x, hx⟩
    exact le_trans hx.1 (le_csSup (bddAbove_vsAdmissibleSet hn t u) hx)
  · rw [vsXParam_of_empty hne]

/-- When `vsAdmissibleSet n d t u` is nonempty and `n ≥ 1`, `vsXParam n d t u` belongs to the
admissible set (and is therefore its maximum element). -/
theorem vsXParam_mem_of_nonempty {n d : ℕ} (hn : 1 ≤ n) {t u : ℝ}
    (hne : (vsAdmissibleSet n d t u).Nonempty) :
    vsXParam n d t u ∈ vsAdmissibleSet n d t u := by
  have hx0 : 0 ≤ vsXParam n d t u := vsXParam_nonneg hn t u
  rw [vsXParam_of_nonempty hne] at hx0 ⊢
  set g : ℝ → ℝ := fun x ↦ ((n : ℝ) - 1 + 2 * Real.sqrt (((n : ℝ) - 1) * x) + 2 * x) / (n : ℝ)
  have hg_cont : Continuous g := by
    unfold g
    fun_prop
  have hclosed : IsClosed {x : ℝ | g x ≤ vsThreshold n d t u} :=
    isClosed_le hg_cont continuous_const
  have hclosed_adm : IsClosed (vsAdmissibleSet n d t u) :=
    isClosed_Ici.inter hclosed
  exact hclosed_adm.csSup_mem hne (bddAbove_vsAdmissibleSet hn t u)

/-- Every element of `vsAdmissibleSet n d t u` is at most `vsXParam n d t u`. -/
theorem le_vsXParam_of_mem {n d : ℕ} (hn : 1 ≤ n) {t u x : ℝ}
    (hx : x ∈ vsAdmissibleSet n d t u) : x ≤ vsXParam n d t u := by
  have hne : (vsAdmissibleSet n d t u).Nonempty := ⟨x, hx⟩
  rw [vsXParam_of_nonempty hne]
  exact le_csSup (bddAbove_vsAdmissibleSet hn t u) hx

/-- `vsParamRegion d` is nonempty whenever `d ≥ 1`. -/
theorem vsParamRegion_nonempty {d : ℕ} (hd : 1 ≤ d) : (vsParamRegion d).Nonempty := by
  have hpos : 0 < Real.sqrt ((d : ℝ) / Real.pi) := by
    refine Real.sqrt_pos.mpr (div_pos ?_ Real.pi_pos)
    positivity
  exact ⟨(Real.sqrt ((d : ℝ) / Real.pi) / 2, 1), by
    refine ⟨by linarith, by linarith, zero_lt_one⟩⟩

/-- The image of `vsObjective d n` over `vsParamRegion d` is bounded below by `0`. -/
theorem bddBelow_vsObjective_image (d n : ℕ) :
    BddBelow ((fun p : ℝ × ℝ ↦ vsObjective d n p.1 p.2) '' vsParamRegion d) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  unfold vsObjective
  positivity

/-- For any `(t, u) ∈ vsParamRegion d`, `epsVS d n ≤ vsObjective d n t u`. -/
theorem epsVS_le_vsObjective {d n : ℕ} {t u : ℝ} (ht0 : 0 < t)
    (ht1 : t < Real.sqrt ((d : ℝ) / Real.pi)) (hu : 0 < u) :
    epsVS d n ≤ vsObjective d n t u := by
  refine csInf_le (bddBelow_vsObjective_image d n) ?_
  exact ⟨(t, u), ⟨ht0, ht1, hu⟩, rfl⟩

/-- If `c ≤ vsObjective d n t u` for all `0 < t < √(d/π)` and `u > 0`, then `c ≤ epsVS d n`. -/
theorem le_epsVS {d n : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc : ∀ t u : ℝ, 0 < t → t < Real.sqrt ((d : ℝ) / Real.pi) → 0 < u →
      c ≤ vsObjective d n t u) :
    c ≤ epsVS d n := by
  refine le_csInf ((vsParamRegion_nonempty hd).image _) ?_
  rintro _ ⟨⟨t, u⟩, ⟨ht0, ht1, hu⟩, rfl⟩
  exact hc t u ht0 ht1 hu

/-! ### Closed-form Corollary 1 parameters (`main.tex:1241-1262`) -/

/-- Auxiliary parameter `t_ε = √(2 ln(3 / ε))` from Supplementary Corollary 1 (`main.tex:1243`). -/
@[expose]
noncomputable def vsClosedT (ε : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (3 / ε))

/-- Auxiliary parameter `u_ε = √(2 ln(6 / ε))` from Supplementary Corollary 1 (`main.tex:1245`). -/
@[expose]
noncomputable def vsClosedU (ε : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (6 / ε))

/-- Auxiliary parameter `x_ε = ln(3 / ε)` from Supplementary Corollary 1 (`main.tex:1247`). -/
@[expose]
noncomputable def vsClosedX (ε : ℝ) : ℝ :=
  Real.log (3 / ε)

/-- Denominator coefficient `A_{ε,n} = n / (n - 1) + 2 u_ε n / √(n - 1)` from Supplementary
Corollary 1 (`main.tex:1251-1255`). -/
@[expose]
noncomputable def vsClosedA (ε : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) - 1) + 2 * vsClosedU ε * (n : ℝ) / Real.sqrt ((n : ℝ) - 1)

/-- Numerator coefficient `B_{ε,n} = (n - 1 + 2 √((n - 1) x_ε) + 2 x_ε) / n` from Supplementary
Corollary 1 (`main.tex:1257-1261`). -/
@[expose]
noncomputable def vsClosedB (ε : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) - 1 + 2 * Real.sqrt (((n : ℝ) - 1) * vsClosedX ε) + 2 * vsClosedX ε) / (n : ℝ)

/-- Positivity of `vsClosedT ε` for `0 < ε < 1`. -/
theorem vsClosedT_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < vsClosedT ε := by
  have hlog : 0 < Real.log (3 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  unfold vsClosedT
  exact Real.sqrt_pos.mpr (by positivity)

/-- Positivity of `vsClosedU ε` for `0 < ε < 1`. -/
theorem vsClosedU_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < vsClosedU ε := by
  have hlog : 0 < Real.log (6 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  unfold vsClosedU
  exact Real.sqrt_pos.mpr (by positivity)

/-- Positivity of `vsClosedX ε` for `0 < ε < 1`. -/
theorem vsClosedX_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < vsClosedX ε :=
  Real.log_pos (by rw [one_lt_div hε0]; linarith)

/-- Positivity of `vsClosedA ε n` for `0 < ε < 1` and `n ≥ 2`. -/
theorem vsClosedA_pos {ε : ℝ} {n : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn : 2 ≤ n) :
    0 < vsClosedA ε n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hu : 0 < vsClosedU ε := vsClosedU_pos hε0 hε1
  unfold vsClosedA
  positivity

/-- Positivity of `vsClosedB ε n` for `0 < ε < 1` and `n ≥ 2`. -/
theorem vsClosedB_pos {ε : ℝ} {n : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn : 2 ≤ n) :
    0 < vsClosedB ε n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx : 0 < vsClosedX ε := vsClosedX_pos hε0 hε1
  unfold vsClosedB
  have hsq : 0 ≤ Real.sqrt (((n : ℝ) - 1) * vsClosedX ε) := Real.sqrt_nonneg _
  exact div_pos (by linarith) hn_pos

/-- Exact value `exp (-t_ε² / 2) = ε / 3` for `0 < ε < 1`. -/
theorem exp_neg_sq_div_two_vsClosedT {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.exp (-(vsClosedT ε ^ 2) / 2) = ε / 3 := by
  have hlog : 0 < Real.log (3 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  unfold vsClosedT
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.log (3 / ε)),
    show -(2 * Real.log (3 / ε)) / 2 = -Real.log (3 / ε) by ring,
    Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Exact value `2 * exp (-u_ε² / 2) = ε / 3` for `0 < ε < 1`. -/
theorem two_mul_exp_neg_sq_div_two_vsClosedU {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 * Real.exp (-(vsClosedU ε ^ 2) / 2) = ε / 3 := by
  have hlog : 0 < Real.log (6 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  unfold vsClosedU
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.log (6 / ε)),
    show -(2 * Real.log (6 / ε)) / 2 = -Real.log (6 / ε) by ring,
    Real.exp_neg, Real.exp_log (by positivity), inv_div]
  ring

/-- Exact value `exp (-x_ε) = ε / 3` for `0 < ε`. -/
theorem exp_neg_vsClosedX {ε : ℝ} (hε0 : 0 < ε) :
    Real.exp (-(vsClosedX ε)) = ε / 3 := by
  unfold vsClosedX
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

end Papers.arxiv_2607_27181
