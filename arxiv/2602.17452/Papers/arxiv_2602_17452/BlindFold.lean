module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wyatt Benno, Alberto Centelles, Antoine
   Douchet, Khalil Gibran, "Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero
   Knowledge", arXiv:2602.17452, https://arxiv.org/abs/2602.17452. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import Papers.arxiv_2602_17452.RelaxedR1CS

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The BlindFold Zero-Knowledge Folding Protocol

This module formalizes the BlindFold protocol from Section 3.1 (`main.tex:316-437`) of
`arXiv:2602.17452`, including:

* relaxed R1CS instance and witness layouts with per-round commitments `R̄ᵢ` and PCS evaluation
  commitments `V̄ᵢ` (`main.tex:329-340`),
* the Nova-style instance and witness folding maps (`main.tex:364-380`),
* the BlindFold prover (`main.tex:389-407`) and verifier (`main.tex:409-436`),
* completeness, 3-special soundness (extracting a standard R1CS witness or a concrete Pedersen
  binding collision), and perfect honest-verifier zero-knowledge (HVZK) instantiated on
  `Cslib.Crypto.PrimeOrderGroupFamily`.

## Main definitions

* `Papers.arxiv_2602_17452.assembleZ`: assembles `(u, x, W)` into the full R1CS vector `Z`.
* `Papers.arxiv_2602_17452.BlindFoldSpec`, `BlindFoldInstance`, `BlindFoldWitness`,
  `BlindFoldRandomness`, `BlindFoldProof`: protocol parameters and transcript types.
* `Papers.arxiv_2602_17452.IsValidRelaxedPair`, `IsValidNonRelaxedPair`: validity predicates
  matching Verifier Checks 1–7 (`main.tex:414-436`).
* `Papers.arxiv_2602_17452.blindFoldProver`, `BlindFoldVerifierAccepts`: prover and verifier.
* `Papers.arxiv_2602_17452.blindFoldRealDist`, `blindFoldSimDist`: real and simulated proof
  distributions for HVZK.

## Main results

* `blindFold_complete`: every valid non-relaxed instance-witness pair yields an accepting proof.
* `blindFold_three_special_soundness`: three accepting proofs for the same `(U₁, U₂, T̄)` and
  pairwise distinct challenges yield either a valid non-relaxed witness for `U₁` or an explicit
  vector Pedersen binding collision.
* `blindFold_perfect_hvzk` and `blindFold_perfect_hvzk_primeOrderGroupFamily`: exact `PMF`
  equality between real and simulated proof distributions for every nonzero challenge `r`.
* `nonvacuity_blindFold`: concrete non-degenerate instantiation over `ZMod 5`.
-/

public section

namespace Papers.arxiv_2602_17452

open Matrix

/-! ### Full Witness Vector Assembly -/

/-- Assemble the R1CS vector `Z = [u, x, W]` from scalar `u`, public input vector `x`, and
private witness vector `W` (`main.tex:444-450`). -/
def assembleZ {R : Type*} {nX nW : ℕ} (u : R) (x : Fin nX → R) (W : Fin nW → R) :
    Fin (1 + nX + nW) → R :=
  Fin.append (Fin.append (fun _ : Fin 1 ↦ u) x) W

/-- Reading the relaxation scalar slot of `assembleZ u x W` yields `u`. -/
@[simp]
theorem assembleZ_scalar {R : Type*} {nX nW : ℕ} (u : R) (x : Fin nX → R) (W : Fin nW → R)
    (k : Fin 1) :
    assembleZ u x W (Fin.castAdd nW (Fin.castAdd nX k)) = u := by
  simp [assembleZ]

/-- Reading a public-input slot of `assembleZ u x W` yields `x i`. -/
@[simp]
theorem assembleZ_pub {R : Type*} {nX nW : ℕ} (u : R) (x : Fin nX → R) (W : Fin nW → R)
    (i : Fin nX) :
    assembleZ u x W (Fin.castAdd nW (Fin.natAdd 1 i)) = x i := by
  simp [assembleZ]

/-- Reading a private-witness slot of `assembleZ u x W` yields `W i`. -/
@[simp]
theorem assembleZ_wit {R : Type*} {nX nW : ℕ} (u : R) (x : Fin nX → R) (W : Fin nW → R)
    (i : Fin nW) :
    assembleZ u x W (Fin.natAdd (1 + nX) i) = W i := by
  simp [assembleZ]

/-- `assembleZ` preserves vector addition. -/
theorem assembleZ_add {R : Type*} [Add R] {nX nW : ℕ}
    (u₁ u₂ : R) (x₁ x₂ : Fin nX → R) (W₁ W₂ : Fin nW → R) :
    assembleZ (u₁ + u₂) (x₁ + x₂) (W₁ + W₂) = assembleZ u₁ x₁ W₁ + assembleZ u₂ x₂ W₂ := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k; simp [assembleZ]
    · intro k; simp [assembleZ]
  · intro j; simp [assembleZ]

/-- `assembleZ` preserves scalar multiplication. -/
theorem assembleZ_smul {R : Type*} [Mul R] {nX nW : ℕ}
    (r u : R) (x : Fin nX → R) (W : Fin nW → R) :
    assembleZ (r * u) (r • x) (r • W) = r • assembleZ u x W := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k; simp [assembleZ]
    · intro k; simp [assembleZ]
  · intro j; simp [assembleZ]

/-- Linear combination law for `assembleZ`. -/
theorem assembleZ_linear_comb {R : Type*} [Semiring R] {nX nW : ℕ}
    (u₁ u₂ r : R) (x₁ x₂ : Fin nX → R) (W₁ W₂ : Fin nW → R) :
    assembleZ (u₁ + r * u₂) (x₁ + r • x₂) (W₁ + r • W₂) =
      assembleZ u₁ x₁ W₁ + r • assembleZ u₂ x₂ W₂ := by
  rw [assembleZ_add, assembleZ_smul]

/-! ### BlindFold Protocol Specification and Transcript Types -/

/-- Parameters of a BlindFold instance: R1CS matrices, witness index maps for round coefficients
and PCS evaluations, and Pedersen commitment keys (`main.tex:329-340, 424-429`). -/
structure BlindFoldSpec (R G : Type*) where
  /-- Number of R1CS constraints `m`. -/
  m : ℕ
  /-- Number of public input slots `|x|`. -/
  nX : ℕ
  /-- Number of private witness slots `|W|`. -/
  nW : ℕ
  /-- Number of sumcheck rounds `N`. -/
  numRounds : ℕ
  /-- Number of polynomial coefficients committed in round `i`. -/
  roundLen : Fin numRounds → ℕ
  /-- Number of extra PCS evaluation commitment constraints. -/
  numEval : ℕ
  /-- Underlying R1CS system `(A, B, C)`. -/
  sys : R1CSSystem R m (1 + nX + nW)
  /-- Witness slot embedding for each round's polynomial coefficients (`main.tex:401, 424`). -/
  coeffIdx : ∀ i : Fin numRounds, Fin (roundLen i) → Fin nW
  /-- Witness slot of the `i`-th PCS evaluation value `yᵢ` (`main.tex:427-429`). -/
  evalValIdx : Fin numEval → Fin nW
  /-- Witness slot of the `i`-th PCS blinding factor `bᵢ` (`main.tex:427-429`). -/
  evalBlindIdx : Fin numEval → Fin nW
  /-- Vector Pedersen key for error and cross-term commitments (`main.tex:332`). -/
  keyE : VectorPedersenKey R G m
  /-- Vector Pedersen key for witness commitments (`main.tex:333`). -/
  keyW : VectorPedersenKey R G nW
  /-- Vector Pedersen keys for per-round polynomial coefficient commitments (`main.tex:334`). -/
  keyRound : ∀ i : Fin numRounds, VectorPedersenKey R G (roundLen i)
  /-- Public generator `G` for PCS evaluation commitments `V̄ᵢ = yᵢ G + bᵢ H` (`main.tex:427`). -/
  evalGen : G
  /-- Blinding generator `H` for PCS evaluation commitments (`main.tex:427`). -/
  evalBlind : G

/-- Extract round-`i` polynomial coefficients from the private witness vector `W`
(`main.tex:401, 424`). -/
def BlindFoldSpec.extractCoeffs {R G : Type*} (spec : BlindFoldSpec R G)
    (W : Fin spec.nW → R) (i : Fin spec.numRounds) : Fin (spec.roundLen i) → R :=
  fun l ↦ W (spec.coeffIdx i l)

/-- `extractCoeffs` is linear in `W`. -/
theorem BlindFoldSpec.extractCoeffs_linear_comb {R G : Type*} [Semiring R]
    (spec : BlindFoldSpec R G) (W₁ W₂ : Fin spec.nW → R) (r : R) (i : Fin spec.numRounds) :
    spec.extractCoeffs (W₁ + r • W₂) i =
      spec.extractCoeffs W₁ i + r • spec.extractCoeffs W₂ i := by
  funext l
  simp [BlindFoldSpec.extractCoeffs]

/-- Scalar PCS evaluation commitment `y • G + b • H` (Eq. (9), `main.tex:427`). -/
def BlindFoldSpec.evalCommit {R G : Type*} [Semiring R] [AddCommMonoid G] [Module R G]
    (spec : BlindFoldSpec R G) (y b : R) : G :=
  y • spec.evalGen + b • spec.evalBlind

/-- Linear homomorphism of PCS evaluation commitments. -/
theorem BlindFoldSpec.evalCommit_linear_comb {R G : Type*} [CommSemiring R] [AddCommMonoid G]
    [Module R G] (spec : BlindFoldSpec R G) (y₁ y₂ b₁ b₂ r : R) :
    spec.evalCommit (y₁ + r * y₂) (b₁ + r * b₂) =
      spec.evalCommit y₁ b₁ + r • spec.evalCommit y₂ b₂ := by
  simp only [BlindFoldSpec.evalCommit, add_smul, smul_add, mul_smul]
  abel

/-- A public BlindFold relaxed R1CS instance `U = (Ē, u, W̄, x, {R̄ᵢ}, {V̄ᵢ})`
(`main.tex:330-336`). -/
@[ext]
structure BlindFoldInstance {R G : Type*} (spec : BlindFoldSpec R G) where
  /-- Pedersen commitment to the error vector `Ē = Com(E, r_E)`. -/
  Ebar : G
  /-- Relaxation scalar `u`. -/
  u : R
  /-- Pedersen commitment to the private witness `W̄ = Com(W, r_W)`. -/
  Wbar : G
  /-- Public input vector `x`. -/
  x : Fin spec.nX → R
  /-- Per-round commitments `R̄ᵢ = Com(c^{(i)}, ρᵢ)`. -/
  Rbar : Fin spec.numRounds → G
  /-- PCS evaluation commitments `V̄ᵢ`. -/
  Vbar : Fin spec.numEval → G

/-- A private BlindFold witness `W = (E, r_E, W, r_W, {c^{(i)}, ρᵢ})` (`main.tex:339`). -/
@[ext]
structure BlindFoldWitness {R G : Type*} (spec : BlindFoldSpec R G) where
  /-- Error vector `E`. -/
  E : Fin spec.m → R
  /-- Error commitment blinding scalar `r_E`. -/
  rE : R
  /-- Private R1CS witness vector `W`. -/
  W : Fin spec.nW → R
  /-- Witness commitment blinding scalar `r_W`. -/
  rW : R
  /-- Per-round polynomial coefficient vectors `c^{(i)}`. -/
  roundCoeffs : ∀ i : Fin spec.numRounds, Fin (spec.roundLen i) → R
  /-- Per-round commitment blinding scalars `ρᵢ`. -/
  roundBlinds : Fin spec.numRounds → R

/-- Prover randomness sampled in Step 1–2 of BlindFold (`main.tex:395-403`), with nonzero
relaxation scalar `u₂ ∈ Rˣ` (`u₂ ←$ F_p \ {0}`, `main.tex:398`). -/
@[ext]
structure BlindFoldRandomness {R G : Type*} [Monoid R] (spec : BlindFoldSpec R G) where
  /-- Random witness vector `W₂`. -/
  W₂ : Fin spec.nW → R
  /-- Witness commitment blinding `r_{W₂}`. -/
  rW₂ : R
  /-- Nonzero random relaxation scalar `u₂ ∈ Rˣ`. -/
  u₂ : Rˣ
  /-- Random public input vector `x₂`. -/
  x₂ : Fin spec.nX → R
  /-- Error commitment blinding `r_{E₂}`. -/
  rE₂ : R
  /-- Cross-term commitment blinding `r_T`. -/
  rT : R
  /-- Per-round commitment blindings `ρ_{2,i}`. -/
  roundBlinds₂ : Fin spec.numRounds → R

/-- A BlindFold proof `π = (U₁, U₂, T̄, W')` (`main.tex:406, 412`). -/
@[ext]
structure BlindFoldProof {R G : Type*} (spec : BlindFoldSpec R G) where
  /-- Real non-relaxed instance `U₁`. -/
  U₁ : BlindFoldInstance spec
  /-- Randomized masking instance `U₂`. -/
  U₂ : BlindFoldInstance spec
  /-- Commitment to the cross-term `T̄ = Com(T, r_T)`. -/
  Tbar : G
  /-- Folded witness `W'`. -/
  W' : BlindFoldWitness spec

/-! ### Validity Predicates, Folding, Prover, and Verifier -/

/-- Validity of a relaxed BlindFold instance-witness pair `(U, W)`: commitment openings,
coefficient consistency, PCS evaluation commitments, and relaxed R1CS satisfaction
(`main.tex:418-435`). -/
def IsValidRelaxedPair {R G : Type*} [CommSemiring R] [AddCommMonoid G] [Module R G]
    (spec : BlindFoldSpec R G) (U : BlindFoldInstance spec) (W : BlindFoldWitness spec) : Prop :=
  U.Ebar = spec.keyE.commit W.E W.rE ∧
  U.Wbar = spec.keyW.commit W.W W.rW ∧
  (∀ i, U.Rbar i = (spec.keyRound i).commit (W.roundCoeffs i) (W.roundBlinds i)) ∧
  (∀ i, W.roundCoeffs i = spec.extractCoeffs W.W i) ∧
  (∀ i, U.Vbar i = spec.evalCommit (W.W (spec.evalValIdx i)) (W.W (spec.evalBlindIdx i))) ∧
  IsRelaxedR1CS spec.sys (assembleZ U.u U.x W.W) U.u W.E

/-- Characterization of `IsValidRelaxedPair`. -/
theorem isValidRelaxedPair_iff {R G : Type*} [CommSemiring R] [AddCommMonoid G] [Module R G]
    (spec : BlindFoldSpec R G) (U : BlindFoldInstance spec) (W : BlindFoldWitness spec) :
    IsValidRelaxedPair spec U W ↔
      U.Ebar = spec.keyE.commit W.E W.rE ∧
      U.Wbar = spec.keyW.commit W.W W.rW ∧
      (∀ i, U.Rbar i = (spec.keyRound i).commit (W.roundCoeffs i) (W.roundBlinds i)) ∧
      (∀ i, W.roundCoeffs i = spec.extractCoeffs W.W i) ∧
      (∀ i, U.Vbar i = spec.evalCommit (W.W (spec.evalValIdx i)) (W.W (spec.evalBlindIdx i))) ∧
      IsRelaxedR1CS spec.sys (assembleZ U.u U.x W.W) U.u W.E := by
  rfl

/-- Validity of a non-relaxed BlindFold instance-witness pair `(U, W)` with `u = 1`, `E = 0`,
and `r_E = 0` (`main.tex:392, 415`). -/
def IsValidNonRelaxedPair {R G : Type*} [CommSemiring R] [AddCommMonoid G] [Module R G]
    (spec : BlindFoldSpec R G) (U : BlindFoldInstance spec) (W : BlindFoldWitness spec) : Prop :=
  U.u = 1 ∧ W.E = 0 ∧ W.rE = 0 ∧ IsValidRelaxedPair spec U W

/-- Characterization of `IsValidNonRelaxedPair`. -/
theorem isValidNonRelaxedPair_iff {R G : Type*} [CommSemiring R] [AddCommMonoid G] [Module R G]
    (spec : BlindFoldSpec R G) (U : BlindFoldInstance spec) (W : BlindFoldWitness spec) :
    IsValidNonRelaxedPair spec U W ↔
      U.u = 1 ∧ W.E = 0 ∧ W.rE = 0 ∧ IsValidRelaxedPair spec U W := by
  rfl

/-- A valid non-relaxed pair has `U.Ebar = 0` and satisfies standard R1CS. -/
theorem IsValidNonRelaxedPair.standard {R G : Type*} [CommSemiring R] [AddCommMonoid G]
    [Module R G] {spec : BlindFoldSpec R G} {U : BlindFoldInstance spec}
    {W : BlindFoldWitness spec} (h : IsValidNonRelaxedPair spec U W) :
    U.Ebar = 0 ∧ IsStandardR1CS spec.sys (assembleZ 1 U.x W.W) := by
  rcases h with ⟨hu, hE, hrE, hEbar, _, _, _, _, hR1CS⟩
  refine ⟨by rw [hEbar, hE, hrE, spec.keyE.commit_zero], ?_⟩
  rw [hu, hE] at hR1CS
  exact (isStandardR1CS_iff_isRelaxedR1CS _ _).mpr hR1CS

/-- Verifier-computable folded instance `U'` (Eqs. (4)–(5), `main.tex:365-372`). -/
def foldInstance {R G : Type*} [CommSemiring R] [AddCommMonoid G] [Module R G]
    {spec : BlindFoldSpec R G} (U₁ U₂ : BlindFoldInstance spec) (Tbar : G) (r : R) :
    BlindFoldInstance spec where
  Ebar := U₁.Ebar + r • Tbar + r ^ 2 • U₂.Ebar
  u := U₁.u + r * U₂.u
  Wbar := U₁.Wbar + r • U₂.Wbar
  x := U₁.x + r • U₂.x
  Rbar := fun i ↦ U₁.Rbar i + r • U₂.Rbar i
  Vbar := fun i ↦ U₁.Vbar i + r • U₂.Vbar i

/-- Prover-only folded witness `W'` (Eqs. (6)–(7), `main.tex:374-380`). -/
def foldWitness {R G : Type*} [CommSemiring R] {spec : BlindFoldSpec R G}
    (W₁ W₂ : BlindFoldWitness spec) (T : Fin spec.m → R) (rT r : R) :
    BlindFoldWitness spec where
  E := W₁.E + r • T + r ^ 2 • W₂.E
  rE := W₁.rE + r * rT + r ^ 2 * W₂.rE
  W := W₁.W + r • W₂.W
  rW := W₁.rW + r * W₂.rW
  roundCoeffs := fun i ↦ W₁.roundCoeffs i + r • W₂.roundCoeffs i
  roundBlinds := fun i ↦ W₁.roundBlinds i + r * W₂.roundBlinds i

/-- Construct the randomized masking instance-witness pair `(U₂, W₂)` from prover randomness
(Step 1, `main.tex:395-402`). -/
def makeRandomPair {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (spec : BlindFoldSpec R G) (rand : BlindFoldRandomness spec) :
    BlindFoldInstance spec × BlindFoldWitness spec :=
  let Z₂ := assembleZ (rand.u₂ : R) rand.x₂ rand.W₂
  let E₂ := forcedError spec.sys Z₂ (rand.u₂ : R)
  let c₂ := spec.extractCoeffs rand.W₂
  let U₂ : BlindFoldInstance spec :=
    { Ebar := spec.keyE.commit E₂ rand.rE₂
      u := (rand.u₂ : R)
      Wbar := spec.keyW.commit rand.W₂ rand.rW₂
      x := rand.x₂
      Rbar := fun i ↦ (spec.keyRound i).commit (c₂ i) (rand.roundBlinds₂ i)
      Vbar := fun i ↦
        spec.evalCommit (rand.W₂ (spec.evalValIdx i)) (rand.W₂ (spec.evalBlindIdx i)) }
  let W₂ : BlindFoldWitness spec :=
    { E := E₂
      rE := rand.rE₂
      W := rand.W₂
      rW := rand.rW₂
      roundCoeffs := c₂
      roundBlinds := rand.roundBlinds₂ }
  (U₂, W₂)

/-- The randomized pair constructed in Step 1 always satisfies `IsValidRelaxedPair`
(`main.tex:395-402`). -/
theorem isValidRelaxedPair_makeRandomPair {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (spec : BlindFoldSpec R G) (rand : BlindFoldRandomness spec) :
    IsValidRelaxedPair spec (makeRandomPair spec rand).1 (makeRandomPair spec rand).2 := by
  refine ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  exact isRelaxedR1CS_forcedError spec.sys _ _

/-- The BlindFold prover (Steps 1–5, `main.tex:394-407`): given real pair `(U₁, W₁)`, randomness
`rand`, and verifier challenge `r`, outputs `π = (U₁, U₂, T̄, W')`. -/
def blindFoldProver {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (spec : BlindFoldSpec R G) (U₁ : BlindFoldInstance spec) (W₁ : BlindFoldWitness spec)
    (rand : BlindFoldRandomness spec) (r : R) : BlindFoldProof spec :=
  let pair₂ := makeRandomPair spec rand
  let U₂ := pair₂.1
  let W₂ := pair₂.2
  let Z₁ := assembleZ U₁.u U₁.x W₁.W
  let Z₂ := assembleZ U₂.u U₂.x W₂.W
  let T := crossTerm spec.sys Z₁ Z₂ U₁.u U₂.u
  let Tbar := spec.keyE.commit T rand.rT
  let W' := foldWitness W₁ W₂ T rand.rT r
  ⟨U₁, U₂, Tbar, W'⟩

/-- The BlindFold verifier predicate (Checks 1–7, `main.tex:414-436`):
1. `U₁` is non-relaxed (`u₁ = 1` and `Ē₁ = 0`);
2. recompute `U' = foldInstance U₁ U₂ T̄ r`;
3. verify all commitment openings, coefficient consistency, PCS evaluation commitments, and
   relaxed R1CS satisfaction on `(U', W')`. -/
def BlindFoldVerifierAccepts {R G : Type*} [CommSemiring R] [AddCommMonoid G] [Module R G]
    (spec : BlindFoldSpec R G) (π : BlindFoldProof spec) (r : R) : Prop :=
  π.U₁.u = 1 ∧ π.U₁.Ebar = 0 ∧
    IsValidRelaxedPair spec (foldInstance π.U₁ π.U₂ π.Tbar r) π.W'

/-! ### Completeness of BlindFold -/

/-- Folding two valid relaxed BlindFold pairs preserves `IsValidRelaxedPair`
(`main.tex:364-387`). -/
theorem isValidRelaxedPair_fold {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (spec : BlindFoldSpec R G) {U₁ U₂ : BlindFoldInstance spec} {W₁ W₂ : BlindFoldWitness spec}
    (h₁ : IsValidRelaxedPair spec U₁ W₁) (h₂ : IsValidRelaxedPair spec U₂ W₂)
    (rT r : R) :
    let T := crossTerm spec.sys
      (assembleZ U₁.u U₁.x W₁.W) (assembleZ U₂.u U₂.x W₂.W) U₁.u U₂.u
    IsValidRelaxedPair spec
      (foldInstance U₁ U₂ (spec.keyE.commit T rT) r)
      (foldWitness W₁ W₂ T rT r) := by
  intro T
  rcases h₁ with ⟨hE₁, hW₁, hR₁, hC₁, hV₁, hR1CS₁⟩
  rcases h₂ with ⟨hE₂, hW₂, hR₂, hC₂, hV₂, hR1CS₂⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [foldInstance, foldWitness, hE₁, hE₂]
    exact (spec.keyE.commit_fold_quad W₁.E T W₂.E W₁.rE rT W₂.rE r).symm
  · simp only [foldInstance, foldWitness, hW₁, hW₂]
    exact (spec.keyW.commit_linear_comb W₁.W W₂.W W₁.rW W₂.rW r).symm
  · intro i
    simp only [foldInstance, foldWitness, hR₁ i, hR₂ i]
    exact ((spec.keyRound i).commit_linear_comb (W₁.roundCoeffs i) (W₂.roundCoeffs i)
      (W₁.roundBlinds i) (W₂.roundBlinds i) r).symm
  · intro i
    simp only [foldWitness, hC₁ i, hC₂ i]
    exact (spec.extractCoeffs_linear_comb W₁.W W₂.W r i).symm
  · intro i
    simp only [foldInstance, foldWitness, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hV₁ i, hV₂ i]
    exact (spec.evalCommit_linear_comb _ _ _ _ r).symm
  · simp only [foldInstance, foldWitness]
    rw [assembleZ_linear_comb]
    exact isRelaxedR1CS_fold spec.sys hR1CS₁ hR1CS₂ r

/-- **Completeness of BlindFold** (`main.tex:389-436`): for any valid non-relaxed instance-witness
pair `(U₁, W₁)`, any prover randomness `rand`, and any challenge `r`, the BlindFold verifier
accepts the proof produced by `blindFoldProver`. -/
theorem blindFold_complete {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (spec : BlindFoldSpec R G) {U₁ : BlindFoldInstance spec} {W₁ : BlindFoldWitness spec}
    (h₁ : IsValidNonRelaxedPair spec U₁ W₁) (rand : BlindFoldRandomness spec) (r : R) :
    BlindFoldVerifierAccepts spec (blindFoldProver spec U₁ W₁ rand r) r := by
  refine ⟨h₁.1, h₁.standard.1, ?_⟩
  exact isValidRelaxedPair_fold spec h₁.2.2.2 (isValidRelaxedPair_makeRandomPair spec rand)
    rand.rT r

/-! ### 3-Special Soundness under Commitment Binding -/

/-- **3-Special soundness of BlindFold** (`main.tex:409-436`): given three accepting proofs sharing
the same `(U₁, U₂, T̄)` for three pairwise distinct challenges `r₁, r₂, r₃` over a field `F`,
either we extract a valid non-relaxed witness `W₁` for `U₁` (so `U₁` satisfies standard R1CS with
all commitments and PCS evaluation constraints), or we obtain an explicit vector Pedersen binding
collision for `spec.keyW` or `spec.keyE`. -/
theorem blindFold_three_special_soundness {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (spec : BlindFoldSpec F G) {U₁ U₂ : BlindFoldInstance spec} {Tbar : G}
    {W'₁ W'₂ W'₃ : BlindFoldWitness spec} {r₁ r₂ r₃ : F}
    (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃)
    (ha₁ : BlindFoldVerifierAccepts spec ⟨U₁, U₂, Tbar, W'₁⟩ r₁)
    (ha₂ : BlindFoldVerifierAccepts spec ⟨U₁, U₂, Tbar, W'₂⟩ r₂)
    (ha₃ : BlindFoldVerifierAccepts spec ⟨U₁, U₂, Tbar, W'₃⟩ r₃) :
    (∃ W₁ : BlindFoldWitness spec, IsValidNonRelaxedPair spec U₁ W₁) ∨
      (∃ v₁ r₁' v₂ r₂', spec.keyW.IsCollision v₁ r₁' v₂ r₂') ∨
      (∃ v₁ r₁' v₂ r₂', spec.keyE.IsCollision v₁ r₁' v₂ r₂') := by
  classical
  rcases ha₁ with ⟨hu₁, hEbar₁, hE₁, hW₁, hR₁, hC₁, hV₁, hS₁⟩
  rcases ha₂ with ⟨_, _, hE₂, hW₂, hR₂, hC₂, hV₂, hS₂⟩
  rcases ha₃ with ⟨_, _, hE₃, hW₃, hR₃, hC₃, hV₃, hS₃⟩
  -- Step 1: Extract witness vectors `(W₁, W₂)` and blindings `(rW₁, rW₂)` from `(r₁, r₂)`.
  obtain ⟨W₁, W₂, hWlin₁, hWlin₂⟩ := linear_interp_module h₁₂ W'₁.W W'₂.W
  obtain ⟨rW₁, rW₂, hrWlin₁, hrWlin₂⟩ := linear_interp_module h₁₂ W'₁.rW W'₂.rW
  have hWcom₁ : spec.keyW.commit W₁ rW₁ + r₁ • spec.keyW.commit W₂ rW₂ =
      U₁.Wbar + r₁ • U₂.Wbar := by
    rw [← spec.keyW.commit_linear_comb, hWlin₁, ← smul_eq_mul, hrWlin₁]
    exact hW₁.symm
  have hWcom₂ : spec.keyW.commit W₁ rW₁ + r₂ • spec.keyW.commit W₂ rW₂ =
      U₁.Wbar + r₂ • U₂.Wbar := by
    rw [← spec.keyW.commit_linear_comb, hWlin₂, ← smul_eq_mul, hrWlin₂]
    exact hW₂.symm
  obtain ⟨hU₁Wbar, hU₂Wbar⟩ := linear_interp_unique h₁₂ hWcom₁ hWcom₂
  -- Check whether the third challenge opens `U₁.Wbar + r₃ • U₂.Wbar` consistently.
  by_cases hW₃_eq : (W₁ + r₃ • W₂, rW₁ + r₃ * rW₂) = (W'₃.W, W'₃.rW)
  · have hWlin₃ : W₁ + r₃ • W₂ = W'₃.W := congrArg Prod.fst hW₃_eq
    -- Step 2: Extract per-round blindings `(ρ₁, ρ₂)` from `(r₁, r₂)`.
    have hRoundEx : ∀ i : Fin spec.numRounds,
        ∃ ρ₁ : F, U₁.Rbar i = (spec.keyRound i).commit (spec.extractCoeffs W₁ i) ρ₁ := by
      intro i
      obtain ⟨ρ₁, ρ₂, hρ₁, hρ₂⟩ := linear_interp_module h₁₂ (W'₁.roundBlinds i) (W'₂.roundBlinds i)
      have hc₁ : (spec.keyRound i).commit (spec.extractCoeffs W₁ i) ρ₁ +
          r₁ • (spec.keyRound i).commit (spec.extractCoeffs W₂ i) ρ₂ =
          U₁.Rbar i + r₁ • U₂.Rbar i := by
        rw [← (spec.keyRound i).commit_linear_comb, ← spec.extractCoeffs_linear_comb,
          hWlin₁, ← hC₁ i, ← smul_eq_mul, hρ₁]
        exact (hR₁ i).symm
      have hc₂ : (spec.keyRound i).commit (spec.extractCoeffs W₁ i) ρ₁ +
          r₂ • (spec.keyRound i).commit (spec.extractCoeffs W₂ i) ρ₂ =
          U₁.Rbar i + r₂ • U₂.Rbar i := by
        rw [← (spec.keyRound i).commit_linear_comb, ← spec.extractCoeffs_linear_comb,
          hWlin₂, ← hC₂ i, ← smul_eq_mul, hρ₂]
        exact (hR₂ i).symm
      exact ⟨ρ₁, (linear_interp_unique h₁₂ hc₁ hc₂).1.symm⟩
    choose ρ₁ hρ₁ using hRoundEx
    -- Step 3: Extract PCS evaluation commitments for `U₁` from `(r₁, r₂)`.
    have hVbar₁ : ∀ i : Fin spec.numEval,
        U₁.Vbar i = spec.evalCommit (W₁ (spec.evalValIdx i)) (W₁ (spec.evalBlindIdx i)) := by
      intro i
      have hv1 : spec.evalCommit (W₁ (spec.evalValIdx i)) (W₁ (spec.evalBlindIdx i)) +
          r₁ • spec.evalCommit (W₂ (spec.evalValIdx i)) (W₂ (spec.evalBlindIdx i)) =
          U₁.Vbar i + r₁ • U₂.Vbar i := by
        rw [← spec.evalCommit_linear_comb]
        have hev : W₁ (spec.evalValIdx i) + r₁ * W₂ (spec.evalValIdx i) =
            W'₁.W (spec.evalValIdx i) := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hWlin₁ (spec.evalValIdx i)
        have heb : W₁ (spec.evalBlindIdx i) + r₁ * W₂ (spec.evalBlindIdx i) =
            W'₁.W (spec.evalBlindIdx i) := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            congrFun hWlin₁ (spec.evalBlindIdx i)
        rw [hev, heb]
        exact (hV₁ i).symm
      have hv2 : spec.evalCommit (W₁ (spec.evalValIdx i)) (W₁ (spec.evalBlindIdx i)) +
          r₂ • spec.evalCommit (W₂ (spec.evalValIdx i)) (W₂ (spec.evalBlindIdx i)) =
          U₁.Vbar i + r₂ • U₂.Vbar i := by
        rw [← spec.evalCommit_linear_comb]
        have hev : W₁ (spec.evalValIdx i) + r₂ * W₂ (spec.evalValIdx i) =
            W'₂.W (spec.evalValIdx i) := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hWlin₂ (spec.evalValIdx i)
        have heb : W₁ (spec.evalBlindIdx i) + r₂ * W₂ (spec.evalBlindIdx i) =
            W'₂.W (spec.evalBlindIdx i) := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            congrFun hWlin₂ (spec.evalBlindIdx i)
        rw [hev, heb]
        exact (hV₂ i).symm
      exact (linear_interp_unique h₁₂ hv1 hv2).1.symm
    -- Step 4: Extract `(E₁, T, E₂)` and `(rE₁, rT, rE₂)` quadratically from `(r₁, r₂, r₃)`.
    obtain ⟨E₁, T, E₂, hEq₁, hEq₂, hEq₃⟩ :=
      quadratic_interp_module h₁₂ h₁₃ h₂₃ W'₁.E W'₂.E W'₃.E
    obtain ⟨rE₁, rT, rE₂, hrEq₁, hrEq₂, hrEq₃⟩ :=
      quadratic_interp_module h₁₂ h₁₃ h₂₃ W'₁.rE W'₂.rE W'₃.rE
    have hEcom₁ : spec.keyE.commit E₁ rE₁ + r₁ • spec.keyE.commit T rT +
        r₁ ^ 2 • spec.keyE.commit E₂ rE₂ = U₁.Ebar + r₁ • Tbar + r₁ ^ 2 • U₂.Ebar := by
      rw [← spec.keyE.commit_fold_quad, hEq₁]
      simpa [smul_eq_mul] using hrEq₁ ▸ hE₁.symm
    have hEcom₂ : spec.keyE.commit E₁ rE₁ + r₂ • spec.keyE.commit T rT +
        r₂ ^ 2 • spec.keyE.commit E₂ rE₂ = U₁.Ebar + r₂ • Tbar + r₂ ^ 2 • U₂.Ebar := by
      rw [← spec.keyE.commit_fold_quad, hEq₂]
      simpa [smul_eq_mul] using hrEq₂ ▸ hE₂.symm
    have hEcom₃ : spec.keyE.commit E₁ rE₁ + r₃ • spec.keyE.commit T rT +
        r₃ ^ 2 • spec.keyE.commit E₂ rE₂ = U₁.Ebar + r₃ • Tbar + r₃ ^ 2 • U₂.Ebar := by
      rw [← spec.keyE.commit_fold_quad, hEq₃]
      simpa [smul_eq_mul] using hrEq₃ ▸ hE₃.symm
    have hU₁Ebar : spec.keyE.commit E₁ rE₁ = U₁.Ebar :=
      (quadratic_interp_unique h₁₂ h₁₃ h₂₃ hEcom₁ hEcom₂ hEcom₃).1
    -- Check whether `(E₁, rE₁) = (0, 0)` (otherwise we have an explicit `keyE` collision).
    by_cases hE₁_zero : (E₁, rE₁) = (0, 0)
    · have hE₁0 : E₁ = 0 := congrArg Prod.fst hE₁_zero
      have hrE₁0 : rE₁ = 0 := congrArg Prod.snd hE₁_zero
      -- Step 5: Apply 3-special soundness of relaxed R1CS folding.
      have hfold₁ : IsRelaxedR1CS spec.sys
          (assembleZ U₁.u U₁.x W₁ + r₁ • assembleZ U₂.u U₂.x W₂)
          (U₁.u + r₁ * U₂.u) (E₁ + r₁ • T + r₁ ^ 2 • E₂) := by
        rw [← assembleZ_linear_comb, hWlin₁, hEq₁]
        exact hS₁
      have hfold₂ : IsRelaxedR1CS spec.sys
          (assembleZ U₁.u U₁.x W₁ + r₂ • assembleZ U₂.u U₂.x W₂)
          (U₁.u + r₂ * U₂.u) (E₁ + r₂ • T + r₂ ^ 2 • E₂) := by
        rw [← assembleZ_linear_comb, hWlin₂, hEq₂]
        exact hS₂
      have hfold₃ : IsRelaxedR1CS spec.sys
          (assembleZ U₁.u U₁.x W₁ + r₃ • assembleZ U₂.u U₂.x W₂)
          (U₁.u + r₃ * U₂.u) (E₁ + r₃ • T + r₃ ^ 2 • E₂) := by
        rw [← assembleZ_linear_comb, hWlin₃, hEq₃]
        exact hS₃
      have hR1CS₁ : IsRelaxedR1CS spec.sys (assembleZ U₁.u U₁.x W₁) U₁.u E₁ :=
        (relaxedR1CS_three_special_soundness spec.sys h₁₂ h₁₃ h₂₃ hfold₁ hfold₂ hfold₃).1
      left
      refine ⟨⟨E₁, rE₁, W₁, rW₁, spec.extractCoeffs W₁, ρ₁⟩, hu₁, hE₁0, hrE₁0,
        hU₁Ebar.symm, hU₁Wbar.symm, hρ₁, fun _ ↦ rfl, hVbar₁, hR1CS₁⟩
    · right; right
      exact ⟨E₁, rE₁, 0, 0, (spec.keyE.isCollision_iff _ _ _ _).mpr
        ⟨hE₁_zero, by rw [hU₁Ebar, hEbar₁, spec.keyE.commit_zero]⟩⟩
  · right; left
    refine ⟨W₁ + r₃ • W₂, rW₁ + r₃ * rW₂, W'₃.W, W'₃.rW,
      (spec.keyW.isCollision_iff _ _ _ _).mpr ⟨hW₃_eq, ?_⟩⟩
    rw [spec.keyW.commit_linear_comb, hU₁Wbar, hU₂Wbar]
    exact hW₃

/-! ### Perfect Honest-Verifier Zero-Knowledge (HVZK) -/

/-- Randomness sampled by the BlindFold HVZK simulator (`main.tex:311, 588`). -/
@[ext]
structure BlindFoldSimRandomness {R G : Type*} [Monoid R] (spec : BlindFoldSpec R G) where
  /-- Simulated folded witness vector `W'`. -/
  W' : Fin spec.nW → R
  /-- Simulated folded witness blinding `r'_W`. -/
  rW' : R
  /-- Simulated nonzero relaxation scalar `u₂ ∈ Rˣ`. -/
  u₂ : Rˣ
  /-- Simulated random public input `x₂`. -/
  x₂ : Fin spec.nX → R
  /-- Simulated masking error commitment `Ē₂`. -/
  Ebar₂ : G
  /-- Simulated folded error blinding `r'_E`. -/
  rE' : R
  /-- Simulated folded per-round blindings `ρ'ᵢ`. -/
  roundBlinds' : Fin spec.numRounds → R

/-- Equivalence between `BlindFoldRandomness` and a nested product type. -/
def blindFoldRandomnessEquiv {R G : Type*} [Monoid R] (spec : BlindFoldSpec R G) :
    BlindFoldRandomness spec ≃
      (Fin spec.nW → R) × R × Rˣ × (Fin spec.nX → R) × R × R × (Fin spec.numRounds → R) where
  toFun a := (a.W₂, a.rW₂, a.u₂, a.x₂, a.rE₂, a.rT, a.roundBlinds₂)
  invFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `BlindFoldSimRandomness` and a nested product type. -/
def blindFoldSimRandomnessEquiv {R G : Type*} [Monoid R] (spec : BlindFoldSpec R G) :
    BlindFoldSimRandomness spec ≃
      (Fin spec.nW → R) × R × Rˣ × (Fin spec.nX → R) × G × R × (Fin spec.numRounds → R) where
  toFun a := (a.W', a.rW', a.u₂, a.x₂, a.Ebar₂, a.rE', a.roundBlinds')
  invFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `BlindFoldRandomness` when `R` is finite. -/
noncomputable instance instFintypeBlindFoldRandomness {R G : Type*} [Monoid R] [Fintype R]
    [DecidableEq R] (spec : BlindFoldSpec R G) : Fintype (BlindFoldRandomness spec) :=
  Fintype.ofEquiv _ (blindFoldRandomnessEquiv spec).symm

/-- `Nonempty` instance on `BlindFoldRandomness` when `R` is a monoid. -/
instance instNonemptyBlindFoldRandomness {R G : Type*} [Monoid R] [Zero R]
    (spec : BlindFoldSpec R G) : Nonempty (BlindFoldRandomness spec) :=
  ⟨⟨0, 0, 1, 0, 0, 0, 0⟩⟩

/-- `Fintype` instance on `BlindFoldSimRandomness` when `R` and `G` are finite. -/
noncomputable instance instFintypeBlindFoldSimRandomness {R G : Type*} [Monoid R] [Fintype R]
    [DecidableEq R] [Fintype G] (spec : BlindFoldSpec R G) :
    Fintype (BlindFoldSimRandomness spec) :=
  Fintype.ofEquiv _ (blindFoldSimRandomnessEquiv spec).symm

/-- `Nonempty` instance on `BlindFoldSimRandomness` when `R` is a monoid with `0` and `G` has `0`.
-/
instance instNonemptyBlindFoldSimRandomness {R G : Type*} [Monoid R] [Zero R] [Zero G]
    (spec : BlindFoldSpec R G) : Nonempty (BlindFoldSimRandomness spec) :=
  ⟨⟨0, 0, 1, 0, 0, 0, 0⟩⟩

/-- The BlindFold HVZK simulator (`main.tex:311, 588`): using ONLY the public instance `U₁`,
challenge `r`, and fresh simulator randomness `simRand`, constructs a complete proof
`π = (U₁, U₂, T̄, W')` without knowing `W₁`. -/
def blindFoldSimProof {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (spec : BlindFoldSpec F G) (U₁ : BlindFoldInstance spec) (r : F)
    (simRand : BlindFoldSimRandomness spec) : BlindFoldProof spec :=
  let u' := U₁.u + r * (simRand.u₂ : F)
  let x' := U₁.x + r • simRand.x₂
  let Z' := assembleZ u' x' simRand.W'
  let E' := forcedError spec.sys Z' u'
  let c' := spec.extractCoeffs simRand.W'
  let W' : BlindFoldWitness spec :=
    { E := E'
      rE := simRand.rE'
      W := simRand.W'
      rW := simRand.rW'
      roundCoeffs := c'
      roundBlinds := simRand.roundBlinds' }
  let Ebar' := spec.keyE.commit E' simRand.rE'
  let U₂ : BlindFoldInstance spec :=
    { Ebar := simRand.Ebar₂
      u := (simRand.u₂ : F)
      Wbar := r⁻¹ • (spec.keyW.commit simRand.W' simRand.rW' - U₁.Wbar)
      x := simRand.x₂
      Rbar := fun i ↦ r⁻¹ • ((spec.keyRound i).commit (c' i) (simRand.roundBlinds' i) - U₁.Rbar i)
      Vbar := fun i ↦ r⁻¹ • (spec.evalCommit (simRand.W' (spec.evalValIdx i))
        (simRand.W' (spec.evalBlindIdx i)) - U₁.Vbar i) }
  let Tbar := r⁻¹ • (Ebar' - U₁.Ebar - r ^ 2 • simRand.Ebar₂)
  ⟨U₁, U₂, Tbar, W'⟩

/-- The simulator's proof is always accepted by the BlindFold verifier whenever `U₁` is
non-relaxed (`u₁ = 1, Ē₁ = 0`) and `r ≠ 0`. -/
theorem blindFoldSimProof_accepts {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (spec : BlindFoldSpec F G) {U₁ : BlindFoldInstance spec} (hu₁ : U₁.u = 1)
    (hEbar₁ : U₁.Ebar = 0) {r : F} (hr : r ≠ 0) (simRand : BlindFoldSimRandomness spec) :
    BlindFoldVerifierAccepts spec (blindFoldSimProof spec U₁ r simRand) r := by
  refine ⟨hu₁, hEbar₁, ?_, ?_, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · simp only [blindFoldSimProof, foldInstance, smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel
  · simp only [blindFoldSimProof, foldInstance, smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel
  · intro i
    simp only [blindFoldSimProof, foldInstance, smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel
  · intro i
    simp only [blindFoldSimProof, foldInstance, smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel
  · exact isRelaxedR1CS_forcedError spec.sys _ _

/-- Bijection between prover randomness and simulator randomness induced by a valid non-relaxed
pair `(U₁, W₁)` and a nonzero challenge `r` when the error blinding generator `keyE.blind`
generates `G` bijectively. -/
private noncomputable def hvzkEquiv {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (spec : BlindFoldSpec F G) (W₁ : BlindFoldWitness spec) {r : F} (hr : r ≠ 0)
    (hblind : Function.Bijective (fun s : F ↦ s • spec.keyE.blind)) :
    BlindFoldRandomness spec ≃ BlindFoldSimRandomness spec :=
  let eBlind := Equiv.ofBijective (fun s : F ↦ s • spec.keyE.blind) hblind
  { toFun := fun rand ↦
      let Z₂ := assembleZ (rand.u₂ : F) rand.x₂ rand.W₂
      let E₂ := forcedError spec.sys Z₂ (rand.u₂ : F)
      { W' := W₁.W + r • rand.W₂
        rW' := W₁.rW + r * rand.rW₂
        u₂ := rand.u₂
        x₂ := rand.x₂
        Ebar₂ := spec.keyE.commit E₂ rand.rE₂
        rE' := W₁.rE + r * rand.rT + r ^ 2 * rand.rE₂
        roundBlinds' := fun i ↦ W₁.roundBlinds i + r * rand.roundBlinds₂ i }
    invFun := fun sim ↦
      let W₂ := r⁻¹ • (sim.W' - W₁.W)
      let Z₂ := assembleZ (sim.u₂ : F) sim.x₂ W₂
      let E₂ := forcedError spec.sys Z₂ (sim.u₂ : F)
      let rE₂ := eBlind.symm (sim.Ebar₂ - ∑ i, E₂ i • spec.keyE.gens i)
      { W₂ := W₂
        rW₂ := r⁻¹ * (sim.rW' - W₁.rW)
        u₂ := sim.u₂
        x₂ := sim.x₂
        rE₂ := rE₂
        rT := r⁻¹ * (sim.rE' - W₁.rE - r ^ 2 * rE₂)
        roundBlinds₂ := fun i ↦ r⁻¹ * (sim.roundBlinds' i - W₁.roundBlinds i) }
    left_inv := fun rand ↦ by
      have hW₂ : r⁻¹ • (W₁.W + r • rand.W₂ - W₁.W) = rand.W₂ := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
      have hrE₂ : eBlind.symm
          (spec.keyE.commit
            (forcedError spec.sys (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) (rand.u₂ : F))
            rand.rE₂ -
            ∑ i, forcedError spec.sys
              (assembleZ (rand.u₂ : F) rand.x₂ (r⁻¹ • (W₁.W + r • rand.W₂ - W₁.W)))
              (rand.u₂ : F) i • spec.keyE.gens i) = rand.rE₂ := by
        rw [hW₂, spec.keyE.commit_sub_gens]
        exact eBlind.left_inv rand.rE₂
      refine BlindFoldRandomness.ext hW₂ ?_ rfl rfl hrE₂ ?_ ?_
      · field_simp [hr]
        ring
      · dsimp only
        rw [hrE₂]
        field_simp [hr]
        ring
      · funext i
        dsimp only
        field_simp [hr]
        ring
    right_inv := fun sim ↦ by
      have hW' : W₁.W + r • (r⁻¹ • (sim.W' - W₁.W)) = sim.W' := by
        rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
      refine BlindFoldSimRandomness.ext hW' ?_ rfl rfl ?_ ?_ ?_
      · dsimp only
        field_simp [hr]
        ring
      · dsimp only
        rw [← spec.keyE.sum_gens_add_smul_blind]
        have hspec : (eBlind.symm (sim.Ebar₂ - ∑ i,
            forcedError spec.sys
              (assembleZ (sim.u₂ : F) sim.x₂ (r⁻¹ • (sim.W' - W₁.W))) (sim.u₂ : F) i •
              spec.keyE.gens i)) • spec.keyE.blind =
            sim.Ebar₂ - ∑ i, forcedError spec.sys
              (assembleZ (sim.u₂ : F) sim.x₂ (r⁻¹ • (sim.W' - W₁.W))) (sim.u₂ : F) i •
              spec.keyE.gens i :=
          eBlind.right_inv _
        rw [hspec, add_sub_cancel]
      · field_simp [hr]
        ring
      · funext i
        field_simp [hr]
        ring }

/-- Pointwise agreement of simulator proof under `hvzkEquiv` with the real prover proof. -/
private theorem blindFoldSimProof_hvzkEquiv {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (spec : BlindFoldSpec F G) {U₁ : BlindFoldInstance spec} {W₁ : BlindFoldWitness spec}
    (h₁ : IsValidRelaxedPair spec U₁ W₁) {r : F} (hr : r ≠ 0)
    (hblind : Function.Bijective (fun s : F ↦ s • spec.keyE.blind))
    (rand : BlindFoldRandomness spec) :
    blindFoldSimProof spec U₁ r (hvzkEquiv spec W₁ hr hblind rand) =
      blindFoldProver spec U₁ W₁ rand r := by
  rcases h₁ with ⟨hE₁, hW₁, hR₁, hC₁, hV₁, hR1CS₁⟩
  have hrand := isValidRelaxedPair_makeRandomPair spec rand
  have hfold := isValidRelaxedPair_fold spec ⟨hE₁, hW₁, hR₁, hC₁, hV₁, hR1CS₁⟩ hrand rand.rT r
  have hE'eq : forcedError spec.sys
      (assembleZ (U₁.u + r * (rand.u₂ : F)) (U₁.x + r • rand.x₂) (W₁.W + r • rand.W₂))
      (U₁.u + r * (rand.u₂ : F)) =
      (blindFoldProver spec U₁ W₁ rand r).W'.E := by
    have hsat := hfold.2.2.2.2.2
    exact ((isRelaxedR1CS_iff_eq_forcedError _ _ _ _).mp hsat).symm
  have hW'f : (hvzkEquiv spec W₁ hr hblind rand).W' = W₁.W + r • rand.W₂ := rfl
  have hrW'f : (hvzkEquiv spec W₁ hr hblind rand).rW' = W₁.rW + r * rand.rW₂ := rfl
  have hu₂f : (hvzkEquiv spec W₁ hr hblind rand).u₂ = rand.u₂ := rfl
  have hx₂f : (hvzkEquiv spec W₁ hr hblind rand).x₂ = rand.x₂ := rfl
  have hrE'f : (hvzkEquiv spec W₁ hr hblind rand).rE' =
      W₁.rE + r * rand.rT + r ^ 2 * rand.rE₂ := rfl
  have hRbf : (hvzkEquiv spec W₁ hr hblind rand).roundBlinds' =
      fun i ↦ W₁.roundBlinds i + r * rand.roundBlinds₂ i := rfl
  have hEbar₂f : (hvzkEquiv spec W₁ hr hblind rand).Ebar₂ =
      spec.keyE.commit
        (forcedError spec.sys (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) (rand.u₂ : F))
        rand.rE₂ := rfl
  refine BlindFoldProof.ext rfl ?_ ?_ ?_
  · refine BlindFoldInstance.ext hEbar₂f rfl ?_ rfl ?_ ?_
    · change r⁻¹ • (spec.keyW.commit (hvzkEquiv spec W₁ hr hblind rand).W'
          (hvzkEquiv spec W₁ hr hblind rand).rW' - U₁.Wbar) =
        spec.keyW.commit rand.W₂ rand.rW₂
      rw [hW'f, hrW'f, hW₁, spec.keyW.commit_linear_comb, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hr, one_smul]
    · funext i
      change r⁻¹ • ((spec.keyRound i).commit
          (spec.extractCoeffs (hvzkEquiv spec W₁ hr hblind rand).W' i)
          ((hvzkEquiv spec W₁ hr hblind rand).roundBlinds' i) - U₁.Rbar i) =
        (spec.keyRound i).commit (spec.extractCoeffs rand.W₂ i) (rand.roundBlinds₂ i)
      rw [hW'f, hRbf, hR₁ i, hC₁ i, spec.extractCoeffs_linear_comb,
        (spec.keyRound i).commit_linear_comb, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hr, one_smul]
    · funext i
      change r⁻¹ • (spec.evalCommit
          ((hvzkEquiv spec W₁ hr hblind rand).W' (spec.evalValIdx i))
          ((hvzkEquiv spec W₁ hr hblind rand).W' (spec.evalBlindIdx i)) - U₁.Vbar i) =
        spec.evalCommit (rand.W₂ (spec.evalValIdx i)) (rand.W₂ (spec.evalBlindIdx i))
      rw [hW'f, hV₁ i]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, spec.evalCommit_linear_comb,
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
  · change r⁻¹ • (spec.keyE.commit
        (forcedError spec.sys
          (assembleZ (U₁.u + r * ((hvzkEquiv spec W₁ hr hblind rand).u₂ : F))
            (U₁.x + r • (hvzkEquiv spec W₁ hr hblind rand).x₂)
            (hvzkEquiv spec W₁ hr hblind rand).W')
          (U₁.u + r * ((hvzkEquiv spec W₁ hr hblind rand).u₂ : F)))
        (hvzkEquiv spec W₁ hr hblind rand).rE' - U₁.Ebar -
        r ^ 2 • (hvzkEquiv spec W₁ hr hblind rand).Ebar₂) =
      spec.keyE.commit
        (crossTerm spec.sys (assembleZ U₁.u U₁.x W₁.W)
          (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) U₁.u (rand.u₂ : F))
        rand.rT
    rw [hu₂f, hx₂f, hW'f, hrE'f, hEbar₂f, hE'eq]
    change r⁻¹ • (spec.keyE.commit
        (W₁.E + r • crossTerm spec.sys (assembleZ U₁.u U₁.x W₁.W)
            (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) U₁.u (rand.u₂ : F) +
          r ^ 2 • forcedError spec.sys
            (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) (rand.u₂ : F))
        (W₁.rE + r * rand.rT + r ^ 2 * rand.rE₂) - U₁.Ebar -
        r ^ 2 • spec.keyE.commit
          (forcedError spec.sys (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) (rand.u₂ : F))
          rand.rE₂) = _
    rw [spec.keyE.commit_fold_quad, ← hE₁]
    have hsub : U₁.Ebar + r • spec.keyE.commit
        (crossTerm spec.sys (assembleZ U₁.u U₁.x W₁.W)
          (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) U₁.u (rand.u₂ : F)) rand.rT +
        r ^ 2 • spec.keyE.commit
          (forcedError spec.sys (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) (rand.u₂ : F))
          rand.rE₂ - U₁.Ebar -
        r ^ 2 • spec.keyE.commit
          (forcedError spec.sys (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) (rand.u₂ : F))
          rand.rE₂ =
        r • spec.keyE.commit
          (crossTerm spec.sys (assembleZ U₁.u U₁.x W₁.W)
            (assembleZ (rand.u₂ : F) rand.x₂ rand.W₂) U₁.u (rand.u₂ : F)) rand.rT := by
      abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hr, one_smul]
  · refine BlindFoldWitness.ext hE'eq hrE'f hW'f hrW'f ?_ hRbf
    funext i
    change spec.extractCoeffs (hvzkEquiv spec W₁ hr hblind rand).W' i =
      W₁.roundCoeffs i + r • spec.extractCoeffs rand.W₂ i
    rw [hW'f, hC₁ i, spec.extractCoeffs_linear_comb]

/-- Real prover proof distribution for fixed `(U₁, W₁)` and challenge `r` (`main.tex:394-407`). -/
noncomputable def blindFoldRealDist {F G : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (spec : BlindFoldSpec F G)
    (U₁ : BlindFoldInstance spec) (W₁ : BlindFoldWitness spec) (r : F) :
    PMF (BlindFoldProof spec) :=
  (Cslib.Probability.PMF.uniformOfFintype (BlindFoldRandomness spec)).map
    (fun rand ↦ blindFoldProver spec U₁ W₁ rand r)

/-- Simulator proof distribution for fixed public instance `U₁` and challenge `r`
(`main.tex:311, 588`). -/
noncomputable def blindFoldSimDist {F G : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] [Fintype G] (spec : BlindFoldSpec F G)
    (U₁ : BlindFoldInstance spec) (r : F) : PMF (BlindFoldProof spec) :=
  (Cslib.Probability.PMF.uniformOfFintype (BlindFoldSimRandomness spec)).map
    (blindFoldSimProof spec U₁ r)

/-- **Perfect Honest-Verifier Zero-Knowledge (HVZK) of BlindFold** (`main.tex:311, 588`):
for any valid relaxed (in particular non-relaxed) instance-witness pair `(U₁, W₁)` and any
nonzero challenge `r ≠ 0`, when the error blinding generator `keyE.blind` spans `G` bijectively,
the real prover proof distribution equals the witness-independent simulator distribution. -/
theorem blindFold_perfect_hvzk {F G : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] [Fintype G] (spec : BlindFoldSpec F G)
    {U₁ : BlindFoldInstance spec} {W₁ : BlindFoldWitness spec}
    (h₁ : IsValidRelaxedPair spec U₁ W₁) {r : F} (hr : r ≠ 0)
    (hblind : Function.Bijective (fun s : F ↦ s • spec.keyE.blind)) :
    blindFoldRealDist spec U₁ W₁ r = blindFoldSimDist spec U₁ r := by
  let e := hvzkEquiv spec W₁ hr hblind
  have hfun : (fun rand ↦ blindFoldProver spec U₁ W₁ rand r) =
      (blindFoldSimProof spec U₁ r) ∘ e :=
    funext fun rand ↦ (blindFoldSimProof_hvzkEquiv spec h₁ hr hblind rand).symm
  rw [blindFoldRealDist, hfun, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  rfl

/-- **Perfect HVZK on `Cslib.Crypto.PrimeOrderGroupFamily`**: in any prime-order group `F.Carrier d`
from `CslibFrontier`, whenever the error blinding generator `spec.keyE.blind` is nonzero,
BlindFold achieves exact perfect HVZK for every nonzero challenge `r : ZMod (F.order d)`. -/
theorem blindFold_perfect_hvzk_primeOrderGroupFamily
    (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc) [Fintype (F.Carrier d)]
    (spec : BlindFoldSpec (ZMod (F.order d)) (F.Carrier d))
    {U₁ : BlindFoldInstance spec} {W₁ : BlindFoldWitness spec}
    (h₁ : IsValidRelaxedPair spec U₁ W₁) (hblind_ne : spec.keyE.blind ≠ 0)
    {r : ZMod (F.order d)} (hr : r ≠ 0) :
    blindFoldRealDist spec U₁ W₁ r = blindFoldSimDist spec U₁ r := by
  obtain ⟨α, hα⟩ := F.smul_generator_surjective d spec.keyE.blind
  dsimp only at hα
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hα
    exact hblind_ne hα.symm
  have hbij : Function.Bijective (fun s : ZMod (F.order d) ↦ s • spec.keyE.blind) := by
    have hcomp : (fun s : ZMod (F.order d) ↦ s • spec.keyE.blind) =
        (fun t : ZMod (F.order d) ↦ t • F.generator d) ∘ (fun s ↦ s * α) := by
      funext s
      simp [← hα, mul_smul]
    rw [hcomp]
    refine (F.smul_generator_bijective d).comp ?_
    exact (Equiv.mulRight₀ α hα_ne).bijective
  exact blindFold_perfect_hvzk spec h₁ hr hbij

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness over `ZMod 5` (prime order 5): constructs a concrete
`BlindFoldSpec` (`m = 1, nX = 1, nW = 2, numRounds = 1, numEval = 1`), a valid non-relaxed
instance-witness pair `(U₁, W₁)`, and verifies completeness and exact perfect HVZK. -/
theorem nonvacuity_blindFold :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (spec : BlindFoldSpec (ZMod 5) (ZMod 5))
      (U₁ : BlindFoldInstance spec) (W₁ : BlindFoldWitness spec)
      (rand : BlindFoldRandomness spec) (r : ZMod 5),
      r ≠ 0 ∧
      IsValidNonRelaxedPair spec U₁ W₁ ∧
      BlindFoldVerifierAccepts spec (blindFoldProver spec U₁ W₁ rand r) r ∧
      blindFoldRealDist spec U₁ W₁ r = blindFoldSimDist spec U₁ r := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A : Matrix (Fin 1) (Fin (1 + 1 + 2)) (ZMod 5) :=
    Matrix.of fun _ j ↦ if j.val = 1 then 1 else 0
  let B : Matrix (Fin 1) (Fin (1 + 1 + 2)) (ZMod 5) :=
    Matrix.of fun _ j ↦ if j.val = 2 then 1 else 0
  let C : Matrix (Fin 1) (Fin (1 + 1 + 2)) (ZMod 5) :=
    Matrix.of fun _ j ↦ if j.val = 3 then 1 else 0
  let spec : BlindFoldSpec (ZMod 5) (ZMod 5) :=
    { m := 1
      nX := 1
      nW := 2
      numRounds := 1
      roundLen := fun _ ↦ 2
      numEval := 1
      sys := ⟨A, B, C⟩
      coeffIdx := fun _ l ↦ l
      evalValIdx := fun _ ↦ 0
      evalBlindIdx := fun _ ↦ 1
      keyE := ⟨fun _ ↦ 2, 3⟩
      keyW := ⟨![1, 2], 4⟩
      keyRound := fun _ ↦ ⟨![2, 3], 1⟩
      evalGen := 1
      evalBlind := 2 }
  let x₁ : Fin 1 → ZMod 5 := ![2]
  let W₁vec : Fin 2 → ZMod 5 := ![3, 1]
  let W₁ : BlindFoldWitness spec :=
    { E := 0
      rE := 0
      W := W₁vec
      rW := 2
      roundCoeffs := spec.extractCoeffs W₁vec
      roundBlinds := ![4] }
  let U₁ : BlindFoldInstance spec :=
    { Ebar := 0
      u := 1
      Wbar := spec.keyW.commit W₁vec 2
      x := x₁
      Rbar := fun i ↦ (spec.keyRound i).commit (spec.extractCoeffs W₁vec i) 4
      Vbar := fun i ↦ spec.evalCommit (W₁vec (spec.evalValIdx i)) (W₁vec (spec.evalBlindIdx i)) }
  let rand : BlindFoldRandomness spec :=
    { W₂ := ![1, 4]
      rW₂ := 3
      u₂ := Units.mk0 (2 : ZMod 5) (by decide)
      x₂ := ![3]
      rE₂ := 1
      rT := 2
      roundBlinds₂ := ![3] }
  have hvalid : IsValidNonRelaxedPair spec U₁ W₁ := by
    refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
    · simp [U₁, W₁, spec.keyE.commit_zero]
    · intro i
      fin_cases i
      rfl
    · rw [isRelaxedR1CS_iff]
      intro i
      fin_cases i
      decide
  have hbij : Function.Bijective (fun s : ZMod 5 ↦ s • spec.keyE.blind) := by
    have h3 : (3 : ZMod 5) ≠ 0 := by decide
    simpa [spec, smul_eq_mul] using (Equiv.mulRight₀ (3 : ZMod 5) h3).bijective
  refine ⟨spec, U₁, W₁, rand, 3, by decide, hvalid,
    blindFold_complete spec hvalid rand 3,
    blindFold_perfect_hvzk spec hvalid.2.2.2 (by decide) hbij⟩

end Papers.arxiv_2602_17452
