module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Coe Naig, Stephen A. Fenner, "Parallel
   Repetition in the Two-Player Quantum Cloning Game", arXiv:2608.00930,
   https://arxiv.org/abs/2608.00930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Positivity

/-!
# Definitions for Parallel Repetition in the Two-Player Quantum Cloning Game

Core definitions for the `n`-fold parallel repetition `QCG_2^{× n}` of the unrestricted
two-player quantum cloning game, following Eli Coe Naig and Stephen A. Fenner,
*Parallel Repetition in the Two-Player Quantum Cloning Game* (`arXiv:2608.00930`, Sections 2–5).

## Main definitions

* `Challenge`, `Reg`, `FullIdx`, `ResidualIdx`, `SingleIdx`: register basis index types for the
  referee qubits `R`, Alice's qubits `A` and private register `E_A`, and Bob's qubits `B` and
  private register `E_B`.
* `bellProj`, `acceptProj` (`Π_x`), `bellContract` (`C_x`): Bell-pair projectors and coisometries
  built from `Cslib.Quantum.bell` and `Cslib.Quantum.pureState`.
* `ResponseUnitaries`, `Strategy`, `responseOp` (`S_x`), `relResponseOp` (`W^{xy}`),
  `successMap` (`A_x`), `conjugatedProj` (`P_x`), `blockGramEntry` (`M_{x,y}`),
  `blockGramMatrix`, `stackedSuccessOp`: strategy and block Gram matrix operators (Section 2).
* `winProb`, `gameValue` (`ω^*(QCG_2^{× n})`), `IsChallengeIndependent`,
  `challengeIndependentValue`: winning probability and optimal game values (Eq. `eq:value`,
  Section 4).
* `flipSetA`, `flipSetB`, `tA`, `tB`, `hammingDist`, `hammingWeight`, `IsChain`, `IsLoop`,
  `capMatrix` (`N_n`), `hammingCapMatrix` (`\widehat{N}_n`): directional flip counts and cap
  matrices (Definition `def:cap`, Section 5).
* `gammaA`, `gammaB`, `isoA`, `isoB`: single-coordinate three-qubit operators (Eqs.
  `eq:GammaAB` and `eq:JAB`).
-/

public section

namespace Papers.arxiv_2608_00930

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-! ### Register index types -/

/-- A challenge string `x ∈ {0, 1}^n`, where `false` denotes `0` (testing Alice) and `true`
denotes `1` (testing Bob). -/
abbrev Challenge (n : ℕ) : Type := Fin n → Bool

/-- An `n`-qubit computational basis register `{0, 1}^n`. -/
abbrev Reg (n : ℕ) : Type := Fin n → Bool

/-- Full pre-measurement computational basis index for `R ⊗ (A ⊗ E_A) ⊗ (B ⊗ E_B)`. -/
abbrev FullIdx (n : ℕ) (EA EB : Type*) : Type _ :=
  Reg n × (Reg n × EA) × (Reg n × EB)

/-- Residual computational basis index for `K_x` (the `n` untested output qubits together with
private registers `E_A ⊗ E_B`). -/
abbrev ResidualIdx (n : ℕ) (EA EB : Type*) : Type _ :=
  Reg n × EA × EB

/-- Computational basis index for a single coordinate triple `(R, A, B)` of three qubits. -/
abbrev SingleIdx : Type := Bool × Bool × Bool

/-! ### Bell projector and multi-copy acceptance operators -/

/-- The two-qubit Bell projector `|Φ⁺⟩⟨Φ⁺|` on `Bool × Bool`, built from
`Cslib.Quantum.bell` and `Cslib.Quantum.pureState`. -/
noncomputable def bellProj : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Cslib.Quantum.pureState Cslib.Quantum.bell

theorem bellProj_eq_pureState : bellProj = Cslib.Quantum.pureState Cslib.Quantum.bell := by
  rfl

theorem bellProj_apply (p q : Bool × Bool) :
    bellProj p q = if p.1 = p.2 ∧ q.1 = q.2 then (2 : ℂ)⁻¹ else 0 := by
  rcases p with ⟨r1, a1⟩
  rcases q with ⟨r2, a2⟩
  simp only [bellProj, Cslib.Quantum.pureState_apply, Cslib.Quantum.bell_apply]
  by_cases h1 : r1 = a1 <;> by_cases h2 : r2 = a2
  · simp only [h1, h2, ↓reduceIte, and_self]
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem bellProj_isHermitian : bellProj.IsHermitian :=
  (Cslib.Quantum.posSemidef_pureState Cslib.Quantum.bell).isHermitian

theorem bellProj_posSemidef : bellProj.PosSemidef :=
  Cslib.Quantum.posSemidef_pureState Cslib.Quantum.bell

theorem bellProj_mul_self : bellProj * bellProj = bellProj := by
  ext ⟨r1, q1⟩ ⟨r2, q2⟩
  simp only [Matrix.mul_apply, bellProj_apply, Fintype.sum_prod_type]
  cases r1 <;> cases q1 <;> cases r2 <;> cases q2 <;> norm_num

/-- The challenge-`x` acceptance projector `Π_x` on `R ⊗ (A ⊗ E_A) ⊗ (B ⊗ E_B)`. -/
noncomputable def acceptProj {n : ℕ} {EA EB : Type*} [DecidableEq EA] [DecidableEq EB]
    (x : Challenge n) : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
  Matrix.of fun p q =>
    if p.2.1.2 = q.2.1.2 ∧ p.2.2.2 = q.2.2.2 then
      ∏ j : Fin n,
        if x j = false then
          bellProj (p.1 j, p.2.1.1 j) (q.1 j, q.2.1.1 j) *
            (if p.2.2.1 j = q.2.2.1 j then 1 else 0)
        else
          bellProj (p.1 j, p.2.2.1 j) (q.1 j, q.2.2.1 j) *
            (if p.2.1.1 j = q.2.1.1 j then 1 else 0)
    else 0

theorem acceptProj_apply {n : ℕ} {EA EB : Type*} [DecidableEq EA] [DecidableEq EB]
    (x : Challenge n) (r r' a a' b b' : Reg n) (ea ea' : EA) (eb eb' : EB) :
    acceptProj x (r, (a, ea), (b, eb)) (r', (a', ea'), (b', eb')) =
      if ea = ea' ∧ eb = eb' then
        ∏ j : Fin n,
          if x j = false then
            bellProj (r j, a j) (r' j, a' j) * (if b j = b' j then 1 else 0)
          else
            bellProj (r j, b j) (r' j, b' j) * (if a j = a' j then 1 else 0)
      else 0 := by
  rfl

/-- The challenge-`x` Bell-contraction coisometry `C_x = ⟨Φ_x| ⊗ I_rest : H → K_x`. -/
noncomputable def bellContract {n : ℕ} {EA EB : Type*} [DecidableEq EA] [DecidableEq EB]
    (x : Challenge n) : Matrix (ResidualIdx n EA EB) (FullIdx n EA EB) ℂ :=
  Matrix.of fun k p =>
    if k.2.1 = p.2.1.2 ∧ k.2.2 = p.2.2.2 then
      ∏ j : Fin n,
        if x j = false then
          star (Cslib.Quantum.bell.ofLp (p.1 j, p.2.1.1 j)) *
            (if k.1 j = p.2.2.1 j then 1 else 0)
        else
          star (Cslib.Quantum.bell.ofLp (p.1 j, p.2.2.1 j)) *
            (if k.1 j = p.2.1.1 j then 1 else 0)
    else 0

theorem bellContract_apply {n : ℕ} {EA EB : Type*} [DecidableEq EA] [DecidableEq EB]
    (x : Challenge n) (q : Reg n) (ea' : EA) (eb' : EB)
    (r a b : Reg n) (ea : EA) (eb : EB) :
    bellContract x (q, ea', eb') (r, (a, ea), (b, eb)) =
      if ea' = ea ∧ eb' = eb then
        ∏ j : Fin n,
          if x j = false then
            star (Cslib.Quantum.bell.ofLp (r j, a j)) * (if q j = b j then 1 else 0)
          else
            star (Cslib.Quantum.bell.ofLp (r j, b j)) * (if q j = a j then 1 else 0)
      else 0 := by
  rfl

/-! ### Single-coordinate operators (Eqs. `eq:GammaAB` and `eq:JAB`) -/

/-- Single-coordinate Alice Bell projector `Γ^A = |Φ⁺⟩⟨Φ⁺|_{RA} ⊗ I_B`. -/
noncomputable def gammaA : Matrix SingleIdx SingleIdx ℂ :=
  Matrix.of fun p q =>
    bellProj (p.1, p.2.1) (q.1, q.2.1) * (if p.2.2 = q.2.2 then 1 else 0)

/-- Single-coordinate Bob Bell projector `Γ^B = |Φ⁺⟩⟨Φ⁺|_{RB} ⊗ I_A`. -/
noncomputable def gammaB : Matrix SingleIdx SingleIdx ℂ :=
  Matrix.of fun p q =>
    bellProj (p.1, p.2.2) (q.1, q.2.2) * (if p.2.1 = q.2.1 then 1 else 0)

/-- Single-coordinate Alice Bell isometry `J_A = |Φ⁺⟩_{RA} ⊗ I_B : B → R ⊗ A ⊗ B`. -/
noncomputable def isoA : Matrix SingleIdx Bool ℂ :=
  Matrix.of fun p b =>
    Cslib.Quantum.bell.ofLp (p.1, p.2.1) * (if p.2.2 = b then 1 else 0)

/-- Single-coordinate Bob Bell isometry `J_B = |Φ⁺⟩_{RB} ⊗ I_A : A → R ⊗ A ⊗ B`. -/
noncomputable def isoB : Matrix SingleIdx Bool ℂ :=
  Matrix.of fun p a =>
    Cslib.Quantum.bell.ofLp (p.1, p.2.2) * (if p.2.1 = a then 1 else 0)

theorem gammaA_apply (r a b r' a' b' : Bool) :
    gammaA (r, a, b) (r', a', b') =
      bellProj (r, a) (r', a') * (if b = b' then 1 else 0) := by
  rfl

theorem gammaB_apply (r a b r' a' b' : Bool) :
    gammaB (r, a, b) (r', a', b') =
      bellProj (r, b) (r', b') * (if a = a' then 1 else 0) := by
  rfl

theorem isoA_apply (r a b b' : Bool) :
    isoA (r, a, b) b' = Cslib.Quantum.bell.ofLp (r, a) * (if b = b' then 1 else 0) := by
  rfl

theorem isoB_apply (r a b a' : Bool) :
    isoB (r, a, b) a' = Cslib.Quantum.bell.ofLp (r, b) * (if a = a' then 1 else 0) := by
  rfl

/-! ### Strategies, response operators, and block Gram matrices -/

/-- A family of local challenge-dependent response unitaries `{U^x_{A E_A}, V^x_{B E_B}}_x`
for the `n`-copy cloning game. -/
@[ext]
structure ResponseUnitaries (n : ℕ) (EA EB : Type*)
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB] where
  /-- Alice's local unitary response `U^x` on `A ⊗ E_A`. -/
  alice : Challenge n → Matrix.unitaryGroup (Reg n × EA) ℂ
  /-- Bob's local unitary response `V^x` on `B ⊗ E_B`. -/
  bob : Challenge n → Matrix.unitaryGroup (Reg n × EB) ℂ

/-- A full strategy for `QCG_2^{× n}` with private registers `E_A, E_B`: an unrestricted shared
initial density matrix `ρ` together with local response unitaries `{U^x, V^x}`. -/
@[ext]
structure Strategy (n : ℕ) (EA EB : Type*)
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB] where
  /-- Initial shared state `ρ` on `R ⊗ (A ⊗ E_A) ⊗ (B ⊗ E_B)`. -/
  state : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ
  /-- Proof that `state` is a density matrix (positive semidefinite with trace 1). -/
  isDensityMatrix : Cslib.Quantum.IsDensityMatrix state
  /-- Local challenge-dependent response unitaries. -/
  responses : ResponseUnitaries n EA EB

/-- The joint local response unitary `S_x = I_R ⊗ U^x_{A E_A} ⊗ V^x_{B E_B}`. -/
def responseOp {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
  (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
    ((resp.alice x : Matrix (Reg n × EA) (Reg n × EA) ℂ) ⊗ₖ
      (resp.bob x : Matrix (Reg n × EB) (Reg n × EB) ℂ))

theorem responseOp_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    responseOp resp x =
      (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
        ((resp.alice x : Matrix (Reg n × EA) (Reg n × EA) ℂ) ⊗ₖ
          (resp.bob x : Matrix (Reg n × EB) (Reg n × EB) ℂ)) := by
  rfl

theorem responseOp_mem_unitaryGroup {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    responseOp resp x ∈ Matrix.unitaryGroup (FullIdx n EA EB) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, responseOp_eq, star_eq_conjTranspose]
  have hU : (resp.alice x : Matrix (Reg n × EA) (Reg n × EA) ℂ) *
      (resp.alice x : Matrix (Reg n × EA) (Reg n × EA) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (resp.alice x).2
  have hV : (resp.bob x : Matrix (Reg n × EB) (Reg n × EB) ℂ) *
      (resp.bob x : Matrix (Reg n × EB) (Reg n × EB) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (resp.bob x).2
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, hV,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- The relative response unitary `W^{xy} = S_x S_y^\dagger` (Eq. `eq:Wxy`). -/
def relResponseOp {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
  responseOp resp x * (responseOp resp y)ᴴ

theorem relResponseOp_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    relResponseOp resp x y = responseOp resp x * (responseOp resp y)ᴴ := by
  rfl

theorem relResponseOp_eq_kronecker {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    relResponseOp resp x y =
      (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
        (((resp.alice x : Matrix _ _ ℂ) * (resp.alice y : Matrix _ _ ℂ)ᴴ) ⊗ₖ
          ((resp.bob x : Matrix _ _ ℂ) * (resp.bob y : Matrix _ _ ℂ)ᴴ)) := by
  rw [relResponseOp_eq, responseOp_eq, responseOp_eq, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The challenge-`x` success map `A_x = C_x S_x : H → K_x`. -/
noncomputable def successMap {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    Matrix (ResidualIdx n EA EB) (FullIdx n EA EB) ℂ :=
  bellContract x * responseOp resp x

theorem successMap_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    successMap resp x = bellContract x * responseOp resp x := by
  rfl

/-- The conjugated winning projector `P_x = S_x^\dagger Π_x S_x` (Section 3). -/
noncomputable def conjugatedProj {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
  (responseOp resp x)ᴴ * acceptProj x * responseOp resp x

theorem conjugatedProj_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) :
    conjugatedProj resp x = (responseOp resp x)ᴴ * acceptProj x * responseOp resp x := by
  rfl

/-- The sum `∑_x P_x = ∑_x S_x^\dagger Π_x S_x` of conjugated acceptance projectors. -/
noncomputable def sumConjugatedProj {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
  ∑ x : Challenge n, conjugatedProj resp x

theorem sumConjugatedProj_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    sumConjugatedProj resp = ∑ x : Challenge n, conjugatedProj resp x := by
  rfl

/-- The stacked success operator `𝒜 : H → ⨁_x K_x`, `𝒜 ψ = (A_x ψ)_x`. -/
noncomputable def stackedSuccessOp {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    Matrix (Challenge n × ResidualIdx n EA EB) (FullIdx n EA EB) ℂ :=
  Matrix.of fun p h => successMap resp p.1 p.2 h

theorem stackedSuccessOp_apply {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x : Challenge n) (k : ResidualIdx n EA EB)
    (h : FullIdx n EA EB) :
    stackedSuccessOp resp (x, k) h = successMap resp x k h := by
  rfl

/-- The `(x, y)` block `M_{x,y} = A_x A_y^\dagger` of the block Gram matrix. -/
noncomputable def blockGramEntry {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    Matrix (ResidualIdx n EA EB) (ResidualIdx n EA EB) ℂ :=
  successMap resp x * (successMap resp y)ᴴ

theorem blockGramEntry_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    blockGramEntry resp x y = successMap resp x * (successMap resp y)ᴴ := by
  rfl

/-- The full block Gram matrix `[M_{x,y}]_{x,y}` indexed by challenges `x, y ∈ {0, 1}^n`. -/
noncomputable def blockGramMatrix {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    Matrix (Challenge n × ResidualIdx n EA EB) (Challenge n × ResidualIdx n EA EB) ℂ :=
  Matrix.of fun p q => blockGramEntry resp p.1 q.1 p.2 q.2

theorem blockGramMatrix_apply {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n)
    (k k' : ResidualIdx n EA EB) :
    blockGramMatrix resp (x, k) (y, k') = blockGramEntry resp x y k k' := by
  rfl

/-- Winning probability of a strategy `s` in `QCG_2^{× n}`:
`2^{-n} ∑_x Re(Tr[Π_x S_x ρ S_x^\dagger])` (Eq. `eq:value`). -/
noncomputable def winProb {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (s : Strategy n EA EB) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    ∑ x : Challenge n,
      ((acceptProj x * responseOp s.responses x * s.state *
        (responseOp s.responses x)ᴴ).trace).re

theorem winProb_eq {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (s : Strategy n EA EB) :
    winProb s =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Challenge n,
          ((acceptProj x * responseOp s.responses x * s.state *
            (responseOp s.responses x)ᴴ).trace).re := by
  rfl

/-- The unrestricted `n`-copy quantum cloning game value `ω^*(QCG_2^{× n})`, defined as the
supremum of `winProb` over all positive finite private-register dimensions `d_A, d_B`, density
matrices `ρ`, and local response unitaries `{U^x, V^x}` (Eq. `eq:value`). -/
noncomputable def gameValue (n : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ (dA dB : ℕ+) (s : Strategy n (Fin dA) (Fin dB)), winProb s = v }

theorem gameValue_eq_sSup (n : ℕ) :
    gameValue n =
      sSup { v : ℝ | ∃ (dA dB : ℕ+) (s : Strategy n (Fin dA) (Fin dB)), winProb s = v } := by
  rfl

/-- A response family is *challenge-independent* if Alice's and Bob's local unitaries do not depend
on the challenge string `x` (Section 4). -/
def IsChallengeIndependent {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) : Prop :=
  (∀ x y : Challenge n, resp.alice x = resp.alice y) ∧
    (∀ x y : Challenge n, resp.bob x = resp.bob y)

theorem isChallengeIndependent_iff {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    IsChallengeIndependent resp ↔
      (∀ x y : Challenge n, resp.alice x = resp.alice y) ∧
        (∀ x y : Challenge n, resp.bob x = resp.bob y) := by
  rfl

/-- The optimal value of `QCG_2^{× n}` over challenge-independent strategies (Proposition
`prop:challenge-independent`). -/
noncomputable def challengeIndependentValue (n : ℕ) : ℝ :=
  sSup { v : ℝ |
    ∃ (dA dB : ℕ+) (s : Strategy n (Fin dA) (Fin dB)),
      IsChallengeIndependent s.responses ∧ winProb s = v }

theorem challengeIndependentValue_eq_sSup (n : ℕ) :
    challengeIndependentValue n =
      sSup { v : ℝ |
        ∃ (dA dB : ℕ+) (s : Strategy n (Fin dA) (Fin dB)),
          IsChallengeIndependent s.responses ∧ winProb s = v } := by
  rfl

/-! ### Directional flip counts and cap matrices (Section 3, Definition `def:cap`) -/

/-- Set `T_A(x, y) = {j : x_j = 0 ∧ y_j = 1}` of coordinates switching from Alice to Bob. -/
def flipSetA {n : ℕ} (x y : Challenge n) : Finset (Fin n) :=
  Finset.univ.filter fun j => x j = false ∧ y j = true

/-- Set `T_B(x, y) = {j : x_j = 1 ∧ y_j = 0}` of coordinates switching from Bob to Alice. -/
def flipSetB {n : ℕ} (x y : Challenge n) : Finset (Fin n) :=
  Finset.univ.filter fun j => x j = true ∧ y j = false

theorem mem_flipSetA {n : ℕ} {x y : Challenge n} {j : Fin n} :
    j ∈ flipSetA x y ↔ x j = false ∧ y j = true := by
  simp [flipSetA]

theorem mem_flipSetB {n : ℕ} {x y : Challenge n} {j : Fin n} :
    j ∈ flipSetB x y ↔ x j = true ∧ y j = false := by
  simp [flipSetB]

/-- Number `t_A(x, y) = |T_A(x, y)|` of coordinates switching from Alice to Bob. -/
def tA {n : ℕ} (x y : Challenge n) : ℕ :=
  (flipSetA x y).card

/-- Number `t_B(x, y) = |T_B(x, y)|` of coordinates switching from Bob to Alice. -/
def tB {n : ℕ} (x y : Challenge n) : ℕ :=
  (flipSetB x y).card

theorem tA_eq_card {n : ℕ} (x y : Challenge n) : tA x y = (flipSetA x y).card := by rfl

theorem tB_eq_card {n : ℕ} (x y : Challenge n) : tB x y = (flipSetB x y).card := by rfl

/-- Hamming distance `t(x, y) = |{j : x_j ≠ y_j}|` between two challenges. -/
def hammingDist {n : ℕ} (x y : Challenge n) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ y j).card

theorem hammingDist_eq_card {n : ℕ} (x y : Challenge n) :
    hammingDist x y = (Finset.univ.filter fun j => x j ≠ y j).card := by
  rfl

/-- Hamming weight `|y| = |{j : y_j = 1}|` of a challenge string. -/
def hammingWeight {n : ℕ} (y : Challenge n) : ℕ :=
  (Finset.univ.filter fun j => y j = true).card

theorem hammingWeight_eq_card {n : ℕ} (y : Challenge n) :
    hammingWeight y = (Finset.univ.filter fun j => y j = true).card := by
  rfl

/-- A pair of distinct challenges `(x, y)` is a *chain* if `t_A(x, y) = 0` or `t_B(x, y) = 0`. -/
def IsChain {n : ℕ} (x y : Challenge n) : Prop :=
  x ≠ y ∧ (tA x y = 0 ∨ tB x y = 0)

theorem isChain_iff {n : ℕ} (x y : Challenge n) :
    IsChain x y ↔ x ≠ y ∧ (tA x y = 0 ∨ tB x y = 0) := by
  rfl

/-- A pair of challenges `(x, y)` is a *loop* if both `t_A(x, y) > 0` and `t_B(x, y) > 0`. -/
def IsLoop {n : ℕ} (x y : Challenge n) : Prop :=
  0 < tA x y ∧ 0 < tB x y

theorem isLoop_iff {n : ℕ} (x y : Challenge n) :
    IsLoop x y ↔ 0 < tA x y ∧ 0 < tB x y := by
  rfl

/-- The `n`-copy cap matrix `(N_n)_{x,y} = 2^{-\max(t_A(x, y), t_B(x, y))}` (Definition
`def:cap`). -/
noncomputable def capMatrix (n : ℕ) : Matrix (Challenge n) (Challenge n) ℝ :=
  Matrix.of fun x y => (2 : ℝ)⁻¹ ^ max (tA x y) (tB x y)

/-- The Hamming-distance comparison matrix `(\widehat{N}_n)_{x,y} = 2^{-|x ⊕ y| / 2}`
(Section 5, proof of Proposition `prop:general`). -/
noncomputable def hammingCapMatrix (n : ℕ) : Matrix (Challenge n) (Challenge n) ℝ :=
  Matrix.of fun x y => (Real.sqrt 2)⁻¹ ^ hammingDist x y

/-! ### Basic combinatorial lemmas on flip counts and cap matrices -/

theorem flipSetA_swap {n : ℕ} (x y : Challenge n) :
    flipSetA y x = flipSetB x y := by
  ext j
  simp only [mem_flipSetA, mem_flipSetB, and_comm]

theorem flipSetB_swap {n : ℕ} (x y : Challenge n) :
    flipSetB y x = flipSetA x y := by
  rw [← flipSetA_swap]

theorem tA_swap {n : ℕ} (x y : Challenge n) : tA y x = tB x y := by
  simp only [tA_eq_card, tB_eq_card, flipSetA_swap]

theorem tB_swap {n : ℕ} (x y : Challenge n) : tB y x = tA x y := by
  simp only [tA_eq_card, tB_eq_card, flipSetB_swap]

@[simp]
theorem tA_self {n : ℕ} (x : Challenge n) : tA x x = 0 := by
  simp [tA, flipSetA]

@[simp]
theorem tB_self {n : ℕ} (x : Challenge n) : tB x x = 0 := by
  simp [tB, flipSetB]

@[simp]
theorem hammingDist_self {n : ℕ} (x : Challenge n) : hammingDist x x = 0 := by
  simp [hammingDist]

theorem hammingDist_comm {n : ℕ} (x y : Challenge n) : hammingDist x y = hammingDist y x := by
  simp only [hammingDist, ne_comm]

theorem hammingDist_eq_tA_add_tB {n : ℕ} (x y : Challenge n) :
    hammingDist x y = tA x y + tB x y := by
  have hdisj : Disjoint (flipSetA x y) (flipSetB x y) := by
    rw [flipSetA, flipSetB, Finset.disjoint_filter]
    intro j _ h1 h2
    rw [h1.1] at h2
    exact Bool.false_ne_true h2.1
  have hunion : Finset.univ.filter (fun j : Fin n => x j ≠ y j) =
      flipSetA x y ∪ flipSetB x y := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_flipSetA, mem_flipSetB]
    cases hx : x j <;> cases hy : y j <;> simp
  rw [hammingDist, hunion, Finset.card_union_of_disjoint hdisj, tA, tB]

theorem max_tA_tB_eq_hammingDist_of_isChain {n : ℕ} {x y : Challenge n} (h : IsChain x y) :
    max (tA x y) (tB x y) = hammingDist x y := by
  rw [hammingDist_eq_tA_add_tB]
  rcases h.2 with hA | hB
  · simp [hA]
  · simp [hB]

theorem capMatrix_apply {n : ℕ} (x y : Challenge n) :
    capMatrix n x y = (2 : ℝ)⁻¹ ^ max (tA x y) (tB x y) := by
  rfl

theorem hammingCapMatrix_apply {n : ℕ} (x y : Challenge n) :
    hammingCapMatrix n x y = (Real.sqrt 2)⁻¹ ^ hammingDist x y := by
  rfl

theorem capMatrix_diag {n : ℕ} (x : Challenge n) : capMatrix n x x = 1 := by
  simp [capMatrix_apply]

theorem capMatrix_pos {n : ℕ} (x y : Challenge n) : 0 < capMatrix n x y := by
  rw [capMatrix_apply]
  positivity

theorem capMatrix_nonneg {n : ℕ} (x y : Challenge n) : 0 ≤ capMatrix n x y :=
  (capMatrix_pos x y).le

theorem capMatrix_isSymm (n : ℕ) : (capMatrix n).IsSymm := by
  ext x y
  rw [transpose_apply, capMatrix_apply, capMatrix_apply, tA_swap x y, tB_swap x y, max_comm]

theorem capMatrix_chain {n : ℕ} {x y : Challenge n} (h : IsChain x y) :
    capMatrix n x y = (2 : ℝ)⁻¹ ^ hammingDist x y := by
  rw [capMatrix_apply, max_tA_tB_eq_hammingDist_of_isChain h]

theorem capMatrix_zero_row {n : ℕ} (y : Challenge n) :
    capMatrix n (fun _ => false) y = (2 : ℝ)⁻¹ ^ hammingWeight y := by
  have hB : tB (fun _ : Fin n => false) y = 0 := by simp [tB, flipSetB]
  have hA : tA (fun _ : Fin n => false) y = hammingWeight y := by
    simp [tA, flipSetA, hammingWeight]
  simp [capMatrix_apply, hA, hB]

theorem capMatrix_one_row {n : ℕ} (y : Challenge n) :
    capMatrix n (fun _ => true) y = (2 : ℝ)⁻¹ ^ (n - hammingWeight y) := by
  have hA : tA (fun _ : Fin n => true) y = 0 := by simp [tA, flipSetA]
  have hB : tB (fun _ : Fin n => true) y = n - hammingWeight y := by
    have hcomp : flipSetB (fun _ : Fin n => true) y =
        (Finset.univ.filter fun j : Fin n => y j = true)ᶜ := by
      ext j
      simp [flipSetB]
    rw [tB, hcomp, Finset.card_compl, Fintype.card_fin, hammingWeight]
  simp [capMatrix_apply, hA, hB]

theorem hammingCapMatrix_isSymm (n : ℕ) : (hammingCapMatrix n).IsSymm := by
  ext x y
  rw [transpose_apply, hammingCapMatrix_apply, hammingCapMatrix_apply, hammingDist_comm]

theorem capMatrix_le_hammingCapMatrix {n : ℕ} (x y : Challenge n) :
    capMatrix n x y ≤ hammingCapMatrix n x y := by
  rw [capMatrix_apply, hammingCapMatrix_apply]
  have hinv : (2 : ℝ)⁻¹ = ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hinv, ← pow_mul]
  have hexp : hammingDist x y ≤ 2 * max (tA x y) (tB x y) := by
    rw [hammingDist_eq_tA_add_tB]
    omega
  have h0 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have h1 : (Real.sqrt 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  exact pow_le_pow_of_le_one h0 h1 hexp

theorem capMatrix_lt_hammingCapMatrix_of_ne {n : ℕ} {x y : Challenge n}
    (hne : tA x y ≠ tB x y) :
    capMatrix n x y < hammingCapMatrix n x y := by
  rw [capMatrix_apply, hammingCapMatrix_apply]
  have hinv : (2 : ℝ)⁻¹ = ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hinv, ← pow_mul]
  have hexp : hammingDist x y < 2 * max (tA x y) (tB x y) := by
    rw [hammingDist_eq_tA_add_tB]
    omega
  have h0 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have h1 : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one₀ (Real.sqrt_pos.mpr (by norm_num))]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact pow_lt_pow_right_of_lt_one₀ h0 h1 hexp

end Papers.arxiv_2608_00930
