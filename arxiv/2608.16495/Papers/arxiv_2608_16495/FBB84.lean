module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex May, Philip Verduyn Lunel, "Quantum
   gate lower bounds for loss-tolerant position verification", arXiv:2608.16495,
   https://arxiv.org/abs/2608.16495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2608_16495.Monogamy
import CslibFrontier.Foundations.Quantum.Bell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lossy `f`-BB84 protocols and imperfect input preparation (Section 4.1)

Formalization of Section 4.1 of Alex May and Philip Verduyn Lunel, *Quantum gate lower bounds for
loss-tolerant position verification* (`arXiv:2608.16495`), covering:

* Definition `def:qubitfbb84` (`main.tex:750–757`): `η`-ideal input state families `{ρ^θ_z}`
  satisfying `D(ρ^θ_z, V^θ_z) ≤ η`, and the general non-local quantum computation model for lossy
  `f`-BB84 protocols (`main.tex:759–772`).
* Purified-Bell equivalence (`main.tex:447, 827, 908`): exact identity between the prepare-and-send
  ideal BB84 probabilities and measuring the reference qubit `Q̄` of the Bell state `|Φ⁺⟩_{Q̄Q}`
  passed through the protocol's first-round channels.
* Lemma `lemma:imperfectpreparation` (`main.tex:835–879`): continuity of the loss-weighted error
  `E + 2 sin²(π/8) L` under `η`-ideal state preparation via Holevo–Helstrom state discrimination.

## Main definitions

* `EtaIdealInputs`, `idealBB84Inputs`: `η`-ideal input state families and exact BB84 inputs.
* `FBB84Protocol`: general two-round non-local quantum computation strategy for lossy `f`-BB84.
* `FBB84Protocol.midState`, `FBB84Protocol.purifiedMidState`: mid-protocol states in the
  prepare-and-send and purified-Bell views.

## Main results

* `FBB84Protocol.ideal_correctProbAt_eq_purified`, `FBB84Protocol.ideal_lossProbAt_eq_purified`,
  `FBB84Protocol.ideal_zVal_eq_purified`: purified-view equivalence for ideal BB84 inputs.
* `imperfect_preparation_continuity_at`, `imperfect_preparation_continuity`:
  Lemma `lemma:imperfectpreparation` (`|(E_η + 2s L_η) - (E + 2s L)| ≤ η`).
-/

public section

namespace Papers.arxiv_2608_16495

open Matrix Finset Cslib Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### `η`-ideal BB84 input state families (`def:qubitfbb84`, `main.tex:750–753`) -/

/-- A family of `η`-ideal qubit input states `{ρ^θ_z}` (`main.tex` Definition `def:qubitfbb84`):
for every basis `θ ∈ {0, 1}` and intended answer `z ∈ {0, 1}`, `ρ^θ_z` is a qubit density matrix
within trace distance `η` of the ideal BB84 state `V^θ_z = H^θ |z⟩⟨z| H^θ`. -/
structure EtaIdealInputs (η : ℝ) where
  /-- The input density matrix `ρ^θ_z` on `ℂ²`. -/
  state : Bool → Bool → Matrix Bool Bool ℂ
  /-- Every prepared input state is a density matrix. -/
  isDensityMatrix : ∀ θ z, IsDensityMatrix (state θ z)
  /-- Each input state is within trace distance `η` of the ideal BB84 projector `V^θ_z`. -/
  traceDistance_le : ∀ θ z, traceDistance (state θ z) (bb84Proj θ z) ≤ η

/-- The exact (`η = 0`) ideal BB84 input state family `{V^θ_z}`. -/
noncomputable def idealBB84Inputs : EtaIdealInputs 0 where
  state := bb84Proj
  isDensityMatrix := bb84Proj_isDensityMatrix
  traceDistance_le θ z := by rw [traceDistance_self]

/-- `idealBB84Inputs` prepares the exact BB84 projector `bb84Proj θ z`. -/
theorem idealBB84Inputs_state (θ z : Bool) : idealBB84Inputs.state θ z = bb84Proj θ z := by rfl

/-! ### General lossy `f`-BB84 protocol model (`main.tex:759–772`) -/

/-- A general non-local quantum computation strategy for the lossy `f`-BB84 position-verification
task (`main.tex:759–772`, Figure `fig:fBB84`):
1. Alice and Bob share a bipartite resource state `Ψ_{AB}`.
2. Alice receives `(Q, x)` and applies a CPTP Kraus channel `N^x : QA → M_0 M_0'`; Bob receives
   `y` and applies a CPTP Kraus channel `M^y : B → M_1 M_1'`.
3. Systems are routed so Alice holds `M = M_0 M_1` and Bob holds `M' = M_0' M_1'`, and both learn
   `(x, y)`.
4. Alice and Bob apply local three-outcome POVMs on `M` and `M'` to output `a, b ∈ {0, 1, ⊥}`. -/
structure FBB84Protocol {n : ℕ} (f : BitString n → BitString n → Bool) where
  /-- Alice's initial resource register basis. -/
  ιA : Type
  /-- `Fintype` instance for `ιA`. -/
  [fintypeA : Fintype ιA]
  /-- `DecidableEq` instance for `ιA`. -/
  [decEqA : DecidableEq ιA]
  [nonemptyA : Nonempty ιA]
  /-- Bob's initial resource register basis. -/
  ιB : Type
  /-- `Fintype` instance for `ιB`. -/
  [fintypeB : Fintype ιB]
  /-- `DecidableEq` instance for `ιB`. -/
  [decEqB : DecidableEq ιB]
  [nonemptyB : Nonempty ιB]
  /-- System kept by Alice after round 1 (`M_0`). -/
  ιM₀ : Type
  /-- `Fintype` instance for `ιM₀`. -/
  [fintypeM₀ : Fintype ιM₀]
  /-- `DecidableEq` instance for `ιM₀`. -/
  [decEqM₀ : DecidableEq ιM₀]
  [nonemptyM₀ : Nonempty ιM₀]
  /-- System sent by Alice to Bob after round 1 (`M_0'`). -/
  ιM₀' : Type
  /-- `Fintype` instance for `ιM₀'`. -/
  [fintypeM₀' : Fintype ιM₀']
  /-- `DecidableEq` instance for `ιM₀'`. -/
  [decEqM₀' : DecidableEq ιM₀']
  [nonemptyM₀' : Nonempty ιM₀']
  /-- System sent by Bob to Alice after round 1 (`M_1`). -/
  ιM₁ : Type
  /-- `Fintype` instance for `ιM₁`. -/
  [fintypeM₁ : Fintype ιM₁]
  /-- `DecidableEq` instance for `ιM₁`. -/
  [decEqM₁ : DecidableEq ιM₁]
  [nonemptyM₁ : Nonempty ιM₁]
  /-- System kept by Bob after round 1 (`M_1'`). -/
  ιM₁' : Type
  /-- `Fintype` instance for `ιM₁'`. -/
  [fintypeM₁' : Fintype ιM₁']
  /-- `DecidableEq` instance for `ιM₁'`. -/
  [decEqM₁' : DecidableEq ιM₁']
  [nonemptyM₁' : Nonempty ιM₁']
  /-- Shared initial resource state `Ψ_{AB}`. -/
  resourceState : Matrix (ιA × ιB) (ιA × ιB) ℂ
  /-- `Ψ_{AB}` is a density matrix. -/
  isDensityMatrix_resource : IsDensityMatrix resourceState
  /-- Kraus index type for Alice's first-round channel `N^x`. -/
  κA : Type
  /-- `Fintype` instance for `κA`. -/
  [fintypeKA : Fintype κA]
  /-- Kraus index type for Bob's first-round channel `M^y`. -/
  κB : Type
  /-- `Fintype` instance for `κB`. -/
  [fintypeKB : Fintype κB]
  /-- Alice's first-round Kraus operators `N^x : QA → M_0 M_0'`. -/
  aliceKraus : BitString n → κA → Matrix (ιM₀ × ιM₀') (Bool × ιA) ℂ
  /-- Alice's first-round channel is trace-preserving. -/
  aliceKraus_tp : ∀ x, ∑ j : κA, (aliceKraus x j)ᴴ * aliceKraus x j = 1
  /-- Bob's first-round Kraus operators `M^y : B → M_1 M_1'`. -/
  bobKraus : BitString n → κB → Matrix (ιM₁ × ιM₁') ιB ℂ
  /-- Bob's first-round channel is trace-preserving. -/
  bobKraus_tp : ∀ y, ∑ k : κB, (bobKraus y k)ᴴ * bobKraus y k = 1
  /-- Alice's second-round three-outcome POVM on `M = M_0 × M_1`. -/
  alicePOVM : BitString n → BitString n → POVM LossyOutcome (ιM₀ × ιM₁)
  /-- Bob's second-round three-outcome POVM on `M' = M_0' × M_1'`. -/
  bobPOVM : BitString n → BitString n → POVM LossyOutcome (ιM₀' × ιM₁')

namespace FBB84Protocol

variable {n : ℕ} {f : BitString n → BitString n → Bool}

instance instFintypeA (P : FBB84Protocol f) : Fintype P.ιA := P.fintypeA
instance instDecEqA (P : FBB84Protocol f) : DecidableEq P.ιA := P.decEqA
instance instNonemptyA (P : FBB84Protocol f) : Nonempty P.ιA := P.nonemptyA
instance instFintypeB (P : FBB84Protocol f) : Fintype P.ιB := P.fintypeB
instance instDecEqB (P : FBB84Protocol f) : DecidableEq P.ιB := P.decEqB
instance instNonemptyB (P : FBB84Protocol f) : Nonempty P.ιB := P.nonemptyB
instance instFintypeM₀ (P : FBB84Protocol f) : Fintype P.ιM₀ := P.fintypeM₀
instance instDecEqM₀ (P : FBB84Protocol f) : DecidableEq P.ιM₀ := P.decEqM₀
instance instNonemptyM₀ (P : FBB84Protocol f) : Nonempty P.ιM₀ := P.nonemptyM₀
instance instFintypeM₀' (P : FBB84Protocol f) : Fintype P.ιM₀' := P.fintypeM₀'
instance instDecEqM₀' (P : FBB84Protocol f) : DecidableEq P.ιM₀' := P.decEqM₀'
instance instNonemptyM₀' (P : FBB84Protocol f) : Nonempty P.ιM₀' := P.nonemptyM₀'
instance instFintypeM₁ (P : FBB84Protocol f) : Fintype P.ιM₁ := P.fintypeM₁
instance instDecEqM₁ (P : FBB84Protocol f) : DecidableEq P.ιM₁ := P.decEqM₁
instance instNonemptyM₁ (P : FBB84Protocol f) : Nonempty P.ιM₁ := P.nonemptyM₁
instance instFintypeM₁' (P : FBB84Protocol f) : Fintype P.ιM₁' := P.fintypeM₁'
instance instDecEqM₁' (P : FBB84Protocol f) : DecidableEq P.ιM₁' := P.decEqM₁'
instance instNonemptyM₁' (P : FBB84Protocol f) : Nonempty P.ιM₁' := P.nonemptyM₁'
instance instFintypeKA (P : FBB84Protocol f) : Fintype P.κA := P.fintypeKA
instance instFintypeKB (P : FBB84Protocol f) : Fintype P.κB := P.fintypeKB

/-- Combined routed first-round Kraus operator `(N^x_j ⊗ M^y_k)` viewed as a map from
`Q × (A × B)` to `M × M' = (M_0 × M_1) × (M_0' × M_1')`. -/
noncomputable def jointKraus (P : FBB84Protocol f) (x y : BitString n) (jk : P.κA × P.κB) :
    Matrix ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')) (Bool × (P.ιA × P.ιB)) ℂ :=
  (P.aliceKraus x jk.1 ⊗ₖ P.bobKraus y jk.2).submatrix
    (Equiv.prodProdProdComm P.ιM₀ P.ιM₀' P.ιM₁ P.ιM₁').symm
    (Equiv.prodAssoc Bool P.ιA P.ιB).symm

/-- Entrywise formula for `FBB84Protocol.jointKraus`. -/
theorem jointKraus_apply (P : FBB84Protocol f) (x y : BitString n) (jk : P.κA × P.κB)
    (m₀ : P.ιM₀) (m₁ : P.ιM₁) (m₀' : P.ιM₀') (m₁' : P.ιM₁')
    (q : Bool) (sA : P.ιA) (sB : P.ιB) :
    P.jointKraus x y jk ((m₀, m₁), (m₀', m₁')) (q, (sA, sB)) =
      P.aliceKraus x jk.1 (m₀, m₀') (q, sA) * P.bobKraus y jk.2 (m₁, m₁') sB := by rfl

/-- The combined first-round Kraus family is trace-preserving (`∑_{j, k} K_{j,k}ᴴ K_{j,k} = 1`). -/
theorem jointKraus_tp (P : FBB84Protocol f) (x y : BitString n) :
    ∑ jk : P.κA × P.κB, (P.jointKraus x y jk)ᴴ * P.jointKraus x y jk = 1 := by
  let eOut := (Equiv.prodProdProdComm P.ιM₀ P.ιM₀' P.ιM₁ P.ιM₁').symm
  let eIn := (Equiv.prodAssoc Bool P.ιA P.ιB).symm
  ext p q
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm (j : P.κA) (k : P.κB) :
      ((P.jointKraus x y (j, k))ᴴ * P.jointKraus x y (j, k)) p q =
        ((P.aliceKraus x j)ᴴ * P.aliceKraus x j) (eIn p).1 (eIn q).1 *
        ((P.bobKraus y k)ᴴ * P.bobKraus y k) (eIn p).2 (eIn q).2 := by
    dsimp only [jointKraus]
    rw [Matrix.mul_apply]
    have hsum := eOut.sum_comp
      (fun r => star ((P.aliceKraus x j ⊗ₖ P.bobKraus y k) r (eIn p)) *
        (P.aliceKraus x j ⊗ₖ P.bobKraus y k) r (eIn q))
    change (∑ r, star ((P.aliceKraus x j ⊗ₖ P.bobKraus y k) (eOut r) (eIn p)) *
      (P.aliceKraus x j ⊗ₖ P.bobKraus y k) (eOut r) (eIn q)) = _
    rw [hsum, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, star_mul']
    have hmul_sum :
        (∑ r₁, ∑ r₂, (star (P.aliceKraus x j r₁ (eIn p).1) * star (P.bobKraus y k r₂ (eIn p).2)) *
          (P.aliceKraus x j r₁ (eIn q).1 * P.bobKraus y k r₂ (eIn q).2)) =
        (∑ r₁, star (P.aliceKraus x j r₁ (eIn p).1) * P.aliceKraus x j r₁ (eIn q).1) *
        (∑ r₂, star (P.bobKraus y k r₂ (eIn p).2) * P.bobKraus y k r₂ (eIn q).2) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      ring
    rw [hmul_sum]
    rfl
  simp_rw [hterm, ← Finset.sum_mul_sum]
  have hA := congrFun (congrFun (P.aliceKraus_tp x) (eIn p).1) (eIn q).1
  have hB := congrFun (congrFun (P.bobKraus_tp y) (eIn p).2) (eIn q).2
  rw [Matrix.sum_apply] at hA hB
  rw [hA, hB]
  simp only [Matrix.one_apply]
  have heq : (eIn p).1 = (eIn q).1 ∧ (eIn p).2 = (eIn q).2 ↔ p = q := by
    rw [← Prod.ext_iff, eIn.apply_eq_iff_eq]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hnot : ¬ ((eIn p).1 = (eIn q).1 ∧ (eIn p).2 = (eIn q).2) := fun h => hpq (heq.mp h)
    simp only [hpq, ↓reduceIte]
    by_cases h1 : (eIn p).1 = (eIn q).1
    · have h2 : (eIn p).2 ≠ (eIn q).2 := fun h2 => hnot ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- Mid-protocol density matrix `ρ^{x,y}_{MM'}(σ_Q)` on `M × M'` after round 1 given qubit input
state `σ_Q` (`main.tex:766`). -/
noncomputable def midState (P : FBB84Protocol f) (x y : BitString n)
    (σQ : Matrix Bool Bool ℂ) :
    Matrix ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')) ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')) ℂ :=
  ∑ jk : P.κA × P.κB,
    P.jointKraus x y jk * (σQ ⊗ₖ P.resourceState) * (P.jointKraus x y jk)ᴴ

/-- Kraus-sum expansion of `midState`. -/
theorem midState_eq_sum (P : FBB84Protocol f) (x y : BitString n) (σQ : Matrix Bool Bool ℂ) :
    P.midState x y σQ =
      ∑ jk : P.κA × P.κB,
        P.jointKraus x y jk * (σQ ⊗ₖ P.resourceState) * (P.jointKraus x y jk)ᴴ := by rfl

/-- `midState` maps density matrices on `Q` to density matrices on `M × M'`. -/
theorem midState_isDensityMatrix (P : FBB84Protocol f) (x y : BitString n)
    {σQ : Matrix Bool Bool ℂ} (hσQ : IsDensityMatrix σQ) :
    IsDensityMatrix (P.midState x y σQ) where
  posSemidef := by
    have hinit := (isDensityMatrix_kronecker hσQ P.isDensityMatrix_resource).posSemidef
    exact Matrix.posSemidef_sum _ fun jk _ => hinit.mul_mul_conjTranspose_same _
  trace_eq_one := by
    dsimp only [midState]
    rw [Matrix.trace_sum]
    have hcyc (jk : P.κA × P.κB) :
        (P.jointKraus x y jk * (σQ ⊗ₖ P.resourceState) * (P.jointKraus x y jk)ᴴ).trace =
        ((P.jointKraus x y jk)ᴴ * P.jointKraus x y jk * (σQ ⊗ₖ P.resourceState)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, P.jointKraus_tp x y, Matrix.one_mul]
    exact (isDensityMatrix_kronecker hσQ P.isDensityMatrix_resource).trace_eq_one

/-- First-round evolution contracts trace distance on the input qubit `Q`. -/
theorem traceDistance_midState_le (P : FBB84Protocol f) (x y : BitString n)
    (σ₁ σ₂ : Matrix Bool Bool ℂ) :
    traceDistance (P.midState x y σ₁) (P.midState x y σ₂) ≤ traceDistance σ₁ σ₂ := by
  calc traceDistance (P.midState x y σ₁) (P.midState x y σ₂)
      ≤ traceDistance (σ₁ ⊗ₖ P.resourceState) (σ₂ ⊗ₖ P.resourceState) :=
        traceDistance_kraus_le Finset.univ (P.jointKraus x y) (P.jointKraus_tp x y) _ _
    _ ≤ traceDistance σ₁ σ₂ :=
        traceDistance_kronecker_right_le σ₁ σ₂ P.isDensityMatrix_resource

/-- Probability of both players returning the correct bit `z` on input `(x, y)` and state `σ_Q`. -/
noncomputable def correctProbOn (P : FBB84Protocol f) (x y : BitString n) (z : Bool)
    (σQ : Matrix Bool Bool ℂ) : ℝ :=
  (((P.alicePOVM x y).effect (.bit z) ⊗ₖ (P.bobPOVM x y).effect (.bit z)) *
    P.midState x y σQ).trace.re

/-- Born-rule trace formula for `correctProbOn`. -/
theorem correctProbOn_eq_trace (P : FBB84Protocol f) (x y : BitString n) (z : Bool)
    (σQ : Matrix Bool Bool ℂ) :
    P.correctProbOn x y z σQ =
      (((P.alicePOVM x y).effect (.bit z) ⊗ₖ (P.bobPOVM x y).effect (.bit z)) *
        P.midState x y σQ).trace.re := by rfl

/-- Probability of both players declaring loss `⊥` on input `(x, y)` and state `σ_Q`. -/
noncomputable def lossProbOn (P : FBB84Protocol f) (x y : BitString n)
    (σQ : Matrix Bool Bool ℂ) : ℝ :=
  (((P.alicePOVM x y).effect .loss ⊗ₖ (P.bobPOVM x y).effect .loss) *
    P.midState x y σQ).trace.re

/-- Born-rule trace formula for `lossProbOn`. -/
theorem lossProbOn_eq_trace (P : FBB84Protocol f) (x y : BitString n)
    (σQ : Matrix Bool Bool ℂ) :
    P.lossProbOn x y σQ =
      (((P.alicePOVM x y).effect .loss ⊗ₖ (P.bobPOVM x y).effect .loss) *
        P.midState x y σQ).trace.re := by rfl

/-- Error probability `E = 1 - C - L` on input `(x, y)`, answer `z`, and state `σ_Q`. -/
noncomputable def errorProbOn (P : FBB84Protocol f) (x y : BitString n) (z : Bool)
    (σQ : Matrix Bool Bool ℂ) : ℝ :=
  1 - P.correctProbOn x y z σQ - P.lossProbOn x y σQ

/-- Per-input correctness probability `C_{x,y} = Pr[a = b = z | x, y]` averaged over uniform
`z ∈ {0, 1}` (`main.tex:756`). -/
noncomputable def correctProbAt {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (x y : BitString n) : ℝ :=
  (P.correctProbOn x y false (inputs.state (f x y) false) +
    P.correctProbOn x y true (inputs.state (f x y) true)) / 2

/-- Uniform-bit average formula for `correctProbAt`. -/
theorem correctProbAt_eq_avg {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (x y : BitString n) :
    P.correctProbAt inputs x y =
      (P.correctProbOn x y false (inputs.state (f x y) false) +
        P.correctProbOn x y true (inputs.state (f x y) true)) / 2 := by rfl

/-- Per-input joint-loss probability `L_{x,y} = Pr[a = b = ⊥ | x, y]` averaged over uniform
`z ∈ {0, 1}` (`main.tex:756`). -/
noncomputable def lossProbAt {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (x y : BitString n) : ℝ :=
  (P.lossProbOn x y (inputs.state (f x y) false) +
    P.lossProbOn x y (inputs.state (f x y) true)) / 2

/-- Uniform-bit average formula for `lossProbAt`. -/
theorem lossProbAt_eq_avg {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (x y : BitString n) :
    P.lossProbAt inputs x y =
      (P.lossProbOn x y (inputs.state (f x y) false) +
        P.lossProbOn x y (inputs.state (f x y) true)) / 2 := by rfl

/-- Per-input error probability `E_{x,y} = 1 - C_{x,y} - L_{x,y}`. -/
noncomputable def errorProbAt {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (x y : BitString n) : ℝ :=
  1 - P.correctProbAt inputs x y - P.lossProbAt inputs x y

/-- Overall correctness probability `C` averaged over `(x, y) ~ μ`. -/
noncomputable def correctProb {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n)) : ℝ :=
  ∑ xy : BitString n × BitString n, (μ xy).toReal * P.correctProbAt inputs xy.1 xy.2

/-- Expansion of `correctProb` as a `μ`-expectation. -/
theorem correctProb_eq_sum {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n)) :
    P.correctProb inputs μ =
      ∑ xy : BitString n × BitString n, (μ xy).toReal * P.correctProbAt inputs xy.1 xy.2 := by rfl

/-- Overall joint-loss probability `L` averaged over `(x, y) ~ μ`. -/
noncomputable def lossProb {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n)) : ℝ :=
  ∑ xy : BitString n × BitString n, (μ xy).toReal * P.lossProbAt inputs xy.1 xy.2

/-- Expansion of `lossProb` as a `μ`-expectation. -/
theorem lossProb_eq_sum {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n)) :
    P.lossProb inputs μ =
      ∑ xy : BitString n × BitString n, (μ xy).toReal * P.lossProbAt inputs xy.1 xy.2 := by rfl

/-- Overall error probability `E = 1 - C - L` averaged over `(x, y) ~ μ`. -/
noncomputable def errorProb {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n)) : ℝ :=
  1 - P.correctProb inputs μ - P.lossProb inputs μ

/-- Conservation identity `E + C + L = 1`. -/
theorem errorProb_add_correct_add_loss {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n)) :
    P.errorProb inputs μ + P.correctProb inputs μ + P.lossProb inputs μ = 1 := by
  dsimp only [errorProb]
  ring

/-- `errorProb` equals the `μ`-expectation of `errorProbAt`. -/
theorem errorProb_eq_sum {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n)) :
    P.errorProb inputs μ =
      ∑ xy : BitString n × BitString n, (μ xy).toReal * P.errorProbAt inputs xy.1 xy.2 := by
  have hμ : ∑ xy : BitString n × BitString n, (μ xy).toReal = 1 := by
    have hsum : ∑ xy : BitString n × BitString n, μ xy = 1 := by
      simpa only [tsum_fintype] using μ.tsum_coe
    have hne : ∀ xy ∈ (Finset.univ : Finset (BitString n × BitString n)), μ xy ≠ ⊤ :=
      fun xy _ => μ.apply_ne_top xy
    rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]
  dsimp only [errorProb, errorProbAt, correctProb, lossProb]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hμ]

/-! ### Purified-Bell view equivalence (`main.tex:447, 827, 908`) -/

/-- The purified initial state `|Φ⁺⟩⟨Φ⁺|_{Q̄Q} ⊗ Ψ_{AB}` reindexed to `Q̄ × (Q × (A × B))`. -/
noncomputable def purifiedInitState (P : FBB84Protocol f) :
    Matrix (Bool × (Bool × (P.ιA × P.ιB))) (Bool × (Bool × (P.ιA × P.ιB))) ℂ :=
  Matrix.reindex (Equiv.prodAssoc Bool Bool (P.ιA × P.ιB))
    (Equiv.prodAssoc Bool Bool (P.ιA × P.ιB))
    (pureState bell ⊗ₖ P.resourceState)

/-- `purifiedInitState` is a density matrix. -/
theorem purifiedInitState_isDensityMatrix (P : FBB84Protocol f) :
    IsDensityMatrix P.purifiedInitState :=
  isDensityMatrix_reindex
    (isDensityMatrix_kronecker (isDensityMatrix_pureState norm_bell) P.isDensityMatrix_resource) _

/-- The purified mid-protocol state `ρ^{x,y}_{Q̄MM'}` obtained by applying `𝟙_{Q̄} ⊗ N^x ⊗ M^y`
to `|Φ⁺⟩⟨Φ⁺|_{Q̄Q} ⊗ Ψ_{AB}` (`main.tex:908, 928`). -/
noncomputable def purifiedMidState (P : FBB84Protocol f) (x y : BitString n) :
    Matrix (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')))
      (Bool × ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁'))) ℂ :=
  ∑ jk : P.κA × P.κB,
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ P.jointKraus x y jk) * P.purifiedInitState *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ P.jointKraus x y jk)ᴴ

/-- Kraus expansion of `purifiedMidState`. -/
theorem purifiedMidState_eq_sum (P : FBB84Protocol f) (x y : BitString n) :
    P.purifiedMidState x y =
      ∑ jk : P.κA × P.κB,
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ P.jointKraus x y jk) * P.purifiedInitState *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ P.jointKraus x y jk)ᴴ := by rfl

/-- `purifiedMidState` is a density matrix on `Q̄ × (M × M')`. -/
theorem purifiedMidState_isDensityMatrix (P : FBB84Protocol f) (x y : BitString n) :
    IsDensityMatrix (P.purifiedMidState x y) where
  posSemidef :=
    Matrix.posSemidef_sum _ fun jk _ =>
      P.purifiedInitState_isDensityMatrix.posSemidef.mul_mul_conjTranspose_same _
  trace_eq_one := by
    dsimp only [purifiedMidState]
    rw [Matrix.trace_sum]
    have hcyc (jk : P.κA × P.κB) :
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ P.jointKraus x y jk) * P.purifiedInitState *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ P.jointKraus x y jk)ᴴ).trace =
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ ((P.jointKraus x y jk)ᴴ * P.jointKraus x y jk)) *
          P.purifiedInitState).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul]
    have hkr : ∑ jk : P.κA × P.κB,
        (1 : Matrix Bool Bool ℂ) ⊗ₖ ((P.jointKraus x y jk)ᴴ * P.jointKraus x y jk) = 1 := by
      ext ⟨b₁, p₁⟩ ⟨b₂, p₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
      have h := congrFun (congrFun (P.jointKraus_tp x y) p₁) p₂
      rw [Matrix.sum_apply] at h
      rw [h]
      simp only [Matrix.one_apply]
      by_cases hb : b₁ = b₂ <;> by_cases hp : p₁ = p₂ <;> simp [hb, hp]
    rw [hkr, Matrix.one_mul]
    exact P.purifiedInitState_isDensityMatrix.trace_eq_one

/-- For any symmetric qubit operator `V` (`Vᵀ = V`) and any operator `O` on `M × M'`, measuring
`Q̄` with `V` on the purified mid-protocol state yields `½ Tr(O · midState(V))`. -/
theorem purified_trace_eq_half_midState (P : FBB84Protocol f) (x y : BitString n)
    {V : Matrix Bool Bool ℂ} (hV : Vᵀ = V)
    (O : Matrix ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁'))
      ((P.ιM₀ × P.ιM₁) × (P.ιM₀' × P.ιM₁')) ℂ) :
    ((V ⊗ₖ O) * P.purifiedMidState x y).trace = (2⁻¹ : ℂ) * (O * P.midState x y V).trace := by
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  dsimp only [purifiedMidState, midState]
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jk _ => ?_
  let K := P.jointKraus x y jk
  let X : Matrix (Bool × (P.ιA × P.ιB)) (Bool × (P.ιA × P.ιB)) ℂ := Kᴴ * O * K
  have hlhs : ((V ⊗ₖ O) * (((1 : Matrix Bool Bool ℂ) ⊗ₖ K) * P.purifiedInitState *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ K)ᴴ)).trace = ((V ⊗ₖ X) * P.purifiedInitState).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_assoc]
    have hmul : ((1 : Matrix Bool Bool ℂ) ⊗ₖ Kᴴ) * (V ⊗ₖ O) * ((1 : Matrix Bool Bool ℂ) ⊗ₖ K) =
        V ⊗ₖ X := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hmul]
  have hrhs : (O * (K * (V ⊗ₖ P.resourceState) * Kᴴ)).trace =
      (X * (V ⊗ₖ P.resourceState)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
  rw [hlhs, hrhs]
  have hbell (b₁ q₁ b₂ q₂ : Bool) :
      pureState bell (b₁, q₁) (b₂, q₂) = if b₁ = q₁ ∧ b₂ = q₂ then (2⁻¹ : ℂ) else 0 := by
    rw [pureState_apply, bell_apply, bell_apply]
    by_cases h1 : b₁ = q₁ <;> by_cases h2' : b₂ = q₂
    · simp [h1, h2', Complex.conj_ofReal, h2]
    · simp [h1, h2']
    · simp [h1, h2']
    · simp [h1, h2']
  rw [Matrix.trace, Matrix.trace, Finset.mul_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨q₁, ab₁⟩ _ => ?_
  have hinner (b₁ b₂ : Bool) (r : Bool × (P.ιA × P.ιB)) :
      (V ⊗ₖ X) (b₁, (q₁, ab₁)) (b₂, r) * P.purifiedInitState (b₂, r) (b₁, (q₁, ab₁)) =
      if b₂ = r.1 ∧ b₁ = q₁ then
        (2⁻¹ : ℂ) * (V b₁ b₂ * X (q₁, ab₁) r * P.resourceState r.2 ab₁)
      else 0 := by
    simp only [purifiedInitState, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, hbell]
    split_ifs <;> ring
  have hsplit (b₁ : Bool) :
      (∑ x : Bool × (Bool × (P.ιA × P.ιB)),
        (V ⊗ₖ X) (b₁, (q₁, ab₁)) x * P.purifiedInitState x (b₁, (q₁, ab₁))) =
      ∑ b₂ : Bool, ∑ r : Bool × (P.ιA × P.ιB),
        (V ⊗ₖ X) (b₁, (q₁, ab₁)) (b₂, r) * P.purifiedInitState (b₂, r) (b₁, (q₁, ab₁)) :=
    Fintype.sum_prod_type _
  simp_rw [hsplit, hinner]
  rw [Finset.sum_eq_single q₁]
  · refine Finset.sum_comm.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨q₂, ab₂⟩ _ => ?_
    rw [Finset.sum_eq_single q₂]
    · have hsym : V q₁ q₂ = V q₂ q₁ := by
        have := congrFun (congrFun hV q₂) q₁
        simpa [Matrix.transpose_apply] using this
      simp only [Matrix.kroneckerMap_apply, ↓reduceIte, and_self, hsym]
      ring
    · intro b₂ _ hb₂; simp [hb₂]
    · simp
  · intro b₁ _ hb₁
    exact Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun r _ => by simp [hb₁]
  · simp

/-- In the ideal BB84 case, per-input correctness equals the purified MoE correctness
`bb84CorrectProb` on `purifiedMidState`. -/
theorem ideal_correctProbAt_eq_purified (P : FBB84Protocol f) (x y : BitString n) :
    P.correctProbAt idealBB84Inputs x y =
      bb84CorrectProb (f x y) (P.purifiedMidState x y) (P.alicePOVM x y) (P.bobPOVM x y) := by
  dsimp only [correctProbAt, correctProbOn, idealBB84Inputs]
  rw [bb84CorrectProb_eq_sum_trace, Fintype.sum_bool]
  have hterm (z : Bool) :
      ((bb84Proj (f x y) z ⊗ₖ
          ((P.alicePOVM x y).effect (.bit z) ⊗ₖ (P.bobPOVM x y).effect (.bit z))) *
        P.purifiedMidState x y).trace.re =
      2⁻¹ * (((P.alicePOVM x y).effect (.bit z) ⊗ₖ (P.bobPOVM x y).effect (.bit z)) *
        P.midState x y (bb84Proj (f x y) z)).trace.re := by
    rw [P.purified_trace_eq_half_midState x y (bb84Proj_transpose_eq_self (f x y) z),
      Complex.mul_re, show (2⁻¹ : ℂ).re = 2⁻¹ by norm_num, show (2⁻¹ : ℂ).im = 0 by norm_num]
    ring
  rw [hterm false, hterm true]
  ring

/-- In the ideal BB84 case, per-input joint loss equals the purified MoE loss `bb84LossProb` on
`purifiedMidState`. -/
theorem ideal_lossProbAt_eq_purified (P : FBB84Protocol f) (x y : BitString n) :
    P.lossProbAt idealBB84Inputs x y =
      bb84LossProb (P.purifiedMidState x y) (P.alicePOVM x y) (P.bobPOVM x y) := by
  dsimp only [lossProbAt, lossProbOn, idealBB84Inputs]
  rw [bb84LossProb_eq_trace]
  have h1 : (1 : Matrix Bool Bool ℂ) = bb84Proj (f x y) true + bb84Proj (f x y) false := by
    have := (bb84Proj_sum_eq_one (f x y)).symm
    rwa [Fintype.sum_bool] at this
  have hkr : ((1 : Matrix Bool Bool ℂ) ⊗ₖ
      ((P.alicePOVM x y).effect .loss ⊗ₖ (P.bobPOVM x y).effect .loss)) =
      (bb84Proj (f x y) true ⊗ₖ
        ((P.alicePOVM x y).effect .loss ⊗ₖ (P.bobPOVM x y).effect .loss)) +
      (bb84Proj (f x y) false ⊗ₖ
        ((P.alicePOVM x y).effect .loss ⊗ₖ (P.bobPOVM x y).effect .loss)) := by
    rw [h1]
    ext ⟨b₁, p₁⟩ ⟨b₂, p₂⟩
    simp [Matrix.kroneckerMap_apply, add_mul]
  rw [hkr, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have hterm (z : Bool) :
      ((bb84Proj (f x y) z ⊗ₖ
          ((P.alicePOVM x y).effect .loss ⊗ₖ (P.bobPOVM x y).effect .loss)) *
        P.purifiedMidState x y).trace.re =
      2⁻¹ * (((P.alicePOVM x y).effect .loss ⊗ₖ (P.bobPOVM x y).effect .loss) *
        P.midState x y (bb84Proj (f x y) z)).trace.re := by
    rw [P.purified_trace_eq_half_midState x y (bb84Proj_transpose_eq_self (f x y) z),
      Complex.mul_re, show (2⁻¹ : ℂ).re = 2⁻¹ by norm_num, show (2⁻¹ : ℂ).im = 0 by norm_num]
    ring
  rw [hterm false, hterm true]
  ring

/-- In the ideal BB84 case, `E_{x,y} + 2s L_{x,y}` equals `zVal (f x y)` on `purifiedMidState`. -/
theorem ideal_zVal_eq_purified (P : FBB84Protocol f) (x y : BitString n) :
    P.errorProbAt idealBB84Inputs x y + 2 * bb84SinSq * P.lossProbAt idealBB84Inputs x y =
      zVal (f x y) (P.purifiedMidState x y) (P.alicePOVM x y) (P.bobPOVM x y) := by
  have hE := bb84ErrorProb_add_correct_add_loss (f x y) (P.purifiedMidState x y)
    (P.alicePOVM x y) (P.bobPOVM x y)
  rw [zVal_eq_error_add]
  unfold errorProbAt
  rw [P.ideal_correctProbAt_eq_purified x y, P.ideal_lossProbAt_eq_purified x y]
  linarith

end FBB84Protocol

/-! ### Lemma `lemma:imperfectpreparation` (`main.tex:835–879`) -/

/-- Distinguishing POVM constructed in the proof of Lemma `lemma:imperfectpreparation`
(`main.tex:852–856`): guesses `false` (`V^θ_z`) with probability `0` when correct, `1` when
incorrect, and `2 sin²(π/8)` when declaring loss. -/
private noncomputable def distPOVM {ιM ιM' : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιM'] [DecidableEq ιM'] (A : POVM LossyOutcome ιM) (B : POVM LossyOutcome ιM')
    (z : Bool) : POVM Bool (ιM × ιM') where
  effect
    | false =>
      (∑ p : LossyOutcome × LossyOutcome,
        if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then 0
        else A.effect p.1 ⊗ₖ B.effect p.2) +
      ((2 * bb84SinSq : ℝ) : ℂ) • (A.effect .loss ⊗ₖ B.effect .loss)
    | true =>
      (A.effect (.bit z) ⊗ₖ B.effect (.bit z)) +
      ((1 - 2 * bb84SinSq : ℝ) : ℂ) • (A.effect .loss ⊗ₖ B.effect .loss)
  posSemidef b := by
    cases b
    · refine Matrix.PosSemidef.add ?_ ?_
      · refine Matrix.posSemidef_sum _ fun p _ => ?_
        split_ifs
        · exact Matrix.PosSemidef.zero
        · exact (A.posSemidef p.1).kronecker (B.posSemidef p.2)
      · exact posSemidef_ofReal_smul
          ((A.posSemidef .loss).kronecker (B.posSemidef .loss)) two_mul_bb84SinSq_pos.le
    · refine Matrix.PosSemidef.add ((A.posSemidef (.bit z)).kronecker (B.posSemidef (.bit z))) ?_
      have h1 : 0 ≤ 1 - 2 * bb84SinSq := by linarith [two_mul_bb84SinSq_le_one]
      exact posSemidef_ofReal_smul ((A.posSemidef .loss).kronecker (B.posSemidef .loss)) h1
  sum_effect := by
    rw [Fintype.sum_bool]
    have hloss : ((2 * bb84SinSq : ℝ) : ℂ) • (A.effect .loss ⊗ₖ B.effect .loss) +
        ((1 - 2 * bb84SinSq : ℝ) : ℂ) • (A.effect .loss ⊗ₖ B.effect .loss) =
        A.effect .loss ⊗ₖ B.effect .loss := by
      rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
    have hsplit : (∑ p : LossyOutcome × LossyOutcome,
          if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then 0
          else A.effect p.1 ⊗ₖ B.effect p.2) +
        (A.effect (.bit z) ⊗ₖ B.effect (.bit z)) +
        (A.effect .loss ⊗ₖ B.effect .loss) =
        ∑ p : LossyOutcome × LossyOutcome, A.effect p.1 ⊗ₖ B.effect p.2 := by
      have hne :
          (LossyOutcome.bit z, LossyOutcome.bit z) ≠ (LossyOutcome.loss, LossyOutcome.loss) := by
        intro h; injection h with h1; cases h1
      have hsum := Finset.sum_add_distrib (s := Finset.univ)
        (f := fun p : LossyOutcome × LossyOutcome =>
          if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then 0
          else A.effect p.1 ⊗ₖ B.effect p.2)
        (g := fun p : LossyOutcome × LossyOutcome =>
          if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then A.effect p.1 ⊗ₖ B.effect p.2 else 0)
      have htot : ∀ p : LossyOutcome × LossyOutcome,
          (if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then (0 : Matrix (ιM × ιM') _ ℂ)
            else A.effect p.1 ⊗ₖ B.effect p.2) +
          (if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then A.effect p.1 ⊗ₖ B.effect p.2
            else 0) = A.effect p.1 ⊗ₖ B.effect p.2 := fun p => by split_ifs <;> simp
      have hg : ∑ p : LossyOutcome × LossyOutcome,
          (if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then A.effect p.1 ⊗ₖ B.effect p.2
            else (0 : Matrix (ιM × ιM') _ ℂ)) =
          A.effect (.bit z) ⊗ₖ B.effect (.bit z) + A.effect .loss ⊗ₖ B.effect .loss := by
        rw [← Finset.sum_subset (s₁ := {(.bit z, .bit z), (.loss, .loss)})
          (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
          simp
        · intro p _ hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [hp.1, hp.2]
      calc (∑ p : LossyOutcome × LossyOutcome,
              if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then 0
              else A.effect p.1 ⊗ₖ B.effect p.2) +
            (A.effect (.bit z) ⊗ₖ B.effect (.bit z)) +
            (A.effect .loss ⊗ₖ B.effect .loss)
          = (∑ p : LossyOutcome × LossyOutcome,
              if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then 0
              else A.effect p.1 ⊗ₖ B.effect p.2) +
            (∑ p : LossyOutcome × LossyOutcome,
              if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then A.effect p.1 ⊗ₖ B.effect p.2
              else 0) := by rw [hg, add_assoc]
        _ = ∑ p : LossyOutcome × LossyOutcome, A.effect p.1 ⊗ₖ B.effect p.2 := by
            rw [← hsum]
            exact Finset.sum_congr rfl fun p _ => htot p
    calc (A.effect (.bit z) ⊗ₖ B.effect (.bit z) +
            ((1 - 2 * bb84SinSq : ℝ) : ℂ) • (A.effect .loss ⊗ₖ B.effect .loss)) +
          ((∑ p : LossyOutcome × LossyOutcome,
              if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then 0
              else A.effect p.1 ⊗ₖ B.effect p.2) +
            ((2 * bb84SinSq : ℝ) : ℂ) • (A.effect .loss ⊗ₖ B.effect .loss))
        = (∑ p : LossyOutcome × LossyOutcome,
            if p = (.bit z, .bit z) ∨ p = (.loss, .loss) then 0
            else A.effect p.1 ⊗ₖ B.effect p.2) +
          (A.effect (.bit z) ⊗ₖ B.effect (.bit z)) +
          (((2 * bb84SinSq : ℝ) : ℂ) • (A.effect .loss ⊗ₖ B.effect .loss) +
            ((1 - 2 * bb84SinSq : ℝ) : ℂ) • (A.effect .loss ⊗ₖ B.effect .loss)) := by abel
      _ = ∑ p : LossyOutcome × LossyOutcome, A.effect p.1 ⊗ₖ B.effect p.2 := by rw [hloss, hsplit]
      _ = 1 := (A.kronecker B).sum_effect

private theorem distPOVM_densityProb_true {ιM ιM' : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιM'] [DecidableEq ιM'] (A : POVM LossyOutcome ιM) (B : POVM LossyOutcome ιM')
    (z : Bool) (τ : Matrix (ιM × ιM') (ιM × ιM') ℂ) :
    (distPOVM A B z).densityProb τ true =
      ((A.effect (.bit z) ⊗ₖ B.effect (.bit z)) * τ).trace.re +
      (1 - 2 * bb84SinSq) * ((A.effect .loss ⊗ₖ B.effect .loss) * τ).trace.re := by
  simp only [POVM.densityProb, distPOVM, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem distPOVM_densityProb_false {ιM ιM' : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιM'] [DecidableEq ιM'] (A : POVM LossyOutcome ιM) (B : POVM LossyOutcome ιM')
    (z : Bool) {τ : Matrix (ιM × ιM') (ιM × ιM') ℂ} (hτ : IsDensityMatrix τ) :
    (distPOVM A B z).densityProb τ false =
      (1 - ((A.effect (.bit z) ⊗ₖ B.effect (.bit z)) * τ).trace.re -
        ((A.effect .loss ⊗ₖ B.effect .loss) * τ).trace.re) +
      2 * bb84SinSq * ((A.effect .loss ⊗ₖ B.effect .loss) * τ).trace.re := by
  have hsum := (distPOVM A B z).sum_densityProb τ
  rw [Fintype.sum_bool, isDensityMatrix_re_trace_eq_one hτ, distPOVM_densityProb_true] at hsum
  linarith

/-- Per-input version of **Lemma `lemma:imperfectpreparation`** (`main.tex:835–879`): for any
`f`-BB84 protocol `P`, any `η`-ideal input family `inputs`, and every input `(x, y)`,
`|(E_η(x, y) + 2s L_η(x, y)) - (E(x, y) + 2s L(x, y))| ≤ η`. -/
theorem imperfect_preparation_continuity_at {n : ℕ} {f : BitString n → BitString n → Bool}
    {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η) (x y : BitString n) :
    |(P.errorProbAt inputs x y + 2 * bb84SinSq * P.lossProbAt inputs x y) -
      (P.errorProbAt idealBB84Inputs x y + 2 * bb84SinSq * P.lossProbAt idealBB84Inputs x y)| ≤
      η := by
  have hbit (z : Bool) :
      |(P.errorProbOn x y z (inputs.state (f x y) z) +
          2 * bb84SinSq * P.lossProbOn x y (inputs.state (f x y) z)) -
        (P.errorProbOn x y z (bb84Proj (f x y) z) +
          2 * bb84SinSq * P.lossProbOn x y (bb84Proj (f x y) z))| ≤ η := by
    let M := distPOVM (P.alicePOVM x y) (P.bobPOVM x y) z
    let τV := P.midState x y (bb84Proj (f x y) z)
    let τρ := P.midState x y (inputs.state (f x y) z)
    have hτV : IsDensityMatrix τV := P.midState_isDensityMatrix x y (bb84Proj_isDensityMatrix _ _)
    have hτρ : IsDensityMatrix τρ := P.midState_isDensityMatrix x y (inputs.isDensityMatrix _ _)
    have htd : traceDistance τV τρ ≤ η := by
      calc traceDistance τV τρ
          ≤ traceDistance (bb84Proj (f x y) z) (inputs.state (f x y) z) :=
            P.traceDistance_midState_le x y _ _
        _ = traceDistance (inputs.state (f x y) z) (bb84Proj (f x y) z) := traceDistance_comm _ _
        _ ≤ η := inputs.traceDistance_le (f x y) z
    -- Direction 1: `(E + 2s L) - (E_η + 2s L_η) ≤ η` (`main.tex:868–873`).
    have hdir1 := helstrom_success_le M hτV hτρ
    rw [distPOVM_densityProb_false _ _ _ hτV, distPOVM_densityProb_true] at hdir1
    -- Direction 2: reverse the roles of `V` and `ρ` (`main.tex:874–877`).
    have hdir2 := helstrom_success_le M hτρ hτV
    rw [distPOVM_densityProb_false _ _ _ hτρ, distPOVM_densityProb_true,
      traceDistance_comm τρ τV] at hdir2
    dsimp only [FBB84Protocol.errorProbOn, FBB84Protocol.correctProbOn, FBB84Protocol.lossProbOn]
    rw [abs_le]
    constructor <;> linarith
  have havg :
      (P.errorProbAt inputs x y + 2 * bb84SinSq * P.lossProbAt inputs x y) -
        (P.errorProbAt idealBB84Inputs x y + 2 * bb84SinSq * P.lossProbAt idealBB84Inputs x y) =
      (((P.errorProbOn x y false (inputs.state (f x y) false) +
          2 * bb84SinSq * P.lossProbOn x y (inputs.state (f x y) false)) -
        (P.errorProbOn x y false (bb84Proj (f x y) false) +
          2 * bb84SinSq * P.lossProbOn x y (bb84Proj (f x y) false))) +
       ((P.errorProbOn x y true (inputs.state (f x y) true) +
          2 * bb84SinSq * P.lossProbOn x y (inputs.state (f x y) true)) -
        (P.errorProbOn x y true (bb84Proj (f x y) true) +
          2 * bb84SinSq * P.lossProbOn x y (bb84Proj (f x y) true)))) / 2 := by
    dsimp only [FBB84Protocol.errorProbAt, FBB84Protocol.correctProbAt, FBB84Protocol.lossProbAt,
      FBB84Protocol.errorProbOn, idealBB84Inputs]
    ring
  rw [havg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have htri := (abs_add_le _ _).trans (add_le_add (hbit false) (hbit true))
  linarith

/-- **Lemma `lemma:imperfectpreparation`** (`main.tex:835–879`): for any `f`-BB84 protocol `P`,
any `η`-ideal input family `inputs`, and any input distribution `μ`, the protocol's error and loss
parameters `(E_η, L_η)` on `η`-ideal inputs and `(E, L)` on exact BB84 inputs satisfy
`|(E_η + 2 sin²(π/8) L_η) - (E + 2 sin²(π/8) L)| ≤ η`. -/
theorem imperfect_preparation_continuity {n : ℕ} {f : BitString n → BitString n → Bool}
    {η : ℝ} (P : FBB84Protocol f) (inputs : EtaIdealInputs η)
    (μ : PMF (BitString n × BitString n)) :
    |(P.errorProb inputs μ + 2 * bb84SinSq * P.lossProb inputs μ) -
      (P.errorProb idealBB84Inputs μ + 2 * bb84SinSq * P.lossProb idealBB84Inputs μ)| ≤ η := by
  have hdiff :
      (P.errorProb inputs μ + 2 * bb84SinSq * P.lossProb inputs μ) -
        (P.errorProb idealBB84Inputs μ + 2 * bb84SinSq * P.lossProb idealBB84Inputs μ) =
      ∑ xy : BitString n × BitString n, (μ xy).toReal *
        ((P.errorProbAt inputs xy.1 xy.2 + 2 * bb84SinSq * P.lossProbAt inputs xy.1 xy.2) -
         (P.errorProbAt idealBB84Inputs xy.1 xy.2 +
           2 * bb84SinSq * P.lossProbAt idealBB84Inputs xy.1 xy.2)) := by
    rw [P.errorProb_eq_sum inputs μ, P.errorProb_eq_sum idealBB84Inputs μ]
    dsimp only [FBB84Protocol.lossProb]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    ring
  rw [hdiff]
  calc |∑ xy : BitString n × BitString n, (μ xy).toReal *
          ((P.errorProbAt inputs xy.1 xy.2 + 2 * bb84SinSq * P.lossProbAt inputs xy.1 xy.2) -
           (P.errorProbAt idealBB84Inputs xy.1 xy.2 +
             2 * bb84SinSq * P.lossProbAt idealBB84Inputs xy.1 xy.2))|
      ≤ ∑ xy : BitString n × BitString n,
          |(μ xy).toReal *
            ((P.errorProbAt inputs xy.1 xy.2 + 2 * bb84SinSq * P.lossProbAt inputs xy.1 xy.2) -
             (P.errorProbAt idealBB84Inputs xy.1 xy.2 +
               2 * bb84SinSq * P.lossProbAt idealBB84Inputs xy.1 xy.2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ xy : BitString n × BitString n, (μ xy).toReal * η := by
        refine Finset.sum_le_sum fun xy _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left
          (imperfect_preparation_continuity_at P inputs xy.1 xy.2) ENNReal.toReal_nonneg
    _ = η := by
        rw [← Finset.sum_mul]
        have hsum : ∑ xy : BitString n × BitString n, μ xy = 1 := by
          simpa only [tsum_fintype] using μ.tsum_coe
        have hne : ∀ xy ∈ (Finset.univ : Finset (BitString n × BitString n)), μ xy ≠ ⊤ :=
          fun xy _ => μ.apply_ne_top xy
        rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one, one_mul]

end Papers.arxiv_2608_16495
