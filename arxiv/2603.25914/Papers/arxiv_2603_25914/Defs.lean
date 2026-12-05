module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import PaperLib.InformationTheory.Entropy.AverageMinEntropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Definitions for arXiv:2603.25914

Core definitions for Young Kun Ko, *"An $\Omega((\log n / \log\log n)^2)$ Cell-Probe Lower Bound
for Dynamic Boolean Data Structures"* (`arXiv:2603.25914`):

* **Problem 1.1 (`prob:Multiphase`)**: The Multiphase Problem and its dynamic cell-probe data
  structures built directly on `Cslib.CellProbe.Mem`, `Cslib.CellProbe.ProbeTree`, and
  `Cslib.CellProbe.IndexedScheme`.
* **Protocol 3.1**: The 2.5-round Multiphase Communication Game (`MultiphaseProtocol25`), its
  induced product probability space, message-length bounds, and advantage (`adv`).
* **Applications (Problems 1.3–1.5)**: Dynamic Matrix-Vector Multiplication over `𝔽₂`,
  Dynamic `(k-)`Path Parity, and Erickson's Problem (Counting Version).
* **Hard Functions (`def:hard`)**: Product-distribution discrepancy hardness (both the source
  `o(log³ n)` formulation and the parameterized min-entropy-loss formulation).
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.CellProbe Cslib.BitString Cslib.Probability.PMF PaperLib.InformationTheory
open scoped BigOperators

/-! ### Inner Product over `𝔽₂` -/

/-- Inner product over `𝔽₂` on `n`-bit strings, returning `Bool` (`true` for `1`, `false` for
`0`), directly reusing `Cslib.BitString` dot product. -/
abbrev innerProductBool {n : ℕ} (s x : BitString n) : Bool :=
  s ⬝ᵥ x

/-- Signed inner product `χ_s(x) = (-1)^{⟨s, x⟩} ∈ {±1}`. -/
abbrev innerProductSign {n : ℕ} (s x : BitString n) : ℝ :=
  signVal (s ⬝ᵥ x)

/-- A Boolean function `f : BitString n → BitString n → Bool` is balanced if for every `s`,
`𝔼_{x ~ Unif} [signVal (f s x)] = 0`. -/
def IsBalanced {n : ℕ} (f : BitString n → BitString n → Bool) : Prop :=
  ∀ s : BitString n, ∑ x : BitString n, signVal (f s x) = 0

/-! ### Problem 1.1: The Multiphase Problem in the Cell-Probe Model -/

/-- Operation signature for the update phase of the Multiphase Problem on `n` bits: each update
specifies a coordinate `j : Fin n` and a bit value `b : Bool`. -/
abbrev MultiphaseUpdateOp (n : ℕ) : Type := Fin n × Bool

/-- A deterministic dynamic cell-probe data structure for the Multiphase Problem (`prob:Multiphase`)
for `f : BitString n → BitString n → Bool` with `m` preprocessed vectors, `cells` memory cells of
`w` bits, update time `t_u`, and query time `t_tot`.

Built directly on `Cslib.CellProbe.Mem`, `Cslib.CellProbe.ProbeTree`, and
`Cslib.CellProbe.IndexedScheme`:
* Preprocessing `vecS` initializes memory `preprocess vecS : Mem cells w`.
* The update phase executes the `n` coordinate updates `(0, X 0), ..., (n - 1, X (n - 1))`
  using step-indexed `ProbeTree`s of depth at most `t_u`.
* Given any query `q : Fin m`, the query `ProbeTree` of depth at most `t_tot` runs on the
  post-update memory and outputs `f (vecS q) X`. -/
structure MultiphaseDataStructure {m n : ℕ} (f : BitString n → BitString n → Bool)
    (cells w t_u t_tot : ℕ) where
  /-- Initial cell memory obtained by preprocessing `S₁, ..., Sₘ`. -/
  preprocess : (Fin m → BitString n) → Mem cells w
  /-- Step-indexed update decision trees (at most `t_u` probes per update). -/
  updateStep : ℕ → MultiphaseUpdateOp n → ProbeTree cells w PUnit
  /-- Query decision trees (at most `t_tot` probes per query). -/
  queryTree : Fin m → ProbeTree cells w Bool
  /-- Worst-case update probe bound. -/
  update_depth_le : ∀ t op, (updateStep t op).depth ≤ t_u
  /-- Worst-case query probe bound. -/
  query_depth_le : ∀ q, (queryTree q).depth ≤ t_tot
  /-- Correctness: after processing the `n` coordinate updates for `X`, querying `q` outputs
  `f (vecS q) X`. -/
  correct : ∀ (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m),
    let scheme : IndexedScheme (MultiphaseUpdateOp n) (fun _ => PUnit) cells w :=
      ⟨preprocess vecS, updateStep⟩
    let ops : List (MultiphaseUpdateOp n) := List.ofFn fun i : Fin n => (i, X i)
    (queryTree q).eval (scheme.runSeq ops).2 = f (vecS q) X

/-- The underlying step-indexed cell-probe scheme for a fixed preprocessed database `vecS`. -/
@[expose] def MultiphaseDataStructure.toIndexedScheme {m n cells w t_u t_tot : ℕ}
    {f : BitString n → BitString n → Bool}
    (ds : MultiphaseDataStructure (m := m) f cells w t_u t_tot) (vecS : Fin m → BitString n) :
    IndexedScheme (MultiphaseUpdateOp n) (fun _ => PUnit) cells w :=
  ⟨ds.preprocess vecS, ds.updateStep⟩

/-- The canonical list of `n` coordinate updates corresponding to `X : BitString n`. -/
@[expose] def updateOps {n : ℕ} (X : BitString n) : List (MultiphaseUpdateOp n) :=
  List.ofFn fun i : Fin n => (i, X i)

/-- Length of `updateOps X` is `n`. -/
theorem updateOps_length {n : ℕ} (X : BitString n) : (updateOps X).length = n := by
  simp [updateOps]

/-- Indexing into `updateOps X` returns the coordinate update `(⟨i, _⟩, X ⟨i, _⟩)`. -/
theorem updateOps_getElem {n : ℕ} (X : BitString n) (i : ℕ) (hi : i < (updateOps X).length) :
    (updateOps X)[i] =
      (⟨i, by simpa [updateOps_length] using hi⟩, X ⟨i, by simpa [updateOps_length] using hi⟩) := by
  simp [updateOps]

/-- Correctness of a `MultiphaseDataStructure` stated directly in terms of `toIndexedScheme` and
`updateOps`. -/
theorem MultiphaseDataStructure.correct_toIndexedScheme_updateOps {m n cells w t_u t_tot : ℕ}
    {f : BitString n → BitString n → Bool}
    (ds : MultiphaseDataStructure (m := m) f cells w t_u t_tot)
    (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m) :
    (ds.queryTree q).eval ((ds.toIndexedScheme vecS).runSeq (updateOps X)).2 = f (vecS q) X :=
  ds.correct vecS X q

/-! ### 2.5-Round Multiphase Communication Game -/

/-- A 2.5-round Multiphase Communication Game protocol (`main.tex`, Protocol 3.1):
* **Round 0 (Merlin → Bob)**: Merlin sees `(vecS, X)` and sends `U : MsgU`.
* **Round 0.5 (Bob → Alice)**: Bob draws independent `rPhi` and sends `phi U rPhi : MsgPhi`
  (independent of `Q`).
* **Round 1 (Alice → Bob)**: Alice sees `(vecS, phi)` and draws independent `rA`; for any query
  `q : Fin m`, Alice sends `alice vecS phi rA q : MsgA`.
* **Round 2 (Bob outputs)**: Bob sees `(X, U, phi, q, A_q)` and draws independent `rB` to output
  `B_q ∈ Bool` (interpreted as `signVal B_q ∈ {±1}`). -/
structure MultiphaseProtocol25 (m n : ℕ) where
  /-- Merlin's Round-0 message alphabet. -/
  MsgU : Type
  /-- Bob's Round-0.5 message alphabet. -/
  MsgPhi : Type
  /-- Alice's Round-1 message alphabet (per query). -/
  MsgA : Type
  /-- Bob's Round-0.5 private randomness. -/
  RandPhi : Type
  /-- Alice's Round-1 private randomness. -/
  RandA : Type
  /-- Bob's Round-2 private randomness. -/
  RandB : Type
  /-- Finiteness of Merlin's Round-0 message alphabet. -/
  [instFinU : Fintype MsgU]
  /-- Finiteness of Bob's Round-0.5 message alphabet. -/
  [instFinPhi : Fintype MsgPhi]
  /-- Finiteness of Alice's Round-1 message alphabet. -/
  [instFinA : Fintype MsgA]
  /-- Finiteness of Bob's Round-0.5 private randomness. -/
  [instFinRPhi : Fintype RandPhi]
  /-- Finiteness of Alice's Round-1 private randomness. -/
  [instFinRA : Fintype RandA]
  /-- Finiteness of Bob's Round-2 private randomness. -/
  [instFinRB : Fintype RandB]
  [instNonemptyU : Nonempty MsgU]
  [instNonemptyPhi : Nonempty MsgPhi]
  [instNonemptyA : Nonempty MsgA]
  /-- Merlin's message `U = merlin vecS X`. -/
  merlin : (Fin m → BitString n) → BitString n → MsgU
  /-- Bob's 0.5-round message `Φ(U, rPhi)`. -/
  phi : MsgU → RandPhi → MsgPhi
  /-- Alice's Round-1 message `A_q` for query `q`. -/
  alice : (Fin m → BitString n) → MsgPhi → RandA → Fin m → MsgA
  /-- Bob's Round-2 output bit `B_q`. -/
  bob : BitString n → MsgU → MsgPhi → Fin m → MsgA → RandB → Bool
  /-- Distribution of Bob's Round-0.5 randomness. -/
  randPhiDist : PMF RandPhi
  /-- Distribution of Alice's Round-1 randomness. -/
  randADist : PMF RandA
  /-- Distribution of Bob's Round-2 randomness. -/
  randBDist : PMF RandB

namespace MultiphaseProtocol25

variable {m n : ℕ}

instance (P : MultiphaseProtocol25 m n) : Fintype P.MsgU := P.instFinU
instance (P : MultiphaseProtocol25 m n) : Fintype P.MsgPhi := P.instFinPhi
instance (P : MultiphaseProtocol25 m n) : Fintype P.MsgA := P.instFinA
instance (P : MultiphaseProtocol25 m n) : Fintype P.RandPhi := P.instFinRPhi
instance (P : MultiphaseProtocol25 m n) : Fintype P.RandA := P.instFinRA
instance (P : MultiphaseProtocol25 m n) : Fintype P.RandB := P.instFinRB
instance (P : MultiphaseProtocol25 m n) : Nonempty P.MsgU := P.instNonemptyU
instance (P : MultiphaseProtocol25 m n) : Nonempty P.MsgPhi := P.instNonemptyPhi
instance (P : MultiphaseProtocol25 m n) : Nonempty P.MsgA := P.instNonemptyA

variable (P : MultiphaseProtocol25 m n)

/-- Bit-length bound for Merlin's message `U`: `|MsgU| ≤ 2 ^ b`. -/
@[expose] def HasMsgUBound (b : ℝ) : Prop :=
  Real.logb 2 (Fintype.card P.MsgU) ≤ b

/-- Unwrap `HasMsgUBound` to the underlying logarithmic cardinality inequality. -/
theorem HasMsgUBound.le {b : ℝ} (h : P.HasMsgUBound b) :
    Real.logb 2 (Fintype.card P.MsgU) ≤ b :=
  h

/-- Bit-length bound for Bob's 0.5-round message `Φ(U)`: `|MsgPhi| ≤ 2 ^ b`. -/
@[expose] def HasMsgPhiBound (b : ℝ) : Prop :=
  Real.logb 2 (Fintype.card P.MsgPhi) ≤ b

/-- Unwrap `HasMsgPhiBound` to the underlying logarithmic cardinality inequality. -/
theorem HasMsgPhiBound.le {b : ℝ} (h : P.HasMsgPhiBound b) :
    Real.logb 2 (Fintype.card P.MsgPhi) ≤ b :=
  h

/-- Bit-length bound for Alice's per-query message `A_q`: `|MsgA| ≤ 2 ^ b`. -/
@[expose] def HasMsgABound (b : ℝ) : Prop :=
  Real.logb 2 (Fintype.card P.MsgA) ≤ b

/-- Unwrap `HasMsgABound` to the underlying logarithmic cardinality inequality. -/
theorem HasMsgABound.le {b : ℝ} (h : P.HasMsgABound b) :
    Real.logb 2 (Fintype.card P.MsgA) ≤ b :=
  h

/-- Outcome space for a 2.5-round protocol under a fixed database `vecS`:
`(X, Q, rPhi, rA, rB)`. -/
abbrev FixedOutcome (m n : ℕ) (P : MultiphaseProtocol25 m n) : Type :=
  BitString n × Fin m × P.RandPhi × P.RandA × P.RandB

/-- Full outcome space for a 2.5-round protocol with random database `vecS`:
`(vecS, X, Q, rPhi, rA, rB)`. -/
abbrev FullOutcome (m n : ℕ) (P : MultiphaseProtocol25 m n) : Type :=
  (Fin m → BitString n) × BitString n × Fin m × P.RandPhi × P.RandA × P.RandB

/-- Joint distribution on `FixedOutcome` for fixed `vecS`, uniform `X`, uniform `Q` (`m > 0`),
and independent private randomness. -/
@[expose] noncomputable def fixedJoint [NeZero m] : PMF (P.FixedOutcome m n) :=
  (uniformOfFintype (BitString n)).bind fun X =>
    (uniformOfFintype (Fin m)).bind fun q =>
      P.randPhiDist.bind fun rPhi =>
        P.randADist.bind fun rA =>
          P.randBDist.map fun rB => (X, q, rPhi, rA, rB)

/-- Joint distribution on `FullOutcome` with i.i.d. `vecS ~ μS^m`, uniform `X`, uniform `Q`
(`m > 0`), and independent private randomness. -/
@[expose] noncomputable def fullJoint [NeZero m] (μS : PMF (BitString n)) :
    PMF (P.FullOutcome m n) :=
  (pi fun _ : Fin m => μS).bind fun vecS =>
    P.fixedJoint.map fun o => (vecS, o)

/-- Advantage of `P` for a fixed database `vecS` (Definition in Section 3):
`𝔼_{X, Q, rPhi, rA, rB} [signVal B_Q · signVal (f S_Q X)]`. -/
@[expose] noncomputable def advantageFixed [NeZero m] (f : BitString n → BitString n → Bool)
    (vecS : Fin m → BitString n) : ℝ :=
  ∑ o : P.FixedOutcome m n, (P.fixedJoint o).toReal *
    let X := o.1
    let q := o.2.1
    let rPhi := o.2.2.1
    let rA := o.2.2.2.1
    let rB := o.2.2.2.2
    let u := P.merlin vecS X
    let p := P.phi u rPhi
    let a := P.alice vecS p rA q
    signVal (P.bob X u p q a rB) * signVal (f (vecS q) X)

/-- Overall advantage of `P` averaged over `vecS ~ μS^m`. -/
@[expose] noncomputable def advantage [NeZero m] (f : BitString n → BitString n → Bool)
    (μS : PMF (BitString n)) : ℝ :=
  ∑ o : P.FullOutcome m n, (P.fullJoint μS o).toReal *
    let vecS := o.1
    let X := o.2.1
    let q := o.2.2.1
    let rPhi := o.2.2.2.1
    let rA := o.2.2.2.2.1
    let rB := o.2.2.2.2.2
    let u := P.merlin vecS X
    let p := P.phi u rPhi
    let a := P.alice vecS p rA q
    signVal (P.bob X u p q a rB) * signVal (f (vecS q) X)

/-- Prefix database `S_{<q}` represented in a query-independent finite type. -/
@[expose] def prefixVecS (vecS : Fin m → BitString n) (q : Fin m) : Fin m → Option (BitString n) :=
  fun j => if j < q then some (vecS j) else none

/-- Merlin's message extracted from a full outcome. -/
@[expose] def varU (o : P.FullOutcome m n) : P.MsgU :=
  P.merlin o.1 o.2.1

/-- Bob's 0.5-round message extracted from a full outcome. -/
@[expose] def varPhi (o : P.FullOutcome m n) : P.MsgPhi :=
  P.phi (P.varU o) o.2.2.2.1

/-- Alice's full transcript vector `A_{Q_all}` extracted from a full outcome. -/
@[expose] def varAAll (o : P.FullOutcome m n) : Fin m → P.MsgA :=
  P.alice o.1 (P.varPhi o) o.2.2.2.2.1

/-- Bob's Round-2 output `B_Q` extracted from a full outcome. -/
@[expose] def varBQ (o : P.FullOutcome m n) : Bool :=
  let q := o.2.2.1
  P.bob o.2.1 (P.varU o) (P.varPhi o) q (P.varAAll o q) o.2.2.2.2.2

/-- Conditioning variable `W = (Φ(U), A_{Q_all}, S_{<Q}, Q)`. -/
abbrev VarWType (m n : ℕ) (P : MultiphaseProtocol25 m n) : Type :=
  P.MsgPhi × (Fin m → P.MsgA) × (Fin m → Option (BitString n)) × Fin m

/-- Conditioning variable `W = (Φ(U), A_{Q_all}, S_{<Q}, Q)` extracted from a full outcome. -/
@[expose] def varW (o : P.FullOutcome m n) : P.VarWType m n :=
  (P.varPhi o, P.varAAll o, prefixVecS o.1 o.2.2.1, o.2.2.1)

/-- Full conditioning variable `Z = (Φ(U), A_{Q_all}, S_{<Q}, B_Q, Q)`. -/
abbrev VarZType (m n : ℕ) (P : MultiphaseProtocol25 m n) : Type :=
  P.VarWType m n × Bool

/-- Full conditioning variable `Z = (W, B_Q)` extracted from a full outcome. -/
@[expose] def varZ (o : P.FullOutcome m n) : P.VarZType m n :=
  (P.varW o, P.varBQ o)

/-- Query database vector `S_Q` extracted from a full outcome. -/
@[expose] def varSQ (o : P.FullOutcome m n) : BitString n :=
  o.1 o.2.2.1

/-- Update vector `X` extracted from a full outcome. -/
@[expose] def varX (o : P.FullOutcome m n) : BitString n :=
  o.2.1

/-- Product formula for `fixedJoint` on a 5-tuple `(X, q, rPhi, rA, rB)`. -/
theorem fixedJoint_apply [NeZero m] (o : P.FixedOutcome m n) :
    P.fixedJoint o =
      uniformOfFintype (BitString n) o.1 *
      (uniformOfFintype (Fin m) o.2.1 *
      (P.randPhiDist o.2.2.1 * (P.randADist o.2.2.2.1 * P.randBDist o.2.2.2.2))) := by
  classical
  rcases o with ⟨X, q, rPhi, rA, rB⟩
  simp only [fixedJoint, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single X]
  · rw [tsum_eq_single q]
    · rw [tsum_eq_single rPhi]
      · rw [tsum_eq_single rA]
        · rw [tsum_eq_single rB]
          · simp
          · intro rB' h; simp [Ne.symm h]
        · intro rA' h
          exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rB' => by simp [Ne.symm h]))
      · intro rPhi' h
        exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rA' =>
          mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rB' => by simp [Ne.symm h]))))
    · intro q' h
      exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rPhi' =>
        mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rA' =>
          mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rB' => by simp [Ne.symm h]))))))
  · intro X' h
    exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun q' =>
      mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rPhi' =>
        mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rA' =>
          mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun rB' => by simp [Ne.symm h]))))))))

/-- Factorization of `fullJoint` into the database product law and `fixedJoint`. -/
theorem fullJoint_apply_eq_mul_fixedJoint [NeZero m] (μS : PMF (BitString n))
    (vecS : Fin m → BitString n) (o : P.FixedOutcome m n) :
    P.fullJoint μS (vecS, o) = (pi fun _ : Fin m => μS) vecS * P.fixedJoint o := by
  classical
  simp only [fullJoint, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single vecS]
  · rw [tsum_eq_single o]
    · simp
    · intro o' ho'; simp [Ne.symm ho']
  · intro vecS' hne
    exact mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun o' => by simp [Ne.symm hne]))

/-- Averaging `P.advantageFixed` over `vecS ~ μS^m` equals `P.advantage`. -/
theorem advantage_eq_sum_fixed [NeZero m] (f : BitString n → BitString n → Bool)
    (μS : PMF (BitString n)) :
    P.advantage f μS =
      ∑ vecS : Fin m → BitString n, ((pi fun _ : Fin m => μS) vecS).toReal *
        P.advantageFixed f vecS := by
  classical
  dsimp only [advantage, advantageFixed]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun vecS _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [P.fullJoint_apply_eq_mul_fixedJoint μS vecS o, ENNReal.toReal_mul, mul_assoc]

/-- Rewriting `advantageFixed` by separating out the inner sum over Bob's randomness `rB`. -/
theorem advantageFixed_eq_sum_nested [NeZero m] (f : BitString n → BitString n → Bool)
    (vecS : Fin m → BitString n) :
    P.advantageFixed f vecS =
      ∑ X : BitString n, ((uniformOfFintype (BitString n)) X).toReal *
        ∑ q : Fin m, ((uniformOfFintype (Fin m)) q).toReal *
          ∑ rPhi : P.RandPhi, (P.randPhiDist rPhi).toReal *
            ∑ rA : P.RandA, (P.randADist rA).toReal *
              ∑ rB : P.RandB, (P.randBDist rB).toReal *
                (signVal (P.bob X (P.merlin vecS X) (P.phi (P.merlin vecS X) rPhi) q
                  (P.alice vecS (P.phi (P.merlin vecS X) rPhi) rA q) rB) *
                  signVal (f (vecS q) X)) := by
  dsimp only [advantageFixed]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rPhi _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rA _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rB _ => ?_
  rw [P.fixedJoint_apply]
  simp only [ENNReal.toReal_mul]
  ring

/-- A protocol that matches `f` on every full outcome has advantage `1`. -/
theorem advantage_eq_one_of_forall_eq [NeZero m] (f : BitString n → BitString n → Bool)
    (μS : PMF (BitString n))
    (h : ∀ (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m)
      (rPhi : P.RandPhi) (rA : P.RandA) (rB : P.RandB),
      P.bob X (P.merlin vecS X) (P.phi (P.merlin vecS X) rPhi) q
        (P.alice vecS (P.phi (P.merlin vecS X) rPhi) rA q) rB = f (vecS q) X) :
    P.advantage f μS = 1 := by
  dsimp only [advantage]
  have h1 : ∀ o : P.FullOutcome m n,
      (P.fullJoint μS o).toReal *
        (signVal (P.bob o.2.1 (P.merlin o.1 o.2.1) (P.phi (P.merlin o.1 o.2.1) o.2.2.2.1)
          o.2.2.1 (P.alice o.1 (P.phi (P.merlin o.1 o.2.1) o.2.2.2.1) o.2.2.2.2.1 o.2.2.1)
          o.2.2.2.2.2) * signVal (f (o.1 o.2.2.1) o.2.1)) = (P.fullJoint μS o).toReal := by
    intro ⟨vecS, X, q, rPhi, rA, rB⟩
    rw [h vecS X q rPhi rA rB, signVal_mul_self, mul_one]
  calc ∑ o : P.FullOutcome m n, _ = ∑ o : P.FullOutcome m n, (P.fullJoint μS o).toReal :=
        Finset.sum_congr rfl fun o _ => h1 o
    _ = 1 := sum_toReal _

/-- Value of `prefixVecS vecS q` strictly before `q`. -/
theorem prefixVecS_of_lt (vecS : Fin m → BitString n) (q j : Fin m) (h : j < q) :
    prefixVecS vecS q j = some (vecS j) := by
  simp [prefixVecS, h]

/-- Value of `prefixVecS vecS q` at or after `q`. -/
theorem prefixVecS_of_not_lt (vecS : Fin m → BitString n) (q j : Fin m) (h : ¬(j < q)) :
    prefixVecS vecS q j = none := by
  simp [prefixVecS, h]

/-- Evaluation of `varU` on an explicit 6-tuple outcome. -/
theorem varU_mk (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m)
    (rPhi : P.RandPhi) (rA : P.RandA) (rB : P.RandB) :
    P.varU (vecS, X, q, rPhi, rA, rB) = P.merlin vecS X := rfl

/-- Evaluation of `varPhi` on an explicit 6-tuple outcome. -/
theorem varPhi_mk (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m)
    (rPhi : P.RandPhi) (rA : P.RandA) (rB : P.RandB) :
    P.varPhi (vecS, X, q, rPhi, rA, rB) = P.phi (P.merlin vecS X) rPhi := rfl

/-- Evaluation of `varAAll` on an explicit 6-tuple outcome. -/
theorem varAAll_mk (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m)
    (rPhi : P.RandPhi) (rA : P.RandA) (rB : P.RandB) :
    P.varAAll (vecS, X, q, rPhi, rA, rB) = P.alice vecS (P.phi (P.merlin vecS X) rPhi) rA := rfl

/-- Evaluation of `varSQ` on an explicit 6-tuple outcome. -/
theorem varSQ_mk (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m)
    (rPhi : P.RandPhi) (rA : P.RandA) (rB : P.RandB) :
    P.varSQ (vecS, X, q, rPhi, rA, rB) = vecS q := rfl

/-- Evaluation of `varX` on an explicit 6-tuple outcome. -/
theorem varX_mk (vecS : Fin m → BitString n) (X : BitString n) (q : Fin m)
    (rPhi : P.RandPhi) (rA : P.RandA) (rB : P.RandB) :
    P.varX (vecS, X, q, rPhi, rA, rB) = X := rfl

/-- Congruence for `varU` when `(vecS, X)` agree. -/
theorem varU_congr {o₁ o₂ : P.FullOutcome m n} (h1 : o₁.1 = o₂.1) (h2 : o₁.2.1 = o₂.2.1) :
    P.varU o₁ = P.varU o₂ := by
  simp only [varU, h1, h2]

/-- Congruence for `varX` when `X` agrees. -/
theorem varX_congr {o₁ o₂ : P.FullOutcome m n} (h2 : o₁.2.1 = o₂.2.1) :
    P.varX o₁ = P.varX o₂ := by
  simp only [varX, h2]

/-- Congruence for `varPhi` when `(vecS, X, rPhi)` agree. -/
theorem varPhi_congr {o₁ o₂ : P.FullOutcome m n}
    (h1 : o₁.1 = o₂.1) (h2 : o₁.2.1 = o₂.2.1) (hr : o₁.2.2.2.1 = o₂.2.2.2.1) :
    P.varPhi o₁ = P.varPhi o₂ := by
  simp only [varPhi, varU, h1, h2, hr]

/-- Congruence for `varAAll` when `(vecS, X, rPhi, rA)` agree. -/
theorem varAAll_congr {o₁ o₂ : P.FullOutcome m n}
    (h1 : o₁.1 = o₂.1) (h2 : o₁.2.1 = o₂.2.1)
    (hrPhi : o₁.2.2.2.1 = o₂.2.2.2.1) (hrA : o₁.2.2.2.2.1 = o₂.2.2.2.2.1) :
    P.varAAll o₁ = P.varAAll o₂ := by
  simp only [varAAll, P.varPhi_congr h1 h2 hrPhi, h1, hrA]

/-- Congruence for `varW` when `(vecS, X, q, rPhi, rA)` agree. -/
theorem varW_congr {o₁ o₂ : P.FullOutcome m n}
    (h1 : o₁.1 = o₂.1) (h2 : o₁.2.1 = o₂.2.1) (h3 : o₁.2.2.1 = o₂.2.2.1)
    (hrPhi : o₁.2.2.2.1 = o₂.2.2.2.1) (hrA : o₁.2.2.2.2.1 = o₂.2.2.2.2.1) :
    P.varW o₁ = P.varW o₂ := by
  simp only [varW, P.varPhi_congr h1 h2 hrPhi, P.varAAll_congr h1 h2 hrPhi hrA, h1, h3]

/-- Congruence for `varSQ` when `(vecS, q)` agree. -/
theorem varSQ_congr {o₁ o₂ : P.FullOutcome m n}
    (h1 : o₁.1 = o₂.1) (h3 : o₁.2.2.1 = o₂.2.2.1) :
    P.varSQ o₁ = P.varSQ o₂ := by
  simp only [varSQ, h1, h3]

end MultiphaseProtocol25

/-! ### Application Problems (Section 1.2) -/

/-- **Problem 1.3 (`prob:multiplication`)**: Dynamic Matrix-Vector Multiplication over `𝔽₂`.
A matrix `M : Fin m → BitString n` is preprocessed, `X : BitString n` is updated coordinate-by-
coordinate, and queries `q : Fin m` return `⟨M_q, X⟩ ∈ 𝔽₂`. -/
abbrev DynamicMatVecF2 (m n cells w t_u t_tot : ℕ) : Type :=
  MultiphaseDataStructure (m := m) (n := n) innerProductBool cells w t_u t_tot

/-- **Problem 1.4 (`prob:path`)**: Dynamic `(k-)`Path Parity on a directed graph with vertex set
`Fin V`. Preprocesses an initial directed graph, supports edge-addition/removal updates, and
answers queries `(u, v)` with the parity of the number of directed walks of length `k` from
`u` to `v`. -/
structure DynamicKPathParityDataStructure (V k cells w t_u t_tot : ℕ) where
  /-- Initial memory obtained by preprocessing an initial directed adjacency matrix. -/
  preprocess : (Fin V → Fin V → Bool) → Mem cells w
  /-- Update operation: set edge `(u, v)` to present (`true`) or absent (`false`). -/
  updateEdge : ℕ → (Fin V × Fin V × Bool) → ProbeTree cells w PUnit
  /-- Query operation: output parity of directed length-`k` walks from `u` to `v`. -/
  queryPair : Fin V × Fin V → ProbeTree cells w Bool
  /-- Worst-case update probe bound. -/
  update_depth_le : ∀ t op, (updateEdge t op).depth ≤ t_u
  /-- Worst-case query probe bound. -/
  query_depth_le : ∀ uv, (queryPair uv).depth ≤ t_tot
  /-- Correctness for any sequence of edge updates on an initial graph. -/
  correct : ∀ (G₀ : Fin V → Fin V → Bool) (ops : List (Fin V × Fin V × Bool)) (u v : Fin V),
    let scheme : IndexedScheme (Fin V × Fin V × Bool) (fun _ => PUnit) cells w :=
      ⟨preprocess G₀, updateEdge⟩
    let Gfinal := ops.foldl
      (fun G op => fun a b => if a = op.1 ∧ b = op.2.1 then op.2.2 else G a b) G₀
    let mat : Matrix (Fin V) (Fin V) (ZMod 2) :=
      Matrix.of fun a b => if Gfinal a b then 1 else 0
    (queryPair (u, v)).eval (scheme.runSeq ops).2 = decide ((mat ^ k) u v = 1)

/-- **Problem 1.5 (`prob:erickson`)**: Erickson's Problem (Counting Version).
An `r × c` integer matrix is preprocessed; updates increment all entries in a specified row or
column by `1`; queries return the parity of the number of maximum entries in the matrix. -/
inductive EricksonOp (r c : ℕ) : Type
  | incRow (i : Fin r)
  | incCol (j : Fin c)
  deriving DecidableEq

/-- Parity of the number of entries attaining the maximum value in a nonempty integer matrix. -/
@[expose] def ericksonMaxParity {r c : ℕ} [NeZero r] [NeZero c] (M : Fin r → Fin c → ℤ) : Bool :=
  let mx : ℤ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin r × Fin c => M p.1 p.2
  decide (Odd (Finset.univ.filter fun p : Fin r × Fin c => M p.1 p.2 = mx).card)

/-- Evaluation of `ericksonMaxParity` given the maximum entry `mx`. -/
theorem ericksonMaxParity_eq_decide_of_sup'_eq {r c : ℕ} [NeZero r] [NeZero c]
    (M : Fin r → Fin c → ℤ) (mx : ℤ)
    (hmx : (Finset.univ.sup' Finset.univ_nonempty fun p : Fin r × Fin c => M p.1 p.2) = mx) :
    ericksonMaxParity M =
      decide (Odd (Finset.univ.filter fun p : Fin r × Fin c => M p.1 p.2 = mx).card) := by
  dsimp only [ericksonMaxParity]
  rw [hmx]

/-- Dynamic cell-probe data structure for Erickson's Problem (Counting Version). -/
structure EricksonDataStructure (r c cells w t_u t_tot : ℕ) [NeZero r] [NeZero c] where
  /-- Initial memory obtained by preprocessing an `r × c` integer matrix. -/
  preprocess : (Fin r → Fin c → ℤ) → Mem cells w
  /-- Update operation: increment a row or a column by `1`. -/
  updateStep : EricksonOp r c → ProbeTree cells w PUnit
  /-- Query operation: output the parity of the number of maximum entries. -/
  queryMaxParity : ProbeTree cells w Bool
  /-- Worst-case update probe bound. -/
  update_depth_le : ∀ op, (updateStep op).depth ≤ t_u
  /-- Worst-case query probe bound. -/
  query_depth_le : queryMaxParity.depth ≤ t_tot
  /-- Correctness for any sequence of row/column increment updates. -/
  correct : ∀ (M₀ : Fin r → Fin c → ℤ) (ops : List (EricksonOp r c)),
    let scheme : Scheme (EricksonOp r c) (fun _ => PUnit) cells w :=
      ⟨preprocess M₀, updateStep⟩
    let Mfinal := ops.foldl
      (fun M op => match op with
        | .incRow i => fun a b => if a = i then M a b + 1 else M a b
        | .incCol j => fun a b => if b = j then M a b + 1 else M a b) M₀
    queryMaxParity.eval (scheme.runSeq ops).2 = ericksonMaxParity Mfinal

/-! ### Hard Functions (Appendix B, `def:hard`) -/

/-- Parameterized product-distribution discrepancy hardness condition for a family of Boolean
functions `f` with source distributions `μS` (`lifting.tex`, Definition B.1):
given min-entropy loss bound `loss : ℕ → ℝ` and discrepancy exponent `γ > 0`, for every finite
auxiliary variable `A` making `(S, X) | A` a product distribution with
`H̃_∞(X | A) ≥ √n / 3` and `H̃_∞(S | A) ≥ H_∞(S) - loss n`, the expected bias is at most
`C * (n : ℝ) ^ (-γ)`. -/
@[expose] def IsProductDiscrepancyHard (f : ∀ n, BitString n → BitString n → Bool)
    (μS : ∀ n, PMF (BitString n)) (loss : ℕ → ℝ) (γ C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ (n : ℕ), n₀ ≤ n →
    ∀ (A : Type) [Fintype A] (ν : PMF (A × BitString n × BitString n)),
      (∀ a ∈ (ν.map Prod.fst).support,
        conditionalSnd ν a =
          ((conditionalSnd ν a).map Prod.fst).bind fun s =>
            ((conditionalSnd ν a).map Prod.snd).map (s, ·)) →
      (Real.sqrt n / 3 ≤ avgMinEntropy (ν.map fun t => (t.1, t.2.2))) →
      (minEntropy (μS n) - loss n ≤ avgMinEntropy (ν.map fun t => (t.1, t.2.1))) →
      ∑ a : A, ((ν.map Prod.fst) a).toReal *
        |∑ sx : BitString n × BitString n,
          (conditionalSnd ν a sx).toReal * signVal (f n sx.1 sx.2)| ≤
        C * (n : ℝ) ^ (-γ)

end Papers.arxiv_2603_25914
