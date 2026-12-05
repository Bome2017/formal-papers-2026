module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Exponential
   Separation of Quantum and Classical One-Way Numbers-on-Forehead Communication",
   arXiv:2603.22795, https://arxiv.org/abs/2603.22795. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.NOF.Leaf
public import CslibFrontier.Computability.Communication.NOF.Protocol
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2603_22795.Preliminaries
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifted Hidden Matching, Simplified Protocols, Bipartite Forests, Fano, and Quantum Protocol

This module formalizes:

- Structured perfect matchings `M_i` and the Lifted Hidden Matching search problem `HM * g`
  (`Introduction.tex:46-53`, Definition `dfn: GHM`).
- Simplified protocols `Π*` (`SimplifiedProtocol`) and Claim `symmetric_property`
  (`QCCvsRCC.tex:52-72`), including simplification of both one-way NOF protocols and generalized
  Player-1-once NOF protocols.
- Bipartite spanning forest rank bound (`exists_bipartiteForest_sq_ge`, `QCCvsRCC.tex:176`) and
  exact parity-fiber cardinality (`bipartiteForest_parity_fiber_card`, `QCCvsRCC.tex:191`).
- Generalized Fano's inequality (`generalized_fano`, Lemma `fano` at `QCCvsRCC.tex:183-189`,
  citing Bar-Yossef–Jayram–Kerenidis 2004).
- The `0`-error `O(log n)`-qubit quantum one-way NOF protocol for `HM * g` (`appendix.tex:1-26`)
  using `Cslib.Quantum.POVM`, plus a compiling witness for the `1/√n` vs `1/√n₀` normalization
  typo in `appendix.tex:8,18,21,23`.
-/

public section

namespace Papers.arxiv_2603_22795

open Cslib Cslib.Communication Cslib.Probability Cslib.Quantum Finset
open scoped BigOperators ENNReal ComplexOrder

/-! ### Structured perfect matchings and Lifted Hidden Matching (`Introduction.tex:46-53`) -/

/-- Left vertex `ℓ ∈ {0, ..., m - 1}` embedded into `Fin (2 * m)`. -/
def leftVertex (m : ℕ) (ℓ : Fin m) : Fin (2 * m) :=
  ⟨ℓ.val, by omega⟩

/-- Right vertex `m + r ∈ {m, ..., 2m - 1}` embedded into `Fin (2 * m)`. -/
def rightVertex (m : ℕ) (r : Fin m) : Fin (2 * m) :=
  ⟨m + r.val, by omega⟩

/-- The right-side partner `((i + ℓ) mod m) : Fin m` of left vertex `ℓ` in matching `M_i`
(`Introduction.tex:46`). -/
def matchingRight (m : ℕ) (i ℓ : Fin m) : Fin m :=
  ⟨(i.val + ℓ.val) % m, Nat.mod_lt _ (Fin.pos i)⟩

/-- The edge `(ℓ, m + ((i + ℓ) mod m))` of matching `M_i` (`Introduction.tex:46`). -/
def matchingEdge (m : ℕ) (i ℓ : Fin m) : Fin (2 * m) × Fin (2 * m) :=
  (leftVertex m ℓ, rightVertex m (matchingRight m i ℓ))

/-- The structured perfect matching `M_i := { (ℓ, m + ((i + ℓ) mod m)) : ℓ ∈ [m] }`
(`Introduction.tex:46`). -/
def matching (m : ℕ) (i : Fin m) : Finset (Fin (2 * m) × Fin (2 * m)) :=
  Finset.univ.image (matchingEdge m i)

theorem leftVertex_injective (m : ℕ) : Function.Injective (leftVertex m) := by
  intro a b h
  ext
  simpa [leftVertex] using congrArg Fin.val h

theorem rightVertex_injective (m : ℕ) : Function.Injective (rightVertex m) := by
  intro a b h
  ext
  have := congrArg Fin.val h
  simp only [rightVertex] at this
  omega

theorem leftVertex_ne_rightVertex (m : ℕ) (ℓ r : Fin m) :
    leftVertex m ℓ ≠ rightVertex m r := by
  intro h
  have := congrArg Fin.val h
  simp only [leftVertex, rightVertex] at this
  omega

/-- Distinct matchings `M_{i₁}` and `M_{i₂}` assign distinct right partners to every left vertex
`ℓ`, so the collection `M_0, ..., M_{m-1}` is pairwise edge-disjoint. -/
theorem matchingRight_injective_left (m : ℕ) (ℓ : Fin m) :
    Function.Injective (fun i : Fin m => matchingRight m i ℓ) := by
  intro i₁ i₂ h
  have hmod : (i₁.val + ℓ.val) % m = (i₂.val + ℓ.val) % m := congrArg Fin.val h
  have h1 : i₁.val % m = i₂.val % m := by
    have := congrArg (fun t => (t + (m - ℓ.val)) % m) hmod
    have hlt : ℓ.val ≤ m := le_of_lt ℓ.isLt
    have hsub1 : (i₁.val + ℓ.val + (m - ℓ.val)) % m = (i₁.val + m) % m := by
      congr 1; omega
    have hsub2 : (i₂.val + ℓ.val + (m - ℓ.val)) % m = (i₂.val + m) % m := by
      congr 1; omega
    simp only [Nat.mod_add_mod, hsub1, hsub2, Nat.add_mod_right] at this
    exact this
  ext
  rwa [Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at h1

/-- For each fixed matching `M_i`, the partner map `ℓ ↦ (i + ℓ) mod m` is bijective, so `M_i` is
a perfect matching between `{0, ..., m - 1}` and `{m, ..., 2m - 1}`. -/
theorem matchingRight_bijective (m : ℕ) (i : Fin m) :
    Function.Bijective (matchingRight m i) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro ℓ₁ ℓ₂ h
  have hcomm : ∀ a b : Fin m, matchingRight m a b = matchingRight m b a := fun a b => by
    ext; simp [matchingRight, Nat.add_comm]
  rw [hcomm i ℓ₁, hcomm i ℓ₂] at h
  exact matchingRight_injective_left m i h

/-- The structured matchings `M_0, ..., M_{m-1}` are pairwise edge-disjoint. -/
theorem matching_disjoint (m : ℕ) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    Disjoint (matching m i₁) (matching m i₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [matching, Finset.mem_image] at he₁ he₂
  obtain ⟨ℓ₁, _, rfl⟩ := he₁
  obtain ⟨ℓ₂, _, hEq⟩ := he₂
  have hℓ : ℓ₂ = ℓ₁ := leftVertex_injective m (congrArg Prod.fst hEq)
  subst hℓ
  have hr : matchingRight m i₂ ℓ₂ = matchingRight m i₁ ℓ₂ :=
    rightVertex_injective m (congrArg Prod.snd hEq)
  exact hne (matchingRight_injective_left m ℓ₂ hr).symm

/-- Input type family for `(p + 1)`-party Lifted Hidden Matching (`Introduction.tex:47-53`):
Player `0` has `x₁ ∈ Fin m` on their forehead; players `1, ..., p` each have `x_i ∈ BitString n`. -/
abbrev liftedHMInput (p m n : ℕ) : Fin (p + 1) → Type :=
  Fin.cases (Fin m) (fun _ => BitString n)

/-- Output type `⟨ℓ, r, b⟩ ∈ Fin (2 * m) × Fin (2 * m) × Bool` for Lifted Hidden Matching
(`Introduction.tex:52`). -/
abbrev LiftedHMOutput (m : ℕ) : Type :=
  Fin (2 * m) × Fin (2 * m) × Bool

/-- Construct a full `(p + 1)`-party Lifted Hidden Matching input from Player 1's matching index
`x₀ : Fin m` and the remaining players' bit strings `xTail : Fin p → BitString n`. -/
def mkLiftedHMInput {p m n : ℕ} (x₀ : Fin m) (xTail : Fin p → BitString n) :
    ∀ i, liftedHMInput p m n i :=
  Fin.cases (motive := liftedHMInput p m n) x₀ xTail

/-- Zero-th coordinate of `mkLiftedHMInput x₀ xTail` is `x₀`. -/
theorem mkLiftedHMInput_zero {p m n : ℕ} (x₀ : Fin m) (xTail : Fin p → BitString n) :
    mkLiftedHMInput x₀ xTail 0 = x₀ := by
  rfl

/-- Successor coordinate `i.succ` of `mkLiftedHMInput x₀ xTail` is `xTail i`. -/
theorem mkLiftedHMInput_succ {p m n : ℕ} (x₀ : Fin m) (xTail : Fin p → BitString n) (i : Fin p) :
    mkLiftedHMInput x₀ xTail i.succ = xTail i := by
  rfl

/-- The uniform input distribution on `Fin m × ({0,1}^n)^p` represented as a PMF on
`∀ i, liftedHMInput p m n i`, sampling `x₀ ~ Unif(Fin m)` and `xTail ~ Unif(({0,1}^n)^p)`
independently. -/
noncomputable def uniformLiftedHMInput (p m n : ℕ) (hm : 0 < m) :
    PMF (∀ i, liftedHMInput p m n i) :=
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (PMF.uniformOfFintype (Fin m)).bind fun x₀ =>
    (PMF.uniformOfFintype (Fin p → BitString n)).map fun xTail =>
      mkLiftedHMInput x₀ xTail

/-- Every input `x` has equal probability `(m * 2 ^ (n * p))⁻¹` under `uniformLiftedHMInput`. -/
theorem uniformLiftedHMInput_apply (p m n : ℕ) (hm : 0 < m) (x : ∀ i, liftedHMInput p m n i) :
    uniformLiftedHMInput p m n hm x = ((m * 2 ^ (n * p) : ℕ) : ℝ≥0∞)⁻¹ := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let x₀ : Fin m := x 0
  let xTail : Fin p → BitString n := fun i => x i.succ
  dsimp only [uniformLiftedHMInput]
  rw [PMF.bind_apply, tsum_eq_single x₀]
  · rw [PMF.map_apply, tsum_eq_single xTail]
    · have hcase : mkLiftedHMInput x₀ xTail = x := by
        funext i
        induction i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      have htot : Fintype.card (Fin p → BitString n) = 2 ^ (n * p) := by
        simp [← pow_mul]
      simp only [hcase, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fin, htot,
        Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hm.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
    · intro y hy
      have hne : x ≠ mkLiftedHMInput x₀ y := fun heq => by
        apply hy
        funext i
        have hi : x i.succ = mkLiftedHMInput x₀ y i.succ := congrFun heq i.succ
        rw [mkLiftedHMInput_succ] at hi
        exact hi.symm
      simp [hne]
  · intro x₀' hx₀'
    have hzero : (PMF.map (fun xTail => mkLiftedHMInput x₀' xTail)
        (PMF.uniformOfFintype (Fin p → BitString n))) x = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro y
      have hne : x ≠ mkLiftedHMInput x₀' y := fun heq => by
        have h0 : x 0 = mkLiftedHMInput x₀' y 0 := congrFun heq 0
        rw [mkLiftedHMInput_zero] at h0
        exact hx₀' h0.symm
      simp [hne]
    simp [hzero]

/-- **Definition `dfn: GHM`** (`Introduction.tex:47-53`): the Lifted Hidden Matching search problem
`HM * g` for a gadget `g : ({0,1}^n)^p → {0,1}^{2m}`. A triple `(ℓ, r, b)` is valid on input `x`
iff `(ℓ, r) ∈ M_{x_0}` and `b = g(x_1, ..., x_p)_ℓ ⊕ g(x_1, ..., x_p)_r`. -/
def LiftedHMRel {p m n : ℕ} (g : (Fin p → BitString n) → BitString (2 * m))
    (x : ∀ i, liftedHMInput p m n i) (out : LiftedHMOutput m) : Prop :=
  (out.1, out.2.1) ∈ matching m (x 0) ∧
    out.2.2 = xor (g (fun i : Fin p => x i.succ) out.1) (g (fun i : Fin p => x i.succ) out.2.1)

/-- Convert a valid matching-edge choice `(ℓ, b) : Fin m × Bool` for matching `i : Fin m` into
its full output triple `⟨ℓ, m + ((i + ℓ) mod m), b⟩`. -/
def mkValidOutput (m : ℕ) (i : Fin m) (lb : Fin m × Bool) : LiftedHMOutput m :=
  (leftVertex m lb.1, rightVertex m (matchingRight m i lb.1), lb.2)

/-- Validity of `mkValidOutput m (x 0) (ℓ, b)` reduces to parity correctness on edge `ℓ`. -/
theorem liftedHMRel_mkValidOutput_iff {p m n : ℕ}
    (g : (Fin p → BitString n) → BitString (2 * m))
    (x : ∀ i, liftedHMInput p m n i) (lb : Fin m × Bool) :
    LiftedHMRel g x (mkValidOutput m (x 0) lb) ↔
      lb.2 = xor (g (fun i : Fin p => x i.succ) (leftVertex m lb.1))
        (g (fun i : Fin p => x i.succ) (rightVertex m (matchingRight m (x 0) lb.1))) := by
  simp only [LiftedHMRel, mkValidOutput, matching, Finset.mem_image, Finset.mem_univ, true_and,
    matchingEdge, and_iff_right_iff_imp]
  intro _
  exact ⟨lb.1, rfl⟩

/-- Clamp any candidate output `(ℓ, r, b)` for matching `i` to a guaranteed valid edge `(ℓ', b')`:
if `(ℓ, r) ∈ M_i` this preserves `(ℓ, r, b)` verbatim; otherwise it defaults to `(0, false)`. -/
def clampToMatching {m : ℕ} (hm : 0 < m) (i : Fin m) (out : LiftedHMOutput m) :
    Fin m × Bool :=
  if hlt : out.1.val < m then
    let ℓ : Fin m := ⟨out.1.val, hlt⟩
    if out.2.1 = rightVertex m (matchingRight m i ℓ) then (ℓ, out.2.2)
    else (⟨0, hm⟩, false)
  else (⟨0, hm⟩, false)

/-- Clamping preserves any output that already solves `LiftedHMRel`. -/
theorem liftedHMRel_clampToMatching {p m n : ℕ} (hm : 0 < m)
    (g : (Fin p → BitString n) → BitString (2 * m))
    (x : ∀ i, liftedHMInput p m n i) {out : LiftedHMOutput m}
    (h : LiftedHMRel g x out) :
    LiftedHMRel g x (mkValidOutput m (x 0) (clampToMatching hm (x 0) out)) := by
  rcases h with ⟨hmem, hpar⟩
  dsimp only [matching] at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨ℓ, _, hEdge⟩ := hmem
  have h1 : out.1 = leftVertex m ℓ := (congrArg Prod.fst hEdge).symm
  have h2 : out.2.1 = rightVertex m (matchingRight m (x 0) ℓ) := (congrArg Prod.snd hEdge).symm
  have hlt : out.1.val < m := by rw [h1]; exact ℓ.isLt
  have hℓ : (⟨out.1.val, hlt⟩ : Fin m) = ℓ := Fin.ext (by simp [h1, leftVertex])
  have hclamp : clampToMatching hm (x 0) out = (ℓ, out.2.2) := by
    simp only [clampToMatching, hlt, ↓reduceDIte, hℓ, h2, ↓reduceIte]
  rw [hclamp, liftedHMRel_mkValidOutput_iff, ← h1, ← h2]
  exact hpar

/-! ### Leaf output extraction and Simplified Protocols (`QCCvsRCC.tex:52-72`) -/

/-- Extract the output label stored at leaf `l : Fin q.leafCount` of a `NOF.Protocol`. -/
def protocolLeafOutput {ι : Type*} {X : ι → Type*} {Z : Type*} :
    (q : NOF.Protocol X Z) → Fin q.leafCount → Z
  | .output z, _ => z
  | .speak _ _ q₀ q₁, l =>
      if h : l.val < q₀.leafCount then
        protocolLeafOutput q₀ ⟨l.val, h⟩
      else
        protocolLeafOutput q₁ ⟨l.val - q₀.leafCount, by
          have := l.isLt; simp only [NOF.Protocol.leafCount_speak] at this; omega⟩

/-- Evaluating `protocolLeafOutput` at the leaf reached on input `x` recovers `q.run x`. -/
theorem protocolLeafOutput_leaf {ι : Type*} {X : ι → Type*} {Z : Type*}
    (q : NOF.Protocol X Z) (x : ∀ i, X i) :
    protocolLeafOutput q (q.leaf x) = q.run x := by
  induction q with
  | output z => rfl
  | speak i send q₀ q₁ ih₀ ih₁ =>
      simp only [NOF.Protocol.leaf_speak, NOF.Protocol.run_speak]
      cases h : send (NOF.view i x) with
      | false =>
          simp only [Bool.cond_false, protocolLeafOutput, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
            Fin.eta]
          exact ih₀
      | true =>
          simp only [Bool.cond_true, protocolLeafOutput, Fin.val_natAdd]
          have hnot : ¬ q₀.leafCount + (q₁.leaf x).val < q₀.leafCount := by omega
          simp only [hnot, ↓reduceDIte]
          convert ih₁ using 2
          ext; dsimp only; omega

/-- **Definition (Simplified protocols)** (`QCCvsRCC.tex:52-58`):
a simplified `(p + 1)`-party protocol `P` for `HM * g` whose entire transcript depends solely on
`xTail = (x_2, ..., x_k)` (independent of `x_1`):
- Player `1` sends `msg₁ xTail : BitString c₁`.
- Given `m₁`, Players `2, ..., k` execute a `p`-party NOF protocol `rest m₁` on `xTail` of depth
  at most `c₀` whose leaves output a table `Fin m → Fin m × Bool` of valid edge/parity predictions
  for every possible matching `x_1 ∈ Fin m`. -/
structure SimplifiedProtocol (p m n : ℕ) where
  /-- Communication cost `c₁ = |Π*_1|` of the first player. -/
  c₁ : ℕ
  /-- First player's message depending only on `(x_2, ..., x_k)`. -/
  msg₁ : (Fin p → BitString n) → BitString c₁
  /-- Communication cost bound `c₀` for Players `2, ..., k`. -/
  c₀ : ℕ
  /-- Remaining `p`-party NOF protocol on `(x_2, ..., x_k)` outputting a prediction table over
      all `m` matchings. -/
  rest : BitString c₁ → NOF.Protocol (fun _ : Fin p => BitString n) (Fin m → Fin m × Bool)
  /-- Worst-case communication depth bound `≤ c₀`. -/
  rest_depth_le : ∀ m₁, (rest m₁).depth ≤ c₀

namespace SimplifiedProtocol

variable {p m n : ℕ}

/-- Full transcript type `Σ m₁, Fin (rest m₁).leafCount` of a simplified protocol. -/
abbrev Transcript (P : SimplifiedProtocol p m n) : Type :=
  Σ m₁ : BitString P.c₁, Fin (P.rest m₁).leafCount

/-- Full transcript generated on `xTail = (x_2, ..., x_k)` (strictly independent of `x_1`). -/
def transcript (P : SimplifiedProtocol p m n) (xTail : Fin p → BitString n) : P.Transcript :=
  ⟨P.msg₁ xTail, (P.rest (P.msg₁ xTail)).leaf xTail⟩

/-- Deterministic prediction `(ℓ_M, b_M) : Fin m × Bool` associated with transcript `τ` and
matching `j : Fin m`. -/
def predict (P : SimplifiedProtocol p m n) (τ : P.Transcript) (j : Fin m) : Fin m × Bool :=
  protocolLeafOutput (P.rest τ.1) τ.2 j

/-- Output of the simplified protocol on full input `x = (x_1, x_2, ..., x_k)`: extracts the
`x_1`-th valid edge/parity prediction from the transcript `τ(x_2, ..., x_k)`. -/
def run (P : SimplifiedProtocol p m n) (x : ∀ i, liftedHMInput p m n i) : LiftedHMOutput m :=
  mkValidOutput m (x 0) (P.predict (P.transcript fun i => x i.succ) (x 0))

/-- The transcript depends solely on `(x_2, ..., x_k)` and is independent of `x_1` (Claim
`symmetric_property` item 3, `QCCvsRCC.tex:67`). -/
theorem run_eq_mkValidOutput_predict (P : SimplifiedProtocol p m n)
    (x : ∀ i, liftedHMInput p m n i) :
    P.run x = mkValidOutput m (x 0) ((P.rest (P.msg₁ fun i => x i.succ)).run
      (fun i => x i.succ) (x 0)) := by
  dsimp only [run, predict, transcript]
  exact congrArg (mkValidOutput m (x 0))
    (congrFun (protocolLeafOutput_leaf (P.rest (P.msg₁ fun i => x i.succ))
      (fun i => x i.succ)) (x 0))

/-- Evaluation equation for `SimplifiedProtocol.transcript`. -/
theorem transcript_eq (P : SimplifiedProtocol p m n) (xTail : Fin p → BitString n) :
    P.transcript xTail = ⟨P.msg₁ xTail, (P.rest (P.msg₁ xTail)).leaf xTail⟩ := by
  rfl

/-- Distributional error of a simplified protocol on `HM * g` under the uniform input
distribution `uniformLiftedHMInput`. -/
noncomputable def uniformError (P : SimplifiedProtocol p m n) (hm : 0 < m)
    (g : (Fin p → BitString n) → BitString (2 * m)) : ℝ :=
  PMF.errorProb (fun x (P' : SimplifiedProtocol p m n) => LiftedHMRel g x (P'.run x))
    (uniformLiftedHMInput p m n hm) P

/-- Expand `P.uniformError hm g` as the uniform double expectation over matching `i : Fin m`
and `xTail : Fin p → BitString n` of the parity-error indicator. -/
theorem uniformError_eq_sum_matching (P : SimplifiedProtocol p m n) (hm : 0 < m)
    (g : (Fin p → BitString n) → BitString (2 * m)) :
    P.uniformError hm g =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ xTail : Fin p → BitString n,
        ((PMF.uniformOfFintype (Fin p → BitString n)) xTail).toReal *
          (if (P.predict (P.transcript xTail) i).2 ≠
            xor (g xTail (leftVertex m (P.predict (P.transcript xTail) i).1))
              (g xTail (rightVertex m (matchingRight m i (P.predict (P.transcript xTail) i).1)))
          then (1 : ℝ) else 0) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  dsimp only [uniformError, PMF.errorProb, uniformLiftedHMInput]
  rw [PMF.toOuterMeasure_bind_apply]
  simp only [PMF.toOuterMeasure_map_apply]
  have hfinm (i : Fin m) : ((PMF.uniformOfFintype (Fin m)) i).toReal = (m : ℝ)⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  have hne_top (s : Set (Fin p → BitString n)) :
      (PMF.uniformOfFintype (Fin p → BitString n)).toOuterMeasure s ≠ ⊤ := by
    have hle : (PMF.uniformOfFintype (Fin p → BitString n)).toOuterMeasure s ≤ 1 := by
      calc _ ≤ (PMF.uniformOfFintype (Fin p → BitString n)).toOuterMeasure Set.univ :=
            (PMF.uniformOfFintype _).toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by
            rw [PMF.toOuterMeasure_apply]
            simp only [Set.indicator_univ, PMF.tsum_coe]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [tsum_fintype, ENNReal.toReal_sum fun i _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hne_top _)]
  simp only [ENNReal.toReal_mul, hfinm, ← Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun x _ => by
    rw [Set.indicator_apply]; split_ifs <;> simp]
  refine sum_congr rfl fun xTail _ => ?_
  rw [Set.indicator_apply]
  have hrel : LiftedHMRel g (mkLiftedHMInput i xTail) (P.run (mkLiftedHMInput i xTail)) ↔
      (P.predict (P.transcript xTail) i).2 =
        xor (g xTail (leftVertex m (P.predict (P.transcript xTail) i).1))
          (g xTail (rightVertex m (matchingRight m i (P.predict (P.transcript xTail) i).1))) := by
    have h0 : mkLiftedHMInput i xTail 0 = i := mkLiftedHMInput_zero i xTail
    have hs : (fun j : Fin p => mkLiftedHMInput i xTail j.succ) = xTail := by
      funext j; exact mkLiftedHMInput_succ i xTail j
    have h1 := liftedHMRel_mkValidOutput_iff g (mkLiftedHMInput i xTail)
      (P.predict (P.transcript (fun j => mkLiftedHMInput i xTail j.succ))
        (mkLiftedHMInput i xTail 0))
    change LiftedHMRel g (mkLiftedHMInput i xTail)
      (mkValidOutput m (mkLiftedHMInput i xTail 0)
        (P.predict (P.transcript (fun j => mkLiftedHMInput i xTail j.succ))
          (mkLiftedHMInput i xTail 0))) ↔ _
    rw [h1]
    simp only [h0, hs]
  split_ifs with h1 h2 h3
  · exact (mul_one _).symm
  · exact absurd (hrel.mpr (not_not.mp h2)) h1
  · exact absurd (fun h => h3 (hrel.mp h)) h1
  · simp

end SimplifiedProtocol

/-! ### Encoding `Fin m × Bool` in `Nat.clog 2 (2 * m)` bits and simplifying protocols -/

/-- Binary encoding of `Fin m × Bool` into `Nat.clog 2 (2 * m)` bits. -/
private def encodePair {m : ℕ} (lb : Fin m × Bool) :
    BitString (Nat.clog 2 (2 * m)) := fun t =>
  Nat.testBit (2 * lb.1.val + if lb.2 then 1 else 0) t.val

/-- Decoding a `Nat.clog 2 (2 * m)`-bit string back into `Fin m × Bool`. -/
private def decodePair {m : ℕ} (hm : 0 < m) (bits : BitString (Nat.clog 2 (2 * m))) :
    Fin m × Bool :=
  let val := ∑ t : Fin (Nat.clog 2 (2 * m)), if bits t then 2 ^ t.val else 0
  if hlt : val / 2 < m then
    (⟨val / 2, hlt⟩, val % 2 == 1)
  else
    (⟨0, hm⟩, false)

private theorem sum_testBit_eq {k a : ℕ} (ha : a < 2 ^ k) :
    (∑ t : Fin k, if Nat.testBit a t.val then 2 ^ t.val else 0) = a := by
  induction k generalizing a with
  | zero =>
      simp only [pow_zero] at ha
      simp [show a = 0 by omega]
  | succ k ih =>
      rw [Fin.sum_univ_succ]
      have hdiv : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
      have htail : (∑ t : Fin k, if Nat.testBit a t.succ.val then 2 ^ t.succ.val else 0) =
          2 * ∑ t : Fin k, if Nat.testBit (a / 2) t.val then 2 ^ t.val else 0 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun t _ => ?_
        have htb : Nat.testBit a (t.val + 1) = Nat.testBit (a / 2) t.val := by
          rw [Nat.testBit_succ]
        simp only [Fin.val_succ, htb, pow_succ']
        split_ifs <;> ring
      rw [htail, ih hdiv]
      have h0 : Nat.testBit a 0 = decide (a % 2 = 1) := by
        simp [Nat.testBit_zero]
      simp only [Fin.val_zero, pow_zero, h0]
      by_cases hmod : a % 2 = 1
      · simp [hmod]; omega
      · have hmod0 : a % 2 = 0 := by omega
        simp [hmod]; omega

private theorem decodePair_encodePair {m : ℕ} (hm : 0 < m) (lb : Fin m × Bool) :
    decodePair hm (encodePair lb) = lb := by
  have hlt : 2 * lb.1.val + (if lb.2 then 1 else 0) < 2 ^ Nat.clog 2 (2 * m) := by
    have h1 : 2 * lb.1.val + (if lb.2 then 1 else 0) < 2 * m := by
      split_ifs <;> omega
    exact lt_of_lt_of_le h1 (Nat.le_pow_clog (by norm_num) (2 * m))
  have hsum : (∑ t : Fin (Nat.clog 2 (2 * m)),
      if encodePair lb t then 2 ^ t.val else 0) =
      2 * lb.1.val + (if lb.2 then 1 else 0) :=
    sum_testBit_eq hlt
  dsimp only [decodePair]
  rw [hsum]
  cases hb : lb.2 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hdiv : (2 * lb.1.val) / 2 = lb.1.val := by omega
      have hmod : (2 * lb.1.val) % 2 = 0 := by omega
      simp only [hdiv, hmod, lb.1.isLt, ↓reduceDIte, Fin.eta]
      exact Prod.ext rfl hb.symm
  | true =>
      simp only [↓reduceIte]
      have hdiv : (2 * lb.1.val + 1) / 2 = lb.1.val := by omega
      have hmod : (2 * lb.1.val + 1) % 2 = 1 := by omega
      simp only [hdiv, hmod, lb.1.isLt, ↓reduceDIte, Fin.eta]
      exact Prod.ext rfl hb.symm

/-- Simplify any generalized Player-1-once NOF protocol `π` for `HM * g` into a
`SimplifiedProtocol` `P` (`QCCvsRCC.tex:52-72`):
- Player `1` keeps the exact same message (`P.c₁ = π.firstLen`).
- Players `2, ..., k` simulate `π` sequentially for all `j ∈ Fin m`, with the last player
  publishing its clamped valid prediction in `Nat.clog 2 (2 * m)` bits per `j`, for total depth
  bound `c₀ = m * (π.restCost + Nat.clog 2 (2 * m))`. -/
def simplifyPlayerOneOnce {p m n : ℕ} (hp : 0 < p) (hm : 0 < m)
    (π : PlayerOneOnceNOFProtocol hp (liftedHMInput p m n) (LiftedHMOutput m)) :
    SimplifiedProtocol p m n where
  c₁ := π.firstLen
  msg₁ := fun xTail => π.firstMsg (NOF.view 0 (Fin.cases ⟨0, hm⟩ xTail))
  c₀ := m * (π.restCost + Nat.clog 2 (2 * m))
  rest := fun m₁ =>
    NOF.Protocol.runAll
      (fun j : Fin m =>
        (π.rest m₁ j).bind fun dec =>
          NOF.Protocol.sendBits ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ (Nat.clog 2 (2 * m))
            (fun vLast => encodePair (clampToMatching hm j (dec vLast)))
            (fun bits => NOF.Protocol.output (decodePair hm bits)))
      id
  rest_depth_le := fun m₁ => by
    refine NOF.Protocol.depth_runAll_le fun j => ?_
    refine (NOF.Protocol.depth_bind_le (d := Nat.clog 2 (2 * m)) fun dec => ?_).trans ?_
    · simpa using NOF.Protocol.depth_sendBits_le
        (d := 0) (cont := fun bits => NOF.Protocol.output (decodePair hm bits)) (fun _ => le_rfl)
    · exact Nat.add_le_add_right (π.rest_depth_le m₁ j) _

/-- Claim `symmetric_property` (items 1–3, `QCCvsRCC.tex:62-72`) for `simplifyPlayerOneOnce`:
1. Whenever `π` succeeds on `x`, `P` succeeds on `x` (so its distributional error is `≤` that
   of `π` under any input distribution).
2. `P.c₁ = π.firstLen` and `P.c₀ = m * (π.restCost + Nat.clog 2 (2 * m))`.
3. `P`'s transcript depends only on `(x_2, ..., x_k)`. -/
theorem simplifyPlayerOneOnce_correct {p m n : ℕ} (hp : 0 < p) (hm : 0 < m)
    (g : (Fin p → BitString n) → BitString (2 * m))
    (π : PlayerOneOnceNOFProtocol hp (liftedHMInput p m n) (LiftedHMOutput m))
    (x : ∀ i, liftedHMInput p m n i) (h : LiftedHMRel g x (π.run x)) :
    LiftedHMRel g x ((simplifyPlayerOneOnce hp hm π).run x) := by
  have hview : NOF.view 0 (Fin.cases (⟨0, hm⟩ : Fin m) (fun i : Fin p => x i.succ)) =
      NOF.view 0 x := by
    funext ⟨j, hj⟩
    induction j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ k => rfl
  rw [SimplifiedProtocol.run_eq_mkValidOutput_predict]
  dsimp only [simplifyPlayerOneOnce]
  rw [hview]
  let ps : Fin m → NOF.Protocol (fun _ : Fin p => BitString n) (Fin m × Bool) :=
    fun j =>
      (π.rest (π.firstMsg (NOF.view 0 x)) j).bind fun dec =>
        NOF.Protocol.sendBits ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ (Nat.clog 2 (2 * m))
          (fun vLast => encodePair (clampToMatching hm j (dec vLast)))
          (fun bits => NOF.Protocol.output (decodePair hm bits))
  let x₀ : Fin m := x 0
  let xTail : Fin p → BitString n := fun i => x i.succ
  have hrun := congrFun (NOF.Protocol.run_runAll ps id xTail) x₀
  change LiftedHMRel g x (mkValidOutput m x₀ ((NOF.Protocol.runAll ps id).run xTail x₀))
  rw [hrun]
  let q : NOF.Protocol (fun _ : Fin p => BitString n)
      (NOF.View (fun _ : Fin p => BitString n) ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ →
        LiftedHMOutput m) := π.rest (π.firstMsg (NOF.view 0 x)) (x 0)
  have hinner : (ps x₀).run xTail = clampToMatching hm x₀ (π.run x) := by
    change (q.bind fun dec =>
      NOF.Protocol.sendBits ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ (Nat.clog 2 (2 * m))
        (fun vLast => encodePair (clampToMatching hm x₀ (dec vLast)))
        (fun bits => NOF.Protocol.output (decodePair hm bits))).run xTail =
      clampToMatching hm x₀ (π.run x)
    simp only [NOF.Protocol.run_bind, NOF.Protocol.run_sendBits, NOF.Protocol.run_output,
      decodePair_encodePair]
    rw [PlayerOneOnceNOFProtocol.run_eq]
    rfl
  change LiftedHMRel g x (mkValidOutput m x₀ ((ps x₀).run xTail))
  rw [hinner]
  exact liftedHMRel_clampToMatching hm g x h

/-- Player 1's message length is preserved by `simplifyPlayerOneOnce`. -/
theorem simplifyPlayerOneOnce_c₁ {p m n : ℕ} (hp : 0 < p) (hm : 0 < m)
    (π : PlayerOneOnceNOFProtocol hp (liftedHMInput p m n) (LiftedHMOutput m)) :
    (simplifyPlayerOneOnce hp hm π).c₁ = π.firstLen := by
  rfl

/-- Remaining players' cost under `simplifyPlayerOneOnce` is
`m * (π.restCost + Nat.clog 2 (2 * m))`. -/
theorem simplifyPlayerOneOnce_c₀ {p m n : ℕ} (hp : 0 < p) (hm : 0 < m)
    (π : PlayerOneOnceNOFProtocol hp (liftedHMInput p m n) (LiftedHMOutput m)) :
    (simplifyPlayerOneOnce hp hm π).c₀ = m * (π.restCost + Nat.clog 2 (2 * m)) := by
  rfl

/-- Distributional error does not increase under `simplifyPlayerOneOnce`. -/
theorem simplifyPlayerOneOnce_error_le {p m n : ℕ} (hp : 0 < p) (hm : 0 < m)
    (g : (Fin p → BitString n) → BitString (2 * m))
    (π : PlayerOneOnceNOFProtocol hp (liftedHMInput p m n) (LiftedHMOutput m)) :
    (simplifyPlayerOneOnce hp hm π).uniformError hm g ≤
      (PlayerOneOnceNOFProtocol.randomizedCost hp (liftedHMInput p m n)
        (LiftedHMOutput m)).distributionalError π
        (uniformLiftedHMInput p m n hm) (LiftedHMRel g) := by
  rw [PlayerOneOnceNOFProtocol.distributionalError_eq]
  dsimp only [SimplifiedProtocol.uniformError, PMF.errorProb]
  have hne : (uniformLiftedHMInput p m n hm).toOuterMeasure
      {x | ¬LiftedHMRel g x (π.run x)} ≠ ⊤ := by
    have hle : (uniformLiftedHMInput p m n hm).toOuterMeasure
        {x | ¬LiftedHMRel g x (π.run x)} ≤ 1 := by
      calc _ ≤ (uniformLiftedHMInput p m n hm).toOuterMeasure Set.univ :=
            (uniformLiftedHMInput p m n hm).toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by
            rw [PMF.toOuterMeasure_apply]
            simp [PMF.tsum_coe]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  apply ENNReal.toReal_mono hne
  exact (uniformLiftedHMInput p m n hm).toOuterMeasure.mono
    fun x hx hok => hx (simplifyPlayerOneOnce_correct hp hm g π x hok)

/-- Explicit per-player simplification of a blackboard one-way NOF protocol matching Claim
`symmetric_property` (`QCCvsRCC.tex:52-72`) verbatim: Player 1 sends `msgLen 0` bits and each
player `i ≥ 2` sends `m * msgLen i` bits, for total cost
`|Π_1| + m * ∑_{i ≥ 2} |Π_i|`. -/
theorem oneWay_simplified_cost_identity {p m : ℕ} (hp : 0 < p) (msgLen : Fin p → ℕ) :
    let starLen : Fin p → ℕ := fun i => if i.val = 0 then msgLen i else m * msgLen i
    starLen ⟨0, hp⟩ = msgLen ⟨0, hp⟩ ∧
    (∀ i : Fin p, 1 ≤ i.val → starLen i = m * msgLen i) ∧
    (∑ i : Fin p, starLen i) =
      msgLen ⟨0, hp⟩ + m * ∑ i : Fin p with 1 ≤ i.val, msgLen i := by
  dsimp only
  refine ⟨by simp, fun i hi => by simp [show i.val ≠ 0 by omega], ?_⟩
  have hsplit : (Finset.univ : Finset (Fin p)) =
      insert ⟨0, hp⟩ (Finset.univ.filter fun j : Fin p => 1 ≤ j.val) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Fin.ext_iff, Finset.mem_filter, true_and]
    exact ⟨fun _ => by omega, fun _ => trivial⟩
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert (by simp)]
  simp only [↓reduceIte, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
  simp [show j.val ≠ 0 by omega]

/-! ### Bipartite spanning forests and parity-fiber cardinality (`QCCvsRCC.tex:176,191`) -/

/-- A bipartite edge set `F ⊆ Fin m × Fin m` (edges from left vertices `{0, ..., m - 1}` to right
vertices `{m, ..., 2m - 1}`) is a *bipartite forest* (acyclic) iff it can be constructed from `∅`
by successively adding edges incident to at least one previously untouched vertex. -/
inductive IsBipartiteForest {m : ℕ} : Finset (Fin m × Fin m) → Prop where
  /-- The empty edge set is a forest. -/
  | empty : IsBipartiteForest ∅
  /-- Inserting an edge whose left endpoint does not appear in `F` preserves acyclicity. -/
  | insert_fresh_left {F : Finset (Fin m × Fin m)} {l r : Fin m}
      (hF : IsBipartiteForest F) (hl : ∀ e ∈ F, e.1 ≠ l) :
      IsBipartiteForest (insert (l, r) F)
  /-- Inserting an edge whose right endpoint does not appear in `F` preserves acyclicity. -/
  | insert_fresh_right {F : Finset (Fin m × Fin m)} {l r : Fin m}
      (hF : IsBipartiteForest F) (hr : ∀ e ∈ F, e.2 ≠ r) :
      IsBipartiteForest (insert (l, r) F)

/-- Every bipartite edge set `E ⊆ Fin m × Fin m` contains a spanning forest `F ⊆ E` with
`|E| ≤ |F|^2`, hence `√|E| ≤ |F|` (`QCCvsRCC.tex:176`). -/
theorem exists_bipartiteForest_sq_ge {m : ℕ} (E : Finset (Fin m × Fin m)) :
    ∃ F : Finset (Fin m × Fin m), F ⊆ E ∧ IsBipartiteForest F ∧ E.card ≤ F.card ^ 2 := by
  classical
  let cands : Finset (Finset (Fin m × Fin m)) := E.powerset.filter IsBipartiteForest
  have hcands : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, .empty⟩⟩
  obtain ⟨F, hFcands, hFmax⟩ := Finset.exists_max_image cands Finset.card hcands
  have hFE : F ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hFcands).1
  have hFfor : IsBipartiteForest F := (Finset.mem_filter.mp hFcands).2
  refine ⟨F, hFE, hFfor, ?_⟩
  have hsub : E ⊆ (F.image Prod.fst) ×ˢ (F.image Prod.snd) := by
    intro ⟨l, r⟩ hlr
    rw [Finset.mem_product]
    constructor
    · by_contra hl
      have hl' : ∀ e ∈ F, e.1 ≠ l := fun e he heq => hl (Finset.mem_image.mpr ⟨e, he, heq⟩)
      have hnotmem : (l, r) ∉ F := fun hmem => hl' (l, r) hmem rfl
      have hmem' : insert (l, r) F ∈ cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hlr hFE),
          .insert_fresh_left hFfor hl'⟩
      have hle := hFmax (insert (l, r) F) hmem'
      rw [Finset.card_insert_of_notMem hnotmem] at hle
      omega
    · by_contra hr
      have hr' : ∀ e ∈ F, e.2 ≠ r := fun e he heq => hr (Finset.mem_image.mpr ⟨e, he, heq⟩)
      have hnotmem : (l, r) ∉ F := fun hmem => hr' (l, r) hmem rfl
      have hmem' : insert (l, r) F ∈ cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hlr hFE),
          .insert_fresh_right hFfor hr'⟩
      have hle := hFmax (insert (l, r) F) hmem'
      rw [Finset.card_insert_of_notMem hnotmem] at hle
      omega
  calc E.card ≤ ((F.image Prod.fst) ×ˢ (F.image Prod.snd)).card := Finset.card_le_card hsub
    _ = (F.image Prod.fst).card * (F.image Prod.snd).card := Finset.card_product _ _
    _ ≤ F.card * F.card := Nat.mul_le_mul Finset.card_image_le Finset.card_image_le
    _ = F.card ^ 2 := (sq F.card).symm

/-- A bipartite forest on `Fin m × Fin m` has at most `|L(F)| + |R(F)|` edges. -/
private theorem bipartiteForest_card_le {m : ℕ} {F : Finset (Fin m × Fin m)}
    (hF : IsBipartiteForest F) :
    F.card ≤ (F.image Prod.fst).card + (F.image Prod.snd).card := by
  induction hF with
  | empty => simp
  | @insert_fresh_left F l r hF hl ih =>
      have hnotmem : (l, r) ∉ F := fun h => hl (l, r) h rfl
      have hlnot : l ∉ F.image Prod.fst := by
        intro hmem; obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem; exact hl e he heq
      have h1 : ((insert (l, r) F).image Prod.fst).card = (F.image Prod.fst).card + 1 := by
        rw [Finset.image_insert, Finset.card_insert_of_notMem hlnot]
      have h2 : (F.image Prod.snd).card ≤ ((insert (l, r) F).image Prod.snd).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem hnotmem, h1]
      omega
  | @insert_fresh_right F l r hF hr ih =>
      have hnotmem : (l, r) ∉ F := fun h => hr (l, r) h rfl
      have hrnot : r ∉ F.image Prod.snd := by
        intro hmem; obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem; exact hr e he heq
      have h1 : ((insert (l, r) F).image Prod.snd).card = (F.image Prod.snd).card + 1 := by
        rw [Finset.image_insert, Finset.card_insert_of_notMem hrnot]
      have h2 : (F.image Prod.fst).card ≤ ((insert (l, r) F).image Prod.fst).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem hnotmem, h1]
      omega

/-- Exact cardinality of the parity fiber of a bipartite forest (`QCCvsRCC.tex:191`):
fixing the parities `z_ℓ ⊕ z_{m + r} = u(ℓ, r)` on an acyclic set `F` of edges leaves
exactly `2 ^ (2 * m - |F|)` consistent bitstrings `z ∈ {0, 1}^{2m}`. -/
theorem bipartiteForest_parity_fiber_card {m : ℕ} {F : Finset (Fin m × Fin m)}
    (hF : IsBipartiteForest F) (u : Fin m × Fin m → Bool) :
    (Finset.univ.filter fun z : BitString (2 * m) =>
      ∀ e ∈ F, xor (z (leftVertex m e.1)) (z (rightVertex m e.2)) = u e).card =
      2 ^ (2 * m - F.card) := by
  classical
  induction hF with
  | empty =>
      simp
  | @insert_fresh_left F l r hF hl ih =>
      have hnotmem : (l, r) ∉ F := fun h => hl (l, r) h rfl
      have hcard_le : (insert (l, r) F).card ≤ 2 * m := by
        have h1 := bipartiteForest_card_le (IsBipartiteForest.insert_fresh_left (r := r) hF hl)
        have hL : ((insert (l, r) F).image Prod.fst).card ≤ m := by
          simpa using Finset.card_le_univ ((insert (l, r) F).image Prod.fst)
        have hR : ((insert (l, r) F).image Prod.snd).card ≤ m := by
          simpa using Finset.card_le_univ ((insert (l, r) F).image Prod.snd)
        omega
      rw [Finset.card_insert_of_notMem hnotmem] at hcard_le ⊢
      let S₀ := Finset.univ.filter fun z : BitString (2 * m) =>
        ∀ e ∈ F, xor (z (leftVertex m e.1)) (z (rightVertex m e.2)) = u e
      let S₁ := Finset.univ.filter fun z : BitString (2 * m) =>
        ∀ e ∈ insert (l, r) F, xor (z (leftVertex m e.1)) (z (rightVertex m e.2)) = u e
      let idx := leftVertex m l
      let eBi : S₀ ≃ S₁ × Bool :=
        { toFun := fun ⟨z, hz⟩ =>
            let z' := Function.update z idx (xor (u (l, r)) (z (rightVertex m r)))
            have hz' : z' ∈ S₁ := by
              rw [Finset.mem_filter] at hz ⊢
              refine ⟨Finset.mem_univ _, fun e he => ?_⟩
              rcases Finset.mem_insert.mp he with rfl | heF
              · have hne : rightVertex m r ≠ idx := (leftVertex_ne_rightVertex m l r).symm
                simp only [z', idx, Function.update_self, Function.update_of_ne hne]
                cases u (l, r) <;> cases z (rightVertex m r) <;> rfl
              · have hne1 : leftVertex m e.1 ≠ idx := fun h =>
                  hl e heF (leftVertex_injective m h)
                have hne2 : rightVertex m e.2 ≠ idx := (leftVertex_ne_rightVertex m l e.2).symm
                simp only [z', Function.update_of_ne hne1, Function.update_of_ne hne2]
                exact hz.2 e heF
            (⟨z', hz'⟩, z idx)
          invFun := fun ⟨⟨z', hz'⟩, b⟩ =>
            let z := Function.update z' idx b
            have hz : z ∈ S₀ := by
              rw [Finset.mem_filter] at hz' ⊢
              refine ⟨Finset.mem_univ _, fun e heF => ?_⟩
              have hne1 : leftVertex m e.1 ≠ idx := fun h =>
                hl e heF (leftVertex_injective m h)
              have hne2 : rightVertex m e.2 ≠ idx := (leftVertex_ne_rightVertex m l e.2).symm
              simp only [z, Function.update_of_ne hne1, Function.update_of_ne hne2]
              exact hz'.2 e (Finset.mem_insert_of_mem heF)
            ⟨z, hz⟩
          left_inv := fun ⟨z, _⟩ => by
            ext i
            by_cases hi : i = idx
            · subst hi; simp
            · simp [hi]
          right_inv := fun ⟨⟨z', hz'⟩, b⟩ => by
            ext i
            · by_cases hi : i = idx
              · subst hi
                have hne : rightVertex m r ≠ idx := (leftVertex_ne_rightVertex m l r).symm
                have hpar := (Finset.mem_filter.mp hz').2 (l, r) (Finset.mem_insert_self _ _)
                simp only [Function.update_self, Function.update_of_ne hne]
                rw [← hpar]
                cases z' (leftVertex m l) <;> cases z' (rightVertex m r) <;> rfl
              · simp [hi]
            · simp }
      have hcardEq : S₀.card = S₁.card * 2 := by
        simpa [Fintype.card_coe] using Fintype.card_congr eBi
      have hpow : 2 ^ (2 * m - F.card) = 2 ^ (2 * m - (F.card + 1)) * 2 := by
        have hsub : 2 * m - F.card = (2 * m - (F.card + 1)) + 1 := by omega
        rw [hsub, pow_succ]
      change S₁.card = 2 ^ (2 * m - (F.card + 1))
      have hih : S₀.card = 2 ^ (2 * m - F.card) := ih
      omega
  | @insert_fresh_right F l r hF hr ih =>
      have hnotmem : (l, r) ∉ F := fun h => hr (l, r) h rfl
      have hcard_le : (insert (l, r) F).card ≤ 2 * m := by
        have h1 := bipartiteForest_card_le (IsBipartiteForest.insert_fresh_right (l := l) hF hr)
        have hL : ((insert (l, r) F).image Prod.fst).card ≤ m := by
          simpa using Finset.card_le_univ ((insert (l, r) F).image Prod.fst)
        have hR : ((insert (l, r) F).image Prod.snd).card ≤ m := by
          simpa using Finset.card_le_univ ((insert (l, r) F).image Prod.snd)
        omega
      rw [Finset.card_insert_of_notMem hnotmem] at hcard_le ⊢
      let S₀ := Finset.univ.filter fun z : BitString (2 * m) =>
        ∀ e ∈ F, xor (z (leftVertex m e.1)) (z (rightVertex m e.2)) = u e
      let S₁ := Finset.univ.filter fun z : BitString (2 * m) =>
        ∀ e ∈ insert (l, r) F, xor (z (leftVertex m e.1)) (z (rightVertex m e.2)) = u e
      let idx := rightVertex m r
      let eBi : S₀ ≃ S₁ × Bool :=
        { toFun := fun ⟨z, hz⟩ =>
            let z' := Function.update z idx (xor (z (leftVertex m l)) (u (l, r)))
            have hz' : z' ∈ S₁ := by
              rw [Finset.mem_filter] at hz ⊢
              refine ⟨Finset.mem_univ _, fun e he => ?_⟩
              rcases Finset.mem_insert.mp he with rfl | heF
              · have hne : leftVertex m l ≠ idx := leftVertex_ne_rightVertex m l r
                simp only [z', idx, Function.update_self, Function.update_of_ne hne]
                cases u (l, r) <;> cases z (leftVertex m l) <;> rfl
              · have hne1 : leftVertex m e.1 ≠ idx := leftVertex_ne_rightVertex m e.1 r
                have hne2 : rightVertex m e.2 ≠ idx := fun h =>
                  hr e heF (rightVertex_injective m h)
                simp only [z', Function.update_of_ne hne1, Function.update_of_ne hne2]
                exact hz.2 e heF
            (⟨z', hz'⟩, z idx)
          invFun := fun ⟨⟨z', hz'⟩, b⟩ =>
            let z := Function.update z' idx b
            have hz : z ∈ S₀ := by
              rw [Finset.mem_filter] at hz' ⊢
              refine ⟨Finset.mem_univ _, fun e heF => ?_⟩
              have hne1 : leftVertex m e.1 ≠ idx := leftVertex_ne_rightVertex m e.1 r
              have hne2 : rightVertex m e.2 ≠ idx := fun h =>
                hr e heF (rightVertex_injective m h)
              simp only [z, Function.update_of_ne hne1, Function.update_of_ne hne2]
              exact hz'.2 e (Finset.mem_insert_of_mem heF)
            ⟨z, hz⟩
          left_inv := fun ⟨z, _⟩ => by
            ext i
            by_cases hi : i = idx
            · subst hi; simp
            · simp [hi]
          right_inv := fun ⟨⟨z', hz'⟩, b⟩ => by
            ext i
            · by_cases hi : i = idx
              · subst hi
                have hne : leftVertex m l ≠ idx := leftVertex_ne_rightVertex m l r
                have hpar := (Finset.mem_filter.mp hz').2 (l, r) (Finset.mem_insert_self _ _)
                simp only [Function.update_self, Function.update_of_ne hne]
                rw [← hpar]
                cases z' (leftVertex m l) <;> cases z' (rightVertex m r) <;> rfl
              · simp [hi]
            · simp }
      have hcardEq : S₀.card = S₁.card * 2 := by
        simpa [Fintype.card_coe] using Fintype.card_congr eBi
      have hpow : 2 ^ (2 * m - F.card) = 2 ^ (2 * m - (F.card + 1)) * 2 := by
        have hsub : 2 * m - F.card = (2 * m - (F.card + 1)) + 1 := by omega
        rw [hsub, pow_succ]
      change S₁.card = 2 ^ (2 * m - (F.card + 1))
      have hih : S₀.card = 2 ^ (2 * m - F.card) := ih
      omega

/-! ### Generalized Fano's Inequality (Lemma `fano`, `QCCvsRCC.tex:183-189`) -/

/-- **Lemma `fano`** (`QCCvsRCC.tex:183-189`, citing Bar-Yossef–Jayram–Kerenidis 2004):
if a random variable `W` over `{0, 1}^k` satisfies `𝔼[d_H(W, v)] ≤ ε * k` for some fixed
`v ∈ {0, 1}^k` and `0 ≤ ε ≤ 1 / 2`, then `H(W) ≤ k * H_2(ε)`. -/
theorem generalized_fano {k : ℕ} (W : PMF (BitString k)) (v : BitString k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (hdist : ∑ w : BitString k, (W w).toReal * (hammingDistance w v : ℝ) ≤ ε * k) :
    shannonEntropy W ≤ k * binaryEntropy ε := by
  by_cases hk : k = 0
  · subst hk
    have hsub : W.support.Subsingleton := fun a _ b _ => Subsingleton.elim a b
    simp [PMF.entropy_eq_zero_of_subsingleton_support W hsub]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let p (i : Fin k) : ℝ := ((W.map fun w => decide (w i ≠ v i)) true).toReal
  have hp_mem (i : Fin k) : p i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, PMF.toReal_apply_le_one _ _⟩
  have hcoord (i : Fin k) : shannonEntropy (W.map fun w => w i) = binaryEntropy (p i) := by
    let e : Bool ≃ Bool :=
      { toFun := fun b => decide (b ≠ v i)
        invFun := fun b => xor b (v i)
        left_inv := fun b => by cases b <;> cases v i <;> rfl
        right_inv := fun b => by cases b <;> cases v i <;> rfl }
    have hmap : (W.map fun w => w i).map e = W.map fun w => decide (w i ≠ v i) := by
      rw [PMF.map_comp]; rfl
    have heq : shannonEntropy (W.map fun w => w i) =
        shannonEntropy (W.map fun w => decide (w i ≠ v i)) := by
      change PMF.entropy (W.map fun w => w i) = PMF.entropy (W.map fun w => decide (w i ≠ v i))
      rw [← hmap, PMF.entropy_map_of_injective _ e.injective]
    rw [heq, entropy_bool_eq_binaryEntropy]
  have hsum_p : ∑ i : Fin k, p i = ∑ w : BitString k, (W w).toReal * (hammingDistance w v : ℝ) := by
    have hp_eq (i : Fin k) :
        p i = ∑ w : BitString k, (W w).toReal * (if w i ≠ v i then (1 : ℝ) else 0) := by
      dsimp only [p]
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun w _ => by split_ifs <;> simp [PMF.apply_ne_top W w]]
      refine sum_congr rfl fun w _ => ?_
      by_cases hne : w i ≠ v i <;> simp [hne]
    simp_rw [hp_eq]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [hammingDistance, hammingDist, Finset.sum_boole]
  have hjensen := concaveOn_binaryEntropy.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin k => (k : ℝ)⁻¹) (p := p)
    (fun _ _ => by positivity) (by simp [hkpos.ne']) (fun i _ => hp_mem i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have havg_nonneg : 0 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, p i :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => (hp_mem i).1)
  have havg_le : (k : ℝ)⁻¹ * ∑ i : Fin k, p i ≤ ε := by
    rw [hsum_p, inv_mul_le_iff₀ hkpos, mul_comm]
    exact hdist
  have hmono : binaryEntropy ((k : ℝ)⁻¹ * ∑ i : Fin k, p i) ≤ binaryEntropy ε :=
    monotoneOn_binaryEntropy_Icc_half ⟨havg_nonneg, havg_le.trans hεhalf⟩ ⟨hε0, hεhalf⟩ havg_le
  have hsub := entropy_subadditivity W
  simp_rw [hcoord] at hsub
  have hmul : ∑ i : Fin k, binaryEntropy (p i) ≤ k * binaryEntropy ε := by
    have h1 := hjensen.trans hmono
    rwa [inv_mul_le_iff₀ hkpos] at h1
  exact hsub.trans hmul

/-! ### Quantum One-Way NOF Protocol for `HM * g` (`appendix.tex:1-26`) -/

/-- The pure quantum message state `|ψ_z⟩ = (1 / √(2m)) ∑_{i < 2m} (-1)^{z_i} |i⟩` sent by
Player 1 in the one-way quantum NOF protocol (`appendix.tex:8`, corrected from `1 / √n` to the
unit normalization `1 / √(2m)`). -/
noncomputable def hmQuantumState {m : ℕ} (z : BitString (2 * m)) :
    EuclideanSpace ℂ (Fin (2 * m)) :=
  ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹) •
    ∑ i : Fin (2 * m), (if z i then (-1 : ℂ) else 1) • ket i

/-- Coordinate formula for `hmQuantumState z`. -/
theorem hmQuantumState_apply {m : ℕ} (z : BitString (2 * m)) (i : Fin (2 * m)) :
    (hmQuantumState z).ofLp i =
      ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹) * (if z i then (-1 : ℂ) else 1) := by
  simp only [hmQuantumState, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- For `m > 0`, `hmQuantumState z` is a unit vector (`‖|ψ_z⟩‖ = 1`), representing a pure state
of `⌈log₂(2m)⌉` qubits. -/
theorem norm_hmQuantumState {m : ℕ} (hm : 0 < m) (z : BitString (2 * m)) :
    ‖hmQuantumState z‖ = 1 := by
  have hpos : (0 : ℝ) < 2 * m := by positivity
  have hsq : ‖hmQuantumState z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin (2 * m)) : ‖(hmQuantumState z).ofLp i‖ ^ 2 = (2 * m : ℝ)⁻¹ := by
      rw [hmQuantumState_apply, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hpos.le]
      have hsign : ‖if z i then (-1 : ℂ) else 1‖ = 1 := by cases z i <;> simp
      rw [hsign, one_pow, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (hmQuantumState z)]

/-- Orthonormal basis vector `(1 / √2) (|ℓ⟩ + (-1)^b |m + ((x₁ + ℓ) mod m)⟩)` used by the last
player in the quantum protocol (`appendix.tex:10-14`). -/
noncomputable def hmMatchingBasisVec {m : ℕ} (x₁ ℓ : Fin m) (b : Bool) :
    EuclideanSpace ℂ (Fin (2 * m)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ket (leftVertex m ℓ) +
      (if b then (-1 : ℂ) else 1) • ket (rightVertex m (matchingRight m x₁ ℓ)))

/-- The `2m` measurement states `{ (1/√2)(|ℓ⟩ ± |r⟩) : (ℓ, r) ∈ M_{x₁} }` form an orthonormal
basis of `ℂ^{2m}` (`appendix.tex:10-14`). -/
theorem orthonormal_hmMatchingBasis {m : ℕ} (x₁ : Fin m) :
    Orthonormal ℂ (fun p : Fin m × Bool => hmMatchingBasisVec x₁ p.1 p.2) := by
  have hket_inner (a b : Fin (2 * m)) :
      inner ℂ (ket a) (ket b) = if a = b then (1 : ℂ) else 0 := by
    rw [PiLp.inner_apply]
    simp only [ket_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hinner (p q : Fin m × Bool) :
      inner ℂ (hmMatchingBasisVec x₁ p.1 p.2) (hmMatchingBasisVec x₁ q.1 q.2) =
        if p = q then (1 : ℂ) else 0 := by
    dsimp only [hmMatchingBasisVec]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [hket_inner, leftVertex_ne_rightVertex, (leftVertex_ne_rightVertex m _ _).symm,
      ↓reduceIte, mul_zero, add_zero, zero_add]
    have hcoeff : starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    rw [← mul_assoc, hcoeff]
    by_cases h1 : p.1 = q.1
    · have hL : leftVertex m p.1 = leftVertex m q.1 := by rw [h1]
      have hR : rightVertex m (matchingRight m x₁ p.1) =
          rightVertex m (matchingRight m x₁ q.1) := by rw [h1]
      simp only [hL, hR, ↓reduceIte, mul_one]
      cases hp2 : p.2 <;> cases hq2 : q.2
      · have hpq : p = q := Prod.ext h1 (hp2.trans hq2.symm)
        simp [hpq]; norm_num
      · have hpq : p ≠ q := fun h => by rw [h] at hp2; simp [hq2] at hp2
        simp [hpq]
      · have hpq : p ≠ q := fun h => by rw [h] at hp2; simp [hq2] at hp2
        simp [hpq]
      · have hpq : p = q := Prod.ext h1 (hp2.trans hq2.symm)
        simp [hpq]; norm_num
    · have hL : leftVertex m p.1 ≠ leftVertex m q.1 := fun h => h1 (leftVertex_injective m h)
      have hR : rightVertex m (matchingRight m x₁ p.1) ≠
          rightVertex m (matchingRight m x₁ q.1) := fun h =>
        h1 ((matchingRight_bijective m x₁).1 (rightVertex_injective m h))
      have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      simp [hL, hR, hpq]
  rw [orthonormal_iff_ite]
  exact hinner

/-- Rank-1 outer product `|v⟩⟨v|` is positive semidefinite. -/
private theorem posSemidef_outer {ι : Type*} [Finite ι] (v : ι → ℂ) :
    (Matrix.of fun i j => v i * star (v j)).PosSemidef := by
  let : Fintype ι := Fintype.ofFinite ι
  let A : Matrix Unit ι ℂ := Matrix.of fun _ j => star (v j)
  have heq : Matrix.of (fun i j => v i * star (v j)) = A.conjTranspose * A := by
    ext i j
    simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- Projective `Cslib.Quantum.POVM` corresponding to measuring in the orthonormal basis
`hmMatchingBasisVec x₁` (`appendix.tex:10-14`). -/
noncomputable def hmMatchingPOVM {m : ℕ} (x₁ : Fin m) :
    POVM (Fin m × Bool) (Fin (2 * m)) where
  effect p := Matrix.of fun i j =>
    (hmMatchingBasisVec x₁ p.1 p.2).ofLp i * star ((hmMatchingBasisVec x₁ p.1 p.2).ofLp j)
  posSemidef p := posSemidef_outer (hmMatchingBasisVec x₁ p.1 p.2).ofLp
  sum_effect := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have hpair (ℓ : Fin m) :
        ∑ b : Bool, (hmMatchingBasisVec x₁ ℓ b).ofLp i *
          star ((hmMatchingBasisVec x₁ ℓ b).ofLp j) =
        (if i = leftVertex m ℓ ∧ j = leftVertex m ℓ then (1 : ℂ) else 0) +
        (if i = rightVertex m (matchingRight m x₁ ℓ) ∧ j = rightVertex m (matchingRight m x₁ ℓ)
          then (1 : ℂ) else 0) := by
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← starRingEnd_apply, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; rfl
      set aL : ℂ := (ket (leftVertex m ℓ)).ofLp i
      set bL : ℂ := (ket (leftVertex m ℓ)).ofLp j
      set aR : ℂ := (ket (rightVertex m (matchingRight m x₁ ℓ))).ofLp i
      set bR : ℂ := (ket (rightVertex m (matchingRight m x₁ ℓ))).ofLp j
      have hsumB : ∑ b : Bool, (hmMatchingBasisVec x₁ ℓ b).ofLp i *
          star ((hmMatchingBasisVec x₁ ℓ b).ofLp j) =
          aL * star bL + aR * star bR := by
        simp only [Fintype.sum_bool, hmMatchingBasisVec, WithLp.ofLp_smul, WithLp.ofLp_add,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte, one_mul,
          neg_mul, star_mul, star_add, star_neg, star_one, mul_neg, mul_one]
        change (Real.sqrt 2 : ℂ)⁻¹ * (aL + -aR) *
              ((star bL + -star bR) * star (Real.sqrt 2 : ℂ)⁻¹) +
            (Real.sqrt 2 : ℂ)⁻¹ * (aL + aR) *
              ((star bL + star bR) * star (Real.sqrt 2 : ℂ)⁻¹) =
            aL * star bL + aR * star bR
        calc (Real.sqrt 2 : ℂ)⁻¹ * (aL + -aR) *
                ((star bL + -star bR) * star (Real.sqrt 2 : ℂ)⁻¹) +
              (Real.sqrt 2 : ℂ)⁻¹ * (aL + aR) *
                ((star bL + star bR) * star (Real.sqrt 2 : ℂ)⁻¹)
            = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
                (2 * (aL * star bL + aR * star bR)) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * (aL * star bL + aR * star bR)) := by rw [hsq]
          _ = aL * star bL + aR * star bR := by ring
      rw [hsumB]
      have hL : aL * star bL = if i = leftVertex m ℓ ∧ j = leftVertex m ℓ then (1 : ℂ) else 0 := by
        dsimp only [aL, bL]
        simp only [ket_apply]
        by_cases hi : i = leftVertex m ℓ <;> by_cases hj : j = leftVertex m ℓ <;> simp [hi, hj]
      have hR : aR * star bR =
          if i = rightVertex m (matchingRight m x₁ ℓ) ∧ j = rightVertex m (matchingRight m x₁ ℓ)
          then (1 : ℂ) else 0 := by
        dsimp only [aR, bR]
        simp only [ket_apply]
        by_cases hi : i = rightVertex m (matchingRight m x₁ ℓ) <;>
          by_cases hj : j = rightVertex m (matchingRight m x₁ ℓ) <;> simp [hi, hj]
      rw [hL, hR]
    simp_rw [hpair, Finset.sum_add_distrib]
    by_cases hi : i.val < m
    · let ℓ₀ : Fin m := ⟨i.val, hi⟩
      have hiL : i = leftVertex m ℓ₀ := by ext; rfl
      have hR0 : ∀ ℓ : Fin m, i ≠ rightVertex m (matchingRight m x₁ ℓ) := fun ℓ => by
        rw [hiL]; exact leftVertex_ne_rightVertex m ℓ₀ _
      have hsumR : (∑ ℓ : Fin m,
          if i = rightVertex m (matchingRight m x₁ ℓ) ∧ j = rightVertex m (matchingRight m x₁ ℓ)
          then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun ℓ _ => by simp [hR0 ℓ]
      rw [hsumR, add_zero, Finset.sum_eq_single ℓ₀]
      · by_cases hij : i = j
        · subst hij; simp [hiL]
        · have hjne : j ≠ leftVertex m ℓ₀ := fun h => hij (hiL.trans h.symm)
          simp [hij, hjne]
      · intro ℓ _ hne
        have : i ≠ leftVertex m ℓ := fun h => hne (leftVertex_injective m (h.symm.trans hiL))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h
    · let r₀ : Fin m := ⟨i.val - m, by omega⟩
      obtain ⟨ℓ₀, hℓ₀⟩ := (matchingRight_bijective m x₁).2 r₀
      have hiR : i = rightVertex m (matchingRight m x₁ ℓ₀) := by
        rw [hℓ₀]; ext; simp [rightVertex, r₀]; omega
      have hL0 : ∀ ℓ : Fin m, i ≠ leftVertex m ℓ := fun ℓ => by
        rw [hiR]; exact (leftVertex_ne_rightVertex m ℓ _).symm
      have hsumL : (∑ ℓ : Fin m,
          if i = leftVertex m ℓ ∧ j = leftVertex m ℓ then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun ℓ _ => by simp [hL0 ℓ]
      rw [hsumL, zero_add, Finset.sum_eq_single ℓ₀]
      · by_cases hij : i = j
        · subst hij; simp [hiR]
        · have hjne : j ≠ rightVertex m (matchingRight m x₁ ℓ₀) := fun h => hij (hiR.trans h.symm)
          simp [hij, hjne]
      · intro ℓ _ hne
        have : i ≠ rightVertex m (matchingRight m x₁ ℓ) := fun h =>
          hne ((matchingRight_bijective m x₁).1 (rightVertex_injective m (h.symm.trans hiR)))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h

/-- Exact measurement probability in the quantum one-way NOF protocol (`appendix.tex:16-24`):
measuring `|ψ_z⟩` in the basis `hmMatchingPOVM x₁` returns `(ℓ, b)` with probability `1 / m`
(= `2 / n₀`) if `b = z_ℓ ⊕ z_{m + ((x₁ + ℓ) mod m)}` and `0` otherwise. -/
theorem hmQuantumProtocol_prob_eq {m : ℕ} (hm : 0 < m) (x₁ : Fin m)
    (z : BitString (2 * m)) (ℓ : Fin m) (b : Bool) :
    (hmMatchingPOVM x₁).prob (hmQuantumState z) (ℓ, b) =
      if b = xor (z (leftVertex m ℓ)) (z (rightVertex m (matchingRight m x₁ ℓ)))
      then (m : ℝ)⁻¹ else 0 := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2mpos : (0 : ℝ) < 2 * m := by positivity
  have hC : (((hmMatchingPOVM x₁).prob (hmQuantumState z) (ℓ, b) : ℝ) : ℂ) =
      if b = xor (z (leftVertex m ℓ)) (z (rightVertex m (matchingRight m x₁ ℓ)))
      then ((m : ℝ)⁻¹ : ℂ) else 0 := by
    rw [POVM.ofReal_prob]
    let v := hmMatchingBasisVec x₁ ℓ b
    let ψ := hmQuantumState z
    have hdot : star ψ.ofLp ⬝ᵥ Matrix.mulVec ((hmMatchingPOVM x₁).effect (ℓ, b)) ψ.ofLp =
        (∑ i : Fin (2 * m), star (ψ.ofLp i) * v.ofLp i) *
          (∑ j : Fin (2 * m), star (v.ofLp j) * ψ.ofLp j) := by
      simp only [dotProduct, Matrix.mulVec, hmMatchingPOVM, Matrix.of_apply, v, ψ]
      rw [Finset.sum_mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.star_apply]
      ring
    rw [hdot]
    let lIdx := leftVertex m ℓ
    let rIdx := rightVertex m (matchingRight m x₁ ℓ)
    have hne : lIdx ≠ rIdx := leftVertex_ne_rightVertex m ℓ _
    have hne' : leftVertex m ℓ ≠ rightVertex m (matchingRight m x₁ ℓ) := hne
    have hs1 : ∑ j : Fin (2 * m), star (v.ofLp j) * ψ.ofLp j =
        star (v.ofLp lIdx) * ψ.ofLp lIdx + star (v.ofLp rIdx) * ψ.ofLp rIdx := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lIdx),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ rIdx⟩),
        Finset.sum_eq_zero]
      · ring
      · intro j hj
        have hjr : j ≠ rIdx := (Finset.mem_erase.mp hj).1
        have hjl : j ≠ lIdx := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        cases b <;> simp [v, hmMatchingBasisVec, lIdx, rIdx, hjl, hjr]
    have hs2 : ∑ i : Fin (2 * m), star (ψ.ofLp i) * v.ofLp i =
        star (∑ j : Fin (2 * m), star (v.ofLp j) * ψ.ofLp j) := by
      rw [← starRingEnd_apply, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [starRingEnd_apply, star_mul, star_star, mul_comm]
    rw [hs2, hs1]
    have hvl : v.ofLp lIdx = (Real.sqrt 2 : ℂ)⁻¹ := by
      cases b <;> simp [v, hmMatchingBasisVec, lIdx, hne']
    have hvr : v.ofLp rIdx = (Real.sqrt 2 : ℂ)⁻¹ * (if b then (-1 : ℂ) else 1) := by
      cases b <;> simp [v, hmMatchingBasisVec, rIdx, hne'.symm]
    have hψl : ψ.ofLp lIdx =
        (Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * (if z lIdx then (-1 : ℂ) else 1) :=
      hmQuantumState_apply z lIdx
    have hψr : ψ.ofLp rIdx =
        (Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * (if z rIdx then (-1 : ℂ) else 1) :=
      hmQuantumState_apply z rIdx
    rw [hvl, hvr, hψl, hψr]
    have hsqrt2 : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [← starRingEnd_apply, map_inv₀, Complex.conj_ofReal]
    have hsqrt2m : star ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹) = (Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ := by
      rw [← starRingEnd_apply, map_inv₀, Complex.conj_ofReal]
    set c : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (2 * m : ℝ) : ℂ)⁻¹
    have hmul_sq : c * c = (4 * (m : ℂ))⁻¹ := by
      have h1 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; rfl
      have h2 : (Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ =
          (2 * (m : ℂ))⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2mpos.le]
        push_cast; rfl
      calc c * c
          = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
              ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * (Real.sqrt (2 * m : ℝ) : ℂ)⁻¹) := by
              dsimp only [c]; ring
        _ = (2 : ℂ)⁻¹ * (2 * (m : ℂ))⁻¹ := by rw [h1, h2]
        _ = (4 * (m : ℂ))⁻¹ := by rw [← mul_inv]; congr 1; ring
    have h4c : (4 : ℂ) * (c * c) = ((m : ℝ)⁻¹ : ℂ) := by
      rw [hmul_sq]
      have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      push_cast
      field_simp
    have hsc : star c = c := by
      dsimp only [c]
      rw [star_mul, hsqrt2, hsqrt2m, mul_comm]
    have hfactor (sb s₁ s₂ : ℂ) (hsb : star sb = sb) (hs₁ : star s₁ = s₁) (hs₂ : star s₂ = s₂) :
        star (star (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * s₁) +
          star ((Real.sqrt 2 : ℂ)⁻¹ * sb) * ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * s₂)) *
        (star (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * s₁) +
          star ((Real.sqrt 2 : ℂ)⁻¹ * sb) * ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * s₂)) =
        (c * c) * ((s₁ + sb * s₂) * (s₁ + sb * s₂)) := by
      have hterm : star (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * s₁) +
          star ((Real.sqrt 2 : ℂ)⁻¹ * sb) * ((Real.sqrt (2 * m : ℝ) : ℂ)⁻¹ * s₂) =
          c * (s₁ + sb * s₂) := by
        rw [star_mul, hsqrt2, hsb]
        dsimp only [c]
        ring
      rw [hterm, star_mul, hsc, star_add, hs₁, star_mul, hsb, hs₂]
      ring
    rw [hfactor _ _ _ (by split_ifs <;> simp) (by split_ifs <;> simp) (by split_ifs <;> simp)]
    cases b <;> cases z lIdx <;> cases z rIdx
    all_goals
      simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
        Bool.xor_false, Bool.xor_true, ↓reduceIte]
      first | (rw [← h4c]; ring) | ring
  have hC' : (((hmMatchingPOVM x₁).prob (hmQuantumState z) (ℓ, b) : ℝ) : ℂ) =
      (((if b = xor (z (leftVertex m ℓ)) (z (rightVertex m (matchingRight m x₁ ℓ)))
        then (m : ℝ)⁻¹ else 0) : ℝ) : ℂ) := by
    rw [hC]; split_ifs <;> simp
  exact Complex.ofReal_injective hC'

/-- **Zero-error correctness of the quantum one-way NOF protocol** (`appendix.tex:1-26`):
when Player 1 sends `hmQuantumState (g xTail)` (in `ℂ^{2m}`, i.e. `Nat.clog 2 (2 * m)` qubits)
and the last player measures in `hmMatchingPOVM (x 0)` and outputs `mkValidOutput m (x 0) outcome`,
every outcome in the measurement support satisfies `LiftedHMRel g x` with probability `1`
(`0`-error), and the qubit count `Nat.clog 2 (2 * m)` is at most `Nat.clog 2 n` when `2 * m ≤ n`. -/
theorem hmQuantumProtocol_zero_error {p m n : ℕ} (hm : 0 < m)
    (g : (Fin p → BitString n) → BitString (2 * m)) (x : ∀ i, liftedHMInput p m n i)
    (out : Fin m × Bool)
    (hout : out ∈ ((hmMatchingPOVM (x 0)).measure
      (hmQuantumState (g fun i => x i.succ))
      (norm_hmQuantumState hm _)).support) :
    LiftedHMRel g x (mkValidOutput m (x 0) out) := by
  rw [PMF.mem_support_iff, POVM.measure_apply] at hout
  have hprob_ne : (hmMatchingPOVM (x 0)).prob (hmQuantumState (g fun i => x i.succ)) out ≠ 0 := by
    intro h0
    exact hout (by simp [h0])
  rw [hmQuantumProtocol_prob_eq hm (x 0) (g fun i => x i.succ) out.1 out.2] at hprob_ne
  rw [liftedHMRel_mkValidOutput_iff]
  by_contra hne
  exact hprob_ne (by simp [hne])

/-- Compiling formalization-note witness for `appendix.tex:8,18,21,23`:
the state `(1 / √n) ∑_{i < n₀} (-1)^{z_i} |i⟩` with denominator `√n` instead of `√n₀` has squared
norm `n₀ / n ≠ 1` whenever `n₀ ≠ n` and `n > 0` (e.g., `n₀ = 2, n = 4` gives norm squared `1/2`). -/
theorem witness_appendix_normalization_typo (n₀ n : ℕ) (hn : 0 < n) (hne : n₀ ≠ n)
    (z : BitString n₀) :
    ‖((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
      ∑ i : Fin n₀, (if z i then (-1 : ℂ) else 1) • ket i‖ ^ 2 = (n₀ : ℝ) / (n : ℝ) ∧
    (n₀ : ℝ) / (n : ℝ) ≠ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin n₀) :
        ‖(((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
          ∑ j : Fin n₀, (if z j then (-1 : ℂ) else 1) • ket j).ofLp i‖ ^ 2 = (n : ℝ)⁻¹ := by
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        ket_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      cases z i <;> simp [norm_inv, Real.sq_sqrt hnR.le]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_mul_inv]
  · intro heq
    rw [div_eq_one_iff_eq hnR.ne'] at heq
    exact hne (Nat.cast_injective heq)

end Papers.arxiv_2603_22795

end
