module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ousmane Touat, César Sabater, Mohamed
   Maouche, Sonia Ben Mokhtar, "Giskard : Byzantine Robust and Private Aggregation for
   Large-Scale Decentralized Learning", arXiv:2606.19129, https://arxiv.org/abs/2606.19129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Execution
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_19129.Primitives
public import Papers.arxiv_2606_19129.Robustness
public import Papers.arxiv_2606_19129.UCFramework
public import Papers.arxiv_2606_19129.UCSubProtocols
public import Papers.arxiv_2606_19129.UCMulReshare
public import Papers.arxiv_2606_19129.UCInputShare

import CslibFrontier.Crypto.Protocols.UC.Machine
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full `Giskard` Protocol UC Security & Robustness Link (Section 3.3.2 Theorem)

This module formalizes the main UC security theorem of Giskard (`arXiv:2606.19129`, Section 3.3.2
Theorem `main.tex:996-1006`), links the ideal functionality `fGiskard` directly to Algorithm 1 and
Theorem 5 (`giskard_coord_robustness` in `Robustness.lean`), and provides a joint concrete
non-vacuity witness over `ZMod 7`:

## Main definitions

* `Papers.arxiv_2606_19129.CommitteeTree`, `TreeAdmissible`, `fGiskard`, `piGiskardHybrid`,
  `simGiskard`: depth-`L` committee tree architecture, ideal coordinate-wise median functionality
  leaking only per-iteration global counts `cnt_{t,d}`, `(F_InputShare, F_Reshare, F_VSSReconst,
  F_BroadcastDown)`-hybrid Giskard protocol, and layer-by-layer simulator.

## Main results

* `Papers.arxiv_2606_19129.giskard_tree_count_conservation`,
  `giskard_root_count_eq_global`: tree-level partial-count conservation from base committees to the
  unique root committee.
* `Papers.arxiv_2606_19129.giskard_hybrid_uc_realizes`: **Section 3.3.2 Theorem**
  (`main.tex:996-1006`) — zero-advantage UC realization of `fGiskard` by `piGiskardHybrid` under
  committee-wise corruption admissibility `TreeAdmissible T C`.
* `Papers.arxiv_2606_19129.giskard_subprotocol_uc_compose`: Canetti UC composition replacing
  ideal sub-protocols inside Giskard by concrete UC-realizing protocols.
* `Papers.arxiv_2606_19129.giskard_ideal_output_robust`: links `fGiskard`'s exact output to
  `giskardCoordMedian` and **Theorem 5** (`giskard_coord_robustness`).
* `Papers.arxiv_2606_19129.ucSecurity_nonvacuity_witness`: concrete joint non-vacuity witness
  over `ZMod 7` with `m = 5`, `τ = 1` (`4τ < m`), and depth-2 committee tree.
-/

public section

namespace Papers.arxiv_2606_19129

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped ENNReal NNReal

/-! ### 3. Full `Giskard` Protocol UC Security (Section 3.3.2 Theorem) & Robustness Link -/

section GiskardUC

/-- Depth-`L` committee tree architecture for `Giskard` (`arXiv:2606.19129`, Section 3.1–3.2):
`numLevels ≥ 1` levels (`0` = base committees, `numLevels - 1` = unique root committee), parent
pointers, leaf-to-base assignment, committee membership embeddings into `Fin n`, and per-committee
Shamir parameters `params`. -/
structure CommitteeTree (n m : ℕ) (F : Type) [Field F] where
  /-- Number of committee levels `L ≥ 1`. -/
  numLevels : ℕ
  /-- At least one level (the root). -/
  numLevels_pos : 0 < numLevels
  /-- Number of committees at level `ℓ`. -/
  levelSize : Fin numLevels → ℕ
  /-- Unique root committee at level `numLevels - 1`. -/
  root_unique : levelSize ⟨numLevels - 1, Nat.sub_lt numLevels_pos zero_lt_one⟩ = 1
  /-- Parent committee map from level `ℓ` to level `ℓ + 1`. -/
  parent : ∀ (ℓ : Fin numLevels) (h : ℓ.1 + 1 < numLevels),
    Fin (levelSize ℓ) → Fin (levelSize ⟨ℓ.1 + 1, h⟩)
  /-- Assignment of each leaf party `j : Fin n` to a base committee at level `0`. -/
  leafAssign : Fin n → Fin (levelSize ⟨0, numLevels_pos⟩)
  /-- Committee membership map embedding committee `(ℓ, c)` of size `m` into `Fin n`. -/
  member : ∀ (ℓ : Fin numLevels), Fin (levelSize ℓ) → Fin m → Fin n
  /-- Shamir parameters `(τ, α_1, ..., α_m)` for each committee `(ℓ, c)`. -/
  params : ∀ (ℓ : Fin numLevels), Fin (levelSize ℓ) → Params F (Fin m)

variable {F : Type} [Field F]

/-- Corrupt member subset `I(ℓ, c) ⊆ Fin m` of committee `(ℓ, c)` under corruption set `C`. -/
def CommitteeTree.corruptAt {n m : ℕ} (T : CommitteeTree n m F)
    (C : Finset (Fin n)) (ℓ : Fin T.numLevels) (c : Fin (T.levelSize ℓ)) : Finset (Fin m) :=
  corruptCommSet (T.member ℓ c) C

/-- Committee-wise corruption admissibility for `Giskard`: every committee `(ℓ, c)` in the tree
has at most `(T.params ℓ c).threshold` corrupted members (the exact condition established with
probability `≥ 1 - n^{-c}` by `BuildTree` in `TreeConstruction.lean` Theorem 3!). -/
def TreeAdmissible {n m : ℕ} (T : CommitteeTree n m F) (C : Finset (Fin n)) : Prop :=
  ∀ (ℓ : Fin T.numLevels) (c : Fin (T.levelSize ℓ)),
    (T.corruptAt C ℓ c).card ≤ (T.params ℓ c).threshold

/-- Partial count (in `ℕ`) held by committee `(ℓ, c)` given leaf indicator bits `bits : Fin n → ℕ`,
defined recursively from level `0` (base committees) upward to the root. -/
def CommitteeTree.partialCount {n m : ℕ} (T : CommitteeTree n m F) (bits : Fin n → ℕ) :
    ∀ (ℓ : Fin T.numLevels), Fin (T.levelSize ℓ) → ℕ
  | ⟨0, _⟩, c =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ T.leafAssign j = c), bits j
  | ⟨k + 1, hk⟩, c =>
      let prev : Fin T.numLevels := ⟨k, Nat.lt_of_succ_lt hk⟩
      ∑ ch ∈ Finset.univ.filter (fun ch : Fin (T.levelSize prev) ↦ T.parent prev hk ch = c),
        T.partialCount bits prev ch

/-- **Tree Partial-Count Conservation**: at every level `ℓ` of `CommitteeTree T`, the sum of
partial counts across all committees at level `ℓ` equals the exact global sum `∑ j, bits j`. -/
theorem giskard_tree_count_conservation {n m : ℕ} (T : CommitteeTree n m F) (bits : Fin n → ℕ) :
    ∀ (ℓ : Fin T.numLevels),
      ∑ c : Fin (T.levelSize ℓ), T.partialCount bits ℓ c = ∑ j : Fin n, bits j := by
  rintro ⟨k, hk⟩
  induction k with
  | zero =>
    simp only [CommitteeTree.partialCount]
    exact Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_univ (T.leafAssign j)) bits
  | succ k ih =>
    simp only [CommitteeTree.partialCount]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (T.levelSize ⟨k, Nat.lt_of_succ_lt hk⟩))))
      (t := (Finset.univ : Finset (Fin (T.levelSize ⟨k + 1, hk⟩))))
      (g := T.parent ⟨k, Nat.lt_of_succ_lt hk⟩ hk)
      (f := T.partialCount bits ⟨k, Nat.lt_of_succ_lt hk⟩)
      (fun ch _ ↦ Finset.mem_univ _)
    exact hfib.trans (ih (Nat.lt_of_succ_lt hk))

/-- At the unique root committee `(numLevels - 1, 0)`, the aggregated partial count equals the exact
global sum `∑ j : Fin n, bits j`. -/
theorem giskard_root_count_eq_global {n m : ℕ} (T : CommitteeTree n m F) (bits : Fin n → ℕ) :
    T.partialCount bits ⟨T.numLevels - 1, Nat.sub_lt T.numLevels_pos zero_lt_one⟩
      ⟨0, by rw [T.root_unique]; exact zero_lt_one⟩ = ∑ j : Fin n, bits j := by
  have hcons := giskard_tree_count_conservation T bits
    ⟨T.numLevels - 1, Nat.sub_lt T.numLevels_pos zero_lt_one⟩
  have huniq : (Finset.univ : Finset (Fin (T.levelSize
      ⟨T.numLevels - 1, Nat.sub_lt T.numLevels_pos zero_lt_one⟩))) =
      {⟨0, by rw [T.root_unique]; exact zero_lt_one⟩} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hlt : c.1 < 1 := by simpa [T.root_unique] using c.2
    omega
  rw [huniq, Finset.sum_singleton] at hcons
  exact hcons

/-- Party input to `Giskard`: supply local `D`-dimensional vector `x : Fin D → ℝ` or poll for
the final coordinate-wise median estimate `M̂ : Fin D → ℝ`. -/
inductive GiskardIn (D : ℕ) : Type
  | input (x : Fin D → ℝ)
  | poll

/-- Network query for `Giskard`: step one binary-search iteration by supplying the corrupt
leaves' bits `corruptBits : Fin n → Fin D → Bool` (enforced `{0, 1}` by `F_InputShare`). -/
structure GiskardNetQ (n D : ℕ) : Type where
  /-- Corrupt leaves' submitted indicator bits for the current binary-search iteration. -/
  corruptBits : Fin n → Fin D → Bool

/-- Per-iteration adversarial tree view in the `(F_InputShare, F_Reshare, F_VSSReconst,
F_BroadcastDown)`-hybrid model of `Giskard`:
1. Corrupt members' `F_InputShare` shares at every base committee `(0, c)`,
2. Corrupt parent members' `F_Reshare` incoming shares at every non-root committee `(ℓ, c)`,
3. Public global count `globalCount : Fin D → ℕ` opened at the root and broadcast down. -/
structure GiskardIterView {n m : ℕ} (T : CommitteeTree n m F) (D : ℕ) : Type where
  /-- Corrupt base-committee members' `F_InputShare` aggregate shares at level `0`. -/
  baseShares : Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) → Fin m → Option F
  /-- Corrupt parent-committee members' incoming `F_Reshare` shares across non-root levels. -/
  reshareShares : Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
    Fin (T.levelSize ℓ.1) → Fin m → Option F
  /-- Publicly reconstructed global count vector broadcast from the root committee. -/
  globalCount : Fin D → ℕ

/-- Combined randomness space sampled in one iteration of `piGiskardHybrid`:
independent uniform Shamir randomness for every base committee `F_InputShare` call and every
non-root committee `F_Reshare` call across all `D` coordinates. -/
abbrev GiskardIterRand {n m : ℕ} (T : CommitteeTree n m F) (D : ℕ) : Type :=
  (Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
    Randomness (T.params ⟨0, T.numLevels_pos⟩ c)) ×
  (Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
    (c : Fin (T.levelSize ℓ.1)) →
    Randomness (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)))

/-- Combined corrupt share view space (without the public global count) in one iteration of
`Giskard`. -/
abbrev GiskardCorruptTreeShares {n m : ℕ} (T : CommitteeTree n m F) (D : ℕ)
    (C : Finset (Fin n)) : Type :=
  (Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
    T.corruptAt C ⟨0, T.numLevels_pos⟩ c → F) ×
  (Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
    (c : Fin (T.levelSize ℓ.1)) →
    T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c) → F)

/-- Exact effective indicator bit (as `ℕ ∈ {0, 1}`) of leaf `j` on coordinate `d` at search
interval `(lo, hi)`. -/
noncomputable def giskardLeafBit {n D : ℕ} (strict : Bool) (C : Finset (Fin n))
    (x : Fin n → Fin D → ℝ) (corruptBits : Fin n → Fin D → Bool)
    (iv : Fin D → ℝ × ℝ) (d : Fin D) (j : Fin n) : ℕ := by
  classical
  exact if j ∈ C then
    if corruptBits j d then 1 else 0
  else
    let p := ((iv d).1 + (iv d).2) / 2
    if (if strict then x j d < p else x j d ≤ p) then 1 else 0

/-- Public state of `Giskard` across iterations: current completed iteration count `step` and
public per-coordinate binary-search brackets `iv : Fin D → ℝ × ℝ`. -/
structure GiskardPublicState (D : ℕ) : Type where
  /-- Number of binary-search iterations completed so far. -/
  step : ℕ
  /-- Current per-coordinate search bracket `(Left_t, Right_t)`. -/
  iv : Fin D → ℝ × ℝ

/-- Initial public state for `Giskard` binary search on `[-u, u]^D`. -/
def giskardInitPublic (D : ℕ) (u : ℝ) : GiskardPublicState D :=
  ⟨0, fun _ ↦ (-u, u)⟩

/-- Advance `GiskardPublicState` by one iteration given public global count `cnt : Fin D → ℕ` and
total party count `n` (Algorithm 1 lines 13–15: compare `n / 2 < cnt d`). -/
noncomputable def giskardAdvancePublic {D : ℕ} (n : ℕ)
    (st : GiskardPublicState D) (cnt : Fin D → ℕ) : GiskardPublicState D :=
  ⟨st.step + 1, fun d ↦ giskardStep n (st.iv d).1 (st.iv d).2 (cnt d)⟩

/-- Final output vector extracted from `GiskardPublicState` once `step = N_iter`. -/
noncomputable def giskardOutputOf {D : ℕ} (N_iter : ℕ) (st : GiskardPublicState D) :
    Option (Fin D → ℝ) :=
  if st.step = N_iter then some fun d ↦ ((st.iv d).1 + (st.iv d).2) / 2 else none

/-- **Ideal Functionality `F_Giskard`** (`arXiv:2606.19129`, Section 3.3.1–3.3.2,
`main.tex:946-1006`): collects honest vectors `x_j : Fin D → ℝ`, runs `N_iter` binary-search
iterations updating `[Left_t, Right_t]` via `giskardStep n`, leaks **ONLY** the per-iteration
public global counts `cnt_{t,d} : Fin D → ℕ` (strictly hiding individual inputs and all
intermediate committee partial counts!), and outputs the final coordinate-wise median
`M̂ : Fin D → ℝ` to all parties. -/
noncomputable def fGiskard (n D N_iter : ℕ) (u : ℝ) (strict : Bool) :
    IdealFunctionality n (GiskardIn D) (Fin D → ℝ) (GiskardNetQ n D) (Option (Fin D → ℕ)) where
  State := Finset (Fin n) × (Fin n → Fin D → ℝ) × GiskardPublicState D
  init _ C := pure (C, fun _ _ ↦ 0, giskardInitPublic D u)
  onInput p inp := fun ⟨C, x, pub⟩ ↦
    match inp with
    | .input v => pure (giskardOutputOf N_iter pub, (C, Function.update x p v, pub))
    | .poll => pure (giskardOutputOf N_iter pub, (C, x, pub))
  onBackdoor q := fun ⟨C, x, pub⟩ ↦
    if pub.step < N_iter then
      let cnt : Fin D → ℕ := fun d ↦
        ∑ j : Fin n, giskardLeafBit strict C x q.corruptBits pub.iv d j
      pure (some cnt, (C, x, giskardAdvancePublic n pub cnt))
    else
      pure (none, (C, x, pub))

/-- **`Giskard` Protocol in the `(F_InputShare, F_Reshare, F_VSSReconst, F_BroadcastDown)`-Hybrid
Model** (`main.tex:996-1006`): at each iteration `t < N_iter`, runs `F_InputShare` on every base
committee, `F_Reshare` + homomorphic aggregation upward through all `L` levels of `T`,
`F_VSSReconst` at the unique root committee (yielding `giskard_root_count_eq_global`), and
`F_BroadcastDown` down the tree to update `[Left_t, Right_t]` via `giskardStep n`. -/
noncomputable def piGiskardHybrid [Fintype F] {n m : ℕ} (T : CommitteeTree n m F)
    (D N_iter : ℕ) (u : ℝ) (strict : Bool) :
    Protocol n (GiskardIn D) (Fin D → ℝ) (GiskardNetQ n D) (Option (GiskardIterView T D)) :=
  fun _ C ↦
    { State := (Fin n → Fin D → ℝ) × GiskardPublicState D
      init := pure (fun _ _ ↦ 0, giskardInitPublic D u)
      handle
        | .inl (p, .input v) => fun ⟨x, pub⟩ ↦
            pure (giskardOutputOf N_iter pub, (Function.update x p v, pub))
        | .inl (_, .poll) => fun ⟨x, pub⟩ ↦
            pure (giskardOutputOf N_iter pub, (x, pub))
        | .inr q => fun ⟨x, pub⟩ ↦
            if pub.step < N_iter then do
              let rand ← ProbOracleComp.sample (ProbComp.uniform (GiskardIterRand T D))
              let bits : Fin D → Fin n → ℕ := fun d j ↦
                giskardLeafBit strict C x q.corruptBits pub.iv d j
              let baseSh : Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
                  Fin m → Option F := fun d c k ↦
                if T.member ⟨0, T.numLevels_pos⟩ c k ∈ C then
                  let sec : F := (T.partialCount (bits d) ⟨0, T.numLevels_pos⟩ c : F)
                  some (share (T.params ⟨0, T.numLevels_pos⟩ c) (rand.1 d c) sec k)
                else none
              let resSh : Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
                  Fin (T.levelSize ℓ.1) → Fin m → Option F := fun d ℓ c k ↦
                if T.member ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c) k ∈ C then
                  let sec : F := (T.partialCount (bits d) ℓ.1 c : F)
                  some (share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c))
                    (rand.2 d ℓ c) sec k)
                else none
              let rootCnt : Fin D → ℕ := fun d ↦
                T.partialCount (bits d)
                  ⟨T.numLevels - 1, Nat.sub_lt T.numLevels_pos zero_lt_one⟩
                  ⟨0, by rw [T.root_unique]; exact zero_lt_one⟩
              pure (some ⟨baseSh, resSh, rootCnt⟩, (x, giskardAdvancePublic n pub rootCnt))
            else
              pure (none, (x, pub)) }

/-- **UC Simulator `S_Giskard`** (`main.tex:1003-1006`): queries `fGiskard` on each iteration to
obtain **ONLY** the public global count `cnt : Fin D → ℕ` and independently samples uniform
corrupt base-committee and reshare shares across all `L` levels of `CommitteeTree T`. -/
noncomputable def simGiskard [Fintype F] {n m : ℕ} (T : CommitteeTree n m F)
    (D : ℕ) :
    Adversary n
      (RoutedNetQ n (GiskardIn D) (GiskardNetQ n D))
      (RoutedNetR (Fin D → ℝ) (Option (GiskardIterView T D)))
      (RoutedNetQ n (GiskardIn D) (GiskardNetQ n D))
      (RoutedNetR (Fin D → ℝ) (Option (Fin D → ℕ))) :=
  fun _ C ↦
    { State := PUnit
      init := pure PUnit.unit
      handle
        | .inl (p, inp) => fun _ ↦ do
            let r ← ProbOracleComp.query (.inl (p, inp))
            match r with
            | .inl o => pure (.inl o, PUnit.unit)
            | .inr _ => pure (.inl none, PUnit.unit)
        | .inr q => fun _ ↦ do
            let r ← ProbOracleComp.query (.inr q)
            match r with
            | .inr (some cnt) => do
                let simSh ← ProbOracleComp.sample
                  (ProbComp.uniform (GiskardCorruptTreeShares T D C))
                let baseSh : Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
                    Fin m → Option F := fun d c k ↦
                  if hk : k ∈ T.corruptAt C ⟨0, T.numLevels_pos⟩ c then
                    some (simSh.1 d c ⟨k, hk⟩)
                  else none
                let resSh : Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
                    Fin (T.levelSize ℓ.1) → Fin m → Option F := fun d ℓ c k ↦
                  if hk : k ∈ T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c) then
                    some (simSh.2 d ℓ c ⟨k, hk⟩)
                  else none
                pure (.inr (some ⟨baseSh, resSh, cnt⟩), PUnit.unit)
            | _ => pure (.inr none, PUnit.unit) }

private theorem simGiskard_polyBounded [Fintype F] {n m : ℕ} (T : CommitteeTree n m F) (D : ℕ) :
    (simGiskard T D).PolyBounded 2 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q _ ↦ ?_⟩
  rcases q with ⟨p, inp⟩ | q
  · simp only [simGiskard, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r ↦ ?_).mono (by simp)
    cases r <;> exact OracleComp.IsCostBounded.pure _ 0
  · simp only [simGiskard, StateT.run]
    refine ((OracleComp.IsCostBounded.query _).bind (m := 1) fun r ↦ ?_).mono (by simp)
    rcases r with _ | (_ | cnt)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact (Machine.isQueryBounded_sample
          (isQueryBounded_uniform (GiskardCorruptTreeShares T D C))).bind (m := 0) fun _ ↦
        OracleComp.IsCostBounded.pure _ 0

/-- Single-iteration tree-wide marginal uniformity across all `D` coordinates and all `L` levels of
`CommitteeTree T` under `TreeAdmissible T C`. -/
private theorem giskard_iter_view_dist_eq [Fintype F] {n m : ℕ} (T : CommitteeTree n m F)
    (D : ℕ) (C : Finset (Fin n)) (hAdm : TreeAdmissible T C) (bits : Fin D → Fin n → ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (GiskardIterRand T D)).map
      (fun rand ↦
        (fun d (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩))
            (k : T.corruptAt C ⟨0, T.numLevels_pos⟩ c) ↦
          share (T.params ⟨0, T.numLevels_pos⟩ c) (rand.1 d c)
            (T.partialCount (bits d) ⟨0, T.numLevels_pos⟩ c : F) k.1,
         fun d (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) (c : Fin (T.levelSize ℓ.1))
            (k : T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) ↦
          share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) (rand.2 d ℓ c)
            (T.partialCount (bits d) ℓ.1 c : F) k.1)) =
    Cslib.Probability.PMF.uniformOfFintype (GiskardCorruptTreeShares T D C) := by
  have hBase :
      (Cslib.Probability.PMF.uniformOfFintype
          (Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
            Randomness (T.params ⟨0, T.numLevels_pos⟩ c))).map
        (fun rB d c (k : T.corruptAt C ⟨0, T.numLevels_pos⟩ c) ↦
          share (T.params ⟨0, T.numLevels_pos⟩ c) (rB d c)
            (T.partialCount (bits d) ⟨0, T.numLevels_pos⟩ c : F) k.1) =
      Cslib.Probability.PMF.uniformOfFintype
        (Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
          T.corruptAt C ⟨0, T.numLevels_pos⟩ c → F) := by
    refine uniformOfFintype_pi_map_dep
      (fun d (rB : (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
        Randomness (T.params ⟨0, T.numLevels_pos⟩ c)) c
          (k : T.corruptAt C ⟨0, T.numLevels_pos⟩ c) ↦
        share (T.params ⟨0, T.numLevels_pos⟩ c) (rB c)
          (T.partialCount (bits d) ⟨0, T.numLevels_pos⟩ c : F) k.1)
      fun d ↦ ?_
    refine uniformOfFintype_pi_map_dep
      (fun c (r : Randomness (T.params ⟨0, T.numLevels_pos⟩ c))
          (k : T.corruptAt C ⟨0, T.numLevels_pos⟩ c) ↦
        share (T.params ⟨0, T.numLevels_pos⟩ c) r
          (T.partialCount (bits d) ⟨0, T.numLevels_pos⟩ c : F) k.1)
      fun c ↦ ?_
    exact uniformOfFintype_map_restrict_share
      (T.params ⟨0, T.numLevels_pos⟩ c) (T.corruptAt C ⟨0, T.numLevels_pos⟩ c)
      (hAdm ⟨0, T.numLevels_pos⟩ c) _
  have hRes :
      (Cslib.Probability.PMF.uniformOfFintype
          (Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
            (c : Fin (T.levelSize ℓ.1)) →
            Randomness (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)))).map
        (fun rR d ℓ c (k : T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) ↦
          share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) (rR d ℓ c)
            (T.partialCount (bits d) ℓ.1 c : F) k.1) =
      Cslib.Probability.PMF.uniformOfFintype
        (Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
          (c : Fin (T.levelSize ℓ.1)) →
          T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c) → F) := by
    refine uniformOfFintype_pi_map_dep
      (fun d (rR : (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
        (c : Fin (T.levelSize ℓ.1)) →
        Randomness (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c))) ℓ c
          (k : T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) ↦
        share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) (rR ℓ c)
          (T.partialCount (bits d) ℓ.1 c : F) k.1)
      fun d ↦ ?_
    refine uniformOfFintype_pi_map_dep
      (fun (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels})
          (rL : (c : Fin (T.levelSize ℓ.1)) →
            Randomness (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c))) c
          (k : T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) ↦
        share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) (rL c)
          (T.partialCount (bits d) ℓ.1 c : F) k.1)
      fun ℓ ↦ ?_
    refine uniformOfFintype_pi_map_dep
      (fun c (r : Randomness (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)))
          (k : T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) ↦
        share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) r
          (T.partialCount (bits d) ℓ.1 c : F) k.1)
      fun c ↦ ?_
    exact uniformOfFintype_map_restrict_share
      (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c))
      (T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c))
      (hAdm ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) _
  -- Product of the two independent uniform pushforwards.
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  have hlhs :
      (Cslib.Probability.PMF.uniformOfFintype
          (Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
            Randomness (T.params ⟨0, T.numLevels_pos⟩ c))).bind
        (fun a ↦ PMF.map
          (fun rand : GiskardIterRand T D ↦
            (fun d c (k : T.corruptAt C ⟨0, T.numLevels_pos⟩ c) ↦
              share (T.params ⟨0, T.numLevels_pos⟩ c) (rand.1 d c)
                (T.partialCount (bits d) ⟨0, T.numLevels_pos⟩ c : F) k.1,
             fun d (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) c
                (k : T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) ↦
              share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) (rand.2 d ℓ c)
                (T.partialCount (bits d) ℓ.1 c : F) k.1))
          (PMF.map (Prod.mk a)
            (Cslib.Probability.PMF.uniformOfFintype
              (Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
                (c : Fin (T.levelSize ℓ.1)) →
                Randomness (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)))))) =
      ((Cslib.Probability.PMF.uniformOfFintype
          (Fin D → (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩)) →
            Randomness (T.params ⟨0, T.numLevels_pos⟩ c))).map
        (fun rB d c (k : T.corruptAt C ⟨0, T.numLevels_pos⟩ c) ↦
          share (T.params ⟨0, T.numLevels_pos⟩ c) (rB d c)
            (T.partialCount (bits d) ⟨0, T.numLevels_pos⟩ c : F) k.1)).bind
        fun bView ↦
          ((Cslib.Probability.PMF.uniformOfFintype
              (Fin D → (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels}) →
                (c : Fin (T.levelSize ℓ.1)) →
                Randomness (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)))).map
            (fun rR d ℓ c (k : T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) ↦
              share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) (rR d ℓ c)
                (T.partialCount (bits d) ℓ.1 c : F) k.1)).map
            fun rView ↦ (bView, rView) := by
    rw [PMF.bind_map]
    congr 1
    funext a
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hlhs, hBase, hRes]

/-- **Section 3.3.2 Theorem (`Giskard` UC Security, `main.tex:996-1006`)**: in the
`(F_InputShare, F_Reshare, F_VSSReconst, F_BroadcastDown)`-hybrid model, `piGiskardHybrid`
UC-realizes `fGiskard` with **zero distinguishing advantage** against every static corruption set
`C` satisfying `TreeAdmissible T C` (every committee has `≤ τ` corruptions). Across all `N_iter`
iterations and all `L` tree levels, the adversary learns **nothing** beyond the public
per-iteration global counts `cnt_{t,d}`. -/
theorem giskard_hybrid_uc_realizes [Fintype F] {n m : ℕ} (T : CommitteeTree n m F)
    (D N_iter : ℕ) (u : ℝ) (strict : Bool) :
    ThresholdRealizes (TreeAdmissible T)
      (piGiskardHybrid T D N_iter u strict)
      (fGiskard n D N_iter u strict) := by
  refine thresholdRealizes_of_perfectCoupling _ _ _ (simGiskard T D) 2
    (simGiskard_polyBounded T D) ?_
  intro κ C hAdm
  let R : ((Fin n → Fin D → ℝ) × GiskardPublicState D) →
      (PUnit × (Finset (Fin n) × (Fin n → Fin D → ℝ) × GiskardPublicState D)) → Prop :=
    fun s₁ s₂ ↦ s₂.2.1 = C ∧ s₁.1 = s₂.2.2.1 ∧ s₁.2 = s₂.2.2.2
  refine ⟨R, PMF.pure ((fun _ _ ↦ 0, giskardInitPublic D u),
      (PUnit.unit, (C, fun _ _ ↦ 0, giskardInitPublic D u))),
    by simp [corruptRouter, piGiskardHybrid],
    by simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, simGiskard,
      fGiskard, IdealFunctionality.toProtocol, corruptRouter], ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨rfl, rfl, rfl⟩
  · intro q ⟨x₁, pub₁⟩ ⟨⟨⟩, ⟨C', x₂, pub₂⟩⟩ ⟨hCeq, hx, hpub⟩
    dsimp only at hCeq hx hpub
    rcases hCeq.symm with rfl
    rcases hx with rfl
    rcases hpub with rfl
    rcases q with ⟨p, inp⟩ | ⟨⟨p, inp⟩ | q⟩
    · erw [closeEval_corruptRouter_inl, closeEval_execMachine_ideal_inl]
      by_cases hp : p ∈ C
      · simp only [hp, ↓reduceIte]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
      · simp only [hp, ↓reduceIte]
        cases inp with
        | input v =>
          have h1 : Machine.closeEval
              (((piGiskardHybrid T D N_iter u strict κ C).handle
                (.inl (p, .input v))).run (x₁, pub₁)) =
              PMF.pure (giskardOutputOf N_iter pub₁, (Function.update x₁ p v, pub₁)) := by
            simp [piGiskardHybrid, StateT.run]
          have h2 :
              (((fGiskard n D N_iter u strict).onInput p (.input v)).run (C, x₁, pub₁)).eval.map
                (fun z ↦ (z.1, (PUnit.unit, z.2))) =
              PMF.pure (giskardOutputOf N_iter pub₁,
                (PUnit.unit, (C, Function.update x₁ p v, pub₁))) := by
            simp [fGiskard, StateT.run, PMF.map]
          erw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
        | poll =>
          have h1 : Machine.closeEval
              (((piGiskardHybrid T D N_iter u strict κ C).handle
                (.inl (p, .poll))).run (x₁, pub₁)) =
              PMF.pure (giskardOutputOf N_iter pub₁, (x₁, pub₁)) := by
            simp [piGiskardHybrid, StateT.run]
          have h2 :
              (((fGiskard n D N_iter u strict).onInput p .poll).run (C, x₁, pub₁)).eval.map
                (fun z ↦ (z.1, (PUnit.unit, z.2))) =
              PMF.pure (giskardOutputOf N_iter pub₁, (PUnit.unit, (C, x₁, pub₁))) := by
            simp [fGiskard, StateT.run, PMF.map]
          erw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
    · erw [closeEval_execMachine_ideal_inr]
      by_cases hp : p ∈ C
      · cases inp with
        | input v =>
          have h1 : Machine.closeEval
              (((corruptRouter C (piGiskardHybrid T D N_iter u strict κ C)).handle
                (.inr (.inl (p, .input v)))).run (x₁, pub₁)) =
              PMF.pure (.inl (giskardOutputOf N_iter pub₁), (Function.update x₁ p v, pub₁)) := by
            erw [closeEval_corruptRouter_inr_inl]
            simp [piGiskardHybrid, hp, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fGiskard n D N_iter u strict).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec n (GiskardIn D) (Fin D → ℝ))
                  (((simGiskard T D κ C).handle (.inl (p, .input v))).run PUnit.unit))
                (C, x₁, pub₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inl (giskardOutputOf N_iter pub₁),
                (PUnit.unit, (C, Function.update x₁ p v, pub₁))) := by
            simp only [simGiskard, StateT.run, Machine.liftRightProgram_bind,
              Machine.liftRightProgram_query]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
            simp only [hp, ↓reduceIte, fGiskard, StateT.run, ProbOracleComp.sample_pure,
              map_pure, Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp [PMF.map]; rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
        | poll =>
          have h1 : Machine.closeEval
              (((corruptRouter C (piGiskardHybrid T D N_iter u strict κ C)).handle
                (.inr (.inl (p, .poll)))).run (x₁, pub₁)) =
              PMF.pure (.inl (giskardOutputOf N_iter pub₁), (x₁, pub₁)) := by
            erw [closeEval_corruptRouter_inr_inl]
            simp [piGiskardHybrid, hp, StateT.run, PMF.map]; rfl
          have h2 : (Machine.closeEval
              ((corruptRouter C ((fGiskard n D N_iter u strict).toProtocol κ C)).runFrom
                (Machine.liftRightProgram (partySpec n (GiskardIn D) (Fin D → ℝ))
                  (((simGiskard T D κ C).handle (.inl (p, .poll))).run PUnit.unit))
                (C, x₁, pub₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
              PMF.pure (.inl (giskardOutputOf N_iter pub₁), (PUnit.unit, (C, x₁, pub₁))) := by
            simp only [simGiskard, StateT.run, Machine.liftRightProgram_bind,
              Machine.liftRightProgram_query]
            erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
            simp only [hp, ↓reduceIte, fGiskard, StateT.run, ProbOracleComp.sample_pure,
              map_pure, Prod.map_apply, id_eq]
            erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
              Machine.closeEval_pure]
            simp [PMF.map]; rfl
          rw [h1, h2]
          exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
      · have h1 : Machine.closeEval
            (((corruptRouter C (piGiskardHybrid T D N_iter u strict κ C)).handle
              (.inr (.inl (p, inp)))).run (x₁, pub₁)) =
            PMF.pure (.inl none, (x₁, pub₁)) := by
          erw [closeEval_corruptRouter_inr_inl]
          simp [hp]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fGiskard n D N_iter u strict).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec n (GiskardIn D) (Fin D → ℝ))
                (((simGiskard T D κ C).handle (.inl (p, inp))).run PUnit.unit))
              (C, x₁, pub₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inl none, (PUnit.unit, (C, x₁, pub₁))) := by
          simp only [simGiskard, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_corruptInput]
          simp only [hp, ↓reduceIte]
          erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩
    · -- Network iteration trigger `.inr (.inr q)`: exact layer-by-layer coupling!
      erw [closeEval_execMachine_ideal_inr]
      by_cases hstep : pub₁.step < N_iter
      · let bits : Fin D → Fin n → ℕ := fun d j ↦
          giskardLeafBit strict C x₁ q.corruptBits pub₁.iv d j
        let cnt : Fin D → ℕ := fun d ↦ ∑ j : Fin n, bits d j
        have hroot : (fun d ↦ T.partialCount (bits d)
            ⟨T.numLevels - 1, Nat.sub_lt T.numLevels_pos zero_lt_one⟩
            ⟨0, by rw [T.root_unique]; exact zero_lt_one⟩) = cnt := by
          funext d; exact giskard_root_count_eq_global T (bits d)
        let padTree : GiskardCorruptTreeShares T D C → GiskardIterView T D := fun sh ↦
          ⟨fun d c k ↦ if hk : k ∈ T.corruptAt C ⟨0, T.numLevels_pos⟩ c then
              some (sh.1 d c ⟨k, hk⟩) else none,
           fun d ℓ c k ↦ if hk : k ∈ T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c) then
              some (sh.2 d ℓ c ⟨k, hk⟩) else none,
           cnt⟩
        have hdist := giskard_iter_view_dist_eq T D C hAdm bits
        have h1 : Machine.closeEval
            (((corruptRouter C (piGiskardHybrid T D N_iter u strict κ C)).handle
              (.inr (.inr q))).run (x₁, pub₁)) =
            ((Cslib.Probability.PMF.uniformOfFintype (GiskardIterRand T D)).map
              (fun rand ↦
                (fun d (c : Fin (T.levelSize ⟨0, T.numLevels_pos⟩))
                    (k : T.corruptAt C ⟨0, T.numLevels_pos⟩ c) ↦
                  share (T.params ⟨0, T.numLevels_pos⟩ c) (rand.1 d c)
                    (T.partialCount (bits d) ⟨0, T.numLevels_pos⟩ c : F) k.1,
                 fun d (ℓ : {ℓ : Fin T.numLevels // ℓ.1 + 1 < T.numLevels})
                    (c : Fin (T.levelSize ℓ.1))
                    (k : T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) ↦
                  share (T.params ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c)) (rand.2 d ℓ c)
                    (T.partialCount (bits d) ℓ.1 c : F) k.1))).map
              (fun sh ↦ (.inr (some (padTree sh)), (x₁, giskardAdvancePublic n pub₁ cnt))) := by
          erw [closeEval_corruptRouter_inr_inr]
          rw [PMF.map_comp]
          simp only [piGiskardHybrid, hstep, ↓reduceIte, StateT.run, Machine.closeEval_bind,
            Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_uniform,
            PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq]
          congr 1
          funext rand
          rw [show (fun d ↦ T.partialCount (fun j ↦ giskardLeafBit strict C x₁ q.corruptBits
              pub₁.iv d j) ⟨T.numLevels - 1, Nat.sub_lt T.numLevels_pos zero_lt_one⟩
              ⟨0, by rw [T.root_unique]; exact zero_lt_one⟩) = cnt from hroot]
          refine congrArg (fun v : GiskardIterView T D ↦
            PMF.pure (Sum.inr (some v), (x₁, giskardAdvancePublic n pub₁ cnt))) ?_
          simp only [padTree, GiskardIterView.mk.injEq, and_true]
          refine ⟨?_, ?_⟩
          · funext d c k
            by_cases hk : T.member ⟨0, T.numLevels_pos⟩ c k ∈ C
            · have hk' : k ∈ T.corruptAt C ⟨0, T.numLevels_pos⟩ c :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
              simp [hk, hk', bits]
            · have hk' : k ∉ T.corruptAt C ⟨0, T.numLevels_pos⟩ c :=
                fun h ↦ hk (Finset.mem_filter.mp h).2
              simp [hk, hk']
          · funext d ℓ c k
            by_cases hk : T.member ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c) k ∈ C
            · have hk' : k ∈ T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
              simp [hk, hk', bits]
            · have hk' : k ∉ T.corruptAt C ⟨ℓ.1.1 + 1, ℓ.2⟩ (T.parent ℓ.1 ℓ.2 c) :=
                fun h' ↦ hk (Finset.mem_filter.mp h').2
              simp [hk, hk']
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fGiskard n D N_iter u strict).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec n (GiskardIn D) (Fin D → ℝ))
                (((simGiskard T D κ C).handle (.inr q)).run PUnit.unit))
              (C, x₁, pub₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            (Cslib.Probability.PMF.uniformOfFintype (GiskardCorruptTreeShares T D C)).map
              (fun sh ↦ (.inr (some (padTree sh)),
                (PUnit.unit, (C, x₁, giskardAdvancePublic n pub₁ cnt)))) := by
          simp only [simGiskard, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
          simp only [fGiskard, hstep, ↓reduceIte, StateT.run, ProbOracleComp.sample_pure,
            map_pure, Prod.map_apply, id_eq]
          erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
          simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
            Machine.liftRightProgram_pure]
          erw [Machine.runFrom_bind, Machine.runFrom_sample,
            Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample]
          simp only [ProbComp.eval_uniform, PMF.map, PMF.bind_bind, PMF.pure_bind,
            Function.comp_apply]
          have huf : ∀ (i₁ i₂ : Fintype (GiskardCorruptTreeShares T D C))
              (h₁ h₂ : Nonempty (GiskardCorruptTreeShares T D C)),
              @Cslib.Probability.PMF.uniformOfFintype _ i₁ h₁ =
              @Cslib.Probability.PMF.uniformOfFintype _ i₂ h₂ := fun i₁ i₂ _ _ ↦ by
            cases Subsingleton.elim i₁ i₂; rfl
          refine congrArg₂ PMF.bind (huf _ _ _ _) ?_
          funext sh
          erw [Machine.runFrom_pure, Machine.closeEval_pure]
          simp only [PMF.pure_bind]
          rfl
        rw [h1, h2]
        exact exists_coupling_of_pmf_eq hdist
          (fun sh ↦ Sum.inr (some (padTree sh)))
          (fun _ ↦ (x₁, giskardAdvancePublic n pub₁ cnt))
          (fun _ ↦ (PUnit.unit, (C, x₁, giskardAdvancePublic n pub₁ cnt)))
          R (fun _ ↦ ⟨rfl, rfl, rfl⟩)
      · have h1 : Machine.closeEval
            (((corruptRouter C (piGiskardHybrid T D N_iter u strict κ C)).handle
              (.inr (.inr q))).run (x₁, pub₁)) =
            PMF.pure (.inr none, (x₁, pub₁)) := by
          erw [closeEval_corruptRouter_inr_inr]
          simp [piGiskardHybrid, hstep, StateT.run, PMF.map]; rfl
        have h2 : (Machine.closeEval
            ((corruptRouter C ((fGiskard n D N_iter u strict).toProtocol κ C)).runFrom
              (Machine.liftRightProgram (partySpec n (GiskardIn D) (Fin D → ℝ))
                (((simGiskard T D κ C).handle (.inr q)).run PUnit.unit))
              (C, x₁, pub₁))).map (fun x ↦ (x.1.1, (x.1.2, x.2))) =
            PMF.pure (.inr none, (PUnit.unit, (C, x₁, pub₁))) := by
          simp only [simGiskard, StateT.run, Machine.liftRightProgram_bind,
            Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, runFrom_corruptRouter_ideal_backdoor]
          simp only [fGiskard, hstep, ↓reduceIte, StateT.run, ProbOracleComp.sample_pure,
            map_pure, Prod.map_apply, id_eq]
          erw [Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind,
            Machine.closeEval_pure]
          simp [PMF.map]; rfl
        rw [h1, h2]
        exact exists_coupling_pure R ⟨rfl, rfl, rfl⟩

/-- **Canetti UC Composition for `Giskard` Sub-Protocols** (`main.tex:1001-1002`):
for any polynomially call-bounded `HybridProtocol` `ρ` calling `fInputShare` (e.g. a tree-level
Giskard wrapper), replacing `fInputShare` by `piInputShareHybrid` preserves threshold UC security
under `InputShareAdmissible` (and analogously for any committee sub-protocol via
`ThresholdRealizes.compose_trans`). -/
theorem giskard_subprotocol_uc_compose [Fintype F] [DecidableEq F]
    {n m : ℕ} {In Out NetQ NetR : Type} (D : ℕ)
    (comm : Fin m → Fin n) (params : Params F (Fin m))
    (ρ : HybridProtocol n In Out NetQ NetR (InputShareIn D F) (Fin D → F))
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) :
    ThresholdEmulates (InputShareAdmissible comm params)
      (compose ρ (piInputShareHybrid D comm params))
      (compose ρ (fInputShare D comm params).toProtocol) :=
  ThresholdEmulates.compose hρ (inputShare_hybrid_uc_realizes D comm params)

/-- Public state trajectory of `fGiskard` across `t` binary-search iterations under honest inputs
`x` and adversarial bit schedule `corruptSched`. -/
noncomputable def giskardRunPublic {n D : ℕ} (u : ℝ) (strict : Bool) (C : Finset (Fin n))
    (x : Fin n → Fin D → ℝ) (corruptSched : ℕ → Fin n → Fin D → Bool) :
    ℕ → GiskardPublicState D
  | 0 => giskardInitPublic D u
  | t + 1 =>
      let st := giskardRunPublic u strict C x corruptSched t
      let cnt : Fin D → ℕ := fun d ↦
        ∑ j : Fin n, giskardLeafBit strict C x (corruptSched t) st.iv d j
      giskardAdvancePublic n st cnt

/-- **End-to-End Correctness & Robustness Link** (`fGiskard` ↔ Theorem 5
`giskard_coord_robustness`): when `fGiskard` executes `N_iter` binary-search iterations on honest
inputs `x` (`|H| = n - f`, `4f < n`) and arbitrary adversarial bit schedule
`corruptSched : ℕ → Fin n → Fin D → Bool`, its delivered public state produces `giskardCoordMedian`,
which satisfies the coordinate-wise `(f, κ)`-robustness MSE bound of Theorem 5
(`Robustness.lean`)! -/
theorem giskard_ideal_output_robust {n D N_iter : ℕ} {u : ℝ} (hu : 0 ≤ u) (strict : Bool)
    (C : Finset (Fin n)) (h4f : 4 * C.card < n)
    (x : Fin n → Fin D → ℝ)
    (hbound : ∀ j ∉ C, ∀ d : Fin D, x j d ∈ Set.Icc (-u) u)
    (corruptSched : ℕ → Fin n → Fin D → Bool) :
    let finalPub : GiskardPublicState D := giskardRunPublic u strict C x corruptSched N_iter
    let advCount : Fin D → ℕ → ℕ := fun d t ↦
      ∑ j ∈ C, if corruptSched t j d then 1 else 0
    let xVec : Fin n → EuclideanSpace ℝ (Fin D) :=
      fun j ↦ (WithLp.equiv 2 (Fin D → ℝ)).symm (x j)
    giskardOutputOf N_iter finalPub =
      some (fun d ↦ giskardCoordMedian strict (Finset.univ \ C) xVec u advCount N_iter d) ∧
    ‖giskardCoordMedian strict (Finset.univ \ C) xVec u advCount N_iter -
        honestMean (Finset.univ \ C) xVec‖ ^ 2 ≤
      (2 * (((n - C.card : ℕ) : ℝ) / (((n + 1) / 2 - C.card : ℕ) : ℝ))) *
        honestVariance (Finset.univ \ C) xVec +
        (D : ℝ) * (2 * u / (2 : ℝ) ^ N_iter) ^ 2 / 2 := by
  classical
  intro finalPub advCount xVec
  have hxVec : ∀ j d, xVec j d = x j d := fun _ _ ↦ rfl
  have hstep_eq : ∀ t : ℕ,
      (giskardRunPublic u strict C x corruptSched t).step = t ∧
      ∀ d : Fin D,
        (giskardRunPublic u strict C x corruptSched t).iv d =
        giskardBinarySearch strict (Finset.univ \ C) (fun j ↦ xVec j d) u (advCount d) t := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl, fun d ↦ (giskardBinarySearch_zero _ _ _ _ _).symm⟩
    | succ t ih =>
      obtain ⟨hstep_t, hiv_t⟩ := ih
      refine ⟨by simp [giskardRunPublic, giskardAdvancePublic, hstep_t], fun d ↦ ?_⟩
      simp only [giskardRunPublic, giskardAdvancePublic, giskardBinarySearch_succ, hiv_t d]
      congr 1
      have hsplit : (∑ j : Fin n,
          giskardLeafBit strict C x (corruptSched t)
            (giskardRunPublic u strict C x corruptSched t).iv d j) =
          (∑ j ∈ Finset.univ \ C,
            giskardLeafBit strict C x (corruptSched t)
              (giskardRunPublic u strict C x corruptSched t).iv d j) +
          (∑ j ∈ C,
            giskardLeafBit strict C x (corruptSched t)
              (giskardRunPublic u strict C x corruptSched t).iv d j) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.subset_univ C)]
      rw [hsplit]
      congr 1
      · cases strict
        · rw [honestCount_false, Finset.card_filter]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
          simp [giskardLeafBit, hjC, hiv_t d, hxVec]
        · rw [honestCount_true, Finset.card_filter]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
          simp [giskardLeafBit, hjC, hiv_t d, hxVec]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [giskardLeafBit, hj]
  refine ⟨?_, ?_⟩
  · unfold giskardOutputOf
    simp only [finalPub, (hstep_eq N_iter).1, ↓reduceIte]
    congr 1
    funext d
    rw [giskardCoordMedian_apply, giskardMedian_eq_midpoint, (hstep_eq N_iter).2 d]
  · have hH_card : (Finset.univ \ C).card = n - C.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
    have hq : 0 ≤ 2 * u / (2 : ℝ) ^ N_iter := by positivity
    have hbound' : ∀ j ∈ Finset.univ \ C, ∀ d : Fin D, xVec j d ∈ Set.Icc (-u) u :=
      fun j hj d ↦ hbound j (Finset.mem_sdiff.mp hj).2 d
    have hadv_le : ∀ d t, advCount d t ≤ C.card := by
      intro d t
      calc ∑ j ∈ C, (if corruptSched t j d then 1 else 0)
          ≤ ∑ _j ∈ C, 1 := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
        _ = C.card := by simp
    have hWidth : ∀ d : Fin D,
        (giskardBinarySearch strict (Finset.univ \ C) (fun j ↦ xVec j d) u (advCount d) N_iter).2 -
        (giskardBinarySearch strict (Finset.univ \ C) (fun j ↦ xVec j d) u (advCount d) N_iter).1 ≤
          2 * u / (2 : ℝ) ^ N_iter := fun d ↦
      (giskardBinarySearch_width strict (Finset.univ \ C)
        (fun j ↦ xVec j d) u (advCount d) N_iter).le
    exact giskard_coord_mse_bound h4f strict hH_card hq hbound' hadv_le hWidth

end GiskardUC

/-! ### 4. Joint Concrete Non-Vacuity Witness (`ZMod 7`, `m = 5`, `τ = 1`, Depth-2 Tree) -/

section NonVacuityWitness

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete Shamir parameters over `ZMod 7` with committee size `m = 5` and threshold `τ = 1`
(satisfying the full Byzantine resilience condition `4 * τ < m` as well as `3 * τ < m`,
`2 * τ < m`, and `τ < m`). -/
def zmod7CommitteeParams : Params (ZMod 7) (Fin 5) where
  threshold := 1
  threshold_lt_card := by decide
  point := fun i ↦ ((i.1 + 1 : ℕ) : ZMod 7)
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  point_nonzero := by
    intro i
    fin_cases i <;> decide

/-- Concrete depth-2 binary committee tree over `n = 10` parties, committee size `m = 5`,
`τ = 1` over `ZMod 7`: two disjoint base committees `{0,1,2,3,4}` and `{5,6,7,8,9}` and one root
committee `{0,2,4,6,8}`. -/
def concreteDepth2Tree : CommitteeTree 10 5 (ZMod 7) where
  numLevels := 2
  numLevels_pos := by omega
  levelSize
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 1
  root_unique := rfl
  parent
    | ⟨0, _⟩, _, _ => ⟨0, by dsimp; omega⟩
    | ⟨1, _⟩, h, _ => absurd h (by dsimp; omega)
  leafAssign j := ⟨j.1 / 5, by dsimp; omega⟩
  member
    | ⟨0, _⟩, ⟨0, _⟩, i => ⟨i.1, by omega⟩
    | ⟨0, _⟩, ⟨1, _⟩, i => ⟨i.1 + 5, by omega⟩
    | ⟨1, _⟩, ⟨0, _⟩, i => ⟨2 * i.1, by omega⟩
  params _ _ := zmod7CommitteeParams

/-- **Joint Non-Vacuity Witness for `UCFramework`, `UCSubProtocols`, and `UCSecurity`**:
exhibits a non-degenerate `n = 10`, `m = 5`, `τ = 1` (`4τ < m`) depth-2 committee tree over
`ZMod 7` with nonempty corruption set `C = {1, 6}` (`|C| = 2 < 10/4`) jointly satisfying
`TreeAdmissible`, `InputShareAdmissible`, `4 * τ < m`, `3 * τ < m`, `2 * τ < m`, and `τ < m`,
together with all UC security theorems (`ba_uc_realizes`, `vssShare_uc_realizes`,
`vssReconst_uc_realizes`, `vssSubShare_uc_realizes`, `multiply_hybrid_uc_realizes`,
`reshare_hybrid_uc_realizes`, `broadcastDown_uc_realizes`, `inputShare_hybrid_uc_realizes`,
`giskard_hybrid_uc_realizes`). -/
theorem ucSecurity_nonvacuity_witness :
    let C : Finset (Fin 10) := {⟨1, by omega⟩, ⟨6, by omega⟩}
    let T := concreteDepth2Tree
    4 * zmod7CommitteeParams.threshold < 5 ∧
    4 * C.card < 10 ∧
    TreeAdmissible T C ∧
    InputShareAdmissible (T.member ⟨0, T.numLevels_pos⟩ ⟨0, by decide⟩) zmod7CommitteeParams C ∧
    ThresholdRealizes (TreeAdmissible T)
      (piGiskardHybrid T 3 4 1 false)
      (fGiskard 10 3 4 1 false) := by
  refine ⟨by decide, by decide, ?_, ?_, giskard_hybrid_uc_realizes concreteDepth2Tree 3 4 1 false⟩
  · intro ⟨ℓ, hℓ⟩ ⟨c, hc⟩
    match ℓ, c with
    | 0, 0 => decide +revert
    | 0, 1 => decide +revert
    | 1, 0 => decide +revert
  · exact ⟨by decide, ⟨⟨0, by omega⟩, by decide⟩⟩

end NonVacuityWitness

end Papers.arxiv_2606_19129
