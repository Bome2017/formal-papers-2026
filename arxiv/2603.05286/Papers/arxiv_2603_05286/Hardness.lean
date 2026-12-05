module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05286.StaticDCHardness
public import Papers.arxiv_2603_05286.IterativeAlgorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Extending an Optimal Static KDC Solution (Section 4, Theorem 1)

Formalizes Section 4, Theorem 1 (`main.tex:473-483`) of Chek-Manh Loi, Michael Perk, Malte
Hoffmann, and Sándor Fekete, *Drone Air Traffic Control: Tracking a Set of Moving Objects with
Minimal Power* (`arXiv:2603.05286`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

Given a Kinetic Disk Covering (KDC) instance `I = (𝒫, 𝒴)`, a cost bound `c`, and an optimal
solution for the static instance `I(t₀)` at time `t₀`, determining whether there exists an
assignment of radii at a later time `t₁ > t₀` covering all points with total cost at most `c` is
NP-hard — both for the exact total disk area `∑ π rᵢ² ≤ c` (`KDCExtensionArea`) and for the
squared-radius sum `∑ rᵢ² ≤ c` (`KDCExtensionSq`).

## Main definitions

- `StaticDCInstance.originLift`: geometric lift `p'(t) = (1 - t) • (0, 0) + t • p`
  (`main.tex:477-479`).
- `EncodedKDCExtensionInstance`, `encKDCExtensionInstance`, `KDCExtensionArea`: discrete encoded
  KDC-extension decision problem with exact total-disk-area cost bound `∑ π rᵢ² ≤ c` and optimal
  static supporting assignment at `t₀`.
- `EncodedKDCExtensionSqInstance`, `encKDCExtensionSqInstance`, `KDCExtensionSq`: squared-radius
  sum companion decision problem.
- `staticDCToKDCExtension`, `staticDCSqToKDCExtensionSq`: deterministic polynomial-time Karp
  reductions producing promise-valid KDC extension instances on every input.

## Main results

- `StaticDCInstance.originLift_snapshot_zero_optimal`: exact optimality of the single disk at the
  center closest to the origin at `t₀ = 0` (`main.tex:481`).
- `kdcExtensionArea_npHard`: **Theorem 1** (`NPHard encKDCExtensionInstance KDCExtensionArea`).
- `kdcExtensionSq_npHard`: **Theorem 1** (squared-radius sum companion).
- `nonvacuity_kdcExtensionArea`, `nonvacuity_staticDC_ip_and_nn`, `nonvacuity_events_lemmas`,
  `nonvacuity_iterativeTrace_exact`: unconditional non-degenerate joint-hypothesis witnesses.
-/

namespace Papers.arxiv_2603_05286

public section

open Cslib.Complexity Cslib.Orthogonal Turing.MultiTapeTM

/-! ### Geometric Origin-Lift Construction (`main.tex:476-483`) -/

/-- Lift a stationary DC instance `I_s = (𝒫_s, 𝒴_s)` into a KDC instance `I_k` where each
object moves linearly from the origin `(0, 0)` at `t = 0` to `p ∈ 𝒫_s` at `t = 1`
(`main.tex:477-479`). -/
noncomputable def StaticDCInstance.originLift {n m : ℕ} (I : StaticDCInstance n m) :
    KDCInstance n m where
  points j := ⟨0, I.points j⟩
  centers := I.centers

/-- At `t₁ = 1`, the snapshot of `I.originLift` coincides with `I` (`main.tex:482`). -/
theorem StaticDCInstance.originLift_snapshot_one {n m : ℕ} (I : StaticDCInstance n m) :
    I.originLift.snapshot 1 = I := by
  ext j <;> simp [originLift]

/-- At `t₀ = 0`, when `n > 0` and `i₀` is a station closest to the origin, the single disk
centered at `I.centers i₀` with radius `‖I.centers i₀‖` (realized by supporting assignment
`i₀ ↦ some ⟨0, hn⟩`, `i ≠ i₀ ↦ none`) is optimal for `(I.originLift).snapshot 0`
(`main.tex:481`). -/
theorem StaticDCInstance.originLift_snapshot_zero_optimal {n m : ℕ} (I : StaticDCInstance n m)
    (hn : 0 < n) (i₀ : Fin m) (hmin : ∀ i : Fin m, ‖I.centers i₀‖ ≤ ‖I.centers i‖) :
    let A₀ : StaticDCInstance.SupportingAssignment n m :=
      fun i => if i = i₀ then some ⟨0, hn⟩ else none
    ((I.originLift.snapshot 0).supportRadius A₀ i₀ : ℝ) = ‖I.centers i₀‖ ∧
    (∀ i : Fin m, i ≠ i₀ → (I.originLift.snapshot 0).supportRadius A₀ i = 0) ∧
    (I.originLift.snapshot 0).IsOptimal ((I.originLift.snapshot 0).supportRadius A₀) := by
  classical
  dsimp only
  let A₀ : StaticDCInstance.SupportingAssignment n m :=
    fun i => if i = i₀ then some ⟨0, hn⟩ else none
  have hrad0 : ((I.originLift.snapshot 0).supportRadius A₀ i₀ : ℝ) = ‖I.centers i₀‖ := by
    have hA : A₀ i₀ = some ⟨0, hn⟩ := by simp [A₀]
    rw [StaticDCInstance.supportRadius_some _ A₀ i₀ ⟨0, hn⟩ hA]
    simp [originLift]
  have hrad_ne : ∀ i : Fin m, i ≠ i₀ → (I.originLift.snapshot 0).supportRadius A₀ i = 0 := by
    intro i hi
    have hA : A₀ i = none := by simp [A₀, hi]
    exact StaticDCInstance.supportRadius_none _ A₀ i hA
  refine ⟨hrad0, hrad_ne, ?_⟩
  rw [StaticDCInstance.isOptimal_iff_sqSum]
  refine ⟨?_, ?_⟩
  · rw [StaticDCInstance.covers_iff]
    intro j
    refine ⟨i₀, ?_⟩
    rw [hrad0]
    simp [originLift]
  · intro r' hr'
    obtain ⟨i, hi⟩ := (StaticDCInstance.covers_iff _ _).mp hr' ⟨0, hn⟩
    simp only [KDCInstance.snapshot_centers, KDCInstance.snapshot_points, originLift,
      MovingPoint.pos_zero, sub_zero] at hi
    have hle_r' : ‖I.centers i₀‖ ≤ (r' i : ℝ) := (hmin i).trans hi
    have hsq0 : squaredRadiusSum ((I.originLift.snapshot 0).supportRadius A₀) =
        ‖I.centers i₀‖ ^ 2 := by
      rw [squaredRadiusSum_eq_sum]
      rw [Finset.sum_eq_single i₀]
      · rw [hrad0]
      · intro k _ hk
        rw [hrad_ne k hk]
        simp
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    have hsq_le : ‖I.centers i₀‖ ^ 2 ≤ (r' i : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (I.centers i₀), NNReal.coe_nonneg (r' i)]
    have hterm_le : (r' i : ℝ) ^ 2 ≤ squaredRadiusSum r' := by
      rw [squaredRadiusSum_eq_sum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg ((r' k : ℝ))) (Finset.mem_univ i)
    linarith

/-- At `t₀ = 0`, when `n = 0` (no points), the all-zero supporting assignment `fun _ => none` is
optimal for `(I.originLift).snapshot 0`. -/
theorem StaticDCInstance.originLift_snapshot_zero_optimal_of_zero {m : ℕ}
    (I : StaticDCInstance 0 m) :
    let A₀ : StaticDCInstance.SupportingAssignment 0 m := fun _ => none
    (I.originLift.snapshot 0).IsOptimal ((I.originLift.snapshot 0).supportRadius A₀) := by
  dsimp only
  rw [StaticDCInstance.isOptimal_iff_sqSum]
  refine ⟨(StaticDCInstance.covers_iff _ _).mpr fun j => Fin.elim0 j, fun r' _ => ?_⟩
  have hzero : squaredRadiusSum ((I.originLift.snapshot 0).supportRadius (fun _ => none)) = 0 := by
    rw [squaredRadiusSum_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [StaticDCInstance.supportRadius_none _ _ i rfl]
    simp
  rw [hzero]
  exact squaredRadiusSum_nonneg r'

/-! ### Discrete Encodings for Theorem 1 (`KDCExtensionArea` and `KDCExtensionSq`) -/

/-- A binary-encoded instance of the KDC extension decision problem (Theorem 1, `main.tex:473-475`)
under the exact total disk area objective `∑ π rᵢ² ≤ budget`. Each moving object is given by its
integer endpoints `(p⁰, p¹)`, centers by integer grid points, query times `t₀, t₁ ∈ ℚ`, the given
optimal solution at `t₀` by a supporting-point assignment `optSupport₀`, and the cost bound by
`budget ∈ ℚ`. -/
@[ext] structure EncodedKDCExtensionInstance where
  /-- Moving object trajectories `(p⁰, p¹) ∈ ℤ² × ℤ²`. -/
  points : List ((ℤ × ℤ) × (ℤ × ℤ))
  /-- Stationary centers `yᵢ ∈ ℤ²`. -/
  centers : List (ℤ × ℤ)
  /-- Earlier time `t₀`. -/
  t₀ : ℚ
  /-- Later time `t₁`. -/
  t₁ : ℚ
  /-- Optimal supporting-point assignment at `t₀` (`none` for radius `0`, `some j` for `pⱼ`). -/
  optSupport₀ : List (Option ℕ)
  /-- Rational upper bound `c` on total disk area `∑ π rᵢ²` at `t₁`. -/
  budget : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Squared-radius-sum companion encoding for Theorem 1 with integer budget `∑ rᵢ² ≤ budget`. -/
@[ext] structure EncodedKDCExtensionSqInstance where
  /-- Moving object trajectories `(p⁰, p¹) ∈ ℤ² × ℤ²`. -/
  points : List ((ℤ × ℤ) × (ℤ × ℤ))
  /-- Stationary centers `yᵢ ∈ ℤ²`. -/
  centers : List (ℤ × ℤ)
  /-- Earlier time `t₀`. -/
  t₀ : ℚ
  /-- Later time `t₁`. -/
  t₁ : ℚ
  /-- Optimal supporting-point assignment at `t₀`. -/
  optSupport₀ : List (Option ℕ)
  /-- Integer upper bound on `∑ rᵢ²` at `t₁`. -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Continuous Euclidean `KDCInstance` associated with `EncodedKDCExtensionInstance`. -/
noncomputable def EncodedKDCExtensionInstance.toKDCInstance
    (I : EncodedKDCExtensionInstance) : KDCInstance I.points.length I.centers.length where
  points j := ⟨gridToPoint2 I.points[j.1].1, gridToPoint2 I.points[j.1].2⟩
  centers i := gridToPoint2 I.centers[i.1]

/-- Continuous Euclidean `KDCInstance` associated with `EncodedKDCExtensionSqInstance`. -/
noncomputable def EncodedKDCExtensionSqInstance.toKDCInstance
    (I : EncodedKDCExtensionSqInstance) : KDCInstance I.points.length I.centers.length where
  points j := ⟨gridToPoint2 I.points[j.1].1, gridToPoint2 I.points[j.1].2⟩
  centers i := gridToPoint2 I.centers[i.1]

/-- `I.optSupport₀` encodes an optimal static solution for `I.toKDCInstance.snapshot t₀`. -/
def EncodedKDCExtensionInstance.IsValidOptSupport₀ (I : EncodedKDCExtensionInstance) : Prop :=
  ∃ (hlen : I.optSupport₀.length = I.centers.length)
    (A : StaticDCInstance.SupportingAssignment I.points.length I.centers.length),
    (∀ i : Fin I.centers.length,
      I.optSupport₀[i.1]'(lt_of_lt_of_eq i.2 hlen.symm) = (A i).map Fin.val) ∧
    (I.toKDCInstance.snapshot (I.t₀ : ℝ)).IsOptimal
      ((I.toKDCInstance.snapshot (I.t₀ : ℝ)).supportRadius A)

/-- `I.optSupport₀` encodes an optimal static solution for `I.toKDCInstance.snapshot t₀`. -/
def EncodedKDCExtensionSqInstance.IsValidOptSupport₀ (I : EncodedKDCExtensionSqInstance) : Prop :=
  ∃ (hlen : I.optSupport₀.length = I.centers.length)
    (A : StaticDCInstance.SupportingAssignment I.points.length I.centers.length),
    (∀ i : Fin I.centers.length,
      I.optSupport₀[i.1]'(lt_of_lt_of_eq i.2 hlen.symm) = (A i).map Fin.val) ∧
    (I.toKDCInstance.snapshot (I.t₀ : ℝ)).IsOptimal
      ((I.toKDCInstance.snapshot (I.t₀ : ℝ)).supportRadius A)

/-- Standard binary bitstring encoding of `EncodedKDCExtensionInstance`. -/
def encKDCExtensionInstance : EncodedKDCExtensionInstance ↪ List Bool :=
  let encBody := encPair (encList (encPair encPoint encPoint))
    (encPair encRoute (encPair encRat (encPair encRat
      (encPair (encList (encOption encNat)) encRat))))
  ⟨fun I => encBody (I.points, (I.centers, (I.t₀, (I.t₁, (I.optSupport₀, I.budget))))),
   fun a b h => by
     have h1 := encBody.injective h
     have h2 := congrArg Prod.snd h1
     have h3 := congrArg Prod.snd h2
     have h4 := congrArg Prod.snd h3
     have h5 := congrArg Prod.snd h4
     exact EncodedKDCExtensionInstance.ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
       (congrArg Prod.fst h3) (congrArg Prod.fst h4) (congrArg Prod.fst h5)
       (congrArg Prod.snd h5)⟩

/-- Standard binary bitstring encoding of `EncodedKDCExtensionSqInstance`. -/
def encKDCExtensionSqInstance : EncodedKDCExtensionSqInstance ↪ List Bool :=
  let encBody := encPair (encList (encPair encPoint encPoint))
    (encPair encRoute (encPair encRat (encPair encRat
      (encPair (encList (encOption encNat)) encNat))))
  ⟨fun I => encBody (I.points, (I.centers, (I.t₀, (I.t₁, (I.optSupport₀, I.budget))))),
   fun a b h => by
     have h1 := encBody.injective h
     have h2 := congrArg Prod.snd h1
     have h3 := congrArg Prod.snd h2
     have h4 := congrArg Prod.snd h3
     have h5 := congrArg Prod.snd h4
     exact EncodedKDCExtensionSqInstance.ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
       (congrArg Prod.fst h3) (congrArg Prod.fst h4) (congrArg Prod.fst h5)
       (congrArg Prod.snd h5)⟩

/-- Decision language for Theorem 1 (`main.tex:473-475`): given `I`, times `0 ≤ t₀ < t₁ ≤ 1`,
a verified optimal static solution at `t₀`, and area bound `budget`, does there exist a covering
radius assignment at `t₁` of total disk area `∑ π rᵢ² ≤ budget`? -/
def KDCExtensionArea : Set EncodedKDCExtensionInstance :=
  {I | (0 : ℚ) ≤ I.t₀ ∧ I.t₀ < I.t₁ ∧ I.t₁ ≤ 1 ∧
    I.IsValidOptSupport₀ ∧
    ∃ r : Fin I.centers.length → NNReal,
      (I.toKDCInstance.snapshot (I.t₁ : ℝ)).Covers r ∧
      totalArea r ≤ (I.budget : ℝ)}

/-- Squared-radius-sum companion decision language for Theorem 1. -/
def KDCExtensionSq : Set EncodedKDCExtensionSqInstance :=
  {I | (0 : ℚ) ≤ I.t₀ ∧ I.t₀ < I.t₁ ∧ I.t₁ ≤ 1 ∧
    I.IsValidOptSupport₀ ∧
    ∃ r : Fin I.centers.length → NNReal,
      (I.toKDCInstance.snapshot (I.t₁ : ℝ)).Covers r ∧
      squaredRadiusSum r ≤ (I.budget : ℝ)}

/-! ### Polynomial-time Reductions & Proof of Theorem 1 (`main.tex:473-483`) -/

/-- Integer squared Euclidean norm `x² + y²` of a grid point `(x, y) ∈ ℤ²`. -/
def sqNormInt (p : ℤ × ℤ) : ℤ :=
  p.1 * p.1 + p.2 * p.2

/-- First center `(y₀, i₀)` in `ctrs.zipIdx` minimizing squared distance to the origin `(0, 0)`. -/
def closestOriginEntry (ctrs : List (ℤ × ℤ)) : Option ((ℤ × ℤ) × ℕ) :=
  ctrs.zipIdx.find? fun yi => ctrs.all fun y' => decide (sqNormInt yi.1 ≤ sqNormInt y')

/-- Computable optimal supporting-point assignment at `t₀ = 0` for the origin-lifted KDC
instance (`main.tex:481`). -/
def optSupportAtOrigin (pts ctrs : List (ℤ × ℤ)) : List (Option ℕ) :=
  if pts.isEmpty then ctrs.map fun _ => none
  else
    (closestOriginEntry ctrs).elim [] fun yi₀ =>
      ctrs.zipIdx.map fun yi => if yi.2 == yi₀.2 then some 0 else none

/-- Promise-valid NO instance of `KDCExtensionArea` (used when an input static instance has
nonempty points and zero centers): at `t₀ = 0`, both points sit at `(0, 0)` and are optimally
covered with radius `0` by `(0, 0)`; at `t₁ = 1`, point `(10, 0)` requires area `100π > 1`. -/
def fixedNoKDCExtInstance : EncodedKDCExtensionInstance :=
  ⟨[((0, 0), (0, 0)), ((0, 0), (10, 0))], [(0, 0)], 0, 1, [some 0], 1⟩

/-- Promise-valid NO instance of `KDCExtensionSq`. -/
def fixedNoKDCExtSqInstance : EncodedKDCExtensionSqInstance :=
  ⟨[((0, 0), (0, 0)), ((0, 0), (10, 0))], [(0, 0)], 0, 1, [some 0], 1⟩

/-- Polynomial-time Karp reduction `StaticDCArea ≤_p KDCExtensionArea` (`main.tex:476-483`). -/
def staticDCToKDCExtension (I : EncodedStaticDCInstance) : EncodedKDCExtensionInstance :=
  if I.points.isEmpty then
    ⟨[], I.centers, 0, 1, optSupportAtOrigin I.points I.centers, I.budget⟩
  else if I.centers.isEmpty then
    fixedNoKDCExtInstance
  else
    ⟨I.points.map fun p => ((0, 0), p), I.centers, 0, 1,
      optSupportAtOrigin I.points I.centers, I.budget⟩

/-- Polynomial-time Karp reduction `StaticDCSq ≤_p KDCExtensionSq` (`main.tex:476-483`). -/
def staticDCSqToKDCExtensionSq (I : EncodedStaticDCSqInstance) : EncodedKDCExtensionSqInstance :=
  if I.points.isEmpty then
    ⟨[], I.centers, 0, 1, optSupportAtOrigin I.points I.centers, I.budget⟩
  else if I.centers.isEmpty then
    fixedNoKDCExtSqInstance
  else
    ⟨I.points.map fun p => ((0, 0), p), I.centers, 0, 1,
      optSupportAtOrigin I.points I.centers, I.budget⟩

private lemma closestOriginEntry_spec {ctrs : List (ℤ × ℤ)} (hne : ctrs ≠ []) :
    ∃ (y₀ : ℤ × ℤ) (i₀ : ℕ) (hi₀ : i₀ < ctrs.length),
      closestOriginEntry ctrs = some (y₀, i₀) ∧
      ctrs[i₀]'hi₀ = y₀ ∧
      ∀ j : Fin ctrs.length, sqNormInt y₀ ≤ sqNormInt ctrs[j.1] := by
  have hpos : 0 < ctrs.length := List.length_pos_of_ne_nil hne
  have huniv : (Finset.univ : Finset (Fin ctrs.length)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨mIdx, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin ctrs.length => sqNormInt ctrs[i.1]) huniv
  have hex : ∃ yi ∈ ctrs.zipIdx,
      (ctrs.all fun y' => decide (sqNormInt yi.1 ≤ sqNormInt y')) = true := by
    refine ⟨(ctrs[mIdx.1], mIdx.1), ?_, ?_⟩
    · have hget : ctrs.zipIdx[mIdx.1]'(by simp [mIdx.2]) = (ctrs[mIdx.1], mIdx.1) := by
        simp [List.getElem_zipIdx]
      exact hget ▸ List.getElem_mem (by simp [mIdx.2])
    · rw [List.all_eq_true]
      intro y' hy'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'
      exact decide_eq_true (hmin ⟨j, hj⟩ (Finset.mem_univ _))
  have hisSome : (closestOriginEntry ctrs).isSome := by
    unfold closestOriginEntry
    exact List.find?_isSome.mpr hex
  rcases hfind : closestOriginEntry ctrs with _ | ⟨y₀, i₀⟩
  · simp [hfind] at hisSome
  · unfold closestOriginEntry at hfind
    have hmem : (y₀, i₀) ∈ ctrs.zipIdx := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hi₀ : i₀ < ctrs.length := by
      by_contra h
      have hge : ctrs.length ≤ i₀ := Nat.le_of_not_lt h
      rw [List.getElem?_eq_none hge] at hmem
      simp at hmem
    have hget : ctrs[i₀]'hi₀ = y₀ := by
      have h1 := List.getElem?_eq_getElem hi₀
      rw [h1] at hmem
      exact Option.some.inj hmem
    refine ⟨y₀, i₀, hi₀, rfl, hget, fun j => ?_⟩
    rw [List.all_eq_true] at hpred
    exact of_decide_eq_true (hpred ctrs[j.1] (List.getElem_mem j.2))

private lemma norm_gridToPoint2_le_of_sqNormInt_le {a b : ℤ × ℤ}
    (h : sqNormInt a ≤ sqNormInt b) :
    ‖gridToPoint2 a‖ ≤ ‖gridToPoint2 b‖ := by
  have ha : ‖gridToPoint2 a‖ ^ 2 = ((sqNormInt a : ℤ) : ℝ) := by
    have hsub := norm_gridToPoint2_sub_sq_int a (0, 0)
    rw [gridToPoint2_zero, sub_zero] at hsub
    rw [hsub]
    unfold sqNormInt
    push_cast
    ring
  have hb : ‖gridToPoint2 b‖ ^ 2 = ((sqNormInt b : ℤ) : ℝ) := by
    have hsub := norm_gridToPoint2_sub_sq_int b (0, 0)
    rw [gridToPoint2_zero, sub_zero] at hsub
    rw [hsub]
    unfold sqNormInt
    push_cast
    ring
  have hsq : ‖gridToPoint2 a‖ ^ 2 ≤ ‖gridToPoint2 b‖ ^ 2 := by
    rw [ha, hb]; exact_mod_cast h
  nlinarith [norm_nonneg (gridToPoint2 a), norm_nonneg (gridToPoint2 b)]

private lemma originLift_eq_encoded (pts ctrs : List (ℤ × ℤ)) :
    (StaticDCInstance.mk (fun (j : Fin pts.length) => gridToPoint2 pts[j.1])
      (fun (i : Fin ctrs.length) => gridToPoint2 ctrs[i.1])).originLift =
    KDCInstance.mk
      (fun (j : Fin pts.length) => ⟨gridToPoint2 (0, 0), gridToPoint2 pts[j.1]⟩)
      (fun (i : Fin ctrs.length) => gridToPoint2 ctrs[i.1]) := by
  ext j <;> simp [StaticDCInstance.originLift]

private lemma fixedNoKDCExtInstance_valid_and_not_mem :
    fixedNoKDCExtInstance.IsValidOptSupport₀ ∧ fixedNoKDCExtInstance ∉ KDCExtensionArea := by
  have hvalid : fixedNoKDCExtInstance.IsValidOptSupport₀ := by
    refine ⟨by decide, fun _ => some ⟨0, by decide⟩, ?_, ?_⟩
    · intro i
      have hi0 : i = ⟨0, by decide⟩ := by
        ext; have := i.2; simp [fixedNoKDCExtInstance] at this; omega
      subst hi0; rfl
    · have ht0 : (fixedNoKDCExtInstance.t₀ : ℝ) = 0 := by simp [fixedNoKDCExtInstance]
      rw [ht0, StaticDCInstance.isOptimal_iff_sqSum]
      refine ⟨?_, ?_⟩
      · rw [StaticDCInstance.covers_iff]
        intro j
        refine ⟨⟨0, by decide⟩, ?_⟩
        rw [StaticDCInstance.supportRadius_some
          (I := fixedNoKDCExtInstance.toKDCInstance.snapshot 0)
          (fun _ => some ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ rfl]
        have hpos : (fixedNoKDCExtInstance.toKDCInstance.snapshot 0).points j =
            gridToPoint2 (0, 0) := by
          fin_cases j <;> simp [EncodedKDCExtensionInstance.toKDCInstance, fixedNoKDCExtInstance]
        rw [hpos]
        simp [EncodedKDCExtensionInstance.toKDCInstance, fixedNoKDCExtInstance]
      · intro r' _
        have hzero : squaredRadiusSum
            ((fixedNoKDCExtInstance.toKDCInstance.snapshot 0).supportRadius
              (fun _ => some ⟨0, by decide⟩)) = 0 := by
          rw [squaredRadiusSum_eq_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [StaticDCInstance.supportRadius_some _ _ i ⟨0, by decide⟩ rfl]
          have hi0 : i = ⟨0, by decide⟩ := by
            ext; have := i.2; simp [fixedNoKDCExtInstance] at this; omega
          subst hi0
          simp [EncodedKDCExtensionInstance.toKDCInstance, fixedNoKDCExtInstance]
        rw [hzero]
        exact squaredRadiusSum_nonneg r'
  refine ⟨hvalid, ?_⟩
  rintro ⟨_, _, _, _, r, hcov, harea⟩
  obtain ⟨i, hi⟩ := (StaticDCInstance.covers_iff _ _).mp hcov ⟨1, by decide⟩
  have hi0 : i = ⟨0, by decide⟩ := by
    ext; have := i.2; simp [fixedNoKDCExtInstance] at this; omega
  subst hi0
  have hlhs :
      (fixedNoKDCExtInstance.toKDCInstance.snapshot (fixedNoKDCExtInstance.t₁ : ℝ)).centers
        ⟨0, by decide⟩ -
      (fixedNoKDCExtInstance.toKDCInstance.snapshot (fixedNoKDCExtInstance.t₁ : ℝ)).points
        ⟨1, by decide⟩ =
      gridToPoint2 (0, 0) - gridToPoint2 (10, 0) := by
    simp [EncodedKDCExtensionInstance.toKDCInstance, fixedNoKDCExtInstance]
  rw [hlhs] at hi
  have hdist : ‖gridToPoint2 (0, 0) - gridToPoint2 (10, 0)‖ ^ 2 = 100 := by
    rw [norm_gridToPoint2_sub_sq_int]; norm_num
  have hsq : 100 ≤ (r ⟨0, by decide⟩ : ℝ) ^ 2 := by
    rw [← hdist]
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hbdg : (fixedNoKDCExtInstance.budget : ℝ) = 1 := by simp [fixedNoKDCExtInstance]
  rw [hbdg, totalArea_eq_pi_mul, squaredRadiusSum_eq_sum] at harea
  have hle_sum : (r ⟨0, by decide⟩ : ℝ) ^ 2 ≤
      ∑ k : Fin fixedNoKDCExtInstance.centers.length, (r k : ℝ) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (r k : ℝ))
      (Finset.mem_univ (⟨0, by decide⟩ : Fin fixedNoKDCExtInstance.centers.length))
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

private lemma fixedNoKDCExtSqInstance_valid_and_not_mem :
    fixedNoKDCExtSqInstance.IsValidOptSupport₀ ∧ fixedNoKDCExtSqInstance ∉ KDCExtensionSq := by
  have hvalid : fixedNoKDCExtSqInstance.IsValidOptSupport₀ := by
    refine ⟨by decide, fun _ => some ⟨0, by decide⟩, ?_, ?_⟩
    · intro i
      have hi0 : i = ⟨0, by decide⟩ := by
        ext; have := i.2; simp [fixedNoKDCExtSqInstance] at this; omega
      subst hi0; rfl
    · have ht0 : (fixedNoKDCExtSqInstance.t₀ : ℝ) = 0 := by simp [fixedNoKDCExtSqInstance]
      rw [ht0, StaticDCInstance.isOptimal_iff_sqSum]
      refine ⟨?_, ?_⟩
      · rw [StaticDCInstance.covers_iff]
        intro j
        refine ⟨⟨0, by decide⟩, ?_⟩
        rw [StaticDCInstance.supportRadius_some
          (I := fixedNoKDCExtSqInstance.toKDCInstance.snapshot 0)
          (fun _ => some ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ rfl]
        have hpos : (fixedNoKDCExtSqInstance.toKDCInstance.snapshot 0).points j =
            gridToPoint2 (0, 0) := by
          fin_cases j <;>
            simp [EncodedKDCExtensionSqInstance.toKDCInstance, fixedNoKDCExtSqInstance]
        rw [hpos]
        simp [EncodedKDCExtensionSqInstance.toKDCInstance, fixedNoKDCExtSqInstance]
      · intro r' _
        have hzero : squaredRadiusSum
            ((fixedNoKDCExtSqInstance.toKDCInstance.snapshot 0).supportRadius
              (fun _ => some ⟨0, by decide⟩)) = 0 := by
          rw [squaredRadiusSum_eq_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [StaticDCInstance.supportRadius_some _ _ i ⟨0, by decide⟩ rfl]
          have hi0 : i = ⟨0, by decide⟩ := by
            ext; have := i.2; simp [fixedNoKDCExtSqInstance] at this; omega
          subst hi0
          simp [EncodedKDCExtensionSqInstance.toKDCInstance, fixedNoKDCExtSqInstance]
        rw [hzero]
        exact squaredRadiusSum_nonneg r'
  refine ⟨hvalid, ?_⟩
  rintro ⟨_, _, _, _, r, hcov, hsum⟩
  obtain ⟨i, hi⟩ := (StaticDCInstance.covers_iff _ _).mp hcov ⟨1, by decide⟩
  have hi0 : i = ⟨0, by decide⟩ := by
    ext; have := i.2; simp [fixedNoKDCExtSqInstance] at this; omega
  subst hi0
  have hlhs :
      (fixedNoKDCExtSqInstance.toKDCInstance.snapshot (fixedNoKDCExtSqInstance.t₁ : ℝ)).centers
        ⟨0, by decide⟩ -
      (fixedNoKDCExtSqInstance.toKDCInstance.snapshot (fixedNoKDCExtSqInstance.t₁ : ℝ)).points
        ⟨1, by decide⟩ =
      gridToPoint2 (0, 0) - gridToPoint2 (10, 0) := by
    simp [EncodedKDCExtensionSqInstance.toKDCInstance, fixedNoKDCExtSqInstance]
  rw [hlhs] at hi
  have hdist : ‖gridToPoint2 (0, 0) - gridToPoint2 (10, 0)‖ ^ 2 = 100 := by
    rw [norm_gridToPoint2_sub_sq_int]; norm_num
  have hsq : 100 ≤ (r ⟨0, by decide⟩ : ℝ) ^ 2 := by
    rw [← hdist]
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hbdg : (fixedNoKDCExtSqInstance.budget : ℝ) = 1 := by simp [fixedNoKDCExtSqInstance]
  rw [hbdg, squaredRadiusSum_eq_sum] at hsum
  have hle_sum : (r ⟨0, by decide⟩ : ℝ) ^ 2 ≤
      ∑ k : Fin fixedNoKDCExtSqInstance.centers.length, (r k : ℝ) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (r k : ℝ))
      (Finset.mem_univ (⟨0, by decide⟩ : Fin fixedNoKDCExtSqInstance.centers.length))
  linarith

private lemma optSupportAtOrigin_valid_nonempty (pts ctrs : List (ℤ × ℤ))
    (hpts : pts ≠ []) (hctrs : ctrs ≠ []) :
    let lifted : List ((ℤ × ℤ) × (ℤ × ℤ)) := pts.map fun p => (((0 : ℤ), (0 : ℤ)), p)
    let K : KDCInstance lifted.length ctrs.length :=
      ⟨fun j => ⟨gridToPoint2 lifted[j.1].1, gridToPoint2 lifted[j.1].2⟩,
       fun i => gridToPoint2 ctrs[i.1]⟩
    ∃ (hlen : (optSupportAtOrigin pts ctrs).length = ctrs.length)
      (A : StaticDCInstance.SupportingAssignment lifted.length ctrs.length),
      (∀ i : Fin ctrs.length,
        (optSupportAtOrigin pts ctrs)[i.1]'(lt_of_lt_of_eq i.2 hlen.symm) = (A i).map Fin.val) ∧
      (K.snapshot 0).IsOptimal ((K.snapshot 0).supportRadius A) := by
  dsimp only
  obtain ⟨y₀, i₀, hi₀, hfind, hget, hmin⟩ := closestOriginEntry_spec hctrs
  have hne_emp : pts.isEmpty = false := by
    cases pts with
    | nil => exact (hpts rfl).elim
    | cons _ _ => rfl
  have hlen : (optSupportAtOrigin pts ctrs).length = ctrs.length := by
    simp [optSupportAtOrigin, hne_emp, hfind]
  have hn : 0 < (pts.map fun p => (((0 : ℤ), (0 : ℤ)), p)).length := by
    rw [List.length_map]; exact List.length_pos_of_ne_nil hpts
  let A : StaticDCInstance.SupportingAssignment
      (pts.map fun p => (((0 : ℤ), (0 : ℤ)), p)).length ctrs.length :=
    fun i => if i = ⟨i₀, hi₀⟩ then some ⟨0, hn⟩ else none
  refine ⟨hlen, A, ?_, ?_⟩
  · intro i
    simp only [optSupportAtOrigin, hne_emp, Bool.false_eq_true, ↓reduceIte, hfind, Option.elim_some,
      List.getElem_map, List.getElem_zipIdx, zero_add]
    by_cases heq : i.1 = i₀
    · have hi_eq : i = ⟨i₀, hi₀⟩ := Fin.ext heq
      simp [A, hi_eq]
    · have hi_ne : i ≠ ⟨i₀, hi₀⟩ := fun h => heq (congrArg Fin.val h)
      simp [A, hi_ne, heq]
  · let S : StaticDCInstance (pts.map fun p => (((0 : ℤ), (0 : ℤ)), p)).length ctrs.length :=
      ⟨fun j => gridToPoint2 (pts.map fun p => (((0 : ℤ), (0 : ℤ)), p))[j.1].2,
       fun i => gridToPoint2 ctrs[i.1]⟩
    have hK_eq : KDCInstance.mk
        (fun j : Fin (pts.map fun p => (((0 : ℤ), (0 : ℤ)), p)).length =>
          ⟨gridToPoint2 (pts.map fun p => (((0 : ℤ), (0 : ℤ)), p))[j.1].1,
           gridToPoint2 (pts.map fun p => (((0 : ℤ), (0 : ℤ)), p))[j.1].2⟩)
        (fun i : Fin ctrs.length => gridToPoint2 ctrs[i.1]) = S.originLift := by
      ext j
      · simp [S, StaticDCInstance.originLift]
      · rfl
      · rfl
    rw [hK_eq]
    have hmin_norm : ∀ i : Fin ctrs.length, ‖S.centers ⟨i₀, hi₀⟩‖ ≤ ‖S.centers i‖ := by
      intro i
      dsimp only [S]
      rw [hget]
      exact norm_gridToPoint2_le_of_sqNormInt_le (hmin i)
    exact (S.originLift_snapshot_zero_optimal hn ⟨i₀, hi₀⟩ hmin_norm).2.2

/-- Every instance produced by `staticDCToKDCExtension` unconditionally satisfies the Theorem 1
promise (`0 ≤ t₀ < t₁ ≤ 1` and valid optimal static solution at `t₀`). -/
theorem staticDCToKDCExtension_valid (I : EncodedStaticDCInstance) :
    (0 : ℚ) ≤ (staticDCToKDCExtension I).t₀ ∧
    (staticDCToKDCExtension I).t₀ < (staticDCToKDCExtension I).t₁ ∧
    (staticDCToKDCExtension I).t₁ ≤ 1 ∧
    (staticDCToKDCExtension I).IsValidOptSupport₀ := by
  cases hpts : I.points.isEmpty with
  | true =>
    simp only [staticDCToKDCExtension, hpts, ↓reduceIte]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    have hlen : (optSupportAtOrigin I.points I.centers).length = I.centers.length := by
      simp [optSupportAtOrigin, hpts]
    refine ⟨hlen, fun _ => none, ?_, ?_⟩
    · intro i
      simp [optSupportAtOrigin, hpts]
    · have hS : EncodedKDCExtensionInstance.toKDCInstance
          ⟨[], I.centers, 0, 1, optSupportAtOrigin I.points I.centers, I.budget⟩ =
          (StaticDCInstance.mk (n := 0) (fun j => Fin.elim0 j)
            (fun i : Fin I.centers.length => gridToPoint2 I.centers[i.1])).originLift := by
        ext j
        · exact Fin.elim0 j
        · exact Fin.elim0 j
        · rfl
      rw [Rat.cast_zero, hS]
      exact StaticDCInstance.originLift_snapshot_zero_optimal_of_zero _
  | false =>
    cases hctrs : I.centers.isEmpty with
    | true =>
      simp only [staticDCToKDCExtension, hpts, hctrs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, fixedNoKDCExtInstance_valid_and_not_mem.1⟩
    | false =>
      simp only [staticDCToKDCExtension, hpts, hctrs, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
      have hpts' : I.points ≠ [] := fun h => by simp [h] at hpts
      have hctrs' : I.centers ≠ [] := fun h => by simp [h] at hctrs
      simpa [EncodedKDCExtensionInstance.IsValidOptSupport₀,
        EncodedKDCExtensionInstance.toKDCInstance, Rat.cast_zero] using
        optSupportAtOrigin_valid_nonempty I.points I.centers hpts' hctrs'

/-- Exact membership equivalence for `staticDCToKDCExtension` (`main.tex:482`). -/
theorem staticDCToKDCExtension_mem_iff (I : EncodedStaticDCInstance) :
    staticDCToKDCExtension I ∈ KDCExtensionArea ↔ I ∈ StaticDCArea := by
  have hval := staticDCToKDCExtension_valid I
  rw [mem_staticDCArea_iff]
  cases hpts : I.points.isEmpty with
  | true =>
    have hnil : I.points = [] := List.isEmpty_iff.mp hpts
    simp only [staticDCToKDCExtension, hpts, ↓reduceIte] at hval ⊢
    constructor
    · rintro ⟨_, _, _, _, r, _, harea⟩
      refine ⟨r, (StaticDCInstance.covers_iff _ _).mpr fun j => ?_, harea⟩
      have : j.1 < 0 := by simpa [hnil] using j.2
      omega
    · rintro ⟨r, _, harea⟩
      refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, r, ?_, harea⟩
      exact (StaticDCInstance.covers_iff _ _).mpr fun j => Fin.elim0 j
  | false =>
    cases hctrs : I.centers.isEmpty with
    | true =>
      have hcnil : I.centers = [] := List.isEmpty_iff.mp hctrs
      have hpts' : I.points ≠ [] := fun h => by simp [h] at hpts
      simp only [staticDCToKDCExtension, hpts, hctrs, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact (fixedNoKDCExtInstance_valid_and_not_mem.2 h).elim
      · rintro ⟨r, hcov, _⟩
        obtain ⟨i, _⟩ := (StaticDCInstance.covers_iff _ _).mp hcov
          ⟨0, List.length_pos_of_ne_nil hpts'⟩
        have : i.1 < 0 := by simpa [hcnil] using i.2
        omega
    | false =>
      simp only [staticDCToKDCExtension, hpts, hctrs, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      have hcov_iff : ∀ r : Fin I.centers.length → NNReal,
          ((EncodedKDCExtensionInstance.mk (I.points.map fun p => ((0, 0), p)) I.centers 0 1
            (optSupportAtOrigin I.points I.centers) I.budget).toKDCInstance.snapshot 1).Covers r ↔
          I.toStaticDCInstance.Covers r := by
        intro r
        rw [StaticDCInstance.covers_iff, StaticDCInstance.covers_iff]
        constructor
        · intro h j
          have hj := h ⟨j.1, by simp [j.2]⟩
          simpa [EncodedKDCExtensionInstance.toKDCInstance] using hj
        · intro h j
          have hj := h ⟨j.1, by simpa only [List.length_map] using j.2⟩
          simpa [EncodedKDCExtensionInstance.toKDCInstance] using hj
      constructor
      · rintro ⟨_, _, _, _, r, hcov, harea⟩
        rw [Rat.cast_one] at hcov
        exact ⟨r, (hcov_iff r).mp hcov, harea⟩
      · rintro ⟨r, hcov, harea⟩
        refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, r, ?_, harea⟩
        rw [Rat.cast_one]
        exact (hcov_iff r).mpr hcov

/-- Every instance produced by `staticDCSqToKDCExtensionSq` unconditionally satisfies the
Theorem 1 promise (`0 ≤ t₀ < t₁ ≤ 1` and valid optimal static solution at `t₀`). -/
theorem staticDCSqToKDCExtensionSq_valid (I : EncodedStaticDCSqInstance) :
    (0 : ℚ) ≤ (staticDCSqToKDCExtensionSq I).t₀ ∧
    (staticDCSqToKDCExtensionSq I).t₀ < (staticDCSqToKDCExtensionSq I).t₁ ∧
    (staticDCSqToKDCExtensionSq I).t₁ ≤ 1 ∧
    (staticDCSqToKDCExtensionSq I).IsValidOptSupport₀ := by
  cases hpts : I.points.isEmpty with
  | true =>
    simp only [staticDCSqToKDCExtensionSq, hpts, ↓reduceIte]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    have hlen : (optSupportAtOrigin I.points I.centers).length = I.centers.length := by
      simp [optSupportAtOrigin, hpts]
    refine ⟨hlen, fun _ => none, ?_, ?_⟩
    · intro i; simp [optSupportAtOrigin, hpts]
    · have hS : EncodedKDCExtensionSqInstance.toKDCInstance
          ⟨[], I.centers, 0, 1, optSupportAtOrigin I.points I.centers, I.budget⟩ =
          (StaticDCInstance.mk (n := 0) (fun j => Fin.elim0 j)
            (fun i : Fin I.centers.length => gridToPoint2 I.centers[i.1])).originLift := by
        ext j
        · exact Fin.elim0 j
        · exact Fin.elim0 j
        · rfl
      rw [Rat.cast_zero, hS]
      exact StaticDCInstance.originLift_snapshot_zero_optimal_of_zero _
  | false =>
    cases hctrs : I.centers.isEmpty with
    | true =>
      simp only [staticDCSqToKDCExtensionSq, hpts, hctrs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by decide, by decide, by decide, fixedNoKDCExtSqInstance_valid_and_not_mem.1⟩
    | false =>
      simp only [staticDCSqToKDCExtensionSq, hpts, hctrs, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
      have hpts' : I.points ≠ [] := fun h => by simp [h] at hpts
      have hctrs' : I.centers ≠ [] := fun h => by simp [h] at hctrs
      simpa [EncodedKDCExtensionSqInstance.IsValidOptSupport₀,
        EncodedKDCExtensionSqInstance.toKDCInstance, Rat.cast_zero] using
        optSupportAtOrigin_valid_nonempty I.points I.centers hpts' hctrs'

/-- Exact membership equivalence for `staticDCSqToKDCExtensionSq` (`main.tex:482`). -/
theorem staticDCSqToKDCExtensionSq_mem_iff (I : EncodedStaticDCSqInstance) :
    staticDCSqToKDCExtensionSq I ∈ KDCExtensionSq ↔ I ∈ StaticDCSq := by
  have hval := staticDCSqToKDCExtensionSq_valid I
  rw [mem_staticDCSq_iff]
  cases hpts : I.points.isEmpty with
  | true =>
    have hnil : I.points = [] := List.isEmpty_iff.mp hpts
    simp only [staticDCSqToKDCExtensionSq, hpts, ↓reduceIte] at hval ⊢
    constructor
    · rintro ⟨_, _, _, _, r, _, hsum⟩
      refine ⟨r, (StaticDCInstance.covers_iff _ _).mpr fun j => ?_, hsum⟩
      have : j.1 < 0 := by simpa [hnil] using j.2
      omega
    · rintro ⟨r, _, hsum⟩
      refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, r, ?_, hsum⟩
      exact (StaticDCInstance.covers_iff _ _).mpr fun j => Fin.elim0 j
  | false =>
    cases hctrs : I.centers.isEmpty with
    | true =>
      have hcnil : I.centers = [] := List.isEmpty_iff.mp hctrs
      have hpts' : I.points ≠ [] := fun h => by simp [h] at hpts
      simp only [staticDCSqToKDCExtensionSq, hpts, hctrs, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact (fixedNoKDCExtSqInstance_valid_and_not_mem.2 h).elim
      · rintro ⟨r, hcov, _⟩
        obtain ⟨i, _⟩ := (StaticDCInstance.covers_iff _ _).mp hcov
          ⟨0, List.length_pos_of_ne_nil hpts'⟩
        have : i.1 < 0 := by simpa [hcnil] using i.2
        omega
    | false =>
      simp only [staticDCSqToKDCExtensionSq, hpts, hctrs, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      have hcov_iff : ∀ r : Fin I.centers.length → NNReal,
          ((EncodedKDCExtensionSqInstance.mk (I.points.map fun p => ((0, 0), p)) I.centers 0 1
            (optSupportAtOrigin I.points I.centers) I.budget).toKDCInstance.snapshot 1).Covers r ↔
          I.toStaticDCInstance.Covers r := by
        intro r
        rw [StaticDCInstance.covers_iff, StaticDCInstance.covers_iff]
        constructor
        · intro h j
          have hj := h ⟨j.1, by simp [j.2]⟩
          simpa [EncodedKDCExtensionSqInstance.toKDCInstance] using hj
        · intro h j
          have hj := h ⟨j.1, by simpa only [List.length_map] using j.2⟩
          simpa [EncodedKDCExtensionSqInstance.toKDCInstance] using hj
      constructor
      · rintro ⟨_, _, _, _, r, hcov, hsum⟩
        rw [Rat.cast_one] at hcov
        exact ⟨r, (hcov_iff r).mp hcov, hsum⟩
      · rintro ⟨r, hcov, hsum⟩
        refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, r, ?_, hsum⟩
        rw [Rat.cast_one]
        exact (hcov_iff r).mpr hcov

/-! ### Polynomial-time Computability of the Theorem 1 Reductions -/

private lemma computableInPolyTime_sqNormInt :
    ComputableInPolyTime sqNormInt encPoint encIntBin := by
  unfold sqNormInt
  have hx := ComputableInPolyTime.fst encIntBin encIntBin
  have hy := ComputableInPolyTime.snd encIntBin encIntBin
  exact ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul' hx hx)
    (ComputableInPolyTime.intBin_mul' hy hy)

private lemma computableInPolyTime_closestOriginEntry :
    ComputableInPolyTime closestOriginEntry encRoute (encOption (encPair encPoint encUnary)) := by
  unfold closestOriginEntry
  have hzip : ComputableInPolyTime (fun ctrs : List Point => ctrs.zipIdx)
      encRoute (encList (encPair encPoint encUnary)) :=
    ComputableInPolyTime.zipIdx encPoint
  have hcmp : ComputableInPolyTime
      (fun q : Point × Point => decide (sqNormInt q.1 ≤ sqNormInt q.2))
      (encPair encPoint encPoint) encBool :=
    ComputableInPolyTime.intBin_le'
      (computableInPolyTime_sqNormInt.comp' (ComputableInPolyTime.fst encPoint encPoint))
      (computableInPolyTime_sqNormInt.comp' (ComputableInPolyTime.snd encPoint encPoint))
  have htest : ComputableInPolyTime
      (fun p : List Point × (Point × ℕ) =>
        p.1.all fun y' => decide (sqNormInt p.2.1 ≤ sqNormInt y'))
      (encPair encRoute (encPair encPoint encUnary)) encBool :=
    ComputableInPolyTime.allWith hcmp
      ((ComputableInPolyTime.fst encPoint encUnary).comp'
        (ComputableInPolyTime.snd encRoute (encPair encPoint encUnary)))
      (ComputableInPolyTime.fst encRoute (encPair encPoint encUnary))
  exact ComputableInPolyTime.findWithInput hzip htest

private lemma computableInPolyTime_optSupportAtOrigin :
    ComputableInPolyTime (fun p : List Point × List Point => optSupportAtOrigin p.1 p.2)
      (encPair encRoute encRoute) (encList (encOption encNat)) := by
  unfold optSupportAtOrigin
  have hpts := ComputableInPolyTime.fst encRoute encRoute
  have hctrs := ComputableInPolyTime.snd encRoute encRoute
  have hemp : ComputableInPolyTime (fun p : List Point × List Point => p.1.isEmpty)
      (encPair encRoute encRoute) encBool :=
    (ComputableInPolyTime.listIsEmpty' encPoint).comp' hpts
  have hnilBranch : ComputableInPolyTime
      (fun p : List Point × List Point => p.2.map fun _ => (none : Option ℕ))
      (encPair encRoute encRoute) (encList (encOption encNat)) :=
    ComputableInPolyTime.mapWith (encP := encUnit)
      (ComputableInPolyTime.const (none : Option ℕ))
      (ComputableInPolyTime.const ()) hctrs
  have hbody : ComputableInPolyTime
      (fun q : (List Point × List Point) × (Point × ℕ) =>
        q.1.2.zipIdx.map fun yi => if yi.2 == q.2.2 then some (0 : ℕ) else none)
      (encPair (encPair encRoute encRoute) (encPair encPoint encUnary))
      (encList (encOption encNat)) := by
    have hqctrs : ComputableInPolyTime
        (fun q : (List Point × List Point) × (Point × ℕ) => q.1.2.zipIdx)
        (encPair (encPair encRoute encRoute) (encPair encPoint encUnary))
        (encList (encPair encPoint encUnary)) :=
      (ComputableInPolyTime.zipIdx encPoint).comp'
        (hctrs.comp' (ComputableInPolyTime.fst (encPair encRoute encRoute)
          (encPair encPoint encUnary)))
    have hi0 : ComputableInPolyTime
        (fun q : (List Point × List Point) × (Point × ℕ) => q.2.2)
        (encPair (encPair encRoute encRoute) (encPair encPoint encUnary)) encUnary :=
      (ComputableInPolyTime.snd encPoint encUnary).comp'
        (ComputableInPolyTime.snd (encPair encRoute encRoute) (encPair encPoint encUnary))
    have hmapFn : ComputableInPolyTime
        (fun r : ℕ × (Point × ℕ) => if r.2.2 == r.1 then some (0 : ℕ) else none)
        (encPair encUnary (encPair encPoint encUnary)) (encOption encNat) :=
      ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_beq
          ((ComputableInPolyTime.snd encPoint encUnary).comp'
            (ComputableInPolyTime.snd encUnary (encPair encPoint encUnary)))
          (ComputableInPolyTime.fst encUnary (encPair encPoint encUnary)))
        (ComputableInPolyTime.const (some (0 : ℕ)))
        (ComputableInPolyTime.const (none : Option ℕ))
    exact ComputableInPolyTime.mapWith hmapFn hi0 hqctrs
  have helseBranch : ComputableInPolyTime
      (fun p : List Point × List Point =>
        (closestOriginEntry p.2).elim [] fun yi₀ =>
          p.2.zipIdx.map fun yi => if yi.2 == yi₀.2 then some (0 : ℕ) else none)
      (encPair encRoute encRoute) (encList (encOption encNat)) :=
    ComputableInPolyTime.optionElimWithInput
      (computableInPolyTime_closestOriginEntry.comp' hctrs)
      (ComputableInPolyTime.const []) hbody
  exact ComputableInPolyTime.ite hemp hnilBranch helseBranch

private lemma computableInPolyTime_mkKDCExt {α : Type} {encIn : α ↪ List Bool}
    {pts : α → List (Point × Point)} {ctrs : α → List Point} {t₀ t₁ : α → ℚ}
    {opt : α → List (Option ℕ)} {bdg : α → ℚ}
    (hpts : ComputableInPolyTime pts encIn (encList (encPair encPoint encPoint)))
    (hctrs : ComputableInPolyTime ctrs encIn encRoute)
    (ht0 : ComputableInPolyTime t₀ encIn encRat)
    (ht1 : ComputableInPolyTime t₁ encIn encRat)
    (hopt : ComputableInPolyTime opt encIn (encList (encOption encNat)))
    (hbdg : ComputableInPolyTime bdg encIn encRat) :
    ComputableInPolyTime
      (fun x => EncodedKDCExtensionInstance.mk (pts x) (ctrs x) (t₀ x) (t₁ x) (opt x) (bdg x))
      encIn encKDCExtensionInstance :=
  (hpts.prod (hctrs.prod (ht0.prod (ht1.prod (hopt.prod hbdg))))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_mkKDCExtSq {α : Type} {encIn : α ↪ List Bool}
    {pts : α → List (Point × Point)} {ctrs : α → List Point} {t₀ t₁ : α → ℚ}
    {opt : α → List (Option ℕ)} {bdg : α → ℕ}
    (hpts : ComputableInPolyTime pts encIn (encList (encPair encPoint encPoint)))
    (hctrs : ComputableInPolyTime ctrs encIn encRoute)
    (ht0 : ComputableInPolyTime t₀ encIn encRat)
    (ht1 : ComputableInPolyTime t₁ encIn encRat)
    (hopt : ComputableInPolyTime opt encIn (encList (encOption encNat)))
    (hbdg : ComputableInPolyTime bdg encIn encNat) :
    ComputableInPolyTime
      (fun x => EncodedKDCExtensionSqInstance.mk (pts x) (ctrs x) (t₀ x) (t₁ x) (opt x) (bdg x))
      encIn encKDCExtensionSqInstance :=
  (hpts.prod (hctrs.prod (ht0.prod (ht1.prod (hopt.prod hbdg))))).of_enc_eq fun _ => rfl

/-- `staticDCToKDCExtension` runs in deterministic polynomial time. -/
theorem computableInPolyTime_staticDCToKDCExtension :
    ComputableInPolyTime staticDCToKDCExtension encStaticDCInstance encKDCExtensionInstance := by
  unfold staticDCToKDCExtension
  have hpts := computableInPolyTime_staticDC_points
  have hctrs := computableInPolyTime_staticDC_centers
  have hbdg := computableInPolyTime_staticDC_budget
  have hopt := computableInPolyTime_optSupportAtOrigin.comp' (hpts.prod hctrs)
  have hptsEmp := (ComputableInPolyTime.listIsEmpty' encPoint).comp' hpts
  have hctrsEmp := (ComputableInPolyTime.listIsEmpty' encPoint).comp' hctrs
  have hliftedPts : ComputableInPolyTime
      (fun I : EncodedStaticDCInstance => I.points.map fun p => ((0, 0), p))
      encStaticDCInstance (encList (encPair encPoint encPoint)) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.const ((0 : ℤ), (0 : ℤ))).prod
        (ComputableInPolyTime.snd encUnit encPoint))
      (ComputableInPolyTime.const ()) hpts
  have hbranch1 := computableInPolyTime_mkKDCExt
    (ComputableInPolyTime.const []) hctrs
    (ComputableInPolyTime.const (0 : ℚ)) (ComputableInPolyTime.const (1 : ℚ)) hopt hbdg
  have hbranch3 := computableInPolyTime_mkKDCExt
    hliftedPts hctrs
    (ComputableInPolyTime.const (0 : ℚ)) (ComputableInPolyTime.const (1 : ℚ)) hopt hbdg
  exact ComputableInPolyTime.ite hptsEmp hbranch1
    (ComputableInPolyTime.ite hctrsEmp (ComputableInPolyTime.const fixedNoKDCExtInstance) hbranch3)

/-- `staticDCSqToKDCExtensionSq` runs in deterministic polynomial time. -/
theorem computableInPolyTime_staticDCSqToKDCExtensionSq :
    ComputableInPolyTime staticDCSqToKDCExtensionSq
      encStaticDCSqInstance encKDCExtensionSqInstance := by
  unfold staticDCSqToKDCExtensionSq
  have hpts := computableInPolyTime_staticDCSq_points
  have hctrs := computableInPolyTime_staticDCSq_centers
  have hbdg := computableInPolyTime_staticDCSq_budget
  have hopt := computableInPolyTime_optSupportAtOrigin.comp' (hpts.prod hctrs)
  have hptsEmp := (ComputableInPolyTime.listIsEmpty' encPoint).comp' hpts
  have hctrsEmp := (ComputableInPolyTime.listIsEmpty' encPoint).comp' hctrs
  have hliftedPts : ComputableInPolyTime
      (fun I : EncodedStaticDCSqInstance => I.points.map fun p => ((0, 0), p))
      encStaticDCSqInstance (encList (encPair encPoint encPoint)) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.const ((0 : ℤ), (0 : ℤ))).prod
        (ComputableInPolyTime.snd encUnit encPoint))
      (ComputableInPolyTime.const ()) hpts
  have hbranch1 := computableInPolyTime_mkKDCExtSq
    (ComputableInPolyTime.const []) hctrs
    (ComputableInPolyTime.const (0 : ℚ)) (ComputableInPolyTime.const (1 : ℚ)) hopt hbdg
  have hbranch3 := computableInPolyTime_mkKDCExtSq
    hliftedPts hctrs
    (ComputableInPolyTime.const (0 : ℚ)) (ComputableInPolyTime.const (1 : ℚ)) hopt hbdg
  exact ComputableInPolyTime.ite hptsEmp hbranch1
    (ComputableInPolyTime.ite hctrsEmp (ComputableInPolyTime.const fixedNoKDCExtSqInstance)
      hbranch3)

/-- `StaticDCArea` reduces in polynomial time to `KDCExtensionArea`. -/
theorem polyTimeReducible_staticDCArea_kdcExtensionArea :
    PolyTimeReducible encStaticDCInstance encKDCExtensionInstance StaticDCArea KDCExtensionArea :=
  ⟨staticDCToKDCExtension, computableInPolyTime_staticDCToKDCExtension,
    fun I => (staticDCToKDCExtension_mem_iff I).symm⟩

/-- `StaticDCSq` reduces in polynomial time to `KDCExtensionSq`. -/
theorem polyTimeReducible_staticDCSq_kdcExtensionSq :
    PolyTimeReducible encStaticDCSqInstance encKDCExtensionSqInstance StaticDCSq KDCExtensionSq :=
  ⟨staticDCSqToKDCExtensionSq, computableInPolyTime_staticDCSqToKDCExtensionSq,
    fun I => (staticDCSqToKDCExtensionSq_mem_iff I).symm⟩

/-- **Theorem 1 (`main.tex:473-483`)**: Given a KDC instance `I = (𝒫, 𝒴)`, a cost bound `c`, and
an optimal solution for the static instance at time `t₀`, determining whether there exists an
assignment of radii at a later time `t₁ > t₀` covering all points with total disk area at most `c`
is NP-hard. Proved unconditionally under standard Lean axioms. -/
theorem kdcExtensionArea_npHard :
    NPHard encKDCExtensionInstance KDCExtensionArea :=
  staticDCArea_npHard.trans polyTimeReducible_staticDCArea_kdcExtensionArea

/-- **Theorem 1 (`main.tex:473-483`, squared-radius-sum companion)**: NP-hardness of extending an
optimal static KDC solution at `t₀` to a later time `t₁ > t₀` under the squared-radius-sum cost
`∑ rᵢ² ≤ c`. Proved unconditionally under standard Lean axioms. -/
theorem kdcExtensionSq_npHard :
    NPHard encKDCExtensionSqInstance KDCExtensionSq :=
  staticDCSq_npHard.trans polyTimeReducible_staticDCSq_kdcExtensionSq

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity and non-triviality of `KDCExtensionArea` (Theorem 1): concrete `n = 2, m = 2`
moving instances both satisfying the full Theorem 1 promise (`0 ≤ t₀ < t₁ ≤ 1`, valid optimal
static solution at `t₀`), one YES instance and one NO instance. -/
theorem nonvacuity_kdcExtensionArea :
    ∃ I_yes I_no : EncodedKDCExtensionInstance,
      I_yes.points.length = 2 ∧ I_yes.centers.length = 2 ∧
      I_yes ∈ KDCExtensionArea ∧
      I_no.points.length = 2 ∧ I_no.centers.length = 2 ∧
      (0 : ℚ) ≤ I_no.t₀ ∧ I_no.t₀ < I_no.t₁ ∧ I_no.t₁ ≤ 1 ∧
      I_no.IsValidOptSupport₀ ∧ I_no ∉ KDCExtensionArea := by
  let S_yes : EncodedStaticDCInstance := ⟨[(1, 0), (5, 0)], [(0, 0), (4, 0)], 7⟩
  let S_no : EncodedStaticDCInstance := ⟨[(1, 0), (5, 0)], [(0, 0), (4, 0)], 6⟩
  refine ⟨staticDCToKDCExtension S_yes, staticDCToKDCExtension S_no,
    by decide, by decide, ?_, by decide, by decide, ?_⟩
  · rw [staticDCToKDCExtension_mem_iff, mem_staticDCArea_iff]
    refine ⟨fun _ => 1, ?_, ?_⟩
    · rw [StaticDCInstance.covers_iff]
      intro j
      fin_cases j
      · refine ⟨⟨0, by decide⟩, ?_⟩
        have h : ‖gridToPoint2 (0, 0) - gridToPoint2 (1, 0)‖ = 1 :=
          (norm_gridToPoint2_sub_eq_one_iff _ _).mpr (by norm_num)
        simpa [S_yes] using le_of_eq h
      · refine ⟨⟨1, by decide⟩, ?_⟩
        have h : ‖gridToPoint2 (4, 0) - gridToPoint2 (5, 0)‖ = 1 :=
          (norm_gridToPoint2_sub_eq_one_iff _ _).mpr (by norm_num)
        simpa [S_yes] using le_of_eq h
    · rw [totalArea_eq_pi_mul, squaredRadiusSum_eq_sum]
      change Real.pi * ∑ _ : Fin 2, ((1 : NNReal) : ℝ) ^ 2 ≤ ((7 : ℚ) : ℝ)
      rw [Fin.sum_univ_two]
      simp only [NNReal.coe_one, one_pow, Rat.cast_ofNat]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      linarith
  · have hval := staticDCToKDCExtension_valid S_no
    refine ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, ?_⟩
    rw [staticDCToKDCExtension_mem_iff, mem_staticDCArea_iff]
    rintro ⟨r, hcov, harea⟩
    have hc0 := (StaticDCInstance.covers_iff _ _).mp hcov ⟨0, by decide⟩
    have hc1 := (StaticDCInstance.covers_iff _ _).mp hcov ⟨1, by decide⟩
    obtain ⟨i0, hi0⟩ := hc0
    obtain ⟨i1, hi1⟩ := hc1
    have hsq_ge : (2 : ℝ) ≤ squaredRadiusSum r := by
      rw [squaredRadiusSum_eq_sum]
      change (2 : ℝ) ≤ ∑ i : Fin 2, (r i : ℝ) ^ 2
      rw [Fin.sum_univ_two]
      fin_cases i0 <;> fin_cases i1
      · have h5 : ‖gridToPoint2 (0, 0) - gridToPoint2 (5, 0)‖ ^ 2 = 25 := by
          rw [norm_gridToPoint2_sub_sq_int]; norm_num
        simp only [EncodedStaticDCInstance.toStaticDCInstance_centers,
          EncodedStaticDCInstance.toStaticDCInstance_points, S_no,
          List.getElem_cons_zero, List.getElem_cons_succ] at hi1
        have hle : 25 ≤ (r (0 : Fin 2) : ℝ) ^ 2 := by
          rw [← h5]; exact pow_le_pow_left₀ (norm_nonneg _) hi1 2
        linarith [sq_nonneg (r (1 : Fin 2) : ℝ)]
      · have h1 : ‖gridToPoint2 (0, 0) - gridToPoint2 (1, 0)‖ ^ 2 = 1 := by
          rw [norm_gridToPoint2_sub_sq_int]; norm_num
        have h2 : ‖gridToPoint2 (4, 0) - gridToPoint2 (5, 0)‖ ^ 2 = 1 := by
          rw [norm_gridToPoint2_sub_sq_int]; norm_num
        simp only [EncodedStaticDCInstance.toStaticDCInstance_centers,
          EncodedStaticDCInstance.toStaticDCInstance_points, S_no,
          List.getElem_cons_zero, List.getElem_cons_succ] at hi0 hi1
        have hle0 : 1 ≤ (r (0 : Fin 2) : ℝ) ^ 2 := by
          rw [← h1]; exact pow_le_pow_left₀ (norm_nonneg _) hi0 2
        have hle1 : 1 ≤ (r (1 : Fin 2) : ℝ) ^ 2 := by
          rw [← h2]; exact pow_le_pow_left₀ (norm_nonneg _) hi1 2
        linarith
      · have h1 : ‖gridToPoint2 (4, 0) - gridToPoint2 (1, 0)‖ ^ 2 = 9 := by
          rw [norm_gridToPoint2_sub_sq_int]; norm_num
        simp only [EncodedStaticDCInstance.toStaticDCInstance_centers,
          EncodedStaticDCInstance.toStaticDCInstance_points, S_no,
          List.getElem_cons_zero, List.getElem_cons_succ] at hi0
        have hle : 9 ≤ (r (1 : Fin 2) : ℝ) ^ 2 := by
          rw [← h1]; exact pow_le_pow_left₀ (norm_nonneg _) hi0 2
        linarith [sq_nonneg (r (0 : Fin 2) : ℝ)]
      · have h1 : ‖gridToPoint2 (4, 0) - gridToPoint2 (1, 0)‖ ^ 2 = 9 := by
          rw [norm_gridToPoint2_sub_sq_int]; norm_num
        simp only [EncodedStaticDCInstance.toStaticDCInstance_centers,
          EncodedStaticDCInstance.toStaticDCInstance_points, S_no,
          List.getElem_cons_zero, List.getElem_cons_succ] at hi0
        have hle : 9 ≤ (r (1 : Fin 2) : ℝ) ^ 2 := by
          rw [← h1]; exact pow_le_pow_left₀ (norm_nonneg _) hi0 2
        linarith [sq_nonneg (r (0 : Fin 2) : ℝ)]
    rw [totalArea_eq_pi_mul] at harea
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    simp only [S_no, Rat.cast_ofNat] at harea
    nlinarith

/-- Non-vacuity of the Section 5 stationary DC IP formulation and nearest-neighbor heuristic on a
non-degenerate `n = 2, m = 2` Euclidean instance. -/
theorem nonvacuity_staticDC_ip_and_nn :
    ∃ (I : StaticDCInstance 2 2) (x : Fin 2 × Fin 2 → Bool),
      I.IPFeasible x ∧ I.Covers (I.ipInducedRadius x) ∧
      I.Covers (I.objectRadius (I.nearestCenter (by omega))) := by
  let I : StaticDCInstance 2 2 :=
    ⟨![mkPoint2 1 0, mkPoint2 5 0], ![mkPoint2 0 0, mkPoint2 4 0]⟩
  have hcov1 : I.Covers (fun _ => 1) := by
    rw [StaticDCInstance.covers_iff]
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      change ‖I.centers 0 - I.points 0‖ ≤ (1 : ℝ)
      have hsq : ‖I.centers 0 - I.points 0‖ ^ 2 = 1 := by
        simp only [I, Matrix.cons_val_zero]; rw [norm_mkPoint2_sub_sq]; norm_num
      nlinarith [norm_nonneg (I.centers 0 - I.points 0)]
    · refine ⟨1, ?_⟩
      change ‖I.centers 1 - I.points 1‖ ≤ (1 : ℝ)
      have hsq : ‖I.centers 1 - I.points 1‖ ^ 2 = 1 := by
        simp only [I, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [norm_mkPoint2_sub_sq]; norm_num
      nlinarith [norm_nonneg (I.centers 1 - I.points 1)]
  obtain ⟨x, hfeas, _⟩ := I.exists_ipFeasible_le_of_covers hcov1
  exact ⟨I, x, hfeas, (I.covers_of_ipFeasible hfeas).1, I.nearestNeighbor_covers (by omega)⟩

/-- Non-vacuity of Lemmas 1 and 2 (`mem_supportChangeEvents_of_eq` and
`mem_handoverEventsNonempty_of_eq`) on a concrete `n = 2, m = 2` moving instance with genuine
crossing event at `t = 1 / 2 ∈ [0, 1]`. -/
theorem nonvacuity_events_lemmas :
    ∃ (I : KDCInstance 2 2),
      (1 / 2 : ℝ) ∈ I.supportChangeEvents ∧ (1 / 2 : ℝ) ∈ I.handoverEventsNonempty := by
  let I : KDCInstance 2 2 :=
    ⟨![⟨mkPoint2 0 0, mkPoint2 2 0⟩, ⟨mkPoint2 2 0, mkPoint2 0 0⟩],
     ![mkPoint2 0 0, mkPoint2 2 0]⟩
  have hpos0 : ∀ s : ℝ, (I.points 0).pos s = mkPoint2 (2 * s) 0 := by
    intro s; ext c; fin_cases c <;> simp [I, MovingPoint.pos_apply]; ring
  have hpos1 : ∀ s : ℝ, (I.points 1).pos s = mkPoint2 (2 - 2 * s) 0 := by
    intro s; ext c; fin_cases c <;> simp [I, MovingPoint.pos_apply]; ring
  have hdist00 : ∀ s : ℝ, ‖I.centers 0 - (I.points 0).pos s‖ ^ 2 = (2 * s) ^ 2 := by
    intro s; rw [hpos0 s]; simp only [I, Matrix.cons_val_zero]; rw [norm_mkPoint2_sub_sq]; ring
  have hdist01 : ∀ s : ℝ, ‖I.centers 0 - (I.points 1).pos s‖ ^ 2 = (2 - 2 * s) ^ 2 := by
    intro s; rw [hpos1 s]; simp only [I, Matrix.cons_val_zero]; rw [norm_mkPoint2_sub_sq]; ring
  have hdist10 : ∀ s : ℝ, ‖I.centers 1 - (I.points 0).pos s‖ ^ 2 = (2 - 2 * s) ^ 2 := by
    intro s; rw [hpos0 s]; simp only [I, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [norm_mkPoint2_sub_sq]; ring
  have hdist11 : ∀ s : ℝ, ‖I.centers 1 - (I.points 1).pos s‖ ^ 2 = (2 * s) ^ 2 := by
    intro s; rw [hpos1 s]; simp only [I, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [norm_mkPoint2_sub_sq]; ring
  refine ⟨I, ?_, ?_⟩
  · exact I.mem_supportChangeEvents_of_eq (i := 0) (j₁ := 0) (j₂ := 1) (t := 1 / 2)
      (by norm_num) (by norm_num)
      (by rw [hdist00, hdist01]; norm_num)
      (fun h => by have := h 0; rw [hdist00, hdist01] at this; norm_num at this)
  · exact I.mem_handoverEventsNonempty_of_eq (i₁ := 0) (i₂ := 1) (by decide)
      (j₁ := 0) (j₂ := 1) (j₃ := 1) (t := 1 / 2)
      (by norm_num) (by norm_num)
      (by rw [hdist01, hdist11, hdist00]; norm_num)
      (fun h => by have := h 0; rw [hdist01, hdist11, hdist00] at this; norm_num at this)

/-- Non-vacuity of Lemma 3 (`IterativeTrace.terminates`, `terminates_by_lowerEnvelope_pieces`) and
`exact_optimal_of_shouldStop` on a non-degenerate `n = 2, m = 2` moving instance with strictly
positive peak area and an exact-IP `IterativeTrace`. -/
theorem nonvacuity_iterativeTrace_exact :
    ∃ (I : KDCInstance 2 2) (T : I.IterativeTrace (by omega)),
      T.IsExact ∧ T.gap = 0 ∧ 0 < T.peakVal 0 := by
  let I : KDCInstance 2 2 :=
    ⟨![⟨mkPoint2 1 0, mkPoint2 2 0⟩, ⟨mkPoint2 11 0, mkPoint2 12 0⟩],
     ![mkPoint2 0 0, mkPoint2 10 0]⟩
  have hpos0 : ∀ t : ℝ, (I.points 0).pos t = mkPoint2 (1 + t) 0 := by
    intro t; ext c; fin_cases c <;> simp [I, MovingPoint.pos_apply]; ring
  have hpos1 : ∀ t : ℝ, (I.points 1).pos t = mkPoint2 (11 + t) 0 := by
    intro t; ext c; fin_cases c <;> simp [I, MovingPoint.pos_apply]; ring
  have hd00 : ∀ t : ℝ, ‖I.centers 0 - (I.points 0).pos t‖ ^ 2 = (1 + t) ^ 2 := by
    intro t; rw [hpos0 t]; simp only [I, Matrix.cons_val_zero]; rw [norm_mkPoint2_sub_sq]; ring
  have hd01 : ∀ t : ℝ, ‖I.centers 0 - (I.points 1).pos t‖ ^ 2 = (11 + t) ^ 2 := by
    intro t; rw [hpos1 t]; simp only [I, Matrix.cons_val_zero]; rw [norm_mkPoint2_sub_sq]; ring
  have hd10 : ∀ t : ℝ, ‖I.centers 1 - (I.points 0).pos t‖ ^ 2 = (9 - t) ^ 2 := by
    intro t; rw [hpos0 t]; simp only [I, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [norm_mkPoint2_sub_sq]; ring
  have hd11 : ∀ t : ℝ, ‖I.centers 1 - (I.points 1).pos t‖ ^ 2 = (1 + t) ^ 2 := by
    intro t; rw [hpos1 t]; simp only [I, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [norm_mkPoint2_sub_sq]; ring
  let σ₀ : Fin 2 → Fin 2 := id
  have hext_eq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      I.extendedAreaAt σ₀ t = Real.pi * (2 * (1 + t) ^ 2) := by
    intro t ht0 _
    rw [KDCInstance.extendedAreaAt_eq, totalArea_eq_pi_mul, squaredRadiusSum_eq_sum,
      Fin.sum_univ_two]
    have hr0 : ((I.extendedRadiusAt σ₀ t 0 : ℝ)) ^ 2 = (1 + t) ^ 2 := by
      rw [KDCInstance.extendedRadiusAt_apply]
      have hfilt : (Finset.univ.filter fun j : Fin 2 => σ₀ j = 0) = {0} := by decide
      rw [hfilt, Finset.sup_singleton]
      exact hd00 t
    have hr1 : ((I.extendedRadiusAt σ₀ t 1 : ℝ)) ^ 2 = (1 + t) ^ 2 := by
      rw [KDCInstance.extendedRadiusAt_apply]
      have hfilt : (Finset.univ.filter fun j : Fin 2 => σ₀ j = 1) = {1} := by decide
      rw [hfilt, Finset.sup_singleton]
      exact hd11 t
    rw [hr0, hr1]; ring
  have hopt_at : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      I.extendedAreaAt σ₀ t = I.lowerEnvelope (by omega) t := by
    intro t ht0 ht1
    refine le_antisymm ?_ (I.lowerEnvelope_le_extendedAreaAt (by omega) σ₀ t)
    rw [I.le_lowerEnvelope_iff]
    intro σ
    rw [hext_eq t ht0 ht1, KDCInstance.extendedAreaAt_eq, totalArea_eq_pi_mul]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rw [squaredRadiusSum_eq_sum, Fin.sum_univ_two]
    have hcov0 : ‖I.centers (σ 0) - (I.points 0).pos t‖ ≤ (I.extendedRadiusAt σ t (σ 0) : ℝ) := by
      rw [KDCInstance.extendedRadiusAt_apply]
      have hmem : (0 : Fin 2) ∈ Finset.univ.filter (fun k : Fin 2 => σ k = σ 0) := by simp
      exact Finset.le_sup
        (f := fun k => (⟨‖I.centers (σ 0) - (I.points k).pos t‖, norm_nonneg _⟩ : NNReal)) hmem
    have hcov1 : ‖I.centers (σ 1) - (I.points 1).pos t‖ ≤ (I.extendedRadiusAt σ t (σ 1) : ℝ) := by
      rw [KDCInstance.extendedRadiusAt_apply]
      have hmem : (1 : Fin 2) ∈ Finset.univ.filter (fun k : Fin 2 => σ k = σ 1) := by simp
      exact Finset.le_sup
        (f := fun k => (⟨‖I.centers (σ 1) - (I.points k).pos t‖, norm_nonneg _⟩ : NNReal)) hmem
    have h00 := hd00 t; have h01 := hd01 t; have h10 := hd10 t; have h11 := hd11 t
    cases hσ0 : σ 0 using Fin.cases with
    | zero =>
      cases hσ1 : σ 1 using Fin.cases with
      | zero =>
        rw [hσ1] at hcov1
        have hle1 : (11 + t) ^ 2 ≤ (I.extendedRadiusAt σ t 0 : ℝ) ^ 2 := by
          rw [← h01]; exact pow_le_pow_left₀ (norm_nonneg _) hcov1 2
        nlinarith [sq_nonneg (I.extendedRadiusAt σ t 1 : ℝ)]
      | succ s1 =>
        have hs1 : s1 = 0 := Subsingleton.elim _ _
        subst hs1
        rw [hσ0] at hcov0; rw [hσ1] at hcov1
        change ‖I.centers 1 - (I.points 1).pos t‖ ≤ (I.extendedRadiusAt σ t 1 : ℝ) at hcov1
        have hle0 : (1 + t) ^ 2 ≤ (I.extendedRadiusAt σ t 0 : ℝ) ^ 2 := by
          rw [← h00]; exact pow_le_pow_left₀ (norm_nonneg _) hcov0 2
        have hle1 : (1 + t) ^ 2 ≤ (I.extendedRadiusAt σ t 1 : ℝ) ^ 2 := by
          rw [← h11]; exact pow_le_pow_left₀ (norm_nonneg _) hcov1 2
        linarith
    | succ s0 =>
      have hs0 : s0 = 0 := Subsingleton.elim _ _
      subst hs0
      rw [hσ0] at hcov0
      change ‖I.centers 1 - (I.points 0).pos t‖ ≤ (I.extendedRadiusAt σ t 1 : ℝ) at hcov0
      have hle0 : (9 - t) ^ 2 ≤ (I.extendedRadiusAt σ t 1 : ℝ) ^ 2 := by
        rw [← h10]; exact pow_le_pow_left₀ (norm_nonneg _) hcov0 2
      nlinarith [sq_nonneg (I.extendedRadiusAt σ t 0 : ℝ)]
  let T : I.IterativeTrace (by omega) :=
    { gap := 0
      gap_nonneg := le_rfl
      curCost := fun _ t => I.extendedAreaAt σ₀ t
      peakTime := fun _ => 1
      peakTime_mem := fun _ => ⟨by norm_num, le_rfl⟩
      peakTime_max := fun _ t ht0 ht1 => by
        rw [hext_eq t ht0 ht1, hext_eq 1 (by norm_num) le_rfl]
        refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
        nlinarith
      curCost_ge_lowerEnvelope := fun _ t _ _ => I.lowerEnvelope_le_extendedAreaAt (by omega) σ₀ t
      staticAssign := fun _ => σ₀
      lowerBound := fun _ => I.lowerEnvelope (by omega) 1
      lowerBound_le_opt := fun _ S => I.lowerEnvelope_le_peakArea (by omega) S (by norm_num) le_rfl
      update_le := fun _ _ _ _ _ _ => le_min le_rfl le_rfl }
  refine ⟨I, T, ?_, rfl, ?_⟩
  · rw [KDCInstance.IterativeTrace.isExact_iff]
    intro k
    exact hopt_at 1 (by norm_num) le_rfl
  · rw [KDCInstance.IterativeTrace.peakVal_eq]
    dsimp only [T]
    rw [hext_eq 1 (by norm_num) le_rfl]
    positivity

end

end Papers.arxiv_2603_05286
