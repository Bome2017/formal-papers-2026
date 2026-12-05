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

public import Papers.arxiv_2603_05286.PlanarLayout
public import Papers.arxiv_2603_05286.PiApprox
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Geometry.Orthogonal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat

import CslibFrontier.Computability.Complexity.Problems.PlanarThreeSATThree
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Geometry.Orthogonal.Subdivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.PolyTime.Graph.OrthogonalRoutes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unconditional NP-Hardness of Stationary Disk Covering (DC)

Proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
that Stationary Disk Covering (Alt et al., 2006) is NP-hard under both the squared-radius-sum
objective (`StaticDCSq`) and the exact total-disk-area objective (`StaticDCArea`), by reducing
`Cslib.Complexity.ThreeSAT` via `Cslib.Complexity.toDrawnPlanarThreeSAT`, `PlanarLayout`, and
`PiApprox`.

## Main definitions

- `EncodedStaticDCSqInstance`, `encStaticDCSqInstance`, `StaticDCSq`: binary-encoded Stationary
  DC decision problem with integer squared-radius-sum budget.
- `EncodedStaticDCInstance`, `encStaticDCInstance`, `StaticDCArea`: binary-encoded Stationary
  DC decision problem with rational total-disk-area budget `∑ π rᵢ² ≤ c`.
- `threeSATToStaticDCSq`, `staticDCSqToStaticDCArea`: polynomial-time Karp reductions.

## Main results

- `staticDCSq_npHard`: `NPHard encStaticDCSqInstance StaticDCSq`.
- `staticDCArea_npHard`: `NPHard encStaticDCInstance StaticDCArea`.
-/

namespace Papers.arxiv_2603_05286

public section

open Cslib.Logic.PL Cslib.Complexity Cslib.Orthogonal Turing.MultiTapeTM

/-! ### Discrete encodings and decision languages for Stationary Disk Covering -/

/-- A binary-encoded Stationary Disk Cover instance with integer grid coordinates and an integer
upper bound on the sum of squared disk radii `∑ rᵢ²`. -/
@[ext] structure EncodedStaticDCSqInstance where
  /-- Integer-grid locations of objects `P`. -/
  points : List (ℤ × ℤ)
  /-- Integer-grid locations of stationary centers `Y`. -/
  centers : List (ℤ × ℤ)
  /-- Integer upper bound on `∑ rᵢ²`. -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A binary-encoded Stationary Disk Cover instance with integer grid coordinates and a rational
upper bound on the total disk area `∑ π rᵢ²`. -/
@[ext] structure EncodedStaticDCInstance where
  /-- Integer-grid locations of objects `P`. -/
  points : List (ℤ × ℤ)
  /-- Integer-grid locations of stationary centers `Y`. -/
  centers : List (ℤ × ℤ)
  /-- Rational upper bound `c` on `∑ π rᵢ²`. -/
  budget : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Continuous Euclidean `StaticDCInstance` associated with `EncodedStaticDCSqInstance`. -/
noncomputable def EncodedStaticDCSqInstance.toStaticDCInstance
    (I : EncodedStaticDCSqInstance) : StaticDCInstance I.points.length I.centers.length where
  points j := gridToPoint2 I.points[j.1]
  centers i := gridToPoint2 I.centers[i.1]

@[simp] theorem EncodedStaticDCSqInstance.toStaticDCInstance_points
    (I : EncodedStaticDCSqInstance) (j : Fin I.points.length) :
    I.toStaticDCInstance.points j = gridToPoint2 I.points[j.1] := by
  rfl

@[simp] theorem EncodedStaticDCSqInstance.toStaticDCInstance_centers
    (I : EncodedStaticDCSqInstance) (i : Fin I.centers.length) :
    I.toStaticDCInstance.centers i = gridToPoint2 I.centers[i.1] := by
  rfl

/-- Continuous Euclidean `StaticDCInstance` associated with `EncodedStaticDCInstance`. -/
noncomputable def EncodedStaticDCInstance.toStaticDCInstance
    (I : EncodedStaticDCInstance) : StaticDCInstance I.points.length I.centers.length where
  points j := gridToPoint2 I.points[j.1]
  centers i := gridToPoint2 I.centers[i.1]

@[simp] theorem EncodedStaticDCInstance.toStaticDCInstance_points
    (I : EncodedStaticDCInstance) (j : Fin I.points.length) :
    I.toStaticDCInstance.points j = gridToPoint2 I.points[j.1] := by
  rfl

@[simp] theorem EncodedStaticDCInstance.toStaticDCInstance_centers
    (I : EncodedStaticDCInstance) (i : Fin I.centers.length) :
    I.toStaticDCInstance.centers i = gridToPoint2 I.centers[i.1] := by
  rfl

/-- Standard binary bitstring encoding of `EncodedStaticDCSqInstance`. -/
def encStaticDCSqInstance : EncodedStaticDCSqInstance ↪ List Bool :=
  ⟨fun I => encPair encRoute (encPair encRoute encNat) (I.points, (I.centers, I.budget)),
   fun a b h => by
     have hp := (encPair encRoute (encPair encRoute encNat)).injective h
     exact EncodedStaticDCSqInstance.ext (congrArg Prod.fst hp)
       (congrArg (fun x => x.2.1) hp) (congrArg (fun x => x.2.2) hp)⟩

/-- Standard binary bitstring encoding of `EncodedStaticDCInstance`. -/
def encStaticDCInstance : EncodedStaticDCInstance ↪ List Bool :=
  ⟨fun I => encPair encRoute (encPair encRoute encRat) (I.points, (I.centers, I.budget)),
   fun a b h => by
     have hp := (encPair encRoute (encPair encRoute encRat)).injective h
     exact EncodedStaticDCInstance.ext (congrArg Prod.fst hp)
       (congrArg (fun x => x.2.1) hp) (congrArg (fun x => x.2.2) hp)⟩

/-- Decision language for Stationary DC under the squared-radius-sum objective `∑ rᵢ² ≤ budget`. -/
def StaticDCSq : Set EncodedStaticDCSqInstance :=
  {I | ∃ r : Fin I.centers.length → NNReal,
    I.toStaticDCInstance.Covers r ∧ squaredRadiusSum r ≤ (I.budget : ℝ)}

theorem mem_staticDCSq_iff (I : EncodedStaticDCSqInstance) :
    I ∈ StaticDCSq ↔ ∃ r : Fin I.centers.length → NNReal,
      I.toStaticDCInstance.Covers r ∧ squaredRadiusSum r ≤ (I.budget : ℝ) := by
  rfl

/-- Decision language for Stationary DC under the exact total-disk-area objective
`∑ π rᵢ² ≤ budget`. -/
def StaticDCArea : Set EncodedStaticDCInstance :=
  {I | ∃ r : Fin I.centers.length → NNReal,
    I.toStaticDCInstance.Covers r ∧ totalArea r ≤ (I.budget : ℝ)}

theorem mem_staticDCArea_iff (I : EncodedStaticDCInstance) :
    I ∈ StaticDCArea ↔ ∃ r : Fin I.centers.length → NNReal,
      I.toStaticDCInstance.Covers r ∧ totalArea r ≤ (I.budget : ℝ) := by
  rfl

/-! ### Encoding projection/constructor PolyTime helpers -/

theorem computableInPolyTime_mkStaticDCSq {α : Type} {encIn : α ↪ List Bool}
    {pts ctrs : α → List (ℤ × ℤ)} {bdg : α → ℕ}
    (hpts : ComputableInPolyTime pts encIn encRoute)
    (hctrs : ComputableInPolyTime ctrs encIn encRoute)
    (hbdg : ComputableInPolyTime bdg encIn encNat) :
    ComputableInPolyTime (fun x => EncodedStaticDCSqInstance.mk (pts x) (ctrs x) (bdg x))
      encIn encStaticDCSqInstance :=
  (hpts.prod (hctrs.prod hbdg)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_mkStaticDC {α : Type} {encIn : α ↪ List Bool}
    {pts ctrs : α → List (ℤ × ℤ)} {bdg : α → ℚ}
    (hpts : ComputableInPolyTime pts encIn encRoute)
    (hctrs : ComputableInPolyTime ctrs encIn encRoute)
    (hbdg : ComputableInPolyTime bdg encIn encRat) :
    ComputableInPolyTime (fun x => EncodedStaticDCInstance.mk (pts x) (ctrs x) (bdg x))
      encIn encStaticDCInstance :=
  (hpts.prod (hctrs.prod hbdg)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_staticDCSq_points :
    ComputableInPolyTime EncodedStaticDCSqInstance.points encStaticDCSqInstance encRoute :=
  (ComputableInPolyTime.of_eq (f := fun I : EncodedStaticDCSqInstance =>
    (I.points, (I.centers, I.budget)))
    (encIn := encStaticDCSqInstance)
    (encOut := encPair encRoute (encPair encRoute encNat)) fun _ => rfl).fst'

theorem computableInPolyTime_staticDCSq_centers :
    ComputableInPolyTime EncodedStaticDCSqInstance.centers encStaticDCSqInstance encRoute :=
  (ComputableInPolyTime.of_eq (f := fun I : EncodedStaticDCSqInstance =>
    (I.points, (I.centers, I.budget)))
    (encIn := encStaticDCSqInstance)
    (encOut := encPair encRoute (encPair encRoute encNat)) fun _ => rfl).snd'.fst'

theorem computableInPolyTime_staticDCSq_budget :
    ComputableInPolyTime EncodedStaticDCSqInstance.budget encStaticDCSqInstance encNat :=
  (ComputableInPolyTime.of_eq (f := fun I : EncodedStaticDCSqInstance =>
    (I.points, (I.centers, I.budget)))
    (encIn := encStaticDCSqInstance)
    (encOut := encPair encRoute (encPair encRoute encNat)) fun _ => rfl).snd'.snd'

theorem computableInPolyTime_staticDC_points :
    ComputableInPolyTime EncodedStaticDCInstance.points encStaticDCInstance encRoute :=
  (ComputableInPolyTime.of_eq (f := fun I : EncodedStaticDCInstance =>
    (I.points, (I.centers, I.budget)))
    (encIn := encStaticDCInstance)
    (encOut := encPair encRoute (encPair encRoute encRat)) fun _ => rfl).fst'

theorem computableInPolyTime_staticDC_centers :
    ComputableInPolyTime EncodedStaticDCInstance.centers encStaticDCInstance encRoute :=
  (ComputableInPolyTime.of_eq (f := fun I : EncodedStaticDCInstance =>
    (I.points, (I.centers, I.budget)))
    (encIn := encStaticDCInstance)
    (encOut := encPair encRoute (encPair encRoute encRat)) fun _ => rfl).snd'.fst'

theorem computableInPolyTime_staticDC_budget :
    ComputableInPolyTime EncodedStaticDCInstance.budget encStaticDCInstance encRat :=
  (ComputableInPolyTime.of_eq (f := fun I : EncodedStaticDCInstance =>
    (I.points, (I.centers, I.budget)))
    (encIn := encStaticDCInstance)
    (encOut := encPair encRoute (encPair encRoute encRat)) fun _ => rfl).snd'.snd'

/-! ### Reduction `ThreeSAT ≤_p StaticDCSq` -/

/-- Canonical YES gadget instance (`1` point covered at unit distance, budget `1`). -/
def fixedYesSqInstance : EncodedStaticDCSqInstance :=
  ⟨[(0, 0)], [(1, 0)], 1⟩

/-- Canonical NO gadget instance (`(0, 0)` and `(10, 0)` from center `(0, 0)`, budget `1`). -/
def fixedNoSqInstance : EncodedStaticDCSqInstance :=
  ⟨[(0, 0), (10, 0)], [(0, 0)], 1⟩

private lemma fixedYesSqInstance_mem : fixedYesSqInstance ∈ StaticDCSq := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · rw [StaticDCInstance.covers_iff]
    intro j
    refine ⟨⟨0, by decide⟩, ?_⟩
    have hj : j = ⟨0, by decide⟩ := by ext; have := j.2; simp [fixedYesSqInstance] at this; omega
    subst hj
    have h1 : ‖gridToPoint2 (1, 0) - gridToPoint2 (0, 0)‖ = 1 :=
      (norm_gridToPoint2_sub_eq_one_iff _ _).mpr (by norm_num)
    simpa [EncodedStaticDCSqInstance.toStaticDCInstance, fixedYesSqInstance] using le_of_eq h1
  · rw [squaredRadiusSum_eq_sum]
    simp only [NNReal.coe_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    simp [fixedYesSqInstance]

private lemma fixedNoSqInstance_not_mem : fixedNoSqInstance ∉ StaticDCSq := by
  rintro ⟨r, hcov, hsum⟩
  have h1 := (StaticDCInstance.covers_iff _ _).mp hcov ⟨1, by decide⟩
  obtain ⟨i, hi⟩ := h1
  have hi0 : i = ⟨0, by decide⟩ := by ext; have := i.2; simp [fixedNoSqInstance] at this; omega
  subst hi0
  have hdist : ‖gridToPoint2 (0, 0) - gridToPoint2 (10, 0)‖ ^ 2 = 100 := by
    rw [norm_gridToPoint2_sub_sq_int]; norm_num
  have hle : ‖gridToPoint2 (0, 0) - gridToPoint2 (10, 0)‖ ≤ (r ⟨0, by decide⟩ : ℝ) := by
    simpa [EncodedStaticDCSqInstance.toStaticDCInstance, fixedNoSqInstance] using hi
  have hsq : 100 ≤ (r ⟨0, by decide⟩ : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (gridToPoint2 (0, 0) - gridToPoint2 (10, 0)),
      NNReal.coe_nonneg (r ⟨0, by decide⟩)]
  have hle_sum : (r ⟨0, by decide⟩ : ℝ) ^ 2 ≤
      ∑ i : Fin fixedNoSqInstance.centers.length, (r i : ℝ) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (r i : ℝ))
      (Finset.mem_univ (⟨0, by decide⟩ : Fin fixedNoSqInstance.centers.length))
  rw [squaredRadiusSum_eq_sum] at hsum
  have hbdg : (fixedNoSqInstance.budget : ℝ) = 1 := by simp [fixedNoSqInstance]
  linarith

/-- Per-segment subdivision budget `26880 * (φ.length + φ.vars.length + 1)` dominating every
segment length in `(toDrawnPlanarThreeSAT φ).drawing`. -/
def planarSubdivisionBudget (φ : CNF ℕ) : ℕ :=
  26880 * (φ.length + φ.vars.length + 1)

/-- Polynomial-time Karp reduction from `ThreeSAT` to `StaticDCSq`. -/
def threeSATToStaticDCSq (φ : CNF ℕ) : EncodedStaticDCSqInstance :=
  let inst := toDrawnPlanarThreeSAT φ
  let ψ := inst.formula
  let d := inst.drawing
  let B := planarSubdivisionBudget φ
  if ψ.any List.isEmpty then fixedNoSqInstance
  else if ψ.isEmpty then fixedYesSqInstance
  else ⟨layoutPoints ψ d B, layoutCenters ψ d B, layoutBudget ψ d B⟩

private lemma threeSATToStaticDCSq_mem_iff (φ : CNF ℕ) :
    threeSATToStaticDCSq φ ∈ StaticDCSq ↔ φ ∈ ThreeSAT := by
  unfold threeSATToStaticDCSq
  dsimp only
  set inst := toDrawnPlanarThreeSAT φ
  set ψ := inst.formula
  set d := inst.drawing
  set B := planarSubdivisionBudget φ
  have hsat_iff : ψ.Satisfiable ↔ φ ∈ ThreeSAT := satisfiable_toPlanarThreeSAT_iff φ
  rw [← hsat_iff]
  split_ifs with hany hemp
  · rw [List.any_eq_true] at hany
    obtain ⟨c, hc_mem, hc_empty⟩ := hany
    have hc_nil : c = [] := List.isEmpty_iff.mp hc_empty
    have hunsat : ¬ ψ.Satisfiable := by
      rintro ⟨val, hval⟩
      have := (CNF.eval_eq_true_iff val ψ).mp hval c hc_mem
      rw [hc_nil] at this
      simp at this
    exact ⟨fun h => (fixedNoSqInstance_not_mem h).elim, fun h => (hunsat h).elim⟩
  · have hnil : ψ = [] := List.isEmpty_iff.mp hemp
    have hsat : ψ.Satisfiable := ⟨fun _ => false, by simp [hnil, CNF.eval]⟩
    exact ⟨fun _ => hsat, fun _ => fixedYesSqInstance_mem⟩
  · have hclauses : ∀ c ∈ ψ, c ≠ [] := by
      intro c hc hnil
      apply hany
      rw [List.any_eq_true]
      exact ⟨c, hc, List.isEmpty_iff.mpr hnil⟩
    have hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d :=
      isPlanarOrthogonalDrawing_toDrawnPlanarThreeSAT φ
    have hfits := toDrawnPlanarThreeSAT_fits φ
    have hB : ∀ i < (SAT.incidenceGraph ψ).edges.length,
        ∀ e ∈
          (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse.consecutivePairs,
          length e.1 e.2 ≤ B := by
      intro i hi e he
      have hi_d : i < d.2.length := by rw [hd.edgeCount]; exact hi
      have hr_mem : d.2.getD i [] ∈ d.2 := by
        simp [List.getD, List.getElem?_eq_getElem hi_d]
      have hpts_box :
          ∀ p ∈ (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse,
          0 ≤ p.1 ∧ p.1 ≤ 13440 * (φ.length + φ.vars.length + 1) ∧
          0 ≤ p.2 ∧ p.2 ≤ 13440 * (φ.length + φ.vars.length + 1) := by
        intro p hp
        rw [List.mem_reverse] at hp
        unfold Graph.OrthogonalDrawing.sourceRoute at hp
        split_ifs at hp
        · exact hfits.2 (d.2.getD i []) hr_mem p hp
        · rw [List.mem_reverse] at hp
          exact hfits.2 (d.2.getD i []) hr_mem p hp
      have he1 := hpts_box e.1 (List.of_mem_zip he).1
      have he2 := hpts_box e.2 (List.mem_of_mem_tail (List.of_mem_zip he).2)
      have hle := length_le_box he1 he2
      have hB_eq : 13440 * (φ.length + φ.vars.length + 1) +
          13440 * (φ.length + φ.vars.length + 1) = B := by
        dsimp [B, planarSubdivisionBudget]; omega
      rwa [hB_eq] at hle
    exact (satisfiable_iff_layout_covers hd hclauses hB).symm

/-! ### Polynomial-time computability of `threeSATToStaticDCSq` -/

private lemma computableInPolyTime_rotPoint :
    ComputableInPolyTime (fun p : Point × Point => rotPoint p.1 p.2)
      (encPair encPoint encPoint) encPoint := by
  have hd1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp'
    (ComputableInPolyTime.fst encPoint encPoint)
  have hd2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp'
    (ComputableInPolyTime.fst encPoint encPoint)
  have hv1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp'
    (ComputableInPolyTime.snd encPoint encPoint)
  have hv2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp'
    (ComputableInPolyTime.snd encPoint encPoint)
  have hx := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_mul' hd1 hv1) (ComputableInPolyTime.intBin_mul' hd2 hv2)
  have hy := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul' hd2 hv1) (ComputableInPolyTime.intBin_mul' hd1 hv2)
  exact hx.prod hy

private lemma computableInPolyTime_scaleGrid :
    ComputableInPolyTime scaleGrid encPoint encPoint := by
  have hx := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (160 : ℤ))
    (ComputableInPolyTime.fst encIntBin encIntBin)
  have hy := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (160 : ℤ))
    (ComputableInPolyTime.snd encIntBin encIntBin)
  exact hx.prod hy

private lemma computableInPolyTime_shiftGrid :
    ComputableInPolyTime (fun p : Point × Point => shiftGrid p.1 p.2)
      (encPair encPoint encPoint) encPoint := by
  have hq1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp'
    (ComputableInPolyTime.fst encPoint encPoint)
  have hq2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp'
    (ComputableInPolyTime.fst encPoint encPoint)
  have hv1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp'
    (ComputableInPolyTime.snd encPoint encPoint)
  have hv2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp'
    (ComputableInPolyTime.snd encPoint encPoint)
  have hx := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (160 : ℤ)) hq1) hv1
  have hy := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (160 : ℤ)) hq2) hv2
  exact hx.prod hy

private lemma computableInPolyTime_loopStep :
    ComputableInPolyTime loopStep encUnary encPoint := by
  have hkZ : ComputableInPolyTime (fun k : ℕ => (k : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary
  have hb1 : ComputableInPolyTime (fun k : ℕ => ((32 : ℤ), (k : ℤ))) encUnary encPoint :=
    (ComputableInPolyTime.const (32 : ℤ)).prod hkZ
  have hb2 : ComputableInPolyTime (fun k : ℕ => ((64 : ℤ) - (k : ℤ), (32 : ℤ))) encUnary encPoint :=
    (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const (64 : ℤ)) hkZ).prod
      (ComputableInPolyTime.const (32 : ℤ))
  have hb3 : ComputableInPolyTime (fun k : ℕ => ((-32 : ℤ), (128 : ℤ) -
    (k : ℤ))) encUnary encPoint :=
    (ComputableInPolyTime.const (-32 : ℤ)).prod
      (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const (128 : ℤ)) hkZ)
  have hb4 : ComputableInPolyTime (fun k : ℕ => ((k : ℤ) -
    (192 : ℤ), (-32 : ℤ))) encUnary encPoint :=
    (ComputableInPolyTime.intBin_sub' hkZ (ComputableInPolyTime.const (192 : ℤ))).prod
      (ComputableInPolyTime.const (-32 : ℤ))
  have hb5 : ComputableInPolyTime (fun k : ℕ => ((32 : ℤ), (k : ℤ) -
    (256 : ℤ))) encUnary encPoint :=
    (ComputableInPolyTime.const (32 : ℤ)).prod
      (ComputableInPolyTime.intBin_sub' hkZ (ComputableInPolyTime.const (256 : ℤ)))
  have hc1 :=
    ComputableInPolyTime.unary_lt' ComputableInPolyTime.id' (ComputableInPolyTime.const 32)
  have hc2 :=
    ComputableInPolyTime.unary_lt' ComputableInPolyTime.id' (ComputableInPolyTime.const 96)
  have hc3 :=
    ComputableInPolyTime.unary_lt' ComputableInPolyTime.id' (ComputableInPolyTime.const 160)
  have hc4 :=
    ComputableInPolyTime.unary_lt' ComputableInPolyTime.id' (ComputableInPolyTime.const 224)
  have hraw := ComputableInPolyTime.ite_decide hc1 hb1
    (ComputableInPolyTime.ite_decide hc2 hb2
      (ComputableInPolyTime.ite_decide hc3 hb3
        (ComputableInPolyTime.ite_decide hc4 hb4 hb5)))
  exact hraw.of_enc_eq fun _ => congrArg encPoint rfl

private lemma computableInPolyTime_localWireStep :
    ComputableInPolyTime (fun p : Bool × ℕ => localWireStep p.1 p.2)
      (encPair encBool encUnary) encPoint := by
  have hpol : ComputableInPolyTime (fun p : Bool × ℕ => p.1) (encPair encBool encUnary) encBool :=
    ComputableInPolyTime.fst encBool encUnary
  have ht : ComputableInPolyTime (fun p : Bool × ℕ => p.2) (encPair encBool encUnary) encUnary :=
    ComputableInPolyTime.snd encBool encUnary
  have htZ : ComputableInPolyTime (fun p : Bool × ℕ => (p.2 : ℤ))
      (encPair encBool encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp' ht
  have hb1 : ComputableInPolyTime
      (fun p : Bool × ℕ => ((33 : ℤ) + (p.2 : ℤ), if p.1 then (17 : ℤ) else -17))
      (encPair encBool encUnary) encPoint :=
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.const (33 : ℤ)) htZ).prod
      (ComputableInPolyTime.ite hpol (ComputableInPolyTime.const (17 : ℤ))
        (ComputableInPolyTime.const (-17 : ℤ)))
  have hb2 : ComputableInPolyTime
      (fun p : Bool × ℕ => ((48 : ℤ), if p.1 then (32 : ℤ) - (p.2 : ℤ) else (p.2 : ℤ) - 32))
      (encPair encBool encUnary) encPoint :=
    (ComputableInPolyTime.const (48 : ℤ)).prod
      (ComputableInPolyTime.ite hpol
        (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const (32 : ℤ)) htZ)
        (ComputableInPolyTime.intBin_sub' htZ (ComputableInPolyTime.const (32 : ℤ))))
  have hb3 : ComputableInPolyTime (fun p : Bool × ℕ => ((16 : ℤ) + (p.2 : ℤ), (0 : ℤ)))
      (encPair encBool encUnary) encPoint :=
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.const (16 : ℤ)) htZ).prod
      (ComputableInPolyTime.const (0 : ℤ))
  have hc1 := ComputableInPolyTime.unary_lt' ht (ComputableInPolyTime.const 16)
  have hc2 := ComputableInPolyTime.unary_lt' ht (ComputableInPolyTime.const 33)
  have hraw := ComputableInPolyTime.ite_decide hc1 hb1 (ComputableInPolyTime.ite_decide hc2 hb2 hb3)
  exact hraw.of_enc_eq fun _ => congrArg encPoint rfl

private lemma computableInPolyTime_varLoopPoints :
    ComputableInPolyTime varLoopPoints encPoint encRoute := by
  have heq : varLoopPoints = fun q : Point =>
      (List.range 128).map fun r => shiftGrid q (loopStep (2 * r)) := by
    funext q
    refine List.ext_getElem (by simp [varLoopPoints_length]) fun r hr _ => ?_
    rw [varLoopPoints_length] at hr
    rw [varLoopPoints_getElem q r hr]
    simp only [List.getElem_map, List.getElem_range]
  rw [heq]
  have hbodyRaw := computableInPolyTime_shiftGrid.comp'
    ((ComputableInPolyTime.fst encPoint encUnary).prod
      (computableInPolyTime_loopStep.comp'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.snd encPoint encUnary))))
  have hbody : ComputableInPolyTime (fun p : Point × ℕ => shiftGrid p.1 (loopStep (2 * p.2)))
      (encPair encPoint encUnary) encPoint :=
    hbodyRaw.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.const (List.range 128))

private lemma computableInPolyTime_varLoopCenters :
    ComputableInPolyTime varLoopCenters encPoint encRoute := by
  have heq : varLoopCenters = fun q : Point =>
      (List.range 128).map fun r => shiftGrid q (loopStep (2 * r + 1)) := by
    funext q
    refine List.ext_getElem (by simp [varLoopCenters_length]) fun r hr _ => ?_
    rw [varLoopCenters_length] at hr
    rw [varLoopCenters_getElem q r hr]
    simp only [List.getElem_map, List.getElem_range]
  rw [heq]
  have hbodyRaw := computableInPolyTime_shiftGrid.comp'
    ((ComputableInPolyTime.fst encPoint encUnary).prod
      (computableInPolyTime_loopStep.comp'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
            (ComputableInPolyTime.snd encPoint encUnary))
          (ComputableInPolyTime.const 1))))
  have hbody : ComputableInPolyTime (fun p : Point × ℕ => shiftGrid p.1 (loopStep (2 * p.2 + 1)))
      (encPair encPoint encUnary) encPoint :=
    hbodyRaw.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.const (List.range 128))

private lemma computableInPolyTime_wireHalf (offset : ℕ)
    (hspec : ∀ (pol : Bool) (q₀ q₁ : Point) (rest : List Point),
      (if offset = 0 then wirePoints pol (q₀ :: q₁ :: rest)
       else wireCenters pol (q₀ :: q₁ :: rest)) =
      ((List.range 72).map fun r =>
        shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2)
          (localWireStep pol (2 * r + offset)))) ++
      ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 80).map fun r =>
          (160 * e.1.1 + ((2 * r + offset : ℕ) : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + ((2 * r + offset : ℕ) : ℤ) * (e.2.2 - e.1.2)))) :
    ComputableInPolyTime
      (fun p : Bool × Route => if offset = 0 then wirePoints p.1 p.2 else wireCenters p.1 p.2)
      (encPair encBool encRoute) encRoute := by
  have hfn_eq : (fun p : Bool × Route =>
      if offset = 0 then wirePoints p.1 p.2 else wireCenters p.1 p.2) =
      fun p : Bool × Route =>
        if p.2.isEmpty || p.2.tail.isEmpty then []
        else
          let q₀ := p.2.headD (0, 0)
          let q₁ := p.2.tail.headD (0, 0)
          let dir := (q₁.1 - q₀.1, q₁.2 - q₀.2)
          let pref := (List.range 72).map fun r =>
            shiftGrid q₀ (rotPoint dir (localWireStep p.1 (2 * r + offset)))
          let tailSegs := (p.2.tail.zip p.2.tail.tail).flatMap fun e =>
            (List.range 80).map fun r =>
              (160 * e.1.1 + ((2 * r + offset : ℕ) : ℤ) * (e.2.1 - e.1.1),
               160 * e.1.2 + ((2 * r + offset : ℕ) : ℤ) * (e.2.2 - e.1.2))
          pref ++ tailSegs := by
    funext ⟨pol, rt⟩
    cases rt with
    | nil =>
      simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte, wirePoints_nil, wireCenters_nil,
        ite_self]
    | cons q₀ t =>
      cases t with
      | nil =>
        simp only [List.isEmpty_cons, List.tail_cons, List.isEmpty_nil, Bool.false_or, ↓reduceIte,
          wirePoints_singleton, wireCenters_singleton, ite_self]
      | cons q₁ rest =>
        simp only [List.isEmpty_cons, List.tail_cons, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, List.headD_cons]
        exact hspec pol q₀ q₁ rest
  rw [hfn_eq]
  have hpol : ComputableInPolyTime (fun p : Bool × Route => p.1)
      (encPair encBool encRoute) encBool := ComputableInPolyTime.fst encBool encRoute
  have hrt : ComputableInPolyTime (fun p : Bool × Route => p.2)
      (encPair encBool encRoute) encRoute := ComputableInPolyTime.snd encBool encRoute
  have htail : ComputableInPolyTime (fun p : Bool × Route => p.2.tail)
      (encPair encBool encRoute) encRoute :=
    (ComputableInPolyTime.listTail encPoint).comp' hrt
  have hcond : ComputableInPolyTime (fun p : Bool × Route => p.2.isEmpty || p.2.tail.isEmpty)
      (encPair encBool encRoute) encBool :=
    ComputableInPolyTime.bool_or'
      ((ComputableInPolyTime.listIsEmpty' encPoint).comp' hrt)
      ((ComputableInPolyTime.listIsEmpty' encPoint).comp' htail)
  have hq0 : ComputableInPolyTime (fun p : Bool × Route => p.2.headD (0, 0))
      (encPair encBool encRoute) encPoint :=
    ComputableInPolyTime.listHeadDWithInput hrt (ComputableInPolyTime.const (0, 0))
  have hq1 : ComputableInPolyTime (fun p : Bool × Route => p.2.tail.headD (0, 0))
      (encPair encBool encRoute) encPoint :=
    ComputableInPolyTime.listHeadDWithInput htail (ComputableInPolyTime.const (0, 0))
  have hdir : ComputableInPolyTime (fun p : Bool × Route =>
      ((p.2.tail.headD (0, 0)).1 - (p.2.headD (0, 0)).1,
       (p.2.tail.headD (0, 0)).2 - (p.2.headD (0, 0)).2))
      (encPair encBool encRoute) encPoint :=
    (ComputableInPolyTime.intBin_sub'
      ((ComputableInPolyTime.fst encIntBin encIntBin).comp' hq1)
      ((ComputableInPolyTime.fst encIntBin encIntBin).comp' hq0)).prod
    (ComputableInPolyTime.intBin_sub'
      ((ComputableInPolyTime.snd encIntBin encIntBin).comp' hq1)
      ((ComputableInPolyTime.snd encIntBin encIntBin).comp' hq0))
  -- Prefix list (72 elements)
  have hpar_pref : ComputableInPolyTime (fun p : Bool × Route =>
      (p.1, (p.2.headD (0, 0),
        ((p.2.tail.headD (0, 0)).1 - (p.2.headD (0, 0)).1,
         (p.2.tail.headD (0, 0)).2 - (p.2.headD (0, 0)).2))))
      (encPair encBool encRoute) (encPair encBool (encPair encPoint encPoint)) :=
    hpol.prod (hq0.prod hdir)
  have hpref_body : ComputableInPolyTime
      (fun x : (Bool × (Point × Point)) × ℕ =>
        shiftGrid x.1.2.1 (rotPoint x.1.2.2 (localWireStep x.1.1 (2 * x.2 + offset))))
      (encPair (encPair encBool (encPair encPoint encPoint)) encUnary) encPoint := by
    have hp := (ComputableInPolyTime.fst encBool (encPair encPoint encPoint)).comp'
      (ComputableInPolyTime.fst (encPair encBool (encPair encPoint encPoint)) encUnary)
    have hq := (ComputableInPolyTime.fst encPoint encPoint).comp'
      ((ComputableInPolyTime.snd encBool (encPair encPoint encPoint)).comp'
        (ComputableInPolyTime.fst (encPair encBool (encPair encPoint encPoint)) encUnary))
    have hd := (ComputableInPolyTime.snd encPoint encPoint).comp'
      ((ComputableInPolyTime.snd encBool (encPair encPoint encPoint)).comp'
        (ComputableInPolyTime.fst (encPair encBool (encPair encPoint encPoint)) encUnary))
    have hr := ComputableInPolyTime.snd (encPair encBool (encPair encPoint encPoint)) encUnary
    have hidx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr)
      (ComputableInPolyTime.const offset)
    have hstep := computableInPolyTime_localWireStep.comp' (hp.prod hidx)
    have hrot := computableInPolyTime_rotPoint.comp' (hd.prod hstep)
    have hraw := computableInPolyTime_shiftGrid.comp' (hq.prod hrot)
    exact hraw.of_enc_eq fun _ => rfl
  have hpref : ComputableInPolyTime (fun p : Bool × Route =>
      (List.range 72).map fun r =>
        shiftGrid (p.2.headD (0, 0))
          (rotPoint ((p.2.tail.headD (0, 0)).1 - (p.2.headD (0, 0)).1,
            (p.2.tail.headD (0, 0)).2 - (p.2.headD (0, 0)).2)
            (localWireStep p.1 (2 * r + offset))))
      (encPair encBool encRoute) encRoute :=
    ComputableInPolyTime.mapWith hpref_body hpar_pref
      (ComputableInPolyTime.const (List.range 72))
  -- Tail segments list
  have hpairs : ComputableInPolyTime (fun p : Bool × Route => p.2.tail.zip p.2.tail.tail)
      (encPair encBool encRoute) (encList (encPair encPoint encPoint)) :=
    (ComputableInPolyTime.zip encPoint encPoint).comp'
      (htail.prod ((ComputableInPolyTime.listTail encPoint).comp' htail))
  have hseg_pt : ComputableInPolyTime
      (fun x : (Point × Point) × ℕ =>
        (160 * x.1.1.1 + ((2 * x.2 + offset : ℕ) : ℤ) * (x.1.2.1 - x.1.1.1),
         160 * x.1.1.2 + ((2 * x.2 + offset : ℕ) : ℤ) * (x.1.2.2 - x.1.1.2)))
      (encPair (encPair encPoint encPoint) encUnary) encPoint := by
    have he1 := (ComputableInPolyTime.fst encPoint encPoint).comp'
      (ComputableInPolyTime.fst (encPair encPoint encPoint) encUnary)
    have he2 := (ComputableInPolyTime.snd encPoint encPoint).comp'
      (ComputableInPolyTime.fst (encPair encPoint encPoint) encUnary)
    have hr := ComputableInPolyTime.snd (encPair encPoint encPoint) encUnary
    have hcoeff : ComputableInPolyTime
        (fun x : (Point × Point) × ℕ => ((2 * x.2 + offset : ℕ) : ℤ))
        (encPair (encPair encPoint encPoint) encUnary) encIntBin :=
      ComputableInPolyTime.intBin_natCast_unary.comp'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr)
          (ComputableInPolyTime.const offset))
    have he1x := (ComputableInPolyTime.fst encIntBin encIntBin).comp' he1
    have he1y := (ComputableInPolyTime.snd encIntBin encIntBin).comp' he1
    have he2x := (ComputableInPolyTime.fst encIntBin encIntBin).comp' he2
    have he2y := (ComputableInPolyTime.snd encIntBin encIntBin).comp' he2
    have hx := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (160 : ℤ)) he1x)
      (ComputableInPolyTime.intBin_mul' hcoeff (ComputableInPolyTime.intBin_sub' he2x he1x))
    have hy := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (160 : ℤ)) he1y)
      (ComputableInPolyTime.intBin_mul' hcoeff (ComputableInPolyTime.intBin_sub' he2y he1y))
    exact hx.prod hy
  have hseg_map : ComputableInPolyTime
      (fun x : Unit × (Point × Point) =>
        (List.range 80).map fun r =>
          (160 * x.2.1.1 + ((2 * r + offset : ℕ) : ℤ) * (x.2.2.1 - x.2.1.1),
           160 * x.2.1.2 + ((2 * r + offset : ℕ) : ℤ) * (x.2.2.2 - x.2.1.2)))
      (encPair encUnit (encPair encPoint encPoint)) encRoute :=
    ComputableInPolyTime.mapWith hseg_pt
      (ComputableInPolyTime.snd encUnit (encPair encPoint encPoint))
      (ComputableInPolyTime.const (List.range 80))
  have htailSegs : ComputableInPolyTime
      (fun p : Bool × Route =>
        (p.2.tail.zip p.2.tail.tail).flatMap fun e =>
          (List.range 80).map fun r =>
            (160 * e.1.1 + ((2 * r + offset : ℕ) : ℤ) * (e.2.1 - e.1.1),
             160 * e.1.2 + ((2 * r + offset : ℕ) : ℤ) * (e.2.2 - e.1.2)))
      (encPair encBool encRoute) encRoute :=
    ComputableInPolyTime.flatMapWith hseg_map (ComputableInPolyTime.const ()) hpairs
  have happend := (ComputableInPolyTime.listAppend encPoint).comp' (hpref.prod htailSegs)
  exact ComputableInPolyTime.ite hcond (ComputableInPolyTime.const []) happend

private lemma computableInPolyTime_wirePoints :
    ComputableInPolyTime (fun p : Bool × Route => wirePoints p.1 p.2)
      (encPair encBool encRoute) encRoute := by
  simpa using computableInPolyTime_wireHalf 0 fun pol q₀ q₁ rest => by
    simp only [↓reduceIte, add_zero]
    exact wirePoints_cons_cons pol q₀ q₁ rest

private lemma computableInPolyTime_wireCenters :
    ComputableInPolyTime (fun p : Bool × Route => wireCenters p.1 p.2)
      (encPair encBool encRoute) encRoute := by
  simpa using computableInPolyTime_wireHalf 1 fun pol q₀ q₁ rest => by
    simp only [one_ne_zero, ↓reduceIte]
    exact wireCenters_cons_cons pol q₀ q₁ rest

private lemma computableInPolyTime_drawnUnitRoute :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        layoutUnitRoute (toDrawnPlanarThreeSAT p.1).formula
          (toDrawnPlanarThreeSAT p.1).drawing (planarSubdivisionBudget p.1) p.2)
      (encPair encCNF encUnary) encRoute := by
  have hinst : ComputableInPolyTime toDrawnPlanarThreeSAT encCNF encDrawnPlanarThreeSATThree :=
    computableInPolyTime_toDrawnPlanarThreeSAT
  have hψ : ComputableInPolyTime (fun φ : CNF ℕ => (toDrawnPlanarThreeSAT φ).formula)
      encCNF encCNF :=
    encDrawnPlanarThreeSATThree_formula_polyTime hinst
  have hd : ComputableInPolyTime (fun φ : CNF ℕ => (toDrawnPlanarThreeSAT φ).drawing)
      encCNF Graph.encOrthogonalDrawing :=
    encDrawnPlanarThreeSATThree_drawing_polyTime hinst
  have hG : ComputableInPolyTime
      (fun φ : CNF ℕ => SAT.incidenceGraph (toDrawnPlanarThreeSAT φ).formula)
      encCNF encGraph :=
    (SAT.computableInPolyTime_incidenceGraph encNat).comp' hψ
  have hB : ComputableInPolyTime planarSubdivisionBudget encCNF encUnary := by
    unfold planarSubdivisionBudget
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 26880)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (SAT.computableInPolyTime_length ComputableInPolyTime.id')
          (SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'))
        (ComputableInPolyTime.const 1))
  have hφ := ComputableInPolyTime.fst encCNF encUnary
  have hi := ComputableInPolyTime.snd encCNF encUnary
  have hsrc := Graph.OrthogonalDrawing.computableInPolyTime_sourceRoute.comp'
    (((hG.comp' hφ).prod (hd.comp' hφ)).prod hi)
  have hrev := (ComputableInPolyTime.listReverse encPoint).comp' hsrc
  have hraw := computableInPolyTime_subdivideWithin.comp' ((hB.comp' hφ).prod hrev)
  exact hraw.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_drawnVarPos :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        Graph.drawingPosition (SAT.incidenceGraph (toDrawnPlanarThreeSAT p.1).formula)
          (toDrawnPlanarThreeSAT p.1).drawing p.2)
      (encPair encCNF encUnary) encPoint := by
  have hinst := computableInPolyTime_toDrawnPlanarThreeSAT
  have hψ := encDrawnPlanarThreeSATThree_formula_polyTime hinst
  have hd := encDrawnPlanarThreeSATThree_drawing_polyTime hinst
  have hG := (SAT.computableInPolyTime_incidenceGraph encNat).comp' hψ
  have hφ := ComputableInPolyTime.fst encCNF encUnary
  have hu := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encCNF encUnary)
  have hraw := Graph.OrthogonalDrawing.computableInPolyTime_drawingPosition.comp'
    (((hG.comp' hφ).prod (hd.comp' hφ)).prod hu)
  exact hraw.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_drawnWireArg :
    ComputableInPolyTime
      (fun p : CNF ℕ × (Occurrence ℕ × ℕ) =>
        (p.2.1.lit.2, layoutUnitRoute (toDrawnPlanarThreeSAT p.1).formula
          (toDrawnPlanarThreeSAT p.1).drawing (planarSubdivisionBudget p.1) p.2.2))
      (encPair encCNF (encPair SAT.encOccurrence encUnary)) (encPair encBool encRoute) := by
  have hoccPol : ComputableInPolyTime (fun o : Occurrence ℕ => o.lit.2)
      SAT.encOccurrence encBool :=
    (ComputableInPolyTime.of_eq (f := fun o : Occurrence ℕ => (o.clause, (o.pos, o.lit)))
      (encIn := SAT.encOccurrence)
      (encOut := encPair encUnary (encPair encUnary (encPair encNat encBool)))
      fun _ => rfl).snd'.snd'.snd'
  have hφ := ComputableInPolyTime.fst encCNF (encPair SAT.encOccurrence encUnary)
  have hoi := ComputableInPolyTime.snd encCNF (encPair SAT.encOccurrence encUnary)
  have hpol := hoccPol.comp' ((ComputableInPolyTime.fst SAT.encOccurrence encUnary).comp' hoi)
  have hi := (ComputableInPolyTime.snd SAT.encOccurrence encUnary).comp' hoi
  have hraw := hpol.prod (computableInPolyTime_drawnUnitRoute.comp' (hφ.prod hi))
  exact hraw.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_drawnLayoutPoints :
    ComputableInPolyTime
      (fun φ : CNF ℕ =>
        layoutPoints (toDrawnPlanarThreeSAT φ).formula
          (toDrawnPlanarThreeSAT φ).drawing (planarSubdivisionBudget φ))
      encCNF encRoute := by
  have hinst := computableInPolyTime_toDrawnPlanarThreeSAT
  have hψ := encDrawnPlanarThreeSATThree_formula_polyTime hinst
  have hd := encDrawnPlanarThreeSATThree_drawing_polyTime hinst
  have hG := (SAT.computableInPolyTime_incidenceGraph encNat).comp' hψ
  have hnv := (ComputableInPolyTime.length_list encNat).comp'
    (SAT.computableInPolyTime_distinctVars.comp' hψ)
  have hnc := SAT.computableInPolyTime_length hψ
  have hzipOccs := (ComputableInPolyTime.zipIdx SAT.encOccurrence).comp'
    (SAT.computableInPolyTime_occurrences.comp' hψ)
  have hclausePos : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        scaleGrid (Graph.drawingPosition (SAT.incidenceGraph (toDrawnPlanarThreeSAT p.1).formula)
          (toDrawnPlanarThreeSAT p.1).drawing
          ((toDrawnPlanarThreeSAT p.1).formula.distinctVars.length + p.2)))
      (encPair encCNF encUnary) encPoint := by
    have hφ := ComputableInPolyTime.fst encCNF encUnary
    have hj := ComputableInPolyTime.snd encCNF encUnary
    have hv := ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_add' (hnv.comp' hφ) hj)
    have hraw := computableInPolyTime_scaleGrid.comp'
      (Graph.OrthogonalDrawing.computableInPolyTime_drawingPosition.comp'
        (((hG.comp' hφ).prod (hd.comp' hφ)).prod hv))
    exact hraw.of_enc_eq fun _ => rfl
  have hvarPts := ComputableInPolyTime.flatMapWithInput
    (f := fun φ u => varLoopPoints (Graph.drawingPosition
      (SAT.incidenceGraph (toDrawnPlanarThreeSAT φ).formula)
      (toDrawnPlanarThreeSAT φ).drawing u))
    (encB := encPoint)
    (ComputableInPolyTime.unary_range' hnv)
    (computableInPolyTime_varLoopPoints.comp' computableInPolyTime_drawnVarPos)
  have hwirePts := ComputableInPolyTime.flatMapWithInput
    (f := fun φ (oi : Occurrence ℕ × ℕ) =>
      wirePoints oi.1.lit.2 (layoutUnitRoute (toDrawnPlanarThreeSAT φ).formula
        (toDrawnPlanarThreeSAT φ).drawing (planarSubdivisionBudget φ) oi.2))
    (encB := encPoint) hzipOccs
    (computableInPolyTime_wirePoints.comp' computableInPolyTime_drawnWireArg)
  have hclPts := ComputableInPolyTime.mapWithInput
    (f := fun φ j => scaleGrid (Graph.drawingPosition
      (SAT.incidenceGraph (toDrawnPlanarThreeSAT φ).formula)
      (toDrawnPlanarThreeSAT φ).drawing
      ((toDrawnPlanarThreeSAT φ).formula.distinctVars.length + j)))
    (ComputableInPolyTime.unary_range' hnc) hclausePos
  have hraw := (ComputableInPolyTime.listAppend encPoint).comp'
    (((ComputableInPolyTime.listAppend encPoint).comp' (hvarPts.prod hwirePts)).prod hclPts)
  exact hraw.of_enc_eq fun _ => congrArg encRoute rfl

private lemma computableInPolyTime_drawnLayoutCenters :
    ComputableInPolyTime
      (fun φ : CNF ℕ =>
        layoutCenters (toDrawnPlanarThreeSAT φ).formula
          (toDrawnPlanarThreeSAT φ).drawing (planarSubdivisionBudget φ))
      encCNF encRoute := by
  have hinst := computableInPolyTime_toDrawnPlanarThreeSAT
  have hψ := encDrawnPlanarThreeSATThree_formula_polyTime hinst
  have hnv := (ComputableInPolyTime.length_list encNat).comp'
    (SAT.computableInPolyTime_distinctVars.comp' hψ)
  have hzipOccs := (ComputableInPolyTime.zipIdx SAT.encOccurrence).comp'
    (SAT.computableInPolyTime_occurrences.comp' hψ)
  have hvarCtrs := ComputableInPolyTime.flatMapWithInput
    (f := fun φ u => varLoopCenters (Graph.drawingPosition
      (SAT.incidenceGraph (toDrawnPlanarThreeSAT φ).formula)
      (toDrawnPlanarThreeSAT φ).drawing u))
    (encB := encPoint)
    (ComputableInPolyTime.unary_range' hnv)
    (computableInPolyTime_varLoopCenters.comp' computableInPolyTime_drawnVarPos)
  have hwireCtrs := ComputableInPolyTime.flatMapWithInput
    (f := fun φ (oi : Occurrence ℕ × ℕ) =>
      wireCenters oi.1.lit.2 (layoutUnitRoute (toDrawnPlanarThreeSAT φ).formula
        (toDrawnPlanarThreeSAT φ).drawing (planarSubdivisionBudget φ) oi.2))
    (encB := encPoint) hzipOccs
    (computableInPolyTime_wireCenters.comp' computableInPolyTime_drawnWireArg)
  have hraw := (ComputableInPolyTime.listAppend encPoint).comp' (hvarCtrs.prod hwireCtrs)
  exact hraw.of_enc_eq fun _ => congrArg encRoute rfl

private lemma computableInPolyTime_drawnLayoutBudget :
    ComputableInPolyTime
      (fun φ : CNF ℕ =>
        layoutBudget (toDrawnPlanarThreeSAT φ).formula
          (toDrawnPlanarThreeSAT φ).drawing (planarSubdivisionBudget φ))
      encCNF encNat := by
  have hinst := computableInPolyTime_toDrawnPlanarThreeSAT
  have hψ := encDrawnPlanarThreeSATThree_formula_polyTime hinst
  have hnv := (ComputableInPolyTime.length_list encNat).comp'
    (SAT.computableInPolyTime_distinctVars.comp' hψ)
  have hzipOccs := (ComputableInPolyTime.zipIdx SAT.encOccurrence).comp'
    (SAT.computableInPolyTime_occurrences.comp' hψ)
  have hterm1 := ComputableInPolyTime.unary_to_binary.comp'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64) hnv)
  have hwireCost : ComputableInPolyTime
      (fun p : CNF ℕ × (Occurrence ℕ × ℕ) =>
        36 + 40 * ((layoutUnitRoute (toDrawnPlanarThreeSAT p.1).formula
          (toDrawnPlanarThreeSAT p.1).drawing (planarSubdivisionBudget p.1) p.2.2).length - 2))
      (encPair encCNF (encPair SAT.encOccurrence encUnary)) encNat := by
    have hφ := ComputableInPolyTime.fst encCNF (encPair SAT.encOccurrence encUnary)
    have hi := (ComputableInPolyTime.snd SAT.encOccurrence encUnary).comp'
      (ComputableInPolyTime.snd encCNF (encPair SAT.encOccurrence encUnary))
    have hlen := (ComputableInPolyTime.length_list encPoint).comp'
      (computableInPolyTime_drawnUnitRoute.comp' (hφ.prod hi))
    have hraw := ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 36)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 40)
          (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 2))))
    exact hraw.of_enc_eq fun _ => congrArg encNat rfl
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun φ (oi : Occurrence ℕ × ℕ) =>
      36 + 40 * ((layoutUnitRoute (toDrawnPlanarThreeSAT φ).formula
        (toDrawnPlanarThreeSAT φ).drawing (planarSubdivisionBudget φ) oi.2).length - 2))
    hzipOccs hwireCost
  have hsum := ComputableInPolyTime.binary_sum.comp' hmap
  have hraw := ComputableInPolyTime.binary_add' hterm1 hsum
  exact hraw.of_enc_eq fun _ => congrArg encNat rfl

/-- `threeSATToStaticDCSq` runs in deterministic polynomial time. -/
theorem computableInPolyTime_threeSATToStaticDCSq :
    ComputableInPolyTime threeSATToStaticDCSq encCNF encStaticDCSqInstance := by
  have hψ := encDrawnPlanarThreeSATThree_formula_polyTime
    computableInPolyTime_toDrawnPlanarThreeSAT
  have hmain := computableInPolyTime_mkStaticDCSq
    computableInPolyTime_drawnLayoutPoints
    computableInPolyTime_drawnLayoutCenters
    computableInPolyTime_drawnLayoutBudget
  have hany : ComputableInPolyTime
      (fun φ : CNF ℕ => (toDrawnPlanarThreeSAT φ).formula.any List.isEmpty) encCNF encBool :=
    ComputableInPolyTime.anyWith
      ((ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp'
        (ComputableInPolyTime.snd encUnit (encList (encPair encNat encBool))))
      (ComputableInPolyTime.const ()) hψ
  have hemp : ComputableInPolyTime
      (fun φ : CNF ℕ => (toDrawnPlanarThreeSAT φ).formula.isEmpty) encCNF encBool :=
    (ComputableInPolyTime.listIsEmpty' (encList (encPair encNat encBool))).comp' hψ
  unfold threeSATToStaticDCSq
  exact ComputableInPolyTime.ite hany (ComputableInPolyTime.const fixedNoSqInstance)
    (ComputableInPolyTime.ite hemp (ComputableInPolyTime.const fixedYesSqInstance) hmain)

/-- `ThreeSAT` reduces in polynomial time to `StaticDCSq`. -/
theorem polyTimeReducible_threeSAT_staticDCSq :
    PolyTimeReducible encCNF encStaticDCSqInstance ThreeSAT StaticDCSq :=
  ⟨threeSATToStaticDCSq, computableInPolyTime_threeSATToStaticDCSq,
    fun φ => (threeSATToStaticDCSq_mem_iff φ).symm⟩

/-- **Stationary Disk Covering (squared-radius sum) is NP-hard** (Alt et al., 2006), proved
unconditionally under standard Lean axioms. -/
theorem staticDCSq_npHard : NPHard encStaticDCSqInstance StaticDCSq :=
  ThreeSAT_npHard.trans polyTimeReducible_threeSAT_staticDCSq

/-! ### Reduction `StaticDCSq ≤_p StaticDCArea` via `piAreaThreshold` -/

/-- On any integer-grid Stationary DC instance, every covering radius assignment is dominated by
a covering assignment whose sum of squared radii is a natural number `K : ℕ`. -/
theorem exists_nat_squaredRadiusSum_le_of_covers (I : EncodedStaticDCInstance)
    {r : Fin I.centers.length → NNReal} (hr : I.toStaticDCInstance.Covers r) :
    ∃ (r' : Fin I.centers.length → NNReal) (K : ℕ),
      I.toStaticDCInstance.Covers r' ∧
      squaredRadiusSum r' = (K : ℝ) ∧
      squaredRadiusSum r' ≤ squaredRadiusSum r := by
  obtain ⟨A, hAcov, hAle⟩ := I.toStaticDCInstance.exists_supportingAssignment_le hr
  let sqTerm (i : Fin I.centers.length) : ℕ :=
    match A i with
    | none => 0
    | some j =>
      (I.centers[i.1].1 - I.points[j.1].1).natAbs ^ 2 +
      (I.centers[i.1].2 - I.points[j.1].2).natAbs ^ 2
  refine ⟨I.toStaticDCInstance.supportRadius A, ∑ i : Fin I.centers.length, sqTerm i, hAcov, ?_, ?_⟩
  · rw [squaredRadiusSum_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hAi : A i with
    | none =>
      rw [I.toStaticDCInstance.supportRadius_none A i hAi]
      simp [sqTerm, hAi]
    | some j =>
      rw [I.toStaticDCInstance.supportRadius_some A i j hAi]
      simp only [EncodedStaticDCInstance.toStaticDCInstance, sqTerm, hAi]
      rw [norm_gridToPoint2_sub_sq_int, ← Int.cast_natCast]
      exact congrArg (Int.cast (R := ℝ)) (by
        simp only [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs])
  · exact squaredRadiusSum_mono hAle

/-- Polynomial-time reduction from integer squared-radius-sum DC (`StaticDCSq`) to exact
rational-budget total-disk-area DC (`StaticDCArea`) using `piAreaThreshold`. -/
def staticDCSqToStaticDCArea (I : EncodedStaticDCSqInstance) : EncodedStaticDCInstance :=
  ⟨I.points, I.centers, piAreaThreshold I.budget⟩

theorem staticDCSqToStaticDCArea_mem_iff (I : EncodedStaticDCSqInstance) :
    staticDCSqToStaticDCArea I ∈ StaticDCArea ↔ I ∈ StaticDCSq := by
  have hb := piAreaThreshold_bounds I.budget
  unfold StaticDCArea StaticDCSq staticDCSqToStaticDCArea
  constructor
  · rintro ⟨r, hcov, harea⟩
    obtain ⟨r', K, hcov', hsqK, hle⟩ :=
      exists_nat_squaredRadiusSum_le_of_covers ⟨I.points, I.centers, piAreaThreshold I.budget⟩ hcov
    have hpiK : Real.pi * (K : ℝ) < Real.pi * ((I.budget : ℝ) + 1) := by
      have h1 : Real.pi * (K : ℝ) = totalArea r' := by
        rw [totalArea_eq_pi_mul, hsqK]
      have h2 : totalArea r' ≤ totalArea r := by
        rw [totalArea_eq_pi_mul, totalArea_eq_pi_mul]
        exact mul_le_mul_of_nonneg_left hle Real.pi_pos.le
      have h3 : totalArea r ≤ (piAreaThreshold I.budget : ℝ) := harea
      linarith [hb.2]
    have hKlt : (K : ℝ) < (I.budget : ℝ) + 1 :=
      lt_of_mul_lt_mul_left hpiK Real.pi_pos.le
    have hKle : K ≤ I.budget := by
      have : K < I.budget + 1 := by exact_mod_cast hKlt
      omega
    refine ⟨r', hcov', ?_⟩
    rw [hsqK]
    exact_mod_cast hKle
  · rintro ⟨r, hcov, hsq⟩
    refine ⟨r, hcov, ?_⟩
    rw [totalArea_eq_pi_mul]
    have hmul : Real.pi * squaredRadiusSum r ≤ Real.pi * (I.budget : ℝ) :=
      mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    exact hmul.trans hb.1.le

theorem computableInPolyTime_staticDCSqToStaticDCArea :
    ComputableInPolyTime staticDCSqToStaticDCArea encStaticDCSqInstance encStaticDCInstance := by
  unfold staticDCSqToStaticDCArea
  exact computableInPolyTime_mkStaticDC
    computableInPolyTime_staticDCSq_points
    computableInPolyTime_staticDCSq_centers
    (computableInPolyTime_piAreaThreshold.comp' computableInPolyTime_staticDCSq_budget)

/-- `StaticDCSq` reduces in polynomial time to `StaticDCArea`. -/
theorem polyTimeReducible_staticDCSq_staticDCArea :
    PolyTimeReducible encStaticDCSqInstance encStaticDCInstance StaticDCSq StaticDCArea :=
  ⟨staticDCSqToStaticDCArea, computableInPolyTime_staticDCSqToStaticDCArea,
    fun I => (staticDCSqToStaticDCArea_mem_iff I).symm⟩

/-- **Stationary Disk Covering (exact total disk area `∑ π rᵢ² ≤ c`) is NP-hard**
(Alt et al., 2006), proved unconditionally under standard Lean axioms. -/
theorem staticDCArea_npHard : NPHard encStaticDCInstance StaticDCArea :=
  staticDCSq_npHard.trans polyTimeReducible_staticDCSq_staticDCArea

end

end Papers.arxiv_2603_05286
