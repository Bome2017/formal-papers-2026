module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.BoxLift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Axis-Aligned Box Queries (`col:tradeoff_datastructure_general_boxes`)

Formalizes the inclusion/exclusion remark (`main.tex:550-552`), Theorem
`col:tradeoff_datastructure_general_boxes` (`main.tex:557-563`), and the strictly
output-sensitive `s = ⌈n^{ε/d}⌉` corollary (`main.tex:567-579`).

## Main definitions

* `incExclPointsZero`, `incExclPointsOne`, `incExclRectQuery`, `buildDSidedBoxDS`.

## Main results

* `remark_inclusion_exclusion_not_output_sensitive_zero`,
  `remark_inclusion_exclusion_not_output_sensitive_one`.
* `col_tradeoff_datastructure_general_boxes_weighted`, `col_tradeoff_datastructure_general_boxes`.
* `corollary_strictly_output_sensitive_boxes`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Inclusion/Exclusion Remark (`main.tex:550-552`) -/

/-- Concrete 2D point set of `φ` colors all located at `(0, 0) ∈ [0, 1]²`, witnessing that the
top-right dominance query `(-∞, 3] × (-∞, 3]` touches all `φ` colors even though the rectangle
query `[2, 3] × [2, 3]` is empty (`k = 0`). -/
public def incExclPointsZero (φ : ℕ) : PointSet 2 φ ℝ ℕ :=
  (List.finRange φ).map fun c ↦ ColoredPoint.unweighted ![0, 0] c

/-- Concrete 2D point set of `φ + 1` points (`φ ≥ 1`) with all `φ` colors at `(0, 0)` plus one
point of color `0` at `(2, 2)`, so `[2, 3]²` has `k = 1` color while `tr = (3, 3)` has `φ`
colors. -/
public def incExclPointsOne (φ : ℕ) (hφ : 1 ≤ φ) : PointSet 2 φ ℝ ℕ :=
  ColoredPoint.unweighted ![2, 2] ⟨0, hφ⟩ :: incExclPointsZero φ

/-- The rectangle query `Q = [2, 3] × [2, 3]`. -/
@[expose] public def incExclRectQuery : BoxQuery 2 ℝ (BoxSignature.fullBox 2) :=
  ⟨fun _ ↦ .both 2 3⟩

/-- The top-right dominance query `tr = (-∞, 3] × (-∞, 3]`. -/
@[expose] public def incExclTRQuery : DominanceQuery 2 ℝ :=
  ⟨![3, 3]⟩

private theorem colorWeight_incExclZero (φ : ℕ) (c : Fin φ) :
    colorWeight (incExclPointsZero φ) incExclTRQuery.contains c = 1 ∧
      colorWeight (incExclPointsZero φ) incExclRectQuery.contains c = 0 := by
  have htr : ∀ p ∈ incExclPointsZero φ, incExclTRQuery.contains p.coord := by
    intro p hp
    simp only [incExclPointsZero, List.mem_map] at hp
    rcases hp with ⟨c', _, rfl⟩
    intro i; fin_cases i <;> simp [incExclTRQuery]
  have hrect : ∀ p ∈ incExclPointsZero φ, ¬ incExclRectQuery.contains p.coord := by
    intro p hp hq
    simp only [incExclPointsZero, List.mem_map] at hp
    rcases hp with ⟨c', _, rfl⟩
    have h0 := (AxisInterval.contains_both 2 3 0).mp (hq 0)
    linarith
  refine ⟨?_, colorWeight_eq_zero_of_forall_not hrect c⟩
  have hw : ∀ p ∈ incExclPointsZero φ, p.weight = 1 := by
    intro p hp; simp only [incExclPointsZero, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩; rfl
  rw [colorWeight_unweighted_eq_count _ hw]
  have hfilt : ((incExclPointsZero φ).filter fun p ↦
      decide (incExclTRQuery.contains p.coord ∧ p.color = c)) =
      [ColoredPoint.unweighted ![0, 0] c] := by
    unfold incExclPointsZero
    rw [List.filter_map]
    have h1 : (List.finRange φ).filter
        (fun c' ↦ decide (incExclTRQuery.contains ![0, 0] ∧ c' = c)) = [c] := by
      have htr0 : incExclTRQuery.contains ![0, 0] := fun i ↦ by
        fin_cases i <;> norm_num [incExclTRQuery]
      have hpred : (fun c' : Fin φ ↦ decide (incExclTRQuery.contains ![0, 0] ∧ c' = c)) =
          (fun c' : Fin φ ↦ decide (c' = c)) := by ext c'; simp [htr0]
      rw [hpred]
      have hmem : c ∈ List.finRange φ := List.mem_finRange c
      have hnd : (List.finRange φ).Nodup := List.nodup_finRange φ
      have haux : ∀ (l : List (Fin φ)), l.Nodup → c ∈ l →
          l.filter (fun x ↦ decide (x = c)) = [c] := by
        intro l
        induction l with
        | nil => intro _ hm; cases hm
        | cons a tl iht =>
          intro hnd hm
          rw [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hm with rfl | htl
          · have hnil : tl.filter (fun x ↦ decide (x = c)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx; simp [show x ≠ c from fun h ↦ hnd.1 (h ▸ hx)]
            simp [hnil]
          · have hne : a ≠ c := fun h ↦ hnd.1 (h ▸ htl)
            simp [hne, iht hnd.2 htl]
      exact haux _ hnd hmem
    have hcomp : ((fun p : ColoredPoint 2 φ ℝ ℕ ↦
        decide (incExclTRQuery.contains p.coord ∧ p.color = c)) ∘
        fun c' ↦ ColoredPoint.unweighted ![0, 0] c') =
        fun c' ↦ decide (incExclTRQuery.contains ![0, 0] ∧ c' = c) := rfl
    rw [hcomp, h1]; rfl
  rw [hfilt]; rfl

/-- **Remark on 4-corner inclusion/exclusion (`k = 0`)** (`main.tex:550-552`):
For any number of colors `φ`, on `incExclPointsZero φ` the rectangle query `[2, 3]²` has output
complexity `k = 0`, whereas the top-right dominance query `tr = (-∞, 3] × (-∞, 3]` reports all
`φ` colors (`Ω(φ)`). -/
public theorem remark_inclusion_exclusion_not_output_sensitive_zero (φ : ℕ) :
    outputComplexity (incExclPointsZero φ) incExclRectQuery.contains = 0 ∧
      outputComplexity (incExclPointsZero φ) incExclTRQuery.contains = φ := by
  have h1 : outputComplexity (incExclPointsZero φ) incExclRectQuery.contains =
      outputComplexity ([] : PointSet 2 φ ℝ ℕ) incExclRectQuery.contains :=
    outputComplexity_congr_colorWeight fun c ↦ by
      rw [(colorWeight_incExclZero φ c).2, colorWeight_nil]
  have h0 : outputComplexity ([] : PointSet 2 φ ℝ ℕ) incExclRectQuery.contains = 0 := by
    have hc : CorrectReport ([] : PointSet 2 φ ℝ ℕ) incExclRectQuery.contains [] :=
      ⟨List.nodup_nil, (fun _ _ h ↦ by cases h), fun c hc ↦ by simp [colorWeight_nil] at hc⟩
    exact hc.length_eq.symm
  have htr : CorrectReport (incExclPointsZero φ) incExclTRQuery.contains
      ((List.finRange φ).map fun c ↦ (c, 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [Function.comp_def, List.nodup_finRange]
    · intro c w hm
      simp only [List.mem_map, Prod.mk.injEq] at hm
      rcases hm with ⟨c', _, rfl, rfl⟩
      exact ⟨(colorWeight_incExclZero φ c').1.symm, Nat.one_ne_zero⟩
    · intro c _
      rw [(colorWeight_incExclZero φ c).1]
      exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
  exact ⟨h1.trans h0, by simpa using htr.length_eq.symm⟩

/-- **Remark on 4-corner inclusion/exclusion (`k = 1`, nonempty query)** (`main.tex:550-552`):
For any `φ ≥ 1`, on `incExclPointsOne φ hφ` the rectangle query `[2, 3]²` has `k = 1` active color
while the top-right dominance query `tr = (-∞, 3] × (-∞, 3]` has all `φ` active colors. -/
public theorem remark_inclusion_exclusion_not_output_sensitive_one (φ : ℕ) (hφ : 1 ≤ φ) :
    outputComplexity (incExclPointsOne φ hφ) incExclRectQuery.contains = 1 ∧
      outputComplexity (incExclPointsOne φ hφ) incExclTRQuery.contains = φ := by
  have hrect_cw : ∀ c : Fin φ,
      colorWeight (incExclPointsOne φ hφ) incExclRectQuery.contains c =
        if c = ⟨0, hφ⟩ then 1 else 0 := by
    intro c
    have h1 : incExclPointsOne φ hφ =
        [ColoredPoint.unweighted ![2, 2] ⟨0, hφ⟩] ++ incExclPointsZero φ := rfl
    rw [h1, colorWeight_append, colorWeight_singleton, (colorWeight_incExclZero φ c).2, add_zero]
    have hin : incExclRectQuery.contains ![2, 2] := fun i ↦ by
      fin_cases i <;> exact (AxisInterval.contains_both 2 3 2).mpr (by norm_num)
    by_cases hc : c = ⟨0, hφ⟩
    · subst hc; simp [hin]
    · have hne : (⟨0, hφ⟩ : Fin φ) ≠ c := Ne.symm hc
      simp [hin, hc, hne]
  have htr_cw : ∀ c : Fin φ,
      colorWeight (incExclPointsOne φ hφ) incExclTRQuery.contains c ≠ 0 := by
    intro c
    have h1 : incExclPointsOne φ hφ =
        [ColoredPoint.unweighted ![2, 2] ⟨0, hφ⟩] ++ incExclPointsZero φ := rfl
    rw [h1, colorWeight_append, (colorWeight_incExclZero φ c).1]
    omega
  have hcorr_r :
      CorrectReport (incExclPointsOne φ hφ) incExclRectQuery.contains [(⟨0, hφ⟩, 1)] := by
    refine ⟨by simp, ?_, ?_⟩
    · intro c w hm; simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩; simp [hrect_cw]
    · intro c hc; rw [hrect_cw c] at hc ⊢
      split_ifs at hc with h0
      · subst h0; simp
      · exact absurd rfl hc
  have hcorr_tr : CorrectReport (incExclPointsOne φ hφ) incExclTRQuery.contains
      ((List.finRange φ).map fun c ↦
        (c, colorWeight (incExclPointsOne φ hφ) incExclTRQuery.contains c)) := by
    refine ⟨by simp [Function.comp_def, List.nodup_finRange], ?_, ?_⟩
    · intro c w hm; simp only [List.mem_map, Prod.mk.injEq] at hm
      rcases hm with ⟨c', _, rfl, rfl⟩; exact ⟨rfl, htr_cw c'⟩
    · intro c _; exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
  exact ⟨by simpa using hcorr_r.length_eq.symm, by simpa using hcorr_tr.length_eq.symm⟩

/-! ### General `2d`-sided boxes (`col:tradeoff_datastructure_general_boxes`, `main.tex:557-563`) -/

/-- Flip coordinates of a point in `ℝ^d` along every `.lower` axis of a `d`-sided signature `sig`
so that every `d`-sided box query reduces to a standard dominance query `(-∞, b_i]`. -/
@[expose] public def flipPointForSig {d φ : ℕ} {W : Type*} (sig : BoxSignature d)
    (p : ColoredPoint d φ ℝ W) : ColoredPoint d φ ℝ W :=
  ⟨fun i ↦ if sig i = .lower then -p.coord i else p.coord i, p.color, p.weight⟩

/-- Convert a `d`-sided `BoxQuery` (`∀ i, sig i ≠ .both`) into a `DominanceQuery d ℝ` under the
coordinate reflection `flipPointForSig sig`. -/
@[expose] public def boxToDominanceQuery {d : ℕ} {sig : BoxSignature d}
    (Q : BoxQuery d ℝ sig) : DominanceQuery d ℝ :=
  ⟨fun i ↦ match sig i, Q.axis i with
    | .upper, .upper b => b
    | .lower, .lower a => -a
    | .both, .both _ b => b⟩

private theorem no_both_of_totalSides_eq {d : ℕ} {sig : BoxSignature d}
    (hsig : sig.totalSides = d) (i : Fin d) : sig i ≠ .both := by
  intro hb
  have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ (sig j).sides) (Finset.mem_univ i)
  have hrest : d - 1 ≤ ∑ j ∈ Finset.univ.erase i, (sig j).sides := by
    calc d - 1 = (Finset.univ.erase i).card := by simp
      _ = ∑ _j ∈ Finset.univ.erase i, 1 := by simp
      _ ≤ ∑ j ∈ Finset.univ.erase i, (sig j).sides := by
        apply Finset.sum_le_sum; intro j _; cases sig j <;> simp
  have hd1 : 1 ≤ d := Fin.pos i
  rw [hb, AxisSideSpec.sides_both] at h1
  rw [BoxSignature.totalSides_eq_sum] at hsig
  omega

private theorem flip_contains_iff {d : ℕ} {sig : BoxSignature d} (hsig : sig.totalSides = d)
    (Q : BoxQuery d ℝ sig) (x : Fin d → ℝ) :
    (boxToDominanceQuery Q).contains (fun i ↦ if sig i = .lower then -x i else x i) ↔
      Q.contains x := by
  rw [DominanceQuery.contains_iff, BoxQuery.contains_iff]
  unfold boxToDominanceQuery
  apply forall_congr'; intro i
  have hnb := no_both_of_totalSides_eq hsig i
  have h1 : ∀ (sp : AxisSideSpec) (I : AxisInterval ℝ sp), sp ≠ .both →
      (((if sp = .lower then -x i else x i) ≤
        match sp, I with
        | .upper, .upper b => b
        | .lower, .lower a => -a
        | .both, .both _ b => b) ↔ I.contains (x i)) := by
    intro sp I hne
    cases I with
    | upper b => simp
    | lower a => simp
    | both _ _ => exact absurd rfl hne
  exact h1 (sig i) (Q.axis i) hnb

/-- Base `d`-sided box data structure (`d = m + 2`) built from `DominanceDS m` via coordinate
reflection (returning an empty `0`-size structure on `[]`). -/
public noncomputable def buildDSidedBoxDS (m : ℕ) {φ : ℕ} {W : Type*} [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) (sig : BoxSignature (m + 2)) (_ : sig.totalSides = m + 2) :
    PointSet (m + 2) φ ℝ W → Timed (BoxDS (m + 2) φ ℝ W sig)
  | [] => ⟨⟨0, fun _ ↦ ⟨[], 1⟩⟩, 1⟩
  | p :: ps =>
    let P := p :: ps
    let flipped := P.map (flipPointForSig sig)
    let rDom := DominanceDS.buildTimed m s flipped
    ⟨⟨rDom.val.size, fun Q ↦ rDom.val.query (boxToDominanceQuery Q)⟩, rDom.steps + P.length + 1⟩

/-- Full `(2d)`-sided axis-aligned box data structure (`d = m + 2 ≥ 2`) built by lifting
`DominanceDS m` across `d` sides via `buildMultiSideDS`. -/
public noncomputable def buildGeneralBoxDS (m : ℕ) {φ : ℕ} {W : Type*} [AddCommMonoid W]
    [DecidableEq W] (s : ℕ) (P : PointSet (m + 2) φ ℝ W) :
    Timed (BoxDS (m + 2) φ ℝ W (BoxSignature.fullBox (m + 2))) :=
  buildMultiSideDS (m + 2) le_rfl (buildDSidedBoxDS m s) (m + 2)
    (BoxSignature.fullBox (m + 2)) (by simp [BoxSignature.totalSides_fullBox]; ring) P

/-- Helper: `colorWeight` under `flipPointForSig` matches `Q.contains`. -/
private theorem colorWeight_flip {d φ : ℕ} {W : Type*} [AddCommMonoid W]
    {sig : BoxSignature d} (hsig : sig.totalSides = d)
    (P : PointSet d φ ℝ W) (Q : BoxQuery d ℝ sig) (c : Fin φ) :
    colorWeight (P.map (flipPointForSig sig)) (boxToDominanceQuery Q).contains c =
      colorWeight P Q.contains c := by
  induction P with
  | nil => simp [colorWeight_nil]
  | cons p ps ih =>
    have h1 : p :: ps = [p] ++ ps := rfl
    have h2 : flipPointForSig sig p :: ps.map (flipPointForSig sig) =
        [flipPointForSig sig p] ++ ps.map (flipPointForSig sig) := rfl
    rw [List.map_cons, h2, colorWeight_append, colorWeight_singleton,
      h1, colorWeight_append, colorWeight_singleton, ih]
    congr 1
    simp only [flipPointForSig, flip_contains_iff hsig Q p.coord]

/-- **Theorem `col:tradeoff_datastructure_general_boxes` (weighted version)** (`main.tex:557-565`):
For any fixed dimension `d = m + 2 ≥ 2`, any set `P` of `n` colored weighted points in `ℝ^d`
(zero-sum-free `W`), and any parameter `2 ≤ s ≤ n`:
- Space: `O_d(n log^d n (s log_s n)^{d - 1})`,
- Preprocessing time: `O_d(n log^{d + 1} n (s log_s n)^{d - 1})`,
- Query time: `O_d(log n log_s^{d - 2} n + k log_s^{d - 1} n)` for arbitrary `2d`-sided boxes. -/
public theorem col_tradeoff_datastructure_general_boxes_weighted (m : ℕ) {φ : ℕ} {W : Type*}
    [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (P : PointSet (m + 2) φ ℝ W) (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let d := m + 2
    let r := buildGeneralBoxDS m s P
    let ds := r.val
    (ds.size : ℝ) ≤
        ((28 : ℝ) ^ d * (36 * 18 ^ m * 3) + 1) * (P.length : ℝ) * (logBase 2 P.length) ^ d *
          ((s : ℝ) * logBase s P.length) ^ (m + 1) ∧
      (r.steps : ℝ) ≤
        ((64 : ℝ) ^ d * (1230 * 18 ^ m * 3) + 3) * (P.length : ℝ) * (logBase 2 P.length) ^ (d + 1) *
          ((s : ℝ) * logBase s P.length) ^ (m + 1) ∧
      ∀ Q : BoxQuery d ℝ (BoxSignature.fullBox d),
        let res := ds.query Q
        let k := outputComplexity P Q.contains
        CorrectReport P Q.contains res.val ∧
        (res.steps : ℝ) ≤
          (2 : ℝ) ^ d * ((domQ0Const m + 7) * logBase 2 P.length * (logBase s P.length) ^ m +
            (domQ1Const m + 3) * (k : ℝ) * (logBase s P.length) ^ (m + 1)) := by
  have hn2 : 2 ≤ P.length := le_trans hs hsn
  let d := m + 2
  set n := P.length
  have hmax_n : max 1 n = n := max_eq_right (by omega)
  have hclog2_ge1 : 1 ≤ Nat.clog 2 n := by
    have h1 := Nat.clog_mono_right 2 hn2
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hmax_G : max 1 (Nat.clog 2 n) = Nat.clog 2 n := max_eq_right hclog2_ge1
  set Ls := Nat.clog s n + 1
  set G := Nat.clog 2 n
  set A_sz := 36 * 6 ^ m * (s * Ls) ^ (m + 1)
  set A_st := 612 * 6 ^ m * (s * Ls) ^ (m + 1) * G
  set S : ℕ → ℕ := fun N ↦ A_sz * N
  set B : ℕ → ℕ := fun N ↦ A_st * N
  set Qfun : ℕ → ℕ → ℕ := fun _ k ↦ domQ0 s n m + domQ1 s n m * k + 1
  have hAsz_ge1 : 1 ≤ A_sz := by
    have : 1 ≤ s * Ls := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hAst_ge1 : 1 ≤ A_st := by
    have : 1 ≤ s * Ls := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbase : ∀ (sig : BoxSignature d) (hsig : sig.totalSides = d)
      (P' : PointSet d φ ℝ W), P'.length ≤ n →
      let r := buildDSidedBoxDS m s sig hsig P'
      r.val.size ≤ S P'.length + 1 ∧ r.steps ≤ B P'.length + 3 ∧
      ∀ q, let res := r.val.query q
        CorrectReport P' q.contains res.val ∧
        res.steps ≤ Qfun P'.length (outputComplexity P' q.contains) := by
    intro sig hsig P' hP'
    cases P' with
    | nil =>
      refine ⟨by simp [buildDSidedBoxDS], by simp [buildDSidedBoxDS], fun q ↦ ?_⟩
      refine ⟨⟨List.nodup_nil, (fun _ _ h ↦ by cases h), fun c hc ↦ ?_⟩,
        by simp [buildDSidedBoxDS, Qfun]⟩
      simp [colorWeight_nil] at hc
    | cons p ps =>
      have hP'_pos : 1 ≤ (p :: ps).length := by simp
      have hml : ((p :: ps).map (flipPointForSig sig)).length = (p :: ps).length :=
        List.length_map ..
      obtain ⟨hds_sz, hds_st, hds_q⟩ :=
        DominanceDS.buildTimed_spec m hzero s hs n ((p :: ps).map (flipPointForSig sig))
          (by rw [hml]; exact hP')
      rw [hmax_n, hml, max_eq_right hP'_pos] at hds_sz hds_st
      rw [hmax_G] at hds_st
      refine ⟨by dsimp only [buildDSidedBoxDS, S, A_sz, Ls] at hds_sz ⊢; omega, ?_, ?_⟩
      · dsimp only [buildDSidedBoxDS, B, A_st, Ls, G] at hds_st ⊢
        have h1 : 1 ≤ 6 ^ m * (s * (Nat.clog s n + 1)) ^ (m + 1) * Nat.clog 2 n := by
          have : 1 ≤ s * (Nat.clog s n + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hP1 : (p :: ps).length + 1 ≤ 2 * (p :: ps).length := by
          simp only [List.length_cons]; omega
        have h2 : 2 * (p :: ps).length ≤
            2 * (6 ^ m * (s * (Nat.clog s n + 1)) ^ (m + 1) * Nat.clog 2 n) * (p :: ps).length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
        have hE : 612 * 6 ^ m * (s * (Nat.clog s n + 1)) ^ (m + 1) * Nat.clog 2 n *
            (p :: ps).length =
            610 * 6 ^ m * (s * (Nat.clog s n + 1)) ^ (m + 1) * Nat.clog 2 n * (p :: ps).length +
            2 * (6 ^ m * (s * (Nat.clog s n + 1)) ^ (m + 1) * Nat.clog 2 n) *
              (p :: ps).length := by
          ring
        omega
      · intro q
        obtain ⟨hc, hqs⟩ := hds_q (boxToDominanceQuery q)
        have hcw := colorWeight_flip hsig (p :: ps) q
        have hk_eq : outputComplexity ((p :: ps).map (flipPointForSig sig))
            (boxToDominanceQuery q).contains = outputComplexity (p :: ps) q.contains :=
          outputComplexity_congr_colorWeight hcw
        refine ⟨⟨hc.nodup_colors,
          fun c w hm ↦ by rw [← hcw c]; exact hc.sound c w hm,
          fun c hne ↦ by rw [← hcw c] at hne ⊢; exact hc.complete c hne⟩, ?_⟩
        dsimp only [buildDSidedBoxDS, Qfun] at hqs ⊢
        rw [hk_eq] at hqs
        omega
  obtain ⟨hsz, hst, hq⟩ :=
    lemma_increase_number_of_sides hzero d le_rfl n S B Qfun
      (fun _ _ h ↦ Nat.mul_le_mul_left _ h) (fun a b ↦ by simp [S, Nat.mul_add])
      (fun k ↦ Nat.le_mul_of_pos_left k hAsz_ge1)
      (fun _ _ h ↦ Nat.mul_le_mul_left _ h) (fun a b ↦ by simp [B, Nat.mul_add])
      (fun k ↦ Nat.le_mul_of_pos_left k hAst_ge1)
      (fun _ _ _ _ _ hk ↦ by
        dsimp only [Qfun]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) _)
      (buildDSidedBoxDS m s) hbase d (BoxSignature.fullBox d)
      (by simp [BoxSignature.totalSides_fullBox]; ring) P le_rfl
  -- Convert discrete bounds to real asymptotic bounds!
  obtain ⟨hlog_s_ge1, hclog_s_le⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hlog_2_ge1, hclog_2_le⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hn2
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hlog_2_ge1 hclog_2_le
  have hclog_n1 : Nat.clog 2 (n + 1) ≤ Nat.clog 2 n + 1 := by
    have h1 : n + 1 ≤ 2 * n := by omega
    have h2 : 2 * n ≤ 2 ^ (Nat.clog 2 n + 1) := by
      rw [pow_succ']; have := Nat.le_pow_clog (by decide : 1 < 2) n; omega
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_trans h1 h2)
  have hL2_le : ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) ≤ 4 * logBase 2 n := by
    have h1 : ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) ≤ (Nat.clog 2 n : ℝ) + 2 := by
      have : Nat.clog 2 (n + 1) + 1 ≤ Nat.clog 2 n + 2 := by omega
      exact_mod_cast this
    linarith
  have hLs_le : ((Ls : ℕ) : ℝ) ≤ 3 * logBase s n := by
    dsimp only [Ls]; push_cast; linarith
  have hsLs_pow : (((s * Ls) ^ (m + 1) : ℕ) : ℝ) ≤
      (3 : ℝ) ^ (m + 1) * ((s : ℝ) * logBase s n) ^ (m + 1) := by
    have h1 : ((s * Ls : ℕ) : ℝ) ≤ 3 * ((s : ℝ) * logBase s n) := by
      have hc : ((s * Ls : ℕ) : ℝ) = (s : ℝ) * (Ls : ℝ) := by push_cast; rfl
      rw [hc]
      calc (s : ℝ) * (Ls : ℝ) ≤ (s : ℝ) * (3 * logBase s n) :=
            mul_le_mul_of_nonneg_left hLs_le (Nat.cast_nonneg s)
        _ = 3 * ((s : ℝ) * logBase s n) := by ring
    calc (((s * Ls) ^ (m + 1) : ℕ) : ℝ) = ((s * Ls : ℕ) : ℝ) ^ (m + 1) := by push_cast; rfl
      _ ≤ (3 * ((s : ℝ) * logBase s n)) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
      _ = (3 : ℝ) ^ (m + 1) * ((s : ℝ) * logBase s n) ^ (m + 1) := mul_pow ..
  have hbase_ge1 : (1 : ℝ) ≤ (n : ℝ) * (logBase 2 n) ^ d * ((s : ℝ) * logBase s n) ^ (m + 1) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h2 : (1 : ℝ) ≤ (logBase 2 n) ^ d := one_le_pow₀ hlog_2_ge1
    have h3 : (1 : ℝ) ≤ ((s : ℝ) * logBase s n) ^ (m + 1) :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast (show 1 ≤ s by omega)) hlog_s_ge1)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hbase_st_ge1 : (1 : ℝ) ≤
      (n : ℝ) * (logBase 2 n) ^ (d + 1) * ((s : ℝ) * logBase s n) ^ (m + 1) := by
    have h1 : (logBase 2 n) ^ d ≤ (logBase 2 n) ^ (d + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hlog_2_ge1
    have h2 : (n : ℝ) * (logBase 2 n) ^ d * ((s : ℝ) * logBase s n) ^ (m + 1) ≤
        (n : ℝ) * (logBase 2 n) ^ (d + 1) * ((s : ℝ) * logBase s n) ^ (m + 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    linarith
  obtain ⟨hq0_R, hq1_R⟩ := domQ0_domQ1_real_bounds hs hsn m
  refine ⟨?_, ?_, ?_⟩
  · -- Space bound
    have hszR : ((buildGeneralBoxDS m s P).val.size : ℝ) ≤
        ((7 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ^ d * (A_sz : ℝ) * (n : ℝ) + 1 := by
      have hc : (((7 * (Nat.clog 2 (n + 1) + 1)) ^ d * (A_sz * n) + 1 : ℕ) : ℝ) =
          ((7 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ^ d * (A_sz : ℝ) * (n : ℝ) + 1 := by
        push_cast; ring
      rw [← hc]; exact_mod_cast hsz
    have h7L : ((7 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ^ d ≤
        (28 : ℝ) ^ d * (logBase 2 n) ^ d := by
      have h1 : ((7 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ≤ 28 * logBase 2 n := by
        have : ((7 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) =
            7 * ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [this]; linarith
      calc ((7 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ^ d
          ≤ (28 * logBase 2 n) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 d
        _ = (28 : ℝ) ^ d * (logBase 2 n) ^ d := mul_pow ..
    have hAsz_R : (A_sz : ℝ) ≤ (36 * 18 ^ m * 3 : ℝ) * ((s : ℝ) * logBase s n) ^ (m + 1) := by
      have hc : (A_sz : ℝ) = 36 * (6 : ℝ) ^ m * (((s * Ls) ^ (m + 1) : ℕ) : ℝ) := by
        dsimp only [A_sz]; push_cast; rfl
      rw [hc]
      have hm := mul_le_mul_of_nonneg_left hsLs_pow (by positivity : (0 : ℝ) ≤ 36 * (6 : ℝ) ^ m)
      have h18 : (18 : ℝ) ^ m = 6 ^ m * 3 ^ m := by
        rw [show (18 : ℝ) = 6 * 3 by norm_num, mul_pow]
      have hE : 36 * (6 : ℝ) ^ m *
          ((3 : ℝ) ^ (m + 1) * ((s : ℝ) * logBase s n) ^ (m + 1)) =
          (36 * 18 ^ m * 3 : ℝ) * ((s : ℝ) * logBase s n) ^ (m + 1) := by
        rw [h18, pow_succ (3 : ℝ) m]; ring
      linarith
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul h7L hAsz_R (Nat.cast_nonneg A_sz) (by positivity)) (Nat.cast_nonneg n)
    have hE : (28 : ℝ) ^ d * (logBase 2 n) ^ d *
        ((36 * 18 ^ m * 3 : ℝ) * ((s : ℝ) * logBase s n) ^ (m + 1)) * (n : ℝ) =
        ((28 : ℝ) ^ d * (36 * 18 ^ m * 3)) * (n : ℝ) * (logBase 2 n) ^ d *
          ((s : ℝ) * logBase s n) ^ (m + 1) := by ring
    linarith
  · -- Build steps bound
    have hstR : ((buildGeneralBoxDS m s P).steps : ℝ) ≤
        ((16 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ^ d * (A_st : ℝ) * (n : ℝ) + 3 := by
      have hc : (((16 * (Nat.clog 2 (n + 1) + 1)) ^ d * (A_st * n) + 3 : ℕ) : ℝ) =
          ((16 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ^ d * (A_st : ℝ) * (n : ℝ) + 3 := by
        push_cast; ring
      rw [← hc]; exact_mod_cast hst
    have h16L : ((16 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ^ d ≤
        (64 : ℝ) ^ d * (logBase 2 n) ^ d := by
      have h1 : ((16 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ≤ 64 * logBase 2 n := by
        have : ((16 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) =
            16 * ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [this]; linarith
      calc ((16 * (Nat.clog 2 (n + 1) + 1) : ℕ) : ℝ) ^ d
          ≤ (64 * logBase 2 n) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 d
        _ = (64 : ℝ) ^ d * (logBase 2 n) ^ d := mul_pow ..
    have hAst_R : (A_st : ℝ) ≤
        (1230 * 18 ^ m * 3 : ℝ) * logBase 2 n * ((s : ℝ) * logBase s n) ^ (m + 1) := by
      have hc : (A_st : ℝ) = 612 * (6 : ℝ) ^ m *
          ((((s * Ls) ^ (m + 1) : ℕ) : ℝ) * (Nat.clog 2 n : ℝ)) := by
        dsimp only [A_st, G]; push_cast; ring
      rw [hc]
      have hp := mul_le_mul hsLs_pow hclog_2_le (Nat.cast_nonneg _) (by positivity)
      have hm := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 612 * (6 : ℝ) ^ m)
      have h18 : (18 : ℝ) ^ m = 6 ^ m * 3 ^ m := by
        rw [show (18 : ℝ) = 6 * 3 by norm_num, mul_pow]
      have hE : 612 * (6 : ℝ) ^ m *
          (((3 : ℝ) ^ (m + 1) * ((s : ℝ) * logBase s n) ^ (m + 1)) * (2 * logBase 2 n)) =
          (1224 * 18 ^ m * 3 : ℝ) * logBase 2 n * ((s : ℝ) * logBase s n) ^ (m + 1) := by
        rw [h18, pow_succ (3 : ℝ) m]; ring
      have hle : (1224 * 18 ^ m * 3 : ℝ) * logBase 2 n * ((s : ℝ) * logBase s n) ^ (m + 1) ≤
          (1230 * 18 ^ m * 3 : ℝ) * logBase 2 n * ((s : ℝ) * logBase s n) ^ (m + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        have : (0 : ℝ) ≤ (18 : ℝ) ^ m := by positivity
        linarith
      linarith
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul h16L hAst_R (Nat.cast_nonneg A_st) (by positivity)) (Nat.cast_nonneg n)
    have hE : (64 : ℝ) ^ d * (logBase 2 n) ^ d *
        ((1230 * 18 ^ m * 3 : ℝ) * logBase 2 n * ((s : ℝ) * logBase s n) ^ (m + 1)) * (n : ℝ) =
        ((64 : ℝ) ^ d * (1230 * 18 ^ m * 3)) * (n : ℝ) * (logBase 2 n) ^ (d + 1) *
          ((s : ℝ) * logBase s n) ^ (m + 1) := by
      rw [pow_succ]; ring
    linarith
  · -- Query correctness and time bound
    intro Q
    obtain ⟨hcorr, hqs⟩ := hq Q
    refine ⟨hcorr, ?_⟩
    set k := outputComplexity P Q.contains
    have hqs' : ((buildGeneralBoxDS m s P).val.query Q).steps ≤
        2 ^ d * (domQ0 s n m + domQ1 s n m * k + 1 + (Nat.clog 2 (n + 1) + 3 * k + 3)) := by
      have hle : ((buildGeneralBoxDS m s P).val.query Q).steps +
          (Nat.clog 2 (n + 1) + 3 * k + 3) ≤
          2 ^ d * (domQ0 s n m + domQ1 s n m * k + 1 + (Nat.clog 2 (n + 1) + 3 * k + 3)) := hqs
      omega
    have hqR : (((buildGeneralBoxDS m s P).val.query Q).steps : ℝ) ≤
        (2 : ℝ) ^ d * ((domQ0 s n m : ℝ) + (domQ1 s n m : ℝ) * (k : ℝ) +
          ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) + 3 * (k : ℝ) + 3) := by
      have hc : ((2 ^ d * (domQ0 s n m + domQ1 s n m * k + 1 +
          (Nat.clog 2 (n + 1) + 3 * k + 3)) : ℕ) : ℝ) =
          (2 : ℝ) ^ d * ((domQ0 s n m : ℝ) + (domQ1 s n m : ℝ) * (k : ℝ) +
            ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) + 3 * (k : ℝ) + 3) := by push_cast; ring
      rw [← hc]; exact_mod_cast hqs'
    have hpow_s_ge1 : (1 : ℝ) ≤ (logBase s n) ^ m := one_le_pow₀ hlog_s_ge1
    have hpow_s1_ge1 : (1 : ℝ) ≤ (logBase s n) ^ (m + 1) := one_le_pow₀ hlog_s_ge1
    have hinner : (domQ0 s n m : ℝ) + (domQ1 s n m : ℝ) * (k : ℝ) +
        ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) + 3 * (k : ℝ) + 3 ≤
        (domQ0Const m + 7) * logBase 2 n * (logBase s n) ^ m +
          (domQ1Const m + 3) * (k : ℝ) * (logBase s n) ^ (m + 1) := by
      have h1 : ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) + 3 ≤
          7 * logBase 2 n * (logBase s n) ^ m := by
        have hA : ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) + 3 ≤ 7 * logBase 2 n := by linarith
        exact le_trans hA (le_mul_of_one_le_right (by linarith) hpow_s_ge1)
      have h2 : (domQ1 s n m : ℝ) * (k : ℝ) + 3 * (k : ℝ) ≤
          (domQ1Const m + 3) * (k : ℝ) * (logBase s n) ^ (m + 1) := by
        have hA : (domQ1 s n m : ℝ) * (k : ℝ) ≤
            domQ1Const m * (logBase s n) ^ (m + 1) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hq1_R (Nat.cast_nonneg k)
        have hB : 3 * (k : ℝ) ≤ 3 * (k : ℝ) * (logBase s n) ^ (m + 1) :=
          le_mul_of_one_le_right (by positivity) hpow_s1_ge1
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
    linarith

/-- **Theorem `col:tradeoff_datastructure_general_boxes`** (`main.tex:557-563`, unweighted `ℝ^d`,
`d = m + 2 ≥ 2`). -/
public theorem col_tradeoff_datastructure_general_boxes (m : ℕ) {φ : ℕ}
    (P : PointSet (m + 2) φ ℝ ℕ) (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ P.length) :
    let d := m + 2
    let r := buildGeneralBoxDS m s P
    let ds := r.val
    (ds.size : ℝ) ≤
        ((28 : ℝ) ^ d * (36 * 18 ^ m * 3) + 1) * (P.length : ℝ) * (logBase 2 P.length) ^ d *
          ((s : ℝ) * logBase s P.length) ^ (m + 1) ∧
      (r.steps : ℝ) ≤
        ((64 : ℝ) ^ d * (1230 * 18 ^ m * 3) + 3) * (P.length : ℝ) * (logBase 2 P.length) ^ (d + 1) *
          ((s : ℝ) * logBase s P.length) ^ (m + 1) ∧
      ∀ Q : BoxQuery d ℝ (BoxSignature.fullBox d),
        let res := ds.query Q
        let k := outputComplexity P Q.contains
        CorrectReport P Q.contains res.val ∧
        (res.steps : ℝ) ≤
          (2 : ℝ) ^ d * ((domQ0Const m + 7) * logBase 2 P.length * (logBase s P.length) ^ m +
            (domQ1Const m + 3) * (k : ℝ) * (logBase s P.length) ^ (m + 1)) :=
  col_tradeoff_datastructure_general_boxes_weighted m
    (fun _ _ hab ↦ Nat.add_eq_zero_iff.mp hab) P s hs hsn

/-! ### Strictly output-sensitive `s = ⌈n^{ε/d}⌉` corollary (`main.tex:567-579`) -/

/-- **Strictly output-sensitive general-box corollary** (`main.tex:567-579`):
For every fixed dimension `d = m + 2 ≥ 2` and every `ε > 0`, there exist constants `C_sp, C_q > 0`
and threshold `N₀ : ℕ` (depending only on `d` and `ε`) such that for every `n ≥ N₀`-point colored
set `P` in `ℝ^d`, choosing `s = max 2 ⌈n^{min ε 1 / d}⌉₊` yields a `2d`-sided box frequency
reporting data structure with:
- Space `≤ C_sp * n^{1 + ε}`,
- Preprocessing time `≤ C_sp * n^{1 + ε}`,
- Strictly output-sensitive query time `≤ C_q * (logBase 2 n + k)`. -/
public theorem corollary_strictly_output_sensitive_boxes (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C_sp C_q : ℝ) (N₀ : ℕ), 0 < C_sp ∧ 0 < C_q ∧
      ∀ {φ : ℕ} (P : PointSet (m + 2) φ ℝ ℕ), N₀ ≤ P.length →
        let d := m + 2
        let δ := min ε 1 / (d : ℝ)
        let s := max 2 ⌈(P.length : ℝ) ^ δ⌉₊
        let r := buildGeneralBoxDS m s P
        let ds := r.val
        2 ≤ s ∧ s ≤ P.length ∧
        (ds.size : ℝ) ≤ C_sp * (P.length : ℝ) ^ (1 + ε) ∧
        (r.steps : ℝ) ≤ C_sp * (P.length : ℝ) ^ (1 + ε) ∧
        ∀ Q : BoxQuery d ℝ (BoxSignature.fullBox d),
          let res := ds.query Q
          let k := outputComplexity P Q.contains
          CorrectReport P Q.contains res.val ∧
          (res.steps : ℝ) ≤ C_q * (logBase 2 P.length + (k : ℝ)) := by
  set d := m + 2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set δ := min ε 1 / (d : ℝ)
  have hδ_pos : 0 < δ := div_pos (lt_min hε one_pos) hd_pos
  have hδ_le_half : δ ≤ (1 / 2 : ℝ) := by
    have hmin : min ε 1 ≤ 1 := min_le_right ε 1
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    dsimp only [δ]
    exact (div_le_iff₀ hd_pos).mpr (by linarith)
  have hdδ_le_ε : (d : ℝ) * δ ≤ ε := by
    dsimp only [δ]
    rw [mul_div_cancel₀ _ (ne_of_gt hd_pos)]
    exact min_le_left ε 1
  -- Asymptotic bound: eventually `(logBase 2 x) ^ (d + 1) ≤ x ^ δ`!
  set γ := δ / ((d + 1 : ℕ) : ℝ)
  have hγ_pos : 0 < γ := div_pos hδ_pos (by positivity)
  have hlittle := isLittleO_log_rpow_atTop hγ_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := (hlittle.bound hlog2_pos).exists_forall_of_atTop
  obtain ⟨X₀, hX₀⟩ := hev
  -- Pick `N₀ = max 16 (⌈max 0 X₀⌉₊ + 1)` so `n ≥ 16`, `n ≥ X₀`, and `2 ≤ s ≤ n`:
  set N₀ := max 16 (⌈max 0 X₀⌉₊ + 1)
  set C_sp := ((64 : ℝ) ^ d * (1230 * 18 ^ m * 3) + 3) * (2 / δ) ^ (m + 1)
  set C_q := (2 : ℝ) ^ d * max ((domQ0Const m + 7) * (1 / δ) ^ m)
    ((domQ1Const m + 3) * (1 / δ) ^ (m + 1))
  have hdom0_pos : 0 < domQ0Const m + 7 := by have := domQ0Const_pos m; linarith
  have hdom1_pos : 0 < domQ1Const m + 3 := by have := domQ1Const_pos m; linarith
  refine ⟨C_sp, C_q, N₀, by positivity, by positivity, ?_⟩
  intro φ P hN
  set n := P.length
  set s := max 2 ⌈(n : ℝ) ^ δ⌉₊
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hN
  have hnR_ge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hnR_ge1 (le_of_lt hδ_pos)
  have hs_ge2 : 2 ≤ s := le_max_left _ _
  have hs_le_n : s ≤ n := by
    apply max_le (by omega)
    have h1 : (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR_ge1 hδ_le_half
    have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / 2 := by
      have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnR_pos)]
        norm_num
      have hnonneg : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have hceil : (⌈(n : ℝ) ^ δ⌉₊ : ℝ) < (n : ℝ) ^ δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlt : (⌈(n : ℝ) ^ δ⌉₊ : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hlt
  have hs_le_2rpow : (s : ℝ) ≤ 2 * (n : ℝ) ^ δ := by
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ δ := by linarith
    have hc : (⌈(n : ℝ) ^ δ⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ δ := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ δ by positivity); linarith
    have hmax : (s : ℝ) = max (2 : ℝ) (⌈(n : ℝ) ^ δ⌉₊ : ℝ) := by
      dsimp only [s]; push_cast; rfl
    rw [hmax]; exact max_le h2 hc
  have hlogBase_s_le : logBase s n ≤ 1 / δ := by
    have hs_ge_rpow : (n : ℝ) ^ δ ≤ (s : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 ⌈(n : ℝ) ^ δ⌉₊)
    have hlogs_ge : δ * Real.log (n : ℝ) ≤ Real.log (s : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hs_ge_rpow
      rwa [Real.log_rpow hnR_pos] at h1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlogs_pos : 0 < Real.log (s : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < s by omega))
    rw [logBase_eq_div, div_le_div_iff₀ hlogs_pos hδ_pos]
    linarith
  have hlog2_pow_le : (logBase 2 n) ^ (d + 1) ≤ (n : ℝ) ^ δ := by
    have hn_ge_X0 : X₀ ≤ (n : ℝ) := by
      have h1 : ⌈max 0 X₀⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hN
      have h2 : X₀ ≤ max 0 X₀ := le_max_right _ _
      have h3 : max 0 X₀ ≤ (⌈max 0 X₀⌉₊ : ℝ) := Nat.le_ceil _
      have h4 : (⌈max 0 X₀⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈max 0 X₀⌉₊ ≤ n by omega)
      linarith
    have hbd := hX₀ (n : ℝ) hn_ge_X0
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR_ge1
    have hrpow_nn : 0 ≤ (n : ℝ) ^ γ := by positivity
    rw [Real.norm_of_nonneg hlogn_nn, Real.norm_of_nonneg hrpow_nn] at hbd
    have h1 : logBase 2 n ≤ (n : ℝ) ^ γ := by
      rw [logBase_eq_div]
      exact (div_le_iff₀ hlog2_pos).mpr (by linarith)
    calc (logBase 2 n) ^ (d + 1)
        ≤ ((n : ℝ) ^ γ) ^ (d + 1) :=
          pow_le_pow_left₀ (div_nonneg hlogn_nn (le_of_lt hlog2_pos)) h1 (d + 1)
      _ = (n : ℝ) ^ (γ * ((d + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnR_pos)]
      _ = (n : ℝ) ^ δ := by
          congr 1; dsimp only [γ]; exact div_mul_cancel₀ δ (by positivity)
  have hlog2_ge1 : (1 : ℝ) ≤ logBase 2 n := by
    have := (nat_clog_le_two_mul_logBase (le_refl 2) (show 2 ≤ n by omega)).1
    norm_num at this; exact this
  have hlog2_pow_d_le : (logBase 2 n) ^ d ≤ (n : ℝ) ^ δ := by
    have : (logBase 2 n) ^ d ≤ (logBase 2 n) ^ (d + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hlog2_ge1
    linarith
  have hslog_le : (s : ℝ) * logBase s n ≤ (2 / δ) * (n : ℝ) ^ δ := by
    have hlogs_nn : 0 ≤ logBase s n := by
      have := (nat_clog_le_two_mul_logBase hs_ge2 hs_le_n).1; linarith
    calc (s : ℝ) * logBase s n ≤ (2 * (n : ℝ) ^ δ) * (1 / δ) :=
          mul_le_mul hs_le_2rpow hlogBase_s_le hlogs_nn (by positivity)
      _ = (2 / δ) * (n : ℝ) ^ δ := by ring
  have hrpow_combine : (n : ℝ) * (n : ℝ) ^ δ * ((n : ℝ) ^ δ) ^ (m + 1) ≤ (n : ℝ) ^ (1 + ε) := by
    have h1 : ((n : ℝ) ^ δ) ^ (m + 1) = (n : ℝ) ^ (δ * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnR_pos)]
    have h2 : (n : ℝ) * (n : ℝ) ^ δ * (n : ℝ) ^ (δ * ((m + 1 : ℕ) : ℝ)) =
        (n : ℝ) ^ (1 + (d : ℝ) * δ) := by
      have h1r : (n : ℝ) * (n : ℝ) ^ δ * (n : ℝ) ^ (δ * ((m + 1 : ℕ) : ℝ)) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ δ * (n : ℝ) ^ (δ * ((m + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_one]
      rw [h1r, ← Real.rpow_add hnR_pos, ← Real.rpow_add hnR_pos]
      congr 1; dsimp only [d]; push_cast; ring
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith)
  obtain ⟨hsz, hst, hq⟩ := col_tradeoff_datastructure_general_boxes m P s hs_ge2 hs_le_n
  refine ⟨hs_ge2, hs_le_n, ?_, ?_, ?_⟩
  · -- Space ≤ `C_sp * n^{1 + ε}`
    have hcoeff : ((28 : ℝ) ^ d * (36 * 18 ^ m * 3) + 1) ≤
        ((64 : ℝ) ^ d * (1230 * 18 ^ m * 3) + 3) := by
      have h28 : (28 : ℝ) ^ d ≤ (64 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have h36 : (36 * 18 ^ m * 3 : ℝ) ≤ (1230 * 18 ^ m * 3 : ℝ) := by
        have : (0 : ℝ) ≤ (18 : ℝ) ^ m := by positivity
        linarith
      have hm := mul_le_mul h28 h36 (by positivity) (by positivity)
      linarith
    have hsp1 : ((s : ℝ) * logBase s n) ^ (m + 1) ≤
        (2 / δ) ^ (m + 1) * ((n : ℝ) ^ δ) ^ (m + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by
        have := (nat_clog_le_two_mul_logBase hs_ge2 hs_le_n).1; positivity) hslog_le _
    calc ((buildGeneralBoxDS m s P).val.size : ℝ)
        ≤ ((28 : ℝ) ^ d * (36 * 18 ^ m * 3) + 1) * (n : ℝ) * (logBase 2 n) ^ d *
            ((s : ℝ) * logBase s n) ^ (m + 1) := hsz
      _ ≤ ((64 : ℝ) ^ d * (1230 * 18 ^ m * 3) + 3) * (n : ℝ) * (n : ℝ) ^ δ *
            ((2 / δ) ^ (m + 1) * ((n : ℝ) ^ δ) ^ (m + 1)) := by
          apply mul_le_mul _ hsp1 (by
            have := (nat_clog_le_two_mul_logBase hs_ge2 hs_le_n).1; positivity) (by positivity)
          apply mul_le_mul _ hlog2_pow_d_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
      _ = C_sp * ((n : ℝ) * (n : ℝ) ^ δ * ((n : ℝ) ^ δ) ^ (m + 1)) := by dsimp only [C_sp]; ring
      _ ≤ C_sp * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hrpow_combine (by positivity)
  · -- Build time ≤ `C_sp * n^{1 + ε}`
    have hsp1 : ((s : ℝ) * logBase s n) ^ (m + 1) ≤
        (2 / δ) ^ (m + 1) * ((n : ℝ) ^ δ) ^ (m + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by
        have := (nat_clog_le_two_mul_logBase hs_ge2 hs_le_n).1; positivity) hslog_le _
    calc ((buildGeneralBoxDS m s P).steps : ℝ)
        ≤ ((64 : ℝ) ^ d * (1230 * 18 ^ m * 3) + 3) * (n : ℝ) * (logBase 2 n) ^ (d + 1) *
            ((s : ℝ) * logBase s n) ^ (m + 1) := hst
      _ ≤ ((64 : ℝ) ^ d * (1230 * 18 ^ m * 3) + 3) * (n : ℝ) * (n : ℝ) ^ δ *
            ((2 / δ) ^ (m + 1) * ((n : ℝ) ^ δ) ^ (m + 1)) := by
          apply mul_le_mul _ hsp1 (by
            have := (nat_clog_le_two_mul_logBase hs_ge2 hs_le_n).1; positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog2_pow_le (by positivity)
      _ = C_sp * ((n : ℝ) * (n : ℝ) ^ δ * ((n : ℝ) ^ δ) ^ (m + 1)) := by dsimp only [C_sp]; ring
      _ ≤ C_sp * (n : ℝ) ^ (1 + ε) := mul_le_mul_of_nonneg_left hrpow_combine (by positivity)
  · -- Query time ≤ `C_q * (logBase 2 n + k)`
    intro Q
    obtain ⟨hcorr, hqs⟩ := hq Q
    refine ⟨hcorr, ?_⟩
    set k := outputComplexity P Q.contains
    have hlogs_nn : 0 ≤ logBase s n := by
      have := (nat_clog_le_two_mul_logBase hs_ge2 hs_le_n).1; linarith
    have hp0 : (logBase s n) ^ m ≤ (1 / δ) ^ m := pow_le_pow_left₀ hlogs_nn hlogBase_s_le m
    have hp1 : (logBase s n) ^ (m + 1) ≤ (1 / δ) ^ (m + 1) :=
      pow_le_pow_left₀ hlogs_nn hlogBase_s_le (m + 1)
    set M := max ((domQ0Const m + 7) * (1 / δ) ^ m) ((domQ1Const m + 3) * (1 / δ) ^ (m + 1))
    have h1 : (domQ0Const m + 7) * logBase 2 n * (logBase s n) ^ m ≤ M * logBase 2 n := by
      calc (domQ0Const m + 7) * logBase 2 n * (logBase s n) ^ m
          = ((domQ0Const m + 7) * (logBase s n) ^ m) * logBase 2 n := by ring
        _ ≤ ((domQ0Const m + 7) * (1 / δ) ^ m) * logBase 2 n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp0 (le_of_lt hdom0_pos))
              (by linarith)
        _ ≤ M * logBase 2 n := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have h2 : (domQ1Const m + 3) * (k : ℝ) * (logBase s n) ^ (m + 1) ≤ M * (k : ℝ) := by
      calc (domQ1Const m + 3) * (k : ℝ) * (logBase s n) ^ (m + 1)
          = ((domQ1Const m + 3) * (logBase s n) ^ (m + 1)) * (k : ℝ) := by ring
        _ ≤ ((domQ1Const m + 3) * (1 / δ) ^ (m + 1)) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (le_of_lt hdom1_pos))
              (Nat.cast_nonneg k)
        _ ≤ M * (k : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)
    have hsum : (domQ0Const m + 7) * logBase 2 n * (logBase s n) ^ m +
        (domQ1Const m + 3) * (k : ℝ) * (logBase s n) ^ (m + 1) ≤
        M * (logBase 2 n + (k : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
    have hCq_eq : C_q * (logBase 2 n + (k : ℝ)) = (2 : ℝ) ^ d * (M * (logBase 2 n + (k : ℝ))) := by
      dsimp only [C_q, M]; ring
    linarith

end Papers.arxiv_2603_11898
