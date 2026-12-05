module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuang Zhong, Masaki Kashima, Yaping Mao,
   "A Solution to the Kohayakawa–Prömel–Rödl Conjecture", arXiv:2610.27478,
   https://arxiv.org/abs/2610.27478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Configuration
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Projective-Plane Random Host Graph

This module formalizes the finite projective-plane incidence calculus and the projective-plane
random host graph construction under standard Lean axioms, following Section 3 of Chuang Zhong,
Masaki Kashima, and Yaping Mao, *A Solution to the Kohayakawa–Prömel–Rödl Conjecture*
(`arXiv:2610.27478`).

1. **Desarguesian projective plane of prime order `p`**:
   realizes the projective plane of prime order `p` on `DesarguesianPlane p`
   (`ℙ (ZMod p) (Fin 3 → ZMod p)`), equipping it with `Configuration.ProjectivePlane` and proving
   `Fintype.card (DesarguesianPlane p) = p ^ 2 + p + 1` and
   `Configuration.ProjectivePlane.order (DesarguesianPlane p) (DesarguesianPlane p) = p`.
2. **Projective-plane incidence double-counting and large line intersections**:
   develops point-set and line-pencil helpers `linePoints` and `pointLines` over arbitrary finite
   `Configuration.ProjectivePlane P L`, proves the first- and second-moment intersection identities
   for any `U : Set P`, and proves the second-moment incidence lower bound showing that whenever
   `64 * p ≤ |U|`, at least `3 * N / 4` lines satisfy `|U| / (4 * p) ≤ |U ∩ L|`.
3. **Incidence labelings, product probability measure, and random host graph**:
   defines the point-line incidence carrier `Incidence P L`, the uniform marginal `labelMarginal t`
   on `Fin t`, the product law `incidenceMeasure P L t` on `IncidenceLabeling P L t` together with
   coordinate/line independence and McDiarmid bounded-differences concentration helpers, the line
   label classes `lineClass`, the random host graph `hostGraph H ω`, induced embeddings of `H` from
   label transversals along a line, single-incidence edge-sensitivity `affectedPairs`, the nonedge
   density parameter `hostSigma H`, its lower bound `1 / t ≤ hostSigma H`, and the off-diagonal
   nonedge expectation identity `𝔼 Z_Γ(x, y) = σ`.

## Main declarations

* `Papers.arxiv_2610_27478.DesarguesianPlane`, `Papers.arxiv_2610_27478.card_desarguesianPlane`,
  `Papers.arxiv_2610_27478.order_desarguesianPlane`
* `Papers.arxiv_2610_27478.linePoints`, `Papers.arxiv_2610_27478.pointLines`,
  `Papers.arxiv_2610_27478.mkLine_eq_of_mem`, `Papers.arxiv_2610_27478.mkLine_symm`,
  `Papers.arxiv_2610_27478.sum_ncard_inter_linePoints`,
  `Papers.arxiv_2610_27478.sum_ncard_inter_linePoints_mul_sub_one`,
  `Papers.arxiv_2610_27478.sum_ncard_inter_linePoints_sq`,
  `Papers.arxiv_2610_27478.ncard_lines_large_inter_ge`
* `Papers.arxiv_2610_27478.Incidence`, `Papers.arxiv_2610_27478.IncidenceLabeling`,
  `Papers.arxiv_2610_27478.natCard_incidence`, `Papers.arxiv_2610_27478.labelMarginal`,
  `Papers.arxiv_2610_27478.incidenceMeasure`,
  `Papers.arxiv_2610_27478.isProbabilityMeasure_incidenceMeasure`,
  `Papers.arxiv_2610_27478.iIndepFun_eval_incidenceMeasure`,
  `Papers.arxiv_2610_27478.iIndepFun_lineLabeling_incidenceMeasure`,
  `Papers.arxiv_2610_27478.incidenceMeasure_real_eval_eq`,
  `Papers.arxiv_2610_27478.incidenceMeasure_real_abs_sub_integral_ge_le`
* `Papers.arxiv_2610_27478.lineClass`, `Papers.arxiv_2610_27478.hostGraph`,
  `Papers.arxiv_2610_27478.hostGraph_adj_of_mem_line`,
  `Papers.arxiv_2610_27478.hostGraph_embedding_of_lineClass`,
  `Papers.arxiv_2610_27478.affectedPairs`, `Papers.arxiv_2610_27478.ncard_affectedPairs`,
  `Papers.arxiv_2610_27478.hostSigma`, `Papers.arxiv_2610_27478.one_div_le_hostSigma`,
  `Papers.arxiv_2610_27478.incidenceMeasure_real_not_adj`,
  `Papers.arxiv_2610_27478.integral_not_adj_incidenceMeasure`

## Source correspondence (`ver_final.tex`)

* Prime-order projective plane (lines 643–653): `DesarguesianPlane`, `card_desarguesianPlane`,
  `order_desarguesianPlane`, `natCard_projectivization_fin_three_zmod`,
  `card_projectivization_fin_three_zmod`, `order_projectivization_fin_three_zmod`.
* Lemma 3.1 (`\label{lem:incidence}`, Eq. `\label{eq:large-line-intersection}`, lines 657–683):
  `sum_ncard_inter_linePoints`, `sum_ncard_inter_linePoints_mul_sub_one`,
  `sum_ncard_inter_linePoints_sq`, `ncard_lines_large_inter_ge`,
  `ncard_lines_large_inter_ge_of_nat`.
* Incidence probability space (lines 685–690): `Incidence`, `IncidenceLabeling`,
  `natCard_incidence`, `labelMarginal`, `incidenceMeasure`, `isProbabilityMeasure_incidenceMeasure`,
  `iIndepFun_eval_incidenceMeasure`, `iIndepFun_lineLabeling_incidenceMeasure`,
  `incidenceMeasure_real_eval_eq`, `incidenceMeasure_real_abs_sub_integral_ge_le`.
* Host graph and transversal copies (Eq. `\label{eq:host-rule}`, lines 691–702): `lineClass`,
  `hostGraph`, `hostGraph_adj_of_mem_line`, `hostGraph_adj_of_mem_lineClass`,
  `hostGraph_embedding_of_lineClass`, `affectedPairs`, `ncard_affectedPairs`.
* Nonedge density and expectation (Eqs. `\label{eq:sigma}`, lines 705–719): `hostSigma`,
  `one_div_le_hostSigma`,
  `hostSigma_le_one`, `incidenceMeasure_real_not_adj`, `integral_not_adj_incidenceMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped LinearAlgebra.Projectivization ENNReal

namespace Papers.arxiv_2610_27478

/-! ### 1. Desarguesian Projective Plane of Prime Order -/

section Desarguesian

/-- The Desarguesian projective plane of order `p`, realized as `ℙ (ZMod p) (Fin 3 → ZMod p)`. -/
@[expose]
def DesarguesianPlane (p : ℕ) [Fact p.Prime] : Type := ℙ (ZMod p) (Fin 3 → ZMod p)

/-- Definitional unfolding of `DesarguesianPlane`. -/
theorem DesarguesianPlane_def (p : ℕ) [Fact p.Prime] :
    DesarguesianPlane p = ℙ (ZMod p) (Fin 3 → ZMod p) := rfl

/-- `DesarguesianPlane p` is finite for prime `p`. -/
instance instFiniteDesarguesianPlane (p : ℕ) [Fact p.Prime] : Finite (DesarguesianPlane p) :=
  inferInstanceAs (Finite (ℙ (ZMod p) (Fin 3 → ZMod p)))

/-- Finite enumeration instance on `DesarguesianPlane p` for prime `p`. -/
noncomputable instance instFintypeDesarguesianPlane (p : ℕ) [Fact p.Prime] :
    Fintype (DesarguesianPlane p) := Fintype.ofFinite (DesarguesianPlane p)

/-- Point-line incidence membership on `DesarguesianPlane p` inherited from projective
orthogonality on `ℙ (ZMod p) (Fin 3 → ZMod p)`. -/
instance instMembershipDesarguesianPlane (p : ℕ) [Fact p.Prime] :
    Membership (DesarguesianPlane p) (DesarguesianPlane p) :=
  inferInstanceAs (Membership (ℙ (ZMod p) (Fin 3 → ZMod p)) (ℙ (ZMod p) (Fin 3 → ZMod p)))

/-- Projective-plane configuration structure on `DesarguesianPlane p` for prime `p`. -/
noncomputable instance instProjectivePlaneDesarguesianPlane (p : ℕ) [Fact p.Prime] :
    Configuration.ProjectivePlane (DesarguesianPlane p) (DesarguesianPlane p) :=
  inferInstanceAs
    (Configuration.ProjectivePlane (ℙ (ZMod p) (Fin 3 → ZMod p)) (ℙ (ZMod p) (Fin 3 → ZMod p)))

/-- Cardinality of `ℙ (ZMod p) (Fin 3 → ZMod p)` via `Nat.card` for prime `p`. -/
theorem natCard_projectivization_fin_three_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 3 → ZMod p)) = p ^ 2 + p + 1 := by
  rw [Projectivization.card_of_finrank (ZMod p) (Fin 3 → ZMod p)
      (Module.finrank_fin_fun (R := ZMod p) (n := 3)),
    Nat.card_zmod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- `Fintype.card` of `ℙ (ZMod p) (Fin 3 → ZMod p)` for prime `p`. -/
theorem card_projectivization_fin_three_zmod (p : ℕ) [Fact p.Prime]
    [Fintype (ℙ (ZMod p) (Fin 3 → ZMod p))] :
    Fintype.card (ℙ (ZMod p) (Fin 3 → ZMod p)) = p ^ 2 + p + 1 :=
  Fintype.card_eq_nat_card.trans (natCard_projectivization_fin_three_zmod p)

/-- The projective-plane order of `ℙ (ZMod p) (Fin 3 → ZMod p)` equals `p` for prime `p`. -/
theorem order_projectivization_fin_three_zmod (p : ℕ) [Fact p.Prime] :
    Configuration.ProjectivePlane.order
      (ℙ (ZMod p) (Fin 3 → ZMod p)) (ℙ (ZMod p) (Fin 3 → ZMod p)) = p := by
  let _ : Fintype (ℙ (ZMod p) (Fin 3 → ZMod p)) := Fintype.ofFinite _
  have hpts := Configuration.ProjectivePlane.card_points
    (ℙ (ZMod p) (Fin 3 → ZMod p)) (ℙ (ZMod p) (Fin 3 → ZMod p))
  rw [Fintype.card_eq_nat_card, natCard_projectivization_fin_three_zmod p] at hpts; nlinarith

/-- Cardinality of `DesarguesianPlane p` for prime `p`: `|V| = p ^ 2 + p + 1`. -/
theorem card_desarguesianPlane (p : ℕ) [Fact p.Prime] :
    Fintype.card (DesarguesianPlane p) = p ^ 2 + p + 1 :=
  Fintype.card_eq_nat_card.trans (natCard_projectivization_fin_three_zmod p)

/-- `Nat.card` form of the cardinality of `DesarguesianPlane p` for prime `p`. -/
theorem natCard_desarguesianPlane (p : ℕ) [Fact p.Prime] :
    Nat.card (DesarguesianPlane p) = p ^ 2 + p + 1 :=
  natCard_projectivization_fin_three_zmod p

/-- The projective-plane order of `DesarguesianPlane p` equals `p` for prime `p`. -/
theorem order_desarguesianPlane (p : ℕ) [Fact p.Prime] :
    Configuration.ProjectivePlane.order (DesarguesianPlane p) (DesarguesianPlane p) = p :=
  order_projectivization_fin_three_zmod p

end Desarguesian

/-! ### 2. Projective-Plane Incidence Identities and Large Line Intersections -/

section IncidenceCalculus

/-- The set `{x : P | x ∈ l}` of points incident to a line `l`. -/
@[expose]
def linePoints {P L : Type*} [Membership P L] (l : L) : Set P := {x : P | x ∈ l}

/-- Definitional unfolding of `linePoints`. -/
theorem linePoints_def {P L : Type*} [Membership P L] (l : L) :
    linePoints (P := P) l = {x : P | x ∈ l} := rfl

/-- Membership characterization for `linePoints`. -/
@[simp, grind =]
theorem mem_linePoints_iff {P L : Type*} [Membership P L] {l : L} {x : P} :
    x ∈ linePoints (P := P) l ↔ x ∈ l := Iff.rfl

/-- The set `{l : L | x ∈ l}` of lines passing through a point `x`. -/
@[expose]
def pointLines {P L : Type*} [Membership P L] (x : P) : Set L := {l : L | x ∈ l}

/-- Definitional unfolding of `pointLines`. -/
theorem pointLines_def {P L : Type*} [Membership P L] (x : P) :
    pointLines (L := L) x = {l : L | x ∈ l} := rfl

/-- Membership characterization for `pointLines`. -/
@[simp, grind =]
theorem mem_pointLines_iff {P L : Type*} [Membership P L] {x : P} {l : L} :
    l ∈ pointLines (L := L) x ↔ x ∈ l := Iff.rfl

/-- Every line in a finite projective plane of order `p` contains `p + 1` points. -/
theorem ncard_linePoints {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Finite P] [Finite L] (l : L) :
    (linePoints (P := P) l).ncard = Configuration.ProjectivePlane.order P L + 1 := by
  rw [Set.ncard_def, ← Configuration.ProjectivePlane.pointCount_eq P l, Configuration.pointCount]
  rfl

/-- Every point in a finite projective plane of order `p` lies on `p + 1` lines. -/
theorem ncard_pointLines {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Finite P] [Finite L] (x : P) :
    (pointLines (L := L) x).ncard = Configuration.ProjectivePlane.order P L + 1 := by
  rw [Set.ncard_def, ← Configuration.ProjectivePlane.lineCount_eq L x, Configuration.lineCount]
  rfl

/-- Uniqueness of the line joining two distinct points: if `x ≠ y` both lie on `l`, then
`Configuration.HasLines.mkLine hxy = l`. -/
theorem mkLine_eq_of_mem {P L : Type*} [Membership P L] [Configuration.HasLines P L]
    {x y : P} {l : L} (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l) :
    Configuration.HasLines.mkLine hxy = l :=
  (Configuration.Nondegenerate.eq_or_eq
    (Configuration.HasLines.mkLine_ax hxy).1
    (Configuration.HasLines.mkLine_ax hxy).2 hx hy).resolve_left hxy

/-- Symmetry of the unique line `Configuration.HasLines.mkLine` through two distinct points. -/
theorem mkLine_symm {P L : Type*} [Membership P L] [Configuration.HasLines P L]
    {x y : P} (hxy : x ≠ y) :
    Configuration.HasLines.mkLine (L := L) hxy =
      Configuration.HasLines.mkLine (L := L) hxy.symm :=
  mkLine_eq_of_mem hxy
    (Configuration.HasLines.mkLine_ax hxy.symm).2
    (Configuration.HasLines.mkLine_ax hxy.symm).1

/-- First-moment incidence identity on a finite projective plane:
`∑ l : L, |U ∩ L| = (p + 1) * |U|`. -/
theorem sum_ncard_inter_linePoints {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Fintype L] (U : Set P) :
    ∑ l : L, (U ∩ linePoints l).ncard =
      (Configuration.ProjectivePlane.order P L + 1) * U.ncard := by
  classical
  cases nonempty_fintype P
  have hinter : ∀ l : L, (U ∩ linePoints l).ncard = (U.toFinset.filter (· ∈ l)).card := fun l ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x
    rw [Set.mem_toFinset, Finset.mem_filter, Set.mem_toFinset]; rfl
  have hpoint : ∀ x : P, (Finset.univ.filter (fun l : L ↦ x ∈ l)).card =
      Configuration.ProjectivePlane.order P L + 1 := fun x ↦ by
    rw [← ncard_pointLines (P := P) x, Set.ncard_eq_toFinset_card']; congr 1; ext l
    rw [Finset.mem_filter, Set.mem_toFinset, eq_true (Finset.mem_univ l), true_and]; rfl
  calc
    ∑ l : L, (U ∩ linePoints l).ncard = ∑ l : L, (U.toFinset.filter (· ∈ l)).card := by
        simp_rw [hinter]
    _ = ∑ l : L, ∑ x ∈ U.toFinset, if x ∈ l then 1 else 0 := by simp_rw [Finset.card_filter]
    _ = ∑ x ∈ U.toFinset, ∑ l : L, if x ∈ l then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ U.toFinset, (Finset.univ.filter (fun l : L ↦ x ∈ l)).card := by
        simp_rw [Finset.card_filter]
    _ = (Configuration.ProjectivePlane.order P L + 1) * U.ncard := by
        simp_rw [hpoint, Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']

private lemma nat_mul_sub_one_eq_sq_sub (n : ℕ) : n * (n - 1) = n * n - n := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [Nat.add_sub_cancel, show (m + 1) * (m + 1) = (m + 1) * m + (m + 1) by ring,
      Nat.add_sub_cancel]

/-- Ordered-pair incidence identity on a finite projective plane:
`∑ l : L, |U ∩ L| * (|U ∩ L| - 1) = |U| * (|U| - 1)`. -/
theorem sum_ncard_inter_linePoints_mul_sub_one {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Fintype L] (U : Set P) :
    ∑ l : L, (U ∩ linePoints l).ncard * ((U ∩ linePoints l).ncard - 1) =
      U.ncard * (U.ncard - 1) := by
  classical
  cases nonempty_fintype P
  have hinter : ∀ l : L, (U ∩ linePoints l).ncard = (U.toFinset.filter (· ∈ l)).card := fun l ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x
    rw [Set.mem_toFinset, Finset.mem_filter, Set.mem_toFinset]; rfl
  have hoff : ∀ l : L, ((U.toFinset.filter (· ∈ l)).offDiag) =
      U.toFinset.offDiag.filter (fun xy : P × P ↦ xy.1 ∈ l ∧ xy.2 ∈ l) := fun l ↦ by
    ext ⟨x, y⟩; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
  calc
    ∑ l : L, (U ∩ linePoints l).ncard * ((U ∩ linePoints l).ncard - 1)
      = ∑ l : L, (U.toFinset.filter (· ∈ l)).offDiag.card := by
        simp_rw [hinter, nat_mul_sub_one_eq_sq_sub, ← Finset.offDiag_card]
    _ = ∑ xy ∈ U.toFinset.offDiag, ∑ l : L, if xy.1 ∈ l ∧ xy.2 ∈ l then 1 else 0 := by
        simp_rw [hoff, Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ _xy ∈ U.toFinset.offDiag, 1 := by
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hne : xy.1 ≠ xy.2 := (Finset.mem_offDiag.mp hxy).2.2
        have hiff : ∀ l : L, (xy.1 ∈ l ∧ xy.2 ∈ l) ↔ l = Configuration.HasLines.mkLine hne :=
          fun l ↦ ⟨fun ⟨h1, h2⟩ ↦ (mkLine_eq_of_mem hne h1 h2).symm,
            fun hl ↦ hl ▸ Configuration.HasLines.mkLine_ax hne⟩
        simp_rw [hiff]; simp
    _ = U.ncard * (U.ncard - 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
          ← nat_mul_sub_one_eq_sq_sub, Set.ncard_eq_toFinset_card']

private lemma nat_sq_eq_mul_sub_one_add (n : ℕ) : n ^ 2 = n * (n - 1) + n := by
  cases n with
  | zero => rfl
  | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Second-moment incidence identity on a finite projective plane:
`∑ l : L, |U ∩ L| ^ 2 = |U| ^ 2 + p * |U|`. -/
theorem sum_ncard_inter_linePoints_sq {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Fintype L] (U : Set P) :
    ∑ l : L, (U ∩ linePoints l).ncard ^ 2 =
      U.ncard ^ 2 + Configuration.ProjectivePlane.order P L * U.ncard := by
  simp_rw [nat_sq_eq_mul_sub_one_add ((U ∩ linePoints _).ncard)]
  rw [Finset.sum_add_distrib, sum_ncard_inter_linePoints_mul_sub_one, sum_ncard_inter_linePoints]
  linarith [nat_sq_eq_mul_sub_one_add U.ncard]

/-- Second-moment lower bound on well-intersected lines in a finite projective plane: if `U` has
at least `64 * p` points, where `p` is the order of the plane and `N = |P|`, then at least
`3 * N / 4` lines `l` satisfy `|U| / (4 * p) ≤ |U ∩ l|`. -/
theorem ncard_lines_large_inter_ge {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Finite L] {U : Set P}
    (hU : (64 : ℝ) * (Configuration.ProjectivePlane.order P L : ℝ) ≤ (U.ncard : ℝ)) :
    3 * (Fintype.card P : ℝ) / 4 ≤
      (({l : L |
        (U.ncard : ℝ) / (4 * (Configuration.ProjectivePlane.order P L : ℝ)) ≤
          ((U ∩ linePoints l).ncard : ℝ)}).ncard : ℝ) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  set p : ℕ := Configuration.ProjectivePlane.order P L
  set pr : ℝ := (p : ℝ)
  set Nr : ℝ := (Fintype.card P : ℝ)
  set u : ℝ := (U.ncard : ℝ)
  have hp_ge : 2 ≤ p := Configuration.ProjectivePlane.one_lt_order P L
  have hpr_ge : (2 : ℝ) ≤ pr := by dsimp [pr]; exact_mod_cast hp_ge
  have hpr_pos : 0 < pr := by linarith
  have hcardP : Fintype.card P = p ^ 2 + p + 1 := Configuration.ProjectivePlane.card_points P L
  have hcardL : Fintype.card L = Fintype.card P :=
    (Configuration.ProjectivePlane.card_points_eq_card_lines P L).symm
  have hNr_eq : Nr = pr ^ 2 + pr + 1 := by dsimp [Nr, pr]; exact_mod_cast hcardP
  have hNr_pos : 0 < Nr := by nlinarith
  have hu_pos : 0 < u := by linarith
  set μ : ℝ := (pr + 1) * u / Nr
  have hμ_ge : u / (2 * pr) ≤ μ := by
    rw [div_le_div_iff₀ (by positivity) hNr_pos]
    linarith [show u * Nr ≤ (pr + 1) * u * (2 * pr) by rw [hNr_eq]; nlinarith]
  have hμ_half : u / (4 * pr) ≤ μ / 2 := by
    have hdiv : (u / (2 * pr)) / 2 ≤ μ / 2 := div_le_div_of_nonneg_right hμ_ge (by norm_num)
    rwa [show (u / (2 * pr)) / 2 = u / (4 * pr) by ring] at hdiv
  have hsum1 : ∑ l : L, ((U ∩ linePoints l).ncard : ℝ) = (pr + 1) * u := by
    simpa [pr, u, p] using congrArg (Nat.cast (R := ℝ)) (sum_ncard_inter_linePoints (L := L) U)
  have hsum2 : ∑ l : L, ((U ∩ linePoints l).ncard : ℝ) ^ 2 = u ^ 2 + pr * u := by
    simpa [pr, u, p] using congrArg (Nat.cast (R := ℝ)) (sum_ncard_inter_linePoints_sq (L := L) U)
  have hvar : ∑ l : L, (((U ∩ linePoints l).ncard : ℝ) - μ) ^ 2 ≤ pr * u := by
    have hcardL_r : (Fintype.card L : ℝ) = Nr := congrArg Nat.cast hcardL
    have hexp : ∑ l : L, (((U ∩ linePoints l).ncard : ℝ) - μ) ^ 2 =
        (∑ l : L, ((U ∩ linePoints l).ncard : ℝ) ^ 2) -
          2 * μ * (∑ l : L, ((U ∩ linePoints l).ncard : ℝ)) + Nr * μ ^ 2 := by
      calc
        ∑ l : L, (((U ∩ linePoints l).ncard : ℝ) - μ) ^ 2
          = ∑ l : L, (((U ∩ linePoints l).ncard : ℝ) ^ 2 -
              2 * μ * ((U ∩ linePoints l).ncard : ℝ) + μ ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ l : L, ((U ∩ linePoints l).ncard : ℝ) ^ 2) -
              (∑ l : L, 2 * μ * ((U ∩ linePoints l).ncard : ℝ)) + ∑ _l : L, μ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ l : L, ((U ∩ linePoints l).ncard : ℝ) ^ 2) -
              2 * μ * (∑ l : L, ((U ∩ linePoints l).ncard : ℝ)) + Nr * μ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardL_r]
    rw [hexp, hsum1, hsum2]
    have hsimp : u ^ 2 + pr * u - 2 * μ * ((pr + 1) * u) + Nr * μ ^ 2 =
        pr * u - pr * u ^ 2 / Nr := by
      dsimp [μ]; field_simp [hNr_pos.ne']; rw [hNr_eq]; ring
    rw [hsimp]
    linarith [show 0 ≤ pr * u ^ 2 / Nr by positivity]
  set good : Set L := {l : L | u / (4 * pr) ≤ ((U ∩ linePoints l).ncard : ℝ)}
  set bad : Set L := {l : L | ((U ∩ linePoints l).ncard : ℝ) < u / (4 * pr)}
  have hbad_lt : (bad.ncard : ℝ) < Nr / 4 := by
    have hterm : ∀ l ∈ bad.toFinset, (μ / 2) ^ 2 ≤
        (((U ∩ linePoints l).ncard : ℝ) - μ) ^ 2 := fun l hl ↦ by
      have hl' : ((U ∩ linePoints l).ncard : ℝ) < u / (4 * pr) := by simpa [bad] using hl
      have hlt_half : ((U ∩ linePoints l).ncard : ℝ) < μ / 2 := hl'.trans_le hμ_half
      have hμ_pos : 0 < μ := (div_pos hu_pos (by positivity)).trans_le hμ_ge
      nlinarith
    have hsum_bad : (bad.ncard : ℝ) * (μ / 2) ^ 2 ≤ pr * u := by
      calc
        (bad.ncard : ℝ) * (μ / 2) ^ 2 = ∑ _l ∈ bad.toFinset, (μ / 2) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
        _ ≤ ∑ l ∈ bad.toFinset, (((U ∩ linePoints l).ncard : ℝ) - μ) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ l : L, (((U ∩ linePoints l).ncard : ℝ) - μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ pr * u := hvar
    have hsq_ge : (u / (4 * pr)) ^ 2 ≤ (μ / 2) ^ 2 := by
      have h1 : 0 ≤ u / (4 * pr) := by positivity
      nlinarith
    have hbad_u : (bad.ncard : ℝ) * (u / (4 * pr)) ^ 2 ≤ pr * u := by
      have hbn : 0 ≤ (bad.ncard : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hbad_le : (bad.ncard : ℝ) ≤ 16 * pr ^ 3 / u := by
      rw [le_div_iff₀ hu_pos]
      have hrew : (bad.ncard : ℝ) * (u / (4 * pr)) ^ 2 * (16 * pr ^ 2) =
          (bad.ncard : ℝ) * u ^ 2 := by field_simp [hpr_pos.ne']; ring
      have hmul : (bad.ncard : ℝ) * u ^ 2 ≤ 16 * pr ^ 3 * u := by
        calc
          (bad.ncard : ℝ) * u ^ 2
            = (bad.ncard : ℝ) * (u / (4 * pr)) ^ 2 * (16 * pr ^ 2) := hrew.symm
          _ ≤ (pr * u) * (16 * pr ^ 2) := mul_le_mul_of_nonneg_right hbad_u (by positivity)
          _ = 16 * pr ^ 3 * u := by ring
      nlinarith
    have h16 : 16 * pr ^ 3 / u ≤ pr ^ 2 / 4 := by
      rw [div_le_div_iff₀ hu_pos (by norm_num)]; nlinarith
    linarith [show pr ^ 2 / 4 < Nr / 4 by rw [hNr_eq]; linarith]
  have hcompl : good.ncard + bad.ncard = Fintype.card P := by
    have hgc : bad = goodᶜ := by ext l; simp [good, bad]
    rw [hgc, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, hcardL]
  have hcompl_r : (good.ncard : ℝ) + (bad.ncard : ℝ) = Nr := by
    simpa [Nr] using congrArg (Nat.cast (R := ℝ)) hcompl
  linarith

/-- Natural-number hypothesis corollary of `ncard_lines_large_inter_ge`. -/
theorem ncard_lines_large_inter_ge_of_nat {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Fintype P] [Finite L] {U : Set P}
    (hU : 64 * Configuration.ProjectivePlane.order P L ≤ U.ncard) :
    3 * (Fintype.card P : ℝ) / 4 ≤
      (({l : L |
        (U.ncard : ℝ) / (4 * (Configuration.ProjectivePlane.order P L : ℝ)) ≤
          ((U ∩ linePoints l).ncard : ℝ)}).ncard : ℝ) :=
  ncard_lines_large_inter_ge (by exact_mod_cast hU)

end IncidenceCalculus

/-! ### 3. Incidence Space, Uniform Product Measure, and Concentration Helpers -/

section IncidenceSpace

/-- The point-line incidence type `{(x, l) : P × L // x ∈ l}`. -/
abbrev Incidence (P L : Type*) [Membership P L] : Type _ :=
  {xL : P × L // xL.1 ∈ xL.2}

/-- An incidence labeling assigning a label in `Fin t` to every point-line incidence. -/
abbrev IncidenceLabeling (P L : Type*) [Membership P L] (t : ℕ) : Type _ :=
  Incidence P L → Fin t

/-- Equivalence between `Incidence P L` and the dependent sum `Σ l : L, {x : P // x ∈ l}`. -/
@[expose]
def incidenceEquivSigmaLine (P L : Type*) [Membership P L] :
    Incidence P L ≃ Σ l : L, {x : P // x ∈ l} where
  toFun i := ⟨i.1.2, i.1.1, i.2⟩
  invFun s := ⟨(s.2.1, s.1), s.2.2⟩
  left_inv := by exact fun _ ↦ rfl
  right_inv := by exact fun _ ↦ rfl

/-- Total number of point-line incidences in a finite projective plane:
`Nat.card (Incidence P L) = Fintype.card P * (order P L + 1)`. -/
theorem natCard_incidence {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Finite L] :
    Nat.card (Incidence P L) = Fintype.card P * (Configuration.ProjectivePlane.order P L + 1) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  rw [Nat.card_congr (incidenceEquivSigmaLine P L), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hpt : ∀ l : L, Fintype.card {x : P // x ∈ l} =
      Configuration.ProjectivePlane.order P L + 1 := fun l ↦ by
    rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount,
      Configuration.ProjectivePlane.pointCount_eq P l]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Configuration.ProjectivePlane.card_points_eq_card_lines P L]

/-- The uniform probability marginal on `Fin t`. -/
@[expose]
noncomputable def labelMarginal (t : ℕ) : Measure (Fin t) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `labelMarginal`. -/
theorem labelMarginal_def (t : ℕ) :
    labelMarginal t = ProbabilityTheory.uniformOn (Set.univ : Set (Fin t)) := rfl

/-- `labelMarginal t` is a probability measure whenever `t ≠ 0`. -/
instance instIsProbabilityMeasureLabelMarginal {t : ℕ} [NeZero t] :
    IsProbabilityMeasure (labelMarginal t) :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin t))))

/-- Real-valued probability of any subset `s ⊆ Fin t` under `labelMarginal t`. -/
theorem labelMarginal_real_apply {t : ℕ} (s : Set (Fin t)) :
    (labelMarginal t).real s = (s.ncard : ℝ) / (t : ℝ) := by
  rw [Measure.real, labelMarginal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
    Measure.count_apply_finite s s.toFinite, Set.ncard_eq_toFinset_card s s.toFinite,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Singleton mass `(labelMarginal t).real {k} = 1 / t` for `k : Fin t`. -/
@[simp]
theorem labelMarginal_real_singleton {t : ℕ} (k : Fin t) :
    (labelMarginal t).real {k} = 1 / (t : ℝ) := by
  rw [labelMarginal_real_apply, Set.ncard_singleton, Nat.cast_one]

/-- Singleton mass `labelMarginal t {k} = 1 / t` in `ℝ≥0∞`. -/
theorem labelMarginal_singleton {t : ℕ} (k : Fin t) :
    labelMarginal t {k} = 1 / (t : ℝ≥0∞) := by
  rw [labelMarginal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
    Measure.count_singleton, one_div]

/-- The uniform product measure on `IncidenceLabeling P L t` under which all point-line incidence
labels are mutually independent and uniformly distributed on `Fin t`. -/
noncomputable def incidenceMeasure (P L : Type*) [Membership P L] [Finite P] [Finite L]
    (t : ℕ) : Measure (IncidenceLabeling P L t) :=
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  Measure.pi fun _ : Incidence P L ↦ labelMarginal t

/-- Identification of `incidenceMeasure P L t` with `Measure.pi` for any `Fintype (Incidence P L)`
instance. -/
theorem incidenceMeasure_eq_pi (P L : Type*) [Membership P L] [Finite P] [Finite L]
    [inst : Fintype (Incidence P L)] (t : ℕ) :
    incidenceMeasure P L t =
      @Measure.pi (Incidence P L) (fun _ ↦ Fin t) inst _ (fun _ ↦ labelMarginal t) := by
  let inst0 : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  have hinst : inst0 = inst := Subsingleton.elim _ _
  change @Measure.pi (Incidence P L) (fun _ ↦ Fin t) inst0 _ (fun _ ↦ labelMarginal t) =
    @Measure.pi (Incidence P L) (fun _ ↦ Fin t) inst _ (fun _ ↦ labelMarginal t)
  rw [hinst]

/-- `incidenceMeasure P L t` is a probability measure whenever `t ≠ 0`. -/
instance isProbabilityMeasure_incidenceMeasure {P L : Type*} [Membership P L]
    [Finite P] [Finite L] {t : ℕ} [NeZero t] :
    IsProbabilityMeasure (incidenceMeasure P L t) := by
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  rw [incidenceMeasure_eq_pi]
  infer_instance

/-- Every subset of a finite `IncidenceLabeling P L t` is measurable. -/
theorem measurableSet_of_incidenceLabeling {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {t : ℕ} (E : Set (IncidenceLabeling P L t)) : MeasurableSet E := by
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  exact MeasurableSet.of_discrete

/-- Every function out of a finite `IncidenceLabeling P L t` is measurable. -/
theorem measurable_of_incidenceLabeling {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {t : ℕ} {β : Type*} [MeasurableSpace β] (f : IncidenceLabeling P L t → β) : Measurable f := by
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  exact Measurable.of_discrete

/-- Every real-valued observable on a finite `IncidenceLabeling P L t` is integrable under
`incidenceMeasure P L t`. -/
theorem integrable_of_incidenceLabeling {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {t : ℕ} [NeZero t] (f : IncidenceLabeling P L t → ℝ) :
    Integrable f (incidenceMeasure P L t) :=
  Integrable.of_finite

/-- Coordinate evaluations `ω ↦ ω i` (`i : Incidence P L`) are mutually independent under
`incidenceMeasure P L t`. -/
theorem iIndepFun_eval_incidenceMeasure {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {t : ℕ} [NeZero t] :
    ProbabilityTheory.iIndepFun
      (fun (i : Incidence P L) (ω : IncidenceLabeling P L t) ↦ ω i)
      (incidenceMeasure P L t) := by
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  rw [incidenceMeasure_eq_pi]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Along any fixed line `l : L`, the point evaluations `x ↦ ω ⟨(x.1, l), x.2⟩` are mutually
independent under `incidenceMeasure P L t`. -/
theorem iIndepFun_linePointEval_incidenceMeasure {P L : Type*} [Membership P L]
    [Finite P] [Finite L] {t : ℕ} [NeZero t] (l : L) :
    ProbabilityTheory.iIndepFun
      (fun (x : {x : P // x ∈ l}) (ω : IncidenceLabeling P L t) ↦ ω ⟨(x.1, l), x.2⟩)
      (incidenceMeasure P L t) :=
  iIndepFun_eval_incidenceMeasure.precomp (g := fun x : {x : P // x ∈ l} ↦ ⟨(x.1, l), x.2⟩)
    fun _ _ h ↦ Subtype.ext (congrArg (fun i : Incidence P L ↦ i.1.1) h)

/-- Restriction of an incidence labeling `ω` to all points on a fixed line `l`. -/
@[expose]
def lineLabeling {P L : Type*} [Membership P L] {t : ℕ} (l : L)
    (ω : IncidenceLabeling P L t) : {x : P // x ∈ l} → Fin t :=
  fun x ↦ ω ⟨(x.1, l), x.2⟩

/-- Definitional evaluation of `lineLabeling`. -/
@[simp, grind =]
theorem lineLabeling_apply {P L : Type*} [Membership P L] {t : ℕ} (l : L)
    (ω : IncidenceLabeling P L t) (x : {x : P // x ∈ l}) :
    lineLabeling l ω x = ω ⟨(x.1, l), x.2⟩ := rfl

/-- Across distinct lines `l : L`, the line-restricted labelings `lineLabeling l` are mutually
independent under `incidenceMeasure P L t`. -/
theorem iIndepFun_lineLabeling_incidenceMeasure {P L : Type*} [Membership P L]
    [Finite P] [Finite L] {t : ℕ} [NeZero t] :
    ProbabilityTheory.iIndepFun
      (fun (l : L) (ω : IncidenceLabeling P L t) ↦ lineLabeling l ω)
      (incidenceMeasure P L t) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  let _ : ∀ l : L, Fintype {x : P // x ∈ l} := fun l ↦ Fintype.ofFinite {x : P // x ∈ l}
  have hmeas : ∀ l : L, AEMeasurable (lineLabeling (P := P) (t := t) l) (incidenceMeasure P L t) :=
    fun _ ↦ (measurable_of_incidenceLabeling _).aemeasurable
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hmeas]
  let Φ : IncidenceLabeling P L t ≃ ∀ l : L, ({x : P // x ∈ l} → Fin t) :=
    { toFun := fun ω l x ↦ ω ⟨(x.1, l), x.2⟩
      invFun := fun g i ↦ g i.1.2 ⟨i.1.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hjoint : (incidenceMeasure P L t).map (fun ω l ↦ lineLabeling l ω) =
      Measure.pi (fun l : L ↦ Measure.pi (fun _ : {x : P // x ∈ l} ↦ labelMarginal t)) := by
    refine Measure.ext_of_singleton fun g ↦ ?_
    have hpre : (fun ω l ↦ lineLabeling l ω) ⁻¹' {g} = {Φ.symm g} := by
      ext ω; exact Φ.eq_symm_apply.symm
    rw [Measure.map_apply (measurable_of_incidenceLabeling _) (measurableSet_singleton g),
      hpre, incidenceMeasure_eq_pi, Measure.pi_singleton, Measure.pi_singleton]
    simp_rw [Measure.pi_singleton]
    rw [← Finset.prod_sigma (Finset.univ : Finset L)
      (fun l : L ↦ (Finset.univ : Finset {x : P // x ∈ l}))
      (fun s ↦ labelMarginal t {g s.1 s.2}), Finset.univ_sigma_univ]
    exact Fintype.prod_equiv (incidenceEquivSigmaLine P L)
      (fun i ↦ labelMarginal t {Φ.symm g i})
      (fun s ↦ labelMarginal t {g s.1 s.2}) (fun _ ↦ rfl)
  have hmarg : ∀ l : L, (incidenceMeasure P L t).map (lineLabeling l) =
      Measure.pi (fun _ : {x : P // x ∈ l} ↦ labelMarginal t) := fun l ↦ by
    have heval := (measurePreserving_eval
      (fun l' : L ↦ Measure.pi (fun _ : {x : P // x ∈ l'} ↦ labelMarginal t)) l).map_eq
    rwa [← hjoint, Measure.map_map (measurable_pi_apply l) (measurable_of_incidenceLabeling _)]
      at heval
  rw [hjoint]; congr 1; funext l; exact (hmarg l).symm

/-- Coordinate evaluation `ω ↦ ω i` is measure-preserving onto `labelMarginal t`. -/
theorem measurePreserving_eval_incidenceMeasure {P L : Type*} [Membership P L]
    [Finite P] [Finite L] {t : ℕ} [NeZero t] (i : Incidence P L) :
    MeasurePreserving (fun ω : IncidenceLabeling P L t ↦ ω i)
      (incidenceMeasure P L t) (labelMarginal t) := by
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  rw [incidenceMeasure_eq_pi]
  exact measurePreserving_eval (fun _ ↦ labelMarginal t) i

/-- Marginal probability `(incidenceMeasure P L t).real {ω | ω i = k} = 1 / t`. -/
theorem incidenceMeasure_real_eval_eq {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {t : ℕ} [NeZero t] (i : Incidence P L) (k : Fin t) :
    (incidenceMeasure P L t).real {ω | ω i = k} = 1 / (t : ℝ) := by
  have hmp := measurePreserving_eval_incidenceMeasure (t := t) i
  have hpre : {ω : IncidenceLabeling P L t | ω i = k} = (fun ω ↦ ω i) ⁻¹' {k} := rfl
  rw [hpre, Measure.real, hmp.measure_preimage (measurableSet_singleton k).nullMeasurableSet,
    ← Measure.real, labelMarginal_real_singleton]

/-- Pairwise joint probability `(incidenceMeasure P L t).real {ω | ω i = a ∧ ω j = b} = 1 / t ^ 2`
for distinct incidences `i ≠ j`. -/
theorem incidenceMeasure_real_eval_pair_eq {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {t : ℕ} [NeZero t] {i j : Incidence P L} (hij : i ≠ j) (a b : Fin t) :
    (incidenceMeasure P L t).real {ω | ω i = a ∧ ω j = b} = 1 / (t : ℝ) ^ 2 := by
  have hindep := iIndepFun_eval_incidenceMeasure (P := P) (L := L) (t := t) |>.indepFun hij
  have hset : {ω : IncidenceLabeling P L t | ω i = a ∧ ω j = b} =
      ((fun ω ↦ ω i) ⁻¹' {a}) ∩ ((fun ω ↦ ω j) ⁻¹' {b}) := rfl
  have hm := hindep.measure_inter_preimage_eq_mul {a} {b}
    (measurableSet_singleton a) (measurableSet_singleton b)
  rw [hset, Measure.real, hm, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
  change (incidenceMeasure P L t).real {ω | ω i = a} *
    (incidenceMeasure P L t).real {ω | ω j = b} = 1 / (t : ℝ) ^ 2
  rw [incidenceMeasure_real_eval_eq, incidenceMeasure_real_eval_eq]; ring

/-- For distinct incidences `i ≠ j` and any subset `S ⊆ Fin t × Fin t`,
`(incidenceMeasure P L t).real {ω | (ω i, ω j) ∈ S} = |S| / t ^ 2`. -/
theorem incidenceMeasure_real_eval_pair_mem {P L : Type*} [Membership P L] [Finite P] [Finite L]
    {t : ℕ} [NeZero t] {i j : Incidence P L} (hij : i ≠ j) (S : Set (Fin t × Fin t)) :
    (incidenceMeasure P L t).real {ω | (ω i, ω j) ∈ S} = (S.ncard : ℝ) / (t : ℝ) ^ 2 := by
  classical
  have hpart : {ω : IncidenceLabeling P L t | (ω i, ω j) ∈ S} =
      ⋃ ab ∈ S.toFinset, {ω : IncidenceLabeling P L t | ω i = ab.1 ∧ ω j = ab.2} := by
    ext ω; simp
  have hdisj : (S.toFinset : Set (Fin t × Fin t)).PairwiseDisjoint
      (fun ab : Fin t × Fin t ↦ {ω : IncidenceLabeling P L t | ω i = ab.1 ∧ ω j = ab.2}) := by
    intro ab₁ _ ab₂ _ hne
    change Disjoint {ω : IncidenceLabeling P L t | ω i = ab₁.1 ∧ ω j = ab₁.2}
      {ω : IncidenceLabeling P L t | ω i = ab₂.1 ∧ ω j = ab₂.2}
    rw [Set.disjoint_iff]
    rintro ω ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  rw [hpart, measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_of_incidenceLabeling _]
  simp_rw [incidenceMeasure_real_eval_pair_eq hij]
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']; ring

/-- Two-sided McDiarmid concentration inequality on `incidenceMeasure P L t` for any observable `f`
with uniform coordinate bounded-difference constant `c` (`0 ≤ a`). -/
theorem incidenceMeasure_real_abs_sub_integral_ge_le {P L : Type*} [Membership P L]
    [Finite P] [Finite L] {t : ℕ} [NeZero t] {f : IncidenceLabeling P L t → ℝ} {c a : ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences f (fun _ ↦ c)) (ha : 0 ≤ a) :
    (incidenceMeasure P L t).real
      {ω | a ≤ |f ω - ∫ ω', f ω' ∂(incidenceMeasure P L t)|} ≤
        2 * Real.exp (-2 * a ^ 2 / ((Nat.card (Incidence P L) : ℝ) * c ^ 2)) := by
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  rw [incidenceMeasure_eq_pi]
  refine (hbd.measureReal_abs_sub_integral_ge_le (fun _ ↦ labelMarginal t)
    (measurable_of_incidenceLabeling f) ha).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- Shifted-center McDiarmid concentration bound on `incidenceMeasure P L t`: if the expectation of
`f` lies within `a / 2` of `m`, then `|f ω - m| ≥ a` has probability at most
`2 * exp (-a ^ 2 / (2 * Nat.card (Incidence P L) * c ^ 2))`. -/
theorem incidenceMeasure_real_abs_sub_ge_le_of_abs_integral_sub_le {P L : Type*} [Membership P L]
    [Finite P] [Finite L] {t : ℕ} [NeZero t] {f : IncidenceLabeling P L t → ℝ} {c m a : ℝ}
    (hbd : ProbabilityTheory.HasBoundedDifferences f (fun _ ↦ c))
    (hm : |(∫ ω', f ω' ∂(incidenceMeasure P L t)) - m| ≤ a / 2) :
    (incidenceMeasure P L t).real {ω | a ≤ |f ω - m|} ≤
      2 * Real.exp (-a ^ 2 / (2 * (Nat.card (Incidence P L) : ℝ) * c ^ 2)) := by
  let _ : Fintype (Incidence P L) := Fintype.ofFinite (Incidence P L)
  rw [incidenceMeasure_eq_pi] at hm ⊢
  refine (hbd.measureReal_abs_sub_ge_le_of_abs_integral_sub_le (fun _ ↦ labelMarginal t)
    (measurable_of_incidenceLabeling f) hm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_assoc]

end IncidenceSpace

/-! ### 4. Line Label Classes, Random Host Graph, and Induced Transversals -/

section HostGraph

/-- The subset `L_i = {x ∈ l | ω(x, l) = i}` of points on line `l` assigned label `i` under `ω`. -/
@[expose]
def lineClass {P L : Type*} [Membership P L] {t : ℕ}
    (ω : IncidenceLabeling P L t) (l : L) (i : Fin t) : Set P :=
  {x : P | ∃ hx : x ∈ l, ω ⟨(x, l), hx⟩ = i}

/-- Definitional unfolding of `lineClass`. -/
theorem lineClass_def {P L : Type*} [Membership P L] {t : ℕ}
    (ω : IncidenceLabeling P L t) (l : L) (i : Fin t) :
    lineClass ω l i = {x : P | ∃ hx : x ∈ l, ω ⟨(x, l), hx⟩ = i} := rfl

/-- Membership characterization for `lineClass`. -/
@[simp, grind =]
theorem mem_lineClass_iff {P L : Type*} [Membership P L] {t : ℕ}
    {ω : IncidenceLabeling P L t} {l : L} {i : Fin t} {x : P} :
    x ∈ lineClass ω l i ↔ ∃ hx : x ∈ l, ω ⟨(x, l), hx⟩ = i := Iff.rfl

/-- Every label class `lineClass ω l i` is contained in `linePoints l`. -/
theorem lineClass_subset_linePoints {P L : Type*} [Membership P L] {t : ℕ}
    (ω : IncidenceLabeling P L t) (l : L) (i : Fin t) :
    lineClass ω l i ⊆ linePoints l :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- Distinct label classes on the same line are disjoint. -/
theorem disjoint_lineClass {P L : Type*} [Membership P L] {t : ℕ}
    (ω : IncidenceLabeling P L t) (l : L) {i j : Fin t} (hij : i ≠ j) :
    Disjoint (lineClass ω l i) (lineClass ω l j) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx₁, hi⟩ ⟨hx₂, hj⟩
  have heq : (⟨(x, l), hx₁⟩ : Incidence P L) = ⟨(x, l), hx₂⟩ := Subtype.ext rfl
  exact hij (hi.symm.trans (congrArg ω heq |>.trans hj))

/-- The family `i ↦ lineClass ω l i` is pairwise disjoint on `Set.univ`. -/
theorem pairwiseDisjoint_lineClass {P L : Type*} [Membership P L] {t : ℕ}
    (ω : IncidenceLabeling P L t) (l : L) :
    (Set.univ : Set (Fin t)).PairwiseDisjoint (lineClass ω l) :=
  fun _ _ _ _ hij ↦ disjoint_lineClass ω l hij

/-- The label classes `lineClass ω l i` partition `linePoints l`. -/
theorem iUnion_lineClass_eq_linePoints {P L : Type*} [Membership P L] {t : ℕ}
    (ω : IncidenceLabeling P L t) (l : L) :
    (⋃ i : Fin t, lineClass ω l i) = linePoints l := by
  ext x; simp only [Set.mem_iUnion, mem_lineClass_iff, mem_linePoints_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨ω ⟨(x, l), hx⟩, hx, rfl⟩⟩

/-- `lineClass ω l i` depends on `ω` solely through `lineLabeling l ω`. -/
theorem lineClass_eq_of_lineLabeling_eq {P L : Type*} [Membership P L] {t : ℕ}
    {ω ω' : IncidenceLabeling P L t} {l : L} (h : lineLabeling l ω = lineLabeling l ω')
    (i : Fin t) : lineClass ω l i = lineClass ω' l i := by
  ext x; simp only [mem_lineClass_iff]
  exact exists_congr fun hx ↦ by rw [show ω ⟨(x, l), hx⟩ = ω' ⟨(x, l), hx⟩ from congrFun h ⟨x, hx⟩]

/-- The projective-plane random host graph `Γ = hostGraph H ω` on vertex set `P`: two distinct
points `x ≠ y` are adjacent if and only if their incidence labels on their unique common line
`mkLine hxy` are adjacent in `H`. -/
@[expose]
def hostGraph {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L] {t : ℕ}
    (H : SimpleGraph (Fin t)) (ω : IncidenceLabeling P L t) : SimpleGraph P where
  Adj x y := ∃ hxy : x ≠ y,
    H.Adj (ω ⟨(x, Configuration.HasLines.mkLine hxy), (Configuration.HasLines.mkLine_ax hxy).1⟩)
      (ω ⟨(y, Configuration.HasLines.mkLine hxy), (Configuration.HasLines.mkLine_ax hxy).2⟩)
  symm := by
    refine ⟨fun x y ⟨hxy, hadj⟩ ↦ ⟨hxy.symm, ?_⟩⟩
    have hline : Configuration.HasLines.mkLine (L := L) hxy.symm =
        Configuration.HasLines.mkLine (L := L) hxy := mkLine_symm hxy.symm
    have hx : (⟨(x, Configuration.HasLines.mkLine hxy.symm),
        (Configuration.HasLines.mkLine_ax hxy.symm).2⟩ : Incidence P L) =
        ⟨(x, Configuration.HasLines.mkLine hxy), (Configuration.HasLines.mkLine_ax hxy).1⟩ :=
      Subtype.ext (Prod.ext rfl hline)
    have hy : (⟨(y, Configuration.HasLines.mkLine hxy.symm),
        (Configuration.HasLines.mkLine_ax hxy.symm).1⟩ : Incidence P L) =
        ⟨(y, Configuration.HasLines.mkLine hxy), (Configuration.HasLines.mkLine_ax hxy).2⟩ :=
      Subtype.ext (Prod.ext rfl hline)
    rw [hy, hx]; exact H.adj_symm hadj
  loopless := by exact ⟨fun _ ⟨hxx, _⟩ ↦ hxx rfl⟩

/-- Adjacency characterization of `hostGraph`. -/
@[simp, grind =]
theorem hostGraph_adj_iff {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    {t : ℕ} {H : SimpleGraph (Fin t)} {ω : IncidenceLabeling P L t} {x y : P} :
    (hostGraph H ω).Adj x y ↔ ∃ hxy : x ≠ y,
      H.Adj (ω ⟨(x, Configuration.HasLines.mkLine hxy), (Configuration.HasLines.mkLine_ax hxy).1⟩)
        (ω ⟨(y, Configuration.HasLines.mkLine hxy), (Configuration.HasLines.mkLine_ax hxy).2⟩) :=
  Iff.rfl

/-- For any two points `x, y` lying on a common line `l`, adjacency in `hostGraph H ω` is
determined solely by their incidence labels on `l` (including when `x = y`, since both `hostGraph`
and `H` are loopless). -/
theorem hostGraph_adj_of_mem_line {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} (H : SimpleGraph (Fin t))
    (ω : IncidenceLabeling P L t) {x y : P} {l : L} (hx : x ∈ l) (hy : y ∈ l) :
    (hostGraph H ω).Adj x y ↔ H.Adj (ω ⟨(x, l), hx⟩) (ω ⟨(y, l), hy⟩) := by
  by_cases hxy : x = y
  · subst hxy
    rw [show (⟨(x, l), hx⟩ : Incidence P L) = ⟨(x, l), hy⟩ from Subtype.ext rfl]
    exact ⟨fun h ↦ False.elim ((hostGraph H ω).loopless.irrefl x h),
      fun h ↦ False.elim (H.loopless.irrefl _ h)⟩
  · have hline : Configuration.HasLines.mkLine hxy = l := mkLine_eq_of_mem hxy hx hy
    have hxi : (⟨(x, Configuration.HasLines.mkLine hxy),
        (Configuration.HasLines.mkLine_ax hxy).1⟩ : Incidence P L) = ⟨(x, l), hx⟩ :=
      Subtype.ext (Prod.ext rfl hline)
    have hyi : (⟨(y, Configuration.HasLines.mkLine hxy),
        (Configuration.HasLines.mkLine_ax hxy).2⟩ : Incidence P L) = ⟨(y, l), hy⟩ :=
      Subtype.ext (Prod.ext rfl hline)
    exact ⟨fun ⟨_, hadj⟩ ↦ by rwa [← hxi, ← hyi], fun hadj ↦ ⟨hxy, by rwa [hxi, hyi]⟩⟩

/-- Adjacency between points `x ∈ lineClass ω l i` and `y ∈ lineClass ω l j` on a common line `l`
is equivalent to `H.Adj i j` (including `i = j`, showing every `lineClass ω l i` is an independent
set in `hostGraph H ω`). -/
theorem hostGraph_adj_of_mem_lineClass {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} (H : SimpleGraph (Fin t))
    (ω : IncidenceLabeling P L t) {l : L} {i j : Fin t} {x y : P}
    (hx : x ∈ lineClass ω l i) (hy : y ∈ lineClass ω l j) :
    (hostGraph H ω).Adj x y ↔ H.Adj i j := by
  obtain ⟨hxl, hxi⟩ := hx; obtain ⟨hyl, hyj⟩ := hy
  rw [hostGraph_adj_of_mem_line H ω hxl hyl, hxi, hyj]

/-- Any transversal `τ : Fin t → P` selecting one point from each `lineClass ω l i` is injective. -/
theorem injective_of_mem_lineClass {P L : Type*} [Membership P L] {t : ℕ}
    {ω : IncidenceLabeling P L t} {l : L} {τ : Fin t → P}
    (hτ : ∀ i : Fin t, τ i ∈ lineClass ω l i) : Function.Injective τ := by
  intro i j hij; by_contra hne
  exact Set.disjoint_left.mp (disjoint_lineClass ω l hne) (hτ i) (hij ▸ hτ j)

/-- Every transversal `τ : Fin t → P` choosing one point `τ i ∈ lineClass ω l i` for each
`i : Fin t` along a line `l` yields an induced graph embedding `H ↪g hostGraph H ω`. -/
@[expose]
def hostGraph_embedding_of_lineClass {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} (H : SimpleGraph (Fin t))
    (ω : IncidenceLabeling P L t) {l : L} {τ : Fin t → P}
    (hτ : ∀ i : Fin t, τ i ∈ lineClass ω l i) : H ↪g hostGraph H ω where
  toFun := τ
  inj' := by exact injective_of_mem_lineClass hτ
  map_rel_iff' := by exact hostGraph_adj_of_mem_lineClass H ω (hτ _) (hτ _)

/-- Evaluation of `hostGraph_embedding_of_lineClass`. -/
@[simp, grind =]
theorem hostGraph_embedding_of_lineClass_apply {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} (H : SimpleGraph (Fin t))
    (ω : IncidenceLabeling P L t) {l : L} {τ : Fin t → P}
    (hτ : ∀ i : Fin t, τ i ∈ lineClass ω l i) (i : Fin t) :
    hostGraph_embedding_of_lineClass H ω hτ i = τ i := rfl

/-- The set of ordered vertex pairs `(u, v) : P × P` whose adjacency in `hostGraph` can depend on a
single incidence `idx = ((x₀, l₀), hx₀)`: off-diagonal pairs on line `l₀` having `x₀` as one
endpoint. -/
@[expose]
def affectedPairs {P L : Type*} [Membership P L] (idx : Incidence P L) : Set (P × P) :=
  {uv : P × P | uv.1 ≠ uv.2 ∧ uv.1 ∈ idx.1.2 ∧ uv.2 ∈ idx.1.2 ∧ (uv.1 = idx.1.1 ∨ uv.2 = idx.1.1)}

/-- Definitional unfolding of `affectedPairs`. -/
theorem affectedPairs_def {P L : Type*} [Membership P L] (idx : Incidence P L) :
    affectedPairs idx =
      {uv : P × P |
        uv.1 ≠ uv.2 ∧ uv.1 ∈ idx.1.2 ∧ uv.2 ∈ idx.1.2 ∧ (uv.1 = idx.1.1 ∨ uv.2 = idx.1.1)} := rfl

/-- Membership characterization for `affectedPairs`. -/
@[simp, grind =]
theorem mem_affectedPairs_iff {P L : Type*} [Membership P L] {idx : Incidence P L}
    {uv : P × P} :
    uv ∈ affectedPairs idx ↔
      uv.1 ≠ uv.2 ∧ uv.1 ∈ idx.1.2 ∧ uv.2 ∈ idx.1.2 ∧ (uv.1 = idx.1.1 ∨ uv.2 = idx.1.1) := Iff.rfl

/-- Single-coordinate locality of `hostGraph`: if `ω` and `ω'` agree at every incidence `j ≠ idx`
and `(u, v) ∉ affectedPairs idx`, then `(hostGraph H ω).Adj u v ↔ (hostGraph H ω').Adj u v`. -/
theorem hostGraph_adj_iff_of_notMem_affectedPairs {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] {t : ℕ} (H : SimpleGraph (Fin t))
    {ω ω' : IncidenceLabeling P L t} {idx : Incidence P L}
    (hω : ∀ j : Incidence P L, j ≠ idx → ω j = ω' j) {u v : P}
    (huv_off : (u, v) ∉ affectedPairs idx) :
    (hostGraph H ω).Adj u v ↔ (hostGraph H ω').Adj u v := by
  by_cases huv : u = v
  · subst huv; simp
  · let l := Configuration.HasLines.mkLine (L := L) huv
    let iu : Incidence P L := ⟨(u, l), (Configuration.HasLines.mkLine_ax huv).1⟩
    let iv : Incidence P L := ⟨(v, l), (Configuration.HasLines.mkLine_ax huv).2⟩
    have hiu : iu ≠ idx := fun heq ↦ huv_off ⟨huv,
      congrArg (fun k : Incidence P L ↦ k.1.2) heq ▸ iu.2,
      congrArg (fun k : Incidence P L ↦ k.1.2) heq ▸ iv.2,
      Or.inl (congrArg (fun k : Incidence P L ↦ k.1.1) heq)⟩
    have hiv : iv ≠ idx := fun heq ↦ huv_off ⟨huv,
      congrArg (fun k : Incidence P L ↦ k.1.2) heq ▸ iu.2,
      congrArg (fun k : Incidence P L ↦ k.1.2) heq ▸ iv.2,
      Or.inr (congrArg (fun k : Incidence P L ↦ k.1.1) heq)⟩
    simp only [hostGraph_adj_iff, exists_prop_of_true huv]
    change H.Adj (ω iu) (ω iv) ↔ H.Adj (ω' iu) (ω' iv)
    rw [hω iu hiu, hω iv hiv]

/-- Every single point-line incidence `idx` affects exactly `2 * p` ordered vertex pairs in `P × P`,
where `p` is the order of the projective plane. -/
theorem ncard_affectedPairs {P L : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Finite P] [Finite L] (idx : Incidence P L) :
    (affectedPairs idx).ncard = 2 * Configuration.ProjectivePlane.order P L := by
  set x₀ : P := idx.1.1
  set l₀ : L := idx.1.2
  have hx₀ : x₀ ∈ linePoints (P := P) l₀ := idx.2
  set W : Set P := linePoints (P := P) l₀ \ {x₀}
  have hW : W.ncard = Configuration.ProjectivePlane.order P L := by
    rw [Set.ncard_sdiff_singleton_of_mem hx₀, ncard_linePoints, Nat.add_sub_cancel]
  set S₁ : Set (P × P) := (fun y : P ↦ (x₀, y)) '' W
  set S₂ : Set (P × P) := (fun y : P ↦ (y, x₀)) '' W
  have heq : affectedPairs idx = S₁ ∪ S₂ := by
    ext ⟨u, v⟩
    simp only [mem_affectedPairs_iff, Set.mem_union, Set.mem_image, S₁, S₂, W,
      Set.mem_sdiff, mem_linePoints_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨huv, hu, hv, rfl | rfl⟩
      · exact Or.inl ⟨v, ⟨hv, huv.symm⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨hu, huv⟩, rfl⟩
    · rintro (⟨y, ⟨hy, hyx⟩, hpair⟩ | ⟨y, ⟨hy, hyx⟩, hpair⟩)
      · injection hpair with hu hv; subst hu hv; exact ⟨Ne.symm hyx, idx.2, hy, Or.inl rfl⟩
      · injection hpair with hu hv; subst hu hv; exact ⟨hyx, hy, idx.2, Or.inr rfl⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨y₁, ⟨_, hy₁⟩, hp₁⟩ ⟨y₂, _, hp₂⟩
    injection hp₁ with hu₁ hv₁; injection hp₂ with _ hv₂
    exact hy₁ (hv₁.trans hv₂.symm)
  rw [heq, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective W fun _ _ h ↦ Prod.mk.inj h |>.2,
    Set.ncard_image_of_injective W fun _ _ h ↦ Prod.mk.inj h |>.1, hW, two_mul]

end HostGraph

/-! ### 5. Nonedge Density `σ` and Off-Diagonal Nonedge Expectation -/

section HostSigma

/-- The expected off-diagonal nonedge density `σ = 1 - 2 * e(H) / t ^ 2` of `hostGraph H ω`. -/
@[expose]
noncomputable def hostSigma {t : ℕ} (H : SimpleGraph (Fin t)) : ℝ :=
  1 - 2 * (Nat.card H.edgeSet : ℝ) / (t : ℝ) ^ 2

/-- Definitional unfolding of `hostSigma`. -/
theorem hostSigma_def {t : ℕ} (H : SimpleGraph (Fin t)) :
    hostSigma H = 1 - 2 * (Nat.card H.edgeSet : ℝ) / (t : ℝ) ^ 2 := rfl

/-- Twice the number of edges of `H` equals the number of ordered adjacent pairs in `Fin t × Fin t`.
-/
theorem two_mul_natCard_edgeSet_eq {t : ℕ} (H : SimpleGraph (Fin t)) :
    2 * Nat.card H.edgeSet = {p : Fin t × Fin t | H.Adj p.1 p.2}.ncard := by
  classical
  have hedge : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
  have hpair : {p : Fin t × Fin t | H.Adj p.1 p.2}.ncard =
      (Finset.univ.filter fun p : Fin t × Fin t ↦ H.Adj p.1 p.2).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext ⟨x, y⟩; simp
  rw [hedge, hpair]; exact H.two_mul_card_edgeFinset

/-- Upper bound `2 * e(H) ≤ t * (t - 1)` for any simple graph `H` on `Fin t`. -/
theorem two_mul_natCard_edgeSet_le {t : ℕ} (H : SimpleGraph (Fin t)) :
    2 * Nat.card H.edgeSet ≤ t * (t - 1) := by
  classical
  rw [two_mul_natCard_edgeSet_eq, Set.ncard_eq_toFinset_card']
  have hsub : {p : Fin t × Fin t | H.Adj p.1 p.2}.toFinset ⊆
      (Finset.univ : Finset (Fin t)).offDiag := fun ⟨x, y⟩ hxy ↦
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, H.ne_of_adj (by simpa using hxy)⟩
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.offDiag_card, ← nat_mul_sub_one_eq_sq_sub, Finset.card_univ, Fintype.card_fin]

/-- Upper bound `hostSigma H ≤ 1`. -/
theorem hostSigma_le_one {t : ℕ} (H : SimpleGraph (Fin t)) : hostSigma H ≤ 1 := by
  rw [hostSigma_def]
  linarith [show 0 ≤ 2 * (Nat.card H.edgeSet : ℝ) / (t : ℝ) ^ 2 by positivity]

/-- Lower bound `1 / t ≤ hostSigma H` for `1 ≤ t`. -/
theorem one_div_le_hostSigma_of_pos {t : ℕ} (ht : 1 ≤ t) (H : SimpleGraph (Fin t)) :
    1 / (t : ℝ) ≤ hostSigma H := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hle : 2 * (Nat.card H.edgeSet : ℝ) ≤ (t : ℝ) * ((t : ℝ) - 1) := by
    have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) ht)
    have hcast : (2 : ℝ) * (Nat.card H.edgeSet : ℝ) ≤ (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_natCard_edgeSet_le H
    rwa [hsub] at hcast
  rw [hostSigma_def]
  have hdiv : 2 * (Nat.card H.edgeSet : ℝ) / (t : ℝ) ^ 2 ≤
      ((t : ℝ) * ((t : ℝ) - 1)) / (t : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hle (by positivity)
  linarith [show 1 - ((t : ℝ) * ((t : ℝ) - 1)) / (t : ℝ) ^ 2 = 1 / (t : ℝ) by
    field_simp [ht_pos.ne']; ring]

/-- Lower bound `1 / t ≤ hostSigma H` whenever `[NeZero t]`. -/
theorem one_div_le_hostSigma {t : ℕ} [NeZero t] (H : SimpleGraph (Fin t)) :
    1 / (t : ℝ) ≤ hostSigma H :=
  one_div_le_hostSigma_of_pos (Nat.pos_of_ne_zero (NeZero.ne t)) H

/-- Strict positivity `0 < hostSigma H` whenever `[NeZero t]`. -/
theorem hostSigma_pos {t : ℕ} [NeZero t] (H : SimpleGraph (Fin t)) : 0 < hostSigma H := by
  have : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  exact (show (0 : ℝ) < 1 / (t : ℝ) by positivity).trans_le (one_div_le_hostSigma H)

/-- Nonnegativity `0 ≤ hostSigma H` for all `t : ℕ`. -/
theorem hostSigma_nonneg {t : ℕ} (H : SimpleGraph (Fin t)) : 0 ≤ hostSigma H := by
  cases t with
  | zero => simp [hostSigma_def]
  | succ _ => exact (hostSigma_pos H).le

/-- Exact edge probability `(incidenceMeasure P L t).real {ω | (hostGraph H ω).Adj x y} =
2 * e(H) / t ^ 2` for any distinct points `x ≠ y`. -/
theorem incidenceMeasure_real_adj {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} [NeZero t]
    (H : SimpleGraph (Fin t)) {x y : P} (hxy : x ≠ y) :
    (incidenceMeasure P L t).real {ω | (hostGraph H ω).Adj x y} =
      2 * (Nat.card H.edgeSet : ℝ) / (t : ℝ) ^ 2 := by
  let l := Configuration.HasLines.mkLine (L := L) hxy
  let ix : Incidence P L := ⟨(x, l), (Configuration.HasLines.mkLine_ax hxy).1⟩
  let iy : Incidence P L := ⟨(y, l), (Configuration.HasLines.mkLine_ax hxy).2⟩
  have hixy : ix ≠ iy := fun h ↦ hxy (congrArg (fun k : Incidence P L ↦ k.1.1) h)
  have hevent : {ω : IncidenceLabeling P L t | (hostGraph H ω).Adj x y} =
      {ω | (ω ix, ω iy) ∈ {p : Fin t × Fin t | H.Adj p.1 p.2}} := by
    ext ω; simp [hostGraph_adj_iff, hxy, ix, iy, l]
  rw [hevent, incidenceMeasure_real_eval_pair_mem hixy, ← two_mul_natCard_edgeSet_eq,
    Nat.cast_mul, Nat.cast_ofNat]

/-- Exact nonedge probability `(incidenceMeasure P L t).real {ω | ¬ (hostGraph H ω).Adj x y} =
hostSigma H` for any distinct points `x ≠ y`. -/
theorem incidenceMeasure_real_not_adj {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} [NeZero t]
    (H : SimpleGraph (Fin t)) {x y : P} (hxy : x ≠ y) :
    (incidenceMeasure P L t).real {ω | ¬ (hostGraph H ω).Adj x y} = hostSigma H := by
  have hcompl : {ω : IncidenceLabeling P L t | ¬ (hostGraph H ω).Adj x y} =
      {ω : IncidenceLabeling P L t | (hostGraph H ω).Adj x y}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_of_incidenceLabeling _),
    incidenceMeasure_real_adj H hxy, hostSigma_def]

/-- Explicit `1 ≤ t` variant of `incidenceMeasure_real_not_adj`. -/
theorem incidenceMeasure_real_not_adj_of_pos {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph (Fin t)) {x y : P} (hxy : x ≠ y) :
    (incidenceMeasure P L t).real {ω | ¬ (hostGraph H ω).Adj x y} = hostSigma H := by
  let _ : NeZero t := ⟨by omega⟩; exact incidenceMeasure_real_not_adj H hxy

/-- Expectation of the nonedge indicator for distinct points `x ≠ y` equals `hostSigma H`. -/
theorem integral_not_adj_incidenceMeasure {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} [NeZero t]
    (H : SimpleGraph (Fin t)) {x y : P} (hxy : x ≠ y) :
    ∫ ω, (by classical exact if ¬ (hostGraph H ω).Adj x y then (1 : ℝ) else 0)
      ∂(incidenceMeasure P L t) = hostSigma H := by
  have hind : (fun ω : IncidenceLabeling P L t ↦
      (by classical exact if ¬ (hostGraph H ω).Adj x y then (1 : ℝ) else 0)) =
      {ω : IncidenceLabeling P L t | ¬ (hostGraph H ω).Adj x y}.indicator
        (1 : IncidenceLabeling P L t → ℝ) := by
    funext ω
    classical
    rw [Set.indicator_apply, Pi.one_apply]
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hind, integral_indicator_one (measurableSet_of_incidenceLabeling _),
    incidenceMeasure_real_not_adj H hxy]

/-- Explicit `1 ≤ t` variant of `integral_not_adj_incidenceMeasure`. -/
theorem integral_not_adj_incidenceMeasure_of_pos {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph (Fin t)) {x y : P} (hxy : x ≠ y) :
    ∫ ω, (by classical exact if ¬ (hostGraph H ω).Adj x y then (1 : ℝ) else 0)
      ∂(incidenceMeasure P L t) = hostSigma H :=
  let _ : NeZero t := ⟨by omega⟩
  integral_not_adj_incidenceMeasure H hxy

/-- Expectation of the off-diagonal nonedge matrix entry `Z_Γ(x, y)` for arbitrary `x, y : P`
(equal to `hostSigma H` when `x ≠ y` and `0` on the diagonal `x = y`). -/
theorem integral_offDiag_not_adj_incidenceMeasure {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] [Finite P] [Finite L] {t : ℕ} [NeZero t]
    (H : SimpleGraph (Fin t)) (x y : P) :
    ∫ ω, (by classical exact if x ≠ y ∧ ¬ (hostGraph H ω).Adj x y then (1 : ℝ) else 0)
      ∂(incidenceMeasure P L t) =
        ((by classical exact if x ≠ y then hostSigma H else 0) : ℝ) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have h1 : (fun ω : IncidenceLabeling P L t ↦
        (by classical exact if x ≠ y ∧ ¬ (hostGraph H ω).Adj x y then (1 : ℝ) else 0)) =
        fun ω ↦ (by classical exact if ¬ (hostGraph H ω).Adj x y then (1 : ℝ) else 0) := by
      funext ω
      classical
      simp [hxy]
    have h2 : ((by classical exact if x ≠ y then hostSigma H else 0) : ℝ) = hostSigma H := by
      classical
      simp [hxy]
    rw [h1, h2]
    exact integral_not_adj_incidenceMeasure H hxy

end HostSigma

end Papers.arxiv_2610_27478
