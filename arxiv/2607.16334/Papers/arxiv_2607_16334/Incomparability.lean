module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, "A Hypergraph Tutte Polynomial", arXiv:2607.16334,
   https://arxiv.org/abs/2607.16334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16334.PottsModels
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Pairwise Incomparability and Non-Specialization of Hypergraph Partition Functions

This module formalizes the distinguishing-power incomparability theorem (`thm:incomparability`)
and the non-specialization corollary (`cor:NoSpecialization`) in Section 5.2 of Berrekkal,
Ellis-Monaghan, and Moody (`arXiv:2607.16334v1`) under standard Lean axioms.

## Main declarations
- `incompH1` .. `incompH8`: the eight multiset hypergraphs on `Hypergraph ℕ ℕ` witnessing
  pairwise separation with identical global parameters `(v(H), κ(H), e(H), d(H))`, together with
  exact evaluations of `hyperTuttePoly`, `hyperPotts`, and `grimmettPotts`.
- `hyperTuttePoly_eq_iff_hyperRC_eq`, `equallyDistinguishingOn_hyperTuttePoly_hyperRC`,
  `equallyDistinguishingOn_hyperTuttePoly_hyperRC_fixed`: distinguishing-power equivalence between
  `T_HG` and `Z_RC` at fixed `(v(H), κ(H))` (line 2063).
- `IncomparableSameGlobalParams`, `pairwise_incomparable_tutte_potts_grimmett`,
  `incomparableOn_tutte_potts_grimmett`, `incomparable_tutte_potts_grimmett`,
  `pairwise_incomparable_rc_potts_grimmett`, `incomparableOn_rc_potts_grimmett`,
  `incomparable_rc_potts_grimmett`: pairwise incomparability (`thm:incomparability`,
  lines 1945–2063).
- `IsGlobalParamSpecialization`, `isGlobalParamSpecialization_hyperRC_hyperTuttePoly`,
  `isGlobalParamSpecialization_hyperTuttePoly_hyperRC`,
  `no_globalParamSpecialization_rc_potts_grimmett`: global-parameter specialization, mutual
  specialization of `Z_RC` and `T_HG`, and non-specialization among `{Z_RC, Z_P, Z_Gr}`
  (`cor:NoSpecialization`, lines 2065–2067).

## Source correspondence
- `thm:incomparability` (`paper_axv.tex`, Section 5.2, lines 1945–2063): `incompH1` .. `incompH8`,
  `hyperTuttePoly_eq_iff_hyperRC_eq`, `equallyDistinguishingOn_hyperTuttePoly_hyperRC`,
  `equallyDistinguishingOn_hyperTuttePoly_hyperRC_fixed`, `IncomparableSameGlobalParams`,
  `pairwise_incomparable_tutte_potts_grimmett`, `incomparableOn_tutte_potts_grimmett`,
  `incomparable_tutte_potts_grimmett`, `pairwise_incomparable_rc_potts_grimmett`,
  `incomparableOn_rc_potts_grimmett`, `incomparable_rc_potts_grimmett`.
- `cor:NoSpecialization` (`paper_axv.tex`, Section 5.2, lines 2065–2067):
  `IsGlobalParamSpecialization`, `isGlobalParamSpecialization_hyperRC_hyperTuttePoly`,
  `isGlobalParamSpecialization_hyperTuttePoly_hyperRC`,
  `no_globalParamSpecialization_rc_potts_grimmett`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_16334

open scoped BigOperators Finset

/-! ### 1. Component-Count and Small-Powerset Evaluation Helpers -/

section EvalHelpers

private lemma compCount_singleton {V E : Type*} {H : Hypergraph V E} {e : E} (he : e ∈ H.edges)
    (hne : 1 ≤ H.distinctDeg e) : H.compCount {e} = H.order + 1 - H.distinctDeg e := by
  have hrk := H.associatedPolymatroid_rk {e}
  rw [Finset.coe_singleton, H.associatedPolymatroid_rk_singleton he] at hrk
  have hle : H.compCount {e} ≤ H.order := H.compCount_le_order {e}
  have hd_le : H.distinctDeg e ≤ H.order := by
    rw [Hypergraph.distinctDeg_def, Hypergraph.order_def]
    exact Finset.card_le_card (H.support_subset_verts he)
  omega

private lemma compCount_singleton_nat {H : Hypergraph ℕ ℕ} {e : ℕ} (he : e ∈ H.edges)
    {S : Finset ℕ} (hS : ∀ v, v ∈ H.inc e ↔ v ∈ S) (hpos : 1 ≤ S.card) :
    H.compCount {e} = H.order + 1 - S.card := by
  have hsupp : H.support e = S := by ext v; rw [Hypergraph.mem_support_iff, hS]
  have hd : H.distinctDeg e = S.card := by rw [Hypergraph.distinctDeg_def, hsupp]
  rw [compCount_singleton he (hd ▸ hpos), hd]

private lemma compCount_eq_one_of_center {V E : Type*} {H : Hypergraph V E} {A : Finset E}
    (hA : A ⊆ H.edges) {v₀ : V} (hv₀ : v₀ ∈ H.verts)
    (hreach : ∀ v ∈ H.verts, v = v₀ ∨ ∃ e ∈ A, v₀ ∈ H.inc e ∧ v ∈ H.inc e) :
    H.compCount A = 1 := by
  let G := H.toMultiHypergraph.edgeSub (A : Set E)
  have hV_eq : G.vertexSet = (H.verts : Set V) :=
    MultiHypergraph.edgeSub_vertexSet H.toMultiHypergraph (A : Set E)
  have hE_eq : G.edgeSet = (fun e : E ↦ (H.support e : Set V)) '' (A : Set E) := by
    rw [MultiHypergraph.edgeSub_edgeSet, H.toMultiHypergraph_edges,
      Set.inter_eq_left.mpr (Finset.coe_subset.mpr hA)]; rfl
  have hstar : ∀ v ∈ H.verts, G.VertReachable v₀ v := fun v hv ↦ by
    rcases hreach v hv with rfl | ⟨e, heA, hv₀e, hve⟩
    · exact _root_.Hypergraph.VertReachable.refl (hV_eq.symm ▸ Finset.mem_coe.mpr hv₀)
    · have heG : (H.support e : Set V) ∈ G.edgeSet := by rw [hE_eq]; exact ⟨e, heA, rfl⟩
      exact _root_.Hypergraph.VertReachable.of_mem_edgeSet heG
        ((H.mem_support_iff e v₀).mpr hv₀e) ((H.mem_support_iff e v).mpr hve)
  have hconn : G.IsConnected := by
    rw [_root_.Hypergraph.isConnected_def, hV_eq]
    exact ⟨⟨v₀, Finset.mem_coe.mpr hv₀⟩, fun u hu v hv ↦
      (hstar u (Finset.mem_coe.mp hu)).symm.trans (hstar v (Finset.mem_coe.mp hv))⟩
  rw [Hypergraph.compCount_def, MultiHypergraph.edgeCompCount_def]
  exact G.isConnected_iff_componentCount_eq_one.mp hconn

private lemma compCount_ne_one_of_isolated {V E : Type*} {H : Hypergraph V E} {A : Finset E}
    (hA : A ⊆ H.edges) {u w : V} (hu : u ∈ H.verts) (hw : w ∈ H.verts) (huw : u ≠ w)
    (hw_iso : ∀ e ∈ A, w ∉ H.inc e) : H.compCount A ≠ 1 := by
  let G := H.toMultiHypergraph.edgeSub (A : Set E)
  have hV_eq : G.vertexSet = (H.verts : Set V) :=
    MultiHypergraph.edgeSub_vertexSet H.toMultiHypergraph (A : Set E)
  have hE_eq : G.edgeSet = (fun e : E ↦ (H.support e : Set V)) '' (A : Set E) := by
    rw [MultiHypergraph.edgeSub_edgeSet, H.toMultiHypergraph_edges,
      Set.inter_eq_left.mpr (Finset.coe_subset.mpr hA)]; rfl
  intro h1
  rw [Hypergraph.compCount_def, MultiHypergraph.edgeCompCount_def,
    ← G.isConnected_iff_componentCount_eq_one, _root_.Hypergraph.isConnected_def] at h1
  rcases h1.2 (hV_eq.symm ▸ Finset.mem_coe.mpr hu) (hV_eq.symm ▸ Finset.mem_coe.mpr hw) with
    ⟨-, -, hrel⟩
  cases hrel with
  | refl => exact huw rfl
  | @tail b _ _ hadj =>
    rw [_root_.Hypergraph.Adj, hE_eq] at hadj
    obtain ⟨_, ⟨e, heA, rfl⟩, _, hw_mem⟩ := hadj
    exact hw_iso e heA ((H.mem_support_iff e w).mp hw_mem)

private lemma compCount_eq_two_of_two_verts {H : Hypergraph ℕ ℕ} (hverts : H.verts = {0, 1})
    {A : Finset ℕ} (hA : A ⊆ H.edges) (hiso : ∀ e ∈ A, 1 ∉ H.inc e) : H.compCount A = 2 := by
  have hord : H.order = 2 := by rw [Hypergraph.order_def, hverts]; decide
  have hle : H.compCount A ≤ 2 := hord ▸ H.compCount_le_order A
  have hpos : 1 ≤ H.compCount A :=
    H.toMultiHypergraph.one_le_edgeCompCount_of_nonempty ⟨0, by simp [hverts]⟩ (A : Set ℕ)
  have hne1 : H.compCount A ≠ 1 := compCount_ne_one_of_isolated hA (u := 0) (w := 1)
    (by simp [hverts]) (by simp [hverts]) (by decide) hiso
  omega

private lemma sum_powerset_two {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    ∑ A ∈ ({0, 1} : Finset ℕ).powerset, f A = f ∅ + f {0} + f {1} + f {0, 1} := by
  have hp : ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; simp only [add_assoc]

private lemma sum_powerset_three {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) :
    ∑ A ∈ ({0, 1, 2} : Finset ℕ).powerset, f A =
      f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := by
  have hp : ({0, 1, 2} : Finset ℕ).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; simp only [add_assoc]

private lemma prod_pair {M : Type*} [CommMonoid M] (g : ℕ → M) {a b : ℕ} (hab : a ≠ b) :
    ∏ e ∈ ({a, b} : Finset ℕ), g e = g a * g b := by
  rw [Finset.prod_insert (Finset.notMem_singleton.mpr hab), Finset.prod_singleton]

private lemma prod_triple {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∏ e ∈ ({0, 1, 2} : Finset ℕ), g e = g 0 * g 1 * g 2 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    mul_assoc]

private lemma sum_pair {M : Type*} [AddCommMonoid M] (g : ℕ → M) {a b : ℕ} (hab : a ≠ b) :
    ∑ e ∈ ({a, b} : Finset ℕ), g e = g a + g b := by
  rw [Finset.sum_insert (Finset.notMem_singleton.mpr hab), Finset.sum_singleton]

private lemma sum_triple {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ e ∈ ({0, 1, 2} : Finset ℕ), g e = g 0 + g 1 + g 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma hasDegGtOne_two {H : Hypergraph ℕ ℕ} (hE : H.edges = {0, 1} := by rfl)
    (hd0 : 1 < H.edgeDeg 0 := by decide) (hd1 : 1 < H.edgeDeg 1 := by decide) :
    H.HasDegGtOne := by
  rw [Hypergraph.hasDegGtOne_iff, hE]; intro e he
  rcases Finset.mem_insert.mp he with rfl | he1
  · exact hd0
  · exact Finset.mem_singleton.mp he1 ▸ hd1

private lemma hasDegGtOne_three {H : Hypergraph ℕ ℕ} (hE : H.edges = {0, 1, 2} := by rfl)
    (hd0 : 1 < H.edgeDeg 0 := by decide) (hd1 : 1 < H.edgeDeg 1 := by decide)
    (hd2 : 1 < H.edgeDeg 2 := by decide) : H.HasDegGtOne := by
  rw [Hypergraph.hasDegGtOne_iff, hE]; intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> assumption

private abbrev CompCounts3 (H : Hypergraph ℕ ℕ) (c0 c1 c2 c01 c02 c12 c012 : ℕ) : Prop :=
  H.compCount {0} = c0 ∧ H.compCount {1} = c1 ∧ H.compCount {2} = c2 ∧
    H.compCount {0, 1} = c01 ∧ H.compCount {0, 2} = c02 ∧
    H.compCount {1, 2} = c12 ∧ H.compCount {0, 1, 2} = c012

private lemma hyperTuttePoly_of_compCounts3 {H : Hypergraph ℕ ℕ} (v d0 d1 d2 : ℕ)
    {c0 c1 c2 c01 c02 c12 c012 : ℕ} (hE : H.edges = {0, 1, 2})
    (hc : CompCounts3 H c0 c1 c2 c01 c02 c12 c012) (hv : H.order = v)
    (hd0 : H.edgeDeg 0 = d0) (hd1 : H.edgeDeg 1 = d1) (hd2 : H.edgeDeg 2 = d2) :
    hyperTuttePoly H =
      (X₂ - 1) ^ (v - c012) * (Y₂ - 1) ^ (0 : ℕ) +
      (X₂ - 1) ^ (c0 - c012) * (Y₂ - 1) ^ (d0 + c0 - (v + 1)) +
      (X₂ - 1) ^ (c1 - c012) * (Y₂ - 1) ^ (d1 + c1 - (v + 1)) +
      (X₂ - 1) ^ (c2 - c012) * (Y₂ - 1) ^ (d2 + c2 - (v + 1)) +
      (X₂ - 1) ^ (c01 - c012) * (Y₂ - 1) ^ (d0 + d1 + c01 - (v + 2)) +
      (X₂ - 1) ^ (c02 - c012) * (Y₂ - 1) ^ (d0 + d2 + c02 - (v + 2)) +
      (X₂ - 1) ^ (c12 - c012) * (Y₂ - 1) ^ (d1 + d2 + c12 - (v + 2)) +
      (X₂ - 1) ^ (c012 - c012) * (Y₂ - 1) ^ (d0 + d1 + d2 + c012 - (v + 3)) := by
  obtain ⟨h0, h1, h2, h01, h02, h12, h012⟩ := hc
  have htot : H.totalCompCount = c012 := by rw [Hypergraph.totalCompCount_def, hE, h012]
  rcases (by decide : ({0, 1} : Finset ℕ).card = 2 ∧ ({0, 2} : Finset ℕ).card = 2 ∧
      ({1, 2} : Finset ℕ).card = 2 ∧ ({0, 1, 2} : Finset ℕ).card = 3) with
    ⟨hc01, hc02, hc12, hc012⟩
  rw [hyperTuttePoly_def, hE, sum_powerset_three]
  simp only [Hypergraph.compCount_empty, Hypergraph.subDeg_def, Finset.sum_empty,
    Finset.sum_singleton, sum_pair _ (by decide : (0 : ℕ) ≠ 1),
    sum_pair _ (by decide : (0 : ℕ) ≠ 2), sum_pair _ (by decide : (1 : ℕ) ≠ 2), sum_triple,
    Finset.card_empty, Finset.card_singleton, hc01, hc02, hc12, hc012, h0, h1, h2, h01, h02, h12,
    h012, htot, hv, hd0, hd1, hd2, zero_add, add_zero, Nat.sub_self, add_assoc]

private lemma hyperPotts_of_compCounts3 {H : Hypergraph ℕ ℕ} (v d0 d1 d2 : ℕ)
    {c0 c1 c2 c01 c02 c12 c012 : ℕ} (hE : H.edges = {0, 1, 2})
    (hc : CompCounts3 H c0 c1 c2 c01 c02 c12 c012) (hv : H.order = v)
    (hd0 : H.edgeDeg 0 = d0) (hd1 : H.edgeDeg 1 = d1) (hd2 : H.edgeDeg 2 = d2) :
    hyperPotts H =
      X₂ ^ v + X₂ ^ c0 * (Y₂ ^ (d0 - 1) - 1) + X₂ ^ c1 * (Y₂ ^ (d1 - 1) - 1) +
      X₂ ^ c2 * (Y₂ ^ (d2 - 1) - 1) +
      X₂ ^ c01 * ((Y₂ ^ (d0 - 1) - 1) * (Y₂ ^ (d1 - 1) - 1)) +
      X₂ ^ c02 * ((Y₂ ^ (d0 - 1) - 1) * (Y₂ ^ (d2 - 1) - 1)) +
      X₂ ^ c12 * ((Y₂ ^ (d1 - 1) - 1) * (Y₂ ^ (d2 - 1) - 1)) +
      X₂ ^ c012 * ((Y₂ ^ (d0 - 1) - 1) * (Y₂ ^ (d1 - 1) - 1) * (Y₂ ^ (d2 - 1) - 1)) := by
  obtain ⟨h0, h1, h2, h01, h02, h12, h012⟩ := hc
  rw [hyperPotts_def, hE, sum_powerset_three]
  simp only [Hypergraph.compCount_empty, Finset.prod_empty, mul_one, Finset.prod_singleton,
    prod_pair _ (by decide : (0 : ℕ) ≠ 1), prod_pair _ (by decide : (0 : ℕ) ≠ 2),
    prod_pair _ (by decide : (1 : ℕ) ≠ 2), prod_triple, h0, h1, h2, h01, h02, h12, h012, hv,
    hd0, hd1, hd2, mul_assoc, add_assoc]

private lemma grimmettPotts_of_compCounts3 {H : Hypergraph ℕ ℕ} (v : ℕ)
    {c0 c1 c2 c01 c02 c12 c012 : ℕ} (hE : H.edges = {0, 1, 2})
    (hc : CompCounts3 H c0 c1 c2 c01 c02 c12 c012) (hv : H.order = v) :
    grimmettPotts H =
      X₂ ^ v + (X₂ ^ c0 + X₂ ^ c1 + X₂ ^ c2) * (Y₂ - 1) +
      (X₂ ^ c01 + X₂ ^ c02 + X₂ ^ c12) * (Y₂ - 1) ^ 2 + X₂ ^ c012 * (Y₂ - 1) ^ 3 := by
  obtain ⟨h0, h1, h2, h01, h02, h12, h012⟩ := hc
  rcases (by decide : ({0, 1} : Finset ℕ).card = 2 ∧ ({0, 2} : Finset ℕ).card = 2 ∧
      ({1, 2} : Finset ℕ).card = 2 ∧ ({0, 1, 2} : Finset ℕ).card = 3) with
    ⟨hc01, hc02, hc12, hc012⟩
  rw [grimmettPotts_def, hE, sum_powerset_three]
  simp only [Hypergraph.compCount_empty, Finset.card_empty, Finset.card_singleton, hc01, hc02,
    hc12, hc012, h0, h1, h2, h01, h02, h12, h012, hv]
  ring

private lemma ne_of_eval_int_ne {P Q : MvPolynomial (Fin 2) ℤ} (a b : ℤ)
    (h : MvPolynomial.eval ![a, b] P ≠ MvPolynomial.eval ![a, b] Q) : P ≠ Q :=
  fun hPQ ↦ h (congrArg (MvPolynomial.eval ![a, b]) hPQ)

end EvalHelpers

/-! ### 2. The Eight Separating Hypergraphs `incompH1` .. `incompH8` -/

section WitnessHypergraphs

/-- First separating hypergraph `H₁` on `{0}` with hyperedges `{0, 0}` and `{0, 0, 0, 0}`. -/
def incompH1 : Hypergraph ℕ ℕ where
  verts := {0}; edges := {0, 1}
  inc | 0 => {0, 0} | 1 => {0, 0, 0, 0} | _ + 2 => 0
  inc_subset_verts := by decide
  inc_eq_zero_of_notMem | 0, h | 1, h => (h (by decide)).elim | _ + 2, _ => rfl

/-- Second separating hypergraph `H₂` on `{0}` with two parallel hyperedges `{0, 0, 0}`. -/
def incompH2 : Hypergraph ℕ ℕ where
  verts := {0}; edges := {0, 1}
  inc | 0 => {0, 0, 0} | 1 => {0, 0, 0} | _ + 2 => 0
  inc_subset_verts := by decide
  inc_eq_zero_of_notMem | 0, h | 1, h => (h (by decide)).elim | _ + 2, _ => rfl

/-- Separating hypergraph `H₃` on `{0, 1, 2}` with hyperedges `{0, 1}`, `{0, 1}`, `{0, 1, 2}`. -/
def incompH3 : Hypergraph ℕ ℕ where
  verts := {0, 1, 2}; edges := {0, 1, 2}
  inc | 0 => {0, 1} | 1 => {0, 1} | 2 => {0, 1, 2} | _ + 3 => 0
  inc_subset_verts := by decide
  inc_eq_zero_of_notMem | 0, h | 1, h | 2, h => (h (by decide)).elim | _ + 3, _ => rfl

/-- Separating hypergraph `H₄` on `{0, 1, 2}` with hyperedges `{0, 1}`, `{0, 2}`, `{1, 1, 2}`. -/
def incompH4 : Hypergraph ℕ ℕ where
  verts := {0, 1, 2}; edges := {0, 1, 2}
  inc | 0 => {0, 1} | 1 => {0, 2} | 2 => {1, 1, 2} | _ + 3 => 0
  inc_subset_verts := by decide
  inc_eq_zero_of_notMem | 0, h | 1, h | 2, h => (h (by decide)).elim | _ + 3, _ => rfl

/-- Separating hypergraph `H₅` on `{0, 1}` with hyperedges `{0, 0}`, `{0, 0}`, `{0, 0, 1}`. -/
def incompH5 : Hypergraph ℕ ℕ where
  verts := {0, 1}; edges := {0, 1, 2}
  inc | 0 => {0, 0} | 1 => {0, 0} | 2 => {0, 0, 1} | _ + 3 => 0
  inc_subset_verts := by decide
  inc_eq_zero_of_notMem | 0, h | 1, h | 2, h => (h (by decide)).elim | _ + 3, _ => rfl

/-- Separating hypergraph `H₆` on `{0, 1}` with hyperedges `{0, 1}`, `{0, 1}`, `{0, 0, 0}`. -/
def incompH6 : Hypergraph ℕ ℕ where
  verts := {0, 1}; edges := {0, 1, 2}
  inc | 0 => {0, 1} | 1 => {0, 1} | 2 => {0, 0, 0} | _ + 3 => 0
  inc_subset_verts := by decide
  inc_eq_zero_of_notMem | 0, h | 1, h | 2, h => (h (by decide)).elim | _ + 3, _ => rfl

/-- Separating hypergraph `H₇` on `{0, 1}` with hyperedges `{0, 0}`, `{0, 0, 0}`, `{0, 1}`. -/
def incompH7 : Hypergraph ℕ ℕ where
  verts := {0, 1}; edges := {0, 1, 2}
  inc | 0 => {0, 0} | 1 => {0, 0, 0} | 2 => {0, 1} | _ + 3 => 0
  inc_subset_verts := by decide
  inc_eq_zero_of_notMem | 0, h | 1, h | 2, h => (h (by decide)).elim | _ + 3, _ => rfl

/-- Separating hypergraph `H₈` on `{0, 1}` with hyperedges `{0, 0}`, `{0, 0}`, `{0, 0, 1}`. -/
def incompH8 : Hypergraph ℕ ℕ where
  verts := {0, 1}; edges := {0, 1, 2}
  inc | 0 => {0, 0} | 1 => {0, 0} | 2 => {0, 0, 1} | _ + 3 => 0
  inc_subset_verts := by decide
  inc_eq_zero_of_notMem | 0, h | 1, h | 2, h => (h (by decide)).elim | _ + 3, _ => rfl

lemma incompH8_eq_incompH5 : incompH8 = incompH5 := by rfl

theorem hasDegGtOne_incompH1 : incompH1.HasDegGtOne := hasDegGtOne_two
theorem hasDegGtOne_incompH2 : incompH2.HasDegGtOne := hasDegGtOne_two
theorem hasDegGtOne_incompH3 : incompH3.HasDegGtOne := hasDegGtOne_three
theorem hasDegGtOne_incompH4 : incompH4.HasDegGtOne := hasDegGtOne_three
theorem hasDegGtOne_incompH5 : incompH5.HasDegGtOne := hasDegGtOne_three
theorem hasDegGtOne_incompH6 : incompH6.HasDegGtOne := hasDegGtOne_three
theorem hasDegGtOne_incompH7 : incompH7.HasDegGtOne := hasDegGtOne_three
theorem hasDegGtOne_incompH8 : incompH8.HasDegGtOne := incompH8_eq_incompH5 ▸ hasDegGtOne_incompH5

/-! ### 3. Component Counts, Global Parameters, and Polynomial Evaluations -/

private lemma cc1 {H : Hypergraph ℕ ℕ} {A : Finset ℕ} (v₀ : ℕ := 0)
    (hA : A ⊆ H.edges := by decide) (hv₀ : v₀ ∈ H.verts := by decide)
    (hr : ∀ v ∈ H.verts, v = v₀ ∨ ∃ e ∈ A, v₀ ∈ H.inc e ∧ v ∈ H.inc e := by decide) :
    H.compCount A = 1 := compCount_eq_one_of_center hA hv₀ hr

private lemma cc2 {H : Hypergraph ℕ ℕ} {A : Finset ℕ} (hV : H.verts = {0, 1} := by rfl)
    (hA : A ⊆ H.edges := by decide) (hi : ∀ e ∈ A, 1 ∉ H.inc e := by decide) :
    H.compCount A = 2 := compCount_eq_two_of_two_verts hV hA hi

private lemma incompH1_compCount (A : Finset ℕ) : incompH1.compCount A = 1 := by
  have hle : incompH1.compCount A ≤ 1 := incompH1.compCount_le_order A
  have hpos : 1 ≤ incompH1.compCount A :=
    incompH1.toMultiHypergraph.one_le_edgeCompCount_of_nonempty ⟨0, by decide⟩ _
  omega

private lemma incompH2_compCount (A : Finset ℕ) : incompH2.compCount A = 1 := by
  have hle : incompH2.compCount A ≤ 1 := incompH2.compCount_le_order A
  have hpos : 1 ≤ incompH2.compCount A :=
    incompH2.toMultiHypergraph.one_le_edgeCompCount_of_nonempty ⟨0, by decide⟩ _
  omega

private lemma incompH3_compCounts : CompCounts3 incompH3 2 2 1 2 1 1 1 := by
  have h0 : incompH3.compCount {0} = 2 :=
    compCount_singleton_nat (by decide) (S := {0, 1}) (fun _ ↦ Iff.rfl) (by decide)
  have h1 : incompH3.compCount {1} = 2 :=
    compCount_singleton_nat (by decide) (S := {0, 1}) (fun _ ↦ Iff.rfl) (by decide)
  have h01 : incompH3.compCount {0, 1} = 2 := by
    have hle := h0 ▸ incompH3.compCount_antitone (by decide : ({0} : Finset ℕ) ⊆ {0, 1})
    have hpos : 1 ≤ incompH3.compCount {0, 1} :=
      incompH3.toMultiHypergraph.one_le_edgeCompCount_of_nonempty ⟨0, by decide⟩ _
    have hne1 : incompH3.compCount {0, 1} ≠ 1 := compCount_ne_one_of_isolated (by decide)
      (u := 0) (w := 2) (by decide) (by decide) (by decide) (by decide)
    omega
  exact ⟨h0, h1, cc1, h01, cc1, cc1, cc1 (hA := Finset.Subset.rfl)⟩

private lemma incompH4_compCounts : CompCounts3 incompH4 2 2 2 1 1 1 1 :=
  ⟨compCount_singleton_nat (by decide) (S := {0, 1}) (fun _ ↦ Iff.rfl) (by decide),
   compCount_singleton_nat (by decide) (S := {0, 2}) (fun _ ↦ Iff.rfl) (by decide),
   compCount_singleton_nat (by decide) (S := {1, 2})
     (fun v ↦ by change v ∈ ({1, 1, 2} : Multiset ℕ) ↔ v ∈ ({1, 2} : Finset ℕ); simp) (by decide),
   cc1 0, cc1 1, cc1 2, cc1 0 (hA := Finset.Subset.rfl)⟩

private lemma incompH5_compCounts : CompCounts3 incompH5 2 2 1 2 1 1 1 :=
  ⟨cc2, cc2, cc1, cc2, cc1, cc1, cc1 (hA := Finset.Subset.rfl)⟩
private lemma incompH6_compCounts : CompCounts3 incompH6 1 1 2 1 1 1 1 :=
  ⟨cc1, cc1, cc2, cc1, cc1, cc1, cc1 (hA := Finset.Subset.rfl)⟩
private lemma incompH7_compCounts : CompCounts3 incompH7 2 2 1 2 1 1 1 :=
  ⟨cc2, cc2, cc1, cc2, cc1, cc1, cc1 (hA := Finset.Subset.rfl)⟩

lemma incompH1_globalParams : incompH1.globalParams = (1, 1, 2, 6) := by
  rw [Hypergraph.globalParams_def, Hypergraph.totalDeg_def, Hypergraph.totalCompCount_def,
    incompH1_compCount]; decide
lemma incompH2_globalParams : incompH2.globalParams = (1, 1, 2, 6) := by
  rw [Hypergraph.globalParams_def, Hypergraph.totalDeg_def, Hypergraph.totalCompCount_def,
    incompH2_compCount]; decide
lemma incompH3_globalParams : incompH3.globalParams = (3, 1, 3, 7) := by
  rw [Hypergraph.globalParams_def, Hypergraph.totalDeg_def,
    show incompH3.totalCompCount = 1 from incompH3_compCounts.2.2.2.2.2.2]; decide
lemma incompH4_globalParams : incompH4.globalParams = (3, 1, 3, 7) := by
  rw [Hypergraph.globalParams_def, Hypergraph.totalDeg_def,
    show incompH4.totalCompCount = 1 from incompH4_compCounts.2.2.2.2.2.2]; decide
lemma incompH5_globalParams : incompH5.globalParams = (2, 1, 3, 7) := by
  rw [Hypergraph.globalParams_def, Hypergraph.totalDeg_def,
    show incompH5.totalCompCount = 1 from incompH5_compCounts.2.2.2.2.2.2]; decide
lemma incompH6_globalParams : incompH6.globalParams = (2, 1, 3, 7) := by
  rw [Hypergraph.globalParams_def, Hypergraph.totalDeg_def,
    show incompH6.totalCompCount = 1 from incompH6_compCounts.2.2.2.2.2.2]; decide
lemma incompH7_globalParams : incompH7.globalParams = (2, 1, 3, 7) := by
  rw [Hypergraph.globalParams_def, Hypergraph.totalDeg_def,
    show incompH7.totalCompCount = 1 from incompH7_compCounts.2.2.2.2.2.2]; decide
lemma incompH8_globalParams : incompH8.globalParams = (2, 1, 3, 7) := by
  rw [incompH8_eq_incompH5, incompH5_globalParams]

private lemma sameGlobalParams_of_globalParams_eq {V₁ E₁ V₂ E₂ : Type*}
    {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    (h : H₁.globalParams = H₂.globalParams) : H₁.SameGlobalParams H₂ := by
  rw [Hypergraph.globalParams_def, Hypergraph.globalParams_def] at h
  rw [Hypergraph.sameGlobalParams_iff]
  injection h with h1 h'; injection h' with h2 h''; injection h'' with h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem sameGlobalParams_incompH1_incompH2 : incompH1.SameGlobalParams incompH2 :=
  sameGlobalParams_of_globalParams_eq (incompH1_globalParams.trans incompH2_globalParams.symm)
theorem sameGlobalParams_incompH3_incompH4 : incompH3.SameGlobalParams incompH4 :=
  sameGlobalParams_of_globalParams_eq (incompH3_globalParams.trans incompH4_globalParams.symm)
theorem sameGlobalParams_incompH5_incompH6 : incompH5.SameGlobalParams incompH6 :=
  sameGlobalParams_of_globalParams_eq (incompH5_globalParams.trans incompH6_globalParams.symm)
theorem sameGlobalParams_incompH7_incompH8 : incompH7.SameGlobalParams incompH8 :=
  sameGlobalParams_of_globalParams_eq (incompH7_globalParams.trans incompH8_globalParams.symm)

theorem hyperTuttePoly_incompH1 :
    hyperTuttePoly incompH1 = Y₂ ^ 4 - 3 * Y₂ ^ 3 + 3 * Y₂ ^ 2 := by
  have hc01 : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [hyperTuttePoly_def, show incompH1.edges = {0, 1} from rfl, sum_powerset_two]
  simp only [incompH1_compCount, show incompH1.totalCompCount = 1 from incompH1_compCount _,
    show incompH1.order = 1 from rfl, Hypergraph.subDeg_def, Finset.sum_empty,
    Finset.sum_singleton, sum_pair _ (by decide : (0 : ℕ) ≠ 1),
    show incompH1.edgeDeg 0 = 2 from rfl, show incompH1.edgeDeg 1 = 4 from rfl,
    Finset.card_empty, Finset.card_singleton, hc01]; ring

theorem hyperTuttePoly_incompH2 :
    hyperTuttePoly incompH2 = Y₂ ^ 4 - 4 * Y₂ ^ 3 + 8 * Y₂ ^ 2 - 8 * Y₂ + 4 := by
  have hc01 : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [hyperTuttePoly_def, show incompH2.edges = {0, 1} from rfl, sum_powerset_two]
  simp only [incompH2_compCount, show incompH2.totalCompCount = 1 from incompH2_compCount _,
    show incompH2.order = 1 from rfl, Hypergraph.subDeg_def, Finset.sum_empty,
    Finset.sum_singleton, sum_pair _ (by decide : (0 : ℕ) ≠ 1),
    show incompH2.edgeDeg 0 = 3 from rfl, show incompH2.edgeDeg 1 = 3 from rfl,
    Finset.card_empty, Finset.card_singleton, hc01]; ring

theorem hyperTuttePoly_incompH1_ne_incompH2 :
    hyperTuttePoly incompH1 ≠ hyperTuttePoly incompH2 := by
  rw [hyperTuttePoly_incompH1, hyperTuttePoly_incompH2]; exact ne_of_eval_int_ne 0 0 (by simp)

theorem hyperPotts_incompH1 : hyperPotts incompH1 = X₂ * Y₂ ^ 4 := by
  rw [hyperPotts_def, show incompH1.edges = {0, 1} from rfl, sum_powerset_two]
  simp only [incompH1_compCount, Finset.prod_empty, Finset.prod_singleton,
    prod_pair _ (by decide : (0 : ℕ) ≠ 1), show incompH1.edgeDeg 0 = 2 from rfl,
    show incompH1.edgeDeg 1 = 4 from rfl]; ring

theorem hyperPotts_incompH2 : hyperPotts incompH2 = X₂ * Y₂ ^ 4 := by
  rw [hyperPotts_def, show incompH2.edges = {0, 1} from rfl, sum_powerset_two]
  simp only [incompH2_compCount, Finset.prod_empty, Finset.prod_singleton,
    prod_pair _ (by decide : (0 : ℕ) ≠ 1), show incompH2.edgeDeg 0 = 3 from rfl,
    show incompH2.edgeDeg 1 = 3 from rfl]; ring

theorem hyperPotts_incompH1_eq_incompH2 : hyperPotts incompH1 = hyperPotts incompH2 := by
  rw [hyperPotts_incompH1, hyperPotts_incompH2]

theorem grimmettPotts_incompH1 : grimmettPotts incompH1 = X₂ * Y₂ ^ 2 := by
  have hc01 : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [grimmettPotts_def, show incompH1.edges = {0, 1} from rfl, sum_powerset_two]
  simp only [incompH1_compCount, Finset.card_empty, Finset.card_singleton, hc01]; ring

theorem grimmettPotts_incompH2 : grimmettPotts incompH2 = X₂ * Y₂ ^ 2 := by
  have hc01 : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [grimmettPotts_def, show incompH2.edges = {0, 1} from rfl, sum_powerset_two]
  simp only [incompH2_compCount, Finset.card_empty, Finset.card_singleton, hc01]; ring

theorem grimmettPotts_incompH1_eq_incompH2 : grimmettPotts incompH1 = grimmettPotts incompH2 := by
  rw [grimmettPotts_incompH1, grimmettPotts_incompH2]

theorem hyperTuttePoly_incompH3 :
    hyperTuttePoly incompH3 = X₂ ^ 2 + X₂ * Y₂ - X₂ + Y₂ ^ 2 - Y₂ := by
  rw [hyperTuttePoly_of_compCounts3 3 2 2 3 rfl incompH3_compCounts rfl rfl rfl rfl]; ring

theorem hyperTuttePoly_incompH4 :
    hyperTuttePoly incompH4 = X₂ ^ 2 + X₂ * Y₂ - X₂ + Y₂ ^ 2 - Y₂ := by
  rw [hyperTuttePoly_of_compCounts3 3 2 2 3 rfl incompH4_compCounts rfl rfl rfl rfl]; ring

theorem hyperTuttePoly_incompH3_eq_incompH4 :
    hyperTuttePoly incompH3 = hyperTuttePoly incompH4 := by
  rw [hyperTuttePoly_incompH3, hyperTuttePoly_incompH4]

theorem hyperPotts_incompH3 :
    hyperPotts incompH3 = X₂ * Y₂ ^ 4 + X₂ ^ 2 * Y₂ ^ 2 - X₂ * Y₂ ^ 2 + X₂ ^ 3 - X₂ ^ 2 := by
  rw [hyperPotts_of_compCounts3 3 2 2 3 rfl incompH3_compCounts rfl rfl rfl rfl]; ring

theorem hyperPotts_incompH4 :
    hyperPotts incompH4 =
      X₂ * Y₂ ^ 4 + X₂ ^ 2 * Y₂ ^ 2 - X₂ * Y₂ ^ 2 + 2 * X₂ ^ 2 * Y₂ - 2 * X₂ * Y₂ +
        X₂ ^ 3 - 3 * X₂ ^ 2 + 2 * X₂ := by
  rw [hyperPotts_of_compCounts3 3 2 2 3 rfl incompH4_compCounts rfl rfl rfl rfl]; ring

theorem hyperPotts_incompH3_ne_incompH4 : hyperPotts incompH3 ≠ hyperPotts incompH4 := by
  rw [hyperPotts_incompH3, hyperPotts_incompH4]; exact ne_of_eval_int_ne 2 0 (by simp)

theorem grimmettPotts_incompH3 :
    grimmettPotts incompH3 = X₂ * Y₂ ^ 3 + X₂ ^ 2 * Y₂ ^ 2 - X₂ * Y₂ ^ 2 + X₂ ^ 3 - X₂ ^ 2 := by
  rw [grimmettPotts_of_compCounts3 3 rfl incompH3_compCounts rfl]; ring

theorem grimmettPotts_incompH4 :
    grimmettPotts incompH4 =
      X₂ ^ 3 + 3 * X₂ ^ 2 * (Y₂ - 1) + 3 * X₂ * (Y₂ - 1) ^ 2 + X₂ * (Y₂ - 1) ^ 3 := by
  rw [grimmettPotts_of_compCounts3 3 rfl incompH4_compCounts rfl]; ring

theorem grimmettPotts_incompH3_ne_incompH4 : grimmettPotts incompH3 ≠ grimmettPotts incompH4 := by
  rw [grimmettPotts_incompH3, grimmettPotts_incompH4]; exact ne_of_eval_int_ne 2 0 (by simp)

theorem hyperPotts_incompH5 : hyperPotts incompH5 = X₂ * Y₂ ^ 4 + X₂ * (X₂ - 1) * Y₂ ^ 2 := by
  rw [hyperPotts_of_compCounts3 2 2 2 3 rfl incompH5_compCounts rfl rfl rfl rfl]; ring
theorem hyperPotts_incompH6 : hyperPotts incompH6 = X₂ * Y₂ ^ 4 + X₂ * (X₂ - 1) * Y₂ ^ 2 := by
  rw [hyperPotts_of_compCounts3 2 2 2 3 rfl incompH6_compCounts rfl rfl rfl rfl]; ring
theorem hyperPotts_incompH5_eq_incompH6 : hyperPotts incompH5 = hyperPotts incompH6 := by
  rw [hyperPotts_incompH5, hyperPotts_incompH6]

theorem grimmettPotts_incompH5 :
    grimmettPotts incompH5 = X₂ * Y₂ ^ 3 + X₂ * (X₂ - 1) * Y₂ ^ 2 := by
  rw [grimmettPotts_of_compCounts3 2 rfl incompH5_compCounts rfl]; ring
theorem grimmettPotts_incompH6 : grimmettPotts incompH6 = X₂ * Y₂ ^ 3 + X₂ * (X₂ - 1) * Y₂ := by
  rw [grimmettPotts_of_compCounts3 2 rfl incompH6_compCounts rfl]; ring
theorem grimmettPotts_incompH5_ne_incompH6 : grimmettPotts incompH5 ≠ grimmettPotts incompH6 := by
  rw [grimmettPotts_incompH5, grimmettPotts_incompH6]; exact ne_of_eval_int_ne 2 2 (by simp)

theorem hyperPotts_incompH7 : hyperPotts incompH7 = X₂ * Y₂ ^ 4 + X₂ * (X₂ - 1) * Y₂ ^ 3 := by
  rw [hyperPotts_of_compCounts3 2 2 3 2 rfl incompH7_compCounts rfl rfl rfl rfl]; ring
theorem hyperPotts_incompH8 : hyperPotts incompH8 = X₂ * Y₂ ^ 4 + X₂ * (X₂ - 1) * Y₂ ^ 2 := by
  rw [incompH8_eq_incompH5, hyperPotts_incompH5]
theorem hyperPotts_incompH7_ne_incompH8 : hyperPotts incompH7 ≠ hyperPotts incompH8 := by
  rw [hyperPotts_incompH7, hyperPotts_incompH8]; exact ne_of_eval_int_ne 2 2 (by simp)

theorem grimmettPotts_incompH7 :
    grimmettPotts incompH7 = X₂ * Y₂ ^ 3 + X₂ * (X₂ - 1) * Y₂ ^ 2 := by
  rw [grimmettPotts_of_compCounts3 2 rfl incompH7_compCounts rfl]; ring
theorem grimmettPotts_incompH8 :
    grimmettPotts incompH8 = X₂ * Y₂ ^ 3 + X₂ * (X₂ - 1) * Y₂ ^ 2 := by
  rw [incompH8_eq_incompH5, grimmettPotts_incompH5]
theorem grimmettPotts_incompH7_eq_incompH8 : grimmettPotts incompH7 = grimmettPotts incompH8 := by
  rw [grimmettPotts_incompH7, grimmettPotts_incompH8]

end WitnessHypergraphs

/-! ### 4. Pairwise Incomparability and Equivalence with `Z_RC` -/

section IncomparabilityTheorems

private lemma eval₂_ringHom_eq {R : Type*} [CommRing R] (ι : MvPolynomial (Fin 2) ℤ →+* R)
    (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![ι X₂, ι Y₂] P = ι P := by
  change (MvPolynomial.eval₂Hom (Int.castRingHom R) ![ι X₂, ι Y₂]) P = ι P
  have hhom : MvPolynomial.eval₂Hom (Int.castRingHom R) ![ι X₂, ι Y₂] = ι := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ ?_); fin_cases i <;> simp
  rw [hhom]

/-- On hypergraphs with nonempty hyperedges sharing the same order and component count, equality
of `hyperTuttePoly` is equivalent to equality of `hyperRC`. -/
theorem hyperTuttePoly_eq_iff_hyperRC_eq {V₁ E₁ V₂ E₂ : Type*} {H₁ : Hypergraph V₁ E₁}
    {H₂ : Hypergraph V₂ E₂} (h₁ : H₁.HasNonemptyEdges) (h₂ : H₂.HasNonemptyEdges)
    (hord : H₁.order = H₂.order) (htot : H₁.totalCompCount = H₂.totalCompCount) :
    hyperTuttePoly H₁ = hyperTuttePoly H₂ ↔ hyperRC H₁ = hyperRC H₂ := by
  constructor
  · intro hT
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    let ι : MvPolynomial (Fin 2) ℤ →+* K := algebraMap (MvPolynomial (Fin 2) ℤ) K
    have hι : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) K
    have hY_ne : (Y₂ : MvPolynomial (Fin 2) ℤ) ≠ 0 := ne_of_eval_int_ne 0 1 (by simp)
    have hv : ι Y₂ ≠ 0 := fun h ↦ hY_ne (hι (h.trans (map_zero ι).symm))
    apply hι
    rw [← eval₂_ringHom_eq ι (hyperRC H₁), ← eval₂_ringHom_eq ι (hyperRC H₂),
      eval₂_hyperRC_eq_hyperTuttePoly h₁ (ι X₂) hv,
      eval₂_hyperRC_eq_hyperTuttePoly h₂ (ι X₂) hv, hord, htot, hT]
  · intro hRC
    have hX1 : (X₂ - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := ne_of_eval_int_ne 2 2 (by simp)
    have hY1 : (Y₂ - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := ne_of_eval_int_ne 2 2 (by simp)
    have hfac_ne :
        ((X₂ - 1) ^ H₁.totalCompCount * (Y₂ - 1) ^ H₁.order : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hX1) (pow_ne_zero _ hY1)
    apply mul_left_cancel₀ hfac_ne
    rw [mul_hyperTuttePoly_eq_eval₂_hyperRC h₁, htot, hord,
      mul_hyperTuttePoly_eq_eval₂_hyperRC h₂, hRC]

/-- Together with `(order, totalCompCount)`, `hyperTuttePoly` and `hyperRC` have identical
distinguishing power on hypergraphs with nonempty hyperedges. -/
theorem equallyDistinguishingOn_hyperTuttePoly_hyperRC {V E : Type*} :
    EquallyDistinguishingOn {H : Hypergraph V E | H.HasNonemptyEdges}
      (fun H ↦ (H.order, H.totalCompCount, hyperTuttePoly H))
      (fun H ↦ (H.order, H.totalCompCount, hyperRC H)) := by
  rw [equallyDistinguishingOn_iff, lessDistinguishingOn_iff, lessDistinguishingOn_iff]
  refine ⟨fun H₁ h₁ H₂ h₂ hEq ↦ ?_, fun H₁ h₁ H₂ h₂ hEq ↦ ?_⟩
  · injection hEq with hord h'; injection h' with htot hRC
    exact Prod.ext hord (Prod.ext htot
      ((hyperTuttePoly_eq_iff_hyperRC_eq h₁ h₂ hord htot).mpr hRC))
  · injection hEq with hord h'; injection h' with htot hT
    exact Prod.ext hord (Prod.ext htot
      ((hyperTuttePoly_eq_iff_hyperRC_eq h₁ h₂ hord htot).mp hT))

/-- On hypergraphs with nonempty hyperedges and fixed `(order, totalCompCount)`, `hyperTuttePoly`
and `hyperRC` have identical distinguishing power. -/
theorem equallyDistinguishingOn_hyperTuttePoly_hyperRC_fixed {V E : Type*} (v₀ κ₀ : ℕ) :
    EquallyDistinguishingOn
      {H : Hypergraph V E | H.HasNonemptyEdges ∧ H.order = v₀ ∧ H.totalCompCount = κ₀}
      hyperTuttePoly hyperRC := by
  rw [equallyDistinguishingOn_iff, lessDistinguishingOn_iff, lessDistinguishingOn_iff]
  exact ⟨fun _ ⟨h₁, hv₁, hκ₁⟩ _ ⟨h₂, hv₂, hκ₂⟩ hRC ↦
      (hyperTuttePoly_eq_iff_hyperRC_eq h₁ h₂ (hv₁.trans hv₂.symm) (hκ₁.trans hκ₂.symm)).mpr hRC,
    fun _ ⟨h₁, hv₁, hκ₁⟩ _ ⟨h₂, hv₂, hκ₂⟩ hT ↦
      (hyperTuttePoly_eq_iff_hyperRC_eq h₁ h₂ (hv₁.trans hv₂.symm) (hκ₁.trans hκ₂.symm)).mp hT⟩

/-- On hypergraphs with nonempty hyperedges, `hyperTuttePoly` is less distinguishing than the
triple `(order, totalCompCount, hyperRC)`. -/
theorem lessDistinguishingOn_hyperTuttePoly_hyperRC {V E : Type*} :
    LessDistinguishingOn {H : Hypergraph V E | H.HasNonemptyEdges}
      hyperTuttePoly (fun H ↦ (H.order, H.totalCompCount, hyperRC H)) := by
  rw [lessDistinguishingOn_iff]
  intro H₁ h₁ H₂ h₂ hEq; injection hEq with hord h'; injection h' with htot hRC
  exact (hyperTuttePoly_eq_iff_hyperRC_eq h₁ h₂ hord htot).mpr hRC

theorem hyperRC_incompH1_ne_incompH2 : hyperRC incompH1 ≠ hyperRC incompH2 := by
  obtain ⟨hord, htot, _, _⟩ :=
    (Hypergraph.sameGlobalParams_iff _ _).mp sameGlobalParams_incompH1_incompH2
  exact fun hEq ↦ hyperTuttePoly_incompH1_ne_incompH2
    ((hyperTuttePoly_eq_iff_hyperRC_eq hasDegGtOne_incompH1.hasNonemptyEdges
      hasDegGtOne_incompH2.hasNonemptyEdges hord htot).mpr hEq)

theorem hyperRC_incompH3_eq_incompH4 : hyperRC incompH3 = hyperRC incompH4 := by
  obtain ⟨hord, htot, _, _⟩ :=
    (Hypergraph.sameGlobalParams_iff _ _).mp sameGlobalParams_incompH3_incompH4
  exact (hyperTuttePoly_eq_iff_hyperRC_eq hasDegGtOne_incompH3.hasNonemptyEdges
    hasDegGtOne_incompH4.hasNonemptyEdges hord htot).mp hyperTuttePoly_incompH3_eq_incompH4

/-- Two hypergraph invariants `F₁` and `F₂` are incomparable in distinguishing power on `S` even
among hypergraphs sharing the same global parameters `(v(H), κ(H), e(H), d(H))`. -/
def IncomparableSameGlobalParams {V E β₁ β₂ : Type*} (S : Set (Hypergraph V E))
    (F₁ : Hypergraph V E → β₁) (F₂ : Hypergraph V E → β₂) : Prop :=
  (∃ H₁ ∈ S, ∃ H₂ ∈ S, H₁.SameGlobalParams H₂ ∧ F₁ H₁ = F₁ H₂ ∧ F₂ H₁ ≠ F₂ H₂) ∧
    (∃ H₃ ∈ S, ∃ H₄ ∈ S, H₃.SameGlobalParams H₄ ∧ F₂ H₃ = F₂ H₄ ∧ F₁ H₃ ≠ F₁ H₄)

@[simp] lemma incomparableSameGlobalParams_iff {V E β₁ β₂ : Type*} (S : Set (Hypergraph V E))
    (F₁ : Hypergraph V E → β₁) (F₂ : Hypergraph V E → β₂) :
    IncomparableSameGlobalParams S F₁ F₂ ↔
      (∃ H₁ ∈ S, ∃ H₂ ∈ S, H₁.SameGlobalParams H₂ ∧ F₁ H₁ = F₁ H₂ ∧ F₂ H₁ ≠ F₂ H₂) ∧
        (∃ H₃ ∈ S, ∃ H₄ ∈ S, H₃.SameGlobalParams H₄ ∧ F₂ H₃ = F₂ H₄ ∧ F₁ H₃ ≠ F₁ H₄) := by rfl

lemma IncomparableSameGlobalParams.incomparableOn {V E β₁ β₂ : Type*}
    {S : Set (Hypergraph V E)} {F₁ : Hypergraph V E → β₁} {F₂ : Hypergraph V E → β₂}
    (h : IncomparableSameGlobalParams S F₁ F₂) : IncomparableOn S F₁ F₂ := by
  rcases h with ⟨⟨H₁, h₁, H₂, h₂, _, heq₁, hne₁⟩, ⟨H₃, h₃, H₄, h₄, _, heq₂, hne₂⟩⟩
  exact (incomparableOn_iff S F₁ F₂).mpr ⟨⟨H₁, h₁, H₂, h₂, heq₁, hne₁⟩,
    ⟨H₃, h₃, H₄, h₄, heq₂, hne₂⟩⟩

lemma IncomparableOn.incomparable_subtype {α β₁ β₂ : Type*} {S : Set α} {F₁ : α → β₁}
    {F₂ : α → β₂} (h : IncomparableOn S F₁ F₂) :
    Incomparable (fun x : S ↦ F₁ x.1) (fun x : S ↦ F₂ x.1) := by
  rcases (incomparableOn_iff S F₁ F₂).mp h with
    ⟨⟨x₁, hx₁, x₂, hx₂, heq₁, hne₁⟩, ⟨x₃, hx₃, x₄, hx₄, heq₂, hne₂⟩⟩
  exact (incomparable_iff _ _).mpr
    ⟨⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, heq₁, hne₁⟩, ⟨⟨x₃, hx₃⟩, ⟨x₄, hx₄⟩, heq₂, hne₂⟩⟩

theorem incomparableSameGlobalParams_tutte_potts :
    IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperTuttePoly hyperPotts :=
  ⟨⟨incompH3, hasDegGtOne_incompH3, incompH4, hasDegGtOne_incompH4,
      sameGlobalParams_incompH3_incompH4, hyperTuttePoly_incompH3_eq_incompH4,
      hyperPotts_incompH3_ne_incompH4⟩,
   ⟨incompH1, hasDegGtOne_incompH1, incompH2, hasDegGtOne_incompH2,
      sameGlobalParams_incompH1_incompH2, hyperPotts_incompH1_eq_incompH2,
      hyperTuttePoly_incompH1_ne_incompH2⟩⟩

theorem incomparableSameGlobalParams_tutte_grimmett :
    IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne}
      hyperTuttePoly grimmettPotts :=
  ⟨⟨incompH3, hasDegGtOne_incompH3, incompH4, hasDegGtOne_incompH4,
      sameGlobalParams_incompH3_incompH4, hyperTuttePoly_incompH3_eq_incompH4,
      grimmettPotts_incompH3_ne_incompH4⟩,
   ⟨incompH1, hasDegGtOne_incompH1, incompH2, hasDegGtOne_incompH2,
      sameGlobalParams_incompH1_incompH2, grimmettPotts_incompH1_eq_incompH2,
      hyperTuttePoly_incompH1_ne_incompH2⟩⟩

theorem incomparableSameGlobalParams_potts_grimmett :
    IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperPotts grimmettPotts :=
  ⟨⟨incompH5, hasDegGtOne_incompH5, incompH6, hasDegGtOne_incompH6,
      sameGlobalParams_incompH5_incompH6, hyperPotts_incompH5_eq_incompH6,
      grimmettPotts_incompH5_ne_incompH6⟩,
   ⟨incompH7, hasDegGtOne_incompH7, incompH8, hasDegGtOne_incompH8,
      sameGlobalParams_incompH7_incompH8, grimmettPotts_incompH7_eq_incompH8,
      hyperPotts_incompH7_ne_incompH8⟩⟩

/-- Pairwise distinguishing-power incomparability of `T_HG`, `Z_P`, and `Z_Gr`, witnessed on
hypergraphs satisfying `HasDegGtOne` and sharing the same global parameters. -/
theorem pairwise_incomparable_tutte_potts_grimmett :
    IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperTuttePoly hyperPotts ∧
      IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne}
        hyperTuttePoly grimmettPotts ∧
      IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne}
        hyperPotts grimmettPotts :=
  ⟨incomparableSameGlobalParams_tutte_potts, incomparableSameGlobalParams_tutte_grimmett,
   incomparableSameGlobalParams_potts_grimmett⟩

/-- Pairwise `IncomparableOn` statement for `T_HG`, `Z_P`, and `Z_Gr` on
`{H : Hypergraph ℕ ℕ | H.HasDegGtOne}`. -/
theorem incomparableOn_tutte_potts_grimmett :
    IncomparableOn {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperTuttePoly hyperPotts ∧
      IncomparableOn {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperTuttePoly grimmettPotts ∧
      IncomparableOn {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperPotts grimmettPotts :=
  ⟨incomparableSameGlobalParams_tutte_potts.incomparableOn,
   incomparableSameGlobalParams_tutte_grimmett.incomparableOn,
   incomparableSameGlobalParams_potts_grimmett.incomparableOn⟩

/-- Subtype `Incomparable` statement for `T_HG`, `Z_P`, and `Z_Gr` on
`{H : Hypergraph ℕ ℕ // H.HasDegGtOne}`. -/
theorem incomparable_tutte_potts_grimmett :
    Incomparable (fun H : {H : Hypergraph ℕ ℕ // H.HasDegGtOne} ↦ hyperTuttePoly H.1)
        (fun H ↦ hyperPotts H.1) ∧
      Incomparable (fun H : {H : Hypergraph ℕ ℕ // H.HasDegGtOne} ↦ hyperTuttePoly H.1)
        (fun H ↦ grimmettPotts H.1) ∧
      Incomparable (fun H : {H : Hypergraph ℕ ℕ // H.HasDegGtOne} ↦ hyperPotts H.1)
        (fun H ↦ grimmettPotts H.1) :=
  ⟨incomparableOn_tutte_potts_grimmett.1.incomparable_subtype,
   incomparableOn_tutte_potts_grimmett.2.1.incomparable_subtype,
   incomparableOn_tutte_potts_grimmett.2.2.incomparable_subtype⟩

theorem incomparableSameGlobalParams_rc_potts :
    IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC hyperPotts :=
  ⟨⟨incompH3, hasDegGtOne_incompH3, incompH4, hasDegGtOne_incompH4,
      sameGlobalParams_incompH3_incompH4, hyperRC_incompH3_eq_incompH4,
      hyperPotts_incompH3_ne_incompH4⟩,
   ⟨incompH1, hasDegGtOne_incompH1, incompH2, hasDegGtOne_incompH2,
      sameGlobalParams_incompH1_incompH2, hyperPotts_incompH1_eq_incompH2,
      hyperRC_incompH1_ne_incompH2⟩⟩

theorem incomparableSameGlobalParams_rc_grimmett :
    IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC grimmettPotts :=
  ⟨⟨incompH3, hasDegGtOne_incompH3, incompH4, hasDegGtOne_incompH4,
      sameGlobalParams_incompH3_incompH4, hyperRC_incompH3_eq_incompH4,
      grimmettPotts_incompH3_ne_incompH4⟩,
   ⟨incompH1, hasDegGtOne_incompH1, incompH2, hasDegGtOne_incompH2,
      sameGlobalParams_incompH1_incompH2, grimmettPotts_incompH1_eq_incompH2,
      hyperRC_incompH1_ne_incompH2⟩⟩

/-- Pairwise distinguishing-power incomparability of `Z_RC`, `Z_P`, and `Z_Gr`, witnessed on
hypergraphs satisfying `HasDegGtOne` and sharing the same global parameters. -/
theorem pairwise_incomparable_rc_potts_grimmett :
    IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC hyperPotts ∧
      IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC grimmettPotts ∧
      IncomparableSameGlobalParams {H : Hypergraph ℕ ℕ | H.HasDegGtOne}
        hyperPotts grimmettPotts :=
  ⟨incomparableSameGlobalParams_rc_potts, incomparableSameGlobalParams_rc_grimmett,
   incomparableSameGlobalParams_potts_grimmett⟩

/-- Pairwise `IncomparableOn` statement for `Z_RC`, `Z_P`, and `Z_Gr` on
`{H : Hypergraph ℕ ℕ | H.HasDegGtOne}`. -/
theorem incomparableOn_rc_potts_grimmett :
    IncomparableOn {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC hyperPotts ∧
      IncomparableOn {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC grimmettPotts ∧
      IncomparableOn {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperPotts grimmettPotts :=
  ⟨incomparableSameGlobalParams_rc_potts.incomparableOn,
   incomparableSameGlobalParams_rc_grimmett.incomparableOn,
   incomparableSameGlobalParams_potts_grimmett.incomparableOn⟩

/-- Subtype `Incomparable` statement for `Z_RC`, `Z_P`, and `Z_Gr` on
`{H : Hypergraph ℕ ℕ // H.HasDegGtOne}`. -/
theorem incomparable_rc_potts_grimmett :
    Incomparable (fun H : {H : Hypergraph ℕ ℕ // H.HasDegGtOne} ↦ hyperRC H.1)
        (fun H ↦ hyperPotts H.1) ∧
      Incomparable (fun H : {H : Hypergraph ℕ ℕ // H.HasDegGtOne} ↦ hyperRC H.1)
        (fun H ↦ grimmettPotts H.1) ∧
      Incomparable (fun H : {H : Hypergraph ℕ ℕ // H.HasDegGtOne} ↦ hyperPotts H.1)
        (fun H ↦ grimmettPotts H.1) :=
  ⟨incomparableOn_rc_potts_grimmett.1.incomparable_subtype,
   incomparableOn_rc_potts_grimmett.2.1.incomparable_subtype,
   incomparableOn_rc_potts_grimmett.2.2.incomparable_subtype⟩

end IncomparabilityTheorems

/-! ### 5. Non-Specialization Up to Global Parameters -/

section NoSpecialization

/-- A hypergraph polynomial `F₁` specializes from `F₂` up to multiplication by a factor depending
only on global parameters `(v(H), κ(H), e(H), d(H))` on a class `S` if `MvPolynomial (Fin 2) ℤ`
embeds into a commutative ring `R` containing evaluation points `u, v` and a global-parameter
prefactor `c` such that `ι (F₁ H) = c H.globalParams * F₂(H; u, v)` for all `H ∈ S`. -/
def IsGlobalParamSpecialization {V E : Type*} (S : Set (Hypergraph V E))
    (F₁ F₂ : Hypergraph V E → MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (ι : MvPolynomial (Fin 2) ℤ →+* R) (_ : Function.Injective ι)
    (c : ℕ × ℕ × ℕ × ℕ → R) (u v : R),
    ∀ H ∈ S,
      ι (F₁ H) = c H.globalParams * MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] (F₂ H)

@[simp] lemma isGlobalParamSpecialization_iff {V E : Type*} (S : Set (Hypergraph V E))
    (F₁ F₂ : Hypergraph V E → MvPolynomial (Fin 2) ℤ) :
    IsGlobalParamSpecialization S F₁ F₂ ↔
      ∃ (R : Type) (_ : CommRing R) (ι : MvPolynomial (Fin 2) ℤ →+* R)
        (_ : Function.Injective ι) (c : ℕ × ℕ × ℕ × ℕ → R) (u v : R),
        ∀ H ∈ S,
          ι (F₁ H) =
            c H.globalParams * MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] (F₂ H) := by rfl

/-- Non-vacuity of `IsGlobalParamSpecialization`: `Z_RC` is a global-parameter specialization of
`T_HG` on `{H | H.HasNonemptyEdges}` via `FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
theorem isGlobalParamSpecialization_hyperRC_hyperTuttePoly {V E : Type*} :
    IsGlobalParamSpecialization {H : Hypergraph V E | H.HasNonemptyEdges}
      hyperRC hyperTuttePoly := by
  let K := FractionRing (MvPolynomial (Fin 2) ℤ)
  let ι : MvPolynomial (Fin 2) ℤ →+* K := algebraMap (MvPolynomial (Fin 2) ℤ) K
  have hι : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) K
  have hY_ne : (Y₂ : MvPolynomial (Fin 2) ℤ) ≠ 0 := ne_of_eval_int_ne 0 1 (by simp)
  have hv : ι Y₂ ≠ 0 := fun h ↦ hY_ne (hι (h.trans (map_zero ι).symm))
  refine ⟨K, inferInstance, ι, hι, fun p ↦ (ι X₂) ^ p.2.1 * (ι Y₂) ^ (p.1 - p.2.1),
    1 + ι X₂ / ι Y₂, 1 + ι Y₂, fun H hH ↦ ?_⟩
  rw [← eval₂_ringHom_eq ι (hyperRC H), eval₂_hyperRC_eq_hyperTuttePoly hH (ι X₂) hv,
    Hypergraph.globalParams_def]

/-- Non-vacuity of `IsGlobalParamSpecialization` in the converse direction: `T_HG` is a
global-parameter specialization of `Z_RC` on `{H | H.HasNonemptyEdges}`. -/
theorem isGlobalParamSpecialization_hyperTuttePoly_hyperRC {V E : Type*} :
    IsGlobalParamSpecialization {H : Hypergraph V E | H.HasNonemptyEdges}
      hyperTuttePoly hyperRC := by
  let K := FractionRing (MvPolynomial (Fin 2) ℤ)
  let ι : MvPolynomial (Fin 2) ℤ →+* K := algebraMap (MvPolynomial (Fin 2) ℤ) K
  have hι : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) K
  have hX1 : (X₂ - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := ne_of_eval_int_ne 2 2 (by simp)
  have hY1 : (Y₂ - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := ne_of_eval_int_ne 2 2 (by simp)
  have hx : ι X₂ ≠ 1 := fun h ↦ hX1 (hι (by rw [map_sub, h, map_one, sub_self, map_zero]))
  have hy : ι Y₂ ≠ 1 := fun h ↦ hY1 (hι (by rw [map_sub, h, map_one, sub_self, map_zero]))
  refine ⟨K, inferInstance, ι, hι, fun p ↦ (ι X₂ - 1)⁻¹ ^ p.2.1 * (ι Y₂ - 1)⁻¹ ^ p.1,
    (ι X₂ - 1) * (ι Y₂ - 1), ι Y₂ - 1, fun H hH ↦ ?_⟩
  rw [← eval₂_ringHom_eq ι (hyperTuttePoly H), eval₂_hyperTuttePoly_eq_hyperRC hH hx hy,
    Hypergraph.globalParams_def]

/-- Any two hypergraphs in `S` with the same global parameters on which `F₂` agrees while `F₁`
differs obstruct `IsGlobalParamSpecialization S F₁ F₂`. -/
theorem not_isGlobalParamSpecialization_of_witness {V E : Type*} {S : Set (Hypergraph V E)}
    {F₁ F₂ : Hypergraph V E → MvPolynomial (Fin 2) ℤ} {H₁ H₂ : Hypergraph V E}
    (h₁ : H₁ ∈ S) (h₂ : H₂ ∈ S) (hGP : H₁.SameGlobalParams H₂) (hEq : F₂ H₁ = F₂ H₂)
    (hNe : F₁ H₁ ≠ F₁ H₂) : ¬ IsGlobalParamSpecialization S F₁ F₂ := by
  rintro ⟨R, _, ι, hι, c, u, v, hspec⟩
  exact hNe (hι (by rw [hspec H₁ h₁, hspec H₂ h₂, hGP.globalParams_eq, hEq]))

theorem not_isGlobalParamSpecialization_hyperRC_hyperPotts :
    ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC hyperPotts :=
  not_isGlobalParamSpecialization_of_witness hasDegGtOne_incompH1 hasDegGtOne_incompH2
    sameGlobalParams_incompH1_incompH2 hyperPotts_incompH1_eq_incompH2
    hyperRC_incompH1_ne_incompH2

theorem not_isGlobalParamSpecialization_hyperPotts_hyperRC :
    ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperPotts hyperRC :=
  not_isGlobalParamSpecialization_of_witness hasDegGtOne_incompH3 hasDegGtOne_incompH4
    sameGlobalParams_incompH3_incompH4 hyperRC_incompH3_eq_incompH4
    hyperPotts_incompH3_ne_incompH4

theorem not_isGlobalParamSpecialization_hyperRC_grimmettPotts :
    ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC grimmettPotts :=
  not_isGlobalParamSpecialization_of_witness hasDegGtOne_incompH1 hasDegGtOne_incompH2
    sameGlobalParams_incompH1_incompH2 grimmettPotts_incompH1_eq_incompH2
    hyperRC_incompH1_ne_incompH2

theorem not_isGlobalParamSpecialization_grimmettPotts_hyperRC :
    ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} grimmettPotts hyperRC :=
  not_isGlobalParamSpecialization_of_witness hasDegGtOne_incompH3 hasDegGtOne_incompH4
    sameGlobalParams_incompH3_incompH4 hyperRC_incompH3_eq_incompH4
    grimmettPotts_incompH3_ne_incompH4

theorem not_isGlobalParamSpecialization_grimmettPotts_hyperPotts :
    ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} grimmettPotts hyperPotts :=
  not_isGlobalParamSpecialization_of_witness hasDegGtOne_incompH5 hasDegGtOne_incompH6
    sameGlobalParams_incompH5_incompH6 hyperPotts_incompH5_eq_incompH6
    grimmettPotts_incompH5_ne_incompH6

theorem not_isGlobalParamSpecialization_hyperPotts_grimmettPotts :
    ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperPotts grimmettPotts :=
  not_isGlobalParamSpecialization_of_witness hasDegGtOne_incompH7 hasDegGtOne_incompH8
    sameGlobalParams_incompH7_incompH8 grimmettPotts_incompH7_eq_incompH8
    hyperPotts_incompH7_ne_incompH8

/-- None of the three hypergraph partition functions `Z_RC`, `Z_P`, and `Z_Gr` specializes to any
other, even up to multiplication by a prefactor depending on `(v(H), κ(H), e(H), d(H))`. -/
theorem no_globalParamSpecialization_rc_potts_grimmett :
    ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC hyperPotts ∧
      ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperPotts hyperRC ∧
      ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} hyperRC grimmettPotts ∧
      ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne} grimmettPotts hyperRC ∧
      ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne}
        grimmettPotts hyperPotts ∧
      ¬ IsGlobalParamSpecialization {H : Hypergraph ℕ ℕ | H.HasDegGtOne}
        hyperPotts grimmettPotts :=
  ⟨not_isGlobalParamSpecialization_hyperRC_hyperPotts,
   not_isGlobalParamSpecialization_hyperPotts_hyperRC,
   not_isGlobalParamSpecialization_hyperRC_grimmettPotts,
   not_isGlobalParamSpecialization_grimmettPotts_hyperRC,
   not_isGlobalParamSpecialization_grimmettPotts_hyperPotts,
   not_isGlobalParamSpecialization_hyperPotts_grimmettPotts⟩

end NoSpecialization

end Papers.arxiv_2607_16334
