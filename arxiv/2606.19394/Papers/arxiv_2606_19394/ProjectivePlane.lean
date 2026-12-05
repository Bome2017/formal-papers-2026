module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "On Epimorphisms of
   Hypergraphic Automata and Input Symbol Semigroups", arXiv:2606.19394,
   https://arxiv.org/abs/2606.19394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2606_19394.MainResults

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Projective Plane `PG(2, K)` and Its Collineation Group `PΓL(3, K)`

This module formalizes the projective plane `PG(2, K)` as a `2`-hypergraph on Mathlib's
projectivization `ℙ K (Fin 3 → K)` (`Mathlib.LinearAlgebra.Projectivization.Basic`), defines the
projective semilinear group `PΓL(3, K)`, proves the Fundamental Theorem of Projective Geometry
`PΓL(3, K) ≃* Aut(PG(2, K))` over any field `K`, and proves the sound group-theoretic conclusion
of Proposition 4.2 (`\label{prop1proj1planes}`, `main.tex:959-960`).

## Main definitions

- `pg2Hypergraph K`: the projective plane `PG(2, K)` viewed as a `Hypergraph (ℙ K (Fin 3 → K))`
  whose edges are projective lines (`main.tex:237-239, 942-945`).
- `GammaL3 K`, `GammaL3.scalarSubgroup K`, `PGammaL3 K`: the semilinear group `ΓL(3, K)`, its
  normal subgroup of nonzero scalar dilations, and the projective semilinear group `PΓL(3, K)`.

## Main results

- `isPHypergraph_pg2Hypergraph`: `PG(2, K)` is a `2`-hypergraph for every field `K`
  (`main.tex:237-239, 964-965`).
- `pgammaL3EquivAut`: Fundamental Theorem of Projective Geometry for planes,
  `PΓL(3, K) ≃* HypergraphAut (pg2Hypergraph K)` (`main.tex:944-945, 970-971`).
- `stateAut_of_self_epi_pg2_iff`: a map `f : ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K)` arises as the
  state component of an epimorphism `Atm(PG(2, K), H_Y) → Atm(PG(2, K), H_Y)` iff `f` lies in
  `Aut(PG(2, K)) ≃* PΓL(3, K)` (`main.tex:959-960, 973-975`).
-/

public section

namespace Papers.arxiv_2606_19394

open Set
open scoped LinearAlgebra.Projectivization

universe u v

section CrossProductAlgebra

private theorem vec3_0 {α : Type*} (x y z : α) : (![x, y, z] : Fin 3 → α) 0 = x := rfl
private theorem vec3_1 {α : Type*} (x y z : α) : (![x, y, z] : Fin 3 → α) 1 = y := rfl
private theorem vec3_2 {α : Type*} (x y z : α) : (![x, y, z] : Fin 3 → α) 2 = z := rfl

variable {K : Type u} [Field K]

/-- Dot product of two vectors in `Fin 3 → K`. -/
def dot3 (a b : Fin 3 → K) : K :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem dot3_eq (a b : Fin 3 → K) : dot3 a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by rfl

/-- Cross product of two vectors in `Fin 3 → K`. -/
def cross3 (a b : Fin 3 → K) : Fin 3 → K :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Scalar triple product (3×3 determinant) of three vectors in `Fin 3 → K`. -/
def det3 (a b c : Fin 3 → K) : K :=
  dot3 (cross3 a b) c

private theorem cross3_0 (a b : Fin 3 → K) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
private theorem cross3_1 (a b : Fin 3 → K) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
private theorem cross3_2 (a b : Fin 3 → K) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

private theorem dot3_smul_right (a b : Fin 3 → K) (c : K) :
    dot3 a (c • b) = c * dot3 a b := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

private theorem dot3_smul_left (a b : Fin 3 → K) (c : K) :
    dot3 (c • a) b = c * dot3 a b := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

private theorem dot3_add_right (a b c : Fin 3 → K) :
    dot3 a (b + c) = dot3 a b + dot3 a c := by
  simp only [dot3, Pi.add_apply]; ring

private theorem dot3_cross3_left (a b : Fin 3 → K) : dot3 (cross3 a b) a = 0 := by
  simp only [dot3, cross3_0, cross3_1, cross3_2]; ring

private theorem dot3_cross3_right (a b : Fin 3 → K) : dot3 (cross3 a b) b = 0 := by
  simp only [dot3, cross3_0, cross3_1, cross3_2]; ring

private theorem dot3_comm (a b : Fin 3 → K) : dot3 a b = dot3 b a := by
  simp only [dot3]; ring

private theorem cross3_eq_zero_iff {u v : Fin 3 → K} (hu : u ≠ 0) :
    cross3 u v = 0 ↔ ∃ c : K, v = c • u := by
  constructor
  · intro h
    have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun h 0
    have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun h 1
    have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun h 2
    by_cases hu0 : u 0 ≠ 0
    · refine ⟨v 0 / u 0, funext fun i ↦ ?_⟩
      match i with
      | 0 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu0]
      | 1 =>
        simp only [Pi.smul_apply, smul_eq_mul]
        have : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp h2
        field_simp [hu0]; linear_combination this
      | 2 =>
        simp only [Pi.smul_apply, smul_eq_mul]
        have : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.mp h1
        field_simp [hu0]; linear_combination -this
    · push Not at hu0
      by_cases hu1 : u 1 ≠ 0
      · refine ⟨v 1 / u 1, funext fun i ↦ ?_⟩
        match i with
        | 0 =>
          simp only [Pi.smul_apply, smul_eq_mul, hu0, mul_zero]
          have : u 1 * v 0 = 0 := by rw [hu0, zero_mul, zero_sub, neg_eq_zero] at h2; exact h2
          exact (mul_eq_zero.mp this).resolve_left hu1
        | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu1]
        | 2 =>
          simp only [Pi.smul_apply, smul_eq_mul]
          have : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.mp h0
          field_simp [hu1]; linear_combination this
      · push Not at hu1
        have hu2 : u 2 ≠ 0 := by
          intro hu2; apply hu; funext i
          match i with | 0 => exact hu0 | 1 => exact hu1 | 2 => exact hu2
        refine ⟨v 2 / u 2, funext fun i ↦ ?_⟩
        match i with
        | 0 =>
          simp only [Pi.smul_apply, smul_eq_mul, hu0, mul_zero]
          have : u 2 * v 0 = 0 := by rw [hu0, zero_mul, sub_zero] at h1; exact h1
          exact (mul_eq_zero.mp this).resolve_left hu2
        | 1 =>
          simp only [Pi.smul_apply, smul_eq_mul, hu1, mul_zero]
          have : u 2 * v 1 = 0 := by rw [hu1, zero_mul, zero_sub, neg_eq_zero] at h0; exact h0
          exact (mul_eq_zero.mp this).resolve_left hu2
        | 2 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu2]
  · rintro ⟨c, rfl⟩
    funext i
    match i with
    | 0 => simp only [cross3_0, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    | 1 => simp only [cross3_1, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    | 2 => simp only [cross3_2, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring

private theorem cross3_ne_zero_of_mk_ne {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    cross3 u v ≠ 0 := by
  intro h0
  obtain ⟨c, rfl⟩ := (cross3_eq_zero_iff hu).mp h0
  have hc : c ≠ 0 := fun hc0 ↦ hv (by simp [hc0])
  apply hne
  exact (Projectivization.mk_eq_mk_iff K u (c • u) hu hv).mpr
    ⟨Units.mk0 c⁻¹ (inv_ne_zero hc), by simp [smul_smul, inv_mul_cancel₀ hc]⟩

private theorem dot3_eq_zero_of_cross3_eq {a b u v : Fin 3 → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (huv : cross3 u v ≠ 0)
    (hau : dot3 a u = 0) (hav : dot3 a v = 0)
    (hbu : dot3 b u = 0) (hbv : dot3 b v = 0) :
    cross3 a b = 0 := by
  have h_mult : ∀ w : Fin 3 → K, dot3 w u = 0 → dot3 w v = 0 →
      cross3 (cross3 u v) w = 0 := by
    intro w hwu hwv
    funext i
    have hwu' : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 := hwu
    have hwv' : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := hwv
    match i with
    | 0 =>
      simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]
      linear_combination v 0 * hwu' - u 0 * hwv'
    | 1 =>
      simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]
      linear_combination v 1 * hwu' - u 1 * hwv'
    | 2 =>
      simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]
      linear_combination v 2 * hwu' - u 2 * hwv'
  obtain ⟨ca, rfl⟩ := (cross3_eq_zero_iff huv).mp (h_mult a hau hav)
  obtain ⟨cb, rfl⟩ := (cross3_eq_zero_iff huv).mp (h_mult b hbu hbv)
  have hca : ca ≠ 0 := fun h ↦ ha (by simp [h])
  exact (cross3_eq_zero_iff ha).mpr ⟨cb / ca, by rw [smul_smul, div_mul_cancel₀ _ hca]⟩

private theorem cramer3 {a b c y : Fin 3 → K} (hd : det3 a b c ≠ 0) :
    (det3 b c y / det3 a b c) • a + (-(det3 a c y) / det3 a b c) • b +
      (det3 a b y / det3 a b c) • c = y := by
  funext i
  apply mul_right_cancel₀ hd
  match i with
  | 0 =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_right_comm _ _ (det3 a b c), div_mul_cancel₀ _ hd]
    simp only [det3, dot3, cross3_0, cross3_1, cross3_2]
    ring
  | 1 =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_right_comm _ _ (det3 a b c), div_mul_cancel₀ _ hd]
    simp only [det3, dot3, cross3_0, cross3_1, cross3_2]
    ring
  | 2 =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_right_comm _ _ (det3 a b c), div_mul_cancel₀ _ hd]
    simp only [det3, dot3, cross3_0, cross3_1, cross3_2]
    ring

end CrossProductAlgebra

section ProjectivePlaneHypergraph

variable (K : Type u) [Field K]

/-- The projective line in `ℙ K (Fin 3 → K)` defined by a linear equation `dot3 a v = 0`. -/
def pg2Line (a : Fin 3 → K) : Set (ℙ K (Fin 3 → K)) :=
  {p | dot3 a p.rep = 0}

/-- Membership in `pg2Line K a` for a concrete representative `mk K v hv`. -/
theorem mk_mem_pg2Line_iff {a v : Fin 3 → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ pg2Line K a ↔ dot3 a v = 0 := by
  change dot3 a (Projectivization.mk K v hv).rep = 0 ↔ dot3 a v = 0
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← hc, Units.smul_def, dot3_smul_right]
  exact mul_eq_zero_iff_left c.ne_zero

/-- Scaling the defining covector does not change a projective line. -/
theorem pg2Line_smul {a : Fin 3 → K} {c : K} (hc : c ≠ 0) :
    pg2Line K (c • a) = pg2Line K a := by
  ext p
  change dot3 (c • a) p.rep = 0 ↔ dot3 a p.rep = 0
  rw [dot3_smul_left]
  exact mul_eq_zero_iff_left hc

/-- The classical projective plane `PG(2, K)` viewed as a `Hypergraph (ℙ K (Fin 3 → K))`
(`main.tex:237-239, 942-945`). -/
def pg2Hypergraph : Hypergraph (ℙ K (Fin 3 → K)) :=
  ofEdges {l : Set (ℙ K (Fin 3 → K)) | ∃ a : Fin 3 → K, a ≠ 0 ∧ l = pg2Line K a}

/-- Characterization of edges of `pg2Hypergraph K`. -/
theorem mem_pg2Hypergraph_edgeSet_iff {l : Set (ℙ K (Fin 3 → K))} :
    l ∈ (pg2Hypergraph K).edgeSet ↔ ∃ a : Fin 3 → K, a ≠ 0 ∧ l = pg2Line K a := by
  simp only [pg2Hypergraph, ofEdges_edgeSet, Set.mem_ofPred_eq]

/-- Every nonzero covector defines an edge of `pg2Hypergraph K`. -/
theorem pg2Line_mem_edgeSet {a : Fin 3 → K} (ha : a ≠ 0) :
    pg2Line K a ∈ (pg2Hypergraph K).edgeSet :=
  (mem_pg2Hypergraph_edgeSet_iff K).mpr ⟨a, ha, rfl⟩

/-- Any two distinct points of `PG(2, K)` lie on a unique projective line. -/
theorem pg2_existsUnique_line {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    ∃! l, l ∈ (pg2Hypergraph K).edgeSet ∧ p ∈ l ∧ q ∈ l := by
  have hcr : cross3 p.rep q.rep ≠ 0 := by
    apply cross3_ne_zero_of_mk_ne p.rep_ne_zero q.rep_ne_zero
    rwa [Projectivization.mk_rep, Projectivization.mk_rep]
  refine ⟨pg2Line K (cross3 p.rep q.rep), ⟨pg2Line_mem_edgeSet K hcr,
    dot3_cross3_left p.rep q.rep, dot3_cross3_right p.rep q.rep⟩, ?_⟩
  rintro l ⟨hl, hap, haq⟩
  obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
  have h0 : cross3 a (cross3 p.rep q.rep) = 0 :=
    dot3_eq_zero_of_cross3_eq ha hcr hcr hap haq
      (dot3_cross3_left p.rep q.rep) (dot3_cross3_right p.rep q.rep)
  obtain ⟨c, hc⟩ := (cross3_eq_zero_iff ha).mp h0
  have hc_ne : c ≠ 0 := fun hc0 ↦ hcr (by simp [hc, hc0])
  rw [hc, pg2Line_smul K hc_ne]

/-- Every projective line in `PG(2, K)` contains at least 3 distinct points. -/
theorem pg2Line_three_le_encard {a : Fin 3 → K} :
    (3 : ℕ∞) ≤ (pg2Line K a).encard := by
  have h3 : ∀ (v₁ v₂ v₃ : Fin 3 → K) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (h₃ : v₃ ≠ 0),
      dot3 a v₁ = 0 → dot3 a v₂ = 0 → dot3 a v₃ = 0 →
      Projectivization.mk K v₁ h₁ ≠ Projectivization.mk K v₂ h₂ →
      Projectivization.mk K v₁ h₁ ≠ Projectivization.mk K v₃ h₃ →
      Projectivization.mk K v₂ h₂ ≠ Projectivization.mk K v₃ h₃ →
      (3 : ℕ∞) ≤ (pg2Line K a).encard := by
    intro v₁ v₂ v₃ h₁ h₂ h₃ hd₁ hd₂ hd₃ hne₁₂ hne₁₃ hne₂₃
    let p₁ := Projectivization.mk K v₁ h₁
    let p₂ := Projectivization.mk K v₂ h₂
    let p₃ := Projectivization.mk K v₃ h₃
    have hsub : ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K))) ⊆ pg2Line K a := by
      rintro x (rfl | rfl | rfl)
      · exact (mk_mem_pg2Line_iff K h₁).mpr hd₁
      · exact (mk_mem_pg2Line_iff K h₂).mpr hd₂
      · exact (mk_mem_pg2Line_iff K h₃).mpr hd₃
    have hcard : ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K))).encard = 3 := by
      have hnot : p₁ ∉ ({p₂, p₃} : Set (ℙ K (Fin 3 → K))) := by
        rintro (h | h)
        · exact hne₁₂ h
        · exact hne₁₃ h
      rw [Set.encard_insert_of_notMem hnot, Set.encard_pair hne₂₃]
      norm_num
    exact hcard ▸ Set.encard_le_encard hsub
  by_cases ha2 : a 2 ≠ 0
  · let v₁ : Fin 3 → K := ![1, 0, -(a 0 / a 2)]
    let v₂ : Fin 3 → K := ![0, 1, -(a 1 / a 2)]
    let v₃ : Fin 3 → K := ![1, 1, -((a 0 + a 1) / a 2)]
    have h₁ : v₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have h₂ : v₂ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have h₃ : v₃ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    apply h3 v₁ v₂ v₃ h₁ h₂ h₃
    · simp only [dot3, v₁, vec3_0, vec3_1, vec3_2]; field_simp [ha2]; ring
    · simp only [dot3, v₂, vec3_0, vec3_1, vec3_2]; field_simp [ha2]; ring
    · simp only [dot3, v₃, vec3_0, vec3_1, vec3_2]; field_simp [ha2]; ring
    · intro heq
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₁ v₂ h₁ h₂).mp heq
      have := congrFun hc 0; simp [v₁, v₂] at this
    · intro heq
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₁ v₃ h₁ h₃).mp heq
      have h1' := congrFun hc 1; simp [v₁, v₃, Units.smul_def] at h1'
    · intro heq
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₂ v₃ h₂ h₃).mp heq
      have h0' := congrFun hc 0; simp [v₂, v₃, Units.smul_def] at h0'
  · push Not at ha2
    by_cases ha1 : a 1 ≠ 0
    · let v₁ : Fin 3 → K := ![1, -(a 0 / a 1), 0]
      let v₂ : Fin 3 → K := ![0, 0, 1]
      let v₃ : Fin 3 → K := ![1, -(a 0 / a 1), 1]
      have h₁ : v₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
      have h₂ : v₂ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
      have h₃ : v₃ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
      apply h3 v₁ v₂ v₃ h₁ h₂ h₃
      · simp only [dot3, v₁, ha2, vec3_0, vec3_1, vec3_2]; field_simp [ha1]; ring
      · simp only [dot3, v₂, ha2, vec3_0, vec3_1, vec3_2]; ring
      · simp only [dot3, v₃, ha2, vec3_0, vec3_1, vec3_2]; field_simp [ha1]; ring
      · intro heq
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₁ v₂ h₁ h₂).mp heq
        have := congrFun hc 0; simp [v₁, v₂] at this
      · intro heq
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₁ v₃ h₁ h₃).mp heq
        have := congrFun hc 2; simp [v₁, v₃, Units.smul_def] at this
      · intro heq
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₂ v₃ h₂ h₃).mp heq
        have := congrFun hc 0; simp [v₂, v₃, Units.smul_def] at this
    · push Not at ha1
      let v₁ : Fin 3 → K := ![0, 1, 0]
      let v₂ : Fin 3 → K := ![0, 0, 1]
      let v₃ : Fin 3 → K := ![0, 1, 1]
      have h₁ : v₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
      have h₂ : v₂ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
      have h₃ : v₃ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
      apply h3 v₁ v₂ v₃ h₁ h₂ h₃
      · simp [dot3, v₁, ha1, ha2]
      · simp [dot3, v₂, ha1, ha2]
      · simp [dot3, v₃, ha1, ha2]
      · intro heq
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₁ v₂ h₁ h₂).mp heq
        have := congrFun hc 1; simp [v₁, v₂] at this
      · intro heq
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₁ v₃ h₁ h₃).mp heq
        have := congrFun hc 2; simp [v₁, v₃, Units.smul_def] at this
      · intro heq
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K v₂ v₃ h₂ h₃).mp heq
        have := congrFun hc 1; simp [v₂, v₃, Units.smul_def] at this

/-- Standard frame point `[1:0:0]` in `PG(2, K)`. -/
def pg2E0 : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))

/-- Standard frame point `[0:1:0]` in `PG(2, K)`. -/
def pg2E1 : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1))

/-- Standard frame point `[0:0:1]` in `PG(2, K)`. -/
def pg2E2 : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2))

/-- Standard unit frame point `[1:1:1]` in `PG(2, K)`. -/
def pg2Unit : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 1, 1] (fun h ↦ one_ne_zero (congrFun h 0))

/-- Affine chart embedding `(x, y) ↦ [x : y : 1]` into `PG(2, K)`. -/
def pg2Aff (x y : K) : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![x, y, 1] (fun h ↦ one_ne_zero (congrFun h 2))

theorem pg2Aff_injective : Function.Injective (fun p : K × K ↦ pg2Aff K p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
  have h2 : (c : K) * 1 = 1 := congrFun hc 2
  have hc1 : (c : K) = 1 := by simpa using h2
  have h0 : (c : K) * x₂ = x₁ := congrFun hc 0
  have h1 : (c : K) * y₂ = y₁ := congrFun hc 1
  rw [hc1, one_mul] at h0 h1
  exact Prod.ext h0.symm h1.symm

theorem pg2Aff_eq_iff {x₁ y₁ x₂ y₂ : K} :
    pg2Aff K x₁ y₁ = pg2Aff K x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (pg2Aff_injective K (a₁ := (x₁, y₁)) (a₂ := (x₂, y₂)) h),
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- **Projective planes are `2`-hypergraphs** (`main.tex:237-239, 964-965`): `pg2Hypergraph K` is
a `2`-hypergraph for every field `K`. -/
theorem isPHypergraph_pg2Hypergraph : IsPHypergraph (pg2Hypergraph K) 2 where
  existsUnique_edge s hs := by
    obtain ⟨p, q, hpq, rfl⟩ := Set.encard_eq_two.mp hs
    obtain ⟨l, ⟨hl, hp, hq⟩, huniq⟩ := pg2_existsUnique_line K hpq
    refine ⟨l, ⟨hl, Set.pair_subset hp hq⟩, ?_⟩
    rintro l' ⟨hl', hsub⟩
    exact huniq l' ⟨hl', hsub (Set.mem_insert p _), hsub (Set.mem_insert_of_mem p rfl)⟩
  edge_card_ge l hl := by
    obtain ⟨a, -, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
    exact pg2Line_three_le_encard K
  exists_unbounded := by
    refine ⟨{pg2E0 K, pg2E1 K, pg2E2 K}, ?_, ?_⟩
    · have h01 : pg2E0 K ≠ pg2E1 K := fun h ↦ by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
        have := congrFun hc 0; simp at this
      have h02 : pg2E0 K ≠ pg2E2 K := fun h ↦ by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
        have := congrFun hc 0; simp at this
      have h12 : pg2E1 K ≠ pg2E2 K := fun h ↦ by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
        have := congrFun hc 1; simp at this
      rw [Set.encard_insert_of_notMem (by simp [h01, h02]), Set.encard_pair h12]
      norm_num
    · intro hbdd
      obtain ⟨l, hl, hsub⟩ := isBounded_iff.mp hbdd
      obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
      have h0 : a 0 = 0 := by
        simpa [dot3] using (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert _ _))
      have h1 : a 1 = 0 := by
        simpa [dot3] using
          (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      have h2 : a 2 = 0 := by
        simpa [dot3] using
          (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      exact ha (funext fun i ↦ by match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)

/-- `PG(2, K)` is effective. -/
theorem isEffective_pg2Hypergraph : IsEffective (pg2Hypergraph K) :=
  (isPHypergraph_pg2Hypergraph K).isEffective (by omega)

/-- `PG(2, K)` has `2`-definable edges. -/
theorem hasPDefinableEdges_pg2Hypergraph : HasPDefinableEdges (pg2Hypergraph K) 2 :=
  (isPHypergraph_pg2Hypergraph K).hasPDefinableEdges

/-- Two distinct lines of `PG(2, K)` intersect at a unique point. -/
theorem pg2_existsUnique_inter {a b : Fin 3 → K} (hab : cross3 a b ≠ 0) :
    ∃! p : ℙ K (Fin 3 → K), p ∈ pg2Line K a ∧ p ∈ pg2Line K b := by
  refine ⟨Projectivization.mk K (cross3 a b) hab,
    ⟨(mk_mem_pg2Line_iff K hab).mpr (by rw [dot3_comm]; exact dot3_cross3_left a b),
     (mk_mem_pg2Line_iff K hab).mpr (by rw [dot3_comm]; exact dot3_cross3_right a b)⟩, ?_⟩
  rintro p ⟨hpa, hpb⟩
  have h0 : cross3 (cross3 a b) p.rep = 0 := by
    funext i
    have ha' : a 0 * p.rep 0 + a 1 * p.rep 1 + a 2 * p.rep 2 = 0 := hpa
    have hb' : b 0 * p.rep 0 + b 1 * p.rep 1 + b 2 * p.rep 2 = 0 := hpb
    match i with
    | 0 =>
      simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]
      linear_combination b 0 * ha' - a 0 * hb'
    | 1 =>
      simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]
      linear_combination b 1 * ha' - a 1 * hb'
    | 2 =>
      simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply]
      linear_combination b 2 * ha' - a 2 * hb'
  obtain ⟨c, hc⟩ := (cross3_eq_zero_iff hab).mp h0
  have hc_ne : c ≠ 0 := fun hc0 ↦ p.rep_ne_zero (by simp [hc, hc0])
  rw [← Projectivization.mk_rep p]
  exact (Projectivization.mk_eq_mk_iff K p.rep (cross3 a b) p.rep_ne_zero hab).mpr
    ⟨Units.mk0 c hc_ne, hc.symm⟩

end ProjectivePlaneHypergraph

section PGammaL3

variable (K : Type u) [Field K]

/-- The general semilinear group `ΓL(3, K)` consisting of pairs `(σ, e)` where `σ : K ≃+* K` is a
field automorphism and `e` is a `σ`-semilinear automorphism of `Fin 3 → K`. -/
structure GammaL3 where
  /-- Field automorphism `σ ∈ Aut(K)`. -/
  ringEquiv : K ≃+* K
  /-- Underlying bijection of the `σ`-semilinear automorphism of `K³`. -/
  linearEquiv : (Fin 3 → K) ≃ (Fin 3 → K)
  /-- Additivity of the semilinear automorphism. -/
  map_add' : ∀ u v : Fin 3 → K, linearEquiv (u + v) = linearEquiv u + linearEquiv v
  /-- `σ`-semilinearity of the semilinear automorphism. -/
  map_smul' : ∀ (r : K) (v : Fin 3 → K), linearEquiv (r • v) = ringEquiv r • linearEquiv v

namespace GammaL3

variable {K}

/-- View `f ∈ ΓL(3, K)` as a Mathlib semilinear map `(Fin 3 → K) →ₛₗ[σ] (Fin 3 → K)`. -/
def toSemilinearMap (f : GammaL3 K) : (Fin 3 → K) →ₛₗ[f.ringEquiv.toRingHom] (Fin 3 → K) where
  toFun := f.linearEquiv
  map_add' := f.map_add'
  map_smul' := f.map_smul'

theorem map_zero_linear (f : GammaL3 K) : f.linearEquiv 0 = 0 := by
  have h := f.map_smul' 0 0
  simpa using h

theorem map_add_symm (f : GammaL3 K) (u v : Fin 3 → K) :
    f.linearEquiv.symm (u + v) = f.linearEquiv.symm u + f.linearEquiv.symm v := by
  apply f.linearEquiv.injective
  rw [f.map_add', Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem map_smul_symm (f : GammaL3 K) (r : K) (v : Fin 3 → K) :
    f.linearEquiv.symm (r • v) = f.ringEquiv.symm r • f.linearEquiv.symm v := by
  apply f.linearEquiv.injective
  rw [f.map_smul', Equiv.apply_symm_apply, Equiv.apply_symm_apply, RingEquiv.apply_symm_apply]

@[ext]
theorem ext {f g : GammaL3 K} (hσ : f.ringEquiv = g.ringEquiv)
    (hfun : ∀ v, f.linearEquiv v = g.linearEquiv v) : f = g := by
  cases f with
  | mk σ₁ e₁ ha₁ hs₁ =>
    cases g with
    | mk σ₂ e₂ ha₂ hs₂ =>
      have he : e₁ = e₂ := Equiv.ext hfun
      subst hσ; subst he; rfl

/-- Identity element of `ΓL(3, K)`. -/
def one : GammaL3 K where
  ringEquiv := RingEquiv.refl K
  linearEquiv := Equiv.refl (Fin 3 → K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Composition in `ΓL(3, K)`: `(f * g) v = f (g v)`. -/
def mul (f g : GammaL3 K) : GammaL3 K where
  ringEquiv := g.ringEquiv.trans f.ringEquiv
  linearEquiv := g.linearEquiv.trans f.linearEquiv
  map_add' u v := by
    change f.linearEquiv (g.linearEquiv (u + v)) =
      f.linearEquiv (g.linearEquiv u) + f.linearEquiv (g.linearEquiv v)
    rw [g.map_add', f.map_add']
  map_smul' r v := by
    change f.linearEquiv (g.linearEquiv (r • v)) =
      f.ringEquiv (g.ringEquiv r) • f.linearEquiv (g.linearEquiv v)
    rw [g.map_smul', f.map_smul']

/-- Inverse in `ΓL(3, K)`. -/
def inv (f : GammaL3 K) : GammaL3 K where
  ringEquiv := f.ringEquiv.symm
  linearEquiv := f.linearEquiv.symm
  map_add' := f.map_add_symm
  map_smul' := f.map_smul_symm

instance : Group (GammaL3 K) where
  mul := mul
  one := one
  inv := inv
  mul_assoc f g h := by
    apply GammaL3.ext
    · ext x; rfl
    · intro v; rfl
  one_mul f := by
    apply GammaL3.ext
    · ext x; rfl
    · intro v; rfl
  mul_one f := by
    apply GammaL3.ext
    · ext x; rfl
    · intro v; rfl
  inv_mul_cancel f := by
    apply GammaL3.ext
    · ext x; exact f.ringEquiv.symm_apply_apply x
    · intro v; exact f.linearEquiv.symm_apply_apply v

/-- Scalar dilation `c • id` as an element of `ΓL(3, K)`. -/
def scalar (c : Kˣ) : GammaL3 K where
  ringEquiv := RingEquiv.refl K
  linearEquiv :=
    { toFun := fun v ↦ (c : K) • v
      invFun := fun v ↦ ((c⁻¹ : Kˣ) : K) • v
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, Units.inv_mul, one_smul]
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, Units.mul_inv, one_smul] }
  map_add' u v := smul_add (c : K) u v
  map_smul' r v := by
    change (c : K) • (r • v) = r • ((c : K) • v)
    rw [smul_comm]

variable (K) in
/-- The normal subgroup of nonzero scalar dilations in `ΓL(3, K)`. -/
def scalarSubgroup : Subgroup (GammaL3 K) where
  carrier := {f | ∃ c : Kˣ, f = scalar c}
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨c₁ * c₂, GammaL3.ext (by ext x; rfl) (fun v ↦ ?_)⟩
    change (c₁ : K) • ((c₂ : K) • v) = ((c₁ * c₂ : Kˣ) : K) • v
    rw [smul_smul, Units.val_mul]
  one_mem' := ⟨1, GammaL3.ext (by ext x; rfl) (fun v ↦ by change v = (1 : K) • v; simp)⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨c⁻¹, GammaL3.ext (by ext x; rfl) (fun v ↦ ?_)⟩
    rfl

variable (K) in
instance scalarSubgroup_normal : (scalarSubgroup K).Normal where
  conj_mem := by
    rintro _ ⟨c, rfl⟩ g
    refine ⟨Units.mk0 (g.ringEquiv c) (by simp), GammaL3.ext ?_ ?_⟩
    · ext x
      change g.ringEquiv (g.ringEquiv.symm x) = x
      exact g.ringEquiv.apply_symm_apply x
    · intro v
      change g.linearEquiv ((c : K) • g.linearEquiv.symm v) = (g.ringEquiv c) • v
      rw [g.map_smul', Equiv.apply_symm_apply]

/-- Induced map on projective space `ℙ K (Fin 3 → K)`. -/
def toProjMap (f : GammaL3 K) : ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K) :=
  Projectivization.map f.toSemilinearMap f.linearEquiv.injective

theorem toProjMap_mk (f : GammaL3 K) (v : Fin 3 → K) (hv : v ≠ 0) :
    f.toProjMap (Projectivization.mk K v hv) =
      Projectivization.mk K (f.linearEquiv v)
        (fun h ↦ hv (f.linearEquiv.injective (h.trans f.map_zero_linear.symm))) := by
  rfl

theorem toProjMap_one (p : ℙ K (Fin 3 → K)) : (1 : GammaL3 K).toProjMap p = p := by
  refine Projectivization.ind (fun v hv ↦ ?_) p
  exact toProjMap_mk 1 v hv

theorem toProjMap_mul (f g : GammaL3 K) (p : ℙ K (Fin 3 → K)) :
    (f * g).toProjMap p = f.toProjMap (g.toProjMap p) := by
  refine Projectivization.ind (fun v hv ↦ ?_) p
  rw [toProjMap_mk, toProjMap_mk, toProjMap_mk]
  rfl

theorem toProjMap_injective (f : GammaL3 K) : Function.Injective f.toProjMap := by
  intro p q h
  have h1 : (f⁻¹ * f).toProjMap p = (f⁻¹ * f).toProjMap q := by
    rw [toProjMap_mul, toProjMap_mul, h]
  rwa [inv_mul_cancel, toProjMap_one, toProjMap_one] at h1

/-- Helper: every `f ∈ ΓL(3, K)` maps projective lines to projective lines. -/
private theorem map_pg2Line (f : GammaL3 K) {a : Fin 3 → K} (ha : a ≠ 0) :
    ∃ b : Fin 3 → K, b ≠ 0 ∧ f.toProjMap '' pg2Line K a = pg2Line K b := by
  have h3 := pg2Line_three_le_encard K (a := a)
  obtain ⟨t, ht_sub, ht_card⟩ :=
    Set.exists_subset_encard_eq (le_trans (by norm_num : (2 : ℕ∞) ≤ 3) h3)
  obtain ⟨p, q, hpq, rfl⟩ := Set.encard_eq_two.mp ht_card
  have hp : p ∈ pg2Line K a := ht_sub (Set.mem_insert p _)
  have hq : q ∈ pg2Line K a := ht_sub (Set.mem_insert_of_mem p rfl)
  let u := p.rep
  let v := q.rep
  have hu : u ≠ 0 := p.rep_ne_zero
  have hv : v ≠ 0 := q.rep_ne_zero
  have huv : cross3 u v ≠ 0 := by
    apply cross3_ne_zero_of_mk_ne hu hv
    rwa [Projectivization.mk_rep, Projectivization.mk_rep]
  have hfu : f.linearEquiv u ≠ 0 :=
    fun h ↦ hu (f.linearEquiv.injective (h.trans f.map_zero_linear.symm))
  have hfv : f.linearEquiv v ≠ 0 :=
    fun h ↦ hv (f.linearEquiv.injective (h.trans f.map_zero_linear.symm))
  have hfpq : Projectivization.mk K (f.linearEquiv u) hfu ≠
      Projectivization.mk K (f.linearEquiv v) hfv := by
    intro h
    apply hpq
    rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
    exact f.toProjMap_injective (by rw [toProjMap_mk, toProjMap_mk]; exact h)
  let b := cross3 (f.linearEquiv u) (f.linearEquiv v)
  have hb : b ≠ 0 := cross3_ne_zero_of_mk_ne hfu hfv hfpq
  have hline_eq : pg2Line K a = pg2Line K (cross3 u v) := by
    have h0 : cross3 a (cross3 u v) = 0 :=
      dot3_eq_zero_of_cross3_eq ha huv huv hp hq (dot3_cross3_left u v) (dot3_cross3_right u v)
    obtain ⟨c, hc⟩ := (cross3_eq_zero_iff ha).mp h0
    have hc_ne : c ≠ 0 := fun hc0 ↦ huv (by simp [hc, hc0])
    rw [hc, pg2Line_smul K hc_ne]
  have hspan_iff : ∀ (x y z : Fin 3 → K), cross3 x y ≠ 0 →
      (dot3 (cross3 x y) z = 0 ↔ ∃ r s : K, z = r • x + s • y) := by
    intro x y z hxy
    constructor
    · intro hdz
      have h0 : (cross3 x y) 0 * z 0 + (cross3 x y) 1 * z 1 + (cross3 x y) 2 * z 2 = 0 := hdz
      by_cases hc2 : (cross3 x y) 2 ≠ 0
      · have hdet : x 0 * y 1 - x 1 * y 0 ≠ 0 := hc2
        refine ⟨(z 0 * y 1 - z 1 * y 0) / (x 0 * y 1 - x 1 * y 0),
          (x 0 * z 1 - x 1 * z 0) / (x 0 * y 1 - x 1 * y 0), funext fun i ↦ ?_⟩
        apply mul_right_cancel₀ hdet
        match i with
        | 0 =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            mul_right_comm _ _ (x 0 * y 1 - x 1 * y 0), div_mul_cancel₀ _ hdet]; ring
        | 1 =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            mul_right_comm _ _ (x 0 * y 1 - x 1 * y 0), div_mul_cancel₀ _ hdet]; ring
        | 2 =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            mul_right_comm _ _ (x 0 * y 1 - x 1 * y 0), div_mul_cancel₀ _ hdet]
          simp only [cross3_0, cross3_1, cross3_2] at h0
          linear_combination h0
      · push Not at hc2
        by_cases hc1 : (cross3 x y) 1 ≠ 0
        · have hdet : x 2 * y 0 - x 0 * y 2 ≠ 0 := hc1
          refine ⟨(z 2 * y 0 - z 0 * y 2) / (x 2 * y 0 - x 0 * y 2),
            (x 2 * z 0 - x 0 * z 2) / (x 2 * y 0 - x 0 * y 2), funext fun i ↦ ?_⟩
          apply mul_right_cancel₀ hdet
          match i with
          | 0 =>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              mul_right_comm _ _ (x 2 * y 0 - x 0 * y 2), div_mul_cancel₀ _ hdet]; ring
          | 1 =>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              mul_right_comm _ _ (x 2 * y 0 - x 0 * y 2), div_mul_cancel₀ _ hdet]
            simp only [cross3_0, cross3_1, cross3_2] at h0
            linear_combination h0
          | 2 =>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              mul_right_comm _ _ (x 2 * y 0 - x 0 * y 2), div_mul_cancel₀ _ hdet]; ring
        · push Not at hc1
          have hc0 : (cross3 x y) 0 ≠ 0 := by
            intro hc0; apply hxy; funext i
            match i with | 0 => exact hc0 | 1 => exact hc1 | 2 => exact hc2
          have hdet : x 1 * y 2 - x 2 * y 1 ≠ 0 := hc0
          refine ⟨(z 1 * y 2 - z 2 * y 1) / (x 1 * y 2 - x 2 * y 1),
            (x 1 * z 2 - x 2 * z 1) / (x 1 * y 2 - x 2 * y 1), funext fun i ↦ ?_⟩
          apply mul_right_cancel₀ hdet
          match i with
          | 0 =>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              mul_right_comm _ _ (x 1 * y 2 - x 2 * y 1), div_mul_cancel₀ _ hdet]
            simp only [cross3_0, cross3_1, cross3_2] at h0
            linear_combination h0
          | 1 =>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              mul_right_comm _ _ (x 1 * y 2 - x 2 * y 1), div_mul_cancel₀ _ hdet]; ring
          | 2 =>
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              mul_right_comm _ _ (x 1 * y 2 - x 2 * y 1), div_mul_cancel₀ _ hdet]; ring
    · rintro ⟨r, s, rfl⟩
      rw [dot3_add_right, dot3_smul_right, dot3_smul_right,
        dot3_cross3_left, dot3_cross3_right]
      ring
  refine ⟨b, hb, ?_⟩
  rw [hline_eq]
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨r, s, hwr⟩ := (hspan_iff u v w.rep huv).mp hw
    have hfw : f.linearEquiv w.rep =
        f.ringEquiv r • f.linearEquiv u + f.ringEquiv s • f.linearEquiv v := by
      rw [hwr, f.map_add', f.map_smul', f.map_smul']
    have hfw_ne : f.linearEquiv w.rep ≠ 0 :=
      fun h ↦ w.rep_ne_zero (f.linearEquiv.injective (h.trans f.map_zero_linear.symm))
    have hmap : f.toProjMap w = Projectivization.mk K (f.linearEquiv w.rep) hfw_ne := by
      conv_lhs => rw [← Projectivization.mk_rep w]
      exact toProjMap_mk f w.rep w.rep_ne_zero
    rw [hmap, mk_mem_pg2Line_iff K hfw_ne]
    exact (hspan_iff (f.linearEquiv u) (f.linearEquiv v) (f.linearEquiv w.rep) hb).mpr
      ⟨f.ringEquiv r, f.ringEquiv s, hfw⟩
  · intro hz
    obtain ⟨r, s, hzr⟩ := (hspan_iff (f.linearEquiv u) (f.linearEquiv v) z.rep hb).mp hz
    let wv : Fin 3 → K := f.linearEquiv.symm z.rep
    have hwv_ne : wv ≠ 0 :=
      fun h ↦ z.rep_ne_zero (f.linearEquiv.symm.injective
        (h.trans (f⁻¹.map_zero_linear.symm)))
    have hwv_eq : wv = f.ringEquiv.symm r • u + f.ringEquiv.symm s • v := by
      apply f.linearEquiv.injective
      rw [Equiv.apply_symm_apply, f.map_add', f.map_smul', f.map_smul',
        RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hzr]
    refine ⟨Projectivization.mk K wv hwv_ne, ?_, ?_⟩
    · rw [mk_mem_pg2Line_iff K hwv_ne]
      exact (hspan_iff u v wv huv).mpr ⟨f.ringEquiv.symm r, f.ringEquiv.symm s, hwv_eq⟩
    · rw [toProjMap_mk]
      have h1 : f.linearEquiv wv = z.rep := f.linearEquiv.apply_symm_apply z.rep
      rw [← Projectivization.mk_rep z]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨1, by simpa using h1.symm⟩

variable (K) in
/-- Action of `ΓL(3, K)` on `PG(2, K)` as hypergraph automorphisms (collineations). -/
def toAutHom : GammaL3 K →* HypergraphAut (pg2Hypergraph K) where
  toFun f :=
    { toEquiv :=
        { toFun := f.toProjMap
          invFun := f⁻¹.toProjMap
          left_inv := fun p ↦ by rw [← toProjMap_mul, inv_mul_cancel, toProjMap_one]
          right_inv := fun p ↦ by rw [← toProjMap_mul, mul_inv_cancel, toProjMap_one] }
      map_edge_iff' := fun l ↦ by
        constructor
        · intro hl
          obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
          obtain ⟨b, hb, hmap⟩ := map_pg2Line f ha
          exact (mem_pg2Hypergraph_edgeSet_iff K).mpr ⟨b, hb, hmap⟩
        · intro hl
          obtain ⟨b, hb, hmap⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
          change f.toProjMap '' l = pg2Line K b at hmap
          obtain ⟨a, ha, hmap'⟩ := map_pg2Line f⁻¹ hb
          have hsym : f⁻¹.toProjMap '' (f.toProjMap '' l) = l := by
            ext p
            simp only [Set.mem_image, exists_exists_and_eq_and]
            constructor
            · rintro ⟨q, hql, hqp⟩
              have hqq : f⁻¹.toProjMap (f.toProjMap q) = q := by
                rw [← toProjMap_mul, inv_mul_cancel, toProjMap_one]
              exact (hqq.symm.trans hqp) ▸ hql
            · intro hpl
              exact ⟨p, hpl, by rw [← toProjMap_mul, inv_mul_cancel, toProjMap_one]⟩
          rw [← hsym, hmap, hmap']
          exact pg2Line_mem_edgeSet K ha }
  map_one' := by
    apply HypergraphIso.ext; intro p
    simp only [HypergraphAut.one_apply]
    exact toProjMap_one p
  map_mul' f g := by
    apply HypergraphIso.ext; intro p
    simp only [HypergraphAut.mul_apply]
    exact toProjMap_mul f g p

variable (K) in
theorem toAutHom_apply (f : GammaL3 K) (p : ℙ K (Fin 3 → K)) :
    toAutHom K f p = f.toProjMap p := by rfl

/-- Helper: constructing a linear automorphism in `ΓL(3, K)` sending the standard frame
`e₀, e₁, e₂, e₀ + e₁ + e₂` to any four projective points in general position. -/
private theorem exists_linear_frame_map (f : HypergraphAut (pg2Hypergraph K)) :
    ∃ T : GammaL3 K,
      (toAutHom K T) (pg2E0 K) = f (pg2E0 K) ∧
      (toAutHom K T) (pg2E1 K) = f (pg2E1 K) ∧
      (toAutHom K T) (pg2E2 K) = f (pg2E2 K) ∧
      (toAutHom K T) (pg2Unit K) = f (pg2Unit K) := by
  let v₀ := (f (pg2E0 K)).rep
  let v₁ := (f (pg2E1 K)).rep
  let v₂ := (f (pg2E2 K)).rep
  let w := (f (pg2Unit K)).rep
  have hnot_col : ∀ (p q r : ℙ K (Fin 3 → K)),
      ¬IsBounded (pg2Hypergraph K) {p, q, r} →
      det3 (f p).rep (f q).rep (f r).rep ≠ 0 := by
    intro p q r hunb hdet0
    apply hunb
    rw [← f.isBounded_image_iff]
    by_cases hcr : cross3 (f p).rep (f q).rep = 0
    · obtain ⟨l, hl, hsub⟩ :=
        isBounded_iff.mp ((isPHypergraph_pg2Hypergraph K).isBounded_of_encard_le
          (s := {f q, f r}) (by
            calc ({f q, f r} : Set _).encard ≤ ({f q} : Set _).encard + ({f r} : Set _).encard :=
                  Set.encard_union_le {f q} {f r}
              _ = 2 := by simp only [Set.encard_singleton]; norm_num))
      refine isBounded_iff.mpr ⟨l, hl, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with hx | hx | hx
      · rw [hx]
        obtain ⟨c, hc⟩ := (cross3_eq_zero_iff (f p).rep_ne_zero).mp hcr
        have hc_ne : c ≠ 0 := fun hc0 ↦ (f q).rep_ne_zero (by simp [hc, hc0])
        have hfpq : f p = f q := by
          rw [← Projectivization.mk_rep (f p), ← Projectivization.mk_rep (f q)]
          exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
            ⟨Units.mk0 c⁻¹ (inv_ne_zero hc_ne),
              by rw [Units.smul_def, hc, smul_smul, Units.val_mk0, inv_mul_cancel₀ hc_ne, one_smul]⟩
        rw [hfpq]
        exact hsub (Set.mem_insert _ _)
      · rw [hx]; exact hsub (Set.mem_insert _ _)
      · rw [hx]; exact hsub (Set.mem_insert_of_mem _ rfl)
    · refine isBounded_iff.mpr ⟨pg2Line K (cross3 (f p).rep (f q).rep),
        pg2Line_mem_edgeSet K hcr, ?_⟩
      rintro _ ⟨x, rfl | rfl | rfl, rfl⟩
      · exact dot3_cross3_left _ _
      · exact dot3_cross3_right _ _
      · exact hdet0
  have hdet_012 : det3 v₀ v₁ v₂ ≠ 0 := by
    apply hnot_col (pg2E0 K) (pg2E1 K) (pg2E2 K)
    intro hbdd
    obtain ⟨l, hl, hsub⟩ := isBounded_iff.mp hbdd
    obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
    have h0 : a 0 = 0 := by
      simpa [dot3] using (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert _ _))
    have h1 : a 1 = 0 := by
      simpa [dot3] using
        (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have h2 : a 2 = 0 := by
      simpa [dot3] using
        (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    exact ha (funext fun i ↦ by match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)
  have hdet_12u : det3 v₁ v₂ w ≠ 0 := by
    apply hnot_col (pg2E1 K) (pg2E2 K) (pg2Unit K)
    intro hbdd
    obtain ⟨l, hl, hsub⟩ := isBounded_iff.mp hbdd
    obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
    have h1 : a 1 = 0 := by
      simpa [dot3] using (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert _ _))
    have h2 : a 2 = 0 := by
      simpa [dot3] using
        (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hu : a 0 + a 1 + a 2 = 0 := by
      simpa [dot3] using
        (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have h0 : a 0 = 0 := by linear_combination hu - h1 - h2
    exact ha (funext fun i ↦ by match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)
  have hdet_02u : det3 v₀ v₂ w ≠ 0 := by
    apply hnot_col (pg2E0 K) (pg2E2 K) (pg2Unit K)
    intro hbdd
    obtain ⟨l, hl, hsub⟩ := isBounded_iff.mp hbdd
    obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
    have h0 : a 0 = 0 := by
      simpa [dot3] using (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert _ _))
    have h2 : a 2 = 0 := by
      simpa [dot3] using
        (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hu : a 0 + a 1 + a 2 = 0 := by
      simpa [dot3] using
        (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have h1 : a 1 = 0 := by linear_combination hu - h0 - h2
    exact ha (funext fun i ↦ by match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)
  have hdet_01u : det3 v₀ v₁ w ≠ 0 := by
    apply hnot_col (pg2E0 K) (pg2E1 K) (pg2Unit K)
    intro hbdd
    obtain ⟨l, hl, hsub⟩ := isBounded_iff.mp hbdd
    obtain ⟨a, ha, rfl⟩ := (mem_pg2Hypergraph_edgeSet_iff K).mp hl
    have h0 : a 0 = 0 := by
      simpa [dot3] using (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert _ _))
    have h1 : a 1 = 0 := by
      simpa [dot3] using
        (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hu : a 0 + a 1 + a 2 = 0 := by
      simpa [dot3] using
        (mk_mem_pg2Line_iff K _).mp (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have h2 : a 2 = 0 := by linear_combination hu - h0 - h1
    exact ha (funext fun i ↦ by match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)
  let d := det3 v₀ v₁ v₂
  let c₀ := det3 v₁ v₂ w / d
  let c₁ := -(det3 v₀ v₂ w) / d
  let c₂ := det3 v₀ v₁ w / d
  have hc₀ : c₀ ≠ 0 := div_ne_zero hdet_12u hdet_012
  have hc₁ : c₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdet_02u) hdet_012
  have hc₂ : c₂ ≠ 0 := div_ne_zero hdet_01u hdet_012
  have hw_eq : c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = w := cramer3 hdet_012
  let u₀ := c₀ • v₀
  let u₁ := c₁ • v₁
  let u₂ := c₂ • v₂
  have hdet_u : det3 u₀ u₁ u₂ ≠ 0 := by
    have hmul : det3 u₀ u₁ u₂ = c₀ * c₁ * c₂ * d := by
      simp only [u₀, u₁, u₂, d, det3, dot3, cross3_0, cross3_1, cross3_2,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀ hc₁) hc₂) hdet_012
  let fwd : (Fin 3 → K) → (Fin 3 → K) := fun x ↦ x 0 • u₀ + x 1 • u₁ + x 2 • u₂
  let invF : (Fin 3 → K) → (Fin 3 → K) := fun y ↦
    ![det3 u₁ u₂ y / det3 u₀ u₁ u₂,
      -(det3 u₀ u₂ y) / det3 u₀ u₁ u₂,
      det3 u₀ u₁ y / det3 u₀ u₁ u₂]
  have hleft : ∀ x, invF (fwd x) = x := by
    intro x
    funext i
    apply mul_right_cancel₀ hdet_u
    match i with
    | 0 =>
      simp only [invF, vec3_0, div_mul_cancel₀ _ hdet_u]
      simp only [fwd, det3, dot3, cross3_0, cross3_1, cross3_2,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    | 1 =>
      simp only [invF, vec3_1, div_mul_cancel₀ _ hdet_u]
      simp only [fwd, det3, dot3, cross3_0, cross3_1, cross3_2,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    | 2 =>
      simp only [invF, vec3_2, div_mul_cancel₀ _ hdet_u]
      simp only [fwd, det3, dot3, cross3_0, cross3_1, cross3_2,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hright : ∀ y, fwd (invF y) = y := fun y ↦ cramer3 hdet_u
  let T : GammaL3 K :=
    { ringEquiv := RingEquiv.refl K
      linearEquiv :=
        { toFun := fwd
          invFun := invF
          left_inv := hleft
          right_inv := hright }
      map_add' := fun x y ↦ by
        change fwd (x + y) = fwd x + fwd y
        funext i; simp only [fwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r x ↦ by
        change fwd (r • x) = r • fwd x
        funext i; simp only [fwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · change T.toProjMap (pg2E0 K) = f (pg2E0 K)
    rw [← Projectivization.mk_rep (f (pg2E0 K))]
    conv_lhs => rw [pg2E0]
    rw [toProjMap_mk]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 c₀ hc₀, ?_⟩
    funext i; change c₀ * v₀ i = fwd ![1, 0, 0] i
    simp [fwd, u₀]
  · change T.toProjMap (pg2E1 K) = f (pg2E1 K)
    rw [← Projectivization.mk_rep (f (pg2E1 K))]
    conv_lhs => rw [pg2E1]
    rw [toProjMap_mk]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 c₁ hc₁, ?_⟩
    funext i; change c₁ * v₁ i = fwd ![0, 1, 0] i
    simp [fwd, u₁]
  · change T.toProjMap (pg2E2 K) = f (pg2E2 K)
    rw [← Projectivization.mk_rep (f (pg2E2 K))]
    conv_lhs => rw [pg2E2]
    rw [toProjMap_mk]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 c₂ hc₂, ?_⟩
    funext i; change c₂ * v₂ i = fwd ![0, 0, 1] i
    simp [fwd, u₂]
  · change T.toProjMap (pg2Unit K) = f (pg2Unit K)
    rw [← Projectivization.mk_rep (f (pg2Unit K))]
    conv_lhs => rw [pg2Unit]
    rw [toProjMap_mk]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨1, ?_⟩
    have h1 : T.linearEquiv ![1, 1, 1] = w := by
      change (1 : K) • u₀ + (1 : K) • u₁ + (1 : K) • u₂ = w
      simpa [u₀, u₁, u₂] using hw_eq
    simpa using h1.symm

/-- Helper: coordinatewise field-automorphism element of `ΓL(3, K)`. -/
def ofRingEquiv (σ : K ≃+* K) : GammaL3 K where
  ringEquiv := σ
  linearEquiv :=
    { toFun := fun v i ↦ σ (v i)
      invFun := fun v i ↦ σ.symm (v i)
      left_inv := fun v ↦ funext fun i ↦ σ.symm_apply_apply (v i)
      right_inv := fun v ↦ funext fun i ↦ σ.apply_symm_apply (v i) }
  map_add' u v := funext fun i ↦ σ.map_add (u i) (v i)
  map_smul' r v := funext fun i ↦ σ.map_mul r (v i)

/-- Helper: a collineation fixing the standard projective frame `[1:0:0], [0:1:0], [0:0:1], [1:1:1]`
is induced by a coordinatewise field automorphism `σ ∈ Aut(K)`. -/
private theorem exists_ringEquiv_of_fix_frame (g : HypergraphAut (pg2Hypergraph K))
    (h0 : g (pg2E0 K) = pg2E0 K) (h1 : g (pg2E1 K) = pg2E1 K)
    (h2 : g (pg2E2 K) = pg2E2 K) (hu : g (pg2Unit K) = pg2Unit K) :
    ∃ σ : K ≃+* K, toAutHom K (ofRingEquiv σ) = g := by
  have hmap_line : ∀ {a b : Fin 3 → K} {p q : ℙ K (Fin 3 → K)},
      a ≠ 0 → b ≠ 0 → p ≠ q → p ∈ pg2Line K a → q ∈ pg2Line K a →
      g p ∈ pg2Line K b → g q ∈ pg2Line K b →
      g '' pg2Line K a = pg2Line K b := by
    intro a b p q ha hb hpq hp hq hgp hgq
    have hge : g '' pg2Line K a ∈ (pg2Hypergraph K).edgeSet :=
      (g.map_edge_iff (pg2Line K a)).mp (pg2Line_mem_edgeSet K ha)
    obtain ⟨l, ⟨-, -, -⟩, huniq⟩ := pg2_existsUnique_line K (g.toEquiv.injective.ne hpq)
    have h1' := huniq (g '' pg2Line K a)
      ⟨hge, Set.mem_image_of_mem g hp, Set.mem_image_of_mem g hq⟩
    have h2' := huniq (pg2Line K b) ⟨pg2Line_mem_edgeSet K hb, hgp, hgq⟩
    exact h1'.trans h2'.symm
  have ha_inf : (![0, 0, 1] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
  have ha_x : (![0, 1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have ha_y : (![1, 0, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have ha_d : (![1, -1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hne01 : pg2E0 K ≠ pg2E1 K := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
    have := congrFun hc 0; simp at this
  have hne02 : pg2E0 K ≠ pg2E2 K := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
    have := congrFun hc 0; simp at this
  have hne12 : pg2E1 K ≠ pg2E2 K := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
    have := congrFun hc 1; simp at this
  have hne2u : pg2E2 K ≠ pg2Unit K := fun h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
    have := congrFun hc 0; simp [Units.smul_def] at this
  have hL_inf : g '' pg2Line K ![0, 0, 1] = pg2Line K ![0, 0, 1] :=
    hmap_line ha_inf ha_inf hne01
      ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      (by rw [h0]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      (by rw [h1]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
  have hL_x : g '' pg2Line K ![0, 1, 0] = pg2Line K ![0, 1, 0] :=
    hmap_line ha_x ha_x hne02
      ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      (by rw [h0]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      (by rw [h2]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
  have hL_y : g '' pg2Line K ![1, 0, 0] = pg2Line K ![1, 0, 0] :=
    hmap_line ha_y ha_y hne12
      ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      (by rw [h1]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      (by rw [h2]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
  have hL_d : g '' pg2Line K ![1, -1, 0] = pg2Line K ![1, -1, 0] :=
    hmap_line ha_d ha_d hne2u
      ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      (by rw [h2]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
      (by rw [hu]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
  let dInf : ℙ K (Fin 3 → K) :=
    Projectivization.mk K ![1, 1, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  have hdInf_fix : g dInf = dInf := by
    have hcr : cross3 (![0, 0, 1] : Fin 3 → K) ![1, -1, 0] ≠ 0 := by
      intro h; have := congrFun h 0; simp [cross3_0] at this
    obtain ⟨p, -, huniq⟩ := pg2_existsUnique_inter K hcr
    have hd_inf : dInf ∈ pg2Line K ![0, 0, 1] := (mk_mem_pg2Line_iff K _).mpr (by simp [dot3])
    have hd_diag : dInf ∈ pg2Line K ![1, -1, 0] := (mk_mem_pg2Line_iff K _).mpr (by simp [dot3])
    have hgd_inf : g dInf ∈ pg2Line K ![0, 0, 1] := hL_inf ▸ Set.mem_image_of_mem g hd_inf
    have hgd_diag : g dInf ∈ pg2Line K ![1, -1, 0] := hL_d ▸ Set.mem_image_of_mem g hd_diag
    exact (huniq (g dInf) ⟨hgd_inf, hgd_diag⟩).trans (huniq dInf ⟨hd_inf, hd_diag⟩).symm
  have hnot_inf : ∀ x y : K, pg2Aff K x y ∉ pg2Line K ![0, 0, 1] := by
    intro x y h
    have := (mk_mem_pg2Line_iff K _).mp h
    simp [dot3] at this
  have haff_form : ∀ p : ℙ K (Fin 3 → K), p ∉ pg2Line K ![0, 0, 1] →
      ∃ x y : K, p = pg2Aff K x y := by
    intro p hp
    have hz : p.rep 2 ≠ 0 := by
      intro h0'; apply hp; change dot3 ![0, 0, 1] p.rep = 0; simp [dot3, h0']
    refine ⟨p.rep 0 / p.rep 2, p.rep 1 / p.rep 2, ?_⟩
    rw [← Projectivization.mk_rep p, pg2Aff]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (p.rep 2) hz, ?_⟩
    funext i
    match i with
    | 0 => simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hz]
    | 1 => simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hz]
    | 2 => simp [Pi.smul_apply, smul_eq_mul]
  have hg_not_inf : ∀ x y : K, g (pg2Aff K x y) ∉ pg2Line K ![0, 0, 1] := by
    intro x y hmem
    rw [← hL_inf] at hmem
    obtain ⟨q, hq, hqg⟩ := hmem
    exact hnot_inf x y (g.toEquiv.injective hqg ▸ hq)
  have hx_axis : ∀ x : K, ∃ x' : K, g (pg2Aff K x 0) = pg2Aff K x' 0 := by
    intro x
    obtain ⟨x', y', hxy⟩ := haff_form (g (pg2Aff K x 0)) (hg_not_inf x 0)
    have hmem : g (pg2Aff K x 0) ∈ pg2Line K ![0, 1, 0] :=
      hL_x ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    rw [hxy, pg2Aff, mk_mem_pg2Line_iff K] at hmem
    have hy0 : y' = 0 := by simpa [dot3] using hmem
    exact ⟨x', hy0 ▸ hxy⟩
  have hy_axis : ∀ y : K, ∃ y' : K, g (pg2Aff K 0 y) = pg2Aff K 0 y' := by
    intro y
    obtain ⟨x', y', hxy⟩ := haff_form (g (pg2Aff K 0 y)) (hg_not_inf 0 y)
    have hmem : g (pg2Aff K 0 y) ∈ pg2Line K ![1, 0, 0] :=
      hL_y ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    rw [hxy, pg2Aff, mk_mem_pg2Line_iff K] at hmem
    have hx0 : x' = 0 := by simpa [dot3] using hmem
    exact ⟨y', hx0 ▸ hxy⟩
  let σf : K → K := fun x ↦ Classical.choose (hx_axis x)
  let τf : K → K := fun y ↦ Classical.choose (hy_axis y)
  have hσ_spec : ∀ x : K, g (pg2Aff K x 0) = pg2Aff K (σf x) 0 :=
    fun x ↦ Classical.choose_spec (hx_axis x)
  have hτ_spec : ∀ y : K, g (pg2Aff K 0 y) = pg2Aff K 0 (τf y) :=
    fun y ↦ Classical.choose_spec (hy_axis y)
  have hg_aff : ∀ x y : K, g (pg2Aff K x y) = pg2Aff K (σf x) (τf y) := by
    intro x y
    have hav : (![1, 0, -x] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hav' : (![1, 0, -(σf x)] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hne_v : pg2Aff K x 0 ≠ pg2E1 K := fun h ↦
      hnot_inf x 0 (h ▸ (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hV : g '' pg2Line K ![1, 0, -x] = pg2Line K ![1, 0, -(σf x)] :=
      hmap_line hav hav' hne_v
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [hσ_spec x]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [h1]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hah : (![0, 1, -y] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have hah' : (![0, 1, -(τf y)] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have hne_h : pg2Aff K 0 y ≠ pg2E0 K := fun h ↦
      hnot_inf 0 y (h ▸ (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hH : g '' pg2Line K ![0, 1, -y] = pg2Line K ![0, 1, -(τf y)] :=
      hmap_line hah hah' hne_h
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [hτ_spec y]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [h0]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    obtain ⟨x', y', hxy'⟩ := haff_form (g (pg2Aff K x y)) (hg_not_inf x y)
    have hmemV : g (pg2Aff K x y) ∈ pg2Line K ![1, 0, -(σf x)] :=
      hV ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hmemH : g (pg2Aff K x y) ∈ pg2Line K ![0, 1, -(τf y)] :=
      hH ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    rw [hxy', pg2Aff, mk_mem_pg2Line_iff K] at hmemV hmemH
    have hx' : x' = σf x := by
      have : x' + -(σf x) = 0 := by simpa [dot3] using hmemV
      linear_combination this
    have hy' : y' = τf y := by
      have : y' + -(τf y) = 0 := by simpa [dot3] using hmemH
      linear_combination this
    rw [hxy', hx', hy']
  have hτ_eq_σ : ∀ x : K, τf x = σf x := by
    intro x
    have hmem : g (pg2Aff K x x) ∈ pg2Line K ![1, -1, 0] :=
      hL_d ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    rw [hg_aff x x, pg2Aff, mk_mem_pg2Line_iff K] at hmem
    have : σf x + -τf x = 0 := by simpa [dot3] using hmem
    linear_combination -this
  have hg_aff' : ∀ x y : K, g (pg2Aff K x y) = pg2Aff K (σf x) (σf y) := fun x y ↦ by
    rw [hg_aff, hτ_eq_σ]
  have hσ0 : σf 0 = 0 := by
    have h := hg_aff' 0 0
    have hp2 : pg2Aff K 0 0 = pg2E2 K := rfl
    rw [hp2, h2, ← hp2] at h
    exact ((pg2Aff_eq_iff K).mp h.symm).1
  have hσ1 : σf 1 = 1 := by
    have h := hg_aff' 1 1
    have hpu : pg2Aff K 1 1 = pg2Unit K := rfl
    rw [hpu, hu, ← hpu] at h
    exact ((pg2Aff_eq_iff K).mp h.symm).1
  have hσ_add : ∀ a b : K, σf (a + b) = σf a + σf b := by
    intro a b
    have ha1 : (![1, -1, b] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have ha2 : (![1, -1, σf b] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hne : pg2Aff K 0 b ≠ dInf := fun h ↦
      hnot_inf 0 b (h ▸ (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hL : g '' pg2Line K ![1, -1, b] = pg2Line K ![1, -1, σf b] :=
      hmap_line ha1 ha2 hne
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [hg_aff', hσ0]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [hdInf_fix]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hmem : g (pg2Aff K a (a + b)) ∈ pg2Line K ![1, -1, σf b] :=
      hL ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    rw [hg_aff', pg2Aff, mk_mem_pg2Line_iff K] at hmem
    have : σf a + -σf (a + b) + σf b = 0 := by simpa [dot3] using hmem
    linear_combination -this
  have hσ_mul : ∀ a b : K, σf (a * b) = σf a * σf b := by
    intro a b
    have ha1 : (![b, -1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ neg_ne_zero.mpr one_ne_zero (congrFun h 1)
    have ha2 : (![σf b, -1, 0] : Fin 3 → K) ≠ 0 :=
      fun h ↦ neg_ne_zero.mpr one_ne_zero (congrFun h 1)
    have hne : pg2Aff K 0 0 ≠ pg2Aff K 1 b := fun h ↦
      zero_ne_one ((pg2Aff_eq_iff K).mp h).1
    have hL : g '' pg2Line K ![b, -1, 0] = pg2Line K ![σf b, -1, 0] :=
      hmap_line ha1 ha2 hne
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [hg_aff', hσ0]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [hg_aff', hσ1]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hmem : g (pg2Aff K a (a * b)) ∈ pg2Line K ![σf b, -1, 0] :=
      hL ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]; ring))
    rw [hg_aff', pg2Aff, mk_mem_pg2Line_iff K] at hmem
    have : σf b * σf a + -σf (a * b) = 0 := by simpa [dot3] using hmem
    linear_combination -this
  have hσ_inj : Function.Injective σf := by
    intro a b hab
    have h := hσ_spec a
    rw [hab, ← hσ_spec b] at h
    exact ((pg2Aff_eq_iff K).mp (g.toEquiv.injective h)).1
  have hσ_surj : Function.Surjective σf := by
    intro y
    let q := g.symm (pg2Aff K y 0)
    have hq_not_inf : q ∉ pg2Line K ![0, 0, 1] := by
      intro hmem
      have : g q ∈ pg2Line K ![0, 0, 1] := hL_inf ▸ Set.mem_image_of_mem g hmem
      rw [HypergraphIso.apply_symm_apply] at this
      exact hnot_inf y 0 this
    obtain ⟨x, y', hxy'⟩ := haff_form q hq_not_inf
    have hgy : g q = pg2Aff K y 0 := g.apply_symm_apply _
    rw [hxy', hg_aff'] at hgy
    exact ⟨x, ((pg2Aff_eq_iff K).mp hgy).1⟩
  let σ : K ≃+* K :=
    RingEquiv.ofBijective
      ({ toFun := σf
         map_one' := hσ1
         map_mul' := hσ_mul
         map_zero' := hσ0
         map_add' := hσ_add } : K →+* K)
      ⟨hσ_inj, hσ_surj⟩
  have hg_inf : ∀ m : K,
      g (Projectivization.mk K ![1, m, 0] (fun h ↦ one_ne_zero (congrFun h 0))) =
        Projectivization.mk K ![1, σ m, 0] (fun h ↦ one_ne_zero (congrFun h 0)) := by
    intro m
    have ha1 : (![m, -1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ neg_ne_zero.mpr one_ne_zero (congrFun h 1)
    have ha2 : (![σ m, -1, 0] : Fin 3 → K) ≠ 0 :=
      fun h ↦ neg_ne_zero.mpr one_ne_zero (congrFun h 1)
    have hne : pg2Aff K 0 0 ≠ pg2Aff K 1 m := fun h ↦
      zero_ne_one ((pg2Aff_eq_iff K).mp h).1
    have hL : g '' pg2Line K ![m, -1, 0] = pg2Line K ![σ m, -1, 0] :=
      hmap_line ha1 ha2 hne
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by rw [hg_aff', hσ0]; exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
        (by
          rw [hg_aff', hσ1]
          have hσm : σ m = σf m := rfl
          rw [hσm]
          exact (mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hcr : cross3 (![0, 0, 1] : Fin 3 → K) ![σ m, -1, 0] ≠ 0 := by
      intro h; have := congrFun h 0; simp [cross3_0] at this
    obtain ⟨p, -, huniq⟩ := pg2_existsUnique_inter K hcr
    let q := Projectivization.mk K ![1, m, 0] (fun h ↦ one_ne_zero (congrFun h 0))
    let q' := Projectivization.mk K ![1, σ m, 0] (fun h ↦ one_ne_zero (congrFun h 0))
    have hgq_inf : g q ∈ pg2Line K ![0, 0, 1] :=
      hL_inf ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hgq_L : g q ∈ pg2Line K ![σ m, -1, 0] :=
      hL ▸ Set.mem_image_of_mem g ((mk_mem_pg2Line_iff K _).mpr (by simp [dot3]))
    have hq'_inf : q' ∈ pg2Line K ![0, 0, 1] := (mk_mem_pg2Line_iff K _).mpr (by simp [dot3])
    have hq'_L : q' ∈ pg2Line K ![σ m, -1, 0] := (mk_mem_pg2Line_iff K _).mpr (by simp [dot3])
    exact (huniq (g q) ⟨hgq_inf, hgq_L⟩).trans (huniq q' ⟨hq'_inf, hq'_L⟩).symm
  refine ⟨σ, ?_⟩
  apply HypergraphIso.ext
  intro p
  refine Projectivization.ind (fun v hv ↦ ?_) p
  change (ofRingEquiv σ).toProjMap (Projectivization.mk K v hv) = g (Projectivization.mk K v hv)
  rw [toProjMap_mk]
  by_cases hv2 : v 2 ≠ 0
  · have hv_eq : Projectivization.mk K v hv = pg2Aff K (v 0 / v 2) (v 1 / v 2) := by
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (v 2) hv2, ?_⟩
      funext i
      match i with
      | 0 => simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hv2]
      | 1 => simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hv2]
      | 2 => simp [Pi.smul_apply, smul_eq_mul]
    rw [hv_eq, hg_aff']
    have hσv2 : σ (v 2) ≠ 0 := by simp [hv2]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (σ (v 2)) hσv2, ?_⟩
    funext i
    have hσeq : ∀ x : K, σf x = σ x := fun _ ↦ rfl
    match i with
    | 0 =>
      change σ (v 2) * σf (v 0 / v 2) = σ (v 0)
      rw [hσeq, map_div₀, mul_div_cancel₀ _ hσv2]
    | 1 =>
      change σ (v 2) * σf (v 1 / v 2) = σ (v 1)
      rw [hσeq, map_div₀, mul_div_cancel₀ _ hσv2]
    | 2 =>
      change σ (v 2) * 1 = σ (v 2)
      rw [mul_one]
  · push Not at hv2
    by_cases hv0 : v 0 ≠ 0
    · have hv_eq : Projectivization.mk K v hv =
          Projectivization.mk K ![1, v 1 / v 0, 0] (fun h ↦ one_ne_zero (congrFun h 0)) := by
        refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (v 0) hv0, ?_⟩
        funext i
        match i with
        | 0 => simp [Pi.smul_apply, smul_eq_mul]
        | 1 => simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hv0]
        | 2 => simp [Pi.smul_apply, hv2]
      rw [hv_eq, hg_inf]
      have hσv0 : σ (v 0) ≠ 0 := by simp [hv0]
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (σ (v 0)) hσv0, ?_⟩
      funext i
      match i with
      | 0 => change σ (v 0) * 1 = σ (v 0); rw [mul_one]
      | 1 => change σ (v 0) * σ (v 1 / v 0) = σ (v 1); rw [map_div₀, mul_div_cancel₀ _ hσv0]
      | 2 => change σ (v 0) * 0 = σ (v 2); rw [mul_zero, hv2, map_zero]
    · push Not at hv0
      have hv1 : v 1 ≠ 0 := by
        intro hv1; apply hv; funext i
        match i with | 0 => exact hv0 | 1 => exact hv1 | 2 => exact hv2
      have hv_eq : Projectivization.mk K v hv = pg2E1 K := by
        refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨Units.mk0 (v 1) hv1, ?_⟩
        funext i
        match i with
        | 0 => simp [hv0]
        | 1 => simp
        | 2 => simp [hv2]
      rw [hv_eq, h1, pg2E1]
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
        ⟨Units.mk0 (σ (v 1)) (by simp [hv1]), ?_⟩
      funext i
      match i with
      | 0 => change σ (v 1) * 0 = σ (v 0); rw [mul_zero, hv0, map_zero]
      | 1 => change σ (v 1) * 1 = σ (v 1); rw [mul_one]
      | 2 => change σ (v 1) * 0 = σ (v 2); rw [mul_zero, hv2, map_zero]

variable (K) in
/-- `toAutHom K : ΓL(3, K) →* Aut(PG(2, K))` is surjective. -/
theorem toAutHom_surjective :
    Function.Surjective (toAutHom K) := by
  intro f
  obtain ⟨T, h0, h1, h2, hu⟩ := exists_linear_frame_map f
  let g : HypergraphAut (pg2Hypergraph K) := (toAutHom K T)⁻¹ * f
  have hg0 : g (pg2E0 K) = pg2E0 K := by
    simp only [g, HypergraphAut.mul_apply, HypergraphAut.inv_apply, ← h0]
    exact Equiv.symm_apply_apply _ _
  have hg1 : g (pg2E1 K) = pg2E1 K := by
    simp only [g, HypergraphAut.mul_apply, HypergraphAut.inv_apply, ← h1]
    exact Equiv.symm_apply_apply _ _
  have hg2 : g (pg2E2 K) = pg2E2 K := by
    simp only [g, HypergraphAut.mul_apply, HypergraphAut.inv_apply, ← h2]
    exact Equiv.symm_apply_apply _ _
  have hgu : g (pg2Unit K) = pg2Unit K := by
    simp only [g, HypergraphAut.mul_apply, HypergraphAut.inv_apply, ← hu]
    exact Equiv.symm_apply_apply _ _
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_of_fix_frame g hg0 hg1 hg2 hgu
  refine ⟨T * ofRingEquiv σ, ?_⟩
  rw [map_mul, hσ]
  simp [g]

variable (K) in
/-- The kernel of `toAutHom K : ΓL(3, K) →* Aut(PG(2, K))` is precisely `scalarSubgroup K`. -/
theorem ker_toAutHom :
    (toAutHom K).ker = scalarSubgroup K := by
  ext f
  simp only [MonoidHom.mem_ker]
  constructor
  · intro hf
    have hpt : ∀ (v : Fin 3 → K) (hv : v ≠ 0), ∃ c : Kˣ, (c : K) • v = f.linearEquiv v := by
      intro v hv
      have h := congrFun (congrArg DFunLike.coe hf) (Projectivization.mk K v hv)
      rw [HypergraphAut.one_apply] at h
      change f.toProjMap (Projectivization.mk K v hv) = Projectivization.mk K v hv at h
      rw [toProjMap_mk] at h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
      exact ⟨c, hc⟩
    have he0 : (![1, 0, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have he1 : (![0, 1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have he2 : (![0, 0, 1] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
    have heu : (![1, 1, 1] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    obtain ⟨c₀, hc₀⟩ := hpt ![1, 0, 0] he0
    obtain ⟨c₁, hc₁⟩ := hpt ![0, 1, 0] he1
    obtain ⟨c₂, hc₂⟩ := hpt ![0, 0, 1] he2
    obtain ⟨cu, hcu⟩ := hpt ![1, 1, 1] heu
    have hsum : (![1, 1, 1] : Fin 3 → K) = ![1, 0, 0] + ![0, 1, 0] + ![0, 0, 1] := by
      funext i; match i with | 0 => simp | 1 => simp | 2 => simp
    have hadd : (cu : K) • (![1, 1, 1] : Fin 3 → K) =
        (c₀ : K) • ![1, 0, 0] + (c₁ : K) • ![0, 1, 0] + (c₂ : K) • ![0, 0, 1] := by
      rw [hcu, hsum, f.map_add', f.map_add', ← hc₀, ← hc₁, ← hc₂]
    have hc0_eq : (c₀ : K) = cu := by have := congrFun hadd 0; simpa using this.symm
    have hc1_eq : (c₁ : K) = cu := by have := congrFun hadd 1; simpa using this.symm
    have hc2_eq : (c₂ : K) = cu := by have := congrFun hadd 2; simpa using this.symm
    have hσ_id : f.ringEquiv = RingEquiv.refl K := by
      ext a
      have ha : (![a, 1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
      obtain ⟨d, hd⟩ := hpt ![a, 1, 0] ha
      have hdecomp : (![a, 1, 0] : Fin 3 → K) = a • ![1, 0, 0] + ![0, 1, 0] := by
        funext i; match i with | 0 => simp | 1 => simp | 2 => simp
      have hcalc : (d : K) • (![a, 1, 0] : Fin 3 → K) =
          f.ringEquiv a • ((c₀ : K) • ![1, 0, 0]) + (c₁ : K) • ![0, 1, 0] := by
        rw [hd, hdecomp, f.map_add', f.map_smul', ← hc₀, ← hc₁]
      have h1' : (d : K) = c₁ := by have := congrFun hcalc 1; simpa using this
      have h0' : (d : K) * a = f.ringEquiv a * (c₀ : K) := by
        have := congrFun hcalc 0; simpa using this
      rw [h1', hc1_eq, hc0_eq] at h0'
      exact mul_right_cancel₀ cu.ne_zero
        (by rw [RingEquiv.refl_apply, mul_comm a]; exact h0'.symm)
    refine ⟨cu, GammaL3.ext hσ_id fun v ↦ ?_⟩
    have hv_decomp : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      funext i; match i with | 0 => simp | 1 => simp | 2 => simp
    conv_lhs => rw [hv_decomp]
    rw [f.map_add', f.map_add', f.map_smul', f.map_smul', f.map_smul', ← hc₀, ← hc₁, ← hc₂]
    have hσv : ∀ x : K, f.ringEquiv x = x := fun x ↦ congrFun (congrArg DFunLike.coe hσ_id) x
    funext i
    match i with
    | 0 => simp [scalar, hσv, hc0_eq, mul_comm]
    | 1 => simp [scalar, hσv, hc1_eq, mul_comm]
    | 2 => simp [scalar, hσv, hc2_eq, mul_comm]
  · rintro ⟨c, rfl⟩
    apply HypergraphIso.ext
    intro p
    refine Projectivization.ind (fun v hv ↦ ?_) p
    simp only [HypergraphAut.one_apply]
    change (scalar c).toProjMap (Projectivization.mk K v hv) = Projectivization.mk K v hv
    rw [toProjMap_mk]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨c, rfl⟩

end GammaL3

/-- The projective semilinear group `PΓL(3, K) = ΓL(3, K) ⧸ scalarSubgroup K`
(`main.tex:944-945`). -/
abbrev PGammaL3 :=
  GammaL3 K ⧸ GammaL3.scalarSubgroup K

/-- **Fundamental Theorem of Projective Geometry for planes (`main.tex:944-945, 970-971`)**:
the projective semilinear group `PΓL(3, K)` is canonically isomorphic to the full collineation
group `Aut(PG(2, K))` of `PG(2, K)` viewed as a `2`-hypergraph, for every field `K`. -/
noncomputable def pgammaL3EquivAut :
    PGammaL3 K ≃* HypergraphAut (pg2Hypergraph K) :=
  (QuotientGroup.quotientMulEquivOfEq (GammaL3.ker_toAutHom K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (GammaL3.toAutHom K) (GammaL3.toAutHom_surjective K))

end PGammaL3

section ProjectivePlaneAutomata

variable {K : Type u} [Field K] {Y : Type v}

/-- **Sound concluding statement of Proposition 4.2 (`\label{prop1proj1planes}`,
`main.tex:959-960, 973-975`)**: for any field `K` and any effective `2`-definable output
hypergraph `H_Y` on a nonempty type `Y`, a map `f : ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K)` arises as
the state component of an epimorphism `Atm(PG(2, K), H_Y) → Atm(PG(2, K), H_Y)` if and only if
`f` is a collineation of `PG(2, K)` (hence belongs to `Aut(PG(2, K)) ≃* PΓL(3, K)`). -/
theorem stateAut_of_self_epi_pg2_iff [Nonempty Y] {H_Y : Hypergraph Y}
    (hY_eff : IsEffective H_Y) (hY_p : HasPDefinableEdges H_Y 2)
    (f : ℙ K (Fin 3 → K) → ℙ K (Fin 3 → K)) :
    (∃ γ : AutomatonHom (pg2Hypergraph K) H_Y (pg2Hypergraph K) H_Y,
      γ.IsEpi ∧ ⇑γ.stateMap = f) ↔
    (∃ φ : HypergraphAut (pg2Hypergraph K), ⇑φ = f) := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hγ' := AutomatonHom.isEpi_iff.mp hγ
    have hV : HasUnboundedImageSet (pg2Hypergraph K) (pg2Hypergraph K) 2 γ.stateMap :=
      hasUnboundedImageSet_of_isPHypergraph (isPHypergraph_pg2Hypergraph K)
        (isPHypergraph_pg2Hypergraph K) hγ'.1
    obtain ⟨f_iso, hf_eq, -, -, -⟩ :=
      automaton_epi_implies_iso_and_weakEpi
        (isEffective_pg2Hypergraph K) (hasPDefinableEdges_pg2Hypergraph K) hY_eff
        (isEffective_pg2Hypergraph K) (hasPDefinableEdges_pg2Hypergraph K) hY_eff hY_p γ hγ hV
    refine ⟨f_iso, funext fun x ↦ ?_⟩
    simpa only [HypergraphIso.toHom_apply] using congrFun (congrArg DFunLike.coe hf_eq) x
  · rintro ⟨φ, rfl⟩
    refine ⟨inducedAutomatonHom φ (HypergraphHom.id H_Y), ?_, ?_⟩
    · exact (inducedAutomatonHom_isEpi_of_section φ (HypergraphHom.id H_Y)
        (HypergraphHom.id H_Y) (HypergraphHom.comp_id _)).2
    · funext x
      simp only [inducedAutomatonHom_stateMap, HypergraphIso.toHom_apply]

end ProjectivePlaneAutomata

end Papers.arxiv_2606_19394
