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
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ENat.Basic
public import Papers.arxiv_2606_19394.MainResults

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Affine Plane `AG(2, K)`, Its Collineation Group `AΓL(2, K)`, and Sound Plane Corollaries

This module formalizes the affine plane `AG(2, K)` over a field `K` as a hypergraph on
`Fin 2 → K`, proves that `AG(2, K)` is a `2`-hypergraph whenever `2 < ENat.card K` (i.e. more
than four points, `main.tex:237-239, 980, 988`), defines the affine semilinear group `AΓL(2, K)`,
proves the Fundamental Theorem of Affine Geometry `AΓL(2, K) ≃* Aut(AG(2, K))`, and records the
sound forward direction of Corollary 3.4 together with the affine
state-component automorphism group theorem.

## Main definitions

- `ag2Line`, `ag2Hypergraph`: affine lines and the affine plane hypergraph `AG(2, K)`
  (`main.tex:237-239, 945-947`).
- `AGammaL2`: the affine semilinear group `AΓL(2, K)` (`main.tex:947, 983`).

## Main results

- `isPHypergraph_ag2Hypergraph`: `AG(2, K)` is a `2`-hypergraph whenever `2 < ENat.card K`
  (`main.tex:238-239, 988`).
- `agammaL2EquivAut`: Fundamental Theorem of Affine Geometry for planes,
  `AΓL(2, K) ≃* HypergraphAut (ag2Hypergraph K)` (`main.tex:947, 989-990`).
- `cor01planes_sound_forward`: sound forward direction of Corollary 3.4 (`\label{cor01planes}`,
  `main.tex:855-868`) for arbitrary `2`-hypergraphs.
- `stateAut_of_self_epi_ag2_iff`: state-component automorphisms of `Atm(AG(2, K), H_Y)` induced
  by self-epimorphisms are precisely `Aut(AG(2, K)) ≃* AΓL(2, K)`.
-/

public section

namespace Papers.arxiv_2606_19394

open Set

universe u v u₁ v₁

section AffinePlaneHypergraph

variable {K : Type u} [Field K]

/-- 2×2 determinant `u 0 * v 1 - u 1 * v 0` for vectors in `Fin 2 → K`. -/
def det2 (u v : Fin 2 → K) : K :=
  u 0 * v 1 - u 1 * v 0

/-- The affine line through `p₀` with direction `v` in `Fin 2 → K`. -/
def ag2Line (p₀ v : Fin 2 → K) : Set (Fin 2 → K) :=
  {p | ∃ t : K, p = p₀ + t • v}

/-- Determinant characterization of membership in an affine line (`v ≠ 0`). -/
theorem mem_ag2Line_iff_det2 {p₀ v p : Fin 2 → K} (hv : v ≠ 0) :
    p ∈ ag2Line p₀ v ↔ det2 (p - p₀) v = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [det2, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    have hd : (p 0 - p₀ 0) * v 1 - (p 1 - p₀ 1) * v 0 = 0 := hdet
    by_cases hv0 : v 0 ≠ 0
    · refine ⟨(p 0 - p₀ 0) / v 0, funext fun i ↦ ?_⟩
      match i with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hv0]; ring
      | 1 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hv0]; linear_combination -hd
    · push Not at hv0
      have hv1 : v 1 ≠ 0 := by
        intro hv1; apply hv; funext i; match i with | 0 => exact hv0 | 1 => exact hv1
      refine ⟨(p 1 - p₀ 1) / v 1, funext fun i ↦ ?_⟩
      match i with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0, mul_zero, add_zero]
        have : (p 0 - p₀ 0) * v 1 = 0 := by rw [hv0, mul_zero, sub_zero] at hd; exact hd
        exact eq_of_sub_eq_zero ((mul_eq_zero.mp this).resolve_right hv1)
      | 1 => simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hv1]; ring

/-- Every affine line through `p₀` with nonzero direction `v` has cardinality `ENat.card K`. -/
theorem ag2Line_encard {p₀ v : Fin 2 → K} (hv : v ≠ 0) :
    (ag2Line p₀ v).encard = ENat.card K := by
  have hinj : Function.Injective (fun t : K ↦ p₀ + t • v) := by
    intro t₁ t₂ h
    have hsub : (t₁ - t₂) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  have heq : ag2Line p₀ v = (fun t : K ↦ p₀ + t • v) '' Set.univ := by
    ext p
    simp only [ag2Line, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, eq_comm]
  rw [heq, hinj.injOn.encard_image, Set.encard_univ]

variable (K)

/-- The classical affine plane `AG(2, K)` viewed as a `Hypergraph (Fin 2 → K)`
(`main.tex:237-239, 945-947`). -/
def ag2Hypergraph : Hypergraph (Fin 2 → K) :=
  ofEdges {l : Set (Fin 2 → K) | ∃ (p₀ v : Fin 2 → K), v ≠ 0 ∧ l = ag2Line p₀ v}

/-- Characterization of edges of `ag2Hypergraph K`. -/
theorem mem_ag2Hypergraph_edgeSet_iff {l : Set (Fin 2 → K)} :
    l ∈ (ag2Hypergraph K).edgeSet ↔ ∃ (p₀ v : Fin 2 → K), v ≠ 0 ∧ l = ag2Line p₀ v := by
  simp only [ag2Hypergraph, ofEdges_edgeSet, Set.mem_ofPred_eq]

/-- Every `ag2Line p₀ v` with `v ≠ 0` is an edge of `ag2Hypergraph K`. -/
theorem ag2Line_mem_edgeSet {p₀ v : Fin 2 → K} (hv : v ≠ 0) :
    ag2Line p₀ v ∈ (ag2Hypergraph K).edgeSet :=
  (mem_ag2Hypergraph_edgeSet_iff K).mpr ⟨p₀, v, hv, rfl⟩

/-- Any two distinct points of `AG(2, K)` lie on a unique affine line. -/
theorem ag2_existsUnique_line {p q : Fin 2 → K} (hpq : p ≠ q) :
    ∃! l, l ∈ (ag2Hypergraph K).edgeSet ∧ p ∈ l ∧ q ∈ l := by
  have hv : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  refine ⟨ag2Line p (q - p), ⟨ag2Line_mem_edgeSet K hv, ⟨0, by simp⟩, ⟨1, by simp⟩⟩, ?_⟩
  rintro l ⟨hl, hp, hq⟩
  obtain ⟨p₀, v₀, hv₀, rfl⟩ := (mem_ag2Hypergraph_edgeSet_iff K).mp hl
  obtain ⟨t₁, rfl⟩ := hp
  obtain ⟨t₂, hq⟩ := hq
  have ht : t₂ - t₁ ≠ 0 := by
    intro h0
    apply hpq
    rw [hq, sub_eq_zero.mp h0]
  have hv_eq : q - (p₀ + t₁ • v₀) = (t₂ - t₁) • v₀ := by
    rw [hq, sub_smul]
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  ext x
  rw [mem_ag2Line_iff_det2 hv₀, mem_ag2Line_iff_det2 hv, hv_eq]
  have h1 : det2 (x - (p₀ + t₁ • v₀)) ((t₂ - t₁) • v₀) =
      (t₂ - t₁) * det2 (x - p₀) v₀ := by
    simp only [det2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left ht⟩

/-- **Affine planes of order `> 2` are `2`-hypergraphs** (`main.tex:238-239, 988`):
`ag2Hypergraph K` is a `2`-hypergraph whenever `2 < ENat.card K` (equivalently `3 ≤ ENat.card K`,
i.e. more than four points). -/
theorem isPHypergraph_ag2Hypergraph (hK : (2 : ℕ∞) < ENat.card K) :
    IsPHypergraph (ag2Hypergraph K) 2 where
  existsUnique_edge s hs := by
    obtain ⟨p, q, hpq, rfl⟩ := Set.encard_eq_two.mp hs
    obtain ⟨l, ⟨hl, hp, hq⟩, huniq⟩ := ag2_existsUnique_line K hpq
    refine ⟨l, ⟨hl, Set.pair_subset hp hq⟩, ?_⟩
    rintro l' ⟨hl', hsub⟩
    exact huniq l' ⟨hl', hsub (Set.mem_insert p _), hsub (Set.mem_insert_of_mem p rfl)⟩
  edge_card_ge l hl := by
    obtain ⟨p₀, v, hv, rfl⟩ := (mem_ag2Hypergraph_edgeSet_iff K).mp hl
    rw [ag2Line_encard hv]
    exact Order.add_one_le_of_lt hK
  exists_unbounded := by
    let p₀ : Fin 2 → K := ![0, 0]
    let p₁ : Fin 2 → K := ![1, 0]
    let p₂ : Fin 2 → K := ![0, 1]
    have h01 : p₀ ≠ p₁ := fun h ↦ zero_ne_one (congrFun h 0)
    have h02 : p₀ ≠ p₂ := fun h ↦ zero_ne_one (congrFun h 1)
    have h12 : p₁ ≠ p₂ := fun h ↦ one_ne_zero (congrFun h 0)
    refine ⟨{p₀, p₁, p₂}, ?_, ?_⟩
    · rw [Set.encard_insert_of_notMem (by simp [h01, h02]), Set.encard_pair h12]
      norm_num
    · intro hbdd
      obtain ⟨l, hl, hsub⟩ := isBounded_iff.mp hbdd
      obtain ⟨q₀, v, hv, rfl⟩ := (mem_ag2Hypergraph_edgeSet_iff K).mp hl
      obtain ⟨t₀, ht₀⟩ := hsub (Set.mem_insert _ _)
      obtain ⟨t₁, ht₁⟩ := hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      obtain ⟨t₂, ht₂⟩ := hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      have hv1 : (t₁ - t₀) • v = p₁ := by
        funext i
        have h0 := congrFun ht₀ i
        have h1 := congrFun ht₁ i
        match i with
        | 0 => simp only [p₀, p₁, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero]
                at h0 h1 ⊢; linear_combination h0 - h1
        | 1 => simp only [p₀, p₁, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_one,
                Matrix.cons_val_zero] at h0 h1 ⊢; linear_combination h0 - h1
      have hv2 : (t₂ - t₀) • v = p₂ := by
        funext i
        have h0 := congrFun ht₀ i
        have h2 := congrFun ht₂ i
        match i with
        | 0 => simp only [p₀, p₂, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero]
                at h0 h2 ⊢; linear_combination h0 - h2
        | 1 => simp only [p₀, p₂, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_one,
                Matrix.cons_val_zero] at h0 h2 ⊢; linear_combination h0 - h2
      have h10 : (t₁ - t₀) * v 0 = 1 := congrFun hv1 0
      have h11 : (t₁ - t₀) * v 1 = 0 := congrFun hv1 1
      have h21 : (t₂ - t₀) * v 1 = 1 := congrFun hv2 1
      have hne1 : t₁ - t₀ ≠ 0 := fun h ↦ one_ne_zero (by rw [h, zero_mul] at h10; exact h10.symm)
      have hv1_zero : v 1 = 0 := (mul_eq_zero.mp h11).resolve_left hne1
      rw [hv1_zero, mul_zero] at h21
      exact zero_ne_one h21

/-- `AG(2, K)` is effective when `2 < ENat.card K`. -/
theorem isEffective_ag2Hypergraph (hK : (2 : ℕ∞) < ENat.card K) :
    IsEffective (ag2Hypergraph K) :=
  (isPHypergraph_ag2Hypergraph K hK).isEffective (by omega)

/-- `AG(2, K)` has `2`-definable edges when `2 < ENat.card K`. -/
theorem hasPDefinableEdges_ag2Hypergraph (hK : (2 : ℕ∞) < ENat.card K) :
    HasPDefinableEdges (ag2Hypergraph K) 2 :=
  (isPHypergraph_ag2Hypergraph K hK).hasPDefinableEdges

/-- Parallelism characterization in `AG(2, K)`: two affine lines are parallel (`det2 v₁ v₂ = 0`)
if and only if they are equal or disjoint. -/
theorem ag2_parallel_iff {p₁ v₁ p₂ v₂ : Fin 2 → K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    det2 v₁ v₂ = 0 ↔ ag2Line p₁ v₁ = ag2Line p₂ v₂ ∨ Disjoint (ag2Line p₁ v₁) (ag2Line p₂ v₂) := by
  constructor
  · intro hdet
    by_cases hne : (ag2Line p₁ v₁ ∩ ag2Line p₂ v₂).Nonempty
    · left
      obtain ⟨q, hq₁, hq₂⟩ := hne
      obtain ⟨c, hc⟩ : ∃ c : K, v₂ = c • v₁ := by
        have hd : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := hdet
        by_cases h0 : v₁ 0 ≠ 0
        · refine ⟨v₂ 0 / v₁ 0, funext fun i ↦ ?_⟩
          match i with
          | 0 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h0]
          | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linear_combination hd
        · push Not at h0
          have h1 : v₁ 1 ≠ 0 := by
            intro h1; apply hv₁; funext i; match i with | 0 => exact h0 | 1 => exact h1
          refine ⟨v₂ 1 / v₁ 1, funext fun i ↦ ?_⟩
          match i with
          | 0 =>
            simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
            have : v₁ 1 * v₂ 0 = 0 := by rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd; exact hd
            exact (mul_eq_zero.mp this).resolve_left h1
          | 1 => simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h1]
      have hc_ne : c ≠ 0 := fun hc0 ↦ hv₂ (by simp [hc, hc0])
      obtain ⟨t₁, rfl⟩ := hq₁
      obtain ⟨t₂, hq₂'⟩ := hq₂
      ext x
      rw [mem_ag2Line_iff_det2 hv₁, mem_ag2Line_iff_det2 hv₂, hc]
      have hdiff : x - p₂ = (x - p₁) + (t₂ * c - t₁) • v₁ := by
        have hp : p₁ + t₁ • v₁ = p₂ + t₂ • (c • v₁) := hc ▸ hq₂'
        funext i
        have hpi := congrFun hp i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpi ⊢
        linear_combination hpi
      rw [hdiff]
      have hcalc : det2 ((x - p₁) + (t₂ * c - t₁) • v₁) (c • v₁) = c * det2 (x - p₁) v₁ := by
        simp only [det2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc, mul_eq_zero]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hc_ne⟩
    · right
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  · intro hor
    by_contra hdet
    have hd : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := hdet
    let t₁ : K := ((p₂ 0 - p₁ 0) * v₂ 1 - (p₂ 1 - p₁ 1) * v₂ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)
    let t₂ : K := ((p₂ 0 - p₁ 0) * v₁ 1 - (p₂ 1 - p₁ 1) * v₁ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)
    have hinter : p₁ + t₁ • v₁ = p₂ + t₂ • v₂ := by
      funext i
      apply mul_right_cancel₀ hd
      match i with
      | 0 =>
        simp only [t₁, t₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          div_mul_cancel₀ _ hd, mul_right_comm _ _ (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)]
        ring
      | 1 =>
        simp only [t₁, t₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          div_mul_cancel₀ _ hd, mul_right_comm _ _ (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)]
        ring
    rcases hor with heq | hdisj
    · have hmem : p₁ + (t₁ + 1) • v₁ ∈ ag2Line p₂ v₂ := heq ▸ ⟨t₁ + 1, rfl⟩
      have hdet0 := (mem_ag2Line_iff_det2 hv₂).mp hmem
      have hsub : p₁ + (t₁ + 1) • v₁ - p₂ = t₂ • v₂ + v₁ := by
        funext i
        have hi := congrFun hinter i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      rw [hsub] at hdet0
      have hcalc : det2 (t₂ • v₂ + v₁) v₂ = det2 v₁ v₂ := by
        simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcalc] at hdet0
      exact hdet hdet0
    · exact Set.disjoint_left.mp hdisj ⟨t₁, rfl⟩ ⟨t₂, hinter⟩

/-- Unique line through `p₀` parallel to a line with direction `v`. -/
theorem ag2_unique_parallel {p₀ v : Fin 2 → K} (hv : v ≠ 0) {l : Set (Fin 2 → K)}
    (hl : l ∈ (ag2Hypergraph K).edgeSet) (hp₀ : p₀ ∈ l)
    (hpar : l = ag2Line p₀ v ∨ Disjoint l (ag2Line p₀ v) ∨
      ∃ p₁, l = ag2Line p₁ v ∨ Disjoint l (ag2Line p₁ v)) :
    l = ag2Line p₀ v := by
  obtain ⟨q, w, hw, rfl⟩ := (mem_ag2Hypergraph_edgeSet_iff K).mp hl
  have hdet : det2 w v = 0 := by
    rcases hpar with heq | hdisj | ⟨p₁, heq | hdisj⟩
    · exact (ag2_parallel_iff K hw hv).mpr (Or.inl heq)
    · exact (ag2_parallel_iff K hw hv).mpr (Or.inr hdisj)
    · exact (ag2_parallel_iff K hw hv).mpr (Or.inl heq)
    · exact (ag2_parallel_iff K hw hv).mpr (Or.inr hdisj)
  rcases (ag2_parallel_iff K hw hv).mp hdet with heq | hdisj
  · exact heq
  · exact (Set.disjoint_left.mp hdisj hp₀ ⟨0, by simp⟩).elim

end AffinePlaneHypergraph

section AGammaL2

variable (K : Type u) [Field K]

/-- The affine semilinear group `AΓL(2, K)` consisting of triples `(σ, L, b)` acting on
`Fin 2 → K` via `x ↦ L x + b`, where `σ ∈ Aut(K)` and `L` is a `σ`-semilinear automorphism. -/
structure AGammaL2 where
  /-- Field automorphism `σ ∈ Aut(K)`. -/
  ringEquiv : K ≃+* K
  /-- Underlying bijection of the `σ`-semilinear linear part `L : (Fin 2 → K) ≃ (Fin 2 → K)`. -/
  linearEquiv : (Fin 2 → K) ≃ (Fin 2 → K)
  /-- Additivity of the linear part. -/
  map_add' : ∀ u v : Fin 2 → K, linearEquiv (u + v) = linearEquiv u + linearEquiv v
  /-- `σ`-semilinearity of the linear part. -/
  map_smul' : ∀ (r : K) (v : Fin 2 → K), linearEquiv (r • v) = ringEquiv r • linearEquiv v
  /-- Translation vector `b : Fin 2 → K`. -/
  shift : Fin 2 → K

namespace AGammaL2

variable {K}

/-- View the linear part of `f ∈ AΓL(2, K)` as a Mathlib semilinear map. -/
def toSemilinearMap (f : AGammaL2 K) : (Fin 2 → K) →ₛₗ[f.ringEquiv.toRingHom] (Fin 2 → K) where
  toFun := f.linearEquiv
  map_add' := f.map_add'
  map_smul' := f.map_smul'

theorem map_zero_linear (f : AGammaL2 K) : f.linearEquiv 0 = 0 := by
  have h := f.map_smul' 0 0
  simpa using h

theorem map_add_symm (f : AGammaL2 K) (u v : Fin 2 → K) :
    f.linearEquiv.symm (u + v) = f.linearEquiv.symm u + f.linearEquiv.symm v := by
  apply f.linearEquiv.injective
  rw [f.map_add', Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem map_smul_symm (f : AGammaL2 K) (r : K) (v : Fin 2 → K) :
    f.linearEquiv.symm (r • v) = f.ringEquiv.symm r • f.linearEquiv.symm v := by
  apply f.linearEquiv.injective
  rw [f.map_smul', Equiv.apply_symm_apply, Equiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- Action of `f ∈ AΓL(2, K)` on `Fin 2 → K`. -/
def apply (f : AGammaL2 K) (x : Fin 2 → K) : Fin 2 → K :=
  f.linearEquiv x + f.shift

@[ext]
theorem ext {f g : AGammaL2 K} (hσ : f.ringEquiv = g.ringEquiv)
    (hL : ∀ v, f.linearEquiv v = g.linearEquiv v) (hb : f.shift = g.shift) : f = g := by
  cases f with
  | mk σ₁ L₁ ha₁ hs₁ b₁ =>
    cases g with
    | mk σ₂ L₂ ha₂ hs₂ b₂ =>
      have hL' : L₁ = L₂ := Equiv.ext hL
      subst hσ; subst hL'; subst hb
      rfl

/-- Identity in `AΓL(2, K)`. -/
def one : AGammaL2 K where
  ringEquiv := RingEquiv.refl K
  linearEquiv := Equiv.refl (Fin 2 → K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  shift := 0

/-- Composition in `AΓL(2, K)`: `(f * g) x = f (g x)`. -/
def mul (f g : AGammaL2 K) : AGammaL2 K where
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
  shift := f.linearEquiv g.shift + f.shift

/-- Inverse in `AΓL(2, K)`. -/
def inv (f : AGammaL2 K) : AGammaL2 K where
  ringEquiv := f.ringEquiv.symm
  linearEquiv := f.linearEquiv.symm
  map_add' := f.map_add_symm
  map_smul' := f.map_smul_symm
  shift := -(f.linearEquiv.symm f.shift)

instance : Group (AGammaL2 K) where
  mul := mul
  one := one
  inv := inv
  mul_assoc f g h := by
    apply AGammaL2.ext
    · ext x; rfl
    · intro v; rfl
    · change f.linearEquiv (g.linearEquiv h.shift) + (f.linearEquiv g.shift + f.shift) =
        f.linearEquiv (g.linearEquiv h.shift + g.shift) + f.shift
      rw [f.map_add', add_assoc]
  one_mul f := by
    apply AGammaL2.ext
    · ext x; rfl
    · intro v; rfl
    · change f.shift + 0 = f.shift; simp
  mul_one f := by
    apply AGammaL2.ext
    · ext x; rfl
    · intro v; rfl
    · change f.linearEquiv 0 + f.shift = f.shift; rw [f.map_zero_linear, zero_add]
  inv_mul_cancel f := by
    apply AGammaL2.ext
    · ext x; exact f.ringEquiv.symm_apply_apply x
    · intro v; exact f.linearEquiv.symm_apply_apply v
    · change f.linearEquiv.symm f.shift + -(f.linearEquiv.symm f.shift) = 0; simp

theorem apply_mul (f g : AGammaL2 K) (x : Fin 2 → K) :
    (f * g).apply x = f.apply (g.apply x) := by
  change f.linearEquiv (g.linearEquiv x) + (f.linearEquiv g.shift + f.shift) =
    f.linearEquiv (g.linearEquiv x + g.shift) + f.shift
  rw [f.map_add', add_assoc]

theorem apply_one (x : Fin 2 → K) : (1 : AGammaL2 K).apply x = x := by
  change x + 0 = x; simp

variable (K) in
/-- Action of `AΓL(2, K)` on `AG(2, K)` as hypergraph automorphisms (collineations). -/
def toAutHom : AGammaL2 K →* HypergraphAut (ag2Hypergraph K) where
  toFun f :=
    { toEquiv :=
        { toFun := f.apply
          invFun := f⁻¹.apply
          left_inv := fun x ↦ by rw [← apply_mul, inv_mul_cancel, apply_one]
          right_inv := fun x ↦ by rw [← apply_mul, mul_inv_cancel, apply_one] }
      map_edge_iff' := fun l ↦ by
        have hmap_line : ∀ (g : AGammaL2 K) (p₀ v : Fin 2 → K),
            v ≠ 0 → g.apply '' ag2Line p₀ v = ag2Line (g.apply p₀) (g.linearEquiv v) := by
          intro g p₀ v _
          ext y
          simp only [Set.mem_image, ag2Line, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
            refine ⟨g.ringEquiv t, ?_⟩
            change g.linearEquiv (p₀ + t • v) + g.shift =
              g.linearEquiv p₀ + g.shift + g.ringEquiv t • g.linearEquiv v
            rw [g.map_add', g.map_smul']
            abel
          · rintro ⟨s, rfl⟩
            refine ⟨p₀ + g.ringEquiv.symm s • v, ⟨g.ringEquiv.symm s, rfl⟩, ?_⟩
            change g.linearEquiv (p₀ + g.ringEquiv.symm s • v) + g.shift =
              g.linearEquiv p₀ + g.shift + s • g.linearEquiv v
            rw [g.map_add', g.map_smul', RingEquiv.apply_symm_apply]
            abel
        constructor
        · intro hl
          obtain ⟨p₀, v, hv, rfl⟩ := (mem_ag2Hypergraph_edgeSet_iff K).mp hl
          refine (mem_ag2Hypergraph_edgeSet_iff K).mpr
            ⟨f.apply p₀, f.linearEquiv v, ?_, hmap_line f p₀ v hv⟩
          intro h0
          exact hv (f.linearEquiv.injective (h0.trans f.map_zero_linear.symm))
        · intro hl
          obtain ⟨p₁, v₁, hv₁, hmap⟩ := (mem_ag2Hypergraph_edgeSet_iff K).mp hl
          change f.apply '' l = ag2Line p₁ v₁ at hmap
          have hsym : f⁻¹.apply '' (f.apply '' l) = l := by
            ext x
            simp only [Set.mem_image, exists_exists_and_eq_and]
            constructor
            · rintro ⟨y, hyl, hyx⟩
              have : f⁻¹.apply (f.apply y) = y := by rw [← apply_mul, inv_mul_cancel, apply_one]
              exact (this.symm.trans hyx) ▸ hyl
            · intro hxl
              exact ⟨x, hxl, by rw [← apply_mul, inv_mul_cancel, apply_one]⟩
          rw [← hsym, hmap, hmap_line f⁻¹ p₁ v₁ hv₁]
          refine (mem_ag2Hypergraph_edgeSet_iff K).mpr ⟨f⁻¹.apply p₁, f⁻¹.linearEquiv v₁, ?_, rfl⟩
          intro h0
          exact hv₁ (f⁻¹.linearEquiv.injective (h0.trans f⁻¹.map_zero_linear.symm)) }
  map_one' := by
    apply HypergraphIso.ext; intro x
    simp only [HypergraphAut.one_apply]
    exact apply_one x
  map_mul' f g := by
    apply HypergraphIso.ext; intro x
    simp only [HypergraphAut.mul_apply]
    exact apply_mul f g x

variable (K) in
/-- `toAutHom K : AΓL(2, K) →* Aut(AG(2, K))` is injective. -/
theorem toAutHom_injective : Function.Injective (toAutHom K) := by
  intro f g hfg
  have hfun : ∀ x : Fin 2 → K, f.apply x = g.apply x := fun x ↦
    congrFun (congrArg DFunLike.coe hfg) x
  have hb : f.shift = g.shift := by
    have h0 := hfun 0
    simp only [apply, f.map_zero_linear, g.map_zero_linear, zero_add] at h0
    exact h0
  have hL : ∀ v : Fin 2 → K, f.linearEquiv v = g.linearEquiv v := fun v ↦ by
    have hv := hfun v
    simp only [apply, hb] at hv
    exact add_right_cancel hv
  have hσ : f.ringEquiv = g.ringEquiv := by
    ext a
    have hv := hL (a • ![1, 0])
    rw [f.map_smul', g.map_smul', hL ![1, 0]] at hv
    have hne : g.linearEquiv ![1, 0] ≠ 0 := fun h0 ↦
      one_ne_zero (congrFun (g.linearEquiv.injective (h0.trans g.map_zero_linear.symm)) 0)
    have hsub : (f.ringEquiv a - g.ringEquiv a) • g.linearEquiv ![1, 0] = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hv
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
  exact AGammaL2.ext hσ hL hb

variable (K) in
/-- `toAutHom K : AΓL(2, K) →* Aut(AG(2, K))` is surjective (Fundamental Theorem of Affine
Geometry for planes). -/
theorem toAutHom_surjective : Function.Surjective (toAutHom K) := by
  intro f
  let p₀ : Fin 2 → K := ![0, 0]
  let e₀ : Fin 2 → K := ![1, 0]
  let e₁ : Fin 2 → K := ![0, 1]
  let v₀ : Fin 2 → K := f e₀ - f p₀
  let v₁ : Fin 2 → K := f e₁ - f p₀
  have hdet : det2 v₀ v₁ ≠ 0 := by
    intro h0
    have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr (f.toEquiv.injective.ne fun h ↦
      one_ne_zero (congrFun h 0))
    have hmem : f e₁ ∈ ag2Line (f p₀) v₀ := by
      rw [mem_ag2Line_iff_det2 hv₀_ne]
      have : det2 v₁ v₀ = -det2 v₀ v₁ := by simp [det2]; ring
      rw [this, h0, neg_zero]
    have hsub : f '' ({p₀, e₀, e₁} : Set (Fin 2 → K)) ⊆ ag2Line (f p₀) v₀ := by
      rintro _ ⟨x, rfl | rfl | rfl, rfl⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [v₀]⟩
      · exact hmem
    have hbdd : IsBounded (ag2Hypergraph K) {p₀, e₀, e₁} :=
      f.isBounded_image_iff.mp (isBounded_iff.mpr ⟨ag2Line (f p₀) v₀,
        ag2Line_mem_edgeSet K hv₀_ne, hsub⟩)
    obtain ⟨l, hl, hsub'⟩ := isBounded_iff.mp hbdd
    obtain ⟨q₀, w, hw, rfl⟩ := (mem_ag2Hypergraph_edgeSet_iff K).mp hl
    obtain ⟨t₀, ht₀⟩ := hsub' (Set.mem_insert _ _)
    obtain ⟨t₁, ht₁⟩ := hsub' (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    obtain ⟨t₂, ht₂⟩ := hsub' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have h1 : (t₁ - t₀) • w = e₀ := by
      funext i
      have h0' := congrFun ht₀ i
      have h1' := congrFun ht₁ i
      match i with
      | 0 => simp only [p₀, e₀, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero]
              at h0' h1' ⊢; linear_combination h0' - h1'
      | 1 => simp only [p₀, e₀, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_one,
              Matrix.cons_val_zero] at h0' h1' ⊢; linear_combination h0' - h1'
    have h2 : (t₂ - t₀) • w = e₁ := by
      funext i
      have h0' := congrFun ht₀ i
      have h2' := congrFun ht₂ i
      match i with
      | 0 => simp only [p₀, e₁, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero]
              at h0' h2' ⊢; linear_combination h0' - h2'
      | 1 => simp only [p₀, e₁, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_one,
              Matrix.cons_val_zero] at h0' h2' ⊢; linear_combination h0' - h2'
    have h10 : (t₁ - t₀) * w 0 = 1 := congrFun h1 0
    have h11 : (t₁ - t₀) * w 1 = 0 := congrFun h1 1
    have h21 : (t₂ - t₀) * w 1 = 1 := congrFun h2 1
    have hne1 : t₁ - t₀ ≠ 0 := fun h ↦ one_ne_zero (by rw [h, zero_mul] at h10; exact h10.symm)
    have hw1 : w 1 = 0 := (mul_eq_zero.mp h11).resolve_left hne1
    rw [hw1, mul_zero] at h21
    exact zero_ne_one h21
  have hd : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 := hdet
  let L_fwd : (Fin 2 → K) → (Fin 2 → K) := fun x ↦ x 0 • v₀ + x 1 • v₁
  let L_inv : (Fin 2 → K) → (Fin 2 → K) := fun y ↦
    ![(y 0 * v₁ 1 - y 1 * v₁ 0) / (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0),
      (v₀ 0 * y 1 - v₀ 1 * y 0) / (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0)]
  let A : AGammaL2 K :=
    { ringEquiv := RingEquiv.refl K
      linearEquiv :=
        { toFun := L_fwd
          invFun := L_inv
          left_inv := fun x ↦ by
            funext i; apply mul_right_cancel₀ hd; match i with
            | 0 => simp only [L_inv, L_fwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Matrix.cons_val_zero, div_mul_cancel₀ _ hd]; ring
            | 1 => simp only [L_inv, L_fwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_cancel₀ _ hd]; ring
          right_inv := fun y ↦ by
            funext i; apply mul_right_cancel₀ hd; match i with
            | 0 => simp only [L_inv, L_fwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, add_mul,
                mul_right_comm _ _ (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0), div_mul_cancel₀ _ hd]; ring
            | 1 => simp only [L_inv, L_fwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, add_mul,
                mul_right_comm _ _ (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0), div_mul_cancel₀ _ hd]; ring }
      map_add' := fun x y ↦ by
        change L_fwd (x + y) = L_fwd x + L_fwd y
        funext i; simp only [L_fwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r x ↦ by
        change L_fwd (r • x) = r • L_fwd x
        funext i; simp only [L_fwd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      shift := f p₀ }
  have hA0 : toAutHom K A p₀ = f p₀ := by
    change L_fwd p₀ + f p₀ = f p₀
    funext i; simp [L_fwd, p₀]
  have hAe0 : toAutHom K A e₀ = f e₀ := by
    change L_fwd e₀ + f p₀ = f e₀
    funext i; simp [L_fwd, e₀, v₀]
  have hAe1 : toAutHom K A e₁ = f e₁ := by
    change L_fwd e₁ + f p₀ = f e₁
    funext i; simp [L_fwd, e₁, v₁]
  let g : HypergraphAut (ag2Hypergraph K) := (toAutHom K A)⁻¹ * f
  have hg0 : g p₀ = p₀ := by
    simp only [g, HypergraphAut.mul_apply, HypergraphAut.inv_apply, ← hA0]
    exact Equiv.symm_apply_apply _ _
  have hge0 : g e₀ = e₀ := by
    simp only [g, HypergraphAut.mul_apply, HypergraphAut.inv_apply, ← hAe0]
    exact Equiv.symm_apply_apply _ _
  have hge1 : g e₁ = e₁ := by
    simp only [g, HypergraphAut.mul_apply, HypergraphAut.inv_apply, ← hAe1]
    exact Equiv.symm_apply_apply _ _
  have hmap_line : ∀ {p q p' q' : Fin 2 → K} {l₁ l₂ : Set (Fin 2 → K)},
      l₁ ∈ (ag2Hypergraph K).edgeSet → l₂ ∈ (ag2Hypergraph K).edgeSet →
      p ≠ q → p ∈ l₁ → q ∈ l₁ → g p = p' → g q = q' → p' ∈ l₂ → q' ∈ l₂ →
      g '' l₁ = l₂ := by
    intro p q p' q' l₁ l₂ hl₁ hl₂ hpq hp hq hgp hgq hp' hq'
    have hge : g '' l₁ ∈ (ag2Hypergraph K).edgeSet := (g.map_edge_iff l₁).mp hl₁
    obtain ⟨l, -, huniq⟩ := ag2_existsUnique_line K (g.toEquiv.injective.ne hpq)
    have h1 := huniq (g '' l₁) ⟨hge, Set.mem_image_of_mem g hp, Set.mem_image_of_mem g hq⟩
    have h2 := huniq l₂ ⟨hl₂, hgp.symm ▸ hp', hgq.symm ▸ hq'⟩
    exact h1.trans h2.symm
  have hmap_par : ∀ {p₁ v₁ p₂ v₂ : Fin 2 → K},
      v₁ ≠ 0 → v₂ ≠ 0 → det2 v₁ v₂ = 0 →
      g '' ag2Line p₂ v₂ = ag2Line (g p₂) v₂ →
      g '' ag2Line p₁ v₁ = ag2Line (g p₁) v₂ := by
    intro p₁ v₁ p₂ v₂ hv₁ hv₂ hpar hfix
    have hge : g '' ag2Line p₁ v₁ ∈ (ag2Hypergraph K).edgeSet :=
      (g.map_edge_iff _).mp (ag2Line_mem_edgeSet K hv₁)
    apply ag2_unique_parallel K hv₂ hge (Set.mem_image_of_mem g ⟨0, by simp⟩)
    rcases (ag2_parallel_iff K hv₁ hv₂).mp hpar with heq | hdisj
    · exact Or.inr (Or.inr ⟨g p₂, Or.inl (by rw [heq, hfix])⟩)
    · refine Or.inr (Or.inr ⟨g p₂, Or.inr ?_⟩)
      rw [← hfix]
      exact Set.disjoint_image_of_injective g.toEquiv.injective hdisj
  have hp0_zero : p₀ = 0 := funext fun i ↦ by match i with | 0 => rfl | 1 => rfl
  have he0_ne : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have he1_ne : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hp0_ne_e0 : p₀ ≠ e₀ := fun h ↦ zero_ne_one (congrFun h 0)
  have hp0_ne_e1 : p₀ ≠ e₁ := fun h ↦ zero_ne_one (congrFun h 1)
  have hX_axis : g '' ag2Line p₀ e₀ = ag2Line p₀ e₀ :=
    hmap_line (ag2Line_mem_edgeSet K he0_ne) (ag2Line_mem_edgeSet K he0_ne) hp0_ne_e0
      ⟨0, by simp⟩ ⟨1, by simp [hp0_zero]⟩ hg0 hge0 ⟨0, by simp⟩ ⟨1, by simp [hp0_zero]⟩
  have hY_axis : g '' ag2Line p₀ e₁ = ag2Line p₀ e₁ :=
    hmap_line (ag2Line_mem_edgeSet K he1_ne) (ag2Line_mem_edgeSet K he1_ne) hp0_ne_e1
      ⟨0, by simp⟩ ⟨1, by simp [hp0_zero]⟩ hg0 hge1 ⟨0, by simp⟩ ⟨1, by simp [hp0_zero]⟩
  have hX_axis' : g '' ag2Line p₀ e₀ = ag2Line (g p₀) e₀ := by rw [hg0]; exact hX_axis
  have hY_axis' : g '' ag2Line p₀ e₁ = ag2Line (g p₀) e₁ := by rw [hg0]; exact hY_axis
  have hx_mem : ∀ x : K, ∃ x' : K, g ![x, 0] = ![x', 0] := by
    intro x
    have hmem : g ![x, 0] ∈ ag2Line p₀ e₀ := by
      rw [← hX_axis]
      refine Set.mem_image_of_mem g ⟨x, funext fun i ↦ ?_⟩
      match i with | 0 => simp [p₀, e₀] | 1 => simp [p₀, e₀]
    obtain ⟨x', hx'⟩ := hmem
    refine ⟨x', hx'.trans (funext fun i ↦ ?_)⟩
    match i with | 0 => simp [p₀, e₀] | 1 => simp [p₀, e₀]
  have hy_mem : ∀ y : K, ∃ y' : K, g ![0, y] = ![0, y'] := by
    intro y
    have hmem : g ![0, y] ∈ ag2Line p₀ e₁ := by
      rw [← hY_axis]
      refine Set.mem_image_of_mem g ⟨y, funext fun i ↦ ?_⟩
      match i with | 0 => simp [p₀, e₁] | 1 => simp [p₀, e₁]
    obtain ⟨y', hy'⟩ := hmem
    refine ⟨y', hy'.trans (funext fun i ↦ ?_)⟩
    match i with | 0 => simp [p₀, e₁] | 1 => simp [p₀, e₁]
  let σf : K → K := fun x ↦ Classical.choose (hx_mem x)
  let τf : K → K := fun y ↦ Classical.choose (hy_mem y)
  have hσ_spec : ∀ x : K, g ![x, 0] = ![σf x, 0] := fun x ↦ Classical.choose_spec (hx_mem x)
  have hτ_spec : ∀ y : K, g ![0, y] = ![0, τf y] := fun y ↦ Classical.choose_spec (hy_mem y)
  have hg_prod : ∀ x y : K, g ![x, y] = ![σf x, τf y] := by
    intro x y
    have hV : g '' ag2Line ![x, 0] e₁ = ag2Line ![σf x, 0] e₁ := by
      rw [← hσ_spec x]
      exact hmap_par he1_ne he1_ne (by unfold det2; ring) hY_axis'
    have hH : g '' ag2Line ![0, y] e₀ = ag2Line ![0, τf y] e₀ := by
      rw [← hτ_spec y]
      exact hmap_par he0_ne he0_ne (by unfold det2; ring) hX_axis'
    have hmemV : g ![x, y] ∈ ag2Line ![σf x, 0] e₁ := by
      rw [← hV]
      refine Set.mem_image_of_mem g ⟨y, funext fun i ↦ ?_⟩
      match i with | 0 => simp [e₁] | 1 => simp [e₁]
    have hmemH : g ![x, y] ∈ ag2Line ![0, τf y] e₀ := by
      rw [← hH]
      refine Set.mem_image_of_mem g ⟨x, funext fun i ↦ ?_⟩
      match i with | 0 => simp [e₀] | 1 => simp [e₀]
    obtain ⟨t₁, ht₁⟩ := hmemV
    obtain ⟨t₂, ht₂⟩ := hmemH
    funext i
    match i with
    | 0 => have := congrFun ht₁ 0; simpa [e₁] using this
    | 1 => have := congrFun ht₂ 1; simpa [e₀] using this
  have hσ0 : σf 0 = 0 := by have := congrFun ((hσ_spec 0).symm.trans hg0) 0; simpa [p₀] using this
  have hσ1 : σf 1 = 1 := by have := congrFun ((hσ_spec 1).symm.trans hge0) 0; simpa [e₀] using this
  have hτ1 : τf 1 = 1 := by have := congrFun ((hτ_spec 1).symm.trans hge1) 1; simpa [e₁] using this
  have hg11 : g ![1, 1] = ![1, 1] := by rw [hg_prod, hσ1, hτ1]
  have hd_ne : (![1, 1] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hdiag : g '' ag2Line p₀ ![1, 1] = ag2Line p₀ ![1, 1] :=
    hmap_line (ag2Line_mem_edgeSet K hd_ne) (ag2Line_mem_edgeSet K hd_ne)
      (fun h ↦ zero_ne_one (congrFun h 0))
      ⟨0, by simp⟩ ⟨1, by simp [hp0_zero]⟩ hg0 hg11 ⟨0, by simp⟩ ⟨1, by simp [hp0_zero]⟩
  have hdiag' : g '' ag2Line p₀ ![1, 1] = ag2Line (g p₀) ![1, 1] := by rw [hg0]; exact hdiag
  have hτ_eq_σ : ∀ x : K, τf x = σf x := by
    intro x
    have hmem : g ![x, x] ∈ ag2Line p₀ ![1, 1] := by
      rw [← hdiag]
      refine Set.mem_image_of_mem g ⟨x, funext fun i ↦ ?_⟩
      match i with | 0 => simp [p₀] | 1 => simp [p₀]
    rw [hg_prod] at hmem
    obtain ⟨t, ht⟩ := hmem
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp only [p₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add, mul_one] at h0 h1
    exact h1.trans h0.symm
  have hg_prod' : ∀ x y : K, g ![x, y] = ![σf x, σf y] := fun x y ↦ by rw [hg_prod, hτ_eq_σ]
  have hσ_add : ∀ a b : K, σf (a + b) = σf a + σf b := by
    intro a b
    have hpar : g '' ag2Line ![0, b] ![1, 1] = ag2Line ![0, σf b] ![1, 1] := by
      have hgb : g ![0, b] = ![0, σf b] := by rw [hg_prod', hσ0]
      rw [← hgb]
      exact hmap_par hd_ne hd_ne (by unfold det2; ring) hdiag'
    have hmem : g ![a, a + b] ∈ ag2Line ![0, σf b] ![1, 1] := by
      rw [← hpar]
      refine Set.mem_image_of_mem g ⟨a, funext fun i ↦ ?_⟩
      match i with | 0 => simp | 1 => simp [add_comm]
    rw [hg_prod'] at hmem
    obtain ⟨t, ht⟩ := hmem
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add, mul_one] at h0 h1
    rw [h1, ← h0, add_comm]
  have hσ_mul : ∀ a b : K, σf (a * b) = σf a * σf b := by
    intro a b
    have hv1 : (![1, b] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hv2 : (![1, σf b] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hgb : g ![1, b] = ![1, σf b] := by rw [hg_prod', hσ1]
    have hL : g '' ag2Line p₀ ![1, b] = ag2Line p₀ ![1, σf b] :=
      hmap_line (ag2Line_mem_edgeSet K hv1) (ag2Line_mem_edgeSet K hv2)
        (fun h ↦ zero_ne_one (congrFun h 0))
        ⟨0, by simp⟩ ⟨1, by simp [hp0_zero]⟩ hg0 hgb ⟨0, by simp⟩ ⟨1, by simp [hp0_zero]⟩
    have hmem : g ![a, a * b] ∈ ag2Line p₀ ![1, σf b] := by
      rw [← hL]
      refine Set.mem_image_of_mem g ⟨a, funext fun i ↦ ?_⟩
      match i with | 0 => simp [p₀] | 1 => simp [p₀]
    rw [hg_prod'] at hmem
    obtain ⟨t, ht⟩ := hmem
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp only [p₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add, mul_one] at h0 h1
    rw [h1, ← h0]
  have hσ_inj : Function.Injective σf := by
    intro a b hab
    have h : g ![a, 0] = g ![b, 0] := by rw [hσ_spec, hσ_spec, hab]
    exact congrFun (g.toEquiv.injective h) 0
  have hσ_surj : Function.Surjective σf := by
    intro y
    let q := g.symm ![y, 0]
    have hq : ![q 0, q 1] = q := funext fun i ↦ by match i with | 0 => rfl | 1 => rfl
    have hgq : g ![q 0, q 1] = ![y, 0] := by rw [hq]; exact g.apply_symm_apply _
    rw [hg_prod'] at hgq
    exact ⟨q 0, congrFun hgq 0⟩
  let σ : K ≃+* K :=
    RingEquiv.ofBijective
      ({ toFun := σf
         map_one' := hσ1
         map_mul' := hσ_mul
         map_zero' := hσ0
         map_add' := hσ_add } : K →+* K)
      ⟨hσ_inj, hσ_surj⟩
  let S : AGammaL2 K :=
    { ringEquiv := σ
      linearEquiv :=
        { toFun := fun v i ↦ σ (v i)
          invFun := fun v i ↦ σ.symm (v i)
          left_inv := fun v ↦ funext fun i ↦ σ.symm_apply_apply (v i)
          right_inv := fun v ↦ funext fun i ↦ σ.apply_symm_apply (v i) }
      map_add' := fun u v ↦ funext fun i ↦ σ.map_add (u i) (v i)
      map_smul' := fun r v ↦ funext fun i ↦ σ.map_mul r (v i)
      shift := 0 }
  have hS : toAutHom K S = g := by
    apply HypergraphIso.ext; intro x
    have hx : x = ![x 0, x 1] := funext fun i ↦ by match i with | 0 => rfl | 1 => rfl
    conv_rhs => rw [hx]
    rw [hg_prod']
    change (fun i ↦ σ (x i)) + (0 : Fin 2 → K) = ![σf (x 0), σf (x 1)]
    funext i
    match i with
    | 0 => simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.cons_val_zero]; rfl
    | 1 =>
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      rfl
  refine ⟨A * S, ?_⟩
  rw [map_mul, hS]
  simp [g]

end AGammaL2

/-- **Fundamental Theorem of Affine Geometry for planes (`main.tex:947, 989-990`)**:
the affine semilinear group `AΓL(2, K)` is canonically isomorphic to `Aut(AG(2, K))` for every
field `K`. -/
noncomputable def agammaL2EquivAut :
    AGammaL2 K ≃* HypergraphAut (ag2Hypergraph K) :=
  MulEquiv.ofBijective (AGammaL2.toAutHom K)
    ⟨AGammaL2.toAutHom_injective K, AGammaL2.toAutHom_surjective K⟩

end AGammaL2

section SoundPlaneCorollaries

variable {X : Type u} {Y : Type v} {X₁ : Type u₁} {Y₁ : Type v₁}

/-- **Sound forward direction of Corollary 3.4 (`\label{cor01planes}`, `main.tex:855-868`)**:
if `H_X` and `H_X₁` are `2`-hypergraphs (such as any projective plane `PG(2, K)` or any affine
plane `AG(2, K)` with `2 < ENat.card K`), `H_Y` and `H_Y₁` are effective with `2`-definable
edges, and `γ : Atm(H_X, H_Y) → Atm(H_X₁, H_Y₁)` is an epimorphism of automata, then
`γ.stateMap` is an isomorphism of `2`-hypergraphs (a collineation) and `γ.outputMap` is a weak
epimorphism. (The converse and the "strong epimorphism" claim fail in general; see
`Refutations.lean`.) -/
theorem cor01planes_sound_forward [Nonempty X] [Nonempty Y] [Nonempty X₁]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (hX : IsPHypergraph H_X 2) (hX₁ : IsPHypergraph H_X₁ 2)
    (hY_eff : IsEffective H_Y)
    (hY₁_eff : IsEffective H_Y₁) (hY₁_p : HasPDefinableEdges H_Y₁ 2)
    (γ : AutomatonHom H_X H_Y H_X₁ H_Y₁) (hγ : γ.IsEpi) :
    ∃ f_iso : HypergraphIso H_X H_X₁,
      f_iso.toHom = γ.stateMap ∧ γ.outputMap.IsWeakEpi ∧
      γ.semigroupMap = inducedSemigroupMap f_iso γ.outputMap ∧
      Function.Surjective (inducedHom f_iso γ.outputMap) := by
  have hV : HasUnboundedImageSet H_X H_X₁ 2 γ.stateMap :=
    hasUnboundedImageSet_of_isPHypergraph hX hX₁ (AutomatonHom.isEpi_iff.mp hγ).1
  exact automaton_epi_implies_iso_and_weakEpi
    (hX.isEffective (by omega)) hX.hasPDefinableEdges hY_eff
    (hX₁.isEffective (by omega)) hX₁.hasPDefinableEdges hY₁_eff hY₁_p γ hγ hV

/-- Affine analogue of the concluding group statement of Proposition 4.2: for any field `K` with
`2 < ENat.card K` and any effective `2`-definable `H_Y` on a nonempty type `Y`, a map
`f : (Fin 2 → K) → (Fin 2 → K)` arises as the state component of an epimorphism
`Atm(AG(2, K), H_Y) → Atm(AG(2, K), H_Y)` iff `f` lies in `Aut(AG(2, K)) ≃* AΓL(2, K)`. -/
theorem stateAut_of_self_epi_ag2_iff {K : Type u} [Field K] (hK : (2 : ℕ∞) < ENat.card K)
    [Nonempty Y] {H_Y : Hypergraph Y}
    (hY_eff : IsEffective H_Y) (hY_p : HasPDefinableEdges H_Y 2)
    (f : (Fin 2 → K) → (Fin 2 → K)) :
    (∃ γ : AutomatonHom (ag2Hypergraph K) H_Y (ag2Hypergraph K) H_Y,
      γ.IsEpi ∧ ⇑γ.stateMap = f) ↔
    (∃ φ : HypergraphAut (ag2Hypergraph K), ⇑φ = f) := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨f_iso, hf_eq, -, -, -⟩ :=
      cor01planes_sound_forward (isPHypergraph_ag2Hypergraph K hK)
        (isPHypergraph_ag2Hypergraph K hK) hY_eff hY_eff hY_p γ hγ
    refine ⟨f_iso, funext fun x ↦ ?_⟩
    simpa only [HypergraphIso.toHom_apply] using congrFun (congrArg DFunLike.coe hf_eq) x
  · rintro ⟨φ, rfl⟩
    refine ⟨inducedAutomatonHom φ (HypergraphHom.id H_Y), ?_, ?_⟩
    · exact (inducedAutomatonHom_isEpi_of_section φ (HypergraphHom.id H_Y)
        (HypergraphHom.id H_Y) (HypergraphHom.comp_id _)).2
    · ext x i
      simp only [inducedAutomatonHom_stateMap, HypergraphIso.toHom_apply]

end SoundPlaneCorollaries

end Papers.arxiv_2606_19394
