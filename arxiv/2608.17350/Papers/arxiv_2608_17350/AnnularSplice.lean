module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Heejae Jung,
"A 15/31 Counterexample Family to the Albertson-Berman Conjecture",
arXiv:2608.17350 (v1), https://arxiv.org/abs/2608.17350v1.
Original paper copyright (c) 2026 Heejae Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2608_17350/README.md. -/

public import PaperLib.Combinatorics.PlanarExtremal.StellarTriangulation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Sphere Orientation Reversal and Two-Sphere Annular Splice

Develops combinatorial sphere reflection (`abReversePlanarRotation`) on
`SimpleGraph.PlanarRotation` and the two-sphere annular join (`abAnnularJoin`,
`abAnnularJoinPlanarRotation`) along oppositely oriented triangular faces of connected
sphere triangulations, replacing the two open boundary triangles with a six-face triangulated
cylinder while preserving genus zero, triangulation (`PlanarRotation.IsTriangularRotation`),
connectedness, and disjoint facial triangles.

## Main declarations

* **Sphere reflection (`abReversePlanarRotation`)**:
  `Papers.arxiv_2608_17350.orbitCount_rot_inv`,
  `Papers.arxiv_2608_17350.orbitCount_dartRev_mul_rot_inv`,
  `Papers.arxiv_2608_17350.abReversePlanarRotation`,
  `Papers.arxiv_2608_17350.abReversePlanarRotation_rot`,
  `Papers.arxiv_2608_17350.abReversePlanarRotation_abReversePlanarRotation`,
  `Papers.arxiv_2608_17350.orbitCount_facePerm_abReversePlanarRotation`,
  `Papers.arxiv_2608_17350.minimalPeriod_facePerm_abReversePlanarRotation`,
  `Papers.arxiv_2608_17350.isTriangularRotation_abReversePlanarRotation`,
  `Papers.arxiv_2608_17350.facePerm_three_abReversePlanarRotation_rot`.
* **Two-sphere annular join (`abAnnularJoin`)**:
  `Papers.arxiv_2608_17350.abAnnularCrossAdj`, `Papers.arxiv_2608_17350.abAnnularJoin`,
  `Papers.arxiv_2608_17350.abAnnularJoinInlEmbed`,
  `Papers.arxiv_2608_17350.abAnnularJoinInrEmbed`,
  `Papers.arxiv_2608_17350.connected_abAnnularJoin`,
  `Papers.arxiv_2608_17350.abAnnularJoinDartFromSum`,
  `Papers.arxiv_2608_17350.abAnnularJoinDartEquiv`,
  `Papers.arxiv_2608_17350.natCard_dart_abAnnularJoin`,
  `Papers.arxiv_2608_17350.ncard_edgeSet_abAnnularJoin`.
* **Annular rotation surgery (`abAnnularJoinPlanarRotation`)**:
  `Papers.arxiv_2608_17350.abAnnularJoinPlanarRotation`,
  `Papers.arxiv_2608_17350.isTriangularRotation_abAnnularJoinPlanarRotation`,
  `Papers.arxiv_2608_17350.orbitCount_facePerm_abAnnularJoinPlanarRotation`,
  `Papers.arxiv_2608_17350.abAnnularJoinInrDart`,
  `Papers.arxiv_2608_17350.facePerm_abAnnularJoinPlanarRotation_inrDart`,
  `Papers.arxiv_2608_17350.facePerm_three_abAnnularJoinPlanarRotation_inrDart`.

## Source correspondence

Corresponds to the annular cylinder surgery in Section 6 ("Annular amplification", lines 774–799,
Eqs. `\eqref{eq:annulusedges}` and `\eqref{eq:annulusfaces}`, and the inductive step of Lemma 6.2
`\label{lem:topology}`) of Heejae Jung, *A 15/31 Counterexample Family to the Albertson--Berman
Conjecture*, `arXiv:2608.17350v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17350

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Sphere Orientation Reversal (`abReversePlanarRotation`) -/

section ReversePlanarRotation

variable {V : Type*} {G : SimpleGraph V}

private lemma minimalPeriod_permCongr_local {α β : Type*} (e : α ≃ β) (σ : Perm α) (y : β) :
    Function.minimalPeriod (e.permCongr σ) y = Function.minimalPeriod σ (e.symm y) := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hz : e.permCongr (σ ^ n) = (e.permCongr σ) ^ n := by
    simpa only [Equiv.permCongrHom_coe] using map_pow e.permCongrHom σ n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, ← hz,
    Equiv.permCongr_apply]
  exact ⟨fun h ↦ e.injective (by rwa [e.apply_symm_apply]),
    fun h ↦ by rw [h, e.apply_symm_apply]⟩

private lemma minimalPeriod_perm_inv {α : Type*} (σ : Perm α) (x : α) :
    Function.minimalPeriod (σ⁻¹ : Perm α) x = Function.minimalPeriod σ x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hpow : ((σ⁻¹ : Perm α) ^ n) x = x ↔ (σ ^ n) x = x := by
    rw [inv_pow, Perm.inv_def]
    exact ⟨fun h ↦ by
        have h' := congrArg (σ ^ n) h; rw [Equiv.apply_symm_apply] at h'; exact h'.symm,
      fun h ↦ by
        have h' := congrArg (σ ^ n).symm h; rw [Equiv.symm_apply_apply] at h'; exact h'.symm⟩
  simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow] using hpow

/-- Inverting the vertex rotation `P.rot` preserves the number of vertex-rotation orbits. -/
theorem orbitCount_rot_inv (P : PlanarRotation G) :
    orbitCount P.rot⁻¹ = orbitCount P.rot :=
  Perm.orbitCount_inv P.rot

/-- Reversing the vertex rotation `P.rot` preserves the number of boundary face orbits:
`dartRev G * P.rot⁻¹ = (P.rot * dartRev G)⁻¹`, which has the same orbit count as
`P.facePerm = dartRev G * P.rot`. -/
theorem orbitCount_dartRev_mul_rot_inv (P : PlanarRotation G) :
    orbitCount (dartRev G * P.rot⁻¹) = orbitCount P.facePerm := by
  have hrev_inv : (dartRev G)⁻¹ = dartRev G := rfl
  have heq : dartRev G * P.rot⁻¹ = (P.rot * dartRev G)⁻¹ := by
    rw [mul_inv_rev, hrev_inv]
  rw [heq, Perm.orbitCount_inv, TauCeti.orbitCount_mul_comm]
  rfl

/-- Reflected genus-zero rotation system on `G`, obtained by inverting the cyclic dart order
around every vertex (`rot := P.rot⁻¹`). -/
@[expose]
def abReversePlanarRotation (P : PlanarRotation G) : PlanarRotation G where
  rot := P.rot⁻¹
  fst_rot := P.fst_rot_inv
  sameCycle_of_fst_eq d₁ d₂ h := Perm.sameCycle_inv.mpr (P.sameCycle_of_fst_eq d₁ d₂ h)
  euler_eq_two := by
    rw [orbitCount_rot_inv, orbitCount_dartRev_mul_rot_inv]
    exact P.euler_eq_two

/-- Definitional action of `abReversePlanarRotation` on the underlying vertex rotation `rot`. -/
@[simp, grind =]
theorem abReversePlanarRotation_rot (P : PlanarRotation G) :
    (abReversePlanarRotation P).rot = P.rot⁻¹ := rfl

/-- Reflecting a `PlanarRotation` twice recovers the original `PlanarRotation`. -/
@[simp, grind =]
theorem abReversePlanarRotation_abReversePlanarRotation (P : PlanarRotation G) :
    abReversePlanarRotation (abReversePlanarRotation P) = P := by
  cases P
  simp [abReversePlanarRotation]

/-- Sphere reflection preserves the number of faces (`orbitCount facePerm`). -/
@[simp, grind =]
theorem orbitCount_facePerm_abReversePlanarRotation (P : PlanarRotation G) :
    orbitCount (abReversePlanarRotation P).facePerm = orbitCount P.facePerm :=
  orbitCount_dartRev_mul_rot_inv P

/-- Under `abReversePlanarRotation P`, the face-cycle minimal period of any dart `d` equals the
minimal period of `d.symm` under `P.facePerm`. -/
theorem minimalPeriod_facePerm_abReversePlanarRotation (P : PlanarRotation G) (d : G.Dart) :
    Function.minimalPeriod (abReversePlanarRotation P).facePerm d =
      Function.minimalPeriod P.facePerm d.symm := by
  have hconj : (abReversePlanarRotation P).facePerm = (dartRev G).permCongr P.facePerm⁻¹ := by
    apply Equiv.ext
    intro x
    change dartRev G (P.rot⁻¹ x) = dartRev G ((dartRev G * P.rot)⁻¹ ((dartRev G).symm x))
    have hrev_inv : (dartRev G)⁻¹ = dartRev G := rfl
    rw [mul_inv_rev, hrev_inv]
    change dartRev G (P.rot⁻¹ x) = dartRev G (P.rot⁻¹ (dartRev G (dartRev G x)))
    rw [dartRev_involutive G x]
  rw [hconj, minimalPeriod_permCongr_local, minimalPeriod_perm_inv]
  rfl

/-- Sphere reflection preserves `PlanarRotation.IsTriangularRotation`. -/
theorem isTriangularRotation_abReversePlanarRotation {P : PlanarRotation G}
    (hP : P.IsTriangularRotation) :
    (abReversePlanarRotation P).IsTriangularRotation :=
  fun d ↦ (minimalPeriod_facePerm_abReversePlanarRotation P d).trans (hP d.symm)

/-- If `d` bounds a `3`-gon of `P` (`P.facePerm^3 d = d`), then `P.rot d` bounds the reversed
`3`-gon of `abReversePlanarRotation P`, swapping `(d.snd, (P.facePerm d).fst)`. -/
theorem facePerm_three_abReversePlanarRotation_rot (P : PlanarRotation G) {d : G.Dart}
    (htri : P.facePerm (P.facePerm (P.facePerm d)) = d) :
    let P' := abReversePlanarRotation P; let d' := P.rot d
    P'.facePerm (P'.facePerm (P'.facePerm d')) = d' ∧ d'.fst = d.fst ∧
      d'.snd = (P.facePerm d).fst ∧ (P'.facePerm d').fst = d.snd := by
  intro P' d'
  set d₁ := P.facePerm d; set d₂ := P.facePerm d₁
  have hrot_d₁ : P.rot d₁ = d₂.symm := by
    have h : (P.rot d₁).symm = d₂ := rfl; rw [← h, Dart.symm_symm]
  have hrot_d₂ : P.rot d₂ = d.symm := by
    have h : (P.rot d₂).symm = P.facePerm d₂ := rfl; rw [htri] at h; rw [← h, Dart.symm_symm]
  have hf1 : P'.facePerm d' = d.symm := by
    change (P.rot⁻¹ (P.rot d)).symm = d.symm; rw [Perm.inv_def, P.rot.symm_apply_apply]
  have hf2 : P'.facePerm d.symm = d₂.symm := by
    change (P.rot⁻¹ d.symm).symm = d₂.symm; rw [← hrot_d₂, Perm.inv_def, P.rot.symm_apply_apply]
  have hf3 : P'.facePerm d₂.symm = d' := by
    change (P.rot⁻¹ d₂.symm).symm = d'
    rw [← hrot_d₁, Perm.inv_def, P.rot.symm_apply_apply]
    have h : d₁ = (P.rot d).symm := rfl; change d₁.symm = P.rot d; rw [h, Dart.symm_symm]
  exact ⟨by rw [hf1, hf2, hf3], P.fst_rot d, rfl, by rw [hf1]; rfl⟩

end ReversePlanarRotation

/-! ### 2. Two-Sphere Annular Join Graph (`abAnnularJoin`) -/

section AnnularJoinGraph

private lemma natCard_dart_eq_two_mul_ncard_edgeSet {W : Type*} [Finite W] (H : SimpleGraph W) :
    Nat.card H.Dart = 2 * H.edgeSet.ncard := by
  cases nonempty_fintype W
  classical
  rw [Nat.card_eq_fintype_card, H.dart_card_eq_twice_card_edges, ← H.coe_edgeFinset,
    Set.ncard_coe_finset]

private lemma finite_dart_of_finite {W : Type*} [Finite W] (H : SimpleGraph W) :
    Finite H.Dart := by
  cases nonempty_fintype W
  classical
  exact inferInstance

variable {V₁ V₂ : Type*}

/-- Cross-edge adjacency predicate between ordered triples `u : Fin 3 → V₁` and `v : Fin 3 → V₂`,
encoding the six cylinder edges `u₀v₀, u₁v₀, u₁v₁, u₂v₁, u₂v₂, u₀v₂`. -/
@[expose]
def abAnnularCrossAdj (u : Fin 3 → V₁) (v : Fin 3 → V₂) (x : V₁) (y : V₂) : Prop :=
  (x = u 0 ∧ y = v 0) ∨ (x = u 1 ∧ y = v 0) ∨
    (x = u 1 ∧ y = v 1) ∨ (x = u 2 ∧ y = v 1) ∨
    (x = u 2 ∧ y = v 2) ∨ (x = u 0 ∧ y = v 2)

/-- Definitional expansion of `abAnnularCrossAdj`. -/
theorem abAnnularCrossAdj_def (u : Fin 3 → V₁) (v : Fin 3 → V₂) (x : V₁) (y : V₂) :
    abAnnularCrossAdj u v x y =
      ((x = u 0 ∧ y = v 0) ∨ (x = u 1 ∧ y = v 0) ∨
        (x = u 1 ∧ y = v 1) ∨ (x = u 2 ∧ y = v 1) ∨
        (x = u 2 ∧ y = v 2) ∨ (x = u 0 ∧ y = v 2)) := rfl

/-- Decidability of `abAnnularCrossAdj` on types with decidable equality. -/
instance instDecidableAbAnnularCrossAdj [DecidableEq V₁] [DecidableEq V₂]
    (u : Fin 3 → V₁) (v : Fin 3 → V₂) (x : V₁) (y : V₂) :
    Decidable (abAnnularCrossAdj u v x y) :=
  inferInstanceAs (Decidable ((x = u 0 ∧ y = v 0) ∨ _))

/-- If `abAnnularCrossAdj u v x y` holds, then `x` belongs to `Set.range u` and `y` belongs to
`Set.range v`. -/
theorem mem_range_of_abAnnularCrossAdj {u : Fin 3 → V₁} {v : Fin 3 → V₂} {x : V₁} {y : V₂}
    (h : abAnnularCrossAdj u v x y) :
    x ∈ Set.range u ∧ y ∈ Set.range v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Two-sphere *annular join* of `G₁ : SimpleGraph V₁` and `G₂ : SimpleGraph V₂` along ordered
triples `u : Fin 3 → V₁` and `v : Fin 3 → V₂`, keeping all edges of `G₁` on `Sum.inl`, all edges of
`G₂` on `Sum.inr`, and adding the six cross-edges `abAnnularCrossAdj u v`. -/
@[expose]
def abAnnularJoin (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : Fin 3 → V₁) (v : Fin 3 → V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj | Sum.inl x₁, Sum.inl y₁ => G₁.Adj x₁ y₁ | Sum.inr x₂, Sum.inr y₂ => G₂.Adj x₂ y₂
      | Sum.inl x₁, Sum.inr y₂ => abAnnularCrossAdj u v x₁ y₂
      | Sum.inr x₂, Sum.inl y₁ => abAnnularCrossAdj u v y₁ x₂
  symm := ⟨by rintro (x₁ | x₂) (y₁ | y₂) h; exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by rintro (x₁ | x₂) h; exacts [G₁.loopless.irrefl x₁ h, G₂.loopless.irrefl x₂ h]⟩

/-- Definitional expansion of `abAnnularJoin`. -/
theorem abAnnularJoin_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : Fin 3 → V₁) (v : Fin 3 → V₂) :
    abAnnularJoin G₁ G₂ u v = SimpleGraph.mk
      (fun | Sum.inl x₁, Sum.inl y₁ => G₁.Adj x₁ y₁ | Sum.inr x₂, Sum.inr y₂ => G₂.Adj x₂ y₂
           | Sum.inl x₁, Sum.inr y₂ => abAnnularCrossAdj u v x₁ y₂
           | Sum.inr x₂, Sum.inl y₁ => abAnnularCrossAdj u v y₁ x₂)
      ⟨by rintro (x₁ | x₂) (y₁ | y₂) h; exacts [h.symm, h, h, h.symm]⟩
      ⟨by rintro (x₁ | x₂) h; exacts [G₁.loopless.irrefl x₁ h, G₂.loopless.irrefl x₂ h]⟩ := rfl

@[simp, grind =] theorem abAnnularJoin_adj_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} {x₁ y₁ : V₁} :
    (abAnnularJoin G₁ G₂ u v).Adj (Sum.inl x₁) (Sum.inl y₁) ↔ G₁.Adj x₁ y₁ := Iff.rfl

@[simp, grind =] theorem abAnnularJoin_adj_inr_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} {x₂ y₂ : V₂} :
    (abAnnularJoin G₁ G₂ u v).Adj (Sum.inr x₂) (Sum.inr y₂) ↔ G₂.Adj x₂ y₂ := Iff.rfl

@[simp, grind =] theorem abAnnularJoin_adj_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} {x₁ : V₁} {y₂ : V₂} :
    (abAnnularJoin G₁ G₂ u v).Adj (Sum.inl x₁) (Sum.inr y₂) ↔ abAnnularCrossAdj u v x₁ y₂ := Iff.rfl

@[simp, grind =] theorem abAnnularJoin_adj_inr_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} {x₂ : V₂} {y₁ : V₁} :
    (abAnnularJoin G₁ G₂ u v).Adj (Sum.inr x₂) (Sum.inl y₁) ↔ abAnnularCrossAdj u v y₁ x₂ := Iff.rfl

/-- Decidable adjacency instance for `abAnnularJoin`. -/
instance instDecidableRelAbAnnularJoinAdj [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (u : Fin 3 → V₁) (v : Fin 3 → V₂) : DecidableRel (abAnnularJoin G₁ G₂ u v).Adj := by
  rintro (x₁ | x₂) (y₁ | y₂)
  exacts [inferInstanceAs (Decidable (G₁.Adj x₁ y₁)),
    inferInstanceAs (Decidable (abAnnularCrossAdj u v x₁ y₂)),
    inferInstanceAs (Decidable (abAnnularCrossAdj u v y₁ x₂)),
    inferInstanceAs (Decidable (G₂.Adj x₂ y₂))]

/-- Induced graph embedding of `G₁` into the left summand of `abAnnularJoin G₁ G₂ u v`. -/
@[expose] def abAnnularJoinInlEmbed (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : Fin 3 → V₁) (v : Fin 3 → V₂) : G₁ ↪g abAnnularJoin G₁ G₂ u v :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩

/-- Induced graph embedding of `G₂` into the right summand of `abAnnularJoin G₁ G₂ u v`. -/
@[expose] def abAnnularJoinInrEmbed (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : Fin 3 → V₁) (v : Fin 3 → V₂) : G₂ ↪g abAnnularJoin G₁ G₂ u v :=
  ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩

/-- The annular join of two connected simple graphs is connected (linked via `u 0 ~ v 0`). -/
theorem connected_abAnnularJoin {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (abAnnularJoin G₁ G₂ u v).Connected := by
  have hreach : ∀ z : V₁ ⊕ V₂, (abAnnularJoin G₁ G₂ u v).Reachable (Sum.inl (u 0)) z := by
    rintro (x₁ | y₂)
    · exact (h₁.preconnected (u 0) x₁).map (abAnnularJoinInlEmbed G₁ G₂ u v).toHom
    · exact (Adj.reachable (Or.inl ⟨rfl, rfl⟩)).trans
        ((h₂.preconnected (v 0) y₂).map (abAnnularJoinInrEmbed G₁ G₂ u v).toHom)
  exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨Sum.inl (u 0)⟩⟩

/-- Explicit constructor mapping `(G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12` to darts of
`abAnnularJoin G₁ G₂ u v`, where `0..5` index `V₁ → V₂` cross-darts and `6..11` their reversals. -/
@[expose] def abAnnularJoinDartFromSum {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} :
    ((G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12) → (abAnnularJoin G₁ G₂ u v).Dart
  | Sum.inl (Sum.inl d₁) => ⟨(Sum.inl d₁.fst, Sum.inl d₁.snd), d₁.adj⟩
  | Sum.inl (Sum.inr d₂) => ⟨(Sum.inr d₂.fst, Sum.inr d₂.snd), d₂.adj⟩
  | Sum.inr 0 => ⟨(Sum.inl (u 0), Sum.inr (v 0)), Or.inl ⟨rfl, rfl⟩⟩
  | Sum.inr 1 => ⟨(Sum.inl (u 1), Sum.inr (v 0)), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | Sum.inr 2 => ⟨(Sum.inl (u 1), Sum.inr (v 1)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  | Sum.inr 3 => ⟨(Sum.inl (u 2), Sum.inr (v 1)), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  | Sum.inr 4 =>
      ⟨(Sum.inl (u 2), Sum.inr (v 2)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  | Sum.inr 5 =>
      ⟨(Sum.inl (u 0), Sum.inr (v 2)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  | Sum.inr 6 => ⟨(Sum.inr (v 0), Sum.inl (u 0)), Or.inl ⟨rfl, rfl⟩⟩
  | Sum.inr 7 => ⟨(Sum.inr (v 0), Sum.inl (u 1)), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | Sum.inr 8 => ⟨(Sum.inr (v 1), Sum.inl (u 1)), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  | Sum.inr 9 => ⟨(Sum.inr (v 1), Sum.inl (u 2)), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  | Sum.inr 10 =>
      ⟨(Sum.inr (v 2), Sum.inl (u 2)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  | Sum.inr 11 =>
      ⟨(Sum.inr (v 2), Sum.inl (u 0)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩

/-- Forward map of `abAnnularJoinDartEquiv`. -/
@[expose] def abAnnularJoinDartToSum [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u : Fin 3 → V₁} {v : Fin 3 → V₂} :
    (abAnnularJoin G₁ G₂ u v).Dart → (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12
  | ⟨(Sum.inl x₁, Sum.inl y₁), h⟩ => Sum.inl (Sum.inl ⟨(x₁, y₁), h⟩)
  | ⟨(Sum.inr x₂, Sum.inr y₂), h⟩ => Sum.inl (Sum.inr ⟨(x₂, y₂), h⟩)
  | ⟨(Sum.inl x₁, Sum.inr y₂), _⟩ => Sum.inr
      (if x₁ = u 0 then (if y₂ = v 0 then 0 else 5)
       else if x₁ = u 1 then (if y₂ = v 0 then 1 else 2) else (if y₂ = v 1 then 3 else 4))
  | ⟨(Sum.inr x₂, Sum.inl y₁), _⟩ => Sum.inr
      (if y₁ = u 0 then (if x₂ = v 0 then 6 else 11)
       else if y₁ = u 1 then (if x₂ = v 0 then 7 else 8) else (if x₂ = v 1 then 9 else 10))

/-- Canonical equivalence `(abAnnularJoin G₁ G₂ u v).Dart ≃ (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12` when the
port triples `u` and `v` are injective. -/
@[expose] def abAnnularJoinDartEquiv [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (abAnnularJoin G₁ G₂ u v).Dart ≃ (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12 where
  toFun := abAnnularJoinDartToSum
  invFun := abAnnularJoinDartFromSum
  left_inv := by
    have hu01 := hu.ne (by decide : (0 : Fin 3) ≠ 1)
    have hu02 := hu.ne (by decide : (0 : Fin 3) ≠ 2)
    have hu12 := hu.ne (by decide : (1 : Fin 3) ≠ 2)
    have hv01 := hv.ne (by decide : (0 : Fin 3) ≠ 1)
    have hv02 := hv.ne (by decide : (0 : Fin 3) ≠ 2)
    have hv12 := hv.ne (by decide : (1 : Fin 3) ≠ 2)
    rintro ⟨⟨x₁ | x₂, y₁ | y₂⟩, h⟩
    · rfl
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [abAnnularJoinDartToSum, abAnnularJoinDartFromSum,
          hu01.symm, hu02.symm, hu12.symm, hv01.symm, hv02.symm, hv12.symm]
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [abAnnularJoinDartToSum, abAnnularJoinDartFromSum,
          hu01.symm, hu02.symm, hu12.symm, hv01.symm, hv02.symm, hv12.symm]
    · rfl
  right_inv := by
    have hu01 := hu.ne (by decide : (0 : Fin 3) ≠ 1)
    have hu02 := hu.ne (by decide : (0 : Fin 3) ≠ 2)
    have hu12 := hu.ne (by decide : (1 : Fin 3) ≠ 2)
    have hv01 := hv.ne (by decide : (0 : Fin 3) ≠ 1)
    have hv02 := hv.ne (by decide : (0 : Fin 3) ≠ 2)
    have hv12 := hv.ne (by decide : (1 : Fin 3) ≠ 2)
    rintro ((d₁ | d₂) | i)
    · cases d₁; rfl
    · cases d₂; rfl
    · fin_cases i <;> simp [abAnnularJoinDartToSum, abAnnularJoinDartFromSum,
        hu01.symm, hu02.symm, hu12.symm, hv01.symm, hv02.symm, hv12.symm]

@[simp, grind =]
theorem abAnnularJoinDartEquiv_symm_apply [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (s : (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12) :
    (abAnnularJoinDartEquiv (G₁ := G₁) (G₂ := G₂) hu hv).symm s =
      abAnnularJoinDartFromSum s := rfl

/-- When `u` and `v` are injective on finite vertex types, `abAnnularJoin G₁ G₂ u v` has
`Nat.card G₁.Dart + Nat.card G₂.Dart + 12` darts. -/
theorem natCard_dart_abAnnularJoin [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Nat.card (abAnnularJoin G₁ G₂ u v).Dart = Nat.card G₁.Dart + Nat.card G₂.Dart + 12 := by
  let instDecEqV1 : DecidableEq V₁ := Classical.decEq V₁
  let instDecEqV2 : DecidableEq V₂ := Classical.decEq V₂
  let instFiniteDart1 : Finite G₁.Dart := finite_dart_of_finite G₁
  let instFiniteDart2 : Finite G₂.Dart := finite_dart_of_finite G₂
  rw [Nat.card_congr (abAnnularJoinDartEquiv (G₁ := G₁) (G₂ := G₂) hu hv),
    Nat.card_sum, Nat.card_sum, Nat.card_fin]

/-- When `u` and `v` are injective on finite vertex types, `abAnnularJoin G₁ G₂ u v` adds `6`
edges: `|E(G₁ ⋈ G₂)| = |E(G₁)| + |E(G₂)| + 6`. -/
theorem ncard_edgeSet_abAnnularJoin [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (abAnnularJoin G₁ G₂ u v).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard + 6 := by
  have hd := natCard_dart_abAnnularJoin (G₁ := G₁) (G₂ := G₂) hu hv
  rw [natCard_dart_eq_two_mul_ncard_edgeSet (abAnnularJoin G₁ G₂ u v),
    natCard_dart_eq_two_mul_ncard_edgeSet G₁,
    natCard_dart_eq_two_mul_ncard_edgeSet G₂] at hd
  omega

end AnnularJoinGraph

/-! ### 3. Two-Sphere Annular Rotation Surgery (`abAnnularJoinPlanarRotation`) -/

section AnnularJoinRotation

private def fin12Rev : Perm (Fin 12) where
  toFun i := ⟨(i.val + 6) % 12, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val + 6) % 12, Nat.mod_lt _ (by decide)⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma dartRev_abAnnularJoin_symm {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    dartRev (abAnnularJoin G₁ G₂ u v) =
      (abAnnularJoinDartEquiv hu hv).symm.permCongr
        (Perm.sumCongr (Perm.sumCongr (dartRev G₁) (dartRev G₂)) fin12Rev) := by
  let ed := abAnnularJoinDartEquiv (G₁ := G₁) (G₂ := G₂) hu hv
  have hu01 := hu.ne (by decide : (0 : Fin 3) ≠ 1)
  have hu02 := hu.ne (by decide : (0 : Fin 3) ≠ 2)
  have hu12 := hu.ne (by decide : (1 : Fin 3) ≠ 2)
  have hv01 := hv.ne (by decide : (0 : Fin 3) ≠ 1)
  have hv02 := hv.ne (by decide : (0 : Fin 3) ≠ 2)
  have hv12 := hv.ne (by decide : (1 : Fin 3) ≠ 2)
  apply ed.permCongr.injective; apply Equiv.ext; rintro ((d₁ | d₂) | i)
  · cases d₁; rfl
  · cases d₂; rfl
  · fin_cases i <;>
      simp [ed, abAnnularJoinDartEquiv, abAnnularJoinDartToSum, abAnnularJoinDartFromSum,
        Dart.symm, fin12Rev, hu01.symm, hu02.symm, hu12.symm, hv01.symm, hv02.symm, hv12.symm]

private lemma triangle_of_facePerm_three_local {V : Type*} {G : SimpleGraph V}
    (P : G.PlanarRotation) {d₀ : G.Dart}
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀) :
    let d₁ := P.facePerm d₀; let d₂ := P.facePerm d₁
    d₂.fst = d₀.snd ∧ d₀.fst ≠ d₀.snd ∧ d₀.snd ≠ d₁.fst ∧ d₁.fst ≠ d₀.fst ∧
      d₀ ≠ d₁ ∧ d₁ ≠ d₂ ∧ d₀ ≠ d₂ := by
  intro d₁ d₂
  have hsnd₂ : d₀.snd = d₂.fst := by have h := P.facePerm_snd d₂; rwa [htri] at h
  have h01 := d₀.adj.ne; have h10 := (P.facePerm_snd d₀ ▸ d₁.adj).ne
  have h21 := (hsnd₂ ▸ (P.facePerm_snd d₁ ▸ d₂.adj)).ne
  exact ⟨hsnd₂.symm, h01, h21, h10,
    fun h ↦ h10 (congrArg (fun x : G.Dart ↦ x.fst) h).symm,
    fun h ↦ h21 (hsnd₂.trans (congrArg (fun x : G.Dart ↦ x.fst) h).symm),
    fun h ↦ h01 ((congrArg (fun x : G.Dart ↦ x.fst) h).trans hsnd₂.symm)⟩

private lemma injective_of_pairwise_ne_fin3 {V : Type*} {x : Fin 3 → V}
    (h01 : x 0 ≠ x 1) (h12 : x 1 ≠ x 2) (h20 : x 2 ≠ x 0) : Function.Injective x := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij h01 | exact absurd hij h01.symm |
      exact absurd hij h12 | exact absurd hij h12.symm |
      exact absurd hij h20 | exact absurd hij h20.symm

private lemma annularJoin_hu_hv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {P₁ : PlanarRotation G₁} {P₂ : PlanarRotation G₂} {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    {d₁ : G₁.Dart} (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2) :
    Function.Injective u ∧ Function.Injective v := by
  obtain ⟨_, ha02, ha21, ha10, _, _, _⟩ := triangle_of_facePerm_three_local P₁ htri₁
  obtain ⟨_, hb01, hb12, hb20, _, _, _⟩ := triangle_of_facePerm_three_local P₂ htri₂
  exact ⟨injective_of_pairwise_ne_fin3 (hu₀ ▸ hu₁ ▸ ha10.symm) (hu₁ ▸ hu₂ ▸ ha21.symm)
      (hu₂ ▸ hu₀ ▸ ha02.symm),
    injective_of_pairwise_ne_fin3 (hv₀ ▸ hv₁ ▸ hb01) (hv₁ ▸ hv₂ ▸ hb12) (hv₂ ▸ hv₀ ▸ hb20)⟩

private noncomputable def annularSumRotFwd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    (d₁ : G₁.Dart) (d₂ : G₂.Dart)
    (s : (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12) : (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12 :=
  let _instDecEqDart1 : DecidableEq G₁.Dart := Classical.decEq G₁.Dart
  let _instDecEqDart2 : DecidableEq G₂.Dart := Classical.decEq G₂.Dart
  let a₀ := d₁; let a₁ := P₁.facePerm a₀; let a₂ := P₁.facePerm a₁
  let b₀ := d₂; let b₂ := P₂.facePerm b₀; let b₁ := P₂.facePerm b₂
  match s with
  | Sum.inl (Sum.inl e₁) =>
      if e₁ = a₀ then Sum.inr 5 else if e₁ = a₁ then Sum.inr 1
      else if e₁ = a₂ then Sum.inr 3 else Sum.inl (Sum.inl (P₁.rot e₁))
  | Sum.inl (Sum.inr e₂) =>
      if e₂ = b₀ then Sum.inr 7 else if e₂ = b₁ then Sum.inr 9
      else if e₂ = b₂ then Sum.inr 11 else Sum.inl (Sum.inr (P₂.rot e₂))
  | Sum.inr 0 => Sum.inl (Sum.inl (P₁.rot a₀)) | Sum.inr 1 => Sum.inr 2
  | Sum.inr 2 => Sum.inl (Sum.inl (P₁.rot a₁)) | Sum.inr 3 => Sum.inr 4
  | Sum.inr 4 => Sum.inl (Sum.inl (P₁.rot a₂)) | Sum.inr 5 => Sum.inr 0
  | Sum.inr 6 => Sum.inl (Sum.inr (P₂.rot b₀)) | Sum.inr 7 => Sum.inr 6
  | Sum.inr 8 => Sum.inl (Sum.inr (P₂.rot b₁)) | Sum.inr 9 => Sum.inr 8
  | Sum.inr 10 => Sum.inl (Sum.inr (P₂.rot b₂)) | Sum.inr 11 => Sum.inr 10

private noncomputable def annularSumRotBwd {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    (d₁ : G₁.Dart) (d₂ : G₂.Dart)
    (s : (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12) : (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12 :=
  let _instDecEqDart1 : DecidableEq G₁.Dart := Classical.decEq G₁.Dart
  let _instDecEqDart2 : DecidableEq G₂.Dart := Classical.decEq G₂.Dart
  let a₀ := d₁; let a₁ := P₁.facePerm a₀; let a₂ := P₁.facePerm a₁
  let b₀ := d₂; let b₂ := P₂.facePerm b₀; let b₁ := P₂.facePerm b₂
  match s with
  | Sum.inl (Sum.inl e₁) =>
      if e₁ = P₁.rot a₀ then Sum.inr 0 else if e₁ = P₁.rot a₁ then Sum.inr 2
      else if e₁ = P₁.rot a₂ then Sum.inr 4 else Sum.inl (Sum.inl (P₁.rot.symm e₁))
  | Sum.inl (Sum.inr e₂) =>
      if e₂ = P₂.rot b₀ then Sum.inr 6 else if e₂ = P₂.rot b₁ then Sum.inr 8
      else if e₂ = P₂.rot b₂ then Sum.inr 10 else Sum.inl (Sum.inr (P₂.rot.symm e₂))
  | Sum.inr 0 => Sum.inr 5 | Sum.inr 1 => Sum.inl (Sum.inl a₁)
  | Sum.inr 2 => Sum.inr 1 | Sum.inr 3 => Sum.inl (Sum.inl a₂)
  | Sum.inr 4 => Sum.inr 3 | Sum.inr 5 => Sum.inl (Sum.inl a₀)
  | Sum.inr 6 => Sum.inr 7 | Sum.inr 7 => Sum.inl (Sum.inr b₀)
  | Sum.inr 8 => Sum.inr 9 | Sum.inr 9 => Sum.inl (Sum.inr b₁)
  | Sum.inr 10 => Sum.inr 11 | Sum.inr 11 => Sum.inl (Sum.inr b₂)

private noncomputable def annularSumRot {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    {d₁ : G₁.Dart} {d₂ : G₂.Dart}
    (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂) :
    Perm ((G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12) where
  toFun := annularSumRotFwd P₁ P₂ d₁ d₂
  invFun := annularSumRotBwd P₁ P₂ d₁ d₂
  left_inv := by
    obtain ⟨_, _, _, _, ha01, ha12, ha02⟩ := triangle_of_facePerm_three_local P₁ htri₁
    obtain ⟨_, _, _, _, hb02, hb21, hb01⟩ := triangle_of_facePerm_three_local P₂ htri₂
    have hra01 := P₁.rot.injective.ne ha01; have hra12 := P₁.rot.injective.ne ha12
    have hra02 := P₁.rot.injective.ne ha02; have hrb01 := P₂.rot.injective.ne hb01
    have hrb12 := P₂.rot.injective.ne hb21.symm; have hrb02 := P₂.rot.injective.ne hb02
    rintro ((e₁ | e₂) | i)
    · dsimp only [annularSumRotFwd]
      by_cases he0 : e₁ = d₁
      · subst he0; rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right he0]; by_cases he1 : e₁ = P₁.facePerm d₁
        · subst he1; rw [ite_eq_left rfl]; rfl
        · rw [ite_eq_right he1]; by_cases he2 : e₁ = P₁.facePerm (P₁.facePerm d₁)
          · subst he2; rw [ite_eq_left rfl]; rfl
          · rw [ite_eq_right he2]; dsimp only [annularSumRotBwd]
            rw [ite_eq_right (P₁.rot.injective.ne he0), ite_eq_right (P₁.rot.injective.ne he1),
              ite_eq_right (P₁.rot.injective.ne he2), P₁.rot.symm_apply_apply]
    · dsimp only [annularSumRotFwd]
      by_cases he0 : e₂ = d₂
      · subst he0; rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right he0]; by_cases he1 : e₂ = P₂.facePerm (P₂.facePerm d₂)
        · subst he1; rw [ite_eq_left rfl]; rfl
        · rw [ite_eq_right he1]; by_cases he2 : e₂ = P₂.facePerm d₂
          · subst he2; rw [ite_eq_left rfl]; rfl
          · rw [ite_eq_right he2]; dsimp only [annularSumRotBwd]
            rw [ite_eq_right (P₂.rot.injective.ne he0), ite_eq_right (P₂.rot.injective.ne he1),
              ite_eq_right (P₂.rot.injective.ne he2), P₂.rot.symm_apply_apply]
    · fin_cases i <;> dsimp only [annularSumRotFwd, annularSumRotBwd] <;>
        repeat (first | rw [ite_eq_left rfl] | rw [ite_eq_right hra01.symm] |
          rw [ite_eq_right hra02.symm] | rw [ite_eq_right hra12.symm] |
          rw [ite_eq_right hrb01.symm] | rw [ite_eq_right hrb02.symm] |
          rw [ite_eq_right hrb12.symm])
      all_goals rfl
  right_inv := by
    obtain ⟨_, _, _, _, ha01, ha12, ha02⟩ := triangle_of_facePerm_three_local P₁ htri₁
    obtain ⟨_, _, _, _, hb02, hb21, hb01⟩ := triangle_of_facePerm_three_local P₂ htri₂
    rintro ((e₁ | e₂) | i)
    · dsimp only [annularSumRotBwd]
      by_cases he0 : e₁ = P₁.rot d₁
      · subst he0; rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right he0]; by_cases he1 : e₁ = P₁.rot (P₁.facePerm d₁)
        · subst he1; rw [ite_eq_left rfl]; rfl
        · rw [ite_eq_right he1]; by_cases he2 : e₁ = P₁.rot (P₁.facePerm (P₁.facePerm d₁))
          · subst he2; rw [ite_eq_left rfl]; rfl
          · rw [ite_eq_right he2]
            have hs : ∀ x, e₁ ≠ P₁.rot x → P₁.rot.symm e₁ ≠ x :=
              fun _ hne h ↦ hne (by rw [← h, P₁.rot.apply_symm_apply])
            dsimp only [annularSumRotFwd]
            rw [ite_eq_right (hs _ he0), ite_eq_right (hs _ he1), ite_eq_right (hs _ he2),
              P₁.rot.apply_symm_apply]
    · dsimp only [annularSumRotBwd]
      by_cases he0 : e₂ = P₂.rot d₂
      · subst he0; rw [ite_eq_left rfl]; rfl
      · rw [ite_eq_right he0]; by_cases he1 : e₂ = P₂.rot (P₂.facePerm (P₂.facePerm d₂))
        · subst he1; rw [ite_eq_left rfl]; rfl
        · rw [ite_eq_right he1]; by_cases he2 : e₂ = P₂.rot (P₂.facePerm d₂)
          · subst he2; rw [ite_eq_left rfl]; rfl
          · rw [ite_eq_right he2]
            have hs : ∀ x, e₂ ≠ P₂.rot x → P₂.rot.symm e₂ ≠ x :=
              fun _ hne h ↦ hne (by rw [← h, P₂.rot.apply_symm_apply])
            dsimp only [annularSumRotFwd]
            rw [ite_eq_right (hs _ he0), ite_eq_right (hs _ he1), ite_eq_right (hs _ he2),
              P₂.rot.apply_symm_apply]
    · fin_cases i <;> dsimp only [annularSumRotBwd, annularSumRotFwd] <;>
        repeat (first | rw [ite_eq_left rfl] | rw [ite_eq_right ha01.symm] |
          rw [ite_eq_right ha02.symm] | rw [ite_eq_right ha12.symm] |
          rw [ite_eq_right hb01.symm] | rw [ite_eq_right hb02.symm] |
          rw [ite_eq_right hb21])
      all_goals rfl

private lemma annularSumRot_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂) {d₁ : G₁.Dart} {d₂ : G₂.Dart}
    (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂) :
    let R := annularSumRot P₁ P₂ htri₁ htri₂
    let a₀ := d₁; let a₁ := P₁.facePerm a₀; let a₂ := P₁.facePerm a₁
    let b₀ := d₂; let b₂ := P₂.facePerm b₀; let b₁ := P₂.facePerm b₂
    R (Sum.inl (Sum.inl a₀)) = Sum.inr 5 ∧ R (Sum.inr 5) = Sum.inr 0 ∧
      R (Sum.inr 0) = Sum.inl (Sum.inl (P₁.rot a₀)) ∧ R (Sum.inl (Sum.inl a₁)) = Sum.inr 1 ∧
      R (Sum.inr 1) = Sum.inr 2 ∧ R (Sum.inr 2) = Sum.inl (Sum.inl (P₁.rot a₁)) ∧
      R (Sum.inl (Sum.inl a₂)) = Sum.inr 3 ∧ R (Sum.inr 3) = Sum.inr 4 ∧
      R (Sum.inr 4) = Sum.inl (Sum.inl (P₁.rot a₂)) ∧ R (Sum.inl (Sum.inr b₀)) = Sum.inr 7 ∧
      R (Sum.inr 7) = Sum.inr 6 ∧ R (Sum.inr 6) = Sum.inl (Sum.inr (P₂.rot b₀)) ∧
      R (Sum.inl (Sum.inr b₁)) = Sum.inr 9 ∧ R (Sum.inr 9) = Sum.inr 8 ∧
      R (Sum.inr 8) = Sum.inl (Sum.inr (P₂.rot b₁)) ∧ R (Sum.inl (Sum.inr b₂)) = Sum.inr 11 ∧
      R (Sum.inr 11) = Sum.inr 10 ∧ R (Sum.inr 10) = Sum.inl (Sum.inr (P₂.rot b₂)) ∧
      (∀ e₁ : G₁.Dart, e₁ ≠ a₀ → e₁ ≠ a₁ → e₁ ≠ a₂ →
        R (Sum.inl (Sum.inl e₁)) = Sum.inl (Sum.inl (P₁.rot e₁))) ∧
      (∀ e₂ : G₂.Dart, e₂ ≠ b₀ → e₂ ≠ b₁ → e₂ ≠ b₂ →
        R (Sum.inl (Sum.inr e₂)) = Sum.inl (Sum.inr (P₂.rot e₂))) := by
  obtain ⟨_, _, _, _, ha01, ha12, ha02⟩ := triangle_of_facePerm_three_local P₁ htri₁
  obtain ⟨_, _, _, _, hb02, hb21, hb01⟩ := triangle_of_facePerm_three_local P₂ htri₂
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl,
    ?_, ?_⟩
  · dsimp only [annularSumRot, Equiv.coe_fn_mk, annularSumRotFwd]; rw [ite_eq_left rfl]
  · dsimp only [annularSumRot, Equiv.coe_fn_mk, annularSumRotFwd]
    rw [ite_eq_right ha01.symm, ite_eq_left rfl]
  · dsimp only [annularSumRot, Equiv.coe_fn_mk, annularSumRotFwd]
    rw [ite_eq_right ha02.symm, ite_eq_right ha12.symm, ite_eq_left rfl]
  · dsimp only [annularSumRot, Equiv.coe_fn_mk, annularSumRotFwd]; rw [ite_eq_left rfl]
  · dsimp only [annularSumRot, Equiv.coe_fn_mk, annularSumRotFwd]
    rw [ite_eq_right hb01.symm, ite_eq_left rfl]
  · dsimp only [annularSumRot, Equiv.coe_fn_mk, annularSumRotFwd]
    rw [ite_eq_right hb02.symm, ite_eq_right hb21, ite_eq_left rfl]
  · intro e₁ he0 he1 he2; dsimp only [annularSumRot, Equiv.coe_fn_mk, annularSumRotFwd]
    rw [ite_eq_right he0, ite_eq_right he1, ite_eq_right he2]
  · intro e₂ he0 he1 he2; dsimp only [annularSumRot, Equiv.coe_fn_mk, annularSumRotFwd]
    rw [ite_eq_right he0, ite_eq_right he1, ite_eq_right he2]

private lemma sameCycle_map_of_step {α β : Type*} {σ : Perm α} {τ : Perm β} (f : α → β)
    (hstep : ∀ a : α, τ.SameCycle (f a) (f (σ a))) (x y : α) (hxy : σ.SameCycle x y) :
    τ.SameCycle (f x) (f y) := by
  have hinv : ∀ a : α, τ.SameCycle (f a) (f (σ⁻¹ a)) := fun a ↦ by
    have h := (hstep (σ⁻¹ a)).symm; rwa [Perm.inv_def, σ.apply_symm_apply] at h
  have hz : ∀ k : ℤ, τ.SameCycle (f x) (f ((σ ^ k) x)) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      have hpow : σ ^ ((k : ℤ) + 1) = σ * σ ^ (k : ℤ) := by rw [add_comm, zpow_add, zpow_one]
      rw [hpow, Perm.mul_apply]; exact ih.trans (hstep ((σ ^ (k : ℤ)) x))
    | pred k ih =>
      have hpow : σ ^ (-(k : ℤ) - 1) = σ⁻¹ * σ ^ (-(k : ℤ)) := by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      rw [hpow, Perm.mul_apply]; exact ih.trans (hinv ((σ ^ (-(k : ℤ))) x))
  obtain ⟨k, rfl⟩ := hxy; exact hz k

private lemma minimalPeriod_eq_three_of_step_local {α : Type*} {σ : Perm α} {x y z : α}
    (hxy : σ x = y) (hyz : σ y = z) (hzx : σ z = x) (hne : x ≠ y) :
    Function.minimalPeriod σ x = 3 := by
  have hper : Function.IsPeriodicPt σ 3 x := by change σ (σ (σ x)) = x; rw [hxy, hyz, hzx]
  have hdvd : Function.minimalPeriod σ x ∣ 3 := hper.minimalPeriod_dvd
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hper⟩
  have hne1 : Function.minimalPeriod σ x ≠ 1 := fun h1 ↦ by
    have hfix : (σ ^ Function.minimalPeriod σ x) x = x := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
    rw [h1, pow_one] at hfix; exact hne (hfix.symm.trans hxy)
  have hle : Function.minimalPeriod σ x ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : Function.minimalPeriod σ x = 2 ∨ Function.minimalPeriod σ x = 3) with h2 | h3
  · exfalso; rw [h2] at hdvd; omega
  · exact h3

private lemma three_mul_orbitCount_of_minimalPeriod_three {α : Type*} [Finite α] {σ : Perm α}
    (hmp : ∀ x : α, Function.minimalPeriod σ x = 3) : 3 * orbitCount σ = Nat.card α := by
  cases nonempty_fintype α; classical
  let instFintypeQuot : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid σ)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hfib : ∀ q : Quotient (SameCycle.setoid σ),
      (Finset.univ.filter fun x : α ↦ Quotient.mk (SameCycle.setoid σ) x = q).card = 3 := fun q ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    set m := Function.minimalPeriod σ x; have hm : m = 3 := hmp x
    let img : Finset α := (Finset.range m).image (fun i ↦ (σ ^ i) x)
    have hinj : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m, (σ ^ a) x = (σ ^ b) x → a = b :=
      fun a ha b hb hab ↦ Function.iterate_injOn_Iio_minimalPeriod
        (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) (by simpa only [Perm.coe_pow] using hab)
    have heq : Finset.univ.filter (fun y : α ↦ Quotient.mk (SameCycle.setoid σ) y = ⟦x⟧) = img := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, img,
        Finset.mem_image, Finset.mem_range]
      refine ⟨fun hsc ↦ ?_,
        fun ⟨i, _, hi⟩ ↦ hi ▸ Perm.SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]⟩⟩
      obtain ⟨r, rfl⟩ := (Perm.SameCycle.symm hsc).exists_nat_pow_eq
      refine ⟨r % m, Nat.mod_lt r (by omega), ?_⟩
      simpa only [Perm.coe_pow] using
        Function.iterate_mod_minimalPeriod_eq (f := σ) (x := x) (n := r)
    rw [heq, Finset.card_image_of_injOn hinj, Finset.card_range, hm]
  rw [Finset.card_univ, Finset.sum_congr rfl fun q _ ↦ hfib q, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  rw [orbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm]; exact hsum.symm

private lemma minimalPeriod_untouched_of_step {α β : Type*} {σ : Perm α} {τ : Perm β}
    {f : α → β} (hf : Function.Injective f) {x₀ x₁ x₂ e : α}
    (h1 : σ x₀ = x₁) (h2 : σ x₁ = x₂) (h3 : σ x₂ = x₀)
    (hstep : ∀ a : α, a ≠ x₀ → a ≠ x₁ → a ≠ x₂ → τ (f a) = f (σ a))
    (he0 : e ≠ x₀) (he1 : e ≠ x₁) (he2 : e ≠ x₂) :
    Function.minimalPeriod τ (f e) = Function.minimalPeriod σ e := by
  have hpow : ∀ n : ℕ, (τ ^ n) (f e) = f ((σ ^ n) e) ∧
      (σ ^ n) e ≠ x₀ ∧ (σ ^ n) e ≠ x₁ ∧ (σ ^ n) e ≠ x₂ := fun n ↦ by
    induction n with
    | zero => exact ⟨rfl, he0, he1, he2⟩
    | succ n ih =>
      obtain ⟨heq, hn0, hn1, hn2⟩ := ih
      refine ⟨by rw [pow_succ', Perm.mul_apply, heq, hstep _ hn0 hn1 hn2, ← Perm.mul_apply,
        ← pow_succ'], ?_, ?_, ?_⟩
      · rw [pow_succ', Perm.mul_apply]; exact fun h ↦ hn2 (σ.injective (h.trans h3.symm))
      · rw [pow_succ', Perm.mul_apply]; exact fun h ↦ hn0 (σ.injective (h.trans h1.symm))
      · rw [pow_succ', Perm.mul_apply]; exact fun h ↦ hn1 (σ.injective (h.trans h2.symm))
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]; intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, (hpow n).1, hf.eq_iff]

private lemma minimalPeriod_annularSumFacePerm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {P₁ : PlanarRotation G₁} {P₂ : PlanarRotation G₂}
    (hP₁ : P₁.IsTriangularRotation) (hP₂ : P₂.IsTriangularRotation) {d₁ : G₁.Dart} {d₂ : G₂.Dart}
    (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (s : (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12) :
    Function.minimalPeriod (Perm.sumCongr (Perm.sumCongr (dartRev G₁) (dartRev G₂)) fin12Rev *
      annularSumRot P₁ P₂ htri₁ htri₂) s = 3 := by
  set R := annularSumRot P₁ P₂ htri₁ htri₂
  set F' := Perm.sumCongr (Perm.sumCongr (dartRev G₁) (dartRev G₂)) fin12Rev * R
  obtain ⟨ra₀, ri5, ri0, ra₁, ri1, ri2, ra₂, ri3, ri4,
    rb₀, ri7, ri6, rb₁, ri9, ri8, rb₂, ri11, ri10, rinl, rinr⟩ :=
    annularSumRot_apply P₁ P₂ htri₁ htri₂
  set a₀ := d₁; set a₁ := P₁.facePerm a₀; set a₂ := P₁.facePerm a₁
  set b₀ := d₂; set b₂ := P₂.facePerm b₀; set b₁ := P₂.facePerm b₂
  have hc1_1 : F' (Sum.inl (Sum.inl a₀)) = Sum.inr 11 := by rw [Perm.mul_apply, ra₀]; rfl
  have hc1_2 : F' (Sum.inr 11) = Sum.inr 4 := by rw [Perm.mul_apply, ri11]; rfl
  have hc1_3 : F' (Sum.inr 4) = Sum.inl (Sum.inl a₀) := by
    rw [Perm.mul_apply, ri4]; exact congrArg (Sum.inl ∘ Sum.inl) htri₁
  have hc2_1 : F' (Sum.inr 5) = Sum.inr 6 := by rw [Perm.mul_apply, ri5]; rfl
  have hc2_2 : F' (Sum.inr 6) = Sum.inl (Sum.inr b₂) := by rw [Perm.mul_apply, ri6]; rfl
  have hc2_3 : F' (Sum.inl (Sum.inr b₂)) = Sum.inr 5 := by rw [Perm.mul_apply, rb₂]; rfl
  have hc3_1 : F' (Sum.inr 0) = Sum.inl (Sum.inl a₁) := by rw [Perm.mul_apply, ri0]; rfl
  have hc3_2 : F' (Sum.inl (Sum.inl a₁)) = Sum.inr 7 := by rw [Perm.mul_apply, ra₁]; rfl
  have hc3_3 : F' (Sum.inr 7) = Sum.inr 0 := by rw [Perm.mul_apply, ri7]; rfl
  have hc4_1 : F' (Sum.inr 1) = Sum.inr 8 := by rw [Perm.mul_apply, ri1]; rfl
  have hc4_2 : F' (Sum.inr 8) = Sum.inl (Sum.inr b₀) := by
    rw [Perm.mul_apply, ri8]; exact congrArg (Sum.inl ∘ Sum.inr) htri₂
  have hc4_3 : F' (Sum.inl (Sum.inr b₀)) = Sum.inr 1 := by rw [Perm.mul_apply, rb₀]; rfl
  have hc5_1 : F' (Sum.inr 2) = Sum.inl (Sum.inl a₂) := by rw [Perm.mul_apply, ri2]; rfl
  have hc5_2 : F' (Sum.inl (Sum.inl a₂)) = Sum.inr 9 := by rw [Perm.mul_apply, ra₂]; rfl
  have hc5_3 : F' (Sum.inr 9) = Sum.inr 2 := by rw [Perm.mul_apply, ri9]; rfl
  have hc6_1 : F' (Sum.inr 3) = Sum.inr 10 := by rw [Perm.mul_apply, ri3]; rfl
  have hc6_2 : F' (Sum.inr 10) = Sum.inl (Sum.inr b₁) := by rw [Perm.mul_apply, ri10]; rfl
  have hc6_3 : F' (Sum.inl (Sum.inr b₁)) = Sum.inr 3 := by rw [Perm.mul_apply, rb₁]; rfl
  let inrne : ∀ {x y : Fin 12}, x ≠ y → (Sum.inr x : (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12) ≠ Sum.inr y :=
    fun h ↦ Sum.inr_injective.ne h
  rcases s with (e₁ | e₂) | i
  · by_cases he0 : e₁ = a₀
    · subst he0; exact minimalPeriod_eq_three_of_step_local hc1_1 hc1_2 hc1_3 Sum.inl_ne_inr
    · by_cases he1 : e₁ = a₁
      · subst he1; exact minimalPeriod_eq_three_of_step_local hc3_2 hc3_3 hc3_1 Sum.inl_ne_inr
      · by_cases he2 : e₁ = a₂
        · subst he2; exact minimalPeriod_eq_three_of_step_local hc5_2 hc5_3 hc5_1 Sum.inl_ne_inr
        · exact (minimalPeriod_untouched_of_step (f := fun x ↦ Sum.inl (Sum.inl x))
            (Sum.inl_injective.comp Sum.inl_injective) rfl rfl htri₁
            (fun a h0 h1 h2 ↦ by rw [Perm.mul_apply, rinl a h0 h1 h2]; rfl) he0 he1 he2).trans
            (hP₁ e₁)
  · by_cases he0 : e₂ = b₀
    · subst he0; exact minimalPeriod_eq_three_of_step_local hc4_3 hc4_1 hc4_2 Sum.inl_ne_inr
    · by_cases he1 : e₂ = b₁
      · subst he1; exact minimalPeriod_eq_three_of_step_local hc6_3 hc6_1 hc6_2 Sum.inl_ne_inr
      · by_cases he2 : e₂ = b₂
        · subst he2; exact minimalPeriod_eq_three_of_step_local hc2_3 hc2_1 hc2_2 Sum.inl_ne_inr
        · exact (minimalPeriod_untouched_of_step (f := fun x ↦ Sum.inl (Sum.inr x))
            (Sum.inl_injective.comp Sum.inr_injective) rfl rfl htri₂
            (fun a h0 h2 h1 ↦ by rw [Perm.mul_apply, rinr a h0 h1 h2]; rfl) he0 he2 he1).trans
            (hP₂ e₂)
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [minimalPeriod_eq_three_of_step_local hc3_1 hc3_2 hc3_3 Sum.inr_ne_inl,
      minimalPeriod_eq_three_of_step_local hc4_1 hc4_2 hc4_3 (inrne (by decide)),
      minimalPeriod_eq_three_of_step_local hc5_1 hc5_2 hc5_3 Sum.inr_ne_inl,
      minimalPeriod_eq_three_of_step_local hc6_1 hc6_2 hc6_3 (inrne (by decide)),
      minimalPeriod_eq_three_of_step_local hc1_3 hc1_1 hc1_2 Sum.inr_ne_inl,
      minimalPeriod_eq_three_of_step_local hc2_1 hc2_2 hc2_3 (inrne (by decide)),
      minimalPeriod_eq_three_of_step_local hc2_2 hc2_3 hc2_1 Sum.inr_ne_inl,
      minimalPeriod_eq_three_of_step_local hc3_3 hc3_1 hc3_2 (inrne (by decide)),
      minimalPeriod_eq_three_of_step_local hc4_2 hc4_3 hc4_1 Sum.inr_ne_inl,
      minimalPeriod_eq_three_of_step_local hc5_3 hc5_1 hc5_2 (inrne (by decide)),
      minimalPeriod_eq_three_of_step_local hc6_2 hc6_3 hc6_1 Sum.inr_ne_inl,
      minimalPeriod_eq_three_of_step_local hc1_2 hc1_3 hc1_1 (inrne (by decide))]

section JoinSurgery

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

private noncomputable def annularJoinRot (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} {d₁ : G₁.Dart}
    (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2) :
    Perm (abAnnularJoin G₁ G₂ u v).Dart :=
  let huv := annularJoin_hu_hv htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  (@abAnnularJoinDartEquiv V₁ V₂ (Classical.decEq V₁) (Classical.decEq V₂)
    G₁ G₂ u v huv.1 huv.2).symm.permCongr (annularSumRot P₁ P₂ htri₁ htri₂)

private lemma fst_annularJoinRot (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} {d₁ : G₁.Dart}
    (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2)
    (d : (abAnnularJoin G₁ G₂ u v).Dart) :
    (annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂ d).fst = d.fst := by
  let instDecEqV1 : DecidableEq V₁ := Classical.decEq V₁
  let instDecEqV2 : DecidableEq V₂ := Classical.decEq V₂
  obtain ⟨hu, hv⟩ := annularJoin_hu_hv htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  obtain ⟨ha₂_fst, _, _, _, _, _, _⟩ := triangle_of_facePerm_three_local P₁ htri₁
  obtain ⟨hb₁_fst, _, _, _, _, _, _⟩ := triangle_of_facePerm_three_local P₂ htri₂
  let ed := abAnnularJoinDartEquiv (G₁ := G₁) (G₂ := G₂) hu hv
  let R := annularSumRot P₁ P₂ htri₁ htri₂
  obtain ⟨ra₀, ri5, ri0, ra₁, ri1, ri2, ra₂, ri3, ri4,
    rb₀, ri7, ri6, rb₁, ri9, ri8, rb₂, ri11, ri10, rinl, rinr⟩ :=
    annularSumRot_apply P₁ P₂ htri₁ htri₂
  have ha₂_u := ha₂_fst.trans hu₂; have hb₁_v := hb₁_fst.trans hv₁
  obtain ⟨s, rfl⟩ := ed.symm.surjective d
  change (ed.symm.permCongr R (ed.symm s)).fst = (ed.symm s).fst
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, ed.apply_symm_apply]
  change (abAnnularJoinDartFromSum (R s)).fst = (abAnnularJoinDartFromSum s).fst
  rcases s with (e₁ | e₂) | i
  · by_cases he0 : e₁ = d₁
    · subst he0; rw [ra₀]; exact congrArg Sum.inl hu₀.symm
    · by_cases he1 : e₁ = P₁.facePerm d₁
      · subst he1; rw [ra₁]; exact congrArg Sum.inl hu₁.symm
      · by_cases he2 : e₁ = P₁.facePerm (P₁.facePerm d₁)
        · subst he2; rw [ra₂]; exact congrArg Sum.inl ha₂_u.symm
        · rw [rinl e₁ he0 he1 he2]; exact congrArg Sum.inl (P₁.fst_rot e₁)
  · by_cases he0 : e₂ = d₂
    · subst he0; rw [rb₀]; exact congrArg Sum.inr hv₀.symm
    · by_cases he1 : e₂ = P₂.facePerm (P₂.facePerm d₂)
      · subst he1; rw [rb₁]; exact congrArg Sum.inr hb₁_v.symm
      · by_cases he2 : e₂ = P₂.facePerm d₂
        · subst he2; rw [rb₂]; exact congrArg Sum.inr hv₂.symm
        · rw [rinr e₂ he0 he1 he2]; exact congrArg Sum.inr (P₂.fst_rot e₂)
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by rw [ri0]; exact congrArg Sum.inl ((P₁.fst_rot d₁).trans hu₀),
      by rw [ri1]; rfl, by rw [ri2]; exact congrArg Sum.inl ((P₁.fst_rot _).trans hu₁),
      by rw [ri3]; rfl, by rw [ri4]; exact congrArg Sum.inl ((P₁.fst_rot _).trans ha₂_u),
      by rw [ri5]; rfl, by rw [ri6]; exact congrArg Sum.inr ((P₂.fst_rot d₂).trans hv₀),
      by rw [ri7]; rfl, by rw [ri8]; exact congrArg Sum.inr ((P₂.fst_rot _).trans hb₁_v),
      by rw [ri9]; rfl, by rw [ri10]; exact congrArg Sum.inr ((P₂.fst_rot _).trans hv₂),
      by rw [ri11]; rfl]

private lemma sameCycle_annularJoinRot (P₁ : PlanarRotation G₁) (P₂ : PlanarRotation G₂)
    {u : Fin 3 → V₁} {v : Fin 3 → V₂} {d₁ : G₁.Dart}
    (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2)
    (x y : (abAnnularJoin G₁ G₂ u v).Dart) (hxy : x.fst = y.fst) :
    (annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂).SameCycle x y := by
  let instDecEqV1 : DecidableEq V₁ := Classical.decEq V₁
  let instDecEqV2 : DecidableEq V₂ := Classical.decEq V₂
  obtain ⟨hu, hv⟩ := annularJoin_hu_hv htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  obtain ⟨ha₂_fst, _, _, _, _, _, _⟩ := triangle_of_facePerm_three_local P₁ htri₁
  obtain ⟨hb₁_fst, _, _, _, _, _, _⟩ := triangle_of_facePerm_three_local P₂ htri₂
  let ed := abAnnularJoinDartEquiv (G₁ := G₁) (G₂ := G₂) hu hv
  let R := annularSumRot P₁ P₂ htri₁ htri₂
  obtain ⟨ra₀, ri5, ri0, ra₁, ri1, ri2, ra₂, ri3, ri4,
    rb₀, ri7, ri6, rb₁, ri9, ri8, rb₂, ri11, ri10, rinl, rinr⟩ :=
    annularSumRot_apply P₁ P₂ htri₁ htri₂
  set a₀ := d₁; set a₁ := P₁.facePerm a₀; set a₂ := P₁.facePerm a₁
  set b₀ := d₂; set b₂ := P₂.facePerm b₀; set b₁ := P₂.facePerm b₂
  have ha₂_u := ha₂_fst.trans hu₂; have hb₁_v := hb₁_fst.trans hv₁
  have hsc_inl := sameCycle_map_of_step (σ := P₁.rot) (τ := R) (fun e ↦ Sum.inl (Sum.inl e))
    fun e₁ ↦ by
      by_cases he0 : e₁ = a₀
      · subst he0; exact ⟨3, by change R (R (R (Sum.inl (Sum.inl a₀)))) = _; rw [ra₀, ri5, ri0]⟩
      · by_cases he1 : e₁ = a₁
        · subst he1; exact ⟨3, by change R (R (R (Sum.inl (Sum.inl a₁)))) = _; rw [ra₁, ri1, ri2]⟩
        · by_cases he2 : e₁ = a₂
          · subst he2; exact ⟨3, by change R (R (R _)) = _; rw [ra₂, ri3, ri4]⟩
          · exact ⟨1, rinl e₁ he0 he1 he2⟩
  have hsc_inr := sameCycle_map_of_step (σ := P₂.rot) (τ := R) (fun e ↦ Sum.inl (Sum.inr e))
    fun e₂ ↦ by
      by_cases he0 : e₂ = b₀
      · subst he0; exact ⟨3, by change R (R (R (Sum.inl (Sum.inr b₀)))) = _; rw [rb₀, ri7, ri6]⟩
      · by_cases he1 : e₂ = b₁
        · subst he1; exact ⟨3, by change R (R (R (Sum.inl (Sum.inr b₁)))) = _; rw [rb₁, ri9, ri8]⟩
        · by_cases he2 : e₂ = b₂
          · subst he2; exact ⟨3, by change R (R (R _)) = _; rw [rb₂, ri11, ri10]⟩
          · exact ⟨1, rinr e₂ he0 he1 he2⟩
  have hbase : ∀ s : (G₁.Dart ⊕ G₂.Dart) ⊕ Fin 12,
      (∃ e₁ : G₁.Dart,
        (abAnnularJoinDartFromSum (G₁ := G₁) (G₂ := G₂) (u := u) (v := v) s).fst =
          Sum.inl e₁.fst ∧ R.SameCycle (Sum.inl (Sum.inl e₁)) s) ∨
      (∃ e₂ : G₂.Dart,
        (abAnnularJoinDartFromSum (G₁ := G₁) (G₂ := G₂) (u := u) (v := v) s).fst =
          Sum.inr e₂.fst ∧ R.SameCycle (Sum.inl (Sum.inr e₂)) s) := by
    rintro ((e₁ | e₂) | i)
    · exact Or.inl ⟨e₁, rfl, Perm.SameCycle.refl _ _⟩
    · exact Or.inr ⟨e₂, rfl, Perm.SameCycle.refl _ _⟩
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
          i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨a₀, congrArg Sum.inl hu₀.symm, ⟨2, by change R (R _) = _; rw [ra₀, ri5]⟩⟩,
        Or.inl ⟨a₁, congrArg Sum.inl hu₁.symm, ⟨1, ra₁⟩⟩,
        Or.inl ⟨a₁, congrArg Sum.inl hu₁.symm, ⟨2, by change R (R _) = _; rw [ra₁, ri1]⟩⟩,
        Or.inl ⟨a₂, congrArg Sum.inl ha₂_u.symm, ⟨1, ra₂⟩⟩,
        Or.inl ⟨a₂, congrArg Sum.inl ha₂_u.symm, ⟨2, by change R (R _) = _; rw [ra₂, ri3]⟩⟩,
        Or.inl ⟨a₀, congrArg Sum.inl hu₀.symm, ⟨1, ra₀⟩⟩,
        Or.inr ⟨b₀, congrArg Sum.inr hv₀.symm, ⟨2, by change R (R _) = _; rw [rb₀, ri7]⟩⟩,
        Or.inr ⟨b₀, congrArg Sum.inr hv₀.symm, ⟨1, rb₀⟩⟩,
        Or.inr ⟨b₁, congrArg Sum.inr hb₁_v.symm, ⟨2, by change R (R _) = _; rw [rb₁, ri9]⟩⟩,
        Or.inr ⟨b₁, congrArg Sum.inr hb₁_v.symm, ⟨1, rb₁⟩⟩,
        Or.inr ⟨b₂, congrArg Sum.inr hv₂.symm, ⟨2, by change R (R _) = _; rw [rb₂, ri11]⟩⟩,
        Or.inr ⟨b₂, congrArg Sum.inr hv₂.symm, ⟨1, rb₂⟩⟩]
  have hfst_ed : (abAnnularJoinDartFromSum (G₁ := G₁) (G₂ := G₂) (u := u) (v := v) (ed x)).fst =
      (abAnnularJoinDartFromSum (G₁ := G₁) (G₂ := G₂) (u := u) (v := v) (ed y)).fst := by
    change (ed.symm (ed x)).fst = (ed.symm (ed y)).fst
    rw [ed.symm_apply_apply, ed.symm_apply_apply, hxy]
  have hscR : R.SameCycle (ed x) (ed y) := by
    rcases hbase (ed x) with ⟨e₁, hx₁, hscx⟩ | ⟨e₂, hx₂, hscx⟩ <;>
      rcases hbase (ed y) with ⟨f₁, hy₁, hscy⟩ | ⟨f₂, hy₂, hscy⟩
    · exact hscx.symm.trans ((hsc_inl e₁ f₁ (P₁.sameCycle_of_fst_eq e₁ f₁
        (Sum.inl_injective (hx₁.symm.trans (hfst_ed.trans hy₁))))).trans hscy)
    · exact absurd (hx₁.symm.trans (hfst_ed.trans hy₂)) Sum.inl_ne_inr
    · exact absurd (hx₂.symm.trans (hfst_ed.trans hy₁)) Sum.inr_ne_inl
    · exact hscx.symm.trans ((hsc_inr e₂ f₂ (P₂.sameCycle_of_fst_eq e₂ f₂
        (Sum.inr_injective (hx₂.symm.trans (hfst_ed.trans hy₂))))).trans hscy)
  obtain ⟨k, hk⟩ := hscR
  have hz : ed.symm.permCongr (R ^ k) = (ed.symm.permCongr R) ^ k := by
    simpa only [Equiv.permCongrHom_coe] using map_zpow ed.symm.permCongrHom R k
  exact ⟨k, by
    change ((ed.symm.permCongr R) ^ k) x = y
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_symm, hk, ed.symm_apply_apply]⟩

/-- Embedding of a dart `g : G₂.Dart` into `(abAnnularJoin G₁ G₂ u v).Dart` on the right summand. -/
@[expose]
def abAnnularJoinInrDart {u : Fin 3 → V₁} {v : Fin 3 → V₂} (g : G₂.Dart) :
    (abAnnularJoin G₁ G₂ u v).Dart := ⟨(Sum.inr g.fst, Sum.inr g.snd), g.adj⟩

@[simp, grind =]
theorem abAnnularJoinInrDart_fst {u : Fin 3 → V₁} {v : Fin 3 → V₂} (g : G₂.Dart) :
    (abAnnularJoinInrDart (G₁ := G₁) (u := u) (v := v) g).fst = Sum.inr g.fst := rfl

@[simp, grind =]
theorem abAnnularJoinInrDart_snd {u : Fin 3 → V₁} {v : Fin 3 → V₂} (g : G₂.Dart) :
    (abAnnularJoinInrDart (G₁ := G₁) (u := u) (v := v) g).snd = Sum.inr g.snd := rfl

section FiniteJoin

variable [Finite V₁] [Finite V₂] {P₁ : PlanarRotation G₁} {P₂ : PlanarRotation G₂}

private lemma euler_annularJoinRot (hP₁ : P₁.IsTriangularRotation) (hP₂ : P₂.IsTriangularRotation)
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    {d₁ : G₁.Dart} (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2) :
    let rotJ := annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
    (orbitCount rotJ : ℤ) + orbitCount (dartRev (abAnnularJoin G₁ G₂ u v)) +
        orbitCount (dartRev (abAnnularJoin G₁ G₂ u v) * rotJ) =
      (Nat.card (abAnnularJoin G₁ G₂ u v).Dart : ℤ) + 2 := by
  intro rotJ; cases nonempty_fintype V₁; cases nonempty_fintype V₂; classical
  obtain ⟨hu, hv⟩ := annularJoin_hu_hv htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  have hfst := fst_annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  have hsc := sameCycle_annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  have hE₁ := hP₁.ncard_edgeSet_add_six hconn₁
    (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective u hu)
  have hE₂ := hP₂.ncard_edgeSet_add_six hconn₂
    (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective v hv)
  have hconnJ : (abAnnularJoin G₁ G₂ u v).Connected := connected_abAnnularJoin hconn₁ hconn₂
  have hnoiso : ∀ z : V₁ ⊕ V₂, ∃ w : V₁ ⊕ V₂, (abAnnularJoin G₁ G₂ u v).Adj z w := fun z ↦ by
    by_cases h : z = Sum.inl (u 0)
    · obtain ⟨p⟩ := hconnJ.preconnected z (Sum.inr (v 0))
      cases p with
      | nil => exact absurd (h.symm.trans rfl) Sum.inl_ne_inr
      | @cons _ w _ hzw _ => exact ⟨w, hzw⟩
    · obtain ⟨p⟩ := hconnJ.preconnected z (Sum.inl (u 0))
      cases p with
      | nil => exact (h rfl).elim
      | @cons _ w _ hzw _ => exact ⟨w, hzw⟩
  have hfst_zpow : ∀ (k : ℤ) (d : (abAnnularJoin G₁ G₂ u v).Dart), ((rotJ ^ k) d).fst = d.fst := by
    have hinv_fst : ∀ d, (rotJ⁻¹ d).fst = d.fst := fun d ↦ by
      have h := hfst (rotJ⁻¹ d); rw [Perm.inv_def, rotJ.apply_symm_apply] at h; exact h.symm
    intro k d; induction k using Int.induction_on generalizing d with
    | zero => rfl
    | succ k ih => rw [zpow_add_one, Perm.mul_apply, ih, hfst]
    | pred k ih => rw [zpow_sub_one, Perm.mul_apply, ih, hinv_fst]
  have hsc_iff : ∀ x y : (abAnnularJoin G₁ G₂ u v).Dart, rotJ.SameCycle x y ↔ x.fst = y.fst :=
    fun x y ↦ ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow], hsc x y⟩
  have hrot_cnt : orbitCount rotJ = Nat.card V₁ + Nat.card V₂ := by
    let eqv : Quotient (SameCycle.setoid rotJ) ≃ V₁ ⊕ V₂ :=
      { toFun := Quotient.lift (fun d ↦ d.fst) fun _ _ h ↦ (hsc_iff _ _).mp h
        invFun := fun z ↦ ⟦⟨(z, (hnoiso z).choose), (hnoiso z).choose_spec⟩⟧
        left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc_iff _ _).mpr rfl)
        right_inv := fun _ ↦ rfl }
    rw [orbitCount_def, Nat.card_congr eqv, Nat.card_sum]
  have hEJ := ncard_edgeSet_abAnnularJoin (G₁ := G₁) (G₂ := G₂) hu hv
  have hdartJ := natCard_dart_eq_two_mul_ncard_edgeSet (abAnnularJoin G₁ G₂ u v)
  have hrev_cnt := (dartRev_isPerfectMatching (abAnnularJoin G₁ G₂ u v)).two_mul_orbitCount
  let ed := @abAnnularJoinDartEquiv V₁ V₂ (Classical.decEq V₁) (Classical.decEq V₂) G₁ G₂ u v hu hv
  have hface_eq : dartRev (abAnnularJoin G₁ G₂ u v) * rotJ = ed.symm.permCongr
      (Perm.sumCongr (Perm.sumCongr (dartRev G₁) (dartRev G₂)) fin12Rev *
        annularSumRot P₁ P₂ htri₁ htri₂) := by
    rw [@dartRev_abAnnularJoin_symm V₁ V₂ (Classical.decEq V₁) (Classical.decEq V₂) G₁ G₂ u v hu hv]
    exact (map_mul ed.symm.permCongrHom _ _).symm
  have h3F := three_mul_orbitCount_of_minimalPeriod_three (σ := dartRev _ * rotJ) fun d ↦ by
    rw [hface_eq, minimalPeriod_permCongr_local, Equiv.symm_symm]
    exact minimalPeriod_annularSumFacePerm hP₁ hP₂ htri₁ htri₂ (ed d)
  omega

/-- **Two-sphere annular rotation surgery**: given connected triangular sphere rotations
`P₁ : PlanarRotation G₁` and `P₂ : PlanarRotation G₂` on finite simple graphs, a positively
oriented facial triangle `u` of `P₁` (`d₁ = (u 0, u 2)`, `P₁.facePerm d₁ = (u 1, u 0)`), and a
negatively oriented facial triangle `v` of `P₂` (`d₂ = (v 0, v 1)`, `P₂.facePerm d₂ = (v 2, v 0)`),
splices the six cross-edges of `abAnnularJoin G₁ G₂ u v` into the cyclic vertex rotations to form a
genus-zero `PlanarRotation`. -/
noncomputable def abAnnularJoinPlanarRotation
    (hP₁ : P₁.IsTriangularRotation) (hP₂ : P₂.IsTriangularRotation)
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    {d₁ : G₁.Dart} (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2) :
    PlanarRotation (abAnnularJoin G₁ G₂ u v) where
  rot := annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  fst_rot := fst_annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  sameCycle_of_fst_eq := sameCycle_annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  euler_eq_two := euler_annularJoinRot hP₁ hP₂ hconn₁ hconn₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂

/-- `abAnnularJoinPlanarRotation` preserves `PlanarRotation.IsTriangularRotation`. -/
theorem isTriangularRotation_abAnnularJoinPlanarRotation
    (hP₁ : P₁.IsTriangularRotation) (hP₂ : P₂.IsTriangularRotation)
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    {d₁ : G₁.Dart} (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2) :
    (abAnnularJoinPlanarRotation hP₁ hP₂ hconn₁ hconn₂ htri₁ hu₀ hu₁ hu₂ htri₂
      hv₀ hv₁ hv₂).IsTriangularRotation := by
  let instDecEqV1 : DecidableEq V₁ := Classical.decEq V₁
  let instDecEqV2 : DecidableEq V₂ := Classical.decEq V₂
  obtain ⟨hu, hv⟩ := annularJoin_hu_hv htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  let ed := abAnnularJoinDartEquiv (G₁ := G₁) (G₂ := G₂) hu hv
  have hface_eq : (abAnnularJoinPlanarRotation hP₁ hP₂ hconn₁ hconn₂ htri₁ hu₀ hu₁ hu₂ htri₂
      hv₀ hv₁ hv₂).facePerm = ed.symm.permCongr
      (Perm.sumCongr (Perm.sumCongr (dartRev G₁) (dartRev G₂)) fin12Rev *
        annularSumRot P₁ P₂ htri₁ htri₂) := by
    change dartRev _ * annularJoinRot P₁ P₂ htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂ = _
    rw [dartRev_abAnnularJoin_symm hu hv]; exact (map_mul ed.symm.permCongrHom _ _).symm
  intro d; rw [hface_eq, minimalPeriod_permCongr_local, Equiv.symm_symm]
  exact minimalPeriod_annularSumFacePerm hP₁ hP₂ htri₁ htri₂ (ed d)

/-- Face count of `abAnnularJoinPlanarRotation`: removing two boundary faces and inserting six
annulus faces yields `orbitCount P₁.facePerm + orbitCount P₂.facePerm + 4` faces. -/
theorem orbitCount_facePerm_abAnnularJoinPlanarRotation
    (hP₁ : P₁.IsTriangularRotation) (hP₂ : P₂.IsTriangularRotation)
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    {d₁ : G₁.Dart} (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2) :
    orbitCount (abAnnularJoinPlanarRotation hP₁ hP₂ hconn₁ hconn₂ htri₁ hu₀ hu₁ hu₂ htri₂
        hv₀ hv₁ hv₂).facePerm =
      orbitCount P₁.facePerm + orbitCount P₂.facePerm + 4 := by
  obtain ⟨hu, hv⟩ := annularJoin_hu_hv htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  have hF₁ := hP₁.orbitCount_facePerm_add_four hconn₁
    (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective u hu)
  have hF₂ := hP₂.orbitCount_facePerm_add_four hconn₂
    (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective v hv)
  have hFJ := (isTriangularRotation_abAnnularJoinPlanarRotation hP₁ hP₂ hconn₁ hconn₂
    htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂).orbitCount_facePerm_add_four
    (connected_abAnnularJoin (u := u) (v := v) hconn₁ hconn₂) (by rw [Nat.card_sum]; omega)
  rw [Nat.card_sum] at hFJ; omega

/-- Any dart `g : G₂.Dart` outside `{d₂, P₂.facePerm d₂, P₂.facePerm (P₂.facePerm d₂)}` has its
`facePerm` step preserved verbatim under `abAnnularJoinPlanarRotation`. -/
theorem facePerm_abAnnularJoinPlanarRotation_inrDart
    (hP₁ : P₁.IsTriangularRotation) (hP₂ : P₂.IsTriangularRotation)
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    {d₁ : G₁.Dart} (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2)
    {g : G₂.Dart} (hg₀ : g ≠ d₂) (hg₁ : g ≠ P₂.facePerm d₂)
    (hg₂ : g ≠ P₂.facePerm (P₂.facePerm d₂)) :
    (abAnnularJoinPlanarRotation hP₁ hP₂ hconn₁ hconn₂ htri₁ hu₀ hu₁ hu₂ htri₂
        hv₀ hv₁ hv₂).facePerm (abAnnularJoinInrDart g) =
      abAnnularJoinInrDart (P₂.facePerm g) := by
  let instDecEqV1 : DecidableEq V₁ := Classical.decEq V₁
  let instDecEqV2 : DecidableEq V₂ := Classical.decEq V₂
  obtain ⟨hu, hv⟩ := annularJoin_hu_hv htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂
  let ed := abAnnularJoinDartEquiv (G₁ := G₁) (G₂ := G₂) hu hv
  have hs := annularSumRot_apply P₁ P₂ htri₁ htri₂
  have hed_g : ed (abAnnularJoinInrDart g) = Sum.inl (Sum.inr g) := by cases g; rfl
  change dartRev _ (ed.symm.permCongr (annularSumRot P₁ P₂ htri₁ htri₂) (abAnnularJoinInrDart g)) =
    _
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, hed_g]
  rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g hg₀ hg₂ hg₁]; rfl

/-- Any triangular face `g₀` of `P₂` whose three vertices are disjoint from `Set.range v` remains
an untouched triangular face of `abAnnularJoinPlanarRotation` on `Sum.inr`. -/
theorem facePerm_three_abAnnularJoinPlanarRotation_inrDart
    (hP₁ : P₁.IsTriangularRotation) (hP₂ : P₂.IsTriangularRotation)
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected) {u : Fin 3 → V₁} {v : Fin 3 → V₂}
    {d₁ : G₁.Dart} (htri₁ : P₁.facePerm (P₁.facePerm (P₁.facePerm d₁)) = d₁)
    (hu₀ : d₁.fst = u 0) (hu₁ : (P₁.facePerm d₁).fst = u 1) (hu₂ : d₁.snd = u 2)
    {d₂ : G₂.Dart} (htri₂ : P₂.facePerm (P₂.facePerm (P₂.facePerm d₂)) = d₂)
    (hv₀ : d₂.fst = v 0) (hv₁ : d₂.snd = v 1) (hv₂ : (P₂.facePerm d₂).fst = v 2)
    {g₀ : G₂.Dart} (htri_g : P₂.facePerm (P₂.facePerm (P₂.facePerm g₀)) = g₀)
    (hdisj₀ : g₀.fst ∉ Set.range v) (hdisj₁ : g₀.snd ∉ Set.range v)
    (hdisj₂ : (P₂.facePerm g₀).fst ∉ Set.range v) :
    let P_join := abAnnularJoinPlanarRotation hP₁ hP₂ hconn₁ hconn₂ htri₁ hu₀ hu₁ hu₂ htri₂
      hv₀ hv₁ hv₂
    let g' := abAnnularJoinInrDart (G₁ := G₁) (u := u) (v := v) g₀
    P_join.facePerm (P_join.facePerm (P_join.facePerm g')) = g' ∧ g'.fst = Sum.inr g₀.fst ∧
      g'.snd = Sum.inr g₀.snd ∧ (P_join.facePerm g').fst = Sum.inr (P₂.facePerm g₀).fst := by
  intro P_join g'
  obtain ⟨hg₂_fst, _, _, _, _, _, _⟩ := triangle_of_facePerm_three_local P₂ htri_g
  obtain ⟨hd₂_fst, _, _, _, _, _, _⟩ := triangle_of_facePerm_three_local P₂ htri₂
  have hnot_in : ∀ g : G₂.Dart, g.fst ∉ Set.range v →
      g ≠ d₂ ∧ g ≠ P₂.facePerm d₂ ∧ g ≠ P₂.facePerm (P₂.facePerm d₂) := fun g hg ↦
    ⟨fun h ↦ hg ⟨0, ((congrArg (fun z : G₂.Dart ↦ z.fst) h).trans hv₀).symm⟩,
      fun h ↦ hg ⟨2, ((congrArg (fun z : G₂.Dart ↦ z.fst) h).trans hv₂).symm⟩,
      fun h ↦ hg ⟨1, ((congrArg (fun z : G₂.Dart ↦ z.fst) h).trans (hd₂_fst.trans hv₁)).symm⟩⟩
  obtain ⟨h00, h01, h02⟩ := hnot_in g₀ hdisj₀
  obtain ⟨h10, h11, h12⟩ := hnot_in (P₂.facePerm g₀) hdisj₂
  obtain ⟨h20, h21, h22⟩ := hnot_in (P₂.facePerm (P₂.facePerm g₀)) (hg₂_fst.symm ▸ hdisj₁)
  have hs1 := facePerm_abAnnularJoinPlanarRotation_inrDart hP₁ hP₂ hconn₁ hconn₂
    htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂ h00 h01 h02
  have hs2 := facePerm_abAnnularJoinPlanarRotation_inrDart hP₁ hP₂ hconn₁ hconn₂
    htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂ h10 h11 h12
  have hs3 := facePerm_abAnnularJoinPlanarRotation_inrDart hP₁ hP₂ hconn₁ hconn₂
    htri₁ hu₀ hu₁ hu₂ htri₂ hv₀ hv₁ hv₂ h20 h21 h22
  exact ⟨by dsimp only [P_join, g']; rw [hs1, hs2, hs3, htri_g], rfl, rfl,
    by dsimp only [P_join, g']; rw [hs1]; rfl⟩

end FiniteJoin

end JoinSurgery

end AnnularJoinRotation

end Papers.arxiv_2608_17350
