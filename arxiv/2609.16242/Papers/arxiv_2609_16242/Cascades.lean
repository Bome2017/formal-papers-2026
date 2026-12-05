module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Dhara, Manish Pandey, Leonard J.
   Schulman, "Cascade Surviving Cores via Local Limits", arXiv:2609.16242,
   https://arxiv.org/abs/2609.16242. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Cascades, Locality, and Maximum Surviving Core

This module formalizes Section 1 (Preliminaries) of Souvik Dhara, Manish Pandey, and Leonard J.
Schulman, *Cascade Surviving Cores via Local Limits* (`arXiv:2609.16242`), under standard Lean
axioms.

## Main declarations

- `VertexProperty`: universe-polymorphic vertex properties on marked simple graphs.
- `ClosedBallIso`, `IsIsoInvariant`, `IsRLocal`: rooted marked closed `r`-ball isomorphism,
  isomorphism invariance, and `r`-locality, with `IsRLocal.isIsoInvariant` and `IsRLocal.mono`.
- `cascadeSet`, `survivingCoreSet`, `survivingCoreGraph`: synchronous vertex-deletion cascade
  `(V_t)_{t ≥ 0}` and surviving core `G_∞ = G[⋂ t, V_t]`, with monotonicity and finite
  stabilization (`cascadeSet_antitone`, `cascadeSet_stabilizes_of_finite`).
- `finite_round_locality`: locality of finite-round survival (`r * R`-locality of `V_R`).
- `IsMND`, `IsStableSubgraph`, `IsMaxStableSubgraph`, `sequentialSet`, `sequentialCoreSet`,
  `VisitsInfinitelyOften`: monotone non-decreasing properties, stable induced subgraphs, and
  sequential deletion cores.
- `survivingCore_isMaxStableSubgraph`, `survivingCoreSet_eq_sequentialCoreSet`: characterization
  of the surviving core as the unique maximum stable induced subgraph and equality with any
  sequential core visiting every vertex infinitely often.
- `pathFive_mnd_counterexample`, `growingArmsSpider_locallyFinite_counterexample`: counterexamples
  to necessity of MND and local finiteness.

## Source correspondence

- `cascades.tex` (lines 133–169), Lemma `lem:finite-round-locality`:
  `finite_round_locality`.
- `cascades.tex` (lines 172–250), Lemma `lem:maximal-core`:
  `survivingCore_isMaxStableSubgraph`, `survivingCoreSet_eq_sequentialCoreSet`.
- `cascades.tex` (lines 252–268), Remark 1.1:
  `pathFive_mnd_counterexample`, `growingArmsSpider_locallyFinite_counterexample`.
-/

public section

namespace Papers.arxiv_2609_16242

open SimpleGraph

/-! ### Vertex properties, closed-ball isomorphism, and `r`-locality -/

/-- A vertex property assigns a proposition to each vertex in a marked simple graph. -/
@[ext]
structure VertexProperty.{u, w} (M : Type u) where
  /-- Truth value of the vertex property at `v` in `(G, m)`. -/
  holds : ∀ {V : Type w}, SimpleGraph V → (V → M) → V → Prop

universe u w w₁ w₂ w₃

instance {M : Type u} :
    CoeFun (VertexProperty.{u, w} M)
      (fun _ ↦ ∀ {V : Type w}, SimpleGraph V → (V → M) → V → Prop) where
  coe P := P.holds

@[simp]
theorem vertexProperty_coe_apply {M : Type u} {V : Type w}
    (f : ∀ {V : Type w}, SimpleGraph V → (V → M) → V → Prop)
    (G : SimpleGraph V) (m : V → M) (v : V) :
    (⟨f⟩ : VertexProperty.{u, w} M) G m v ↔ f G m v := Iff.rfl

/-- Rooted marked closed `r`-ball isomorphism between `(G₁, m₁, v₁)` and `(G₂, m₂, v₂)`. -/
@[expose]
def ClosedBallIso {V₁ : Type w₁} {V₂ : Type w₂} {M : Type u}
    (G₁ : SimpleGraph V₁) (m₁ : V₁ → M) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (m₂ : V₂ → M) (v₂ : V₂) (r : ℕ) : Prop :=
  ∃ φ : (G₁.induce {u | G₁.edist v₁ u ≤ r}) ≃g (G₂.induce {u | G₂.edist v₂ u ≤ r}),
    (φ ⟨v₁, by simp⟩).1 = v₂ ∧ ∀ u, m₂ (φ u).1 = m₁ u.1

theorem closedBallIso_def {V₁ : Type w₁} {V₂ : Type w₂} {M : Type u}
    (G₁ : SimpleGraph V₁) (m₁ : V₁ → M) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (m₂ : V₂ → M) (v₂ : V₂) (r : ℕ) :
    ClosedBallIso G₁ m₁ v₁ G₂ m₂ v₂ r ↔
      ∃ φ : (G₁.induce {u | G₁.edist v₁ u ≤ r}) ≃g (G₂.induce {u | G₂.edist v₂ u ≤ r}),
        (φ ⟨v₁, by simp⟩).1 = v₂ ∧ ∀ u, m₂ (φ u).1 = m₁ u.1 := Iff.rfl

@[simp]
theorem closedBallIso_refl {V : Type w} {M : Type u}
    (G : SimpleGraph V) (m : V → M) (v : V) (r : ℕ) :
    ClosedBallIso G m v G m v r := ⟨SimpleGraph.Iso.refl, rfl, fun _ ↦ rfl⟩

theorem ClosedBallIso.symm {V₁ : Type w₁} {V₂ : Type w₂} {M : Type u}
    {G₁ : SimpleGraph V₁} {m₁ : V₁ → M} {v₁ : V₁}
    {G₂ : SimpleGraph V₂} {m₂ : V₂ → M} {v₂ : V₂} {r : ℕ}
    (h : ClosedBallIso G₁ m₁ v₁ G₂ m₂ v₂ r) : ClosedBallIso G₂ m₂ v₂ G₁ m₁ v₁ r := by
  obtain ⟨φ, hv, hm⟩ := h
  refine ⟨φ.symm, ?_, fun u ↦ ?_⟩
  · have hroot : φ ⟨v₁, by simp⟩ = ⟨v₂, by simp⟩ := Subtype.ext hv
    exact congrArg Subtype.val (φ.symm_apply_eq.mpr hroot.symm)
  · simpa [hm (φ.symm u)] using (hm (φ.symm u)).symm

theorem ClosedBallIso.trans {V₁ : Type w₁} {V₂ : Type w₂} {V₃ : Type w₃} {M : Type u}
    {G₁ : SimpleGraph V₁} {m₁ : V₁ → M} {v₁ : V₁}
    {G₂ : SimpleGraph V₂} {m₂ : V₂ → M} {v₂ : V₂}
    {G₃ : SimpleGraph V₃} {m₃ : V₃ → M} {v₃ : V₃} {r : ℕ}
    (h₁₂ : ClosedBallIso G₁ m₁ v₁ G₂ m₂ v₂ r)
    (h₂₃ : ClosedBallIso G₂ m₂ v₂ G₃ m₃ v₃ r) : ClosedBallIso G₁ m₁ v₁ G₃ m₃ v₃ r := by
  obtain ⟨φ, hv₁, hm₁⟩ := h₁₂
  obtain ⟨ψ, hv₂, hm₂⟩ := h₂₃
  refine ⟨φ.trans ψ, ?_, fun u ↦ by simp [hm₂ (φ u), hm₁ u]⟩
  have hroot : φ ⟨v₁, by simp⟩ = ⟨v₂, by simp⟩ := Subtype.ext hv₁
  simp [hroot, hv₂]

private def valHom {V : Type w} (G : SimpleGraph V) (S : Set V) : G.induce S →g G where
  toFun := Subtype.val
  map_rel' h := h

private lemma edist_val_le_induce {V : Type w} (G : SimpleGraph V) (S : Set V) (u v : S) :
    G.edist u.1 v.1 ≤ (G.induce S).edist u v := (valHom G S).edist_le u v

private def liftWalkToInduce {V : Type w} {G : SimpleGraph V} {S : Set V} :
    ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ∈ S) →
      Σ' (hx : x ∈ S) (hy : y ∈ S), (G.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, hS => ⟨hS _ (List.mem_cons_self ..), hS _ (List.mem_cons_self ..), .nil⟩
  | _, _, .cons hadj q, hS =>
      let hx : _ ∈ S := hS _ (List.mem_cons_self ..)
      let ⟨hy, hz, q'⟩ := liftWalkToInduce q (fun z hz ↦ hS z (List.mem_cons_of_mem _ hz))
      ⟨hx, hz, .cons (show (G.induce S).Adj ⟨_, hx⟩ ⟨_, hy⟩ from hadj) q'⟩

private lemma liftWalkToInduce_length {V : Type w} {G : SimpleGraph V} {S : Set V} :
    ∀ {x y : V} (p : G.Walk x y) (hS : ∀ z ∈ p.support, z ∈ S),
      (liftWalkToInduce p hS).2.2.length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hS => by simp [liftWalkToInduce, liftWalkToInduce_length q]

private lemma edist_induce_eq_of_ball_subset {V : Type w} {G : SimpleGraph V} {S : Set V}
    {v u : S} {r : ℕ} (hball : {z : V | G.edist v.1 z ≤ r} ⊆ S) (hu : G.edist v.1 u.1 ≤ r) :
    (G.induce S).edist v u = G.edist v.1 u.1 := by
  refine le_antisymm ?_ (edist_val_le_induce G S v u)
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hu)
  have hsupp : ∀ z ∈ p.support, z ∈ S := by
    intro z hz
    obtain ⟨p₁, _, hcat⟩ := Walk.mem_support_iff_exists_append.mp hz
    have hlen : (p₁.length : ℕ∞) ≤ G.edist v.1 u.1 := by
      rw [← hp, hcat, Walk.length_append, Nat.cast_add]; exact le_self_add
    exact hball (le_trans (G.edist_le p₁) (le_trans hlen hu))
  let q := (liftWalkToInduce p hsupp).2.2
  calc (G.induce S).edist v u
    _ ≤ q.length := (G.induce S).edist_le q
    _ = p.length := congrArg Nat.cast (liftWalkToInduce_length p hsupp)
    _ = G.edist v.1 u.1 := hp

private def restrictBallIso {V₁ : Type w₁} {V₂ : Type w₂}
    {G₁ : SimpleGraph V₁} {B₁' : Set V₁}
    {G₂ : SimpleGraph V₂} {B₂' : Set V₂}
    (φ : (G₁.induce B₁') ≃g (G₂.induce B₂'))
    {u₁ : V₁} (hu₁ : u₁ ∈ B₁') {u₂ : V₂} (hu₂ : u₂ ∈ B₂')
    (hroot : φ ⟨u₁, hu₁⟩ = ⟨u₂, hu₂⟩) {s : ℕ}
    (hsub₁ : {w : V₁ | G₁.edist u₁ w ≤ s} ⊆ B₁')
    (hsub₂ : {w : V₂ | G₂.edist u₂ w ≤ s} ⊆ B₂') :
    (G₁.induce {w | G₁.edist u₁ w ≤ s}) ≃g (G₂.induce {w | G₂.edist u₂ w ≤ s}) where
  toFun w := ⟨(φ ⟨w.1, hsub₁ w.2⟩).1, by
    calc G₂.edist u₂ (φ ⟨w.1, hsub₁ w.2⟩).1
      _ ≤ (G₂.induce B₂').edist ⟨u₂, hu₂⟩ (φ ⟨w.1, hsub₁ w.2⟩) :=
          edist_val_le_induce G₂ B₂' ⟨u₂, hu₂⟩ (φ ⟨w.1, hsub₁ w.2⟩)
      _ = (G₂.induce B₂').edist (φ ⟨u₁, hu₁⟩) (φ ⟨w.1, hsub₁ w.2⟩) := by rw [hroot]
      _ = (G₁.induce B₁').edist ⟨u₁, hu₁⟩ ⟨w.1, hsub₁ w.2⟩ := φ.edist_eq _ _
      _ = G₁.edist u₁ w.1 := edist_induce_eq_of_ball_subset hsub₁ w.2
      _ ≤ s := w.2⟩
  invFun w := ⟨(φ.symm ⟨w.1, hsub₂ w.2⟩).1, by
    calc G₁.edist u₁ (φ.symm ⟨w.1, hsub₂ w.2⟩).1
      _ ≤ (G₁.induce B₁').edist ⟨u₁, hu₁⟩ (φ.symm ⟨w.1, hsub₂ w.2⟩) :=
          edist_val_le_induce G₁ B₁' ⟨u₁, hu₁⟩ (φ.symm ⟨w.1, hsub₂ w.2⟩)
      _ = (G₁.induce B₁').edist (φ.symm ⟨u₂, hu₂⟩) (φ.symm ⟨w.1, hsub₂ w.2⟩) := by
          rw [φ.symm_apply_eq.mpr hroot.symm]
      _ = (G₂.induce B₂').edist ⟨u₂, hu₂⟩ ⟨w.1, hsub₂ w.2⟩ := φ.symm.edist_eq _ _
      _ = G₂.edist u₂ w.1 := edist_induce_eq_of_ball_subset hsub₂ w.2
      _ ≤ s := w.2⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  map_rel_iff' {a b} := φ.map_rel_iff (a := ⟨a.1, hsub₁ a.2⟩) (b := ⟨b.1, hsub₁ b.2⟩)

private lemma closedBallIso_of_le {V₁ : Type w₁} {V₂ : Type w₂} {M : Type u}
    {G₁ : SimpleGraph V₁} {m₁ : V₁ → M} {v₁ : V₁}
    {G₂ : SimpleGraph V₂} {m₂ : V₂ → M} {v₂ : V₂} {r r' : ℕ} (hrr' : r ≤ r')
    (h : ClosedBallIso G₁ m₁ v₁ G₂ m₂ v₂ r') :
    ClosedBallIso G₁ m₁ v₁ G₂ m₂ v₂ r := by
  obtain ⟨φ, hv, hm⟩ := h
  refine ⟨restrictBallIso φ (by simp) (by simp) (Subtype.ext hv)
    (fun x hx ↦ le_trans (show G₁.edist v₁ x ≤ r from hx) (Nat.cast_le.mpr hrr'))
    (fun x hx ↦ le_trans (show G₂.edist v₂ x ≤ r from hx) (Nat.cast_le.mpr hrr')),
    hv, fun u ↦ hm _⟩

private lemma closedBallIso_ball_shift {V₁ : Type w₁} {V₂ : Type w₂} {M : Type u}
    {G₁ : SimpleGraph V₁} {m₁ : V₁ → M} {v₁ : V₁}
    {G₂ : SimpleGraph V₂} {m₂ : V₂ → M} {v₂ : V₂} {r s : ℕ}
    (φ : (G₁.induce {u | G₁.edist v₁ u ≤ r + s}) ≃g
      (G₂.induce {w | G₂.edist v₂ w ≤ r + s}))
    (hv : (φ ⟨v₁, by simp⟩).1 = v₂) (hm : ∀ u, m₂ (φ u).1 = m₁ u.1)
    (u₁ : V₁) (hu₁ : G₁.edist v₁ u₁ ≤ r) :
    let hu₁' : G₁.edist v₁ u₁ ≤ r + s :=
      le_trans hu₁ (Nat.cast_le.mpr (Nat.le_add_right r s))
    ClosedBallIso G₁ m₁ u₁ G₂ m₂ (φ ⟨u₁, hu₁'⟩).1 s := by
  intro hu₁'
  let u₁B : {z : V₁ | G₁.edist v₁ z ≤ r + s} := ⟨u₁, hu₁'⟩
  let u₂B : {z : V₂ | G₂.edist v₂ z ≤ r + s} := φ u₁B
  have hroot : φ ⟨v₁, by simp⟩ = ⟨v₂, by simp⟩ := Subtype.ext hv
  have hd : G₂.edist v₂ u₂B.1 ≤ r := by
    calc G₂.edist v₂ u₂B.1
      _ ≤ (G₂.induce {z | G₂.edist v₂ z ≤ r + s}).edist ⟨v₂, by simp⟩ u₂B :=
          edist_val_le_induce G₂ _ ⟨v₂, by simp⟩ u₂B
      _ = (G₂.induce {z | G₂.edist v₂ z ≤ r + s}).edist (φ ⟨v₁, by simp⟩) (φ u₁B) := by
          rw [hroot]
      _ = (G₁.induce {z | G₁.edist v₁ z ≤ r + s}).edist ⟨v₁, by simp⟩ u₁B := φ.edist_eq _ _
      _ = G₁.edist v₁ u₁ := edist_induce_eq_of_ball_subset
          (fun x hx ↦ le_trans (show G₁.edist v₁ x ≤ r from hx)
            (Nat.cast_le.mpr (Nat.le_add_right r s))) hu₁
      _ ≤ r := hu₁
  refine ⟨restrictBallIso φ hu₁' u₂B.2 rfl ?_ ?_, rfl, fun w ↦ hm _⟩
  · intro w hw
    calc G₁.edist v₁ w ≤ G₁.edist v₁ u₁ + G₁.edist u₁ w := G₁.edist_triangle
      _ ≤ (r : ℕ∞) + (s : ℕ∞) := add_le_add hu₁ hw
      _ = ((r + s : ℕ) : ℕ∞) := (Nat.cast_add r s).symm
  · intro w hw
    calc G₂.edist v₂ w ≤ G₂.edist v₂ u₂B.1 + G₂.edist u₂B.1 w := G₂.edist_triangle
      _ ≤ (r : ℕ∞) + (s : ℕ∞) := add_le_add hd hw
      _ = ((r + s : ℕ) : ℕ∞) := (Nat.cast_add r s).symm

private lemma closedBallIso_induce_of_ball_subset {V : Type w} {M : Type u}
    {G : SimpleGraph V} {m : V → M} {U W : Set V} (hUW : U ⊆ W) {v : U} {r : ℕ}
    (hball : ∀ z : W, (G.induce W).edist ⟨v.1, hUW v.2⟩ z ≤ r → z.1 ∈ U) :
    ClosedBallIso (G.induce U) (fun u ↦ m u.1) v
      (G.induce W) (fun w ↦ m w.1) ⟨v.1, hUW v.2⟩ r := by
  have hfwd : ∀ u : U, (G.induce U).edist v u ≤ r →
      (G.induce W).edist ⟨v.1, hUW v.2⟩ ⟨u.1, hUW u.2⟩ ≤ r :=
    fun u hu ↦ le_trans ((G.induceHomOfLE hUW).toHom.edist_le v u) hu
  have hbwd : ∀ w : W, (hw : (G.induce W).edist ⟨v.1, hUW v.2⟩ w ≤ r) →
      (G.induce U).edist v ⟨w.1, hball w hw⟩ ≤ r := by
    intro w hw
    let iso : G.induce U ≃g (G.induce W).induce {z : W | z.1 ∈ U} :=
      { toFun := fun u ↦ ⟨⟨u.1, hUW u.2⟩, u.2⟩, invFun := fun z ↦ ⟨z.1.1, z.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    calc (G.induce U).edist v ⟨w.1, hball w hw⟩
      _ = ((G.induce W).induce {z : W | z.1 ∈ U}).edist (iso v) (iso ⟨w.1, hball w hw⟩) :=
          (iso.edist_eq _ _).symm
      _ = (G.induce W).edist ⟨v.1, hUW v.2⟩ w := edist_induce_eq_of_ball_subset hball hw
      _ ≤ r := hw
  refine ⟨
    { toFun := fun u ↦ ⟨⟨u.1.1, hUW u.1.2⟩, hfwd u.1 u.2⟩
      invFun := fun w ↦ ⟨⟨w.1.1, hball w.1 w.2⟩, hbwd w.1 w.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl },
    rfl, fun _ ↦ rfl⟩

/-- Isomorphism invariance of a vertex property under mark-preserving graph isomorphisms. -/
@[expose]
def IsIsoInvariant {M : Type u} (P : VertexProperty.{u, w} M) : Prop :=
  ∀ {V₁ V₂ : Type w} (G₁ : SimpleGraph V₁) (m₁ : V₁ → M) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (m₂ : V₂ → M) (v₂ : V₂) (φ : G₁ ≃g G₂),
    φ v₁ = v₂ → (∀ u, m₂ (φ u) = m₁ u) → (P G₁ m₁ v₁ ↔ P G₂ m₂ v₂)

theorem isIsoInvariant_def {M : Type u} (P : VertexProperty.{u, w} M) :
    IsIsoInvariant P ↔
      ∀ {V₁ V₂ : Type w} (G₁ : SimpleGraph V₁) (m₁ : V₁ → M) (v₁ : V₁)
        (G₂ : SimpleGraph V₂) (m₂ : V₂ → M) (v₂ : V₂) (φ : G₁ ≃g G₂),
        φ v₁ = v₂ → (∀ u, m₂ (φ u) = m₁ u) → (P G₁ m₁ v₁ ↔ P G₂ m₂ v₂) := Iff.rfl

/-- `r`-locality of a vertex property: `P G m v` depends only on the rooted marked closed
`r`-ball around `v`. -/
@[expose]
def IsRLocal {M : Type u} (P : VertexProperty.{u, w} M) (r : ℕ) : Prop :=
  ∀ {V₁ V₂ : Type w} (G₁ : SimpleGraph V₁) (m₁ : V₁ → M) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (m₂ : V₂ → M) (v₂ : V₂),
    ClosedBallIso G₁ m₁ v₁ G₂ m₂ v₂ r → (P G₁ m₁ v₁ ↔ P G₂ m₂ v₂)

theorem isRLocal_def {M : Type u} (P : VertexProperty.{u, w} M) (r : ℕ) :
    IsRLocal P r ↔
      ∀ {V₁ V₂ : Type w} (G₁ : SimpleGraph V₁) (m₁ : V₁ → M) (v₁ : V₁)
        (G₂ : SimpleGraph V₂) (m₂ : V₂ → M) (v₂ : V₂),
        ClosedBallIso G₁ m₁ v₁ G₂ m₂ v₂ r → (P G₁ m₁ v₁ ↔ P G₂ m₂ v₂) := Iff.rfl

/-- Every `r`-local vertex property is isomorphism-invariant. -/
theorem IsRLocal.isIsoInvariant {M : Type u} {P : VertexProperty.{u, w} M} {r : ℕ}
    (hP : IsRLocal P r) : IsIsoInvariant P := by
  intro V₁ V₂ G₁ m₁ v₁ G₂ m₂ v₂ φ hv hm
  apply hP
  have hbij : Set.BijOn φ {u | G₁.edist v₁ u ≤ r} {w | G₂.edist v₂ w ≤ r} := by
    refine ⟨fun u hu ↦ ?_, φ.injective.injOn, fun w hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩⟩
    · change G₂.edist v₂ (φ u) ≤ r; rw [← hv, φ.edist_eq]; exact hu
    · change G₁.edist v₁ (φ.symm w) ≤ r
      have hvw : G₂.edist v₂ w ≤ r := hw
      rw [← hv, ← φ.apply_symm_apply w, φ.edist_eq] at hvw; exact hvw
  exact ⟨φ.induce hbij, hv, fun u ↦ hm u.1⟩

/-- If `P` is `r`-local and `r ≤ r'`, then `P` is `r'`-local. -/
theorem IsRLocal.mono {M : Type u} {P : VertexProperty.{u, w} M} {r r' : ℕ}
    (hrr' : r ≤ r') (hP : IsRLocal P r) : IsRLocal P r' :=
  fun G₁ m₁ v₁ G₂ m₂ v₂ hIso ↦ hP G₁ m₁ v₁ G₂ m₂ v₂ (closedBallIso_of_le hrr' hIso)

/-! ### Synchronous cascade and surviving core -/

section Cascade

variable {M : Type u} {V : Type w}

/-- Surviving vertex set `V_t(G, m; P)` after `t` synchronous deletion rounds. -/
@[expose]
def cascadeSet (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M) : ℕ → Set V
  | 0 => Set.univ
  | t + 1 =>
      {v : V | ∃ hv : v ∈ cascadeSet P G m t,
        P (G.induce (cascadeSet P G m t)) (fun u ↦ m u.1) ⟨v, hv⟩}

@[simp]
theorem cascadeSet_zero (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M) :
    cascadeSet P G m 0 = Set.univ := rfl

theorem cascadeSet_succ (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M) (t : ℕ) :
    cascadeSet P G m (t + 1) =
      {v : V | ∃ hv : v ∈ cascadeSet P G m t,
        P (G.induce (cascadeSet P G m t)) (fun u ↦ m u.1) ⟨v, hv⟩} := rfl

@[simp]
theorem mem_cascadeSet_succ (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (t : ℕ) (v : V) :
    v ∈ cascadeSet P G m (t + 1) ↔
      ∃ hv : v ∈ cascadeSet P G m t,
        P (G.induce (cascadeSet P G m t)) (fun u ↦ m u.1) ⟨v, hv⟩ := Iff.rfl

/-- The cascade surviving core vertex set `⋂ t : ℕ, V_t(G, m; P)`. -/
@[expose]
def survivingCoreSet (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M) : Set V :=
  ⋂ t : ℕ, cascadeSet P G m t

@[simp]
theorem mem_survivingCoreSet (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (v : V) :
    v ∈ survivingCoreSet P G m ↔ ∀ t : ℕ, v ∈ cascadeSet P G m t := Set.mem_iInter

/-- The cascade surviving core induced subgraph `G[⋂ t ≥ 0, V_t]`. -/
abbrev survivingCoreGraph (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M) :
    SimpleGraph (survivingCoreSet P G m) :=
  G.induce (survivingCoreSet P G m)

/-- The synchronous cascade vertex sets `(V_t)_{t ≥ 0}` are antitone (`V_{t+1} ⊆ V_t`). -/
theorem cascadeSet_antitone (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M) :
    Antitone (cascadeSet P G m) := antitone_nat_of_succ_le fun _ _ hv ↦ hv.1

/-- The surviving core is contained in `V_t` for every round `t`. -/
theorem survivingCoreSet_subset_cascadeSet (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (t : ℕ) :
    survivingCoreSet P G m ⊆ cascadeSet P G m t := Set.iInter_subset _ t

/-- On a finite vertex set, the synchronous cascade stabilizes in finitely many rounds. -/
theorem cascadeSet_stabilizes_of_finite [Finite V] (P : VertexProperty.{u, w} M)
    (G : SimpleGraph V) (m : V → M) :
    ∃ T : ℕ, survivingCoreSet P G m = cascadeSet P G m T := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (cascadeSet P G m)
  have hstep : ∃ T : ℕ, cascadeSet P G m (T + 1) = cascadeSet P G m T := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨i, Set.Subset.antisymm (cascadeSet_antitone P G m (Nat.le_succ i)) ?_⟩
      rw [heq]; exact cascadeSet_antitone P G m hlt
    · refine ⟨j, Set.Subset.antisymm (cascadeSet_antitone P G m (Nat.le_succ j)) ?_⟩
      rw [← heq]; exact cascadeSet_antitone P G m hgt
  obtain ⟨T, hT⟩ := hstep
  have hconst : ∀ k : ℕ, cascadeSet P G m (T + k) = cascadeSet P G m T := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, cascadeSet_succ, ih]; exact hT
  refine ⟨T, Set.Subset.antisymm (survivingCoreSet_subset_cascadeSet P G m T) fun v hv ↦ ?_⟩
  rw [mem_survivingCoreSet]; intro t
  rcases le_or_gt t T with hle | hgt
  · exact cascadeSet_antitone P G m hle hv
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hgt); rw [hconst k]; exact hv

end Cascade

/-! ### Lemma 1.1: Locality of finite-round survival -/

private lemma round_step_iff_of_ball_iso {M : Type u} {P : VertexProperty.{u, w} M} {r : ℕ}
    (hP : IsRLocal P r) {V₁ V₂ : Type w}
    {G₁ : SimpleGraph V₁} {m₁ : V₁ → M} {v₁ : V₁}
    {G₂ : SimpleGraph V₂} {m₂ : V₂ → M} {v₂ : V₂}
    {S₁ : Set V₁} {S₂ : Set V₂}
    (φr : (G₁.induce {u | G₁.edist v₁ u ≤ r}) ≃g (G₂.induce {w | G₂.edist v₂ w ≤ r}))
    (hvr : (φr ⟨v₁, by simp⟩).1 = v₂) (hmr : ∀ u, m₂ (φr u).1 = m₁ u.1)
    (hS : ∀ u : {u | G₁.edist v₁ u ≤ r}, u.1 ∈ S₁ ↔ (φr u).1 ∈ S₂)
    (hv₁ : v₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    P (G₁.induce S₁) (fun u ↦ m₁ u.1) ⟨v₁, hv₁⟩ ↔
      P (G₂.induce S₂) (fun w ↦ m₂ w.1) ⟨v₂, hv₂⟩ := by
  let B₁ := {u : V₁ | G₁.edist v₁ u ≤ r}
  let B₂ := {w : V₂ | G₂.edist v₂ w ≤ r}
  have hloc₁ : P (G₁.induce S₁) (fun u ↦ m₁ u.1) ⟨v₁, hv₁⟩ ↔
      P (G₁.induce (B₁ ∩ S₁)) (fun u ↦ m₁ u.1) ⟨v₁, ⟨by simp [B₁], hv₁⟩⟩ :=
    (hP (G₁.induce (B₁ ∩ S₁)) (fun u ↦ m₁ u.1) ⟨v₁, ⟨by simp [B₁], hv₁⟩⟩
      (G₁.induce S₁) (fun w ↦ m₁ w.1) ⟨v₁, hv₁⟩
      (closedBallIso_induce_of_ball_subset Set.inter_subset_right fun z hz ↦
        ⟨le_trans (edist_val_le_induce G₁ S₁ ⟨v₁, hv₁⟩ z) hz, z.2⟩)).symm
  have hloc₂ : P (G₂.induce S₂) (fun w ↦ m₂ w.1) ⟨v₂, hv₂⟩ ↔
      P (G₂.induce (B₂ ∩ S₂)) (fun w ↦ m₂ w.1) ⟨v₂, ⟨by simp [B₂], hv₂⟩⟩ :=
    (hP (G₂.induce (B₂ ∩ S₂)) (fun w ↦ m₂ w.1) ⟨v₂, ⟨by simp [B₂], hv₂⟩⟩
      (G₂.induce S₂) (fun w ↦ m₂ w.1) ⟨v₂, hv₂⟩
      (closedBallIso_induce_of_ball_subset Set.inter_subset_right fun z hz ↦
        ⟨le_trans (edist_val_le_induce G₂ S₂ ⟨v₂, hv₂⟩ z) hz, z.2⟩)).symm
  let ψ : G₁.induce (B₁ ∩ S₁) ≃g G₂.induce (B₂ ∩ S₂) :=
    { toFun := fun u ↦ ⟨(φr ⟨u.1, u.2.1⟩).1,
        ⟨(φr ⟨u.1, u.2.1⟩).2, (hS ⟨u.1, u.2.1⟩).mp u.2.2⟩⟩
      invFun := fun w ↦ ⟨(φr.symm ⟨w.1, w.2.1⟩).1,
        ⟨(φr.symm ⟨w.1, w.2.1⟩).2, by
          refine (hS (φr.symm ⟨w.1, w.2.1⟩)).mpr ?_
          rw [φr.apply_symm_apply]
          exact w.2.2⟩⟩
      left_inv := fun u ↦ by apply Subtype.ext; simp only [Subtype.eta, φr.symm_apply_apply]
      right_inv := fun w ↦ by apply Subtype.ext; simp only [Subtype.eta, φr.apply_symm_apply]
      map_rel_iff' := fun {a b} ↦ φr.map_rel_iff (a := ⟨a.1, a.2.1⟩) (b := ⟨b.1, b.2.1⟩) }
  have hiso := hP.isIsoInvariant (G₁.induce (B₁ ∩ S₁)) (fun u ↦ m₁ u.1) ⟨v₁, ⟨by simp [B₁], hv₁⟩⟩
    (G₂.induce (B₂ ∩ S₂)) (fun w ↦ m₂ w.1) ⟨v₂, ⟨by simp [B₂], hv₂⟩⟩ ψ (Subtype.ext hvr)
    (fun u ↦ hmr ⟨u.1, u.2.1⟩)
  exact hloc₁.trans (hiso.trans hloc₂.symm)

/-- **Lemma 1.1 (Locality of finite-round survival)**: If `P` is `r`-local, then for every
`R : ℕ`, membership in `V_R(G, m; P)` is `r * R`-local. -/
theorem finite_round_locality {M : Type u} {P : VertexProperty.{u, w} M} {r : ℕ}
    (hP : IsRLocal P r) (R : ℕ) :
    IsRLocal ⟨fun {_} G m v ↦ v ∈ cascadeSet P G m R⟩ (r * R) := by
  induction R with
  | zero => intro _ _ _ _ _ _ _ _ _; simp
  | succ R ih =>
      intro V₁ V₂ G₁ m₁ v₁ G₂ m₂ v₂ hIso
      have hmul : r * (R + 1) = r + r * R := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hmul] at hIso
      obtain ⟨φ, hv, hm⟩ := hIso
      let B₁ := {u : V₁ | G₁.edist v₁ u ≤ r}
      have hB₁ : ∀ u : B₁, G₁.edist v₁ u.1 ≤ r + r * R :=
        fun u ↦ le_trans u.2 (Nat.cast_le.mpr (Nat.le_add_right r (r * R)))
      let φr := restrictBallIso φ (by simp) (by simp) (Subtype.ext hv)
        (fun x hx ↦ le_trans (show G₁.edist v₁ x ≤ r from hx)
          (Nat.cast_le.mpr (Nat.le_add_right r (r * R))))
        (fun x hx ↦ le_trans (show G₂.edist v₂ x ≤ r from hx)
          (Nat.cast_le.mpr (Nat.le_add_right r (r * R))))
      have hS_agree : ∀ u : B₁, u.1 ∈ cascadeSet P G₁ m₁ R ↔
          (φr u).1 ∈ cascadeSet P G₂ m₂ R := fun u ↦
        ih G₁ m₁ u.1 G₂ m₂ (φ ⟨u.1, hB₁ u⟩).1 (closedBallIso_ball_shift φ hv hm u.1 u.2)
      have hv_r : (φr ⟨v₁, by simp⟩).1 = v₂ := hv
      have hv_agree : v₁ ∈ cascadeSet P G₁ m₁ R ↔ v₂ ∈ cascadeSet P G₂ m₂ R := by
        have h0 := hS_agree ⟨v₁, by simp [B₁]⟩
        rwa [hv_r] at h0
      simp only [mem_cascadeSet_succ]
      refine ⟨fun ⟨hv₁, hP₁⟩ ↦ ?_, fun ⟨hv₂, hP₂⟩ ↦ ?_⟩
      · have hv₂ := hv_agree.mp hv₁
        exact ⟨hv₂, (round_step_iff_of_ball_iso hP φr hv (fun u ↦ hm _) hS_agree hv₁ hv₂).mp hP₁⟩
      · have hv₁ := hv_agree.mpr hv₂
        exact ⟨hv₁, (round_step_iff_of_ball_iso hP φr hv (fun u ↦ hm _) hS_agree hv₁ hv₂).mpr hP₂⟩

/-! ### Sequential core, maximum stable subgraph, and Lemma 1.2 -/

/-- Monotone non-decreasing (MND) vertex property: if `U ⊆ W` and `v ∈ U` satisfies `P` in
`G[U]`, then `v` also satisfies `P` in `G[W]`. -/
@[expose]
def IsMND {M : Type u} (P : VertexProperty.{u, w} M) : Prop :=
  ∀ {V : Type w} (G : SimpleGraph V) (m : V → M) (U W : Set V) (hUW : U ⊆ W) (v : U),
    P (G.induce U) (fun u ↦ m u.1) v → P (G.induce W) (fun u ↦ m u.1) ⟨v.1, hUW v.2⟩

theorem isMND_def {M : Type u} (P : VertexProperty.{u, w} M) :
    IsMND P ↔
      ∀ {V : Type w} (G : SimpleGraph V) (m : V → M) (U W : Set V) (hUW : U ⊆ W) (v : U),
        P (G.induce U) (fun u ↦ m u.1) v → P (G.induce W) (fun u ↦ m u.1) ⟨v.1, hUW v.2⟩ :=
  Iff.rfl

/-- Under isomorphism invariance, `IsMND P` is equivalent to monotonicity under mark-preserving
graph embeddings `G₁ ↪g G₂`. -/
theorem isMND_iff_embedding {M : Type u} {P : VertexProperty.{u, w} M}
    (hIso : IsIsoInvariant P) :
    IsMND P ↔
      ∀ {V₁ V₂ : Type w} (G₁ : SimpleGraph V₁) (m₁ : V₁ → M)
        (G₂ : SimpleGraph V₂) (m₂ : V₂ → M) (ι : G₁ ↪g G₂),
        (∀ u, m₂ (ι u) = m₁ u) → ∀ v, P G₁ m₁ v → P G₂ m₂ (ι v) := by
  refine ⟨fun hmnd V₁ V₂ G₁ m₁ G₂ m₂ ι hm v hv ↦ ?_, fun hemb V G m U W hUW v hv ↦
    hemb (G.induce U) (fun u ↦ m u.1) (G.induce W) (fun u ↦ m u.1)
      (G.induceHomOfLE hUW) (fun _ ↦ rfl) v hv⟩
  let φ : G₁ ≃g G₂.induce (Set.range ι) :=
    { toFun := fun u ↦ ⟨ι u, ⟨u, rfl⟩⟩, invFun := fun w ↦ w.2.choose
      left_inv := fun u ↦ ι.injective (⟨ι u, ⟨u, rfl⟩⟩ : Set.range ι).2.choose_spec
      right_inv := fun w ↦ Subtype.ext w.2.choose_spec, map_rel_iff' := ι.map_rel_iff }
  have hv' := (hIso G₁ m₁ v (G₂.induce (Set.range ι)) (fun u ↦ m₂ u.1) ⟨ι v, ⟨v, rfl⟩⟩
    φ rfl (fun u ↦ hm u)).mp hv
  have hv'' := hmnd G₂ m₂ (Set.range ι) Set.univ (Set.subset_univ _) ⟨ι v, ⟨v, rfl⟩⟩ hv'
  exact (hIso (G₂.induce Set.univ) (fun u ↦ m₂ u.1) ⟨ι v, trivial⟩
    G₂ m₂ (ι v) (SimpleGraph.induceUnivIso G₂) rfl (fun _ ↦ rfl)).mp hv''

section Sequential

variable {M : Type u} {V : Type w}

/-- `U ⊆ V` induces a `P`-stable subgraph if every `v ∈ U` satisfies `P` in `(G[U], m|_U)`. -/
@[expose]
def IsStableSubgraph (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (U : Set V) : Prop :=
  ∀ v : U, P (G.induce U) (fun u ↦ m u.1) v

theorem isStableSubgraph_def (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (U : Set V) :
    IsStableSubgraph P G m U ↔ ∀ v : U, P (G.induce U) (fun u ↦ m u.1) v := Iff.rfl

/-- `U ⊆ V` induces the maximum `P`-stable subgraph with respect to inclusion. -/
@[expose]
def IsMaxStableSubgraph (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (U : Set V) : Prop :=
  IsStableSubgraph P G m U ∧ ∀ W : Set V, IsStableSubgraph P G m W → W ⊆ U

theorem isMaxStableSubgraph_def (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (U : Set V) :
    IsMaxStableSubgraph P G m U ↔
      IsStableSubgraph P G m U ∧ ∀ W : Set V, IsStableSubgraph P G m W → W ⊆ U := Iff.rfl

/-- The maximum `P`-stable subgraph with respect to inclusion, when it exists, is unique. -/
theorem IsMaxStableSubgraph.unique {P : VertexProperty.{u, w} M} {G : SimpleGraph V} {m : V → M}
    {U₁ U₂ : Set V} (h₁ : IsMaxStableSubgraph P G m U₁) (h₂ : IsMaxStableSubgraph P G m U₂) :
    U₁ = U₂ := Set.Subset.antisymm (h₂.2 U₁ h₁.1) (h₁.2 U₂ h₂.1)

/-- Residual vertex set `W_k` after `k` steps of sequential deletion along `x : ℕ → V`. -/
@[expose]
noncomputable def sequentialSet (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (x : ℕ → V) : ℕ → Set V
  | 0 => Set.univ
  | k + 1 =>
      let W := sequentialSet P G m x k
      by
        classical
        exact if _ : ∃ hk : x k ∈ W, ¬ P (G.induce W) (fun u ↦ m u.1) ⟨x k, hk⟩ then
          W \ {x k}
        else
          W

@[simp]
theorem sequentialSet_zero (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (x : ℕ → V) : sequentialSet P G m x 0 = Set.univ := rfl

theorem sequentialSet_succ_of_fail (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (x : ℕ → V) {k : ℕ} (hk : x k ∈ sequentialSet P G m x k)
    (hfail : ¬ P (G.induce (sequentialSet P G m x k)) (fun u ↦ m u.1) ⟨x k, hk⟩) :
    sequentialSet P G m x (k + 1) = sequentialSet P G m x k \ {x k} := by
  simp only [sequentialSet]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hk, hfail⟩)

theorem sequentialSet_succ_of_not_fail (P : VertexProperty.{u, w} M) (G : SimpleGraph V)
    (m : V → M) (x : ℕ → V) {k : ℕ}
    (h : ∀ hk : x k ∈ sequentialSet P G m x k,
      P (G.induce (sequentialSet P G m x k)) (fun u ↦ m u.1) ⟨x k, hk⟩) :
    sequentialSet P G m x (k + 1) = sequentialSet P G m x k := by
  simp only [sequentialSet]; split_ifs with h'
  · obtain ⟨hk, hfail⟩ := h'; exact False.elim (hfail (h hk))
  · rfl

theorem sequentialSet_antitone (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (x : ℕ → V) : Antitone (sequentialSet P G m x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases h : ∃ hk : x k ∈ sequentialSet P G m x k,
      ¬ P (G.induce (sequentialSet P G m x k)) (fun u ↦ m u.1) ⟨x k, hk⟩
  · obtain ⟨hk, hfail⟩ := h
    rw [sequentialSet_succ_of_fail P G m x hk hfail]; exact Set.sdiff_subset
  · rw [sequentialSet_succ_of_not_fail P G m x (fun hk ↦ by by_contra hf; exact h ⟨hk, hf⟩)]

/-- The sequential core `W_∞ = ⋂ k : ℕ, W_k` along `x : ℕ → V`. -/
@[expose]
noncomputable def sequentialCoreSet (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (x : ℕ → V) : Set V :=
  ⋂ k : ℕ, sequentialSet P G m x k

@[simp]
theorem mem_sequentialCoreSet (P : VertexProperty.{u, w} M) (G : SimpleGraph V) (m : V → M)
    (x : ℕ → V) (v : V) :
    v ∈ sequentialCoreSet P G m x ↔ ∀ k : ℕ, v ∈ sequentialSet P G m x k := Set.mem_iInter

end Sequential

/-- A sequence `x : ℕ → V` visits every vertex of `V` infinitely often. -/
@[expose]
def VisitsInfinitelyOften {V : Type w} (x : ℕ → V) : Prop :=
  ∀ v : V, ∀ N : ℕ, ∃ k ≥ N, x k = v

theorem visitsInfinitelyOften_def {V : Type w} (x : ℕ → V) :
    VisitsInfinitelyOften x ↔ ∀ v : V, ∀ N : ℕ, ∃ k ≥ N, x k = v := Iff.rfl

/-- Every nonempty countable vertex set admits a sequence visiting every vertex infinitely
often. -/
theorem exists_visitsInfinitelyOften {V : Type w} [Countable V] [Nonempty V] :
    ∃ x : ℕ → V, VisitsInfinitelyOften x := by
  obtain ⟨f, hf⟩ := exists_surjective_nat V
  refine ⟨fun k ↦ f (Nat.unpair k).1, fun v N ↦ ?_⟩
  obtain ⟨a, ha⟩ := hf v
  exact ⟨Nat.pair a N, Nat.right_le_pair a N, by simp [Nat.unpair_pair, ha]⟩

private lemma finite_closedBall_of_locallyFinite {V : Type w} {G : SimpleGraph V}
    (hfin : G.LocallyFinite) (v : V) (r : ℕ) :
    {u : V | G.edist v u ≤ r}.Finite := by
  induction r with
  | zero =>
      have heq : {u : V | G.edist v u ≤ (0 : ℕ)} = {v} := by
        ext u; simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero,
          G.edist_eq_zero_iff, Set.mem_singleton_iff]; exact eq_comm
      rw [heq]; exact Set.finite_singleton v
  | succ r ih =>
      have hsub : {u : V | G.edist v u ≤ (r + 1 : ℕ)} ⊆
          {u : V | G.edist v u ≤ r} ∪ ⋃ u ∈ {u : V | G.edist v u ≤ r}, G.neighborSet u := by
        intro w hw
        obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) hw)
        cases hrev : p.reverse with
        | nil => left; simp
        | @cons _ z _ hadj q =>
            right; rw [Set.mem_iUnion]
            refine ⟨z, Set.mem_iUnion.mpr ⟨?_, hadj.symm⟩⟩
            have hlen_rev : p.reverse.length = p.length := Walk.length_reverse p
            rw [hrev, Walk.length_cons] at hlen_rev
            have h1 : ((q.length + 1 : ℕ) : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by
              rw [hlen_rev, hp]; exact hw
            have hq_le : (q.reverse.length : ℕ∞) ≤ r := by
              rw [Walk.length_reverse]
              exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp h1))
            exact le_trans (G.edist_le q.reverse) hq_le
      exact (ih.union (ih.biUnion fun u _ ↦ Set.toFinite (G.neighborSet u))).subset hsub

private lemma eventually_closedBall_subset_iInter {V : Type w} {G : SimpleGraph V}
    (hfin : G.LocallyFinite) (A : ℕ → Set V) (hanti : Antitone A)
    {v : V} (hv : v ∈ ⋂ t : ℕ, A t) (r : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ w : A t,
      (G.induce (A t)).edist ⟨v, Set.mem_iInter.mp hv t⟩ w ≤ r → w.1 ∈ ⋂ s : ℕ, A s := by
  classical
  let B := {u : V | G.edist v u ≤ r}
  have hB : B.Finite := finite_closedBall_of_locallyFinite hfin v r
  have hD : (B \ ⋂ s : ℕ, A s).Finite := hB.sdiff
  have hexT : ∀ S : Finset V, (∀ x ∈ S, x ∈ B \ ⋂ s : ℕ, A s) → ∃ T : ℕ, ∀ u ∈ S, u ∉ A T := by
    intro S; induction S using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, by simp⟩
    | @insert a s _ ih =>
        intro hS
        obtain ⟨T₁, hT₁⟩ := ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
        have haD := hS a (Finset.mem_insert_self a s)
        obtain ⟨t₀, ht₀⟩ := not_forall.mp (Set.mem_iInter.not.mp haD.2)
        refine ⟨max T₁ t₀, fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact fun hmem ↦ ht₀ (hanti (le_max_right T₁ t₀) hmem)
        · exact fun hmem ↦ hT₁ u hus (hanti (le_max_left T₁ t₀) hmem)
  obtain ⟨T, hT⟩ := hexT hD.toFinset fun x hx ↦ hD.mem_toFinset.mp hx
  refine ⟨T, fun t ht w hw ↦ ?_⟩
  have hwB : w.1 ∈ B := le_trans (edist_val_le_induce G (A t) ⟨v, Set.mem_iInter.mp hv t⟩ w) hw
  by_contra hwNot
  exact hT w.1 (hD.mem_toFinset.mpr ⟨hwB, hwNot⟩) (hanti ht w.2)

/-- **Lemma 1.2 (Maximum stable subgraph, part 1)**: If `G` is locally finite and `P` is MND and
`r`-local, then `G_∞` is the maximum `P`-stable induced subgraph of `G` with respect to
inclusion. -/
theorem survivingCore_isMaxStableSubgraph {M : Type u} {V : Type w}
    {P : VertexProperty.{u, w} M} {G : SimpleGraph V} {m : V → M} {r : ℕ}
    (hfin : G.LocallyFinite) (hmnd : IsMND P) (hloc : IsRLocal P r) :
    IsMaxStableSubgraph P G m (survivingCoreSet P G m) := by
  refine ⟨fun v ↦ ?_, fun W hW ↦ ?_⟩
  · obtain ⟨T, hT⟩ := eventually_closedBall_subset_iInter hfin
      (cascadeSet P G m) (cascadeSet_antitone P G m) v.2 r
    have hvT1 : v.1 ∈ cascadeSet P G m (T + 1) := Set.mem_iInter.mp v.2 (T + 1)
    have hIso := closedBallIso_induce_of_ball_subset (m := m)
      (survivingCoreSet_subset_cascadeSet P G m T) (hT T le_rfl)
    exact (hloc _ _ _ _ _ _ hIso).mpr hvT1.2
  · have hW_sub : ∀ t : ℕ, W ⊆ cascadeSet P G m t := by
      intro t; induction t with
      | zero => exact Set.subset_univ W
      | succ t ih =>
          intro w hw; exact ⟨ih hw, hmnd G m W (cascadeSet P G m t) ih ⟨w, hw⟩ (hW ⟨w, hw⟩)⟩
    intro w hw; exact Set.mem_iInter.mpr fun t ↦ hW_sub t hw

/-- **Lemma 1.2 (Sequential order independence, part 2)**: If `G` is locally finite, `P` is MND
and `r`-local, and `x : ℕ → V` visits every vertex infinitely often, then the surviving core
vertex set equals the sequential core `W_∞(x)`. -/
theorem survivingCoreSet_eq_sequentialCoreSet {M : Type u} {V : Type w}
    {P : VertexProperty.{u, w} M} {G : SimpleGraph V} {m : V → M} {r : ℕ} {x : ℕ → V}
    (hfin : G.LocallyFinite) (hmnd : IsMND P) (hloc : IsRLocal P r)
    (hx : VisitsInfinitelyOften x) :
    survivingCoreSet P G m = sequentialCoreSet P G m x := by
  have hmax := survivingCore_isMaxStableSubgraph (P := P) (m := m) hfin hmnd hloc
  have hsub : ∀ k : ℕ, survivingCoreSet P G m ⊆ sequentialSet P G m x k := by
    intro k; induction k with
    | zero => exact Set.subset_univ _
    | succ k ih =>
        intro v hv
        by_cases hxk : x k ∈ survivingCoreSet P G m
        · have hPx := hmnd G m (survivingCoreSet P G m) (sequentialSet P G m x k)
            ih ⟨x k, hxk⟩ (hmax.1 ⟨x k, hxk⟩)
          rw [sequentialSet_succ_of_not_fail P G m x (fun _ ↦ hPx)]; exact ih hv
        · have hne : v ≠ x k := fun h ↦ hxk (h ▸ hv)
          by_cases hcond : ∃ h1 : x k ∈ sequentialSet P G m x k,
              ¬ P (G.induce (sequentialSet P G m x k)) (fun w ↦ m w.1) ⟨x k, h1⟩
          · obtain ⟨h1, h2⟩ := hcond
            rw [sequentialSet_succ_of_fail P G m x h1 h2]; exact ⟨ih hv, hne⟩
          · rw [sequentialSet_succ_of_not_fail P G m x (fun hk ↦ by
              by_contra hfail; exact hcond ⟨hk, hfail⟩)]
            exact ih hv
  refine Set.Subset.antisymm (fun v hv ↦ Set.mem_iInter.mpr fun k ↦ hsub k hv) (hmax.2 _ ?_)
  intro v; by_contra hfail
  obtain ⟨k₀, hk₀⟩ := eventually_closedBall_subset_iInter hfin
    (sequentialSet P G m x) (sequentialSet_antitone P G m x) v.2 r
  obtain ⟨k', hk'ge, hxk'⟩ := hx v.1 k₀
  have hvk' : v.1 ∈ sequentialSet P G m x k' := Set.mem_iInter.mp v.2 k'
  have hIso := closedBallIso_induce_of_ball_subset (m := m)
    (Set.iInter_subset (sequentialSet P G m x) k') (hk₀ k' hk'ge)
  have hfail_k' : ¬ P (G.induce (sequentialSet P G m x k')) (fun u ↦ m u.1)
      ⟨x k', hxk' ▸ hvk'⟩ := by
    intro hok; exact hfail ((hloc _ _ _ _ _ _ hIso).mpr (by simpa [hxk'] using hok))
  have hv_next : v.1 ∈ sequentialSet P G m x (k' + 1) := Set.mem_iInter.mp v.2 (k' + 1)
  rw [sequentialSet_succ_of_fail P G m x (hxk' ▸ hvk') hfail_k',
    Set.mem_sdiff, Set.mem_singleton_iff] at hv_next
  exact hv_next.2 hxk'.symm

/-! ### Remark 1.1: Counterexamples to necessity of MND and local finiteness -/

/-- The maximum-degree vertex property `deg_G(v) ≤ d` formulated via neighbor-set cardinality. -/
@[expose]
def maxDegreeProp {M : Type u} (d : ℕ) : VertexProperty.{u, w} M :=
  ⟨fun G _ v ↦ (G.neighborSet v).encard ≤ d⟩

@[simp]
theorem maxDegreeProp_apply {M : Type u} {V : Type w} (d : ℕ)
    (G : SimpleGraph V) (m : V → M) (v : V) :
    maxDegreeProp d G m v ↔ (G.neighborSet v).encard ≤ d := Iff.rfl

theorem maxDegreeProp_iff_degree_le {M : Type u} {V : Type w} (d : ℕ)
    (G : SimpleGraph V) (m : V → M) (v : V) [Fintype (G.neighborSet v)] :
    maxDegreeProp d G m v ↔ G.degree v ≤ d := by simp [maxDegreeProp]

/-- The minimum-degree vertex property `deg_G(v) ≥ d` formulated via neighbor-set cardinality. -/
@[expose]
def minDegreeProp {M : Type u} (d : ℕ) : VertexProperty.{u, w} M :=
  ⟨fun G _ v ↦ (d : ℕ∞) ≤ (G.neighborSet v).encard⟩

@[simp]
theorem minDegreeProp_apply {M : Type u} {V : Type w} (d : ℕ)
    (G : SimpleGraph V) (m : V → M) (v : V) :
    minDegreeProp d G m v ↔ (d : ℕ∞) ≤ (G.neighborSet v).encard := Iff.rfl

theorem minDegreeProp_iff_le_degree {M : Type u} {V : Type w} (d : ℕ)
    (G : SimpleGraph V) (m : V → M) (v : V) [Fintype (G.neighborSet v)] :
    minDegreeProp d G m v ↔ d ≤ G.degree v := by simp [minDegreeProp]

/-- The 5-vertex path graph `0 - 1 - 2 - 3 - 4` on `Fin 5`. -/
@[expose]
def pathFiveGraph : SimpleGraph (Fin 5) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp]
theorem pathFiveGraph_adj (i j : Fin 5) :
    pathFiveGraph.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

instance instDecidableRelPathFiveAdj : DecidableRel pathFiveGraph.Adj :=
  fun i j ↦ decidable_of_iff (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (pathFiveGraph_adj i j).symm

private lemma pathFive_deg_0 :
    ((pathFiveGraph.induce Set.univ).neighborSet ⟨0, trivial⟩).encard = 1 := by
  have h : ((pathFiveGraph.induce Set.univ).neighborSet ⟨0, trivial⟩) = {⟨1, trivial⟩} := by
    ext ⟨j, hj⟩; cases hj; fin_cases j <;> decide
  rw [h, Set.encard_singleton]

private lemma pathFive_deg_1 :
    ((pathFiveGraph.induce Set.univ).neighborSet ⟨1, trivial⟩).encard = 2 := by
  have h : ((pathFiveGraph.induce Set.univ).neighborSet ⟨1, trivial⟩) =
      {⟨0, trivial⟩, ⟨2, trivial⟩} := by
    ext ⟨j, hj⟩; cases hj; fin_cases j <;> decide
  rw [h, Set.encard_pair (by decide)]

private lemma pathFive_deg_2 :
    ((pathFiveGraph.induce Set.univ).neighborSet ⟨2, trivial⟩).encard = 2 := by
  have h : ((pathFiveGraph.induce Set.univ).neighborSet ⟨2, trivial⟩) =
      {⟨1, trivial⟩, ⟨3, trivial⟩} := by
    ext ⟨j, hj⟩; cases hj; fin_cases j <;> decide
  rw [h, Set.encard_pair (by decide)]

private lemma pathFive_deg_3 :
    ((pathFiveGraph.induce Set.univ).neighborSet ⟨3, trivial⟩).encard = 2 := by
  have h : ((pathFiveGraph.induce Set.univ).neighborSet ⟨3, trivial⟩) =
      {⟨2, trivial⟩, ⟨4, trivial⟩} := by
    ext ⟨j, hj⟩; cases hj; fin_cases j <;> decide
  rw [h, Set.encard_pair (by decide)]

private lemma pathFive_deg_4 :
    ((pathFiveGraph.induce Set.univ).neighborSet ⟨4, trivial⟩).encard = 1 := by
  have h : ((pathFiveGraph.induce Set.univ).neighborSet ⟨4, trivial⟩) = {⟨3, trivial⟩} := by
    ext ⟨j, hj⟩; cases hj; fin_cases j <;> decide
  rw [h, Set.encard_singleton]

/-- **Remark 1.1 (Necessity of MND)**: On the 5-vertex path `0 - 1 - 2 - 3 - 4` with property
`P(v; G) ↔ deg_G(v) ≤ 1` (`maxDegreeProp 1`), the synchronous surviving core is `{0, 4}`,
whereas `{0, 1, 3, 4}` is a strictly larger `P`-stable induced subgraph. -/
theorem pathFive_mnd_counterexample :
    let P : VertexProperty.{0, 0} Unit := maxDegreeProp 1
    let m : Fin 5 → Unit := fun _ ↦ ()
    survivingCoreSet P pathFiveGraph m = ({0, 4} : Set (Fin 5)) ∧
      IsStableSubgraph P pathFiveGraph m ({0, 1, 3, 4} : Set (Fin 5)) ∧
      ({0, 4} : Set (Fin 5)) ⊂ ({0, 1, 3, 4} : Set (Fin 5)) := by
  dsimp only
  have hV1 : cascadeSet (maxDegreeProp 1) pathFiveGraph (fun _ ↦ ()) 1 =
      ({0, 4} : Set (Fin 5)) := by
    ext i
    simp only [mem_cascadeSet_succ, cascadeSet_zero, Set.mem_univ, exists_true_left,
      maxDegreeProp_apply, Nat.cast_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i
    · rw [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, pathFive_deg_0]; simp
    · rw [show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, pathFive_deg_1]; simp
    · rw [show (⟨2, by omega⟩ : Fin 5) = 2 from rfl, pathFive_deg_2]; simp
    · rw [show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, pathFive_deg_3]; simp
    · rw [show (⟨4, by omega⟩ : Fin 5) = 4 from rfl, pathFive_deg_4]; simp
  have hVt : ∀ t : ℕ,
      cascadeSet (maxDegreeProp 1) pathFiveGraph (fun _ ↦ ()) (t + 1) =
        ({0, 4} : Set (Fin 5)) := by
    intro t; induction t with
    | zero => exact hV1
    | succ t ih =>
        rw [cascadeSet_succ, ih]; ext i
        simp only [maxDegreeProp_apply, Nat.cast_one, Set.mem_ofPred_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, ?_⟩⟩
        have hempty : ((pathFiveGraph.induce ({0, 4} : Set (Fin 5))).neighborSet ⟨i, hi⟩) = ∅ := by
          ext ⟨j, hj⟩; rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
        simp [hempty]
  refine ⟨?_, ?_, ?_⟩
  · ext i; simp only [mem_survivingCoreSet]
    refine ⟨fun h ↦ hV1 ▸ h 1, fun hi t ↦ ?_⟩
    cases t with | zero => trivial | succ t => rw [hVt t]; exact hi
  · intro ⟨i, hi⟩; simp only [maxDegreeProp_apply, Nat.cast_one]
    refine (Set.encard_le_one_iff_subsingleton).mpr fun ⟨a, ha⟩ _ ⟨b, hb⟩ _ ↦ ?_
    rcases hi with rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;> simp_all
  · refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · rcases hx with rfl | rfl <;> simp
    · have h1 : (1 : Fin 5) ∈ ({0, 4} : Set (Fin 5)) := hsub (by simp)
      rcases h1 with h1 | h1 <;> simp at h1

/-- Vertex type of the spider with growing arms: center `none` and `j`-th vertex (`0 ≤ j ≤ i`)
along the `i`-th arm (`i : ℕ`), which is a path of length `i + 1` from the center. -/
abbrev SpiderVertex := Option (Σ i : ℕ, Fin (i + 1))

/-- The spider graph with growing arms: for each `i : ℕ`, the `i`-th arm is a path of `i + 1`
vertices attached at `j = 0` to the center `none`. -/
@[expose]
def growingArmsSpiderGraph : SimpleGraph SpiderVertex where
  Adj
    | none, none => False
    | none, some p => p.2.1 = 0
    | some p, none => p.2.1 = 0
    | some p, some q => p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun v h ↦ by cases v with | none => exact h | some p => omega⟩

theorem not_growingArmsSpiderGraph_adj_none_none :
    ¬ growingArmsSpiderGraph.Adj none none := not_false

@[simp]
theorem growingArmsSpiderGraph_adj_none_some (p : Σ i : ℕ, Fin (i + 1)) :
    growingArmsSpiderGraph.Adj none (some p) ↔ p.2.1 = 0 := Iff.rfl

@[simp]
theorem growingArmsSpiderGraph_adj_some_none (p : Σ i : ℕ, Fin (i + 1)) :
    growingArmsSpiderGraph.Adj (some p) none ↔ p.2.1 = 0 := Iff.rfl

@[simp]
theorem growingArmsSpiderGraph_adj_some_some (p q : Σ i : ℕ, Fin (i + 1)) :
    growingArmsSpiderGraph.Adj (some p) (some q) ↔
      p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1) := Iff.rfl

private def spiderStageSet (t : ℕ) : Set SpiderVertex :=
  {v | match v with | none => True | some p => p.2.1 + t ≤ p.1}

private lemma spider_arm_tip_encard_le_one {U : Set SpiderVertex}
    {p : Σ i : ℕ, Fin (i + 1)} (hp : (some p : SpiderVertex) ∈ U)
    (hmax : ∀ q : Σ i : ℕ, Fin (i + 1), (some q : SpiderVertex) ∈ U → q.1 = p.1 → q.2.1 ≤ p.2.1) :
    ((growingArmsSpiderGraph.induce U).neighborSet ⟨some p, hp⟩).encard ≤ 1 := by
  refine (Set.encard_le_one_iff_subsingleton).mpr fun ⟨a, ha⟩ hadj_a ⟨b, hb⟩ hadj_b ↦ ?_
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some q =>
          simp only [mem_neighborSet, induce_adj, growingArmsSpiderGraph_adj_some_none] at hadj_a
          simp only [mem_neighborSet, induce_adj, growingArmsSpiderGraph_adj_some_some] at hadj_b
          have hq := hmax q hb hadj_b.1.symm; omega
  | some q₁ =>
      cases b with
      | none =>
          simp only [mem_neighborSet, induce_adj, growingArmsSpiderGraph_adj_some_some] at hadj_a
          simp only [mem_neighborSet, induce_adj, growingArmsSpiderGraph_adj_some_none] at hadj_b
          have hq₁ := hmax q₁ ha hadj_a.1.symm; omega
      | some q₂ =>
          simp only [mem_neighborSet, induce_adj,
            growingArmsSpiderGraph_adj_some_some] at hadj_a hadj_b
          have hq₁ := hmax q₁ ha hadj_a.1.symm
          have hq₂ := hmax q₂ hb hadj_b.1.symm
          rcases q₁ with ⟨i₁, j₁⟩; rcases q₂ with ⟨i₂, j₂⟩
          simp only at hadj_a hadj_b hq₁ hq₂
          rcases hadj_a with ⟨rfl, _⟩; rcases hadj_b with ⟨rfl, _⟩
          have hj : j₁ = j₂ := Fin.ext (by omega)
          subst hj; rfl

private lemma spider_cascadeSet_eq_stageSet (t : ℕ) :
    cascadeSet (minDegreeProp 2) growingArmsSpiderGraph (fun _ ↦ ()) t = spiderStageSet t := by
  induction t with
  | zero =>
      ext v; cases v with
      | none => simp [spiderStageSet]
      | some p =>
          simp only [cascadeSet_zero, Set.mem_univ, spiderStageSet, Nat.add_zero,
            Set.mem_ofPred_eq, true_iff]
          exact Nat.le_of_lt_succ p.2.2
  | succ t ih =>
      rw [cascadeSet_succ, ih]; ext v
      simp only [minDegreeProp_apply, Nat.cast_ofNat, Set.mem_ofPred_eq]
      cases v with
      | none =>
          have hnone : (none : SpiderVertex) ∈ spiderStageSet t := trivial
          refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨hnone, ?_⟩⟩
          let emb : ℕ ↪ ↥(spiderStageSet t) :=
            { toFun := fun k ↦ ⟨some ⟨k + t, ⟨0, Nat.zero_lt_succ _⟩⟩, by simp [spiderStageSet]⟩
              inj' := fun a b h ↦ by
                have h1 := congrArg (fun x ↦ x.1) h
                simp only [Option.some.injEq, Sigma.mk.injEq] at h1; omega }
          have hinf : ((growingArmsSpiderGraph.induce (spiderStageSet t)).neighborSet
              ⟨none, hnone⟩).Infinite :=
            (Set.infinite_range_of_injective emb.injective).mono (by rintro _ ⟨k, rfl⟩; simp [emb])
          rw [hinf.encard_eq]; exact le_top
      | some p =>
          constructor
          · rintro ⟨hp, hdeg⟩
            have hp' : p.2.1 + t ≤ p.1 := hp
            simp only [spiderStageSet, Set.mem_ofPred_eq]
            by_contra hnot
            have htip : p.2.1 + t = p.1 := by omega
            have hle1 := spider_arm_tip_encard_le_one hp fun q hq hi ↦ by
              have hqt : q.2.1 + t ≤ q.1 := hq; omega
            exact not_lt_of_ge (le_trans hdeg hle1) (by decide : (1 : ℕ∞) < 2)
          · intro hp1
            simp only [spiderStageSet, Set.mem_ofPred_eq] at hp1
            have hp : (some p : SpiderVertex) ∈ spiderStageSet t := by
              simp only [spiderStageSet, Set.mem_ofPred_eq]; omega
            refine ⟨hp, ?_⟩
            let wRight : ↥(spiderStageSet t) :=
              ⟨some ⟨p.1, ⟨p.2.1 + 1, by omega⟩⟩, by
                simp only [spiderStageSet, Set.mem_ofPred_eq]; omega⟩
            by_cases hj0 : p.2.1 = 0
            · let wLeft : ↥(spiderStageSet t) := ⟨none, trivial⟩
              have hne : wLeft ≠ wRight := fun h ↦ by cases congrArg Subtype.val h
              have hpair : ({wLeft, wRight} : Set ↥(spiderStageSet t)) ⊆
                  (growingArmsSpiderGraph.induce (spiderStageSet t)).neighborSet ⟨some p, hp⟩ := by
                rintro x (rfl | rfl) <;> simp [wLeft, wRight, hj0]
              rw [← Set.encard_pair hne]; exact Set.encard_le_encard hpair
            · let wLeft : ↥(spiderStageSet t) :=
                ⟨some ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩, by
                  have hsub1 : p.2.1 - 1 + t ≤ p.1 := by omega
                  exact hsub1⟩
              have hne : wLeft ≠ wRight := fun h ↦ by
                have h1 := congrArg (fun x ↦ x.1) h
                simp only [wLeft, wRight, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq,
                  true_and, Fin.ext_iff] at h1; omega
              have hpair : ({wLeft, wRight} : Set ↥(spiderStageSet t)) ⊆
                  (growingArmsSpiderGraph.induce (spiderStageSet t)).neighborSet ⟨some p, hp⟩ := by
                rintro x (rfl | rfl)
                · change growingArmsSpiderGraph.Adj (some p) (some ⟨p.1, ⟨p.2.1 - 1, _⟩⟩)
                  dsimp only [growingArmsSpiderGraph]
                  exact ⟨rfl, Or.inr (by omega)⟩
                · simp [wRight]
              rw [← Set.encard_pair hne]; exact Set.encard_le_encard hpair

/-- **Remark 1.1 (Necessity of local finiteness)**: On the spider graph with growing arms and
property `P(v; G) ↔ deg_G(v) ≥ 2` (`minDegreeProp 2`), the infinite-degree center `none` belongs
to the synchronous surviving core, whereas every `P`-stable induced subgraph is empty. -/
theorem growingArmsSpider_locallyFinite_counterexample :
    let P : VertexProperty.{0, 0} Unit := minDegreeProp 2
    let m : SpiderVertex → Unit := fun _ ↦ ()
    none ∈ survivingCoreSet P growingArmsSpiderGraph m ∧
      ∀ U : Set SpiderVertex, IsStableSubgraph P growingArmsSpiderGraph m U → U = ∅ := by
  classical
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [mem_survivingCoreSet]; intro t; rw [spider_cascadeSet_eq_stageSet t]; trivial
  · intro U hU; by_contra hne; push Not at hne
    by_cases harm : ∃ p : Σ i : ℕ, Fin (i + 1), some p ∈ U
    · obtain ⟨⟨i, j₀⟩, hp₀⟩ := harm
      let S : Finset (Fin (i + 1)) :=
        Finset.univ.filter fun j ↦ (some ⟨i, j⟩ : SpiderVertex) ∈ U
      have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩
      let jmax := S.max' hS_ne
      have hjmax_mem : (some ⟨i, jmax⟩ : SpiderVertex) ∈ U :=
        (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hdeg := hU ⟨some ⟨i, jmax⟩, hjmax_mem⟩
      simp only [minDegreeProp_apply, Nat.cast_ofNat] at hdeg
      have hle1 := spider_arm_tip_encard_le_one hjmax_mem fun q hq hi ↦ by
        rcases q with ⟨i', j'⟩; dsimp only at hi; subst hi
        exact Finset.le_max' S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      exact not_lt_of_ge (le_trans hdeg hle1) (by decide : (1 : ℕ∞) < 2)
    · obtain ⟨v, hv⟩ := hne
      cases v with
      | some p => exact harm ⟨p, hv⟩
      | none =>
          have hdeg := hU ⟨none, hv⟩
          simp only [minDegreeProp_apply, Nat.cast_ofNat] at hdeg
          have hempty : ((growingArmsSpiderGraph.induce U).neighborSet ⟨none, hv⟩) = ∅ := by
            ext ⟨w, hw⟩; cases w with | none => simp | some p => exact False.elim (harm ⟨p, hw⟩)
          rw [hempty, Set.encard_empty] at hdeg
          exact not_lt_of_ge hdeg (by decide : (0 : ℕ∞) < 2)

end Papers.arxiv_2609_16242

end
