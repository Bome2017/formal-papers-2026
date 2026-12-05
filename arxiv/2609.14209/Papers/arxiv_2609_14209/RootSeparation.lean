module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrew Vlasic, Rebekah
   Herrman, Rick Mukherjee, "Pauli Supported Invariants for Periodic Graphs-Derived
   Hamiltonians", arXiv:2609.14209 (v1), https://arxiv.org/abs/2609.14209. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14209.LocalInvariant
public import Papers.arxiv_2609_14209.CrystalExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Root Separation and Local Converse Results for Periodic Graphs

This module formalizes finite edge-spans for the square and honeycomb crystals, root separation
at hop radius `h`, the eventual root separation radius, the unit-cell reduction criterion, the
local converse theorem under root separation, and concrete crystal witnesses under standard Lean
axioms:

- explicit finite edge-spans and finite hop balls for `squareGraph` and `honeycombGraph`,
- root separation `IsRootSeparated` and the eventual root separation radius
  `eventualRootSepRadius` in `ℕ∞` with complete order and finiteness API,
- unit-cell reduction `isRootSeparated_iff_unitCell` and the local converse theorem
  `nonempty_iso_hopBall_of_localRootSet_eq`,
- qubit-dimension separation criteria for non-empty local root sets,
- concrete witnesses showing `eventualRootSepRadius = 0` for `squareGraph` and `honeycombGraph`,
  together with a connected two-orbit periodic comb crystal `combGraph` in
  `EuclideanSpace ℝ (Fin 1)` with finite edge-span and non-isomorphic unit-cell neighborhoods
  separated at hop radius `1`.
-/

public section

namespace Papers.arxiv_2609_14209

/-! ### Square and Honeycomb Finite Edge-Spans -/

section FiniteEdgeSpanExamples

private theorem square_translateVertex_zero (m n : ℤ) :
    isSpaceGraph_square.translateVertex
        ⟨squarePt m n, squarePt_mem_squareLattice m n⟩ (squareVertex 0 0) =
      squareVertex m n :=
  Subtype.ext (PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩))

/-- The edge-span of the square-lattice graph with respect to `[0, 1) × [0, 1)` consists of the
four unit lattice displacements `(1, 0)`, `(-1, 0)`, `(0, 1)`, and `(0, -1)`. -/
theorem edgeSpan_squareGraph :
    edgeSpan isSpaceGraph_square squareFundDomain =
      {⟨squarePt 1 0, squarePt_mem_squareLattice 1 0⟩,
       ⟨squarePt (-1) 0, squarePt_mem_squareLattice (-1) 0⟩,
       ⟨squarePt 0 1, squarePt_mem_squareLattice 0 1⟩,
       ⟨squarePt 0 (-1), squarePt_mem_squareLattice 0 (-1)⟩} := by
  ext lam
  obtain ⟨m, n, hlam⟩ := (mem_squareLattice_iff_exists_squarePt lam.1).mp lam.2
  have hlam' : lam = ⟨squarePt m n, squarePt_mem_squareLattice m n⟩ := Subtype.ext hlam
  rw [hlam', mem_edgeSpan_iff, unitCell_squareGraph, ← squareVertex_zero_zero]
  simp only [Set.mem_singleton_iff, exists_eq_left, square_translateVertex_zero,
    squareGraph_adj_squareVertex_iff, zero_add, zero_sub, Set.mem_insert_iff, Subtype.mk.injEq]
  have hpt : ∀ a b : ℤ, squarePt m n = squarePt a b ↔ m = a ∧ n = b := fun a b ↦ by
    rw [← squareVertex_eq_iff, Subtype.ext_iff, coe_squareVertex, coe_squareVertex]
  simp only [hpt]

/-- The square-lattice graph has finite edge-span. -/
theorem finite_edgeSpan_squareGraph :
    (edgeSpan isSpaceGraph_square squareFundDomain).Finite := by
  rw [edgeSpan_squareGraph]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- Every `h`-hop ball in the square-lattice graph is finite. -/
theorem finite_hopBall_squareGraph (h : ℕ) (v : squareVertices) :
    (hopBall squareGraph h v).Finite :=
  finite_hopBall_of_finite_edgeSpan isSpaceGraph_square finite_edgeSpan_squareGraph
    isFundamentalDomain_square h v

private theorem honeycombA_zero_zero_eq : honeycombA 0 0 = honeycombPA :=
  honeycombBasis.repr.injective (Finsupp.ext (Fin.forall_fin_two.mpr
    ⟨by simp [honeycombPA_def], by simp [honeycombPA_def]⟩))

private theorem honeycombB_zero_zero_eq : honeycombB 0 0 = honeycombPB := by
  apply honeycombBasis.repr.injective
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    · rw [honeycombPB_eq_linearComb, ← honeycombBasis_apply_zero, ← honeycombBasis_apply_one]
      simp [-honeycombBasis_apply_zero, -honeycombBasis_apply_one]

private theorem honeycombVertexA_zero_zero_eq :
    honeycombVertexA 0 0 = ⟨honeycombPA, honeycombPA_mem_vertices⟩ :=
  Subtype.ext (by rw [coe_honeycombVertexA]; exact honeycombA_zero_zero_eq)

private theorem honeycombVertexB_zero_zero_eq :
    honeycombVertexB 0 0 = ⟨honeycombPB, honeycombPB_mem_vertices⟩ :=
  Subtype.ext (by rw [coe_honeycombVertexB]; exact honeycombB_zero_zero_eq)

private theorem honeycomb_translateVertex_A (m n k l : ℤ) :
    isSpaceGraph_honeycomb.translateVertex
        ⟨honeycombShift k l, honeycombShift_mem_lattice k l⟩ (honeycombVertexA m n) =
      honeycombVertexA (m + k) (n + l) :=
  Subtype.ext (by
    rw [IsSpaceGraph.coe_translateVertex, coe_honeycombVertexA, coe_honeycombVertexA]
    exact honeycombA_add_shift m n k l)

private theorem honeycomb_translateVertex_B (m n k l : ℤ) :
    isSpaceGraph_honeycomb.translateVertex
        ⟨honeycombShift k l, honeycombShift_mem_lattice k l⟩ (honeycombVertexB m n) =
      honeycombVertexB (m + k) (n + l) :=
  Subtype.ext (by
    rw [IsSpaceGraph.coe_translateVertex, coe_honeycombVertexB, coe_honeycombVertexB]
    exact honeycombB_add_shift m n k l)

private theorem honeycombShift_eq_iff (k₁ l₁ k₂ l₂ : ℤ) :
    honeycombShift k₁ l₁ = honeycombShift k₂ l₂ ↔ k₁ = k₂ ∧ l₁ = l₂ :=
  ⟨fun h ↦ by
    have h1 := honeycombA_add_shift 0 0 k₁ l₁
    have h2 := honeycombA_add_shift 0 0 k₂ l₂
    simp only [zero_add] at h1 h2
    exact (honeycombA_eq_iff k₁ l₁ k₂ l₂).mp (by rw [← h1, ← h2, h]),
    fun ⟨hk, hl⟩ ↦ by subst hk; subst hl; rfl⟩

/-- The edge-span of the honeycomb graph with respect to `honeycombFundDomain` consists of the
five lattice shifts `0`, `±a₁`, and `±a₂`. -/
theorem edgeSpan_honeycombGraph :
    edgeSpan isSpaceGraph_honeycomb honeycombFundDomain =
      {⟨honeycombShift 0 0, honeycombShift_mem_lattice 0 0⟩,
       ⟨honeycombShift (-1) 0, honeycombShift_mem_lattice (-1) 0⟩,
       ⟨honeycombShift 0 (-1), honeycombShift_mem_lattice 0 (-1)⟩,
       ⟨honeycombShift 1 0, honeycombShift_mem_lattice 1 0⟩,
       ⟨honeycombShift 0 1, honeycombShift_mem_lattice 0 1⟩} := by
  ext lam
  obtain ⟨k, l, hlam⟩ := (mem_honeycombLattice_iff lam.1).mp lam.2
  have hlam' : lam = ⟨honeycombShift k l, honeycombShift_mem_lattice k l⟩ := Subtype.ext hlam
  rw [hlam', mem_edgeSpan_iff, unitCell_honeycombGraph, ← honeycombVertexA_zero_zero_eq,
    ← honeycombVertexB_zero_zero_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq, honeycombShift_eq_iff]
  constructor
  · rintro ⟨u, (rfl | rfl), w, (rfl | rfl), hadj⟩
    · rw [honeycomb_translateVertex_A, zero_add, zero_add, honeycomb_adj_exact] at hadj
      rcases hadj with h | h | h <;> exact absurd h (honeycombVertexA_ne_B _ _ _ _)
    · rw [honeycomb_translateVertex_B, zero_add, zero_add, honeycomb_adj_exact] at hadj
      simp only [honeycombVertexB_eq_iff, zero_sub] at hadj; tauto
    · rw [honeycomb_translateVertex_A, zero_add, zero_add, honeycomb_adj_B_exact] at hadj
      simp only [honeycombVertexA_eq_iff, zero_add] at hadj; tauto
    · rw [honeycomb_translateVertex_B, zero_add, zero_add, honeycomb_adj_B_exact] at hadj
      rcases hadj with h | h | h <;> exact absurd h.symm (honeycombVertexA_ne_B _ _ _ _)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, Or.inl rfl, _, Or.inr rfl, by
        rw [honeycomb_translateVertex_B, honeycomb_adj_exact]; exact Or.inl rfl⟩
    · exact ⟨_, Or.inl rfl, _, Or.inr rfl, by
        rw [honeycomb_translateVertex_B, honeycomb_adj_exact]
        exact Or.inr (Or.inl (by ring_nf))⟩
    · exact ⟨_, Or.inl rfl, _, Or.inr rfl, by
        rw [honeycomb_translateVertex_B, honeycomb_adj_exact]
        exact Or.inr (Or.inr (by ring_nf))⟩
    · exact ⟨_, Or.inr rfl, _, Or.inl rfl, by
        rw [honeycomb_translateVertex_A, honeycomb_adj_B_exact]
        exact Or.inr (Or.inl (by ring_nf))⟩
    · exact ⟨_, Or.inr rfl, _, Or.inl rfl, by
        rw [honeycomb_translateVertex_A, honeycomb_adj_B_exact]
        exact Or.inr (Or.inr (by ring_nf))⟩

/-- The honeycomb graph has finite edge-span. -/
theorem finite_edgeSpan_honeycombGraph :
    (edgeSpan isSpaceGraph_honeycomb honeycombFundDomain).Finite := by
  rw [edgeSpan_honeycombGraph]
  exact ((((Set.finite_singleton _).insert _).insert _).insert _).insert _

/-- Every `h`-hop ball in the honeycomb graph is finite. -/
theorem finite_hopBall_honeycombGraph (h : ℕ) (v : honeycombVertices) :
    (hopBall honeycombGraph h v).Finite :=
  finite_hopBall_of_finite_edgeSpan isSpaceGraph_honeycomb finite_edgeSpan_honeycombGraph
    isFundamentalDomain_honeycomb h v

end FiniteEdgeSpanExamples

/-! ### Root Separation and Eventual Root Separation Radius -/

section RootSeparationDefs

variable {V V₁ V₂ : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- A graph `G` with finite `h`-hop balls is root-separated at radius `h` if non-isomorphic
induced `h`-hop balls have distinct canonical local root sets. -/
def IsRootSeparated {V : Type*} (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) : Prop :=
  ∀ v w : V, IsEmpty (G.induce (hopBall G h v) ≃g G.induce (hopBall G h w)) →
    localRootSet G h v (hf v) ≠ localRootSet G h w (hf w)

/-- Defining characterization of `IsRootSeparated`. -/
theorem isRootSeparated_def (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) :
    IsRootSeparated G h hf ↔
      ∀ v w : V, IsEmpty (G.induce (hopBall G h v) ≃g G.induce (hopBall G h w)) →
        localRootSet G h v (hf v) ≠ localRootSet G h w (hf w) :=
  Iff.rfl

/-- Contrapositive characterization of `IsRootSeparated`: equal local root sets imply isomorphic
induced `h`-hop balls. -/
theorem isRootSeparated_iff_imp_nonempty (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) :
    IsRootSeparated G h hf ↔
      ∀ v w : V, localRootSet G h v (hf v) = localRootSet G h w (hf w) →
        Nonempty (G.induce (hopBall G h v) ≃g G.induce (hopBall G h w)) := by
  rw [isRootSeparated_def]
  constructor
  · intro hsep v w hEq
    by_contra hne
    exact hsep v w (not_nonempty_iff.mp hne) hEq
  · intro hconv v w hemp hEq
    exact hemp.false (hconv v w hEq).some

/-- Every graph is root-separated at radius `0`, because all `0`-hop balls are singletons and
hence pairwise isomorphic. -/
theorem isRootSeparated_zero (G : SimpleGraph V) (hf : ∀ v : V, (hopBall G 0 v).Finite) :
    IsRootSeparated G 0 hf := by
  rw [isRootSeparated_def]
  intro v w hemp
  exact (hemp.false
    { toFun := fun _ ↦ ⟨w, mem_hopBall_self G 0 w⟩
      invFun := fun _ ↦ ⟨v, mem_hopBall_self G 0 v⟩
      left_inv := fun u ↦ Subtype.ext (Eq.symm (by simpa [hopBall_zero] using u.2))
      right_inv := fun u ↦ Subtype.ext (Eq.symm (by simpa [hopBall_zero] using u.2))
      map_rel_iff' := fun {u₁ u₂} ↦ by
        have h1 : u₁.1 = v := by simpa [hopBall_zero] using u₁.2
        have h2 : u₂.1 = v := by simpa [hopBall_zero] using u₂.2
        simp [h1, h2] }).elim

private theorem isRootSeparated_of_iso (φ : G₁ ≃g G₂) (h : ℕ)
    (hf₁ : ∀ v : V₁, (hopBall G₁ h v).Finite) (hf₂ : ∀ w : V₂, (hopBall G₂ h w).Finite)
    (hsep : IsRootSeparated G₂ h hf₂) : IsRootSeparated G₁ h hf₁ := by
  rw [isRootSeparated_iff_imp_nonempty] at hsep ⊢
  intro v w hR
  have hR' : localRootSet G₂ h (φ v) (hf₂ (φ v)) = localRootSet G₂ h (φ w) (hf₂ (φ w)) := by
    rw [← localRootSet_eq_of_iso φ h v (hf₁ v) (hf₂ (φ v)),
      ← localRootSet_eq_of_iso φ h w (hf₁ w) (hf₂ (φ w))]
    exact hR
  obtain ⟨e⟩ := hsep (φ v) (φ w) hR'
  exact ⟨(isoInduceHopBall φ h v).trans (e.trans (isoInduceHopBall φ h w).symm)⟩

/-- Root separation at radius `h` is invariant under graph isomorphisms. -/
theorem isRootSeparated_iff_of_iso (φ : G₁ ≃g G₂) (h : ℕ)
    (hf₁ : ∀ v : V₁, (hopBall G₁ h v).Finite) (hf₂ : ∀ w : V₂, (hopBall G₂ h w).Finite) :
    IsRootSeparated G₁ h hf₁ ↔ IsRootSeparated G₂ h hf₂ :=
  ⟨isRootSeparated_of_iso φ.symm h hf₂ hf₁, isRootSeparated_of_iso φ h hf₁ hf₂⟩

/-- The eventual root separation radius $\rho_{\mathrm{ev}}(G) \in \mathbb{N}_\infty$, defined as
the infimum of radii $h_0 \in \mathbb{N}$ beyond which `G` is root-separated at every radius
$h \ge h_0$ (and equal to `⊤` if no such $h_0$ exists). -/
noncomputable def eventualRootSepRadius {V : Type*} (G : SimpleGraph V)
    (hf : ∀ h v, (hopBall G h v).Finite) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' { h₀ : ℕ | ∀ h ≥ h₀, IsRootSeparated G h (hf h) })

/-- Defining equation for `eventualRootSepRadius`. -/
theorem eventualRootSepRadius_def (G : SimpleGraph V)
    (hf : ∀ h v, (hopBall G h v).Finite) :
    eventualRootSepRadius G hf =
      sInf ((Nat.cast : ℕ → ℕ∞) '' { h₀ : ℕ | ∀ h ≥ h₀, IsRootSeparated G h (hf h) }) := by
  rfl

/-- `eventualRootSepRadius G hf = ⊤` if and only if root separation fails at arbitrarily large
radii. -/
theorem eventualRootSepRadius_eq_top_iff (G : SimpleGraph V)
    (hf : ∀ h v, (hopBall G h v).Finite) :
    eventualRootSepRadius G hf = ⊤ ↔
      ∀ h₀ : ℕ, ∃ h ≥ h₀, ¬ IsRootSeparated G h (hf h) := by
  rw [eventualRootSepRadius_def, sInf_eq_top]
  constructor
  · intro htop h₀
    by_contra hno
    push Not at hno
    exact ENat.natCast_ne_top h₀ (htop _ ⟨h₀, hno, rfl⟩)
  · rintro hfail _ ⟨h₀, hh₀, rfl⟩
    obtain ⟨h, hge, hnot⟩ := hfail h₀
    exact (hnot (hh₀ h hge)).elim

/-- `eventualRootSepRadius G hf ≤ k` if and only if there is some threshold `h₀ ≤ k` beyond which
`G` is root-separated at every radius `h ≥ h₀`. -/
theorem eventualRootSepRadius_le_coe_iff (G : SimpleGraph V)
    (hf : ∀ h v, (hopBall G h v).Finite) (k : ℕ) :
    eventualRootSepRadius G hf ≤ k ↔
      ∃ h₀ ≤ k, ∀ h ≥ h₀, IsRootSeparated G h (hf h) := by
  let S : Set ℕ := { h₀ : ℕ | ∀ h ≥ h₀, IsRootSeparated G h (hf h) }
  constructor
  · intro hle
    have hne : S.Nonempty := by
      by_contra hempty
      have htop : eventualRootSepRadius G hf = ⊤ := by
        rw [eventualRootSepRadius_eq_top_iff]
        intro h₀
        by_contra hno
        push Not at hno
        exact hempty ⟨h₀, hno⟩
      rw [htop] at hle
      exact ENat.natCast_ne_top k (top_le_iff.mp hle)
    have hm_le : ((sInf S : ℕ) : ℕ∞) ≤ eventualRootSepRadius G hf := by
      rw [eventualRootSepRadius_def]
      exact le_sInf fun _ ⟨_, hh₀, hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr (Nat.sInf_le hh₀)
    exact ⟨sInf S, Nat.cast_le.mp (hm_le.trans hle), Nat.sInf_mem hne⟩
  · rintro ⟨h₀, hle, hh₀⟩
    rw [eventualRootSepRadius_def]
    exact le_trans (sInf_le ⟨h₀, hh₀, rfl⟩) (Nat.cast_le.mpr hle)

/-- If `eventualRootSepRadius G hf ≤ k`, then `G` is root-separated at every radius `h ≥ k`. -/
theorem isRootSeparated_of_eventualRootSepRadius_le_coe (G : SimpleGraph V)
    (hf : ∀ h v, (hopBall G h v).Finite) {k h : ℕ}
    (hle : eventualRootSepRadius G hf ≤ k) (hk : k ≤ h) :
    IsRootSeparated G h (hf h) := by
  obtain ⟨h₀, h₀k, hh₀⟩ := (eventualRootSepRadius_le_coe_iff G hf k).mp hle
  exact hh₀ h (h₀k.trans hk)

/-- If `G` is root-separated at every radius `h : ℕ`, then `eventualRootSepRadius G hf = 0`. -/
theorem eventualRootSepRadius_eq_zero_of_forall (G : SimpleGraph V)
    (hf : ∀ h v, (hopBall G h v).Finite) (h : ∀ r : ℕ, IsRootSeparated G r (hf r)) :
    eventualRootSepRadius G hf = 0 := by
  refine le_antisymm ?_ bot_le
  simpa only [Nat.cast_zero] using
    (eventualRootSepRadius_le_coe_iff G hf 0).mpr ⟨0, le_rfl, fun r _ ↦ h r⟩

/-- The eventual root separation radius is invariant under graph isomorphisms. -/
theorem eventualRootSepRadius_eq_of_iso (φ : G₁ ≃g G₂)
    (hf₁ : ∀ h v, (hopBall G₁ h v).Finite) (hf₂ : ∀ h w, (hopBall G₂ h w).Finite) :
    eventualRootSepRadius G₁ hf₁ = eventualRootSepRadius G₂ hf₂ := by
  rw [eventualRootSepRadius_def, eventualRootSepRadius_def]
  congr 2
  ext h₀
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun h ↦ imp_congr_right fun _ ↦
    isRootSeparated_iff_of_iso φ h (hf₁ h) (hf₂ h)

end RootSeparationDefs

/-! ### Unit-Cell Criterion and Local Converse Theorem -/

section UnitCellCriterionAndConverse

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V Y : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph V}

/-- Unit-cell criterion for root separation: a space graph `G` with finite `h`-hop balls is
root-separated at radius `h` if and only if non-isomorphic `h`-hop balls centered at vertices in
a single unit cell `unitCell V Y` have distinct local root sets. -/
theorem isRootSeparated_iff_unitCell (hG : IsSpaceGraph Λ G) (hY : IsFundamentalDomain Λ Y)
    (h : ℕ) (hf : ∀ v : V, (hopBall G h v).Finite) :
    IsRootSeparated G h hf ↔
      ∀ v ∈ unitCell V Y, ∀ w ∈ unitCell V Y,
        IsEmpty (G.induce (hopBall G h v) ≃g G.induce (hopBall G h w)) →
          localRootSet G h v (hf v) ≠ localRootSet G h w (hf w) := by
  rw [isRootSeparated_def]
  constructor
  · exact fun hsep v _ w _ hemp ↦ hsep v w hemp
  · intro hcell x y hemp
    obtain ⟨⟨⟨v, hv⟩, lam⟩, hx, _⟩ := hG.existsUnique_unitCell_translate hY x
    obtain ⟨⟨⟨w, hw⟩, mu⟩, hy, _⟩ := hG.existsUnique_unitCell_translate hY y
    subst hx
    subst hy
    have hemp_vw : IsEmpty (G.induce (hopBall G h v) ≃g G.induce (hopBall G h w)) :=
      ⟨fun e ↦ hemp.false ((translateInduceHopBall hG lam h v).symm.trans
        (e.trans (translateInduceHopBall hG mu h w)))⟩
    rw [← localRootSet_translateVertex hG lam h v (hf v) (hf _),
      ← localRootSet_translateVertex hG mu h w (hf w) (hf _)]
    exact hcell v hv w hw hemp_vw

/-- Unit-cell criterion for root separation stated directly from a finite edge-span hypothesis. -/
theorem isRootSeparated_iff_unitCell_of_finite_edgeSpan (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hfin : (edgeSpan hG Y).Finite) (h : ℕ) :
    IsRootSeparated G h (finite_hopBall_of_finite_edgeSpan hG hfin hY h) ↔
      ∀ v ∈ unitCell V Y, ∀ w ∈ unitCell V Y,
        IsEmpty (G.induce (hopBall G h v) ≃g G.induce (hopBall G h w)) →
          localRootSet G h v (finite_hopBall_of_finite_edgeSpan hG hfin hY h v) ≠
            localRootSet G h w (finite_hopBall_of_finite_edgeSpan hG hfin hY h w) :=
  isRootSeparated_iff_unitCell hG hY h (finite_hopBall_of_finite_edgeSpan hG hfin hY h)

/-- Any space graph whose unit cell has at most one vertex is root-separated at every radius. -/
theorem isRootSeparated_of_subsingleton_unitCell (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hsub : (unitCell V Y).Subsingleton)
    (h : ℕ) (hf : ∀ v : V, (hopBall G h v).Finite) :
    IsRootSeparated G h hf := by
  rw [isRootSeparated_iff_unitCell hG hY h hf]
  intro v hv w hw hemp
  cases hsub hv hw
  exact (hemp.false SimpleGraph.Iso.refl).elim

/-- Any space graph with a subsingleton unit cell and finite hop balls has eventual root
separation radius `0`. -/
theorem eventualRootSepRadius_eq_zero_of_subsingleton_unitCell (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hsub : (unitCell V Y).Subsingleton)
    (hf : ∀ h v, (hopBall G h v).Finite) :
    eventualRootSepRadius G hf = 0 :=
  eventualRootSepRadius_eq_zero_of_forall G hf fun h ↦
    isRootSeparated_of_subsingleton_unitCell hG hY hsub h (hf h)

/-- Local converse under root separation: in a space graph that is root-separated at radius `h`,
any two vertices with equal local root sets have isomorphic induced `h`-hop balls. -/
theorem nonempty_iso_hopBall_of_localRootSet_eq (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (h : ℕ) (hf : ∀ v : V, (hopBall G h v).Finite)
    (hsep : IsRootSeparated G h hf) :
    ∀ v w : V, localRootSet G h v (hf v) = localRootSet G h w (hf w) →
      Nonempty (G.induce (hopBall G h v) ≃g G.induce (hopBall G h w)) := by
  intro v w hR
  obtain ⟨⟨⟨v₀, _⟩, lam⟩, hv, _⟩ := hG.existsUnique_unitCell_translate hY v
  obtain ⟨⟨⟨w₀, _⟩, mu⟩, hw, _⟩ := hG.existsUnique_unitCell_translate hY w
  subst hv
  subst hw
  have hR₀ : localRootSet G h v₀ (hf v₀) = localRootSet G h w₀ (hf w₀) := by
    rw [localRootSet_translateVertex hG lam h v₀ (hf v₀) (hf _),
      localRootSet_translateVertex hG mu h w₀ (hf w₀) (hf _)]
    exact hR
  obtain ⟨e₀⟩ := (isRootSeparated_iff_imp_nonempty G h hf).mp hsep v₀ w₀ hR₀
  exact ⟨(translateInduceHopBall hG lam h v₀).symm.trans
    (e₀.trans (translateInduceHopBall hG mu h w₀))⟩

/-- Local converse under root separation stated directly from a finite edge-span hypothesis. -/
theorem nonempty_iso_hopBall_of_localRootSet_eq_of_finite_edgeSpan (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (hfin : (edgeSpan hG Y).Finite) (h : ℕ)
    (hsep : IsRootSeparated G h (finite_hopBall_of_finite_edgeSpan hG hfin hY h)) :
    ∀ v w : V,
      localRootSet G h v (finite_hopBall_of_finite_edgeSpan hG hfin hY h v) =
        localRootSet G h w (finite_hopBall_of_finite_edgeSpan hG hfin hY h w) →
      Nonempty (G.induce (hopBall G h v) ≃g G.induce (hopBall G h w)) :=
  nonempty_iso_hopBall_of_localRootSet_eq hG hY h
    (finite_hopBall_of_finite_edgeSpan hG hfin hY h) hsep

end UnitCellCriterionAndConverse

/-! ### Non-Emptiness and Qubit-Dimension Separation of Local Root Sets -/

section QubitDimSeparation

variable {V : Type*} {G : SimpleGraph V}

/-- Every graded Pauli string in `localRootSet G h v hf` has grading equal to
`localQubitDim G h v`. -/
theorem fst_eq_localQubitDim_of_mem_localRootSet (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) {s : PauliString} (hs : s ∈ localRootSet G h v hf) :
    s.1 = localQubitDim G h v := by
  obtain ⟨_, _, rfl⟩ := (mem_localRootSet_iff G h v hf s).mp hs
  rfl

/-- If the induced `h`-hop ball around `v` contains at least one edge, then
`localRootSet G h v hf` is nonempty. -/
theorem localRootSet_nonempty_of_adj_in_hopBall (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) {u₁ u₂ : V} (hu₁ : u₁ ∈ hopBall G h v)
    (hu₂ : u₂ ∈ hopBall G h v) (hadj : G.Adj u₁ u₂) :
    (localRootSet G h v hf).Nonempty := by
  let _ : Fintype (hopBall G h v) := hf.fintype
  have hle : Fintype.card (hopBall G h v) ≤ 2 ^ localQubitDim G h v := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_hopBall_le_two_pow_localQubitDim G h v
  obtain ⟨π, _, hiff⟩ := exists_rooted_equiv_canonicalRootedBoolAdj
    (G.induce (hopBall G h v)) ⟨v, mem_hopBall_self G h v⟩
  let i : Fin (Fintype.card (hopBall G h v)) := π.symm ⟨u₁, hu₁⟩
  let j : Fin (Fintype.card (hopBall G h v)) := π.symm ⟨u₂, hu₂⟩
  have hij : canonicalRootedBoolAdj (G.induce (hopBall G h v))
      ⟨v, mem_hopBall_self G h v⟩ i j = true := by
    rw [hiff]
    change G.Adj (π (π.symm ⟨u₁, hu₁⟩)).1 (π (π.symm ⟨u₂, hu₂⟩)).1
    simpa only [Equiv.apply_symm_apply] using hadj
  let n : ℕ := localQubitDim G h v
  let a : Fin n → Bool := (bitstringToFin n).symm ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  let b : Fin n → Bool := (bitstringToFin n).symm ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
  have ha : (bitstringToFin n a).val = i.val := by simp [a]
  have hb : (bitstringToFin n b).val = j.val := by simp [b]
  have hne_mat : localAdjMatrixAt G h v hf n ≠ 0 := by
    intro hzero
    have hentry : localAdjMatrixAt G h v hf n a b = 0 := by rw [hzero]; rfl
    rw [localAdjMatrixAt_eq_padMatrix, padMatrix_apply_lt _ (ha ▸ i.isLt) (hb ▸ j.isLt),
      canonicalRootedAdjMatrix_apply] at hentry
    rw [show (⟨(bitstringToFin n a).val, ha ▸ i.isLt⟩ : Fin _) = i from Fin.ext ha,
      show (⟨(bitstringToFin n b).val, hb ▸ j.isLt⟩ : Fin _) = j from Fin.ext hb, hij] at hentry
    simp at hentry
  obtain ⟨p, hp⟩ : (localRootSetAt G h v hf n).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, localRootSetAt_eq_pauliNSupport_adj, ne_eq,
      QuantumInformation.pauliNSupport_eq_empty_iff]
    exact hne_mat
  exact ⟨⟨n, p⟩, (mk_mem_localRootSet_iff G h v hf p).mpr hp⟩

/-- If `localRootSet G h v hfv` is nonempty and `v, w` have different canonical local qubit
dimensions at radius `h`, then their local root sets are distinct. -/
theorem localRootSet_ne_of_localQubitDim_ne (G : SimpleGraph V) (h : ℕ) (v w : V)
    (hfv : (hopBall G h v).Finite) (hfw : (hopBall G h w).Finite)
    (hne : (localRootSet G h v hfv).Nonempty)
    (hdim : localQubitDim G h v ≠ localQubitDim G h w) :
    localRootSet G h v hfv ≠ localRootSet G h w hfw := by
  intro hEq
  obtain ⟨s, hs⟩ := hne
  exact hdim ((fst_eq_localQubitDim_of_mem_localRootSet G h v hfv hs).symm.trans
    (fst_eq_localQubitDim_of_mem_localRootSet G h w hfw (hEq ▸ hs)))

end QubitDimSeparation

/-! ### Square and Honeycomb Root-Separation Witnesses -/

section SquareAndHoneycombWitnesses

/-- The square-lattice graph is root-separated at every hop radius `h : ℕ`. -/
theorem isRootSeparated_squareGraph (h : ℕ) :
    IsRootSeparated squareGraph h (finite_hopBall_squareGraph h) :=
  isRootSeparated_of_subsingleton_unitCell isSpaceGraph_square isFundamentalDomain_square
    (unitCell_squareGraph ▸ Set.subsingleton_singleton) h (finite_hopBall_squareGraph h)

/-- The eventual root separation radius of the square-lattice graph is `0`. -/
theorem eventualRootSepRadius_squareGraph :
    eventualRootSepRadius squareGraph finite_hopBall_squareGraph = 0 :=
  eventualRootSepRadius_eq_zero_of_forall squareGraph finite_hopBall_squareGraph
    isRootSeparated_squareGraph

private theorem honeycombPB_sub_A (m n : ℤ) :
    honeycombPB - honeycombA m n = honeycombB (-m) (-n) := by
  apply honeycombBasis.repr.injective
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    · rw [map_sub, ← honeycombB_zero_zero_eq, Finsupp.sub_apply]
      simp only [honeycombBasis_repr_A_zero, honeycombBasis_repr_A_one,
        honeycombBasis_repr_B_zero, honeycombBasis_repr_B_one]
      push_cast; ring

private theorem honeycombPB_sub_B (m n : ℤ) :
    honeycombPB - honeycombB m n = honeycombA (-m) (-n) := by
  apply honeycombBasis.repr.injective
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    · rw [map_sub, ← honeycombB_zero_zero_eq, Finsupp.sub_apply]
      simp only [honeycombBasis_repr_A_zero, honeycombBasis_repr_A_one,
        honeycombBasis_repr_B_zero, honeycombBasis_repr_B_one]
      push_cast; ring

private theorem honeycombPB_sub_mem (v : honeycombVertices) :
    honeycombPB - (v : EuclideanSpace ℝ (Fin 2)) ∈ honeycombVertices := by
  rcases eq_honeycombVertexA_or_B v with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩
  · rw [coe_honeycombVertexA, honeycombPB_sub_A, mem_honeycombVertices_iff]
    exact Or.inr ⟨-m, -n, rfl⟩
  · rw [coe_honeycombVertexB, honeycombPB_sub_B, mem_honeycombVertices_iff]
    exact Or.inl ⟨-m, -n, rfl⟩

/-- Point-inversion automorphism `x ↦ p_B - x` of the honeycomb graph exchanging the `A` and `B`
sublattices (`A_{m,n} ↔ B_{-m,-n}`). -/
noncomputable def honeycombInversion : honeycombGraph ≃g honeycombGraph where
  toFun v := ⟨honeycombPB - v.1, honeycombPB_sub_mem v⟩
  invFun v := ⟨honeycombPB - v.1, honeycombPB_sub_mem v⟩
  left_inv v := Subtype.ext (sub_sub_cancel honeycombPB v.1)
  right_inv v := Subtype.ext (sub_sub_cancel honeycombPB v.1)
  map_rel_iff' := fun {u v} ↦ by
    have hA : ∀ m n : ℤ,
        (⟨honeycombPB - (honeycombVertexA m n).1, honeycombPB_sub_mem _⟩ : honeycombVertices) =
          honeycombVertexB (-m) (-n) := fun m n ↦ Subtype.ext (by
      change honeycombPB - (honeycombVertexA m n).1 = (honeycombVertexB (-m) (-n)).1
      rw [coe_honeycombVertexA, coe_honeycombVertexB]; exact honeycombPB_sub_A m n)
    have hB : ∀ m n : ℤ,
        (⟨honeycombPB - (honeycombVertexB m n).1, honeycombPB_sub_mem _⟩ : honeycombVertices) =
          honeycombVertexA (-m) (-n) := fun m n ↦ Subtype.ext (by
      change honeycombPB - (honeycombVertexB m n).1 = (honeycombVertexA (-m) (-n)).1
      rw [coe_honeycombVertexA, coe_honeycombVertexB]; exact honeycombPB_sub_B m n)
    rcases eq_honeycombVertexA_or_B u with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ <;>
      rcases eq_honeycombVertexA_or_B v with ⟨m', n', rfl⟩ | ⟨m', n', rfl⟩ <;>
      simp only [Equiv.coe_fn_mk]
    · rw [hA m n, hA m' n', honeycomb_adj_B_exact, honeycomb_adj_exact]
      simp [honeycombVertexA_ne_B, fun a b c d ↦ (honeycombVertexA_ne_B a b c d).symm]
    · rw [hA m n, hB m' n', honeycomb_adj_B_exact, honeycomb_adj_exact]
      simp only [honeycombVertexA_eq_iff, honeycombVertexB_eq_iff]; omega
    · rw [hB m n, hA m' n', honeycomb_adj_exact, honeycomb_adj_B_exact]
      simp only [honeycombVertexA_eq_iff, honeycombVertexB_eq_iff]; omega
    · rw [hB m n, hB m' n', honeycomb_adj_exact, honeycomb_adj_B_exact]
      simp [honeycombVertexA_ne_B, fun a b c d ↦ (honeycombVertexA_ne_B a b c d).symm]

/-- Ambient-space formula for `honeycombInversion`. -/
@[simp]
theorem coe_honeycombInversion (v : honeycombVertices) :
    (honeycombInversion v : EuclideanSpace ℝ (Fin 2)) = honeycombPB - v.1 := by
  rfl

/-- `honeycombInversion` maps the `A`-motif vertex to the `B`-motif vertex. -/
theorem honeycombInversion_apply_A_zero :
    honeycombInversion (honeycombVertexA 0 0) = honeycombVertexB 0 0 := by
  apply Subtype.ext
  rw [coe_honeycombInversion, coe_honeycombVertexA, coe_honeycombVertexB]
  simpa only [neg_zero] using honeycombPB_sub_A 0 0

/-- The honeycomb graph is root-separated at every hop radius `h : ℕ`, because the two unit-cell
vertices are related by the inversion automorphism `honeycombInversion`. -/
theorem isRootSeparated_honeycombGraph (h : ℕ) :
    IsRootSeparated honeycombGraph h (finite_hopBall_honeycombGraph h) := by
  rw [isRootSeparated_iff_unitCell isSpaceGraph_honeycomb isFundamentalDomain_honeycomb h
    (finite_hopBall_honeycombGraph h)]
  intro v hv w hw hemp
  rw [unitCell_honeycombGraph, ← honeycombVertexA_zero_zero_eq,
    ← honeycombVertexB_zero_zero_eq] at hv hw
  have hAB : honeycombGraph.induce (hopBall honeycombGraph h (honeycombVertexA 0 0)) ≃g
      honeycombGraph.induce (hopBall honeycombGraph h (honeycombVertexB 0 0)) := by
    rw [← honeycombInversion_apply_A_zero]
    exact isoInduceHopBall honeycombInversion h (honeycombVertexA 0 0)
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact (hemp.false SimpleGraph.Iso.refl).elim
  · exact (hemp.false hAB).elim
  · exact (hemp.false hAB.symm).elim
  · exact (hemp.false SimpleGraph.Iso.refl).elim

/-- The eventual root separation radius of the honeycomb graph is `0`. -/
theorem eventualRootSepRadius_honeycombGraph :
    eventualRootSepRadius honeycombGraph finite_hopBall_honeycombGraph = 0 :=
  eventualRootSepRadius_eq_zero_of_forall honeycombGraph finite_hopBall_honeycombGraph
    isRootSeparated_honeycombGraph

end SquareAndHoneycombWitnesses

/-! ### Non-Degenerate Two-Orbit Periodic Comb Crystal in `ℝ¹` -/

section CombCrystalWitness

/-- The point `r · e₀` in `EuclideanSpace ℝ (Fin 1)`. -/
def combPt (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![r]

/-- Unique coordinate of `combPt r`. -/
@[simp]
theorem combPt_apply_zero (r : ℝ) : combPt r 0 = r := by
  rfl

private theorem combPt_add (r s : ℝ) : combPt r + combPt s = combPt (r + s) :=
  PiLp.ext fun i ↦ by fin_cases i; simp

private theorem combPt_int_eq_zsmul (k : ℤ) : combPt (k : ℝ) = k • stdBasis1 0 :=
  PiLp.ext fun i ↦ by fin_cases i; simp [zsmul_eq_mul]

/-- Every integer point `combPt (k : ℝ)` belongs to `intLattice1D`. -/
theorem combPt_int_mem_intLattice1D (k : ℤ) : combPt (k : ℝ) ∈ intLattice1D := by
  rw [combPt_int_eq_zsmul, intLattice1D_def]
  exact Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range_self 0))

/-- A point of `ℝ¹` belongs to `intLattice1D` iff it has the form `combPt (k : ℝ)`. -/
theorem mem_intLattice1D_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ intLattice1D ↔ ∃ k : ℤ, x = combPt (k : ℝ) := by
  rw [intLattice1D_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, by rw [← hc, Fin.sum_univ_one, combPt_int_eq_zsmul]⟩,
    fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ k, by rw [hk, Fin.sum_univ_one, combPt_int_eq_zsmul]⟩⟩

/-- The periodic vertex set `{n, n + 1/2 : n ∈ ℤ} ⊂ ℝ¹` of the 1D comb crystal. -/
def combVertices : Set (EuclideanSpace ℝ (Fin 1)) :=
  { x | ∃ n : ℤ, x = combPt (n : ℝ) ∨ x = combPt ((n : ℝ) + 1 / 2) }

/-- Membership characterization for `combVertices`. -/
@[simp]
theorem mem_combVertices_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ combVertices ↔ ∃ n : ℤ, x = combPt (n : ℝ) ∨ x = combPt ((n : ℝ) + 1 / 2) :=
  Iff.rfl

/-- Backbone vertex at integer position `n ∈ ℤ` in `combVertices`. -/
def combBackbone (n : ℤ) : combVertices :=
  ⟨combPt (n : ℝ), ⟨n, Or.inl rfl⟩⟩

/-- Pendant leaf vertex at half-integer position `n + 1/2` in `combVertices`. -/
noncomputable def combLeaf (n : ℤ) : combVertices :=
  ⟨combPt ((n : ℝ) + 1 / 2), ⟨n, Or.inr rfl⟩⟩

/-- Underlying coordinate point of `combBackbone n`. -/
@[simp]
theorem coe_combBackbone (n : ℤ) :
    (combBackbone n : EuclideanSpace ℝ (Fin 1)) = combPt (n : ℝ) := by
  rfl

/-- Underlying coordinate point of `combLeaf n`. -/
@[simp]
theorem coe_combLeaf (n : ℤ) :
    (combLeaf n : EuclideanSpace ℝ (Fin 1)) = combPt ((n : ℝ) + 1 / 2) := by
  rfl

/-- No backbone vertex coincides with any pendant leaf vertex. -/
theorem combBackbone_ne_combLeaf (m n : ℤ) : combBackbone m ≠ combLeaf n := by
  intro h
  have h0 := congrArg (fun v : combVertices ↦ v.1 0) h
  simp only [coe_combBackbone, coe_combLeaf, combPt_apply_zero] at h0
  have hEq : 2 * (m - n) = 1 :=
    Int.cast_injective (show ((2 * (m - n) : ℤ) : ℝ) = (1 : ℤ) by push_cast; linarith)
  omega

/-- Equality of backbone vertices is equivalent to equality of their integer indices. -/
theorem combBackbone_eq_iff (m n : ℤ) : combBackbone m = combBackbone n ↔ m = n :=
  ⟨fun h ↦ by simpa using congrArg (fun v : combVertices ↦ v.1 0) h,
    fun h ↦ by subst h; rfl⟩

/-- Equality of pendant leaf vertices is equivalent to equality of their integer indices. -/
theorem combLeaf_eq_iff (m n : ℤ) : combLeaf m = combLeaf n ↔ m = n :=
  ⟨fun h ↦ by simpa using congrArg (fun v : combVertices ↦ v.1 0) h,
    fun h ↦ by subst h; rfl⟩

/-- Every vertex of `combVertices` is either a backbone vertex or a pendant leaf vertex. -/
theorem eq_combBackbone_or_combLeaf (v : combVertices) :
    (∃ n : ℤ, v = combBackbone n) ∨ (∃ n : ℤ, v = combLeaf n) := by
  rcases v.2 with ⟨n, hv | hv⟩
  · exact Or.inl ⟨n, Subtype.ext hv⟩
  · exact Or.inr ⟨n, Subtype.ext hv⟩

/-- The 1D periodic comb graph on `{n, n + 1/2 : n ∈ ℤ}`, with backbone edges `n ~ n ± 1` and
pendant leaf edges `n ~ n + 1/2`. -/
def combGraph : SimpleGraph combVertices where
  Adj u v :=
    (∃ n : ℤ, u = combBackbone n ∧
      (v = combBackbone (n + 1) ∨ v = combBackbone (n - 1) ∨ v = combLeaf n)) ∨
    (∃ n : ℤ, u = combLeaf n ∧ v = combBackbone n)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨n, rfl, rfl | rfl | rfl⟩ | ⟨n, rfl, rfl⟩
    · exact Or.inl ⟨n + 1, rfl, Or.inr (Or.inl (by ring_nf))⟩
    · exact Or.inl ⟨n - 1, rfl, Or.inl (by ring_nf)⟩
    · exact Or.inr ⟨n, rfl, rfl⟩
    · exact Or.inl ⟨n, rfl, Or.inr (Or.inr rfl)⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨n, hu, h1 | h2 | h3⟩ | ⟨n, hu, h4⟩
    · have := (combBackbone_eq_iff n (n + 1)).mp (hu.symm.trans h1); omega
    · have := (combBackbone_eq_iff n (n - 1)).mp (hu.symm.trans h2); omega
    · exact combBackbone_ne_combLeaf n n (hu.symm.trans h3)
    · exact combBackbone_ne_combLeaf n n (h4.symm.trans hu)⟩

/-- Exact degree-3 adjacency characterization for a backbone vertex of `combGraph`. -/
theorem combGraph_adj_backbone_iff (n : ℤ) (v : combVertices) :
    combGraph.Adj (combBackbone n) v ↔
      v = combBackbone (n + 1) ∨ v = combBackbone (n - 1) ∨ v = combLeaf n := by
  constructor
  · rintro (⟨m, hm, hv⟩ | ⟨m, hm, _⟩)
    · cases (combBackbone_eq_iff n m).mp hm; exact hv
    · exact absurd hm (combBackbone_ne_combLeaf n m)
  · exact fun hv ↦ Or.inl ⟨n, rfl, hv⟩

/-- Exact degree-1 adjacency characterization for a pendant leaf vertex of `combGraph`. -/
theorem combGraph_adj_leaf_iff (n : ℤ) (v : combVertices) :
    combGraph.Adj (combLeaf n) v ↔ v = combBackbone n := by
  constructor
  · rintro (⟨m, hm, _⟩ | ⟨m, hm, hv⟩)
    · exact absurd hm.symm (combBackbone_ne_combLeaf m n)
    · cases (combLeaf_eq_iff n m).mp hm; exact hv
  · exact fun hv ↦ Or.inr ⟨n, rfl, hv⟩

private theorem combBackbone_add_pt (n k : ℤ) :
    (combBackbone n : EuclideanSpace ℝ (Fin 1)) + combPt (k : ℝ) = combBackbone (n + k) := by
  simp only [coe_combBackbone, combPt_add]; push_cast; rfl

private theorem combLeaf_add_pt (n k : ℤ) :
    (combLeaf n : EuclideanSpace ℝ (Fin 1)) + combPt (k : ℝ) = combLeaf (n + k) := by
  simp only [coe_combLeaf, combPt_add]; push_cast; ring_nf

private theorem discreteTopology_combVertices : DiscreteTopology combVertices := by
  have h2int : ∀ v : combVertices, ∃ k : ℤ, 2 * v.1 0 = (k : ℝ) := fun v ↦ by
    rcases eq_combBackbone_or_combLeaf v with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨2 * n, by simp⟩
    · exact ⟨2 * n + 1, by simp; ring⟩
  rw [discreteTopology_iff_isOpen_singleton]
  intro u
  refine isOpen_induced_iff.mpr ⟨{ x | |x 0 - u.1 0| < 1 / 4 },
    isOpen_lt (((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).abs)
      continuous_const, ?_⟩
  ext v
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hlt
    obtain ⟨ku, hku⟩ := h2int u; obtain ⟨kv, hkv⟩ := h2int v
    have hlo : (-1 : ℤ) < kv - ku := by
      exact_mod_cast (show (-1 : ℝ) < ((kv - ku : ℤ) : ℝ) by
        push_cast; linarith [(abs_lt.mp hlt).1])
    have hhi : kv - ku < (1 : ℤ) := by
      exact_mod_cast (show ((kv - ku : ℤ) : ℝ) < 1 by push_cast; linarith [(abs_lt.mp hlt).2])
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    fin_cases i
    change v.1 0 = u.1 0
    linarith [hku, hkv, show (kv : ℝ) = (ku : ℝ) from congrArg Int.cast (by omega : kv = ku)]
  · rintro rfl; norm_num

/-- `combGraph` is a periodic space graph with respect to `intLattice1D`. -/
theorem isSpaceGraph_combGraph : IsSpaceGraph intLattice1D combGraph where
  isLattice := isFullLattice_intLattice1D
  discrete := discreteTopology_combVertices
  vertex_trans := by
    intro lam hlam
    obtain ⟨k, rfl⟩ := (mem_intLattice1D_iff lam).mp hlam
    ext x
    simp only [Set.mem_image, mem_combVertices_iff]
    constructor
    · rintro ⟨_, ⟨n, rfl | rfl⟩, rfl⟩
      · exact ⟨n + k, Or.inl (combBackbone_add_pt n k)⟩
      · exact ⟨n + k, Or.inr (combLeaf_add_pt n k)⟩
    · rintro ⟨n, rfl | rfl⟩
      · exact ⟨_, ⟨n - k, Or.inl rfl⟩, by rw [combPt_add]; push_cast; ring_nf⟩
      · exact ⟨_, ⟨n - k, Or.inr rfl⟩, by rw [combPt_add]; push_cast; ring_nf⟩
  edge_trans := by
    intro u v lam hlam hu hv
    obtain ⟨k, rfl⟩ := (mem_intLattice1D_iff lam).mp hlam
    have hB : ∀ (n : ℤ) h, (⟨(combBackbone n).1 + combPt (k : ℝ), h⟩ : combVertices) =
        combBackbone (n + k) := fun n _ ↦ Subtype.ext (combBackbone_add_pt n k)
    have hL : ∀ (n : ℤ) h, (⟨(combLeaf n).1 + combPt (k : ℝ), h⟩ : combVertices) =
        combLeaf (n + k) := fun n _ ↦ Subtype.ext (combLeaf_add_pt n k)
    rcases eq_combBackbone_or_combLeaf u with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
      rcases eq_combBackbone_or_combLeaf v with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [hB m hu, hB n hv, combGraph_adj_backbone_iff, combGraph_adj_backbone_iff]
      simp only [combBackbone_eq_iff, combBackbone_ne_combLeaf, or_false]; omega
    · rw [hB m hu, hL n hv, combGraph_adj_backbone_iff, combGraph_adj_backbone_iff]
      simp only [combLeaf_eq_iff, fun a b ↦ (combBackbone_ne_combLeaf a b).symm, false_or]; omega
    · rw [hL m hu, hB n hv, combGraph_adj_leaf_iff, combGraph_adj_leaf_iff]
      simp only [combBackbone_eq_iff]; omega
    · rw [hL m hu, hL n hv, combGraph_adj_leaf_iff, combGraph_adj_leaf_iff]
      simp [fun a b ↦ (combBackbone_ne_combLeaf a b).symm]
  finite_quotient := by
    refine Finite.of_surjective
      (fun b : Bool ↦ if b then Quotient.mk (orbitSetoid intLattice1D combVertices) (combLeaf 0)
        else Quotient.mk (orbitSetoid intLattice1D combVertices) (combBackbone 0)) ?_
    intro q
    refine Quotient.inductionOn q fun v ↦ ?_
    rcases eq_combBackbone_or_combLeaf v with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, quotient_mk_orbitSetoid_eq_iff]
      exact ⟨combPt (n : ℝ), combPt_int_mem_intLattice1D n, by
        simpa only [zero_add] using (combBackbone_add_pt 0 n).symm⟩
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte, quotient_mk_orbitSetoid_eq_iff]
      exact ⟨combPt (n : ℝ), combPt_int_mem_intLattice1D n, by
        simpa only [zero_add] using (combLeaf_add_pt 0 n).symm⟩

private theorem combGraph_reachable_backbone (n : ℤ) :
    combGraph.Reachable (combBackbone 0) (combBackbone n) := by
  induction n using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih => exact ih.trans ((combGraph_adj_backbone_iff k _).mpr (Or.inl rfl)).reachable
  | pred k ih =>
    exact ih.trans ((combGraph_adj_backbone_iff (-k) _).mpr (Or.inr (Or.inl rfl))).reachable

/-- The 1D periodic comb graph is connected. -/
theorem connected_combGraph : combGraph.Connected where
  preconnected u v := by
    have hreach : ∀ w : combVertices, combGraph.Reachable (combBackbone 0) w := fun w ↦ by
      rcases eq_combBackbone_or_combLeaf w with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact combGraph_reachable_backbone n
      · exact (combGraph_reachable_backbone n).trans
          ((combGraph_adj_backbone_iff n _).mpr (Or.inr (Or.inr rfl))).reachable
    exact (hreach u).symm.trans (hreach v)
  nonempty := ⟨combBackbone 0⟩

/-- The unit cell of `combGraph` in `[0, 1)` consists of `combBackbone 0` and `combLeaf 0`. -/
theorem unitCell_combGraph :
    unitCell combVertices intDomain1D = {combBackbone 0, combLeaf 0} := by
  ext v
  simp only [mem_unitCell_iff, mem_intDomain1D_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    rcases eq_combBackbone_or_combLeaf v with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · simp only [coe_combBackbone, combPt_apply_zero] at hlo hhi
      have h1 : (0 : ℤ) ≤ n := by exact_mod_cast hlo
      have h2 : n < (1 : ℤ) := by exact_mod_cast hhi
      exact Or.inl (by rw [show n = 0 by omega])
    · simp only [coe_combLeaf, combPt_apply_zero] at hlo hhi
      have h1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith)
      have h2 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
      exact Or.inr (by rw [show n = 0 by omega])
  · rintro (rfl | rfl)
    · simp
    · simp only [coe_combLeaf, combPt_apply_zero, Int.cast_zero, zero_add]; norm_num

/-- The edge-span of `combGraph` with respect to `intDomain1D` is `{0, 1, -1}`. -/
theorem edgeSpan_combGraph :
    edgeSpan isSpaceGraph_combGraph intDomain1D =
      {⟨combPt (0 : ℤ), combPt_int_mem_intLattice1D 0⟩,
       ⟨combPt (1 : ℤ), combPt_int_mem_intLattice1D 1⟩,
       ⟨combPt (-1 : ℤ), combPt_int_mem_intLattice1D (-1)⟩} := by
  ext lam
  obtain ⟨k, hlam⟩ := (mem_intLattice1D_iff lam.1).mp lam.2
  have hlam' : lam = ⟨combPt (k : ℝ), combPt_int_mem_intLattice1D k⟩ := Subtype.ext hlam
  have htrB : isSpaceGraph_combGraph.translateVertex
      ⟨combPt (k : ℝ), combPt_int_mem_intLattice1D k⟩ (combBackbone 0) = combBackbone k :=
    Subtype.ext (by
      rw [IsSpaceGraph.coe_translateVertex]; simpa only [zero_add] using combBackbone_add_pt 0 k)
  have htrL : isSpaceGraph_combGraph.translateVertex
      ⟨combPt (k : ℝ), combPt_int_mem_intLattice1D k⟩ (combLeaf 0) = combLeaf k :=
    Subtype.ext (by
      rw [IsSpaceGraph.coe_translateVertex]; simpa only [zero_add] using combLeaf_add_pt 0 k)
  rw [hlam', mem_edgeSpan_iff, unitCell_combGraph]
  have hpt : ∀ a : ℤ, combPt (k : ℝ) = combPt (a : ℝ) ↔ k = a := fun a ↦ by
    rw [← combBackbone_eq_iff, Subtype.ext_iff, coe_combBackbone, coe_combBackbone]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq, hpt]
  constructor
  · rintro ⟨u, (rfl | rfl), w, (rfl | rfl), hadj⟩
    · rw [htrB, combGraph_adj_backbone_iff] at hadj
      simp only [combBackbone_eq_iff, zero_add, zero_sub, combBackbone_ne_combLeaf,
        or_false] at hadj; tauto
    · rw [htrL, combGraph_adj_backbone_iff] at hadj
      simp only [combLeaf_eq_iff, fun a b ↦ (combBackbone_ne_combLeaf a b).symm,
        false_or] at hadj; exact Or.inl hadj
    · rw [htrB, combGraph_adj_leaf_iff] at hadj
      exact Or.inl ((combBackbone_eq_iff k 0).mp hadj)
    · rw [htrL, combGraph_adj_leaf_iff] at hadj
      exact absurd hadj.symm (combBackbone_ne_combLeaf 0 k)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, _, Or.inr rfl, by
        rw [htrL, combGraph_adj_backbone_iff]; exact Or.inr (Or.inr rfl)⟩
    · exact ⟨_, Or.inl rfl, _, Or.inl rfl, by
        rw [htrB, combGraph_adj_backbone_iff]; exact Or.inl rfl⟩
    · exact ⟨_, Or.inl rfl, _, Or.inl rfl, by
        rw [htrB, combGraph_adj_backbone_iff]; exact Or.inr (Or.inl rfl)⟩

/-- The 1D periodic comb graph has finite edge-span. -/
theorem finite_edgeSpan_combGraph :
    (edgeSpan isSpaceGraph_combGraph intDomain1D).Finite := by
  rw [edgeSpan_combGraph]
  exact ((Set.finite_singleton _).insert _).insert _

/-- Every `h`-hop ball in `combGraph` is finite. -/
theorem finite_hopBall_combGraph (h : ℕ) (v : combVertices) :
    (hopBall combGraph h v).Finite :=
  finite_hopBall_of_finite_edgeSpan isSpaceGraph_combGraph finite_edgeSpan_combGraph
    isFundamentalDomain_intDomain1D h v

/-- The `1`-hop ball around `combBackbone 0` consists of four vertices. -/
theorem hopBall_combGraph_one_backbone_zero :
    hopBall combGraph 1 (combBackbone 0) =
      {combBackbone 0, combBackbone 1, combBackbone (-1), combLeaf 0} := by
  ext u
  rw [hopBall_one, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, combGraph_adj_backbone_iff]
  simp only [zero_add, zero_sub, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The `1`-hop ball around `combLeaf 0` consists of two vertices. -/
theorem hopBall_combGraph_one_leaf_zero :
    hopBall combGraph 1 (combLeaf 0) = {combLeaf 0, combBackbone 0} := by
  ext u
  rw [hopBall_one, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, combGraph_adj_leaf_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The `1`-hop ball around `combBackbone 0` has cardinality `4`. -/
theorem natCard_hopBall_combGraph_one_backbone_zero :
    Nat.card (hopBall combGraph 1 (combBackbone 0)) = 4 := by
  classical
  let s : Finset combVertices :=
    {combBackbone 0, combBackbone 1, combBackbone (-1), combLeaf 0}
  have hs : hopBall combGraph 1 (combBackbone 0) = (s : Set combVertices) := by
    rw [hopBall_combGraph_one_backbone_zero]; simp [s]
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h01 : combBackbone 0 ≠ combBackbone 1 := by rw [ne_eq, combBackbone_eq_iff]; omega
  have h0m : combBackbone 0 ≠ combBackbone (-1) := by rw [ne_eq, combBackbone_eq_iff]; omega
  have h1m : combBackbone 1 ≠ combBackbone (-1) := by rw [ne_eq, combBackbone_eq_iff]; omega
  simp [s, h01, h0m, h1m, combBackbone_ne_combLeaf]

/-- The `1`-hop ball around `combLeaf 0` has cardinality `2`. -/
theorem natCard_hopBall_combGraph_one_leaf_zero :
    Nat.card (hopBall combGraph 1 (combLeaf 0)) = 2 := by
  classical
  let s : Finset combVertices := {combLeaf 0, combBackbone 0}
  have hs : hopBall combGraph 1 (combLeaf 0) = (s : Set combVertices) := by
    rw [hopBall_combGraph_one_leaf_zero]; simp [s]
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simp [s, (combBackbone_ne_combLeaf 0 0).symm]

/-- The canonical `1`-hop qubit dimension at `combBackbone 0` is `2`. -/
theorem localQubitDim_combGraph_one_backbone_zero :
    localQubitDim combGraph 1 (combBackbone 0) = 2 := by
  rw [localQubitDim_def, natCard_hopBall_combGraph_one_backbone_zero, qubitCount_def]
  decide

/-- The canonical `1`-hop qubit dimension at `combLeaf 0` is `1`. -/
theorem localQubitDim_combGraph_one_leaf_zero :
    localQubitDim combGraph 1 (combLeaf 0) = 1 := by
  rw [localQubitDim_def, natCard_hopBall_combGraph_one_leaf_zero, qubitCount_two]

/-- The induced `1`-hop balls around `combBackbone 0` and `combLeaf 0` are not isomorphic
(their cardinalities are `4` and `2`). -/
theorem isEmpty_iso_hopBall_combGraph_one :
    IsEmpty (combGraph.induce (hopBall combGraph 1 (combBackbone 0)) ≃g
      combGraph.induce (hopBall combGraph 1 (combLeaf 0))) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [natCard_hopBall_combGraph_one_backbone_zero,
    natCard_hopBall_combGraph_one_leaf_zero] at hcard
  omega

/-- The `1`-hop local root sets of `combBackbone 0` and `combLeaf 0` are distinct. -/
theorem localRootSet_combGraph_one_backbone_ne_leaf :
    localRootSet combGraph 1 (combBackbone 0) (finite_hopBall_combGraph 1 (combBackbone 0)) ≠
      localRootSet combGraph 1 (combLeaf 0) (finite_hopBall_combGraph 1 (combLeaf 0)) := by
  have hadj : combGraph.Adj (combBackbone 0) (combLeaf 0) :=
    (combGraph_adj_backbone_iff 0 _).mpr (Or.inr (Or.inr rfl))
  have hleaf : combLeaf 0 ∈ hopBall combGraph 1 (combBackbone 0) := by
    rw [hopBall_combGraph_one_backbone_zero]; simp
  have hne := localRootSet_nonempty_of_adj_in_hopBall combGraph 1 (combBackbone 0)
    (finite_hopBall_combGraph 1 (combBackbone 0))
    (mem_hopBall_self combGraph 1 (combBackbone 0)) hleaf hadj
  refine localRootSet_ne_of_localQubitDim_ne combGraph 1 (combBackbone 0) (combLeaf 0)
    (finite_hopBall_combGraph 1 (combBackbone 0)) (finite_hopBall_combGraph 1 (combLeaf 0))
    hne ?_
  rw [localQubitDim_combGraph_one_backbone_zero, localQubitDim_combGraph_one_leaf_zero]
  omega

/-- Non-trivial two-orbit witness: `combGraph` is root-separated at radius `1`, distinguishing its
two genuinely non-isomorphic unit-cell orbits `combBackbone 0` and `combLeaf 0`. -/
theorem isRootSeparated_combGraph_one :
    IsRootSeparated combGraph 1 (finite_hopBall_combGraph 1) := by
  rw [isRootSeparated_iff_unitCell isSpaceGraph_combGraph isFundamentalDomain_intDomain1D 1
    (finite_hopBall_combGraph 1)]
  intro v hv w hw hemp
  rw [unitCell_combGraph] at hv hw
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact (hemp.false SimpleGraph.Iso.refl).elim
  · exact localRootSet_combGraph_one_backbone_ne_leaf
  · exact localRootSet_combGraph_one_backbone_ne_leaf.symm
  · exact (hemp.false SimpleGraph.Iso.refl).elim

/-- Concrete application of the local converse theorem to `combGraph` at radius `1`: any two
vertices with identical `1`-hop local root sets have isomorphic induced `1`-hop balls. -/
theorem combGraph_one_nonempty_iso_of_localRootSet_eq (v w : combVertices)
    (hR : localRootSet combGraph 1 v (finite_hopBall_combGraph 1 v) =
      localRootSet combGraph 1 w (finite_hopBall_combGraph 1 w)) :
    Nonempty (combGraph.induce (hopBall combGraph 1 v) ≃g
      combGraph.induce (hopBall combGraph 1 w)) :=
  nonempty_iso_hopBall_of_localRootSet_eq_of_finite_edgeSpan isSpaceGraph_combGraph
    isFundamentalDomain_intDomain1D finite_edgeSpan_combGraph 1 isRootSeparated_combGraph_one
    v w hR

end CombCrystalWitness

end Papers.arxiv_2609_14209
