module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Hitesh Kumar, Bojan Mohar,
   Shivaramakrishna Pragada, "The switching conjecture for main eigenvalues is asymptotically
   true", arXiv:2609.27046 (v1), https://arxiv.org/abs/2609.27046. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27046.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.Spectrum

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Switching Conjectures, Equivalences, and Exception Counterexamples (`arXiv:2609.27046v1`)

Formalization of Sections 1.2–1.4 of `arXiv:2609.27046v1` under standard Lean axioms:

1. **Conjectures 1.1, 1.2, Proposition 1.3 & Section 1.3 count equivalences**:
   `SwitchingMainEigenvaluesConjecture`, `SwitchingMainEigenbasisConjecture`, universe-polymorphic
   `_iff_forall` equivalences, `M(s) = n`, and `M_*(s) = |spec(G)|`.
2. **Problem 1.6, Signature Conjecture 1.7, and Rademacher Conjecture 1.8**:
   `TreesSwitchingProblem`, `ConnectedRegularSwitchingProblem`,
   `SignatureMainEigenvaluesConjecture` with Zaslavsky's tree equivalence, and
   `RademacherSwitchingConjecture` with equivalence to Conjecture 1.2.
3. **Sharpness exceptions & disconnected counterexamples**: `K₂`, `K₄ - e`, and `K₂ ∪ H`
   specialized to `K₂ ∪ rK₁` and `K₂ ∪ P_m` (`m % 3 ≠ 2`).

## Main declarations

- `SwitchingMainEigenvaluesConjecture`, `SwitchingMainEigenbasisConjecture`,
  `switchingMainEigenvaluesConjecture_iff_mainEigenvalueCount`, `TreesSwitchingProblem`,
  `ConnectedRegularSwitchingProblem`, `SignatureMainEigenvaluesConjecture`,
  `exists_signature_forall_isMainEigenvalue_iff_of_isTree`, `RademacherSwitchingConjecture`,
  `switchingMainEigenbasisConjecture_iff_rademacherSwitchingConjecture`,
  `not_forall_isMainEigenvalue_signedSwitch_completeGraph_fin_two`,
  `not_forall_isMainEigenvalue_signedSwitch_diamondGraph`,
  `not_forall_isMainEigenvalue_signedSwitch_sum_bot`,
  `not_forall_isMainEigenvalue_signedSwitch_sum_pathGraph` (in `Papers.arxiv_2609_27046`).

## Source correspondence

Sections 1.2 (`L129–161`), 1.3 (`L173`), and 1.4 (`L197–218`) of `Switching_v1.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27046

open SimpleGraph (SignedGraph)
open scoped Matrix Polynomial

/-! ### 1. Isomorphism Transport and Conjectures 1.1, 1.2, Proposition 1.3 -/

section IsomorphismTransport

private lemma isEmpty_iso_iff_of_iso {V W Z : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph Z} (e : G ≃g H) :
    IsEmpty (G ≃g K) ↔ IsEmpty (H ≃g K) :=
  ⟨fun h ↦ ⟨fun f ↦ h.false (e.trans f)⟩, fun h ↦ ⟨fun f ↦ h.false (e.symm.trans f)⟩⟩

private lemma exists_signedSwitch_forall_isMainEigenvalue_of_iso {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H)
    (h : ∃ s : V → ℤˣ, ∀ lam ∈ (G.signedSwitch s).spec,
      (G.signedSwitch s).IsMainEigenvalue lam) :
    ∃ s' : W → ℤˣ, ∀ lam ∈ (H.signedSwitch s').spec,
      (H.signedSwitch s').IsMainEigenvalue lam := by
  classical
  rcases h with ⟨s, hs⟩
  refine ⟨s ∘ e.symm, fun lam hlam ↦ ?_⟩
  rw [SimpleGraph.spec_signedSwitch, SignedGraph.spec_toAllPos, ← e.spectrumMultiset_eq,
    ← SignedGraph.spec_toAllPos, ← SimpleGraph.spec_signedSwitch G s] at hlam
  obtain ⟨x, hx, hxdot⟩ :=
    (SignedGraph.isMainEigenvalue_signedSwitch_iff G s lam).mp (hs lam hlam)
  refine (SignedGraph.isMainEigenvalue_signedSwitch_iff H (s ∘ e.symm) lam).mpr
    ⟨x ∘ e.symm, (e.symm.mem_eigenspace_comp_iff lam x).mpr hx, ?_⟩
  rwa [show SignedGraph.rademacherVec (s ∘ e.symm) ⬝ᵥ (x ∘ e.symm) =
      SignedGraph.rademacherVec s ⬝ᵥ x from
    Fintype.sum_equiv e.symm.toEquiv _ _ fun _ ↦ by simp [SignedGraph.rademacherVec_apply]]

private lemma exists_signedSwitch_forall_isMainEigenvalue_iff_of_iso {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (∃ s : V → ℤˣ, ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam) ↔
      (∃ s' : W → ℤˣ, ∀ lam ∈ (H.signedSwitch s').spec,
        (H.signedSwitch s').IsMainEigenvalue lam) :=
  ⟨exists_signedSwitch_forall_isMainEigenvalue_of_iso e,
    exists_signedSwitch_forall_isMainEigenvalue_of_iso e.symm⟩

end IsomorphismTransport

section MainConjectures

/-- **Switching conjecture for main eigenvalues**: every connected finite simple graph
`G ∉ {K₂, K₄ - e}` admits a vertex switching `s` such that all distinct eigenvalues of
`G.signedSwitch s` are main. -/
def SwitchingMainEigenvaluesConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
    IsEmpty (G ≃g SimpleGraph.diamondGraph) →
    ∃ s : Fin n → ℤˣ, ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam

/-- Definitional expansion of `SwitchingMainEigenvaluesConjecture`. -/
theorem switchingMainEigenvaluesConjecture_def :
    SwitchingMainEigenvaluesConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
        IsEmpty (G ≃g SimpleGraph.diamondGraph) →
        ∃ s : Fin n → ℤˣ,
          ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam := by rfl

/-- Universe-polymorphic equivalence of `SwitchingMainEigenvaluesConjecture` over arbitrary finite
vertex types `V : Type u`. -/
theorem switchingMainEigenvaluesConjecture_iff_forall.{u} :
    SwitchingMainEigenvaluesConjecture ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
        IsEmpty (G ≃g SimpleGraph.diamondGraph) →
        ∃ s : V → ℤˣ,
          ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam := by
  classical
  refine ⟨fun hconj V _ _ G _ hconn hk2 hdiam ↦ ?_, fun hall n G _ hconn hk2 hdiam ↦ ?_⟩
  · let e : G ≃g G.overFin (rfl : Fintype.card V = Fintype.card V) := G.overFinIso rfl
    exact (exists_signedSwitch_forall_isMainEigenvalue_iff_of_iso e).mpr <|
      hconj _ (e.connected_iff.mp hconn)
        ((isEmpty_iso_iff_of_iso e).mp hk2) ((isEmpty_iso_iff_of_iso e).mp hdiam)
  · let e : (G.comap ULift.down : SimpleGraph (ULift.{u} (Fin n))) ≃g G :=
      { toEquiv := Equiv.ulift, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact (exists_signedSwitch_forall_isMainEigenvalue_iff_of_iso e).mp <|
      hall _ (e.connected_iff.mpr hconn)
        ((isEmpty_iso_iff_of_iso e).mpr hk2) ((isEmpty_iso_iff_of_iso e).mpr hdiam)

/-- **Eigenbasis switching conjecture**: every connected finite simple graph `G ∉ {K₂, K₄ - e}` of
order `n` admits a switching `s` such that `G.signedSwitch s` has an orthonormal eigenbasis of main
eigenvectors. -/
def SwitchingMainEigenbasisConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
    IsEmpty (G ≃g SimpleGraph.diamondGraph) →
    ∃ (s : Fin n → ℤˣ) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (lam : Fin n → ℝ),
      ∀ j : Fin n, (G.signedSwitch s).adjMatrix ℝ *ᵥ (b j).ofLp = lam j • (b j).ofLp ∧
        ∑ v : Fin n, (b j).ofLp v ≠ 0

/-- Definitional expansion of `SwitchingMainEigenbasisConjecture`. -/
theorem switchingMainEigenbasisConjecture_def :
    SwitchingMainEigenbasisConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
        IsEmpty (G ≃g SimpleGraph.diamondGraph) →
        ∃ (s : Fin n → ℤˣ) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
          (lam : Fin n → ℝ),
          ∀ j : Fin n, (G.signedSwitch s).adjMatrix ℝ *ᵥ (b j).ofLp = lam j • (b j).ofLp ∧
            ∑ v : Fin n, (b j).ofLp v ≠ 0 := by rfl

private lemma forall_isMainEigenvalue_fin_iff_exists_orthonormalEigenbasis {n : ℕ}
    (G : SimpleGraph (Fin n)) (s : Fin n → ℤˣ) :
    (∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam) ↔
      ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
        ∀ j : Fin n, (G.signedSwitch s).adjMatrix ℝ *ᵥ (b j).ofLp = lam j • (b j).ofLp ∧
          ∑ v : Fin n, (b j).ofLp v ≠ 0 := by
  rw [SignedGraph.forall_isMainEigenvalue_iff_exists_orthonormalEigenbasis_isMainVec]
  let e := finCongr (Fintype.card_fin n)
  refine ⟨fun ⟨b, lam, hb⟩ ↦ ⟨b.reindex e, lam ∘ e.symm, fun j ↦ ?_⟩,
    fun ⟨b, lam, hb⟩ ↦ ⟨b.reindex e.symm, lam ∘ e, fun j ↦ ?_⟩⟩ <;>
    simpa [OrthonormalBasis.reindex_apply] using hb _

/-- Equivalence between `SwitchingMainEigenvaluesConjecture` and
`SwitchingMainEigenbasisConjecture`. -/
theorem switchingMainEigenvaluesConjecture_iff_switchingMainEigenbasisConjecture :
    SwitchingMainEigenvaluesConjecture ↔ SwitchingMainEigenbasisConjecture := by
  rw [switchingMainEigenvaluesConjecture_def, switchingMainEigenbasisConjecture_def]
  simp_rw [forall_isMainEigenvalue_fin_iff_exists_orthonormalEigenbasis]

/-- Universe-polymorphic equivalence of `SwitchingMainEigenbasisConjecture` over arbitrary finite
vertex types `V : Type u`. -/
theorem switchingMainEigenbasisConjecture_iff_forall.{u} :
    SwitchingMainEigenbasisConjecture ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
        IsEmpty (G ≃g SimpleGraph.diamondGraph) →
        ∃ (s : V → ℤˣ) (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
          (lam : Fin (Fintype.card V) → ℝ),
          ∀ j : Fin (Fintype.card V),
            (G.signedSwitch s).adjMatrix ℝ *ᵥ (b j).ofLp = lam j • (b j).ofLp ∧
              ∑ v : V, (b j).ofLp v ≠ 0 := by
  rw [← switchingMainEigenvaluesConjecture_iff_switchingMainEigenbasisConjecture,
    switchingMainEigenvaluesConjecture_iff_forall.{u}]
  simp_rw [SignedGraph.forall_isMainEigenvalue_iff_exists_orthonormalEigenbasis_isMainVec]

/-- Count characterization (`M(s) = n`): `SwitchingMainEigenvaluesConjecture` holds iff every
connected `G ∉ {K₂, K₄ - e}` admits a switching `s` with `mainEigenvalueCount G s = n`. -/
theorem switchingMainEigenvaluesConjecture_iff_mainEigenvalueCount :
    SwitchingMainEigenvaluesConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
        IsEmpty (G ≃g SimpleGraph.diamondGraph) →
        ∃ s : Fin n → ℤˣ, mainEigenvalueCount G s = n := by
  rw [switchingMainEigenvaluesConjecture_def]
  constructor
  · intro h n G _ hconn hk2 hdiam
    obtain ⟨s, hs⟩ := h G hconn hk2 hdiam
    exact ⟨s, by simpa [Fintype.card_fin] using (mainEigenvalueCount_eq_card_iff G s).mpr hs⟩
  · intro h n G _ hconn hk2 hdiam
    obtain ⟨s, hs⟩ := h G hconn hk2 hdiam
    exact ⟨s, (mainEigenvalueCount_eq_card_iff G s).mp (by simpa [Fintype.card_fin] using hs)⟩

/-- Distinct-count characterization (`M_*(s) = |spec(G)|`): `SwitchingMainEigenvaluesConjecture`
holds iff every connected `G ∉ {K₂, K₄ - e}` admits `s` with
`distinctMainEigenvalueCount G s = G.toAllPos.spec.card`. -/
theorem switchingMainEigenvaluesConjecture_iff_distinctMainEigenvalueCount :
    SwitchingMainEigenvaluesConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
        IsEmpty (G ≃g SimpleGraph.diamondGraph) →
        ∃ s : Fin n → ℤˣ, distinctMainEigenvalueCount G s = G.toAllPos.spec.card := by
  rw [switchingMainEigenvaluesConjecture_def]
  simp only [distinctMainEigenvalueCount_eq_card_iff]

end MainConjectures

/-! ### 2. Problem 1.6, Signature Conjecture 1.7, and Rademacher Conjecture 1.8 -/

section FurtherProblems

/-- **Trees switching problem**: every tree of order `n ≥ 3` admits a switching `s` making all
distinct eigenvalues of `G.signedSwitch s` main. -/
def TreesSwitchingProblem : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsTree → 3 ≤ n →
    ∃ s : Fin n → ℤˣ, ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam

/-- Definitional expansion of `TreesSwitchingProblem`. -/
theorem treesSwitchingProblem_def :
    TreesSwitchingProblem ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsTree → 3 ≤ n →
        ∃ s : Fin n → ℤˣ,
          ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam := by rfl

/-- **Connected regular graphs switching problem**: every connected regular graph of order `n ≥ 3`
admits a switching `s` making all distinct eigenvalues of `G.signedSwitch s` main. -/
def ConnectedRegularSwitchingProblem : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∃ d : ℕ, G.IsRegularOfDegree d) → 3 ≤ n →
    ∃ s : Fin n → ℤˣ, ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam

/-- Definitional expansion of `ConnectedRegularSwitchingProblem`. -/
theorem connectedRegularSwitchingProblem_def :
    ConnectedRegularSwitchingProblem ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → (∃ d : ℕ, G.IsRegularOfDegree d) → 3 ≤ n →
        ∃ s : Fin n → ℤˣ,
          ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam := by rfl

private lemma isEmpty_iso_completeGraph_fin_two_of_le {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 3 ≤ n) : IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) :=
  ⟨fun e ↦ by have hcard := Fintype.card_congr e.toEquiv; simp at hcard; omega⟩

/-- `SwitchingMainEigenvaluesConjecture` implies `TreesSwitchingProblem`. -/
theorem SwitchingMainEigenvaluesConjecture.treesSwitchingProblem
    (h : SwitchingMainEigenvaluesConjecture) : TreesSwitchingProblem := fun {_} G _ htree hn ↦
  h G htree.connected (isEmpty_iso_completeGraph_fin_two_of_le G hn)
    ⟨fun e ↦ SimpleGraph.not_isAcyclic_diamondGraph (e.isAcyclic_iff.mp htree.isAcyclic)⟩

/-- `SwitchingMainEigenvaluesConjecture` implies `ConnectedRegularSwitchingProblem`. -/
theorem SwitchingMainEigenvaluesConjecture.connectedRegularSwitchingProblem
    (h : SwitchingMainEigenvaluesConjecture) : ConnectedRegularSwitchingProblem := by
  intro n G _ hconn ⟨d, hreg⟩ hn
  refine h G hconn (isEmpty_iso_completeGraph_fin_two_of_le G hn) ⟨fun e ↦ ?_⟩
  have h01 : SimpleGraph.diamondGraph.degree 0 = SimpleGraph.diamondGraph.degree 1 :=
    ((e.symm.degree_eq 0).symm.trans (hreg.degree_eq (e.symm 0))).trans
      ((e.symm.degree_eq 1).symm.trans (hreg.degree_eq (e.symm 1))).symm
  simp only [← SimpleGraph.card_neighborFinset_eq_degree] at h01
  revert h01; decide

/-- **Signature conjecture for main eigenvalues**: every connected graph `G` of order `n ≥ 3`
admits a signature `σ` such that all distinct eigenvalues of `(G, σ)` are main. -/
def SignatureMainEigenvaluesConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 3 ≤ n →
    ∃ Γ : SignedGraph (Fin n), Γ.ground = G ∧
      ∀ lam ∈ Γ.spec, Γ.IsMainEigenvalue lam

/-- Definitional expansion of `SignatureMainEigenvaluesConjecture`. -/
theorem signatureMainEigenvaluesConjecture_def :
    SignatureMainEigenvaluesConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → 3 ≤ n →
        ∃ Γ : SignedGraph (Fin n), Γ.ground = G ∧
          ∀ lam ∈ Γ.spec, Γ.IsMainEigenvalue lam := by rfl

/-- **Tree signature–switching equivalence** (via Zaslavsky's switching lemma): on any finite tree
`G`, the existence of an all-main signature is equivalent to the existence of an all-main
switching. -/
theorem exists_signature_forall_isMainEigenvalue_iff_of_isTree
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    (∃ Γ : SignedGraph V, Γ.ground = G ∧
        ∀ lam ∈ Γ.spec, Γ.IsMainEigenvalue lam) ↔
      ∃ s : V → ℤˣ, ∀ lam ∈ (G.signedSwitch s).spec, (G.signedSwitch s).IsMainEigenvalue lam := by
  refine ⟨?_, fun ⟨s, hs⟩ ↦ ⟨G.signedSwitch s, rfl, hs⟩⟩
  rintro ⟨Γ, hΓ, hall⟩
  obtain ⟨s, rfl⟩ := hG.isAcyclic.exists_signedSwitch_eq hΓ
  exact ⟨s, hall⟩

/-- `SignatureMainEigenvaluesConjecture` implies `TreesSwitchingProblem`. -/
theorem SignatureMainEigenvaluesConjecture.treesSwitchingProblem
    (h : SignatureMainEigenvaluesConjecture) : TreesSwitchingProblem := fun {_} G _ htree hn ↦
  (exists_signature_forall_isMainEigenvalue_iff_of_isTree G htree).mp (h G htree.connected hn)

/-- **Rademacher eigenbasis switching conjecture**: for any fixed Rademacher vector
`b : Fin n → ℤˣ` and any connected graph `G ∉ {K₂, K₄ - e}` of order `n`, there exists a
switching `s` such that `G.signedSwitch s` has an orthonormal eigenbasis of vectors non-orthogonal
to `rademacherVec b`. -/
def RademacherSwitchingConjecture : Prop :=
  ∀ {n : ℕ} (b : Fin n → ℤˣ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
    IsEmpty (G ≃g SimpleGraph.diamondGraph) →
    ∃ (s : Fin n → ℤˣ) (bBasis : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (lam : Fin n → ℝ),
      ∀ j : Fin n, (G.signedSwitch s).adjMatrix ℝ *ᵥ (bBasis j).ofLp = lam j • (bBasis j).ofLp ∧
        SignedGraph.rademacherVec b ⬝ᵥ (bBasis j).ofLp ≠ 0

/-- Definitional expansion of `RademacherSwitchingConjecture`. -/
theorem rademacherSwitchingConjecture_def :
    RademacherSwitchingConjecture ↔
      ∀ {n : ℕ} (b : Fin n → ℤˣ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → IsEmpty (G ≃g SimpleGraph.completeGraph (Fin 2)) →
        IsEmpty (G ≃g SimpleGraph.diamondGraph) →
        ∃ (s : Fin n → ℤˣ) (bBasis : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
          (lam : Fin n → ℝ),
          ∀ j : Fin n,
            (G.signedSwitch s).adjMatrix ℝ *ᵥ (bBasis j).ofLp = lam j • (bBasis j).ofLp ∧
              SignedGraph.rademacherVec b ⬝ᵥ (bBasis j).ofLp ≠ 0 := by rfl

private lemma switchDiag_orthonormalBasis {V : Type*} [Fintype V] [DecidableEq V]
    (b : V → ℤˣ) (basis : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V)) :
    ∃ basis' : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V),
      ∀ j, (basis' j).ofLp = SignedGraph.switchDiag b ℝ *ᵥ (basis j).ofLp := by
  let f : Fin (Fintype.card V) → EuclideanSpace ℝ V :=
    fun j ↦ WithLp.toLp 2 (SignedGraph.switchDiag b ℝ *ᵥ (basis j).ofLp)
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]; intro j k
    rw [show inner ℝ (f j) (f k) = (SignedGraph.switchDiag b ℝ *ᵥ (basis k).ofLp) ⬝ᵥ
          (SignedGraph.switchDiag b ℝ *ᵥ (basis j).ofLp) by
          simp [f, EuclideanSpace.inner_toLp_toLp],
      SignedGraph.dotProduct_switchDiag_mulVec,
      show (basis k).ofLp ⬝ᵥ (basis j).ofLp = inner ℝ (basis j) (basis k) by
        simp [PiLp.inner_apply, dotProduct, mul_comm],
      orthonormal_iff_ite.mp basis.orthonormal j k]
  let b0 := basisOfLinearIndependentOfCardEqFinrank' f horth.linearIndependent
    ((Fintype.card_fin (Fintype.card V)).trans finrank_euclideanSpace.symm)
  have hb0_orth : Orthonormal ℝ b0 := by rwa [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact ⟨b0.toOrthonormalBasis hb0_orth, fun j ↦ by simp [b0, f]⟩

private lemma rademacherVec_dotProduct_switchDiag_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (b : V → ℤˣ) (x : V → ℝ) :
    SignedGraph.rademacherVec b ⬝ᵥ (SignedGraph.switchDiag b ℝ *ᵥ x) = ∑ v : V, x v := by
  have hrow (v : V) : (SignedGraph.switchDiag b ℝ *ᵥ x) v = ((b v : ℤ) : ℝ) * x v := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v
      (fun w _ hw ↦ by rw [SignedGraph.switchDiag_apply_ne b ℝ hw.symm, zero_mul])
      (fun hv ↦ absurd (Finset.mem_univ v) hv), SignedGraph.switchDiag_apply_self]
  simp only [dotProduct, SignedGraph.rademacherVec_apply, hrow]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases Int.units_eq_one_or (b v) with hv | hv <;> simp [hv]

/-- **Per-graph Rademacher eigenbasis equivalence**: `G.signedSwitch s` admits an orthonormal
eigenbasis of main eigenvectors iff `G.signedSwitch (fun v ↦ s v * b v)` admits an orthonormal
eigenbasis of vectors non-orthogonal to `rademacherVec b`. -/
theorem exists_orthonormalEigenbasis_dotProduct_ne_zero_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s b : V → ℤˣ) :
    (∃ (basis : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
        (lam : Fin (Fintype.card V) → ℝ),
        ∀ j : Fin (Fintype.card V),
          (G.signedSwitch s).adjMatrix ℝ *ᵥ (basis j).ofLp = lam j • (basis j).ofLp ∧
            ∑ v : V, (basis j).ofLp v ≠ 0) ↔
      (∃ (basis : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
          (lam : Fin (Fintype.card V) → ℝ),
          ∀ j : Fin (Fintype.card V),
            (G.signedSwitch (fun v ↦ s v * b v)).adjMatrix ℝ *ᵥ (basis j).ofLp =
                lam j • (basis j).ofLp ∧
              SignedGraph.rademacherVec b ⬝ᵥ (basis j).ofLp ≠ 0) := by
  classical
  have hcomp : G.signedSwitch (fun v ↦ s v * b v) = (G.signedSwitch s).switchBy b := by
    rw [SimpleGraph.signedSwitch_def, SimpleGraph.signedSwitch_def, SignedGraph.switchBy_switchBy]
    rfl
  have hadj1 : (G.signedSwitch (fun v ↦ s v * b v)).adjMatrix ℝ =
      ((G.signedSwitch s).switchBy b).adjMatrix ℝ :=
    congrArg (fun S : SignedGraph V ↦ S.adjMatrix ℝ) hcomp
  have hadj2 : (G.signedSwitch s).adjMatrix ℝ =
      ((G.signedSwitch (fun v ↦ s v * b v)).switchBy b).adjMatrix ℝ :=
    congrArg (fun S : SignedGraph V ↦ S.adjMatrix ℝ)
      (by rw [hcomp, SignedGraph.switchBy_self_eq])
  constructor
  · rintro ⟨basis, lam, hb⟩
    obtain ⟨basis', hbasis'⟩ := switchDiag_orthonormalBasis b basis
    refine ⟨basis', lam, fun j ↦ ?_⟩
    rw [hbasis' j, hadj1, SignedGraph.mulVec_adjMatrix_switchBy_iff,
      rademacherVec_dotProduct_switchDiag_mulVec]
    exact hb j
  · rintro ⟨basis, lam, hb⟩
    obtain ⟨basis', hbasis'⟩ := switchDiag_orthonormalBasis b basis
    refine ⟨basis', lam, fun j ↦ ?_⟩
    have hsum : ∑ v : V, (basis' j).ofLp v = SignedGraph.rademacherVec b ⬝ᵥ (basis j).ofLp := by
      rw [hbasis' j, show ∑ v : V, (SignedGraph.switchDiag b ℝ *ᵥ (basis j).ofLp) v =
          (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (SignedGraph.switchDiag b ℝ *ᵥ (basis j).ofLp) by
          simp [dotProduct],
        SignedGraph.dotProduct_allOnes_switchDiag_mulVec]
    rw [hbasis' j, hadj2, SignedGraph.mulVec_adjMatrix_switchBy_iff, ← hbasis' j, hsum]
    exact hb j

/-- Equivalence between `SwitchingMainEigenbasisConjecture` and
`RademacherSwitchingConjecture`. -/
theorem switchingMainEigenbasisConjecture_iff_rademacherSwitchingConjecture :
    SwitchingMainEigenbasisConjecture ↔ RademacherSwitchingConjecture := by
  rw [switchingMainEigenbasisConjecture_def, rademacherSwitchingConjecture_def]
  constructor
  · intro h n b G _ hconn hk2 hdiam
    obtain ⟨s, basis, lam, hb⟩ := h G hconn hk2 hdiam
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
    obtain ⟨basis', lam', hb'⟩ :=
      (exists_orthonormalEigenbasis_dotProduct_ne_zero_iff G s b).mp
        ⟨basis.reindex e.symm, lam ∘ e, fun j ↦ by
          simpa [OrthonormalBasis.reindex_apply] using hb (e j)⟩
    exact ⟨fun v ↦ s v * b v, basis'.reindex e, lam' ∘ e.symm, fun j ↦ by
      simpa [OrthonormalBasis.reindex_apply] using hb' (e.symm j)⟩
  · intro h n G _ hconn hk2 hdiam
    obtain ⟨s, basis, lam, hb⟩ := h (fun _ : Fin n ↦ (1 : ℤˣ)) G hconn hk2 hdiam
    refine ⟨s, basis, lam, fun j ↦ ?_⟩
    have hdot : SignedGraph.rademacherVec (fun _ : Fin n ↦ (1 : ℤˣ)) ⬝ᵥ (basis j).ofLp =
        ∑ v : Fin n, (basis j).ofLp v := by simp [dotProduct, SignedGraph.rademacherVec_apply]
    simpa [hdot] using hb j

end FurtherProblems

/-! ### 3. Exceptions (`K₂`, `K₄ - e`) and Disconnected Counterexamples -/

section Exceptions

private def completeGraphFinTwoIsoPathGraphTwo :
    SimpleGraph.completeGraph (Fin 2) ≃g SimpleGraph.pathGraph 2 where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

/-- **Exception `K₂`**: `completeGraph (Fin 2)` admits no switching making all eigenvalues main.
-/
theorem not_forall_isMainEigenvalue_signedSwitch_completeGraph_fin_two (s : Fin 2 → ℤˣ) :
    ¬ ∀ lam ∈ ((SimpleGraph.completeGraph (Fin 2)).signedSwitch s).spec,
      ((SimpleGraph.completeGraph (Fin 2)).signedSwitch s).IsMainEigenvalue lam := by
  intro hall
  obtain ⟨s', hs'⟩ := (exists_signedSwitch_forall_isMainEigenvalue_iff_of_iso
    completeGraphFinTwoIsoPathGraphTwo).mp ⟨s, hall⟩
  exact SignedGraph.not_forall_isMainEigenvalue_signedSwitch_pathGraph_two s' hs'

private lemma diamondGraph_adjMatrix_mulVec (x : Fin 4 → ℝ) :
    SimpleGraph.diamondGraph.adjMatrix ℝ *ᵥ x =
      ![x 1 + x 2, x 0 + x 2 + x 3, x 0 + x 1 + x 3, x 1 + x 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, SimpleGraph.adjMatrix_apply]

private lemma diamondGraph_mem_spec_of_eigenvector (s : Fin 4 → ℤˣ) {lam : ℝ}
    (x : Fin 4 → ℝ) (i : Fin 4) (hxi : x i ≠ 0)
    (hx : SimpleGraph.diamondGraph.adjMatrix ℝ *ᵥ x = lam • x) :
    lam ∈ (SimpleGraph.diamondGraph.signedSwitch s).spec := by
  rw [SimpleGraph.spec_signedSwitch, SignedGraph.spec_toAllPos, Multiset.mem_toFinset,
    SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector]
  exact ⟨x, fun h ↦ hxi (congrFun h i), (SimpleGraph.mem_eigenspace_iff _ _ _).mpr hx⟩

private lemma rademacherVec_add_eq_zero_of_ne {V : Type*} (s : V → ℤˣ) {u v : V}
    (hne : s u ≠ s v) :
    SignedGraph.rademacherVec s u + SignedGraph.rademacherVec s v = 0 := by
  rcases Int.units_eq_one_or (s u) with hu | hu <;>
    rcases Int.units_eq_one_or (s v) with hv | hv <;>
    simp [SignedGraph.rademacherVec_apply, hu, hv] at hne ⊢

/-- **Exception `K₄ - e`**: `SimpleGraph.diamondGraph` admits no switching making all eigenvalues
main. -/
theorem not_forall_isMainEigenvalue_signedSwitch_diamondGraph (s : Fin 4 → ℤˣ) :
    ¬ ∀ lam ∈ (SimpleGraph.diamondGraph.signedSwitch s).spec,
      (SimpleGraph.diamondGraph.signedSwitch s).IsMainEigenvalue lam := by
  intro hall
  let μ : ℝ := (1 + Real.sqrt 17) / 2
  have hmem0 : (0 : ℝ) ∈ (SimpleGraph.diamondGraph.signedSwitch s).spec :=
    diamondGraph_mem_spec_of_eigenvector s ![1, 0, 0, -1] 0 (by norm_num)
      (by rw [diamondGraph_adjMatrix_mulVec]; ext i; fin_cases i <;> norm_num)
  have hmemn1 : (-1 : ℝ) ∈ (SimpleGraph.diamondGraph.signedSwitch s).spec :=
    diamondGraph_mem_spec_of_eigenvector s ![0, 1, -1, 0] 1 (by norm_num)
      (by rw [diamondGraph_adjMatrix_mulVec]; ext i; fin_cases i <;> norm_num)
  have hmemμ : μ ∈ (SimpleGraph.diamondGraph.signedSwitch s).spec :=
    diamondGraph_mem_spec_of_eigenvector s ![2, μ, μ, 2] 0 (by norm_num) <| by
      have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      rw [diamondGraph_adjMatrix_mulVec]; ext i
      fin_cases i <;> simp [μ, smul_eq_mul] <;> linarith
  obtain ⟨x, hx, hxdot⟩ := (SignedGraph.isMainEigenvalue_signedSwitch_iff _ s 0).mp (hall 0 hmem0)
  obtain ⟨y, hy, hydot⟩ :=
    (SignedGraph.isMainEigenvalue_signedSwitch_iff _ s (-1)).mp (hall (-1) hmemn1)
  obtain ⟨z, hz, hzdot⟩ := (SignedGraph.isMainEigenvalue_signedSwitch_iff _ s μ).mp (hall μ hmemμ)
  rw [SimpleGraph.mem_eigenspace_iff, diamondGraph_adjMatrix_mulVec] at hx hy hz
  have hx0 := congrFun hx 0; have hx1 := congrFun hx 1; have hx2 := congrFun hx 2
  have hy0 := congrFun hy 0; have hy1 := congrFun hy 1; have hy3 := congrFun hy 3
  have hz0 := congrFun hz 0; have hz1 := congrFun hz 1
  have hz2 := congrFun hz 2; have hz3 := congrFun hz 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.smul_apply, smul_eq_mul] at hx0 hx1 hx2 hy0 hy1 hy3 hz0 hz1 hz2 hz3
  have hs03 : s 0 ≠ s 3 := fun heq ↦ hxdot <| by
    simp only [dotProduct, Fin.sum_univ_four, show x 1 = 0 by linarith,
      show x 2 = 0 by linarith, show x 3 = -x 0 by linarith,
      SignedGraph.rademacherVec_apply, heq]; ring
  have hs12 : s 1 ≠ s 2 := fun heq ↦ hydot <| by
    simp only [dotProduct, Fin.sum_univ_four, show y 0 = 0 by linarith,
      show y 3 = 0 by linarith, show y 2 = -y 1 by linarith,
      SignedGraph.rademacherVec_apply, heq]; ring
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hz03 : z 0 = z 3 := mul_left_cancel₀ hμ_pos.ne' (hz0.symm.trans hz3)
  have hz12 : z 1 = z 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (μ + 1) * (z 1 - z 2) = 0)).resolve_left
      (by linarith))
  exact hzdot <| by
    rw [show SignedGraph.rademacherVec s ⬝ᵥ z =
        (SignedGraph.rademacherVec s 0 + SignedGraph.rademacherVec s 3) * z 0 +
        (SignedGraph.rademacherVec s 1 + SignedGraph.rademacherVec s 2) * z 1 by
        simp only [dotProduct, Fin.sum_univ_four, ← hz03, ← hz12]; ring,
      rademacherVec_add_eq_zero_of_ne s hs03, rademacherVec_add_eq_zero_of_ne s hs12]; norm_num

private lemma sum_completeGraph_fin_two_mem_spec {W : Type*} [Fintype W]
    (H : SimpleGraph W) (s : Fin 2 ⊕ W → ℤˣ) {lam : ℝ} {u : Fin 2 → ℝ}
    (hu0 : u 0 ≠ 0) (hu : (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ *ᵥ u = lam • u) :
    lam ∈ ((SimpleGraph.completeGraph (Fin 2) ⊕g H).signedSwitch s).spec := by
  classical
  rw [SimpleGraph.spec_signedSwitch, SignedGraph.spec_toAllPos, Multiset.mem_toFinset,
    SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector]
  refine ⟨Sum.elim u 0, fun h ↦ hu0 (by simpa using congrFun h (.inl 0)), ?_⟩
  rw [SimpleGraph.mem_eigenspace_iff, SimpleGraph.adjMatrix_sum]
  ext (i | w)
  · simpa [Matrix.fromBlocks_mulVec] using congrFun hu i
  · simp [Matrix.fromBlocks_mulVec]

/-- **General disconnected-sum exception**: if neither `1` nor `-1` is an eigenvalue of `H`, then
`K₂ ⊕g H` admits no switching making all eigenvalues main. -/
theorem not_forall_isMainEigenvalue_signedSwitch_sum_of_notMem
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (h1 : (1 : ℝ) ∉ H.spectrumMultiset) (hn1 : (-1 : ℝ) ∉ H.spectrumMultiset)
    (s : Fin 2 ⊕ W → ℤˣ) :
    ¬ ∀ lam ∈ ((SimpleGraph.completeGraph (Fin 2) ⊕g H).signedSwitch s).spec,
      ((SimpleGraph.completeGraph (Fin 2) ⊕g H).signedSwitch s).IsMainEigenvalue lam := by
  intro hall
  let G := SimpleGraph.completeGraph (Fin 2) ⊕g H
  have hadj_sum (lam : ℝ) (z : Fin 2 ⊕ W → ℝ) (hz : z ∈ G.eigenspace lam) :
      (z ∘ Sum.inl) ∈ (SimpleGraph.completeGraph (Fin 2)).eigenspace lam ∧
        (z ∘ Sum.inr) ∈ H.eigenspace lam := by
    rw [SimpleGraph.mem_eigenspace_iff, SimpleGraph.adjMatrix_sum] at hz
    constructor <;> rw [SimpleGraph.mem_eigenspace_iff] <;> ext v
    · simpa [Matrix.fromBlocks_mulVec] using congrFun hz (.inl v)
    · simpa [Matrix.fromBlocks_mulVec] using congrFun hz (.inr v)
  have hvanish (lam : ℝ) (hnot : lam ∉ H.spectrumMultiset) (z : Fin 2 ⊕ W → ℝ)
      (hz : z ∈ G.eigenspace lam) (w : W) : z (.inr w) = 0 := by
    by_contra hzw
    exact hnot ((H.mem_spectrumMultiset_iff_exists_eigenvector lam).mpr
      ⟨z ∘ Sum.inr, fun h0 ↦ hzw (congrFun h0 w), (hadj_sum lam z hz).2⟩)
  have hmem_one : (1 : ℝ) ∈ (G.signedSwitch s).spec :=
    sum_completeGraph_fin_two_mem_spec H s (u := ![1, 1]) (by norm_num)
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hmem_neg_one : (-1 : ℝ) ∈ (G.signedSwitch s).spec :=
    sum_completeGraph_fin_two_mem_spec H s (u := ![1, -1]) (by norm_num)
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  obtain ⟨x, hx, hxdot⟩ :=
    (SignedGraph.isMainEigenvalue_signedSwitch_iff G s 1).mp (hall 1 hmem_one)
  obtain ⟨y, hy, hydot⟩ :=
    (SignedGraph.isMainEigenvalue_signedSwitch_iff G s (-1)).mp (hall (-1) hmem_neg_one)
  have hx01 : x (.inl 0) = x (.inl 1) := by
    have h0 := congrFun ((SimpleGraph.mem_eigenspace_iff _ _ _).mp (hadj_sum 1 x hx).1) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; linarith
  have hy01 : y (.inl 1) = -y (.inl 0) := by
    have h0 := congrFun ((SimpleGraph.mem_eigenspace_iff _ _ _).mp (hadj_sum (-1) y hy).1) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; linarith
  have hdot (v : Fin 2 ⊕ W → ℝ) (hv : ∀ w, v (.inr w) = 0) :
      SignedGraph.rademacherVec s ⬝ᵥ v = SignedGraph.rademacherVec s (.inl 0) * v (.inl 0) +
        SignedGraph.rademacherVec s (.inl 1) * v (.inl 1) := by
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hv]
  have hdotx := hdot x (hvanish 1 h1 x hx); have hdoty := hdot y (hvanish (-1) hn1 y hy)
  rcases Int.units_eq_one_or (s (.inl 0)) with h0 | h0 <;>
    rcases Int.units_eq_one_or (s (.inl 1)) with h1' | h1'
  · exact hydot (by simp [hdoty, SignedGraph.rademacherVec_apply, h0, h1', hy01])
  · exact hxdot (by simp [hdotx, SignedGraph.rademacherVec_apply, h0, h1', hx01])
  · exact hxdot (by simp [hdotx, SignedGraph.rademacherVec_apply, h0, h1', hx01])
  · exact hydot (by simp [hdoty, SignedGraph.rademacherVec_apply, h0, h1', hy01])

/-- The disconnected graph `K₂ ∪ rK₁` is not connected whenever `1 ≤ r`. -/
theorem not_connected_completeGraph_fin_two_sum_bot {r : ℕ} (hr : 1 ≤ r) :
    ¬ (SimpleGraph.completeGraph (Fin 2) ⊕g (⊥ : SimpleGraph (Fin r))).Connected := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr; exact SimpleGraph.not_connected_sum

/-- **Disconnected counterexample `K₂ ∪ rK₁`**: no switching of `K₂ ⊕g ⊥` makes all eigenvalues
main. -/
theorem not_forall_isMainEigenvalue_signedSwitch_sum_bot (r : ℕ) (s : Fin 2 ⊕ Fin r → ℤˣ) :
    ¬ ∀ lam ∈
        ((SimpleGraph.completeGraph (Fin 2) ⊕g (⊥ : SimpleGraph (Fin r))).signedSwitch s).spec,
      ((SimpleGraph.completeGraph (Fin 2) ⊕g
        (⊥ : SimpleGraph (Fin r))).signedSwitch s).IsMainEigenvalue lam := by
  have hbot (lam : ℝ) (hne : lam ≠ 0) : lam ∉ (⊥ : SimpleGraph (Fin r)).spectrumMultiset := by
    intro hmem
    obtain ⟨v, hvne, hv⟩ :=
      ((⊥ : SimpleGraph (Fin r)).mem_spectrumMultiset_iff_exists_eigenvector lam).mp hmem
    rw [SimpleGraph.mem_eigenspace_iff, SimpleGraph.adjMatrix_bot, Matrix.zero_mulVec] at hv
    exact hvne (smul_eq_zero.mp hv.symm |>.resolve_left hne)
  exact not_forall_isMainEigenvalue_signedSwitch_sum_of_notMem
    (⊥ : SimpleGraph (Fin r)) (hbot 1 one_ne_zero) (hbot (-1) (by norm_num)) s

private lemma notMem_pathGraph_two_cos_div_three {m k : ℕ} (hk : k = 1 ∨ k = 2)
    (hm : m % 3 ≠ 2) :
    2 * Real.cos ((k : ℝ) * Real.pi / 3) ∉ (SimpleGraph.pathGraph m).spectrumMultiset := by
  intro hmem
  rw [SimpleGraph.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hmem
  rcases hmem with ⟨j, -, hj⟩
  let j' : Fin m := Fin.cast (Fintype.card_fin m) j
  have heig : (SimpleGraph.pathGraph m).adjEigenvalues j =
      SimpleGraph.pathAdjEigenvalue m j' := by
    simpa [j'] using SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue m j'
  rw [heig, SimpleGraph.pathAdjEigenvalue_apply] at hj
  have hcos := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (by simpa using hj)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hjmem : ((j'.val : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hm_pos).mpr ?_⟩
    have hjlt : (j'.val : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ j'.isLt.le
    nlinarith [Real.pi_pos]
  have hi := Real.strictAntiOn_cos.injOn hjmem
    ⟨by positivity, by rcases hk with rfl | rfl <;> linarith [Real.pi_pos]⟩ hcos
  have hdiv : ((j'.val : ℝ) + 1) / ((m : ℝ) + 1) = (k : ℝ) / 3 := by
    have := congrArg (· / Real.pi) hi; field_simp [Real.pi_pos.ne'] at this ⊢; linarith
  have hnat : (3 * (j'.val + 1) : ℕ) = k * (m + 1) := by
    exact_mod_cast (by field_simp [hm_pos.ne'] at hdiv; linarith :
      (3 : ℝ) * ((j'.val : ℝ) + 1) = (k : ℝ) * ((m : ℝ) + 1))
  rcases hk with rfl | rfl <;> omega

/-- For a path `P_m` with `m % 3 ≠ 2`, neither `1` nor `-1` is an eigenvalue of `P_m`. -/
theorem notMem_spectrumMultiset_pathGraph_one_and_neg_one {m : ℕ} (hm : m % 3 ≠ 2) :
    (1 : ℝ) ∉ (SimpleGraph.pathGraph m).spectrumMultiset ∧
      (-1 : ℝ) ∉ (SimpleGraph.pathGraph m).spectrumMultiset := by
  have hcos1 : 2 * Real.cos (((1 : ℕ) : ℝ) * Real.pi / 3) = 1 := by
    simp [Real.cos_pi_div_three]
  have hcosn1 : 2 * Real.cos (((2 : ℕ) : ℝ) * Real.pi / 3) = -1 := by
    rw [show ((2 : ℕ) : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  exact ⟨hcos1 ▸ notMem_pathGraph_two_cos_div_three (Or.inl rfl) hm,
    hcosn1 ▸ notMem_pathGraph_two_cos_div_three (Or.inr rfl) hm⟩

/-- The disconnected graph `K₂ ∪ P_m` is not connected whenever `1 ≤ m`. -/
theorem not_connected_completeGraph_fin_two_sum_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    ¬ (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.pathGraph m).Connected := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm; exact SimpleGraph.not_connected_sum

/-- **Disconnected counterexample `K₂ ∪ P_m`**: whenever `m % 3 ≠ 2`, no switching of `K₂ ⊕g P_m`
makes all eigenvalues main. -/
theorem not_forall_isMainEigenvalue_signedSwitch_sum_pathGraph {m : ℕ} (hm : m % 3 ≠ 2)
    (s : Fin 2 ⊕ Fin m → ℤˣ) :
    ¬ ∀ lam ∈
        ((SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.pathGraph m).signedSwitch s).spec,
      ((SimpleGraph.completeGraph (Fin 2) ⊕g
        SimpleGraph.pathGraph m).signedSwitch s).IsMainEigenvalue lam := by
  obtain ⟨h1, hn1⟩ := notMem_spectrumMultiset_pathGraph_one_and_neg_one hm
  exact not_forall_isMainEigenvalue_signedSwitch_sum_of_notMem
    (SimpleGraph.pathGraph m) h1 hn1 s

end Exceptions

end Papers.arxiv_2609_27046
