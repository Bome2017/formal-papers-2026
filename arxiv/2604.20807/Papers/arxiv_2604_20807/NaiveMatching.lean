module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Abdulaziz, Thomas Ammer, Christoph
   Madlener, "Formal Primal-Dual Algorithm Analysis", arXiv:2604.20807,
   https://arxiv.org/abs/2604.20807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20807.MatchingLP
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naive Maximum Weight Bipartite Matching (`arXiv:2604.20807`, Section 2)

Formalizes Section 2 of *Formal Primal-Dual Algorithm Analysis* (`arXiv:2604.20807`):

* **Lemma 2 (`lemma:pdadjustment`, `main.tex:688-693`)**: `pdaUpdate` and `pda_adjustment`
  showing preservation of potential feasibility and the exact potential-sum change
  `π'(V) = π(V) + (|Γ_π(S)| - |S|) * ε`.
* **Mendelsohn–Dulmage & Hall witness existence (`main.tex:662`)**:
  `exists_nonzero_hall_witness`, built from Mathlib's
  `Finset.all_card_le_biUnion_card_iff_existsInjective'`.
* **Algorithm 1 (`algo:naive`, `main.tex:668-685`)**: `naiveInitPotential`, `naiveEps`,
  `NaiveStep`, `NaiveTerminatesWith`, `naiveStep`, and `naiveIter`.
* **Lemma 3 (`lemma:naivecorr`, `main.tex:699-702`)**: `naive_partial_correctness`,
  `naive_terminates_acc`, and `naive_terminates`.
-/

public section

namespace Papers.arxiv_2604_20807

section PDAdjustment

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Primal-dual potential adjustment (`main.tex:691`): decreases `π` by `ε` on `S`, increases
`π` by `ε` on `Γ_π(S)`, and leaves all other vertices unchanged. -/
noncomputable def pdaUpdate (G : SimpleGraph V) (w : Sym2 V → ℝ) (π : V → ℝ)
    (S : Finset V) (ε : ℝ) (v : V) : ℝ := by
  classical
  exact if v ∈ S then π v - ε else if v ∈ tightNeighbors G w π S then π v + ε else π v

theorem pdaUpdate_of_mem {G : SimpleGraph V} {w : Sym2 V → ℝ} {π : V → ℝ}
    {S : Finset V} {ε : ℝ} {v : V} (hv : v ∈ S) :
    pdaUpdate G w π S ε v = π v - ε := by
  classical
  simp only [pdaUpdate, hv, ↓reduceIte]

theorem pdaUpdate_of_mem_tightNeighbors {G : SimpleGraph V} {w : Sym2 V → ℝ} {π : V → ℝ}
    {S : Finset V} {ε : ℝ} {v : V} (hv : v ∈ tightNeighbors G w π S) :
    pdaUpdate G w π S ε v = π v + ε := by
  classical
  have hvS : v ∉ S := Finset.disjoint_right.mp (disjoint_tightNeighbors G w π S) hv
  simp only [pdaUpdate, hvS, hv, ↓reduceIte]

theorem pdaUpdate_of_notMem {G : SimpleGraph V} {w : Sym2 V → ℝ} {π : V → ℝ}
    {S : Finset V} {ε : ℝ} {v : V} (hvS : v ∉ S) (hvN : v ∉ tightNeighbors G w π S) :
    pdaUpdate G w π S ε v = π v := by
  classical
  simp only [pdaUpdate, hvS, hvN, ↓reduceIte]

/-- **Lemma 2 (`lemma:pdadjustment`, `main.tex:688-693`)**:
Under the primal-dual adjustment hypotheses on a feasible potential `π`, an independent vertex set
`S`, and step size `ε ≥ 0`, the updated potential `pdaUpdate G w π S ε` remains feasible and
satisfies `π'(V) = π(V) + (|Γ_π(S)| - |S|) * ε`. -/
theorem pda_adjustment {G : SimpleGraph V} {w : Sym2 V → ℝ} {π : V → ℝ}
    {S : Finset V} {ε : ℝ}
    (hπ : IsFeasiblePotential G w π)
    (hS_indep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (hε_nonneg : 0 ≤ ε)
    (hε_slack : ∀ u ∈ S, ∀ v, v ∉ S → v ∉ tightNeighbors G w π S →
      G.Adj u v → ε ≤ slack w π s(u, v))
    (hε_pot : ∀ v ∈ S, ε ≤ π v) :
    IsFeasiblePotential G w (pdaUpdate G w π S ε) ∧
      potentialSum (pdaUpdate G w π S ε) =
        potentialSum π + (((tightNeighbors G w π S).card : ℝ) - (S.card : ℝ)) * ε := by
  have hnonneg : ∀ v : V, 0 ≤ pdaUpdate G w π S ε v := by
    intro v
    by_cases hvS : v ∈ S
    · rw [pdaUpdate_of_mem hvS]
      linarith [hε_pot v hvS]
    · by_cases hvN : v ∈ tightNeighbors G w π S
      · rw [pdaUpdate_of_mem_tightNeighbors hvN]
        linarith [hπ.nonneg v]
      · rw [pdaUpdate_of_notMem hvS hvN]
        exact hπ.nonneg v
  have hge_of_notMem : ∀ v : V, v ∉ S → π v ≤ pdaUpdate G w π S ε v := by
    intro v hvS
    by_cases hvN : v ∈ tightNeighbors G w π S
    · rw [pdaUpdate_of_mem_tightNeighbors hvN]
      linarith
    · rw [pdaUpdate_of_notMem hvS hvN]
  have hedge : ∀ e ∈ G.edgeSet, w e ≤ edgePotentialSum (pdaUpdate G w π S ε) e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      have horig : w s(u, v) ≤ π u + π v := hπ.edge_le s(u, v) hadj
      simp only [edgePotentialSum_mk]
      by_cases huS : u ∈ S
      · have hvS : v ∉ S := fun hvS ↦ hS_indep u huS v hvS hadj
        rw [pdaUpdate_of_mem huS]
        by_cases hvN : v ∈ tightNeighbors G w π S
        · rw [pdaUpdate_of_mem_tightNeighbors hvN]
          linarith
        · rw [pdaUpdate_of_notMem hvS hvN]
          have hsl : ε ≤ π u + π v - w s(u, v) := hε_slack u huS v hvS hvN hadj
          linarith
      · by_cases hvS : v ∈ S
        · rw [pdaUpdate_of_mem hvS]
          by_cases huN : u ∈ tightNeighbors G w π S
          · rw [pdaUpdate_of_mem_tightNeighbors huN]
            linarith
          · rw [pdaUpdate_of_notMem huS huN]
            have hsl : ε ≤ π v + π u - w s(v, u) :=
              hε_slack v hvS u huS huN (G.symm.symm _ _ hadj)
            rw [Sym2.eq_swap] at hsl
            linarith
        · linarith [hge_of_notMem u huS, hge_of_notMem v hvS]
  have hsum : potentialSum (pdaUpdate G w π S ε) =
      potentialSum π + (((tightNeighbors G w π S).card : ℝ) - (S.card : ℝ)) * ε := by
    have hpt : ∀ v : V, pdaUpdate G w π S ε v =
        π v + (if v ∈ tightNeighbors G w π S then ε else 0) - (if v ∈ S then ε else 0) := by
      intro v
      by_cases hvS : v ∈ S
      · have hvN : v ∉ tightNeighbors G w π S :=
          Finset.disjoint_left.mp (disjoint_tightNeighbors G w π S) hvS
        rw [pdaUpdate_of_mem hvS]
        simp only [hvN, hvS, ↓reduceIte, add_zero]
      · by_cases hvN : v ∈ tightNeighbors G w π S
        · rw [pdaUpdate_of_mem_tightNeighbors hvN]
          simp only [hvN, hvS, ↓reduceIte, sub_zero]
        · rw [pdaUpdate_of_notMem hvS hvN]
          simp only [hvN, hvS, ↓reduceIte, add_zero, sub_zero]
    simp only [potentialSum_eq_sum, hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  exact ⟨⟨hnonneg, hedge⟩, hsum⟩

end PDAdjustment

section HallAndMendelsohnDulmage

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def graphNeighbors (H : SimpleGraph V) (X : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∉ X ∧ ∃ u ∈ X, H.Adj u v

private theorem mem_graphNeighbors_iff {H : SimpleGraph V} {X : Finset V} {v : V} :
    v ∈ graphNeighbors H X ↔ v ∉ X ∧ ∃ u ∈ X, H.Adj u v := by
  classical
  simp [graphNeighbors]

private theorem exists_matching_covering_side {H : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition H L R) {A : Finset V} (hAL : A ⊆ L)
    (hhall : ∀ X ⊆ A, X.card ≤ (graphNeighbors H X).card) :
    ∃ M : Finset (Sym2 V), IsMatching H M ∧ A ⊆ matchedVertices M := by
  classical
  let t : A → Finset V := fun u ↦ Finset.univ.filter fun v ↦ H.Adj u.1 v
  have hcond : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let X : Finset V := s.image Subtype.val
    have hXA : X ⊆ A := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact u.2
    have hXcard : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hbi : s.biUnion t = graphNeighbors H X := by
      ext v
      simp only [Finset.mem_biUnion, mem_graphNeighbors_iff, t, Finset.mem_filter, Finset.mem_univ,
        true_and, X, Finset.mem_image]
      constructor
      · rintro ⟨u, hus, huv⟩
        refine ⟨?_, u.1, ⟨u, hus, rfl⟩, huv⟩
        rintro ⟨w, _, rfl⟩
        exact hB.not_adj_of_mem_L (hAL u.2) (hAL w.2) huv
      · rintro ⟨_, u, ⟨w, hws, rfl⟩, huv⟩
        exact ⟨w, hws, huv⟩
    rw [hbi, ← hXcard]
    exact hhall X hXA
  obtain ⟨f, hfinj, hft⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hcond
  have hfadj : ∀ u : A, H.Adj u.1 (f u) := fun u ↦ (Finset.mem_filter.mp (hft u)).2
  have hfR : ∀ u : A, f u ∈ R := fun u ↦ by
    rcases hB.adj_sides u.1 (f u) (hfadj u) with ⟨_, hvR⟩ | ⟨huR, _⟩
    · exact hvR
    · exact absurd huR (Finset.disjoint_left.mp hB.disjoint (hAL u.2))
  let M : Finset (Sym2 V) := Finset.univ.image fun u : A ↦ s(u.1, f u)
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    exact hfadj u
  · intro e₁ h₁ e₂ h₂ hne x hx₁ hx₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h₂
    rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hx₂ with hx | hx
    · have : u₁ = u₂ := Subtype.ext hx
      subst this; exact hne rfl
    · exact absurd (hx ▸ hfR u₂) (Finset.disjoint_left.mp hB.disjoint (hAL u₁.2))
    · exact absurd (hx ▸ hfR u₁) (Finset.disjoint_left.mp hB.disjoint (hAL u₂.2))
    · have : u₁ = u₂ := hfinj hx
      subst this; exact hne rfl
  · intro u huA
    rw [mem_matchedVertices]
    exact ⟨s(u, f ⟨u, huA⟩),
      Finset.mem_image.mpr ⟨⟨u, huA⟩, Finset.mem_univ _, rfl⟩, Sym2.mem_mk_left _ _⟩

private def mdReach (L : Finset V) (M₁ M₂ : Finset (Sym2 V)) : ℕ → Finset V
  | 0 => L \ matchedVertices M₂
  | k + 1 =>
    mdReach L M₁ M₂ k ∪
      L.filter fun u ↦ ∃ v : V, s(u, v) ∈ M₂ ∧ ∃ u' ∈ mdReach L M₁ M₂ k, s(u', v) ∈ M₁

private theorem mdReach_subset_left (L : Finset V) (M₁ M₂ : Finset (Sym2 V)) (k : ℕ) :
    mdReach L M₁ M₂ k ⊆ L := by
  induction k with
  | zero => exact Finset.sdiff_subset
  | succ k ih => exact Finset.union_subset ih (Finset.filter_subset _ L)

private theorem mdReach_mono (L : Finset V) (M₁ M₂ : Finset (Sym2 V)) {i j : ℕ} (h : i ≤ j) :
    mdReach L M₁ M₂ i ⊆ mdReach L M₁ M₂ j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans Finset.subset_union_left

private theorem mdReach_fixpoint (L : Finset V) (M₁ M₂ : Finset (Sym2 V)) :
    mdReach L M₁ M₂ (L.card + 1) = mdReach L M₁ M₂ L.card := by
  have hstep_eq : ∀ k, mdReach L M₁ M₂ (k + 1) = mdReach L M₁ M₂ k →
      ∀ m, mdReach L M₁ M₂ (k + m) = mdReach L M₁ M₂ k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      change mdReach L M₁ M₂ (k + m + 1) = mdReach L M₁ M₂ k
      simp only [mdReach, ih]
      exact hk
  by_contra hne
  have hstrict : ∀ k ≤ L.card, mdReach L M₁ M₂ k ⊂ mdReach L M₁ M₂ (k + 1) := by
    intro k hk
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hne ?_⟩
    have h1 := hstep_eq k heq.symm (L.card + 1 - k)
    have h2 := hstep_eq k heq.symm (L.card - k)
    have hk1 : k + (L.card + 1 - k) = L.card + 1 := by omega
    have hk2 : k + (L.card - k) = L.card := by omega
    rw [hk1] at h1
    rw [hk2] at h2
    exact h1.trans h2.symm
  have hcard : ∀ k ≤ L.card + 1, k ≤ (mdReach L M₁ M₂ k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt := Finset.card_lt_card (hstrict k (by omega))
      have ih' := ih (by omega)
      omega
  have hge := hcard (L.card + 1) le_rfl
  have hle := Finset.card_le_card (mdReach_subset_left L M₁ M₂ (L.card + 1))
  omega

private theorem mdReach_entry {L : Finset V} {M₁ M₂ : Finset (Sym2 V)} {k : ℕ} {u : V}
    (hu : u ∈ mdReach L M₁ M₂ k) (hmatched : u ∈ matchedVertices M₂) :
    ∃ v : V, s(u, v) ∈ M₂ ∧ ∃ u' ∈ mdReach L M₁ M₂ k, s(u', v) ∈ M₁ := by
  induction k with
  | zero =>
    exact absurd hmatched (Finset.mem_sdiff.mp hu).2
  | succ k ih =>
    rcases Finset.mem_union.mp hu with huk | hfilt
    · obtain ⟨v, hv₂, u', hu'k, hu'₁⟩ := ih huk
      exact ⟨v, hv₂, u', Finset.subset_union_left hu'k, hu'₁⟩
    · obtain ⟨_, v, hv₂, u', hu'k, hu'₁⟩ := Finset.mem_filter.mp hfilt
      exact ⟨v, hv₂, u', Finset.subset_union_left hu'k, hu'₁⟩

private theorem mendelsohn_dulmage {H : SimpleGraph V} {L R : Finset V}
    (hB : IsBipartition H L R) {A B : Finset V} (hAL : A ⊆ L) (hBR : B ⊆ R)
    (h1 : ∃ M₁ : Finset (Sym2 V), IsMatching H M₁ ∧ A ⊆ matchedVertices M₁)
    (h2 : ∃ M₂ : Finset (Sym2 V), IsMatching H M₂ ∧ B ⊆ matchedVertices M₂) :
    ∃ M : Finset (Sym2 V), IsMatching H M ∧ A ∪ B ⊆ matchedVertices M := by
  obtain ⟨M₁, hM₁, hA₁⟩ := h1
  obtain ⟨M₂, hM₂, hB₂⟩ := h2
  let S : Finset V := mdReach L M₁ M₂ L.card
  have hSL : S ⊆ L := mdReach_subset_left L M₁ M₂ L.card
  have hS_closed : ∀ u ∈ L, ∀ v : V, s(u, v) ∈ M₂ → (∃ u' ∈ S, s(u', v) ∈ M₁) → u ∈ S := by
    intro u huL v huv₂ h1'
    have hmem : u ∈ mdReach L M₁ M₂ (L.card + 1) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huL, v, huv₂, h1'⟩)
    rwa [mdReach_fixpoint] at hmem
  let M₁' : Finset (Sym2 V) := M₁.filter fun e ↦ ∃ u ∈ S, u ∈ e
  let M₂' : Finset (Sym2 V) := M₂.filter fun e ↦ ∀ u ∈ S, u ∉ e
  refine ⟨M₁' ∪ M₂', ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he₁ | he₂
    · exact hM₁.subset_edges e (Finset.mem_filter.mp he₁).1
    · exact hM₂.subset_edges e (Finset.mem_filter.mp he₂).1
  · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    have hdisj_cross : ∀ f₁ ∈ M₁', ∀ f₂ ∈ M₂', ∀ y : V, y ∈ f₁ → y ∉ f₂ := by
      intro f₁ hf₁ f₂ hf₂ y hy₁ hy₂
      obtain ⟨hf₁M, u₁, hu₁S, hu₁f₁⟩ := Finset.mem_filter.mp hf₁
      obtain ⟨hf₂M, hnoS⟩ := Finset.mem_filter.mp hf₂
      obtain ⟨a₁, ha₁L, b₁, hb₁R, rfl⟩ := hB.exists_mem_L_R (hM₁.subset_edges f₁ hf₁M)
      obtain ⟨a₂, ha₂L, b₂, hb₂R, rfl⟩ := hB.exists_mem_L_R (hM₂.subset_edges f₂ hf₂M)
      have hu₁eq : u₁ = a₁ := by
        rcases Sym2.mem_iff.mp hu₁f₁ with rfl | rfl
        · rfl
        · exact absurd hb₁R (Finset.disjoint_left.mp hB.disjoint (hSL hu₁S))
      subst hu₁eq
      rcases Sym2.mem_iff.mp hy₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hy₂ with hy | hy
      · exact hnoS y hu₁S (hy ▸ Sym2.mem_mk_left _ _)
      · exact absurd (hy ▸ hb₂R) (Finset.disjoint_left.mp hB.disjoint ha₁L)
      · exact absurd (hy ▸ ha₂L) (Finset.disjoint_right.mp hB.disjoint hb₁R)
      · subst hy
        have ha₂S : a₂ ∈ S := hS_closed a₂ ha₂L y hf₂M ⟨u₁, hu₁S, hf₁M⟩
        exact hnoS a₂ ha₂S (Sym2.mem_mk_left _ _)
    rcases Finset.mem_union.mp he₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp he₂ with h₂ | h₂
    · exact hM₁.disjoint e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne x hx₁ hx₂
    · exact hdisj_cross e₁ h₁ e₂ h₂ x hx₁ hx₂
    · exact hdisj_cross e₂ h₂ e₁ h₁ x hx₂ hx₁
    · exact hM₂.disjoint e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne x hx₁ hx₂
  · intro x hx
    rw [mem_matchedVertices]
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have hxL : x ∈ L := hAL hxA
      by_cases hxS : x ∈ S
      · obtain ⟨e, heM₁, hxe⟩ := mem_matchedVertices.mp (hA₁ hxA)
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heM₁, x, hxS, hxe⟩), hxe⟩
      · have hxM₂ : x ∈ matchedVertices M₂ := by
          by_contra hnot
          have h0 : x ∈ mdReach L M₁ M₂ 0 := Finset.mem_sdiff.mpr ⟨hxL, hnot⟩
          exact hxS (mdReach_mono L M₁ M₂ (Nat.zero_le _) h0)
        obtain ⟨e, heM₂, hxe⟩ := mem_matchedVertices.mp hxM₂
        obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R (hM₂.subset_edges e heM₂)
        have hxu : x = u := by
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · rfl
          · exact absurd hvR (Finset.disjoint_left.mp hB.disjoint hxL)
        subst hxu
        refine ⟨s(x, v), Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM₂, ?_⟩),
          Sym2.mem_mk_left _ _⟩
        intro w hwS hwe
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact hxS hwS
        · exact absurd hvR (Finset.disjoint_left.mp hB.disjoint (hSL hwS))
    · have hxR : x ∈ R := hBR hxB
      obtain ⟨e, heM₂, hxe⟩ := mem_matchedVertices.mp (hB₂ hxB)
      obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R (hM₂.subset_edges e heM₂)
      have hxv : x = v := by
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact absurd huL (Finset.disjoint_right.mp hB.disjoint hxR)
        · rfl
      subst hxv
      by_cases huS : u ∈ S
      · have huM₂ : u ∈ matchedVertices M₂ :=
          mem_matchedVertices.mpr ⟨s(u, x), heM₂, Sym2.mem_mk_left _ _⟩
        obtain ⟨v', hv'M₂, u', hu'S, hu'M₁⟩ := mdReach_entry huS huM₂
        have hv'eq : v' = x := by
          have heq := hM₂.eq_of_mem hv'M₂ heM₂ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨hbad, _⟩
          · exact h
          · exact absurd (hbad ▸ hvR) (Finset.disjoint_left.mp hB.disjoint huL)
        subst hv'eq
        exact ⟨s(u', v'),
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu'M₁, u', hu'S, Sym2.mem_mk_left _ _⟩),
          Sym2.mem_mk_right _ _⟩
      · refine ⟨s(u, x), Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM₂, ?_⟩),
          Sym2.mem_mk_right _ _⟩
        intro w hwS hwe
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact huS hwS
        · exact absurd hxR (Finset.disjoint_left.mp hB.disjoint (hSL hwS))

/-- **Existence of a non-zero Hall witness (`main.tex:662`)**:
If `G` is bipartite over `(L, R)` and no matching in the tight subgraph `G_π` covers all vertices
with `π v > 0`, then there exists a subset `X` of strictly positive vertices contained in `L` or
in `R` such that `|Γ_π(X)| < |X|`. -/
theorem exists_nonzero_hall_witness {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π : V → ℝ} (hB : IsBipartition G L R)
    (hno : ¬ ∃ M : Finset (Sym2 V),
      IsMatching (tightGraph G w π) M ∧ ∀ v : V, 0 < π v → v ∈ matchedVertices M) :
    ∃ X : Finset V, (X ⊆ L ∨ X ⊆ R) ∧ (∀ v ∈ X, 0 < π v) ∧
      (tightNeighbors G w π X).card < X.card := by
  classical
  let H := tightGraph G w π
  have hBH : IsBipartition H L R :=
    ⟨hB.disjoint, hB.union_eq_univ, fun u v huv ↦ hB.adj_sides u v huv.1⟩
  have hBH_sym : IsBipartition H R L :=
    ⟨hB.disjoint.symm, Finset.union_comm L R ▸ hB.union_eq_univ,
      fun u v huv ↦ (hB.adj_sides u v huv.1).symm⟩
  let A : Finset V := L.filter fun v ↦ 0 < π v
  let B : Finset V := R.filter fun v ↦ 0 < π v
  have hgn_eq : ∀ X : Finset V, graphNeighbors H X = tightNeighbors G w π X := fun X ↦ by
    ext v
    rw [mem_graphNeighbors_iff, mem_tightNeighbors_iff]
  by_contra hnone
  push Not at hnone
  have hhallA : ∀ X ⊆ A, X.card ≤ (graphNeighbors H X).card := fun X hXA ↦ by
    rw [hgn_eq]
    exact hnone X (Or.inl (hXA.trans (Finset.filter_subset _ L)))
      fun v hv ↦ (Finset.mem_filter.mp (hXA hv)).2
  have hhallB : ∀ X ⊆ B, X.card ≤ (graphNeighbors H X).card := fun X hXB ↦ by
    rw [hgn_eq]
    exact hnone X (Or.inr (hXB.trans (Finset.filter_subset _ R)))
      fun v hv ↦ (Finset.mem_filter.mp (hXB hv)).2
  have hM₁ := exists_matching_covering_side hBH (Finset.filter_subset _ L) hhallA
  have hM₂ := exists_matching_covering_side hBH_sym (Finset.filter_subset _ R) hhallB
  obtain ⟨M, hM, hcov⟩ :=
    mendelsohn_dulmage hBH (Finset.filter_subset _ L) (Finset.filter_subset _ R) hM₁ hM₂
  refine hno ⟨M, hM, fun v hv ↦ hcov ?_⟩
  rcases hB.mem_L_or_R v with hvL | hvR
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvL, hv⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvR, hv⟩)

end HallAndMendelsohnDulmage

section NaiveAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Initial vertex potential of Algorithm 1 (`main.tex:675`): for `v ∈ L`, the maximum of `0`
and all incident edge weights; for `v ∉ L`, `0`. -/
noncomputable def naiveInitPotential (G : SimpleGraph V) (L : Finset V) (w : Sym2 V → ℝ)
    (v : V) : ℝ := by
  classical
  exact if v ∈ L then
    (insert (0 : ℝ) ((Finset.univ.filter (G.Adj v)).image fun u ↦ w s(v, u))).sup'
      (Finset.insert_nonempty _ _) id
  else 0

theorem isFeasiblePotential_naiveInitPotential {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} (hB : IsBipartition G L R) :
    IsFeasiblePotential G w (naiveInitPotential G L w) := by
  classical
  refine ⟨fun v ↦ ?_, fun e he ↦ ?_⟩
  · simp only [naiveInitPotential]
    split_ifs
    · exact Finset.le_sup' id (Finset.mem_insert_self (0 : ℝ) _)
    · exact le_rfl
  · obtain ⟨u, huL, v, hvR, rfl⟩ := hB.exists_mem_L_R he
    have hvnotL : v ∉ L := Finset.disjoint_right.mp hB.disjoint hvR
    have huv : G.Adj u v := he
    simp only [edgePotentialSum_mk, naiveInitPotential, huL, hvnotL, ↓reduceIte, add_zero]
    have hmem : w s(u, v) ∈
        insert (0 : ℝ) ((Finset.univ.filter (G.Adj u)).image fun x ↦ w s(u, x)) :=
      Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩, rfl⟩)
    exact Finset.le_sup' id hmem

/-- `x` is an integer multiple of `α` (Invariant N2, `main.tex:664`, `701`). -/
def IsIntMultipleOf (α x : ℝ) : Prop :=
  ∃ k : ℤ, x = (k : ℝ) * α

theorem isIntMultipleOf_of_eq {α x : ℝ} (k : ℤ) (h : x = (k : ℝ) * α) :
    IsIntMultipleOf α x :=
  ⟨k, h⟩

theorem isIntMultipleOf_zero (α : ℝ) : IsIntMultipleOf α 0 :=
  ⟨0, by simp⟩

theorem isIntMultipleOf_add {α x y : ℝ} (hx : IsIntMultipleOf α x) (hy : IsIntMultipleOf α y) :
    IsIntMultipleOf α (x + y) := by
  obtain ⟨kx, rfl⟩ := hx
  obtain ⟨ky, rfl⟩ := hy
  exact ⟨kx + ky, by push_cast; ring⟩

theorem isIntMultipleOf_sub {α x y : ℝ} (hx : IsIntMultipleOf α x) (hy : IsIntMultipleOf α y) :
    IsIntMultipleOf α (x - y) := by
  obtain ⟨kx, rfl⟩ := hx
  obtain ⟨ky, rfl⟩ := hy
  exact ⟨kx - ky, by push_cast; ring⟩

theorem naiveInitPotential_isIntMultiple {G : SimpleGraph V} (L : Finset V) {w : Sym2 V → ℝ}
    {α : ℝ} (hwα : ∀ e ∈ G.edgeSet, IsIntMultipleOf α (w e)) (v : V) :
    IsIntMultipleOf α (naiveInitPotential G L w v) := by
  classical
  simp only [naiveInitPotential]
  split_ifs
  · let S : Finset ℝ :=
      insert (0 : ℝ) ((Finset.univ.filter (G.Adj v)).image fun u ↦ w s(v, u))
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    obtain ⟨m, hmS, hmeq⟩ := Finset.exists_mem_eq_sup' hSne id
    change IsIntMultipleOf α (S.sup' hSne id)
    rw [hmeq]
    rcases Finset.mem_insert.mp hmS with rfl | hmimg
    · exact isIntMultipleOf_zero α
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmimg
      exact hwα s(v, u) (Finset.mem_filter.mp hu).2
  · exact isIntMultipleOf_zero α

/-- A valid Hall witness `X` selected at line 5 of Algorithm 1 (`main.tex:662`, `680`). -/
structure IsNaiveWitness (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ)
    (π : V → ℝ) (X : Finset V) : Prop where
  /-- `X` lies entirely in one side of the bipartition. -/
  side : X ⊆ L ∨ X ⊆ R
  /-- Every vertex in `X` has strictly positive potential. -/
  pos : ∀ v ∈ X, 0 < π v
  /-- `X` strictly exceeds its tight neighborhood `Γ_π(X)`. -/
  deficit : (tightNeighbors G w π X).card < X.card

private noncomputable def naiveEpsCandidates (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (π : V → ℝ) (X : Finset V) : Finset ℝ := by
  classical
  let slackCands : Finset ℝ :=
    ((X ×ˢ (Finset.univ \ tightNeighbors G w π X)).filter
      fun p ↦ G.Adj p.1 p.2 ∧ 0 < slack w π s(p.1, p.2)).image
      fun p ↦ slack w π s(p.1, p.2)
  let potCands : Finset ℝ := X.image π
  exact slackCands ∪ potCands

/-- Step size `ε` computed at line 6 of Algorithm 1 (`main.tex:681`). -/
noncomputable def naiveEps (G : SimpleGraph V) (w : Sym2 V → ℝ) (π : V → ℝ)
    (X : Finset V) : ℝ := by
  classical
  exact if h : (naiveEpsCandidates G w π X).Nonempty then
    (naiveEpsCandidates G w π X).inf' h id
  else 0

private theorem naiveEpsCandidates_nonempty {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π : V → ℝ} {X : Finset V} (hX : IsNaiveWitness G L R w π X) :
    (naiveEpsCandidates G w π X).Nonempty := by
  classical
  have hXne : X.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hX.deficit)
  obtain ⟨v, hv⟩ := hXne
  exact ⟨π v, Finset.mem_union_right _ (Finset.mem_image_of_mem π hv)⟩

theorem naiveEps_pos {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π : V → ℝ} {X : Finset V} (hX : IsNaiveWitness G L R w π X) :
    0 < naiveEps G w π X := by
  classical
  have hne := naiveEpsCandidates_nonempty hX
  simp only [naiveEps, hne, ↓reduceDIte, Finset.lt_inf'_iff, id_eq]
  intro r hr
  rcases Finset.mem_union.mp hr with hsl | hpot
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hsl
    exact (Finset.mem_filter.mp hp).2.2
  · obtain ⟨v, hvX, rfl⟩ := Finset.mem_image.mp hpot
    exact hX.pos v hvX

theorem naiveEps_le_pot {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π : V → ℝ} {X : Finset V} (hX : IsNaiveWitness G L R w π X) {v : V} (hv : v ∈ X) :
    naiveEps G w π X ≤ π v := by
  classical
  have hne := naiveEpsCandidates_nonempty hX
  simp only [naiveEps, hne, ↓reduceDIte]
  exact Finset.inf'_le id (Finset.mem_union_right _ (Finset.mem_image_of_mem π hv))

theorem naiveEps_le_slack {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π : V → ℝ} {X : Finset V} (hπ : IsFeasiblePotential G w π)
    (hX : IsNaiveWitness G L R w π X) {u v : V} (huX : u ∈ X) (hvX : v ∉ X)
    (hvN : v ∉ tightNeighbors G w π X) (hadj : G.Adj u v) :
    naiveEps G w π X ≤ slack w π s(u, v) := by
  classical
  have hne := naiveEpsCandidates_nonempty hX
  have hsl_pos : 0 < slack w π s(u, v) := by
    have hnonneg : 0 ≤ slack w π s(u, v) := hπ.slack_nonneg hadj
    have hne0 : slack w π s(u, v) ≠ 0 := fun h0 ↦
      hvN (mem_tightNeighbors_iff.mpr ⟨hvX, u, huX, hadj, h0⟩)
    exact lt_of_le_of_ne hnonneg hne0.symm
  have hmem : slack w π s(u, v) ∈ naiveEpsCandidates G w π X := by
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨huX, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvN⟩⟩,
        hadj, hsl_pos⟩
  simp only [naiveEps, hne, ↓reduceDIte]
  exact Finset.inf'_le id hmem

theorem naiveEps_isIntMultiple {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π : V → ℝ} {X : Finset V} {α : ℝ}
    (hwα : ∀ e ∈ G.edgeSet, IsIntMultipleOf α (w e))
    (hπα : ∀ v : V, IsIntMultipleOf α (π v))
    (hX : IsNaiveWitness G L R w π X) :
    IsIntMultipleOf α (naiveEps G w π X) := by
  classical
  have hne := naiveEpsCandidates_nonempty hX
  simp only [naiveEps, hne, ↓reduceDIte]
  obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_inf' hne id
  rw [hreq]
  rcases Finset.mem_union.mp hr with hsl | hpot
  · obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hsl
    have hadj : G.Adj u v := (Finset.mem_filter.mp hp).2.1
    exact isIntMultipleOf_sub (isIntMultipleOf_add (hπα u) (hπα v)) (hwα s(u, v) hadj)
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hpot
    exact hπα v

/-- One PDA iteration of Algorithm 1 (`main.tex:676-684`): when no tight matching covers all
positive-potential vertices, choose any valid witness `X` and apply `pdaUpdate` with `naiveEps`. -/
def NaiveStep (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ) (π π' : V → ℝ) : Prop :=
  (¬ ∃ M : Finset (Sym2 V),
      IsMatching (tightGraph G w π) M ∧ ∀ v : V, 0 < π v → v ∈ matchedVertices M) ∧
    ∃ X : Finset V, IsNaiveWitness G L R w π X ∧
      π' = pdaUpdate G w π X (naiveEps G w π X)

/-- Big-step execution relation of Algorithm 1 (`algo:naive`, `main.tex:668-685`):
`NaiveTerminatesWith G L R w π M` holds if Algorithm 1 starting from potential `π` terminates and
returns matching `M`. -/
inductive NaiveTerminatesWith (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ) :
    (V → ℝ) → Finset (Sym2 V) → Prop
  | halt {π : V → ℝ} {M : Finset (Sym2 V)}
      (hM : IsMatching (tightGraph G w π) M)
      (hcov : ∀ v : V, 0 < π v → v ∈ matchedVertices M) :
      NaiveTerminatesWith G L R w π M
  | step {π π' : V → ℝ} {M : Finset (Sym2 V)}
      (hstep : NaiveStep G L R w π π')
      (hrest : NaiveTerminatesWith G L R w π' M) :
      NaiveTerminatesWith G L R w π M

/-- Deterministic single step of Algorithm 1 (`algo:naive`), returning either a terminating
tight covering matching (`Sum.inl M`) or the next vertex potential (`Sum.inr π'`). -/
noncomputable def naiveStep (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ)
    (π : V → ℝ) : Finset (Sym2 V) ⊕ (V → ℝ) := by
  classical
  exact if hM : ∃ M : Finset (Sym2 V),
      IsMatching (tightGraph G w π) M ∧ ∀ v : V, 0 < π v → v ∈ matchedVertices M then
    Sum.inl hM.choose
  else if hX : ∃ X : Finset V, IsNaiveWitness G L R w π X then
    Sum.inr (pdaUpdate G w π hX.choose (naiveEps G w π hX.choose))
  else
    Sum.inr π

/-- Fuel-bounded execution of `naiveStep` for `k` loop iterations (`main.tex:676-684`). -/
noncomputable def naiveIter (G : SimpleGraph V) (L R : Finset V) (w : Sym2 V → ℝ) :
    ℕ → (V → ℝ) → Option (Finset (Sym2 V))
  | 0, π =>
    match naiveStep G L R w π with
    | Sum.inl M => some M
    | Sum.inr _ => none
  | k + 1, π =>
    match naiveStep G L R w π with
    | Sum.inl M => some M
    | Sum.inr π' => naiveIter G L R w k π'

theorem naiveStep_preserves_feasible {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π π' : V → ℝ} (hB : IsBipartition G L R) (hπ : IsFeasiblePotential G w π)
    (hstep : NaiveStep G L R w π π') :
    IsFeasiblePotential G w π' ∧
      ∃ X : Finset V, IsNaiveWitness G L R w π X ∧
        potentialSum π' = potentialSum π +
          (((tightNeighbors G w π X).card : ℝ) - (X.card : ℝ)) * naiveEps G w π X := by
  obtain ⟨_, X, hX, rfl⟩ := hstep
  have hS_indep : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := fun u hu v hv ↦
    hX.side.elim (fun hL ↦ hB.not_adj_of_mem_L (hL hu) (hL hv))
      (fun hR ↦ hB.not_adj_of_mem_R (hR hu) (hR hv))
  have ⟨hfeas, hsum⟩ := pda_adjustment hπ hS_indep (naiveEps_pos hX).le
    (fun u hu v hvX hvN hadj ↦ naiveEps_le_slack hπ hX hu hvX hvN hadj)
    (fun v hv ↦ naiveEps_le_pot hX hv)
  exact ⟨hfeas, X, hX, hsum⟩

theorem naiveStep_preserves_intMultiple {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π π' : V → ℝ} {α : ℝ}
    (hwα : ∀ e ∈ G.edgeSet, IsIntMultipleOf α (w e))
    (hπα : ∀ v : V, IsIntMultipleOf α (π v))
    (hstep : NaiveStep G L R w π π') :
    ∀ v : V, IsIntMultipleOf α (π' v) := by
  obtain ⟨_, X, hX, rfl⟩ := hstep
  have hεα := naiveEps_isIntMultiple hwα hπα hX
  intro v
  by_cases hvX : v ∈ X
  · rw [pdaUpdate_of_mem hvX]
    exact isIntMultipleOf_sub (hπα v) hεα
  · by_cases hvN : v ∈ tightNeighbors G w π X
    · rw [pdaUpdate_of_mem_tightNeighbors hvN]
      exact isIntMultipleOf_add (hπα v) hεα
    · rw [pdaUpdate_of_notMem hvX hvN]
      exact hπα v

private theorem naiveTerminatesWith_correct {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {π : V → ℝ} {M : Finset (Sym2 V)} (hB : IsBipartition G L R)
    (hπ : IsFeasiblePotential G w π) (hterm : NaiveTerminatesWith G L R w π M) :
    IsMaxWeightMatching G w M := by
  induction hterm with
  | @halt π M hM hcov =>
    have hMG : IsMatching G M := hM.mono (tightGraph_le G w π)
    have htight : ∀ e ∈ M, IsTight w π e := fun e he ↦
      (mem_edgeSet_tightGraph_iff.mp (hM.subset_edges e he)).2
    have hcover_ne : ∀ v : V, π v ≠ 0 → v ∈ matchedVertices M := fun v hv ↦
      hcov v (lt_of_le_of_ne (hπ.nonneg v) (Ne.symm hv))
    exact (isMaxWeightMatching_of_feasible_potential hMG hπ htight hcover_ne).1
  | @step π π' M hstep _ ih =>
    exact ih (naiveStep_preserves_feasible hB hπ hstep).1

theorem naiveTerminatesWith_of_naiveIter {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R) {k : ℕ} {π : V → ℝ} {M : Finset (Sym2 V)}
    (hrun : naiveIter G L R w k π = some M) :
    NaiveTerminatesWith G L R w π M := by
  classical
  induction k generalizing π with
  | zero =>
    simp only [naiveIter, naiveStep] at hrun
    split_ifs at hrun with hM
    simp only [Option.some.injEq] at hrun
    subst hrun
    exact NaiveTerminatesWith.halt hM.choose_spec.1 hM.choose_spec.2
  | succ k ih =>
    simp only [naiveIter, naiveStep] at hrun
    split_ifs at hrun with hM hX
    · simp only [Option.some.injEq] at hrun
      subst hrun
      exact NaiveTerminatesWith.halt hM.choose_spec.1 hM.choose_spec.2
    · exact NaiveTerminatesWith.step ⟨hM, hX.choose, hX.choose_spec, rfl⟩ (ih hrun)
    · exfalso
      obtain ⟨X, hside, hpos, hdef⟩ := exists_nonzero_hall_witness hB hM
      exact hX ⟨X, hside, hpos, hdef⟩

/-- **Lemma 3, Part 1 (`lemma:naivecorr`, `main.tex:699-700`) — Partial correctness**:
If Algorithm 1 terminates on bipartite `(G, L, R)` with weights `w`, it returns a max-weight
matching. -/
theorem naive_partial_correctness {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R) {M : Finset (Sym2 V)}
    (hterm : NaiveTerminatesWith G L R w (naiveInitPotential G L w) M) :
    IsMaxWeightMatching G w M :=
  naiveTerminatesWith_correct hB (isFeasiblePotential_naiveInitPotential hB) hterm

private theorem isIntMultipleOf_abs {α x : ℝ} (h : IsIntMultipleOf α x) :
    IsIntMultipleOf |α| x := by
  obtain ⟨k, rfl⟩ := h
  rcases le_or_gt 0 α with hα | hα
  · exact ⟨k, by rw [abs_of_nonneg hα]⟩
  · exact ⟨-k, by rw [abs_of_neg hα]; push_cast; ring⟩

private theorem naiveStep_potentialSum_decrease {G : SimpleGraph V} {L R : Finset V}
    {w : Sym2 V → ℝ} {π π' : V → ℝ} {α : ℝ}
    (hB : IsBipartition G L R) (hα_pos : 0 < α)
    (hwα : ∀ e ∈ G.edgeSet, IsIntMultipleOf α (w e))
    (hπ : IsFeasiblePotential G w π)
    (hπα : ∀ v : V, IsIntMultipleOf α (π v))
    (hstep : NaiveStep G L R w π π') :
    potentialSum π' ≤ potentialSum π - α := by
  obtain ⟨_, X, hX, hsum⟩ := naiveStep_preserves_feasible hB hπ hstep
  have hε_pos : 0 < naiveEps G w π X := naiveEps_pos hX
  obtain ⟨k, hk⟩ := naiveEps_isIntMultiple hwα hπα hX
  have hk_pos : (0 : ℤ) < k := by
    by_contra hk0
    push Not at hk0
    have hk_le : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    have hmul : (k : ℝ) * α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk_le hα_pos.le
    linarith
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hε_ge : α ≤ naiveEps G w π X := by
    rw [hk]
    nlinarith
  have hdef : ((tightNeighbors G w π X).card : ℝ) - (X.card : ℝ) ≤ -1 := by
    have hlt : (tightNeighbors G w π X).card + 1 ≤ X.card := hX.deficit
    have hltR : ((tightNeighbors G w π X).card : ℝ) + 1 ≤ (X.card : ℝ) := by exact_mod_cast hlt
    linarith
  have hprod : (((tightNeighbors G w π X).card : ℝ) - (X.card : ℝ)) * naiveEps G w π X ≤ -α := by
    nlinarith
  linarith

omit [DecidableEq V] in
private theorem exists_nat_mul_eq_potentialSum {α : ℝ} (hα : 0 < α) {π : V → ℝ}
    (hnonneg : ∀ v : V, 0 ≤ π v) (hπα : ∀ v : V, IsIntMultipleOf α (π v)) :
    ∃ n : ℕ, potentialSum π = (n : ℝ) * α := by
  have hsumα : IsIntMultipleOf α (potentialSum π) := by
    classical
    rw [potentialSum_eq_sum]
    induction (Finset.univ : Finset V) using Finset.induction_on with
    | empty => simpa using isIntMultipleOf_zero α
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isIntMultipleOf_add (hπα a) ih
  obtain ⟨k, hk⟩ := hsumα
  have hsum_nonneg : 0 ≤ potentialSum π := Finset.sum_nonneg fun v _ ↦ hnonneg v
  have hk_nonneg : 0 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
    have : (k : ℝ) * α < 0 := mul_neg_of_neg_of_pos this hα
    linarith
  refine ⟨k.toNat, ?_⟩
  rw [hk]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hk_nonneg).symm

private theorem naive_acc_of_potentialSum {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    {α : ℝ} (hB : IsBipartition G L R) (hα : 0 < α)
    (hwα : ∀ e ∈ G.edgeSet, IsIntMultipleOf α (w e)) :
    ∀ (n : ℕ) (π : V → ℝ),
      IsFeasiblePotential G w π →
      (∀ v : V, IsIntMultipleOf α (π v)) →
      potentialSum π = (n : ℝ) * α →
      Acc (fun π' π ↦ NaiveStep G L R w π π') π := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro π hπ hπα hsum
    refine Acc.intro π fun π' hstep ↦ ?_
    have hπ' := (naiveStep_preserves_feasible hB hπ hstep).1
    have hπ'α := naiveStep_preserves_intMultiple hwα hπα hstep
    have hdec := naiveStep_potentialSum_decrease hB hα hwα hπ hπα hstep
    obtain ⟨n', hn'⟩ := exists_nat_mul_eq_potentialSum hα hπ'.nonneg hπ'α
    have hlt : n' < n := by
      have hmul : (n' : ℝ) * α ≤ ((n : ℝ) - 1) * α := by linarith
      have hle : (n' : ℝ) ≤ (n : ℝ) - 1 := le_of_mul_le_mul_right hmul hα
      have hltR : (n' : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast hltR
    exact ih n' hlt π' hπ' hπ'α hn'

private theorem naiveIter_terminates_of_acc {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R) {π : V → ℝ}
    (hacc : Acc (fun π' π ↦ NaiveStep G L R w π π') π) :
    ∃ k M, naiveIter G L R w k π = some M := by
  classical
  induction hacc with
  | intro π _ ih =>
    by_cases hM : ∃ M : Finset (Sym2 V),
        IsMatching (tightGraph G w π) M ∧ ∀ v : V, 0 < π v → v ∈ matchedVertices M
    · refine ⟨0, hM.choose, ?_⟩
      simp only [naiveIter, naiveStep, hM, ↓reduceDIte]
    · have hX : ∃ X : Finset V, IsNaiveWitness G L R w π X := by
        obtain ⟨X, hside, hpos, hdef⟩ := exists_nonzero_hall_witness hB hM
        exact ⟨X, hside, hpos, hdef⟩
      let π' := pdaUpdate G w π hX.choose (naiveEps G w π hX.choose)
      have hstep : NaiveStep G L R w π π' := ⟨hM, hX.choose, hX.choose_spec, rfl⟩
      obtain ⟨k, M, hk⟩ := ih π' hstep
      refine ⟨k + 1, M, ?_⟩
      simp only [naiveIter, naiveStep, hM, hX, ↓reduceDIte]
      exact hk

/-- **Lemma 3, Part 2 (`lemma:naivecorr`, `main.tex:701`) — Well-founded termination for all
nondeterministic Hall-witness choices**:
If all edge weights are integer multiples of some `α ∈ ℝ`, every execution of Algorithm 1 from
`naiveInitPotential G L w` terminates. -/
theorem naive_terminates_acc {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R)
    (α : ℝ) (hwα : ∀ e ∈ G.edgeSet, IsIntMultipleOf α (w e)) :
    Acc (fun π' π ↦ NaiveStep G L R w π π') (naiveInitPotential G L w) := by
  by_cases hα : α = 0
  · subst hα
    have hzero : ∀ v : V, naiveInitPotential G L w v = 0 := by
      intro v
      obtain ⟨k, hk⟩ := naiveInitPotential_isIntMultiple L hwα v
      simpa using hk
    refine Acc.intro _ fun π' hstep ↦ ?_
    exfalso
    apply hstep.1
    refine ⟨∅, isMatching_empty _, fun v hv ↦ ?_⟩
    rw [hzero v] at hv
    exact absurd hv (lt_irrefl 0)
  · have habs_pos : 0 < |α| := abs_pos.mpr hα
    have hwabs : ∀ e ∈ G.edgeSet, IsIntMultipleOf |α| (w e) := fun e he ↦
      isIntMultipleOf_abs (hwα e he)
    have hinit_feas := isFeasiblePotential_naiveInitPotential (w := w) hB
    have hinit_mult := naiveInitPotential_isIntMultiple L hwabs
    obtain ⟨n, hn⟩ := exists_nat_mul_eq_potentialSum habs_pos hinit_feas.nonneg hinit_mult
    exact naive_acc_of_potentialSum hB habs_pos hwabs n (naiveInitPotential G L w)
      hinit_feas hinit_mult hn

/-- **Lemma 3 (`lemma:naivecorr`, `main.tex:699-702`) — Total correctness under `α`-multiple
weights**:
If `G` is bipartite over `(L, R)` with weights `w` all integer multiples of some `α ∈ ℝ`, then
Algorithm 1 (`naiveIter`) terminates and returns a max-weight matching. -/
theorem naive_terminates {G : SimpleGraph V} {L R : Finset V} {w : Sym2 V → ℝ}
    (hB : IsBipartition G L R)
    (α : ℝ) (hwα : ∀ e ∈ G.edgeSet, IsIntMultipleOf α (w e)) :
    ∃ k M, naiveIter G L R w k (naiveInitPotential G L w) = some M ∧
      IsMaxWeightMatching G w M := by
  obtain ⟨k, M, hrun⟩ := naiveIter_terminates_of_acc hB (naive_terminates_acc hB α hwα)
  exact ⟨k, M, hrun,
    naive_partial_correctness hB (naiveTerminatesWith_of_naiveIter hB hrun)⟩

end NaiveAlgorithm

end Papers.arxiv_2604_20807
