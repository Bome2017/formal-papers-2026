module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00644.ClusterDeletion
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Section 4 (Part 2): FPT Parameterized by Vertex Deletion Distance to a Clique via IQP

This file formalizes Theorem 7 (`thm:vdclique_iqp`) of Gaikwad, Maity, and Leeja R,
*"Hardness and Tractability of `T_{h+1}`-Free Edge Deletion"* (arXiv:2602.00644):

* **Reduced instance size bound** (`theorem7_reduced_vertex_bound`): after exhaustively applying
  Reduction Rule 1 (`lemma5_reductionRule1_safe`) with respect to a clique modulator `X` of size
  `ℓ`, every twin class `P_S ⊆ C = V \ X` has size `≤ ℓ (h - 1) + h`, yielding
  `|C| ≤ 2^ℓ (ℓ + 1) h` and `|V(G)| ≤ ℓ + 2^ℓ (ℓ + 1) h`.
* **Claim 1** (`theorem7_claim1_balanced_partition`): there exists an optimal solution `F⋆` whose
  vertex set partitions into `p` nonempty parts of size `≤ h`, all but at most one of size
  `≥ ⌈h / 2⌉ = (h + 1) / 2`, where `F⋆` is the exact set of edges crossing between distinct parts.
* **Claim 2** (`theorem7_claim2_part_count_bound`): the number of parts satisfies
  `p ≤ f(ℓ) := 2^(ℓ + 1) * (ℓ + 1) + 2 * ℓ + 1`.
* **Exact IQP formulation & Claim 3** (`IQPAssignment`, `IQPFeasible`, `iqpObjective`,
  `theorem7_claim3_iqp_to_solution`, `theorem7_claim3_partition_to_iqp`,
  `theorem7_iqp_characterization`): for each guess `(p, s)`, the IQP objective
  `cut_C + cut_{X,C} + cut_X` exactly equals the number of crossing edges of the corresponding
  partition; the minimum over `1 ≤ p ≤ f(ℓ)` and `s : Option (Fin p)` equals the optimal
  `T_{h+1}`-Free Edge Deletion cost.
* **Parameter bounds** (`theorem7_iqp_numVars_le`, `theorem7_iqp_guess_count_le`): the number of
  IQP variables is `p * 2^ℓ + p * ℓ ≤ f(ℓ) * (2^ℓ + ℓ)` and the number of guesses `(p, s)` is
  `∑_{p=1}^{f(ℓ)} (p + 1) ≤ (f(ℓ) + 1)^2`.
-/

@[expose] public section

namespace Papers.arxiv_2602_00644

open SimpleGraph Finset

section ReducedSizeAndBalancedPartition

variable {V : Type*}

/-- Upper bound `f(ℓ) := 2^(ℓ + 1) * (ℓ + 1) + 2 * ℓ + 1` on the number of parts in Claim 2 of
Theorem 7. -/
def iqpPartBound (ℓ : ℕ) : ℕ :=
  2 ^ (ℓ + 1) * (ℓ + 1) + 2 * ℓ + 1

/-- Number of variables `N_var = p * 2^ℓ + p * ℓ` in the IQP of Theorem 7 for a fixed `p` and
modulator size `ℓ`. -/
def iqpNumVars (p ℓ : ℕ) : ℕ :=
  p * 2 ^ ℓ + p * ℓ

/-- **Theorem 7, equation `(eq:Vbound)`**: If `X` is a vertex deletion set of size `ℓ` and every
twin class `P_S ⊆ C := V \ X` has size at most `ℓ * (h - 1) + h`, then
`|C| ≤ 2^ℓ * ((ℓ + 1) * h)` and `|V(G)| ≤ ℓ + 2^ℓ * ((ℓ + 1) * h)`. -/
theorem theorem7_reduced_vertex_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X : Finset V} {h : ℕ}
    (hred : ∀ S ∈ X.powerset,
      (cvdTwinClass G X (Finset.univ \ X) S).card ≤ X.card * (h - 1) + h) :
    (Finset.univ \ X).card ≤ 2 ^ X.card * ((X.card + 1) * h) ∧
      Fintype.card V ≤ X.card + 2 ^ X.card * ((X.card + 1) * h) := by
  classical
  set C := Finset.univ \ X
  have hcover : C ⊆ X.powerset.biUnion fun S ↦ cvdTwinClass G X C S := by
    intro v hv
    refine Finset.mem_biUnion.mpr ⟨X.filter (fun x ↦ G.Adj v x),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    rw [mem_cvdTwinClass]
    exact ⟨hv, rfl⟩
  have hC_le : C.card ≤ 2 ^ X.card * ((X.card + 1) * h) := by
    calc
      C.card ≤ (X.powerset.biUnion fun S ↦ cvdTwinClass G X C S).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ S ∈ X.powerset, (cvdTwinClass G X C S).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ X.powerset, ((X.card + 1) * h) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have h1 := hred S hS
          have h2 : X.card * (h - 1) ≤ X.card * h := Nat.mul_le_mul_left _ (Nat.sub_le h 1)
          have h3 : (X.card + 1) * h = X.card * h + h := by rw [Nat.add_mul, one_mul]
          omega
      _ = 2 ^ X.card * ((X.card + 1) * h) := by
          rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
  refine ⟨hC_le, ?_⟩
  have hcardV : Fintype.card V = X.card + C.card := by
    have hdisj : Disjoint X C := Finset.disjoint_sdiff
    have hunion : X ∪ C = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ X)
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- The set of edges of `G` whose endpoints lie in distinct parts under `part : V → Fin p`. -/
noncomputable def crossingEdges [Fintype V] (G : SimpleGraph V) {p : ℕ}
    (part : V → Fin p) : Finset (Sym2 V) :=
  let _ := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  G.edgeFinset.filter fun e ↦ ∃ u v : V, e = s(u, v) ∧ part u ≠ part v

/-- Deleting `crossingEdges G part` leaves every connected component inside a single part; hence if
every part has size at most `h`, then `crossingEdges G part` is a feasible `T_{h+1}`-Free Edge
Deletion set. -/
theorem isTFreeEdgeDeletionSet_crossingEdges [Fintype V] {G : SimpleGraph V} {p h : ℕ}
    (part : V → Fin p)
    (hsize : ∀ r : Fin p, (Finset.univ.filter fun v : V ↦ part v = r).card ≤ h) :
    IsTFreeEdgeDeletionSet G h (crossingEdges G part) := by
  classical
  refine ⟨?_, ?_⟩
  · intro e he
    exact mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1
  · let Gdel := G.deleteEdges (crossingEdges G part : Set (Sym2 V))
    have hsame_adj : ∀ u v : V, Gdel.Adj u v → part u = part v := by
      intro u v huv
      obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp huv
      by_contra hne
      apply hnot
      rw [Finset.mem_coe]
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, u, v, rfl, hne⟩
    have hsame_walk : ∀ {u v : V}, Gdel.Walk u v → part u = part v := by
      intro u v w
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hsame_adj _ _ hadj).trans ih
    rw [hasBoundedComponents_iff_card_filter]
    intro v
    have hsub : (Finset.univ.filter fun w : V ↦ Gdel.Reachable v w) ⊆
        (Finset.univ.filter fun w : V ↦ part w = part v) := by
      intro w hw
      obtain ⟨p_w⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hsame_walk p_w).symm⟩
    exact (Finset.card_le_card hsub).trans (hsize (part v))

/-- Merging helper for Claim 1: any finite partition of `V` into nonempty parts of size `≤ h`
(each closed under reachability in `G \ F`) can be coarsened by repeatedly merging pairs of parts
of size `< (h + 1) / 2` until at most one part has size `< (h + 1) / 2`. -/
private lemma merge_small_parts {G : SimpleGraph V}
    {F : Finset (Sym2 V)} {h : ℕ} :
    ∀ n : ℕ, ∀ P : Finset (Finset V), P.card = n →
      (∀ Q ∈ P, Q.Nonempty ∧ Q.card ≤ h) →
      (∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ → Disjoint Q₁ Q₂) →
      (∀ v : V, ∃ Q ∈ P, v ∈ Q) →
      (∀ Q ∈ P, ∀ u ∈ Q, ∀ v : V, (G.deleteEdges (F : Set (Sym2 V))).Reachable u v → v ∈ Q) →
      ∃ P' : Finset (Finset V),
        (∀ Q ∈ P', Q.Nonempty ∧ Q.card ≤ h) ∧
        (∀ Q₁ ∈ P', ∀ Q₂ ∈ P', Q₁ ≠ Q₂ → Disjoint Q₁ Q₂) ∧
        (∀ v : V, ∃ Q ∈ P', v ∈ Q) ∧
        (∀ Q ∈ P', ∀ u ∈ Q, ∀ v : V, (G.deleteEdges (F : Set (Sym2 V))).Reachable u v → v ∈ Q) ∧
        (∀ Q₁ ∈ P', ∀ Q₂ ∈ P', Q₁ ≠ Q₂ →
          (h + 1) / 2 ≤ Q₁.card ∨ (h + 1) / 2 ≤ Q₂.card) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hPcard hne_le hdisj hcov hclosed
    by_cases hdone : ∀ Q₁ ∈ P, ∀ Q₂ ∈ P, Q₁ ≠ Q₂ →
        (h + 1) / 2 ≤ Q₁.card ∨ (h + 1) / 2 ≤ Q₂.card
    · exact ⟨P, hne_le, hdisj, hcov, hclosed, hdone⟩
    · push Not at hdone
      obtain ⟨Q₁, hQ₁P, Q₂, hQ₂P, hne12, hlt1, hlt2⟩ := hdone
      let P_rem := (P.erase Q₁).erase Q₂
      let Q12 := Q₁ ∪ Q₂
      let P₁ := insert Q12 P_rem
      have hQ12_not : Q12 ∉ P_rem := by
        intro hmem
        have hQ12_P : Q12 ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
        have hne_Q₁ : Q12 ≠ Q₁ := by
          intro heq
          obtain ⟨v, hv⟩ := (hne_le Q₂ hQ₂P).1
          have hv1 : v ∈ Q₁ := heq ▸ Finset.mem_union_right _ hv
          exact Finset.disjoint_left.mp (hdisj Q₁ hQ₁P Q₂ hQ₂P hne12) hv1 hv
        have hd := hdisj Q12 hQ12_P Q₁ hQ₁P hne_Q₁
        obtain ⟨u, hu⟩ := (hne_le Q₁ hQ₁P).1
        exact Finset.disjoint_left.mp hd (Finset.mem_union_left _ hu) hu
      have hP₁_card : P₁.card < n := by
        have hQ₂_mem : Q₂ ∈ P.erase Q₁ := Finset.mem_erase.mpr ⟨hne12.symm, hQ₂P⟩
        have h1 : P_rem.card = (P.erase Q₁).card - 1 := Finset.card_erase_of_mem hQ₂_mem
        have h2 : (P.erase Q₁).card = P.card - 1 := Finset.card_erase_of_mem hQ₁P
        have h3 : P₁.card = P_rem.card + 1 := Finset.card_insert_of_notMem hQ12_not
        have h4 : 2 ≤ P.card := by
          have : ({Q₁, Q₂} : Finset (Finset V)) ⊆ P := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hpair : ({Q₁, Q₂} : Finset (Finset V)).card = 2 := Finset.card_pair hne12
          exact hpair ▸ Finset.card_le_card this
        omega
      refine ih P₁.card hP₁_card P₁ rfl ?_ ?_ ?_ ?_
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQrem
        · refine ⟨(hne_le Q₁ hQ₁P).1.mono Finset.subset_union_left, ?_⟩
          rw [Finset.card_union_of_disjoint (hdisj Q₁ hQ₁P Q₂ hQ₂P hne12)]
          omega
        · exact hne_le Q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQrem))
      · intro A hA B hB hneAB
        rcases Finset.mem_insert.mp hA with rfl | hArem <;>
          rcases Finset.mem_insert.mp hB with rfl | hBrem
        · exact (hneAB rfl).elim
        · have hBP : B ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hBrem)
          have hBne2 : B ≠ Q₂ := (Finset.mem_erase.mp hBrem).1
          have hBne1 : B ≠ Q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hBrem).2).1
          exact Finset.disjoint_union_left.mpr
            ⟨hdisj Q₁ hQ₁P B hBP hBne1.symm, hdisj Q₂ hQ₂P B hBP hBne2.symm⟩
        · have hAP : A ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hArem)
          have hAne2 : A ≠ Q₂ := (Finset.mem_erase.mp hArem).1
          have hAne1 : A ≠ Q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hArem).2).1
          exact Finset.disjoint_union_right.mpr
            ⟨hdisj A hAP Q₁ hQ₁P hAne1, hdisj A hAP Q₂ hQ₂P hAne2⟩
        · exact hdisj A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hArem))
            B (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hBrem)) hneAB
      · intro v
        obtain ⟨Q, hQP, hvQ⟩ := hcov v
        by_cases h1 : Q = Q₁
        · exact ⟨Q12, Finset.mem_insert_self _ _, Finset.mem_union_left _ (h1 ▸ hvQ)⟩
        · by_cases h2 : Q = Q₂
          · exact ⟨Q12, Finset.mem_insert_self _ _, Finset.mem_union_right _ (h2 ▸ hvQ)⟩
          · exact ⟨Q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨h2, Finset.mem_erase.mpr ⟨h1, hQP⟩⟩), hvQ⟩
      · intro Q hQ u hu v hruv
        rcases Finset.mem_insert.mp hQ with rfl | hQrem
        · rcases Finset.mem_union.mp hu with hu1 | hu2
          · exact Finset.mem_union_left _ (hclosed Q₁ hQ₁P u hu1 v hruv)
          · exact Finset.mem_union_right _ (hclosed Q₂ hQ₂P u hu2 v hruv)
        · exact hclosed Q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQrem)) u hu v hruv

/-- **Theorem 7, Claim 1 (`claim:parts`)**: For any finite nonempty graph `G` and `1 ≤ h`, there
exists a partition `part : V → Fin p` (`1 ≤ p`) such that:
1. every part is nonempty and has size at most `h`,
2. at most one part has size strictly less than `⌈h / 2⌉ = (h + 1) / 2`, and
3. the crossing edge set `crossingEdges G part` is an optimal `T_{h+1}`-Free Edge Deletion set
   of `G`. -/
theorem theorem7_claim1_balanced_partition [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {h : ℕ} (hh : 1 ≤ h) :
    ∃ (p : ℕ) (part : V → Fin p),
      1 ≤ p ∧
      (∀ r : Fin p, 1 ≤ (Finset.univ.filter fun v : V ↦ part v = r).card ∧
        (Finset.univ.filter fun v : V ↦ part v = r).card ≤ h) ∧
      (∃ s : Option (Fin p), ∀ r : Fin p, s ≠ some r →
        (h + 1) / 2 ≤ (Finset.univ.filter fun v : V ↦ part v = r).card) ∧
      IsOptimalTFreeEdgeDeletionSet G h (crossingEdges G part) := by
  classical
  obtain ⟨F, hFopt⟩ := exists_isOptimalTFreeEdgeDeletionSet G hh
  let G' := G.deleteEdges (F : Set (Sym2 V))
  let compOf (v : V) : Finset V := Finset.univ.filter fun w : V ↦ G'.Reachable v w
  let P₀ : Finset (Finset V) := Finset.univ.image compOf
  have hP₀_ne_le : ∀ Q ∈ P₀, Q.Nonempty ∧ Q.card ≤ h := by
    intro Q hQ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Reachable.refl v⟩⟩,
      (hasBoundedComponents_iff_card_filter.mp hFopt.1.2) v⟩
  have hP₀_disj : ∀ Q₁ ∈ P₀, ∀ Q₂ ∈ P₀, Q₁ ≠ Q₂ → Disjoint Q₁ Q₂ := by
    intro Q₁ h1 Q₂ h2 hne
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hr12 : G'.Reachable v₁ v₂ :=
      (Finset.mem_filter.mp hw1).2.trans (Finset.mem_filter.mp hw2).2.symm
    apply hne
    ext x
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ hr12.symm.trans hr, fun hr ↦ hr12.trans hr⟩
  have hP₀_cov : ∀ v : V, ∃ Q ∈ P₀, v ∈ Q := fun v ↦
    ⟨compOf v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, Reachable.refl v⟩⟩
  have hP₀_closed : ∀ Q ∈ P₀, ∀ u ∈ Q, ∀ v : V, G'.Reachable u v → v ∈ Q := by
    intro Q hQ u hu v hruv
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hu).2.trans hruv⟩
  obtain ⟨P, hP_ne_le, hP_disj, hP_cov, hP_closed, hP_bal⟩ :=
    merge_small_parts P₀.card P₀ rfl hP₀_ne_le hP₀_disj hP₀_cov hP₀_closed
  let p := P.card
  have hp_pos : 1 ≤ p := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨Q₀, hQ₀, _⟩ := hP_cov v₀
    exact Finset.card_pos.mpr ⟨Q₀, hQ₀⟩
  let eFin : Fin p ≃ {Q : Finset V // Q ∈ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let part : V → Fin p := fun v ↦
    eFin.symm ⟨(hP_cov v).choose, (hP_cov v).choose_spec.1⟩
  have hpart_mem : ∀ v : V, v ∈ (eFin (part v)).1 := by
    intro v
    simp only [part, Equiv.apply_symm_apply]
    exact (hP_cov v).choose_spec.2
  have hpart_iff : ∀ (v : V) (r : Fin p), part v = r ↔ v ∈ (eFin r).1 := by
    intro v r
    constructor
    · rintro rfl; exact hpart_mem v
    · intro hv
      by_contra hne
      have hneQ : (eFin (part v)).1 ≠ (eFin r).1 := fun h ↦ hne (eFin.injective (Subtype.ext h))
      exact Finset.disjoint_left.mp
        (hP_disj _ (eFin (part v)).2 _ (eFin r).2 hneQ) (hpart_mem v) hv
  have hfilter_eq : ∀ r : Fin p, (Finset.univ.filter fun v : V ↦ part v = r) = (eFin r).1 := by
    intro r; ext v; simp [hpart_iff]
  have hsize : ∀ r : Fin p,
      1 ≤ (Finset.univ.filter fun v : V ↦ part v = r).card ∧
      (Finset.univ.filter fun v : V ↦ part v = r).card ≤ h := by
    intro r
    rw [hfilter_eq r]
    obtain ⟨hne, hle⟩ := hP_ne_le (eFin r).1 (eFin r).2
    exact ⟨Finset.card_pos.mpr hne, hle⟩
  have hsmall : ∃ s : Option (Fin p), ∀ r : Fin p, s ≠ some r →
      (h + 1) / 2 ≤ (Finset.univ.filter fun v : V ↦ part v = r).card := by
    by_cases hex : ∃ r₀ : Fin p,
        (Finset.univ.filter fun v : V ↦ part v = r₀).card < (h + 1) / 2
    · obtain ⟨r₀, hr₀⟩ := hex
      refine ⟨some r₀, fun r hne ↦ ?_⟩
      have hne' : r₀ ≠ r := fun h ↦ hne (congrArg some h)
      have hneQ : (eFin r₀).1 ≠ (eFin r).1 := fun h ↦ hne' (eFin.injective (Subtype.ext h))
      rw [hfilter_eq r₀] at hr₀
      rw [hfilter_eq r]
      rcases hP_bal _ (eFin r₀).2 _ (eFin r).2 hneQ with h0 | h1
      · omega
      · exact h1
    · push Not at hex
      exact ⟨none, fun r _ ↦ hex r⟩
  have hcross_feas : IsTFreeEdgeDeletionSet G h (crossingEdges G part) :=
    isTFreeEdgeDeletionSet_crossingEdges part (fun r ↦ (hsize r).2)
  have hcross_sub_F : crossingEdges G part ⊆ F := by
    intro e he
    obtain ⟨heG, u, v, rfl, hne⟩ := Finset.mem_filter.mp he
    by_contra hnotF
    have hadj : G'.Adj u v :=
      deleteEdges_adj.mpr ⟨mem_edgeFinset.mp heG, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩
    have hv_in : v ∈ (eFin (part u)).1 :=
      hP_closed _ (eFin (part u)).2 u (hpart_mem u) v hadj.reachable
    exact hne ((hpart_iff v (part u)).mpr hv_in).symm
  have hcross_opt : IsOptimalTFreeEdgeDeletionSet G h (crossingEdges G part) :=
    ⟨hcross_feas, fun F' hF' ↦ (Finset.card_le_card hcross_sub_F).trans (hFopt.2 F' hF')⟩
  exact ⟨p, part, hp_pos, hsize, hsmall, hcross_opt⟩

/-- **Theorem 7, Claim 2**: In a reduced instance with `|V(G)| ≤ ℓ + 2^ℓ * ((ℓ + 1) * h)` and
`1 ≤ h`, any balanced partition `part : V → Fin p` (where all but at most one part have size
`≥ ⌈h / 2⌉ = (h + 1) / 2`) satisfies `p ≤ f(ℓ) = 2^(ℓ + 1) * (ℓ + 1) + 2 * ℓ + 1`. -/
theorem theorem7_claim2_part_count_bound [Fintype V] {p ℓ h : ℕ} (hh : 1 ≤ h)
    (hV : Fintype.card V ≤ ℓ + 2 ^ ℓ * ((ℓ + 1) * h))
    (part : V → Fin p)
    (hs : ∃ s : Option (Fin p), ∀ r : Fin p, s ≠ some r →
      (h + 1) / 2 ≤ (Finset.univ.filter fun v : V ↦ part v = r).card) :
    p ≤ iqpPartBound ℓ := by
  classical
  obtain ⟨s, hs⟩ := hs
  let large : Finset (Fin p) := Finset.univ.filter fun r : Fin p ↦ s ≠ some r
  have hlarge_card : p - 1 ≤ large.card := by
    cases s with
    | none =>
      have : large = Finset.univ := by ext r; simp [large]
      rw [this, Finset.card_univ, Fintype.card_fin]
      omega
    | some r₀ =>
      have : large = Finset.univ.erase r₀ := by
        ext r; simp [large, eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
  have hsum_parts : ∑ r : Fin p, (Finset.univ.filter fun v : V ↦ part v = r).card =
      Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise (f := part) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa using this.symm
  have hbound_sum : (p - 1) * ((h + 1) / 2) ≤ Fintype.card V := by
    calc
      (p - 1) * ((h + 1) / 2)
        ≤ large.card * ((h + 1) / 2) := Nat.mul_le_mul_right _ hlarge_card
      _ = ∑ _r ∈ large, ((h + 1) / 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ large, (Finset.univ.filter fun v : V ↦ part v = r).card :=
          Finset.sum_le_sum fun r hr ↦ hs r (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : Fin p, (Finset.univ.filter fun v : V ↦ part v = r).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = Fintype.card V := hsum_parts
  have h2half : h ≤ 2 * ((h + 1) / 2) := by omega
  have hmul : (p - 1) * h ≤ (2 ^ (ℓ + 1) * (ℓ + 1) + 2 * ℓ) * h := by
    calc
      (p - 1) * h
        ≤ (p - 1) * (2 * ((h + 1) / 2)) := Nat.mul_le_mul_left _ h2half
      _ = 2 * ((p - 1) * ((h + 1) / 2)) := by ring
      _ ≤ 2 * Fintype.card V := Nat.mul_le_mul_left 2 hbound_sum
      _ ≤ 2 * (ℓ + 2 ^ ℓ * ((ℓ + 1) * h)) := Nat.mul_le_mul_left 2 hV
      _ = 2 * ℓ + 2 ^ (ℓ + 1) * (ℓ + 1) * h := by
          rw [pow_succ]; ring
      _ ≤ 2 * ℓ * h + 2 ^ (ℓ + 1) * (ℓ + 1) * h := by
          have : 2 * ℓ ≤ 2 * ℓ * h := Nat.le_mul_of_pos_right _ (by omega)
          omega
      _ = (2 ^ (ℓ + 1) * (ℓ + 1) + 2 * ℓ) * h := by ring
  have hsub : p - 1 ≤ 2 ^ (ℓ + 1) * (ℓ + 1) + 2 * ℓ :=
    Nat.le_of_mul_le_mul_right hmul (by omega)
  unfold iqpPartBound
  omega

end ReducedSizeAndBalancedPartition

section IQPFormulation

variable {V : Type*}

/-- Variable assignment `(x, y)` for the Theorem 7 Integer Quadratic Program with `p` parts:
`x r S : ℕ` is the number of vertices from twin class `P_S` assigned to part `r`, and
`y r u : ℕ` (binary in `{0, 1}` under `IQPFeasible`) indicates whether modulator vertex `u ∈ X` is
assigned to part `r`. -/
structure IQPAssignment (V : Type*) (p : ℕ) where
  /-- Number of vertices from twin class `P_S` assigned to part `r`. -/
  x : Fin p → Finset V → ℕ
  /-- Binary indicator `y_{r, u} ∈ {0, 1}` assigning modulator vertex `u ∈ X` to part `r`. -/
  y : Fin p → V → ℕ

/-- Shorthand `c_r := ∑_{S ⊆ X} x_{r, S}`: clique vertices assigned to part `r`. -/
def iqpCliqueLoad (X : Finset V) {p : ℕ} (a : IQPAssignment V p) (r : Fin p) : ℕ :=
  ∑ S ∈ X.powerset, a.x r S

/-- Shorthand `x_r := ∑_{u ∈ X} y_{r, u}`: modulator vertices assigned to part `r`. -/
def iqpModLoad (X : Finset V) {p : ℕ} (a : IQPAssignment V p) (r : Fin p) : ℕ :=
  ∑ u ∈ X, a.y r u

/-- Shorthand `t_r := c_r + x_r`: total number of vertices assigned to part `r`. -/
def iqpPartSize (X : Finset V) {p : ℕ} (a : IQPAssignment V p) (r : Fin p) : ℕ :=
  iqpCliqueLoad X a r + iqpModLoad X a r

/-- Linear feasibility constraints `(con:class)`–`(con:lb)` of the Theorem 7 IQP for a fixed guess
`(p, s)`, where `s = none` enforces `t_r ≥ ⌈h / 2⌉` for all `r`, and `s = some r₀` allows `r₀` to
be the unique small part. -/
def IQPFeasible [Fintype V] (G : SimpleGraph V) (X : Finset V) (h p : ℕ)
    (s : Option (Fin p)) (a : IQPAssignment V p) : Prop :=
  let _ := Classical.decEq V
  (∀ r : Fin p, ∀ u ∈ X, a.y r u = 0 ∨ a.y r u = 1) ∧
  (∀ S ∈ X.powerset, ∑ r : Fin p, a.x r S = (cvdTwinClass G X (Finset.univ \ X) S).card) ∧
  (∀ u ∈ X, ∑ r : Fin p, a.y r u = 1) ∧
  (∀ r : Fin p, iqpPartSize X a r ≤ h) ∧
  (∀ r : Fin p, s ≠ some r → (h + 1) / 2 ≤ iqpPartSize X a r)

/-- Crossing edges inside the clique `C`: `cut_C := ∑_{r < q} c_r * c_q`. -/
def iqpCutC (X : Finset V) {p : ℕ} (a : IQPAssignment V p) : ℕ :=
  ∑ r : Fin p, ∑ q ∈ Finset.univ.filter (fun q : Fin p ↦ r < q),
    iqpCliqueLoad X a r * iqpCliqueLoad X a q

/-- Crossing edges between `X` and `C`:
`cut_{X,C} := ∑_{u ∈ X} ∑_{r} y_{r, u} * (∑_{q ≠ r} ∑_{S ⊆ X, u ∈ S} x_{q, S})`. -/
noncomputable def iqpCutXC (X : Finset V) {p : ℕ} (a : IQPAssignment V p) : ℕ :=
  let _ := Classical.decEq V
  ∑ u ∈ X, ∑ r : Fin p,
    a.y r u * (∑ q ∈ Finset.univ.filter (fun q : Fin p ↦ q ≠ r),
      ∑ S ∈ X.powerset.filter (fun S ↦ u ∈ S), a.x q S)

/-- Crossing edges inside `X`:
`cut_X := ∑_{{u, v} ∈ E(G[X])} ∑_{r < q} (y_{r, u} y_{q, v} + y_{q, u} y_{r, v})`. -/
noncomputable def iqpCutX [Fintype V] (G : SimpleGraph V) (X : Finset V) {p : ℕ}
    (a : IQPAssignment V p) : ℕ :=
  let _ := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, w ∈ X),
    Sym2.lift ⟨fun u v ↦
      ∑ r : Fin p, ∑ q ∈ Finset.univ.filter (fun q : Fin p ↦ r < q),
        (a.y r u * a.y q v + a.y q u * a.y r v),
      fun u v ↦ by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        ring⟩ e

/-- Full IQP objective `cut_C + cut_{X,C} + cut_X` of Theorem 7. -/
noncomputable def iqpObjective [Fintype V] (G : SimpleGraph V) (X : Finset V) {p : ℕ}
    (a : IQPAssignment V p) : ℕ :=
  iqpCutC X a + iqpCutXC X a + iqpCutX G X a

/-- Any finite set `A` with `∑ r : Fin (p + 1), m r = A.card` can be partitioned via a map
`f : V → Fin (p + 1)` whose fiber over each `r` inside `A` has cardinality `m r`. -/
private lemma exists_partition_of_sum_eq :
    ∀ p : ℕ, ∀ (A : Finset V) (m : Fin (p + 1) → ℕ), (∑ r : Fin (p + 1), m r = A.card) →
      ∃ f : V → Fin (p + 1),
        ∀ r : Fin (p + 1), (A.filter fun v ↦ f v = r).card = m r := by
  intro p
  induction p with
  | zero =>
    intro A m hsum
    refine ⟨fun _ ↦ 0, fun r ↦ ?_⟩
    classical
    have hr : r = 0 := Fin.eq_zero r
    subst hr
    simp only [Finset.filter_true]
    simpa using hsum.symm
  | succ p ih =>
    intro A m hsum
    classical
    rw [Fin.sum_univ_succ] at hsum
    have hm0 : m 0 ≤ A.card := by omega
    obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hm0
    have hrem_card : ∑ r : Fin (p + 1), m r.succ = (A \ A₀).card := by
      rw [Finset.card_sdiff_of_subset hA₀_sub, hA₀_card]
      omega
    obtain ⟨f', hf'⟩ := ih (A \ A₀) (fun r ↦ m r.succ) hrem_card
    refine ⟨fun v ↦ if v ∈ A₀ then 0 else (f' v).succ, fun r ↦ ?_⟩
    cases r using Fin.cases with
    | zero =>
      have hfilt :
          (A.filter fun v ↦ (if v ∈ A₀ then (0 : Fin (p + 2)) else (f' v).succ) = 0) = A₀ := by
        ext v
        simp only [Finset.mem_filter]
        by_cases hv : v ∈ A₀
        · simp [hv, hA₀_sub hv]
        · simp [hv]
      rw [hfilt, hA₀_card]
    | succ r =>
      have hfilt :
          (A.filter fun v ↦ (if v ∈ A₀ then (0 : Fin (p + 2)) else (f' v).succ) = r.succ) =
          ((A \ A₀).filter fun v ↦ f' v = r) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        by_cases hv : v ∈ A₀
        · simp [hv, Ne.symm (Fin.succ_ne_zero r)]
        · simp [hv]
      rw [hfilt, hf' r]

/-- Exact crossing-edge count formula for any partition `part : V → Fin p` of a graph with clique
modulator `X`: the number of crossing edges equals `iqpObjective G X a`, where `a` is the
assignment induced by `part`. -/
private lemma card_crossingEdges_eq_iqpObjective [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X : Finset V} (hX : IsCliqueModulator G X) {p : ℕ} (part : V → Fin p) :
    let C := Finset.univ \ X
    let a : IQPAssignment V p :=
      { x := fun r S ↦ ((cvdTwinClass G X C S).filter fun v ↦ part v = r).card
        y := fun r u ↦ if part u = r then 1 else 0 }
    (crossingEdges G part).card = iqpObjective G X a := by
  classical
  intro C a
  have hC_clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v := by
    intro u hu v hv hne
    have huX : u ∈ (X : Set V)ᶜ := (Finset.mem_sdiff.mp hu).2
    have hvX : v ∈ (X : Set V)ᶜ := (Finset.mem_sdiff.mp hv).2
    exact hX huX hvX hne
  -- Split `crossingEdges G part` into three disjoint subsets: inside `C`, between `X` and `C`,
  -- and inside `X`.
  let E_C := (crossingEdges G part).filter fun e ↦ ∀ w ∈ e, w ∈ C
  let E_XC := (crossingEdges G part).filter fun e ↦ (∃ u ∈ X, u ∈ e) ∧ (∃ v ∈ C, v ∈ e)
  let E_X := (crossingEdges G part).filter fun e ↦ ∀ w ∈ e, w ∈ X
  have hdisj_C_XC : Disjoint E_C E_XC := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u, huX, hue⟩ := (Finset.mem_filter.mp h2).2.1
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp h1).2 u hue)).2 huX
  have hdisj_C_X : Disjoint E_C E_X := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left u v))).2
        ((Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left u v))
  have hdisj_XC_X : Disjoint E_XC E_X := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨v, hvC, hve⟩ := (Finset.mem_filter.mp h1).2.2
    exact (Finset.mem_sdiff.mp hvC).2 ((Finset.mem_filter.mp h2).2 v hve)
  have hunion : crossingEdges G part = E_C ∪ E_XC ∪ E_X := by
    ext e
    simp only [Finset.mem_union, E_C, E_XC, E_X, Finset.mem_filter]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
        · right; refine ⟨he, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        · left; right
          exact ⟨he, ⟨u, hu, Sym2.mem_mk_left u v⟩,
            ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, Sym2.mem_mk_right u v⟩⟩
        · left; right
          exact ⟨he, ⟨v, hv, Sym2.mem_mk_right u v⟩,
            ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, Sym2.mem_mk_left u v⟩⟩
        · left; left; refine ⟨he, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hsplit_card : (crossingEdges G part).card = E_C.card + E_XC.card + E_X.card := by
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hdisj_C_X, hdisj_XC_X⟩), Finset.card_union_of_disjoint hdisj_C_XC]
  -- Helper: `iqpCliqueLoad X a r` equals `|(C.filter (part · = r))|`
  have hload_C : ∀ r : Fin p, iqpCliqueLoad X a r = (C.filter fun v ↦ part v = r).card := by
    intro r
    unfold iqpCliqueLoad
    have hbij := Finset.card_eq_sum_card_fiberwise
      (f := fun v : V ↦ X.filter fun x ↦ G.Adj v x)
      (s := C.filter fun v ↦ part v = r) (t := X.powerset)
      (fun v _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    rw [hbij]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only [a]
    congr 1
    ext v
    simp only [mem_cvdTwinClass, Finset.mem_filter]
    tauto
  -- 1. Count `E_C.card = iqpCutC X a`
  have hE_C : E_C.card = iqpCutC X a := by
    let partC (r : Fin p) : Finset V := C.filter fun v ↦ part v = r
    let P_pairs : Finset (Fin p × Fin p) :=
      Finset.univ.biUnion fun r : Fin p ↦
        (Finset.univ.filter fun q : Fin p ↦ r < q).image fun q ↦ (r, q)
    let big : Finset (V × V) := P_pairs.biUnion fun pq ↦ partC pq.1 ×ˢ partC pq.2
    have hbig_inj : Set.InjOn (fun uv : V × V ↦ s(uv.1, uv.2)) (big : Set (V × V)) := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      simp only [Finset.mem_coe, big, P_pairs, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, partC] at h1 h2
      obtain ⟨⟨r₁, q₁⟩, ⟨r₁', q₁', hlt1, hpair1⟩, ⟨_, hr₁⟩, ⟨_, hq₁⟩⟩ := h1
      obtain ⟨⟨r₂, q₂⟩, ⟨r₂', q₂', hlt2, hpair2⟩, ⟨_, hr₂⟩, ⟨_, hq₂⟩⟩ := h2
      rcases Prod.mk.inj hpair1.symm with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hpair2.symm with ⟨rfl, rfl⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso
        dsimp only at hr₁ hq₁ hr₂ hq₂
        have hlt2' : q₁ < r₁ := by rw [← hq₁, hr₂, ← hr₁, hq₂]; exact hlt2
        exact lt_asymm hlt1 hlt2'
    have hbig_img : big.image (fun uv : V × V ↦ s(uv.1, uv.2)) = E_C := by
      ext e
      simp only [Finset.mem_image, big, P_pairs, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_product, partC, E_C, crossingEdges, mem_edgeFinset]
      constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨r, q⟩, ⟨r', q', hlt, hpair⟩, ⟨huC, hur⟩, ⟨hvC, hvq⟩⟩, rfl⟩
        rcases Prod.mk.inj hpair.symm with ⟨rfl, rfl⟩
        have hne_rq : part u ≠ part v := by rw [hur, hvq]; exact ne_of_lt hlt
        have hne_uv : u ≠ v := fun h ↦ hne_rq (congrArg part h)
        refine ⟨⟨hC_clique u huC v hvC hne_uv, u, v, rfl, hne_rq⟩, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · rintro ⟨⟨heG, u, v, rfl, hne⟩, hallC⟩
        have huC : u ∈ C := hallC u (Sym2.mem_mk_left u v)
        have hvC : v ∈ C := hallC v (Sym2.mem_mk_right u v)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, v), ⟨(part u, part v), ⟨part u, part v, hlt, rfl⟩,
            ⟨huC, rfl⟩, ⟨hvC, rfl⟩⟩, rfl⟩
        · exact ⟨(v, u), ⟨(part v, part u), ⟨part v, part u, hgt, rfl⟩,
            ⟨hvC, rfl⟩, ⟨huC, rfl⟩⟩, Sym2.eq_swap⟩
    have hdisj_big : Set.PairwiseDisjoint (P_pairs : Set (Fin p × Fin p))
        (fun pq ↦ partC pq.1 ×ˢ partC pq.2) := by
      rintro ⟨r₁, q₁⟩ _ ⟨r₂, q₂⟩ _ hne
      change Disjoint (partC r₁ ×ˢ partC q₁) (partC r₂ ×ˢ partC q₂)
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_product, partC, Finset.mem_filter] at h1 h2
      exact hne (Prod.ext (h1.1.2.symm.trans h2.1.2) (h1.2.2.symm.trans h2.2.2))
    rw [← hbig_img, Finset.card_image_of_injOn hbig_inj, Finset.card_biUnion hdisj_big]
    unfold iqpCutC
    have hdisj_P : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin p)) : Set (Fin p))
        (fun r : Fin p ↦ (Finset.univ.filter fun q : Fin p ↦ r < q).image fun q ↦ (r, q)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [Finset.sum_biUnion hdisj_P]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_image (fun q₁ _ q₂ _ h ↦ (Prod.mk.inj h).2)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.card_product, hload_C r, hload_C q]
  -- 2. Count `E_XC.card = iqpCutXC X a`
  have hE_XC : E_XC.card = iqpCutXC X a := by
    let pairsXC : Finset (V × V) :=
      X.biUnion fun u ↦ (C.filter fun v ↦ G.Adj u v ∧ part v ≠ part u).image fun v ↦ (u, v)
    have hinj : Set.InjOn (fun uv : V × V ↦ s(uv.1, uv.2)) (pairsXC : Set (V × V)) := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      simp only [Finset.mem_coe, pairsXC, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter] at h1 h2
      obtain ⟨u₁', hu₁'X, v₁', ⟨hv₁'C, _, _⟩, hp1⟩ := h1
      obtain ⟨u₂', hu₂'X, v₂', ⟨hv₂'C, _, _⟩, hp2⟩ := h2
      rcases Prod.mk.inj hp1.symm with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hp2.symm with ⟨rfl, rfl⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact ((Finset.mem_sdiff.mp hv₁'C).2 hu₂'X).elim
    have himg : pairsXC.image (fun uv : V × V ↦ s(uv.1, uv.2)) = E_XC := by
      ext e
      simp only [Finset.mem_image, pairsXC, Finset.mem_biUnion, Finset.mem_filter,
        E_XC, crossingEdges, mem_edgeFinset]
      constructor
      · rintro ⟨⟨u, v⟩, ⟨u', huX, v', ⟨hvC, hadj, hne⟩, hp⟩, rfl⟩
        rcases Prod.mk.inj hp.symm with ⟨rfl, rfl⟩
        exact ⟨⟨hadj, u, v, rfl, hne.symm⟩, ⟨u, huX, Sym2.mem_mk_left u v⟩,
          ⟨v, hvC, Sym2.mem_mk_right u v⟩⟩
      · rintro ⟨⟨heG, a', b', rfl, hne⟩, ⟨u, huX, hu_in⟩, ⟨v, hvC, hv_in⟩⟩
        rcases Sym2.mem_iff.mp hu_in with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hv_in with hvv | hvv
        · exact ((Finset.mem_sdiff.mp hvC).2 (hvv ▸ huX)).elim
        · subst hvv
          exact ⟨(u, v), ⟨u, huX, v, ⟨hvC, heG, hne.symm⟩, rfl⟩, rfl⟩
        · subst hvv
          exact ⟨(u, v), ⟨u, huX, v, ⟨hvC, heG.symm, hne⟩, rfl⟩, Sym2.eq_swap⟩
        · exact ((Finset.mem_sdiff.mp hvC).2 (hvv ▸ huX)).elim
    have hdisj : Set.PairwiseDisjoint (X : Set V)
        (fun u ↦ (C.filter fun v ↦ G.Adj u v ∧ part v ≠ part u).image fun v ↦ (u, v)) := by
      intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      obtain ⟨_, _, hp1⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hp2⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm)
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_biUnion hdisj]
    unfold iqpCutXC
    refine Finset.sum_congr rfl fun u huX ↦ ?_
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ h ↦ (Prod.mk.inj h).2)]
    -- Collapse `∑ r, a.y r u * (...)` to the single term `r = part u`
    rw [Finset.sum_eq_single (part u)]
    · simp only [a, ↓reduceIte, one_mul]
      -- Count `{v ∈ C | G.Adj u v ∧ part v ≠ part u}` by `(q, S)` fiber
      have hfib1 := Finset.card_eq_sum_card_fiberwise
        (f := part) (s := C.filter fun v ↦ G.Adj u v ∧ part v ≠ part u)
        (t := Finset.univ.filter fun q : Fin p ↦ q ≠ part u)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩)
      rw [hfib1]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqne : q ≠ part u := (Finset.mem_filter.mp hq).2
      have hfib2 := Finset.card_eq_sum_card_fiberwise
        (f := fun v : V ↦ X.filter fun x ↦ G.Adj v x)
        (s := (C.filter fun v ↦ G.Adj u v ∧ part v ≠ part u).filter fun v ↦ part v = q)
        (t := X.powerset.filter fun S ↦ u ∈ S)
        (fun v hv ↦ by
          have hv1 := (Finset.mem_filter.mp hv).1
          have hadj := (Finset.mem_filter.mp hv1).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
            Finset.mem_filter.mpr ⟨huX, hadj.symm⟩⟩)
      rw [hfib2]
      refine Finset.sum_congr (by ext S; simp) fun S hS ↦ ?_
      have huS : u ∈ S := by simp only [Finset.mem_filter] at hS; exact hS.2
      congr 1
      ext v
      simp only [mem_cvdTwinClass, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hvC, _, _⟩, hpartv⟩, hN⟩
        exact ⟨⟨hvC, hN⟩, hpartv⟩
      · rintro ⟨⟨hvC, hN⟩, hpartv⟩
        have hadj : G.Adj u v := by
          have : u ∈ X.filter (fun x ↦ G.Adj v x) := hN.symm ▸ huS
          exact (Finset.mem_filter.mp this).2.symm
        exact ⟨⟨⟨hvC, hadj, hpartv.symm ▸ hqne⟩, hpartv⟩, hN⟩
    · intro r _ hne
      simp [a, Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- 3. Count `E_X.card = iqpCutX G X a`
  have hE_X : E_X.card = iqpCutX G X a := by
    unfold iqpCutX
    let EX_all := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ X
    have hE_X_eq : E_X = EX_all.filter fun e ↦ ∃ u v : V, e = s(u, v) ∧ part u ≠ part v := by
      ext e
      simp only [E_X, EX_all, crossingEdges, Finset.mem_filter]
      tauto
    rw [hE_X_eq, Finset.card_filter]
    refine Finset.sum_congr (by ext e; simp [EX_all]) fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      have hcond : (∃ u' v' : V, s(u, v) = s(u', v') ∧ part u' ≠ part v') ↔ part u ≠ part v := by
        constructor
        · rintro ⟨u', v', heq, hne⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        · intro hne; exact ⟨u, v, rfl, hne⟩
      by_cases hne : part u ≠ part v
      · simp only [hcond.mpr hne, ↓reduceIte]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Finset.sum_eq_single (part u)]
          · rw [Finset.sum_eq_single (part v)]
            · have hne' : part v ≠ part u := ne_of_gt hlt
              simp [a, hne']
            · intro q _ hqv
              have hqu : q ≠ part u := fun h ↦ by
                have := (Finset.mem_filter.mp ‹q ∈ _›).2; rw [h] at this; exact lt_irrefl _ this
              simp [a, Ne.symm hqv, Ne.symm hqu]
            · intro hnot
              exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).elim
          · intro r _ hru
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hlt' : r < q := (Finset.mem_filter.mp hq).2
            by_cases hrv : r = part v
            · subst hrv
              have hqu : q ≠ part u := fun h ↦ lt_asymm hlt (h ▸ hlt')
              simp [a, Ne.symm hru, Ne.symm hqu]
            · simp [a, Ne.symm hru, Ne.symm hrv]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single (part v)]
          · rw [Finset.sum_eq_single (part u)]
            · have hne' : part u ≠ part v := ne_of_gt hgt
              simp [a, hne']
            · intro q _ hqu
              have hqv : q ≠ part v := fun h ↦ by
                have := (Finset.mem_filter.mp ‹q ∈ _›).2; rw [h] at this; exact lt_irrefl _ this
              simp [a, Ne.symm hqu, Ne.symm hqv]
            · intro hnot
              exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)).elim
          · intro r _ hrv
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hlt' : r < q := (Finset.mem_filter.mp hq).2
            by_cases hru : r = part u
            · subst hru
              have hqv : q ≠ part v := fun h ↦ lt_asymm hgt (h ▸ hlt')
              simp [a, Ne.symm hrv, Ne.symm hqv]
            · simp [a, Ne.symm hru, Ne.symm hrv]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · simp only [mt hcond.mp hne, ↓reduceIte]
        push Not at hne
        symm
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
        have hlt : r < q := (Finset.mem_filter.mp hq).2
        have hne_rq : r ≠ q := ne_of_lt hlt
        dsimp only [a]
        rw [hne]
        by_cases hrv : part v = r <;> by_cases hqv : part v = q <;> simp_all
  unfold iqpObjective
  rw [hsplit_card, hE_C, hE_XC, hE_X]

/-- **Theorem 7, Claim 3 (IQP to graph solution)**: Every feasible IQP assignment `a` yields a
feasible `T_{h+1}`-Free Edge Deletion set `F` of cardinality equal to `iqpObjective G X a`. -/
theorem theorem7_claim3_iqp_to_solution [Fintype V] {G : SimpleGraph V}
    {X : Finset V} (hX : IsCliqueModulator G X) {h p : ℕ}
    {s : Option (Fin p)} {a : IQPAssignment V p}
    (hfeas : IQPFeasible G X h p s a) :
    ∃ F : Finset (Sym2 V), IsTFreeEdgeDeletionSet G h F ∧ F.card = iqpObjective G X a := by
  classical
  cases p with
  | zero =>
    -- When `p = 0`, feasibility forces `V` to be empty, so `F = ∅` works with objective `0`.
    obtain ⟨_, hx_sum, hy_sum, _, _⟩ := hfeas
    have hempty : ∀ v : V, False := fun v ↦ by
      by_cases hv : v ∈ X
      · have := hy_sum v hv; simp at this
      · let S := X.filter fun x ↦ G.Adj v x
        have hS : S ∈ X.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        have h0 := hx_sum S hS
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
        have hvmem : v ∈ cvdTwinClass G X (Finset.univ \ X) S := by
          simp only [mem_cvdTwinClass, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨hv, rfl⟩
        have hpos := Finset.card_pos.mpr ⟨v, hvmem⟩
        omega
    refine ⟨∅, ⟨by simp, ?_⟩, ?_⟩
    · rw [hasBoundedComponents_iff_card_filter]; intro v; exact (hempty v).elim
    · unfold iqpObjective iqpCutC iqpCutXC iqpCutX
      have hX_empty : X = ∅ := Finset.eq_empty_of_forall_notMem fun v _ ↦ hempty v
      have hE_empty : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦ by
        induction e using Sym2.ind with | _ u _ => exact hempty u
      simp [hX_empty, hE_empty]
  | succ p =>
    obtain ⟨hy_bin, hx_sum, hy_sum, htsize, _⟩ := hfeas
    set C := Finset.univ \ X
    -- For each `u ∈ X`, extract the unique part `r` with `a.y r u = 1`
    have hex_u : ∀ u : V, u ∈ X →
        ∃ r : Fin (p + 1), a.y r u = 1 ∧ ∀ q : Fin (p + 1), q ≠ r → a.y q u = 0 := by
      intro u hu
      have hsum1 := hy_sum u hu
      have hex : ∃ r : Fin (p + 1), a.y r u ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ r : Fin (p + 1), a.y r u = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
        omega
      obtain ⟨r, hrne⟩ := hex
      have hr1 : a.y r u = 1 := (hy_bin r u hu).resolve_left hrne
      refine ⟨r, hr1, fun q hq ↦ ?_⟩
      by_contra hqne
      have hq1 : a.y q u = 1 := (hy_bin q u hu).resolve_left hqne
      have hge2 : 2 ≤ ∑ i : Fin (p + 1), a.y i u := by
        have hsub : ({r, q} : Finset (Fin (p + 1))) ⊆ Finset.univ := Finset.subset_univ _
        calc
          2 = a.y r u + a.y q u := by omega
          _ = ∑ i ∈ ({r, q} : Finset (Fin (p + 1))), a.y i u := by
              rw [Finset.sum_pair hq.symm]
          _ ≤ ∑ i : Fin (p + 1), a.y i u :=
              Finset.sum_le_sum_of_subset hsub
      omega
    -- For each `S ∈ X.powerset`, partition `cvdTwinClass G X C S` according to `a.x · S`
    have hex_S : ∀ S : Finset V, S ∈ X.powerset →
        ∃ f : V → Fin (p + 1), ∀ r : Fin (p + 1),
          ((cvdTwinClass G X C S).filter fun v ↦ f v = r).card = a.x r S := fun S hS ↦
      exists_partition_of_sum_eq p (cvdTwinClass G X C S) (fun r ↦ a.x r S) (hx_sum S hS)
    -- Assemble `part : V → Fin (p + 1)`
    let part : V → Fin (p + 1) := fun v ↦
      if hv : v ∈ X then (hex_u v hv).choose
      else
        let S := X.filter fun x ↦ G.Adj v x
        (hex_S S (Finset.mem_powerset.mpr (Finset.filter_subset _ _))).choose v
    -- Verify `part` induces the exact counts `a.x r S` and `a.y r u` on `X.powerset` and `X`
    have hpart_x : ∀ r : Fin (p + 1), ∀ S ∈ X.powerset,
        ((cvdTwinClass G X C S).filter fun v ↦ part v = r).card = a.x r S := by
      intro r S hS
      have hfilt : ((cvdTwinClass G X C S).filter fun v ↦ part v = r) =
          ((cvdTwinClass G X C S).filter fun v ↦ (hex_S S hS).choose v = r) := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hvP, hpr⟩
          have hvP' := hvP
          rw [mem_cvdTwinClass] at hvP'
          have hvnotX : v ∉ X := (Finset.mem_sdiff.mp hvP'.1).2
          have hS_eq : X.filter (fun x ↦ G.Adj v x) = S := hvP'.2
          have hpartv : part v = (hex_S S hS).choose v := by
            simp only [part, hvnotX, ↓reduceDIte]
            generalize_proofs hpf
            revert hpf
            rw [hS_eq]
            intro _
            rfl
          exact ⟨hvP, hpartv ▸ hpr⟩
        · rintro ⟨hvP, hfr⟩
          have hvP' := hvP
          rw [mem_cvdTwinClass] at hvP'
          have hvnotX : v ∉ X := (Finset.mem_sdiff.mp hvP'.1).2
          have hS_eq : X.filter (fun x ↦ G.Adj v x) = S := hvP'.2
          have hpartv : part v = (hex_S S hS).choose v := by
            simp only [part, hvnotX, ↓reduceDIte]
            generalize_proofs hpf
            revert hpf
            rw [hS_eq]
            intro _
            rfl
          exact ⟨hvP, hpartv.trans hfr⟩
      rw [hfilt]
      exact (hex_S S hS).choose_spec r
    have hpart_y : ∀ r : Fin (p + 1), ∀ u ∈ X, (if part u = r then 1 else 0) = a.y r u := by
      intro r u hu
      have hspec := (hex_u u hu).choose_spec
      have hpartu : part u = (hex_u u hu).choose := by simp [part, hu]
      rw [hpartu]
      by_cases heq : (hex_u u hu).choose = r
      · subst heq; simp [hspec.1]
      · simp [heq, hspec.2 r (Ne.symm heq)]
    -- Show each part has size `iqpPartSize X a r ≤ h`
    have hpart_size : ∀ r : Fin (p + 1), (Finset.univ.filter fun v : V ↦ part v = r).card ≤ h := by
      intro r
      have hunion : (Finset.univ.filter fun v : V ↦ part v = r) =
          (C.filter fun v ↦ part v = r) ∪ (X.filter fun v ↦ part v = r) := by
        ext v; simp only [C, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint (C.filter fun v ↦ part v = r) (X.filter fun v ↦ part v = r) :=
        Finset.disjoint_left.mpr fun v h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      have hC_card : (C.filter fun v ↦ part v = r).card = iqpCliqueLoad X a r := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun v : V ↦ X.filter fun x ↦ G.Adj v x)
          (s := C.filter fun v ↦ part v = r) (t := X.powerset)
          (fun v _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _))
        rw [hfib]
        unfold iqpCliqueLoad
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [← hpart_x r S hS]
        congr 1; ext v; simp only [mem_cvdTwinClass, Finset.mem_filter]; tauto
      have hX_card : (X.filter fun v ↦ part v = r).card = iqpModLoad X a r := by
        rw [Finset.card_filter]
        unfold iqpModLoad
        exact Finset.sum_congr rfl fun u hu ↦ hpart_y r u hu
      rw [hunion, Finset.card_union_of_disjoint hdisj, hC_card, hX_card]
      exact htsize r
    -- Show `crossingEdges G part` has cardinality `iqpObjective G X a`
    refine ⟨crossingEdges G part, isTFreeEdgeDeletionSet_crossingEdges part hpart_size, ?_⟩
    rw [card_crossingEdges_eq_iqpObjective hX part]
    let a' : IQPAssignment V (p + 1) :=
      { x := fun r S ↦ ((cvdTwinClass G X C S).filter fun v ↦ part v = r).card
        y := fun r u ↦ if part u = r then 1 else 0 }
    change iqpObjective G X a' = iqpObjective G X a
    have hload : ∀ r : Fin (p + 1), iqpCliqueLoad X a' r = iqpCliqueLoad X a r := fun r ↦
      Finset.sum_congr rfl fun S hS ↦ hpart_x r S hS
    have hcutC : iqpCutC X a' = iqpCutC X a :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hload r, hload q]
    have hcutXC : iqpCutXC X a' = iqpCutXC X a := by
      unfold iqpCutXC
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [a']
      rw [hpart_y r u hu]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
      exact hpart_x q S (Finset.mem_filter.mp hS).1
    have hcutX : iqpCutX G X a' = iqpCutX G X a := by
      unfold iqpCutX
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hallX := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ u v =>
        have huX : u ∈ X := hallX u (Sym2.mem_mk_left u v)
        have hvX : v ∈ X := hallX v (Sym2.mem_mk_right u v)
        simp only [Sym2.lift_mk]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [a']
        rw [hpart_y r u huX, hpart_y q v hvX, hpart_y q u huX, hpart_y r v hvX]
    unfold iqpObjective
    rw [hcutC, hcutXC, hcutX]

/-- **Theorem 7, Claim 3 (partition to IQP)**: Any balanced partition `part : V → Fin p` induces a
feasible IQP assignment `a` whose objective equals `(crossingEdges G part).card`. -/
theorem theorem7_claim3_partition_to_iqp [Fintype V] {G : SimpleGraph V}
    {X : Finset V} (hX : IsCliqueModulator G X) {h p : ℕ}
    {s : Option (Fin p)} (part : V → Fin p)
    (hub : ∀ r : Fin p, (Finset.univ.filter fun v : V ↦ part v = r).card ≤ h)
    (hlb : ∀ r : Fin p, s ≠ some r →
      (h + 1) / 2 ≤ (Finset.univ.filter fun v : V ↦ part v = r).card) :
    ∃ a : IQPAssignment V p,
      IQPFeasible G X h p s a ∧ iqpObjective G X a = (crossingEdges G part).card := by
  classical
  set C := Finset.univ \ X
  let a : IQPAssignment V p :=
    { x := fun r S ↦ ((cvdTwinClass G X C S).filter fun v ↦ part v = r).card
      y := fun r u ↦ if part u = r then 1 else 0 }
  have hpart_size : ∀ r : Fin p,
      iqpPartSize X a r = (Finset.univ.filter fun v : V ↦ part v = r).card := by
    intro r
    have hunion : (Finset.univ.filter fun v : V ↦ part v = r) =
        (C.filter fun v ↦ part v = r) ∪ (X.filter fun v ↦ part v = r) := by
      ext v; simp only [C, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (C.filter fun v ↦ part v = r) (X.filter fun v ↦ part v = r) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hC_card : (C.filter fun v ↦ part v = r).card = iqpCliqueLoad X a r := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun v : V ↦ X.filter fun x ↦ G.Adj v x)
        (s := C.filter fun v ↦ part v = r) (t := X.powerset)
        (fun v _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _))
      rw [hfib]
      unfold iqpCliqueLoad
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [a]
      congr 1; ext v; simp only [mem_cvdTwinClass, Finset.mem_filter]; tauto
    have hX_card : (X.filter fun v ↦ part v = r).card = iqpModLoad X a r := by
      rw [Finset.card_filter]; rfl
    unfold iqpPartSize
    rw [hunion, Finset.card_union_of_disjoint hdisj, hC_card, hX_card]
  refine ⟨a, ⟨?_, ?_, ?_, ?_, ?_⟩, (card_crossingEdges_eq_iqpObjective hX part).symm⟩
  · intro r u _
    by_cases hpr : part u = r <;> simp [a, hpr]
  · intro S _
    have := Finset.card_eq_sum_card_fiberwise (f := part)
      (s := cvdTwinClass G X C S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    exact this.symm
  · intro u _
    simp only [a]
    rw [Finset.sum_eq_single (part u)]
    · simp
    · intro r _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro r; rw [hpart_size r]; exact hub r
  · intro r hne; rw [hpart_size r]; exact hlb r hne

/-- **Theorem 7 (`thm:vdclique_iqp`), full IQP equivalence**: For any reduced instance `(G, k, h)`
on a nonempty finite graph with clique modulator `X` (`1 ≤ h` and every twin class `P_S` of size
`≤ |X| * (h - 1) + h`), `HasTFreeEdgeDeletion G k h` holds if and only if there exists a guess
`(p, s)` with `1 ≤ p ≤ iqpPartBound |X|` and a feasible IQP assignment `a` with objective at
most `k`. -/
theorem theorem7_iqp_characterization [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {X : Finset V} (hX : IsCliqueModulator G X) {k h : ℕ} (hh : 1 ≤ h)
    (hred : ∀ S ∈ X.powerset,
      (cvdTwinClass G X (Finset.univ \ X) S).card ≤ X.card * (h - 1) + h) :
    HasTFreeEdgeDeletion G k h ↔
      ∃ p : ℕ, 1 ≤ p ∧ p ≤ iqpPartBound X.card ∧
        ∃ s : Option (Fin p), ∃ a : IQPAssignment V p,
          IQPFeasible G X h p s a ∧ iqpObjective G X a ≤ k := by
  constructor
  · intro hYes
    have hV := (theorem7_reduced_vertex_bound hred).2
    obtain ⟨p, part, hp_pos, hsize, ⟨s, hs⟩, hopt⟩ := theorem7_claim1_balanced_partition G hh
    have hp_le : p ≤ iqpPartBound X.card :=
      theorem7_claim2_part_count_bound hh hV part ⟨s, hs⟩
    obtain ⟨a, hfeas, hobj⟩ :=
      theorem7_claim3_partition_to_iqp hX part (fun r ↦ (hsize r).2) hs
    have hcard_le : (crossingEdges G part).card ≤ k := by
      rw [hopt.card_eq]
      exact Nat.sInf_le hYes
    exact ⟨p, hp_pos, hp_le, s, a, hfeas, hobj ▸ hcard_le⟩
  · rintro ⟨p, _, _, s, a, hfeas, hobj_le⟩
    obtain ⟨F, hFfeas, hFcard⟩ := theorem7_claim3_iqp_to_solution hX hfeas
    exact ⟨F, hFfeas, hFcard ▸ hobj_le⟩

/-- **Theorem 7, IQP variable-count bound**: For `p ≤ f(ℓ)`, the number of variables
`N_var = p * 2^ℓ + p * ℓ` is bounded by `f(ℓ) * (2^ℓ + ℓ)`. -/
theorem theorem7_iqp_numVars_le {p ℓ : ℕ} (hp : p ≤ iqpPartBound ℓ) :
    iqpNumVars p ℓ ≤ iqpPartBound ℓ * (2 ^ ℓ + ℓ) := by
  unfold iqpNumVars
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ hp)

/-- **Theorem 7, IQP guess-count bound**: The total number of `(p, s)` guesses with
`1 ≤ p ≤ f(ℓ)` and `s ∈ {0, 1, ..., p}` satisfies `∑_{p=1}^{f(ℓ)} (p + 1) ≤ (f(ℓ) + 1)^2`. -/
theorem theorem7_iqp_guess_count_le (ℓ : ℕ) :
    ∑ p ∈ Finset.Icc 1 (iqpPartBound ℓ), (p + 1) ≤ (iqpPartBound ℓ + 1) ^ 2 := by
  calc
    ∑ p ∈ Finset.Icc 1 (iqpPartBound ℓ), (p + 1)
      ≤ ∑ _p ∈ Finset.Icc 1 (iqpPartBound ℓ), (iqpPartBound ℓ + 1) :=
        Finset.sum_le_sum fun p hp ↦ by
          have := (Finset.mem_Icc.mp hp).2
          omega
    _ = iqpPartBound ℓ * (iqpPartBound ℓ + 1) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        simp
    _ ≤ (iqpPartBound ℓ + 1) * (iqpPartBound ℓ + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (iqpPartBound ℓ + 1) ^ 2 := by rw [sq]

end IQPFormulation

end Papers.arxiv_2602_00644
