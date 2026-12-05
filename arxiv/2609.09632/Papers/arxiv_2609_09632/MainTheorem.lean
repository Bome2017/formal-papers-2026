module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_09632.DisconnectedGraphs
public import Papers.arxiv_2609_09632.EmbeddedPrimes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Stabilization Index Theorem, Non-Vacuity Witnesses, and Line-538 Counterexample

This module completes the formalization of Hien–Vu (`arXiv:2609.09632`) unconditionally under
standard Lean axioms:

1. **Main Theorem (`thm_main`)**:
   For every finite connected simple graph `G` over a field `k`,
   `vStabIndex (G.edgeIdeal k) = sInf {n | ∃ U Vset, IsAdmissiblePair G U Vset ∧
     lambdaInvariant G U Vset = n}`.
2. **Concrete Connected & Disconnected Witnesses**:
   Verifies `thm_main` on `K_3` (`completeThree_vStabIndex_eq_one`, `vstab = 1`) and on the
   bipartite path `P_6` (`pathSix_vStabIndex_eq_two`, `vstab = 2`), verifies `thm_discon` on
   `P_6 ⊔ P_6` (`disjointTwoPathSix_vStabIndex_eq_three`, `c = 2`, `vstab = 3`), and establishes
   joint non-vacuity of `IsAdmissiblePair` (`U.Nonempty ∧ Vset.Nonempty`) and `lem_construct_U_V`
   on a connected `Fin 6` graph.
3. **Line-538 Proof-Step Counterexample (`line538_proof_step_counterexample`)**:
   Refutes the intermediate claim `c ∉ C → c ∉ N_G(supp f)` in `stablizationVNumber.tex:538`
   using the explicit `Fin 6` graph with edges `{0,1}, {1,2}, {0,2}, {2,3}, {3,4}, {3,5}`,
   admissible pair `({0, 1, 2}, {4})`, witness monomial `X 0 * X 1 * X 2 * X 3 * X 4`,
   colon prime cover `{0, 1, 2, 3}`, and vertex `5`.

## Main declarations

- `Papers.arxiv_2609_09632.thm_main`
- `Papers.arxiv_2609_09632.completeThree_vStabIndex_eq_one`
- `Papers.arxiv_2609_09632.pathSixGraph`,
  `Papers.arxiv_2609_09632.pathSix_vStabIndex_eq_two`
- `Papers.arxiv_2609_09632.disjointTwoPathSix`,
  `Papers.arxiv_2609_09632.disjointTwoPathSix_vStabIndex_eq_three`
- `Papers.arxiv_2609_09632.line538CounterexampleGraph`
- `Papers.arxiv_2609_09632.line538Counterexample_colon`
- `Papers.arxiv_2609_09632.line538Counterexample_embedded`
- `Papers.arxiv_2609_09632.line538_proof_step_counterexample`

## Source correspondence

- `stablizationVNumber.tex` (Section 1, Theorem `thm_main`
  lines 329–334; Section 3, Lemma `lem_admissible` proof step line 538).

## Formalization notes

- `stablizationVNumber.tex` line 538 claims that in the proof of `lem_admissible`, `c ∉ C` implies
  `c ∉ N_G(supp f)`. Because `supp f` contains bridge vertices `c(v) ∈ C` that may have neighbors
  outside `C`, this intermediate assertion is false (`line538_proof_step_counterexample`). The
  lemma `lem_admissible` itself holds unconditionally (proved in `EmbeddedPrimes.lean` via Tutte
  obstruction counting).
-/

public section

namespace Papers.arxiv_2609_09632

open MvPolynomial SimpleGraph

/-! ### 1. Main Theorem (`thm_main`) -/

section MainTheorem

private lemma edgeIdeal_eq_bot_of_subsingleton' {V R : Type*} [CommSemiring R] [Subsingleton V]
    (G : SimpleGraph V) : G.edgeIdeal R = ⊥ := by
  have hbot : G = ⊥ := by
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    exact G.ne_of_adj hadj (Subsingleton.elim u v)
  rw [hbot, SimpleGraph.edgeIdeal_bot]

/-- **Main theorem (`thm_main`)**: for every finite connected simple graph `G` over a field `k`,
the `v`-stabilization index `vStabIndex (G.edgeIdeal k)` equals the minimum of
`lambdaInvariant G U Vset` over all admissible pairs `(U, Vset)` of `G`. -/
theorem thm_main {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) :
    vStabIndex (G.edgeIdeal k) =
      sInf {n : ℕ | ∃ U Vset : Set V, IsAdmissiblePair G U Vset ∧
        lambdaInvariant G U Vset = n} := by
  let S : Set ℕ :=
    {n : ℕ | ∃ U Vset : Set V, IsAdmissiblePair G U Vset ∧ lambdaInvariant G U Vset = n}
  obtain ⟨X, _, hX_ind, hX_conn, hX_cov⟩ := exists_kappa_witness hconn
  have hS_ne : S.Nonempty :=
    ⟨X.ncard, ∅, X, isAdmissiblePair_empty_left hX_ind hX_conn hX_cov,
      lambdaInvariant_empty_left G X⟩
  refine le_antisymm (le_csInf hS_ne fun n ⟨U, Vset, hadm, hn⟩ ↦ ?_) ?_
  · rw [← hn]
    exact lem_admissible hconn hadm
  · by_cases hnt : Nontrivial V
    · let T : Set ℕ := {m : ℕ | 1 ≤ m ∧ vNumber ((G.edgeIdeal k) ^ m) = 2 * m - 1}
      have hT_ne : T.Nonempty :=
        ⟨kappaInvariant G, (kappaInvariant_spec hconn).1, vNumber_le_two_mul_kappa_sub_one hconn⟩
      have hstab_eq : vStabIndex (G.edgeIdeal k) = sInf T := lem_index_0 hconn
      obtain ⟨ht1, hvt⟩ :
          1 ≤ vStabIndex (G.edgeIdeal k) ∧
            vNumber ((G.edgeIdeal k) ^ (vStabIndex (G.edgeIdeal k))) =
              2 * vStabIndex (G.edgeIdeal k) - 1 := by
        rw [hstab_eq]
        exact Nat.sInf_mem hT_ne
      set t := vStabIndex (G.edgeIdeal k)
      have hpow_ne : (G.edgeIdeal k) ^ t ≠ ⊤ := by
        intro htop
        have hle : (G.edgeIdeal k) ^ t ≤ coordVarIdeal k (Set.univ : Set V) :=
          (Ideal.pow_le_self (by omega : t ≠ 0)).trans
            (edgeIdeal_le_coordVarIdeal_iff.mpr fun _ _ _ ↦ Or.inl trivial)
        rw [htop, top_le_iff] at hle
        exact (isPrime_coordVarIdeal k (Set.univ : Set V)).ne_top hle
      obtain ⟨C, a, -, ha_col, ha_deg⟩ :=
        exists_monomial_witness_vNumber ((isMonomialIdeal_edgeIdeal G).pow t) hpow_ne
      rw [hvt] at ha_deg
      obtain ⟨U, Vset, hadm, -, hlam, -⟩ := construct_U_V_of_colon_eq hconn ha_deg ha_col
      exact (Nat.sInf_le (s := S) ⟨U, Vset, hadm, rfl⟩).trans hlam
    · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
      have hstab1 : vStabIndex (G.edgeIdeal k) = 1 := by
        rw [edgeIdeal_eq_bot_of_subsingleton', vStabIndex_bot]
      have hX_le : X.ncard ≤ 1 := by
        have : Unique V := ⟨⟨hconn.nonempty.some⟩, fun y ↦ Subsingleton.elim y _⟩
        exact (Set.ncard_le_ncard (Set.subset_univ X)).trans
          (by rw [Set.ncard_univ, Nat.card_unique])
      exact (Nat.sInf_le (s := S)
        ⟨∅, X, isAdmissiblePair_empty_left hX_ind hX_conn hX_cov,
          lambdaInvariant_empty_left G X⟩).trans (hstab1 ▸ hX_le)

end MainTheorem

/-! ### 2. `K_3` Sanity Check and Line-538 Counterexample -/

section CounterexampleAndWitnesses

/-- Concrete check of `thm_main` on `K_3` (`⊤ : SimpleGraph (Fin 3)`): `vstab(I(K_3)) = 1`. -/
theorem completeThree_vStabIndex_eq_one {k : Type*} [Field k] :
    vStabIndex ((⊤ : SimpleGraph (Fin 3)).edgeIdeal k) = 1 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable huv
  rw [thm_main hconn]
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ?_ ?_)
  · refine ⟨∅, {(0 : Fin 3)}, ?_, ?_⟩
    · refine isAdmissiblePair_iff.mpr ⟨Or.inl rfl, by simp, by simp, ?_, ?_⟩
      · rw [Set.empty_union]
        refine ⟨fun x y ↦ ?_⟩
        rw [Subtype.ext (x.2.trans y.2.symm)]
      · rw [closedNbhd_empty, Set.empty_union]
        intro u v huv
        by_cases hu : u = 0
        · right; exact mem_openNbhd_iff.mpr ⟨0, rfl, hu ▸ huv⟩
        · by_cases hv : v = 0
          · left; exact mem_openNbhd_iff.mpr ⟨0, rfl, hv ▸ huv.symm⟩
          · left; exact mem_openNbhd_iff.mpr ⟨0, rfl, Ne.symm hu⟩
    · simp [lambdaInvariant_empty_left]
  · refine ⟨1, ∅, {(0 : Fin 3)}, ?_, ?_⟩
    · refine isAdmissiblePair_iff.mpr ⟨Or.inl rfl, by simp, by simp, ?_, ?_⟩
      · rw [Set.empty_union]
        refine ⟨fun x y ↦ ?_⟩
        rw [Subtype.ext (x.2.trans y.2.symm)]
      · rw [closedNbhd_empty, Set.empty_union]
        intro u v huv
        by_cases hu : u = 0
        · right; exact mem_openNbhd_iff.mpr ⟨0, rfl, hu ▸ huv⟩
        · by_cases hv : v = 0
          · left; exact mem_openNbhd_iff.mpr ⟨0, rfl, hv ▸ huv.symm⟩
          · left; exact mem_openNbhd_iff.mpr ⟨0, rfl, Ne.symm hu⟩
    · simp [lambdaInvariant_empty_left]
  · rintro n ⟨U, Vset, hadm, rfl⟩
    have hconn2 := (isAdmissiblePair_iff.mp hadm).2.2.2.1
    obtain ⟨⟨w, hw⟩⟩ := hconn2.nonempty
    rcases hw with hwU | hwV
    · have : Nonempty (↥U) := ⟨⟨w, hwU⟩⟩
      have : Nonempty ((⊤ : SimpleGraph (Fin 3)).induce U).ConnectedComponent :=
        ⟨((⊤ : SimpleGraph (Fin 3)).induce U).connectedComponentMk ⟨w, hwU⟩⟩
      have hpos : 1 ≤ componentCount ((⊤ : SimpleGraph (Fin 3)).induce U) := by
        rw [componentCount_def]
        exact Nat.succ_le_iff.mpr (Nat.card_pos_iff.mpr ⟨inferInstance, inferInstance⟩)
      rw [lambdaInvariant_def]
      omega
    · have hpos : 1 ≤ Vset.ncard := Set.Nonempty.ncard_pos (Set.toFinite Vset) ⟨w, hwV⟩
      rw [lambdaInvariant_def]
      omega

private def line538EdgeBool (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 0 && v == 2) ||
    (u == 2 && v == 3) || (u == 3 && v == 4) || (u == 3 && v == 5)

/-- Explicit `Fin 6` graph with edges `{0,1}`, `{1,2}`, `{0,2}`, `{2,3}`, `{3,4}`, `{3,5}`,
witnessing the failure of the intermediate step `c ∉ C → c ∉ N_G(supp f)` at
`stablizationVNumber.tex:538`. -/
def line538CounterexampleGraph : SimpleGraph (Fin 6) where
  Adj u v := (line538EdgeBool u v || line538EdgeBool v u) = true
  symm := ⟨fun _ _ h ↦ by simpa [Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [line538EdgeBool] at h⟩

private lemma line538_adj_iff_bool {u v : Fin 6} :
    line538CounterexampleGraph.Adj u v ↔
      (line538EdgeBool u v || line538EdgeBool v u) = true := (Iff.rfl)

/-- Adjacency characterization for `line538CounterexampleGraph`. -/
lemma line538CounterexampleGraph_adj {u v : Fin 6} :
    line538CounterexampleGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) := by
  rw [line538_adj_iff_bool]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle subset `U = {0, 1, 2}` in `line538CounterexampleGraph`. -/
def line538CounterexampleU : Set (Fin 6) := {0, 1, 2}

/-- Definitional unfolding of `line538CounterexampleU`. -/
lemma line538CounterexampleU_def : line538CounterexampleU = ({0, 1, 2} : Set (Fin 6)) := (rfl)

/-- The singleton independent set `Vset = {4}` in `line538CounterexampleGraph`. -/
def line538CounterexampleV : Set (Fin 6) := {4}

/-- Definitional unfolding of `line538CounterexampleV`. -/
lemma line538CounterexampleV_def : line538CounterexampleV = ({4} : Set (Fin 6)) := (rfl)

/-- The vertex cover `C = {0, 1, 2, 3}` in `line538CounterexampleGraph`. -/
def line538CounterexampleCover : Set (Fin 6) := {0, 1, 2, 3}

/-- Definitional unfolding of `line538CounterexampleCover`. -/
lemma line538CounterexampleCover_def :
    line538CounterexampleCover = ({0, 1, 2, 3} : Set (Fin 6)) := (rfl)

/-- The exponent vector of `f = X 0 * X 1 * X 2 * X 3 * X 4` on `Fin 6`. -/
noncomputable def line538CounterexampleExp : Fin 6 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 +
    Finsupp.single 3 1 + Finsupp.single 4 1

/-- Definitional unfolding of `line538CounterexampleExp`. -/
lemma line538CounterexampleExp_def :
    line538CounterexampleExp =
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 +
        Finsupp.single 3 1 + Finsupp.single 4 1 := (rfl)

/-- Evaluation of `line538CounterexampleExp` at each vertex of `Fin 6`. -/
lemma line538CounterexampleExp_apply (i : Fin 6) :
    line538CounterexampleExp i = if i = 5 then 0 else 1 := by
  rw [line538CounterexampleExp_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  fin_cases i <;> decide

/-- `line538CounterexampleGraph` is connected. -/
theorem line538CounterexampleGraph_connected : line538CounterexampleGraph.Connected := by
  have h02 : line538CounterexampleGraph.Adj 0 2 := by rw [line538_adj_iff_bool]; decide
  have h12 : line538CounterexampleGraph.Adj 1 2 := by rw [line538_adj_iff_bool]; decide
  have h23 : line538CounterexampleGraph.Adj 2 3 := by rw [line538_adj_iff_bool]; decide
  have h43 : line538CounterexampleGraph.Adj 4 3 := by rw [line538_adj_iff_bool]; decide
  have h53 : line538CounterexampleGraph.Adj 5 3 := by rw [line538_adj_iff_bool]; decide
  have hreach3 : ∀ u : Fin 6, line538CounterexampleGraph.Reachable u 3 := fun u ↦ by
    fin_cases u
    · exact h02.reachable.trans h23.reachable
    · exact h12.reachable.trans h23.reachable
    · exact h23.reachable
    · exact Reachable.refl _
    · exact h43.reachable
    · exact h53.reachable
  exact ⟨fun u v ↦ (hreach3 u).trans (hreach3 v).symm⟩

/-- The neighborhood identity `C = N_G[U] ∪ N_G(Vset)` for `line538CounterexampleGraph`. -/
theorem line538Counterexample_cover_eq :
    line538CounterexampleCover =
      closedNbhd line538CounterexampleGraph line538CounterexampleU ∪
        openNbhd line538CounterexampleGraph line538CounterexampleV := by
  ext w
  simp only [line538CounterexampleCover_def, line538CounterexampleU_def,
    line538CounterexampleV_def, Set.mem_union, mem_closedNbhd_iff, mem_openNbhd_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, line538_adj_iff_bool]
  fin_cases w <;> decide

/-- `({0, 1, 2}, {4})` is an admissible pair in `line538CounterexampleGraph` with both sides
nonempty. -/
theorem line538Counterexample_admissible :
    line538CounterexampleU.Nonempty ∧
      line538CounterexampleV.Nonempty ∧
      IsAdmissiblePair line538CounterexampleGraph
        line538CounterexampleU line538CounterexampleV := by
  refine ⟨⟨0, by simp [line538CounterexampleU_def]⟩, ⟨4, by simp [line538CounterexampleV_def]⟩,
    isAdmissiblePair_iff.mpr ⟨Or.inr ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine isStronglyNonBipartite_iff.mpr fun C ⟨col, hcol⟩ ↦ ?_
    obtain ⟨⟨u, hu⟩, hmem⟩ := C.nonempty_supp
    have h01 : line538CounterexampleGraph.Adj 0 1 := by rw [line538_adj_iff_bool]; decide
    have h12 : line538CounterexampleGraph.Adj 1 2 := by rw [line538_adj_iff_bool]; decide
    have h02 : line538CounterexampleGraph.Adj 0 2 := by rw [line538_adj_iff_bool]; decide
    let p0 : ↥line538CounterexampleU := ⟨0, by simp [line538CounterexampleU_def]⟩
    let p1 : ↥line538CounterexampleU := ⟨1, by simp [line538CounterexampleU_def]⟩
    let p2 : ↥line538CounterexampleU := ⟨2, by simp [line538CounterexampleU_def]⟩
    have hreachU : ∀ x : ↥line538CounterexampleU,
        (line538CounterexampleGraph.induce line538CounterexampleU).Reachable ⟨u, hu⟩ x := by
      intro ⟨x, hx⟩
      have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [line538CounterexampleU_def] using hu
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [line538CounterexampleU_def] using hx
      rcases hu' with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable h01
      · exact Adj.reachable h02
      · exact Adj.reachable h01.symm
      · exact Reachable.refl _
      · exact Adj.reachable h12
      · exact Adj.reachable h02.symm
      · exact Adj.reachable h12.symm
      · exact Reachable.refl _
    have hc : ∀ x : ↥line538CounterexampleU, x ∈ C.supp := fun x ↦
      (C.mem_supp_iff x).mpr
        ((ConnectedComponent.sound (hreachU x).symm).trans ((C.mem_supp_iff ⟨u, hu⟩).mp hmem))
    have hne01 := hcol (show C.toSimpleGraph.Adj ⟨p0, hc p0⟩ ⟨p1, hc p1⟩ from h01)
    have hne12 := hcol (show C.toSimpleGraph.Adj ⟨p1, hc p1⟩ ⟨p2, hc p2⟩ from h12)
    have hne02 := hcol (show C.toSimpleGraph.Adj ⟨p0, hc p0⟩ ⟨p2, hc p2⟩ from h02)
    have hv0 : (col ⟨p0, hc p0⟩).1 < 2 := (col ⟨p0, hc p0⟩).2
    have hv1 : (col ⟨p1, hc p1⟩).1 < 2 := (col ⟨p1, hc p1⟩).2
    have hv2 : (col ⟨p2, hc p2⟩).1 < 2 := (col ⟨p2, hc p2⟩).2
    have hc01 : (col ⟨p0, hc p0⟩).1 ≠ (col ⟨p1, hc p1⟩).1 := fun h ↦ hne01 (Fin.ext h)
    have hc12 : (col ⟨p1, hc p1⟩).1 ≠ (col ⟨p2, hc p2⟩).1 := fun h ↦ hne12 (Fin.ext h)
    have hc02 : (col ⟨p0, hc p0⟩).1 ≠ (col ⟨p2, hc p2⟩).1 := fun h ↦ hne02 (Fin.ext h)
    omega
  · simp [line538CounterexampleV_def]
  · rw [Set.disjoint_left]
    intro v hvU hvV
    have hv4 : v = 4 := by simpa [line538CounterexampleV_def] using hvV
    subst hv4
    obtain ⟨u, huU, hadj⟩ := mem_openNbhd_iff.mp hvU
    simp only [line538CounterexampleU_def, Set.mem_insert_iff, Set.mem_singleton_iff] at huU
    rw [line538_adj_iff_bool] at hadj
    rcases huU with rfl | rfl | rfl <;> revert hadj <;> decide
  · let H2 := (line538CounterexampleGraph.graphPower 2).induce
      (line538CounterexampleU ∪ line538CounterexampleV)
    have h02 : line538CounterexampleGraph.Adj 0 2 := by rw [line538_adj_iff_bool]; decide
    have h12 : line538CounterexampleGraph.Adj 1 2 := by rw [line538_adj_iff_bool]; decide
    have h23 : line538CounterexampleGraph.Adj 2 3 := by rw [line538_adj_iff_bool]; decide
    have h34 : line538CounterexampleGraph.Adj 3 4 := by rw [line538_adj_iff_bool]; decide
    let p2 : ↥(line538CounterexampleU ∪ line538CounterexampleV) :=
      ⟨2, Or.inl (by simp [line538CounterexampleU_def])⟩
    have hreach2 : ∀ x : ↥(line538CounterexampleU ∪ line538CounterexampleV),
        H2.Reachable x p2 := by
      rintro ⟨x, hx⟩
      rcases hx with hxU | hxV
      · have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by
          simpa [line538CounterexampleU_def] using hxU
        rcases hx' with rfl | rfl | rfl
        · exact Adj.reachable (graphPower_adj.mpr
            ⟨by simp [p2], (Walk.cons h02 .nil).edist_le.trans (by simp)⟩)
        · exact Adj.reachable (graphPower_adj.mpr
            ⟨by simp [p2], (Walk.cons h12 .nil).edist_le.trans (by simp)⟩)
        · exact Reachable.refl _
      · have hx4 : x = 4 := by simpa [line538CounterexampleV_def] using hxV
        subst hx4
        exact Adj.reachable (graphPower_adj.mpr
          ⟨by simp [p2], (Walk.cons h34.symm (Walk.cons h23.symm .nil)).edist_le⟩)
    have : Nonempty ↥(line538CounterexampleU ∪ line538CounterexampleV) := ⟨p2⟩
    exact ⟨fun x y ↦ (hreach2 x).trans (hreach2 y).symm⟩
  · rw [← line538Counterexample_cover_eq]
    intro u v huv
    rw [line538_adj_iff_bool] at huv
    simp only [line538CounterexampleCover_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- `lambdaInvariant line538CounterexampleGraph {0, 1, 2} {4} = 3`. -/
theorem line538Counterexample_lambda :
    lambdaInvariant line538CounterexampleGraph
      line538CounterexampleU line538CounterexampleV = 3 := by
  classical
  have h01 : line538CounterexampleGraph.Adj 0 1 := by rw [line538_adj_iff_bool]; decide
  have h12 : line538CounterexampleGraph.Adj 1 2 := by rw [line538_adj_iff_bool]; decide
  have h02 : line538CounterexampleGraph.Adj 0 2 := by rw [line538_adj_iff_bool]; decide
  let GU := line538CounterexampleGraph.induce line538CounterexampleU
  have hGU_conn : GU.Connected := by
    have hreach0 : ∀ x : ↥line538CounterexampleU,
        GU.Reachable ⟨0, by simp [line538CounterexampleU_def]⟩ x := by
      rintro ⟨x, hx⟩
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [line538CounterexampleU_def] using hx
      rcases hx' with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable h01
      · exact Adj.reachable h02
    have : Nonempty ↥line538CounterexampleU :=
      ⟨⟨0, by simp [line538CounterexampleU_def]⟩⟩
    exact ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y)⟩
  have hcard_U : Fintype.card ↥line538CounterexampleU = 3 := by
    have hset : line538CounterexampleU = (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext x; simp [line538CounterexampleU_def]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]
    decide
  have hcomp1 : componentCount GU = 1 := by
    have : Unique GU.ConnectedComponent := by
      have hne : Nonempty GU.ConnectedComponent :=
        ⟨GU.connectedComponentMk ⟨0, by simp [line538CounterexampleU_def]⟩⟩
      exact ⟨⟨hne.some⟩,
        fun C ↦ hGU_conn.preconnected.subsingleton_connectedComponent.elim C _⟩
    rw [componentCount_def, Nat.card_unique]
  have hmu_eq : muStar GU = 1 := by
    have hmu_conn_eq : ∀ (C : GU.ConnectedComponent) [Fintype C],
        muStarConnected C.toSimpleGraph = 1 := by
      intro C _
      have hC_all : ∀ x : ↥line538CounterexampleU, x ∈ C.supp := fun x ↦ by
        rw [ConnectedComponent.mem_supp_iff]
        exact hGU_conn.preconnected.subsingleton_connectedComponent.elim _ _
      have heq_univ : C.supp = Set.univ := Set.eq_univ_of_forall hC_all
      have hcard_C : Fintype.card C = 3 := by
        rw [← Nat.card_eq_fintype_card]
        change Nat.card ↥C.supp = 3
        rw [Nat.card_coe_set_eq, heq_univ, Set.ncard_univ, Nat.card_eq_fintype_card, hcard_U]
      have hC_fc : C.toSimpleGraph.IsFactorCritical := by
        intro v
        let p0 : C := ⟨⟨0, by simp [line538CounterexampleU_def]⟩, hC_all _⟩
        let p1 : C := ⟨⟨1, by simp [line538CounterexampleU_def]⟩, hC_all _⟩
        let p2 : C := ⟨⟨2, by simp [line538CounterexampleU_def]⟩, hC_all _⟩
        have htri : ∀ x : C, x = p0 ∨ x = p1 ∨ x = p2 := fun ⟨⟨x, hx⟩, _⟩ ↦ by
          have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [line538CounterexampleU_def] using hx
          rcases hx' with rfl | rfl | rfl <;> [left; (right; left); (right; right)] <;> rfl
        rcases htri v with rfl | rfl | rfl
        · have hadj12 : (C.toSimpleGraph.induce ({p0}ᶜ : Set C)).Adj
              ⟨p1, by simp [p0, p1]⟩ ⟨p2, by simp [p0, p2]⟩ := h12
          refine ⟨(C.toSimpleGraph.induce ({p0}ᶜ : Set C)).subgraphOfAdj hadj12, ?_⟩
          rw [Subgraph.isPerfectMatching_iff]
          rintro ⟨x, hx⟩
          rcases htri x with rfl | rfl | rfl
          · exact (hx rfl).elim
          · refine ⟨⟨p2, by simp [p0, p2]⟩, ?_, fun ⟨z, hz⟩ hxz ↦ ?_⟩
            · dsimp only; rw [SimpleGraph.subgraphOfAdj_adj]
            · dsimp only at hxz
              rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at hxz
              rcases hxz with ⟨_, hEq⟩ | ⟨_, h21⟩
              · exact hEq.symm
              · simp [p1, p2] at h21
          · refine ⟨⟨p1, by simp [p0, p1]⟩, ?_, fun ⟨z, hz⟩ hxz ↦ ?_⟩
            · dsimp only; rw [SimpleGraph.subgraphOfAdj_adj]; exact Sym2.eq_swap
            · dsimp only at hxz
              rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at hxz
              rcases hxz with ⟨h12', _⟩ | ⟨hEq, _⟩
              · simp [p1, p2] at h12'
              · exact hEq.symm
        · have hadj02 : (C.toSimpleGraph.induce ({p1}ᶜ : Set C)).Adj
              ⟨p0, by simp [p0, p1]⟩ ⟨p2, by simp [p1, p2]⟩ := h02
          refine ⟨(C.toSimpleGraph.induce ({p1}ᶜ : Set C)).subgraphOfAdj hadj02, ?_⟩
          rw [Subgraph.isPerfectMatching_iff]
          rintro ⟨x, hx⟩
          rcases htri x with rfl | rfl | rfl
          · refine ⟨⟨p2, by simp [p1, p2]⟩, ?_, fun ⟨z, hz⟩ hxz ↦ ?_⟩
            · dsimp only; rw [SimpleGraph.subgraphOfAdj_adj]
            · dsimp only at hxz
              rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at hxz
              rcases hxz with ⟨_, hEq⟩ | ⟨_, h20⟩
              · exact hEq.symm
              · simp [p0, p2] at h20
          · exact (hx rfl).elim
          · refine ⟨⟨p0, by simp [p0, p1]⟩, ?_, fun ⟨z, hz⟩ hxz ↦ ?_⟩
            · dsimp only; rw [SimpleGraph.subgraphOfAdj_adj]; exact Sym2.eq_swap
            · dsimp only at hxz
              rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at hxz
              rcases hxz with ⟨h02', _⟩ | ⟨hEq, _⟩
              · simp [p0, p2] at h02'
              · exact hEq.symm
        · have hadj01 : (C.toSimpleGraph.induce ({p2}ᶜ : Set C)).Adj
              ⟨p0, by simp [p0, p2]⟩ ⟨p1, by simp [p1, p2]⟩ := h01
          refine ⟨(C.toSimpleGraph.induce ({p2}ᶜ : Set C)).subgraphOfAdj hadj01, ?_⟩
          rw [Subgraph.isPerfectMatching_iff]
          rintro ⟨x, hx⟩
          rcases htri x with rfl | rfl | rfl
          · refine ⟨⟨p1, by simp [p1, p2]⟩, ?_, fun ⟨z, hz⟩ hxz ↦ ?_⟩
            · dsimp only; rw [SimpleGraph.subgraphOfAdj_adj]
            · dsimp only at hxz
              rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at hxz
              rcases hxz with ⟨_, hEq⟩ | ⟨_, h10⟩
              · exact hEq.symm
              · simp [p0, p1] at h10
          · refine ⟨⟨p0, by simp [p0, p2]⟩, ?_, fun ⟨z, hz⟩ hxz ↦ ?_⟩
            · dsimp only; rw [SimpleGraph.subgraphOfAdj_adj]; exact Sym2.eq_swap
            · dsimp only at hxz
              rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at hxz
              rcases hxz with ⟨h01', _⟩ | ⟨hEq, _⟩
              · simp [p0, p1] at h01'
              · exact hEq.symm
          · exact (hx rfl).elim
      have hpar_iso : parallelization C.toSimpleGraph (fun _ : C ↦ (1 : ℕ)) ≃g C.toSimpleGraph :=
        { toEquiv :=
            { toFun := fun p ↦ p.1
              invFun := fun x ↦ ⟨x, 0⟩
              left_inv := fun ⟨x, i⟩ ↦ by fin_cases i; rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := fun {_ _} ↦ parallelization_adj.symm }
      have hle1 : muStarConnected C.toSimpleGraph ≤ 1 := by
        refine muStarConnected_le (a := fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one)
          ((Iso.isFactorCritical_iff hpar_iso).mpr hC_fc) ?_
        simp [hcard_C]
      have hge1 : 1 ≤ muStarConnected C.toSimpleGraph := by
        rw [muStarConnected_def]
        obtain ⟨b, hb_pos, -, hb_sum⟩ := Nat.sInf_mem
          (s := {k : ℕ | ∃ a : C → ℕ, (∀ v, 0 < a v) ∧
            (parallelization C.toSimpleGraph a).IsFactorCritical ∧ 2 * k + 1 = ∑ v : C, a v})
          ⟨1, fun _ ↦ 1, fun _ ↦ Nat.zero_lt_one,
            (Iso.isFactorCritical_iff hpar_iso).mpr hC_fc, by simp [hcard_C]⟩
        have hsum_ge : 3 ≤ ∑ v : C, b v := by
          calc 3 = ∑ _v : C, (1 : ℕ) := by simp [hcard_C]
            _ ≤ ∑ v : C, b v := Finset.sum_le_sum fun v _ ↦ hb_pos v
        omega
      exact le_antisymm hle1 hge1
    have : Fintype GU.ConnectedComponent := Fintype.ofFinite _
    rw [muStar_eq_sum_connectedComponents]
    have : Unique GU.ConnectedComponent := by
      have hne : Nonempty GU.ConnectedComponent :=
        ⟨GU.connectedComponentMk ⟨0, by simp [line538CounterexampleU_def]⟩⟩
      exact ⟨⟨hne.some⟩,
        fun C ↦ hGU_conn.preconnected.subsingleton_connectedComponent.elim C _⟩
    rw [Finset.sum_eq_single (default : GU.ConnectedComponent)
      (fun C _ hC ↦ (hC (Unique.eq_default C)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact @hmu_conn_eq default (Fintype.ofFinite _)
  have hVcard : line538CounterexampleV.ncard = 1 := by
    simp [line538CounterexampleV_def]
  rw [lambdaInvariant_def, hmu_eq, hcomp1, hVcard]

/-- On `line538CounterexampleGraph`, `I(G)^3 : (x₀ x₁ x₂ x₃ x₄) = (x₀, x₁, x₂, x₃)`. -/
theorem line538Counterexample_colon {k : Type*} [Field k] :
    ((line538CounterexampleGraph.edgeIdeal k) ^ 3).colon
      {monomial line538CounterexampleExp (1 : k)} =
      coordVarIdeal k line538CounterexampleCover := by
  classical
  let f : MvPolynomial (Fin 6) k := monomial line538CounterexampleExp (1 : k)
  have hf_eq : f = X 0 * X 1 * X 2 * X 3 * X 4 := by
    simp only [f, line538CounterexampleExp_def, X, monomial_mul_monomial, mul_one]
  have h01 : (X 0 * X 1 : MvPolynomial (Fin 6) k) ∈ line538CounterexampleGraph.edgeIdeal k :=
    mul_X_mem_edgeIdeal_of_adj k (by rw [line538_adj_iff_bool]; decide)
  have h12 : (X 1 * X 2 : MvPolynomial (Fin 6) k) ∈ line538CounterexampleGraph.edgeIdeal k :=
    mul_X_mem_edgeIdeal_of_adj k (by rw [line538_adj_iff_bool]; decide)
  have h02 : (X 0 * X 2 : MvPolynomial (Fin 6) k) ∈ line538CounterexampleGraph.edgeIdeal k :=
    mul_X_mem_edgeIdeal_of_adj k (by rw [line538_adj_iff_bool]; decide)
  have h23 : (X 2 * X 3 : MvPolynomial (Fin 6) k) ∈ line538CounterexampleGraph.edgeIdeal k :=
    mul_X_mem_edgeIdeal_of_adj k (by rw [line538_adj_iff_bool]; decide)
  have h34 : (X 3 * X 4 : MvPolynomial (Fin 6) k) ∈ line538CounterexampleGraph.edgeIdeal k :=
    mul_X_mem_edgeIdeal_of_adj k (by rw [line538_adj_iff_bool]; decide)
  have hpow3 : ∀ a b c : MvPolynomial (Fin 6) k,
      a ∈ line538CounterexampleGraph.edgeIdeal k →
      b ∈ line538CounterexampleGraph.edgeIdeal k →
      c ∈ line538CounterexampleGraph.edgeIdeal k →
      a * b * c ∈ (line538CounterexampleGraph.edgeIdeal k) ^ 3 := by
    intro a b c ha hb hc
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc
  refine le_antisymm ?_ ?_
  · have hI_mon : IsMonomialIdeal
        (((line538CounterexampleGraph.edgeIdeal k) ^ 3).colon {f}) :=
      ((isMonomialIdeal_edgeIdeal line538CounterexampleGraph).pow 3)
        |>.isMonomialIdeal_colon_singleton_monomial line538CounterexampleExp
    intro g hg
    rw [g.as_sum]
    refine Ideal.sum_mem _ fun β hβ ↦ ?_
    rw [← mul_one (g.coeff β), ← C_mul_monomial]
    refine Ideal.mul_mem_left _ _ ?_
    have hmon : monomial β (1 : k) ∈
        ((line538CounterexampleGraph.edgeIdeal k) ^ 3).colon {f} :=
      (mem_monomialIdeal_iff hI_mon).mp hg β hβ
    by_contra hnot
    have hzero : ∀ i ∈ line538CounterexampleCover, β i = 0 := by
      intro i hi
      by_contra hne
      apply hnot
      rw [mem_coordVarIdeal_iff, support_monomial]
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton]
      rintro _ rfl
      exact ⟨i, hi, hne⟩
    have hmem_pow : monomial (β + line538CounterexampleExp) (1 : k) ∈
        (line538CounterexampleGraph.edgeIdeal k) ^ 3 := by
      rw [← one_mul (1 : k), ← monomial_mul_monomial]
      change monomial β (1 : k) * f ∈ _
      rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hmon
    obtain ⟨u, v, hadj, hle⟩ := monomial_one_mem_edgeIdeal_pow_iff_exists_edges.mp hmem_pow
    let wt : (Fin 6 →₀ ℕ) → ℕ := fun e ↦ e 0 + e 1 + e 2 + 2 * e 3
    have hwt_pair : ∀ x y : Fin 6, line538CounterexampleGraph.Adj x y →
        2 ≤ wt (Finsupp.single x 1 + Finsupp.single y 1) := by
      intro x y hxy
      rw [line538_adj_iff_bool] at hxy
      dsimp only [wt]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      fin_cases x <;> fin_cases y <;> revert hxy <;> decide
    have hwt_edge : ∀ i : Fin 3,
        2 ≤ wt (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) :=
      fun i ↦ hwt_pair (u i) (v i) (hadj i)
    have hwt_sum : 6 ≤ wt (∑ i : Fin 3, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) := by
      dsimp only [wt]
      simp only [Finset.sum_apply']
      simp_rw [Fin.sum_univ_three]
      have h0 := hwt_edge 0
      have h1 := hwt_edge 1
      have h2 := hwt_edge 2
      dsimp only [wt] at h0 h1 h2
      omega
    have hwt_le : wt (∑ i : Fin 3, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) ≤
        wt (β + line538CounterexampleExp) := by
      dsimp only [wt]
      have hle0 := hle 0
      have hle1 := hle 1
      have hle2 := hle 2
      have hle3 := hle 3
      omega
    have hwt_rhs : wt (β + line538CounterexampleExp) = 5 := by
      dsimp only [wt]
      have hβ0 : β 0 = 0 := hzero 0 (by simp [line538CounterexampleCover_def])
      have hβ1 : β 1 = 0 := hzero 1 (by simp [line538CounterexampleCover_def])
      have hβ2 : β 2 = 0 := hzero 2 (by simp [line538CounterexampleCover_def])
      have hβ3 : β 3 = 0 := hzero 3 (by simp [line538CounterexampleCover_def])
      simp only [Finsupp.add_apply, line538CounterexampleExp_apply, hβ0, hβ1, hβ2, hβ3]
      decide
    omega
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul,
      ← show f = monomial line538CounterexampleExp (1 : k) from rfl, hf_eq]
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      simpa [line538CounterexampleCover_def] using hi
    rcases hi' with rfl | rfl | rfl | rfl
    · rw [show (X 0 : MvPolynomial (Fin 6) k) * (X 0 * X 1 * X 2 * X 3 * X 4) =
          (X 0 * X 1) * (X 0 * X 2) * (X 3 * X 4) by ring]
      exact hpow3 _ _ _ h01 h02 h34
    · rw [show (X 1 : MvPolynomial (Fin 6) k) * (X 0 * X 1 * X 2 * X 3 * X 4) =
          (X 0 * X 1) * (X 1 * X 2) * (X 3 * X 4) by ring]
      exact hpow3 _ _ _ h01 h12 h34
    · rw [show (X 2 : MvPolynomial (Fin 6) k) * (X 0 * X 1 * X 2 * X 3 * X 4) =
          (X 0 * X 2) * (X 1 * X 2) * (X 3 * X 4) by ring]
      exact hpow3 _ _ _ h02 h12 h34
    · rw [show (X 3 : MvPolynomial (Fin 6) k) * (X 0 * X 1 * X 2 * X 3 * X 4) =
          (X 0 * X 1) * (X 2 * X 3) * (X 3 * X 4) by ring]
      exact hpow3 _ _ _ h01 h23 h34

/-- On `line538CounterexampleGraph`, `coordVarIdeal k {0, 1, 2, 3}` is an embedded associated
prime of `I(G)^3` (witnessing non-vacuity of `lem_construct_U_V`). -/
theorem line538Counterexample_embedded {k : Type*} [Field k] :
    coordVarIdeal k line538CounterexampleCover ∈
      ((line538CounterexampleGraph.edgeIdeal k) ^ 3).associatedPrimes ∧
    coordVarIdeal k line538CounterexampleCover ∉
      ((line538CounterexampleGraph.edgeIdeal k) ^ 3).minimalPrimes := by
  refine ⟨mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k _)
    (line538Counterexample_colon (k := k)), fun hmin ↦ ?_⟩
  let C' : Set (Fin 6) := {1, 2, 3}
  have hC'cov : line538CounterexampleGraph.IsVertexCover C' := by
    intro u v huv
    rw [line538_adj_iff_bool] at huv
    simp only [C', Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  have hle_pow : (line538CounterexampleGraph.edgeIdeal k) ^ 3 ≤ coordVarIdeal k C' :=
    (Ideal.pow_le_self (by decide : (3 : ℕ) ≠ 0)).trans
      (edgeIdeal_le_coordVarIdeal_iff.mpr hC'cov)
  have hle_C : coordVarIdeal k C' ≤ coordVarIdeal k line538CounterexampleCover :=
    coordVarIdeal_mono k fun x hx ↦ by
      simp only [C', line538CounterexampleCover_def, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      tauto
  have hC_le_C' := hmin.2 ⟨isPrime_coordVarIdeal k C', hle_pow⟩ hle_C
  have h0_mem : (X 0 : MvPolynomial (Fin 6) k) ∈ coordVarIdeal k C' :=
    hC_le_C' (X_mem_coordVarIdeal_iff.mpr (by simp [line538CounterexampleCover_def]))
  have h0_in : (0 : Fin 6) ∈ C' := X_mem_coordVarIdeal_iff.mp h0_mem
  simp [C'] at h0_in

/-- **Counterexample to the proof step at `stablizationVNumber.tex:538`**: the connected `Fin 6`
graph `line538CounterexampleGraph`, admissible pair `(U, Vset) = ({0, 1, 2}, {4})`, witness
monomial `f = X 0 * X 1 * X 2 * X 3 * X 4` of degree `2 * λ(U, Vset) - 1 = 5`, and prime cover
`C = N_G[U] ∪ N_G(Vset) = {0, 1, 2, 3}` satisfy `I(G)^3 : f = P_C`, yet vertex `5 ∉ C` lies in
`N_G(supp f)` because `3 ∈ supp f` is adjacent to `5`. -/
theorem line538_proof_step_counterexample {k : Type*} [Field k] :
    line538CounterexampleGraph.Connected ∧
      IsAdmissiblePair line538CounterexampleGraph
        line538CounterexampleU line538CounterexampleV ∧
      lambdaInvariant line538CounterexampleGraph
        line538CounterexampleU line538CounterexampleV = 3 ∧
      (monomial line538CounterexampleExp (1 : k)).totalDegree = 2 * 3 - 1 ∧
      line538CounterexampleCover =
        closedNbhd line538CounterexampleGraph line538CounterexampleU ∪
          openNbhd line538CounterexampleGraph line538CounterexampleV ∧
      ((line538CounterexampleGraph.edgeIdeal k) ^ 3).colon
          {monomial line538CounterexampleExp (1 : k)} =
        coordVarIdeal k line538CounterexampleCover ∧
      (5 : Fin 6) ∉ line538CounterexampleCover ∧
      (5 : Fin 6) ∈ openNbhd line538CounterexampleGraph
        (line538CounterexampleExp.support : Set (Fin 6)) := by
  refine ⟨line538CounterexampleGraph_connected, line538Counterexample_admissible.2.2,
    line538Counterexample_lambda, ?_, line538Counterexample_cover_eq,
    line538Counterexample_colon, ?_, ?_⟩
  · rw [totalDegree_monomial _ (one_ne_zero : (1 : k) ≠ 0),
      Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp_rw [line538CounterexampleExp_apply]
    decide
  · simp [line538CounterexampleCover_def]
  · refine mem_openNbhd_iff.mpr ⟨3, Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr ?_), ?_⟩
    · rw [line538CounterexampleExp_apply]; decide
    · rw [line538_adj_iff_bool]; decide

/-! ### 3. Connected Bipartite `P_6` (`vstab = 2`) and Disconnected `P_6 ⊔ P_6` (`vstab = 3`) -/

private def pathSixEdgeBool (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) ||
    (u == 3 && v == 4) || (u == 4 && v == 5)

/-- The 6-vertex path graph `P_6` on `Fin 6` with edges `{0,1}`, `{1,2}`, `{2,3}`, `{3,4}`,
`{4,5}`. -/
def pathSixGraph : SimpleGraph (Fin 6) where
  Adj u v := (pathSixEdgeBool u v || pathSixEdgeBool v u) = true
  symm := ⟨fun _ _ h ↦ by simpa [Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [pathSixEdgeBool] at h⟩

private lemma pathSix_adj_iff_bool {u v : Fin 6} :
    pathSixGraph.Adj u v ↔
      (pathSixEdgeBool u v || pathSixEdgeBool v u) = true := (Iff.rfl)

/-- Adjacency characterization for `pathSixGraph`. -/
lemma pathSixGraph_adj {u v : Fin 6} :
    pathSixGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) := by
  rw [pathSix_adj_iff_bool]
  fin_cases u <;> fin_cases v <;> decide

/-- `pathSixGraph` is connected. -/
theorem pathSixGraph_connected : pathSixGraph.Connected := by
  have h01 : pathSixGraph.Adj 0 1 := by rw [pathSix_adj_iff_bool]; decide
  have h12 : pathSixGraph.Adj 1 2 := by rw [pathSix_adj_iff_bool]; decide
  have h32 : pathSixGraph.Adj 3 2 := by rw [pathSix_adj_iff_bool]; decide
  have h43 : pathSixGraph.Adj 4 3 := by rw [pathSix_adj_iff_bool]; decide
  have h54 : pathSixGraph.Adj 5 4 := by rw [pathSix_adj_iff_bool]; decide
  have hreach2 : ∀ u : Fin 6, pathSixGraph.Reachable u 2 := fun u ↦ by
    fin_cases u
    · exact h01.reachable.trans h12.reachable
    · exact h12.reachable
    · exact Reachable.refl _
    · exact h32.reachable
    · exact h43.reachable.trans h32.reachable
    · exact h54.reachable.trans (h43.reachable.trans h32.reachable)
  exact ⟨fun u v ↦ (hreach2 u).trans (hreach2 v).symm⟩

/-- `pathSixGraph` is bipartite. -/
theorem pathSixGraph_isBipartite : pathSixGraph.IsBipartite := by
  refine ⟨Coloring.mk (fun u : Fin 6 ↦ (⟨u.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro u v hadj
  rw [pathSix_adj_iff_bool] at hadj
  fin_cases u <;> fin_cases v <;> revert hadj <;> decide

private lemma not_isStronglyNonBipartite_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {U : Set V} (hU : U.Nonempty) :
    ¬ IsStronglyNonBipartite (G.induce U) := by
  obtain ⟨u, hu⟩ := hU
  intro hsnb
  let C := (G.induce U).connectedComponentMk ⟨u, hu⟩
  let hom : C.toSimpleGraph →g G := ⟨fun z ↦ z.1.1, fun h ↦ h⟩
  exact isStronglyNonBipartite_iff.mp hsnb C (hbip.of_hom hom)

/-- Concrete evaluation of `thm_main` on `P_6` showing nontrivial stabilization index
`vstab(I(P_6)) = 2 > 1`. -/
theorem pathSix_vStabIndex_eq_two {k : Type*} [Field k] :
    vStabIndex (pathSixGraph.edgeIdeal k) = 2 := by
  let X₀ : Set (Fin 6) := {1, 3}
  have hadm₀ : IsAdmissiblePair pathSixGraph ∅ X₀ := by
    refine isAdmissiblePair_iff.mpr ⟨Or.inl rfl, ?_, by simp, ?_, ?_⟩
    · rw [isIndepSet_iff]
      intro u hu v hv _ hadj
      rw [pathSix_adj_iff_bool] at hadj
      simp only [X₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert hadj <;> decide
    · rw [Set.empty_union]
      have h12 : pathSixGraph.Adj 1 2 := by rw [pathSix_adj_iff_bool]; decide
      have h23 : pathSixGraph.Adj 2 3 := by rw [pathSix_adj_iff_bool]; decide
      let p1 : ↥X₀ := ⟨1, by simp [X₀]⟩
      have hreach1 : ∀ z : ↥X₀, ((pathSixGraph.graphPower 2).induce X₀).Reachable z p1 := by
        rintro ⟨z, hz⟩
        have hz' : z = 1 ∨ z = 3 := by simpa [X₀] using hz
        rcases hz' with rfl | rfl
        · exact Reachable.refl _
        · exact Adj.reachable (graphPower_adj.mpr
            ⟨by simp [p1], (Walk.cons h23.symm (Walk.cons h12.symm .nil)).edist_le⟩)
      have : Nonempty ↥X₀ := ⟨p1⟩
      exact ⟨fun x y ↦ (hreach1 x).trans (hreach1 y).symm⟩
    · rw [closedNbhd_empty, Set.empty_union]
      have h0 : (0 : Fin 6) ∈ openNbhd pathSixGraph X₀ :=
        mem_openNbhd_iff.mpr ⟨1, by simp [X₀], by rw [pathSix_adj_iff_bool]; decide⟩
      have h2 : (2 : Fin 6) ∈ openNbhd pathSixGraph X₀ :=
        mem_openNbhd_iff.mpr ⟨1, by simp [X₀], by rw [pathSix_adj_iff_bool]; decide⟩
      have h4 : (4 : Fin 6) ∈ openNbhd pathSixGraph X₀ :=
        mem_openNbhd_iff.mpr ⟨3, by simp [X₀], by rw [pathSix_adj_iff_bool]; decide⟩
      intro u v huv
      rw [pathSixGraph_adj] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl h0, Or.inr h0, Or.inr h2, Or.inl h2, Or.inl h2, Or.inr h2,
        Or.inr h4, Or.inl h4, Or.inl h4, Or.inr h4]
  have hlam₀ : lambdaInvariant pathSixGraph ∅ X₀ = 2 := by
    rw [lambdaInvariant_empty_left]
    have hset : X₀ = (({1, 3} : Finset (Fin 6)) : Set (Fin 6)) := by ext x; simp [X₀]
    rw [hset, Set.ncard_coe_finset]
    decide
  rw [thm_main pathSixGraph_connected]
  refine le_antisymm (Nat.sInf_le ⟨∅, X₀, hadm₀, hlam₀⟩)
    (le_csInf ⟨2, ∅, X₀, hadm₀, hlam₀⟩ ?_)
  rintro n ⟨U, Vset, hadm, rfl⟩
  obtain ⟨hU_or, -, -, hconn2, hcov⟩ := isAdmissiblePair_iff.mp hadm
  rcases Set.eq_empty_or_nonempty U with rfl | hUne
  · rw [Set.empty_union] at hconn2
    rw [closedNbhd_empty, Set.empty_union] at hcov
    rw [lambdaInvariant_empty_left]
    obtain ⟨⟨v₀, hv₀⟩⟩ := hconn2.nonempty
    by_contra hlt
    have hpos : 1 ≤ Vset.ncard := (Set.ncard_pos (Set.toFinite Vset)).mpr ⟨v₀, hv₀⟩
    have hcard1 : Vset.ncard = 1 := by omega
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp hcard1
    have h01 : pathSixGraph.Adj 0 1 := by rw [pathSix_adj_iff_bool]; decide
    have h45 : pathSixGraph.Adj 4 5 := by rw [pathSix_adj_iff_bool]; decide
    have hno_cov : ∀ x y : Fin 6, pathSixGraph.Adj x y →
        ¬ pathSixGraph.Adj v x → ¬ pathSixGraph.Adj v y → False := fun x y hxy hvx hvy ↦ by
      rcases hcov hxy with hx | hy
      · obtain ⟨w, rfl, hadj⟩ := mem_openNbhd_iff.mp hx; exact hvx hadj
      · obtain ⟨w, rfl, hadj⟩ := mem_openNbhd_iff.mp hy; exact hvy hadj
    fin_cases v
    · exact hno_cov 4 5 h45 (by rw [pathSix_adj_iff_bool]; decide)
        (by rw [pathSix_adj_iff_bool]; decide)
    · exact hno_cov 4 5 h45 (by rw [pathSix_adj_iff_bool]; decide)
        (by rw [pathSix_adj_iff_bool]; decide)
    · exact hno_cov 4 5 h45 (by rw [pathSix_adj_iff_bool]; decide)
        (by rw [pathSix_adj_iff_bool]; decide)
    · exact hno_cov 0 1 h01 (by rw [pathSix_adj_iff_bool]; decide)
        (by rw [pathSix_adj_iff_bool]; decide)
    · exact hno_cov 0 1 h01 (by rw [pathSix_adj_iff_bool]; decide)
        (by rw [pathSix_adj_iff_bool]; decide)
    · exact hno_cov 0 1 h01 (by rw [pathSix_adj_iff_bool]; decide)
        (by rw [pathSix_adj_iff_bool]; decide)
  · rcases hU_or with rfl | hsnb
    · exact (Set.not_nonempty_empty hUne).elim
    · exact (not_isStronglyNonBipartite_of_isBipartite pathSixGraph_isBipartite hUne hsnb).elim

/-- Disjoint union `P_6 ⊔ P_6` on `Fin 6 ⊕ Fin 6` witnessing `thm_discon` and `lem_index_1`. -/
def disjointTwoPathSix : SimpleGraph (Fin 6 ⊕ Fin 6) where
  Adj x y := match x, y with
    | .inl u, .inl v => pathSixGraph.Adj u v
    | .inr u, .inr v => pathSixGraph.Adj u v
    | _, _ => False
  symm := ⟨fun {x y} h ↦ by
    rcases x with u | u <;> rcases y with v | v
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | u <;> exact pathSixGraph.loopless.irrefl u h⟩

/-- Adjacency characterization for `disjointTwoPathSix`. -/
lemma disjointTwoPathSix_adj {x y : Fin 6 ⊕ Fin 6} :
    disjointTwoPathSix.Adj x y ↔
      (∃ u v, x = .inl u ∧ y = .inl v ∧ pathSixGraph.Adj u v) ∨
      (∃ u v, x = .inr u ∧ y = .inr v ∧ pathSixGraph.Adj u v) := by
  rcases x with u | u <;> rcases y with v | v <;> simp [disjointTwoPathSix]

private lemma disjointTwoPathSix_isLeft_eq_of_reachable {x y : Fin 6 ⊕ Fin 6}
    (h : disjointTwoPathSix.Reachable x y) : x.isLeft = y.isLeft := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    refine (?_ : a.isLeft = b.isLeft).trans ih
    rcases a with _ | _ <;> rcases b with _ | _
    · rfl
    · cases hadj
    · cases hadj
    · rfl

private lemma not_inr_mem_leftComp (u : Fin 6)
    (hz : (.inr u : Fin 6 ⊕ Fin 6) ∈ (disjointTwoPathSix.connectedComponentMk (.inl 0)).supp) :
    False := by
  have h := disjointTwoPathSix_isLeft_eq_of_reachable (ConnectedComponent.exact
    (((disjointTwoPathSix.connectedComponentMk (.inl 0)).mem_supp_iff (.inr u)).mp hz))
  simp at h

private lemma not_inl_mem_rightComp (u : Fin 6)
    (hz : (.inl u : Fin 6 ⊕ Fin 6) ∈ (disjointTwoPathSix.connectedComponentMk (.inr 0)).supp) :
    False := by
  have h := disjointTwoPathSix_isLeft_eq_of_reachable (ConnectedComponent.exact
    (((disjointTwoPathSix.connectedComponentMk (.inr 0)).mem_supp_iff (.inl u)).mp hz))
  simp at h

private def disjointTwoPathSixCompEquivBool :
    disjointTwoPathSix.ConnectedComponent ≃ Bool where
  toFun := ConnectedComponent.lift Sum.isLeft fun _ _ p _ ↦
    disjointTwoPathSix_isLeft_eq_of_reachable p.reachable
  invFun b := cond b (disjointTwoPathSix.connectedComponentMk (.inl 0))
    (disjointTwoPathSix.connectedComponentMk (.inr 0))
  left_inv C := by
    induction C using ConnectedComponent.ind with
    | _ x =>
      rcases x with u | u
      · obtain ⟨p⟩ := pathSixGraph_connected 0 u
        let inlHom : pathSixGraph →g disjointTwoPathSix := ⟨Sum.inl, fun h ↦ h⟩
        exact ConnectedComponent.sound ⟨p.map inlHom⟩
      · obtain ⟨p⟩ := pathSixGraph_connected 0 u
        let inrHom : pathSixGraph →g disjointTwoPathSix := ⟨Sum.inr, fun h ↦ h⟩
        exact ConnectedComponent.sound ⟨p.map inrHom⟩
  right_inv b := by cases b <;> rfl

private def disjointTwoPathSixLeftCompIso :
    (disjointTwoPathSix.connectedComponentMk (.inl 0)).toSimpleGraph ≃g pathSixGraph where
  toFun z := match z.1, z.2 with
    | .inl u, _ => u
    | .inr u, hz => (not_inr_mem_leftComp u hz).elim
  invFun u := ⟨.inl u, by
    change (.inl u : Fin 6 ⊕ Fin 6) ∈ (disjointTwoPathSix.connectedComponentMk (.inl 0)).supp
    rw [ConnectedComponent.mem_supp_iff]
    obtain ⟨p⟩ := pathSixGraph_connected u 0
    let inlHom : pathSixGraph →g disjointTwoPathSix := ⟨Sum.inl, fun h ↦ h⟩
    exact ConnectedComponent.sound ⟨p.map inlHom⟩⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rcases x with u | u
    · rfl
    · exact (not_inr_mem_leftComp u hx).elim
  right_inv _ := rfl
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨u | u, hx⟩ <;> rcases y with ⟨v | v, hy⟩
    · exact Iff.rfl
    · exact (not_inr_mem_leftComp v hy).elim
    · exact (not_inr_mem_leftComp u hx).elim
    · exact (not_inr_mem_leftComp u hx).elim

private def disjointTwoPathSixRightCompIso :
    (disjointTwoPathSix.connectedComponentMk (.inr 0)).toSimpleGraph ≃g pathSixGraph where
  toFun z := match z.1, z.2 with
    | .inr u, _ => u
    | .inl u, hz => (not_inl_mem_rightComp u hz).elim
  invFun u := ⟨.inr u, by
    change (.inr u : Fin 6 ⊕ Fin 6) ∈ (disjointTwoPathSix.connectedComponentMk (.inr 0)).supp
    rw [ConnectedComponent.mem_supp_iff]
    obtain ⟨p⟩ := pathSixGraph_connected u 0
    let inrHom : pathSixGraph →g disjointTwoPathSix := ⟨Sum.inr, fun h ↦ h⟩
    exact ConnectedComponent.sound ⟨p.map inrHom⟩⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rcases x with u | u
    · exact (not_inl_mem_rightComp u hx).elim
    · rfl
  right_inv _ := rfl
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨u | u, hx⟩ <;> rcases y with ⟨v | v, hy⟩
    · exact (not_inl_mem_rightComp u hx).elim
    · exact (not_inl_mem_rightComp u hx).elim
    · exact (not_inl_mem_rightComp v hy).elim
    · exact Iff.rfl

/-- Concrete disconnected non-vacuity witness for `thm_discon` and `lem_index_1` on `P_6 ⊔ P_6`:
`P_6 ⊔ P_6` is disconnected, has no isolated vertices, has `2` connected components, and satisfies
`vstab(I(P_6 ⊔ P_6)) = 2 + 2 - 2 + 1 = 3`. -/
theorem disjointTwoPathSix_vStabIndex_eq_three {k : Type*} [Field k] :
    ¬ disjointTwoPathSix.Connected ∧
      (∀ x, ∃ y, disjointTwoPathSix.Adj x y) ∧
      componentCount disjointTwoPathSix = 2 ∧
      vStabIndex (disjointTwoPathSix.edgeIdeal k) = 3 := by
  classical
  have hnot_conn : ¬ disjointTwoPathSix.Connected := fun hc ↦ by
    have h := disjointTwoPathSix_isLeft_eq_of_reachable (hc (.inl 0) (.inr 0))
    simp at h
  have hnoiso : ∀ x : Fin 6 ⊕ Fin 6, ∃ y, disjointTwoPathSix.Adj x y := by
    have h01 : pathSixGraph.Adj 0 1 := by rw [pathSix_adj_iff_bool]; decide
    have h12 : pathSixGraph.Adj 1 2 := by rw [pathSix_adj_iff_bool]; decide
    have h23 : pathSixGraph.Adj 2 3 := by rw [pathSix_adj_iff_bool]; decide
    have h34 : pathSixGraph.Adj 3 4 := by rw [pathSix_adj_iff_bool]; decide
    have h45 : pathSixGraph.Adj 4 5 := by rw [pathSix_adj_iff_bool]; decide
    have hbase : ∀ u : Fin 6, ∃ v, pathSixGraph.Adj u v := fun u ↦ by
      fin_cases u
      exacts [⟨1, h01⟩, ⟨2, h12⟩, ⟨3, h23⟩, ⟨4, h34⟩, ⟨5, h45⟩, ⟨4, h45.symm⟩]
    rintro (u | u)
    · obtain ⟨v, hv⟩ := hbase u; exact ⟨.inl v, hv⟩
    · obtain ⟨v, hv⟩ := hbase u; exact ⟨.inr v, hv⟩
  have hcomp : componentCount disjointTwoPathSix = 2 := by
    rw [componentCount_def, Nat.card_congr disjointTwoPathSixCompEquivBool,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  refine ⟨hnot_conn, hnoiso, hcomp, ?_⟩
  have : Fintype disjointTwoPathSix.ConnectedComponent := Fintype.ofFinite _
  rw [thm_discon, finsum_eq_sum_of_fintype, hcomp,
    ← disjointTwoPathSixCompEquivBool.symm.sum_comp, Fintype.sum_bool]
  change (vStabIndex ((disjointTwoPathSix.connectedComponentMk (.inl 0)).toSimpleGraph.edgeIdeal k)
      + vStabIndex ((disjointTwoPathSix.connectedComponentMk (.inr 0)).toSimpleGraph.edgeIdeal k))
      - 2 + 1 = 3
  rw [vStabIndex_edgeIdeal_of_iso disjointTwoPathSixLeftCompIso,
    vStabIndex_edgeIdeal_of_iso disjointTwoPathSixRightCompIso,
    pathSix_vStabIndex_eq_two]

end CounterexampleAndWitnesses

end Papers.arxiv_2609_09632
