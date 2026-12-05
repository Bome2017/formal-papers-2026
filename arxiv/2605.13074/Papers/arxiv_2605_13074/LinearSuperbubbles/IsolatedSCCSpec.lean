module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCBase
import Mathlib.Tactic.Linarith

/-!
# Isolated-SCC Witness Selection via Cactus Decomposition and Sink Cycles

Completes the mathematical specification and correctness proof of Engine 3c
(`lem:linear-superbubbles`, `main.tex:704-707`), proving that every branch of the 4-case
a vertex `r* : Fin C.length` satisfying `IsNotInteriorWitness G C r*`:

* `Papers.«arxiv-2605.13074».IsTwoEdgeCut.induced_connected`: both sides of any 2-edge-cut in a
  2-edge-connected multigraph are induced-connected.
* `Papers.«arxiv-2605.13074».localDigraph_feedback_shortcut_of_excursion_contains_compl`: when
  `K_i ⊆ A_B`, the unique incident cactus cycle separating `K_i` from `A_Bᶜ` yields a size-1
  feedback shortcut arc of `L(K_i)`.
* `Papers.«arxiv-2605.13074».isNotInteriorWitness_of_trivial_quotient`,
  `Papers.«arxiv-2605.13074».isNotInteriorWitness_of_no_shortcut_feedback`,
  `Papers.«arxiv-2605.13074».isNotInteriorWitness_of_sink_cycle`: witness soundness across all
  three cactus branches (complementing `isNotInteriorWitness_of_isFeedbackArc`).
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open scoped List

/-! ### Induced connectivity of 2-edge-cuts and `L(K_i)` feedback-shortcut direction -/

/-- Edges inside `A` form a connected subgraph on `A` whenever `IsTwoEdgeCut Q e₁ e₂ A` in a
2-edge-connected multigraph `Q`. -/
theorem IsTwoEdgeCut.induced_connected {Q : MultiGraph} (h2 : Q.IsTwoEdgeConnected)
    {e₁ e₂ : Fin Q.m} {A : Finset (Fin Q.n)} (hcut : IsTwoEdgeCut Q e₁ e₂ A)
    {u v : Fin Q.n} (hu : u ∈ A) (hv : v ∈ A) :
    Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ ∃ e : Fin Q.m, Q.Joins e x y) u v := by
  classical
  let R_adj := fun x y : Fin Q.n => x ∈ A ∧ y ∈ A ∧ ∃ e : Fin Q.m, Q.Joins e x y
  by_contra hnot
  let R : Finset (Fin Q.n) := A.filter fun x => Relation.ReflTransGen R_adj u x
  have huR : u ∈ R := Finset.mem_filter.mpr ⟨hu, .refl⟩
  have hvR : v ∉ R := fun hm => hnot (Finset.mem_filter.mp hm).2
  have hR_sub : R ⊆ A := Finset.filter_subset _ _
  have hS_ne : (A \ R).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvR⟩⟩
  have hA_compl : ∃ z, z ∉ A := by
    by_contra hall; push Not at hall
    exact hcut.2.1 (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨z₀, hz0⟩ := hA_compl
  have hge2_cross : ∀ X : Finset (Fin Q.n), X.Nonempty → X ≠ Finset.univ →
      ∀ e : Fin Q.m, ∃ e' : Fin Q.m, e' ≠ e ∧ Q.Crosses X e' := by
    intro X ⟨a, ha⟩ hXne e
    have hXcomp : ∃ b, b ∉ X := by
      by_contra hall; push Not at hall
      exact hXne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨b, hb⟩ := hXcomp
    obtain ⟨e', he'_not, hcr⟩ := Q.exists_crossing_of_reachWithout (h2 e a b) ha hb
    exact ⟨e', Finset.notMem_singleton.mp he'_not, hcr⟩
  have hno_RA : ∀ e : Fin Q.m, ¬((Q.ep1 e ∈ R ∧ Q.ep2 e ∈ A \ R) ∨
      (Q.ep1 e ∈ A \ R ∧ Q.ep2 e ∈ R)) := by
    intro e h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2A := (Finset.mem_sdiff.mp h2).1
      have h1' := Finset.mem_filter.mp h1
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨h2A,
        h1'.2.tail ⟨h1'.1, h2A, e, Or.inl ⟨rfl, rfl⟩⟩⟩)
    · have h1A := (Finset.mem_sdiff.mp h1).1
      have h2' := Finset.mem_filter.mp h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨h1A,
        h2'.2.tail ⟨h2'.1, h1A, e, Or.inr ⟨rfl, rfl⟩⟩⟩)
  have hcross_R : ∀ e, Q.Crosses R e → e = e₁ ∨ e = e₂ := by
    intro e hcr
    apply (hcut.2.2.2 e).mp
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨hR_sub h1, fun h2A => hno_RA e (Or.inl ⟨h1, Finset.mem_sdiff.mpr ⟨h2A, h2⟩⟩)⟩
    · refine Or.inr ⟨fun h1A => hno_RA e (Or.inr ⟨Finset.mem_sdiff.mpr ⟨h1A, h1⟩, h2⟩), hR_sub h2⟩
  have hcross_S : ∀ e, Q.Crosses (A \ R) e → e = e₁ ∨ e = e₂ := by
    intro e hcr
    apply (hcut.2.2.2 e).mp
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨(Finset.mem_sdiff.mp h1).1, fun h2A => ?_⟩
      have h2R : Q.ep2 e ∈ R := by
        by_contra hnr; exact h2 (Finset.mem_sdiff.mpr ⟨h2A, hnr⟩)
      exact hno_RA e (Or.inr ⟨h1, h2R⟩)
    · refine Or.inr ⟨fun h1A => ?_, (Finset.mem_sdiff.mp h2).1⟩
      have h1R : Q.ep1 e ∈ R := by
        by_contra hnr; exact h1 (Finset.mem_sdiff.mpr ⟨h1A, hnr⟩)
      exact hno_RA e (Or.inl ⟨h1R, h2⟩)
  have hR_ne_univ : R ≠ Finset.univ := fun h => hz0 (hR_sub (h ▸ Finset.mem_univ z₀))
  obtain ⟨f₁, hf1_ne, hf1_cr⟩ := hge2_cross R ⟨u, huR⟩ hR_ne_univ e₁
  have hf1_eq : f₁ = e₂ := (hcross_R f₁ hf1_cr).resolve_left hf1_ne
  obtain ⟨f₂, hf2_ne, hf2_cr⟩ := hge2_cross R ⟨u, huR⟩ hR_ne_univ e₂
  have hf2_eq : f₂ = e₁ := (hcross_R f₂ hf2_cr).resolve_right hf2_ne
  have hS_ne_univ : A \ R ≠ Finset.univ :=
    fun h => hz0 ((Finset.mem_sdiff.mp (h ▸ Finset.mem_univ z₀)).1)
  obtain ⟨g, _, hg_cr⟩ := hge2_cross (A \ R) hS_ne hS_ne_univ e₁
  have hg_disj : ∀ e, Q.Crosses R e → ¬Q.Crosses (A \ R) e := by
    intro e hcrR hcrS
    have hcrA := (hcut.2.2.2 e).mpr (hcross_R e hcrR)
    rcases hcrA with ⟨h1A, h2A⟩ | ⟨h1A, h2A⟩
    · have h1R : Q.ep1 e ∈ R := by
        rcases hcrR with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · exact absurd (hR_sub h) h2A
      rcases hcrS with ⟨h, _⟩ | ⟨_, h⟩
      · exact (Finset.mem_sdiff.mp h).2 h1R
      · exact h2A (Finset.mem_sdiff.mp h).1
    · have h2R : Q.ep2 e ∈ R := by
        rcases hcrR with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd (hR_sub h) h1A
        · exact h
      rcases hcrS with ⟨h, _⟩ | ⟨_, h⟩
      · exact h1A (Finset.mem_sdiff.mp h).1
      · exact (Finset.mem_sdiff.mp h).2 h2R
  rcases hcross_S g hg_cr with hg1 | hg2
  · rw [hg1] at hg_cr; exact hg_disj e₁ (hf2_eq ▸ hf2_cr) hg_cr
  · rw [hg2] at hg_cr; exact hg_disj e₂ (hf1_eq ▸ hf1_cr) hg_cr

/-- Complement of a 2-edge-cut is also a 2-edge-cut. -/
theorem IsTwoEdgeCut.compl {Q : MultiGraph} {e₁ e₂ : Fin Q.m} {A : Finset (Fin Q.n)}
    (hcut : IsTwoEdgeCut Q e₁ e₂ A) :
    IsTwoEdgeCut Q e₁ e₂ (Finset.univ \ A) := by
  classical
  obtain ⟨⟨a, ha⟩, hne_u, hne12, hcr⟩ := hcut
  have hcomp : ∃ b, b ∉ A := by
    by_contra hall; push Not at hall
    exact hne_u (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨b, hb⟩ := hcomp
  refine ⟨⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩,
    fun h => (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ a)).2 ha, hne12, fun e => ?_⟩
  have heq : Q.Crosses (Finset.univ \ A) e ↔ Q.Crosses A e := by
    simp only [MultiGraph.crosses_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    tauto
  rw [heq]; exact hcr e

/-- Given a 2-edge-cut `C_b` of `{q_o, q_i}` at vertex `i` (`i ∉ C_b`), and any 2-edge-cut `A_Q`
containing `i`, either `(Finset.univ \ A_Q) ⊆ C_b` or `C_b ⊆ A_Q`. -/
theorem cut_dichotomy_at_vertex {Q_dir : MultiDigraph} {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (h2Q : (Q_dir.toMultiGraph hnl).IsTwoEdgeConnected)
    {i : Fin Q_dir.n} {q_o q_i : Fin Q_dir.m} {C_b : Finset (Fin Q_dir.n)}
    (hso : Q_dir.src q_o = i) (hdi : Q_dir.dst q_i = i)
    (hcut_b : IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q_o q_i C_b)
    {q_s q_t : Fin Q_dir.m} {A_Q : Finset (Fin Q_dir.n)}
    (hcut_A : IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q_s q_t A_Q) (hiA : i ∈ A_Q) :
    (Finset.univ \ A_Q) ⊆ C_b ∨ C_b ⊆ A_Q := by
  classical
  by_cases hsub : C_b ⊆ A_Q
  · exact Or.inr hsub
  · left
    have hex : ∃ z₀, z₀ ∈ C_b ∧ z₀ ∉ A_Q := by
      by_contra hall; push Not at hall; exact hsub hall
    obtain ⟨z₀, hz0C, hz0A⟩ := hex
    intro z hz
    have hconn := hcut_A.compl.induced_connected h2Q
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz0A⟩) hz
    have hstay : ∀ {x y}, Relation.ReflTransGen
        (fun a b => a ∈ Finset.univ \ A_Q ∧ b ∈ Finset.univ \ A_Q ∧
          ∃ e : Fin Q_dir.m, (Q_dir.toMultiGraph hnl).Joins e a b) x y →
        x ∈ C_b → y ∈ C_b := by
      intro x y h hxC
      induction h with
      | refl => exact hxC
      | @tail a b _ hab ih =>
        obtain ⟨haA, hbA, e, hje⟩ := hab
        have hne_o : e ≠ q_o := fun h => by
          rw [h, toMultiGraph_joins_iff, hso] at hje
          rcases hje with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (Finset.mem_sdiff.mp haA).2 (h1 ▸ hiA)
          · exact (Finset.mem_sdiff.mp hbA).2 (h1 ▸ hiA)
        have hne_i : e ≠ q_i := fun h => by
          rw [h, toMultiGraph_joins_iff, hdi] at hje
          rcases hje with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (Finset.mem_sdiff.mp hbA).2 (h2 ▸ hiA)
          · exact (Finset.mem_sdiff.mp haA).2 (h2 ▸ hiA)
        by_contra hbC
        have hcr : (Q_dir.toMultiGraph hnl).Crosses C_b e := by
          rw [toMultiGraph_crosses_iff]
          rw [toMultiGraph_joins_iff] at hje
          rcases hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1 ▸ ih, h2 ▸ hbC⟩
          · exact Or.inr ⟨h1 ▸ hbC, h2 ▸ ih⟩
        rcases (hcut_b.2.2.2 e).mp hcr with h | h
        · exact hne_o h
        · exact hne_i h
    exact hstay hconn hz0C

/-- Two distinct incident cactus cycles `b₁ ≠ b₂` at vertex `i` have disjoint excursion sides
`C_{b₁}` and `C_{b₂}`. -/
theorem disjoint_cactus_excursions {Q_dir : MultiDigraph} {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (h2Q : (Q_dir.toMultiGraph hnl).IsTwoEdgeConnected)
    (htriv : ∀ u v, (Q_dir.toMultiGraph hnl).ThreeEdgeConn u v → u = v)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) {i : Fin Q_dir.n}
    {b₁ b₂ q_o1 q_i1 q_o2 q_i2 : Fin Q_dir.m} {C₁ C₂ : Finset (Fin Q_dir.n)}
    (hb_ne : b₁ ≠ b₂)
    (hco1 : cactusCycId h2Q htriv T q_o1 = b₁)
    (hco2 : cactusCycId h2Q htriv T q_o2 = b₂) (hci2 : cactusCycId h2Q htriv T q_i2 = b₂)
    (hso1 : Q_dir.src q_o1 = i) (hso2 : Q_dir.src q_o2 = i) (hdi2 : Q_dir.dst q_i2 = i)
    (hcut1 : IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q_o1 q_i1 C₁) (hi1 : i ∉ C₁)
    (hcut2 : IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q_o2 q_i2 C₂) (hi2 : i ∉ C₂) :
    Disjoint C₁ C₂ := by
  classical
  rcases cut_dichotomy_at_vertex h2Q hso2 hdi2 hcut2 hcut1.compl
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi1⟩) with hsub | hsub
  · exfalso
    have hC1_sub_C2 : C₁ ⊆ C₂ := fun x hx =>
      hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hm).2 hx⟩)
    have hcr1 := toMultiGraph_crosses_iff.mp ((hcut1.2.2.2 q_o1).mpr (Or.inl rfl))
    have hdst1 : Q_dir.dst q_o1 ∈ C₁ := by
      rcases hcr1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (hso1 ▸ h1) hi1
      · exact h2
    have hcr_o1_C2 : (Q_dir.toMultiGraph hnl).Crosses C₂ q_o1 :=
      toMultiGraph_crosses_iff.mpr (Or.inr ⟨hso1.symm ▸ hi2, hC1_sub_C2 hdst1⟩)
    rcases (hcut2.2.2.2 q_o1).mp hcr_o1_C2 with rfl | rfl
    · exact hb_ne (hco1.symm.trans hco2)
    · exact hb_ne (hco1.symm.trans hci2)
  · exact Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hsub hx2)).2 hx1

/-- Helper: directed reachability inside `B_b ⊆ A_B` between the endpoints of a 2-edge-cut
`{e_o, e_i}` when `e_o` enters `B_b` and `e_i` leaves `B_b`. -/
private theorem reach_inside_cut_excursion {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} (hsc : H_dir.IsStronglyConnected)
    {e_o e_i : Fin H_dir.m} {B_b A_B : Finset (Fin H_dir.n)}
    (hcut : IsTwoEdgeCut (H_dir.toMultiGraph hnl) e_o e_i B_b) (hsub : B_b ⊆ A_B)
    (hsrc_o_not : H_dir.src e_o ∉ B_b) (hdst_o_in : H_dir.dst e_o ∈ B_b) :
    Relation.ReflTransGen (fun x y => x ∈ A_B ∧ y ∈ A_B ∧ H_dir.EdgeAll x y)
      (H_dir.dst e_o) (H_dir.src e_i) := by
  classical
  let R_AB := fun x y : Fin H_dir.n => x ∈ A_B ∧ y ∈ A_B ∧ H_dir.EdgeAll x y
  obtain ⟨p, hhd, hlast, hch⟩ := walk_list_of_reflTransGen (hsc (H_dir.dst e_o) (H_dir.src e_i))
  have hex_reach : ∀ (m : ℕ) (hm : m < p.length),
      (∀ k (hk : k ≤ m), p[k]'(by omega) ∈ B_b) →
      Relation.ReflTransGen R_AB (H_dir.dst e_o) (p[m]'hm) := by
    intro m
    induction m with
    | zero =>
      intro hm _
      have hp0 : p[0]'hm = H_dir.dst e_o := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hm] at hhd
        exact Option.some.inj hhd
      rw [hp0]
    | succ m ihm =>
      intro hm hall
      have hprev := ihm (by omega) (fun k hk => hall k (by omega))
      exact hprev.tail ⟨hsub (hall m (by omega)), hsub (hall (m + 1) le_rfl), hch m hm⟩
  by_cases hall : ∀ k (hk : k < p.length), p[k]'hk ∈ B_b
  · have hne_p : 0 < p.length := by cases p <;> simp at hhd ⊢
    have hplast : p[p.length - 1]'(by omega) = H_dir.src e_i := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    rw [← hplast]
    exact hex_reach (p.length - 1) (by omega) (fun k hk => hall k (by omega))
  · push Not at hall
    let k₀ := Nat.find hall
    obtain ⟨hk0_lt, hk0_not⟩ := Nat.find_spec hall
    have hk0_pos : 0 < k₀ := by
      by_contra h0
      have h0' : k₀ = 0 := by omega
      have hp0 : p[0]'(by omega) = H_dir.dst e_o := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhd
        exact Option.some.inj hhd
      have hnot0 : p[0]'(by omega) ∉ B_b := by
        have hEq : p[k₀]'hk0_lt = p[0]'(by omega) := by congr 1
        rwa [← hEq]
      exact hnot0 (hp0 ▸ hdst_o_in)
    have hbef : ∀ j (hj : j ≤ k₀ - 1), p[j]'(by omega) ∈ B_b := fun j hj => by
      by_contra hnot
      exact Nat.find_min hall (by omega : j < k₀) ⟨by omega, hnot⟩
    obtain ⟨e_out, hse, hde⟩ := hch (k₀ - 1) (by omega)
    have hde_eq : p[k₀ - 1 + 1]'(by omega) = p[k₀]'hk0_lt := by congr 1; omega
    have hcr_out : (H_dir.toMultiGraph hnl).Crosses B_b e_out :=
      toMultiGraph_crosses_iff.mpr (Or.inl ⟨hse.symm ▸ hbef (k₀ - 1) le_rfl,
        by rw [hde, hde_eq]; exact hk0_not⟩)
    have he_eq : e_out = e_i := by
      rcases (hcut.2.2.2 e_out).mp hcr_out with h | h
      · exact absurd (h ▸ hse.symm ▸ hbef (k₀ - 1) le_rfl) hsrc_o_not
      · exact h
    have hpk : p[k₀ - 1]'(by omega) = H_dir.src e_i := hse.symm.trans (he_eq ▸ rfl)
    rw [← hpk]
    exact hex_reach (k₀ - 1) (by omega) hbef

/-- **Step 3 (`L(K_i)` Feedback-Shortcut Direction Lemma):** Suppose `A_B` is a 2-edge-cut of
`H = splitGraph M` on which `H_dir` is acyclic, and `K_i ⊆ A_B`. If `b*` is an incident cactus
cycle of `i` whose excursion side `C_{b*}` contains `A_Qᶜ`, then the shortcut arc `a*` of `b*` in
`L(K_i)` is a **size-1 feedback arc** of `L(K_i)`. -/
theorem localDigraph_feedback_shortcut_of_excursion_contains_compl {H_dir : MultiDigraph}
    {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e} {Q_dir : MultiDigraph}
    {comp : Fin H_dir.n → Fin Q_dir.n} {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    {hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap} {hsc : H_dir.IsStronglyConnected}
    {T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)} {i : Fin Q_dir.n} {L : MultiDigraph}
    (hL : LocalDigraphSpec hQ hsc T i L)
    {A_B : Finset (Fin H_dir.n)}
    (hacyc : Relation.Acyclic (fun x y => x ∈ A_B ∧ y ∈ A_B ∧ H_dir.EdgeAll x y))
    {A_Q : Finset (Fin Q_dir.n)}
    (hmem_AQ : ∀ x : Fin H_dir.n, x ∈ A_B ↔ comp x ∈ A_Q)
    (hiA : i ∈ A_Q)
    {b_star q_os q_is : Fin Q_dir.m} {C_star : Finset (Fin Q_dir.n)}
    (hb_nt : ¬T.IsTreeEdge b_star)
    (hco_s : cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hsc))
      (hQ.threeEdgeConn_trivial hsc) T q_os = b_star)
    (hci_s : cactusCycId (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hsc))
      (hQ.threeEdgeConn_trivial hsc) T q_is = b_star)
    (hso_s : Q_dir.src q_os = i) (hdi_s : Q_dir.dst q_is = i)
    (hcut_s : IsTwoEdgeCut (Q_dir.toMultiGraph hQ.no_loop) q_os q_is C_star) (hi_not_s : i ∉ C_star)
    (hcompl_sub : (Finset.univ \ A_Q) ⊆ C_star) :
    ∃ a_star : Fin L.m, hL.arcKind a_star = Sum.inr b_star ∧ IsFeedbackArc L a_star := by
  classical
  have hscQ : Q_dir.IsStronglyConnected := hQ.stronglyConnected hsc
  have h2Q : (Q_dir.toMultiGraph hQ.no_loop).IsTwoEdgeConnected :=
    isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  have htriv : ∀ u v, (Q_dir.toMultiGraph hQ.no_loop).ThreeEdgeConn u v → u = v :=
    hQ.threeEdgeConn_trivial hsc
  have hi_cyc_s : i ∈ cactusCycVerts h2Q htriv T b_star :=
    hco_s ▸ mem_cactusCycVerts_of_inc h2Q htriv T q_os i (Or.inl hso_s)
  obtain ⟨a_star, ha_star⟩ := hL.shortcut_surj b_star hb_nt hi_cyc_s
  refine ⟨a_star, ha_star, ⟨fun u huu => ?_⟩⟩
  let R_AB := fun x y : Fin H_dir.n => x ∈ A_B ∧ y ∈ A_B ∧ H_dir.EdgeAll x y
  have hmap_arc : ∀ {x y : Fin L.n}, L.EdgeWithout a_star x y →
      Relation.TransGen R_AB (hL.vMap x) (hL.vMap y) := by
    rintro x y ⟨a, hne_a, rfl, rfl⟩
    have hxAB : hL.vMap (L.src a) ∈ A_B :=
      (hmem_AQ _).mpr (by rw [(hL.vMap_range _).mpr ⟨L.src a, rfl⟩]; exact hiA)
    have hyAB : hL.vMap (L.dst a) ∈ A_B :=
      (hmem_AQ _).mpr (by rw [(hL.vMap_range _).mpr ⟨L.dst a, rfl⟩]; exact hiA)
    cases hka : hL.arcKind a with
    | inl e =>
      obtain ⟨hse, hde⟩ := hL.internal_spec a e hka
      exact .single ⟨hxAB, hyAB, e, hse.symm, hde.symm⟩
    | inr b =>
      have hb_ne : b ≠ b_star := fun h => hne_a (hL.shortcut_inj a a_star b hka (h ▸ ha_star))
      obtain ⟨_, q_o, q_i, hne_oi, hco, hci, hso_v, hdi_v⟩ := hL.shortcut_spec a b hka
      have hso : Q_dir.src q_o = i := by
        rw [hQ.src_eq, ← hso_v]; exact (hL.vMap_range _).mpr ⟨L.src a, rfl⟩
      have hdi : Q_dir.dst q_i = i := by
        rw [hQ.dst_eq, ← hdi_v]; exact (hL.vMap_range _).mpr ⟨L.dst a, rfl⟩
      obtain ⟨C₀, hcut0⟩ :=
        (isTwoEdgeCut_cactus_iff_cycId_eq h2Q htriv T q_o q_i hne_oi).mpr (hco.trans hci.symm)
      obtain ⟨C_b, hcut_b, hi_not_b⟩ :
          ∃ C_b, IsTwoEdgeCut (Q_dir.toMultiGraph hQ.no_loop) q_o q_i C_b ∧ i ∉ C_b := by
        by_cases hi0 : i ∈ C₀
        · exact ⟨Finset.univ \ C₀, hcut0.compl, fun h => (Finset.mem_sdiff.mp h).2 hi0⟩
        · exact ⟨C₀, hcut0, hi0⟩
      have hdisj := disjoint_cactus_excursions h2Q htriv T hb_ne hco hco_s hci_s
        hso hso_s hdi_s hcut_b hi_not_b hcut_s hi_not_s
      have hCb_sub_AQ : C_b ⊆ A_Q := by
        intro z hz; by_contra hzA
        exact Finset.disjoint_left.mp hdisj hz
          (hcompl_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzA⟩))
      obtain ⟨B_b, hmem_Bb, hcut_Bb⟩ := hQ.isTwoEdgeCut_pullback hcut_b
      have hBb_sub : B_b ⊆ A_B := fun z hz => (hmem_AQ z).mpr (hCb_sub_AQ ((hmem_Bb z).mp hz))
      have hsrc_o_not : H_dir.src (edgeMap q_o) ∉ B_b := by
        rw [hmem_Bb, ← hQ.src_eq, hso]; exact hi_not_b
      have hdst_o_Bb : H_dir.dst (edgeMap q_o) ∈ B_b := by
        have hcr_o := toMultiGraph_crosses_iff.mp ((hcut_b.2.2.2 q_o).mpr (Or.inl rfl))
        rw [hmem_Bb, ← hQ.dst_eq]
        rcases hcr_o with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (hso ▸ h1) hi_not_b
        · exact h2
      have hsrc_i_Bb : H_dir.src (edgeMap q_i) ∈ B_b := by
        have hcr_i := toMultiGraph_crosses_iff.mp ((hcut_b.2.2.2 q_i).mpr (Or.inr rfl))
        rw [hmem_Bb, ← hQ.src_eq]
        rcases hcr_i with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd (hdi ▸ h2) hi_not_b
      have hwalk_Bb := reach_inside_cut_excursion hsc hcut_Bb hBb_sub
        hsrc_o_not hdst_o_Bb
      have h1 : R_AB (hL.vMap (L.src a)) (H_dir.dst (edgeMap q_o)) :=
        ⟨hxAB, hBb_sub hdst_o_Bb, edgeMap q_o, hso_v.symm, rfl⟩
      have h2 : R_AB (H_dir.src (edgeMap q_i)) (hL.vMap (L.dst a)) :=
        ⟨hBb_sub hsrc_i_Bb, hyAB, edgeMap q_i, rfl, hdi_v.symm⟩
      exact Relation.TransGen.head h1 (Relation.TransGen.tail' hwalk_Bb h2)
  have hmap_tr : ∀ {x y : Fin L.n}, Relation.TransGen (L.EdgeWithout a_star) x y →
      Relation.TransGen R_AB (hL.vMap x) (hL.vMap y) := by
    intro x y h
    induction h with
    | single h => exact hmap_arc h
    | tail _ h ih => exact ih.trans (hmap_arc h)
  exact hacyc.irrefl (hL.vMap u) (hmap_tr huu)

/-- Given `i ∈ A_Q` and a 2-edge-cut `A_Q` of `Q`, there exists an incident cactus cycle `b*` of
`i` whose excursion side `C_{b*}` contains `Finset.univ \ A_Q`. -/
theorem exists_incident_cycle_covering_compl {Q_dir : MultiDigraph}
    {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e} (hscQ : Q_dir.IsStronglyConnected)
    (htriv : ∀ u v, (Q_dir.toMultiGraph hnl).ThreeEdgeConn u v → u = v)
    (T : DFSTree (Q_dir.toMultiGraph hnl))
    {q_s q_t : Fin Q_dir.m} {A_Q : Finset (Fin Q_dir.n)}
    (hcutQ : IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q_s q_t A_Q)
    {i : Fin Q_dir.n} (hiA : i ∈ A_Q) :
    let h2Q := isTwoEdgeConnected_toMultiGraph hnl hscQ
    ∃ b_star q_os q_is : Fin Q_dir.m, ∃ C_star : Finset (Fin Q_dir.n),
      ¬T.IsTreeEdge b_star ∧
      cactusCycId h2Q htriv T q_os = b_star ∧ cactusCycId h2Q htriv T q_is = b_star ∧
      Q_dir.src q_os = i ∧ Q_dir.dst q_is = i ∧
      IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q_os q_is C_star ∧ i ∉ C_star ∧
      (Finset.univ \ A_Q) ⊆ C_star := by
  classical
  have h2Q := isTwoEdgeConnected_toMultiGraph hnl hscQ
  have hex_z : ∃ z₀, z₀ ∉ A_Q := by
    by_contra hall; push Not at hall
    exact hcutQ.2.1 (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨z₀, hz0⟩ := hex_z
  obtain ⟨p, hhd, hlast, hch⟩ := walk_list_of_reflTransGen (hscQ i z₀)
  have hne_p : 0 < p.length := by cases p <;> simp at hhd ⊢
  let idxSet : Finset (Fin p.length) := Finset.univ.filter fun k => p[k.val]'k.isLt = i
  have h0_mem : (⟨0, hne_p⟩ : Fin p.length) ∈ idxSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne_p] at hhd
    exact Option.some.inj hhd
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image idxSet Fin.val ⟨⟨0, hne_p⟩, h0_mem⟩
  have hpk : p[k.val]'k.isLt = i := (Finset.mem_filter.mp hk_mem).2
  have hk_lt : k.val + 1 < p.length := by
    by_contra hge
    have heq : k.val = p.length - 1 := by omega
    have hplast : p[p.length - 1]'(by omega) = z₀ := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    have hEq : p[k.val]'k.isLt = p[p.length - 1]'(by omega) := by congr 1
    exact hz0 (by rw [← hplast, ← hEq, hpk]; exact hiA)
  obtain ⟨q₁, hsq1, hdq1⟩ := hch k.val hk_lt
  have hsq1' : Q_dir.src q₁ = i := hsq1.trans hpk
  obtain ⟨b_star, hb_def⟩ : ∃ b, cactusCycId h2Q htriv T q₁ = b := ⟨_, rfl⟩
  have hb_nt : ¬T.IsTreeEdge b_star := hb_def ▸ cactusCycId_not_treeEdge h2Q htriv T q₁
  have hi_cyc : i ∈ cactusCycVerts h2Q htriv T b_star :=
    hb_def ▸ mem_cactusCycVerts_of_inc h2Q htriv T q₁ i (Or.inl hsq1')
  obtain ⟨q_os, q_is, hne_oi, hco, hci, hso, hdi, huniq⟩ :=
    cactusCycVerts_unique_in_out hscQ htriv T hb_nt hi_cyc
  have hq1_eq : q₁ = q_os := by
    rcases huniq q₁ hb_def (Or.inl hsq1') with h | h
    · exact h
    · exfalso; rw [h] at hsq1'; exact hnl q_is (hsq1'.trans hdi.symm)
  obtain ⟨C₀, hcut0⟩ :=
    (isTwoEdgeCut_cactus_iff_cycId_eq h2Q htriv T q_os q_is hne_oi).mpr (hco.trans hci.symm)
  obtain ⟨C_star, hcut_s, hi_not_s⟩ :
      ∃ C_star, IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q_os q_is C_star ∧ i ∉ C_star := by
    by_cases hi0 : i ∈ C₀
    · exact ⟨Finset.univ \ C₀, hcut0.compl, fun h => (Finset.mem_sdiff.mp h).2 hi0⟩
    · exact ⟨C₀, hcut0, hi0⟩
  have hstay : ∀ m (hm : m < p.length), k.val + 1 ≤ m → p[m]'hm ∈ C_star := by
    intro m
    induction m with
    | zero => intro _ hle; omega
    | succ m ihm =>
      intro hm hle
      by_cases hm_eq : m = k.val
      · subst hm_eq
        have hcr := toMultiGraph_crosses_iff.mp ((hcut_s.2.2.2 q_os).mpr (Or.inl rfl))
        have hdst_mem : Q_dir.dst q_os ∈ C_star := by
          rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (hso ▸ h1) hi_not_s
          · exact h2
        rw [← hq1_eq, hdq1] at hdst_mem; exact hdst_mem
      · have hprev := ihm (by omega) (by omega)
        obtain ⟨em, hsem, hdem⟩ := hch m hm
        have hm_ne_i : p[m]'(by omega) ≠ i := fun h => by
          have := hk_max ⟨m, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only at this; omega
        have hm1_ne_i : p[m + 1]'hm ≠ i := fun h => by
          have := hk_max ⟨m + 1, hm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only at this; omega
        have hne_os : em ≠ q_os := fun h => hm_ne_i (hsem.symm.trans (h ▸ hso))
        have hne_is : em ≠ q_is := fun h => hm1_ne_i (hdem.symm.trans (h ▸ hdi))
        by_contra hnot
        have hcr : (Q_dir.toMultiGraph hnl).Crosses C_star em :=
          toMultiGraph_crosses_iff.mpr (Or.inl ⟨hsem.symm ▸ hprev, hdem.symm ▸ hnot⟩)
        rcases (hcut_s.2.2.2 em).mp hcr with h | h
        · exact hne_os h
        · exact hne_is h
  have hz0_in : z₀ ∈ C_star := by
    have hplast : p[p.length - 1]'(by omega) = z₀ := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    rw [← hplast]
    exact hstay (p.length - 1) (by omega) (by omega)
  have hcompl_sub : (Finset.univ \ A_Q) ⊆ C_star := by
    rcases cut_dichotomy_at_vertex h2Q hso hdi hcut_s hcutQ hiA with h | h
    · exact h
    · exact absurd (h hz0_in) hz0
  exact ⟨b_star, q_os, q_is, C_star, hb_nt, hco, hci, hso, hdi, hcut_s, hi_not_s, hcompl_sub⟩

/-! ### Step 4: Witness soundness for trivial quotient, missing shortcut, and sink cycle -/

private theorem push_cut_to_quotient {H_dir : MultiDigraph} {hnl : ∀ e, H_dir.src e ≠ H_dir.dst e}
    {Q_dir : MultiDigraph} {comp : Fin H_dir.n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin H_dir.m}
    (hQ : IsQuotientGraph H_dir hnl Q_dir comp edgeMap) (hsc : H_dir.IsStronglyConnected)
    {e₁ e₂ : Fin H_dir.m} {A_B : Finset (Fin H_dir.n)}
    (hcutH : IsTwoEdgeCut (H_dir.toMultiGraph hnl) e₁ e₂ A_B) :
    ∃ (q₁ q₂ : Fin Q_dir.m) (A_Q : Finset (Fin Q_dir.n)),
      edgeMap q₁ = e₁ ∧ edgeMap q₂ = e₂ ∧
      (∀ x : Fin H_dir.n, x ∈ A_B ↔ comp x ∈ A_Q) ∧
      IsTwoEdgeCut (Q_dir.toMultiGraph hQ.no_loop) q₁ q₂ A_Q := by
  classical
  have h2H := isTwoEdgeConnected_toMultiGraph hnl hsc
  have hAB_closed : ∀ x y, comp x = comp y → (x ∈ A_B ↔ y ∈ A_B) := fun x y hxy =>
    (threeEdgeConn_iff_forall_cut h2H x y).mp ((hQ.comp_eq_iff x y).mp hxy) e₁ e₂ A_B hcutH
  have hdiff : ∀ e, (H_dir.toMultiGraph hnl).Crosses A_B e →
      comp (H_dir.src e) ≠ comp (H_dir.dst e) := by
    intro e hcr h
    rcases toMultiGraph_crosses_iff.mp hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ((hAB_closed _ _ h).mp h1)
    · exact h1 ((hAB_closed _ _ h).mpr h2)
  obtain ⟨q₁, hq1⟩ := (hQ.edgeMap_range e₁).mp (hdiff e₁ ((hcutH.2.2.2 e₁).mpr (Or.inl rfl)))
  obtain ⟨q₂, hq2⟩ := (hQ.edgeMap_range e₂).mp (hdiff e₂ ((hcutH.2.2.2 e₂).mpr (Or.inr rfl)))
  let A_Q : Finset (Fin Q_dir.n) := A_B.image comp
  have hmem : ∀ x : Fin H_dir.n, x ∈ A_B ↔ comp x ∈ A_Q := fun x => by
    simp only [A_Q, Finset.mem_image]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨w, hw, hwx⟩ => (hAB_closed w x hwx).mp hw⟩
  obtain ⟨⟨x₀, hx0⟩, hprop, hne12, hcr_iff⟩ := hcutH
  have hex_not : ∃ y₀, y₀ ∉ A_B := by
    by_contra hall; push Not at hall; exact hprop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨y₀, hy0⟩ := hex_not
  refine ⟨q₁, q₂, A_Q, hq1, hq2, hmem, ⟨comp x₀, (hmem x₀).mp hx0⟩,
    fun huniv => hy0 ((hmem y₀).mpr (huniv ▸ Finset.mem_univ _)),
    fun h => hne12 (hq1.symm.trans (congrArg edgeMap h |>.trans hq2)), fun q => ?_⟩
  have hcr_eq : (Q_dir.toMultiGraph hQ.no_loop).Crosses A_Q q ↔
      (H_dir.toMultiGraph hnl).Crosses A_B (edgeMap q) := by
    rw [toMultiGraph_crosses_iff, toMultiGraph_crosses_iff, hQ.src_eq, hQ.dst_eq, ← hmem, ← hmem]
  rw [hcr_eq, hcr_iff (edgeMap q), ← hq1, ← hq2]
  exact ⟨fun h => h.elim (fun h1 => Or.inl (hQ.edgeMap_inj h1))
      (fun h2 => Or.inr (hQ.edgeMap_inj h2)),
    fun h => h.elim (fun h1 => Or.inl (congrArg edgeMap h1))
      (fun h2 => Or.inr (congrArg edgeMap h2))⟩

private theorem not_interior_of_not_mem_splitCutSet {G : Graph} {C : List (Fin G.n)}
    {M : MultiDigraph} (hMn : M.n = C.length) {s t : Fin M.n}
    {A_B : Finset (Fin (splitDigraph M).n)}
    (hmem_in : ∀ v : Fin M.n, splitIn M v ∈ A_B ↔
      C[v.val]'(hMn ▸ v.isLt) ∈ (weakSuperbubbleComponent (toDigraph G)
        (C[s.val]'(hMn ▸ s.isLt)) (C[t.val]'(hMn ▸ t.isLt))).verts ∧ v ≠ s)
    (hmem_out : ∀ v : Fin M.n, splitOut M v ∈ A_B ↔
      C[v.val]'(hMn ▸ v.isLt) ∈ (weakSuperbubbleComponent (toDigraph G)
        (C[s.val]'(hMn ▸ s.isLt)) (C[t.val]'(hMn ▸ t.isLt))).verts ∧ v ≠ t)
    {x : Fin (splitDigraph M).n} (hx_not : x ∉ A_B)
    (hmemB : C[x.val / 2]'(by have := x.isLt; dsimp [splitDigraph] at this; omega) ∈
      (weakSuperbubbleComponent (toDigraph G)
        (C[s.val]'(hMn ▸ s.isLt)) (C[t.val]'(hMn ▸ t.isLt))).verts) :
    x.val / 2 = s.val ∨ x.val / 2 = t.val := by
  let v : Fin M.n := ⟨x.val / 2, by have := x.isLt; simp only [splitDigraph_n] at this; omega⟩
  by_cases hev : x.val % 2 = 0
  · have hxeq : x = splitIn M v := Fin.ext (by simp only [splitIn_val, v]; omega)
    left; by_contra hvs
    exact hx_not (hxeq ▸ (hmem_in v).mpr ⟨hmemB, fun h => hvs (congrArg Fin.val h)⟩)
  · have hxeq : x = splitOut M v := Fin.ext (by simp only [splitOut_val, v]; omega)
    right; by_contra hvt
    exact hx_not (hxeq ▸ (hmem_out v).mpr ⟨hmemB, fun h => hvt (congrArg Fin.val h)⟩)

/-- **Step 4a (Trivial quotient `Q_dir.n = 1`):** If `splitGraph M` is a single 3-ECC
(`Q_dir.n = 1`), no weak superbubble exists in `C` at all, so any `rLoc : Fin C.length` is a valid
witness. -/
theorem isNotInteriorWitness_of_trivial_quotient {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {Q_dir : MultiDigraph} {comp : Fin (splitDigraph M).n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin (splitDigraph M).m}
    (hQ : IsQuotientGraph (splitDigraph M) (splitDigraph_no_loop M) Q_dir comp edgeMap)
    (hQ1 : Q_dir.n = 1) (rLoc : Fin C.length) :
    IsNotInteriorWitness G C rLoc := by
  intro s t hne hws _
  exfalso
  let s' : Fin M.n := ⟨s.val, hMn.symm ▸ s.isLt⟩
  let t' : Fin M.n := ⟨t.val, hMn.symm ▸ t.isLt⟩
  have hne' : s' ≠ t' := fun h => hne (Fin.ext (by simpa [s', t'] using congrArg Fin.val h))
  obtain ⟨A_B, _, _, hcutH, _⟩ := splitCutSet_of_weakSuperbubble hC_nd hMn hM_adj hne' hws
  obtain ⟨_, _, A_Q, _, _, _, hcutQ⟩ := push_cut_to_quotient hQ hscH hcutH
  obtain ⟨⟨a, ha⟩, hne_u, _, _⟩ := hcutQ
  apply hne_u
  ext x
  have hx_lt : x.val < Q_dir.n := x.isLt
  have ha_lt : a.val < Q_dir.n := a.isLt
  have hxa : x = a := Fin.ext (by omega)
  simp [hxa, ha]

/-- **Step 4b (Missing Shortcut Feedback Arc):** If 3-ECC `i` has no shortcut feedback arc in
`L(K_i)`, then for any split vertex `x` with `comp x = i`, `x.val / 2` is a valid non-interior
witness for `C`. -/
theorem isNotInteriorWitness_of_no_shortcut_feedback {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {Q_dir : MultiDigraph} {comp : Fin (splitDigraph M).n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin (splitDigraph M).m}
    (hQ : IsQuotientGraph (splitDigraph M) (splitDigraph_no_loop M) Q_dir comp edgeMap)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop)) {i : Fin Q_dir.n} {L : MultiDigraph}
    (hL : LocalDigraphSpec hQ hscH T i L)
    (hno_fb : ∀ (a : Fin L.m) (b : Fin Q_dir.m), hL.arcKind a = Sum.inr b → ¬IsFeedbackArc L a)
    {x : Fin (splitDigraph M).n} (hx : comp x = i) :
    IsNotInteriorWitness G C
      ⟨x.val / 2, by have := x.isLt; simp only [splitDigraph_n] at this; omega⟩ := by
  intro s t hne hws hr
  let s' : Fin M.n := ⟨s.val, hMn.symm ▸ s.isLt⟩
  let t' : Fin M.n := ⟨t.val, hMn.symm ▸ t.isLt⟩
  have hne' : s' ≠ t' := fun h => hne (Fin.ext (by simpa [s', t'] using congrArg Fin.val h))
  obtain ⟨A_B, hmem_in, hmem_out, hcutH, hacyc⟩ :=
    splitCutSet_of_weakSuperbubble hC_nd hMn hM_adj hne' hws
  obtain ⟨_, _, A_Q, _, _, hmem_AQ, hcutQ⟩ := push_cut_to_quotient hQ hscH hcutH
  have hi_not_AQ : i ∉ A_Q := by
    intro hiA
    obtain ⟨b_star, q_os, q_is, C_star, hb_nt, hco, hci, hso, hdi, hcut_s, hi_not_s, hcompl⟩ :=
      exists_incident_cycle_covering_compl (hQ.stronglyConnected hscH)
        (hQ.threeEdgeConn_trivial hscH) T hcutQ hiA
    obtain ⟨a_star, ha_star, hfb⟩ := localDigraph_feedback_shortcut_of_excursion_contains_compl
      hL hacyc hmem_AQ hiA hb_nt hco hci hso hdi hcut_s hi_not_s hcompl
    exact hno_fb a_star b_star ha_star hfb
  have hx_not : x ∉ A_B := fun hm => hi_not_AQ (hx ▸ (hmem_AQ x).mp hm)
  rcases not_interior_of_not_mem_splitCutSet hMn hmem_in hmem_out hx_not hr with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem cactusCycVerts_mem_of_disjoint_cut {Q_dir : MultiDigraph}
    {hnl : ∀ e, Q_dir.src e ≠ Q_dir.dst e}
    (h2Q : (Q_dir.toMultiGraph hnl).IsTwoEdgeConnected)
    (htriv : ∀ u v, (Q_dir.toMultiGraph hnl).ThreeEdgeConn u v → u = v)
    (T : DFSTree (Q_dir.toMultiGraph hnl)) {b q_s q_t : Fin Q_dir.m} {A_Q : Finset (Fin Q_dir.n)}
    (hcutQ : IsTwoEdgeCut (Q_dir.toMultiGraph hnl) q_s q_t A_Q)
    (hne_s : cactusCycId h2Q htriv T q_s ≠ b) (hne_t : cactusCycId h2Q htriv T q_t ≠ b)
    {v : Fin Q_dir.n} (hv : v ∈ cactusCycVerts h2Q htriv T b) :
    v ∈ A_Q ↔ T.hiEp b ∈ A_Q := by
  suffices ∀ n (u : Fin Q_dir.n), T.tin u = n → u ∈ cactusCycVerts h2Q htriv T b →
      (u ∈ A_Q ↔ T.hiEp b ∈ A_Q) from this (T.tin v) v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u htin hu
    rcases (mem_cactusCycVerts_iff h2Q htriv T b u).mp hu with rfl | ⟨hu_nr, hu_up⟩
    · exact Iff.rfl
    · have hpe_cyc : cactusCycId h2Q htriv T (T.parentEdge u) = b := by
        rw [cactusCycId_parentEdge h2Q htriv T hu_nr, hu_up]
      have hne1 : T.parentEdge u ≠ q_s := fun h => hne_s (h ▸ hpe_cyc)
      have hne2 : T.parentEdge u ≠ q_t := fun h => hne_t (h ▸ hpe_cyc)
      have hnot_cr : ¬(Q_dir.toMultiGraph hnl).Crosses A_Q (T.parentEdge u) := fun hcr =>
        ((hcutQ.2.2.2 (T.parentEdge u)).mp hcr).elim hne1 hne2
      have hpar_same : u ∈ A_Q ↔ T.parent u ∈ A_Q := by
        have hpj := toMultiGraph_joins_iff.mp (T.parent_props u hu_nr).2.2
        rw [toMultiGraph_crosses_iff] at hnot_cr
        rcases hpj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hnot_cr; tauto
        · rw [h1, h2] at hnot_cr; tauto
      have hpar_mem : T.parent u ∈ cactusCycVerts h2Q htriv T b := by
        have hpj := toMultiGraph_joins_iff.mp (T.parent_props u hu_nr).2.2
        have hinc : Q_dir.src (T.parentEdge u) = T.parent u ∨
            Q_dir.dst (T.parentEdge u) = T.parent u := by
          rcases hpj with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        exact hpe_cyc ▸ mem_cactusCycVerts_of_inc h2Q htriv T (T.parentEdge u) (T.parent u) hinc
      have hpar_lt : T.tin (T.parent u) < n := by
        rw [← htin]; exact (T.parent_props u hu_nr).1
      exact hpar_same.trans (ih (T.tin (T.parent u)) hpar_lt (T.parent u) rfl hpar_mem)

/-- Helper for Step 4c Case 2: `splitOut M t'` reaches `splitIn M s'` without crossing `{black s',
e_star}` whenever both endpoints of `e_star` lie in `A_B`. -/
private theorem reachWithout_splitOut_splitIn {M : MultiDigraph}
    (hscH : (splitDigraph M).IsStronglyConnected)
    {s' t' : Fin M.n} {e_star : Fin (splitDigraph M).m} {A_B : Finset (Fin (splitDigraph M).n)}
    (hcutH : IsTwoEdgeCut (splitGraph M) (splitBlackEdge M s') (splitBlackEdge M t') A_B)
    (hsout_in : splitOut M s' ∈ A_B) (htout_not : splitOut M t' ∉ A_B)
    (htin_in : splitIn M t' ∈ A_B) (hsrc_AB : (splitDigraph M).src e_star ∈ A_B) :
    ((splitDigraph M).toMultiGraph (splitDigraph_no_loop M)).ReachWithout
      {splitBlackEdge M s', e_star} (splitOut M t') (splitIn M s') := by
  classical
  obtain ⟨w, hhd, hlast, hch⟩ := walk_list_of_reflTransGen (hscH (splitOut M t') (splitIn M s'))
  have hwalk_out : ∀ m (hm : m < w.length), (∀ k (hk : k ≤ m), w[k]'(by omega) ∉ A_B) →
      ((splitDigraph M).toMultiGraph (splitDigraph_no_loop M)).ReachWithout
        {splitBlackEdge M s', e_star} (splitOut M t') (w[m]'hm) := by
    intro m
    induction m with
    | zero =>
      intro hm _
      have hw0 : w[0]'hm = splitOut M t' := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hm] at hhd
        exact Option.some.inj hhd
      rw [hw0]; exact .refl
    | succ m ihm =>
      intro hm hall
      have hprev := ihm (by omega) (fun k hk => hall k (by omega))
      obtain ⟨em, hsem, hdem⟩ := hch m hm
      have hne1 : em ≠ splitBlackEdge M s' := fun h => by
        have := hall (m + 1) le_rfl
        rw [← hdem, h, splitDigraph_dst_black] at this
        exact this hsout_in
      have hne2 : em ≠ e_star := fun h => by
        have := hall m (by omega)
        rw [← hsem, h] at this
        exact this hsrc_AB
      have hnot_f : em ∉ ({splitBlackEdge M s', e_star} : Finset (Fin (splitDigraph M).m)) := by
        simp [hne1, hne2]
      exact hprev.tail ⟨em, hnot_f, toMultiGraph_joins_iff.mpr (Or.inl ⟨hsem, hdem⟩)⟩
  by_cases hall : ∀ k (hk : k < w.length), w[k]'hk ∉ A_B
  · have hne_w : 0 < w.length := by cases w <;> simp at hhd ⊢
    have hwlast : w[w.length - 1]'(by omega) = splitIn M s' := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    rw [← hwlast]
    exact hwalk_out (w.length - 1) (by omega) (fun k hk => hall k (by omega))
  · push Not at hall
    let k₀ := Nat.find hall
    obtain ⟨hk0_lt, hk0_in⟩ := Nat.find_spec hall
    have hk0_pos : 0 < k₀ := by
      by_contra h0
      have h0' : k₀ = 0 := by omega
      have hw0 : w[0]'(by omega) = splitOut M t' := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhd
        exact Option.some.inj hhd
      have hEq : w[k₀]'hk0_lt = w[0]'(by omega) := by congr 1
      rw [hEq, hw0] at hk0_in
      exact htout_not hk0_in
    have hbef : ∀ j (hj : j ≤ k₀ - 1), w[j]'(by omega) ∉ A_B := fun j hj => by
      by_contra hm; exact Nat.find_min hall (by omega : j < k₀) ⟨by omega, hm⟩
    obtain ⟨e_in, hse, hde⟩ := hch (k₀ - 1) (by omega)
    have hde_eq : w[k₀ - 1 + 1]'(by omega) = w[k₀]'hk0_lt := by congr 1; omega
    have hcr_in : (splitGraph M).Crosses A_B e_in := by
      change ((splitDigraph M).src e_in ∈ A_B ∧ (splitDigraph M).dst e_in ∉ A_B) ∨
        ((splitDigraph M).src e_in ∉ A_B ∧ (splitDigraph M).dst e_in ∈ A_B)
      exact Or.inr ⟨hse.symm ▸ hbef (k₀ - 1) le_rfl, by rw [hde, hde_eq]; exact hk0_in⟩
    have he_eq : e_in = splitBlackEdge M s' := by
      rcases (hcutH.2.2.2 e_in).mp hcr_in with h | h
      · exact h
      · exfalso
        exact hbef (k₀ - 1) le_rfl (hse ▸ h ▸ splitDigraph_src_black M t' ▸ htin_in)
    have hwk : w[k₀ - 1]'(by omega) = splitIn M s' :=
      hse.symm.trans (by rw [he_eq, splitDigraph_src_black])
    rw [← hwk]
    exact hwalk_out (k₀ - 1) (by omega) hbef

/-- **Step 4c (Sink Cycle Witness):** Suppose every 3-ECC `i : Fin Q_dir.n` has a local shortcut
digraph `L_i` whose unique feedback shortcut arc points to cycle `ptr i`, and `b_star` is a sink
cycle (`¬T.IsTreeEdge b_star`, `∀ x ∈ cactusCycVerts b_star, ptr x = b_star`). Then
`r* := ((splitDigraph M).dst (edgeMap b_star)).val / 2` is a valid non-interior witness for `C`. -/
theorem isNotInteriorWitness_of_sink_cycle {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    {M : MultiDigraph} (hMn : M.n = C.length)
    (hM_adj : ∀ a b : Fin M.n,
      M.EdgeAll a b ↔ (toDigraph G).Adj (C[a.val]'(hMn ▸ a.isLt)) (C[b.val]'(hMn ▸ b.isLt)))
    (hscH : (splitDigraph M).IsStronglyConnected)
    {Q_dir : MultiDigraph} {comp : Fin (splitDigraph M).n → Fin Q_dir.n}
    {edgeMap : Fin Q_dir.m → Fin (splitDigraph M).m}
    (hQ : IsQuotientGraph (splitDigraph M) (splitDigraph_no_loop M) Q_dir comp edgeMap)
    (T : DFSTree (Q_dir.toMultiGraph hQ.no_loop))
    (L_of : Fin Q_dir.n → MultiDigraph)
    (hL_of : ∀ i : Fin Q_dir.n, LocalDigraphSpec hQ hscH T i (L_of i))
    (ptr : Fin Q_dir.n → Fin Q_dir.m)
    (hptr_fb : ∀ i : Fin Q_dir.n, ∃ a : Fin (L_of i).m,
      (hL_of i).arcKind a = Sum.inr (ptr i) ∧ IsFeedbackArc (L_of i) a)
    {b_star : Fin Q_dir.m} (hb_nt : ¬T.IsTreeEdge b_star)
    (hsink : ∀ x ∈ cactusCycVerts
      (isTwoEdgeConnected_toMultiGraph hQ.no_loop (hQ.stronglyConnected hscH))
      (hQ.threeEdgeConn_trivial hscH) T b_star, ptr x = b_star) :
    IsNotInteriorWitness G C
      ⟨((splitDigraph M).dst (edgeMap b_star)).val / 2,
        by have hlt : ((splitDigraph M).dst (edgeMap b_star)).val < 2 * M.n :=
             ((splitDigraph M).dst (edgeMap b_star)).isLt
           omega⟩ := by
  classical
  have hscQ : Q_dir.IsStronglyConnected := hQ.stronglyConnected hscH
  have h2Q : (Q_dir.toMultiGraph hQ.no_loop).IsTwoEdgeConnected :=
    isTwoEdgeConnected_toMultiGraph hQ.no_loop hscQ
  have htriv : ∀ u v, (Q_dir.toMultiGraph hQ.no_loop).ThreeEdgeConn u v → u = v :=
    hQ.threeEdgeConn_trivial hscH
  let e_star := edgeMap b_star
  have hdst_lt : ((splitDigraph M).dst e_star).val < 2 * M.n := ((splitDigraph M).dst e_star).isLt
  let rM : Fin M.n := ⟨((splitDigraph M).dst e_star).val / 2, by omega⟩
  let rLoc : Fin C.length := ⟨rM.val, hMn ▸ rM.isLt⟩
  intro s t hne hws hr
  let s' : Fin M.n := ⟨s.val, hMn.symm ▸ s.isLt⟩
  let t' : Fin M.n := ⟨t.val, hMn.symm ▸ t.isLt⟩
  have hne' : s' ≠ t' := fun h => hne (Fin.ext (by simpa [s', t'] using congrArg Fin.val h))
  obtain ⟨A_B, hmem_in, hmem_out, hcutH, hacyc⟩ :=
    splitCutSet_of_weakSuperbubble hC_nd hMn hM_adj hne' hws
  obtain ⟨q_s, q_t, A_Q, hqs, hqt, hmem_AQ, hcutQ⟩ := push_cut_to_quotient hQ hscH hcutH
  have hcyc_st : cactusCycId h2Q htriv T q_s = cactusCycId h2Q htriv T q_t :=
    (isTwoEdgeCut_cactus_iff_cycId_eq h2Q htriv T q_s q_t hcutQ.2.2.1).mp ⟨A_Q, hcutQ⟩
  by_cases hsame_cyc : cactusCycId h2Q htriv T q_s = b_star
  · by_contra hnot
    push Not at hnot
    obtain ⟨hrs, hrt⟩ := hnot
    have hrs' : rM ≠ s' := fun h => hrs (Fin.ext (by simpa [rM, s'] using congrArg Fin.val h))
    have hrt' : rM ≠ t' := fun h => hrt (Fin.ext (by simpa [rM, t'] using congrArg Fin.val h))
    have hru : C[rLoc] ≠ C[s] := fun h => hrs (List.nodup_iff_injective_getElem.mp hC_nd h)
    have hrv : C[rLoc] ≠ C[t] := fun h => hrt (List.nodup_iff_injective_getElem.mp hC_nd h)
    have hdst_AB : (splitDigraph M).dst e_star ∈ A_B := by
      by_cases hev : ((splitDigraph M).dst e_star).val % 2 = 0
      · have hEq : (splitDigraph M).dst e_star = splitIn M rM :=
          Fin.ext (by simp only [splitIn_val, rM]; omega)
        rw [hEq]; exact (hmem_in rM).mpr ⟨hr, hrs'⟩
      · have hEq : (splitDigraph M).dst e_star = splitOut M rM :=
          Fin.ext (by simp only [splitOut_val, rM]; omega)
        rw [hEq]; exact (hmem_out rM).mpr ⟨hr, hrt'⟩
    have hsrc_AB : (splitDigraph M).src e_star ∈ A_B := by
      by_cases he : e_star.val < M.n
      · have hEq_v : (⟨e_star.val, he⟩ : Fin M.n) = rM :=
          Fin.ext (by simp only [rM, splitDigraph_dst]; simp [he]; omega)
        have hsrc_eq : (splitDigraph M).src e_star = splitIn M rM := by
          rw [← hEq_v]; exact splitDigraph_src_black M ⟨e_star.val, he⟩
        rw [hsrc_eq]; exact (hmem_in rM).mpr ⟨hr, hrs'⟩
      · by_contra hnot_s
        have hcr : (splitGraph M).Crosses A_B e_star := by
          change ((splitDigraph M).src e_star ∈ A_B ∧ (splitDigraph M).dst e_star ∉ A_B) ∨
            ((splitDigraph M).src e_star ∉ A_B ∧ (splitDigraph M).dst e_star ∈ A_B)
          exact Or.inr ⟨hnot_s, hdst_AB⟩
        rcases (hcutH.2.2.2 e_star).mp hcr with h1 | h2
        · have := congrArg Fin.val h1; simp only [splitBlackEdge_val] at this; omega
        · have := congrArg Fin.val h2; simp only [splitBlackEdge_val] at this; omega
    have hne_sb : q_s ≠ b_star := fun h => by
      have hcr := (hcutH.2.2.2 (splitBlackEdge M s')).mpr (Or.inl rfl)
      change ((splitDigraph M).src _ ∈ A_B ∧ (splitDigraph M).dst _ ∉ A_B) ∨
        ((splitDigraph M).src _ ∉ A_B ∧ (splitDigraph M).dst _ ∈ A_B) at hcr
      rw [← hqs, h] at hcr
      rcases hcr with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hdst_AB
      · exact h1 hsrc_AB
    have hne_tb : q_t ≠ b_star := fun h => by
      have hcr := (hcutH.2.2.2 (splitBlackEdge M t')).mpr (Or.inr rfl)
      change ((splitDigraph M).src _ ∈ A_B ∧ (splitDigraph M).dst _ ∉ A_B) ∨
        ((splitDigraph M).src _ ∉ A_B ∧ (splitDigraph M).dst _ ∈ A_B) at hcr
      rw [← hqt, h] at hcr
      rcases hcr with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hdst_AB
      · exact h1 hsrc_AB
    have hcyc_sb : cactusCycId h2Q htriv T q_s = cactusCycId h2Q htriv T b_star := by
      rw [hsame_cyc, cactusCycId_backEdge h2Q htriv T hb_nt]
    obtain ⟨DQ, hcutDQ⟩ :=
      (isTwoEdgeCut_cactus_iff_cycId_eq h2Q htriv T q_s b_star hne_sb).mpr hcyc_sb
    obtain ⟨D₀, _, hcutD0⟩ := hQ.isTwoEdgeCut_pullback hcutDQ
    rw [hqs] at hcutD0
    obtain ⟨D, hcutD, hsout_D⟩ : ∃ D,
        IsTwoEdgeCut ((splitDigraph M).toMultiGraph (splitDigraph_no_loop M))
          (splitBlackEdge M s') e_star D ∧
        splitOut M s' ∈ D := by
      by_cases hs0 : splitOut M s' ∈ D₀
      · exact ⟨D₀, hcutD0, hs0⟩
      · exact ⟨Finset.univ \ D₀, hcutD0.compl, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs0⟩⟩
    have hsin_not_D : splitIn M s' ∉ D := by
      have hcr := toMultiGraph_crosses_iff.mp ((hcutD.2.2.2 (splitBlackEdge M s')).mpr (Or.inl rfl))
      rw [splitDigraph_src_black, splitDigraph_dst_black] at hcr
      rcases hcr with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd hsout_D h2
      · exact h1
    have hreach_out := reachWithout_splitOut_splitIn hscH hcutH
      ((hmem_out s').mpr ⟨Or.inl rfl, hne'⟩) (fun hm => ((hmem_out t').mp hm).2 rfl)
      ((hmem_in t').mpr ⟨Or.inr (Or.inl rfl), hne'.symm⟩) hsrc_AB
    have htout_not_D : splitOut M t' ∉ D := by
      intro hmem
      obtain ⟨e, hnot, hcr⟩ := ((splitDigraph M).toMultiGraph
        (splitDigraph_no_loop M)).exists_crossing_of_reachWithout hreach_out hmem hsin_not_D
      rcases (hcutD.2.2.2 e).mp hcr with rfl | rfl <;> simp at hnot
    have htin_not_D : splitIn M t' ∉ D := by
      intro hmem
      have hcr : ((splitDigraph M).toMultiGraph (splitDigraph_no_loop M)).Crosses D
          (splitBlackEdge M t') :=
        toMultiGraph_crosses_iff.mpr (Or.inl ⟨by rw [splitDigraph_src_black]; exact hmem,
          by rw [splitDigraph_dst_black]; exact htout_not_D⟩)
      rcases (hcutD.2.2.2 (splitBlackEdge M t')).mp hcr with h1 | h2
      · exact hne' (Fin.ext (by simpa [splitBlackEdge_val] using congrArg Fin.val h1)).symm
      · exact hne_tb (hQ.edgeMap_inj (hqt.trans h2))
    refine dominator_splits_weakSuperbubble hws hr hru hrv fun p hp => ?_
    by_contra hrav
    have hall_C : ∀ x ∈ p, x ∈ C := by
      intro x hx
      obtain ⟨p₁, p₂, hp₁, hp₂, _, _, _, _, _⟩ :=
        split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hx
      have hsc_st := (hC_scc C[s] (List.getElem_mem s.isLt) C[t]).mp (List.getElem_mem t.isLt)
      exact (hC_scc C[s] (List.getElem_mem s.isLt) x).mpr
        ⟨reflTransGen_of_isDiwalk hp₁, (reflTransGen_of_isDiwalk hp₂).trans hsc_st.2⟩
    have hreach_p : ((splitDigraph M).toMultiGraph (splitDigraph_no_loop M)).ReachWithout
        {splitBlackEdge M s', e_star} (splitOut M s') (splitIn M t') := by
      have hgo : ∀ (q : List (Fin G.n)) (u : Fin M.n),
          IsDiwalk (toDigraph G) (C[u.val]'(hMn ▸ u.isLt)) (C[t'.val]'(hMn ▸ t'.isLt)) q →
          (∀ x ∈ q, x ∈ C) → C[rLoc] ∉ q → C[s] ∉ q.tail → u ≠ t' →
          ((splitDigraph M).toMultiGraph (splitDigraph_no_loop M)).ReachWithout
            {splitBlackEdge M s', e_star} (splitOut M u) (splitIn M t') := by
        intro q
        induction q with
        | nil => intro _ hq _ _ _ _; simp [isDiwalk_iff] at hq
        | cons x r ih =>
          intro u hq hqC hqrav hqs_tl hut
          have hxu : x = C[u.val]'(hMn ▸ u.isLt) := Option.some.inj hq.1
          subst hxu
          cases r with
          | nil =>
            have hut' := Option.some.inj (by simpa using hq.2.1)
            have hval : u.val = t'.val :=
              congrArg (Fin.val (n := C.length)) ((List.nodup_iff_injective_getElem.mp hC_nd)
                (a₁ := ⟨u.val, hMn ▸ u.isLt⟩) (a₂ := ⟨t'.val, hMn ▸ t'.isLt⟩) hut')
            exact absurd (Fin.ext hval) hut
          | cons y r' =>
            have hch := List.isChain_cons_cons.mp hq.2.2
            have hyC : y ∈ C := hqC y (List.mem_cons_of_mem _ List.mem_cons_self)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyC
            let v : Fin M.n := ⟨j, hMn.symm ▸ hj⟩
            obtain ⟨ej, hsj, hdj⟩ := (hM_adj u v).mpr hch.1
            have hne_s_g : splitGreyEdge M ej ≠ splitBlackEdge M s' := fun h => by
              have := congrArg Fin.val h
              simp only [splitGreyEdge_val, splitBlackEdge_val] at this; omega
            have hne_e_g : splitGreyEdge M ej ≠ e_star := fun h => by
              apply hqrav
              have hv_eq : v = rM := by
                have hd := congrArg (splitDigraph M).dst h
                rw [splitDigraph_dst_grey, hdj] at hd
                exact Fin.ext (by
                  have := congrArg Fin.val hd; simp only [splitIn_val, rM] at this ⊢; omega)
              have hC_eq : C[j]'hj = C[rLoc] := by
                have : j = rLoc.val := congrArg Fin.val hv_eq
                simp [this]
              rw [← hC_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have hstep1 : ((splitDigraph M).toMultiGraph (splitDigraph_no_loop M)).ReachWithout
                {splitBlackEdge M s', e_star} (splitOut M u) (splitIn M v) :=
              .single ⟨splitGreyEdge M ej, by simp [hne_s_g, hne_e_g],
                toMultiGraph_joins_iff.mpr (Or.inl ⟨by rw [splitDigraph_src_grey, hsj],
                  by rw [splitDigraph_dst_grey, hdj]⟩)⟩
            by_cases hvt : v = t'
            · exact hvt ▸ hstep1
            · have hv_ne_s : v ≠ s' := fun h => by
                apply hqs_tl
                have : C[j]'hj = C[s] := by
                  have h1 : j = s.val := congrArg Fin.val h
                  simp [h1]
                rw [← this]; exact List.mem_cons_self
              have hne_s_b : splitBlackEdge M v ≠ splitBlackEdge M s' := fun h =>
                hv_ne_s (Fin.ext (by simpa [splitBlackEdge_val] using congrArg Fin.val h))
              have hne_e_b : splitBlackEdge M v ≠ e_star := fun h => by
                apply hqrav
                have hv_eq : v = rM := by
                  have hd := congrArg (splitDigraph M).dst h
                  rw [splitDigraph_dst_black] at hd
                  exact Fin.ext (by
                    have := congrArg Fin.val hd; simp only [splitOut_val, rM] at this ⊢; omega)
                have hC_eq : C[j]'hj = C[rLoc] := by
                  have : j = rLoc.val := congrArg Fin.val hv_eq
                  simp [this]
                rw [← hC_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
              have hstep2 : ((splitDigraph M).toMultiGraph (splitDigraph_no_loop M)).ReachWithout
                  {splitBlackEdge M s', e_star} (splitIn M v) (splitOut M v) :=
                .single ⟨splitBlackEdge M v, by simp [hne_s_b, hne_e_b],
                  toMultiGraph_joins_iff.mpr (Or.inl ⟨splitDigraph_src_black M v,
                    splitDigraph_dst_black M v⟩)⟩
              have hrest := ih v ⟨rfl, by simpa using hq.2.1, hch.2⟩
                (fun z hz => hqC z (List.mem_cons_of_mem _ hz))
                (fun hm => hqrav (List.mem_cons_of_mem _ hm))
                (fun hm => hqs_tl (List.mem_cons_of_mem _ hm)) hvt
              exact (hstep1.trans hstep2).trans hrest
      exact hgo p s' (isDiwalk_of_isDipath hp) hall_C hrav (not_mem_tail_of_isDipath_iso hp) hne'
    obtain ⟨e, hnot, hcr⟩ := ((splitDigraph M).toMultiGraph
      (splitDigraph_no_loop M)).exists_crossing_of_reachWithout hreach_p hsout_D htin_not_D
    rcases (hcutD.2.2.2 e).mp hcr with rfl | rfl <;> simp at hnot
  · have hdisj_cyc : Disjoint (cactusCycVerts h2Q htriv T b_star) A_Q := by
      refine Finset.disjoint_left.mpr fun i₀ hi0_cyc hi0_AQ => ?_
      have hne_t_cyc : cactusCycId h2Q htriv T q_t ≠ b_star := hcyc_st ▸ hsame_cyc
      have hall_in_AQ : ∀ v ∈ cactusCycVerts h2Q htriv T b_star, v ∈ A_Q := fun v hv =>
        (cactusCycVerts_mem_of_disjoint_cut h2Q htriv T hcutQ hsame_cyc hne_t_cyc hv).mpr
          ((cactusCycVerts_mem_of_disjoint_cut h2Q htriv T hcutQ hsame_cyc hne_t_cyc hi0_cyc).mp
            hi0_AQ)
      have hex_z : ∃ z₀, z₀ ∉ A_Q := by
        by_contra hall; push Not at hall
        exact hcutQ.2.1 (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨z₀, hz0⟩ := hex_z
      obtain ⟨p, hhd, hlast, hch⟩ := walk_list_of_reflTransGen (hscQ i₀ z₀)
      have hne_p : 0 < p.length := by cases p <;> simp at hhd ⊢
      let idxS : Finset (Fin p.length) :=
        Finset.univ.filter fun k => p[k.val]'k.isLt ∈ cactusCycVerts h2Q htriv T b_star
      have h0_in : (⟨0, hne_p⟩ : Fin p.length) ∈ idxS := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne_p] at hhd
        exact (Option.some.inj hhd).symm ▸ hi0_cyc
      obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image idxS Fin.val ⟨⟨0, hne_p⟩, h0_in⟩
      let u₀ := p[k.val]'k.isLt
      have hu0_cyc : u₀ ∈ cactusCycVerts h2Q htriv T b_star := (Finset.mem_filter.mp hk_mem).2
      have hk_lt : k.val + 1 < p.length := by
        by_contra hge
        have heq : k.val = p.length - 1 := by omega
        have hplast : p[p.length - 1]'(by omega) = z₀ := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
          exact Option.some.inj hlast
        have hEq : p[k.val]'k.isLt = p[p.length - 1]'(by omega) := by congr 1
        exact hz0 (hall_in_AQ z₀ (by rw [← hplast, ← hEq]; exact hu0_cyc))
      obtain ⟨q₁, hsq1, hdq1⟩ := hch k.val hk_lt
      obtain ⟨b', hb'_def⟩ : ∃ b, cactusCycId h2Q htriv T q₁ = b := ⟨_, rfl⟩
      have hb'_ne : b' ≠ b_star := by
        intro hbb
        have hdst_cyc : p[k.val + 1]'hk_lt ∈ cactusCycVerts h2Q htriv T b_star := by
          have := mem_cactusCycVerts_of_inc h2Q htriv T q₁ (p[k.val + 1]'hk_lt) (Or.inr hdq1)
          rwa [hb'_def, hbb] at this
        have := hk_max ⟨k.val + 1, hk_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdst_cyc⟩)
        dsimp only at this; omega
      have hb'_nt : ¬T.IsTreeEdge b' := hb'_def ▸ cactusCycId_not_treeEdge h2Q htriv T q₁
      have hu0_cyc' : u₀ ∈ cactusCycVerts h2Q htriv T b' :=
        hb'_def ▸ mem_cactusCycVerts_of_inc h2Q htriv T q₁ u₀ (Or.inl hsq1)
      obtain ⟨q_o', q_i', hne_oi', hco', hci', hso', hdi', huniq'⟩ :=
        cactusCycVerts_unique_in_out hscQ htriv T hb'_nt hu0_cyc'
      have hq1_eq : q₁ = q_o' := by
        rcases huniq' q₁ hb'_def (Or.inl hsq1) with h | h
        · exact h
        · exfalso; rw [h] at hsq1; exact hQ.no_loop q_i' (hsq1.trans hdi'.symm)
      obtain ⟨C₀, hcut0⟩ :=
        (isTwoEdgeCut_cactus_iff_cycId_eq h2Q htriv T q_o' q_i' hne_oi').mpr (hco'.trans hci'.symm)
      obtain ⟨C', hcut', hu0_not⟩ :
          ∃ C', IsTwoEdgeCut (Q_dir.toMultiGraph hQ.no_loop) q_o' q_i' C' ∧ u₀ ∉ C' := by
        by_cases hu0 : u₀ ∈ C₀
        · exact ⟨Finset.univ \ C₀, hcut0.compl, fun h => (Finset.mem_sdiff.mp h).2 hu0⟩
        · exact ⟨C₀, hcut0, hu0⟩
      have hstay : ∀ m (hm : m < p.length), k.val + 1 ≤ m → p[m]'hm ∈ C' := by
        intro m
        induction m with
        | zero => intro _ hle; omega
        | succ m ihm =>
          intro hm hle
          by_cases hm_eq : m = k.val
          · subst hm_eq
            have hcr := toMultiGraph_crosses_iff.mp ((hcut'.2.2.2 q_o').mpr (Or.inl rfl))
            have hdst_mem : Q_dir.dst q_o' ∈ C' := by
              rcases hcr with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd (hso' ▸ h1) hu0_not
              · exact h2
            rw [← hq1_eq, hdq1] at hdst_mem; exact hdst_mem
          · have hprev := ihm (by omega) (by omega)
            obtain ⟨em, hsem, hdem⟩ := hch m hm
            have hm_ne : p[m]'(by omega) ≠ u₀ := fun h => by
              have := hk_max ⟨m, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hu0_cyc⟩)
              dsimp only at this; omega
            have hm1_ne : p[m + 1]'hm ≠ u₀ := fun h => by
              have := hk_max ⟨m + 1, hm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hu0_cyc⟩)
              dsimp only at this; omega
            have hne_o' : em ≠ q_o' := fun h => hm_ne (hsem.symm.trans (h ▸ hso'))
            have hne_i' : em ≠ q_i' := fun h => hm1_ne (hdem.symm.trans (h ▸ hdi'))
            by_contra hnot
            have hcr : (Q_dir.toMultiGraph hQ.no_loop).Crosses C' em :=
              toMultiGraph_crosses_iff.mpr (Or.inl ⟨hsem.symm ▸ hprev, hdem.symm ▸ hnot⟩)
            rcases (hcut'.2.2.2 em).mp hcr with h | h
            · exact hne_o' h
            · exact hne_i' h
      have hz0_in : z₀ ∈ C' := by
        have hplast : p[p.length - 1]'(by omega) = z₀ := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
          exact Option.some.inj hlast
        rw [← hplast]
        exact hstay (p.length - 1) (by omega) (by omega)
      have hcompl_sub : (Finset.univ \ A_Q) ⊆ C' := by
        rcases cut_dichotomy_at_vertex h2Q hso' hdi' hcut' hcutQ (hall_in_AQ u₀ hu0_cyc) with h | h
        · exact h
        · exact absurd (h hz0_in) hz0
      obtain ⟨a', ha', hfb'⟩ := localDigraph_feedback_shortcut_of_excursion_contains_compl
        (hL_of u₀) hacyc hmem_AQ (hall_in_AQ u₀ hu0_cyc)
        hb'_nt hco' hci' hso' hdi' hcut' hu0_not hcompl_sub
      obtain ⟨a_ptr, ha_ptr, hfb_ptr⟩ := hptr_fb u₀
      have ha_eq : a' = a_ptr :=
        localDigraph_at_most_one_shortcut_feedback (hL_of u₀) ha' ha_ptr hfb' hfb_ptr
      have hb_eq : b' = ptr u₀ := Sum.inr.inj (ha'.symm.trans (ha_eq ▸ ha_ptr))
      exact hb'_ne (hb_eq.trans (hsink u₀ hu0_cyc))
    have hdst_cyc : Q_dir.dst b_star ∈ cactusCycVerts h2Q htriv T b_star := by
      have := mem_cactusCycVerts_of_inc h2Q htriv T b_star (Q_dir.dst b_star) (Or.inr rfl)
      rwa [cactusCycId_backEdge h2Q htriv T hb_nt] at this
    have hdst_not_AB : (splitDigraph M).dst e_star ∉ A_B := fun hm =>
      Finset.disjoint_left.mp hdisj_cyc hdst_cyc (by
        rw [hQ.dst_eq]; exact (hmem_AQ _).mp hm)
    rcases not_interior_of_not_mem_splitCutSet hMn hmem_in hmem_out hdst_not_AB hr with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)

end Papers.arxiv_2605_13074
