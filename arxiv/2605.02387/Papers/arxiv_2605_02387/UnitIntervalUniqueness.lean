module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02387.UnitIntervalDecomp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Section 4.3 (Part 2): Ordering Uniqueness for Unit Interval Graphs

This module completes Section 4.3 (`main.tex:1395-1479`) of Bui-Xuan–Habib–de Montgolfier–Torfs:

- **Lemma `\ref{2=3}`** (`main.tex:1406-1427`): `avoidsCocomp_of_connected_bisimplicial` and
  `isLeftRightOrdering_of_connected_bisimplicial`.
- **Proposition `\ref{freedom}` (`main.tex:1398-1400`)**, **Theorem `\ref{uniqueness}`
  (`main.tex:1451-1471`)**, and **Theorem `\ref{unique}` (`main.tex:1430-1447`)**: on any connected
  finite UIG, all six UIG orderings coincide up to reversal and permutation of true twins (and up
  to reversal alone when no true twins exist, in particular on prime UIGs), proved unconditionally
  under standard Lean axioms.
- **Remarks (`main.tex:1474-1478`)**: true twins admit equal intervals
  (`exists_realizer_eq_of_isTrueTwin`), and a minimum-degree vertex in the complement of a
  bipartite chain graph is always an anchor (`isAnchor_of_min_degree_compl_bipartiteChain`).
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section OrderingUniqueness

variable {V : Type*}

/-- **Lemma `\ref{2=3}`** (`main.tex:1406-1427`): on any connected finite graph `G`, every
bisimplicial elimination ordering (equivalently indifference ordering) also avoids the
cocomparability pattern, hence is a Left-Right ordering (and Consecutive Neighborhood Ordering). -/
theorem avoidsCocomp_of_connected_bisimplicial [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {σ : Fin (Fintype.card V) ≃ V}
    (hbi : IsBisimplicialEliminationOrdering G σ) :
    AvoidsCocomp G σ := by
  have hind := isIndifferenceOrdering_iff.mp
    (isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mpr hbi)
  have hco := (isBisimplicialEliminationOrdering_iff_patterns.mp hbi).2
  rw [avoidsCocomp_iff]
  intro a c b hac hcb hab
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hnac, hncb⟩ := hnot
  obtain ⟨p, hp_len⟩ := (hconn (σ c) (σ a)).exists_walk_length_eq_dist
  have hlen2 : 2 ≤ p.length := by
    have hne : σ c ≠ σ a := σ.injective.ne (ne_of_gt hac)
    have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
    by_contra hlt
    have h1 : p.length = 1 := by omega
    have hadj : G.Adj (σ c) (σ a) := by
      have := p.adj_getVert_succ (i := 0) (by omega); simpa [← h1] using this
    exact hnac hadj.symm
  have hdist_getVert : ∀ k ≤ p.length, G.dist (σ c) (p.getVert k) = k := by
    intro k hk
    have hle1 : G.dist (σ c) (p.getVert k) ≤ k := by
      clear hp_len hlen2
      revert hk
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have hstep : G.dist (p.getVert k) (p.getVert (k + 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (i := k) (by omega))
        have htri := hconn.dist_triangle (u := σ c) (v := p.getVert k) (w := p.getVert (k + 1))
        have hprev := ihk (by omega)
        omega
    have hle2 : G.dist (p.getVert k) (σ a) ≤ p.length - k := by
      have hex_drop : ∀ {u w : V} (q : G.Walk u w) (j : ℕ), j ≤ q.length →
          ∃ r : G.Walk (q.getVert j) w, r.length = q.length - j := by
        intro u w q
        induction q with
        | nil => intro j hj; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
                 subst hj0; exact ⟨Walk.nil, rfl⟩
        | @cons x y z hxy r ihr =>
          intro j hj
          cases j with
          | zero => exact ⟨Walk.cons hxy r, rfl⟩
          | succ j' =>
            simp only [Walk.length_cons] at hj
            obtain ⟨r', hr'⟩ := ihr j' (by omega)
            exact ⟨r', by simpa using hr'⟩
      obtain ⟨r, hr⟩ := hex_drop p k hk
      exact hr ▸ SimpleGraph.dist_le r
    have htri := hconn.dist_triangle (u := σ c) (v := p.getVert k) (w := σ a)
    omega
  have hstep_between : ∀ k, k + 2 ≤ p.length →
      (σ.symm (p.getVert k) < σ.symm (p.getVert (k + 1)) ∧
        σ.symm (p.getVert (k + 1)) < σ.symm (p.getVert (k + 2))) ∨
      (σ.symm (p.getVert (k + 2)) < σ.symm (p.getVert (k + 1)) ∧
        σ.symm (p.getVert (k + 1)) < σ.symm (p.getVert k)) := by
    intro k hk
    have h1 : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
    have h2 : G.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) := p.adj_getVert_succ (by omega)
    have hna : ¬ G.Adj (p.getVert k) (p.getVert (k + 2)) := fun hadj ↦ by
      have htri := hconn.dist_triangle (u := σ c) (v := p.getVert k) (w := p.getVert (k + 2))
      have hd1 := hdist_getVert k (by omega)
      have hd2 := hdist_getVert (k + 2) (by omega)
      have h1' := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
    have hne : p.getVert k ≠ p.getVert (k + 2) := fun heq ↦ by
      have hd1 := hdist_getVert k (by omega)
      have hd2 := hdist_getVert (k + 2) (by omega)
      rw [heq] at hd1; omega
    exact hind h1 h2 hna hne
  have hdec : ∀ k, k + 1 ≤ p.length → σ.symm (p.getVert (k + 1)) < σ.symm (p.getVert k) := by
    have h01_ne : σ.symm (p.getVert 0) ≠ σ.symm (p.getVert 1) :=
      σ.symm.injective.ne (p.adj_getVert_succ (i := 0) (by omega)).ne
    rcases lt_or_gt_of_ne h01_ne with hinc0 | hdec0
    · exfalso
      have hinc_all : ∀ k, k + 1 ≤ p.length →
          σ.symm (p.getVert k) < σ.symm (p.getVert (k + 1)) := by
        intro k
        induction k with
        | zero => intro _; exact hinc0
        | succ k ihk =>
          intro hk
          have hprev := ihk (by omega)
          rcases hstep_between k hk with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exact (lt_asymm hprev h2).elim
      have hle_end : ∀ k ≤ p.length, σ.symm (p.getVert 0) ≤ σ.symm (p.getVert k) := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (le_of_lt (hinc_all k hk))
      have hca := hle_end p.length le_rfl
      rw [Walk.getVert_zero, Walk.getVert_length, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at hca
      exact not_lt_of_ge hca hac
    · intro k
      induction k with
      | zero => intro _; exact hdec0
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        rcases hstep_between k hk with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (lt_asymm hprev h1).elim
        · exact h1
  have hlt_b : ∀ k ≤ p.length, σ.symm (p.getVert k) < b := by
    intro k
    induction k with
    | zero => intro _; rw [Walk.getVert_zero, Equiv.symm_apply_apply]; exact hcb
    | succ k ihk => intro hk; exact lt_trans (hdec k hk) (ihk (by omega))
  have hadj_b : ∀ d ≤ p.length, G.Adj (p.getVert (p.length - d)) (σ b) := by
    intro d
    induction d with
    | zero => intro _; simpa [Walk.getVert_length] using hab
    | succ d ihd =>
      intro hd
      have hprev := ihd (by omega)
      have heq : p.length - (d + 1) + 1 = p.length - d := by omega
      have hlt1 : σ.symm (p.getVert (p.length - d)) < σ.symm (p.getVert (p.length - (d + 1))) := by
        rw [← heq]; exact hdec (p.length - (d + 1)) (by omega)
      have hlt2 : σ.symm (p.getVert (p.length - (d + 1))) < b := hlt_b _ (by omega)
      have hedge : G.Adj (p.getVert (p.length - d)) (p.getVert (p.length - (d + 1))) := by
        rw [← heq]; exact (p.adj_getVert_succ (by omega)).symm
      have hco' := avoidsCoChordalPattern_iff.mp hco
      simpa using hco' hlt1 hlt2 (by simpa using hprev) (by simpa using hedge)
  have hcb_adj := hadj_b p.length le_rfl
  rw [Nat.sub_self, Walk.getVert_zero] at hcb_adj
  exact hncb hcb_adj

theorem isLeftRightOrdering_of_connected_bisimplicial [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {σ : Fin (Fintype.card V) ≃ V}
    (hbi : IsBisimplicialEliminationOrdering G σ) :
    IsLeftRightOrdering G σ :=
  isLeftRightOrdering_of_bisimplicial_and_cocomp hbi
    (avoidsCocomp_of_connected_bisimplicial hconn hbi)

/-- A permutation `φ : Equiv.Perm V` is a *true-twin permutation* of `G` if every vertex is mapped
either to itself or to a true twin (`∀ v, φ v = v ∨ G.IsTrueTwin v (φ v)`). -/
def IsTrueTwinPerm (G : SimpleGraph V) (φ : Equiv.Perm V) : Prop :=
  ∀ v : V, φ v = v ∨ G.IsTrueTwin v (φ v)

theorem isTrueTwinPerm_iff {G : SimpleGraph V} {φ : Equiv.Perm V} :
    IsTrueTwinPerm G φ ↔ ∀ v : V, φ v = v ∨ G.IsTrueTwin v (φ v) := Iff.rfl

/-- Every true-twin permutation is a graph automorphism of `G`. -/
theorem IsTrueTwinPerm.map_adj_iff {G : SimpleGraph V} {φ : Equiv.Perm V}
    (hφ : IsTrueTwinPerm G φ) (u v : V) : G.Adj (φ u) (φ v) ↔ G.Adj u v := by
  have hfwd : ∀ (ψ : Equiv.Perm V), IsTrueTwinPerm G ψ →
      ∀ a b : V, G.Adj a b → G.Adj (ψ a) (ψ b) := by
    intro ψ hψ a b hab
    have hne : ψ a ≠ ψ b := ψ.injective.ne hab.ne
    rcases isTrueTwinPerm_iff.mp hψ a with ha | hta <;>
      rcases isTrueTwinPerm_iff.mp hψ b with hb | htb
    · rwa [ha, hb]
    · rw [ha]
      by_cases hab' : a = ψ b
      · exact (hne (ha.trans hab')).elim
      · exact ((htb.adj_iff hab.ne hab').mp hab.symm).symm
    · rw [hb]
      by_cases hba' : b = ψ a
      · exact (hne (hba'.symm.trans hb.symm)).elim
      · exact (hta.adj_iff hab.ne.symm hba').mp hab
    · by_cases ha_fb : a = ψ b
      · rw [ha_fb] at hta ⊢; exact hta.1.symm
      · have hafb : G.Adj a (ψ b) := ((htb.adj_iff hab.ne ha_fb).mp hab.symm).symm
        exact (hta.adj_iff (Ne.symm ha_fb) hne.symm).mp hafb
  have hφ_symm : IsTrueTwinPerm G φ.symm := isTrueTwinPerm_iff.mpr fun x ↦ by
    rcases isTrueTwinPerm_iff.mp hφ (φ.symm x) with heq | ht
    · left; rw [← heq, φ.apply_symm_apply]
    · right; rw [φ.apply_symm_apply] at ht; exact ht.symm
  exact ⟨fun h ↦ by simpa using hfwd φ.symm hφ_symm (φ u) (φ v) h, hfwd φ hφ u v⟩

/-- Composing two true-twin permutations yields a true-twin permutation. -/
private lemma IsTrueTwinPerm.trans {G : SimpleGraph V} {φ ψ : Equiv.Perm V}
    (hφ : IsTrueTwinPerm G φ) (hψ : IsTrueTwinPerm G ψ) :
    IsTrueTwinPerm G (φ.trans ψ) := isTrueTwinPerm_iff.mpr fun v ↦ by
  simp only [Equiv.trans_apply]
  rcases isTrueTwinPerm_iff.mp hφ v with hv | htv
  · rw [hv]; exact isTrueTwinPerm_iff.mp hψ v
  · rcases isTrueTwinPerm_iff.mp hψ (φ v) with hfv | htfv
    · rw [hfv]; exact Or.inr htv
    · by_cases heq : ψ (φ v) = v
      · exact Or.inl heq
      · right
        refine ⟨?_, fun w hvw hwfv ↦ ?_⟩
        · exact (htv.adj_iff heq htfv.ne.symm).mpr htfv.1
        · by_cases hw : w = φ v
          · rw [hw]; exact iff_of_true htv.1 htfv.1.symm
          · exact (htv.adj_iff hvw hw).trans (htfv.adj_iff hw hwfv)

private lemma isTrueTwinPerm_swap [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (h : x = y ∨ G.IsTrueTwin x y) :
    IsTrueTwinPerm G (Equiv.swap x y) := by
  classical
  refine isTrueTwinPerm_iff.mpr fun v ↦ ?_
  by_cases hvx : v = x
  · subst hvx; rw [Equiv.swap_apply_left]; exact h.imp Eq.symm id
  · by_cases hvy : v = y
    · subst hvy; rw [Equiv.swap_apply_right]; exact h.imp id SimpleGraph.IsTrueTwin.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hvx hvy]; exact Or.inl rfl

private lemma IsLeftRightOrdering.comp_trueTwinPerm {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ V}
    (hLR : IsLeftRightOrdering G σ) {φ : Equiv.Perm V} (hφ : IsTrueTwinPerm G φ) :
    IsLeftRightOrdering G (σ.trans φ) := by
  rw [isLeftRightOrdering_iff] at hLR ⊢
  intro i j k hij hjk hik
  simp only [Equiv.trans_apply, hφ.map_adj_iff] at hik ⊢
  exact hLR hij hjk hik

/-- Core uniqueness theorem: on any connected finite graph `G`, any two Left-Right orderings `σ`
and `τ` coincide up to reversal and a true-twin permutation. -/
theorem leftRightOrdering_unique_up_to_mirror_and_trueTwins [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {σ τ : Fin (Fintype.card V) ≃ V}
    (hσ : IsLeftRightOrdering G σ) (hτ : IsLeftRightOrdering G τ) :
    ∃ φ : Equiv.Perm V, IsTrueTwinPerm G φ ∧ (τ = σ.trans φ ∨ τ = (mirrorOrder σ).trans φ) := by
  classical
  have hne : Nonempty V := hconn.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hσ_lr := isLeftRightOrdering_iff.mp hσ
  have hτ_lr := isLeftRightOrdering_iff.mp hτ
  have hfirst_endpoint :
      (τ ⟨0, hpos⟩ = σ ⟨0, hpos⟩ ∨ G.IsTrueTwin (τ ⟨0, hpos⟩) (σ ⟨0, hpos⟩)) ∨
      (τ ⟨0, hpos⟩ = σ ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ ∨
        G.IsTrueTwin (τ ⟨0, hpos⟩) (σ ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩)) := by
    let x := τ ⟨0, hpos⟩
    have hx_anc : IsAnchor G x := by
      obtain ⟨p, hp, hmono⟩ := isIntervalOrdering_iff.mp hτ.isIntervalOrdering
      exact isAnchor_iff.mpr ⟨p, hp, fun v ↦ by simpa [x] using hmono (Fin.zero_le (τ.symm v))⟩
    have hx_simp : G.IsSimplicial x := hx_anc.isSimplicial
    let i0 : Fin (Fintype.card V) := σ.symm x
    let N : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun j ↦ σ j = x ∨ G.Adj x (σ j)
    have hN_ne : N.Nonempty :=
      ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (σ.apply_symm_apply x)⟩⟩
    let L := N.min' hN_ne
    let R := N.max' hN_ne
    have hL_le : L ≤ i0 :=
      Finset.min'_le N i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (σ.apply_symm_apply x)⟩)
    have hR_ge : i0 ≤ R :=
      Finset.le_max' N i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (σ.apply_symm_apply x)⟩)
    have hCNO := isConsecutiveNeighborhoodOrdering_iff.mp
      (isConsecutiveNeighborhoodOrdering_iff_isLeftRightOrdering.mpr hσ)
    have hL_mem : σ L = x ∨ G.Adj x (σ L) := (Finset.mem_filter.mp (Finset.min'_mem N hN_ne)).2
    have hR_mem : σ R = x ∨ G.Adj x (σ R) := (Finset.mem_filter.mp (Finset.max'_mem N hN_ne)).2
    have hmem_N_iff : ∀ j : Fin (Fintype.card V), (σ j = x ∨ G.Adj x (σ j)) ↔ L ≤ j ∧ j ≤ R := by
      intro j
      constructor
      · intro hj
        have hf : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact ⟨Finset.min'_le N j hf, Finset.le_max' N j hf⟩
      · rintro ⟨h1, h2⟩
        exact hCNO x h1 h2 hL_mem hR_mem
    by_cases hL0 : L.val = 0
    · left
      have h0_mem : σ ⟨0, hpos⟩ = x ∨ G.Adj x (σ ⟨0, hpos⟩) := by
        have hLeq : L = ⟨0, hpos⟩ := Fin.ext hL0
        rwa [← hLeq]
      rcases h0_mem with heq | hadj
      · exact Or.inl heq.symm
      · right
        refine ⟨hadj, fun w hwx hw0 ↦ ?_⟩
        constructor
        · intro hxw
          exact hx_simp hadj hxw hw0.symm
        · intro h0w
          have hw_gt0 : (⟨0, hpos⟩ : Fin (Fintype.card V)) < σ.symm w :=
            lt_of_le_of_ne (Fin.zero_le _) (fun h ↦ hw0 (by simpa using congrArg σ h.symm))
          have h0_lt_i0 : (⟨0, hpos⟩ : Fin (Fintype.card V)) < i0 :=
            lt_of_le_of_ne (Fin.zero_le _)
              (fun h ↦ hadj.ne (by simpa [i0, x] using congrArg σ h.symm))
          rcases lt_or_gt_of_ne (σ.symm.injective.ne hwx) with hlt | hgt
          · have h1 := (hσ_lr hw_gt0 hlt (by simpa [i0, x] using hadj.symm)).2
            simpa [i0, x] using h1.symm
          · have h1 := (hσ_lr h0_lt_i0 hgt (by simpa using h0w)).2
            simpa [i0, x] using h1
    · by_cases hRn : R.val = Fintype.card V - 1
      · right
        let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
        have hlast_mem : σ last = x ∨ G.Adj x (σ last) := by
          have hReq : R = last := Fin.ext hRn
          rwa [← hReq]
        rcases hlast_mem with heq | hadj
        · exact Or.inl heq.symm
        · right
          refine ⟨hadj, fun w hwx hwlast ↦ ?_⟩
          constructor
          · intro hxw; exact hx_simp hadj hxw hwlast.symm
          · intro hlw
            have hw_lt : σ.symm w < last :=
              lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [last]; have := (σ.symm w).isLt; omega))
                (fun h ↦ hwlast (by simpa using congrArg σ h))
            have hi0_lt : i0 < last :=
              lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [last]; have := i0.isLt; omega))
                (fun h ↦ hadj.ne (by simpa [i0, x] using congrArg σ h))
            rcases lt_or_gt_of_ne (σ.symm.injective.ne hwx) with hlt | hgt
            · have h1 := (hσ_lr hlt hi0_lt (by simpa using hlw.symm)).1
              simpa [i0, x] using h1.symm
            · have h1 := (hσ_lr hgt hw_lt (by simpa [i0, x] using hadj)).1
              simpa [i0, x] using h1
      · exfalso
        have hL_pos : 0 < L.val := Nat.pos_of_ne_zero hL0
        have hR_lt : R.val < Fintype.card V - 1 := by have := R.isLt; omega
        obtain ⟨pL⟩ := hconn (σ ⟨0, hpos⟩) x
        have hexL : ∃ u1 v1 : V, σ.symm u1 < L ∧ L ≤ σ.symm v1 ∧ G.Adj u1 v1 := by
          have hstep : ∀ {a b : V} (q : G.Walk a b), σ.symm a < L → L ≤ σ.symm b →
              ∃ u1 v1 : V, σ.symm u1 < L ∧ L ≤ σ.symm v1 ∧ G.Adj u1 v1 := by
            intro a b q
            induction q with
            | nil => intro h1 h2; exact (not_lt_of_ge h2 h1).elim
            | @cons a1 b1 c1 hab r ihr =>
              intro ha hc
              by_cases hb : σ.symm b1 < L
              · exact ihr hb hc
              · push Not at hb; exact ⟨a1, b1, ha, hb, hab⟩
          exact hstep pL
            (by rw [Equiv.symm_apply_apply]; exact Fin.lt_def.mpr (by dsimp; omega)) hL_le
        obtain ⟨u, v1, hu_ltL, hv1_geL, huv1⟩ := hexL
        have hu_nadj_x : ¬ G.Adj x u := fun h ↦
          not_lt_of_ge ((hmem_N_iff (σ.symm u)).mp (Or.inr (by simpa using h))).1 hu_ltL
        have hu_adj_L : G.Adj u (σ L) := by
          rcases eq_or_lt_of_le hv1_geL with heq | hlt
          · simpa [heq] using huv1
          · simpa using (hσ_lr hu_ltL hlt (by simpa using huv1)).1
        have hL_lt_i0 : L < i0 := lt_of_le_of_ne hL_le fun heq ↦
          hu_nadj_x (by simpa [i0, heq] using hu_adj_L.symm)
        have hx_adj_L : G.Adj x (σ L) := hL_mem.resolve_left (fun h ↦
          ne_of_lt hL_lt_i0 (by simpa [i0] using congrArg σ.symm h))
        let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
        obtain ⟨pR⟩ := hconn x (σ last)
        have hexR : ∃ v2 w2 : V, σ.symm v2 ≤ R ∧ R < σ.symm w2 ∧ G.Adj v2 w2 := by
          have hstep : ∀ {a b : V} (q : G.Walk a b), σ.symm a ≤ R → R < σ.symm b →
              ∃ v2 w2 : V, σ.symm v2 ≤ R ∧ R < σ.symm w2 ∧ G.Adj v2 w2 := by
            intro a b q
            induction q with
            | nil => intro h1 h2; exact (not_lt_of_ge h1 h2).elim
            | @cons a1 b1 c1 hab r ihr =>
              intro ha hc
              by_cases hb : σ.symm b1 ≤ R
              · exact ihr hb hc
              · push Not at hb; exact ⟨a1, b1, ha, hb, hab⟩
          exact hstep pR hR_ge
            (by rw [Equiv.symm_apply_apply]; exact Fin.lt_def.mpr (by dsimp [last]; omega))
        obtain ⟨v2, w, hv2_leR, hw_gtR, hv2w⟩ := hexR
        have hw_nadj_x : ¬ G.Adj x w := fun h ↦
          not_lt_of_ge ((hmem_N_iff (σ.symm w)).mp (Or.inr (by simpa using h))).2 hw_gtR
        have hw_adj_R : G.Adj w (σ R) := by
          rcases eq_or_lt_of_le hv2_leR with heq | hlt
          · simpa [← heq] using hv2w.symm
          · simpa using (hσ_lr hlt hw_gtR (by simpa using hv2w)).2.symm
        have hi0_lt_R : i0 < R := lt_of_le_of_ne hR_ge fun heq ↦
          hw_nadj_x (by simpa [i0, ← heq] using hw_adj_R.symm)
        have hx_adj_R : G.Adj x (σ R) := hR_mem.resolve_left (fun h ↦
          ne_of_gt hi0_lt_R (by simpa [i0] using congrArg σ.symm h))
        have hnu_R : ¬ G.Adj u (σ R) := fun h ↦ hu_nadj_x (by
          simpa [i0] using (hσ_lr (lt_trans hu_ltL hL_lt_i0) hi0_lt_R (by simpa using h)).1.symm)
        have hnw_L : ¬ G.Adj w (σ L) := fun h ↦ hw_nadj_x (by
          simpa [i0] using (hσ_lr hL_lt_i0 (lt_trans hi0_lt_R hw_gtR) (by simpa using h.symm)).2)
        exact not_isAnchor_nose_of_bull hx_adj_L hx_adj_R hu_adj_L hw_adj_R
          hu_nadj_x hw_nadj_x hnu_R hnw_L hx_anc
  have hmatch_from_first : ∀ (σ0 : Fin (Fintype.card V) ≃ V), IsLeftRightOrdering G σ0 →
      (τ ⟨0, hpos⟩ = σ0 ⟨0, hpos⟩ ∨ G.IsTrueTwin (τ ⟨0, hpos⟩) (σ0 ⟨0, hpos⟩)) →
      ∃ φ : Equiv.Perm V, IsTrueTwinPerm G φ ∧ τ = σ0.trans φ := by
    intro σ0 hσ0 h0
    have hind : ∀ k (hk : k ≤ Fintype.card V), 1 ≤ k →
        ∃ φ : Equiv.Perm V, IsTrueTwinPerm G φ ∧
          ∀ i : Fin (Fintype.card V), i.val < k → (σ0.trans φ) i = τ i := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hk _
        by_cases hk0 : k = 0
        · subst hk0
          let φ1 := Equiv.swap (σ0 ⟨0, hpos⟩) (τ ⟨0, hpos⟩)
          have hφ1 : IsTrueTwinPerm G φ1 :=
            isTrueTwinPerm_swap (h0.imp Eq.symm SimpleGraph.IsTrueTwin.symm)
          refine ⟨φ1, hφ1, fun i hi ↦ ?_⟩
          have hi0 : i = ⟨0, hpos⟩ := Fin.ext (by change i.val = 0; omega)
          rw [hi0]; simp [φ1]
        · obtain ⟨φk, hφk, hagree⟩ := ih (by omega) (by omega)
          let σ' := σ0.trans φk
          have hσ' : ∀ ⦃i j k : Fin (Fintype.card V)⦄, i < j → j < k →
              G.Adj (σ' i) (σ' k) → G.Adj (σ' i) (σ' j) ∧ G.Adj (σ' j) (σ' k) :=
            isLeftRightOrdering_iff.mp (hσ0.comp_trueTwinPerm hφk)
          let kFin : Fin (Fintype.card V) := ⟨k, hk⟩
          let x := σ' kFin
          let y := τ kFin
          by_cases hxy : x = y
          · refine ⟨φk, hφk, fun i hi ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
            · exact hagree i hlt
            · have : i = kFin := Fin.ext heq; rw [this]; exact hxy
          · have hkx : ∀ i : Fin (Fintype.card V), i < kFin → σ' i = τ i := fun i hi ↦
              hagree i hi
            have hjy_gt : kFin < σ'.symm y := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt
              · exact hxy (by simpa [x] using congrArg σ' heq.symm)
              · have := hkx (σ'.symm y) hlt
                rw [Equiv.apply_symm_apply] at this
                exact ne_of_lt hlt (by simpa [y] using congrArg τ.symm this.symm)
            have hjx_gt : kFin < τ.symm x := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt
              · exact hxy (by simpa [y] using congrArg τ heq)
              · have := hkx (τ.symm x) hlt
                rw [Equiv.apply_symm_apply] at this
                exact ne_of_lt hlt (by simpa [x] using congrArg σ'.symm this)
            have hxy_adj : G.Adj x y := by
              obtain ⟨p⟩ := hconn (σ' ⟨0, hpos⟩) x
              have hex_cross : ∃ i < kFin, ∃ j, kFin ≤ j ∧ G.Adj (σ' i) (σ' j) := by
                have hstep : ∀ {a b : V} (q : G.Walk a b), σ'.symm a < kFin → kFin ≤ σ'.symm b →
                    ∃ i < kFin, ∃ j, kFin ≤ j ∧ G.Adj (σ' i) (σ' j) := by
                  intro a b q
                  induction q with
                  | nil => intro h1 h2; exact (not_lt_of_ge h2 h1).elim
                  | @cons a1 b1 c1 hab r ihr =>
                    intro ha hc
                    by_cases hb : σ'.symm b1 < kFin
                    · exact ihr hb hc
                    · push Not at hb; exact ⟨σ'.symm a1, ha, σ'.symm b1, hb, by simpa using hab⟩
                exact hstep p
                  (by rw [Equiv.symm_apply_apply]; exact Fin.lt_def.mpr (by dsimp [kFin]; omega))
                  (by simp [x])
              obtain ⟨i, hi, j, hj, hij_adj⟩ := hex_cross
              have hix : G.Adj (σ' i) x := by
                rcases eq_or_lt_of_le hj with rfl | hlt
                · exact hij_adj
                · exact (hσ' hi hlt hij_adj).1
              rw [hkx i hi] at hix
              simpa [y] using (hτ_lr hi hjx_gt (by simpa using hix)).2.symm
            have htwin : G.IsTrueTwin x y := by
              refine ⟨hxy_adj, fun w hwx hwy ↦ ?_⟩
              by_cases hw_lt : σ'.symm w < kFin
              · have htw_eq : τ.symm w = σ'.symm w := by
                  have := hkx (σ'.symm w) hw_lt
                  rw [Equiv.apply_symm_apply] at this
                  simpa using congrArg τ.symm this
                constructor
                · intro hxw
                  have h1 := (hτ_lr (htw_eq ▸ hw_lt) hjx_gt
                    (by simpa only [Equiv.apply_symm_apply] using hxw.symm)).1.symm
                  rw [Equiv.apply_symm_apply] at h1
                  exact h1
                · intro hyw
                  have h1 := (hσ' hw_lt hjy_gt
                    (by simpa only [Equiv.apply_symm_apply] using hyw.symm)).1.symm
                  rw [Equiv.apply_symm_apply] at h1
                  exact h1
              · push Not at hw_lt
                have hw_gt_σ : kFin < σ'.symm w :=
                  lt_of_le_of_ne hw_lt (fun h ↦ hwx (by simpa [x] using congrArg σ' h.symm))
                have hw_gt_τ : kFin < τ.symm w := by
                  by_contra hle; push Not at hle
                  rcases eq_or_lt_of_le hle with heq | hlt
                  · exact hwy (by simpa [y] using congrArg τ heq)
                  · have := hkx (τ.symm w) hlt
                    rw [Equiv.apply_symm_apply] at this
                    have : σ'.symm w = τ.symm w := by simpa using congrArg σ'.symm this.symm
                    exact not_lt_of_ge hw_lt (this ▸ hlt)
                constructor
                · intro hxw
                  rcases lt_or_gt_of_ne (σ'.symm.injective.ne hwy) with hlt | hgt
                  · simpa only [Equiv.apply_symm_apply] using
                      (hσ' hw_gt_σ hlt
                        (by simpa only [Equiv.apply_symm_apply] using hxy_adj)).2.symm
                  · simpa only [Equiv.apply_symm_apply] using
                      (hσ' hjy_gt hgt (by simpa only [Equiv.apply_symm_apply] using hxw)).2
                · intro hyw
                  rcases lt_or_gt_of_ne (τ.symm.injective.ne hwx) with hlt | hgt
                  · simpa only [Equiv.apply_symm_apply] using
                      (hτ_lr hw_gt_τ hlt
                        (by simpa only [Equiv.apply_symm_apply] using hxy_adj.symm)).2.symm
                  · simpa only [Equiv.apply_symm_apply] using
                      (hτ_lr hjx_gt hgt (by simpa only [Equiv.apply_symm_apply] using hyw)).2
            let φ' := φk.trans (Equiv.swap x y)
            have hφ' : IsTrueTwinPerm G φ' := hφk.trans (isTrueTwinPerm_swap (Or.inr htwin))
            refine ⟨φ', hφ', fun i hi ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
            · have hi_eq : (σ0.trans φk) i = τ i := hagree i hlt
              have hnex : (σ0.trans φk) i ≠ x := σ'.injective.ne (ne_of_lt hlt)
              have hney : (σ0.trans φk) i ≠ y := by
                rw [hi_eq]; exact τ.injective.ne (ne_of_lt hlt)
              change Equiv.swap x y ((σ0.trans φk) i) = τ i
              rw [Equiv.swap_apply_of_ne_of_ne hnex hney, hi_eq]
            · have hi_k : i = kFin := Fin.ext heq
              rw [hi_k]
              change Equiv.swap x y x = y
              exact Equiv.swap_apply_left x y
    obtain ⟨φ, hφ, hall⟩ := hind (Fintype.card V) le_rfl hpos
    exact ⟨φ, hφ, Equiv.ext fun i ↦ (hall i i.isLt).symm⟩
  rcases hfirst_endpoint with h0 | hlast
  · obtain ⟨φ, hφ, heq⟩ := hmatch_from_first σ hσ h0
    exact ⟨φ, hφ, Or.inl heq⟩
  · have hmir_0 : mirrorOrder σ ⟨0, hpos⟩ =
        σ ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
      simp [mirrorOrder_apply, Fin.rev]
    obtain ⟨φ, hφ, heq⟩ := hmatch_from_first (mirrorOrder σ) hσ.mirror (hmir_0.symm ▸ hlast)
    exact ⟨φ, hφ, Or.inr heq⟩

/-- **Theorem `\ref{uniqueness}`** (`main.tex:1451-1471`) & **Proposition `\ref{freedom}`**
(`main.tex:1398-1400`): on any connected finite UIG `G`, all six vertex orderings —
(1) Interval ordering of a realizer,
(2) Consecutive Neighborhood Ordering,
(3) Left-Right Ordering,
(4) `minBFS(r)` from any anchor `r`,
(5) Indifference Ordering, and
(6) Bisimplicial Elimination Ordering —
define the exact same set of vertex orderings, and any two such orderings coincide up to reversal
and permutation of true twins. -/
theorem theorem_uniqueness [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G) :
    (∀ σ : Fin (Fintype.card V) ≃ V,
      [IsIntervalOrdering G σ,
       IsConsecutiveNeighborhoodOrdering G σ,
       IsLeftRightOrdering G σ,
       IsIndifferenceOrdering G σ,
       IsBisimplicialEliminationOrdering G σ].TFAE) ∧
    (∀ (r : V) (σ : Fin (Fintype.card V) ≃ V),
      IsAnchor G r → IsMinBFSOrderingFrom G r σ → IsLeftRightOrdering G σ) ∧
    (∀ σ τ : Fin (Fintype.card V) ≃ V,
      IsLeftRightOrdering G σ → IsLeftRightOrdering G τ →
      ∃ φ : Equiv.Perm V, IsTrueTwinPerm G φ ∧ (τ = σ.trans φ ∨ τ = (mirrorOrder σ).trans φ)) := by
  refine ⟨fun σ ↦ ?_, fun r σ hr hσ ↦ isLeftRightOrdering_of_minBFS_from_anchor G hconn hUIG hr hσ,
    fun _ _ hσ hτ ↦ leftRightOrdering_unique_up_to_mirror_and_trueTwins hconn hσ hτ⟩
  tfae_have 1 → 3 := IsIntervalOrdering.isLeftRightOrdering
  tfae_have 3 → 1 := IsLeftRightOrdering.isIntervalOrdering
  tfae_have 2 → 3 := isConsecutiveNeighborhoodOrdering_iff_isLeftRightOrdering.mp
  tfae_have 3 → 2 := isConsecutiveNeighborhoodOrdering_iff_isLeftRightOrdering.mpr
  tfae_have 3 → 4 := fun h ↦ by
    have ⟨h1, h2, _⟩ := isLeftRightOrdering_iff_patterns.mp h
    exact isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mpr
      (isBisimplicialEliminationOrdering_iff_patterns.mpr ⟨h1, h2⟩)
  tfae_have 4 → 5 := isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mp
  tfae_have 5 → 3 := isLeftRightOrdering_of_connected_bisimplicial hconn
  tfae_finish

/-- **Theorem `\ref{unique}`** (`main.tex:1430-1447`): on any connected finite UIG without true
twins (in particular, any prime UIG on `≥ 3` vertices), any two orderings from the six families
(Interval, CNO, Left-Right, `minBFS(r)` from an anchor `r`, Indifference, Bisimplicial) are equal
up to reversal (`τ = σ ∨ τ = mirrorOrder σ`). -/
theorem theorem_unique_of_no_trueTwins [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hnotrue : ∀ u v : V, ¬ G.IsTrueTwin u v)
    {σ τ : Fin (Fintype.card V) ≃ V}
    (hσ : IsLeftRightOrdering G σ) (hτ : IsLeftRightOrdering G τ) :
    τ = σ ∨ τ = mirrorOrder σ := by
  obtain ⟨φ, hφ, hcase⟩ := leftRightOrdering_unique_up_to_mirror_and_trueTwins hconn hσ hτ
  have hφ_id : φ = Equiv.refl V :=
    Equiv.ext fun v ↦ (isTrueTwinPerm_iff.mp hφ v).resolve_right (hnotrue v (φ v))
  rw [hφ_id] at hcase
  simpa using hcase

theorem theorem_unique_prime_uig [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 3 ≤ Nat.card V) (hprime : G.IsPrimeGraph)
    (hUIG : IsUnitIntervalGraph G) :
    (∀ σ : Fin (Fintype.card V) ≃ V,
      [IsIntervalOrdering G σ,
       IsConsecutiveNeighborhoodOrdering G σ,
       IsLeftRightOrdering G σ,
       IsIndifferenceOrdering G σ,
       IsBisimplicialEliminationOrdering G σ].TFAE) ∧
    (∀ (r : V) (σ : Fin (Fintype.card V) ≃ V),
      IsAnchor G r → IsMinBFSOrderingFrom G r σ → IsLeftRightOrdering G σ) ∧
    (∀ σ τ : Fin (Fintype.card V) ≃ V,
      IsLeftRightOrdering G σ → IsLeftRightOrdering G τ → τ = σ ∨ τ = mirrorOrder σ) := by
  have hconn : G.Connected := hprime.connected_of_three_le hcard
  have hnotrue : ∀ u v : V, ¬ G.IsTrueTwin u v := fun u v ht ↦
    SimpleGraph.HasTwinPair.not_isPrimeGraph_of_three_le
      (SimpleGraph.HasTwinPair.of_isTrueTwin ht) hcard hprime
  obtain ⟨h1, h2, _⟩ := theorem_uniqueness hconn hUIG
  exact ⟨h1, h2, fun _ _ hσ hτ ↦ theorem_unique_of_no_trueTwins hconn hnotrue hσ hτ⟩

/-- Remark (`main.tex:1477`): if a UIG contains true twins `x` and `x'`, there exists a unit
interval realizer assigning `x` and `x'` the exact same interval (`p x = p x'`). -/
theorem exists_realizer_eq_of_isTrueTwin {G : SimpleGraph V} (hUIG : IsUnitIntervalGraph G)
    {x x' : V} (ht : G.IsTrueTwin x x') :
    ∃ p : V → ℝ, (∀ u v : V, u ≠ v → (G.Adj u v ↔ |p u - p v| ≤ 1)) ∧ p x = p x' := by
  classical
  obtain ⟨p, hp⟩ := isIndifferenceGraph_iff.mp (isUnitIntervalGraph_iff_isIndifferenceGraph.mp hUIG)
  let p' : V → ℝ := Function.update p x' (p x)
  refine ⟨p', fun u v huv ↦ ?_, ?_⟩
  · by_cases hux' : u = x' <;> by_cases hvx' : v = x'
    · exact (huv (hux'.trans hvx'.symm)).elim
    · subst hux'
      simp only [p', Function.update_self, Function.update_of_ne hvx']
      by_cases hvx : v = x
      · subst hvx; simp [ht.1.symm]
      · rw [← ht.adj_iff hvx hvx', hp x v (Ne.symm hvx)]
    · subst hvx'
      simp only [p', Function.update_self, Function.update_of_ne hux']
      by_cases hux : u = x
      · subst hux; simp [ht.1]
      · rw [adj_comm, ← ht.adj_iff hux hux', adj_comm, hp u x hux]
    · simp only [p', Function.update_of_ne hux', Function.update_of_ne hvx']
      exact hp u v huv
  · dsimp only [p']
    rw [Function.update_self, Function.update_of_ne ht.ne]

/-- Remark (`main.tex:1478`): in the complement `Gᶜ` of a finite bipartite chain graph `G`, every
minimum-degree vertex of `Gᶜ` is an anchor of `Gᶜ` (so a single `minBFS` suffices). -/
theorem isAnchor_of_min_degree_compl_bipartiteChain [Fintype V]
    {G : SimpleGraph V} [DecidableRel Gᶜ.Adj]
    (h : IsBipartiteChain G) {v : V} (hmin : ∀ w : V, Gᶜ.degree v ≤ Gᶜ.degree w) :
    IsAnchor Gᶜ v := by
  classical
  obtain ⟨A, B, hnest⟩ := (isBipartiteChain_iff_exists_isNestedBipartition G).mp h
  have hmaxG : ∀ w : V, G.degree w ≤ G.degree v := fun w ↦ by
    have hv := G.degree_compl v
    have hw := G.degree_compl w
    have h1 := hmin w
    have hdv : G.degree v ≤ Fintype.card V - 1 := by
      have := G.degree_lt_card_verts v; omega
    have hdw : G.degree w ≤ Fintype.card V - 1 := by
      have := G.degree_lt_card_verts w; omega
    omega
  have hmain : ∀ (X Y : Set V), IsNestedBipartition G X Y → v ∈ X → IsAnchor Gᶜ v := by
    intro X Y hXY hvX
    obtain ⟨hdisj, hcov, hIX, hIY, hnestedX⟩ := isNestedBipartition_iff.mp hXY
    let M : ℝ := (Fintype.card V : ℝ) + 2
    have hM_pos : 0 < M := by positivity
    let Xf : Finset V := Finset.univ.filter (· ∈ X)
    let kY : V → ℕ := fun b ↦
      let S := Xf.filter (fun a ↦ G.Adj a b)
      if hS : S.Nonempty then (S.image fun v ↦ G.degree v).min' (hS.image _)
      else Fintype.card V + 1
    have hadj_iff : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b ↔ kY b ≤ G.degree a := by
      intro a haX b _
      dsimp only [kY]
      set S := Xf.filter (fun x ↦ G.Adj x b)
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceDIte]
        constructor
        · intro hab
          exact Finset.min'_le _ _ (Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haX⟩, hab⟩, rfl⟩)
        · intro hle
          obtain ⟨a0, ha0_mem, ha0_deg⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (S.image fun v ↦ G.degree v) (hS.image _))
          obtain ⟨ha0Xf, ha0b⟩ := Finset.mem_filter.mp ha0_mem
          have ha0X : a0 ∈ X := (Finset.mem_filter.mp ha0Xf).2
          rw [← ha0_deg] at hle
          rcases hnestedX a0 ha0X a haX with hsub | hsub
          · exact hsub ha0b
          · have hsub_f : G.neighborFinset a ⊆ G.neighborFinset a0 := fun w hw ↦
              (G.mem_neighborFinset a0 w).mpr (hsub ((G.mem_neighborFinset a w).mp hw))
            have heq : G.neighborFinset a = G.neighborFinset a0 :=
              Finset.eq_of_subset_of_card_le hsub_f
                (by rwa [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree])
            exact (G.mem_neighborFinset a b).mp (heq.symm ▸ (G.mem_neighborFinset a0 b).mpr ha0b)
      · simp only [hS, ↓reduceDIte]
        have hna : ¬ G.Adj a b := fun hab ↦
          hS ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haX⟩, hab⟩⟩
        have hlt : G.degree a < Fintype.card V + 1 := Nat.lt_succ_of_lt (G.degree_lt_card_verts a)
        exact iff_of_false hna (not_le_of_gt hlt)
    have hkY_bounds : ∀ b ∈ Y, 1 ≤ kY b ∧ kY b ≤ Fintype.card V + 1 := by
      intro b _
      dsimp only [kY]
      split_ifs with hS
      · obtain ⟨a0, ha0_mem, ha0_deg⟩ :=
          Finset.mem_image.mp (Finset.min'_mem _ (hS.image fun v ↦ G.degree v))
        obtain ⟨_, ha0b⟩ := Finset.mem_filter.mp ha0_mem
        rw [← ha0_deg]
        refine ⟨Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a0 b).mpr ha0b⟩,
          Nat.le_succ_of_le (le_of_lt (G.degree_lt_card_verts a0))⟩
      · omega
    let p : V → ℝ := fun w ↦
      if w ∈ X then -((G.degree w : ℝ) / M)
      else 1 - (((kY w : ℝ) - 1 / 2) / M)
    have hdeg_le_n : ∀ w : V, (G.degree w : ℝ) ≤ (Fintype.card V : ℝ) := fun w ↦
      Nat.cast_le.mpr (le_of_lt (G.degree_lt_card_verts w))
    refine isAnchor_iff.mpr ⟨p, fun u w huw ↦ ?_, fun w ↦ ?_⟩
    · by_cases huX : u ∈ X <;> by_cases hwX : w ∈ X
      · have hadj : Gᶜ.Adj u w := ⟨huw, hIX huX hwX huw⟩
        refine iff_of_true hadj ?_
        simp only [p, huX, hwX, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (G.degree w : ℝ) := Nat.cast_nonneg _
        have h3 := hdeg_le_n u; have h4 := hdeg_le_n w
        rw [abs_le]
        constructor
        · have hsub : -((G.degree u : ℝ) / M) - -((G.degree w : ℝ) / M) =
              ((G.degree w : ℝ) - G.degree u) / M := by ring
          rw [hsub, le_div_iff₀ hM_pos]; linarith
        · have hsub : -((G.degree u : ℝ) / M) - -((G.degree w : ℝ) / M) =
              ((G.degree w : ℝ) - G.degree u) / M := by ring
          rw [hsub, div_le_iff₀ hM_pos]; linarith
      · have hwY : w ∈ Y := (Set.eq_univ_iff_forall.mp hcov w).resolve_left hwX
        obtain ⟨hk1, hk2⟩ := hkY_bounds w hwY
        have hk1' : (1 : ℝ) ≤ (kY w : ℝ) := Nat.one_le_cast.mpr hk1
        have hk2' : (kY w : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast hk2
        simp only [p, huX, hwX, ↓reduceIte]
        have hpos_diff : 0 ≤ 1 - ((kY w : ℝ) - 1 / 2) / M - -((G.degree u : ℝ) / M) := by
          have h1 : ((kY w : ℝ) - 1 / 2) / M ≤ 1 := by rw [div_le_one hM_pos]; linarith
          have h2 : (0 : ℝ) ≤ (G.degree u : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hM_pos.le
          linarith
        rw [abs_sub_comm, abs_of_nonneg hpos_diff,
          show 1 - ((kY w : ℝ) - 1 / 2) / M - -((G.degree u : ℝ) / M) =
            1 + ((G.degree u : ℝ) - (kY w : ℝ) + 1 / 2) / M by ring]
        change (u ≠ w ∧ ¬ G.Adj u w) ↔ _
        rw [hadj_iff u huX w hwY, and_iff_right huw, not_le]
        constructor
        · intro hlt
          have hlt' : (G.degree u : ℝ) + 1 ≤ (kY w : ℝ) := by exact_mod_cast hlt
          have hneg : ((G.degree u : ℝ) - (kY w : ℝ) + 1 / 2) / M ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hM_pos.le
          linarith
        · intro hle
          have hneg : ((G.degree u : ℝ) - (kY w : ℝ) + 1 / 2) / M ≤ 0 := by linarith
          have hnum : (G.degree u : ℝ) - (kY w : ℝ) + 1 / 2 ≤ 0 := by
            have := (div_le_iff₀ hM_pos).mp hneg; linarith
          by_contra hge; push Not at hge
          have hge' : (kY w : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_le.mpr hge
          linarith
      · have huY : u ∈ Y := (Set.eq_univ_iff_forall.mp hcov u).resolve_left huX
        obtain ⟨hk1, hk2⟩ := hkY_bounds u huY
        have hk1' : (1 : ℝ) ≤ (kY u : ℝ) := Nat.one_le_cast.mpr hk1
        have hk2' : (kY u : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast hk2
        simp only [p, huX, hwX, ↓reduceIte]
        have hpos_diff : 0 ≤ 1 - ((kY u : ℝ) - 1 / 2) / M - -((G.degree w : ℝ) / M) := by
          have h1 : ((kY u : ℝ) - 1 / 2) / M ≤ 1 := by rw [div_le_one hM_pos]; linarith
          have h2 : (0 : ℝ) ≤ (G.degree w : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hM_pos.le
          linarith
        rw [abs_of_nonneg hpos_diff,
          show 1 - ((kY u : ℝ) - 1 / 2) / M - -((G.degree w : ℝ) / M) =
            1 + ((G.degree w : ℝ) - (kY u : ℝ) + 1 / 2) / M by ring]
        change (u ≠ w ∧ ¬ G.Adj u w) ↔ _
        rw [adj_comm, hadj_iff w hwX u huY, and_iff_right huw, not_le]
        constructor
        · intro hlt
          have hlt' : (G.degree w : ℝ) + 1 ≤ (kY u : ℝ) := by exact_mod_cast hlt
          have hneg : ((G.degree w : ℝ) - (kY u : ℝ) + 1 / 2) / M ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hM_pos.le
          linarith
        · intro hle
          have hneg : ((G.degree w : ℝ) - (kY u : ℝ) + 1 / 2) / M ≤ 0 := by linarith
          have hnum : (G.degree w : ℝ) - (kY u : ℝ) + 1 / 2 ≤ 0 := by
            have := (div_le_iff₀ hM_pos).mp hneg; linarith
          by_contra hge; push Not at hge
          have hge' : (kY u : ℝ) ≤ (G.degree w : ℝ) := Nat.cast_le.mpr hge
          linarith
      · have huY : u ∈ Y := (Set.eq_univ_iff_forall.mp hcov u).resolve_left huX
        have hwY : w ∈ Y := (Set.eq_univ_iff_forall.mp hcov w).resolve_left hwX
        have hadj : Gᶜ.Adj u w := ⟨huw, hIY huY hwY huw⟩
        refine iff_of_true hadj ?_
        obtain ⟨hu1, hu2⟩ := hkY_bounds u huY
        obtain ⟨hw1, hw2⟩ := hkY_bounds w hwY
        have hu1' : (1 : ℝ) ≤ (kY u : ℝ) := Nat.one_le_cast.mpr hu1
        have hu2' : (kY u : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast hu2
        have hw1' : (1 : ℝ) ≤ (kY w : ℝ) := Nat.one_le_cast.mpr hw1
        have hw2' : (kY w : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast hw2
        simp only [p, huX, hwX, ↓reduceIte,
          show 1 - ((kY u : ℝ) - 1 / 2) / M - (1 - ((kY w : ℝ) - 1 / 2) / M) =
            ((kY w : ℝ) - (kY u : ℝ)) / M by ring]
        rw [abs_le]
        constructor
        · rw [le_div_iff₀ hM_pos]; linarith
        · rw [div_le_iff₀ hM_pos]; linarith
    · simp only [p, hvX, ↓reduceIte]
      by_cases hwX : w ∈ X
      · simp only [hwX, ↓reduceIte]
        have hle : (G.degree w : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_le.mpr (hmaxG w)
        have := div_le_div_of_nonneg_right hle hM_pos.le
        linarith
      · simp only [hwX, ↓reduceIte]
        have hwY : w ∈ Y := (Set.eq_univ_iff_forall.mp hcov w).resolve_left hwX
        obtain ⟨_, hw2⟩ := hkY_bounds w hwY
        have hw2' : (kY w : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast hw2
        have h1 : ((kY w : ℝ) - 1 / 2) / M ≤ 1 := by rw [div_le_one hM_pos]; linarith
        have h2 : (0 : ℝ) ≤ (G.degree v : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hM_pos.le
        linarith
  obtain ⟨hdisj, hcov, hIA, hIB, _⟩ := isNestedBipartition_iff.mp hnest
  by_cases hvA : v ∈ A
  · exact hmain A B hnest hvA
  · have hvB : v ∈ B := (Set.eq_univ_iff_forall.mp hcov v).resolve_left hvA
    have hswap : IsNestedBipartition G B A :=
      isNestedBipartition_iff.mpr
        ⟨hdisj.symm, Set.union_comm B A ▸ hcov, hIB, hIA, hnest.nested_right⟩
    exact hmain B A hswap hvB

end OrderingUniqueness

end Papers.arxiv_2605_02387
