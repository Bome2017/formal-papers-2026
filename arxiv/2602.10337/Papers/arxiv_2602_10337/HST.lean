module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski, Guy
   Even, Agnieszka Tatarczuk, "Online Bisection with Ring Demands", arXiv:2602.10337,
   https://arxiv.org/abs/2602.10337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.Linarith

/-!
# Hierarchically Well-Separated Trees (HSTs)

Core data structure and structural invariants for $\tau$-separated hierarchically well-separated
trees ($\tau$-HSTs), used by both the discrete-grid FRT probabilistic embedding (`FRT.lean`) and
the recursive $O(\log |S|)$-competitive HST-MTS algorithm (`HstMts.lean`).

## Main definitions

* `Papers.arxiv_2602_10337.HST`: rooted tree with leaves in `S` and real weights at internal
  nodes.
* `Papers.arxiv_2602_10337.HST.leafCount`, `HST.leaves`, `HST.rootWeight`: leaf count, leaf set,
  and root edge weight.
* `Papers.arxiv_2602_10337.HST.IsWellFormed`, `HST.IsTauSeparated`: structural well-formedness
  (degree $\ge 2$, positive weights, pairwise disjoint child leaf sets) and $\tau$-separation.
* `Papers.arxiv_2602_10337.HST.hstDist`: ultrametric distance $2 W_{\mathrm{LCA}(u, v)}$
  induced by an HST.

## Main results

* `Papers.arxiv_2602_10337.HST.leafCount_eq_card_leaves`: for well-formed HSTs,
  `leafCount T = (leaves T).card`.
* `Papers.arxiv_2602_10337.HST.hstDist_node_of_same_child`, `HST.hstDist_node_of_diff_child`:
  exact recursive characterization of `hstDist` across internal-node children.
* `Papers.arxiv_2602_10337.HST.hstDist_le_two_mul_weight`: diameter bound $d_T(u, v) \le 2 w$
  for $\tau \ge 1$.
-/

public section

namespace Papers.arxiv_2602_10337

/-- A rooted hierarchically well-separated tree with leaves in `S` and real weights at internal
nodes. Lives in `Type` so it can be stored directly inside `BehavioralStrategy.Mem`. -/
inductive HST (S : Type) : Type
  | leaf (x : S) : HST S
  | node (weight : ℝ) (children : List (HST S)) : HST S

namespace HST

variable {S : Type}

/-- Number of leaves of an HST. -/
def leafCount : HST S → ℕ
  | leaf _ => 1
  | node _ cs => leafCountList cs
where
  /-- Sum of leaf counts over a list of child HSTs. -/
  leafCountList : List (HST S) → ℕ
    | [] => 0
    | c :: cs => leafCount c + leafCountList cs

@[simp]
theorem leafCount_leaf (x : S) : leafCount (leaf x) = 1 := by rfl

/-- Finset of leaves of an HST. -/
def leaves [DecidableEq S] : HST S → Finset S
  | leaf x => {x}
  | node _ cs => leavesList cs
where
  /-- Union of leaf sets over a list of child HSTs. -/
  leavesList : List (HST S) → Finset S
    | [] => ∅
    | c :: cs => leaves c ∪ leavesList cs

@[simp]
theorem leaves_leaf [DecidableEq S] (x : S) : leaves (leaf x) = {x} := by rfl

theorem mem_leaves_leaf [DecidableEq S] (x y : S) :
    y ∈ leaves (leaf x) ↔ y = x := by
  simp [leaves]

private lemma mem_leavesList_iff [DecidableEq S] (cs : List (HST S)) (y : S) :
    y ∈ leaves.leavesList cs ↔ ∃ c ∈ cs, y ∈ leaves c := by
  induction cs with
  | nil => simp [leaves.leavesList]
  | cons c cs ih =>
    simp only [leaves.leavesList, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨c', hc', h⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', h⟩
    · rintro ⟨c', rfl | hc', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', hc', h⟩

theorem mem_leaves_node [DecidableEq S] (w : ℝ) (cs : List (HST S)) (y : S) :
    y ∈ leaves (node w cs) ↔ ∃ c ∈ cs, y ∈ leaves c :=
  mem_leavesList_iff cs y

/-- Structural well-formedness of an HST: every internal node has positive weight, at least `2`
children, well-formed children, and pairwise disjoint child leaf sets. -/
def IsWellFormed [DecidableEq S] : HST S → Prop
  | leaf _ => True
  | node w cs =>
      0 < w ∧ 2 ≤ cs.length ∧ IsWellFormedList cs ∧
        cs.Pairwise (fun c₁ c₂ ↦ Disjoint (leaves c₁) (leaves c₂))
where
  /-- Conjunction of `IsWellFormed` over a list of children. -/
  IsWellFormedList : List (HST S) → Prop
    | [] => True
    | c :: cs => IsWellFormed c ∧ IsWellFormedList cs

theorem isWellFormed_leaf [DecidableEq S] (x : S) : IsWellFormed (leaf x) := by trivial

private lemma isWellFormedList_iff [DecidableEq S] (cs : List (HST S)) :
    IsWellFormed.IsWellFormedList cs ↔ ∀ c ∈ cs, IsWellFormed c := by
  induction cs with
  | nil => simp [IsWellFormed.IsWellFormedList]
  | cons c cs ih =>
    simp [IsWellFormed.IsWellFormedList, ih]

theorem isWellFormed_node_iff [DecidableEq S] (w : ℝ) (cs : List (HST S)) :
    IsWellFormed (node w cs) ↔
      0 < w ∧ 2 ≤ cs.length ∧ (∀ c ∈ cs, IsWellFormed c) ∧
        cs.Pairwise (fun c₁ c₂ ↦ Disjoint (leaves c₁) (leaves c₂)) := by
  simp [IsWellFormed, isWellFormedList_iff]

/-- Every internal node weight drops by at least a factor of `τ` at every internal child. -/
def IsTauSeparated (τ : ℝ) : HST S → Prop
  | leaf _ => True
  | node w cs => IsTauSeparatedList τ w cs
where
  /-- Conjunction of `τ`-separation over children of a node of weight `w`. -/
  IsTauSeparatedList (τ w : ℝ) : List (HST S) → Prop
    | [] => True
    | c :: cs =>
        IsTauSeparated τ c ∧ (∀ w' cs', c = node w' cs' → w' ≤ w / τ) ∧
          IsTauSeparatedList τ w cs

theorem isTauSeparated_leaf (τ : ℝ) (x : S) : IsTauSeparated τ (leaf x) := by trivial

private lemma isTauSeparatedList_iff (τ w : ℝ) (cs : List (HST S)) :
    IsTauSeparated.IsTauSeparatedList τ w cs ↔
      ∀ c ∈ cs, IsTauSeparated τ c ∧ ∀ w' cs', c = node w' cs' → w' ≤ w / τ := by
  induction cs with
  | nil => simp [IsTauSeparated.IsTauSeparatedList]
  | cons c cs ih =>
    simp only [IsTauSeparated.IsTauSeparatedList, ih, List.mem_cons, forall_eq_or_imp]
    tauto

theorem isTauSeparated_node_iff (τ w : ℝ) (cs : List (HST S)) :
    IsTauSeparated τ (node w cs) ↔
      ∀ c ∈ cs, IsTauSeparated τ c ∧ ∀ w' cs', c = node w' cs' → w' ≤ w / τ :=
  isTauSeparatedList_iff τ w cs

private lemma leafCountList_eq_sum (cs : List (HST S)) :
    leafCount.leafCountList cs = (cs.map leafCount).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [leafCount.leafCountList, ih]

theorem leafCount_node (w : ℝ) (cs : List (HST S)) :
    leafCount (node w cs) = (cs.map leafCount).sum :=
  leafCountList_eq_sum cs

theorem leafCount_eq_card_leaves [DecidableEq S] {T : HST S} (hwf : IsWellFormed T) :
    leafCount T = (leaves T).card := by
  match T with
  | leaf x => simp [leafCount, leaves]
  | node w cs =>
    rw [isWellFormed_node_iff] at hwf
    obtain ⟨_, _, hwf_cs, hpw⟩ := hwf
    have haux : ∀ (l : List (HST S)), (∀ c ∈ l, IsWellFormed c) →
        (∀ c ∈ l, leafCount c = (leaves c).card) →
        l.Pairwise (fun c₁ c₂ ↦ Disjoint (leaves c₁) (leaves c₂)) →
        leafCount.leafCountList l = (leaves.leavesList l).card := by
      intro l
      induction l with
      | nil => intros; simp [leafCount.leafCountList, leaves.leavesList]
      | cons c rest ih =>
        intro hw hrec hp
        rw [List.pairwise_cons] at hp
        have hdisj : Disjoint (leaves c) (leaves.leavesList rest) := by
          rw [Finset.disjoint_left]
          intro x hx hxr
          rcases (mem_leavesList_iff rest x).mp hxr with ⟨c', hc', hxc'⟩
          exact Finset.disjoint_left.mp (hp.1 c' hc') hx hxc'
        simp only [leafCount.leafCountList, leaves.leavesList]
        rw [Finset.card_union_of_disjoint hdisj, hrec c List.mem_cons_self,
          ih (fun d hd ↦ hw d (List.mem_cons_of_mem c hd))
            (fun d hd ↦ hrec d (List.mem_cons_of_mem c hd)) hp.2]
    exact haux cs hwf_cs (fun c hc ↦ leafCount_eq_card_leaves (hwf_cs c hc)) hpw
termination_by sizeOf T

theorem leaves_nonempty [DecidableEq S] {T : HST S} (hwf : IsWellFormed T) :
    (leaves T).Nonempty := by
  match T with
  | leaf x => exact ⟨x, by simp [leaves]⟩
  | node w cs =>
    rw [isWellFormed_node_iff] at hwf
    obtain ⟨_, hlen, hwf_cs, _⟩ := hwf
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      obtain ⟨x, hx⟩ := leaves_nonempty (hwf_cs c List.mem_cons_self)
      exact ⟨x, (mem_leaves_node w (c :: rest) x).mpr ⟨c, List.mem_cons_self, hx⟩⟩
termination_by sizeOf T

theorem leafCount_pos [DecidableEq S] {T : HST S} (hwf : IsWellFormed T) :
    0 < leafCount T := by
  rw [leafCount_eq_card_leaves hwf]
  exact Finset.card_pos.mpr (leaves_nonempty hwf)

theorem leafCount_child_lt [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : IsWellFormed (node w cs)) {c : HST S} (hc : c ∈ cs) :
    leafCount c < leafCount (node w cs) := by
  rw [isWellFormed_node_iff] at hwf
  obtain ⟨_, hlen, hwf_cs, hpw⟩ := hwf
  rw [leafCount_node]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hex_other : ∃ j : ℕ, ∃ hj : j < cs.length, j ≠ i := by
    by_cases h0 : i = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  rcases hex_other with ⟨j, hj, hji⟩
  have hpos_j : 0 < leafCount cs[j] := leafCount_pos (hwf_cs cs[j] (List.getElem_mem hj))
  have hsum_ge : leafCount cs[i] + leafCount cs[j] ≤ (cs.map leafCount).sum := by
    have hmem_le : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
      intro l x hx
      induction l with
      | nil => cases hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hxs
        · simp
        · have := ih hxs; simp; omega
    have h1 : ∀ (l : List ℕ) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
        a ≠ b → l[a] + l[b] ≤ l.sum := by
      intro l
      induction l with
      | nil => intro a _ ha; simp at ha
      | cons x xs ih =>
        intro a b ha hb hab
        cases a with
        | zero =>
          cases b with
          | zero => exact absurd rfl hab
          | succ b' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
            have hle := hmem_le xs _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
            omega
        | succ a' =>
          cases b with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
            have hle := hmem_le xs _ (List.getElem_mem (Nat.lt_of_succ_lt_succ ha))
            omega
          | succ b' =>
            simp only [List.getElem_cons_succ, List.sum_cons]
            have := ih a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
              (fun h ↦ hab (congrArg Nat.succ h))
            omega
    have := h1 (cs.map leafCount) i j (by simpa using hi) (by simpa using hj) hji.symm
    simpa using this
  omega

/-- Ultrametric distance induced by an HST: $0$ if `u = v`, otherwise $2 w$ at the lowest common
ancestor node separating `u` and `v`. -/
def hstDist [DecidableEq S] : HST S → S → S → ℝ
  | leaf _, _, _ => 0
  | node w cs, u, v =>
      if u = v then 0 else hstDistList w cs u v
where
  /-- Search children for one containing both `u` and `v`, else return `2 * w`. -/
  hstDistList (w : ℝ) : List (HST S) → S → S → ℝ
    | [], _, _ => 2 * w
    | c :: cs, u, v =>
        if u ∈ leaves c ∧ v ∈ leaves c then hstDist c u v else hstDistList w cs u v

@[simp]
theorem hstDist_leaf [DecidableEq S] (x u v : S) : hstDist (leaf x) u v = 0 := by rfl

@[simp]
theorem hstDist_self [DecidableEq S] (T : HST S) (u : S) :
    hstDist T u u = 0 := by
  cases T with
  | leaf _ => rfl
  | node _ _ => simp [hstDist]

theorem hstDist_nonneg [DecidableEq S] {T : HST S} (hwf : IsWellFormed T) (u v : S) :
    0 ≤ hstDist T u v := by
  match T with
  | leaf _ => simp [hstDist]
  | node w cs =>
    rw [isWellFormed_node_iff] at hwf
    obtain ⟨hw, _, hwf_cs, _⟩ := hwf
    unfold hstDist
    split_ifs
    · exact le_rfl
    · have haux : ∀ (l : List (HST S)), (∀ c ∈ l, IsWellFormed c) →
          (∀ c ∈ l, 0 ≤ hstDist c u v) → 0 ≤ hstDist.hstDistList w l u v := by
        intro l
        induction l with
        | nil => intros; simp [hstDist.hstDistList]; linarith
        | cons c rest ih =>
          intro h1 h2
          unfold hstDist.hstDistList
          split_ifs
          · exact h2 c List.mem_cons_self
          · exact ih (fun d hd ↦ h1 d (List.mem_cons_of_mem c hd))
              (fun d hd ↦ h2 d (List.mem_cons_of_mem c hd))
      exact haux cs hwf_cs (fun c hc ↦ hstDist_nonneg (hwf_cs c hc) u v)
termination_by sizeOf T

theorem hstDist_comm [DecidableEq S] (T : HST S) (u v : S) :
    hstDist T u v = hstDist T v u := by
  match T with
  | leaf _ => rfl
  | node w cs =>
    unfold hstDist
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      have haux : ∀ (l : List (HST S)), (∀ c ∈ l, hstDist c u v = hstDist c v u) →
          hstDist.hstDistList w l u v = hstDist.hstDistList w l v u := by
        intro l
        induction l with
        | nil => intros; rfl
        | cons c rest ih =>
          intro hrec
          unfold hstDist.hstDistList
          have heq : (u ∈ leaves c ∧ v ∈ leaves c) ↔ (v ∈ leaves c ∧ u ∈ leaves c) := and_comm
          by_cases h : u ∈ leaves c ∧ v ∈ leaves c
          · simp only [h.1, h.2, and_self, ↓reduceIte]
            exact hrec c List.mem_cons_self
          · have h' : ¬(v ∈ leaves c ∧ u ∈ leaves c) := fun hv ↦ h (heq.mpr hv)
            simp only [h, h', ↓reduceIte]
            exact ih (fun d hd ↦ hrec d (List.mem_cons_of_mem c hd))
      exact haux cs (fun c _ ↦ hstDist_comm c u v)
termination_by sizeOf T

theorem hstDist_node_of_same_child [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : IsWellFormed (node w cs)) {c : HST S} (hc : c ∈ cs) {u v : S}
    (hu : u ∈ leaves c) (hv : v ∈ leaves c) :
    hstDist (node w cs) u v = hstDist c u v := by
  by_cases huv : u = v
  · subst huv; simp [hstDist_self]
  · rw [isWellFormed_node_iff] at hwf
    obtain ⟨_, _, _, hpw⟩ := hwf
    conv_lhs => unfold hstDist
    simp only [huv, ↓reduceIte]
    have haux : ∀ (l : List (HST S)), c ∈ l →
        l.Pairwise (fun c₁ c₂ ↦ Disjoint (leaves c₁) (leaves c₂)) →
        hstDist.hstDistList w l u v = hstDist c u v := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons d rest ih =>
        intro hmem hp
        rw [List.pairwise_cons] at hp
        unfold hstDist.hstDistList
        rcases List.mem_cons.mp hmem with rfl | hrest
        · simp only [hu, hv, and_self, ↓reduceIte]
        · have hnot : ¬(u ∈ leaves d ∧ v ∈ leaves d) := by
            rintro ⟨hud, _⟩
            exact Finset.disjoint_left.mp (hp.1 c hrest) hud hu
          simp only [hnot, ↓reduceIte]
          exact ih hrest hp.2
    exact haux cs hc hpw

theorem hstDist_node_of_diff_child [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : IsWellFormed (node w cs)) {c₁ c₂ : HST S}
    (hc₁ : c₁ ∈ cs) (hc₂ : c₂ ∈ cs) (hne_idx : Disjoint (leaves c₁) (leaves c₂))
    {u v : S} (hu : u ∈ leaves c₁) (hv : v ∈ leaves c₂) :
    hstDist (node w cs) u v = 2 * w := by
  have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hne_idx hu (h ▸ hv)
  rw [isWellFormed_node_iff] at hwf
  obtain ⟨_, _, _, hpw⟩ := hwf
  unfold hstDist
  simp only [huv, ↓reduceIte]
  have hnone : ∀ d ∈ cs, ¬(u ∈ leaves d ∧ v ∈ leaves d) := by
    intro d hd ⟨hud, hvd⟩
    have hdisj_or : ∀ {a b : HST S}, a ∈ cs → b ∈ cs →
        a = b ∨ Disjoint (leaves a) (leaves b) := by
      intro a b ha hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      by_cases hij : i = j
      · left; subst hij; rfl
      · right
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
        · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
    have h1 : d = c₁ := by
      rcases hdisj_or hd hc₁ with rfl | hdj
      · rfl
      · exact absurd hu (Finset.disjoint_left.mp hdj hud)
    have h2 : d = c₂ := by
      rcases hdisj_or hd hc₂ with rfl | hdj
      · rfl
      · exact absurd hv (Finset.disjoint_left.mp hdj hvd)
    rw [h1] at h2
    subst h2
    exact Finset.disjoint_left.mp hne_idx hu hu
  have haux : ∀ (l : List (HST S)), (∀ d ∈ l, ¬(u ∈ leaves d ∧ v ∈ leaves d)) →
      hstDist.hstDistList w l u v = 2 * w := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons d rest ih =>
      intro hn
      unfold hstDist.hstDistList
      have hd := hn d List.mem_cons_self
      simp only [hd, ↓reduceIte]
      exact ih (fun e he ↦ hn e (List.mem_cons_of_mem d he))
  exact haux cs hnone

private lemma hstDist_le_two_mul_weight_aux [DecidableEq S] {τ : ℝ} (hτ : 1 ≤ τ)
    (u v : S) (T : HST S) (W : ℝ) (hW : 0 ≤ W) (hwf : IsWellFormed T)
    (hsep : IsTauSeparated τ T) (hle : ∀ w' cs', T = node w' cs' → w' ≤ W) :
    hstDist T u v ≤ 2 * W := by
  match T with
  | leaf _ => simp [hstDist]; linarith
  | node w' cs' =>
    have hw'_le : w' ≤ W := hle w' cs' rfl
    rw [isWellFormed_node_iff] at hwf
    rw [isTauSeparated_node_iff] at hsep
    obtain ⟨hw'_pos, _, hwf_cs', _⟩ := hwf
    unfold hstDist
    split_ifs
    · linarith
    · have hlist : ∀ (l : List (HST S)), (∀ c ∈ l, IsWellFormed c) →
          (∀ c ∈ l, IsTauSeparated τ c ∧ ∀ w'' cs'', c = node w'' cs'' → w'' ≤ w' / τ) →
          (∀ c ∈ l, ∀ W', 0 ≤ W' → IsWellFormed c → IsTauSeparated τ c →
            (∀ w'' cs'', c = node w'' cs'' → w'' ≤ W') → hstDist c u v ≤ 2 * W') →
          hstDist.hstDistList w' l u v ≤ 2 * W := by
        intro l
        induction l with
        | nil => intros; simp [hstDist.hstDistList]; linarith
        | cons c rest ih =>
          intro h1 h2 hrec
          unfold hstDist.hstDistList
          split_ifs
          · refine hrec c List.mem_cons_self W hW (h1 c List.mem_cons_self)
              (h2 c List.mem_cons_self).1 (fun w'' cs'' heq ↦ ?_)
            have hdiv : w'' ≤ w' / τ := (h2 c List.mem_cons_self).2 w'' cs'' heq
            have hle' : w' / τ ≤ w' := div_le_self hw'_pos.le hτ
            linarith
          · exact ih (fun d hd ↦ h1 d (List.mem_cons_of_mem c hd))
              (fun d hd ↦ h2 d (List.mem_cons_of_mem c hd))
              (fun d hd ↦ hrec d (List.mem_cons_of_mem c hd))
      exact hlist cs' hwf_cs' hsep (fun c _ W' hW' hw' hs' hl' ↦
        hstDist_le_two_mul_weight_aux hτ u v c W' hW' hw' hs' hl')
termination_by sizeOf T

theorem hstDist_le_two_mul_weight [DecidableEq S] {τ : ℝ} (hτ : 1 ≤ τ)
    {w : ℝ} {cs : List (HST S)} (hwf : IsWellFormed (node w cs))
    (hsep : IsTauSeparated τ (node w cs)) (u v : S) :
    hstDist (node w cs) u v ≤ 2 * w :=
  hstDist_le_two_mul_weight_aux hτ u v (node w cs) w
    (by rw [isWellFormed_node_iff] at hwf; exact hwf.1.le) hwf hsep
    (fun _ _ h ↦ by injection h with hw _; exact hw.symm.le)

/-- Root weight of an HST (or `0` for a single leaf). -/
def rootWeight : HST S → ℝ
  | leaf _ => 0
  | node w _ => w

@[simp]
theorem rootWeight_leaf (x : S) : rootWeight (leaf x) = 0 := by rfl

@[simp]
theorem rootWeight_node (w : ℝ) (cs : List (HST S)) : rootWeight (node w cs) = w := by rfl

theorem rootWeight_nonneg [DecidableEq S] {T : HST S} (hwf : IsWellFormed T) :
    0 ≤ rootWeight T := by
  cases T with
  | leaf _ => exact le_rfl
  | node w cs => rw [isWellFormed_node_iff] at hwf; exact hwf.1.le

end HST

end Papers.arxiv_2602_10337

end
