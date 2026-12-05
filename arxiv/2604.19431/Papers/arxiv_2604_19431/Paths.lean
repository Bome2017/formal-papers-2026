module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro G. Buda, Giuseppe Primiero,
   Leonardo Ceragioli, Melissa Antonelli, "Counting Worlds Branching Time Semantics for post-hoc
   Bias Mitigation in generative AI", arXiv:2604.19431, https://arxiv.org/abs/2604.19431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19431.Syntax
public import Papers.arxiv_2604_19431.Tree

import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp

/-! # Paths, Complete Paths, and `Φ_Σ` Compatibility in `CTLF`

This module formalizes Definitions 3, 4, and 5 (`def:path`, `def:setofpaths`, `def:AltPg`,
`main.tex:246-294`) of `arXiv:2604.19431`, together with the structural path-counting theorems
asserted in Definition 2 (`main.tex:213-214, 227`) and Definition 5 (`main.tex:280`).

## Main definitions

* `Papers.arxiv_2604_19431.Path`: a step-by-step `R_f`-connected sequence of worlds
  `π_{[i.x, j.z]}`.
* `Papers.arxiv_2604_19431.Path.IsComplete`: root-to-leaf complete paths `π*`.
* `Papers.arxiv_2604_19431.Path.Subpath`: subpath containment `π₁ ⊆ π₂`.
* `Papers.arxiv_2604_19431.completePaths`: the set `Π*` of all complete paths.
* `Papers.arxiv_2604_19431.pathsFrom`: the set `Π^{[i.j]}` of paths from `w_{i.j}` to `Wⁿ`.
* `Papers.arxiv_2604_19431.phiSigma`, `sigmaCompletePaths`, `sigmaPathsFrom`: the
  `Σ`-compatibility filter `Φ_Σ`, `Π*_Σ`, and `Π^{[i.j]}_Σ`.
* `Papers.arxiv_2604_19431.rfOnPath`: path-restricted forward reachability `R_f^w ∩ π`.

## Main results

* `Path.step_rel_iff_re`: equivalent path characterization via `R_e` (`main.tex:254`).
* `existsUnique_path_between` and `existsUnique_completePath_of_leaf`: uniqueness of the
  root-to-leaf path for each of the `l^n` leaf worlds (`main.tex:213-214`).
* `ncard_completePaths` and `ncard_pathsFrom`: `|Π*| = l^n` and `|Π^{[i.j]}| = l^{n - i}`
  (`main.tex:227`).
* `mem_sigmaCompletePaths_iff_count_eq`: count characterization of `Π*_Σ` (`main.tex:280`).
* `ncard_rfOnPath`: path-restricted forward suffix cardinality `n - i + 1`.
-/

public section

namespace Papers.arxiv_2604_19431

/-- A path `π_{[i.x, j.z]}` in the counting-worlds tree (Definition 3, `main.tex:246-251`),
generalized to `i ≤ j` so singleton leaf paths in `Π^{[n.k]}` are uniformly represented. -/
@[ext]
structure Path (l n : ℕ) where
  /-- Ordered list of worlds along the path. -/
  worlds : List (World l n)
  /-- Every path contains at least one world. -/
  nonempty : worlds ≠ []
  /-- Consecutive worlds advance by one time step along `R_f`. -/
  step_rel : worlds.IsChain (fun w₁ w₂ ↦ directChild w₁ w₂)
  deriving DecidableEq

namespace Path

/-- Starting world `w_{i.x}` of a path. -/
def head {l n : ℕ} (π : Path l n) : World l n :=
  π.worlds.head π.nonempty

/-- Ending world `w_{j.z}` of a path. -/
def last {l n : ℕ} (π : Path l n) : World l n :=
  π.worlds.getLast π.nonempty

/-- Length `|π|` (number of worlds) of a path. -/
def length {l n : ℕ} (π : Path l n) : ℕ :=
  π.worlds.length

/-- The underlying world list length equals `π.length`. -/
theorem worlds_length {l n : ℕ} (π : Path l n) : π.worlds.length = π.length := by rfl

instance {l n : ℕ} : Membership (World l n) (Path l n) where
  mem π w := w ∈ π.worlds

@[simp]
theorem mem_iff {l n : ℕ} {π : Path l n} {w : World l n} :
    w ∈ π ↔ w ∈ π.worlds := by exact Iff.rfl

/-- A path `π*` is complete if it begins at a root world in `W¹` and ends at a leaf world in `Wⁿ`
(`main.tex:254-256`). -/
def IsComplete {l n : ℕ} (π : Path l n) : Prop :=
  π.head ∈ rootWorlds l n ∧ π.last ∈ leafWorlds l n

/-- Characterization of `Path.IsComplete`. -/
theorem isComplete_iff {l n : ℕ} {π : Path l n} :
    π.IsComplete ↔ π.head ∈ rootWorlds l n ∧ π.last ∈ leafWorlds l n := by exact Iff.rfl

/-- Subpath inclusion `π₁ ⊆ π₂` (`main.tex:335`). -/
def Subpath {l n : ℕ} (π₁ π₂ : Path l n) : Prop :=
  ∀ w : World l n, w ∈ π₁ → w ∈ π₂

/-- Reflexivity of subpath inclusion. -/
theorem subpath_refl {l n : ℕ} (π : Path l n) : π.Subpath π := fun _ hw ↦ hw

/-- Membership monotonicity along subpath inclusion. -/
theorem mem_of_subpath {l n : ℕ} {π₁ π₂ : Path l n} (h : π₁.Subpath π₂) {w : World l n}
    (hw : w ∈ π₁) : w ∈ π₂ := h w hw

/-- Equivalent path step-chain characterization using `R_e` instead of `R_f` (`main.tex:254`). -/
theorem step_rel_iff_re {l n : ℕ} (ws : List (World l n)) :
    ws.IsChain (fun w₁ w₂ ↦ w₂.step = w₁.step + 1 ∧ rf w₁ w₂) ↔
      ws.IsChain (fun w₁ w₂ ↦ w₂.step = w₁.step + 1 ∧ re w₂ w₁) := by
  have hfn : (fun w₁ w₂ : World l n ↦ w₂.step = w₁.step + 1 ∧ rf w₁ w₂) =
      (fun w₁ w₂ : World l n ↦ w₂.step = w₁.step + 1 ∧ re w₂ w₁) := by
    funext w₁ w₂
    exact propext (and_congr_right fun _ ↦ (re_iff_rf_swap w₂ w₁).symm)
  rw [hfn]

/-- Direct-child chain agrees with the explicit `(step + 1, R_f)` chain. -/
theorem isChain_directChild_iff {l n : ℕ} (ws : List (World l n)) :
    ws.IsChain (fun w₁ w₂ ↦ directChild w₁ w₂) ↔
      ws.IsChain (fun w₁ w₂ ↦ w₂.step = w₁.step + 1 ∧ rf w₁ w₂) := by
  have hfn : (fun w₁ w₂ : World l n ↦ directChild w₁ w₂) =
      (fun w₁ w₂ : World l n ↦ w₂.step = w₁.step + 1 ∧ rf w₁ w₂) := by
    funext w₁ w₂
    exact propext (directChild_iff_rf w₁ w₂)
  rw [hfn]

/-- Length and endpoint relation along any nonempty `directChild`-chain. -/
private theorem chain_len_spec {l n : ℕ} :
    ∀ (ws : List (World l n)) (hne : ws ≠ []),
      ws.IsChain (fun w₁ w₂ ↦ directChild w₁ w₂) →
        ws.length ≤ (ws.getLast hne).step ∧
        ws.length = (ws.getLast hne).step - (ws.head hne).step + 1 ∧
        rf (ws.head hne) (ws.getLast hne) := by
  intro ws
  induction ws with
  | nil => intro hne; exact (hne rfl).elim
  | cons w₁ rest ih =>
    intro hne hc
    cases rest with
    | nil =>
      exact ⟨w₁.step_pos, by simp, rf_refl w₁⟩
    | cons w₂ tail =>
      have hdc : directChild w₁ w₂ := List.IsChain.rel hc
      have hrf12 : rf w₁ w₂ := rf_of_directChild hdc
      have hstep12 : w₂.step = w₁.step + 1 := ((directChild_iff_rf w₁ w₂).mp hdc).1
      have hc' : (w₂ :: tail).IsChain (fun a b ↦ directChild a b) := List.IsChain.tail hc
      obtain ⟨_, hlen_eq, hrf2last⟩ := ih (List.cons_ne_nil _ _) hc'
      have hlast_eq :
          (w₁ :: w₂ :: tail).getLast hne = (w₂ :: tail).getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil _ _)
      have hhead2 : (w₂ :: tail).head (List.cons_ne_nil _ _) = w₂ := rfl
      have hhead1 : (w₁ :: w₂ :: tail).head hne = w₁ := rfl
      rw [hhead2] at hlen_eq hrf2last
      have hrf1last : rf w₁ ((w₁ :: w₂ :: tail).getLast hne) := by
        rw [hlast_eq]
        exact rf_trans hrf12 hrf2last
      have hstep2_le : w₂.step ≤ ((w₂ :: tail).getLast (List.cons_ne_nil _ _)).step :=
        rf_step_le hrf2last
      have hstep1_pos : 1 ≤ w₁.step := w₁.step_pos
      have hlen_new : (w₁ :: w₂ :: tail).length =
          ((w₁ :: w₂ :: tail).getLast hne).step - w₁.step + 1 := by
        rw [hlast_eq, List.length_cons, hlen_eq]
        omega
      have hstep1_le : w₁.step ≤ ((w₁ :: w₂ :: tail).getLast hne).step := rf_step_le hrf1last
      refine ⟨by rw [hlen_new]; omega, ?_, ?_⟩
      · rw [hhead1]; exact hlen_new
      · rw [hhead1]; exact hrf1last

/-- Every element of a nonempty `directChild`-chain is uniquely determined as an ancestor of
its last world. -/
private theorem chain_getElem_spec {l n : ℕ} :
    ∀ (ws : List (World l n)) (hne : ws ≠ []) (hc : ws.IsChain (fun w₁ w₂ ↦ directChild w₁ w₂))
      (k : ℕ) (hk : k < ws.length),
      ws[k] = ancestorWorld (ws.getLast hne) (ws.length - 1 - k)
        (by have hle := (chain_len_spec ws hne hc).1; omega) := by
  intro ws
  induction ws with
  | nil => intro hne; exact (hne rfl).elim
  | cons w₁ rest ih =>
    intro hne hc k hk
    cases rest with
    | nil =>
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp
    | cons w₂ tail =>
      have hdc : directChild w₁ w₂ := List.IsChain.rel hc
      have hrf12 : rf w₁ w₂ := rf_of_directChild hdc
      have hc' : (w₂ :: tail).IsChain (fun a b ↦ directChild a b) := List.IsChain.tail hc
      have hlast_eq :
          (w₁ :: w₂ :: tail).getLast hne = (w₂ :: tail).getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil _ _)
      have hspec1 := chain_len_spec (w₁ :: w₂ :: tail) hne hc
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hrf1last : rf w₁ ((w₁ :: w₂ :: tail).getLast hne) := hspec1.2.2
        have hlen_eq : (w₁ :: w₂ :: tail).length =
            ((w₁ :: w₂ :: tail).getLast hne).step - w₁.step + 1 := hspec1.2.1
        have hanc := eq_ancestorWorld_of_rf hrf1last
        have hdiff : ((w₁ :: w₂ :: tail).getLast hne).step - w₁.step =
            (w₁ :: w₂ :: tail).length - 1 - 0 := by omega
        refine hanc.trans ?_
        apply World.ext
        · simp only [ancestorWorld_step, hdiff]
        · simp only [ancestorWorld_index, hdiff]
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < (w₂ :: tail).length := by
          rw [List.length_cons] at hk; omega
        have heq := ih (List.cons_ne_nil _ _) hc' k' hk'
        have hdiff : (w₂ :: tail).length - 1 - k' =
            (w₁ :: w₂ :: tail).length - 1 - (k' + 1) := by
          simp only [List.length_cons]; omega
        rw [heq]
        apply World.ext
        · simp only [ancestorWorld_step, hlast_eq, hdiff]
        · simp only [ancestorWorld_index, hlast_eq, hdiff]

/-- Length of a path equals `last.step - head.step + 1`. -/
theorem length_eq {l n : ℕ} (π : Path l n) :
    π.length = π.last.step - π.head.step + 1 :=
  (chain_len_spec π.worlds π.nonempty π.step_rel).2.1

/-- Length of a path is bounded by `last.step`. -/
theorem length_le_last_step {l n : ℕ} (π : Path l n) :
    π.length ≤ π.last.step :=
  (chain_len_spec π.worlds π.nonempty π.step_rel).1

/-- The length of every path is positive (`≥ 1`). -/
theorem length_pos {l n : ℕ} (π : Path l n) : 0 < π.length := by
  unfold length
  exact List.length_pos_iff.mpr π.nonempty

/-- Every complete path has length `n` (`main.tex:191, 255`). -/
theorem length_eq_of_isComplete {l n : ℕ} {π : Path l n} (h : π.IsComplete) :
    π.length = n := by
  rw [length_eq]
  have h1 : π.head.step = 1 := mem_rootWorlds_iff.mp h.1
  have h2 : π.last.step = n := mem_leafWorlds_iff.mp h.2
  have hn : 1 ≤ n := π.last.length_pos
  omega

/-- The head of any path `R_f`-precedes its last world. -/
theorem rf_head_last {l n : ℕ} (π : Path l n) : rf π.head π.last :=
  (chain_len_spec π.worlds π.nonempty π.step_rel).2.2

/-- The `k`-th world of `π` is the `(π.length - 1 - k)`-step ancestor of `π.last`. -/
theorem getElem_eq_ancestorWorld {l n : ℕ} (π : Path l n) (k : ℕ) (hk : k < π.worlds.length) :
    π.worlds[k] = ancestorWorld π.last (π.worlds.length - 1 - k)
      (by have hle : π.worlds.length ≤ π.last.step := length_le_last_step π; omega) :=
  chain_getElem_spec π.worlds π.nonempty π.step_rel k hk

/-- A world belongs to a path `π` iff it lies between `π.head` and `π.last` in `R_f`. -/
theorem mem_iff_rf {l n : ℕ} {π : Path l n} {w : World l n} :
    w ∈ π ↔ rf π.head w ∧ rf w π.last := by
  have hlen_le : π.worlds.length ≤ π.last.step := length_le_last_step π
  have hlen_eq : π.worlds.length = π.last.step - π.head.step + 1 := length_eq π
  constructor
  · intro hw
    rw [mem_iff, List.mem_iff_getElem] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    rw [getElem_eq_ancestorWorld π k hk]
    refine ⟨?_, rf_ancestorWorld π.last _ _⟩
    have hhead : π.head = ancestorWorld π.last (π.worlds.length - 1) (by omega) := by
      have h0 := getElem_eq_ancestorWorld π 0 (List.length_pos_iff.mpr π.nonempty)
      have hhd : π.worlds[0]'(List.length_pos_iff.mpr π.nonempty) = π.head := by
        simp only [head, List.head_eq_getElem_zero]
      rw [← hhd, h0]
      simp only [Nat.sub_zero]
    rw [hhead]
    exact rf_ancestorWorld_of_le π.last (by omega) (by omega) (by omega)
  · rintro ⟨h1, h2⟩
    have hs1 : π.head.step ≤ w.step := rf_step_le h1
    have hs2 : w.step ≤ π.last.step := rf_step_le h2
    let k := w.step - π.head.step
    have hk : k < π.worlds.length := by
      dsimp [k]; omega
    rw [mem_iff, List.mem_iff_getElem]
    refine ⟨k, hk, ?_⟩
    rw [getElem_eq_ancestorWorld π k hk]
    have hanc := eq_ancestorWorld_of_rf h2
    have hdiff : π.last.step - w.step = π.worlds.length - 1 - k := by
      dsimp [k]; omega
    rw [hanc]
    apply World.ext
    · simp only [ancestorWorld_step, hdiff]
    · simp only [ancestorWorld_index, hdiff]

/-- Every path contains its head world. -/
theorem head_mem {l n : ℕ} (π : Path l n) : π.head ∈ π :=
  mem_iff_rf.mpr ⟨rf_refl π.head, rf_head_last π⟩

/-- Every path contains its last world. -/
theorem last_mem {l n : ℕ} (π : Path l n) : π.last ∈ π :=
  mem_iff_rf.mpr ⟨rf_head_last π, rf_refl π.last⟩

/-- The worlds on any complete path `π*` are precisely `R_e^{π*.last}`. -/
theorem mem_of_isComplete_iff {l n : ℕ} {π : Path l n} (h : π.IsComplete) {w : World l n} :
    w ∈ π ↔ rf w π.last := by
  rw [mem_iff_rf]
  refine ⟨fun hw ↦ hw.2, fun hw ↦ ⟨?_, hw⟩⟩
  have hroot : π.head = rootOf π.last := rootOf_eq_of_rf h.1 (rf_head_last π)
  have hroot_w : rootOf w = rootOf π.last :=
    rootOf_eq_of_rf (rootOf_mem_rootWorlds w) (rf_trans (rf_rootOf w) hw)
  rw [hroot, ← hroot_w]
  exact rf_rootOf w

/-- Worlds along a path are pairwise distinct (steps strictly increase). -/
theorem worlds_nodup {l n : ℕ} (π : Path l n) : π.worlds.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have h1 := getElem_eq_ancestorWorld π i.1 i.2
  have h2 := getElem_eq_ancestorWorld π j.1 j.2
  dsimp at hij
  rw [h1, h2] at hij
  have hstep := congrArg World.step hij
  simp only [ancestorWorld_step] at hstep
  have hlen_le : π.worlds.length ≤ π.last.step := length_le_last_step π
  apply Fin.ext
  omega

/-- Two paths with identical head and last worlds are equal. -/
theorem eq_of_head_eq_last_eq {l n : ℕ} {π₁ π₂ : Path l n}
    (hhead : π₁.head = π₂.head) (hlast : π₁.last = π₂.last) :
    π₁ = π₂ := by
  apply Path.ext
  have hlen : π₁.worlds.length = π₂.worlds.length := by
    have l1 := length_eq π₁
    have l2 := length_eq π₂
    unfold length at l1 l2
    rw [hhead, hlast] at l1
    omega
  apply List.ext_getElem hlen
  intro k hk₁ hk₂
  rw [getElem_eq_ancestorWorld π₁ k hk₁, getElem_eq_ancestorWorld π₂ k hk₂]
  apply World.ext
  · simp only [ancestorWorld_step, hlast, hlen]
  · simp only [ancestorWorld_index, hlast, hlen]

/-- Subpath inclusion is equivalent to endpoint membership. -/
theorem subpath_iff {l n : ℕ} {π₁ π₂ : Path l n} :
    π₁.Subpath π₂ ↔ π₁.head ∈ π₂ ∧ π₁.last ∈ π₂ := by
  constructor
  · intro h
    exact ⟨h π₁.head π₁.head_mem, h π₁.last π₁.last_mem⟩
  · rintro ⟨hhead, hlast⟩ w hw
    rw [mem_iff_rf] at hw hhead hlast ⊢
    exact ⟨rf_trans hhead.1 hw.1, rf_trans hw.2 hlast.2⟩

end Path

/-- Canonical unique path between any two `R_f`-related worlds `w₁` and `w₂`. -/
def pathBetween {l n : ℕ} {w₁ w₂ : World l n} (h : rf w₁ w₂) : Path l n where
  worlds := List.ofFn (fun i : Fin (w₂.step - w₁.step + 1) ↦
    ancestorWorld w₂ (w₂.step - w₁.step - i.1)
      (by have hpos := w₁.step_pos; have hle := rf_step_le h; omega))
  nonempty := by
    simp only [ne_eq, List.ofFn_eq_nil_iff]
    omega
  step_rel := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    have hpos := w₁.step_pos
    have hle := rf_step_le h
    have hsub : w₂.step - w₁.step - i = (w₂.step - w₁.step - (i + 1)) + 1 := by omega
    have h1 := directChild_ancestorWorld_succ w₂ (w₂.step - w₁.step - (i + 1)) (by omega)
    have hanc :
        ancestorWorld w₂ (w₂.step - w₁.step - i) (by omega) =
          ancestorWorld w₂ (w₂.step - w₁.step - (i + 1) + 1) (by omega) := by
      apply World.ext
      · simp only [ancestorWorld_step, hsub]
      · simp only [ancestorWorld_index, hsub]
    rw [hanc]
    exact h1

/-- Head world of `pathBetween h` is `w₁`. -/
@[simp]
theorem pathBetween_head {l n : ℕ} {w₁ w₂ : World l n} (h : rf w₁ w₂) :
    (pathBetween h).head = w₁ := by
  unfold Path.head pathBetween
  rw [List.head_eq_getElem_zero]
  simp only [List.getElem_ofFn, Nat.sub_zero]
  exact (eq_ancestorWorld_of_rf h).symm

/-- Last world of `pathBetween h` is `w₂`. -/
@[simp]
theorem pathBetween_last {l n : ℕ} {w₁ w₂ : World l n} (h : rf w₁ w₂) :
    (pathBetween h).last = w₂ := by
  unfold Path.last pathBetween
  rw [List.getLast_eq_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel, Nat.sub_self]
  exact ancestorWorld_zero w₂

/-- For any `R_f`-related pair `(w₁, w₂)`, there is a unique path from `w₁` to `w₂`. -/
theorem existsUnique_path_between {l n : ℕ} {w₁ w₂ : World l n} (h : rf w₁ w₂) :
    ∃! π : Path l n, π.head = w₁ ∧ π.last = w₂ :=
  ⟨pathBetween h, ⟨pathBetween_head h, pathBetween_last h⟩,
    fun _ ⟨h1, h2⟩ ↦ Path.eq_of_head_eq_last_eq (h1.trans (pathBetween_head h).symm)
      (h2.trans (pathBetween_last h).symm)⟩

/-- Unique path from the root layer `W¹` to any world `w`. -/
def pathFromRoot {l n : ℕ} (w : World l n) : Path l n :=
  pathBetween (rf_rootOf w)

@[simp]
theorem pathFromRoot_head {l n : ℕ} (w : World l n) :
    (pathFromRoot w).head = rootOf w := pathBetween_head (rf_rootOf w)

@[simp]
theorem pathFromRoot_last {l n : ℕ} (w : World l n) :
    (pathFromRoot w).last = w := pathBetween_last (rf_rootOf w)

/-- If `w ∈ Wⁿ`, then `pathFromRoot w` is a complete path. -/
theorem pathFromRoot_isComplete {l n : ℕ} {w : World l n} (hw : w ∈ leafWorlds l n) :
    (pathFromRoot w).IsComplete :=
  ⟨by rw [pathFromRoot_head]; exact rootOf_mem_rootWorlds w, by rw [pathFromRoot_last]; exact hw⟩

/-- Uniqueness of the root-to-leaf complete path for each leaf world (`main.tex:213-214`). -/
theorem existsUnique_completePath_of_leaf {l n : ℕ} {w : World l n} (hw : w ∈ leafWorlds l n) :
    ∃! π : Path l n, π.IsComplete ∧ π.last = w := by
  refine ⟨pathFromRoot w, ⟨pathFromRoot_isComplete hw, pathFromRoot_last w⟩, ?_⟩
  rintro π ⟨hcomp, hlast⟩
  have hhead : π.head = rootOf w := by
    rw [← hlast]
    exact rootOf_eq_of_rf hcomp.1 (Path.rf_head_last π)
  exact Path.eq_of_head_eq_last_eq (hhead.trans (pathFromRoot_head w).symm)
    (hlast.trans (pathFromRoot_last w).symm)

/-- Equivalence between `Path l n` and `R_f`-ordered pairs of worlds. -/
def pathEquivPair (l n : ℕ) : Path l n ≃ {p : World l n × World l n // rf p.1 p.2} where
  toFun π := ⟨(π.head, π.last), Path.rf_head_last π⟩
  invFun p := pathBetween p.property
  left_inv π := Path.eq_of_head_eq_last_eq (pathBetween_head _) (pathBetween_last _)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (pathBetween_head p.property) (pathBetween_last p.property)

instance (l n : ℕ) : Fintype (Path l n) :=
  Fintype.ofEquiv _ (pathEquivPair l n).symm

/-- The set `Π*` of all complete paths (Definition 4, `main.tex:265`). -/
def completePaths (l n : ℕ) : Set (Path l n) :=
  {π | π.IsComplete}

/-- The set `Π^{[i.j]}` of paths originating in `w` and ending at a leaf world
(Definition 4, `main.tex:261`). -/
def pathsFrom (l n : ℕ) (w : World l n) : Set (Path l n) :=
  {π | π.head = w ∧ π.last ∈ leafWorlds l n}

@[simp]
theorem mem_completePaths_iff {l n : ℕ} {π : Path l n} :
    π ∈ completePaths l n ↔ π.IsComplete := by exact Iff.rfl

@[simp]
theorem mem_pathsFrom_iff {l n : ℕ} {w : World l n} {π : Path l n} :
    π ∈ pathsFrom l n w ↔ π.head = w ∧ π.last ∈ leafWorlds l n := by exact Iff.rfl

/-- Bijection between `completePaths l n` and `leafWorlds l n`. -/
def completePathsEquivLeaves (l n : ℕ) : completePaths l n ≃ leafWorlds l n where
  toFun π := ⟨π.val.last, π.property.2⟩
  invFun w := ⟨pathFromRoot w.val, pathFromRoot_isComplete w.property⟩
  left_inv π := by
    apply Subtype.ext
    exact (existsUnique_completePath_of_leaf π.property.2).unique
      ⟨pathFromRoot_isComplete π.property.2, pathFromRoot_last π.val.last⟩
      ⟨π.property, rfl⟩
  right_inv w := Subtype.ext (pathFromRoot_last w.val)

/-- There are exactly `l^n` complete paths (`|Π*| = l^n`, `main.tex:191, 202, 265`). -/
theorem ncard_completePaths {l n : ℕ} (hn : 1 ≤ n) :
    (completePaths l n).ncard = l ^ n := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (completePathsEquivLeaves l n),
    Nat.card_coe_set_eq, ncard_leafWorlds hn]

/-- Bijection between `pathsFrom l n w` (`Π^{[i.j]}`) and leaves reachable from `w`. -/
def pathsFromEquivLeaves {l n : ℕ} (w : World l n) :
    pathsFrom l n w ≃ {u : World l n | u ∈ leafWorlds l n ∧ rf w u} where
  toFun π := ⟨π.val.last, π.property.2, by
    have hrf := Path.rf_head_last π.val
    rwa [π.property.1] at hrf⟩
  invFun u := ⟨pathBetween u.property.2, pathBetween_head u.property.2, by
    rw [pathBetween_last]; exact u.property.1⟩
  left_inv π := by
    apply Subtype.ext
    dsimp
    exact Path.eq_of_head_eq_last_eq
      ((pathBetween_head _).trans π.property.1.symm)
      (pathBetween_last _)
  right_inv u := Subtype.ext (pathBetween_last u.property.2)

/-- From any world `w_{i.j}`, there are exactly `l^{n - i}` paths to the leaf worlds
(`|Π^{[i.j]}| = l^{n - i}`, `main.tex:227`). -/
theorem ncard_pathsFrom {l n : ℕ} (w : World l n) :
    (pathsFrom l n w).ncard = l ^ (n - w.step) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (pathsFromEquivLeaves w),
    Nat.card_coe_set_eq, ncard_rfSet_leaves w]

/-- Every world `w` lies on at least one complete path. -/
theorem exists_completePath_mem {l n : ℕ} (w : World l n) :
    ∃ π ∈ completePaths l n, w ∈ π := by
  refine ⟨pathFromRoot (leftmostLeaf w),
    pathFromRoot_isComplete (leftmostLeaf_mem_leafWorlds w), ?_⟩
  rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete (leftmostLeaf_mem_leafWorlds w)),
    pathFromRoot_last]
  exact rf_leftmostLeaf w

/-- The `Σ`-compatibility filter `Φ_Σ` on sets of complete paths (Definition 5,
`main.tex:272-277`). -/
def phiSigma {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (S : Set (Path l n)) : Set (Path l n) :=
  {π ∈ S | π.IsComplete ∧
    ∀ p : Atom,
      (({w : World l n | w ∈ π ∧ p ∈ M.val w}.ncard : ℚ) / (π.length : ℚ)) = (μ p).val}

/-- The set `Π*_Σ` of `Σ`-compatible complete paths (`main.tex:290-291`). -/
def sigmaCompletePaths {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat) :
    Set (Path l n) :=
  phiSigma M μ (completePaths l n)

/-- The set `Π^{[i.j]}_Σ` of paths originating in `w` whose unique complete extension belongs to
`Π*_Σ` (`main.tex:285-287, 376, 389`). -/
def sigmaPathsFrom {l n : ℕ} {Atom : Type*} (M : Model l n Atom) (μ : Atom → UnitRat)
    (w : World l n) : Set (Path l n) :=
  {π ∈ pathsFrom l n w | pathFromRoot π.last ∈ sigmaCompletePaths M μ}

/-- Membership characterization of `Π^{[i.j]}_Σ`. -/
theorem mem_sigmaPathsFrom_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) {w : World l n} {π : Path l n} :
    π ∈ sigmaPathsFrom M μ w ↔
      π ∈ pathsFrom l n w ∧ pathFromRoot π.last ∈ sigmaCompletePaths M μ := by exact Iff.rfl

/-- Membership characterization of `Π*_Σ`. -/
theorem mem_sigmaCompletePaths_iff {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) {π : Path l n} :
    π ∈ sigmaCompletePaths M μ ↔
      π.IsComplete ∧
        ∀ p : Atom,
          (({w : World l n | w ∈ π ∧ p ∈ M.val w}.ncard : ℚ) / (π.length : ℚ)) = (μ p).val := by
  constructor
  · rintro ⟨_, hcomp, hfreq⟩; exact ⟨hcomp, hfreq⟩
  · rintro ⟨hcomp, hfreq⟩; exact ⟨hcomp, hcomp, hfreq⟩

/-- Count characterization of `Π*_Σ` (`main.tex:280`): every path `π*` in `Π*_Σ` has exactly
`μ(p) × |π*|` worlds satisfying each atom `p`. -/
theorem mem_sigmaCompletePaths_iff_count_eq {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) {π : Path l n} :
    π ∈ sigmaCompletePaths M μ ↔
      π.IsComplete ∧
        ∀ p : Atom,
          ({w : World l n | w ∈ π ∧ p ∈ M.val w}.ncard : ℚ) = (μ p).val * (π.length : ℚ) := by
  rw [mem_sigmaCompletePaths_iff]
  have hlen : (π.length : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt π.length_pos)
  refine and_congr_right fun _ ↦ forall_congr' fun p ↦ ?_
  rw [div_eq_iff hlen]

/-- A path `π ∈ Π^{[i.j]}` belongs to `Π^{[i.j]}_Σ` iff it is a subpath of some `π* ∈ Π*_Σ`. -/
theorem mem_sigmaPathsFrom_iff_exists_subpath {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) {w : World l n} {π : Path l n} :
    π ∈ sigmaPathsFrom M μ w ↔
      π ∈ pathsFrom l n w ∧ ∃ π' ∈ sigmaCompletePaths M μ, π.Subpath π' := by
  constructor
  · rintro ⟨hmem, hsig⟩
    refine ⟨hmem, pathFromRoot π.last, hsig, ?_⟩
    rw [Path.subpath_iff]
    have hcomp := pathFromRoot_isComplete hmem.2
    rw [Path.mem_of_isComplete_iff hcomp, Path.mem_of_isComplete_iff hcomp, pathFromRoot_last]
    exact ⟨Path.rf_head_last π, rf_refl π.last⟩
  · rintro ⟨hmem, π', hsig, hsub⟩
    refine ⟨hmem, ?_⟩
    have hcomp' : π'.IsComplete := ((mem_sigmaCompletePaths_iff M μ).mp hsig).1
    have hlast_mem : π.last ∈ π' := hsub π.last π.last_mem
    have hrf_last : rf π.last π'.last := (Path.mem_of_isComplete_iff hcomp').mp hlast_mem
    have hlast_eq : π'.last = π.last := (rf_of_mem_leafWorlds_iff hmem.2).mp hrf_last
    have hπ'_eq : π' = pathFromRoot π.last :=
      (existsUnique_completePath_of_leaf hmem.2).unique ⟨hcomp', hlast_eq⟩
        ⟨pathFromRoot_isComplete hmem.2, pathFromRoot_last π.last⟩
    rwa [← hπ'_eq]

/-- `Π^{[i.j]}_Σ ⊆ Π^{[i.j]}`. -/
theorem sigmaPathsFrom_subset_pathsFrom {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (w : World l n) :
    sigmaPathsFrom M μ w ⊆ pathsFrom l n w := fun _ h ↦ h.1

/-- Bijection between `Π^{[i.j]}_Σ` and `Σ`-compatible leaf descendants of `w`. -/
def sigmaPathsFromEquivLeaves {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (w : World l n) :
    sigmaPathsFrom M μ w ≃
      {u : World l n | u ∈ leafWorlds l n ∧ rf w u ∧ pathFromRoot u ∈ sigmaCompletePaths M μ} where
  toFun π :=
    ⟨π.val.last, π.property.1.2,
      by
        have hrf := Path.rf_head_last π.val
        rwa [π.property.1.1] at hrf,
      π.property.2⟩
  invFun u :=
    ⟨pathBetween u.property.2.1,
      ⟨pathBetween_head u.property.2.1, by rw [pathBetween_last]; exact u.property.1⟩,
      by rw [pathBetween_last]; exact u.property.2.2⟩
  left_inv π := by
    apply Subtype.ext
    dsimp
    exact Path.eq_of_head_eq_last_eq
      ((pathBetween_head _).trans π.property.1.1.symm)
      (pathBetween_last _)
  right_inv u := Subtype.ext (pathBetween_last u.property.2.1)

/-- Cardinality of `Π^{[i.j]}_Σ` equals the number of `Σ`-compatible leaf descendants of `w`. -/
theorem ncard_sigmaPathsFrom_eq_leaves {l n : ℕ} {Atom : Type*} (M : Model l n Atom)
    (μ : Atom → UnitRat) (w : World l n) :
    (sigmaPathsFrom M μ w).ncard =
      {u : World l n | u ∈ leafWorlds l n ∧ rf w u ∧
        pathFromRoot u ∈ sigmaCompletePaths M μ}.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (sigmaPathsFromEquivLeaves M μ w),
    Nat.card_coe_set_eq]

/-- Path-restricted forward reachable set `R_f^w ∩ π = {u ∈ π | w R_f u}`
(`main.tex:370-374, 395`). -/
def rfOnPath {l n : ℕ} (w : World l n) (π : Path l n) : Set (World l n) :=
  {u | u ∈ π ∧ rf w u}

@[simp]
theorem mem_rfOnPath_iff {l n : ℕ} {w u : World l n} {π : Path l n} :
    u ∈ rfOnPath w π ↔ u ∈ π ∧ rf w u := by exact Iff.rfl

/-- Starting from `π.head`, `rfOnPath π.head π` is the entire path `π`. -/
theorem rfOnPath_head {l n : ℕ} (π : Path l n) :
    rfOnPath π.head π = {u | u ∈ π} := by
  ext u
  simp only [mem_rfOnPath_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, (Path.mem_iff_rf.mp hu).1⟩⟩

/-- For any `w ∈ π`, `rfOnPath w π` equals the world set of the suffix path `pathBetween`. -/
theorem rfOnPath_eq_suffix {l n : ℕ} {w : World l n} {π : Path l n} (hw : w ∈ π) :
    rfOnPath w π = {u | u ∈ pathBetween (Path.mem_iff_rf.mp hw).2} := by
  ext u
  simp only [mem_rfOnPath_iff, Set.mem_ofPred_eq, Path.mem_iff_rf, pathBetween_head,
    pathBetween_last]
  have hw1 := (Path.mem_iff_rf.mp hw).1
  constructor
  · rintro ⟨⟨_, hu2⟩, hwu⟩
    exact ⟨hwu, hu2⟩
  · rintro ⟨hwu, hu2⟩
    exact ⟨⟨rf_trans hw1 hwu, hu2⟩, hwu⟩

/-- Cardinality of the world set of any path `π` equals `π.length`. -/
theorem ncard_path_worlds {l n : ℕ} (π : Path l n) :
    {u : World l n | u ∈ π}.ncard = π.length := by
  classical
  have hfin : {u : World l n | u ∈ π}.toFinset = π.worlds.toFinset := by
    ext u
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Path.mem_iff, List.mem_toFinset]
  rw [Set.ncard_eq_toFinset_card', hfin, List.toFinset_card_of_nodup π.worlds_nodup]
  rfl

/-- For `w ∈ π`, `|R_f^w ∩ π| = π.last.step - w.step + 1`. -/
theorem ncard_rfOnPath {l n : ℕ} {w : World l n} {π : Path l n} (hw : w ∈ π) :
    (rfOnPath w π).ncard = π.last.step - w.step + 1 := by
  rw [rfOnPath_eq_suffix hw, ncard_path_worlds, Path.length_eq, pathBetween_head, pathBetween_last]

/-- For a complete path `π*` and `w ∈ π*`, `|R_f^w ∩ π*| = n - w.step + 1`. -/
theorem ncard_rfOnPath_of_isComplete {l n : ℕ} {w : World l n} {π : Path l n}
    (hcomp : π.IsComplete) (hw : w ∈ π) :
    (rfOnPath w π).ncard = n - w.step + 1 := by
  rw [ncard_rfOnPath hw]
  have hlast : π.last.step = n := mem_leafWorlds_iff.mp hcomp.2
  rw [hlast]

/-- For `w ∈ π*` with `w' ∈ π*` at step `w.step + 1`, `|R_f^{w'} ∩ π*| = n - w.step`
(`main.tex:181`). -/
theorem ncard_rfOnPath_next_of_isComplete {l n : ℕ} {w w' : World l n} {π : Path l n}
    (hcomp : π.IsComplete) (hstep : w'.step = w.step + 1) (hw' : w' ∈ π) :
    (rfOnPath w' π).ncard = n - w.step := by
  rw [ncard_rfOnPath_of_isComplete hcomp hw', hstep]
  have hle : w.step + 1 ≤ n := by rw [← hstep]; exact w'.step_le
  omega

end Papers.arxiv_2604_19431
