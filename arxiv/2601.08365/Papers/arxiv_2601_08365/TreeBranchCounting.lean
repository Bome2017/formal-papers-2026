module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08365.ImpactedBuildingGenFun

/-!
# Regular-Tree Branch Counting and Walk Coefficients for Impacted Buildings

This module formalizes the tree-geometry and branch-counting results of Section 3 of Malors
Espinosa and Zander Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`),
on any locally finite `(m + 1)`-regular tree `G : SimpleGraph V` under standard Lean axioms:

1. **Canonical impacted buildings** (`exists_two_adj_of_isRegularOfDegree`, `unramifiedBuilding`,
   `ramifiedBuilding`, `splitBuilding`, and existence of a `WayOut` in each case).
2. **Rooted regular-tree branch counting** (`branchSphere`, `branchSphere_ncard`,
   `sphere_ncard`): each rooted branch sphere of radius `k ≥ 1` has `m ^ (k - 1)` vertices.
3. **Unramified case** (`unramified_ncard_layer`, `unramified_layerGeoCoeff_of_ne`,
   `unramified_layerWalkCoeff`, `unramified_layerWalkCoeff_root`): Lemma 1 and Proposition 2.
4. **Ramified case** (`ramified_ncard_layer`, `ramified_layerGeoCoeff_of_notMem`,
   `ramified_layerWalkCoeff`, `ramified_layerWalkCoeff_of_mem`): Lemma 2 and Proposition 4.
5. **Split case** (`split_ncard_layer_basinProj_eq`, `split_layerGeoCoeff_of_pos`,
   `split_layerWalkCoeff`, `split_layerWalkCoeff_of_mem`): per-root branch count and repaired
   Lemma 3.

## Source correspondence

Corresponds to Definition `\label{def: impacted buildings cases defs}`, Lemma
`\label{lem: unram countOfVerts}`, Proposition `\label{prop: UnramifiedCoeffs}`, Lemma
`\label{L: countInRamifiedCase}`, Proposition `\label{ramifiedCoeffs}`, and Lemma
`\label{L: coeffs split}` of Section 3 of `arXiv:2601.08365v1`.

## Formalization Notes

Lemma `\label{L: coeffs split}` in `arXiv:2601.08365v1` prints `m ^ (k - 1)` for
`d = 2 * k < 2 * n` and `ℓ * (m - 1) * m ^ (n - 1)` for `d = 2 * n + ℓ`; the true values proved
in `split_layerWalkCoeff` are `m ^ k` (`d = 2 * k < 2 * n`) and
`(ℓ + 1) * (m - 1) * m ^ (n - 1)` (`d = 2 * n + ℓ`).
-/

public section

namespace Papers.arxiv_2601_08365

open SimpleGraph

/-! ### 1. Regular trees and the three canonical impacted buildings -/

section CanonicalBuildings

variable {V : Type*} (G : SimpleGraph V)

/-- Every vertex of a locally finite regular graph of degree at least `2` has at least two
distinct neighbors. -/
theorem exists_two_adj_of_isRegularOfDegree [G.LocallyFinite] {d : ℕ}
    (hReg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (v : V) :
    ∃ u w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w := by
  have hc : 1 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hReg.degree_eq v]; omega
  obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp hc
  exact ⟨u, w, hne, (G.mem_neighborFinset _ _).mp hu, (G.mem_neighborFinset _ _).mp hw⟩

/-- **Unramified impacted building** $\mathscr{B}_U(m)$: a locally finite `(m + 1)`-regular tree
(`1 ≤ m`)
with single-vertex basin `{o₀}`. -/
def unramifiedBuilding [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V) : ImpactedBuilding G where
  isTree := hTree; exists_two_adj := exists_two_adj_of_isRegularOfDegree G hReg (by omega)
  basin := {o₀}; basin_connected := ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
    simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; exact .rfl⟩

@[simp, grind =] theorem unramifiedBuilding_basin [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V) :
    (unramifiedBuilding G hTree hReg hm o₀).basin = {o₀} := by rfl

/-- Any neighbor of `o₀` starts a `WayOut` in `unramifiedBuilding`. -/
theorem unramifiedBuilding_exists_wayOut [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V) :
    ∃ W : (unramifiedBuilding G hTree hReg hm o₀).WayOut, W.vertex 0 = o₀ := by
  let B := unramifiedBuilding G hTree hReg hm o₀
  obtain ⟨v₁, _, _, hadj, _⟩ := B.exists_two_adj o₀
  obtain ⟨W, h0, _⟩ := ImpactedBuilding.WayOut.exists_of_adj_notMem B (by simp [B]) hadj
    (by rw [unramifiedBuilding_basin, Set.mem_singleton_iff]; exact (G.ne_of_adj hadj).symm)
  exact ⟨W, h0⟩

/-- **Ramified impacted building** $\mathscr{B}_R(m)$: a locally finite `(m + 1)`-regular tree
(`1 ≤ m`)
with single-chamber basin `{o₀, o₁}`. -/
def ramifiedBuilding [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ o₁ : V) (hadj : G.Adj o₀ o₁) :
    ImpactedBuilding G where
  isTree := hTree; exists_two_adj := exists_two_adj_of_isRegularOfDegree G hReg (by omega)
  basin := {o₀, o₁}; basin_connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨⟨o₀, by simp⟩, fun ⟨_, hx⟩ ↦ ?_⟩
    rcases hx with rfl | rfl <;> [exact .rfl; exact Adj.reachable hadj]

@[simp, grind =] theorem ramifiedBuilding_basin [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ o₁ : V) (hadj : G.Adj o₀ o₁) :
    (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basin = {o₀, o₁} := by rfl

/-- In `ramifiedBuilding`, a `WayOut` exists starting at `o₀`. -/
theorem ramifiedBuilding_exists_wayOut [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ o₁ : V) (hadj : G.Adj o₀ o₁) :
    ∃ W : (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).WayOut, W.vertex 0 = o₀ := by
  classical
  let B := ramifiedBuilding G hTree hReg hm o₀ o₁ hadj
  have hpos : 0 < ((G.neighborFinset o₀).erase o₁).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj),
      G.card_neighborFinset_eq_degree, hReg.degree_eq o₀]; omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hpos; rw [Finset.mem_erase, G.mem_neighborFinset] at hv₁
  have hv₁_not : v₁ ∉ B.basin := by
    rw [ramifiedBuilding_basin, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl); exacts [G.ne_of_adj hv₁.2 rfl, hv₁.1 rfl]
  obtain ⟨W, h0, _⟩ := ImpactedBuilding.WayOut.exists_of_adj_notMem B (by simp [B]) hv₁.2 hv₁_not
  exact ⟨W, h0⟩

/-- **Split impacted building** $\mathscr{B}_S(m)$:
a locally finite `(m + 1)`-regular tree (`2 ≤ m`) with apartment basin `Set.range apt`. -/
def splitBuilding [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) (apt : ℤ → V)
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) : ImpactedBuilding G where
  isTree := hTree; exists_two_adj := exists_two_adj_of_isRegularOfDegree G hReg (by omega)
  basin := Set.range apt; basin_connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨⟨apt 0, 0, rfl⟩, ?_⟩
    have hadj : ∀ k : ℤ, (G.induce (Set.range apt)).Adj ⟨apt k, k, rfl⟩
        ⟨apt (k + 1), k + 1, rfl⟩ := fun k ↦ by
      change G.Adj (apt k) (apt (k + 1)); rw [← dist_eq_one_iff_adj, hapt]; omega
    rintro ⟨_, k, rfl⟩; induction k using Int.induction_on with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (Adj.reachable (hadj (i : ℤ)))
    | pred i ih => exact ih.trans (Adj.reachable (by
        simpa [sub_add_cancel] using (hadj (-(i : ℤ) - 1)).symm))

@[simp, grind =] theorem splitBuilding_basin [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) (apt : ℤ → V)
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) :
    (splitBuilding G hTree hReg hm apt hapt).basin = Set.range apt := by rfl

private lemma splitBuilding_apt_injective {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) : Function.Injective apt := by
  intro i j hij; have hd : G.dist (apt i) (apt j) = 0 := by simp [hij]
  rw [hapt] at hd; omega

private lemma splitBuilding_adj_apt_iff {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) (i j : ℤ) :
    G.Adj (apt i) (apt j) ↔ j = i - 1 ∨ j = i + 1 := by
  rw [← dist_eq_one_iff_adj, hapt]; omega

private lemma split_branchNeighbors [G.LocallyFinite] [DecidableEq V] {m : ℕ}
    (hReg : G.IsRegularOfDegree (m + 1)) {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) (i₀ : ℤ) :
    let I := G.neighborFinset (apt i₀) \ {apt (i₀ - 1), apt (i₀ + 1)}
    I.card = m - 1 ∧ ∀ c : V, (G.Adj (apt i₀) c ∧ c ∉ Set.range apt) ↔ c ∈ I := by
  have hsub : ({apt (i₀ - 1), apt (i₀ + 1)} : Finset V) ⊆ G.neighborFinset (apt i₀) := by
    intro y hy; rw [G.mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
      at hy; rcases hy with rfl | rfl <;> rw [splitBuilding_adj_apt_iff G hapt] <;> tauto
  have hne : apt (i₀ - 1) ≠ apt (i₀ + 1) := fun h ↦ by
    have := splitBuilding_apt_injective G hapt h; omega
  refine ⟨?_, fun c ↦ ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne,
      G.card_neighborFinset_eq_degree, hReg.degree_eq (apt i₀)]; omega
  · simp only [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_range, not_exists]
    refine ⟨fun ⟨ha, hn⟩ ↦ ⟨ha, fun h ↦ h.elim (fun h ↦ hn (i₀ - 1) h.symm)
      (fun h ↦ hn (i₀ + 1) h.symm)⟩, fun ⟨ha, hn⟩ ↦ ⟨ha, fun j hj ↦ ?_⟩⟩
    subst hj; rcases (splitBuilding_adj_apt_iff G hapt i₀ j).mp ha with rfl | rfl <;>
      exact hn (by simp)

/-- In `splitBuilding`, every apartment vertex `apt i₀` admits a `WayOut`. -/
theorem splitBuilding_exists_wayOut [G.LocallyFinite] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) (apt : ℤ → V)
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) (i₀ : ℤ) :
    ∃ W : (splitBuilding G hTree hReg hm apt hapt).WayOut, W.vertex 0 = apt i₀ := by
  classical
  let B := splitBuilding G hTree hReg hm apt hapt
  obtain ⟨hcard, hI⟩ := split_branchNeighbors G hReg hapt i₀
  have hpos : 0 < (G.neighborFinset (apt i₀) \ {apt (i₀ - 1), apt (i₀ + 1)}).card := by omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hpos; have hv₁' := (hI v₁).mpr hv₁
  obtain ⟨W, h0, _⟩ := ImpactedBuilding.WayOut.exists_of_adj_notMem B (by simp [B]) hv₁'.1
    (by simpa [B] using hv₁'.2)
  exact ⟨W, h0⟩

end CanonicalBuildings

/-! ### 2. Rooted regular-tree branch counting and shared impacted-building geometry -/

section BranchCounting

variable {V : Type*} {G : SimpleGraph V}

/-- The rooted branch sphere of radius `k` from `r` through `c`: vertices at distance `k` from
`r` whose geodesic from `r` passes through `c`. -/
def branchSphere (G : SimpleGraph V) (r c : V) (k : ℕ) : Set V :=
  {x : V | G.dist r x = k ∧ G.dist c x + 1 = G.dist r x}

theorem branchSphere_def (G : SimpleGraph V) (r c : V) (k : ℕ) :
    branchSphere G r c k = {x : V | G.dist r x = k ∧ G.dist c x + 1 = G.dist r x} := by rfl

@[simp, grind =] theorem mem_branchSphere_iff (G : SimpleGraph V) (r c : V) (k : ℕ) (x : V) :
    x ∈ branchSphere G r c k ↔ G.dist r x = k ∧ G.dist c x + 1 = G.dist r x := by rfl

private lemma isTree_dist_even_of_dist_eq (hTree : G.IsTree) {r u v : V}
    (h : G.dist r u = G.dist r v) : G.dist u v % 2 = 0 := by
  have hw : ∀ {a b : V} (w : G.Walk a b), (G.dist r a + w.length) % 2 = G.dist r b % 2 := by
    intro a b w; induction w with
    | nil => simp
    | @cons a' b' _ hadj q ih =>
      rw [Walk.length_cons]; rcases hTree.dist_eq_dist_add_one_of_adj r hadj with h1 | h2
      · rw [show G.dist r a' + (q.length + 1) = (G.dist r b' + q.length) + 2 by rw [h1]; ring,
          Nat.add_mod_right, ih]
      · rw [show G.dist r a' + (q.length + 1) = G.dist r a' + 1 + q.length by ring, ← h2, ih]
  obtain ⟨w, hw'⟩ := hTree.connected.exists_walk_length_eq_dist u v; have hm := hw' ▸ hw w; omega

private lemma isTree_existsUnique_adj_dist_pred (hTree : G.IsTree) {r y : V}
    (hpos : 0 < G.dist r y) : ∃! p : V, G.Adj y p ∧ G.dist r p + 1 = G.dist r y := by
  obtain ⟨q, hq, hlen⟩ := hTree.connected.exists_path_of_dist y r
  rw [G.dist_comm (u := y)] at hlen
  have hnq : ¬ q.Nil := fun hn ↦ by rw [hn.length_eq_zero] at hlen; omega
  have htail := isTree_length_eq_dist hTree hq.tail; have hstep := q.length_tail_add_one hnq
  refine ⟨q.snd, ⟨q.adj_snd hnq, by rw [G.dist_comm (u := r), ← htail]; omega⟩,
    fun p ⟨hp, _⟩ ↦ ?_⟩
  obtain ⟨qp, _, hqp⟩ := hTree.connected.exists_path_of_dist p r
  have hw := (Walk.cons hp qp).isPath_of_length_eq_dist
    (by rw [Walk.length_cons, hqp, G.dist_comm (u := p), G.dist_comm (u := y)]; omega)
  simpa using congrArg Walk.snd ((hTree.existsUnique_path y r).unique hw hq)

private lemma isTree_existsUnique_adj_dist_add_one (hTree : G.IsTree) {r x : V}
    (hpos : 0 < G.dist r x) : ∃! c : V, G.Adj r c ∧ G.dist c x + 1 = G.dist r x := by
  obtain ⟨c, ⟨hcx, hxc⟩, hu⟩ := isTree_existsUnique_adj_dist_pred hTree (r := x) (y := r)
    (by rw [G.dist_comm (u := x)]; exact hpos)
  exact ⟨c, ⟨hcx, by rw [G.dist_comm (u := c), G.dist_comm (u := r)]; exact hxc⟩,
    fun c' ⟨hc', h'⟩ ↦ hu c' ⟨hc', by rw [G.dist_comm (u := x), G.dist_comm (u := x)]; exact h'⟩⟩

private lemma isTree_exists_vert_at_dist (hTree : G.IsTree) {a b : V} {j : ℕ}
    (hj : j ≤ G.dist a b) : ∃ w : V, G.dist a w = j ∧ G.dist w b = G.dist a b - j := by
  induction j with
  | zero => exact ⟨a, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨w₀, _, _⟩ := ih (by omega)
    obtain ⟨w₁, hadj, _⟩ :=
      (isTree_existsUnique_adj_dist_add_one hTree (r := w₀) (x := b) (by omega)).exists
    have hle : G.dist a w₁ ≤ G.dist a w₀ + G.dist w₀ w₁ := hTree.connected.dist_triangle
    have hge : G.dist a b ≤ G.dist a w₁ + G.dist w₁ b := hTree.connected.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hadj] at hle; exact ⟨w₁, by omega, by omega⟩

private lemma isTree_dist_eq_add_of_ne_first_step (hTree : G.IsTree) {w c₁ c₂ x y : V}
    (h₁ : G.Adj w c₁) (h₂ : G.Adj w c₂) (hne : c₁ ≠ c₂)
    (hx : G.dist w x = G.dist c₁ x + 1) (hy : G.dist w y = G.dist c₂ y + 1) :
    G.dist x y = G.dist x w + G.dist w y := by
  classical
  obtain ⟨qx, _, hqx⟩ := hTree.connected.exists_path_of_dist c₁ x
  obtain ⟨qy, _, hqy⟩ := hTree.connected.exists_path_of_dist c₂ y
  let px : G.Walk w x := Walk.cons h₁ qx; let py : G.Walk w y := Walk.cons h₂ qy
  have hpxl : px.length = G.dist w x := by rw [Walk.length_cons, hqx, hx]
  have hpyl : py.length = G.dist w y := by rw [Walk.length_cons, hqy, hy]
  have hpx := px.isPath_of_length_eq_dist hpxl; have hpy := py.isPath_of_length_eq_dist hpyl
  have happ : (px.reverse.append py).IsPath := by
    rw [Walk.isPath_append]; refine ⟨hpx.reverse, hpy.tail, fun z hzx hzy ↦ ?_⟩
    have hzx' : z ∈ px.support := by simpa using hzx
    have hzy' : z ∈ py.support := List.mem_of_mem_tail hzy
    have hzw : z ≠ w := by
      rintro rfl; have hnd := hpy.support_nodup
      rw [← Walk.cons_tail_support py] at hnd; exact (List.nodup_cons.mp hnd).1 hzy
    have heq := (hTree.existsUnique_path w z).unique
      ((px.take_spec hzx' ▸ hpx).of_append_left) ((py.take_spec hzy' ▸ hpy).of_append_left)
    have hsnd : ∀ {a : V} (p : G.Walk w a) (c : V) (h_adj : G.Adj w c) (q : G.Walk c a),
        p = Walk.cons h_adj q → ∀ hz : z ∈ p.support, (p.takeUntil z hz).snd = c := by
      intro a p c h_adj q hp hz; cases ht : p.takeUntil z hz with
      | nil => exact absurd (ht ▸ Walk.Nil.nil) fun hn ↦ hzw (Walk.Nil.eq hn).symm
      | cons _ _ =>
        have h := congrArg Walk.snd (p.take_spec hz)
        rw [ht, Walk.cons_append, Walk.snd_cons] at h; simpa [Walk.snd_cons, hp] using h
    exact hne ((hsnd px c₁ h₁ qx rfl hzx').symm.trans
      ((congrArg Walk.snd heq).trans (hsnd py c₂ h₂ qy rfl hzy')))
  have hlen := isTree_length_eq_dist hTree happ
  rw [Walk.length_append, Walk.length_reverse, hpxl, hpyl, G.dist_comm (u := w)] at hlen
  exact hlen.symm

private lemma isTree_first_step_eq_of_dist_lt (hTree : G.IsTree) {o v x c₀ c : V} {n : ℕ}
    (hov : G.dist o v = n) (hox : G.dist o x = n) (hvx : G.dist v x < 2 * n)
    (hc₀ : G.Adj o c₀) (hc₀_v : G.dist c₀ v + 1 = n) (hc : G.Adj o c)
    (hc_x : G.dist c x + 1 = n) : c = c₀ := by
  by_contra hne
  have hd := isTree_dist_eq_add_of_ne_first_step hTree hc hc₀ hne (x := x) (y := v)
    (by omega) (by omega)
  rw [G.dist_comm (u := x) (v := o), G.dist_comm (u := x) (v := v)] at hd; omega

private lemma isTree_parent_mem_branchSphere (hTree : G.IsTree) {r c y z : V}
    (hadj : G.Adj r c) {k : ℕ} (hk : 1 ≤ k) (hz : z ∈ branchSphere G r c (k + 1))
    (hyz : G.Adj z y) (hry : G.dist r y = k) : y ∈ branchSphere G r c k := by
  rw [mem_branchSphere_iff] at hz ⊢; refine ⟨hry, ?_⟩
  rcases hTree.dist_eq_dist_add_one_of_adj c hyz with _ | _
  · omega
  · exfalso; obtain ⟨q₁, hq₁, hlen₁⟩ := hTree.connected.exists_path_of_dist c z
    obtain ⟨q₂, _, hlen₂⟩ := hTree.connected.exists_path_of_dist r y
    have heq := (hTree.existsUnique_path c y).unique
      ((q₁.concat hyz).isPath_of_length_eq_dist (by rw [Walk.length_concat, hlen₁]; omega))
      ((Walk.cons hadj.symm q₂).isPath_of_length_eq_dist (by rw [Walk.length_cons, hlen₂]; omega))
    have hr_mem : r ∈ (Walk.cons hadj.symm q₂).support := by simp
    rw [← heq, Walk.support_concat, List.mem_append, List.mem_singleton] at hr_mem
    rcases hr_mem with hr_mem₁ | rfl
    · have hsplit := isTree_dist_eq_add_of_mem_support hTree hq₁ hr_mem₁
      rw [G.dist_comm (u := c) (v := r), dist_eq_one_iff_adj.mpr hadj] at hsplit; omega
    · simp at hry; omega

/-- Rooted branch-sphere finiteness and cardinality: in a locally finite `(m + 1)`-regular tree,
`branchSphere G r c k` (`G.Adj r c`, `1 ≤ k`) is realized by a `Finset` of cardinality
`m ^ (k - 1)`. -/
theorem exists_finset_branchSphere [G.LocallyFinite] (hTree : G.IsTree) {m : ℕ}
    (hReg : G.IsRegularOfDegree (m + 1)) {r c : V} (hadj : G.Adj r c) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset V, (S : Set V) = branchSphere G r c k ∧ S.card = m ^ (k - 1) := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨{c}, ?_, by simp⟩; ext x
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, mem_branchSphere_iff]
    refine ⟨?_, fun ⟨_, hcx⟩ ↦ (hTree.connected.dist_eq_zero_iff.mp (by omega)).symm⟩
    rintro rfl; exact ⟨dist_eq_one_iff_adj.mpr hadj, by simp [dist_eq_one_iff_adj.mpr hadj]⟩
  | succ k hk ih =>
    obtain ⟨S, hS_eq, hS_card⟩ := ih
    let f : V → Finset V := fun y ↦ (G.neighborFinset y).filter (fun z ↦ G.dist r z = k + 1)
    refine ⟨S.biUnion f, ?_, ?_⟩
    · ext z; simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, f, Finset.mem_filter,
        G.mem_neighborFinset, hS_eq]
      constructor
      · rintro ⟨y, hy, hyz, hrz⟩; rw [mem_branchSphere_iff] at hy ⊢
        have hle : G.dist c z ≤ G.dist c y + G.dist y z := hTree.connected.dist_triangle
        have hge : G.dist r z ≤ G.dist r c + G.dist c z := hTree.connected.dist_triangle
        have h1 : G.dist r c = 1 := dist_eq_one_iff_adj.mpr hadj
        have h2 : G.dist y z = 1 := dist_eq_one_iff_adj.mpr hyz
        exact ⟨hrz, by omega⟩
      · intro hz; have hz_d := (mem_branchSphere_iff G r c (k + 1) z).mp hz
        obtain ⟨y, ⟨hzy, _⟩, _⟩ :=
          isTree_existsUnique_adj_dist_pred hTree (r := r) (y := z) (by omega)
        exact ⟨y, isTree_parent_mem_branchSphere hTree hadj hk hz hzy (by omega), hzy.symm,
          hz_d.1⟩
    · have hdisj : (S : Set V).PairwiseDisjoint f := fun y₁ hy₁ y₂ hy₂ hne ↦ by
        change Disjoint (f y₁) (f y₂); rw [Finset.disjoint_left]; intro z hz₁ hz₂
        simp only [f, Finset.mem_filter, G.mem_neighborFinset] at hz₁ hz₂
        have hu := isTree_existsUnique_adj_dist_pred hTree (r := r) (y := z) (by omega)
        have hy₁' : y₁ ∈ branchSphere G r c k := hS_eq ▸ Finset.mem_coe.mpr hy₁
        have hy₂' : y₂ ∈ branchSphere G r c k := hS_eq ▸ Finset.mem_coe.mpr hy₂
        exact hne (hu.unique ⟨hz₁.1.symm, by rw [hy₁'.1, hz₁.2]⟩
          ⟨hz₂.1.symm, by rw [hy₂'.1, hz₂.2]⟩)
      have hcard_f : ∀ y ∈ S, (f y).card = m := fun y hy ↦ by
        have hry : G.dist r y = k := (hS_eq ▸ Finset.mem_coe.mpr hy).1
        obtain ⟨p, ⟨hyp, _⟩, hp_uniq⟩ :=
          isTree_existsUnique_adj_dist_pred hTree (r := r) (y := y) (by omega)
        have hfeq : f y = (G.neighborFinset y).erase p := by
          ext z; simp only [f, Finset.mem_filter, Finset.mem_erase, G.mem_neighborFinset]
          refine ⟨fun ⟨hyz, _⟩ ↦ ⟨fun hzp ↦ by subst hzp; omega, hyz⟩,
            fun ⟨hne, hyz⟩ ↦ ⟨hyz, ?_⟩⟩
          rcases hTree.dist_eq_dist_add_one_of_adj r hyz with _ | _
          · exact absurd (hp_uniq z ⟨hyz, by omega⟩) hne
          · omega
        rw [hfeq, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hyp),
          G.card_neighborFinset_eq_degree, hReg.degree_eq y]; omega
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_f, Finset.sum_const, smul_eq_mul,
        hS_card, ← pow_succ]; congr 1; omega

theorem finite_branchSphere [G.LocallyFinite] (hTree : G.IsTree) {m : ℕ}
    (hReg : G.IsRegularOfDegree (m + 1)) {r c : V} (hadj : G.Adj r c) {k : ℕ} (hk : 1 ≤ k) :
    (branchSphere G r c k).Finite :=
  let ⟨S, hS, _⟩ := exists_finset_branchSphere hTree hReg hadj hk; hS ▸ S.finite_toSet

/-- **Rooted branch sphere count**: in a locally finite `(m + 1)`-regular tree, each rooted branch
at distance `k ≥ 1` has `m ^ (k - 1)` vertices. -/
theorem branchSphere_ncard [G.LocallyFinite] (hTree : G.IsTree) {m : ℕ}
    (hReg : G.IsRegularOfDegree (m + 1)) {r c : V} (hadj : G.Adj r c) {k : ℕ} (hk : 1 ≤ k) :
    (branchSphere G r c k).ncard = m ^ (k - 1) := by
  obtain ⟨S, hS, hc⟩ := exists_finset_branchSphere hTree hReg hadj hk
  rw [← hS, Set.ncard_coe_finset, hc]

theorem branchSphere_pairwiseDisjoint (hTree : G.IsTree) (r : V) (k : ℕ) :
    (G.neighborSet r).PairwiseDisjoint (fun c ↦ branchSphere G r c k) := by
  intro c₁ hc₁ c₂ hc₂ hne; change Disjoint (branchSphere G r c₁ k) (branchSphere G r c₂ k)
  rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [mem_branchSphere_iff] at hx₁ hx₂
  exact hne ((isTree_existsUnique_adj_dist_add_one hTree (r := r) (x := x) (by omega)).unique
    ⟨hc₁, hx₁.2⟩ ⟨hc₂, hx₂.2⟩)

private lemma finite_biUnion_branchSphere [G.LocallyFinite] (hTree : G.IsTree) {m : ℕ}
    (hReg : G.IsRegularOfDegree (m + 1)) {r : V} {k : ℕ} (hk : 1 ≤ k) (I : Finset V)
    (hI : ∀ c ∈ I, G.Adj r c) : (⋃ c ∈ I, branchSphere G r c k).Finite :=
  I.finite_toSet.biUnion fun c hc ↦ finite_branchSphere hTree hReg (hI c hc) hk

private lemma ncard_biUnion_branchSphere [G.LocallyFinite] (hTree : G.IsTree) {m : ℕ}
    (hReg : G.IsRegularOfDegree (m + 1)) {r : V} {k : ℕ} (hk : 1 ≤ k) (I : Finset V)
    (hI : ∀ c ∈ I, G.Adj r c) :
    (⋃ c ∈ I, branchSphere G r c k).ncard = I.card * m ^ (k - 1) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_adj := hI a (Finset.mem_insert_self a s)
    have hs_adj : ∀ c ∈ s, G.Adj r c := fun c hc ↦ hI c (Finset.mem_insert_of_mem hc)
    have hunion : (⋃ c ∈ insert a s, branchSphere G r c k) =
        branchSphere G r a k ∪ ⋃ c ∈ s, branchSphere G r c k := by ext x; simp
    have hdisj : Disjoint (branchSphere G r a k) (⋃ c ∈ s, branchSphere G r c k) :=
      Set.disjoint_iUnion₂_right.mpr fun c hc ↦
        branchSphere_pairwiseDisjoint hTree r k ha_adj (hs_adj c hc) (fun h ↦ ha (h ▸ hc))
    rw [hunion, Set.ncard_union_eq hdisj (finite_branchSphere hTree hReg ha_adj hk)
      (finite_biUnion_branchSphere hTree hReg hk s hs_adj),
      branchSphere_ncard hTree hReg ha_adj hk, ih hs_adj, Finset.card_insert_of_notMem ha]; ring

theorem sphere_eq_biUnion_branchSphere [G.LocallyFinite] (hTree : G.IsTree) (r : V) {k : ℕ}
    (hk : 1 ≤ k) :
    {x : V | G.dist r x = k} = ⋃ c ∈ G.neighborFinset r, branchSphere G r c k := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, G.mem_neighborFinset, mem_branchSphere_iff]
  refine ⟨fun hrx ↦ ?_, fun ⟨_, _, hrx, _⟩ ↦ hrx⟩
  obtain ⟨c, ⟨hrc, hcx⟩, _⟩ := isTree_existsUnique_adj_dist_add_one hTree (r := r) (x := x)
    (by omega)
  exact ⟨c, hrc, hrx, hcx⟩

theorem sphere_ncard [G.LocallyFinite] (hTree : G.IsTree) {m : ℕ}
    (hReg : G.IsRegularOfDegree (m + 1)) (r : V) {k : ℕ} (hk : 1 ≤ k) :
    ({x : V | G.dist r x = k}).ncard = (m + 1) * m ^ (k - 1) := by
  rw [sphere_eq_biUnion_branchSphere hTree r hk, ncard_biUnion_branchSphere hTree hReg hk
    (G.neighborFinset r) fun c hc ↦ (G.mem_neighborFinset _ _).mp hc,
    G.card_neighborFinset_eq_degree, hReg.degree_eq r]

private lemma isTree_sphere_inter_dist_eq_two_mul_lt_ncard [G.LocallyFinite] (hTree : G.IsTree)
    {m : ℕ} (hReg : G.IsRegularOfDegree (m + 1)) {o v : V} {n k : ℕ} (hn : G.dist o v = n)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    ({x : V | G.dist o x = n ∧ G.dist v x = 2 * k}).ncard = (m - 1) * m ^ (k - 1) := by
  classical
  obtain ⟨w, how, hwv⟩ :=
    isTree_exists_vert_at_dist hTree (a := o) (b := v) (j := n - k) (by omega)
  have hwv' : G.dist w v = k := by rw [hwv, hn]; omega
  obtain ⟨u, ⟨hwu, huv⟩, _⟩ :=
    isTree_existsUnique_adj_dist_add_one hTree (r := w) (x := v) (by omega)
  have hou : G.dist o u = n - k + 1 := by
    have := hTree.connected.dist_triangle (u := o) (v := w) (w := u)
    have := hTree.connected.dist_triangle (u := o) (v := u) (w := v)
    rw [dist_eq_one_iff_adj.mpr hwu] at *; omega
  obtain ⟨p, ⟨hwp, hop⟩, _⟩ :=
    isTree_existsUnique_adj_dist_pred hTree (r := o) (y := w) (by omega)
  have hpu : p ≠ u := fun h ↦ by subst h; omega
  let I : Finset V := ((G.neighborFinset w).erase p).erase u
  have hset : {x : V | G.dist o x = n ∧ G.dist v x = 2 * k} = ⋃ c ∈ I, branchSphere G w c k := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, I, Finset.mem_erase,
      G.mem_neighborFinset, mem_branchSphere_iff]
    constructor
    · rintro ⟨hox, hvx⟩; obtain ⟨q, hq, _⟩ := hTree.connected.exists_path_of_dist o v
      have hcon : (G.induce {z : V | z ∈ q.support}).Connected := by
        rw [connected_iff_exists_forall_reachable]
        refine ⟨⟨o, q.start_mem_support⟩, fun ⟨z, hz⟩ ↦ ⟨((q.takeUntil z hz).induce _
          fun y hy ↦ by have hs := congrArg Walk.support (q.take_spec hz)
                        rw [← hs, Walk.support_append]; exact List.mem_append_left _ hy).copy
          rfl rfl⟩⟩
      obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image q.support.toFinset (G.dist x)
        ⟨o, List.mem_toFinset.mpr q.start_mem_support⟩
      have hm₀' : m₀ ∈ q.support := List.mem_toFinset.mp hm₀
      have hgo := gate_of_connected_induce hTree hcon hm₀'
        (fun z hz ↦ hmin z (List.mem_toFinset.mpr hz)) q.start_mem_support
      have hgv := gate_of_connected_induce hTree hcon hm₀'
        (fun z hz ↦ hmin z (List.mem_toFinset.mpr hz)) q.end_mem_support
      have hspq := isTree_dist_eq_add_of_mem_support hTree hq hm₀'
      rw [G.dist_comm (u := x) (v := o), G.dist_comm (u := m₀) (v := o)] at hgo
      rw [G.dist_comm (u := x) (v := v)] at hgv
      have hw_supp : w ∈ q.support := (isTree_mem_support_iff_dist_eq_add hTree hq).mpr (by omega)
      have hm₀_eq_w : m₀ = w := by
        have hsp := q.take_spec hm₀'; have hs := congrArg Walk.support hsp
        rw [← hs, Walk.support_append, List.mem_append] at hw_supp
        rcases hw_supp with hw_l | hw_r
        · have ht := isTree_dist_eq_add_of_mem_support hTree (hsp ▸ hq).of_append_left hw_l
          exact (hTree.connected.dist_eq_zero_iff.mp (by omega)).symm
        · have hd := isTree_dist_eq_add_of_mem_support hTree (hsp ▸ hq).of_append_right
            (List.mem_of_mem_tail hw_r)
          exact hTree.connected.dist_eq_zero_iff.mp (by omega)
      rw [hm₀_eq_w, G.dist_comm (u := x) (v := w)] at hgo hgv
      obtain ⟨c, ⟨hwc, hcx⟩, _⟩ :=
        isTree_existsUnique_adj_dist_add_one hTree (r := w) (x := x) (by omega)
      have hle_oc : G.dist o c ≤ G.dist o w + G.dist w c := hTree.connected.dist_triangle
      have hge_ox : G.dist o x ≤ G.dist o c + G.dist c x := hTree.connected.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hwc] at hle_oc
      have hcu : c ≠ u := fun h ↦ by
        rw [h] at hcx; have htri := hTree.connected.dist_triangle (u := v) (v := u) (w := x)
        rw [G.dist_comm (u := v) (v := u)] at htri; omega
      exact ⟨c, ⟨hcu, fun h ↦ by subst h; omega, hwc⟩, by omega, hcx⟩
    · rintro ⟨c, ⟨hcu, hcp, hwc⟩, hwx, hcx⟩
      have hdo := isTree_dist_eq_add_of_ne_first_step hTree hwp hwc hcp.symm
        (by rw [G.dist_comm (u := w) (v := o), G.dist_comm (u := p) (v := o)]; exact hop.symm)
        hcx.symm
      have hdv := isTree_dist_eq_add_of_ne_first_step hTree hwc hwu hcu hcx.symm huv.symm
      rw [G.dist_comm (u := x) (v := v), G.dist_comm (u := x) (v := w)] at hdv
      exact ⟨by omega, by omega⟩
  rw [hset, ncard_biUnion_branchSphere hTree hReg hk1 I fun _ hc ↦
      (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2,
    Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hpu.symm, (G.mem_neighborFinset _ _).mpr hwu⟩),
    Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hwp),
    G.card_neighborFinset_eq_degree, hReg.degree_eq w]; congr 1

private lemma isTree_biUnion_branchSphere_inter_dist_eq (hTree : G.IsTree) {o v u : V}
    {n : ℕ} (hn : G.dist o v = n) (hou : G.Adj o u) (huv : G.dist u v + 1 = n)
    (I : Finset V) (hI : ∀ c ∈ I, G.Adj o c) :
    {x ∈ ⋃ c ∈ I, branchSphere G o c n | G.dist v x = 2 * n} =
      {x ∈ ⋃ c ∈ I, branchSphere G o c n | ¬ x ∈ branchSphere G o u n} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_branchSphere_iff]; constructor
  · rintro ⟨⟨c, hcI, hox, hcx⟩, hvx⟩; refine ⟨⟨c, hcI, hox, hcx⟩, fun ⟨_, hux⟩ ↦ ?_⟩
    have htri := hTree.connected.dist_triangle (u := v) (v := u) (w := x)
    rw [G.dist_comm (u := v) (v := u)] at htri; omega
  · rintro ⟨⟨c, hcI, hox, hcx⟩, hnu⟩
    have hd := isTree_dist_eq_add_of_ne_first_step hTree (hI c hcI) hou
      (fun h ↦ hnu ⟨hox, h ▸ hcx⟩) hcx.symm (huv.trans hn.symm).symm
    rw [G.dist_comm (u := x) (v := v), G.dist_comm (u := x) (v := o)] at hd
    exact ⟨⟨c, hcI, hox, hcx⟩, by omega⟩

private lemma mul_add_sub_one_pow {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    m ^ k + (m - 1) * m ^ k = m ^ (k + 1) := by
  calc m ^ k + (m - 1) * m ^ k = (1 + (m - 1)) * m ^ k := by ring
    _ = m * m ^ k := by rw [Nat.add_sub_cancel' hm]
    _ = m ^ (k + 1) := (pow_succ' m k).symm

private lemma basinProj_eq_of_branchSphere (B : ImpactedBuilding G) {r₀ c x : V}
    (hr₀ : r₀ ∈ B.basin) (hc_adj : G.Adj r₀ c) (hc_not : c ∉ B.basin) {k : ℕ}
    (hx : x ∈ branchSphere G r₀ c k) : B.basinProj x = r₀ ∧ x ∈ B.layer k := by
  rw [mem_branchSphere_iff] at hx
  have hproj : B.basinProj x = r₀ := by
    by_contra hne
    obtain ⟨p, hp, hlen⟩ := B.connected.exists_path_of_dist r₀ (B.basinProj x)
    have hnp : ¬ p.Nil := fun hnil ↦ hne (Walk.Nil.eq hnil).symm
    have hcb : c ≠ p.snd := fun h ↦ hc_not (h ▸ B.mem_basin_of_mem_support_of_isPath hr₀
      (B.basinProj_mem x) hp (List.mem_of_mem_tail (p.snd_mem_tail_support hnp)))
    have htail := isTree_length_eq_dist B.isTree hp.tail; have hstep := p.length_tail_add_one hnp
    have hd := isTree_dist_eq_add_of_ne_first_step B.isTree hc_adj (p.adj_snd hnp) hcb
      hx.2.symm (by rw [← hlen, ← hstep, htail])
    have hle := B.dist_basinProj_le (v := x) hr₀
    have hpos : 0 < G.dist r₀ (B.basinProj x) := B.connected.pos_dist_of_ne (Ne.symm hne)
    omega
  exact ⟨hproj, B.mem_layer_iff_height_eq.mpr
    (by rw [B.height_eq_dist_basinProj, hproj, G.dist_comm, hx.1])⟩

private lemma exists_first_step_notMem_basin (B : ImpactedBuilding G) {v : V}
    (hn : 1 ≤ B.height v) : ∃ c₀ : V, G.Adj (B.basinProj v) c₀ ∧
      G.dist c₀ v + 1 = G.dist (B.basinProj v) v ∧ c₀ ∉ B.basin := by
  have hr₀_v : G.dist (B.basinProj v) v = B.height v := by
    rw [G.dist_comm, ← B.height_eq_dist_basinProj]
  obtain ⟨c₀, ⟨hc₀_adj, hc₀_v⟩, _⟩ :=
    isTree_existsUnique_adj_dist_add_one B.isTree (r := B.basinProj v) (x := v) (by omega)
  refine ⟨c₀, hc₀_adj, hc₀_v, fun hmem ↦ ?_⟩
  have hle := B.dist_basinProj_le (v := v) hmem
  rw [← B.height_eq_dist_basinProj, G.dist_comm (u := v) (v := c₀)] at hle; omega

private lemma basinProj_eq_of_layerGeoSet_le (B : ImpactedBuilding G) {v x : V} {d : ℕ}
    (hle : d ≤ 2 * B.height v) (hx : x ∈ B.layerGeoSet d v) : B.basinProj x = B.basinProj v := by
  rw [ImpactedBuilding.mem_layerGeoSet_iff, B.mem_layer_iff_height_eq] at hx
  by_contra hne
  have hd_eq := B.dist_eq_of_basinProj_ne (v := v) (w := x) (Ne.symm hne)
  have hpos : 0 < G.dist (B.basinProj v) (B.basinProj x) :=
    B.connected.pos_dist_of_ne (Ne.symm hne)
  rw [← B.height_eq_dist_basinProj] at hd_eq
  have hx' : G.dist (B.basinProj x) x = B.height v := by
    rw [G.dist_comm, ← B.height_eq_dist_basinProj, hx.1]
  omega

private lemma layer_basinProj_eq_biUnion (B : ImpactedBuilding G)
    {r₀ : V} (hr₀ : r₀ ∈ B.basin) (I : Finset V)
    (hI : ∀ c : V, (G.Adj r₀ c ∧ c ∉ B.basin) ↔ c ∈ I) {n : ℕ} (hn : 1 ≤ n) :
    {x ∈ B.layer n | B.basinProj x = r₀} = ⋃ c ∈ I, branchSphere G r₀ c n := by
  ext x; simp only [Set.mem_ofPred_eq, B.mem_layer_iff_height_eq, B.height_eq_dist_basinProj,
    Set.mem_iUnion, mem_branchSphere_iff]; constructor
  · rintro ⟨hx, hproj⟩; rw [hproj, G.dist_comm] at hx
    obtain ⟨c, ⟨hadj, hcx⟩, _⟩ :=
      isTree_existsUnique_adj_dist_add_one B.isTree (r := r₀) (x := x) (by omega)
    have hc_not : c ∉ B.basin := fun hcb ↦ by
      have hle := B.dist_basinProj_le (v := x) hcb
      rw [hproj, G.dist_comm (u := x) (v := r₀), G.dist_comm (u := x) (v := c), hx] at hle; omega
    exact ⟨c, (hI c).mp ⟨hadj, hc_not⟩, hx, hcx⟩
  · rintro ⟨c, hcI, hx⟩
    have hpl := basinProj_eq_of_branchSphere B hr₀ ((hI c).mpr hcI).1 ((hI c).mpr hcI).2 hx
    rw [B.mem_layer_iff_height_eq, B.height_eq_dist_basinProj] at hpl; exact hpl.symm

private lemma layerGeoCoeff_of_lt_two_mul_height (B : ImpactedBuilding G) [G.LocallyFinite]
    {m : ℕ} (hReg : G.IsRegularOfDegree (m + 1)) {v : V} {d : ℕ} (hd0 : 0 < d)
    (hlt : d < 2 * B.height v) :
    B.layerGeoCoeff d v = if d % 2 = 1 then 0 else (m - 1) * m ^ (d / 2 - 1) := by
  set n := B.height v; set r₀ := B.basinProj v
  have hr₀_v : G.dist r₀ v = n := by rw [G.dist_comm, ← B.height_eq_dist_basinProj]
  split_ifs with hodd
  · have hemp : B.layerGeoSet d v = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      have hpx := basinProj_eq_of_layerGeoSet_le B hlt.le hx
      rw [ImpactedBuilding.mem_layerGeoSet_iff, B.mem_layer_iff_height_eq,
        B.height_eq_dist_basinProj, hpx, G.dist_comm] at hx
      have hev := isTree_dist_even_of_dist_eq B.isTree (hr₀_v.trans hx.1.symm); omega
    simp [ImpactedBuilding.layerGeoCoeff_def, hemp]
  · let k := d / 2; have hdk : d = 2 * k := by omega
    obtain ⟨c₀, hc₀_adj, hc₀_v, hc₀_not⟩ := exists_first_step_notMem_basin B (show 1 ≤ n by omega)
    have hset : B.layerGeoSet d v = {x : V | G.dist r₀ x = n ∧ G.dist v x = 2 * k} := by
      ext x; refine ⟨fun hx ↦ ?_, fun ⟨hx_dist, hxv⟩ ↦ ?_⟩
      · have hpx := basinProj_eq_of_layerGeoSet_le B hlt.le hx
        rw [ImpactedBuilding.mem_layerGeoSet_iff, B.mem_layer_iff_height_eq,
          B.height_eq_dist_basinProj, hpx, G.dist_comm] at hx; exact ⟨hx.1, hdk ▸ hx.2⟩
      · obtain ⟨c, ⟨hc_adj, hc_x⟩, _⟩ :=
          isTree_existsUnique_adj_dist_add_one B.isTree (r := r₀) (x := x) (by omega)
        rw [isTree_first_step_eq_of_dist_lt B.isTree hr₀_v hx_dist (by omega) hc₀_adj
          (by rw [hc₀_v, hr₀_v]) hc_adj (by rw [hc_x, hx_dist])] at hc_x
        exact B.mem_layerGeoSet_iff.mpr
          ⟨(basinProj_eq_of_branchSphere B (B.basinProj_mem v) hc₀_adj hc₀_not
            ⟨hx_dist, hc_x⟩).2, hdk ▸ hxv⟩
    rw [ImpactedBuilding.layerGeoCoeff_def, Nat.card_coe_set_eq, hset]
    exact isTree_sphere_inter_dist_eq_two_mul_lt_ncard B.isTree hReg hr₀_v (by omega) (by omega)

private lemma layerWalkCoeff_of_lt_two_mul_height (B : ImpactedBuilding G) [G.LocallyFinite]
    {m : ℕ} (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {v : V} (d : ℕ)
    (hlt : d < 2 * B.height v) :
    B.layerWalkCoeff d v = if d % 2 = 1 then 0 else m ^ (d / 2) := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => rw [B.layerWalkCoeff_one, layerGeoCoeff_of_lt_two_mul_height B hReg one_pos hlt]; simp
  | more d ih₀ _ =>
    rw [B.layerWalkCoeff_add_two, ih₀ (by omega),
      layerGeoCoeff_of_lt_two_mul_height B hReg (by omega) hlt, Nat.add_mod_right]
    by_cases hodd : d % 2 = 1
    · simp [hodd]
    · simp only [hodd, ↓reduceIte, show (d + 2) / 2 = d / 2 + 1 by omega, Nat.add_sub_cancel]
      exact mul_add_sub_one_pow hm (d / 2)

private lemma layerGeoCoeff_two_mul_height (B : ImpactedBuilding G) [G.LocallyFinite] {m : ℕ}
    (hReg : G.IsRegularOfDegree (m + 1)) {v : V} (hn : 1 ≤ B.height v) (I : Finset V)
    (hI : ∀ c : V, (G.Adj (B.basinProj v) c ∧ c ∉ B.basin) ↔ c ∈ I) :
    B.layerGeoCoeff (2 * B.height v) v = (I.card - 1) * m ^ (B.height v - 1) := by
  classical
  set n := B.height v; set r₀ := B.basinProj v
  have hr₀_v : G.dist r₀ v = n := by rw [G.dist_comm, ← B.height_eq_dist_basinProj]
  obtain ⟨c₀, hc₀_adj, hc₀_v, hc₀_not⟩ := exists_first_step_notMem_basin B hn
  have hset_side : B.layerGeoSet (2 * n) v =
      {x ∈ ⋃ c ∈ I, branchSphere G r₀ c n | G.dist v x = 2 * n} := by
    rw [← layer_basinProj_eq_biUnion B (B.basinProj_mem v) I hI hn]
    ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, hdx⟩ ↦ ⟨⟨hx, basinProj_eq_of_layerGeoSet_le B le_rfl
      (B.mem_layerGeoSet_iff.mpr ⟨hx, hdx⟩)⟩, hdx⟩, fun ⟨⟨hx, _⟩, hdx⟩ ↦ ⟨hx, hdx⟩⟩
  have hset : B.layerGeoSet (2 * n) v = ⋃ c ∈ I.erase c₀, branchSphere G r₀ c n := by
    rw [hset_side, isTree_biUnion_branchSphere_inter_dist_eq B.isTree hr₀_v hc₀_adj
      (by rw [← hr₀_v]; exact hc₀_v) I fun _ hc ↦ ((hI _).mpr hc).1]
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase]; constructor
    · rintro ⟨⟨c, hcI, hx⟩, hnu⟩; exact ⟨c, ⟨fun h ↦ hnu (h ▸ hx), hcI⟩, hx⟩
    · rintro ⟨c, ⟨hcu, hcI⟩, hx⟩; refine ⟨⟨c, hcI, hx⟩, fun hxu ↦ hcu ?_⟩
      exact (isTree_existsUnique_adj_dist_add_one B.isTree (r := r₀) (x := x)
        (by rw [hx.1]; exact hn)).unique ⟨((hI c).mpr hcI).1, hx.2⟩ ⟨hc₀_adj, hxu.2⟩
  rw [ImpactedBuilding.layerGeoCoeff_def, Nat.card_coe_set_eq, hset,
    ncard_biUnion_branchSphere B.isTree hReg hn _ fun _ hc ↦
      ((hI _).mpr (Finset.mem_erase.mp hc).2).1,
    Finset.card_erase_of_mem ((hI c₀).mp ⟨hc₀_adj, hc₀_not⟩)]

end BranchCounting

/-! ### 3. Unramified case: Lemma 1 and Proposition 2 -/

section UnramifiedCase

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

@[simp, grind =] theorem unramifiedBuilding_basinProj {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ x : V) :
    (unramifiedBuilding G hTree hReg hm o₀).basinProj x = o₀ := by
  have hmem := (unramifiedBuilding G hTree hReg hm o₀).basinProj_mem x
  rwa [unramifiedBuilding_basin, Set.mem_singleton_iff] at hmem

@[simp, grind =] theorem unramifiedBuilding_height {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ x : V) :
    (unramifiedBuilding G hTree hReg hm o₀).height x = G.dist o₀ x := by
  rw [(unramifiedBuilding G hTree hReg hm o₀).height_eq_dist_basinProj,
    unramifiedBuilding_basinProj, G.dist_comm]

/-- **Lemma 1**: in `unramifiedBuilding`, for `v ≠ o₀`,
`|(B.layer (B.height v))| = (m + 1) * m ^ (B.height v - 1)`. -/
theorem unramified_ncard_layer {m : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (m + 1))
    (hm : 1 ≤ m) {o₀ v : V} (hv : v ≠ o₀) :
    ((unramifiedBuilding G hTree hReg hm o₀).layer
      ((unramifiedBuilding G hTree hReg hm o₀).height v)).ncard =
      (m + 1) * m ^ ((unramifiedBuilding G hTree hReg hm o₀).height v - 1) := by
  set B := unramifiedBuilding G hTree hReg hm o₀
  have hh : 1 ≤ B.height v := by
    rw [unramifiedBuilding_height]; exact hTree.connected.pos_dist_of_ne hv.symm
  rw [show B.layer (B.height v) = {x : V | G.dist o₀ x = B.height v} by
    ext x; simp [B, ImpactedBuilding.mem_layer_iff_height_eq]]
  exact sphere_ncard hTree hReg o₀ hh

/-- Geodesic layer coefficients $\widetilde{r}(d, v)$ in `unramifiedBuilding` for `v ≠ o₀`. -/
theorem unramified_layerGeoCoeff_of_ne {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {o₀ v : V} (hv : v ≠ o₀) (d : ℕ) :
    (unramifiedBuilding G hTree hReg hm o₀).layerGeoCoeff d v =
      if d = 0 then 1
      else if d % 2 = 1 ∨ 2 * (unramifiedBuilding G hTree hReg hm o₀).height v < d then 0
      else if d < 2 * (unramifiedBuilding G hTree hReg hm o₀).height v then
        (m - 1) * m ^ (d / 2 - 1)
      else m ^ (unramifiedBuilding G hTree hReg hm o₀).height v := by
  classical
  have hproj := unramifiedBuilding_basinProj hTree hReg hm o₀
  set B := unramifiedBuilding G hTree hReg hm o₀; set n := B.height v
  have hn : 1 ≤ n := by
    change 1 ≤ (unramifiedBuilding G hTree hReg hm o₀).height v
    rw [unramifiedBuilding_height]; exact hTree.connected.pos_dist_of_ne hv.symm
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · simp only [hd0, ↓reduceIte]
    by_cases hlt : d < 2 * n
    · rw [layerGeoCoeff_of_lt_two_mul_height B hReg (Nat.pos_of_ne_zero hd0) hlt]
      by_cases hodd : d % 2 = 1 <;> simp [hodd, hlt, show ¬ 2 * n < d by omega]
    · by_cases heq : d = 2 * n
      · subst heq; simp only [Nat.mul_mod_right, zero_ne_one, lt_self_iff_false, or_self,
          ↓reduceIte]
        have hI : ∀ c : V, (G.Adj (B.basinProj v) c ∧ c ∉ B.basin) ↔
            c ∈ G.neighborFinset o₀ := fun c ↦ by
          rw [hproj v, unramifiedBuilding_basin, Set.mem_singleton_iff, G.mem_neighborFinset]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (G.ne_of_adj h).symm⟩⟩
        rw [layerGeoCoeff_two_mul_height B hReg hn (G.neighborFinset o₀) hI,
          G.card_neighborFinset_eq_degree, hReg.degree_eq o₀, Nat.add_sub_cancel, ← pow_succ']
        congr 1; omega
      · have hemp : B.layerGeoSet d v = ∅ := by
          ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, B.mem_layer_iff_height_eq,
            B.height_eq_dist_basinProj, hproj, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hx, hdx⟩
          have htri := hTree.connected.dist_triangle (u := v) (v := o₀) (w := x)
          have hv0 : G.dist v o₀ = n := by rw [← hproj v, ← B.height_eq_dist_basinProj]
          rw [G.dist_comm (u := x) (v := o₀)] at hx; omega
        simp [show 2 * n < d by omega, ImpactedBuilding.layerGeoCoeff_def, hemp]

/-- **Proposition 2**: explicit layer walk coefficients
$r(d, v)$ in `unramifiedBuilding` for `v ≠ o₀`. -/
theorem unramified_layerWalkCoeff {m : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (m + 1))
    (hm : 1 ≤ m) {o₀ v : V} (hv : v ≠ o₀) (d : ℕ) :
    (unramifiedBuilding G hTree hReg hm o₀).layerWalkCoeff d v =
      if d % 2 = 1 then 0
      else if d < 2 * (unramifiedBuilding G hTree hReg hm o₀).height v then m ^ (d / 2)
      else (m + 1) * m ^ ((unramifiedBuilding G hTree hReg hm o₀).height v - 1) := by
  have hgeo := unramified_layerGeoCoeff_of_ne hTree hReg hm hv
  set B := unramifiedBuilding G hTree hReg hm o₀; set n := B.height v
  have hn : 1 ≤ n := by
    change 1 ≤ (unramifiedBuilding G hTree hReg hm o₀).height v
    rw [unramifiedBuilding_height]; exact hTree.connected.pos_dist_of_ne hv.symm
  have h0 : 0 < 2 * B.height v := by change 0 < 2 * n; omega
  have h1 : 1 < 2 * B.height v := by change 1 < 2 * n; omega
  induction d using Nat.twoStepInduction with
  | zero => rw [layerWalkCoeff_of_lt_two_mul_height B hReg hm 0 h0]; simp; omega
  | one => rw [layerWalkCoeff_of_lt_two_mul_height B hReg hm 1 h1]; simp
  | more d ih₀ _ =>
    by_cases hlt2 : d + 2 < 2 * n
    · simp [hlt2, layerWalkCoeff_of_lt_two_mul_height B hReg hm (d + 2) hlt2]
    · rw [B.layerWalkCoeff_add_two, ih₀, hgeo (d + 2), Nat.add_mod_right]; clear ih₀
      by_cases hodd : d % 2 = 1
      · simp [hodd]
      · by_cases heq2 : d + 2 = 2 * n
        · simp only [show d % 2 ≠ 1 by omega, ↓reduceIte, show d < 2 * n by omega, heq2,
            show 2 * n ≠ 0 by omega, lt_self_iff_false, or_self, show d / 2 = n - 1 by omega]
          calc m ^ (n - 1) + m ^ n = m ^ (n - 1) + m * m ^ (n - 1) := by
                congr 1; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
            _ = (m + 1) * m ^ (n - 1) := by ring
        · simp [show d % 2 ≠ 1 by omega, show ¬ d < 2 * n by omega, hlt2,
            show 2 * n < d + 2 by omega]

/-- Layer walk coefficients at the root `o₀` in `unramifiedBuilding`. -/
theorem unramified_layerWalkCoeff_root {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) (o₀ : V) (d : ℕ) :
    (unramifiedBuilding G hTree hReg hm o₀).layerWalkCoeff d o₀ =
      if d % 2 = 0 then 1 else 0 := by
  set B := unramifiedBuilding G hTree hReg hm o₀
  have hgeo : ∀ k : ℕ, 1 ≤ k → B.layerGeoCoeff k o₀ = 0 := fun k hk ↦ by
    have hemp : B.layerGeoSet k o₀ = ∅ := by
      ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, B.mem_layer_iff_height_eq,
        Set.mem_empty_iff_false, iff_false]
      rw [show B.height x = G.dist o₀ x from unramifiedBuilding_height hTree hReg hm o₀ x,
        show B.height o₀ = G.dist o₀ o₀ from unramifiedBuilding_height hTree hReg hm o₀ o₀]
      rintro ⟨hx, hdist⟩; rw [dist_self, B.connected.dist_eq_zero_iff] at hx
      subst hx; simp at hdist; omega
    simp [ImpactedBuilding.layerGeoCoeff_def, hemp]
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => rw [B.layerWalkCoeff_one, hgeo 1 le_rfl]; simp
  | more d ih₀ _ =>
    rw [B.layerWalkCoeff_add_two, ih₀, hgeo (d + 2) (by omega), add_zero, Nat.add_mod_right]

end UnramifiedCase

/-! ### 4. Ramified case: Lemma 2 and Proposition 4 -/

section RamifiedCase

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private lemma ramified_branchNeighbors [DecidableEq V] {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁)
    {r₀ r₁ : V} (hr : r₀ = o₀ ∧ r₁ = o₁ ∨ r₀ = o₁ ∧ r₁ = o₀) (c : V) :
    (G.Adj r₀ c ∧ c ∉ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basin) ↔
      c ∈ (G.neighborFinset r₀).erase r₁ := by
  rw [Finset.mem_erase, G.mem_neighborFinset, ramifiedBuilding_basin, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun ⟨ha, hn⟩ ↦ ⟨fun h ↦ hn (.inr h), ha⟩,
      fun ⟨hne, ha⟩ ↦ ⟨ha, by rintro (rfl | rfl); exacts [(G.ne_of_adj ha) rfl, hne rfl]⟩⟩
  · exact ⟨fun ⟨ha, hn⟩ ↦ ⟨fun h ↦ hn (.inl h), ha⟩,
      fun ⟨hne, ha⟩ ↦ ⟨ha, by rintro (rfl | rfl); exacts [hne rfl, (G.ne_of_adj ha) rfl]⟩⟩

private lemma ramified_ncard_side {m : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (m + 1))
    (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁) {r₀ r₁ : V}
    (hr : r₀ = o₀ ∧ r₁ = o₁ ∨ r₀ = o₁ ∧ r₁ = o₀) {n : ℕ} (hn : 1 ≤ n) :
    ({x ∈ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).layer n |
      (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basinProj x = r₀}).ncard = m ^ n ∧
      ({x ∈ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).layer n |
      (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basinProj x = r₀}).Finite := by
  classical
  set B := ramifiedBuilding G hTree hReg hm o₀ o₁ hadj
  have hr₀_mem : r₀ ∈ B.basin := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [B]
  have hadj_r : G.Adj r₀ r₁ := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hI : ∀ c : V, (G.Adj r₀ c ∧ c ∉ B.basin) ↔
      c ∈ (G.neighborFinset r₀).erase r₁ := fun c ↦ by
    simpa [B] using ramified_branchNeighbors hTree hReg hm hadj hr c
  rw [layer_basinProj_eq_biUnion B hr₀_mem ((G.neighborFinset r₀).erase r₁) hI hn]
  refine ⟨?_, finite_biUnion_branchSphere hTree hReg hn _ fun _ hc ↦ ((hI _).mpr hc).1⟩
  rw [ncard_biUnion_branchSphere hTree hReg hn _ fun _ hc ↦ ((hI _).mpr hc).1,
    Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj_r),
    G.card_neighborFinset_eq_degree, hReg.degree_eq r₀, Nat.add_sub_cancel, ← pow_succ']
  congr 1; omega

/-- **Lemma 2**: in `ramifiedBuilding`, for every vertex `v`,
`|(B.layer (B.height v))| = 2 * m ^ (B.height v)`. -/
theorem ramified_ncard_layer {m : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (m + 1))
    (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁) (v : V) :
    ((ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).layer
      ((ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height v)).ncard =
      2 * m ^ ((ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height v) := by
  set B := ramifiedBuilding G hTree hReg hm o₀ o₁ hadj
  rcases Nat.eq_zero_or_pos (B.height v) with hh0 | hhpos
  · rw [hh0, B.layer_zero, ramifiedBuilding_basin, Set.ncard_pair (G.ne_of_adj hadj)]; simp
  · let S₀ := {x ∈ B.layer (B.height v) | B.basinProj x = o₀}
    let S₁ := {x ∈ B.layer (B.height v) | B.basinProj x = o₁}
    have hunion : B.layer (B.height v) = S₀ ∪ S₁ := by
      ext x; simp only [S₀, S₁, Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
      have hp := B.basinProj_mem x
      rw [ramifiedBuilding_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp <;> [exact .inl ⟨hx, hp⟩; exact .inr ⟨hx, hp⟩]
    have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun _ hx₀ hx₁ ↦
      (G.ne_of_adj hadj) (hx₀.2.symm.trans hx₁.2)
    have h0 := ramified_ncard_side hTree hReg hm hadj (.inl ⟨rfl, rfl⟩) hhpos
    have h1 := ramified_ncard_side hTree hReg hm hadj (.inr ⟨rfl, rfl⟩) hhpos
    rw [hunion, Set.ncard_union_eq hdisj h0.2 h1.2, h0.1, h1.1, two_mul]

/-- Geodesic layer coefficients $\widetilde{r}(d, v)$ in `ramifiedBuilding` for `v ∉ B.basin`. -/
theorem ramified_layerGeoCoeff_of_notMem {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁)
    {v : V} (hv : v ∉ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basin) (d : ℕ) :
    (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).layerGeoCoeff d v =
      if d = 0 then 1
      else if d = 2 * (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height v + 1 then
        m ^ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height v
      else if d ≤ 2 * (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height v ∧ d % 2 = 0 then
        (m - 1) * m ^ (d / 2 - 1)
      else 0 := by
  classical
  set B := ramifiedBuilding G hTree hReg hm o₀ o₁ hadj; set n := B.height v
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (mt B.height_eq_zero_iff.mp hv)
  let r₀ := B.basinProj v; let r₁ := if r₀ = o₀ then o₁ else o₀
  have hr : r₀ = o₀ ∧ r₁ = o₁ ∨ r₀ = o₁ ∧ r₁ = o₀ := by
    have hp := B.basinProj_mem v
    rw [ramifiedBuilding_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    dsimp [r₁]; split_ifs with h <;> tauto
  have hadj_r : G.Adj r₀ r₁ := by rcases hr with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ <;> simp_all [hadj.symm]
  have hv_d : G.dist v r₀ = n := (B.height_eq_dist_basinProj v).symm
  have hside_opp : ∀ x : V, x ∈ B.layer n → B.basinProj x = r₁ → G.dist v x = 2 * n + 1 := by
    intro x hx hpx
    have hd := B.dist_eq_of_basinProj_ne (v := v) (w := x) (by rw [hpx]; exact G.ne_of_adj hadj_r)
    have hx' := B.mem_layer_iff_height_eq.mp hx
    rw [B.height_eq_dist_basinProj, hpx, G.dist_comm (u := x) (v := r₁)] at hx'
    rw [hv_d, hpx, dist_eq_one_iff_adj.mpr hadj_r, hx'] at hd; omega
  have hproj_dich : ∀ x : V, B.basinProj x = r₀ ∨ B.basinProj x = r₁ := fun x ↦ by
    have hp := B.basinProj_mem x
    rw [ramifiedBuilding_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hr with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ <;> [rw [hr0, hr1]; rw [hr0, hr1]] <;> tauto
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · simp only [hd0, ↓reduceIte]
    by_cases h2n1 : d = 2 * n + 1
    · subst h2n1; simp only [↓reduceIte]
      have hset : B.layerGeoSet (2 * n + 1) v = {x ∈ B.layer n | B.basinProj x = r₁} := by
        ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hx, _⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hpx⟩ ↦ ⟨hx, hside_opp x hx hpx⟩⟩
        rcases hproj_dich x with hpx | hpx
        · exfalso; have hx0 : G.dist r₀ x = n := by
            rw [G.dist_comm, ← hpx, ← B.height_eq_dist_basinProj, B.mem_layer_iff_height_eq.mp hx]
          have hev := isTree_dist_even_of_dist_eq hTree
            ((G.dist_comm (u := r₀) (v := v)).trans hv_d |>.trans hx0.symm); omega
        · exact hpx
      rw [ImpactedBuilding.layerGeoCoeff_def, Nat.card_coe_set_eq, hset]
      exact (ramified_ncard_side hTree hReg hm hadj (by tauto) hn).1
    · simp only [h2n1, ↓reduceIte]
      by_cases hlt : d < 2 * n
      · rw [layerGeoCoeff_of_lt_two_mul_height B hReg (Nat.pos_of_ne_zero hd0) hlt]
        by_cases hodd : d % 2 = 1 <;> simp [hodd, hlt.le]
      · by_cases heq : d = 2 * n
        · subst heq; simp only [le_refl, Nat.mul_mod_right, and_self, ↓reduceIte]
          have hI : ∀ c : V, (G.Adj (B.basinProj v) c ∧ c ∉ B.basin) ↔
              c ∈ (G.neighborFinset r₀).erase r₁ := fun c ↦ by
            simpa [B, r₀] using ramified_branchNeighbors hTree hReg hm hadj hr c
          rw [layerGeoCoeff_two_mul_height B hReg hn ((G.neighborFinset r₀).erase r₁) hI,
            Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj_r),
            G.card_neighborFinset_eq_degree, hReg.degree_eq r₀, Nat.add_sub_cancel,
            show B.height v = n from rfl, show 2 * n / 2 = n by omega]
        · have hemp : B.layerGeoSet d v = ∅ := by
            ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, Set.mem_empty_iff_false,
              iff_false]; rintro ⟨hx, hdx⟩
            rcases hproj_dich x with hpx | hpx
            · have hx0 : G.dist r₀ x = n := by
                rw [G.dist_comm, ← hpx, ← B.height_eq_dist_basinProj,
                  B.mem_layer_iff_height_eq.mp hx]
              have := hTree.connected.dist_triangle (u := v) (v := r₀) (w := x); omega
            · exact h2n1 (hdx.symm.trans (hside_opp x hx hpx))
          simp [show ¬ (d ≤ 2 * n ∧ d % 2 = 0) by omega, ImpactedBuilding.layerGeoCoeff_def, hemp]

/-- **Proposition 4**: explicit layer walk coefficients $r(d, v)$ in
`ramifiedBuilding` for `v ∉ B.basin`. -/
theorem ramified_layerWalkCoeff {m : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (m + 1))
    (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁)
    {v : V} (hv : v ∉ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basin) (d : ℕ) :
    (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).layerWalkCoeff d v =
      if d < 2 * (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height v ∧ d % 2 = 1 then 0
      else if d < 2 * (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height v then m ^ (d / 2)
      else m ^ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).height v := by
  have hgeo := ramified_layerGeoCoeff_of_notMem hTree hReg hm hadj hv
  set B := ramifiedBuilding G hTree hReg hm o₀ o₁ hadj; set n := B.height v
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (mt B.height_eq_zero_iff.mp hv)
  have h0 : 0 < 2 * B.height v := by change 0 < 2 * n; omega
  have h1 : 1 < 2 * B.height v := by change 1 < 2 * n; omega
  induction d using Nat.twoStepInduction with
  | zero => rw [layerWalkCoeff_of_lt_two_mul_height B hReg hm 0 h0]; simp; omega
  | one => rw [layerWalkCoeff_of_lt_two_mul_height B hReg hm 1 h1]; simp; omega
  | more d ih₀ _ =>
    by_cases hlt2 : d + 2 < 2 * n
    · simp only [hlt2, true_and, layerWalkCoeff_of_lt_two_mul_height B hReg hm (d + 2) hlt2,
        ↓reduceIte]
    · rw [B.layerWalkCoeff_add_two, ih₀, hgeo (d + 2), Nat.add_mod_right]; clear ih₀
      by_cases heq2n : d + 2 = 2 * n
      · simp only [show d < 2 * n by omega, show d % 2 = 0 by omega, ↓reduceIte, heq2n,
          lt_self_iff_false, false_and, show 2 * n ≠ 0 by omega,
          show 2 * n ≠ 2 * n + 1 by omega, le_refl, and_self,
          show d / 2 = n - 1 by omega, show (2 * n) / 2 = n by omega]
        rw [← show (n - 1) + 1 = n by omega]; exact mul_add_sub_one_pow hm (n - 1)
      · by_cases heq2n1 : d + 2 = 2 * n + 1
        · simp [show d < 2 * n by omega, show d % 2 = 1 by omega, heq2n1]
        · simp [show ¬ d < 2 * n by omega, hlt2, heq2n1, show ¬ d + 2 ≤ 2 * n by omega]

/-- Layer walk coefficients inside the basin `{o₀, o₁}` of `ramifiedBuilding` equal `1`. -/
theorem ramified_layerWalkCoeff_of_mem {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 1 ≤ m) {o₀ o₁ : V} (hadj : G.Adj o₀ o₁)
    {v : V} (hv : v ∈ (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).basin) (d : ℕ) :
    (ramifiedBuilding G hTree hReg hm o₀ o₁ hadj).layerWalkCoeff d v = 1 := by
  set B := ramifiedBuilding G hTree hReg hm o₀ o₁ hadj
  have hv' := hv; rw [ramifiedBuilding_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
  obtain ⟨u, hu_mem, hadj_vu, hu_uniq⟩ :
      ∃ u ∈ B.basin, G.Adj v u ∧ ∀ x ∈ B.basin, G.Adj v x → x = u := by
    rcases hv' with rfl | rfl
    · exact ⟨o₁, by simp [B], hadj, fun x hx hax ↦
        hx.elim (fun h ↦ absurd (h ▸ hax) (G.loopless.irrefl _)) id⟩
    · exact ⟨o₀, by simp [B], hadj.symm, fun x hx hax ↦
        hx.elim id (fun h ↦ absurd (h ▸ hax) (G.loopless.irrefl _))⟩
  have hgeo1 : B.layerGeoCoeff 1 v = 1 := by
    have hset : B.layerGeoSet 1 v = {u} := by
      ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, B.height_eq_zero_iff.mpr hv,
        B.layer_zero, Set.mem_singleton_iff, dist_eq_one_iff_adj]
      exact ⟨fun ⟨hx, h⟩ ↦ hu_uniq x hx h, fun h ↦ h ▸ ⟨hu_mem, hadj_vu⟩⟩
    simp [ImpactedBuilding.layerGeoCoeff_def, hset]
  have hgeo_ge2 : ∀ k : ℕ, 2 ≤ k → B.layerGeoCoeff k v = 0 := fun k hk ↦ by
    have hemp : B.layerGeoSet k v = ∅ := by
      ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, B.height_eq_zero_iff.mpr hv,
        B.layer_zero, Set.mem_empty_iff_false, iff_false]; rintro ⟨hx, hdist⟩
      have hle : G.dist v x ≤ 1 := by
        rw [ramifiedBuilding_basin, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hv' with rfl | rfl <;> rcases hx with rfl | rfl <;>
          [simp; exact (dist_eq_one_iff_adj.mpr hadj).le;
           exact (dist_eq_one_iff_adj.mpr hadj.symm).le; simp]
      omega
    simp [ImpactedBuilding.layerGeoCoeff_def, hemp]
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => rw [B.layerWalkCoeff_one, hgeo1]
  | more d ih₀ _ => rw [B.layerWalkCoeff_add_two, ih₀, hgeo_ge2 (d + 2) (by omega), add_zero]

end RamifiedCase

/-! ### 5. Split case: per-root count and repaired Lemma 3 -/

section SplitCase

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Per-root layer branch count in `splitBuilding`: for every `i₀ : ℤ` and `1 ≤ n`,
`|{x ∈ B.layer n | B.basinProj x = apt i₀}| = (m - 1) * m ^ (n - 1)`. -/
theorem split_ncard_layer_basinProj_eq {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) (i₀ : ℤ) {n : ℕ}
    (hn : 1 ≤ n) :
    ({x ∈ (splitBuilding G hTree hReg hm apt hapt).layer n |
      (splitBuilding G hTree hReg hm apt hapt).basinProj x = apt i₀}).ncard =
      (m - 1) * m ^ (n - 1) := by
  classical
  set B := splitBuilding G hTree hReg hm apt hapt
  obtain ⟨hcard, hI⟩ := split_branchNeighbors G hReg hapt i₀
  have hI' : ∀ c : V, (G.Adj (apt i₀) c ∧ c ∉ B.basin) ↔
      c ∈ G.neighborFinset (apt i₀) \ {apt (i₀ - 1), apt (i₀ + 1)} := fun c ↦ by
    simpa [B] using hI c
  rw [layer_basinProj_eq_biUnion B ⟨i₀, rfl⟩ _ hI' hn,
    ncard_biUnion_branchSphere hTree hReg hn _ fun _ hc ↦ ((hI' _).mpr hc).1, hcard]

/-- Geodesic layer coefficients $\widetilde{r}(d, v)$ in `splitBuilding` when
`1 ≤ B.height v`. -/
theorem split_layerGeoCoeff_of_pos {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) {v : V}
    (hv : 1 ≤ (splitBuilding G hTree hReg hm apt hapt).height v) (d : ℕ) :
    (splitBuilding G hTree hReg hm apt hapt).layerGeoCoeff d v =
      if d = 0 then 1
      else if d < 2 * (splitBuilding G hTree hReg hm apt hapt).height v ∧ d % 2 = 1 then 0
      else if d < 2 * (splitBuilding G hTree hReg hm apt hapt).height v then
        (m - 1) * m ^ (d / 2 - 1)
      else if d = 2 * (splitBuilding G hTree hReg hm apt hapt).height v then
        (m - 2) * m ^ ((splitBuilding G hTree hReg hm apt hapt).height v - 1)
      else 2 * (m - 1) * m ^ ((splitBuilding G hTree hReg hm apt hapt).height v - 1) := by
  classical
  set B := splitBuilding G hTree hReg hm apt hapt; set n := B.height v
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℤ, B.basinProj v = apt i₀ := by
    obtain ⟨i₀, hi⟩ := show B.basinProj v ∈ Set.range apt from B.basinProj_mem v
    exact ⟨i₀, hi.symm⟩
  have hapt_inj := splitBuilding_apt_injective G hapt
  have hv_d : G.dist v (B.basinProj v) = n := (B.height_eq_dist_basinProj v).symm
  have hv0 : G.dist v (apt i₀) = n := by rw [← hi₀, hv_d]
  have hdist_ne : ∀ (x : V) (j : ℤ), x ∈ B.layer n → B.basinProj x = apt j →
      j ≠ i₀ → G.dist v x = 2 * n + (i₀ - j).natAbs := fun x j hx hpx hne ↦ by
    have hd := B.dist_eq_of_basinProj_ne (v := v) (w := x)
      (by rw [hi₀, hpx]; exact fun h ↦ hne (hapt_inj h).symm)
    have hxn := B.mem_layer_iff_height_eq.mp hx
    rw [B.height_eq_dist_basinProj, hpx, G.dist_comm (u := x) (v := apt j)] at hxn
    rw [hv_d, hi₀, hpx, hapt, hxn] at hd; omega
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · simp only [hd0, ↓reduceIte]
    by_cases hgt2n : 2 * n < d
    · simp only [show ¬ d < 2 * n by omega, false_and, ↓reduceIte, show d ≠ 2 * n by omega]
      let ℓ : ℤ := ((d - 2 * n : ℕ) : ℤ)
      let S₁ : Set V := {x ∈ B.layer n | B.basinProj x = apt (i₀ - ℓ)}
      let S₂ : Set V := {x ∈ B.layer n | B.basinProj x = apt (i₀ + ℓ)}
      have hset : B.layerGeoSet d v = S₁ ∪ S₂ := by
        ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, S₁, S₂, Set.mem_union,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hx, hdx⟩
          obtain ⟨j, hj⟩ : ∃ j : ℤ, B.basinProj x = apt j := by
            obtain ⟨j, hj'⟩ := show B.basinProj x ∈ Set.range apt from B.basinProj_mem x
            exact ⟨j, hj'.symm⟩
          by_cases hji : j = i₀
          · exfalso; have hxn := B.mem_layer_iff_height_eq.mp hx
            rw [B.height_eq_dist_basinProj, hj, hji, G.dist_comm] at hxn
            have := hTree.connected.dist_triangle (u := v) (v := apt i₀) (w := x); omega
          · have hd_eq := hdist_ne x j hx hj hji
            rcases (show j = i₀ - ℓ ∨ j = i₀ + ℓ by omega) with rfl | rfl <;>
              [exact .inl ⟨hx, hj⟩; exact .inr ⟨hx, hj⟩]
        · rintro (⟨hx, hpx⟩ | ⟨hx, hpx⟩) <;>
            exact ⟨hx, by rw [hdist_ne x _ hx hpx (by omega)]; omega⟩
      have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        (by omega : i₀ - ℓ ≠ i₀ + ℓ) (hapt_inj (hx₁.2.symm.trans hx₂.2))
      have hfin₁ : S₁.Finite := (B.finite_dist_le v d).subset fun _ ⟨hx, hpx⟩ ↦ by
        change G.dist v _ ≤ d; rw [hdist_ne _ (i₀ - ℓ) hx hpx (by omega)]; omega
      have hfin₂ : S₂.Finite := (B.finite_dist_le v d).subset fun _ ⟨hx, hpx⟩ ↦ by
        change G.dist v _ ≤ d; rw [hdist_ne _ (i₀ + ℓ) hx hpx (by omega)]; omega
      rw [ImpactedBuilding.layerGeoCoeff_def, Nat.card_coe_set_eq, hset,
        Set.ncard_union_eq hdisj hfin₁ hfin₂,
        split_ncard_layer_basinProj_eq hTree hReg hm hapt (i₀ - ℓ) hv,
        split_ncard_layer_basinProj_eq hTree hReg hm hapt (i₀ + ℓ) hv]; ring
    · by_cases hlt : d < 2 * n
      · rw [layerGeoCoeff_of_lt_two_mul_height B hReg (Nat.pos_of_ne_zero hd0) hlt]
        by_cases hodd : d % 2 = 1 <;> simp [hodd, hlt]
      · have heq : d = 2 * n := by omega
        subst heq; simp only [lt_self_iff_false, false_and, ↓reduceIte]
        obtain ⟨hcard, hI⟩ := split_branchNeighbors G hReg hapt i₀
        have hI' : ∀ c : V, (G.Adj (B.basinProj v) c ∧ c ∉ B.basin) ↔
            c ∈ G.neighborFinset (apt i₀) \ {apt (i₀ - 1), apt (i₀ + 1)} := fun c ↦ by
          simpa [B, hi₀] using hI c
        rw [layerGeoCoeff_two_mul_height B hReg hv _ hI', hcard, show B.height v = n from rfl,
          show m - 1 - 1 = m - 2 by omega]

/-- **Lemma 3 (repaired)**: explicit layer walk coefficients $r(d, v)$
in `splitBuilding` when `1 ≤ B.height v`. Notice the two source discrepancies in
`arXiv:2601.08365v1`:
`m ^ (d / 2)` (not `m ^ (d / 2 - 1)`) for even `d < 2 * B.height v`, and
`(d - 2 * B.height v + 1) * (m - 1) * m ^ (B.height v - 1)` (with `ℓ + 1`, not `ℓ`) for
`2 * B.height v ≤ d`. -/
theorem split_layerWalkCoeff {m : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (m + 1))
    (hm : 2 ≤ m) {apt : ℤ → V} (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs)
    {v : V} (hv : 1 ≤ (splitBuilding G hTree hReg hm apt hapt).height v) (d : ℕ) :
    (splitBuilding G hTree hReg hm apt hapt).layerWalkCoeff d v =
      if d < 2 * (splitBuilding G hTree hReg hm apt hapt).height v ∧ d % 2 = 1 then 0
      else if d < 2 * (splitBuilding G hTree hReg hm apt hapt).height v then m ^ (d / 2)
      else (d - 2 * (splitBuilding G hTree hReg hm apt hapt).height v + 1) * (m - 1) *
        m ^ ((splitBuilding G hTree hReg hm apt hapt).height v - 1) := by
  have hgeo := split_layerGeoCoeff_of_pos hTree hReg hm hapt hv
  set B := splitBuilding G hTree hReg hm apt hapt; set n := B.height v
  have h0 : 0 < 2 * B.height v := by change 0 < 2 * n; omega
  have h1 : 1 < 2 * B.height v := by change 1 < 2 * n; omega
  induction d using Nat.twoStepInduction with
  | zero => rw [layerWalkCoeff_of_lt_two_mul_height B hReg (by omega) 0 h0]; simp; omega
  | one => rw [layerWalkCoeff_of_lt_two_mul_height B hReg (by omega) 1 h1]; simp; omega
  | more d ih₀ _ =>
    by_cases hlt2 : d + 2 < 2 * n
    · simp [hlt2, layerWalkCoeff_of_lt_two_mul_height B hReg (by omega) (d + 2) hlt2]
    · rw [B.layerWalkCoeff_add_two, ih₀, hgeo (d + 2), Nat.add_mod_right]; clear ih₀
      by_cases hlt : d < 2 * n
      · by_cases hodd : d % 2 = 1
        · simp [hlt, hodd, show d + 2 = 2 * n + 1 by omega]
        · simp only [hlt, hodd, and_false, ↓reduceIte, show d + 2 = 2 * n by omega,
            lt_self_iff_false, show d / 2 = n - 1 by omega, Nat.sub_self, zero_add, one_mul,
            show 2 * n ≠ 0 by omega]
          calc m ^ (n - 1) + (m - 2) * m ^ (n - 1) = (1 + (m - 2)) * m ^ (n - 1) := by ring
            _ = (m - 1) * m ^ (n - 1) := by congr 1; omega
      · simp [hlt, hlt2, show d + 2 ≠ 2 * n by omega,
          show d + 2 - 2 * n + 1 = (d - 2 * n + 1) + 2 by omega]; ring

/-- Layer walk coefficients inside the apartment basin `Set.range apt` of `splitBuilding`
(`B.height v = 0`) equal `d + 1`. -/
theorem split_layerWalkCoeff_of_mem {m : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (m + 1)) (hm : 2 ≤ m) {apt : ℤ → V}
    (hapt : ∀ i j : ℤ, G.dist (apt i) (apt j) = (i - j).natAbs) {v : V}
    (hv : v ∈ (splitBuilding G hTree hReg hm apt hapt).basin) (d : ℕ) :
    (splitBuilding G hTree hReg hm apt hapt).layerWalkCoeff d v = d + 1 := by
  set B := splitBuilding G hTree hReg hm apt hapt
  obtain ⟨i₀, rfl⟩ : ∃ i₀ : ℤ, apt i₀ = v := by simpa [B] using hv
  have hapt_inj := splitBuilding_apt_injective G hapt
  have hgeo_pos : ∀ k : ℕ, 1 ≤ k → B.layerGeoCoeff k (apt i₀) = 2 := fun k hk ↦ by
    have hset : B.layerGeoSet k (apt i₀) = {apt (i₀ - k), apt (i₀ + k)} := by
      ext x; simp only [ImpactedBuilding.mem_layerGeoSet_iff, B.height_eq_zero_iff.mpr ⟨i₀, rfl⟩,
        B.layer_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx, hd⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨by simp [B, h], by rw [h, hapt]; omega⟩)
        (fun h ↦ ⟨by simp [B, h], by rw [h, hapt]; omega⟩)⟩
      obtain ⟨j, rfl⟩ : ∃ j, apt j = x := by simpa [B] using hx
      rw [hapt] at hd; rcases (show j = i₀ - k ∨ j = i₀ + k by omega) with rfl | rfl <;>
        [exact .inl rfl; exact .inr rfl]
    rw [ImpactedBuilding.layerGeoCoeff_def, Nat.card_coe_set_eq, hset,
      Set.ncard_pair (fun h ↦ by have := hapt_inj h; omega)]
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => rw [B.layerWalkCoeff_one, hgeo_pos 1 le_rfl]
  | more d ih₀ _ => rw [B.layerWalkCoeff_add_two, ih₀, hgeo_pos (d + 2) (by omega)]

end SplitCase

end Papers.arxiv_2601_08365
