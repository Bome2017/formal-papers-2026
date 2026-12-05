module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.DynamicDyckTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Degree-3 Vertex-Splitting Dart Expansion

Replaces an undirected graph `(Fin N, E₀)` (`m₀ = E₀.length`) by an equivalent degree-`≤ 3` graph
on `Fin (N + 2 * m₀)` with `m₀` deletable dart-partner edges and `2 * m₀` permanent chain edges,
built in `O(N + m₀)` steps, with exact count-symmetric adjacency lists and exact connectivity
preservation under arbitrary deletions `origAlive : Fin m₀ → Bool` and extra edge sets `delta`.
-/

namespace Papers.arxiv_2602_23401

public section

/-! ### Part 1: Degree-`≤ 3` dart expansion on `Fin (N + 2 * m₀)` -/

/-- Embed an original vertex `x : Fin N` into the expanded vertex set `Fin (N + 2 * m₀)`. -/
@[expose] def origVert {N m₀ : ℕ} (x : Fin N) : Fin (N + 2 * m₀) :=
  ⟨x.1, by omega⟩

/-- Left dart `N + 2 * i` of original edge `i : Fin m₀`. -/
@[expose] def leftDart {N m₀ : ℕ} (i : Fin m₀) : Fin (N + 2 * m₀) :=
  ⟨N + 2 * i.1, by omega⟩

/-- Right dart `N + 2 * i + 1` of original edge `i : Fin m₀`. -/
@[expose] def rightDart {N m₀ : ℕ} (i : Fin m₀) : Fin (N + 2 * m₀) :=
  ⟨N + 2 * i.1 + 1, by omega⟩

/-- Partner of a dart (`leftDart i ↔ rightDart i`), fixing original vertices `< N`. -/
@[expose] def dartPartner {N m₀ : ℕ} (v : Fin (N + 2 * m₀)) : Fin (N + 2 * m₀) :=
  if h : v.1 < N then v
  else if h2 : (v.1 - N) % 2 = 0 then ⟨v.1 + 1, by omega⟩
  else ⟨v.1 - 1, by omega⟩

/-- Original edge index of a dart (`none` for original vertices `< N`). -/
@[expose] def dartEdgeIdx {N m₀ : ℕ} (v : Fin (N + 2 * m₀)) : Option (Fin m₀) :=
  if h : v.1 < N then none else some ⟨(v.1 - N) / 2, by omega⟩

/-- Original vertex owning `v : Fin (N + 2 * m₀)` under edge array `edgeAt`. -/
@[expose] def dartOwner {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N)
    (v : Fin (N + 2 * m₀)) : Fin N :=
  if h : v.1 < N then ⟨v.1, h⟩
  else
    let off := v.1 - N
    let i : Fin m₀ := ⟨off / 2, by omega⟩
    if off % 2 = 0 then (edgeAt i).1 else (edgeAt i).2

theorem origVert_injective {N m₀ : ℕ} : Function.Injective (@origVert N m₀) :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (N + 2 * m₀) → ℕ) h)

theorem dartOwner_origVert {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N) (x : Fin N) :
    dartOwner edgeAt (origVert (m₀ := m₀) x) = x := by
  unfold dartOwner origVert
  simp [x.2]

theorem dartOwner_leftDart {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N) (i : Fin m₀) :
    dartOwner edgeAt (leftDart (N := N) i) = (edgeAt i).1 := by
  unfold dartOwner leftDart
  have h1 : ¬(N + 2 * i.1 < N) := by omega
  have h2 : (N + 2 * i.1 - N) % 2 = 0 := by omega
  have h3 : (⟨(N + 2 * i.1 - N) / 2, by omega⟩ : Fin m₀) = i := Fin.ext (by dsimp only; omega)
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h3]

theorem dartOwner_rightDart {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N) (i : Fin m₀) :
    dartOwner edgeAt (rightDart (N := N) i) = (edgeAt i).2 := by
  unfold dartOwner rightDart
  have h1 : ¬(N + 2 * i.1 + 1 < N) := by omega
  have h2 : ¬((N + 2 * i.1 + 1 - N) % 2 = 0) := by omega
  have h3 : (⟨(N + 2 * i.1 + 1 - N) / 2, by omega⟩ : Fin m₀) = i := Fin.ext (by dsimp only; omega)
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h3]

theorem dartPartner_leftDart {N m₀ : ℕ} (i : Fin m₀) :
    dartPartner (leftDart (N := N) i) = rightDart (N := N) i := by
  apply Fin.ext
  unfold dartPartner leftDart rightDart
  have h1 : ¬(N + 2 * i.1 < N) := by omega
  have h2 : (N + 2 * i.1 - N) % 2 = 0 := by omega
  simp only [h1, ↓reduceDIte, h2]

theorem dartPartner_rightDart {N m₀ : ℕ} (i : Fin m₀) :
    dartPartner (rightDart (N := N) i) = leftDart (N := N) i := by
  apply Fin.ext
  unfold dartPartner leftDart rightDart
  have h1 : ¬(N + 2 * i.1 + 1 < N) := by omega
  have h2 : ¬((N + 2 * i.1 + 1 - N) % 2 = 0) := by omega
  simp only [h1, ↓reduceDIte, h2]
  omega

theorem dartPartner_involutive {N m₀ : ℕ} (v : Fin (N + 2 * m₀)) :
    dartPartner (dartPartner v) = v := by
  apply Fin.ext
  by_cases h1 : v.1 < N
  · unfold dartPartner; simp [h1]
  · by_cases h2 : (v.1 - N) % 2 = 0
    · have hstep : dartPartner v = ⟨v.1 + 1, by omega⟩ := by
        unfold dartPartner; simp [h1, h2]
      rw [hstep]
      unfold dartPartner
      have h3 : ¬(v.1 + 1 < N) := by omega
      have h4 : ¬((v.1 + 1 - N) % 2 = 0) := by omega
      simp only [h3, h4, ↓reduceDIte]
      omega
    · have hstep : dartPartner v = ⟨v.1 - 1, by omega⟩ := by
        unfold dartPartner; simp [h1, h2]
      rw [hstep]
      unfold dartPartner
      have h3 : ¬(v.1 - 1 < N) := by omega
      have h4 : (v.1 - 1 - N) % 2 = 0 := by omega
      simp only [h3, h4, ↓reduceDIte]
      omega

theorem dartPartner_ne_self {N m₀ : ℕ} {v : Fin (N + 2 * m₀)} (hv : N ≤ v.1) :
    dartPartner v ≠ v := by
  intro h
  have hv' := congrArg Fin.val h
  unfold dartPartner at hv'
  have h1 : ¬(v.1 < N) := by omega
  simp only [h1, ↓reduceDIte] at hv'
  split_ifs at hv' <;> dsimp only at hv' <;> omega

theorem dartEdgeIdx_origVert {N m₀ : ℕ} (x : Fin N) :
    dartEdgeIdx (origVert (m₀ := m₀) x) = none := by
  unfold dartEdgeIdx origVert
  simp [x.2]

theorem dartEdgeIdx_leftDart {N m₀ : ℕ} (i : Fin m₀) :
    dartEdgeIdx (leftDart (N := N) i) = some i := by
  unfold dartEdgeIdx leftDart
  have h1 : ¬(N + 2 * i.1 < N) := by omega
  simp only [h1, ↓reduceDIte, Option.some.injEq]
  exact Fin.ext (by dsimp only; omega)

theorem dartEdgeIdx_rightDart {N m₀ : ℕ} (i : Fin m₀) :
    dartEdgeIdx (rightDart (N := N) i) = some i := by
  unfold dartEdgeIdx rightDart
  have h1 : ¬(N + 2 * i.1 + 1 < N) := by omega
  simp only [h1, ↓reduceDIte, Option.some.injEq]
  exact Fin.ext (by dsimp only; omega)

theorem dartEdgeIdx_partner {N m₀ : ℕ} (v : Fin (N + 2 * m₀)) :
    dartEdgeIdx (dartPartner v) = dartEdgeIdx v := by
  by_cases h1 : v.1 < N
  · have hstep : dartPartner v = v := by unfold dartPartner; simp [h1]
    rw [hstep]
  · by_cases h2 : (v.1 - N) % 2 = 0
    · have hstep : dartPartner v = ⟨v.1 + 1, by omega⟩ := by
        unfold dartPartner; simp [h1, h2]
      rw [hstep]
      unfold dartEdgeIdx
      have h3 : ¬(v.1 + 1 < N) := by omega
      simp only [h1, h3, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by dsimp only; omega)
    · have hstep : dartPartner v = ⟨v.1 - 1, by omega⟩ := by
        unfold dartPartner; simp [h1, h2]
      rw [hstep]
      unfold dartEdgeIdx
      have h3 : ¬(v.1 - 1 < N) := by omega
      simp only [h1, h3, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by dsimp only; omega)

theorem eq_left_or_right_of_dartEdgeIdx {N m₀ : ℕ} {v : Fin (N + 2 * m₀)} {i : Fin m₀}
    (h : dartEdgeIdx v = some i) :
    v = leftDart i ∨ v = rightDart i := by
  unfold dartEdgeIdx at h
  by_cases hlt : v.1 < N
  · simp [hlt] at h
  · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h
    have hi : (v.1 - N) / 2 = i.1 := by
      have h0 := congrArg Fin.val h
      simpa using h0
    by_cases hpar : (v.1 - N) % 2 = 0
    · exact Or.inl (Fin.ext (by unfold leftDart; dsimp only; omega))
    · exact Or.inr (Fin.ext (by unfold rightDart; dsimp only; omega))

/-- Group all darts `N .. N + 2*m₀ - 1` by their owning original vertex `x : Fin N`. -/
def groupDarts {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N) :
    Fin N → List (Fin (N + 2 * m₀)) :=
  (List.finRange (2 * m₀)).foldl
    (fun acc k ↦
      let d : Fin (N + 2 * m₀) := ⟨N + k.1, by omega⟩
      let x := dartOwner edgeAt d
      fun y ↦ if y = x then d :: acc y else acc y)
    (fun _ ↦ [])

/-- Connect consecutive vertices in a `Nodup` chain list with symmetric permanent edges. -/
def addChainEdges {M : ℕ} :
    List (Fin M) → (Fin M → List (Fin M)) → (Fin M → List (Fin M))
  | [], adj => adj
  | [_], adj => adj
  | a :: b :: rest, adj =>
    let adj1 := addChainEdges (b :: rest) adj
    fun v ↦
      let l1 := if v = a then b :: adj1 v else adj1 v
      if v = b then a :: l1 else l1

/-- Permanent chain adjacency lists on `Fin (N + 2 * m₀)` built in `O(N + m₀)` steps. -/
def buildChainNbrs {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N) :
    (Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀))) × ℕ :=
  let vDarts := groupDarts edgeAt
  let adj := (List.finRange N).foldl
    (fun a x ↦ addChainEdges (origVert x :: vDarts x) a)
    (fun _ ↦ [])
  (adj, 2 * N + 4 * m₀)

/-- Live degree-`≤ 3` adjacency list of `v : Fin (N + 2 * m₀)` given `origAlive : Fin m₀ → Bool`. -/
@[expose] def dartLiveAdj {N m₀ : ℕ} (chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀)))
    (origAlive : Fin m₀ → Bool) (v : Fin (N + 2 * m₀)) : List (Fin (N + 2 * m₀)) :=
  (match dartEdgeIdx v with
   | some i => if origAlive i then [dartPartner v] else []
   | none => []) ++ chainNbrs v

theorem leftDart_ne_rightDart {N m₀ : ℕ} (i : Fin m₀) :
    leftDart (N := N) i ≠ rightDart i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [leftDart, rightDart] at hv
  omega

theorem dartLiveAdj_leftDart {N m₀ : ℕ}
    (chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀)))
    (origAlive : Fin m₀ → Bool) (i : Fin m₀) :
    dartLiveAdj chainNbrs origAlive (leftDart (N := N) i) =
      (if origAlive i then [rightDart (N := N) i] else []) ++ chainNbrs (leftDart i) := by
  unfold dartLiveAdj
  rw [dartEdgeIdx_leftDart, dartPartner_leftDart]

theorem dartLiveAdj_rightDart {N m₀ : ℕ}
    (chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀)))
    (origAlive : Fin m₀ → Bool) (i : Fin m₀) :
    dartLiveAdj chainNbrs origAlive (rightDart (N := N) i) =
      (if origAlive i then [leftDart (N := N) i] else []) ++ chainNbrs (rightDart i) := by
  unfold dartLiveAdj
  rw [dartEdgeIdx_rightDart, dartPartner_rightDart]

theorem mem_dartLiveAdj_iff {N m₀ : ℕ}
    (chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀)))
    (origAlive : Fin m₀ → Bool) (a b : Fin (N + 2 * m₀)) :
    b ∈ dartLiveAdj chainNbrs origAlive a ↔
      (∃ i, dartEdgeIdx a = some i ∧ origAlive i = true ∧ b = dartPartner a) ∨
      b ∈ chainNbrs a := by
  unfold dartLiveAdj
  rw [List.mem_append]
  refine or_congr_left ?_
  cases hidx : dartEdgeIdx a with
  | none => simp
  | some i =>
    cases hal : origAlive i <;> simp

theorem dartLiveAdj_congr_alive {N m₀ : ℕ}
    (chainNbrs : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀)))
    {o₁ o₂ : Fin m₀ → Bool} {a : Fin (N + 2 * m₀)}
    (h : ∀ i, dartEdgeIdx a = some i → o₁ i = o₂ i) :
    dartLiveAdj chainNbrs o₁ a = dartLiveAdj chainNbrs o₂ a := by
  unfold dartLiveAdj
  cases hidx : dartEdgeIdx a with
  | none => rfl
  | some i => dsimp only; rw [h i hidx]

private theorem groupDarts_spec {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N) :
    (∀ x : Fin N, ∀ d : Fin (N + 2 * m₀),
      d ∈ groupDarts edgeAt x ↔ N ≤ d.1 ∧ dartOwner edgeAt d = x) ∧
    (∀ x : Fin N, (groupDarts edgeAt x).Nodup) := by
  suffices h : ∀ (l : List (Fin (2 * m₀))) (acc : Fin N → List (Fin (N + 2 * m₀))),
      l.Nodup →
      (∀ x, (acc x).Nodup) →
      (∀ x d, d ∈ acc x → ∀ k ∈ l, d.1 ≠ N + k.1) →
      let res := l.foldl (fun a k ↦
        let d : Fin (N + 2 * m₀) := ⟨N + k.1, by omega⟩
        let ox := dartOwner edgeAt d
        fun y ↦ if y = ox then d :: a y else a y) acc
      (∀ x d, d ∈ res x ↔
        d ∈ acc x ∨ ∃ k ∈ l, d.1 = N + k.1 ∧ dartOwner edgeAt d = x) ∧
      (∀ x, (res x).Nodup) by
    have h0 := h (List.finRange (2 * m₀)) (fun _ ↦ []) (List.nodup_finRange _)
      (fun _ ↦ List.nodup_nil) (fun _ _ hd ↦ by cases hd)
    refine ⟨fun x d ↦ ?_, h0.2⟩
    unfold groupDarts
    rw [h0.1 x d]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨k, _, hk, hox⟩
      exact ⟨by omega, hox⟩
    · rintro ⟨hge, hox⟩
      exact ⟨⟨d.1 - N, by omega⟩, List.mem_finRange _, by dsimp only; omega, hox⟩
  intro l
  induction l with
  | nil =>
    intro acc _ hnd _
    exact ⟨fun _ _ ↦ by simp, hnd⟩
  | cons k ks ih =>
    intro acc hnd_l hnd_acc hdisj
    rcases List.nodup_cons.mp hnd_l with ⟨hk_nmem, hks_nd⟩
    let d0 : Fin (N + 2 * m₀) := ⟨N + k.1, by omega⟩
    let ox := dartOwner edgeAt d0
    let acc1 : Fin N → List (Fin (N + 2 * m₀)) := fun y ↦ if y = ox then d0 :: acc y else acc y
    have hnd1 : ∀ x, (acc1 x).Nodup := by
      intro x
      dsimp only [acc1]
      split_ifs with hx
      · refine List.nodup_cons.mpr ⟨fun hd ↦ ?_, hnd_acc x⟩
        exact hdisj x d0 hd k List.mem_cons_self rfl
      · exact hnd_acc x
    have hdisj1 : ∀ x d, d ∈ acc1 x → ∀ k' ∈ ks, d.1 ≠ N + k'.1 := by
      intro x d hd k' hk' heq
      dsimp only [acc1] at hd
      split_ifs at hd with hx
      · rcases List.mem_cons.mp hd with rfl | htl
        · exact hk_nmem (by
            have : k = k' := Fin.ext (by dsimp only [d0] at heq; omega)
            rwa [this])
        · exact hdisj x d htl k' (List.mem_cons_of_mem _ hk') heq
      · exact hdisj x d hd k' (List.mem_cons_of_mem _ hk') heq
    rw [List.foldl_cons]
    obtain ⟨hmem, hndf⟩ := ih acc1 hks_nd hnd1 hdisj1
    refine ⟨fun x d ↦ ?_, hndf⟩
    rw [hmem x d]
    dsimp only [acc1]
    constructor
    · rintro (ha | ⟨k', hk', hdk', hox'⟩)
      · split_ifs at ha with hx
        · rcases List.mem_cons.mp ha with rfl | htl
          · exact Or.inr ⟨k, List.mem_cons_self, rfl, hx.symm⟩
          · exact Or.inl htl
        · exact Or.inl ha
      · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', hdk', hox'⟩
    · rintro (ha | ⟨k', hk', hdk', hox'⟩)
      · left; split_ifs <;> simp [ha]
      · rcases List.mem_cons.mp hk' with rfl | htl
        · left
          have hd_eq : d = d0 := Fin.ext hdk'
          subst hd_eq
          simp [ox, hox']
        · exact Or.inr ⟨k', htl, hdk', hox'⟩

private theorem addChainEdges_spec {M : ℕ} :
    ∀ (L : List (Fin M)) (adj : Fin M → List (Fin M)),
      L.Nodup →
      (∀ v ∈ L, adj v = []) →
      (∀ u v, (adj u).count v = (adj v).count u) →
      let adj' := addChainEdges L adj
      (∀ v ∉ L, adj' v = adj v) ∧
      (∀ v ∈ L, (adj' v).length ≤ 2) ∧
      (match L with | [] => True | h :: _ => (adj' h).length ≤ 1) ∧
      (∀ u v, (adj' u).count v = (adj' v).count u) ∧
      (∀ u v, v ∈ adj' u → (v ∈ adj u ∧ u ∉ L ∧ v ∉ L) ∨ (u ∈ L ∧ v ∈ L)) ∧
      (∀ u ∈ L, ∀ v ∈ L, Relation.EqvGen (fun a b ↦ b ∈ adj' a) u v)
  | [], adj, _, _, hsym => by
    refine ⟨fun _ _ ↦ rfl, (fun _ h ↦ by cases h), trivial, hsym, ?_, (fun _ h ↦ by cases h)⟩
    intro u v h
    exact Or.inl ⟨h, List.not_mem_nil, List.not_mem_nil⟩
  | [a], adj, _, hempty, hsym => by
    refine ⟨fun _ _ ↦ rfl, ?_, ?_, hsym, ?_, ?_⟩
    · intro v hv
      obtain rfl := List.mem_singleton.mp hv
      simp [addChainEdges, hempty v (List.mem_singleton_self v)]
    · simp [addChainEdges, hempty a (List.mem_singleton_self a)]
    · intro u v h
      dsimp only [addChainEdges] at h
      have hua : u ≠ a := fun hu ↦ by
        subst hu; rw [hempty u (List.mem_singleton_self u)] at h; cases h
      have hva : v ≠ a := fun hv ↦ by
        subst hv
        have hc : (adj v).count u = 0 := by rw [hempty v (List.mem_singleton_self v)]; rfl
        have hp : 0 < (adj u).count v := List.count_pos_iff.mpr h
        rw [hsym u v] at hp; omega
      exact Or.inl ⟨h, by simp [hua], by simp [hva]⟩
    · intro u hu v hv
      obtain rfl := List.mem_singleton.mp hu
      obtain rfl := List.mem_singleton.mp hv
      exact .refl _
  | a :: b :: rest, adj, hnd, hempty, hsym => by
    rcases List.nodup_cons.mp hnd with ⟨ha_nmem, hbr_nd⟩
    have hab : a ≠ b := fun h ↦ ha_nmem (h ▸ List.mem_cons_self)
    obtain ⟨hout, hlen, hhead, hsym1, hsub1, hconn1⟩ :=
      addChainEdges_spec (b :: rest) adj hbr_nd
        (fun v hv ↦ hempty v (List.mem_cons_of_mem _ hv)) hsym
    have ha1 : addChainEdges (b :: rest) adj a = [] := by
      rw [hout a ha_nmem]; exact hempty a List.mem_cons_self
    dsimp only [addChainEdges]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hva : v ≠ a := fun h ↦ hv (h ▸ List.mem_cons_self)
      have hvb : v ≠ b := fun h ↦ hv (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hvbr : v ∉ b :: rest := fun h ↦ hv (List.mem_cons_of_mem _ h)
      simp only [hva, hvb, ↓reduceIte]
      exact hout v hvbr
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hbr
      · simp [hab, ha1]
      · have hva : v ≠ a := fun h ↦ ha_nmem (h ▸ hbr)
        by_cases hvb : v = b
        · subst hvb
          simp only [hva, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ hhead
        · simp only [hva, hvb, ↓reduceIte]
          exact hlen v hbr
    · simp [hab, ha1]
    · intro u v
      have hcnt : ∀ x y : Fin M,
          (let l1 := if x = a then b :: addChainEdges (b :: rest) adj x
            else addChainEdges (b :: rest) adj x
           if x = b then a :: l1 else l1).count y =
          (addChainEdges (b :: rest) adj x).count y +
            (if x = a ∧ y = b then 1 else 0) + (if x = b ∧ y = a then 1 else 0) := by
        intro x y
        by_cases hxa : x = a
        · subst hxa
          by_cases hyb : y = b
          · subst hyb; simp [hab]
          · simp [hab, hyb, Ne.symm hyb]
        · by_cases hxb : x = b
          · subst hxb
            by_cases hya : y = a
            · subst hya; simp [hxa]
            · simp [hxa, hya, Ne.symm hya]
          · simp [hxa, hxb]
      rw [hcnt u v, hcnt v u, hsym1 u v]
      by_cases h1 : u = a ∧ v = b <;> by_cases h2 : u = b ∧ v = a <;>
        simp [h1, h2, and_comm] <;> omega
    · intro u v huv
      by_cases hua : u = a
      · subst hua
        simp only [↓reduceIte, hab, ha1, List.mem_singleton] at huv
        subst huv
        exact Or.inr ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · by_cases hub : u = b
        · subst hub
          simp only [hua, ↓reduceIte, List.mem_cons] at huv
          rcases huv with rfl | h1
          · exact Or.inr ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
          · rcases hsub1 u v h1 with ⟨_, hu_n, _⟩ | ⟨hu_m, hv_m⟩
            · exact absurd List.mem_cons_self hu_n
            · exact Or.inr ⟨List.mem_cons_of_mem _ hu_m, List.mem_cons_of_mem _ hv_m⟩
        · simp only [hua, hub, ↓reduceIte] at huv
          rcases hsub1 u v huv with ⟨h0, hu_n, hv_n⟩ | ⟨hu_m, hv_m⟩
          · have hva : v ≠ a := fun h ↦ by
              subst h
              have hc : (adj v).count u = 0 := by rw [hempty v List.mem_cons_self]; rfl
              have hp : 0 < (adj u).count v := List.count_pos_iff.mpr h0
              rw [hsym u v] at hp; omega
            exact Or.inl ⟨h0, fun h ↦ by
                rcases List.mem_cons.mp h with rfl | h'
                · exact hua rfl
                · exact hu_n h',
              fun h ↦ by
                rcases List.mem_cons.mp h with rfl | h'
                · exact hva rfl
                · exact hv_n h'⟩
          · exact Or.inr ⟨List.mem_cons_of_mem _ hu_m, List.mem_cons_of_mem _ hv_m⟩
    · have hlift : ∀ x y, Relation.EqvGen (fun p q ↦ q ∈ addChainEdges (b :: rest) adj p) x y →
          Relation.EqvGen (fun p q ↦ q ∈ (fun v ↦
            let l1 := if v = a then b :: addChainEdges (b :: rest) adj v
              else addChainEdges (b :: rest) adj v
            if v = b then a :: l1 else l1) p) x y := by
        intro x y h
        exact h.mono fun p q hpq ↦ by
          dsimp only
          split_ifs <;> simp [hpq]
      have hab_rel : Relation.EqvGen (fun p q ↦ q ∈ (fun v ↦
          let l1 := if v = a then b :: addChainEdges (b :: rest) adj v
            else addChainEdges (b :: rest) adj v
          if v = b then a :: l1 else l1) p) a b :=
        .rel a b (by simp [hab])
      intro u hu v hv
      rcases List.mem_cons.mp hu with rfl | hubr <;>
        rcases List.mem_cons.mp hv with rfl | hvbr
      · exact .refl _
      · exact .trans _ _ _ hab_rel (hlift b v (hconn1 b List.mem_cons_self v hvbr))
      · exact .trans _ _ _ (hlift u b (hconn1 u hubr b List.mem_cons_self)) (.symm _ _ hab_rel)
      · exact hlift u v (hconn1 u hubr v hvbr)

/-- Complete specification of `buildChainNbrs`: degree `≤ 2` (`≤ 1` on original vertices),
count-symmetry, owner preservation, and exact connectivity iff same `dartOwner`. -/
theorem buildChainNbrs_spec {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N) :
    let chainNbrs := (buildChainNbrs edgeAt).1
    (∀ v : Fin (N + 2 * m₀), (chainNbrs v).length ≤ 2) ∧
    (∀ x : Fin N, (chainNbrs (origVert x)).length ≤ 1) ∧
    (∀ u v, (chainNbrs u).count v = (chainNbrs v).count u) ∧
    (∀ u v, v ∈ chainNbrs u → dartOwner edgeAt u = dartOwner edgeAt v) ∧
    (∀ u v : Fin (N + 2 * m₀),
      Relation.EqvGen (fun a b ↦ b ∈ chainNbrs a) u v ↔
        dartOwner edgeAt u = dartOwner edgeAt v) ∧
    (buildChainNbrs edgeAt).2 = 2 * N + 4 * m₀ := by
  let vDarts := groupDarts edgeAt
  obtain ⟨hvmem, hvnd⟩ := groupDarts_spec edgeAt
  have hchain_mem : ∀ x : Fin N, ∀ v : Fin (N + 2 * m₀),
      v ∈ origVert x :: vDarts x ↔ dartOwner edgeAt v = x := by
    intro x v
    rw [List.mem_cons, hvmem]
    constructor
    · rintro (rfl | ⟨_, hox⟩)
      · exact dartOwner_origVert edgeAt x
      · exact hox
    · intro hox
      by_cases hlt : v.1 < N
      · left
        have h1 : dartOwner edgeAt v = ⟨v.1, hlt⟩ := by unfold dartOwner; simp [hlt]
        rw [h1] at hox
        exact Fin.ext (by have := congrArg Fin.val hox; exact this)
      · exact Or.inr ⟨by omega, hox⟩
  have hchain_nd : ∀ x : Fin N, (origVert x :: vDarts x).Nodup := by
    intro x
    refine List.nodup_cons.mpr ⟨fun h ↦ ?_, hvnd x⟩
    have hge := ((hvmem x (origVert x)).mp h).1
    dsimp only [origVert] at hge
    omega
  suffices hfold : ∀ (xs : List (Fin N)) (adj : Fin (N + 2 * m₀) → List (Fin (N + 2 * m₀))),
      xs.Nodup →
      (∀ v, dartOwner edgeAt v ∈ xs → adj v = []) →
      (∀ v, (adj v).length ≤ 2) →
      (∀ x : Fin N, (adj (origVert x)).length ≤ 1) →
      (∀ u v, (adj u).count v = (adj v).count u) →
      (∀ u v, v ∈ adj u → dartOwner edgeAt u = dartOwner edgeAt v) →
      (∀ u v, dartOwner edgeAt u = dartOwner edgeAt v → dartOwner edgeAt u ∉ xs →
        Relation.EqvGen (fun a b ↦ b ∈ adj a) u v) →
      let adj' := xs.foldl (fun a x ↦ addChainEdges (origVert x :: vDarts x) a) adj
      (∀ v, (adj' v).length ≤ 2) ∧
      (∀ x : Fin N, (adj' (origVert x)).length ≤ 1) ∧
      (∀ u v, (adj' u).count v = (adj' v).count u) ∧
      (∀ u v, v ∈ adj' u → dartOwner edgeAt u = dartOwner edgeAt v) ∧
      (∀ u v, dartOwner edgeAt u = dartOwner edgeAt v →
        Relation.EqvGen (fun a b ↦ b ∈ adj' a) u v) by
    have hres := hfold (List.finRange N) (fun _ ↦ []) (List.nodup_finRange N)
      (fun _ _ ↦ rfl) (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _) (fun _ _ ↦ rfl)
      (fun _ _ h ↦ by cases h) (fun u _ _ hu ↦ absurd (List.mem_finRange _) hu)
    refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun u v ↦ ⟨?_, hres.2.2.2.2 u v⟩, rfl⟩
    intro heqv
    induction heqv with
    | rel a b hab => exact hres.2.2.2.1 a b hab
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  intro xs
  induction xs with
  | nil =>
    intro adj _ _ hlen hhead hsym hown hconn
    exact ⟨hlen, hhead, hsym, hown, fun u v h ↦ hconn u v h List.not_mem_nil⟩
  | cons x rest ih =>
    intro adj hnd hempty hlen hhead hsym hown hconn
    rcases List.nodup_cons.mp hnd with ⟨hx_nmem, hrest_nd⟩
    let L := origVert x :: vDarts x
    obtain ⟨hout, hlen1, hhead1, hsym1, hsub1, hconn1⟩ :=
      addChainEdges_spec L adj (hchain_nd x)
        (fun v hv ↦ hempty v ((hchain_mem x v).mp hv ▸ List.mem_cons_self)) hsym
    rw [List.foldl_cons]
    refine ih (addChainEdges L adj) hrest_nd ?_ ?_ ?_ hsym1 ?_ ?_
    · intro v hv
      have hv_nL : v ∉ L := fun h ↦ hx_nmem ((hchain_mem x v).mp h ▸ hv)
      rw [hout v hv_nL]
      exact hempty v (List.mem_cons_of_mem _ hv)
    · intro v
      by_cases hv : v ∈ L
      · exact hlen1 v hv
      · rw [hout v hv]; exact hlen v
    · intro y
      by_cases hy : y = x
      · subst hy; exact hhead1
      · have hyn : origVert y ∉ L := fun h ↦ by
          have := (hchain_mem x (origVert y)).mp h
          rw [dartOwner_origVert] at this; exact hy this
        rw [hout (origVert y) hyn]; exact hhead y
    · intro u v huv
      rcases hsub1 u v huv with ⟨h0, _, _⟩ | ⟨hu, hv⟩
      · exact hown u v h0
      · exact ((hchain_mem x u).mp hu).trans ((hchain_mem x v).mp hv).symm
    · intro u v huv hu_nrest
      by_cases hux : dartOwner edgeAt u = x
      · exact hconn1 u ((hchain_mem x u).mpr hux) v ((hchain_mem x v).mpr (huv.symm.trans hux))
      · have hprev := hconn u v huv (by simp [hux, hu_nrest])
        have hown_eqv : ∀ a b, Relation.EqvGen (fun p q ↦ q ∈ adj p) a b →
            dartOwner edgeAt a = dartOwner edgeAt b := by
          intro a b hab
          induction hab with
          | rel r s hrs => exact hown r s hrs
          | refl _ => rfl
          | symm _ _ _ i => exact i.symm
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        have hlift : ∀ a b, Relation.EqvGen (fun p q ↦ q ∈ adj p) a b →
            dartOwner edgeAt a ≠ x →
            Relation.EqvGen (fun p q ↦ q ∈ addChainEdges L adj p) a b := by
          intro a b hab hax
          induction hab with
          | rel p q hpq =>
            have hpn : p ∉ L := fun h ↦ hax ((hchain_mem x p).mp h)
            exact .rel p q (by rw [hout p hpn]; exact hpq)
          | refl _ => exact .refl _
          | symm p q hpq ih' =>
            have hpx : dartOwner edgeAt p ≠ x := by rw [hown_eqv p q hpq]; exact hax
            exact .symm _ _ (ih' hpx)
          | trans p q r hpq _ ih1 ih2 =>
            have hqx : dartOwner edgeAt q ≠ x := by rwa [← hown_eqv p q hpq]
            exact .trans _ _ _ (ih1 hax) (ih2 hqx)
        exact hlift u v hprev hux

theorem dartLiveAdj_len_le {N m₀ : ℕ} {edgeAt : Fin m₀ → Fin N × Fin N}
    (origAlive : Fin m₀ → Bool) (v : Fin (N + 2 * m₀)) :
    (dartLiveAdj (buildChainNbrs edgeAt).1 origAlive v).length ≤ 3 := by
  unfold dartLiveAdj
  rw [List.length_append]
  have hch := (buildChainNbrs_spec edgeAt).1 v
  cases dartEdgeIdx v with
  | none => simp only [List.length_nil, Nat.zero_add]; omega
  | some i =>
    cases hal : origAlive i <;> simp [hal] <;> omega

theorem dartLiveAdj_count_symm {N m₀ : ℕ} {edgeAt : Fin m₀ → Fin N × Fin N}
    (origAlive : Fin m₀ → Bool) (u v : Fin (N + 2 * m₀)) :
    (dartLiveAdj (buildChainNbrs edgeAt).1 origAlive u).count v =
    (dartLiveAdj (buildChainNbrs edgeAt).1 origAlive v).count u := by
  unfold dartLiveAdj
  rw [List.count_append, List.count_append, (buildChainNbrs_spec edgeAt).2.2.1 u v]
  congr 1
  by_cases hp : dartPartner u = v
  · subst hp
    rw [dartEdgeIdx_partner, dartPartner_involutive]
    cases dartEdgeIdx u with
    | none => rfl
    | some i => cases hal : origAlive i <;> simp [hal]
  · have hp2 : dartPartner v ≠ u := fun h ↦ hp (by rw [← h, dartPartner_involutive])
    have h1 : (match dartEdgeIdx u with
        | some i => if origAlive i then [dartPartner u] else []
        | none => []).count v = 0 := by
      cases dartEdgeIdx u with
      | none => rfl
      | some i => cases hal : origAlive i <;> simp [hal, hp]
    have h2 : (match dartEdgeIdx v with
        | some i => if origAlive i then [dartPartner v] else []
        | none => []).count u = 0 := by
      cases dartEdgeIdx v with
      | none => rfl
      | some i => cases hal : origAlive i <;> simp [hal, hp2]
    rw [h1, h2]

theorem dartLiveAdj_symm {N m₀ : ℕ} {edgeAt : Fin m₀ → Fin N × Fin N}
    (origAlive : Fin m₀ → Bool) {u v : Fin (N + 2 * m₀)}
    (h : v ∈ dartLiveAdj (buildChainNbrs edgeAt).1 origAlive u) :
    u ∈ dartLiveAdj (buildChainNbrs edgeAt).1 origAlive v := by
  have hc : 0 < (dartLiveAdj (buildChainNbrs edgeAt).1 origAlive u).count v :=
    List.count_pos_iff.mpr h
  rw [dartLiveAdj_count_symm] at hc
  exact List.count_pos_iff.mp hc

/-- Exact connectivity equivalence between the dart-expanded graph with surviving original edges
`origAlive` + extra edges `delta`, and the original graph on `Fin N`. -/
theorem dartLiveAdj_conn_iff {N m₀ : ℕ} (edgeAt : Fin m₀ → Fin N × Fin N)
    (origAlive : Fin m₀ → Bool) (delta : List (Fin N × Fin N)) (x y : Fin N) :
    Relation.EqvGen
      (fun a b : Fin (N + 2 * m₀) ↦
        b ∈ dartLiveAdj (buildChainNbrs edgeAt).1 origAlive a ∨
        ∃ e ∈ delta, (a = origVert e.1 ∧ b = origVert e.2) ∨
          (a = origVert e.2 ∧ b = origVert e.1))
      (origVert x) (origVert y) ↔
    Relation.EqvGen
      (fun p q : Fin N ↦
        (∃ i : Fin m₀, origAlive i = true ∧ edgeAt i = (p, q)) ∨ (p, q) ∈ delta)
      x y := by
  let ch := (buildChainNbrs edgeAt).1
  obtain ⟨-, -, -, hch_own, hch_conn, -⟩ := buildChainNbrs_spec edgeAt
  constructor
  · intro heqv
    have hmap : ∀ a b, Relation.EqvGen
        (fun a b : Fin (N + 2 * m₀) ↦
          b ∈ dartLiveAdj ch origAlive a ∨
          ∃ e ∈ delta, (a = origVert e.1 ∧ b = origVert e.2) ∨
            (a = origVert e.2 ∧ b = origVert e.1)) a b →
        Relation.EqvGen
          (fun p q : Fin N ↦
            (∃ i : Fin m₀, origAlive i = true ∧ edgeAt i = (p, q)) ∨ (p, q) ∈ delta)
          (dartOwner edgeAt a) (dartOwner edgeAt b) := by
      intro a b h
      induction h with
      | rel p q hpq =>
        rcases hpq with hlive | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · unfold dartLiveAdj at hlive
          rcases List.mem_append.mp hlive with hpart | hchm
          · cases hidx : dartEdgeIdx p with
            | none => simp [hidx] at hpart
            | some i =>
              rw [hidx] at hpart
              by_cases hal : origAlive i = true
              · simp only [hal, ↓reduceIte, List.mem_singleton] at hpart
                subst hpart
                rcases eq_left_or_right_of_dartEdgeIdx hidx with rfl | rfl
                · rw [dartPartner_leftDart, dartOwner_leftDart, dartOwner_rightDart]
                  exact .rel _ _ (Or.inl ⟨i, hal, by cases edgeAt i; rfl⟩)
                · rw [dartPartner_rightDart, dartOwner_rightDart, dartOwner_leftDart]
                  exact .symm _ _ (.rel _ _ (Or.inl ⟨i, hal, by cases edgeAt i; rfl⟩))
              · simp [hal] at hpart
          · rw [hch_own p q hchm]; exact .refl _
        · rw [dartOwner_origVert, dartOwner_origVert]
          exact .rel _ _ (Or.inr he)
        · rw [dartOwner_origVert, dartOwner_origVert]
          exact .symm _ _ (.rel _ _ (Or.inr he))
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    simpa [dartOwner_origVert] using hmap (origVert x) (origVert y) heqv
  · intro heqv
    have hch_lift : ∀ a b, dartOwner edgeAt a = dartOwner edgeAt b →
        Relation.EqvGen
          (fun a b : Fin (N + 2 * m₀) ↦
            b ∈ dartLiveAdj ch origAlive a ∨
            ∃ e ∈ delta, (a = origVert e.1 ∧ b = origVert e.2) ∨
              (a = origVert e.2 ∧ b = origVert e.1)) a b := by
      intro a b hab
      exact ((hch_conn a b).mpr hab).mono fun p q hpq ↦
        Or.inl (by unfold dartLiveAdj; exact List.mem_append_right _ hpq)
    induction heqv with
    | rel p q hpq =>
      rcases hpq with ⟨i, hal, hei⟩ | hdel
      · have h1 : dartOwner edgeAt (origVert p) = dartOwner edgeAt (leftDart i) := by
          rw [dartOwner_origVert, dartOwner_leftDart, hei]
        have h2 : dartOwner edgeAt (rightDart i) = dartOwner edgeAt (origVert q) := by
          rw [dartOwner_origVert, dartOwner_rightDart, hei]
        have hmid : rightDart (N := N) i ∈ dartLiveAdj ch origAlive (leftDart i) := by
          unfold dartLiveAdj
          rw [dartEdgeIdx_leftDart, dartPartner_leftDart]
          simp [hal]
        exact .trans _ _ _ (hch_lift _ _ h1)
          (.trans _ _ _ (.rel _ _ (Or.inl hmid)) (hch_lift _ _ h2))
      · exact .rel _ _ (Or.inr ⟨(p, q), hdel, Or.inl ⟨rfl, rfl⟩⟩)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-! ### Part 2: Two-pass linear-time bottom-up greedy tree clustering -/

end

end Papers.arxiv_2602_23401
