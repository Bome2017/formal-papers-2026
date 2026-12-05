module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.DominatingSet

/-!
# Edge Enumeration & Tepeh's Gadget Graph Definition

Bounded edge enumeration (`Papers.arxiv_2606_22428.edgeCount`,
`Papers.arxiv_2606_22428.edgeRank`, `Papers.arxiv_2606_22428.nthEdgePair`,
`Papers.arxiv_2606_22428.edgeFst`, `Papers.arxiv_2606_22428.edgeSnd`), gadget local slot
adjacency (`Papers.arxiv_2606_22428.isCliqueSlot`,
`Papers.arxiv_2606_22428.gadSlotDirAdj`, `Papers.arxiv_2606_22428.gadSlotAdj`), and Tepeh's
edge-subdivision gadget graph `Papers.arxiv_2606_22428.tepehGraph` and reduction
`Papers.arxiv_2606_22428.tepehReduction`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_22428.firstTrueLocal`, `Papers.arxiv_2606_22428.isEdgePair`,
  `Papers.arxiv_2606_22428.edgeCount`, `Papers.arxiv_2606_22428.edgeRank`,
  `Papers.arxiv_2606_22428.nthEdgePair`, `Papers.arxiv_2606_22428.edgeFst`,
  `Papers.arxiv_2606_22428.edgeSnd`.
- `Papers.arxiv_2606_22428.isCliqueSlot`, `Papers.arxiv_2606_22428.gadSlotDirAdj`,
  `Papers.arxiv_2606_22428.gadSlotAdj`.
- `Papers.arxiv_2606_22428.tepehGraph`, `Papers.arxiv_2606_22428.tepehReduction`,
  `Papers.arxiv_2606_22428.origVert`, `Papers.arxiv_2606_22428.gadVert`,
  `Papers.arxiv_2606_22428.tepeh_classify`, `Papers.arxiv_2606_22428.tepeh_adj_orig_orig`,
  `Papers.arxiv_2606_22428.tepeh_adj_orig_gad_iff`,
  `Papers.arxiv_2606_22428.tepeh_adj_gad_gad_iff`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Section 3, lines 315–385).
-/

public section

namespace Papers.arxiv_2606_22428

open Computability

private lemma getElem?_flatMap_const_local {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_local hf as k j hj

/-- Row-major adjacency bit lookup in `SimpleGraph.encodeFinGraph G`. -/
lemma encodeFinGraph_getD_entry_tepeh (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const_local (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

/-- Equivalence between a `true` bit in `SimpleGraph.encodeFinGraph G` and adjacency in `G`. -/
lemma encodeFinGraph_getD_eq_true_iff_tepeh (G : SimpleGraph.FinGraph) {u v : ℕ}
    (hu : u < G.1) (hv : v < G.1) :
    (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = true ↔
      G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hbit := encodeFinGraph_getD_entry_tepeh G ⟨u, hu⟩ ⟨v, hv⟩
  change (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = _ at hbit
  rw [hbit]
  let _ := Classical.decRel G.2.Adj
  exact decide_eq_true_iff

/-- Bounded linear search for the smallest index `z < n` satisfying `P z = true`
(returning `n` if none exists). -/
def firstTrueLocal (n : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range n).filter (fun y ↦ (List.range (y + 1)).all (fun z ↦ !(P z)))).length

lemma firstTrueLocal_def (n : ℕ) (P : ℕ → Bool) :
    firstTrueLocal n P =
      ((List.range n).filter (fun y ↦ (List.range (y + 1)).all (fun z ↦ !(P z)))).length := by
  rfl

lemma firstTrueLocal_apply (n : ℕ) (P : ℕ → Bool) :
    firstTrueLocal n P =
      ((List.range n).filter (fun y ↦ (List.range (y + 1)).all (fun z ↦ !(P z)))).length := by
  rfl

private lemma count_range_lt_eq_local (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, decide_eq_false (by omega : ¬ n < k)]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

private lemma firstTrueLocal_spec_of_exists {n : ℕ} {P : ℕ → Bool} (hex : ∃ z < n, P z = true) :
    firstTrueLocal n P < n ∧ P (firstTrueLocal n P) = true ∧
      ∀ z < firstTrueLocal n P, P z = false := by
  classical
  let x₀ := Nat.find hex
  have hx₀ : x₀ < n ∧ P x₀ = true := Nat.find_spec hex
  have hmin : ∀ z < x₀, P z = false := fun z hz ↦ by
    cases hp : P z
    · rfl
    · exact (Nat.find_min hex hz ⟨lt_trans hz hx₀.1, hp⟩).elim
  have hflt : (List.range n).filter (fun y ↦ (List.range (y + 1)).all (fun z ↦ !(P z))) =
      (List.range n).filter (fun y ↦ decide (y < x₀)) :=
    List.filter_congr fun y _ ↦ Bool.eq_iff_iff.mpr <| by
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨fun hall ↦ by
          by_contra hge; exact Bool.noConfusion ((hall x₀ (by omega)).symm.trans hx₀.2),
        fun hlt z hz ↦ hmin z (by omega)⟩
  have heq : firstTrueLocal n P = x₀ := by
    rw [firstTrueLocal_def, hflt]; exact count_range_lt_eq_local n x₀ hx₀.1.le
  rw [heq]; exact ⟨hx₀.1, hx₀.2, hmin⟩

/-- Boolean indicator testing whether `p < G.1 * G.1` represents an oriented edge `(u, v)` of
`G : SimpleGraph.FinGraph` with `u = p / G.1 < p % G.1 = v` and `G.2.Adj u v`. -/
noncomputable def isEdgePair (G : SimpleGraph.FinGraph) (p : ℕ) : Bool :=
  decide (p < G.1 * G.1) && decide (p / G.1 < p % G.1) &&
    (SimpleGraph.encodeFinGraph G).getD p false

lemma isEdgePair_def (G : SimpleGraph.FinGraph) (p : ℕ) :
    isEdgePair G p = (decide (p < G.1 * G.1) && decide (p / G.1 < p % G.1) &&
      (SimpleGraph.encodeFinGraph G).getD p false) := by rfl

/-- Number of unordered edges `m = |E(G)|` of `G : SimpleGraph.FinGraph`, counted via oriented
pairs `p < G.1 * G.1` with `p / G.1 < p % G.1`. -/
noncomputable def edgeCount (G : SimpleGraph.FinGraph) : ℕ :=
  ((List.range (G.1 * G.1)).filter (isEdgePair G)).length

lemma edgeCount_def (G : SimpleGraph.FinGraph) :
    edgeCount G = ((List.range (G.1 * G.1)).filter (isEdgePair G)).length := by rfl

/-- Number of oriented edge pairs of `G` strictly preceding index `p`. -/
noncomputable def edgeRank (G : SimpleGraph.FinGraph) (p : ℕ) : ℕ :=
  ((List.range p).filter (isEdgePair G)).length

lemma edgeRank_def (G : SimpleGraph.FinGraph) (p : ℕ) :
    edgeRank G p = ((List.range p).filter (isEdgePair G)).length := by rfl

/-- The `e`-th oriented edge pair `p < G.1 * G.1` of `G : SimpleGraph.FinGraph` in lexicographic
order (or `G.1 * G.1` when `edgeCount G ≤ e`). -/
noncomputable def nthEdgePair (G : SimpleGraph.FinGraph) (e : ℕ) : ℕ :=
  firstTrueLocal (G.1 * G.1) (fun p ↦ isEdgePair G p && decide (edgeRank G p = e))

lemma nthEdgePair_def (G : SimpleGraph.FinGraph) (e : ℕ) :
    nthEdgePair G e =
      firstTrueLocal (G.1 * G.1) (fun p ↦ isEdgePair G p && decide (edgeRank G p = e)) := by
  rfl

private lemma isEdgePair_eq_true_iff (G : SimpleGraph.FinGraph) (p : ℕ) :
    isEdgePair G p = true ↔
      ∃ (hp : p < G.1 * G.1), p / G.1 < p % G.1 ∧
        G.2.Adj ⟨p / G.1, Nat.div_lt_of_lt_mul hp⟩
          ⟨p % G.1, Nat.mod_lt p (by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hp)⟩ := by
  rw [isEdgePair_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨fun ⟨hp, hlt, hbit⟩ ↦ ⟨hp, hlt, ?_⟩, fun ⟨hp, hlt, hadj⟩ ↦ ⟨hp, hlt, ?_⟩⟩
  · have hpos : 0 < G.1 := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hp
    have hu : p / G.1 < G.1 := Nat.div_lt_of_lt_mul hp
    have hv : p % G.1 < G.1 := Nat.mod_lt p hpos
    have hmul : (p / G.1) * G.1 + p % G.1 = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p G.1
    rw [← hmul] at hbit
    exact (encodeFinGraph_getD_eq_true_iff_tepeh G hu hv).mp hbit
  · have hpos : 0 < G.1 := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hp
    have hu : p / G.1 < G.1 := Nat.div_lt_of_lt_mul hp
    have hv : p % G.1 < G.1 := Nat.mod_lt p hpos
    have hmul : (p / G.1) * G.1 + p % G.1 = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p G.1
    rw [← hmul]
    exact (encodeFinGraph_getD_eq_true_iff_tepeh G hu hv).mpr hadj

private lemma isEdgePair_mul_add_eq_true_iff (G : SimpleGraph.FinGraph) (u v : Fin G.1) :
    isEdgePair G (u.1 * G.1 + v.1) = true ↔ u.1 < v.1 ∧ G.2.Adj u v := by
  have hp : u.1 * G.1 + v.1 < G.1 * G.1 := by nlinarith [u.2, v.2]
  have hpos : 0 < G.1 := Nat.zero_lt_of_lt u.2
  have hdiv : (u.1 * G.1 + v.1) / G.1 = u.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, add_zero]
  have hmod : (u.1 * G.1 + v.1) % G.1 = v.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
  rw [isEdgePair_eq_true_iff]
  refine ⟨fun ⟨_, hlt, hadj⟩ ↦ ?_, fun ⟨hlt, hadj⟩ ↦ ⟨hp, ?_, ?_⟩⟩
  · rw [hdiv, hmod] at hlt
    refine ⟨hlt, ?_⟩
    convert hadj using 1 <;> ext <;> simp [hdiv, hmod]
  · rwa [hdiv, hmod]
  · convert hadj using 1 <;> ext <;> simp [hdiv, hmod]

private lemma edgeRank_succ (G : SimpleGraph.FinGraph) (p : ℕ) :
    edgeRank G (p + 1) = edgeRank G p + if isEdgePair G p then 1 else 0 := by
  simp only [edgeRank_def, List.range_succ, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  split_ifs <;> simp

private lemma edgeRank_mono (G : SimpleGraph.FinGraph) : Monotone (edgeRank G) :=
  monotone_nat_of_le_succ fun p ↦ by rw [edgeRank_succ]; omega

private lemma edgeRank_strictMono_of_isEdgePair {G : SimpleGraph.FinGraph} {p₁ p₂ : ℕ}
    (hp₁ : isEdgePair G p₁ = true) (hlt : p₁ < p₂) : edgeRank G p₁ < edgeRank G p₂ := by
  have h1 : edgeRank G p₁ + 1 = edgeRank G (p₁ + 1) := by simp [edgeRank_succ, hp₁]
  have h2 : edgeRank G (p₁ + 1) ≤ edgeRank G p₂ := edgeRank_mono G hlt
  omega

private lemma edgeRank_inj_of_isEdgePair {G : SimpleGraph.FinGraph} {p₁ p₂ : ℕ}
    (hp₁ : isEdgePair G p₁ = true) (hp₂ : isEdgePair G p₂ = true)
    (heq : edgeRank G p₁ = edgeRank G p₂) : p₁ = p₂ := by
  rcases lt_trichotomy p₁ p₂ with h | rfl | h
  · exact absurd heq (edgeRank_strictMono_of_isEdgePair hp₁ h).ne
  · rfl
  · exact absurd heq.symm (edgeRank_strictMono_of_isEdgePair hp₂ h).ne

private lemma edgeRank_lt_edgeCount {G : SimpleGraph.FinGraph} {p : ℕ} (hp : p < G.1 * G.1)
    (he : isEdgePair G p = true) : edgeRank G p < edgeCount G := by
  have h1 : edgeRank G p + 1 = edgeRank G (p + 1) := by simp [edgeRank_succ, he]
  have h2 : edgeRank G (p + 1) ≤ edgeRank G (G.1 * G.1) := edgeRank_mono G hp
  rw [edgeCount_def, ← edgeRank_def]
  omega

private lemma exists_edgePair_of_lt_edgeRank (G : SimpleGraph.FinGraph) :
    ∀ (M e : ℕ), e < edgeRank G M → ∃ p < M, isEdgePair G p = true ∧ edgeRank G p = e
  | 0, _, h => by simp [edgeRank_def] at h
  | M + 1, e, h => by
    rw [edgeRank_succ] at h
    by_cases hlt : e < edgeRank G M
    · obtain ⟨p, hp, he1, he2⟩ := exists_edgePair_of_lt_edgeRank G M e hlt
      exact ⟨p, by omega, he1, he2⟩
    · split_ifs at h with hpM
      · exact ⟨M, Nat.lt_succ_self M, hpM, by omega⟩
      · omega

lemma nthEdgePair_spec {G : SimpleGraph.FinGraph} {e : ℕ} (he : e < edgeCount G) :
    nthEdgePair G e < G.1 * G.1 ∧ isEdgePair G (nthEdgePair G e) = true ∧
      edgeRank G (nthEdgePair G e) = e := by
  have hex : ∃ p < G.1 * G.1, (isEdgePair G p && decide (edgeRank G p = e)) = true := by
    obtain ⟨p, hp, h1, h2⟩ := exists_edgePair_of_lt_edgeRank G (G.1 * G.1) e
      (by rwa [edgeRank_def, ← edgeCount_def])
    exact ⟨p, hp, by simp [h1, h2]⟩
  obtain ⟨hlt, hspec, _⟩ := firstTrueLocal_spec_of_exists hex
  rw [← nthEdgePair_def] at hlt hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
  exact ⟨hlt, hspec.1, hspec.2⟩

private lemma nthEdgePair_edgeRank {G : SimpleGraph.FinGraph} {p : ℕ} (hp : p < G.1 * G.1)
    (he : isEdgePair G p = true) : nthEdgePair G (edgeRank G p) = p := by
  obtain ⟨_, he', hr'⟩ := nthEdgePair_spec (edgeRank_lt_edgeCount hp he)
  exact edgeRank_inj_of_isEdgePair he' he hr'

/-- First endpoint (`u < G.1`) of oriented edge `e < edgeCount G`. -/
noncomputable def edgeFst (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) : Fin G.1 :=
  ⟨nthEdgePair G e.1 / G.1, Nat.div_lt_of_lt_mul (nthEdgePair_spec e.2).1⟩

/-- Second endpoint (`v < G.1`, with `u < v`) of oriented edge `e < edgeCount G`. -/
noncomputable def edgeSnd (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) : Fin G.1 :=
  ⟨nthEdgePair G e.1 % G.1, by
    have hp := (nthEdgePair_spec e.2).1
    exact Nat.mod_lt _ (by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hp)⟩

lemma edgeFst_lt_edgeSnd (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) :
    (edgeFst G e).1 < (edgeSnd G e).1 :=
  ((isEdgePair_eq_true_iff G (nthEdgePair G e.1)).mp (nthEdgePair_spec e.2).2.1).2.1

lemma edgeFst_adj_edgeSnd (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G)) :
    G.2.Adj (edgeFst G e) (edgeSnd G e) :=
  ((isEdgePair_eq_true_iff G (nthEdgePair G e.1)).mp (nthEdgePair_spec e.2).2.1).2.2

lemma exists_edge_of_adj {G : SimpleGraph.FinGraph} {u v : Fin G.1} (hadj : G.2.Adj u v) :
    ∃ e : Fin (edgeCount G),
      (u = edgeFst G e ∧ v = edgeSnd G e) ∨ (u = edgeSnd G e ∧ v = edgeFst G e) := by
  have hne : u.1 ≠ v.1 := fun h ↦ G.2.ne_of_adj hadj (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let p := u.1 * G.1 + v.1
    have hp : p < G.1 * G.1 := by
      have hu : u.1 + 1 ≤ G.1 := u.2
      have hv : v.1 < G.1 := v.2
      calc
        u.1 * G.1 + v.1 < u.1 * G.1 + G.1 := Nat.add_lt_add_left hv _
        _ = (u.1 + 1) * G.1 := by ring
        _ ≤ G.1 * G.1 := Nat.mul_le_mul_right G.1 hu
    have he : isEdgePair G p = true := (isEdgePair_mul_add_eq_true_iff G u v).mpr ⟨hlt, hadj⟩
    let e : Fin (edgeCount G) := ⟨edgeRank G p, edgeRank_lt_edgeCount hp he⟩
    have hnth : nthEdgePair G e.1 = p := nthEdgePair_edgeRank hp he
    have hpos : 0 < G.1 := Nat.zero_lt_of_lt u.2
    refine ⟨e, Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
    · dsimp only [edgeFst]; rw [hnth]; dsimp only [p]
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, add_zero]
    · dsimp only [edgeSnd]; rw [hnth]; dsimp only [p]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
  · let p := v.1 * G.1 + u.1
    have hp : p < G.1 * G.1 := by
      have hu : u.1 < G.1 := u.2
      have hv : v.1 + 1 ≤ G.1 := v.2
      calc
        v.1 * G.1 + u.1 < v.1 * G.1 + G.1 := Nat.add_lt_add_left hu _
        _ = (v.1 + 1) * G.1 := by ring
        _ ≤ G.1 * G.1 := Nat.mul_le_mul_right G.1 hv
    have he : isEdgePair G p = true := (isEdgePair_mul_add_eq_true_iff G v u).mpr ⟨hgt, hadj.symm⟩
    let e : Fin (edgeCount G) := ⟨edgeRank G p, edgeRank_lt_edgeCount hp he⟩
    have hnth : nthEdgePair G e.1 = p := nthEdgePair_edgeRank hp he
    have hpos : 0 < G.1 := Nat.zero_lt_of_lt u.2
    refine ⟨e, Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
    · dsimp only [edgeSnd]; rw [hnth]; dsimp only [p]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
    · dsimp only [edgeFst]; rw [hnth]; dsimp only [p]
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt u.2, add_zero]

/-- Clique slot predicate in Tepeh's gadget `S`: slot `0` (`c`) together with slots `3 .. k + 1`
(`d_1 .. d_{k-1}`). -/
def isCliqueSlot (k s : ℕ) : Bool :=
  decide (s = 0) || (decide (3 ≤ s) && decide (s < k + 2))

/-- Oriented adjacency inside Tepeh's gadget `S` on local slots `0 .. 3 * k + 1`. -/
def gadSlotDirAdj (k s₁ s₂ : ℕ) : Bool :=
  (decide (s₁ ≠ s₂) && isCliqueSlot k s₁ && isCliqueSlot k s₂) ||
  (decide (s₁ = 0) && decide (s₂ = 1)) ||
  (decide (s₁ = 1) && decide (s₂ = 2)) ||
  (decide (s₁ = 1) && decide (k + 2 ≤ s₂) && decide (s₂ < 2 * k + 2)) ||
  (decide (k + 2 ≤ s₁) && decide (s₁ < 2 * k + 2) && decide (s₂ = s₁ + k))

/-- Symmetric adjacency inside Tepeh's gadget `S` on local slots `0 .. 3 * k + 1`. -/
def gadSlotAdj (k s₁ s₂ : ℕ) : Bool :=
  gadSlotDirAdj k s₁ s₂ || gadSlotDirAdj k s₂ s₁

lemma isCliqueSlot_def (k s : ℕ) :
    isCliqueSlot k s = (decide (s = 0) || (decide (3 ≤ s) && decide (s < k + 2))) := by rfl

lemma gadSlotDirAdj_def (k s₁ s₂ : ℕ) :
    gadSlotDirAdj k s₁ s₂ =
      ((decide (s₁ ≠ s₂) && isCliqueSlot k s₁ && isCliqueSlot k s₂) ||
      (decide (s₁ = 0) && decide (s₂ = 1)) ||
      (decide (s₁ = 1) && decide (s₂ = 2)) ||
      (decide (s₁ = 1) && decide (k + 2 ≤ s₂) && decide (s₂ < 2 * k + 2)) ||
      (decide (k + 2 ≤ s₁) && decide (s₁ < 2 * k + 2) && decide (s₂ = s₁ + k))) := by rfl

lemma gadSlotAdj_def (k s₁ s₂ : ℕ) :
    gadSlotAdj k s₁ s₂ = (gadSlotDirAdj k s₁ s₂ || gadSlotDirAdj k s₂ s₁) := by rfl

lemma gadSlotAdj_symm (k s₁ s₂ : ℕ) : gadSlotAdj k s₁ s₂ = gadSlotAdj k s₂ s₁ := by
  rw [gadSlotAdj_def, gadSlotAdj_def, Bool.or_comm]

lemma gadSlotAdj_irrefl (k s : ℕ) : gadSlotAdj k s s = false := by
  simp only [gadSlotAdj_def, gadSlotDirAdj_def, Bool.or_self, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨Or.inl (Or.inl (fun h ↦ h rfl)), ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

/-- Oriented subdivision edge predicate between original vertex `u < G.1` and subdivision vertex
`c^e = G.1 + (3 * k + 2) * e` (`s = 0`). -/
noncomputable def tepehSubdivAdj (k : ℕ) (G : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  let n := G.1; let B := 3 * k + 2; let m := edgeCount G
  decide (u < n) && decide (n ≤ v) && decide (v < n + B * m) && decide ((v - n) % B = 0) &&
    (let p := nthEdgePair G ((v - n) / B)
     decide (u = p / n) || decide (u = p % n))

lemma tepehSubdivAdj_def (k : ℕ) (G : SimpleGraph.FinGraph) (u v : ℕ) :
    tepehSubdivAdj k G u v =
      (let n := G.1; let B := 3 * k + 2; let m := edgeCount G
       decide (u < n) && decide (n ≤ v) && decide (v < n + B * m) && decide ((v - n) % B = 0) &&
         (let p := nthEdgePair G ((v - n) / B)
          decide (u = p / n) || decide (u = p % n))) := by rfl

/-- Internal gadget adjacency predicate between gadget vertices of the same edge
`e < edgeCount G`. -/
noncomputable def tepehGadInternalAdj (k : ℕ) (G : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  let n := G.1; let B := 3 * k + 2; let m := edgeCount G
  decide (n ≤ u) && decide (u < n + B * m) && decide (n ≤ v) && decide (v < n + B * m) &&
    decide ((u - n) / B = (v - n) / B) && gadSlotAdj k ((u - n) % B) ((v - n) % B)

lemma tepehGadInternalAdj_def (k : ℕ) (G : SimpleGraph.FinGraph) (u v : ℕ) :
    tepehGadInternalAdj k G u v =
      (let n := G.1; let B := 3 * k + 2; let m := edgeCount G
       decide (n ≤ u) && decide (u < n + B * m) && decide (n ≤ v) && decide (v < n + B * m) &&
         decide ((u - n) / B = (v - n) / B) && gadSlotAdj k ((u - n) % B) ((v - n) % B)) := by rfl

/-- Full Boolean adjacency indicator for Tepeh's graph `tepehGraph k G`. -/
noncomputable def tepehAdjBool (k : ℕ) (G : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  tepehSubdivAdj k G u v || tepehSubdivAdj k G v u || tepehGadInternalAdj k G u v

lemma tepehAdjBool_def (k : ℕ) (G : SimpleGraph.FinGraph) (u v : ℕ) :
    tepehAdjBool k G u v =
      (tepehSubdivAdj k G u v || tepehSubdivAdj k G v u || tepehGadInternalAdj k G u v) := by rfl

lemma tepehAdjBool_symm (k : ℕ) (G : SimpleGraph.FinGraph) (u v : ℕ) :
    tepehAdjBool k G u v = tepehAdjBool k G v u := by
  have hint : tepehGadInternalAdj k G u v = tepehGadInternalAdj k G v u := by
    simp only [tepehGadInternalAdj_def, gadSlotAdj_symm k ((u - G.1) % (3 * k + 2))]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto
  simp only [tepehAdjBool_def, hint]
  ac_rfl

lemma tepehAdjBool_irrefl (k : ℕ) (G : SimpleGraph.FinGraph) (u : ℕ) :
    tepehAdjBool k G u u = false := by
  simp only [tepehAdjBool_def, tepehSubdivAdj_def, tepehGadInternalAdj_def, gadSlotAdj_irrefl,
    Bool.and_false, Bool.or_false, Bool.or_self, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Tepeh's edge-subdivision gadget graph `G'` constructed from `G : SimpleGraph.FinGraph` for
parameter `k : ℕ`: `G'` has `G.1 + (3 * k + 2) * edgeCount G` vertices consisting of the `G.1`
original vertices together with one `(3 * k + 2)`-vertex gadget `S^e` for each edge `e` of `G`
(local slots `0 = c^e`, `1 = b^e`, `2 = a^e`, `3 .. k + 1 = d^e_1 .. d^e_{k-1}`,
`k + 2 .. 2 * k + 1 = x^e_1 .. x^e_k`, `2 * k + 2 .. 3 * k + 1 = y^e_1 .. y^e_k`). -/
@[expose] noncomputable def tepehGraph (k : ℕ) (G : SimpleGraph.FinGraph) :
    SimpleGraph.FinGraph :=
  ⟨G.1 + (3 * k + 2) * edgeCount G,
    { Adj := fun u v ↦ tepehAdjBool k G u.1 v.1 = true
      symm := ⟨fun _ _ h ↦ by rwa [tepehAdjBool_symm] at h⟩
      loopless := ⟨fun u h ↦ Bool.noConfusion (h.symm.trans (tepehAdjBool_irrefl k G u.1))⟩ }⟩

lemma tepehGraph_def (k : ℕ) (G : SimpleGraph.FinGraph) :
    tepehGraph k G =
      ⟨G.1 + (3 * k + 2) * edgeCount G,
        { Adj := fun u v ↦ tepehAdjBool k G u.1 v.1 = true
          symm := ⟨fun _ _ h ↦ by rwa [tepehAdjBool_symm] at h⟩
          loopless :=
            ⟨fun u h ↦ Bool.noConfusion (h.symm.trans (tepehAdjBool_irrefl k G u.1))⟩ }⟩ :=
  rfl

@[simp, grind =]
lemma tepehGraph_numVertices (k : ℕ) (G : SimpleGraph.FinGraph) :
    (tepehGraph k G).1 = G.1 + (3 * k + 2) * edgeCount G := rfl

lemma tepehGraph_adj_iff (k : ℕ) (G : SimpleGraph.FinGraph)
    (u v : Fin (tepehGraph k G).1) :
    (tepehGraph k G).2.Adj u v ↔ tepehAdjBool k G u.1 v.1 = true := Iff.rfl

/-- Tepeh's polynomial-time Karp reduction mapping a Dominating Set instance `(G, ℓ)` to
`(tepehGraph k G, ℓ + (k + 2) * edgeCount G)`. -/
@[expose] noncomputable def tepehReduction (k : ℕ) (I : DominatingSetInstance) :
    DominatingSetInstance :=
  (tepehGraph k I.1, I.2 + (k + 2) * edgeCount I.1)

lemma tepehReduction_def (k : ℕ) (I : DominatingSetInstance) :
    tepehReduction k I = (tepehGraph k I.1, I.2 + (k + 2) * edgeCount I.1) := rfl

@[simp, grind =]
lemma tepehReduction_graph (k : ℕ) (I : DominatingSetInstance) :
    (tepehReduction k I).1 = tepehGraph k I.1 := rfl

@[simp, grind =]
lemma tepehReduction_numVertices (k : ℕ) (I : DominatingSetInstance) :
    (tepehReduction k I).1.1 = I.1.1 + (3 * k + 2) * edgeCount I.1 := rfl

@[simp, grind =]
lemma tepehReduction_target (k : ℕ) (I : DominatingSetInstance) :
    (tepehReduction k I).2 = I.2 + (k + 2) * edgeCount I.1 := rfl

/-- Original vertex embedding into `tepehGraph k G`. -/
noncomputable def origVert (k : ℕ) (G : SimpleGraph.FinGraph) (v : Fin G.1) :
    Fin (tepehGraph k G).1 :=
  ⟨v.1, by simp only [tepehGraph_numVertices]; omega⟩

@[simp, grind =]
lemma origVert_val (k : ℕ) (G : SimpleGraph.FinGraph) (v : Fin G.1) :
    (origVert k G v).1 = v.1 := by rfl

/-- Gadget vertex embedding `gadVert k G e s hs` into `tepehGraph k G`. -/
noncomputable def gadVert (k : ℕ) (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G))
    (s : ℕ) (hs : s < 3 * k + 2) : Fin (tepehGraph k G).1 :=
  ⟨G.1 + (3 * k + 2) * e.1 + s, by
    rw [tepehGraph_numVertices]
    have he : e.1 + 1 ≤ edgeCount G := e.2
    have hm : (3 * k + 2) * (e.1 + 1) ≤ (3 * k + 2) * edgeCount G := Nat.mul_le_mul_left _ he
    nlinarith⟩

@[simp, grind =]
lemma gadVert_val (k : ℕ) (G : SimpleGraph.FinGraph) (e : Fin (edgeCount G))
    (s : ℕ) (hs : s < 3 * k + 2) :
    (gadVert k G e s hs).1 = G.1 + (3 * k + 2) * e.1 + s := by rfl

lemma gadVert_inj {k : ℕ} {G : SimpleGraph.FinGraph}
    {e₁ e₂ : Fin (edgeCount G)} {s₁ s₂ : ℕ}
    {hs₁ : s₁ < 3 * k + 2} {hs₂ : s₂ < 3 * k + 2}
    (heq : gadVert k G e₁ s₁ hs₁ = gadVert k G e₂ s₂ hs₂) : e₁ = e₂ ∧ s₁ = s₂ := by
  have hval : (3 * k + 2) * e₁.1 + s₁ = (3 * k + 2) * e₂.1 + s₂ := by
    have hv := congrArg Fin.val heq
    rw [gadVert_val, gadVert_val] at hv
    omega
  have hB : 0 < 3 * k + 2 := by omega
  have hdiv : e₁.1 = e₂.1 := by
    have := congrArg (· / (3 * k + 2)) hval
    rw [Nat.mul_add_div hB, Nat.mul_add_div hB, Nat.div_eq_of_lt hs₁, Nat.div_eq_of_lt hs₂] at this
    simpa using this
  have hmod : s₁ = s₂ := by
    have := congrArg (· % (3 * k + 2)) hval
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at this
    exact this
  exact ⟨Fin.ext hdiv, hmod⟩

lemma origVert_ne_gadVert {k : ℕ} {G : SimpleGraph.FinGraph} (v : Fin G.1)
    (e : Fin (edgeCount G)) (s : ℕ) (hs : s < 3 * k + 2) :
    origVert k G v ≠ gadVert k G e s hs := by
  intro h
  have hv := congrArg Fin.val h
  rw [origVert_val, gadVert_val] at hv
  omega

lemma origVert_inj {k : ℕ} {G : SimpleGraph.FinGraph} :
    Function.Injective (origVert k G) := fun _ _ h ↦ Fin.ext (by
  have hv := congrArg Fin.val h
  rwa [origVert_val, origVert_val] at hv)

lemma tepeh_classify {k : ℕ} {G : SimpleGraph.FinGraph} (u : Fin (tepehGraph k G).1) :
    (∃ v : Fin G.1, u = origVert k G v) ∨
      (∃ (e : Fin (edgeCount G)) (s : ℕ) (hs : s < 3 * k + 2), u = gadVert k G e s hs) := by
  by_cases hu : u.1 < G.1
  · exact Or.inl ⟨⟨u.1, hu⟩, Fin.ext (by rw [origVert_val])⟩
  · right
    have hlt : u.1 < G.1 + (3 * k + 2) * edgeCount G := u.2
    have hB : 0 < 3 * k + 2 := by omega
    let q := (u.1 - G.1) / (3 * k + 2)
    let s := (u.1 - G.1) % (3 * k + 2)
    have hq : q < edgeCount G := by
      dsimp only [q]
      rw [Nat.div_lt_iff_lt_mul hB]
      have : u.1 - G.1 < (3 * k + 2) * edgeCount G := by omega
      linarith [Nat.mul_comm (edgeCount G) (3 * k + 2)]
    have hs : s < 3 * k + 2 := Nat.mod_lt _ hB
    refine ⟨⟨q, hq⟩, s, hs, Fin.ext ?_⟩
    rw [gadVert_val]
    have hdm : (3 * k + 2) * ((u.1 - G.1) / (3 * k + 2)) + (u.1 - G.1) % (3 * k + 2) =
        u.1 - G.1 :=
      Nat.div_add_mod (u.1 - G.1) (3 * k + 2)
    dsimp only [q, s] at hdm ⊢
    omega

private lemma tepehSubdivAdj_orig_orig {k : ℕ} {G : SimpleGraph.FinGraph} (u v : Fin G.1) :
    tepehSubdivAdj k G (origVert k G u).1 (origVert k G v).1 = false := by
  have hv : decide (G.1 ≤ v.1) = false := decide_eq_false (by omega)
  rw [origVert_val, origVert_val, tepehSubdivAdj_def]
  simp [hv]

private lemma tepehGadInternalAdj_orig_any {k : ℕ} {G : SimpleGraph.FinGraph} (u : Fin G.1)
    (w : ℕ) : tepehGadInternalAdj k G (origVert k G u).1 w = false := by
  have hu : decide (G.1 ≤ u.1) = false := decide_eq_false (by omega)
  rw [origVert_val, tepehGadInternalAdj_def]
  simp [hu]

private lemma tepehSubdivAdj_gad_any {k : ℕ} {G : SimpleGraph.FinGraph} (e : Fin (edgeCount G))
    (s : ℕ) (hs : s < 3 * k + 2) (w : ℕ) :
    tepehSubdivAdj k G (gadVert k G e s hs).1 w = false := by
  have hg : decide (G.1 + (3 * k + 2) * e.1 + s < G.1) = false := decide_eq_false (by omega)
  rw [gadVert_val, tepehSubdivAdj_def]
  simp [hg]

lemma tepeh_adj_orig_orig {k : ℕ} {G : SimpleGraph.FinGraph} (u v : Fin G.1) :
    ¬ (tepehGraph k G).2.Adj (origVert k G u) (origVert k G v) := by
  rw [tepehGraph_adj_iff, tepehAdjBool_def, tepehSubdivAdj_orig_orig, tepehSubdivAdj_orig_orig,
    tepehGadInternalAdj_orig_any]
  decide

lemma tepeh_adj_orig_gad_iff {k : ℕ} {G : SimpleGraph.FinGraph} (u : Fin G.1)
    (e : Fin (edgeCount G)) (s : ℕ) (hs : s < 3 * k + 2) :
    (tepehGraph k G).2.Adj (origVert k G u) (gadVert k G e s hs) ↔
      s = 0 ∧ (u = edgeFst G e ∨ u = edgeSnd G e) := by
  rw [tepehGraph_adj_iff, tepehAdjBool_def]
  simp only [tepehSubdivAdj_gad_any, Bool.or_false, tepehGadInternalAdj_orig_any]
  rw [tepehSubdivAdj_def]
  have hB : 0 < 3 * k + 2 := by omega
  have hdiff : (gadVert k G e s hs).1 - G.1 = (3 * k + 2) * e.1 + s := by
    rw [gadVert_val]; omega
  have hdiv : ((gadVert k G e s hs).1 - G.1) / (3 * k + 2) = e.1 := by
    rw [hdiff, Nat.mul_add_div hB, Nat.div_eq_of_lt hs, add_zero]
  have hmod : ((gadVert k G e s hs).1 - G.1) % (3 * k + 2) = s := by
    rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hlt_v : (gadVert k G e s hs).1 < G.1 + (3 * k + 2) * edgeCount G :=
    by simpa using (gadVert k G e s hs).2
  have hge_v : G.1 ≤ (gadVert k G e s hs).1 := by rw [gadVert_val]; omega
  simp only [origVert_val, u.2, decide_true, hge_v, hlt_v, Bool.true_and, hmod, hdiv,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  change s = 0 ∧ (u.1 = (edgeFst G e).1 ∨ u.1 = (edgeSnd G e).1) ↔ _
  simp only [Fin.ext_iff]

lemma tepeh_adj_gad_gad_iff {k : ℕ} {G : SimpleGraph.FinGraph}
    (e₁ e₂ : Fin (edgeCount G)) (s₁ s₂ : ℕ) (hs₁ : s₁ < 3 * k + 2) (hs₂ : s₂ < 3 * k + 2) :
    (tepehGraph k G).2.Adj (gadVert k G e₁ s₁ hs₁) (gadVert k G e₂ s₂ hs₂) ↔
      e₁ = e₂ ∧ gadSlotAdj k s₁ s₂ = true := by
  rw [tepehGraph_adj_iff, tepehAdjBool_def]
  simp only [tepehSubdivAdj_gad_any, Bool.or_false, Bool.false_or]
  rw [tepehGadInternalAdj_def]
  have hB : 0 < 3 * k + 2 := by omega
  have h1 : (gadVert k G e₁ s₁ hs₁).1 - G.1 = (3 * k + 2) * e₁.1 + s₁ := by
    rw [gadVert_val]; omega
  have h2 : (gadVert k G e₂ s₂ hs₂).1 - G.1 = (3 * k + 2) * e₂.1 + s₂ := by
    rw [gadVert_val]; omega
  have hd1 : ((gadVert k G e₁ s₁ hs₁).1 - G.1) / (3 * k + 2) = e₁.1 := by
    rw [h1, Nat.mul_add_div hB, Nat.div_eq_of_lt hs₁, add_zero]
  have hd2 : ((gadVert k G e₂ s₂ hs₂).1 - G.1) / (3 * k + 2) = e₂.1 := by
    rw [h2, Nat.mul_add_div hB, Nat.div_eq_of_lt hs₂, add_zero]
  have hm1 : ((gadVert k G e₁ s₁ hs₁).1 - G.1) % (3 * k + 2) = s₁ := by
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hs₁]
  have hm2 : ((gadVert k G e₂ s₂ hs₂).1 - G.1) % (3 * k + 2) = s₂ := by
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hs₂]
  have hge1 : G.1 ≤ (gadVert k G e₁ s₁ hs₁).1 := by rw [gadVert_val]; omega
  have hge2 : G.1 ≤ (gadVert k G e₂ s₂ hs₂).1 := by rw [gadVert_val]; omega
  have hlt1 : (gadVert k G e₁ s₁ hs₁).1 < G.1 + (3 * k + 2) * edgeCount G :=
    by simpa using (gadVert k G e₁ s₁ hs₁).2
  have hlt2 : (gadVert k G e₂ s₂ hs₂).1 < G.1 + (3 * k + 2) * edgeCount G :=
    by simpa using (gadVert k G e₂ s₂ hs₂).2
  simp only [hge1, hge2, hlt1, hlt2, decide_true, Bool.true_and, hd1, hd2, hm1, hm2,
    Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]

lemma gadSlotAdj_clique_iff {k s₁ s₂ : ℕ}
    (hs₁ : s₁ = 0 ∨ (3 ≤ s₁ ∧ s₁ < k + 2)) :
    gadSlotAdj k s₁ s₂ = true ↔
      (s₁ ≠ s₂ ∧ (s₂ = 0 ∨ (3 ≤ s₂ ∧ s₂ < k + 2))) ∨ (s₁ = 0 ∧ s₂ = 1) := by
  simp only [gadSlotAdj_def, gadSlotDirAdj_def, isCliqueSlot_def, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma gadSlotAdj_one_iff {k s : ℕ} :
    gadSlotAdj k 1 s = true ↔ s = 0 ∨ s = 2 ∨ (k + 2 ≤ s ∧ s < 2 * k + 2) := by
  simp only [gadSlotAdj_def, gadSlotDirAdj_def, isCliqueSlot_def, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with ((((h | h) | h) | h) | h) | ((((h | h) | h) | h) | h)
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr ⟨h.1.2, h.2⟩)
    · exfalso; omega
    · exfalso; omega
    · exact Or.inl h.1
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · rintro (rfl | rfl | h)
    · simp
    · simp
    · left; left; right; exact ⟨⟨by simp, h.1⟩, h.2⟩

lemma gadSlotAdj_two_iff {k s : ℕ} :
    gadSlotAdj k 2 s = true ↔ s = 1 := by
  simp only [gadSlotAdj_def, gadSlotDirAdj_def, isCliqueSlot_def, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with ((((h | h) | h) | h) | h) | ((((h | h) | h) | h) | h) <;> omega
  · rintro rfl; simp

lemma gadSlotAdj_x_iff {k t s : ℕ} (ht : t < k) :
    gadSlotAdj k (k + 2 + t) s = true ↔ s = 1 ∨ s = 2 * k + 2 + t := by
  simp only [gadSlotAdj_def, gadSlotDirAdj_def, isCliqueSlot_def, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma gadSlotAdj_y_iff {k t s : ℕ} (ht : t < k) :
    gadSlotAdj k (2 * k + 2 + t) s = true ↔ s = k + 2 + t := by
  simp only [gadSlotAdj_def, gadSlotDirAdj_def, isCliqueSlot_def, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

end Papers.arxiv_2606_22428
