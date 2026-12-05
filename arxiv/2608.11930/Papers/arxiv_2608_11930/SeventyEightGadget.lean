module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Nonisomorphic Graphs Can
   Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards", arXiv:2608.11930,
   https://arxiv.org/abs/2608.11930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.VertexDeck
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Tactic.FinCases

/-!
# The 4-Port Selector Gadget and Blowup Rigidity (`arXiv:2608.11930`)

Self-contained formalization of the Bowler–Brown–Fenner benchmark `Q(n)`, the 4-port 12-vertex
parity selector, its alternating-group symmetry
characterization, and the 4-port blowup isomorphism criterion,
supporting the 78-vertex pair in `Papers.arxiv_2608_11930.SeventyEight`.

## Main declarations

* `Papers.arxiv_2608_11930.bbfQ`, `Papers.arxiv_2608_11930.bbfQ_78`: the BBF benchmark
  `Q(n) = 2 * ⌊(n - 1) / 3⌋` and `Q(78) = 50`.
* `Papers.arxiv_2608_11930.Pair4`, `Papers.arxiv_2608_11930.selEdges`,
  `Papers.arxiv_2608_11930.seedP4`, `Papers.arxiv_2608_11930.sel4OrbitP4`,
  `Papers.arxiv_2608_11930.range_selEdges_eq_orbitP4`: the six pair-vertex neighborhoods of the
  4-port selector and their bijection with the `Even(4)`-orbit of `P_4`.
* `Papers.arxiv_2608_11930.Sel4Vertex`, `Papers.arxiv_2608_11930.sel4Graph`,
  `Papers.arxiv_2608_11930.sel4_portPerm_iff`: the explicit 16-vertex selector graph (4 ports and
  12 nonport vertices) and characterization of port permutations extending to automorphisms as
  precisely the even permutations.
* `Papers.arxiv_2608_11930.Blowup4Vertex`, `Papers.arxiv_2608_11930.blowup4Graph`,
  `Papers.arxiv_2608_11930.blowup4_iso_iff`: false-twin port blowups and isomorphism criterion.

## Source correspondence

Corresponds to `Common_Card_Overlap_Fixed_r_v4.tex`:
* Section 1: `bbfQ`, `bbfQ_def`, `bbfQ_78`.
* Section 2: `Pair4`, `selEdges`, `seedP4`,
  `sel4OrbitP4`, `range_selEdges_eq_orbitP4`, `Sel4Vertex`, `sel4Graph`.
* `\label{lem:A4}`: `sel4_portPerm_iff`.
* `\label{sec:78}` (4-port blowups): `Blowup4Vertex`, `blowup4Graph`, `blowup4IsoOfPerm`,
  `blowup4_iso_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11930

/-! ### Section 1: The Bowler–Brown–Fenner Benchmark -/

/-- The Bowler–Brown–Fenner benchmark `Q(n) = 2 * ⌊(n - 1) / 3⌋`. -/
def bbfQ (n : ℕ) : ℕ := 2 * ((n - 1) / 3)

/-- Definitional unfolding lemma for `bbfQ`. -/
theorem bbfQ_def (n : ℕ) : bbfQ n = 2 * ((n - 1) / 3) := rfl

/-- At `n = 78`, the BBF benchmark evaluates to `50`. -/
theorem bbfQ_78 : bbfQ 78 = 50 := by decide

/-! ### Section 2: Pair Vertices, Path Orbit, and the 4-Port Selector -/

/-- The 6 unordered pairs of distinct vertices on `Fin 4`. -/
abbrev Pair4 : Type := {q : Sym2 (Fin 4) // ¬ q.IsDiag}

/-- There are `6` unordered pairs of distinct vertices on `Fin 4`. -/
theorem card_pair4 : Fintype.card Pair4 = 6 := by decide

/-- Action of a permutation `τ : Equiv.Perm (Fin 4)` on unordered pairs `Pair4`. -/
def pairMap (τ : Equiv.Perm (Fin 4)) (q : Pair4) : Pair4 :=
  ⟨q.1.map τ, fun h ↦ q.2 ((Sym2.isDiag_map τ.injective).mp h)⟩

@[simp]
theorem pairMap_coe (τ : Equiv.Perm (Fin 4)) (q : Pair4) : (pairMap τ q).1 = q.1.map τ := rfl

@[simp]
theorem pairMap_one (q : Pair4) : pairMap 1 q = q := by
  ext1
  change q.1.map id = q.1
  simp

@[simp]
theorem pairMap_mul (τ₁ τ₂ : Equiv.Perm (Fin 4)) (q : Pair4) :
    pairMap (τ₁ * τ₂) q = pairMap τ₁ (pairMap τ₂ q) := by
  ext1
  change q.1.map (τ₁ ∘ τ₂) = (q.1.map τ₂).map τ₁
  rw [Sym2.map_comp, Function.comp_apply]

/-- Permutation of `Pair4` induced by `τ : Equiv.Perm (Fin 4)`. -/
def pairEquiv (τ : Equiv.Perm (Fin 4)) : Equiv.Perm Pair4 where
  toFun := pairMap τ
  invFun := pairMap τ⁻¹
  left_inv q := by simp [← pairMap_mul]
  right_inv q := by simp [← pairMap_mul]

@[simp]
theorem pairEquiv_apply (τ : Equiv.Perm (Fin 4)) (q : Pair4) :
    pairEquiv τ q = pairMap τ q := rfl

/-- The six pair-vertex neighborhoods of the green selector vertices `1..6` (indexed by `Fin 6`,
corresponding to ports `1..4` via `0..3`). -/
def selEdges : Fin 6 → Finset (Sym2 (Fin 4))
  | 0 => {s(0, 1), s(0, 2), s(1, 3)}
  | 1 => {s(0, 1), s(0, 3), s(2, 3)}
  | 2 => {s(0, 1), s(1, 2), s(2, 3)}
  | 3 => {s(0, 2), s(0, 3), s(1, 2)}
  | 4 => {s(0, 2), s(1, 3), s(2, 3)}
  | 5 => {s(0, 3), s(1, 2), s(1, 3)}

/-- The complementary odd-orbit path edge sets obtained from `selEdges` by applying `(0 1)`. -/
def oddSelEdges (s : Fin 6) : Finset (Sym2 (Fin 4)) :=
  (selEdges s).image (Sym2.map (Equiv.swap (0 : Fin 4) 1))

/-- The seed path graph `P_4` on `Fin 4` with edges `0-1-2-3`. -/
def seedP4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet ({s(0, 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4)))

/-- Decidable boolean adjacency relation for the seed path graph `P_4`. -/
def seedP4Rel (x y : Fin 4) : Bool :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

/-- Decidable characterization of adjacency in `seedP4`. -/
theorem seedP4_adj_iff (x y : Fin 4) : seedP4.Adj x y ↔ seedP4Rel x y = true := by
  simp only [seedP4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- Decidable adjacency instance for `seedP4`. -/
instance : DecidableRel seedP4.Adj := fun x y ↦ decidable_of_iff' _ (seedP4_adj_iff x y)

/-- The `Even(4)`-orbit of `seedP4` represented as edge sets of labeled paths on `Fin 4`. -/
def sel4OrbitP4 : Set (Finset (Sym2 (Fin 4))) :=
  {E | ∃ σ : Equiv.Perm (Fin 4),
    Equiv.Perm.sign σ = 1 ∧ E = seedP4.edgeFinset.image (Sym2.map σ)}

@[simp]
theorem selEdges_two_eq_seedP4_edgeFinset : selEdges 2 = seedP4.edgeFinset := by
  ext e
  simp only [selEdges, SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
  induction e using Sym2.ind with
  | _ x y =>
    change _ ↔ seedP4.Adj x y
    rw [seedP4_adj_iff]
    fin_cases x <;> fin_cases y <;> decide

/-- The six pair-vertex neighborhoods `selEdges` are pairwise distinct. -/
theorem selEdges_injective : Function.Injective selEdges := by decide

/-- No even-orbit edge set `selEdges s₁` coincides with an odd-orbit edge set `oddSelEdges s₂`.
-/
theorem selEdges_ne_oddSelEdges (s₁ s₂ : Fin 6) : selEdges s₁ ≠ oddSelEdges s₂ := by
  revert s₁ s₂; decide

private lemma image_swap_selEdges (a b : Fin 4) (hab : a ≠ b) (s : Fin 6) :
    ∃ s' : Fin 6, (selEdges s).image (Sym2.map (Equiv.swap a b)) = oddSelEdges s' := by
  revert a b hab s; decide

private lemma image_swap_oddSelEdges (a b : Fin 4) (hab : a ≠ b) (s : Fin 6) :
    ∃ s' : Fin 6, (oddSelEdges s).image (Sym2.map (Equiv.swap a b)) = selEdges s' := by
  revert a b hab s; decide

private lemma image_perm_selEdges_trichotomy (σ : Equiv.Perm (Fin 4)) :
    (Equiv.Perm.sign σ = 1 → ∀ s : Fin 6,
      ∃ s' : Fin 6, (selEdges s).image (Sym2.map σ) = selEdges s') ∧
    (Equiv.Perm.sign σ = -1 → ∀ s : Fin 6,
      ∃ s' : Fin 6, (selEdges s).image (Sym2.map σ) = oddSelEdges s') := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨fun _ s ↦ ⟨s, by simp⟩, fun h ↦ by simp at h⟩
  | swap_mul f x y hxy ih =>
    have hsign_mul : Equiv.Perm.sign (Equiv.swap x y * f) = -Equiv.Perm.sign f := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, neg_one_mul]
    have himg_comp : ∀ s : Fin 6, (selEdges s).image (Sym2.map (Equiv.swap x y * f)) =
        ((selEdges s).image (Sym2.map f)).image (Sym2.map (Equiv.swap x y)) := fun s ↦ by
      rw [Finset.image_image]
      refine Finset.image_congr fun e _ ↦ ?_
      change e.map (Equiv.swap x y ∘ f) = (e.map f).map (Equiv.swap x y)
      rw [Sym2.map_comp, Function.comp_apply]
    constructor
    · intro h1 s
      have hf : Equiv.Perm.sign f = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign f) with hf1 | hf1
        · rw [hf1, h1] at hsign_mul; cases hsign_mul
        · exact hf1
      obtain ⟨s₁, hs₁⟩ := ih.2 hf s
      rw [himg_comp s, hs₁]
      exact image_swap_oddSelEdges x y hxy s₁
    · intro hm1 s
      have hf : Equiv.Perm.sign f = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign f) with hf1 | hf1
        · exact hf1
        · rw [hf1, hm1] at hsign_mul; cases hsign_mul
      obtain ⟨s₁, hs₁⟩ := ih.1 hf s
      rw [himg_comp s, hs₁]
      exact image_swap_selEdges x y hxy s₁

/-- An even permutation of `Fin 4` maps every selector neighborhood `selEdges s` to another
selector neighborhood `selEdges s'`. -/
theorem image_perm_selEdges_of_sign_one {σ : Equiv.Perm (Fin 4)} (hσ : Equiv.Perm.sign σ = 1)
    (s : Fin 6) : ∃ s' : Fin 6, (selEdges s).image (Sym2.map σ) = selEdges s' :=
  (image_perm_selEdges_trichotomy σ).1 hσ s

/-- An odd permutation of `Fin 4` maps every selector neighborhood `selEdges s` into the odd
orbit `oddSelEdges`. -/
theorem image_perm_selEdges_of_sign_neg_one {σ : Equiv.Perm (Fin 4)} (hσ : Equiv.Perm.sign σ = -1)
    (s : Fin 6) : ∃ s' : Fin 6, (selEdges s).image (Sym2.map σ) = oddSelEdges s' :=
  (image_perm_selEdges_trichotomy σ).2 hσ s

private def evenWitnessPerm : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 1 * Equiv.swap 0 2
  | 1 => Equiv.swap 1 3 * Equiv.swap 0 2
  | 2 => 1
  | 3 => Equiv.swap 0 2 * Equiv.swap 0 1
  | 4 => Equiv.swap 1 2 * Equiv.swap 2 3
  | 5 => Equiv.swap 2 3 * Equiv.swap 1 2

private lemma sign_evenWitnessPerm (s : Fin 6) : Equiv.Perm.sign (evenWitnessPerm s) = 1 := by
  fin_cases s <;> decide

private lemma image_evenWitnessPerm (s : Fin 6) :
    (selEdges 2).image (Sym2.map (evenWitnessPerm s)) = selEdges s := by
  fin_cases s <;> decide

/-- The range of `selEdges` coincides bijectively with the `Even(4)`-orbit of `P_4`. -/
theorem range_selEdges_eq_orbitP4 : Set.range selEdges = sel4OrbitP4 := by
  ext E
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨evenWitnessPerm s, sign_evenWitnessPerm s, ?_⟩
    rw [← selEdges_two_eq_seedP4_edgeFinset, (image_evenWitnessPerm s).symm]
  · rintro ⟨σ, hσ, rfl⟩
    rw [← selEdges_two_eq_seedP4_edgeFinset]
    obtain ⟨s', hs'⟩ := image_perm_selEdges_of_sign_one hσ 2
    exact ⟨s', hs'.symm⟩

/-- The 16 vertices of the 4-port parity selector: 4 ports, 6 pair vertices, and 6 selector
vertices. -/
inductive Sel4Vertex : Type
  | port (i : Fin 4)
  | pair (q : Pair4)
  | sel (s : Fin 6)
  deriving DecidableEq

/-- Equivalence between `Sel4Vertex` and `Fin 4 ⊕ Pair4 ⊕ Fin 6`. -/
def sel4VertexEquivSum : Sel4Vertex ≃ Fin 4 ⊕ Pair4 ⊕ Fin 6 where
  toFun
    | .port i => Sum.inl i
    | .pair q => Sum.inr (Sum.inl q)
    | .sel s => Sum.inr (Sum.inr s)
  invFun
    | Sum.inl i => .port i
    | Sum.inr (Sum.inl q) => .pair q
    | Sum.inr (Sum.inr s) => .sel s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | q | s <;> rfl

/-- Fintype instance for `Sel4Vertex` via `sel4VertexEquivSum`. -/
instance : Fintype Sel4Vertex := Fintype.ofEquiv _ sel4VertexEquivSum.symm

/-- Nonempty instance for `Sel4Vertex`. -/
instance : Nonempty Sel4Vertex := ⟨.sel 0⟩

/-- The 4-port selector has `16` vertices (`4` ports and `12` nonport vertices). -/
theorem card_sel4Vertex : Fintype.card Sel4Vertex = 16 := by
  rw [Fintype.card_congr sel4VertexEquivSum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, card_pair4, Fintype.card_fin]

/-- Adjacency relation for `sel4Graph`. -/
def sel4Adj : Sel4Vertex → Sel4Vertex → Prop
  | .port i, .pair q => i ∈ q.1
  | .pair q, .port i => i ∈ q.1
  | .sel s, .pair q => q.1 ∈ selEdges s
  | .pair q, .sel s => q.1 ∈ selEdges s
  | .sel s₁, .sel s₂ => s₁ ≠ s₂
  | _, _ => False

/-- Decidable relation instance for `sel4Adj`. -/
instance : DecidableRel sel4Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [sel4Adj] <;> infer_instance

/-- The explicit 4-port, 12-nonport-vertex selector graph. -/
def sel4Graph : SimpleGraph Sel4Vertex where
  Adj := sel4Adj
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [sel4Adj] at h ⊢
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp only [sel4Adj] at h; exact h rfl⟩

/-- Decidable adjacency instance for `sel4Graph`. -/
instance : DecidableRel sel4Graph.Adj := fun u v ↦ inferInstanceAs (Decidable (sel4Adj u v))

@[simp]
theorem sel4Graph_adj_port_pair (i : Fin 4) (q : Pair4) :
    sel4Graph.Adj (.port i) (.pair q) ↔ i ∈ q.1 := Iff.rfl

@[simp]
theorem sel4Graph_adj_sel_pair (s : Fin 6) (q : Pair4) :
    sel4Graph.Adj (.sel s) (.pair q) ↔ q.1 ∈ selEdges s := Iff.rfl

@[simp]
theorem sel4Graph_adj_sel_sel (s₁ s₂ : Fin 6) :
    sel4Graph.Adj (.sel s₁) (.sel s₂) ↔ s₁ ≠ s₂ := Iff.rfl

private lemma disjoint_univ_image_of_disjoint {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] (f1 : α → γ) (f2 : β → γ) (hdisj : ∀ a b, f1 a ≠ f2 b) :
    Disjoint (Finset.univ.image f1) (Finset.univ.image f2) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_image.mp hv1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hv2 with ⟨b, _, h⟩
  exact hdisj a b h.symm

private lemma ncard_neighborSet_sel4_port (i : Fin 4) :
    (sel4Graph.neighborSet (.port i)).ncard = 3 := by
  rw [SimpleGraph.ncard_neighborSet]
  let f : {q : Pair4 // i ∈ q.1} → Sel4Vertex := fun q ↦ .pair q.1
  have hf : Function.Injective f := fun q₁ q₂ h ↦ Subtype.ext (Sel4Vertex.pair.inj h)
  have himg : sel4Graph.neighborFinset (.port i) = Finset.univ.image f := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and, f]
    cases v with
    | port _ => simp [sel4Graph, sel4Adj]
    | pair q =>
      simp only [sel4Graph_adj_port_pair, Sel4Vertex.pair.injEq]
      exact ⟨fun h ↦ ⟨⟨q, h⟩, rfl⟩, fun ⟨q', hq'⟩ ↦ hq' ▸ q'.2⟩
    | sel _ => simp [sel4Graph, sel4Adj]
  change (sel4Graph.neighborFinset (.port i)).card = 3
  rw [himg, Finset.card_image_of_injective _ hf, Finset.card_univ]
  fin_cases i <;> decide

private lemma ncard_neighborSet_sel4_sel (s : Fin 6) :
    (sel4Graph.neighborSet (.sel s)).ncard = 8 := by
  rw [SimpleGraph.ncard_neighborSet]
  let f1 : {q : Pair4 // q.1 ∈ selEdges s} → Sel4Vertex := fun q ↦ .pair q.1
  let f2 : {s' : Fin 6 // s ≠ s'} → Sel4Vertex := fun s' ↦ .sel s'.1
  have hf1 : Function.Injective f1 := fun q₁ q₂ h ↦ Subtype.ext (Sel4Vertex.pair.inj h)
  have hf2 : Function.Injective f2 := fun s₁ s₂ h ↦ Subtype.ext (Sel4Vertex.sel.inj h)
  have hdisj := disjoint_univ_image_of_disjoint f1 f2 (fun _ _ h ↦ by cases h)
  have himg : sel4Graph.neighborFinset (.sel s) =
      Finset.univ.image f1 ∪ Finset.univ.image f2 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, f1, f2]
    cases v with
    | port _ => simp [sel4Graph, sel4Adj]
    | pair q =>
      simp only [sel4Graph_adj_sel_pair, Sel4Vertex.pair.injEq]
      refine ⟨fun h ↦ Or.inl ⟨⟨q, h⟩, rfl⟩, ?_⟩
      rintro (⟨q', h⟩ | ⟨_, h⟩)
      · exact h ▸ q'.2
      · cases h
    | sel s' =>
      simp only [sel4Graph_adj_sel_sel, Sel4Vertex.sel.injEq]
      refine ⟨fun h ↦ Or.inr ⟨⟨s', h⟩, rfl⟩, ?_⟩
      rintro (⟨_, h⟩ | ⟨s'', h⟩)
      · cases h
      · exact h ▸ s''.2
  change (sel4Graph.neighborFinset (.sel s)).card = 8
  rw [himg, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1,
    Finset.card_image_of_injective _ hf2, Finset.card_univ, Finset.card_univ]
  fin_cases s <;> decide

private lemma ncard_neighborSet_sel4_pair (q : Pair4) :
    (sel4Graph.neighborSet (.pair q)).ncard = 5 := by
  rw [SimpleGraph.ncard_neighborSet]
  let f1 : {i : Fin 4 // i ∈ q.1} → Sel4Vertex := fun i ↦ .port i.1
  let f2 : {s : Fin 6 // q.1 ∈ selEdges s} → Sel4Vertex := fun s ↦ .sel s.1
  have hf1 : Function.Injective f1 := fun i₁ i₂ h ↦ Subtype.ext (Sel4Vertex.port.inj h)
  have hf2 : Function.Injective f2 := fun s₁ s₂ h ↦ Subtype.ext (Sel4Vertex.sel.inj h)
  have hdisj := disjoint_univ_image_of_disjoint f1 f2 (fun _ _ h ↦ by cases h)
  have himg : sel4Graph.neighborFinset (.pair q) =
      Finset.univ.image f1 ∪ Finset.univ.image f2 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, f1, f2]
    cases v with
    | port i =>
      change sel4Adj (.pair q) (.port i) ↔ _
      simp only [sel4Adj, Sel4Vertex.port.injEq]
      refine ⟨fun h ↦ Or.inl ⟨⟨i, h⟩, rfl⟩, ?_⟩
      rintro (⟨i', h⟩ | ⟨_, h⟩)
      · exact h ▸ i'.2
      · cases h
    | pair _ => simp [sel4Graph, sel4Adj]
    | sel s =>
      change sel4Adj (.pair q) (.sel s) ↔ _
      simp only [sel4Adj, Sel4Vertex.sel.injEq]
      refine ⟨fun h ↦ Or.inr ⟨⟨s, h⟩, rfl⟩, ?_⟩
      rintro (⟨_, h⟩ | ⟨s', h⟩)
      · cases h
      · exact h ▸ s'.2
  change (sel4Graph.neighborFinset (.pair q)).card = 5
  rw [himg, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1,
    Finset.card_image_of_injective _ hf2, Finset.card_univ, Finset.card_univ]
  revert q; decide

/-- Every port vertex in `sel4Graph` has degree `3`. -/
theorem sel4_degree_port (i : Fin 4) : sel4Graph.degree (.port i) = 3 := by
  rw [← sel4Graph.ncard_neighborSet, ncard_neighborSet_sel4_port]

/-- Every pair vertex in `sel4Graph` has degree `5`. -/
theorem sel4_degree_pair (q : Pair4) : sel4Graph.degree (.pair q) = 5 := by
  rw [← sel4Graph.ncard_neighborSet, ncard_neighborSet_sel4_pair]

/-- Every selector vertex in `sel4Graph` has degree `8`. -/
theorem sel4_degree_sel (s : Fin 6) : sel4Graph.degree (.sel s) = 8 := by
  rw [← sel4Graph.ncard_neighborSet, ncard_neighborSet_sel4_sel]

/-- The 4-port selector graph `sel4Graph` is connected. -/
theorem sel4Graph_connected : sel4Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Sel4Vertex, sel4Graph.Reachable x (.sel 0) := by
    intro x
    cases x with
    | port i =>
      have hq : ∃ q : Pair4, i ∈ q.1 := by fin_cases i <;> decide
      rcases hq with ⟨q, hqi⟩
      have hq_sel : ∀ p : Pair4, ∃ s : Fin 6, p.1 ∈ selEdges s := by intro p; revert p; decide
      rcases hq_sel q with ⟨s, hsq⟩
      have h1 : sel4Graph.Reachable (.port i) (.pair q) :=
        SimpleGraph.Adj.reachable ((sel4Graph_adj_port_pair i q).mpr hqi)
      have h2 : sel4Graph.Reachable (.pair q) (.sel s) :=
        SimpleGraph.Adj.reachable ((sel4Graph_adj_sel_pair s q).mpr hsq).symm
      have h3 : sel4Graph.Reachable (.sel s) (.sel 0) := by
        by_cases hs0 : s = 0
        · subst hs0; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ((sel4Graph_adj_sel_sel s 0).mpr hs0)
      exact h1.trans (h2.trans h3)
    | pair q =>
      have hs : ∃ s : Fin 6, q.1 ∈ selEdges s := by revert q; decide
      rcases hs with ⟨s, hsq⟩
      have h1 : sel4Graph.Reachable (.pair q) (.sel s) :=
        SimpleGraph.Adj.reachable ((sel4Graph_adj_sel_pair s q).mpr hsq).symm
      have h2 : sel4Graph.Reachable (.sel s) (.sel 0) := by
        by_cases hs0 : s = 0
        · subst hs0; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ((sel4Graph_adj_sel_sel s 0).mpr hs0)
      exact h1.trans h2
    | sel s =>
      by_cases hs0 : s = 0
      · subst hs0; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((sel4Graph_adj_sel_sel s 0).mpr hs0)
  exact (hreach0 u).trans (hreach0 v).symm

private lemma pair4_ext_mem {q₁ q₂ : Pair4} (h : ∀ i : Fin 4, i ∈ q₁.1 ↔ i ∈ q₂.1) :
    q₁ = q₂ := by
  revert q₁ q₂ h; decide

/-- Permutation of selector vertices `Fin 6` induced by an even port permutation. -/
noncomputable def selPermOfSignOne {τ : Equiv.Perm (Fin 4)}
    (hτ : Equiv.Perm.sign τ = 1) : Equiv.Perm (Fin 6) := by
  classical
  let f : Fin 6 → Fin 6 := fun s ↦ Classical.choose (image_perm_selEdges_of_sign_one hτ s)
  have hf_spec : ∀ s, (selEdges s).image (Sym2.map τ) = selEdges (f s) :=
    fun s ↦ Classical.choose_spec (image_perm_selEdges_of_sign_one hτ s)
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hEq
    have himg : (selEdges s₁).image (Sym2.map τ) = (selEdges s₂).image (Sym2.map τ) := by
      rw [hf_spec s₁, hf_spec s₂, hEq]
    have hmap_inj : Function.Injective (Sym2.map τ) := Sym2.map.injective τ.injective
    exact selEdges_injective (Finset.image_injective hmap_inj himg)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

/-- Specification of `selPermOfSignOne`: mapping `selEdges s` under `τ` gives
`selEdges (selPermOfSignOne hτ s)`. -/
theorem selEdges_selPermOfSignOne {τ : Equiv.Perm (Fin 4)}
    (hτ : Equiv.Perm.sign τ = 1) (s : Fin 6) :
    (selEdges s).image (Sym2.map τ) = selEdges (selPermOfSignOne hτ s) := by
  classical
  exact Classical.choose_spec (image_perm_selEdges_of_sign_one hτ s)

private noncomputable def sel4IsoOfEven {τ : Equiv.Perm (Fin 4)}
    (hτ : Equiv.Perm.sign τ = 1) : sel4Graph ≃g sel4Graph :=
  let σ : Equiv.Perm (Fin 6) := selPermOfSignOne hτ
  let toFun : Sel4Vertex → Sel4Vertex
    | .port i => .port (τ i) | .pair q => .pair (pairMap τ q) | .sel s => .sel (σ s)
  let invFun : Sel4Vertex → Sel4Vertex
    | .port i => .port (τ⁻¹ i) | .pair q => .pair (pairMap τ⁻¹ q) | .sel s => .sel (σ⁻¹ s)
  { toFun := toFun, invFun := invFun
    left_inv := fun x ↦ by cases x <;> simp [toFun, invFun, ← pairMap_mul]
    right_inv := fun x ↦ by cases x <;> simp [toFun, invFun, ← pairMap_mul]
    map_rel_iff' := by
      intro u v
      have hsym_mem : ∀ (i : Fin 4) (q : Pair4), τ i ∈ q.1.map τ ↔ i ∈ q.1 := fun i q ↦ by
        rw [Sym2.mem_map]
        exact ⟨fun ⟨j, hj, hij⟩ ↦ (τ.injective hij) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
      have hsel_mem : ∀ (s : Fin 6) (q : Pair4),
          q.1.map τ ∈ selEdges (σ s) ↔ q.1 ∈ selEdges s := fun s q ↦ by
        rw [← selEdges_selPermOfSignOne hτ s, Finset.mem_image]
        exact ⟨fun ⟨e, he, hmap⟩ ↦ (Sym2.map.injective τ.injective hmap) ▸ he,
          fun hq ↦ ⟨q.1, hq, rfl⟩⟩
      cases u <;> cases v <;> simp [sel4Graph, sel4Adj, toFun, hsym_mem, hsel_mem] }

/-- **Lemma (`lem:A4`)**: A permutation `τ` of the 4 ports extends to an automorphism of the
4-port selector graph `sel4Graph` if and only if `τ` is an even permutation (`sign τ = 1`). -/
theorem sel4_portPerm_iff (τ : Equiv.Perm (Fin 4)) :
    (∃ φ : sel4Graph ≃g sel4Graph, ∀ i : Fin 4, φ (.port i) = .port (τ i)) ↔
      Equiv.Perm.sign τ = 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hdeg_eq : ∀ u : Sel4Vertex, sel4Graph.degree (φ u) = sel4Graph.degree u :=
      fun u ↦ φ.degree_eq u
    have hpair_map : ∀ q : Pair4, ∃ q' : Pair4, φ (.pair q) = .pair q' := fun q ↦ by
      have hd : sel4Graph.degree (φ (.pair q)) = 5 := by rw [hdeg_eq, sel4_degree_pair]
      cases h : φ (.pair q) with
      | port i => rw [h, sel4_degree_port] at hd; omega
      | pair q' => exact ⟨q', rfl⟩
      | sel s => rw [h, sel4_degree_sel] at hd; omega
    have hpair_exact : ∀ q : Pair4, φ (.pair q) = .pair (pairMap τ q) := fun q ↦ by
      obtain ⟨q', hq'⟩ := hpair_map q
      have hmem : ∀ j : Fin 4, j ∈ q'.1 ↔ j ∈ (pairMap τ q).1 := fun j ↦ by
        obtain ⟨i, rfl⟩ : ∃ i : Fin 4, τ i = j := ⟨τ⁻¹ j, τ.apply_symm_apply j⟩
        have h1 : τ i ∈ q'.1 ↔ sel4Graph.Adj (φ (.port i)) (φ (.pair q)) := by
          rw [hφ i, hq']; exact (sel4Graph_adj_port_pair (τ i) q').symm
        rw [h1, φ.map_rel_iff, sel4Graph_adj_port_pair]
        change i ∈ q.1 ↔ τ i ∈ q.1.map τ
        rw [Sym2.mem_map]
        exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨k, hk, hki⟩ ↦ (τ.injective hki) ▸ hk⟩
      rw [hq', pair4_ext_mem hmem]
    have hsel_map : ∀ s : Fin 6, ∃ s' : Fin 6, φ (.sel s) = .sel s' := fun s ↦ by
      have hd : sel4Graph.degree (φ (.sel s)) = 8 := by rw [hdeg_eq, sel4_degree_sel]
      cases h : φ (.sel s) with
      | port i => rw [h, sel4_degree_port] at hd; omega
      | pair q => rw [h, sel4_degree_pair] at hd; omega
      | sel s' => exact ⟨s', rfl⟩
    obtain ⟨s', hs'⟩ := hsel_map 2
    have himg : (selEdges 2).image (Sym2.map τ) = selEdges s' := by
      ext e; rw [Finset.mem_image]
      constructor
      · rintro ⟨q0, hq0, rfl⟩
        have hnd : ¬ q0.IsDiag := (by decide : ∀ x ∈ selEdges 2, ¬ x.IsDiag) q0 hq0
        let q : Pair4 := ⟨q0, hnd⟩
        have hadj' : sel4Graph.Adj (φ (.sel 2)) (φ (.pair q)) :=
          φ.map_rel_iff.mpr ((sel4Graph_adj_sel_pair 2 q).mpr hq0)
        rw [hs', hpair_exact q, sel4Graph_adj_sel_pair] at hadj'; exact hadj'
      · intro he
        have hnd : ¬ e.IsDiag :=
          (by decide : ∀ s : Fin 6, ∀ x ∈ selEdges s, ¬ x.IsDiag) s' e he
        let q' : Pair4 := ⟨e, hnd⟩
        let q : Pair4 := pairMap τ⁻¹ q'
        have hqq' : pairMap τ q = q' := by simp [q, ← pairMap_mul]
        have hadj' : sel4Graph.Adj (φ (.sel 2)) (φ (.pair q)) := by
          rw [hs', hpair_exact q, hqq', sel4Graph_adj_sel_pair]; exact he
        exact ⟨q.1, (sel4Graph_adj_sel_pair 2 q).mp (φ.map_rel_iff.mp hadj'),
          congrArg Subtype.val hqq'⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
    · exact h1
    · obtain ⟨s'', hs''⟩ := image_perm_selEdges_of_sign_neg_one hm1 2
      exact False.elim (selEdges_ne_oddSelEdges s' s'' (himg.symm.trans hs''))
  · intro hτ; exact ⟨sel4IsoOfEven hτ, fun i ↦ rfl⟩

/-! ### Section 3: Four-Port Blowups and Isomorphism Rigidity -/

/-- Vertices of the 4-port blowup `S_4(a)` with port-class sizes `a : Fin 4 → ℕ`. -/
inductive Blowup4Vertex (a : Fin 4 → ℕ) : Type
  | port (i : Fin 4) (k : Fin (a i))
  | pair (q : Pair4)
  | sel (s : Fin 6)
  deriving DecidableEq

/-- Equivalence between `Blowup4Vertex a` and `(Σ i : Fin 4, Fin (a i)) ⊕ Pair4 ⊕ Fin 6`. -/
def blowup4VertexEquivSum (a : Fin 4 → ℕ) :
    Blowup4Vertex a ≃ (Σ i : Fin 4, Fin (a i)) ⊕ Pair4 ⊕ Fin 6 where
  toFun
    | .port i k => Sum.inl ⟨i, k⟩
    | .pair q => Sum.inr (Sum.inl q)
    | .sel s => Sum.inr (Sum.inr s)
  invFun
    | Sum.inl ⟨i, k⟩ => .port i k
    | Sum.inr (Sum.inl q) => .pair q
    | Sum.inr (Sum.inr s) => .sel s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, k⟩ | q | s <;> rfl

/-- Fintype instance for `Blowup4Vertex a` via `blowup4VertexEquivSum`. -/
instance (a : Fin 4 → ℕ) : Fintype (Blowup4Vertex a) :=
  Fintype.ofEquiv _ (blowup4VertexEquivSum a).symm

/-- Nonempty instance for `Blowup4Vertex a`. -/
instance (a : Fin 4 → ℕ) : Nonempty (Blowup4Vertex a) := ⟨.sel 0⟩

/-- Order of the 4-port blowup `S_4(a)`. -/
theorem card_blowup4Vertex (a : Fin 4 → ℕ) :
    Fintype.card (Blowup4Vertex a) = (∑ i : Fin 4, a i) + 12 := by
  rw [Fintype.card_congr (blowup4VertexEquivSum a), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sigma, card_pair4, Fintype.card_fin]
  simp [Fintype.card_fin]

/-- Adjacency relation for `blowup4Graph a`. -/
def blowup4Adj (a : Fin 4 → ℕ) : Blowup4Vertex a → Blowup4Vertex a → Prop
  | .port i _, .pair q => i ∈ q.1
  | .pair q, .port i _ => i ∈ q.1
  | .sel s, .pair q => q.1 ∈ selEdges s
  | .pair q, .sel s => q.1 ∈ selEdges s
  | .sel s₁, .sel s₂ => s₁ ≠ s₂
  | _, _ => False

/-- Decidable relation instance for `blowup4Adj a`. -/
instance (a : Fin 4 → ℕ) : DecidableRel (blowup4Adj a) := fun u v ↦ by
  cases u <;> cases v <;> dsimp [blowup4Adj] <;> infer_instance

/-- The 4-port blowup graph `S_4(a)`. -/
def blowup4Graph (a : Fin 4 → ℕ) : SimpleGraph (Blowup4Vertex a) where
  Adj := blowup4Adj a
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [blowup4Adj] at h ⊢
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp only [blowup4Adj] at h; exact h rfl⟩

/-- Decidable adjacency instance for `blowup4Graph a`. -/
instance (a : Fin 4 → ℕ) : DecidableRel (blowup4Graph a).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (blowup4Adj a u v))

@[simp]
theorem blowup4Graph_adj_port_pair (a : Fin 4 → ℕ) (i : Fin 4) (k : Fin (a i)) (q : Pair4) :
    (blowup4Graph a).Adj (.port i k) (.pair q) ↔ i ∈ q.1 := Iff.rfl

@[simp]
theorem blowup4Graph_adj_sel_pair (a : Fin 4 → ℕ) (s : Fin 6) (q : Pair4) :
    (blowup4Graph a).Adj (.sel s) (.pair q) ↔ q.1 ∈ selEdges s := Iff.rfl

@[simp]
theorem blowup4Graph_adj_sel_sel (a : Fin 4 → ℕ) (s₁ s₂ : Fin 6) :
    (blowup4Graph a).Adj (.sel s₁) (.sel s₂) ↔ s₁ ≠ s₂ := Iff.rfl

@[simp]
theorem blowup4Adj_port_port (a : Fin 4 → ℕ) (i₁ i₂ : Fin 4) (k₁ : Fin (a i₁)) (k₂ : Fin (a i₂)) :
    blowup4Adj a (.port i₁ k₁) (.port i₂ k₂) ↔ False := Iff.rfl

@[simp]
theorem blowup4Adj_port_pair (a : Fin 4 → ℕ) (i : Fin 4) (k : Fin (a i)) (q : Pair4) :
    blowup4Adj a (.port i k) (.pair q) ↔ i ∈ q.1 := Iff.rfl

@[simp]
theorem blowup4Adj_pair_port (a : Fin 4 → ℕ) (q : Pair4) (i : Fin 4) (k : Fin (a i)) :
    blowup4Adj a (.pair q) (.port i k) ↔ i ∈ q.1 := Iff.rfl

@[simp]
theorem blowup4Adj_port_sel (a : Fin 4 → ℕ) (i : Fin 4) (k : Fin (a i)) (s : Fin 6) :
    blowup4Adj a (.port i k) (.sel s) ↔ False := Iff.rfl

@[simp]
theorem blowup4Adj_sel_port (a : Fin 4 → ℕ) (s : Fin 6) (i : Fin 4) (k : Fin (a i)) :
    blowup4Adj a (.sel s) (.port i k) ↔ False := Iff.rfl

@[simp]
theorem blowup4Adj_pair_pair (a : Fin 4 → ℕ) (q₁ q₂ : Pair4) :
    blowup4Adj a (.pair q₁) (.pair q₂) ↔ False := Iff.rfl

@[simp]
theorem blowup4Adj_sel_pair (a : Fin 4 → ℕ) (s : Fin 6) (q : Pair4) :
    blowup4Adj a (.sel s) (.pair q) ↔ q.1 ∈ selEdges s := Iff.rfl

@[simp]
theorem blowup4Adj_pair_sel (a : Fin 4 → ℕ) (q : Pair4) (s : Fin 6) :
    blowup4Adj a (.pair q) (.sel s) ↔ q.1 ∈ selEdges s := Iff.rfl

@[simp]
theorem blowup4Adj_sel_sel (a : Fin 4 → ℕ) (s₁ s₂ : Fin 6) :
    blowup4Adj a (.sel s₁) (.sel s₂) ↔ s₁ ≠ s₂ := Iff.rfl

/-- Every blowup `S_4(a)` with arbitrary nonnegative class sizes is connected. -/
theorem blowup4Graph_connected (a : Fin 4 → ℕ) : (blowup4Graph a).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Blowup4Vertex a, (blowup4Graph a).Reachable x (.sel 0) := by
    intro x
    cases x with
    | port i k =>
      have hq : ∃ q : Pair4, i ∈ q.1 := by fin_cases i <;> decide
      rcases hq with ⟨q, hqi⟩
      have hq_sel : ∀ p : Pair4, ∃ s : Fin 6, p.1 ∈ selEdges s := by intro p; revert p; decide
      rcases hq_sel q with ⟨s, hsq⟩
      have h1 : (blowup4Graph a).Reachable (.port i k) (.pair q) :=
        SimpleGraph.Adj.reachable ((blowup4Graph_adj_port_pair a i k q).mpr hqi)
      have h2 : (blowup4Graph a).Reachable (.pair q) (.sel s) :=
        SimpleGraph.Adj.reachable ((blowup4Graph_adj_sel_pair a s q).mpr hsq).symm
      have h3 : (blowup4Graph a).Reachable (.sel s) (.sel 0) := by
        by_cases hs0 : s = 0
        · subst hs0; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ((blowup4Graph_adj_sel_sel a s 0).mpr hs0)
      exact h1.trans (h2.trans h3)
    | pair q =>
      have hs : ∃ s : Fin 6, q.1 ∈ selEdges s := by revert q; decide
      rcases hs with ⟨s, hsq⟩
      have h1 : (blowup4Graph a).Reachable (.pair q) (.sel s) :=
        SimpleGraph.Adj.reachable ((blowup4Graph_adj_sel_pair a s q).mpr hsq).symm
      have h2 : (blowup4Graph a).Reachable (.sel s) (.sel 0) := by
        by_cases hs0 : s = 0
        · subst hs0; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ((blowup4Graph_adj_sel_sel a s 0).mpr hs0)
      exact h1.trans h2
    | sel s =>
      by_cases hs0 : s = 0
      · subst hs0; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((blowup4Graph_adj_sel_sel a s 0).mpr hs0)
  exact (hreach0 u).trans (hreach0 v).symm

/-- Every port vertex in `blowup4Graph a` has neighbor-set cardinality `3`. -/
lemma ncard_neighborSet_blowup4_port (a : Fin 4 → ℕ) (i : Fin 4) (k : Fin (a i)) :
    ((blowup4Graph a).neighborSet (.port i k)).ncard = 3 := by
  rw [SimpleGraph.ncard_neighborSet]
  let f : {q : Pair4 // i ∈ q.1} → Blowup4Vertex a := fun q ↦ .pair q.1
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ Subtype.ext (Blowup4Vertex.pair.inj h)
  have himg : (blowup4Graph a).neighborFinset (.port i k) = Finset.univ.image f := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and, f]
    cases v with
    | port _ _ => simp [blowup4Graph, blowup4Adj]
    | pair q =>
      simp only [blowup4Graph_adj_port_pair, Blowup4Vertex.pair.injEq]
      exact ⟨fun h ↦ ⟨⟨q, h⟩, rfl⟩, fun ⟨q', hq'⟩ ↦ hq' ▸ q'.2⟩
    | sel _ => simp [blowup4Graph, blowup4Adj]
  change ((blowup4Graph a).neighborFinset (.port i k)).card = 3
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  fin_cases i <;> decide

/-- Every selector vertex in `blowup4Graph a` has neighbor-set cardinality `8`. -/
lemma ncard_neighborSet_blowup4_sel (a : Fin 4 → ℕ) (s : Fin 6) :
    ((blowup4Graph a).neighborSet (.sel s)).ncard = 8 := by
  rw [SimpleGraph.ncard_neighborSet]
  let f1 : {q : Pair4 // q.1 ∈ selEdges s} → Blowup4Vertex a := fun q ↦ .pair q.1
  let f2 : {s' : Fin 6 // s ≠ s'} → Blowup4Vertex a := fun s' ↦ .sel s'.1
  have hf1_inj : Function.Injective f1 := fun q₁ q₂ h ↦ Subtype.ext (Blowup4Vertex.pair.inj h)
  have hf2_inj : Function.Injective f2 := fun s₁ s₂ h ↦ Subtype.ext (Blowup4Vertex.sel.inj h)
  have hdisj := disjoint_univ_image_of_disjoint f1 f2 (fun _ _ h ↦ by cases h)
  have himg : (blowup4Graph a).neighborFinset (.sel s) =
      Finset.univ.image f1 ∪ Finset.univ.image f2 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, f1, f2]
    cases v with
    | port _ _ => simp [blowup4Graph, blowup4Adj]
    | pair q =>
      simp only [blowup4Graph_adj_sel_pair, Blowup4Vertex.pair.injEq]
      refine ⟨fun h ↦ Or.inl ⟨⟨q, h⟩, rfl⟩, ?_⟩
      rintro (⟨q', h⟩ | ⟨_, h⟩)
      · exact h ▸ q'.2
      · cases h
    | sel s' =>
      simp only [blowup4Graph_adj_sel_sel, Blowup4Vertex.sel.injEq]
      refine ⟨fun h ↦ Or.inr ⟨⟨s', h⟩, rfl⟩, ?_⟩
      rintro (⟨_, h⟩ | ⟨s'', h⟩)
      · cases h
      · exact h ▸ s''.2
  change ((blowup4Graph a).neighborFinset (.sel s)).card = 8
  rw [himg, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1_inj,
    Finset.card_image_of_injective _ hf2_inj, Finset.card_univ, Finset.card_univ]
  fin_cases s <;> decide

/-- Neighbor-set cardinality of a pair vertex `.pair q` in `blowup4Graph a`:
`∑ i, (if i ∈ q.1 then a i else 0) + 3`. -/
lemma ncard_neighborSet_blowup4_pair (a : Fin 4 → ℕ) (q : Pair4) :
    ((blowup4Graph a).neighborSet (.pair q)).ncard =
      (∑ i : Fin 4, if i ∈ q.1 then a i else 0) + 3 := by
  classical
  rw [SimpleGraph.ncard_neighborSet]
  let P : Finset (Blowup4Vertex a) :=
    ((Finset.univ.filter (fun i : Fin 4 ↦ i ∈ q.1)).sigma (fun _ ↦ Finset.univ)).map
      ⟨fun (ik : Σ i : Fin 4, Fin (a i)) ↦ Blowup4Vertex.port ik.1 ik.2,
        fun x y h ↦ by
          rcases x with ⟨i₁, k₁⟩; rcases y with ⟨i₂, k₂⟩
          have h1 : i₁ = i₂ := (Blowup4Vertex.port.inj h).1
          subst h1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
            have h2 := (Blowup4Vertex.port.inj h).2
            cases eq_of_heq h2; rfl)))⟩
  let S : Finset (Blowup4Vertex a) :=
    (Finset.univ.filter (fun s : Fin 6 ↦ q.1 ∈ selEdges s)).map
      ⟨fun s ↦ .sel s, fun x y h ↦ by cases h; rfl⟩
  have hdisj : Disjoint P S := by
    rw [Finset.disjoint_left]
    intro v hvP hvS
    rcases Finset.mem_map.mp hvP with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hvS with ⟨_, _, h⟩
    cases h
  have heq : (blowup4Graph a).neighborFinset (.pair q) = P ∪ S := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
      Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, P, S]
    cases v with
    | port i k =>
      change blowup4Adj a (.pair q) (.port i k) ↔ _
      simp only [blowup4Adj]
      constructor
      · intro h; exact Or.inl ⟨⟨i, k⟩, ⟨h, trivial⟩, rfl⟩
      · rintro (⟨⟨_, _⟩, ⟨hi', _⟩, h⟩ | ⟨_, _, h⟩)
        · cases h; exact hi'
        · cases h
    | pair q' =>
      change blowup4Adj a (.pair q) (.pair q') ↔ _
      simp only [blowup4Adj, false_iff, not_or, not_exists, not_and]
      refine ⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩
      · cases h
      · cases h
    | sel s =>
      change blowup4Adj a (.pair q) (.sel s) ↔ _
      simp only [blowup4Adj]
      constructor
      · intro h; exact Or.inr ⟨s, h, rfl⟩
      · rintro (⟨⟨_, _⟩, _, h⟩ | ⟨_, hs', h⟩)
        · cases h
        · cases h; exact hs'
  have hP : P.card = ∑ i : Fin 4, if i ∈ q.1 then a i else 0 := by
    rw [Finset.card_map, Finset.card_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [Fintype.card_fin]
  have hS : S.card = 3 := by
    rw [Finset.card_map]
    exact (by decide :
      ∀ p : Pair4, (Finset.univ.filter (fun s : Fin 6 ↦ p.1 ∈ selEdges s)).card = 3) q
  change ((blowup4Graph a).neighborFinset (.pair q)).card = _
  rw [heq, Finset.card_union_of_disjoint hdisj, hP, hS]

private lemma two_le_card_filter_mem_pair4 (q : Pair4) :
    (Finset.univ.filter (fun i : Fin 4 ↦ i ∈ q.1)).card = 2 := by
  revert q; decide

/-- When `∀ i, 14 ≤ a i`, every pair vertex in `blowup4Graph a` has degree at least `31`. -/
lemma thirty_one_le_ncard_blowup4_pair {a : Fin 4 → ℕ} (ha : ∀ i, 14 ≤ a i) (q : Pair4) :
    31 ≤ ((blowup4Graph a).neighborSet (.pair q)).ncard := by
  rw [ncard_neighborSet_blowup4_pair]
  have hle : ∑ i : Fin 4, (if i ∈ q.1 then (14 : ℕ) else 0) ≤
      ∑ i : Fin 4, (if i ∈ q.1 then a i else 0) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact ha i
    · exact le_rfl
  have hconst : ∑ i : Fin 4, (if i ∈ q.1 then (14 : ℕ) else 0) = 28 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, two_le_card_filter_mem_pair4 q]
  omega

/-- Equality of `.port` constructors of `Blowup4Vertex` from equal port indices and `Fin.val`.
-/
lemma port_eq_of_eq {c : Fin 4 → ℕ} {i₁ i₂ : Fin 4} (hi : i₁ = i₂)
    {k₁ : Fin (c i₁)} {k₂ : Fin (c i₂)} (hk : (k₁ : ℕ) = k₂) :
    Blowup4Vertex.port i₁ k₁ = Blowup4Vertex.port i₂ k₂ := by
  subst hi; exact congrArg (Blowup4Vertex.port i₁) (Fin.ext hk)

/-- Construct an isomorphism `blowup4Graph a ≃g blowup4Graph b` from an even port permutation `τ`
matching the class sizes `a i = b (τ i)`. -/
noncomputable def blowup4IsoOfPerm {a b : Fin 4 → ℕ} {τ : Equiv.Perm (Fin 4)}
    (hτ : Equiv.Perm.sign τ = 1) (hab : ∀ i : Fin 4, a i = b (τ i)) :
    blowup4Graph a ≃g blowup4Graph b :=
  let σ : Equiv.Perm (Fin 6) := selPermOfSignOne hτ
  let toFun : Blowup4Vertex a → Blowup4Vertex b
    | .port i k => .port (τ i) (Fin.cast (hab i) k)
    | .pair q => .pair (pairMap τ q) | .sel s => .sel (σ s)
  let invFun : Blowup4Vertex b → Blowup4Vertex a
    | .port j l =>
      .port (τ⁻¹ j) (Fin.cast (by rw [hab (τ⁻¹ j)]; exact congrArg b (τ.apply_symm_apply j).symm) l)
    | .pair q => .pair (pairMap τ⁻¹ q) | .sel s => .sel (σ⁻¹ s)
  { toFun := toFun, invFun := invFun
    left_inv := fun x ↦ by
      cases x with
      | port i k => dsimp [toFun, invFun]; exact port_eq_of_eq (τ.symm_apply_apply i) rfl
      | pair q => simp [toFun, invFun, ← pairMap_mul]
      | sel s => simp [toFun, invFun]
    right_inv := fun x ↦ by
      cases x with
      | port j l => dsimp [toFun, invFun]; exact port_eq_of_eq (τ.apply_symm_apply j) rfl
      | pair q => simp [toFun, invFun, ← pairMap_mul]
      | sel s => simp [toFun, invFun]
    map_rel_iff' := by
      intro u v
      have hsym_mem : ∀ (i : Fin 4) (q : Pair4), τ i ∈ q.1.map τ ↔ i ∈ q.1 := fun i q ↦ by
        rw [Sym2.mem_map]
        exact ⟨fun ⟨j, hj, hij⟩ ↦ (τ.injective hij) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
      have hsel_mem : ∀ (s : Fin 6) (q : Pair4),
          q.1.map τ ∈ selEdges (σ s) ↔ q.1 ∈ selEdges s := fun s q ↦ by
        rw [← selEdges_selPermOfSignOne hτ s, Finset.mem_image]
        exact ⟨fun ⟨e, he, hmap⟩ ↦ (Sym2.map.injective τ.injective hmap) ▸ he,
          fun hq ↦ ⟨q.1, hq, rfl⟩⟩
      cases u <;> cases v <;> simp [blowup4Graph, blowup4Adj, toFun, hsym_mem, hsel_mem] }

private lemma ncard_neighborSet_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard := by
  rw [← φ.image_neighborSet, Set.ncard_image_of_injective _ φ.injective]

private lemma blowup4_pair_mem_distinct (i₁ i₂ : Fin 4) (hi : i₁ ≠ i₂) :
    ∃ q : Pair4, i₁ ∈ q.1 ∧ i₂ ∉ q.1 := by
  revert i₁ i₂ hi; decide

private lemma pair_vertex_distinguish_after_del (q₀ : Pair4) (i₁ i₂ : Fin 4) (hi : i₁ ≠ i₂) :
    ∃ p : Pair4, p ≠ q₀ ∧ i₁ ∈ p.1 ∧ i₂ ∉ p.1 := by
  revert q₀ i₁ i₂ hi; decide

/-- Deleting vertex `v` decreases the neighbor-set cardinality of `u ≠ v` by `1` iff `u` is
adjacent to `v`. -/
lemma ncard_neighborSet_vertexCard_lt_of_ne {V : Type*} (G : SimpleGraph V)
    [Finite V] [DecidableRel G.Adj] (v : V) (u : {w : V // w ≠ v}) :
    ((G.vertexCard v).neighborSet u).ncard =
      if G.Adj u.1 v then (G.neighborSet u.1).ncard - 1 else (G.neighborSet u.1).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hl : ((G.vertexCard v).neighborSet u).ncard =
      Fintype.card {w : V // G.Adj u.1 w ∧ w ≠ v} := by
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨w, hwv⟩, hw⟩ ↦ by
          rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.vertexCard_adj] at hw
          exact ⟨w, hw, hwv⟩
        invFun := fun ⟨w, hw⟩ ↦ by
          refine ⟨⟨w, hw.2⟩, ?_⟩
          rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.vertexCard_adj]
          exact hw.1
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hr : (G.neighborSet u.1).ncard = Fintype.card {w : V // G.Adj u.1 w} := by
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ ↦
          ⟨w, by rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hw; exact hw⟩
        invFun := fun ⟨w, hw⟩ ↦
          ⟨w, by rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]; exact hw⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hl, hr]
  by_cases hadj : G.Adj u.1 v
  · rw [ite_eq_left hadj]
    let e : {w : V // G.Adj u.1 w} ≃ Option {w : V // G.Adj u.1 w ∧ w ≠ v} :=
      { toFun := fun w ↦ if h : w.1 = v then none else some ⟨w.1, w.2, h⟩
        invFun := fun
          | none => ⟨v, hadj⟩
          | some w => ⟨w.1, w.2.1⟩
        left_inv := fun w ↦ by
          dsimp only; split_ifs with h
          · exact Subtype.ext h.symm
          · rfl
        right_inv := fun
          | none => by simp
          | some w => by simp [w.2.2] }
    rw [Fintype.card_congr e, Fintype.card_option]; omega
  · rw [ite_eq_right hadj]
    refine (Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w, hw, fun h ↦ hadj (h ▸ hw)⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w, hw.1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }).symm

private lemma ncard_neighborSet_induce_opt_eq {c : Fin 4 → ℕ}
    (z₀ : Option (Blowup4Vertex c)) (u : {w : Blowup4Vertex c // some w ≠ z₀}) :
    (((blowup4Graph c).induce {w | some w ≠ z₀}).neighborSet u).ncard =
      match z₀ with
      | none => ((blowup4Graph c).neighborSet u.1).ncard
      | some w₀ => if (blowup4Graph c).Adj u.1 w₀ then
          ((blowup4Graph c).neighborSet u.1).ncard - 1
        else ((blowup4Graph c).neighborSet u.1).ncard := by
  classical
  cases z₀ with
  | none =>
    change (((blowup4Graph c).induce {w | some w ≠ none}).neighborSet u).ncard =
      ((blowup4Graph c).neighborSet u.1).ncard
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', ← Fintype.card_coe,
      ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by simpa using hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, by simp⟩, by simpa using hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  | some w₀ =>
    change (((blowup4Graph c).induce {w | some w ≠ some w₀}).neighborSet u).ncard =
      if (blowup4Graph c).Adj u.1 w₀ then ((blowup4Graph c).neighborSet u.1).ncard - 1
      else ((blowup4Graph c).neighborSet u.1).ncard
    have hne : u.1 ≠ w₀ := fun h ↦ u.2 (congrArg some h)
    let e : {w : Blowup4Vertex c // some w ≠ some w₀} ≃ {w : Blowup4Vertex c // w ≠ w₀} :=
      { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (congrArg some h)⟩
        invFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (Option.some.inj h)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let hiso : (blowup4Graph c).induce {w | some w ≠ some w₀} ≃g (blowup4Graph c).vertexCard w₀ :=
      { toEquiv := e, map_rel_iff' := by intro x y; rfl }
    have h0 := ncard_neighborSet_eq_of_iso hiso u
    have h1 := ncard_neighborSet_vertexCard_lt_of_ne (blowup4Graph c) w₀ ⟨u.1, hne⟩
    have hu_eq : hiso u = ⟨u.1, hne⟩ := rfl
    rw [← h0, hu_eq, h1]

/-- Core parity rigidity lemma for 4-port blowups (intact or after matching pair/selector
deletion): any isomorphism forces an even port permutation matching port-class sizes. -/
lemma blowup4_iso_parity_core {a b : Fin 4 → ℕ} (ha : ∀ i, 14 ≤ a i) (hb : ∀ i, 14 ≤ b i)
    (v₀ : Option (Blowup4Vertex a)) (w₀ : Option (Blowup4Vertex b))
    (hmatch : (v₀ = none ∧ w₀ = none) ∨
      (∃ q₀ q₀', v₀ = some (.pair q₀) ∧ w₀ = some (.pair q₀')) ∨
      (∃ s₀ s₀', v₀ = some (.sel s₀) ∧ w₀ = some (.sel s₀')))
    (φ : (blowup4Graph a).induce {u | some u ≠ v₀} ≃g
      (blowup4Graph b).induce {w | some w ≠ w₀}) :
    ∃ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 ∧ ∀ i : Fin 4, a i = b (τ i) := by
  have hncard_le3 : ∀ {c : Fin 4 → ℕ} (hc : ∀ i, 14 ≤ c i) (z₀ : Option (Blowup4Vertex c))
      (u : {u : Blowup4Vertex c // some u ≠ z₀}),
      (((blowup4Graph c).induce {w | some w ≠ z₀}).neighborSet u).ncard ≤ 3 ↔
        ∃ i k, u.1 = .port i k := by
    intro c hc z₀ u; rw [ncard_neighborSet_induce_opt_eq z₀ u]
    cases hu : u.1 with
    | port i k =>
      have h3 : ((blowup4Graph c).neighborSet u.1).ncard = 3 := by
        rw [hu, ncard_neighborSet_blowup4_port]
      cases z₀ with
      | none => dsimp only; rw [h3]; exact ⟨fun _ ↦ ⟨i, k, rfl⟩, fun _ ↦ le_rfl⟩
      | some w₀ =>
        dsimp only; rw [h3]; split_ifs <;> exact ⟨fun _ ↦ ⟨i, k, rfl⟩, fun _ ↦ by omega⟩
    | pair q =>
      have h31 : 31 ≤ ((blowup4Graph c).neighborSet u.1).ncard := by
        rw [hu]; exact thirty_one_le_ncard_blowup4_pair hc q
      cases z₀ with
      | none => dsimp only; exact ⟨fun h ↦ by omega, fun ⟨_, _, hk⟩ ↦ by cases hk⟩
      | some w₀ => dsimp only; split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, _, hk⟩ ↦ by cases hk⟩
    | sel s =>
      have h8 : ((blowup4Graph c).neighborSet u.1).ncard = 8 := by
        rw [hu, ncard_neighborSet_blowup4_sel]
      cases z₀ with
      | none => dsimp only; rw [h8]; exact ⟨fun h ↦ by omega, fun ⟨_, _, hk⟩ ↦ by cases hk⟩
      | some w₀ =>
        dsimp only; rw [h8]; split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, _, hk⟩ ↦ by cases hk⟩
  have hncard_ge30 : ∀ {c : Fin 4 → ℕ} (hc : ∀ i, 14 ≤ c i) (z₀ : Option (Blowup4Vertex c))
      (u : {u : Blowup4Vertex c // some u ≠ z₀}),
      30 ≤ (((blowup4Graph c).induce {w | some w ≠ z₀}).neighborSet u).ncard ↔
        ∃ q, u.1 = .pair q := by
    intro c hc z₀ u; rw [ncard_neighborSet_induce_opt_eq z₀ u]
    cases hu : u.1 with
    | port i k =>
      have h3 : ((blowup4Graph c).neighborSet u.1).ncard = 3 := by
        rw [hu, ncard_neighborSet_blowup4_port]
      cases z₀ with
      | none => dsimp only; rw [h3]; exact ⟨fun h ↦ by omega, fun ⟨_, hq⟩ ↦ by cases hq⟩
      | some w₀ =>
        dsimp only; rw [h3]; split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, hq⟩ ↦ by cases hq⟩
    | pair q =>
      have h31 : 31 ≤ ((blowup4Graph c).neighborSet u.1).ncard := by
        rw [hu]; exact thirty_one_le_ncard_blowup4_pair hc q
      cases z₀ with
      | none => dsimp only; exact ⟨fun _ ↦ ⟨q, rfl⟩, fun _ ↦ by omega⟩
      | some w₀ => dsimp only; split_ifs <;> exact ⟨fun _ ↦ ⟨q, rfl⟩, fun _ ↦ by omega⟩
    | sel s =>
      have h8 : ((blowup4Graph c).neighborSet u.1).ncard = 8 := by
        rw [hu, ncard_neighborSet_blowup4_sel]
      cases z₀ with
      | none => dsimp only; rw [h8]; exact ⟨fun h ↦ by omega, fun ⟨_, hq⟩ ↦ by cases hq⟩
      | some w₀ =>
        dsimp only; rw [h8]; split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, hq⟩ ↦ by cases hq⟩
  have hncard_sel_range : ∀ {c : Fin 4 → ℕ} (hc : ∀ i, 14 ≤ c i) (z₀ : Option (Blowup4Vertex c))
      (u : {u : Blowup4Vertex c // some u ≠ z₀}),
      (7 ≤ (((blowup4Graph c).induce {w | some w ≠ z₀}).neighborSet u).ncard ∧
        (((blowup4Graph c).induce {w | some w ≠ z₀}).neighborSet u).ncard ≤ 8) ↔
        ∃ s, u.1 = .sel s := by
    intro c hc z₀ u; rw [ncard_neighborSet_induce_opt_eq z₀ u]
    cases hu : u.1 with
    | port i k =>
      have h3 : ((blowup4Graph c).neighborSet u.1).ncard = 3 := by
        rw [hu, ncard_neighborSet_blowup4_port]
      cases z₀ with
      | none => dsimp only; rw [h3]; exact ⟨fun h ↦ by omega, fun ⟨_, hs⟩ ↦ by cases hs⟩
      | some w₀ =>
        dsimp only; rw [h3]; split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, hs⟩ ↦ by cases hs⟩
    | pair q =>
      have h31 : 31 ≤ ((blowup4Graph c).neighborSet u.1).ncard := by
        rw [hu]; exact thirty_one_le_ncard_blowup4_pair hc q
      cases z₀ with
      | none => dsimp only; exact ⟨fun h ↦ by omega, fun ⟨_, hs⟩ ↦ by cases hs⟩
      | some w₀ => dsimp only; split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, hs⟩ ↦ by cases hs⟩
    | sel s =>
      have h8 : ((blowup4Graph c).neighborSet u.1).ncard = 8 := by
        rw [hu, ncard_neighborSet_blowup4_sel]
      cases z₀ with
      | none => dsimp only; rw [h8]; exact ⟨fun _ ↦ ⟨s, rfl⟩, fun _ ↦ by omega⟩
      | some w₀ => dsimp only; rw [h8]; split_ifs <;> exact ⟨fun _ ↦ ⟨s, rfl⟩, fun _ ↦ by omega⟩
  have hv₀_port : ∀ i k, some (.port i k) ≠ v₀ := fun i k ↦ by
    rcases hmatch with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp
  have hw₀_port : ∀ j l, some (.port j l) ≠ w₀ := fun j l ↦ by
    rcases hmatch with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  have hport_class : ∀ i k, ∃ j l hj, φ ⟨.port i k, hv₀_port i k⟩ = ⟨.port j l, hj⟩ := by
    intro i k
    have hle : (((blowup4Graph b).induce {w | some w ≠ w₀}).neighborSet
        (φ ⟨.port i k, hv₀_port i k⟩)).ncard ≤ 3 := by
      rw [ncard_neighborSet_eq_of_iso φ]; exact (hncard_le3 ha v₀ _).mpr ⟨i, k, rfl⟩
    obtain ⟨j, l, hjl⟩ := (hncard_le3 hb w₀ (φ ⟨.port i k, hv₀_port i k⟩)).mp hle
    exact ⟨j, l, hjl ▸ hw₀_port j l, Subtype.ext hjl⟩
  have hpair_map : ∀ q (hq : some (.pair q) ≠ v₀),
      ∃ q' hq', φ ⟨.pair q, hq⟩ = ⟨.pair q', hq'⟩ := fun q hq ↦ by
    have hge : 30 ≤ (((blowup4Graph b).induce {w | some w ≠ w₀}).neighborSet
        (φ ⟨.pair q, hq⟩)).ncard := by
      rw [ncard_neighborSet_eq_of_iso φ]; exact (hncard_ge30 ha v₀ _).mpr ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := (hncard_ge30 hb w₀ (φ ⟨.pair q, hq⟩)).mp hge
    exact ⟨q', by have := (φ ⟨.pair q, hq⟩).2; rw [hq'] at this; exact this, Subtype.ext hq'⟩
  have hpair_inv : ∀ q (hq : some (.pair q) ≠ w₀),
      ∃ q₁ hq₁, φ.symm ⟨.pair q, hq⟩ = ⟨.pair q₁, hq₁⟩ := fun q hq ↦ by
    have hge : 30 ≤ (((blowup4Graph a).induce {u | some u ≠ v₀}).neighborSet
        (φ.symm ⟨.pair q, hq⟩)).ncard := by
      rw [ncard_neighborSet_eq_of_iso φ.symm]; exact (hncard_ge30 hb w₀ _).mpr ⟨q, rfl⟩
    obtain ⟨q₁, hq₁⟩ := (hncard_ge30 ha v₀ (φ.symm ⟨.pair q, hq⟩)).mp hge
    exact ⟨q₁, by have := (φ.symm ⟨.pair q, hq⟩).2; rw [hq₁] at this; exact this, Subtype.ext hq₁⟩
  have hdist_v₀ : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ →
      ∃ q : Pair4, some (.pair q) ≠ v₀ ∧ i₁ ∈ q.1 ∧ i₂ ∉ q.1 := fun i₁ i₂ hi ↦ by
    rcases hmatch with ⟨rfl, _⟩ | ⟨q₀, _, rfl, _⟩ | ⟨s₀, _, rfl, _⟩
    · obtain ⟨q, h1, h2⟩ := blowup4_pair_mem_distinct i₁ i₂ hi; exact ⟨q, by simp, h1, h2⟩
    · obtain ⟨q, hq, h1, h2⟩ := pair_vertex_distinguish_after_del q₀ i₁ i₂ hi
      exact ⟨q, fun heq ↦ hq (Blowup4Vertex.pair.inj (Option.some.inj heq)), h1, h2⟩
    · obtain ⟨q, h1, h2⟩ := blowup4_pair_mem_distinct i₁ i₂ hi; exact ⟨q, by simp, h1, h2⟩
  have hdist_w₀ : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ →
      ∃ q : Pair4, some (.pair q) ≠ w₀ ∧ i₁ ∈ q.1 ∧ i₂ ∉ q.1 := fun i₁ i₂ hi ↦ by
    rcases hmatch with ⟨_, rfl⟩ | ⟨_, q₀', _, rfl⟩ | ⟨_, s₀', _, rfl⟩
    · obtain ⟨q, h1, h2⟩ := blowup4_pair_mem_distinct i₁ i₂ hi; exact ⟨q, by simp, h1, h2⟩
    · obtain ⟨q, hq, h1, h2⟩ := pair_vertex_distinguish_after_del q₀' i₁ i₂ hi
      exact ⟨q, fun heq ↦ hq (Blowup4Vertex.pair.inj (Option.some.inj heq)), h1, h2⟩
    · obtain ⟨q, h1, h2⟩ := blowup4_pair_mem_distinct i₁ i₂ hi; exact ⟨q, by simp, h1, h2⟩
  let idxOf : Fin 4 → Fin 4 := fun i ↦ (hport_class i ⟨0, by have := ha i; omega⟩).choose
  have hsame_idx : ∀ i k, ∃ l hl, φ ⟨.port i k, hv₀_port i k⟩ = ⟨.port (idxOf i) l, hl⟩ := by
    intro i k
    obtain ⟨j, l, hl, hjl⟩ := hport_class i k
    let k0 : Fin (a i) := ⟨0, by have := ha i; omega⟩
    obtain ⟨l0, hl0', hl0⟩ := (hport_class i k0).choose_spec
    have hj : j = idxOf i := by
      by_contra hne
      obtain ⟨q, hq_ne, hq1, hq2⟩ := hdist_w₀ j (idxOf i) hne
      obtain ⟨q₁, hq₁, hq₁_eq⟩ := hpair_inv q hq_ne
      have hinv : φ ⟨.pair q₁, hq₁⟩ = ⟨.pair q, hq_ne⟩ := by rw [← hq₁_eq, φ.apply_symm_apply]
      have hadj1 : ((blowup4Graph a).induce {u | some u ≠ v₀}).Adj
          ⟨.port i k, hv₀_port i k⟩ ⟨.pair q₁, hq₁⟩ := by
        rw [← φ.map_rel_iff, hjl, hinv]
        exact (blowup4Graph_adj_port_pair b j l q).mpr hq1
      have hadj1' : ((blowup4Graph a).induce {u | some u ≠ v₀}).Adj
          ⟨.port i k0, hv₀_port i k0⟩ ⟨.pair q₁, hq₁⟩ :=
        (blowup4Graph_adj_port_pair a i k0 q₁).mpr
          ((blowup4Graph_adj_port_pair a i k q₁).mp hadj1)
      have hadj2' : ((blowup4Graph b).induce {w | some w ≠ w₀}).Adj
          ⟨.port (idxOf i) l0, hl0'⟩ ⟨.pair q, hq_ne⟩ := by
        rw [← hl0, ← hinv, φ.map_rel_iff]; exact hadj1'
      exact hq2 ((blowup4Graph_adj_port_pair b (idxOf i) l0 q).mp hadj2')
    subst hj; exact ⟨l, hl, hjl⟩
  have hidx_inj : Function.Injective idxOf := by
    intro i₁ i₂ hEq
    by_contra hne
    obtain ⟨q, hq_ne, hq1, hq2⟩ := hdist_v₀ i₁ i₂ hne
    obtain ⟨q', hq', hq'_eq⟩ := hpair_map q hq_ne
    let k1 : Fin (a i₁) := ⟨0, by have := ha i₁; omega⟩
    let k2 : Fin (a i₂) := ⟨0, by have := ha i₂; omega⟩
    obtain ⟨l1, hl1', hl1⟩ := hsame_idx i₁ k1
    obtain ⟨l2, hl2', hl2⟩ := hsame_idx i₂ k2
    have h1 : ((blowup4Graph b).induce {w | some w ≠ w₀}).Adj
        ⟨.port (idxOf i₁) l1, hl1'⟩ ⟨.pair q', hq'⟩ := by
      rw [← hl1, ← hq'_eq, φ.map_rel_iff]; exact (blowup4Graph_adj_port_pair a i₁ k1 q).mpr hq1
    have h2 : ((blowup4Graph b).induce {w | some w ≠ w₀}).Adj
        ⟨.port (idxOf i₂) l2, hl2'⟩ ⟨.pair q', hq'⟩ :=
      (blowup4Graph_adj_port_pair b (idxOf i₂) l2 q').mpr
        (by rw [← hEq]; exact (blowup4Graph_adj_port_pair b (idxOf i₁) l1 q').mp h1)
    have h2' : ((blowup4Graph a).induce {u | some u ≠ v₀}).Adj
        ⟨.port i₂ k2, hv₀_port i₂ k2⟩ ⟨.pair q, hq_ne⟩ := by
      rw [← φ.map_rel_iff, hl2, hq'_eq]; exact h2
    exact hq2 ((blowup4Graph_adj_port_pair a i₂ k2 q).mp h2')
  let τ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective idxOf ((Fintype.bijective_iff_injective_and_card idxOf).mpr ⟨hidx_inj, rfl⟩)
  have hsizes : ∀ i : Fin 4, a i = b (τ i) := by
    intro i
    let S1 : Finset {u : Blowup4Vertex a // some u ≠ v₀} :=
      Finset.univ.image fun k : Fin (a i) ↦ ⟨.port i k, hv₀_port i k⟩
    let S2 : Finset {w : Blowup4Vertex b // some w ≠ w₀} :=
      Finset.univ.image fun l : Fin (b (τ i)) ↦ ⟨.port (τ i) l, hw₀_port (τ i) l⟩
    have hS1 : S1.card = a i := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hS2 : S2.card = b (τ i) := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    have hmap_S1 : S1.image φ = S2 := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, S1, S2]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        obtain ⟨l, _, h⟩ := hsame_idx i k; exact ⟨l, h.symm⟩
      · rintro ⟨l, rfl⟩
        have hle : (((blowup4Graph a).induce {u | some u ≠ v₀}).neighborSet
            (φ.symm ⟨.port (τ i) l, hw₀_port (τ i) l⟩)).ncard ≤ 3 := by
          rw [ncard_neighborSet_eq_of_iso φ.symm]
          exact (hncard_le3 hb w₀ _).mpr ⟨τ i, l, rfl⟩
        obtain ⟨i', k', hik'⟩ :=
          (hncard_le3 ha v₀ (φ.symm ⟨.port (τ i) l, hw₀_port (τ i) l⟩)).mp hle
        have hinv : φ.symm ⟨.port (τ i) l, hw₀_port (τ i) l⟩ = ⟨.port i' k', hv₀_port i' k'⟩ :=
          Subtype.ext hik'
        obtain ⟨l', _, h'⟩ := hsame_idx i' k'
        have heq : φ (φ.symm ⟨.port (τ i) l, hw₀_port (τ i) l⟩) =
            ⟨.port (τ i) l, hw₀_port (τ i) l⟩ := φ.apply_symm_apply _
        rw [hinv, h'] at heq
        have hi' : i' = i := hidx_inj (Blowup4Vertex.port.inj (Subtype.ext_iff.mp heq)).1
        subst hi'
        refine ⟨⟨.port i' k', hv₀_port i' k'⟩, ⟨k', rfl⟩, ?_⟩
        rw [← hinv, φ.apply_symm_apply]
    rw [← hS1, ← hS2, ← hmap_S1, Finset.card_image_of_injective _ φ.injective]
  have hpair_exact : ∀ q (hq : some (.pair q) ≠ v₀),
      ∃ hq', φ ⟨.pair q, hq⟩ = ⟨.pair (pairMap τ q), hq'⟩ := fun q hq ↦ by
    obtain ⟨q', hq', hq'_eq⟩ := hpair_map q hq
    have hmem : ∀ j : Fin 4, j ∈ q'.1 ↔ j ∈ (pairMap τ q).1 := fun j ↦ by
      obtain ⟨i, rfl⟩ : ∃ i : Fin 4, τ i = j := ⟨τ⁻¹ j, τ.apply_symm_apply j⟩
      let k : Fin (a i) := ⟨0, by have := ha i; omega⟩
      obtain ⟨l, _, hlk⟩ := hsame_idx i k
      have h1 : τ i ∈ q'.1 ↔ ((blowup4Graph b).induce {w | some w ≠ w₀}).Adj
          (φ ⟨.port i k, hv₀_port i k⟩) (φ ⟨.pair q, hq⟩) := by
        rw [hlk, hq'_eq]; exact (blowup4Graph_adj_port_pair b (idxOf i) l q').symm
      rw [h1, φ.map_rel_iff]
      change (blowup4Graph a).Adj (.port i k) (.pair q) ↔ τ i ∈ q.1.map τ
      rw [blowup4Graph_adj_port_pair, Sym2.mem_map]
      exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨r, hr, hri⟩ ↦ (τ.injective hri) ▸ hr⟩
    have hqq' : q' = pairMap τ q := pair4_ext_mem hmem
    subst hqq'; exact ⟨hq', hq'_eq⟩
  have hsel_exists : ∃ s₀ : Fin 6, ∃ hs₀ : some (.sel s₀) ≠ v₀,
      ∃ s' : Fin 6, ∃ hs' : some (.sel s') ≠ w₀,
        φ ⟨.sel s₀, hs₀⟩ = ⟨.sel s', hs'⟩ ∧
          (∀ q : Pair4, (blowup4Graph a).Adj (.sel s₀) (.pair q) → some (.pair q) ≠ v₀) ∧
          (∀ q' : Pair4, (blowup4Graph b).Adj (.sel s') (.pair q') → some (.pair q') ≠ w₀) := by
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨q₀, q₀', rfl, rfl⟩ | ⟨s₀, s₀', rfl, rfl⟩
    · have hdeg : 7 ≤ (((blowup4Graph b).induce {w | some w ≠ none}).neighborSet
          (φ ⟨.sel 2, by simp⟩)).ncard ∧
          (((blowup4Graph b).induce {w | some w ≠ none}).neighborSet
            (φ ⟨.sel 2, by simp⟩)).ncard ≤ 8 := by
        rw [ncard_neighborSet_eq_of_iso φ, ncard_neighborSet_induce_opt_eq none ⟨.sel 2, by simp⟩]
        dsimp only; rw [ncard_neighborSet_blowup4_sel]; omega
      obtain ⟨s', hs'⟩ := (hncard_sel_range hb none _).mp hdeg
      exact ⟨2, by simp, s', by simp, Subtype.ext hs', fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · have hpair_nmem : ∀ q : Pair4, ∃ s₀ : Fin 6, q.1 ∉ selEdges s₀ := by
        intro q; revert q; decide
      obtain ⟨s₀, hs₀⟩ := hpair_nmem q₀
      have hdeg8 : (((blowup4Graph b).induce {w | some w ≠ some (.pair q₀')}).neighborSet
          (φ ⟨.sel s₀, by simp⟩)).ncard = 8 := by
        rw [ncard_neighborSet_eq_of_iso φ,
          ncard_neighborSet_induce_opt_eq (some (.pair q₀)) ⟨.sel s₀, by simp⟩]
        dsimp only
        have hnadj : ¬ (blowup4Graph a).Adj (.sel s₀) (.pair q₀) := by
          rw [blowup4Graph_adj_sel_pair]; exact hs₀
        rw [ite_eq_right hnadj, ncard_neighborSet_blowup4_sel]
      obtain ⟨s', hs'⟩ := (hncard_sel_range hb (some (.pair q₀'))
        (φ ⟨.sel s₀, by simp⟩)).mp (by omega)
      have hs'_nadj : q₀'.1 ∉ selEdges s' := fun hmem ↦ by
        have h8' : (((blowup4Graph b).induce {w | some w ≠ some (.pair q₀')}).neighborSet
            ⟨.sel s', by simp⟩).ncard = 8 := by
          have hsub : φ ⟨.sel s₀, by simp⟩ = ⟨.sel s', by simp⟩ := Subtype.ext hs'
          rwa [← hsub]
        rw [ncard_neighborSet_induce_opt_eq (some (.pair q₀')) ⟨.sel s', by simp⟩] at h8'
        dsimp only at h8'
        have hadj_b : (blowup4Graph b).Adj (.sel s') (.pair q₀') :=
          (blowup4Graph_adj_sel_pair b s' q₀').mpr hmem
        rw [ite_eq_left hadj_b, ncard_neighborSet_blowup4_sel] at h8'
        omega
      refine ⟨s₀, by simp, s', by simp, Subtype.ext hs', ?_, ?_⟩
      · intro p hadj hp
        have hp' : Blowup4Vertex.pair p = Blowup4Vertex.pair q₀ := Option.some.inj hp
        rw [Blowup4Vertex.pair.inj hp'] at hadj
        exact hs₀ ((blowup4Graph_adj_sel_pair a s₀ q₀).mp hadj)
      · intro p' hadj hp'
        have hp'' : Blowup4Vertex.pair p' = Blowup4Vertex.pair q₀' := Option.some.inj hp'
        rw [Blowup4Vertex.pair.inj hp''] at hadj
        exact hs'_nadj ((blowup4Graph_adj_sel_pair b s' q₀').mp hadj)
    · let s₁ : Fin 6 := if s₀ = 0 then 1 else 0
      have hs₁_ne : Blowup4Vertex.sel (a := a) s₁ ≠ Blowup4Vertex.sel s₀ := by
        intro h; have h1 := Blowup4Vertex.sel.inj h
        dsimp [s₁] at h1; split_ifs at h1 <;> simp_all
      have hs₁_opt : some (Blowup4Vertex.sel (a := a) s₁) ≠ some (.sel s₀) :=
        fun h ↦ hs₁_ne (Option.some.inj h)
      have hdeg : 7 ≤ (((blowup4Graph b).induce {w | some w ≠ some (.sel s₀')}).neighborSet
          (φ ⟨.sel s₁, hs₁_opt⟩)).ncard ∧
          (((blowup4Graph b).induce {w | some w ≠ some (.sel s₀')}).neighborSet
            (φ ⟨.sel s₁, hs₁_opt⟩)).ncard ≤ 8 := by
        rw [ncard_neighborSet_eq_of_iso φ,
          ncard_neighborSet_induce_opt_eq (some (.sel s₀)) ⟨.sel s₁, hs₁_opt⟩]
        dsimp only
        rw [ncard_neighborSet_blowup4_sel]
        split_ifs <;> omega
      obtain ⟨s', hs'⟩ := (hncard_sel_range hb (some (.sel s₀')) _).mp hdeg
      have hs'_opt : some (Blowup4Vertex.sel (a := b) s') ≠ some (.sel s₀') := by
        have := (φ ⟨.sel s₁, hs₁_opt⟩).2; rwa [hs'] at this
      exact ⟨s₁, hs₁_opt, s', hs'_opt, Subtype.ext hs', fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  obtain ⟨s₀, hs₀, s', hs', hφ_sel, hq_ok, hq'_ok⟩ := hsel_exists
  have himg : (selEdges s₀).image (Sym2.map τ) = selEdges s' := by
    ext e; rw [Finset.mem_image]
    constructor
    · rintro ⟨e0, he0, rfl⟩
      have hnd : ¬ e0.IsDiag :=
        (by decide : ∀ s : Fin 6, ∀ x ∈ selEdges s, ¬ x.IsDiag) s₀ e0 he0
      let q : Pair4 := ⟨e0, hnd⟩
      have hadj_a : (blowup4Graph a).Adj (.sel s₀) (.pair q) :=
        (blowup4Graph_adj_sel_pair a s₀ q).mpr he0
      have hq_ne : some (.pair q) ≠ v₀ := hq_ok q hadj_a
      obtain ⟨hq', hq'_eq⟩ := hpair_exact q hq_ne
      have hadj' : ((blowup4Graph b).induce {w | some w ≠ w₀}).Adj
          (φ ⟨.sel s₀, hs₀⟩) (φ ⟨.pair q, hq_ne⟩) := φ.map_rel_iff.mpr hadj_a
      rw [hφ_sel, hq'_eq] at hadj'
      exact (blowup4Graph_adj_sel_pair b s' (pairMap τ q)).mp hadj'
    · intro he
      have hnd : ¬ e.IsDiag :=
        (by decide : ∀ s : Fin 6, ∀ x ∈ selEdges s, ¬ x.IsDiag) s' e he
      let q' : Pair4 := ⟨e, hnd⟩
      have hadj_b : (blowup4Graph b).Adj (.sel s') (.pair q') :=
        (blowup4Graph_adj_sel_pair b s' q').mpr he
      have hq'_ne : some (.pair q') ≠ w₀ := hq'_ok q' hadj_b
      obtain ⟨q₁, hq₁, hq₁_eq⟩ := hpair_inv q' hq'_ne
      obtain ⟨_, hq₁'_eq⟩ := hpair_exact q₁ hq₁
      have hφ_eq : φ ⟨.pair q₁, hq₁⟩ = ⟨.pair q', hq'_ne⟩ := by rw [← hq₁_eq, φ.apply_symm_apply]
      have hpair_eq : pairMap τ q₁ = q' := by
        rw [hq₁'_eq] at hφ_eq
        exact Blowup4Vertex.pair.inj (Subtype.ext_iff.mp hφ_eq)
      have hadj' : ((blowup4Graph b).induce {w | some w ≠ w₀}).Adj
          (φ ⟨.sel s₀, hs₀⟩) (φ ⟨.pair q₁, hq₁⟩) := by rw [hφ_sel, hφ_eq]; exact hadj_b
      exact ⟨q₁.1, (blowup4Graph_adj_sel_pair a s₀ q₁).mp (φ.map_rel_iff.mp hadj'),
        congrArg Subtype.val hpair_eq⟩
  have hsign : Equiv.Perm.sign τ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
    · exact h1
    · obtain ⟨s'', hs''⟩ := image_perm_selEdges_of_sign_neg_one hm1 s₀
      exact False.elim (selEdges_ne_oddSelEdges s' s'' (himg.symm.trans hs''))
  exact ⟨τ, hsign, hsizes⟩

/-- When every port class has size at least `14`, two 4-port blowups `blowup4Graph a` and
`blowup4Graph b` are isomorphic if and only if an even permutation `τ` satisfies `a i = b (τ i)`
for all `i`. -/
theorem blowup4_iso_iff {a b : Fin 4 → ℕ} (ha : ∀ i, 14 ≤ a i) (hb : ∀ i, 14 ≤ b i) :
    Nonempty (blowup4Graph a ≃g blowup4Graph b) ↔
      ∃ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 ∧ ∀ i : Fin 4, a i = b (τ i) := by
  constructor
  · rintro ⟨φ⟩
    let isoA : blowup4Graph a ≃g (blowup4Graph a).induce {u | some u ≠ none} :=
      { toFun := fun u ↦ ⟨u, by simp⟩, invFun := fun u ↦ u.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by intro x y; rfl }
    let isoB : blowup4Graph b ≃g (blowup4Graph b).induce {w | some w ≠ none} :=
      { toFun := fun w ↦ ⟨w, by simp⟩, invFun := fun w ↦ w.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by intro x y; rfl }
    exact blowup4_iso_parity_core ha hb none none (Or.inl ⟨rfl, rfl⟩)
      (isoA.symm.trans (φ.trans isoB))
  · rintro ⟨τ, hτ, hab⟩; exact ⟨blowup4IsoOfPerm hτ hab⟩

end Papers.arxiv_2608_11930
