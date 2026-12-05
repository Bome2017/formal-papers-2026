module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Set-Valued Quiver Representations and Eventual Constancy

Formalizes Section 2.4 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`).

## Main declarations

- `IsQuiverSuccessor`, `IsQuiverSuccessorClosed`, `IsSinkless`, `HasLongPaths`,
  `QuiverNonterminal`, `hasLongPaths_tfae`, `quiverAdjMatrix`, `quiverInDeg`: quiver assumptions,
  cyclic-ancestor equivalence, adjacency matrix, and in-degree.
- `RepVertex`, `fiber`, `SetRep`, `Subquiver`, `RepOn`: disjoint-union vertices $\overline V$,
  fibers $U_a$, set-valued representations, path evaluation, subrepresentations, and subquivers.
- `IsClosedUnder`, `StabilizesIn`, `stabilizingReps`, `transversals`, `IsEventuallyConstant`,
  `eventuallyConstantRepsOn`, `eventuallyConstantReps`: stabilization, $|U| - |S|$ bound,
  transversals, redundancy of closure, and uniqueness of the stabilizing transversal.

## Source correspondence

- `main.tex`: Section 2.4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Matrix Papers.arxiv_2606_16956

/-! ### Quiver Assumptions, Paths, and Adjacency Matrix -/

section QuiverAssumptions

/-- Vertex `b` is a successor of `a` if there is a positive-length path from `a` to `b`. -/
def IsQuiverSuccessor {Q₀ : Type*} [Quiver Q₀] (a b : Q₀) : Prop :=
  ∃ p : Quiver.Path a b, 0 < p.length

theorem isQuiverSuccessor_def {Q₀ : Type*} [Quiver Q₀] (a b : Q₀) :
    IsQuiverSuccessor a b = ∃ p : Quiver.Path a b, 0 < p.length := rfl

@[simp, grind =] theorem isQuiverSuccessor_iff {Q₀ : Type*} [Quiver Q₀] {a b : Q₀} :
    IsQuiverSuccessor a b ↔ ∃ p : Quiver.Path a b, 0 < p.length := Iff.rfl

/-- A subset `X` of quiver vertices is closed under successors. -/
def IsQuiverSuccessorClosed {Q₀ : Type*} [Quiver Q₀] (X : Finset Q₀) : Prop :=
  ∀ a ∈ X, ∀ b, IsQuiverSuccessor a b → b ∈ X

theorem isQuiverSuccessorClosed_def {Q₀ : Type*} [Quiver Q₀] (X : Finset Q₀) :
    IsQuiverSuccessorClosed X = ∀ a ∈ X, ∀ b, IsQuiverSuccessor a b → b ∈ X := rfl

theorem isQuiverSuccessorClosed_iff_arrow {Q₀ : Type*} [Quiver Q₀] {X : Finset Q₀} :
    IsQuiverSuccessorClosed X ↔ ∀ a ∈ X, ∀ b, Nonempty (a ⟶ b) → b ∈ X := by
  refine ⟨fun h a ha b ⟨e⟩ ↦ h a ha b ⟨e.toPath, by simp⟩, fun h _ ha _ ⟨p, hp⟩ ↦ ?_⟩
  have aux : ∀ {c d : Q₀} (q : Quiver.Path c d), 0 < q.length → c ∈ X → d ∈ X := by
    intro c d q hq hc
    induction q with
    | nil => simp at hq
    | @cons y _ q' e ih =>
      rcases Nat.eq_zero_or_pos q'.length with h0 | hpos
      · exact h y (Quiver.Path.eq_of_length_zero q' h0 ▸ hc) _ ⟨e⟩
      · exact h y (ih hpos) _ ⟨e⟩
  exact aux p hp ha

/-- A quiver has no sinks if every vertex has at least one outgoing arrow. -/
def IsSinkless (Q₀ : Type*) [Quiver Q₀] : Prop := ∀ a : Q₀, ∃ b : Q₀, Nonempty (a ⟶ b)

theorem isSinkless_def (Q₀ : Type*) [Quiver Q₀] :
    IsSinkless Q₀ = ∀ a : Q₀, ∃ b : Q₀, Nonempty (a ⟶ b) := rfl

theorem isSinkless_iff_forall_exists_path {Q₀ : Type*} [Quiver Q₀] :
    IsSinkless Q₀ ↔ ∀ a : Q₀, ∃ b : Q₀, IsQuiverSuccessor a b := by
  refine ⟨fun h a ↦ let ⟨b, ⟨e⟩⟩ := h a; ⟨b, e.toPath, by simp⟩, fun h a ↦ ?_⟩
  obtain ⟨_, p, hp⟩ := h a
  obtain ⟨c, e, _, _, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).1 hp.ne'
  exact ⟨c, ⟨e⟩⟩

/-- Every vertex in `Q₀` is the target of a path of length at least `|Q₀|`. -/
def HasLongPaths (Q₀ : Type*) [Fintype Q₀] [Quiver Q₀] : Prop :=
  ∀ b : Q₀, ∃ (a : Q₀) (p : Quiver.Path a b), Fintype.card Q₀ ≤ p.length

theorem hasLongPaths_def (Q₀ : Type*) [Fintype Q₀] [Quiver Q₀] :
    HasLongPaths Q₀ =
      ∀ b : Q₀, ∃ (a : Q₀) (p : Quiver.Path a b), Fintype.card Q₀ ≤ p.length := rfl

/-- Standing hypothesis on a finite quiver: no sinks and incoming paths of length `≥ |Q₀|`. -/
structure QuiverNonterminal (Q₀ : Type*) [Fintype Q₀] [Quiver Q₀] : Prop where
  /-- Every vertex has at least one outgoing arrow. -/
  no_sink : IsSinkless Q₀
  /-- Every vertex is the target of a path of length at least `|Q₀|`. -/
  long_path : HasLongPaths Q₀

/-- Iterate a closed quiver path `n` times. -/
def pathPow {Q₀ : Type*} [Quiver Q₀] {c : Q₀} (cyc : Quiver.Path c c) : ℕ → Quiver.Path c c
  | 0 => .nil
  | n + 1 => (pathPow cyc n).comp cyc

@[simp]
theorem length_pathPow {Q₀ : Type*} [Quiver Q₀] {c : Q₀} (cyc : Quiver.Path c c) (n : ℕ) :
    (pathPow cyc n).length = n * cyc.length := by
  induction n with | zero => simp [pathPow] | succ _ ih => simp [pathPow, ih, Nat.succ_mul]

private lemma path_length_toList {Q₀ : Type*} [Quiver Q₀] {a b : Q₀} (p : Quiver.Path a b) :
    p.toList.length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

private lemma mem_toList_exists_pos_path {Q₀ : Type*} [Quiver Q₀] {a b : Q₀}
    (p : Quiver.Path a b) {z : Q₀} (hz : z ∈ p.toList) : ∃ q : Quiver.Path z b, 0 < q.length := by
  induction p with
  | nil => simp at hz
  | @cons _ _ p e ih =>
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact ⟨e.toPath, by simp⟩
    · obtain ⟨q, _⟩ := ih hz'; exact ⟨q.cons e, by simp⟩

private lemma exists_cycle_of_not_nodup {Q₀ : Type*} [Quiver Q₀] {a : Q₀} :
    ∀ {b : Q₀} (p : Quiver.Path a b), ¬ (b :: p.toList).Nodup →
      ∃ (c : Q₀) (cyc : Quiver.Path c c), Nonempty (Quiver.Path c b) ∧ 0 < cyc.length
  | _, .nil, h => by simp at h
  | b, .cons (b := c) p e, h => by
    rw [Quiver.Path.toList, List.nodup_cons, List.mem_cons] at h
    by_cases hbc : b = c
    · cases hbc; exact ⟨b, e.toPath, ⟨.nil⟩, by simp⟩
    · by_cases hmem : b ∈ p.toList
      · obtain ⟨r, _⟩ := mem_toList_exists_pos_path p hmem
        exact ⟨b, r.cons e, ⟨.nil⟩, by simp⟩
      · obtain ⟨d, cyc, q, hc⟩ :=
          exists_cycle_of_not_nodup p fun hnd ↦ h ⟨not_or.2 ⟨hbc, hmem⟩, hnd⟩
        exact ⟨d, cyc, ⟨q.some.cons e⟩, hc⟩

/-- For a finite quiver, having incoming paths of length `≥ |Q₀|`, having arbitrarily long
incoming paths, and every vertex descending from a directed cycle are equivalent. -/
theorem hasLongPaths_tfae (Q₀ : Type*) [Fintype Q₀] [Quiver Q₀] :
    List.TFAE
      [ HasLongPaths Q₀,
        ∀ (n : ℕ) (b : Q₀), ∃ (a : Q₀) (p : Quiver.Path a b), n ≤ p.length,
        ∀ b : Q₀, ∃ (c : Q₀) (cyc : Quiver.Path c c) (_p : Quiver.Path c b),
          0 < cyc.length ] := by
  tfae_have 1 → 3 := fun h b ↦ by
    obtain ⟨a, p, hp⟩ := h b
    obtain ⟨c, cyc, ⟨q⟩, hcyc⟩ := exists_cycle_of_not_nodup p fun hnd ↦ by
      have hlen := hnd.length_le_card
      simp only [List.length_cons, path_length_toList] at hlen; omega
    exact ⟨c, cyc, q, hcyc⟩
  tfae_have 3 → 2 := fun h n b ↦ by
    obtain ⟨c, cyc, p, hcyc⟩ := h b
    refine ⟨c, (pathPow cyc n).comp p, ?_⟩
    simp only [Quiver.Path.length_comp, length_pathPow]
    have hmul : n ≤ n * cyc.length := Nat.le_mul_of_pos_right n hcyc; omega
  tfae_have 2 → 1 := fun h b ↦ h (Fintype.card Q₀) b
  tfae_finish

theorem QuiverNonterminal.exists_path_length_ge {Q₀ : Type*} [Fintype Q₀] [Quiver Q₀]
    (hQ : QuiverNonterminal Q₀) (n : ℕ) (b : Q₀) :
    ∃ (a : Q₀) (p : Quiver.Path a b), n ≤ p.length := by
  have h : HasLongPaths Q₀ ↔
      ∀ (n : ℕ) (b : Q₀), ∃ (a : Q₀) (p : Quiver.Path a b), n ≤ p.length :=
    (hasLongPaths_tfae Q₀).out 1 2
  exact h.1 hQ.long_path n b

theorem QuiverNonterminal.exists_cycle_path {Q₀ : Type*} [Fintype Q₀] [Quiver Q₀]
    (hQ : QuiverNonterminal Q₀) (b : Q₀) :
    ∃ (c : Q₀) (cyc : Quiver.Path c c) (_p : Quiver.Path c b), 0 < cyc.length := by
  have h : HasLongPaths Q₀ ↔
      ∀ b : Q₀, ∃ (c : Q₀) (cyc : Quiver.Path c c) (_p : Quiver.Path c b), 0 < cyc.length :=
    (hasLongPaths_tfae Q₀).out 1 3
  exact h.1 hQ.long_path b

/-- Adjacency matrix $\mathsf{A}(Q) \in \mathbb{Z}^{Q_0 \times Q_0}$ whose `(b, a)` entry is the
number of arrows from `a` to `b`. -/
def quiverAdjMatrix (Q₀ : Type*) [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)] : Matrix Q₀ Q₀ ℤ :=
  Matrix.of fun b a ↦ (Fintype.card (a ⟶ b) : ℤ)

theorem quiverAdjMatrix_def (Q₀ : Type*) [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)] :
    quiverAdjMatrix Q₀ = Matrix.of fun b a ↦ (Fintype.card (a ⟶ b) : ℤ) := rfl

@[simp] theorem quiverAdjMatrix_apply {Q₀ : Type*} [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    (b a : Q₀) : quiverAdjMatrix Q₀ b a = (Fintype.card (a ⟶ b) : ℤ) := rfl

theorem quiverAdjMatrix_nonneg {Q₀ : Type*} [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    (b a : Q₀) : 0 ≤ quiverAdjMatrix Q₀ b a := Int.natCast_nonneg _

/-- In-degree $d_{\mathrm{in}}^Q(b)$ of a vertex `b` in `Q₀`. -/
def quiverInDeg (Q₀ : Type*) [Fintype Q₀] [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    (b : Q₀) : ℕ := ∑ a : Q₀, Fintype.card (a ⟶ b)

theorem quiverInDeg_def (Q₀ : Type*) [Fintype Q₀] [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    (b : Q₀) : quiverInDeg Q₀ b = ∑ a : Q₀, Fintype.card (a ⟶ b) := rfl

theorem quiverAdjMatrix_mulVec_one {Q₀ : Type*} [Fintype Q₀] [Quiver Q₀]
    [∀ a b : Q₀, Fintype (a ⟶ b)] (b : Q₀) :
    (quiverAdjMatrix Q₀ *ᵥ (fun _ : Q₀ ↦ (1 : ℤ))) b = (quiverInDeg Q₀ b : ℤ) := by
  simp [Matrix.mulVec_apply_eq_sum, quiverInDeg]

end QuiverAssumptions

/-! ### Vertices `RepVertex`, Fibers, Set-Valued Representations, and Stabilization -/

section RepVertices

/-- Vertex of the ambient representation graph $G(Q)$, representing an element of
$\overline V = \coprod_{a \in Q_0} V_a$. -/
@[ext]
structure RepVertex {Q₀ : Type*} (V : Q₀ → Type*) where
  /-- The quiver vertex $a \in Q_0$. -/
  vertex : Q₀
  /-- The element in the fiber $V_a$. -/
  elem : V vertex

private lemma repVertex_mk_eq {Q₀ : Type*} {V : Q₀ → Type*} {a b : Q₀} {x : V a} {y : V b}
    (h : (⟨a, x⟩ : RepVertex V) = ⟨b, y⟩) : ∃ hab : a = b, hab ▸ x = y := by
  cases h; exact ⟨rfl, rfl⟩

/-- Canonical equivalence between `RepVertex V` and `Σ a : Q₀, V a`. -/
def repVertexEquivSigma {Q₀ : Type*} (V : Q₀ → Type*) : RepVertex V ≃ Σ a : Q₀, V a where
  toFun u := ⟨u.vertex, u.elem⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqRepVertex {Q₀ : Type*} [DecidableEq Q₀] {V : Q₀ → Type*}
    [∀ a, DecidableEq (V a)] : DecidableEq (RepVertex V) :=
  Equiv.decidableEq (repVertexEquivSigma V)

instance instFintypeRepVertex {Q₀ : Type*} [Fintype Q₀] {V : Q₀ → Type*}
    [∀ a, Fintype (V a)] : Fintype (RepVertex V) :=
  Fintype.ofEquiv (Σ a : Q₀, V a) (repVertexEquivSigma V).symm

/-- Ambient quiver structure on $\overline V$ defining $G(Q)$. -/
instance instQuiverRepVertex {Q₀ : Type*} [Quiver Q₀] (V : Q₀ → Type*) :
    Quiver (RepVertex V) where
  Hom u v := u.vertex ⟶ v.vertex

instance instFintypeRepVertexHom {Q₀ : Type*} [Quiver Q₀] {V : Q₀ → Type*}
    [∀ a b : Q₀, Fintype (a ⟶ b)] (u v : RepVertex V) : Fintype (u ⟶ v) :=
  ‹∀ a b : Q₀, Fintype (a ⟶ b)› u.vertex v.vertex

instance instDecidableEqRepVertexHom {Q₀ : Type*} [Quiver Q₀] {V : Q₀ → Type*}
    [∀ a b : Q₀, DecidableEq (a ⟶ b)] (u v : RepVertex V) : DecidableEq (u ⟶ v) :=
  ‹∀ a b : Q₀, DecidableEq (a ⟶ b)› u.vertex v.vertex

section FiberAPI

variable {Q₀ : Type*} [DecidableEq Q₀] {V : Q₀ → Type*}
variable [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- The fiber $U_a = U \cap V_a$ of a subset $U \subseteq \overline V$ over $a \in Q_0$. -/
def fiber (U : Finset (RepVertex V)) (a : Q₀) : Finset (V a) :=
  Finset.univ.filter fun v ↦ (⟨a, v⟩ : RepVertex V) ∈ U
theorem fiber_def (U : Finset (RepVertex V)) (a : Q₀) :
    fiber U a = Finset.univ.filter fun v ↦ (⟨a, v⟩ : RepVertex V) ∈ U := rfl
@[simp, grind =] theorem mem_fiber {U : Finset (RepVertex V)} {a : Q₀} {v : V a} :
    v ∈ fiber U a ↔ (⟨a, v⟩ : RepVertex V) ∈ U := by simp [fiber]
@[simp] theorem fiber_univ [Fintype Q₀] (a : Q₀) :
    fiber (Finset.univ : Finset (RepVertex V)) a = Finset.univ := by ext v; simp
@[simp] theorem fiber_empty (a : Q₀) :
    fiber (∅ : Finset (RepVertex V)) a = ∅ := by ext v; simp
@[simp] theorem fiber_sdiff (U S : Finset (RepVertex V)) (a : Q₀) :
    fiber (U \ S) a = fiber U a \ fiber S a := by ext v; simp
@[simp] theorem fiber_union (U S : Finset (RepVertex V)) (a : Q₀) :
    fiber (U ∪ S) a = fiber U a ∪ fiber S a := by ext v; simp
@[simp] theorem fiber_inter (U S : Finset (RepVertex V)) (a : Q₀) :
    fiber (U ∩ S) a = fiber U a ∩ fiber S a := by ext v; simp

theorem subset_iff_fiber_subset {S U : Finset (RepVertex V)} :
    S ⊆ U ↔ ∀ a : Q₀, fiber S a ⊆ fiber U a :=
  ⟨fun h _ _ hv ↦ mem_fiber.2 (h (mem_fiber.1 hv)),
   fun h ⟨a, _⟩ hu ↦ mem_fiber.1 (h a (mem_fiber.2 hu))⟩

theorem fiber_ext {S U : Finset (RepVertex V)} (h : ∀ a : Q₀, fiber S a = fiber U a) : S = U :=
  Finset.Subset.antisymm (subset_iff_fiber_subset.2 fun a ↦ (h a).subset)
    (subset_iff_fiber_subset.2 fun a ↦ (h a).symm.subset)

theorem ssubset_iff_fiber {S U : Finset (RepVertex V)} :
    S ⊂ U ↔ (∀ a : Q₀, fiber S a ⊆ fiber U a) ∧ ∃ a : Q₀, fiber S a ⊂ fiber U a := by
  rw [Finset.ssubset_iff_subset_ne, subset_iff_fiber_subset]
  refine ⟨fun ⟨hsub, hne⟩ ↦ ⟨hsub, ?_⟩, fun ⟨hsub, a, ha⟩ ↦ ⟨hsub, fun heq ↦ ha.ne (by rw [heq])⟩⟩
  by_contra hnot; push Not at hnot
  exact hne (fiber_ext fun a ↦ Finset.Subset.antisymm (hsub a) fun v hv ↦ by
    by_contra hnv; exact hnot a (Finset.ssubset_iff_subset_ne.2 ⟨hsub a, fun h ↦ hnv (h ▸ hv)⟩))

theorem card_eq_sum_card_fiber [Fintype Q₀] (U : Finset (RepVertex V)) :
    #U = ∑ a : Q₀, #(fiber U a) := by
  let emb (a : Q₀) : V a ↪ RepVertex V := ⟨fun v ↦ ⟨a, v⟩, fun _ _ h ↦ by cases h; rfl⟩
  have heq : U = (Finset.univ : Finset Q₀).biUnion fun a ↦ (fiber U a).map (emb a) := by
    ext ⟨a, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, mem_fiber, true_and, emb]
    exact ⟨fun h ↦ ⟨a, v, h, rfl⟩, fun ⟨_, _, hv', h⟩ ↦ by cases h; exact hv'⟩
  calc #U = #((Finset.univ : Finset Q₀).biUnion fun a ↦ (fiber U a).map (emb a)) :=
      congrArg Finset.card heq
    _ = ∑ a : Q₀, #((fiber U a).map (emb a)) := Finset.card_biUnion fun a _ b _ hab ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro x hx hy
      simp only [Finset.mem_map, emb] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩
      exact hab (congrArg RepVertex.vertex h).symm
    _ = ∑ a : Q₀, #(fiber U a) := Finset.sum_congr rfl fun a _ ↦ Finset.card_map _

theorem fiber_nonempty_iff {U : Finset (RepVertex V)} {a : Q₀} :
    (fiber U a).Nonempty ↔ ∃ v : V a, (⟨a, v⟩ : RepVertex V) ∈ U := by simp [Finset.Nonempty]

end FiberAPI

end RepVertices

section SetRepresentations

/-- A set-valued representation `W` of a quiver `Q₀`. -/
@[ext]
structure SetRep (Q₀ : Type*) [Quiver Q₀] (W : Q₀ → Type*) where
  /-- The map assigned to each arrow in `Q₀`. -/
  map : ∀ {a b : Q₀}, (a ⟶ b) → (W a → W b)

namespace SetRep

variable {Q₀ : Type*} [Quiver Q₀] {W' : Q₀ → Type*}

/-- Evaluation of a path $p$ in `Q₀` under a set-valued representation `W`. -/
def evalPath (W : SetRep Q₀ W') {a : Q₀} : ∀ {b : Q₀}, Quiver.Path a b → (W' a → W' b)
  | _, .nil => id
  | _, .cons p e => fun x ↦ W.map e (W.evalPath p x)

@[simp] theorem evalPath_nil (W : SetRep Q₀ W') {a : Q₀} (x : W' a) :
    W.evalPath (.nil : Quiver.Path a a) x = x := rfl
@[simp] theorem evalPath_cons (W : SetRep Q₀ W') {a b c : Q₀} (p : Quiver.Path a b) (e : b ⟶ c)
    (x : W' a) : W.evalPath (p.cons e) x = W.map e (W.evalPath p x) := rfl
@[simp] theorem evalPath_toPath (W : SetRep Q₀ W') {a b : Q₀} (e : a ⟶ b) (x : W' a) :
    W.evalPath e.toPath x = W.map e x := rfl
@[simp] theorem evalPath_comp (W : SetRep Q₀ W') {a b c : Q₀} (p : Quiver.Path a b)
    (q : Quiver.Path b c) (x : W' a) :
    W.evalPath (p.comp q) x = W.evalPath q (W.evalPath p x) := by
  induction q with | nil => rfl | cons _ _ ih => simp [ih]

/-- Induced subrepresentation on a family of subsets closed under all arrow maps. -/
def subrep {S : ∀ a : Q₀, Set (W' a)} (W : SetRep Q₀ W')
    (hS : ∀ {a b : Q₀} (α : a ⟶ b) (u : W' a), u ∈ S a → W.map α u ∈ S b) :
    SetRep Q₀ (fun a ↦ ↥(S a)) where
  map α u := ⟨W.map α u.1, hS α u.1 u.2⟩

/-- Pullback of a set-valued representation along a prefunctor `F : Q' ⥤q Q₀`. -/
def comap {Q' : Type*} [Quiver Q'] (F : Q' ⥤q Q₀) (W : SetRep Q₀ W') :
    SetRep Q' (fun a ↦ W' (F.obj a)) where
  map α := W.map (F.map α)

end SetRep

/-- A subquiver of `Q₀`, consisting of a subset of vertices and arrows between them. -/
@[ext]
structure Subquiver (Q₀ : Type*) [Quiver Q₀] where
  /-- The vertex subset $Q'_0 \subseteq Q_0$. -/
  verts : Set Q₀
  /-- The arrow predicate on $Q_1$. -/
  arrows : ∀ {a b : Q₀}, (a ⟶ b) → Prop
  /-- Every arrow in the subquiver has its source in `verts`. -/
  src_mem : ∀ {a b : Q₀} (e : a ⟶ b), arrows e → a ∈ verts
  /-- Every arrow in the subquiver has its target in `verts`. -/
  tgt_mem : ∀ {a b : Q₀} (e : a ⟶ b), arrows e → b ∈ verts

namespace Subquiver

/-- Vertex type of a subquiver `H`. -/
structure Vertex {Q₀ : Type*} [Quiver Q₀] (H : Subquiver Q₀) where
  /-- The underlying vertex in `Q₀`. -/
  val : Q₀
  /-- Membership in `H.verts`. -/
  mem : val ∈ H.verts

instance instQuiverVertex {Q₀ : Type*} [Quiver Q₀] (H : Subquiver Q₀) : Quiver (Vertex H) where
  Hom a b := { e : a.val ⟶ b.val // H.arrows e }

end Subquiver

/-- Restriction of a set-valued representation `W` to a subquiver `H`. -/
def SetRep.restrictQuiver {Q₀ : Type*} [Quiver Q₀] {W' : Q₀ → Type*}
    (W : SetRep Q₀ W') (H : Subquiver Q₀) :
    SetRep (Subquiver.Vertex H) (fun a ↦ W' a.val) where
  map α := W.map α.1

/-- Equivalence between `SetRep Q₀ W'` and dependent maps on `Quiver.Total Q₀`. -/
def setRepEquivTotal {Q₀ : Type*} [Quiver Q₀] {W' : Q₀ → Type*} :
    SetRep Q₀ W' ≃ ∀ e : Quiver.Total Q₀, W' e.left → W' e.right where
  toFun W e u := W.map e.hom u
  invFun f := ⟨fun {a b} α u ↦ f ⟨a, b, α⟩ u⟩
  left_inv _ := rfl
  right_inv _ := rfl

section SetRepInstances

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀] [Quiver Q₀]
variable [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]
variable {W' : Q₀ → Type*} [∀ a : Q₀, Fintype (W' a)] [∀ a : Q₀, DecidableEq (W' a)]

instance SetRep.instFintype : Fintype (SetRep Q₀ W') :=
  Fintype.ofEquiv (∀ e : Quiver.Total Q₀, W' e.left → W' e.right) setRepEquivTotal.symm
instance SetRep.instDecidableEq : DecidableEq (SetRep Q₀ W') :=
  Equiv.decidableEq setRepEquivTotal

end SetRepInstances

end SetRepresentations

section RepOnAndStability

variable {Q₀ : Type*} [Quiver Q₀] [DecidableEq Q₀]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- The type of set-valued representations $\Rep(Q, (U_a)_{a \in Q_0})$ on $U$. -/
abbrev RepOn (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (U : Finset (RepVertex V)) : Type _ := SetRep Q₀ (fun a ↦ ↥(fiber U a))

/-- Equivalence between `RepOn V U` and maps indexed by `Quiver.Total Q₀`. -/
def repOnEquivTotal (U : Finset (RepVertex V)) :
    RepOn V U ≃ ∀ e : Quiver.Total Q₀, ↥(fiber U e.left) → ↥(fiber U e.right) :=
  setRepEquivTotal

theorem card_repOn [Fintype Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    [∀ a b : Q₀, DecidableEq (a ⟶ b)] (U : Finset (RepVertex V)) :
    Fintype.card (RepOn V U) =
      ∏ e : Quiver.Total Q₀, (#(fiber U e.right)) ^ (#(fiber U e.left)) := by
  rw [Fintype.card_congr (repOnEquivTotal U), Fintype.card_pi]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]

/-- A subset `S` is closed under `W` if every arrow maps $U_a \cap S_a$ into $S_b$. -/
def IsClosedUnder {U : Finset (RepVertex V)} (S : Finset (RepVertex V)) (W : RepOn V U) :
    Prop :=
  ∀ {a b : Q₀} (α : a ⟶ b) (u : ↥(fiber U a)), u.1 ∈ fiber S a → (W.map α u).1 ∈ fiber S b

theorem isClosedUnder_def {U : Finset (RepVertex V)} (S : Finset (RepVertex V)) (W : RepOn V U) :
    IsClosedUnder S W = ∀ {a b : Q₀} (α : a ⟶ b) (u : ↥(fiber U a)),
      u.1 ∈ fiber S a → (W.map α u).1 ∈ fiber S b := rfl

theorem evalPath_mem_fiber_of_isClosedUnder {U S : Finset (RepVertex V)} {W : RepOn V U}
    (hclosed : IsClosedUnder S W) {a b : Q₀} (p : Quiver.Path a b) {u : ↥(fiber U a)}
    (hu : u.1 ∈ fiber S a) : (W.evalPath p u).1 ∈ fiber S b := by
  induction p with | nil => exact hu | cons _ e ih => exact hclosed e _ ih

/-- Induced subrepresentation on a closed subset $S \subseteq U$. -/
def RepOn.subrep {U S : Finset (RepVertex V)} (W : RepOn V U) (hSU : S ⊆ U)
    (hclosed : IsClosedUnder S W) : RepOn V S where
  map α u :=
    let y := W.map α ⟨u.1, (subset_iff_fiber_subset.1 hSU _) u.2⟩
    ⟨y.1, hclosed α ⟨u.1, (subset_iff_fiber_subset.1 hSU _) u.2⟩ u.2⟩

/-- A representation `W` on `U` stabilizes in `S` if `S` is closed under `W` and all
sufficiently long paths map `U` into `S`. -/
def StabilizesIn {U : Finset (RepVertex V)} (S : Finset (RepVertex V)) (W : RepOn V U) :
    Prop :=
  IsClosedUnder S W ∧
    ∃ l₀ : ℕ, ∀ {a b : Q₀} (p : Quiver.Path a b),
      l₀ < p.length → ∀ u : ↥(fiber U a), (W.evalPath p u).1 ∈ fiber S b

theorem stabilizesIn_def {U : Finset (RepVertex V)} (S : Finset (RepVertex V)) (W : RepOn V U) :
    StabilizesIn S W = (IsClosedUnder S W ∧ ∃ l₀ : ℕ, ∀ {a b : Q₀} (p : Quiver.Path a b),
      l₀ < p.length → ∀ u : ↥(fiber U a), (W.evalPath p u).1 ∈ fiber S b) := rfl

/-- The finite set $\EC_S(U)$ of representations on `U` that stabilize in `S`. -/
noncomputable def stabilizingReps [Fintype Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    [∀ a b : Q₀, DecidableEq (a ⟶ b)] (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] (S U : Finset (RepVertex V)) : Finset (RepOn V U) := by
  classical exact Finset.univ.filter fun W : RepOn V U ↦ StabilizesIn S W

@[simp, grind =] theorem mem_stabilizingReps [Fintype Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
    [∀ a b : Q₀, DecidableEq (a ⟶ b)] {S U : Finset (RepVertex V)} {W : RepOn V U} :
    W ∈ stabilizingReps V S U ↔ StabilizesIn S W := by
  classical simp [stabilizingReps]

private def visitedVertices {U : Finset (RepVertex V)} (W : RepOn V U) {a : Q₀}
    (u : ↥(fiber U a)) : ∀ {b : Q₀}, Quiver.Path a b → List (RepVertex V)
  | _, .nil => []
  | _, .cons (b := c) p _ => ⟨c, (W.evalPath p u).1⟩ :: visitedVertices W u p

private lemma length_visitedVertices {U : Finset (RepVertex V)} (W : RepOn V U) {a b : Q₀}
    (u : ↥(fiber U a)) (p : Quiver.Path a b) : (visitedVertices W u p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [visitedVertices, ih]

private lemma mem_visitedVertices_mem_verts {U : Finset (RepVertex V)} (W : RepOn V U) {a : Q₀}
    (u : ↥(fiber U a)) : ∀ {b : Q₀} (p : Quiver.Path a b) {x : RepVertex V},
    x ∈ visitedVertices W u p → x ∈ U
  | _, .nil, x, hx => by simp [visitedVertices] at hx
  | _, .cons p _, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact mem_fiber.1 (W.evalPath p u).2
    · exact mem_visitedVertices_mem_verts W u p hx'

private lemma mem_visitedVertices_exists_path {U : Finset (RepVertex V)} (W : RepOn V U)
    {a b : Q₀} (p : Quiver.Path a b) (u : ↥(fiber U a)) {d : Q₀} {y : ↥(fiber U d)}
    (hy : (⟨d, y.1⟩ : RepVertex V) ∈ visitedVertices W u p) :
    ∃ r : Quiver.Path d b, W.evalPath r y = W.evalPath p u := by
  induction p with
  | nil => simp [visitedVertices] at hy
  | @cons _ _ p e ih =>
    rcases List.mem_cons.1 hy with heq | hy'
    · obtain ⟨hdc, hv⟩ := repVertex_mk_eq heq
      cases hdc; exact ⟨e.toPath, by simp [Subtype.ext hv]⟩
    · obtain ⟨r, hr⟩ := ih hy'; exact ⟨r.cons e, by simp [hr]⟩

private lemma exists_fixed_cycle_of_not_nodup {U : Finset (RepVertex V)} (W : RepOn V U)
    {a : Q₀} (u : ↥(fiber U a)) : ∀ {b : Q₀} (p : Quiver.Path a b),
    ¬ ((⟨b, (W.evalPath p u).1⟩ : RepVertex V) :: visitedVertices W u p).Nodup →
    ∃ (c : Q₀) (v : ↥(fiber U c)) (cyc : Quiver.Path c c) (q : Quiver.Path c b),
      0 < cyc.length ∧ W.evalPath cyc v = v ∧ W.evalPath q v = W.evalPath p u
  | _, .nil, h => by simp [visitedVertices] at h
  | b, .cons (b := c) p e, h => by
    rw [visitedVertices, List.nodup_cons, List.mem_cons] at h
    by_cases heq_head :
        (⟨b, (W.evalPath (p.cons e) u).1⟩ : RepVertex V) = ⟨c, (W.evalPath p u).1⟩
    · obtain ⟨hbc, hv⟩ := repVertex_mk_eq heq_head; cases hbc
      have hv' : W.evalPath (p.cons e) u = W.evalPath p u := Subtype.ext hv
      exact ⟨b, W.evalPath (p.cons e) u, e.toPath, .nil, by simp,
        by rw [SetRep.evalPath_toPath, hv']; exact hv', rfl⟩
    · by_cases hmem :
          (⟨b, (W.evalPath (p.cons e) u).1⟩ : RepVertex V) ∈ visitedVertices W u p
      · obtain ⟨r, hr⟩ := mem_visitedVertices_exists_path W p u hmem
        exact ⟨b, W.evalPath (p.cons e) u, r.cons e, .nil, by simp,
          by simp only [SetRep.evalPath_cons] at hr ⊢; rw [hr], rfl⟩
      · obtain ⟨d, v, cyc, q, hcyc, hfix, hq⟩ :=
          exists_fixed_cycle_of_not_nodup W u p fun hnd ↦ h ⟨not_or.2 ⟨heq_head, hmem⟩, hnd⟩
        exact ⟨d, v, cyc, q.cons e, hcyc, hfix, by simp [hq]⟩

private lemma mem_cons_visitedVertices_sdiff {U S : Finset (RepVertex V)} {W : RepOn V U}
    (hclosed : IsClosedUnder S W) {a b : Q₀} (p : Quiver.Path a b) (u : ↥(fiber U a))
    (hnot : (W.evalPath p u).1 ∉ fiber S b) {x : RepVertex V}
    (hx : x ∈ (⟨b, (W.evalPath p u).1⟩ :: visitedVertices W u p)) : x ∈ U \ S := by
  rcases List.mem_cons.1 hx with rfl | hx'
  · exact Finset.mem_sdiff.2 ⟨mem_fiber.1 (W.evalPath p u).2, fun hs ↦ hnot (mem_fiber.2 hs)⟩
  · have hxU : x ∈ U := mem_visitedVertices_mem_verts W u p hx'
    refine Finset.mem_sdiff.2 ⟨hxU, fun hxS ↦ hnot ?_⟩
    obtain ⟨r, hr⟩ := mem_visitedVertices_exists_path W p u (y := ⟨x.elem, mem_fiber.2 hxU⟩) hx'
    exact hr ▸ evalPath_mem_fiber_of_isClosedUnder hclosed r (mem_fiber.2 hxS)

/-- Pigeonhole stabilization bound: if `S` is closed under `W`, then `W` stabilizes in `S` iff
every path of length `> #(U \ S)` maps into `S`. -/
theorem stabilizesIn_iff_card_sdiff_lt {U S : Finset (RepVertex V)} {W : RepOn V U}
    (hclosed : IsClosedUnder S W) :
    StabilizesIn S W ↔ ∀ {a b : Q₀} (p : Quiver.Path a b),
      #(U \ S) < p.length → ∀ u : ↥(fiber U a), (W.evalPath p u).1 ∈ fiber S b := by
  refine ⟨?_, fun h ↦ ⟨hclosed, #(U \ S), fun p hp u ↦ h p hp u⟩⟩
  rintro ⟨_, l₀, hl₀⟩ a b p hp u
  by_contra hnot
  have hnodup : ¬ ((⟨b, (W.evalPath p u).1⟩ : RepVertex V) ::
      visitedVertices W u p).Nodup := fun hnd ↦ by
    have hsub : (((⟨b, (W.evalPath p u).1⟩ : RepVertex V) ::
        visitedVertices W u p).toFinset) ⊆ U \ S :=
      fun _ hx ↦ mem_cons_visitedVertices_sdiff hclosed p u hnot (List.mem_toFinset.1 hx)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_cons, length_visitedVertices] at hcard; omega
  obtain ⟨c, v, cyc, q, hcyc, hfix, hq⟩ := exists_fixed_cycle_of_not_nodup W u p hnodup
  have hpow : ∀ k : ℕ, W.evalPath (pathPow cyc k) v = v := fun k ↦ by
    induction k with | zero => rfl | succ _ ih => simp [pathPow, ih, hfix]
  have hlt : l₀ < (pathPow cyc (l₀ + 1)).length := by
    rw [length_pathPow]
    have hmul : l₀ + 1 ≤ (l₀ + 1) * cyc.length := Nat.le_mul_of_pos_right _ hcyc; omega
  have hvS : v.1 ∈ fiber S c := by
    simpa [hpow (l₀ + 1)] using hl₀ (pathPow cyc (l₀ + 1)) hlt v
  exact hnot (hq ▸ evalPath_mem_fiber_of_isClosedUnder hclosed q hvS)

/-- Pigeonhole stabilization bound (`#U - #S < p.length`) when $S \subseteq U$. -/
theorem stabilizesIn_iff_card_sub_lt {U S : Finset (RepVertex V)} {W : RepOn V U}
    (hSU : S ⊆ U) (hclosed : IsClosedUnder S W) :
    StabilizesIn S W ↔ ∀ {a b : Q₀} (p : Quiver.Path a b),
      #U - #S < p.length → ∀ u : ↥(fiber U a), (W.evalPath p u).1 ∈ fiber S b := by
  rw [stabilizesIn_iff_card_sdiff_lt hclosed, Finset.card_sdiff_of_subset hSU]

end RepOnAndStability

section TransversalsAndEC

variable {Q₀ : Type*} [Fintype Q₀] [DecidableEq Q₀]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- The finite set $\mathcal{T}(V)$ of transversals of $V$. -/
def transversals (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    Finset (Finset (RepVertex V)) :=
  Finset.univ.filter fun C : Finset (RepVertex V) ↦ ∀ a : Q₀, #(fiber C a) = 1

theorem transversals_def (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    transversals V =
      Finset.univ.filter fun C : Finset (RepVertex V) ↦ ∀ a : Q₀, #(fiber C a) = 1 := rfl

@[simp, grind =] theorem mem_transversals {C : Finset (RepVertex V)} :
    C ∈ transversals V ↔ ∀ a : Q₀, #(fiber C a) = 1 := by simp [transversals]

/-- Construct a transversal from a choice function `f : ∀ a, V a`. -/
def mkTransversal (f : ∀ a : Q₀, V a) : Finset (RepVertex V) :=
  Finset.univ.image fun a : Q₀ ↦ (⟨a, f a⟩ : RepVertex V)

@[simp]
theorem fiber_mkTransversal (f : ∀ a : Q₀, V a) (a : Q₀) : fiber (mkTransversal f) a = {f a} := by
  ext v
  simp only [mem_fiber, mkTransversal, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ by cases h; rfl, fun h ↦ h ▸ ⟨a, rfl⟩⟩

theorem mkTransversal_mem_transversals (f : ∀ a : Q₀, V a) :
    mkTransversal f ∈ transversals V := by simp [mem_transversals]

/-- The unique element $c_a \in C_a$ selected by a transversal $C \in \mathcal{T}(V)$. -/
noncomputable def transversalElem {C : Finset (RepVertex V)} (hC : C ∈ transversals V)
    (a : Q₀) : V a :=
  Classical.choose (Finset.card_eq_one.1 (mem_transversals.1 hC a))

@[simp]
theorem fiber_transversal_eq_singleton {C : Finset (RepVertex V)} (hC : C ∈ transversals V)
    (a : Q₀) : fiber C a = {transversalElem hC a} :=
  Classical.choose_spec (Finset.card_eq_one.1 (mem_transversals.1 hC a))

theorem transversalElem_mem {C : Finset (RepVertex V)} (hC : C ∈ transversals V) (a : Q₀) :
    (⟨a, transversalElem hC a⟩ : RepVertex V) ∈ C := by
  rw [← mem_fiber, fiber_transversal_eq_singleton hC a]; exact Finset.mem_singleton_self _

/-- Canonical bijection between $\mathcal{T}(V)$ and $\prod_{a \in Q_0} V_a$. -/
noncomputable def transversalsEquiv (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] : ↥(transversals V) ≃ (∀ a : Q₀, V a) where
  toFun C := transversalElem C.2
  invFun f := ⟨mkTransversal f, mkTransversal_mem_transversals f⟩
  left_inv C := by
    ext ⟨a, v⟩
    rw [← mem_fiber, fiber_mkTransversal, ← mem_fiber, fiber_transversal_eq_singleton C.2 a]
  right_inv f := by
    ext a
    have hfa := fiber_transversal_eq_singleton (mkTransversal_mem_transversals f) a
    rw [fiber_mkTransversal] at hfa; exact Finset.singleton_injective hfa.symm

theorem card_transversals (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    #(transversals V) = ∏ a : Q₀, Fintype.card (V a) := by
  rw [← Fintype.card_coe, Fintype.card_congr (transversalsEquiv V), Fintype.card_pi]

theorem card_mem_transversals {C : Finset (RepVertex V)} (hC : C ∈ transversals V) :
    #C = Fintype.card Q₀ := by
  rw [card_eq_sum_card_fiber]; simp [mem_transversals.1 hC]

theorem exists_transversal_subset_iff {U : Finset (RepVertex V)} :
    (∃ C ∈ transversals V, C ⊆ U) ↔ ∀ a : Q₀, 1 ≤ #(fiber U a) := by
  constructor
  · rintro ⟨C, hC, hCU⟩ a
    have h1 := mem_transversals.1 hC a
    have hle := Finset.card_le_card (subset_iff_fiber_subset.1 hCU a); omega
  · intro h
    have hex : ∀ a : Q₀, ∃ v : V a, (⟨a, v⟩ : RepVertex V) ∈ U := fun a ↦
      let ⟨v, hv⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (h a))
      ⟨v, mem_fiber.1 hv⟩
    choose f hf using hex
    refine ⟨mkTransversal f, mkTransversal_mem_transversals f,
      subset_iff_fiber_subset.2 fun a ↦ ?_⟩
    rw [fiber_mkTransversal, Finset.singleton_subset_iff, mem_fiber]; exact hf a

section ECWithQuiver

variable [Quiver Q₀]

/-- A representation `W` on `U` is eventually constant if it stabilizes in a transversal
contained in `U`. -/
def IsEventuallyConstant {U : Finset (RepVertex V)} (W : RepOn V U) : Prop :=
  ∃ C ∈ transversals V, C ⊆ U ∧ StabilizesIn C W

theorem isEventuallyConstant_def {U : Finset (RepVertex V)} (W : RepOn V U) :
    IsEventuallyConstant W = ∃ C ∈ transversals V, C ⊆ U ∧ StabilizesIn C W := rfl

section ECFinsets

variable [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]

/-- The finite set $\EC(U)$ of eventually constant representations on `U`. -/
noncomputable def eventuallyConstantRepsOn (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] (U : Finset (RepVertex V)) : Finset (RepOn V U) := by
  classical exact Finset.univ.filter IsEventuallyConstant

@[simp, grind =]
theorem mem_eventuallyConstantRepsOn {U : Finset (RepVertex V)} {W : RepOn V U} :
    W ∈ eventuallyConstantRepsOn V U ↔ IsEventuallyConstant W := by
  classical simp [eventuallyConstantRepsOn]

/-- The finite set $\EC$ of eventually constant representations on $\overline V$. -/
noncomputable def eventuallyConstantReps (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] : Finset (RepOn V Finset.univ) :=
  eventuallyConstantRepsOn V Finset.univ

@[simp, grind =]
theorem mem_eventuallyConstantReps {W : RepOn V Finset.univ} :
    W ∈ eventuallyConstantReps V ↔ ∃ C ∈ transversals V, StabilizesIn C W := by
  simp [eventuallyConstantReps, IsEventuallyConstant]

end ECFinsets

/-- Redundancy of closure for transversals under `QuiverNonterminal`. -/
theorem isClosedUnder_of_long_paths_mem_transversal (hQ : QuiverNonterminal Q₀)
    {U C : Finset (RepVertex V)} (hC : C ∈ transversals V) (hCU : C ⊆ U)
    {W : RepOn V U} {l₀ : ℕ}
    (hl₀ : ∀ {a b : Q₀} (p : Quiver.Path a b),
      l₀ < p.length → ∀ u : ↥(fiber U a), (W.evalPath p u).1 ∈ fiber C b) :
    IsClosedUnder C W := by
  intro a b α u hu
  obtain ⟨s, p, hp⟩ := hQ.exists_path_length_ge (l₀ + 1) a
  let u₀ : ↥(fiber U s) :=
    ⟨transversalElem hC s, mem_fiber.2 (hCU (transversalElem_mem hC s))⟩
  have hpa := hl₀ p (by omega) u₀
  rw [fiber_transversal_eq_singleton hC a, Finset.mem_singleton] at hpa hu
  rw [Subtype.ext (hu.trans hpa.symm)]
  simpa using hl₀ (p.cons α) (by simp; omega) u₀

/-- Uniqueness of the stabilizing transversal under `QuiverNonterminal`. -/
theorem transversal_unique_of_stabilizesIn (hQ : QuiverNonterminal Q₀)
    {U C₁ C₂ : Finset (RepVertex V)} (hC₁ : C₁ ∈ transversals V) (hC₂ : C₂ ∈ transversals V)
    (hC₁U : C₁ ⊆ U) {W : RepOn V U} (hW₁ : StabilizesIn C₁ W) (hW₂ : StabilizesIn C₂ W) :
    C₁ = C₂ := by
  obtain ⟨_, l₁, hl₁⟩ := hW₁; obtain ⟨_, l₂, hl₂⟩ := hW₂
  refine fiber_ext fun a ↦ ?_
  obtain ⟨s, p, hp⟩ := hQ.exists_path_length_ge (max l₁ l₂ + 1) a
  let u₀ : ↥(fiber U s) :=
    ⟨transversalElem hC₁ s, mem_fiber.2 (hC₁U (transversalElem_mem hC₁ s))⟩
  have hm₁ := hl₁ p (by omega) u₀; have hm₂ := hl₂ p (by omega) u₀
  rw [fiber_transversal_eq_singleton hC₁ a, Finset.mem_singleton] at hm₁
  rw [fiber_transversal_eq_singleton hC₂ a, Finset.mem_singleton] at hm₂
  rw [fiber_transversal_eq_singleton hC₁ a, fiber_transversal_eq_singleton hC₂ a, ← hm₁, ← hm₂]

section ECDecidable

variable [∀ a b : Q₀, Fintype (a ⟶ b)] [∀ a b : Q₀, DecidableEq (a ⟶ b)]

theorem stabilizingReps_pairwiseDisjoint_transversals (hQ : QuiverNonterminal Q₀)
    (U : Finset (RepVertex V)) :
    ((transversals V).filter (· ⊆ U) : Set (Finset (RepVertex V))).PairwiseDisjoint
      (fun C ↦ stabilizingReps V C U) := by
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [Finset.mem_coe, Finset.mem_filter] at hC₁ hC₂
  rw [Function.onFun, Finset.disjoint_left]
  intro W hW₁ hW₂; rw [mem_stabilizingReps] at hW₁ hW₂
  exact hne (transversal_unique_of_stabilizesIn hQ hC₁.1 hC₂.1 hC₁.2 hW₁ hW₂)

theorem eventuallyConstantRepsOn_eq_biUnion (U : Finset (RepVertex V)) :
    eventuallyConstantRepsOn V U =
      ((transversals V).filter (· ⊆ U)).biUnion fun C ↦ stabilizingReps V C U := by
  ext W
  simp only [mem_eventuallyConstantRepsOn, Finset.mem_biUnion, Finset.mem_filter,
    mem_stabilizingReps, isEventuallyConstant_def]
  exact ⟨fun ⟨C, hC, hCU, hW⟩ ↦ ⟨C, ⟨hC, hCU⟩, hW⟩,
    fun ⟨C, ⟨hC, hCU⟩, hW⟩ ↦ ⟨C, hC, hCU, hW⟩⟩

theorem eventuallyConstantReps_eq_biUnion (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] :
    eventuallyConstantReps V =
      (transversals V).biUnion fun C ↦ stabilizingReps V C Finset.univ := by
  rw [eventuallyConstantReps, eventuallyConstantRepsOn_eq_biUnion]; congr 1; ext C; simp

end ECDecidable

end ECWithQuiver

end TransversalsAndEC

end Papers.arxiv_2606_16956
