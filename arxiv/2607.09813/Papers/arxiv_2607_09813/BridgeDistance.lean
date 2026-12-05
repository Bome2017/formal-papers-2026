module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "Bridge
   distances for networks", arXiv:2607.09813, https://arxiv.org/abs/2607.09813. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.DirectedImmersion
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Operations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sublists

/-!
# Directed Bridges, Traversal Order, and Bridge Distance

This module formalizes the combinatorial and metric theory of directed $(a,b)$-bridges and the
bridge distance $\mu_{a,b}$ on finite multidigraphs `Q : V → V → Type*` (allowing parallel and
antiparallel arrows, and optionally loopless via `TauCeti.IsLoopless Q`) with edge lengths
`μ : TauCeti.Assignment Q ℝ≥0∞`.

## Main declarations

* `Papers.arxiv_2607_09813.IsBridge`, `Papers.arxiv_2607_09813.bridgeFinset`:
  $(a,b)$-bridges (arrows traversed by every simple $(a,b)$-path, equivalently every $(a,b)$-walk,
  equivalently disconnecting $a$ from $b$ upon deletion).
* `Papers.arxiv_2607_09813.IsBridge.arcLt_iff`, `Papers.arxiv_2607_09813.BridgeLt`,
  `Papers.arxiv_2607_09813.isStrictTotalOrder_bridgeLt`:
  all $(a,b)$-paths traverse all $(a,b)$-bridges in the same strict order.
* `Papers.arxiv_2607_09813.conductance`, `Papers.arxiv_2607_09813.bridgeDist`:
  edge conductance $\lambda_e = \mu_e^{-1}$ in $\mathbb{R}_{\ge 0}\infty$ and the bridge distance
  $\mu_{a,b}$.
* `Papers.arxiv_2607_09813.bridgeDist_triangle`,
  `Papers.arxiv_2607_09813.bridgeDist_eq_add_of_forall_mem_vertices`:
  the triangle inequality $\mu_{a,b} \le \mu_{a,c} + \mu_{c,b}$ and equality when every
  $(a,b)$-path visits $c$.
* `Papers.arxiv_2607_09813.bridgeDist_eq_add_iff_bridgeFinset`,
  `Papers.arxiv_2607_09813.bridgeDist_eq_add_iff_forall_arcLt`:
  sharp necessary and sufficient bridge-inclusion / traversal-order characterizations of equality
  $\mu_{a,b} = \mu_{a,c} + \mu_{c,b}$ for positive finite edge lengths.
* `Papers.arxiv_2607_09813.isBridge_reverseHom_iff`,
  `Papers.arxiv_2607_09813.bridgeDist_reverseHom`,
  `Papers.arxiv_2607_09813.bridgeDist_comm_of_isotropic`:
  arrow-reversal duality and symmetry $\mu_{a,b} = \mu_{b,a}$ for isotropic networks.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2607.09813`):
  * §1.1 (lines 135–140): `conductance`.
  * §1.2 (lines 174–194): `isBridge_reverseHom_iff`, `bridgeDist_reverseHom`,
    `bridgeDist_comm_of_isotropic`.
  * §3.1 (lines 441–443): `IsBridge`, `isBridge_iff_not_reachableWithout`.
  * : `IsBridge.arcLt_iff`, `BridgeLt`, `isStrictTotalOrder_bridgeLt`.
  * §3.1 (lines 503–507): `bridgeDist`.
  * : `bridgeDist_triangle`, `bridgeDist_eq_add_of_forall_mem_vertices`.
  * §3.1 (lines 582–597, repaired): `bridgeDist_eq_add_iff_bridgeFinset`,
    `bridgeDist_eq_add_iff_forall_arcLt`.

## Formalization Notes

See `README.md#formalization-notes` for the characterization of metric-inequality equality
(lines 582–597) and the abstract's reverse-inclusion phrasing (lines 101–102); the repaired
equivalences are established in `bridgeDist_eq_add_iff_bridgeFinset` and
`bridgeDist_eq_add_iff_forall_arcLt`.
-/

@[expose] public section

namespace Papers.arxiv_2607_09813

open TauCeti Finset
open scoped ENNReal

section Bridges

variable {V : Type*} {Q : V → V → Type*} {a b c : V}

/-- An arrow `e : Σ x y, Q x y` is an *$(a,b)$-bridge* if it belongs to every simple $(a,b)$-path
in `Q`. -/
def IsBridge (Q : V → V → Type*) (a b : V) (e : Σ x y, Q x y) : Prop :=
  ∀ p : ArrowWalk Q a b, p.IsPath → e ∈ p.arrows

theorem isBridge_def (Q : V → V → Type*) (a b : V) (e : Σ x y, Q x y) :
    IsBridge Q a b e = ∀ p : ArrowWalk Q a b, p.IsPath → e ∈ p.arrows := rfl

@[simp, grind =]
theorem isBridge_iff (Q : V → V → Type*) (a b : V) (e : Σ x y, Q x y) :
    IsBridge Q a b e ↔ ∀ p : ArrowWalk Q a b, p.IsPath → e ∈ p.arrows := Iff.rfl

/-- An arrow is an $(a,b)$-bridge iff it belongs to every $(a,b)$-walk. -/
theorem isBridge_iff_forall_walk (e : Σ x y, Q x y) :
    IsBridge Q a b e ↔ ∀ w : ArrowWalk Q a b, e ∈ w.arrows := by
  refine ⟨fun h w ↦ ?_, fun h p _ ↦ h p⟩
  obtain ⟨p, hp, hsub⟩ := w.exists_isPath_arrows_subset
  exact hsub (h p hp)

/-- An arrow is an $(a,b)$-bridge iff deleting it destroys all $(a,b)$-walks. -/
theorem isBridge_iff_not_reachableWithout (e : Σ x y, Q x y) :
    IsBridge Q a b e ↔ ¬ ReachableWithout ({e} : Set (Σ x y, Q x y)) a b := by
  rw [isBridge_iff_forall_walk, reachableWithout_def]
  simp only [Set.mem_singleton_iff, not_exists, not_forall, Classical.not_not]
  exact ⟨fun h x ↦ ⟨e, h x, rfl⟩, fun h w ↦ let ⟨_, hw, he⟩ := h w; he ▸ hw⟩

/-- Every $(a,b)$-bridge belongs to the arrow list of any $(a,b)$-walk. -/
theorem IsBridge.mem_arrows {e : Σ x y, Q x y} (he : IsBridge Q a b e) (w : ArrowWalk Q a b) :
    e ∈ w.arrows :=
  (isBridge_iff_forall_walk e).1 he w

/-- No arrow is an $(a,a)$-bridge, because the empty walk has no arrows. -/
theorem not_isBridge_self (a : V) (e : Σ x y, Q x y) : ¬ IsBridge Q a a e := by
  intro h
  have := h (ArrowWalk.nil a) (ArrowWalk.isPath_nil a)
  simp at this

/-- Every $(a,b)$-path passes all $(a,b)$-bridges in the same order. -/
theorem IsBridge.arcLt_iff {p₁ p₂ : ArrowWalk Q a b} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    {e₁ e₂ : Σ x y, Q x y} (he₁ : IsBridge Q a b e₁) (he₂ : IsBridge Q a b e₂) :
    p₁.ArcLt e₁ e₂ ↔ p₂.ArcLt e₁ e₂ := by
  suffices h : ∀ {q₁ q₂ : ArrowWalk Q a b}, q₁.IsPath → q₂.IsPath →
      q₁.ArcLt e₁ e₂ → q₂.ArcLt e₁ e₂ from ⟨h hp₁ hp₂, h hp₂ hp₁⟩
  intro q₁ q₂ hq₁ hq₂ hlt
  have hmem₁₁ : e₁ ∈ q₁.arrows := he₁ q₁ hq₁
  have hmem₂₁ : e₂ ∈ q₁.arrows := he₂ q₁ hq₁
  have hmem₁₂ : e₁ ∈ q₂.arrows := he₁ q₂ hq₂
  have hmem₂₂ : e₂ ∈ q₂.arrows := he₂ q₂ hq₂
  have hne : e₁ ≠ e₂ := hq₁.isTrail.arcLt_ne hlt
  rcases ArrowWalk.arcLt_trichotomous q₂ hmem₁₂ hmem₂₂ with h12 | heq | h21
  · exact h12
  · exact (hne heq).elim
  · exfalso
    let w : ArrowWalk Q a b := (q₂.prefixThrough hmem₂₂).comp (q₁.suffixAfter hmem₂₁)
    have he₁w : e₁ ∈ w.arrows := he₁.mem_arrows w
    rw [ArrowWalk.arrows_comp, List.mem_append,
      hq₂.isTrail.mem_arrows_prefixThrough_iff hmem₂₂,
      hq₁.isTrail.mem_arrows_suffixAfter_iff hmem₂₁] at he₁w
    rcases he₁w with (h12 | heq) | h21'
    · exact hq₂.isTrail.arcLt_asymm h21 h12
    · exact hne heq
    · exact hq₁.isTrail.arcLt_asymm hlt h21'

/-- Canonical strict traversal order on $(a,b)$-bridges: `e₁` precedes `e₂` along every
$(a,b)$-path. -/
def BridgeLt (Q : V → V → Type*) (a b : V) (e₁ e₂ : Σ x y, Q x y) : Prop :=
  IsBridge Q a b e₁ ∧ IsBridge Q a b e₂ ∧ ∀ p : ArrowWalk Q a b, p.IsPath → p.ArcLt e₁ e₂

theorem bridgeLt_def (Q : V → V → Type*) (a b : V) (e₁ e₂ : Σ x y, Q x y) :
    BridgeLt Q a b e₁ e₂ =
      (IsBridge Q a b e₁ ∧ IsBridge Q a b e₂ ∧ ∀ p : ArrowWalk Q a b, p.IsPath → p.ArcLt e₁ e₂) :=
  rfl

@[simp, grind =]
theorem bridgeLt_iff {e₁ e₂ : Σ x y, Q x y} :
    BridgeLt Q a b e₁ e₂ ↔
      IsBridge Q a b e₁ ∧ IsBridge Q a b e₂ ∧ ∀ p : ArrowWalk Q a b, p.IsPath → p.ArcLt e₁ e₂ :=
  Iff.rfl

/-- If an $(a,b)$-path exists, then `BridgeLt Q a b` holds iff two bridges occur in that order
along any single $(a,b)$-path. -/
theorem bridgeLt_iff_of_isPath {p : ArrowWalk Q a b} (hp : p.IsPath)
    {e₁ e₂ : Σ x y, Q x y} (he₁ : IsBridge Q a b e₁) (he₂ : IsBridge Q a b e₂) :
    BridgeLt Q a b e₁ e₂ ↔ p.ArcLt e₁ e₂ := by
  refine ⟨fun h ↦ h.2.2 p hp, fun hlt ↦ ⟨he₁, he₂, fun q hq ↦ ?_⟩⟩
  exact (IsBridge.arcLt_iff hp hq he₁ he₂).1 hlt

/-- When an $(a,b)$-path exists, `BridgeLt Q a b` is a strict total order on the $(a,b)$-bridges.
-/
theorem isStrictTotalOrder_bridgeLt (hreach : Nonempty (ArrowWalk Q a b)) :
    IsStrictTotalOrder {e : Σ x y, Q x y // IsBridge Q a b e}
      (fun x y ↦ BridgeLt Q a b x.1 y.1) := by
  obtain ⟨w⟩ := hreach
  obtain ⟨p, hp, -⟩ := w.exists_isPath_arrows_subset
  exact
    { trans := fun x y z hxy hyz ↦
        ⟨x.2, z.2, fun q hq ↦ hq.isTrail.arcLt_trans (hxy.2.2 q hq) (hyz.2.2 q hq)⟩
      irrefl := fun x hxx ↦ hp.isTrail.arcLt_irrefl x.1 (hxx.2.2 p hp)
      trichotomous := fun x y hxy hyx ↦ by
        rcases ArrowWalk.arcLt_trichotomous p (x.2 p hp) (y.2 p hp) with h | h | h
        · exact (hxy ((bridgeLt_iff_of_isPath hp x.2 y.2).2 h)).elim
        · exact Subtype.ext h
        · exact (hyx ((bridgeLt_iff_of_isPath hp y.2 x.2).2 h)).elim }

variable (Q) in
/-- The finite set of all $(a,b)$-bridges in a finite multidigraph. -/
noncomputable def bridgeFinset [Fintype V] [∀ x y, Fintype (Q x y)] (a b : V) :
    Finset (Σ x y, Q x y) := by
  classical
  exact Finset.univ.filter (IsBridge Q a b)

theorem bridgeFinset_def [Fintype V] [∀ x y, Fintype (Q x y)] (a b : V) :
    bridgeFinset Q a b = @Finset.filter _ (IsBridge Q a b) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_bridgeFinset [Fintype V] [∀ x y, Fintype (Q x y)]
    {e : Σ x y, Q x y} : e ∈ bridgeFinset Q a b ↔ IsBridge Q a b e := by
  classical
  simp [bridgeFinset_def]

@[simp]
theorem bridgeFinset_self [Fintype V] [∀ x y, Fintype (Q x y)] (a : V) :
    bridgeFinset Q a a = ∅ := by
  ext e
  simp only [mem_bridgeFinset, Finset.notMem_empty, iff_false]
  exact not_isBridge_self a e

end Bridges

section BridgeDistance

variable {V : Type*} {Q : V → V → Type*}

/-- The *conductance* $\lambda_e = 1 / \mu_e$ of each edge in $\mathbb{R}_{\ge 0}\infty$, with
$0^{-1} = \infty$ and $\infty^{-1} = 0$. -/
noncomputable def conductance (μ : Assignment Q ℝ≥0∞) : Assignment Q ℝ≥0∞ :=
  μ.map (·⁻¹)

theorem conductance_def (μ : Assignment Q ℝ≥0∞) : conductance μ = μ.map (·⁻¹) := rfl

@[simp, grind =]
theorem conductance_apply (μ : Assignment Q ℝ≥0∞) {x y : V} (e : Q x y) :
    conductance μ e = (μ e)⁻¹ := rfl

@[simp]
theorem conductance_conductance (μ : Assignment Q ℝ≥0∞) :
    conductance (conductance μ) = μ := by
  ext x y e
  simp [conductance_apply, inv_inv]

variable (Q) in
/-- The *bridge distance* $\mu_{a,b}$ from `a` to `b`: $\infty$ if there is no $(a,b)$-path, and
otherwise the sum of the lengths $\mu_e$ of all $(a,b)$-bridges. -/
noncomputable def bridgeDist [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) (a b : V) : ℝ≥0∞ := by
  classical
  exact if Nonempty (ArrowWalk Q a b) then ∑ e ∈ bridgeFinset Q a b, μ e.2.2 else ⊤

theorem bridgeDist_def [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) (a b : V) :
    bridgeDist Q μ a b =
      @ite ℝ≥0∞ (Nonempty (ArrowWalk Q a b)) (Classical.propDecidable _)
        (∑ e ∈ bridgeFinset Q a b, μ e.2.2) ⊤ :=
  rfl

/-- When no walk exists from `a` to `b`, the bridge distance $\mu_{a,b}$ equals $\infty$. -/
theorem bridgeDist_of_isEmpty [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) {a b : V} (h : IsEmpty (ArrowWalk Q a b)) :
    bridgeDist Q μ a b = ⊤ := by
  classical
  simp [bridgeDist_def, not_nonempty_iff.mpr h]

/-- When an $(a,b)$-walk exists, `bridgeDist Q μ a b` is the sum of edge lengths over
`bridgeFinset Q a b`. -/
theorem bridgeDist_of_nonempty [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) {a b : V} (h : Nonempty (ArrowWalk Q a b)) :
    bridgeDist Q μ a b = ∑ e ∈ bridgeFinset Q a b, μ e.2.2 := by
  classical
  simp [bridgeDist_def, h]

@[simp]
theorem bridgeDist_self [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) (a : V) : bridgeDist Q μ a a = 0 := by
  rw [bridgeDist_of_nonempty μ ⟨ArrowWalk.nil a⟩, bridgeFinset_self, Finset.sum_empty]

/-- When an $(a,b)$-walk exists and there are no $(a,b)$-bridges, the bridge distance vanishes. -/
theorem bridgeDist_eq_zero_of_bridgeFinset_eq_empty [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) {a b : V} (hreach : Nonempty (ArrowWalk Q a b))
    (hempty : bridgeFinset Q a b = ∅) : bridgeDist Q μ a b = 0 := by
  rw [bridgeDist_of_nonempty μ hreach, hempty, Finset.sum_empty]

end BridgeDistance

section TriangleAndEquality

variable {V : Type*} {Q : V → V → Type*} {a b c : V}

/-- Every $(a,b)$-bridge is either an $(a,c)$-bridge or a $(c,b)$-bridge. -/
theorem isBridge_or {e : Σ x y, Q x y} (he : IsBridge Q a b e) :
    IsBridge Q a c e ∨ IsBridge Q c b e := by
  by_contra h
  push Not at h
  rw [isBridge_iff_forall_walk, isBridge_iff_forall_walk] at h
  push Not at h
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := h
  have hmem : e ∈ (w₁.comp w₂).arrows := he.mem_arrows (w₁.comp w₂)
  rw [ArrowWalk.arrows_comp, List.mem_append] at hmem
  exact hmem.elim hw₁ hw₂

/-- The set of $(a,b)$-bridges is contained in the union of the $(a,c)$-bridges and
$(c,b)$-bridges. -/
theorem bridgeFinset_subset_union [Fintype V] [∀ x y, Fintype (Q x y)]
    [DecidableEq V] [∀ x y, DecidableEq (Q x y)] :
    bridgeFinset Q a b ⊆ bridgeFinset Q a c ∪ bridgeFinset Q c b := by
  intro e he
  rw [Finset.mem_union, mem_bridgeFinset, mem_bridgeFinset]
  exact isBridge_or (mem_bridgeFinset.1 he)

/-- **Metric (triangle) inequality for bridge distances**: for all vertices $a, b, c \in V$,
$\mu_{a,b} \le \mu_{a,c} + \mu_{c,b}$. -/
theorem bridgeDist_triangle [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) (a b c : V) :
    bridgeDist Q μ a b ≤ bridgeDist Q μ a c + bridgeDist Q μ c b := by
  classical
  by_cases hac : Nonempty (ArrowWalk Q a c)
  · by_cases hcb : Nonempty (ArrowWalk Q c b)
    · obtain ⟨w₁⟩ := hac
      obtain ⟨w₂⟩ := hcb
      have hab : Nonempty (ArrowWalk Q a b) := ⟨w₁.comp w₂⟩
      rw [bridgeDist_of_nonempty μ hab, bridgeDist_of_nonempty μ ⟨w₁⟩,
        bridgeDist_of_nonempty μ ⟨w₂⟩]
      calc ∑ e ∈ bridgeFinset Q a b, μ e.2.2
          ≤ ∑ e ∈ bridgeFinset Q a c ∪ bridgeFinset Q c b, μ e.2.2 :=
            Finset.sum_le_sum_of_subset bridgeFinset_subset_union
        _ ≤ ∑ e ∈ bridgeFinset Q a c, μ e.2.2 + ∑ e ∈ bridgeFinset Q c b, μ e.2.2 :=
            le_self_add.trans_eq Finset.sum_union_inter
    · rw [bridgeDist_of_isEmpty μ (not_nonempty_iff.mp hcb), add_top]
      exact le_top
  · rw [bridgeDist_of_isEmpty μ (not_nonempty_iff.mp hac), top_add]
    exact le_top

/-- If at least one $(a,b)$-path exists and every $(a,b)$-path contains $c$, then the
$(a,b)$-bridges form the disjoint union of the $(a,c)$-bridges and the $(c,b)$-bridges. -/
theorem bridgeFinset_eq_union_of_forall_mem_vertices [Fintype V] [∀ x y, Fintype (Q x y)]
    (hab : Nonempty (ArrowWalk Q a b)) (hc : ∀ p : ArrowWalk Q a b, p.IsPath → c ∈ p.vertices) :
    (∀ e, IsBridge Q a b e ↔ IsBridge Q a c e ∨ IsBridge Q c b e) ∧
      Disjoint (bridgeFinset Q a c) (bridgeFinset Q c b) := by
  obtain ⟨w₀⟩ := hab
  obtain ⟨p₀, hp₀, -⟩ := w₀.exists_isPath_arrows_subset
  obtain ⟨p₀₁, p₀₂, hp₀eq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ p₀ _ (hc p₀ hp₀)
  have hp₀eq' : p₀ = ArrowWalk.comp (Q := Q) p₀₁ p₀₂ := hp₀eq
  have heqv : ∀ e, IsBridge Q a b e ↔ IsBridge Q a c e ∨ IsBridge Q c b e := by
    intro e
    refine ⟨isBridge_or, fun he p hp ↦ ?_⟩
    obtain ⟨p₁, p₂, hpeq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ p _ (hc p hp)
    have hpeq' : p = ArrowWalk.comp (Q := Q) p₁ p₂ := hpeq
    subst hpeq'
    rw [ArrowWalk.arrows_comp, List.mem_append]
    rcases he with he₁ | he₂
    · exact Or.inl (he₁ p₁ hp.of_comp_left)
    · exact Or.inr (he₂ p₂ hp.of_comp_right)
  have hdisj : Disjoint (bridgeFinset Q a c) (bridgeFinset Q c b) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_bridgeFinset] at he₁ he₂
    subst hp₀eq'
    exact hp₀.isTrail.disjoint_of_comp (he₁ p₀₁ hp₀.of_comp_left) (he₂ p₀₂ hp₀.of_comp_right)
  exact ⟨heqv, hdisj⟩

/-- If every $(a,b)$-path contains $c$, then $\mu_{a,b} = \mu_{a,c} + \mu_{c,b}$. -/
theorem bridgeDist_eq_add_of_forall_mem_vertices [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) (hc : ∀ p : ArrowWalk Q a b, p.IsPath → c ∈ p.vertices) :
    bridgeDist Q μ a b = bridgeDist Q μ a c + bridgeDist Q μ c b := by
  classical
  by_cases hab : Nonempty (ArrowWalk Q a b)
  · obtain ⟨w₀⟩ := hab
    obtain ⟨p₀, hp₀, -⟩ := w₀.exists_isPath_arrows_subset
    obtain ⟨p₀₁, p₀₂, _⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ p₀ _ (hc p₀ hp₀)
    obtain ⟨heqv, hdisj⟩ := bridgeFinset_eq_union_of_forall_mem_vertices ⟨w₀⟩ hc
    have heq : bridgeFinset Q a b = bridgeFinset Q a c ∪ bridgeFinset Q c b := by
      ext e
      simp only [mem_bridgeFinset, Finset.mem_union]
      exact heqv e
    rw [bridgeDist_of_nonempty μ ⟨w₀⟩, bridgeDist_of_nonempty μ ⟨p₀₁⟩,
      bridgeDist_of_nonempty μ ⟨p₀₂⟩, heq, Finset.sum_union hdisj]
  · rw [bridgeDist_of_isEmpty μ (not_nonempty_iff.mp hab)]
    by_cases hac : Nonempty (ArrowWalk Q a c)
    · have hcb : IsEmpty (ArrowWalk Q c b) := ⟨fun w₂ ↦ hab ⟨hac.some.comp w₂⟩⟩
      rw [bridgeDist_of_isEmpty μ hcb, add_top]
    · rw [bridgeDist_of_isEmpty μ (not_nonempty_iff.mp hac), top_add]

/-- Every walk contains a simple path with the same endpoints whose arrow list is a sublist of the
original walk's arrow list (preserving traversal order). -/
theorem exists_isPath_arrows_sublist {s t : V} (p : ArrowWalk Q s t) :
    ∃ p' : ArrowWalk Q s t, p'.IsPath ∧ List.Sublist p'.arrows p.arrows := by
  induction p with
  | nil => exact ⟨ArrowWalk.nil s, ArrowWalk.isPath_nil s, List.Sublist.refl _⟩
  | @cons x y p e ih =>
    obtain ⟨p', hp', hsub⟩ := ih
    rw [ArrowWalk.arrows_cons]
    by_cases hy : y ∈ p'.vertices
    · obtain ⟨p₁, p₂, hp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ p' _ hy
      have hp : p' = ArrowWalk.comp (Q := Q) p₁ p₂ := hp
      subst hp
      refine ⟨p₁, hp'.of_comp_left, ?_⟩
      have h1 : List.Sublist (ArrowWalk.arrows (Q := Q) p₁)
          (ArrowWalk.comp (Q := Q) p₁ p₂).arrows := by
        rw [ArrowWalk.arrows_comp]
        exact List.sublist_append_left _ _
      exact (h1.trans hsub).trans (List.sublist_append_left _ _)
    · have hv : (p'.cons e).vertices = p'.vertices.concat y :=
        @Quiver.Path.vertices_cons V ⟨Q⟩ _ _ _ p' e
      refine ⟨p'.cons e, ?_, ?_⟩
      · rw [ArrowWalk.isPath_def, hv]
        exact List.Nodup.concat hy ((ArrowWalk.isPath_def _).1 hp')
      · rw [ArrowWalk.arrows_cons]
        exact hsub.append (List.Sublist.refl _)

/-- Sufficient combinatorial condition for $\mu_{a,b} = \mu_{a,c} + \mu_{c,b}$ for arbitrary edge
lengths $\mu$: $(a,c)$- and $(c,b)$-paths exist, every $(a,c)$- and $(c,b)$-bridge is an
$(a,b)$-bridge, and the two bridge sets are disjoint. -/
theorem bridgeDist_eq_add_of_bridgeFinset [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞)
    (hac : Nonempty (ArrowWalk Q a c)) (hcb : Nonempty (ArrowWalk Q c b))
    (hsub₁ : bridgeFinset Q a c ⊆ bridgeFinset Q a b)
    (hsub₂ : bridgeFinset Q c b ⊆ bridgeFinset Q a b)
    (hdisj : Disjoint (bridgeFinset Q a c) (bridgeFinset Q c b)) :
    bridgeDist Q μ a b = bridgeDist Q μ a c + bridgeDist Q μ c b := by
  classical
  have hab : Nonempty (ArrowWalk Q a b) := ⟨hac.some.comp hcb.some⟩
  have heq : bridgeFinset Q a b = bridgeFinset Q a c ∪ bridgeFinset Q c b :=
    Finset.Subset.antisymm bridgeFinset_subset_union (Finset.union_subset hsub₁ hsub₂)
  rw [bridgeDist_of_nonempty μ hab, bridgeDist_of_nonempty μ hac, bridgeDist_of_nonempty μ hcb,
    heq, Finset.sum_union hdisj]

private lemma sum_eq_add_iff_of_subset_union {α : Type*} [DecidableEq α]
    {B A₁ A₂ : Finset α} {w : α → ℝ≥0∞}
    (hsub : B ⊆ A₁ ∪ A₂) (hw : ∀ x ∈ A₁ ∪ A₂, 0 < w x ∧ w x < ⊤) :
    ∑ x ∈ B, w x = ∑ x ∈ A₁, w x + ∑ x ∈ A₂, w x ↔
      A₁ ⊆ B ∧ A₂ ⊆ B ∧ Disjoint A₁ A₂ := by
  constructor
  · intro hsum
    have hfin₁ : ∑ x ∈ A₁, w x < ⊤ :=
      ENNReal.sum_lt_top.2 fun x hx ↦ (hw x (Finset.mem_union_left _ hx)).2
    have hfin₂ : ∑ x ∈ A₂, w x < ⊤ :=
      ENNReal.sum_lt_top.2 fun x hx ↦ (hw x (Finset.mem_union_right _ hx)).2
    have hfinU : ∑ x ∈ A₁ ∪ A₂, w x < ⊤ := ENNReal.sum_lt_top.2 fun x hx ↦ (hw x hx).2
    have hB_le_U : ∑ x ∈ B, w x ≤ ∑ x ∈ A₁ ∪ A₂, w x := Finset.sum_le_sum_of_subset hsub
    have hU_le_add : ∑ x ∈ A₁ ∪ A₂, w x ≤ ∑ x ∈ A₁, w x + ∑ x ∈ A₂, w x :=
      le_self_add.trans_eq Finset.sum_union_inter
    have hBU : ∑ x ∈ B, w x = ∑ x ∈ A₁ ∪ A₂, w x :=
      le_antisymm hB_le_U (hsum.symm ▸ hU_le_add)
    have hU_add : ∑ x ∈ A₁ ∪ A₂, w x = ∑ x ∈ A₁, w x + ∑ x ∈ A₂, w x := hBU.symm.trans hsum
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hinter_eq : ∑ y ∈ A₁ ∪ A₂, w y + ∑ y ∈ A₁ ∩ A₂, w y =
          ∑ y ∈ A₁, w y + ∑ y ∈ A₂, w y := Finset.sum_union_inter
      rw [hU_add] at hinter_eq
      have hadd_fin : ∑ y ∈ A₁, w y + ∑ y ∈ A₂, w y ≠ ⊤ :=
        (ENNReal.add_lt_top.mpr ⟨hfin₁, hfin₂⟩).ne
      have hinter_zero : ∑ y ∈ A₁ ∩ A₂, w y = 0 :=
        WithTop.add_left_cancel hadd_fin (hinter_eq.trans (add_zero _).symm)
      have hx_zero : w x = 0 :=
        (Finset.sum_eq_zero_iff.mp hinter_zero) x (Finset.mem_inter.mpr ⟨hx₁, hx₂⟩)
      exact (hw x (Finset.mem_union_left _ hx₁)).1.ne' hx_zero
    have hdiff_zero : ∑ x ∈ (A₁ ∪ A₂) \ B, w x = 0 := by
      have hpart := Finset.sum_sdiff hsub (f := fun x ↦ w x)
      rw [hBU] at hpart
      exact WithTop.add_right_cancel hfinU.ne (hpart.trans (zero_add _).symm)
    have heq : B = A₁ ∪ A₂ := by
      refine Finset.Subset.antisymm hsub fun x hx ↦ ?_
      by_contra hxB
      have hx_zero : w x = 0 :=
        (Finset.sum_eq_zero_iff.mp hdiff_zero) x (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
      exact (hw x hx).1.ne' hx_zero
    rw [heq]
    exact ⟨Finset.subset_union_left, Finset.subset_union_right, hdisj⟩
  · rintro ⟨h1, h2, hdisj⟩
    have heq : B = A₁ ∪ A₂ := Finset.Subset.antisymm hsub (Finset.union_subset h1 h2)
    rw [heq, Finset.sum_union hdisj]

/-- **Repaired bridge-equality characterization (bridge inclusion form)**: when $(a,c)$- and
$(c,b)$-paths exist and every edge length is strictly positive and finite,
$\mu_{a,b} = \mu_{a,c} + \mu_{c,b}$ holds iff every $(a,c)$-bridge and every $(c,b)$-bridge is an
$(a,b)$-bridge and the two bridge sets are disjoint. -/
theorem bridgeDist_eq_add_iff_bridgeFinset [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤)
    (hac : Nonempty (ArrowWalk Q a c)) (hcb : Nonempty (ArrowWalk Q c b)) :
    bridgeDist Q μ a b = bridgeDist Q μ a c + bridgeDist Q μ c b ↔
      bridgeFinset Q a c ⊆ bridgeFinset Q a b ∧
        bridgeFinset Q c b ⊆ bridgeFinset Q a b ∧
        Disjoint (bridgeFinset Q a c) (bridgeFinset Q c b) := by
  classical
  have hab : Nonempty (ArrowWalk Q a b) := ⟨hac.some.comp hcb.some⟩
  rw [bridgeDist_of_nonempty μ hab, bridgeDist_of_nonempty μ hac, bridgeDist_of_nonempty μ hcb]
  exact sum_eq_add_iff_of_subset_union bridgeFinset_subset_union (fun e _ ↦ hμ e.2.2)

private lemma arcLt_of_sublist_append {α : Type*} {l l₁ l₂ : List α} {x y : α}
    (hsub : List.Sublist l (l₁ ++ l₂)) (hx₁ : x ∈ l₁) (hx₂ : x ∉ l₂)
    (hy₁ : y ∉ l₁) (hx : x ∈ l) (hy : y ∈ l) :
    ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i] = x ∧ l[j] = y := by
  classical
  have hxy : x ≠ y := fun h ↦ hy₁ (h ▸ hx₁)
  have hix_lt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  have hiy_lt : l.idxOf y < l.length := List.idxOf_lt_length_of_mem hy
  refine ⟨l.idxOf x, l.idxOf y, hix_lt, hiy_lt, ?_, List.getElem_idxOf _, List.getElem_idxOf _⟩
  by_contra hle
  push Not at hle
  have hne : l.idxOf y ≠ l.idxOf x := by
    intro heq
    have h1 : l[l.idxOf y]? = some y := by
      rw [List.getElem?_eq_getElem hiy_lt, List.getElem_idxOf]
    have h2 : l[l.idxOf x]? = some x := by
      rw [List.getElem?_eq_getElem hix_lt, List.getElem_idxOf]
    rw [heq] at h1
    exact hxy (Option.some_inj.1 (h2.symm.trans h1))
  have hyx_lt : l.idxOf y < l.idxOf x := lt_of_le_of_ne hle hne
  have hyx_sub : List.Sublist [y, x] l := by
    have hidx_y : l[l.idxOf y]'hiy_lt = y := List.getElem_idxOf hiy_lt
    have hidx_x : l[l.idxOf x]'hix_lt = x := List.getElem_idxOf hix_lt
    have hsplit₁ := List.take_append_drop (l.idxOf x) l
    have hdrop_x : l.drop (l.idxOf x) = x :: l.drop (l.idxOf x + 1) := by
      simpa [hidx_x] using List.drop_eq_getElem_cons hix_lt
    have hy_mem_take : y ∈ l.take (l.idxOf x) := by
      rw [← hidx_y]
      have hlen_take : l.idxOf y < (l.take (l.idxOf x)).length := by
        simp [List.length_take, hyx_lt, hix_lt.le]
      rw [← List.getElem_take (xs := l) (j := l.idxOf x) (i := l.idxOf y)]
      exact List.getElem_mem hlen_take
    obtain ⟨lₐ, lb, htake_eq⟩ := List.append_of_mem hy_mem_take
    have hsub_take : List.Sublist [y] (l.take (l.idxOf x)) := by
      rw [htake_eq]
      simp
    have hsub_drop : List.Sublist [x] (l.drop (l.idxOf x)) := by
      rw [hdrop_x]
      simp
    rw [← hsplit₁]
    simpa only [List.singleton_append] using hsub_take.append hsub_drop
  obtain ⟨r₁, r₂, hr, hr₁, hr₂⟩ := List.sublist_append_iff.1 (hyx_sub.trans hsub)
  rcases r₁ with _ | ⟨a, r₁⟩
  · simp only [List.nil_append] at hr
    rw [← hr] at hr₂
    exact hx₂ (hr₂.mem (by simp))
  · simp only [List.cons_append, List.cons.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    exact hy₁ (hr₁.mem (by simp))

/-- **Repaired bridge-equality characterization (traversal order form)**: when $(a,c)$- and
$(c,b)$-paths exist and every edge length is strictly positive and finite,
$\mu_{a,b} = \mu_{a,c} + \mu_{c,b}$ holds iff every $(a,b)$-path traverses every $(a,c)$-bridge
and every $(c,b)$-bridge, and passes each $(a,c)$-bridge strictly before each $(c,b)$-bridge. -/
theorem bridgeDist_eq_add_iff_forall_arcLt [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) (hμ : ∀ ⦃x y : V⦄ (e : Q x y), 0 < μ e ∧ μ e < ⊤)
    (hac : Nonempty (ArrowWalk Q a c)) (hcb : Nonempty (ArrowWalk Q c b)) :
    bridgeDist Q μ a b = bridgeDist Q μ a c + bridgeDist Q μ c b ↔
      ∀ p : ArrowWalk Q a b, p.IsPath →
        (∀ e₁, IsBridge Q a c e₁ → e₁ ∈ p.arrows) ∧
        (∀ e₂, IsBridge Q c b e₂ → e₂ ∈ p.arrows) ∧
        (∀ e₁ e₂, IsBridge Q a c e₁ → IsBridge Q c b e₂ → p.ArcLt e₁ e₂) := by
  rw [bridgeDist_eq_add_iff_bridgeFinset μ hμ hac hcb]
  constructor
  · rintro ⟨h1, h2, hdisj⟩ p hp
    refine ⟨fun e₁ he₁ ↦ (mem_bridgeFinset.1 (h1 (mem_bridgeFinset.2 he₁))) p hp,
      fun e₂ he₂ ↦ (mem_bridgeFinset.1 (h2 (mem_bridgeFinset.2 he₂))) p hp, fun e₁ e₂ he₁ he₂ ↦ ?_⟩
    have hnot₂ : ¬ IsBridge Q c b e₁ := fun h ↦
      Finset.disjoint_left.1 hdisj (mem_bridgeFinset.2 he₁) (mem_bridgeFinset.2 h)
    have hnot₁ : ¬ IsBridge Q a c e₂ := fun h ↦
      Finset.disjoint_left.1 hdisj (mem_bridgeFinset.2 h) (mem_bridgeFinset.2 he₂)
    rw [isBridge_iff] at hnot₁ hnot₂
    push Not at hnot₁ hnot₂
    obtain ⟨p₂, hp₂, he₁₂⟩ := hnot₂
    obtain ⟨p₁, hp₁, he₂₁⟩ := hnot₁
    obtain ⟨q, hq, hqsub⟩ := exists_isPath_arrows_sublist (p₁.comp p₂)
    rw [ArrowWalk.arrows_comp] at hqsub
    have hq₁ : e₁ ∈ q.arrows := (mem_bridgeFinset.1 (h1 (mem_bridgeFinset.2 he₁))) q hq
    have hq₂ : e₂ ∈ q.arrows := (mem_bridgeFinset.1 (h2 (mem_bridgeFinset.2 he₂))) q hq
    have hqlt : q.ArcLt e₁ e₂ :=
      (ArrowWalk.arcLt_iff q e₁ e₂).2
        (arcLt_of_sublist_append hqsub (he₁ p₁ hp₁) he₁₂ he₂₁ hq₁ hq₂)
    exact (IsBridge.arcLt_iff hp hq (mem_bridgeFinset.1 (h1 (mem_bridgeFinset.2 he₁)))
      (mem_bridgeFinset.1 (h2 (mem_bridgeFinset.2 he₂)))).2 hqlt
  · intro hall
    have hab : Nonempty (ArrowWalk Q a b) := ⟨hac.some.comp hcb.some⟩
    obtain ⟨w⟩ := hab
    obtain ⟨p₀, hp₀, -⟩ := w.exists_isPath_arrows_subset
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
    · rw [mem_bridgeFinset] at he ⊢
      exact fun p hp ↦ (hall p hp).1 e he
    · rw [mem_bridgeFinset] at he ⊢
      exact fun p hp ↦ (hall p hp).2.1 e he
    · rw [Finset.disjoint_left]
      intro e he₁ he₂
      rw [mem_bridgeFinset] at he₁ he₂
      exact hp₀.isTrail.arcLt_irrefl e ((hall p₀ hp₀).2.2 e e he₁ he₂)

end TriangleAndEquality

section ReverseAndIsotropic

variable {V : Type*} {Q : V → V → Type*} {a b : V}

/-- An arrow `reverseArrow e` is a `(b,a)`-bridge in the reversed digraph `ReverseHom Q` iff `e`
is an `(a,b)`-bridge in `Q`. -/
theorem isBridge_reverseHom_iff {e : Σ x y, Q x y} :
    IsBridge (ReverseHom Q) b a (reverseArrow e) ↔ IsBridge Q a b e := by
  simp only [isBridge_iff]
  constructor
  · intro h p hp
    have hr := h p.reverse ((ArrowWalk.isPath_reverse p).2 hp)
    rw [ArrowWalk.arrows_reverse, List.mem_reverse, List.mem_map] at hr
    obtain ⟨a', ha', heq⟩ := hr
    exact (reverseArrow.injective heq) ▸ ha'
  · intro h p hp
    have hr := h p.reverse ((ArrowWalk.isPath_reverse p).2 hp)
    rw [← ArrowWalk.reverse_reverse p, ArrowWalk.arrows_reverse, List.mem_reverse, List.mem_map]
    refine ⟨e, hr, ?_⟩
    rw [reverseArrow_apply]

/-- Reversing all arrows swaps the endpoints of `bridgeDist`. -/
theorem bridgeDist_reverseHom [Fintype V] [∀ x y, Fintype (Q x y)]
    (μ : Assignment Q ℝ≥0∞) (a b : V) :
    bridgeDist (ReverseHom Q) (fun _ _ e ↦ μ e) b a = bridgeDist Q μ a b := by
  classical
  by_cases h : Nonempty (ArrowWalk Q a b)
  · have hr : Nonempty (ArrowWalk (ReverseHom Q) b a) := ⟨arrowWalkReverseEquiv h.some⟩
    rw [bridgeDist_of_nonempty _ hr, bridgeDist_of_nonempty _ h]
    symm
    refine Finset.sum_equiv (reverseArrow (Q := Q)) (fun e ↦ ?_) (fun e _ ↦ ?_)
    · simp only [mem_bridgeFinset, isBridge_reverseHom_iff]
    · exact (congrArg (fun a : Σ u w, ReverseHom Q u w ↦ μ a.2.2) (reverseArrow_apply e)).symm
  · have hr : IsEmpty (ArrowWalk (ReverseHom Q) b a) :=
      ⟨fun w ↦ h ⟨arrowWalkReverseEquiv.symm w⟩⟩
    rw [bridgeDist_of_isEmpty _ hr, bridgeDist_of_isEmpty _ (not_nonempty_iff.mp h)]

private def mapArrows {R Q' : V → V → Type*} (f : ∀ ⦃x y : V⦄, R x y → Q' x y) {s t : V}
    (p : ArrowWalk R s t) : ArrowWalk Q' s t :=
  ArrowWalk.subst (f := id) (fun x _ e ↦ (ArrowWalk.nil x).cons (f e)) p

private lemma arrows_mapArrows {R Q' : V → V → Type*} (f : ∀ ⦃x y : V⦄, R x y → Q' x y)
    {s t : V} (p : ArrowWalk R s t) :
    (mapArrows f p).arrows = p.arrows.map (fun a ↦ ⟨a.1, a.2.1, f a.2.2⟩) := by
  rw [mapArrows, ArrowWalk.arrows_subst]
  induction p.arrows with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
      List.singleton_append, List.map_cons, ih]
    rfl

private lemma isPath_mapArrows {R Q' : V → V → Type*} (f : ∀ ⦃x y : V⦄, R x y → Q' x y)
    {s t : V} (p : ArrowWalk R s t) : (mapArrows f p).IsPath ↔ p.IsPath := by
  rw [ArrowWalk.isPath_def, ArrowWalk.isPath_def,
    ArrowWalk.vertices_eq_cons_map_target_arrows,
    ArrowWalk.vertices_eq_cons_map_target_arrows, arrows_mapArrows, List.map_map]
  rfl

private theorem bridgeDist_eq_of_equiv [Fintype V] {R Q' : V → V → Type*}
    [∀ x y, Fintype (R x y)] [∀ x y, Fintype (Q' x y)]
    (τ : ∀ ⦃x y : V⦄, R x y ≃ Q' x y)
    (μR : Assignment R ℝ≥0∞) (μQ : Assignment Q' ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : R x y), μQ (τ e) = μR e) (a b : V) :
    bridgeDist Q' μQ a b = bridgeDist R μR a b := by
  classical
  let eTot : (Σ x y, R x y) ≃ (Σ x y, Q' x y) :=
    { toFun := fun ⟨x, y, e⟩ ↦ ⟨x, y, τ e⟩
      invFun := fun ⟨x, y, e⟩ ↦ ⟨x, y, (τ (x := x) (y := y)).symm e⟩
      left_inv := fun ⟨x, y, e⟩ ↦ by simp
      right_inv := fun ⟨x, y, e⟩ ↦ by simp }
  have hbridge : ∀ e : Σ x y, R x y, IsBridge Q' a b (eTot e) ↔ IsBridge R a b e := by
    intro ⟨x, y, e⟩
    simp only [isBridge_iff]
    constructor
    · intro h p hp
      have hp' := h (mapArrows (fun _ _ e' ↦ τ e') p) ((isPath_mapArrows _ p).2 hp)
      rw [arrows_mapArrows, List.mem_map] at hp'
      obtain ⟨⟨x', y', e'⟩, ha', heq⟩ := hp'
      obtain ⟨rfl, heq1⟩ := Sigma.mk.inj_iff.1 heq
      obtain ⟨rfl, heq2⟩ := Sigma.mk.inj_iff.1 (eq_of_heq heq1)
      obtain rfl := τ.injective (eq_of_heq heq2)
      exact ha'
    · intro h p hp
      have hp' := h (mapArrows (fun _ _ e' ↦ (τ (x := _) (y := _)).symm e') p)
        ((isPath_mapArrows _ p).2 hp)
      have hmap : p.arrows = (mapArrows (fun _ _ e' ↦ τ e')
          (mapArrows (fun _ _ e' ↦ (τ (x := _) (y := _)).symm e') p)).arrows := by
        rw [arrows_mapArrows, arrows_mapArrows, List.map_map]
        symm
        simpa only [Function.comp_def, Equiv.apply_symm_apply] using List.map_id' p.arrows
      rw [hmap, arrows_mapArrows, List.mem_map]
      exact ⟨⟨x, y, e⟩, hp', rfl⟩
  by_cases hreach : Nonempty (ArrowWalk R a b)
  · have hreach' : Nonempty (ArrowWalk Q' a b) :=
      ⟨mapArrows (fun _ _ e ↦ τ e) hreach.some⟩
    rw [bridgeDist_of_nonempty _ hreach', bridgeDist_of_nonempty _ hreach]
    symm
    refine Finset.sum_equiv eTot (fun e ↦ ?_) (fun ⟨x, y, e⟩ _ ↦ (hμ e).symm)
    simp only [mem_bridgeFinset, hbridge]
  · have hreach' : IsEmpty (ArrowWalk Q' a b) :=
      ⟨fun w ↦ hreach ⟨mapArrows (fun _ _ e ↦ (τ (x := _) (y := _)).symm e) w⟩⟩
    rw [bridgeDist_of_isEmpty _ hreach', bridgeDist_of_isEmpty _ (not_nonempty_iff.mp hreach)]

/-- **Isotropic symmetry**: if a digraph is symmetric (`σ : ∀ ⦃x y⦄, Q x y ≃ Q y x`) and edge
lengths satisfy $\mu(\sigma(e)) = \mu(e)$ for every arrow `e`, then $\mu_{a,b} = \mu_{b,a}$ for
all $a, b \in V$. -/
theorem bridgeDist_comm_of_isotropic [Fintype V] [∀ x y, Fintype (Q x y)]
    (σ : ∀ ⦃x y : V⦄, Q x y ≃ Q y x) (μ : Assignment Q ℝ≥0∞)
    (hμ : ∀ ⦃x y : V⦄ (e : Q x y), μ (σ e) = μ e) (a b : V) :
    bridgeDist Q μ a b = bridgeDist Q μ b a := by
  have h1 : bridgeDist Q μ a b =
      bridgeDist (ReverseHom Q) (fun _ _ (e : ReverseHom Q _ _) ↦ μ e) b a :=
    (bridgeDist_reverseHom μ a b).symm
  have h2 : bridgeDist Q μ b a =
      bridgeDist (ReverseHom Q) (fun _ _ (e : ReverseHom Q _ _) ↦ μ e) b a :=
    bridgeDist_eq_of_equiv (R := ReverseHom Q) (Q' := Q) (fun x y ↦ σ (x := y) (y := x))
      (fun _ _ e ↦ μ e) μ (fun x y e ↦ hμ (x := y) (y := x) e) b a
  exact h1.trans h2.symm

end ReverseAndIsotropic

end Papers.arxiv_2607_09813
