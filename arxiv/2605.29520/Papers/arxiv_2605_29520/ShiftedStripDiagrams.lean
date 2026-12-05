module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Vito Dal Zovo, "On certain
   combinatorial expressions of TASEP transition probabilities", arXiv:2605.29520 (v1),
   https://arxiv.org/abs/2605.29520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted Strip Diagrams, Greedy Outlines, and Skew Shapes

Finite diagrams in $\mathbb{Z}^2$, standard Young tableaux of non-classical shapes, shifted strips,
strip subdiagrams, greedy bottom-left outlines, and skew strip families for `arXiv:2605.29520v1`.

## Main declarations
- `Diagram`, `IsCorner`, `SYT`, `sytCount`, `sytEquivLinearExtension`, `sytPrefixDiagram`,
  `translateDiagram`, `swapDiagram`, `antiDiagReflectDiagram`, `baseRow`, `shiftedStrip`.
- `infiniteStrip`, `IsStripDiagram`, `diagHeight`, `diagramOfHeights`, `IsValidHeightProfile`,
  `youngDigraph`, `OutlineStep`, `Outline`, `outlineToConfig`, `bottomLeftCell`.
- `greedyOutlineList`, `diagramOutline`, `minStripDiagram`, `rawSkewDiagrams`, `skewDiagrams`,
  `shiftedShape`.

## Source correspondence
- Subsection `\label{comb_prel}`, Equations `\label{partial}`, `\label{inifinite shape}`: `Diagram`,
  `IsCorner`, `SYT`, `sytCount`, `shiftedStrip`, `infiniteStrip`, `IsStripDiagram`, `youngDigraph`,
  `greedyOutlineList`, `diagramOutline`, `rawSkewDiagrams`, `skewDiagrams`, `shiftedShape`.
- Section 3.1 (`g`, `h`, $T^k$, Equation `\label{symmetry}`): `sytPrefixDiagram`, `swapDiagram`,
  `antiDiagReflectDiagram`, `outlineToConfig`, `sytCount_antiDiagReflectDiagram`.

## Formalization Notes
1. Subsection `\label{comb_prel}` writes $N - 1$ steps for $D \in D_{N+1}$, whereas Section 3.1 uses
   $N$ steps for $D \in D_{N+1}$ (width $M = N + 1$); we parameterize strip width by `M`.
2. Requiring only $(0, 0) \in D$ instead of `baseRow M ⊆ D` allows `D₀ = {(0, 0)}` inside
   `infiniteStrip 3` with outline length `0 ≠ 2` (`singleton_zero_counterexample`).
-/
public section
open scoped BigOperators
namespace Papers.arxiv_2605_29520

/-- Finite diagram in $\mathbb{Z} \times \mathbb{Z}$ in matrix coordinates `(r, c)`. -/
abbrev Diagram : Type := Finset (ℤ × ℤ)
variable {v : ℤ × ℤ} {M N n : ℕ} {D D₁ D₂ D' A B X : Diagram} {p c : ℤ × ℤ}
/-- Cell `c` is a corner of `D` if `c ∈ D`, `(c.1 + 1, c.2) ∉ D`, and `(c.1, c.2 + 1) ∉ D`. -/
def IsCorner (D : Diagram) (c : ℤ × ℤ) : Prop := c ∈ D ∧ (c.1 + 1, c.2) ∉ D ∧ (c.1, c.2 + 1) ∉ D
@[simp, grind =] theorem isCorner_iff :
    IsCorner D c ↔ c ∈ D ∧ (c.1 + 1, c.2) ∉ D ∧ (c.1, c.2 + 1) ∉ D := by rfl
/-- Decidability of `IsCorner D c`. -/
instance instDecidableIsCorner (D : Diagram) (c : ℤ × ℤ) : Decidable (IsCorner D c) :=
  decidable_of_iff _ isCorner_iff.symm
/-- Every maximal element of `↥D` under the componentwise order is a corner of `D`. -/
theorem isCorner_of_isMax (hc : c ∈ D) (hmax : IsMax (⟨c, hc⟩ : ↥D)) : IsCorner D c :=
  ⟨hc, fun h1 ↦ absurd (Prod.le_def.mp (Subtype.mk_le_mk.mp (@hmax ⟨(c.1 + 1, c.2), h1⟩
    (Subtype.mk_le_mk.mpr ⟨by omega, le_rfl⟩)))).1 (by omega),
    fun h2 ↦ absurd (Prod.le_def.mp (Subtype.mk_le_mk.mp (@hmax ⟨(c.1, c.2 + 1), h2⟩
      (Subtype.mk_le_mk.mpr ⟨le_rfl, by omega⟩)))).2 (by omega)⟩
/-- Standard Young tableau of shape `D`: an order-preserving bijection `T : ↥D ≃ Fin D.card`. -/
abbrev SYT (D : Diagram) : Type := {T : ↥D ≃ Fin D.card // Monotone T}
/-- Number $f^D = |\mathrm{SYT}(D)|$ of standard Young tableaux of shape `D`. -/
noncomputable def sytCount (D : Diagram) : ℕ := Nat.card (SYT D)
lemma sytCount_def : sytCount D = Nat.card (SYT D) := by rfl
/-- Canonical bijection between `SYT D` and linear extensions of `↥D` via `T ↦ T.symm`. -/
def sytEquivLinearExtension (D : Diagram) :
    SYT D ≃ {e : Fin (Fintype.card ↥D) ≃ ↥D // e.IsLinearExtension} :=
  ⟨fun T ↦ ⟨(finCongr (Fintype.card_coe D)).trans T.1.symm,
      Equiv.isLinearExtension_iff_monotone_symm.mpr fun _ _ hxy ↦ T.2 hxy⟩,
    fun e ↦ ⟨e.1.symm.trans (finCongr (Fintype.card_coe D)),
      fun _ _ hxy ↦ Equiv.isLinearExtension_iff_monotone_symm.mp e.2 hxy⟩,
    fun _ ↦ by ext _; simp, fun _ ↦ by ext _ <;> simp⟩
@[simp] theorem coe_sytEquivLinearExtension_apply (T : SYT D) (i : Fin (Fintype.card ↥D)) :
    ((sytEquivLinearExtension D T).1 i : ℤ × ℤ) =
      (T.1.symm (finCongr (Fintype.card_coe D) i) : ℤ × ℤ) := by rfl
@[simp] theorem coe_sytEquivLinearExtension_symm_apply
    (e : {e : Fin (Fintype.card ↥D) ≃ ↥D // e.IsLinearExtension}) (x : ↥D) :
    ((sytEquivLinearExtension D).symm e).1 x = finCongr (Fintype.card_coe D) (e.1.symm x) := by rfl
/-- Computable `Fintype` structure on `SYT D` transported from linear extensions of `↥D`. -/
@[instance_reducible] def fintypeSYT (D : Diagram) : Fintype (SYT D) :=
  Fintype.ofEquiv _ (sytEquivLinearExtension D).symm
/-- Whenever `SYT D` carries a `Fintype` structure, `sytCount D` equals `Fintype.card (SYT D)`. -/
theorem sytCount_eq_fintypeCard (D : Diagram) [Fintype (SYT D)] :
    sytCount D = Fintype.card (SYT D) := Nat.card_eq_fintype_card
/-- The tableau count $f^D$ equals `Order.linearExtensionCount ↥D`. -/
theorem sytCount_eq_linearExtensionCount (D : Diagram) :
    sytCount D = Order.linearExtensionCount ↥D := by
  rw [sytCount_def, Order.linearExtensionCount_eq_natCard]
  exact Nat.card_congr (sytEquivLinearExtension D)
/-- Prefix subdiagram $T^k = \{c \in D \mid T(c) < k\}$ of the first `k` cells of `T : SYT D`. -/
def sytPrefixDiagram (T : SYT D) (k : ℕ) : Diagram :=
  (D.attach.filter fun c ↦ (T.1 c).val < k).map ⟨Subtype.val, Subtype.val_injective⟩
lemma sytPrefixDiagram_def (T : SYT D) (k : ℕ) : sytPrefixDiagram T k =
    (D.attach.filter fun c ↦ (T.1 c).val < k).map ⟨Subtype.val, Subtype.val_injective⟩ := by rfl
@[simp] theorem mem_sytPrefixDiagram (T : SYT D) (k : ℕ) (c : ℤ × ℤ) :
    c ∈ sytPrefixDiagram T k ↔ ∃ hc : c ∈ D, (T.1 ⟨c, hc⟩).val < k := by
  simp only [sytPrefixDiagram, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨a, ha, hlt, heq⟩ ↦ heq ▸ ⟨ha, hlt⟩, fun ⟨hc, hlt⟩ ↦ ⟨c, hc, hlt, rfl⟩⟩
@[simp] theorem sytPrefixDiagram_zero (T : SYT D) : sytPrefixDiagram T 0 = ∅ := by ext c; simp
@[simp] theorem sytPrefixDiagram_card_self (T : SYT D) : sytPrefixDiagram T D.card = D := by
  ext c; simp only [mem_sytPrefixDiagram]; exact ⟨fun ⟨hc, _⟩ ↦ hc, fun hc ↦ ⟨hc, (T.1 _).isLt⟩⟩
/-- For `k < D.card`, the cell `T.1.symm ⟨k, hk⟩` is not in `sytPrefixDiagram T k`. -/
theorem notMem_sytPrefixDiagram_symm (T : SYT D) {k : ℕ} (hk : k < D.card) :
    (T.1.symm ⟨k, hk⟩ : ℤ × ℤ) ∉ sytPrefixDiagram T k := by
  simp only [mem_sytPrefixDiagram, not_exists]; intro hc
  rw [show (⟨(T.1.symm ⟨k, hk⟩ : ℤ × ℤ), hc⟩ : ↥D) = T.1.symm ⟨k, hk⟩ from rfl,
    Equiv.apply_symm_apply]; exact lt_irrefl k
/-- Stepping from `sytPrefixDiagram T k` to `k + 1` inserts `T.1.symm ⟨k, hk⟩`. -/
theorem sytPrefixDiagram_succ (T : SYT D) {k : ℕ} (hk : k < D.card) :
    sytPrefixDiagram T (k + 1) = insert (T.1.symm ⟨k, hk⟩ : ℤ × ℤ) (sytPrefixDiagram T k) := by
  ext c; simp only [mem_sytPrefixDiagram, Finset.mem_insert]; refine ⟨fun ⟨hc, hlt⟩ ↦ ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq; · exact Or.inr ⟨hc, h⟩
    · have hfin : T.1 ⟨c, hc⟩ = ⟨k, hk⟩ := Fin.ext heq
      exact Or.inl (congr_arg Subtype.val (T.1.eq_symm_apply.mpr hfin))
  · rintro (rfl | ⟨hc, hlt⟩); · exact ⟨(T.1.symm ⟨k, hk⟩).2, by simp⟩
    · exact ⟨hc, Nat.lt_succ_of_lt hlt⟩
/-- For `k ≤ D.card`, `(sytPrefixDiagram T k).card = k`. -/
theorem card_sytPrefixDiagram (T : SYT D) {k : ℕ} (hk : k ≤ D.card) :
    (sytPrefixDiagram T k).card = k := by
  induction k with | zero => simp | succ k ih =>
    have hk' := Nat.lt_of_succ_le hk; rw [sytPrefixDiagram_succ T hk',
      Finset.card_insert_of_notMem (notMem_sytPrefixDiagram_symm T hk'), ih hk'.le]
/-- Rigid translation of a diagram `D` by `v ∈ ℤ × ℤ`: `D + v`. -/
def translateDiagram (v : ℤ × ℤ) (D : Diagram) : Diagram := D.map ⟨(· + v), add_left_injective v⟩
lemma translateDiagram_def : translateDiagram v D = D.map ⟨(· + v), add_left_injective v⟩ := by rfl
@[simp] theorem mem_translateDiagram : p ∈ translateDiagram v D ↔ p - v ∈ D :=
  ⟨fun h ↦ by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h; simpa using hq,
    fun h ↦ Finset.mem_map.mpr ⟨p - v, h, sub_add_cancel p v⟩⟩
@[simp] theorem card_translateDiagram : (translateDiagram v D).card = D.card := Finset.card_map _
@[simp] theorem translateDiagram_zero (D : Diagram) : translateDiagram 0 D = D := by ext p; simp
/-- Rigid translation distributes over set difference. -/
theorem translateDiagram_sdiff :
    translateDiagram v (A \ B) = translateDiagram v A \ translateDiagram v B := by ext p; simp
@[simp] theorem translateDiagram_subset_iff :
    translateDiagram v A ⊆ translateDiagram v B ↔ A ⊆ B :=
  ⟨fun h p hp ↦ by
      have hpv : p + v ∈ translateDiagram v A := mem_translateDiagram.mpr (by simp [hp])
      simpa using mem_translateDiagram.mp (h hpv),
    fun h _ hp ↦ mem_translateDiagram.mpr (h (mem_translateDiagram.mp hp))⟩
/-- Standard Young tableau counts are invariant under rigid translation. -/
@[simp] theorem sytCount_translateDiagram (v : ℤ × ℤ) (D : Diagram) :
    sytCount (translateDiagram v D) = sytCount D := by
  rw [sytCount_eq_linearExtensionCount, sytCount_eq_linearExtensionCount]
  exact OrderIso.linearExtensionCount_eq ⟨⟨fun p ↦ ⟨p.1 - v, mem_translateDiagram.mp p.2⟩,
    fun p ↦ ⟨p.1 + v, mem_translateDiagram.mpr (by simp [p.2])⟩, fun _ ↦ Subtype.ext (by simp),
    fun _ ↦ Subtype.ext (by simp)⟩, fun {p q} ↦ by
      change p.1 - v ≤ q.1 - v ↔ p.1 ≤ q.1; simp only [Prod.le_def, Prod.fst_sub, Prod.snd_sub]
      omega⟩
/-- Main-diagonal reflection `(r, c) ↦ (c, r)`. -/
def swapDiagram (D : Diagram) : Diagram := D.map ⟨Prod.swap, Prod.swap_injective⟩
lemma swapDiagram_def : swapDiagram D = D.map ⟨Prod.swap, Prod.swap_injective⟩ := by rfl
@[simp] theorem mem_swapDiagram : p ∈ swapDiagram D ↔ p.swap ∈ D :=
  ⟨fun h ↦ by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h; exact hq,
    fun h ↦ Finset.mem_map.mpr ⟨p.swap, h, Prod.swap_swap p⟩⟩
@[simp] theorem card_swapDiagram (D : Diagram) : (swapDiagram D).card = D.card := Finset.card_map _
@[simp] theorem swapDiagram_swapDiagram : swapDiagram (swapDiagram D) = D := by ext p; simp
/-- Standard Young tableau counts are invariant under main-diagonal reflection. -/
@[simp] theorem sytCount_swapDiagram (D : Diagram) : sytCount (swapDiagram D) = sytCount D := by
  rw [sytCount_eq_linearExtensionCount, sytCount_eq_linearExtensionCount]
  exact OrderIso.linearExtensionCount_eq ⟨⟨fun p ↦ ⟨p.1.swap, mem_swapDiagram.mp p.2⟩,
    fun p ↦ ⟨p.1.swap, mem_swapDiagram.mpr (by simp [p.2])⟩, fun _ ↦ Subtype.ext (by simp),
    fun _ ↦ Subtype.ext (by simp)⟩, fun {p q} ↦ by
      change p.1.swap ≤ q.1.swap ↔ p.1 ≤ q.1
      simp only [Prod.le_def, Prod.fst_swap, Prod.snd_swap]; exact and_comm⟩
private lemma antiDiagReflect_injective : Function.Injective (fun p : ℤ × ℤ ↦ (-p.2, -p.1)) :=
  fun _ _ h ↦ Prod.ext (neg_inj.mp (Prod.mk.inj h).2) (neg_inj.mp (Prod.mk.inj h).1)
/-- Anti-diagonal reflection $s : (i, j) \mapsto (-j, -i)$. -/
def antiDiagReflectDiagram (D : Diagram) : Diagram :=
  D.map ⟨fun p : ℤ × ℤ ↦ (-p.2, -p.1), antiDiagReflect_injective⟩
@[simp] theorem mem_antiDiagReflectDiagram : p ∈ antiDiagReflectDiagram D ↔ (-p.2, -p.1) ∈ D :=
  ⟨fun h ↦ by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h; simp [hq],
    fun h ↦ Finset.mem_map.mpr ⟨(-p.2, -p.1), h, by simp⟩⟩
@[simp] theorem card_antiDiagReflectDiagram :
    (antiDiagReflectDiagram D).card = D.card := Finset.card_map _
@[simp] theorem antiDiagReflectDiagram_antiDiagReflectDiagram :
    antiDiagReflectDiagram (antiDiagReflectDiagram D) = D := by ext p; simp
/-- Standard Young tableau counts are invariant under $s : (i, j) \mapsto (-j, -i)$. -/
@[simp] theorem sytCount_antiDiagReflectDiagram (D : Diagram) :
    sytCount (antiDiagReflectDiagram D) = sytCount D := by
  rw [sytCount_eq_linearExtensionCount, sytCount_eq_linearExtensionCount,
    ← Order.linearExtensionCount_orderDual ↥D]
  exact OrderIso.linearExtensionCount_eq
    ⟨⟨fun p ↦ OrderDual.toDual (⟨(-p.1.2, -p.1.1), mem_antiDiagReflectDiagram.mp p.2⟩ : ↥D),
      fun p ↦ ⟨(-(OrderDual.ofDual p).1.2, -(OrderDual.ofDual p).1.1),
        mem_antiDiagReflectDiagram.mpr (by simp [(OrderDual.ofDual p).2])⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩, fun {p q} ↦ by
        change ((-q.1.2, -q.1.1) : ℤ × ℤ) ≤ (-p.1.2, -p.1.1) ↔ p.1 ≤ q.1
        simp only [Prod.le_def, neg_le_neg_iff]; exact and_comm⟩
private lemma baseRowCell_injective : Function.Injective (fun k : ℕ ↦ ((0 : ℤ), (k : ℤ))) :=
  fun _ _ h ↦ Nat.cast_inj.mp (Prod.mk.inj h).2
/-- Top base row `{(0, 0), ..., (0, M - 1)}` of width `M`. -/
def baseRow (M : ℕ) : Diagram :=
  (Finset.range M).map ⟨fun k : ℕ ↦ ((0 : ℤ), (k : ℤ)), baseRowCell_injective⟩
@[simp] theorem mem_baseRow : p ∈ baseRow M ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 < M := by
  simp only [baseRow, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, _, heq⟩ ↦ by subst heq; dsimp only; omega,
    fun ⟨hp1, hp2, _⟩ ↦ ⟨p.2.toNat, by omega, Prod.ext hp1.symm (Int.toNat_of_nonneg hp2)⟩⟩
@[simp] theorem card_baseRow (M : ℕ) : (baseRow M).card = M := by simp [baseRow]
/-- Shifted strip diagram $S_{M, n} = \bigcup_{0 \le r < n} ((r, r) + \mathrm{baseRow}\,M)$. -/
def shiftedStrip (M n : ℕ) : Diagram :=
  (Finset.range n).biUnion fun r ↦ translateDiagram (r, r) (baseRow M)
lemma shiftedStrip_def :
    shiftedStrip M n = (Finset.range n).biUnion fun r ↦ translateDiagram (r, r) (baseRow M) := by
  rfl
@[simp] theorem mem_shiftedStrip :
    p ∈ shiftedStrip M n ↔ 0 ≤ p.1 ∧ p.1 < n ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + M := by
  simp only [shiftedStrip, Finset.mem_biUnion, Finset.mem_range, mem_translateDiagram, mem_baseRow,
    Prod.fst_sub, Prod.snd_sub]
  exact ⟨fun ⟨_, _, _, _, _⟩ ↦ by omega,
    fun ⟨_, _, _, _⟩ ↦ ⟨p.1.toNat, by omega, by omega, by omega, by omega⟩⟩
@[simp] theorem card_shiftedStrip (M n : ℕ) : (shiftedStrip M n).card = n * M := by
  rw [shiftedStrip, Finset.card_biUnion]; · simp [card_translateDiagram]
  · intro r₁ _ r₂ _ hne; exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [mem_translateDiagram, mem_baseRow, Prod.fst_sub] at hp₁ hp₂; omega
/-- Infinite shifted strip $Z_M = \{(r, c) \in \mathbb{Z}^2 \mid 0 \le r \le c < r + M\}$. -/
def infiniteStrip (M : ℕ) : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + M}
@[simp] theorem mem_infiniteStrip :
    p ∈ infiniteStrip M ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + M := by rfl
/-- Leftward row justification of `D` inside `infiniteStrip M`. -/
def IsRowJustified (M : ℕ) (D : Diagram) : Prop :=
  ∀ ⦃r c c' : ℤ⦄, (r, c) ∈ D → (r, c') ∈ infiniteStrip M → c' ≤ c → (r, c') ∈ D
@[simp] theorem isRowJustified_iff : IsRowJustified M D ↔
    ∀ ⦃r c c' : ℤ⦄, (r, c) ∈ D → (r, c') ∈ infiniteStrip M → c' ≤ c → (r, c') ∈ D := by rfl
/-- Upward column justification of `D` inside `infiniteStrip M`. -/
def IsColJustified (M : ℕ) (D : Diagram) : Prop :=
  ∀ ⦃r r' c : ℤ⦄, (r, c) ∈ D → (r', c) ∈ infiniteStrip M → r' ≤ r → (r', c) ∈ D
@[simp] theorem isColJustified_iff : IsColJustified M D ↔
    ∀ ⦃r r' c : ℤ⦄, (r, c) ∈ D → (r', c) ∈ infiniteStrip M → r' ≤ r → (r', c) ∈ D := by rfl
/-- Line-convexity along comparable collinear lattice segments `p ≤ u ≤ q` in `D`. -/
def IsLineConvex (D : Diagram) : Prop := ∀ ⦃p q u : ℤ × ℤ⦄, p ∈ D → q ∈ D → p ≤ u → u ≤ q →
  (u.1 - p.1) * (q.2 - p.2) = (u.2 - p.2) * (q.1 - p.1) → u ∈ D
@[simp] theorem isLineConvex_iff : IsLineConvex D ↔ ∀ ⦃p q u : ℤ × ℤ⦄,
    p ∈ D → q ∈ D → p ≤ u → u ≤ q →
      (u.1 - p.1) * (q.2 - p.2) = (u.2 - p.2) * (q.1 - p.1) → u ∈ D := by rfl
/-- Strip diagram predicate ($D \in D_M$): subset of `infiniteStrip M` containing `baseRow M`. -/
def IsStripDiagram (M : ℕ) (D : Diagram) : Prop := ↑D ⊆ infiniteStrip M ∧
  baseRow M ⊆ D ∧ ∀ ⦃p q : ℤ × ℤ⦄, q ∈ D → p ∈ infiniteStrip M → p ≤ q → p ∈ D
@[simp] theorem isStripDiagram_iff : IsStripDiagram M D ↔ ↑D ⊆ infiniteStrip M ∧
    baseRow M ⊆ D ∧ ∀ ⦃p q : ℤ × ℤ⦄, q ∈ D → p ∈ infiniteStrip M → p ≤ q → p ∈ D := by rfl
/-- Equivalence of `IsStripDiagram M D` with row/column justification and line-convexity. -/
theorem isStripDiagram_iff_justified : IsStripDiagram M D ↔ ↑D ⊆ infiniteStrip M ∧
    baseRow M ⊆ D ∧ IsRowJustified M D ∧ IsColJustified M D ∧ IsLineConvex D := by
  refine ⟨fun ⟨hsub, hbase, hlow⟩ ↦ ⟨hsub, hbase, fun _ _ _ h hs hle ↦ hlow h hs ⟨le_rfl, hle⟩,
    fun _ _ _ h hs hle ↦ hlow h hs ⟨hle, le_rfl⟩, fun p q u hp hq hpu huq _ ↦ ?_⟩,
    fun ⟨hsub, hbase, hrow, hcol, hconv⟩ ↦ ⟨hsub, hbase, ?_⟩⟩
  · rcases eq_or_ne p q with rfl | hne; · exact le_antisymm huq hpu ▸ hp
    apply hlow hq _ huq
    have hpS := mem_infiniteStrip.mp (hsub hp); have hqS := mem_infiniteStrip.mp (hsub hq)
    rcases Prod.le_def.mp hpu with ⟨_, _⟩; rcases Prod.le_def.mp huq with ⟨_, _⟩
    have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by by_contra! h; exact hne (Prod.ext h.1 h.2)
    have : 0 < (q.1 - p.1) + (q.2 - p.2) := by omega
    exact ⟨by omega, by nlinarith, by nlinarith⟩
  · rintro ⟨pr, pc⟩ ⟨qr, qc⟩ hq hp hle; have hqS := mem_infiniteStrip.mp (hsub hq)
    simp only [mem_infiniteStrip] at hp hqS; rcases Prod.le_def.mp hle with ⟨hr, hc⟩
    have h00 : (0, 0) ∈ D := hbase (mem_baseRow.mpr ⟨rfl, le_rfl, by omega⟩)
    exact if hcr : pc ≤ qr then hcol (hconv h00
        (hrow hq (mem_infiniteStrip.mpr ⟨hqS.1, le_rfl, by omega⟩) hqS.2.1)
        ⟨by omega, by omega⟩ ⟨hcr, hcr⟩ (by ring)) hp hp.2.1
      else hcol (hrow hq (mem_infiniteStrip.mpr ⟨hqS.1, by omega, by omega⟩) hc) hp hr
/-- Diagonal height profile `#{p ∈ D | p.2 - p.1 = k}` on diagonal `k : Fin M`. -/
def diagHeight (M : ℕ) (D : Diagram) (k : Fin M) : ℕ :=
  (D.filter fun p ↦ p.2 - p.1 = (k : ℤ)).card
lemma diagHeight_def {k : Fin M} :
    diagHeight M D k = (D.filter fun p ↦ p.2 - p.1 = (k : ℤ)).card := by rfl
private lemma diagRayCell_injective (d : ℤ) :
    Function.Injective (fun r : ℕ ↦ ((r : ℤ), (r : ℤ) + d)) :=
  fun _ _ h ↦ Nat.cast_inj.mp (Prod.mk.inj h).1
/-- Diagram built by placing `H k` cells `(r, r + k)` along each diagonal `k : Fin M`. -/
def diagramOfHeights (H : Fin M → ℕ) : Diagram := Finset.univ.biUnion fun k : Fin M ↦
  (Finset.range (H k)).map ⟨fun r : ℕ ↦ ((r : ℤ), (r : ℤ) + (k : ℤ)), diagRayCell_injective k⟩
@[simp] theorem mem_diagramOfHeights {H : Fin M → ℕ} :
    p ∈ diagramOfHeights H ↔ ∃ k : Fin M, p.2 - p.1 = (k : ℤ) ∧ 0 ≤ p.1 ∧ p.1 < H k := by
  simp only [diagramOfHeights, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨k, r, _, heq⟩ ↦ by subst heq; dsimp only; exact ⟨k, by ring, by omega, by omega⟩,
    fun ⟨k, _, _, _⟩ ↦ ⟨k, p.1.toNat, by omega, Prod.ext (by dsimp only; omega) (by omega)⟩⟩
private lemma mem_diagramOfHeights_of_sub {H : Fin M → ℕ} {k : Fin M} (hk : p.2 - p.1 = (k : ℤ)) :
    p ∈ diagramOfHeights H ↔ 0 ≤ p.1 ∧ p.1 < H k :=
  ⟨fun hm ↦ by obtain ⟨k', _, h0, hlt⟩ := mem_diagramOfHeights.mp hm
               exact ⟨h0, Fin.ext (by omega : k'.val = k.val) ▸ hlt⟩,
    fun ⟨h0, hlt⟩ ↦ mem_diagramOfHeights.mpr ⟨k, hk, h0, hlt⟩⟩
private lemma diagramOfHeights_subset_infiniteStrip (H : Fin M → ℕ) :
    ↑(diagramOfHeights H) ⊆ infiniteStrip M := fun _ hp ↦ by
  obtain ⟨k, _, h0, _⟩ := mem_diagramOfHeights.mp hp; exact ⟨h0, by omega, by have := k.isLt; omega⟩
private lemma eq_biUnion_diag_filter (hD : ↑D ⊆ infiniteStrip M) :
    D = Finset.univ.biUnion fun k : Fin M ↦ D.filter fun p ↦ p.2 - p.1 = (k : ℤ) := by
  ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun hp ↦ by have := mem_infiniteStrip.mp (hD hp); exact
    ⟨⟨(p.2 - p.1).toNat, by omega⟩, hp, by simp; omega⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
@[simp] theorem diagHeight_diagramOfHeights (H : Fin M → ℕ) (k : Fin M) :
    diagHeight M (diagramOfHeights H) k = H k := by
  rw [diagHeight_def, show ((diagramOfHeights H).filter fun p ↦ p.2 - p.1 = (k : ℤ)) =
    (Finset.range (H k)).map ⟨fun r : ℕ ↦ ((r : ℤ), (r : ℤ) + (k : ℤ)), diagRayCell_injective k⟩
    from Finset.ext fun p ↦ by
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hp, hd⟩ ↦ by have := (mem_diagramOfHeights_of_sub hd).mp hp; exact
          ⟨p.1.toNat, by omega, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩,
        fun ⟨r, _, heq⟩ ↦ by subst heq; dsimp only; exact
          ⟨(mem_diagramOfHeights_of_sub (k := k) (by ring)).mpr ⟨by omega, by omega⟩, by ring⟩⟩]
  simp
/-- Every strip diagram `D` of width `M` satisfies `D.card = ∑ k : Fin M, diagHeight M D k`. -/
theorem card_eq_sum_diagHeight (hD : IsStripDiagram M D) :
    D.card = ∑ k : Fin M, diagHeight M D k := by
  conv_lhs => rw [eq_biUnion_diag_filter hD.1]
  exact Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    hne (Fin.ext (by simp only [Finset.mem_filter] at hp₁ hp₂; omega))
/-- Validity predicate for strip-diagram height profiles `H : Fin (N + 1) → ℕ`. -/
def IsValidHeightProfile (H : Fin (N + 1) → ℕ) : Prop :=
  1 ≤ H ⟨N, Nat.lt_succ_self N⟩ ∧ ∀ i : Fin N, H i.succ ≤ H i.castSucc ∧ H i.castSucc ≤ H i.succ + 1
@[simp] theorem isValidHeightProfile_iff {H : Fin (N + 1) → ℕ} : IsValidHeightProfile H ↔
    1 ≤ H ⟨N, Nat.lt_succ_self N⟩ ∧
      ∀ i : Fin N, H i.succ ≤ H i.castSucc ∧ H i.castSucc ≤ H i.succ + 1 := by rfl
private lemma isValidHeightProfile_bounds {H : Fin (N + 1) → ℕ} (hH : IsValidHeightProfile H)
    {a b : Fin (N + 1)} (hab : a ≤ b) : H b ≤ H a ∧ H a ≤ H b + (b.val - a.val) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
  induction d generalizing a b with
  | zero => have hab_eq : a = b := Fin.ext (by omega); subst hab_eq; simp
  | succ d ih =>
    have halt : a.val < N := by omega
    set a' : Fin (N + 1) := ⟨a.val + 1, by omega⟩
    have hstep := hH.2 ⟨a.val, halt⟩; rw [show (⟨a.val, halt⟩ : Fin N).castSucc = a from rfl,
      show (⟨a.val, halt⟩ : Fin N).succ = a' from rfl] at hstep
    have ih' := @ih a' b (Fin.le_def.mpr (by simp [a']; omega)) (by simp [a']; omega)
    simp only [a'] at ih' hstep; omega
/-- Every valid height profile satisfies `1 ≤ H k` for all `k : Fin (N + 1)`. -/
theorem IsValidHeightProfile.one_le {H : Fin (N + 1) → ℕ} (hH : IsValidHeightProfile H)
    (k : Fin (N + 1)) : 1 ≤ H k := by
  have := (isValidHeightProfile_bounds hH (b := ⟨N, Nat.lt_succ_self N⟩)
    (Fin.le_def.mpr (Nat.lt_succ_iff.mp k.isLt))).1; have := hH.1; omega
/-- Every strip diagram `D` of width `N + 1` equals `diagramOfHeights (diagHeight (N + 1) D)`. -/
theorem eq_diagramOfHeights_diagHeight (hD : IsStripDiagram (N + 1) D) :
    D = diagramOfHeights (diagHeight (N + 1) D) := by
  conv_lhs => rw [eq_biUnion_diag_filter hD.1]
  refine Finset.biUnion_congr rfl fun k _ ↦ Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_)
    (by simp [diagHeight_def])
  simp only [Finset.mem_filter] at hp; have hpS := mem_infiniteStrip.mp (hD.1 hp.1)
  have hcard := Finset.card_le_card (show (Finset.range (p.1.toNat + 1)).map
      ⟨fun r : ℕ ↦ ((r : ℤ), (r : ℤ) + (k : ℤ)), diagRayCell_injective k⟩ ⊆
      D.filter fun q ↦ q.2 - q.1 = (k : ℤ) from fun q hq ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq; simp only [Function.Embedding.coeFn_mk]
    have := Finset.mem_range.mp hr; have := k.isLt
    exact Finset.mem_filter.mpr ⟨hD.2.2 hp.1 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩,
      by ring⟩)
  simp only [Finset.card_map, Finset.card_range, ← diagHeight_def] at hcard
  exact Finset.mem_map.mpr ⟨p.1.toNat, Finset.mem_range.mpr (by omega),
    by simp only [Function.Embedding.coeFn_mk]; exact Prod.ext (by omega) (by omega)⟩
/-- Every strip diagram `D` of width `N + 1` has a valid diagonal height profile. -/
theorem isValidHeightProfile_diagHeight (hD : IsStripDiagram (N + 1) D) :
    IsValidHeightProfile (diagHeight (N + 1) D) := by
  have hDeq := eq_diagramOfHeights_diagHeight hD; set H := diagHeight (N + 1) D
  refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have := (mem_diagramOfHeights_of_sub (k := ⟨N, Nat.lt_succ_self N⟩) (by simp)).mp
      (hDeq ▸ hD.2.1 (mem_baseRow.mpr ⟨rfl, by omega, by omega⟩) : ((0 : ℤ), (N : ℤ)) ∈ _); omega
  · by_cases hpos : 0 < H i.succ; swap; · omega
    have hm : ((H i.succ : ℤ) - 1, (H i.succ : ℤ) - 1 + (i.succ : ℤ)) ∈ D := hDeq ▸
      (mem_diagramOfHeights_of_sub (k := i.succ) (by ring)).mpr ⟨by omega, by omega⟩
    have := (mem_diagramOfHeights_of_sub (k := i.castSucc) (by ring)).mp (hDeq ▸ hD.2.2 hm
      (p := ((H i.succ : ℤ) - 1, (H i.succ : ℤ) - 1 + (i.castSucc : ℤ)))
      ⟨by omega, by omega, by have := i.isLt; rw [Fin.val_castSucc]; push_cast; omega⟩
      ⟨le_rfl, by rw [Fin.val_castSucc, Fin.val_succ]; push_cast; omega⟩); dsimp only at this; omega
  · by_cases hgt : 1 < H i.castSucc; swap; · omega
    have hm : ((H i.castSucc : ℤ) - 1, (H i.castSucc : ℤ) - 1 + (i.castSucc : ℤ)) ∈ D := hDeq ▸
      (mem_diagramOfHeights_of_sub (k := i.castSucc) (by ring)).mpr ⟨by omega, by omega⟩
    have := (mem_diagramOfHeights_of_sub (k := i.succ) (by ring)).mp (hDeq ▸ hD.2.2 hm
      (p := ((H i.castSucc : ℤ) - 2, (H i.castSucc : ℤ) - 2 + (i.succ : ℤ)))
      ⟨by omega, by omega, by have := i.isLt; rw [Fin.val_succ]; push_cast; omega⟩
      ⟨by omega, by rw [Fin.val_castSucc, Fin.val_succ]; push_cast; omega⟩)
    dsimp only at this; omega
/-- Structural characterization: `IsStripDiagram (N + 1) D` iff `D = diagramOfHeights H` valid. -/
theorem isStripDiagram_iff_exists_heightProfile : IsStripDiagram (N + 1) D ↔
    ∃ H : Fin (N + 1) → ℕ, IsValidHeightProfile H ∧ D = diagramOfHeights H := by
  refine ⟨fun hD ↦ ⟨diagHeight (N + 1) D, isValidHeightProfile_diagHeight hD,
    eq_diagramOfHeights_diagHeight hD⟩, fun ⟨H, hH, hD⟩ ↦ hD ▸
    ⟨diagramOfHeights_subset_infiniteStrip H, fun p hp ↦ ?_, fun p q hq hp hle ↦ ?_⟩⟩
  · rw [mem_baseRow] at hp; let k : Fin (N + 1) := ⟨p.2.toNat, by omega⟩; have := hH.one_le k
    exact mem_diagramOfHeights.mpr ⟨k, by simp [k]; omega, by omega, by omega⟩
  · obtain ⟨k₂, _, _, _⟩ := mem_diagramOfHeights.mp hq; simp only [mem_infiniteStrip] at hp
    rcases Prod.le_def.mp hle with ⟨_, _⟩; set k₁ : Fin (N + 1) := ⟨(p.2 - p.1).toNat, by omega⟩
    have hk₁ : (k₁.val : ℤ) = p.2 - p.1 := by simp [k₁]; omega
    refine mem_diagramOfHeights.mpr ⟨k₁, hk₁.symm, hp.1, ?_⟩
    exact (le_total k₁ k₂).elim (fun h ↦ by have := (isValidHeightProfile_bounds hH h).1; omega)
      fun h ↦ by have := (isValidHeightProfile_bounds hH h).2; omega
/-- Inclusion of strip diagrams is equivalent to pointwise inequality of `diagHeight`. -/
theorem subset_iff_diagHeight_le (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B) :
    B ⊆ A ↔ ∀ k : Fin (N + 1), diagHeight (N + 1) B k ≤ diagHeight (N + 1) A k := by
  refine ⟨fun h k ↦ Finset.card_le_card (Finset.filter_subset_filter _ h), fun hle p hp ↦ ?_⟩
  rw [eq_diagramOfHeights_diagHeight hA]; rw [eq_diagramOfHeights_diagHeight hB] at hp
  obtain ⟨k, hd, h0, _⟩ := mem_diagramOfHeights.mp hp; have := hle k
  exact mem_diagramOfHeights.mpr ⟨k, hd, h0, by omega⟩
private lemma isCorner_diagramOfHeights_iff {H : Fin (N + 1) → ℕ} (hH : IsValidHeightProfile H)
    (hN : 1 ≤ N) : IsCorner (diagramOfHeights H) c ↔ ∃ k : Fin (N + 1),
      c = ((H k : ℤ) - 1, (H k : ℤ) - 1 + (k : ℤ)) ∧
      (∀ hk0 : 0 < k.val, H ⟨k.val - 1, by omega⟩ = H k) ∧
      (∀ hkN : k.val < N, H k = H ⟨k.val + 1, by omega⟩ + 1) := by
  constructor
  · rintro ⟨hcA, hdown, hright⟩; obtain ⟨k, _, h0, _⟩ := mem_diagramOfHeights.mp hcA
    have := hH.one_le k
    have hL : ∀ hk0 : 0 < k.val, c.1 = H k - 1 ∧ H ⟨k.val - 1, by omega⟩ = H k := fun hk0 ↦ by
      set km : Fin N := ⟨k.val - 1, by omega⟩; have hs := hH.2 km
      rw [show km.succ = k from Fin.ext (by simp [km]; omega),
        show km.castSucc = ⟨k.val - 1, by omega⟩ from rfl] at hs
      have : ¬ (c.1 + 1 < (H ⟨k.val - 1, by omega⟩ : ℤ)) := fun h ↦ hdown
        ((mem_diagramOfHeights_of_sub (k := ⟨k.val - 1, by omega⟩) (by simp; omega)).mpr
          ⟨by omega, h⟩)
      exact ⟨by omega, by omega⟩
    have hR : ∀ hkN : k.val < N, c.1 = H k - 1 ∧ H k = H ⟨k.val + 1, by omega⟩ + 1 := fun hkN ↦ by
      have hs := hH.2 ⟨k.val, hkN⟩
      rw [show (⟨k.val, hkN⟩ : Fin N).castSucc = k from rfl,
        show (⟨k.val, hkN⟩ : Fin N).succ = ⟨k.val + 1, by omega⟩ from rfl] at hs
      have : ¬ (c.1 < (H ⟨k.val + 1, by omega⟩ : ℤ)) := fun h ↦ hright
        ((mem_diagramOfHeights_of_sub (k := ⟨k.val + 1, by omega⟩) (by simp; omega)).mpr ⟨h0, h⟩)
      exact ⟨by omega, by omega⟩
    have hc1 : c.1 = H k - 1 := if hk0 : 0 < k.val then (hL hk0).1 else (hR (by omega)).1
    exact ⟨k, Prod.ext hc1 (by omega), fun hk0 ↦ (hL hk0).2, fun hkN ↦ (hR hkN).2⟩
  · rintro ⟨k, rfl, hL, hR⟩; have := hH.one_le k
    refine ⟨(mem_diagramOfHeights_of_sub (k := k) (by ring)).mpr ⟨by omega, by omega⟩, fun hm ↦ ?_,
      fun hm ↦ ?_⟩
    · have hk0 : 0 < k.val := by
        have := mem_infiniteStrip.mp (diagramOfHeights_subset_infiniteStrip H hm); omega
      have := (mem_diagramOfHeights_of_sub (k := ⟨k.val - 1, by omega⟩) (by simp; omega)).mp hm
      dsimp only at this; rw [hL hk0] at this; omega
    · have hkN : k.val < N := by
        have := mem_infiniteStrip.mp (diagramOfHeights_subset_infiniteStrip H hm); omega
      have := (mem_diagramOfHeights_of_sub (k := ⟨k.val + 1, by omega⟩) (by simp; omega)).mp hm
      dsimp only at this; have := hR hkN; omega
/-- Corners of `A \ B` for `A ⊆ infiniteStrip M` and strip diagram `B` match corners of `A`. -/
theorem isCorner_sdiff_iff (hA : ↑A ⊆ infiniteStrip M) (hB : IsStripDiagram M B) (hc : c ∈ A \ B) :
    IsCorner (A \ B) c ↔ IsCorner A c := by
  obtain ⟨hcA, hcB⟩ := Finset.mem_sdiff.mp hc; have hcS := hA hcA
  simp [IsCorner, hcA, hcB, show (c.1 + 1, c.2) ∉ B from fun h ↦ hcB (hB.2.2 h hcS ⟨by omega,
    le_rfl⟩), show (c.1, c.2 + 1) ∉ B from fun h ↦ hcB (hB.2.2 h hcS ⟨le_rfl, by omega⟩)]
/-- Characterization of corners of a skew strip diagram `A \ B` (`1 ≤ N`) via `diagHeight`. -/
theorem isCorner_sdiff_iff_diagHeight (hN : 1 ≤ N) (hA : IsStripDiagram (N + 1) A)
    (hB : IsStripDiagram (N + 1) B) : IsCorner (A \ B) c ↔ ∃ k : Fin (N + 1),
      c = ((diagHeight (N + 1) A k : ℤ) - 1, (diagHeight (N + 1) A k : ℤ) - 1 + (k : ℤ)) ∧
      diagHeight (N + 1) B k < diagHeight (N + 1) A k ∧
      (∀ hk0 : 0 < k.val, diagHeight (N + 1) A ⟨k.val - 1, by omega⟩ = diagHeight (N + 1) A k) ∧
      (∀ hkN : k.val < N,
        diagHeight (N + 1) A k = diagHeight (N + 1) A ⟨k.val + 1, by omega⟩ + 1) := by
  have hH := isValidHeightProfile_diagHeight hA
  have hAeq := eq_diagramOfHeights_diagHeight hA; have hBeq := eq_diagramOfHeights_diagHeight hB
  set HA := diagHeight (N + 1) A; set HB := diagHeight (N + 1) B; constructor
  · intro hcs; obtain ⟨k, hceq, hL, hR⟩ := (isCorner_diagramOfHeights_iff hH hN).mp
      (hAeq ▸ (isCorner_sdiff_iff hA.1 hB hcs.1).mp hcs)
    refine ⟨k, hceq, ?_, hL, hR⟩; by_contra! hle
    exact (Finset.mem_sdiff.mp hcs.1).2 (hBeq ▸ (mem_diagramOfHeights_of_sub (k := k)
      (by rw [hceq]; ring)).mpr ⟨by have := hH.one_le k; rw [hceq]; omega,
        by rw [hceq]; dsimp only; omega⟩)
  · rintro ⟨k, rfl, hlt, hL, hR⟩; have := hH.one_le k
    have hcA : ((HA k : ℤ) - 1, (HA k : ℤ) - 1 + (k : ℤ)) ∈ A :=
      hAeq ▸ (mem_diagramOfHeights_of_sub (k := k) (by ring)).mpr ⟨by omega, by omega⟩
    have hcnB : ((HA k : ℤ) - 1, (HA k : ℤ) - 1 + (k : ℤ)) ∉ B := fun hm ↦ by
      have := (mem_diagramOfHeights_of_sub (k := k) (by ring)).mp (hBeq ▸ hm)
      dsimp only at this; omega
    exact (isCorner_sdiff_iff hA.1 hB (Finset.mem_sdiff.mpr ⟨hcA, hcnB⟩)).mpr
      (hAeq.symm ▸ (isCorner_diagramOfHeights_iff hH hN).mpr ⟨k, rfl, hL, hR⟩)
/-- On any skew strip diagram `A \ B` (`1 ≤ N`), corners coincide with maximal elements. -/
theorem isMax_iff_isCorner_of_skew (hN : 1 ≤ N) (hA : IsStripDiagram (N + 1) A)
    (hB : IsStripDiagram (N + 1) B) (hc : c ∈ A \ B) :
    IsCorner (A \ B) c ↔ IsMax (⟨c, hc⟩ : ↥(A \ B)) := by
  refine ⟨fun hcorner q hle ↦ ?_, isCorner_of_isMax hc⟩; by_contra hnotge
  have hle' : c ≤ q.1 := hle; have hne : c ≠ q.1 := fun heq ↦ hnotge (by subst heq; exact le_rfl)
  obtain ⟨hcA, hcB⟩ := Finset.mem_sdiff.mp hc; obtain ⟨hqA, _⟩ := Finset.mem_sdiff.mp q.2
  have hcS := mem_infiniteStrip.mp (hA.1 hcA); have hqS := mem_infiniteStrip.mp (hA.1 hqA)
  rcases Prod.le_def.mp hle' with ⟨hr, hcol⟩
  have : c.1 < q.1.1 ∨ c.2 < q.1.2 := by by_contra! h; exact hne (Prod.ext (by omega) (by omega))
  exact if h1 : c.1 < q.1.1 ∧ c.1 + 1 ≤ c.2 then
      hcorner.2.1 (Finset.mem_sdiff.mpr ⟨hA.2.2 hqA ⟨by omega, h1.2, by omega⟩ ⟨by omega, hcol⟩,
        fun h ↦ hcB (hB.2.2 h hcS ⟨by omega, le_rfl⟩)⟩)
    else hcorner.2.2 (Finset.mem_sdiff.mpr ⟨hA.2.2 hqA ⟨hcS.1, by omega, by omega⟩ ⟨hr, by omega⟩,
        fun h ↦ hcB (hB.2.2 h hcS ⟨le_rfl, by omega⟩)⟩)
/-- Directed Young graph on strip diagrams of width `M`: `D → D'` iff `D'` inserts one `c ∉ D`. -/
def youngDigraph (M : ℕ) : Digraph {D : Diagram // IsStripDiagram M D} :=
  ⟨fun D D' ↦ ∃ c ∉ D.1, D'.1 = insert c D.1⟩
lemma youngDigraph_def : youngDigraph M = ⟨fun D D' ↦ ∃ c ∉ D.1, D'.1 = insert c D.1⟩ := by rfl
@[simp] theorem youngDigraph_adj_iff {D D' : {D : Diagram // IsStripDiagram M D}} :
    (youngDigraph M).Adj D D' ↔ ∃ c ∉ D.1, D'.1 = insert c D.1 := by rfl
/-- Adding `c ∉ D.1` to form a strip diagram `D'` automatically makes `c` a corner of `D'.1`. -/
theorem youngDigraph_adj_iff_corner (D D' : {D : Diagram // IsStripDiagram M D}) :
    (youngDigraph M).Adj D D' ↔ ∃ c ∉ D.1, D'.1 = insert c D.1 ∧ IsCorner D'.1 c := by
  refine ⟨fun ⟨c, hcn, hins⟩ ↦ ⟨c, hcn, hins, ?_⟩, fun ⟨c, hcn, hins, _⟩ ↦ ⟨c, hcn, hins⟩⟩
  have hcD' : c ∈ D'.1 := hins ▸ Finset.mem_insert_self c D.1; have hcS := D'.2.1 hcD'
  refine ⟨hcD', fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rcases Finset.mem_insert.mp (hins ▸ h1) with heq | hm
    · exact absurd (congr_arg Prod.fst heq) (by omega)
    · exact hcn (D.2.2.2 hm hcS ⟨by omega, le_rfl⟩)
  · rcases Finset.mem_insert.mp (hins ▸ h2) with heq | hm
    · exact absurd (congr_arg Prod.snd heq) (by omega)
    · exact hcn (D.2.2.2 hm hcS ⟨le_rfl, by omega⟩)
/-- Single step of a diagram outline: `.right` ($\to$) or `.up` ($\uparrow$). -/
inductive OutlineStep : Type | right | up deriving DecidableEq, Repr
/-- Bijection encoding `.right ↦ 0` and `.up ↦ 1`. -/
def OutlineStep.toFin2 : OutlineStep ≃ Fin 2 where
  toFun s := OutlineStep.casesOn s 0 1
  invFun i := if i.val = 0 then .right else .up
  left_inv s := by cases s <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _, _⟩ <;> first | rfl | omega
@[simp] theorem OutlineStep.toFin2_right : OutlineStep.right.toFin2 = 0 := by rfl
@[simp] theorem OutlineStep.toFin2_up : OutlineStep.up.toFin2 = 1 := by rfl
@[simp] theorem OutlineStep.toFin2_symm_zero : OutlineStep.toFin2.symm 0 = .right := by rfl
@[simp] theorem OutlineStep.toFin2_symm_one : OutlineStep.toFin2.symm 1 = .up := by rfl
/-- Finite enumeration instance on `OutlineStep`. -/
@[instance_reducible] instance instFintypeOutlineStep : Fintype OutlineStep :=
  Fintype.ofEquiv (Fin 2) OutlineStep.toFin2.symm
/-- Outline of length `N`: a sequence `Fin N → OutlineStep`. -/
abbrev Outline (N : ℕ) : Type := Fin N → OutlineStep
variable {ξ η : Outline N}
/-- Bijection $g : \{\uparrow, \to\}^N \simeq (\mathrm{Fin}\,N \to \mathrm{Fin}\,2)$. -/
def outlineToConfig (N : ℕ) : Outline N ≃ (Fin N → Fin 2) :=
  Equiv.piCongrRight fun _ ↦ OutlineStep.toFin2
@[simp] theorem outlineToConfig_apply {i : Fin N} : outlineToConfig N ξ i = (ξ i).toFin2 := by rfl
@[simp] theorem outlineToConfig_symm_apply {x : Fin N → Fin 2} {i : Fin N} :
    (outlineToConfig N).symm x i = OutlineStep.toFin2.symm (x i) := by rfl
private def bottomRow (D : Diagram) (h : D.Nonempty) : ℤ := (D.image Prod.fst).max' (h.image _)
private lemma bottomRow_filter_nonempty (h : D.Nonempty) :
    (D.filter fun p ↦ p.1 = bottomRow D h).Nonempty := by
  obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.fst) (h.image _))
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpr⟩⟩
private def minColInRow (D : Diagram) (r : ℤ) (hr : (D.filter fun p ↦ p.1 = r).Nonempty) : ℤ :=
  -((D.filter fun p ↦ p.1 = r).image fun p ↦ -p.2).max' (hr.image fun p ↦ -p.2)
private lemma minColInRow_mem (r : ℤ) (hr : (D.filter fun p ↦ p.1 = r).Nonempty) :
    (r, minColInRow D r hr) ∈ D := by
  obtain ⟨⟨pr, pc⟩, hp, hpc⟩ := Finset.mem_image.mp (Finset.max'_mem
    ((D.filter fun p ↦ p.1 = r).image fun p ↦ -p.2) (hr.image fun p ↦ -p.2))
  obtain ⟨hpD, hpr⟩ := Finset.mem_filter.mp hp; dsimp only at hpr hpc
  subst hpr; rw [minColInRow, ← hpc, neg_neg]; exact hpD
private lemma minColInRow_le (r : ℤ) (hr : (D.filter fun p ↦ p.1 = r).Nonempty) {c : ℤ}
    (hc : (r, c) ∈ D) : minColInRow D r hr ≤ c :=
  neg_le.mp (Finset.le_max' ((D.filter fun p ↦ p.1 = r).image fun p ↦ -p.2) (-c)
    (Finset.mem_image.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨hc, rfl⟩, rfl⟩))
/-- Bottom-left cell of a nonempty diagram `D`: largest row `r`, then smallest column `c`. -/
def bottomLeftCell (D : Diagram) (h : D.Nonempty) : ℤ × ℤ :=
  (bottomRow D h, minColInRow D (bottomRow D h) (bottomRow_filter_nonempty h))
/-- `bottomLeftCell D h` belongs to `D`. -/
theorem bottomLeftCell_mem (D : Diagram) (h : D.Nonempty) : bottomLeftCell D h ∈ D :=
  minColInRow_mem (bottomRow D h) (bottomRow_filter_nonempty h)
/-- Uniqueness characterization of `bottomLeftCell D h`. -/
theorem bottomLeftCell_eq_iff (h : D.Nonempty) :
    bottomLeftCell D h = p ↔ p ∈ D ∧ (∀ q ∈ D, q.1 ≤ p.1) ∧ (∀ c, (p.1, c) ∈ D → p.2 ≤ c) := by
  have hle : ∀ {q : ℤ × ℤ}, q ∈ D → q.1 ≤ bottomRow D h := fun hq ↦
    Finset.le_max' (D.image Prod.fst) _ (Finset.mem_image.mpr ⟨_, hq, rfl⟩)
  refine ⟨fun heq ↦ heq ▸ ⟨bottomLeftCell_mem D h, fun _ hq ↦ hle hq,
    fun _ hc ↦ minColInRow_le _ (bottomRow_filter_nonempty h) hc⟩, fun ⟨hpD, hmax, hm⟩ ↦ ?_⟩
  have hbD := bottomLeftCell_mem D h; have hreq : bottomRow D h = p.1 :=
    le_antisymm (hmax _ hbD) (hle hpD)
  exact Prod.ext hreq (le_antisymm (minColInRow_le _ (bottomRow_filter_nonempty h)
    (hreq.symm ▸ hpD)) (hm (bottomLeftCell D h).2 (hreq ▸ hbD)))
private lemma greedy_measure_lt {p' : ℤ × ℤ} (hp' : p' ∈ D) (hstep : p'.2 - p'.1 = p.2 - p.1 + 1) :
    (D.filter fun q ↦ p'.2 - p'.1 < q.2 - q.1).card <
      (D.filter fun q ↦ p.2 - p.1 < q.2 - q.1).card := by
  apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun q hq ↦ by simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, by omega⟩, fun heq ↦ ?_⟩
  have hm : p' ∈ D.filter fun q ↦ p.2 - p.1 < q.2 - q.1 := Finset.mem_filter.mpr ⟨hp', by omega⟩
  rw [← heq] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2
/-- Greedy outline walk from `p` in `D`: step right if in `D`, else step up if in `D`. -/
def greedyOutlineFrom (D : Diagram) (p : ℤ × ℤ) : List OutlineStep :=
  if hr : (p.1, p.2 + 1) ∈ D then
    have := greedy_measure_lt (p := p) hr (by ring); .right :: greedyOutlineFrom D (p.1, p.2 + 1)
  else if hu : (p.1 - 1, p.2) ∈ D then
    have := greedy_measure_lt (p := p) hu (by ring); .up :: greedyOutlineFrom D (p.1 - 1, p.2)
  else []
termination_by (D.filter fun q ↦ p.2 - p.1 < q.2 - q.1).card
/-- Single-step unfolding equation for `greedyOutlineFrom`. -/
theorem greedyOutlineFrom_eq (D : Diagram) (p : ℤ × ℤ) : greedyOutlineFrom D p =
    if (p.1, p.2 + 1) ∈ D then .right :: greedyOutlineFrom D (p.1, p.2 + 1)
    else if (p.1 - 1, p.2) ∈ D then .up :: greedyOutlineFrom D (p.1 - 1, p.2) else [] := by
  rw [greedyOutlineFrom]; split_ifs <;> rfl
/-- Literal bottom-left greedy outline list of `D`. -/
def greedyOutlineList (D : Diagram) : List OutlineStep :=
  if h : D.Nonempty then greedyOutlineFrom D (bottomLeftCell D h) else []
lemma greedyOutlineList_def :
    greedyOutlineList D = if h : D.Nonempty then greedyOutlineFrom D (bottomLeftCell D h) else [] :=
  by rfl
/-- Errata counterexample: `D₀ = {(0, 0)}` is justified and line-convex with outline `[]`. -/
theorem singleton_zero_counterexample :
    let D₀ : Diagram := {(0, 0)}
    (0, 0) ∈ D₀ ∧ ↑D₀ ⊆ infiniteStrip 3 ∧ IsRowJustified 3 D₀ ∧ IsColJustified 3 D₀ ∧
      IsLineConvex D₀ ∧ (greedyOutlineList D₀).length = 0 := by
  dsimp only; refine ⟨by simp, fun p hp ↦ ?_, fun r c c' h hs _ ↦ ?_, fun r r' c h hs _ ↦ ?_,
    fun p q u hp hq hpu huq _ ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_singleton] at hp; subst hp; simp
  · rw [Finset.mem_singleton, Prod.mk.injEq] at h; simp only [mem_infiniteStrip] at hs
    exact Finset.mem_singleton.mpr (Prod.ext h.1 (by omega))
  · rw [Finset.mem_singleton, Prod.mk.injEq] at h; simp only [mem_infiniteStrip] at hs
    exact Finset.mem_singleton.mpr (Prod.ext (by omega) h.2)
  · rw [Finset.mem_singleton] at hp hq; subst hp; subst hq; simp [le_antisymm huq hpu]
  · have hne : ({((0 : ℤ), (0 : ℤ))} : Diagram).Nonempty := Finset.singleton_nonempty _
    have hbl : bottomLeftCell {(0, 0)} hne = (0, 0) :=
      (bottomLeftCell_eq_iff hne).mpr ⟨by simp, by simp, by simp⟩
    rw [greedyOutlineList_def]; simp only [hne, ↓reduceDIte, hbl]; rw [greedyOutlineFrom_eq]; simp
private lemma bottomLeftCell_diagramOfHeights {H : Fin (N + 1) → ℕ}
    (hH : IsValidHeightProfile H) (hne : (diagramOfHeights H).Nonempty) :
    bottomLeftCell (diagramOfHeights H) hne = ((H 0 : ℤ) - 1, (H 0 : ℤ) - 1) := by
  have := hH.one_le 0; refine (bottomLeftCell_eq_iff hne).mpr
    ⟨mem_diagramOfHeights.mpr ⟨0, by simp, by omega, by omega⟩, fun q hq ↦ ?_,
      fun _ hc ↦ (diagramOfHeights_subset_infiniteStrip H hc).2.1⟩
  obtain ⟨k, _, _, _⟩ := mem_diagramOfHeights.mp hq
  have := (isValidHeightProfile_bounds hH (Fin.zero_le k)).1; omega
private lemma greedyOutlineFrom_step {H : Fin (N + 1) → ℕ} (hH : IsValidHeightProfile H)
    (i : Fin N) : greedyOutlineFrom (diagramOfHeights H)
      ((H i.castSucc : ℤ) - 1, (H i.castSucc : ℤ) - 1 + (i.castSucc : ℤ)) =
      (if H i.castSucc = H i.succ then OutlineStep.right else OutlineStep.up) ::
        greedyOutlineFrom (diagramOfHeights H)
          ((H i.succ : ℤ) - 1, (H i.succ : ℤ) - 1 + (i.succ : ℤ)) := by
  have hstep := hH.2 i; have h1 := hH.one_le i.succ; rw [greedyOutlineFrom_eq]; dsimp only
  have hsub1 : ((H i.castSucc : ℤ) - 1 + (i.castSucc : ℤ) + 1) - ((H i.castSucc : ℤ) - 1) =
      (i.succ : ℤ) := by rw [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
  by_cases heq : H i.castSucc = H i.succ
  · have hr : ((H i.castSucc : ℤ) - 1, (H i.castSucc : ℤ) - 1 + (i.castSucc : ℤ) + 1) ∈
        diagramOfHeights H := (mem_diagramOfHeights_of_sub hsub1).mpr ⟨by omega, by omega⟩
    have hpt : ((H i.castSucc : ℤ) - 1, (H i.castSucc : ℤ) - 1 + (i.castSucc : ℤ) + 1) =
        ((H i.succ : ℤ) - 1, (H i.succ : ℤ) - 1 + (i.succ : ℤ)) := by
      simp only [heq, Fin.val_castSucc, Fin.val_succ]; ext <;> push_cast <;> ring
    simp only [hr, ↓reduceIte]; rw [hpt]; simp only [heq, ↓reduceIte]
  · have hdiff1 : H i.castSucc = H i.succ + 1 := by omega
    have hnr : ((H i.castSucc : ℤ) - 1, (H i.castSucc : ℤ) - 1 + (i.castSucc : ℤ) + 1) ∉
        diagramOfHeights H := fun hm ↦ by
      have := (mem_diagramOfHeights_of_sub hsub1).mp hm; dsimp only at this; omega
    have hu := (mem_diagramOfHeights_of_sub (H := H) (k := i.succ)
      (p := ((H i.castSucc : ℤ) - 1 - 1, (H i.castSucc : ℤ) - 1 + (i.castSucc : ℤ)))
      (by dsimp only; rw [Fin.val_castSucc, Fin.val_succ]; push_cast; ring)).mpr
      ⟨by omega, by omega⟩
    have hpt : ((H i.castSucc : ℤ) - 1 - 1, (H i.castSucc : ℤ) - 1 + (i.castSucc : ℤ)) =
        ((H i.succ : ℤ) - 1, (H i.succ : ℤ) - 1 + (i.succ : ℤ)) := by
      simp only [hdiff1, Fin.val_castSucc, Fin.val_succ]; ext <;> push_cast <;> ring
    simp only [hnr, hu, ↓reduceIte]; rw [hpt]; simp only [heq, ↓reduceIte]
private lemma greedyOutlineFrom_heights {H : Fin (N + 1) → ℕ} (hH : IsValidHeightProfile H)
    (k : Fin (N + 1)) : greedyOutlineFrom (diagramOfHeights H)
      ((H k : ℤ) - 1, (H k : ℤ) - 1 + (k : ℤ)) = ((List.finRange N).drop k.val).map fun i : Fin N ↦
        if H i.castSucc = H i.succ then OutlineStep.right else OutlineStep.up := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = N - k.val := ⟨N - k.val, rfl⟩
  induction m generalizing k with
  | zero =>
    have hkN : k.val = N := by have := k.isLt; omega
    rw [greedyOutlineFrom_eq]; dsimp only
    have hnr : ((H k : ℤ) - 1, (H k : ℤ) - 1 + (k : ℤ) + 1) ∉ diagramOfHeights H := fun h ↦ by
      have := mem_infiniteStrip.mp (diagramOfHeights_subset_infiniteStrip H h); omega
    have hnu : ((H k : ℤ) - 1 - 1, (H k : ℤ) - 1 + (k : ℤ)) ∉ diagramOfHeights H := fun h ↦ by
      have := mem_infiniteStrip.mp (diagramOfHeights_subset_infiniteStrip H h); omega
    simp only [hnr, hnu, ↓reduceIte]; simp [hkN]
  | succ m ih =>
    let i : Fin N := ⟨k.val, by omega⟩; have hcast : i.castSucc = k := rfl
    have hlt : k.val < (List.finRange N).length := by rw [List.length_finRange]; omega
    have hdrop : (List.finRange N).drop k.val = i :: (List.finRange N).drop i.succ.val := by
      simpa [i] using List.drop_eq_getElem_cons hlt
    conv_lhs => rw [← hcast, greedyOutlineFrom_step hH i]
    rw [hdrop, List.map_cons, ih i.succ (by simp [i]; omega)]
/-- Explicit diagonal-step formula for `greedyOutlineList D` on a strip diagram of width `N + 1`. -/
theorem greedyOutlineList_eq_map (hD : IsStripDiagram (N + 1) D) :
    greedyOutlineList D = (List.finRange N).map fun i : Fin N ↦
      if diagHeight (N + 1) D i.castSucc = diagHeight (N + 1) D i.succ
      then OutlineStep.right else OutlineStep.up := by
  have hH := isValidHeightProfile_diagHeight hD; have hDeq := eq_diagramOfHeights_diagHeight hD
  have hne : (diagramOfHeights (diagHeight (N + 1) D)).Nonempty :=
    hDeq ▸ ⟨(0, 0), hD.2.1 (mem_baseRow.mpr ⟨rfl, le_rfl, by omega⟩)⟩
  rw [greedyOutlineList_def]; conv_lhs => rw [hDeq]
  simpa [hne, bottomLeftCell_diagramOfHeights hH hne] using greedyOutlineFrom_heights hH 0
/-- For every strip diagram `D` of width `N + 1`, `(greedyOutlineList D).length = N`. -/
theorem length_greedyOutlineList (hD : IsStripDiagram (N + 1) D) :
    (greedyOutlineList D).length = N := by rw [greedyOutlineList_eq_map hD]; simp
/-- Outline $h(D) \in \{\uparrow, \to\}^N$ of a strip diagram `D` of width `N + 1`. -/
def diagramOutline (hD : IsStripDiagram (N + 1) D) : Outline N :=
  fun i ↦ (greedyOutlineList D)[i.val]'(by rw [length_greedyOutlineList hD]; exact i.isLt)
lemma diagramOutline_def (hD : IsStripDiagram (N + 1) D) (i : Fin N) : diagramOutline hD i =
    (greedyOutlineList D)[i.val]'(by rw [length_greedyOutlineList hD]; exact i.isLt) := by rfl
@[simp] theorem diagramOutline_apply (hD : IsStripDiagram (N + 1) D) (i : Fin N) :
    diagramOutline hD i = if diagHeight (N + 1) D i.castSucc = diagHeight (N + 1) D i.succ
      then OutlineStep.right else OutlineStep.up := by
  simp [diagramOutline_def, greedyOutlineList_eq_map hD]
/-- Exact height-difference formula for `outlineToConfig N (diagramOutline hD)`. -/
theorem outlineToConfig_diagramOutline_val (hD : IsStripDiagram (N + 1) D) (i : Fin N) :
    (outlineToConfig N (diagramOutline hD) i).val =
      diagHeight (N + 1) D i.castSucc - diagHeight (N + 1) D i.succ := by
  have := (isValidHeightProfile_diagHeight hD).2 i
  simp only [outlineToConfig_apply, diagramOutline_apply]; split_ifs with heq; · simp [heq]
  · simp only [OutlineStep.toFin2_up, Fin.val_one]; omega
private lemma sum_ite_castSucc_eq (f : Fin N → ℕ) (j : Fin N) :
    (∑ i : Fin N, if j.val ≤ i.val then f i else 0) =
      f j + ∑ i : Fin N, if j.succ.val ≤ i.val then f i else 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_comm]; simp only [le_refl, ↓reduceIte]
  congr 1; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [Fin.val_succ, show ¬ j.val + 1 ≤ j.val by omega, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  by_cases hle : j.val ≤ i.val <;> simp [hle, show (j.val + 1 ≤ i.val) ↔ j.val ≤ i.val by omega]
/-- Telescoping formula expressing `diagHeight (N + 1) D k` from the last diagonal and outline. -/
theorem diagHeight_eq_last_add_sum (hD : IsStripDiagram (N + 1) D) (k : Fin (N + 1)) :
    diagHeight (N + 1) D k = diagHeight (N + 1) D ⟨N, Nat.lt_succ_self N⟩ +
      ∑ i : Fin N, if k.val ≤ i.val then (outlineToConfig N (diagramOutline hD) i).val else 0 := by
  have hH := isValidHeightProfile_diagHeight hD
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = N - k.val := ⟨N - k.val, rfl⟩
  induction m generalizing k with
  | zero =>
    have hkeq : k = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
    subst hkeq; have hs : (∑ i : Fin N,
        if N ≤ i.val then (outlineToConfig N (diagramOutline hD) i).val else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Nat.not_le.mpr i.isLt]
    dsimp only; omega
  | succ m ih =>
    set j : Fin N := ⟨k.val, by omega⟩; have hcast : j.castSucc = k := rfl
    have ihs := ih j.succ (by simp [j]; omega)
    have hsp := sum_ite_castSucc_eq (fun i ↦ (outlineToConfig N (diagramOutline hD) i).val) j
    change (∑ i : Fin N, if k.val ≤ i.val then _ else 0) = _ at hsp
    have hs := (hH.2 j).1; have hv := outlineToConfig_diagramOutline_val hD j
    rw [hcast] at hs hv; omega
/-- Strip-diagram uniqueness: `(D.card, diagramOutline hD)` uniquely determines `D`. -/
theorem eq_of_isStripDiagram_of_card_eq_of_diagramOutline_eq (hD₁ : IsStripDiagram (N + 1) D₁)
    (hD₂ : IsStripDiagram (N + 1) D₂) (hcard : D₁.card = D₂.card)
    (hout : diagramOutline hD₁ = diagramOutline hD₂) : D₁ = D₂ := by
  set S : Fin (N + 1) → ℕ := fun k ↦
    ∑ i : Fin N, if k.val ≤ i.val then (outlineToConfig N (diagramOutline hD₁) i).val else 0
  have hc : ∀ {D : Diagram} (hD : IsStripDiagram (N + 1) D),
      diagramOutline hD = diagramOutline hD₁ →
      D.card = (N + 1) * diagHeight (N + 1) D ⟨N, Nat.lt_succ_self N⟩ + ∑ k, S k := fun hD ho ↦ by
    rw [card_eq_sum_diagHeight hD, Finset.sum_congr rfl fun k _ ↦ by
      simpa only [S, ho] using diagHeight_eq_last_add_sum hD k]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul]
  have hs1 := hc hD₁ rfl; have hs2 := hc hD₂ hout.symm
  have hlast := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) (by omega :
    (N + 1) * diagHeight (N + 1) D₁ ⟨N, Nat.lt_succ_self N⟩ =
      (N + 1) * diagHeight (N + 1) D₂ ⟨N, Nat.lt_succ_self N⟩)
  rw [eq_diagramOfHeights_diagHeight hD₁, eq_diagramOfHeights_diagHeight hD₂,
    show diagHeight (N + 1) D₁ = diagHeight (N + 1) D₂ by
      ext k; rw [diagHeight_eq_last_add_sum hD₁ k, diagHeight_eq_last_add_sum hD₂ k, hout, hlast]]
/-- Minimal strip diagram $B_\xi$ of width `N + 1` with outline `ξ`. -/
def minStripDiagram (ξ : Outline N) : Diagram := diagramOfHeights fun k : Fin (N + 1) ↦
  1 + ∑ i : Fin N, if k.val ≤ i.val then (outlineToConfig N ξ i).val else 0
lemma minStripDiagram_def : minStripDiagram ξ = diagramOfHeights fun k : Fin (N + 1) ↦
    1 + ∑ i : Fin N, if k.val ≤ i.val then (outlineToConfig N ξ i).val else 0 := by rfl
@[simp] theorem diagHeight_minStripDiagram (ξ : Outline N) (k : Fin (N + 1)) :
    diagHeight (N + 1) (minStripDiagram ξ) k =
      1 + ∑ i : Fin N, if k.val ≤ i.val then (outlineToConfig N ξ i).val else 0 :=
  diagHeight_diagramOfHeights _ k
/-- `minStripDiagram ξ` satisfies `IsStripDiagram (N + 1) (minStripDiagram ξ)`. -/
theorem isStripDiagram_minStripDiagram (ξ : Outline N) :
    IsStripDiagram (N + 1) (minStripDiagram ξ) := by
  rw [minStripDiagram_def, isStripDiagram_iff_exists_heightProfile]
  refine ⟨_, ⟨?_, fun j ↦ ?_⟩, rfl⟩
  · have hs : (∑ i : Fin N, if N ≤ i.val then (outlineToConfig N ξ i).val else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Nat.not_le.mpr i.isLt]
    dsimp only; omega
  · have hsp := sum_ite_castSucc_eq (fun i ↦ (outlineToConfig N ξ i).val) j
    have := (outlineToConfig N ξ j).isLt; dsimp only [Fin.val_castSucc]; omega
@[simp] theorem diagramOutline_minStripDiagram (ξ : Outline N) :
    diagramOutline (isStripDiagram_minStripDiagram ξ) = ξ := by
  apply (outlineToConfig N).injective; ext j : 1; apply Fin.ext
  rw [outlineToConfig_diagramOutline_val, diagHeight_minStripDiagram, diagHeight_minStripDiagram]
  have hsp := sum_ite_castSucc_eq (fun i ↦ (outlineToConfig N ξ i).val) j
  dsimp only [Fin.val_castSucc]; omega
/-- Adding `m` to all diagonal heights prepends `shiftedStrip M m` and shifts by `(m, m)`. -/
theorem diagramOfHeights_add_const (m : ℕ) (H : Fin M → ℕ) : diagramOfHeights (fun k ↦ m + H k) =
    shiftedStrip M m ∪ translateDiagram (m, m) (diagramOfHeights H) := by
  ext p; simp only [Finset.mem_union, mem_shiftedStrip, mem_translateDiagram, mem_diagramOfHeights,
    Prod.fst_sub, Prod.snd_sub]; refine ⟨fun ⟨k, _, h0, hlt⟩ ↦ ?_, ?_⟩
  · push_cast at hlt
    exact if hpm : p.1 < m then Or.inl ⟨h0, hpm, by omega, by have := k.isLt; omega⟩
      else Or.inr ⟨k, by omega, by omega, by omega⟩
  · exact fun h ↦ h.elim (fun ⟨h0, _, _, _⟩ ↦
      ⟨⟨(p.2 - p.1).toNat, by omega⟩, by simp; omega, h0, by push_cast; omega⟩)
      fun ⟨k, _, _, _⟩ ↦ ⟨k, by omega, by omega, by push_cast; omega⟩
/-- Every strip diagram `B` with `diagramOutline hB = ξ` decomposes via `minStripDiagram ξ`. -/
theorem eq_shiftedStrip_union_translate_minStripDiagram (hB : IsStripDiagram (N + 1) B)
    (hout : diagramOutline hB = ξ) : let m := diagHeight (N + 1) B ⟨N, Nat.lt_succ_self N⟩ - 1
    B = shiftedStrip (N + 1) m ∪ translateDiagram (m, m) (minStripDiagram ξ) := by
  intro m; have := (isValidHeightProfile_diagHeight hB).1
  have hHeq : diagHeight (N + 1) B = fun k ↦ m + diagHeight (N + 1) (minStripDiagram ξ) k := by
    ext k; rw [diagHeight_eq_last_add_sum hB k, hout, diagHeight_minStripDiagram]; omega
  rw [eq_diagramOfHeights_diagHeight hB, hHeq, diagramOfHeights_add_const,
    ← eq_diagramOfHeights_diagHeight (isStripDiagram_minStripDiagram ξ)]
private lemma shiftedStrip_union_translate_sdiff {m : ℕ} (hA : ↑A ⊆ infiniteStrip M) :
    (shiftedStrip M m ∪ translateDiagram (m, m) A) \
      (shiftedStrip M m ∪ translateDiagram (m, m) B) = translateDiagram (m, m) (A \ B) := by
  rw [translateDiagram_sdiff]; ext p
  simp only [Finset.mem_sdiff, Finset.mem_union, mem_shiftedStrip, mem_translateDiagram]
  refine ⟨fun ⟨hpA, hpn⟩ ↦ hpA.elim (fun h ↦ False.elim (hpn (Or.inl h)))
    fun h ↦ ⟨h, fun hb ↦ hpn (Or.inr hb)⟩, fun ⟨hpT, hpn⟩ ↦ ⟨Or.inr hpT, ?_⟩⟩
  have hS := mem_infiniteStrip.mp (hA hpT); simp only [Prod.fst_sub] at hS
  exact fun h ↦ h.elim (fun _ ↦ by omega) fun h2 ↦ hpn h2
private lemma isStripDiagram_shifted_add {m : ℕ} (hD : IsStripDiagram (N + 1) D) :
    ∃ hD' : IsStripDiagram (N + 1) (shiftedStrip (N + 1) m ∪ translateDiagram (m, m) D),
      diagramOutline hD' = diagramOutline hD := by
  set H' : Fin (N + 1) → ℕ := fun k ↦ m + diagHeight (N + 1) D k
  have hH := isValidHeightProfile_diagHeight hD
  have hH' : IsValidHeightProfile H' := ⟨by have := hH.1; simp [H']; omega,
    fun i ↦ by have := hH.2 i; simp [H']; omega⟩
  have heq : diagramOfHeights H' = shiftedStrip (N + 1) m ∪ translateDiagram (m, m) D := by
    dsimp only [H']; rw [diagramOfHeights_add_const, ← eq_diagramOfHeights_diagHeight hD]
  refine ⟨isStripDiagram_iff_exists_heightProfile.mpr ⟨H', hH', heq.symm⟩,
    (outlineToConfig N).injective ?_⟩; ext i : 1; apply Fin.ext
  rw [outlineToConfig_diagramOutline_val, outlineToConfig_diagramOutline_val, ← heq,
    diagHeight_diagramOfHeights, diagHeight_diagramOfHeights]; dsimp only [H']; omega
/-- Literal skew diagram family $D^{N+1}_{\xi, \eta}$ (`A \ B` for `B ⊆ A` with outlines `ξ, η`). -/
def rawSkewDiagrams (N : ℕ) (ξ η : Outline N) : Set Diagram :=
  {D | ∃ A B, ∃ (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B),
    B ⊆ A ∧ diagramOutline hB = ξ ∧ diagramOutline hA = η ∧ D = A \ B}
@[simp] theorem mem_rawSkewDiagrams : D ∈ rawSkewDiagrams N ξ η ↔
    ∃ A B, ∃ (hA : IsStripDiagram (N + 1) A) (hB : IsStripDiagram (N + 1) B),
      B ⊆ A ∧ diagramOutline hB = ξ ∧ diagramOutline hA = η ∧ D = A \ B := by rfl
/-- Canonical translation-irredundant representatives `A \ minStripDiagram ξ`. -/
def skewDiagrams (N : ℕ) (ξ η : Outline N) : Set Diagram :=
  {D | ∃ A, ∃ (hA : IsStripDiagram (N + 1) A),
    minStripDiagram ξ ⊆ A ∧ diagramOutline hA = η ∧ D = A \ minStripDiagram ξ}
@[simp] theorem mem_skewDiagrams : D ∈ skewDiagrams N ξ η ↔ ∃ A, ∃ (hA : IsStripDiagram (N + 1) A),
    minStripDiagram ξ ⊆ A ∧ diagramOutline hA = η ∧ D = A \ minStripDiagram ξ := by rfl
/-- Every canonical skew diagram in `skewDiagrams N ξ η` lies in `rawSkewDiagrams N ξ η`. -/
theorem skewDiagrams_subset_rawSkewDiagrams (N : ℕ) (ξ η : Outline N) :
    skewDiagrams N ξ η ⊆ rawSkewDiagrams N ξ η := fun _ ⟨A, hA, hs, ho, hD⟩ ↦
  ⟨A, minStripDiagram ξ, hA, isStripDiagram_minStripDiagram ξ, hs,
    diagramOutline_minStripDiagram ξ, ho, hD⟩
/-- Distinct diagrams in `skewDiagrams N ξ η` have strictly distinct cardinalities. -/
theorem injOn_card_skewDiagrams (N : ℕ) (ξ η : Outline N) :
    Set.InjOn Finset.card (skewDiagrams N ξ η) := by
  rintro D₁ ⟨A₁, hA₁, hs₁, ho₁, rfl⟩ D₂ ⟨A₂, hA₂, hs₂, ho₂, rfl⟩ hcard
  have hc₁ := Finset.card_sdiff_add_card_eq_card hs₁
  have hc₂ := Finset.card_sdiff_add_card_eq_card hs₂
  rw [eq_of_isStripDiagram_of_card_eq_of_diagramOutline_eq hA₁ hA₂ (by omega) (ho₁.trans ho₂.symm)]
/-- `rawSkewDiagrams N ξ η` consists of diagonal translations of `D ∈ skewDiagrams N ξ η`. -/
theorem mem_rawSkewDiagrams_iff_exists_skewDiagrams {N : ℕ} {ξ η : Outline N} {D' : Diagram} :
    D' ∈ rawSkewDiagrams N ξ η ↔
      ∃ D ∈ skewDiagrams N ξ η, ∃ m : ℕ, D' = translateDiagram (m, m) D := by
  constructor
  · rintro ⟨A', B', hA', hB', hsub', houtB, houtA, rfl⟩
    have := (isValidHeightProfile_diagHeight hB').1
    set m := diagHeight (N + 1) B' ⟨N, Nat.lt_succ_self N⟩ - 1
    have hle : ∀ k, m + diagHeight (N + 1) (minStripDiagram ξ) k ≤ diagHeight (N + 1) A' k :=
      fun k ↦ by
        have := (subset_iff_diagHeight_le hA' hB').mp hsub' k
        have hBk := diagHeight_eq_last_add_sum hB' k; rw [houtB] at hBk
        have := diagHeight_minStripDiagram ξ k; omega
    set HA : Fin (N + 1) → ℕ := fun k ↦ diagHeight (N + 1) A' k - m
    have hv := isValidHeightProfile_diagHeight hA'
    have hHA : IsValidHeightProfile HA := ⟨by
        have := hle ⟨N, Nat.lt_succ_self N⟩; have := diagHeight_minStripDiagram ξ ⟨N, by omega⟩
        simp only [HA]; omega, fun i ↦ by
        have := hv.2 i; have := hle i.succ; have := hle i.castSucc; simp only [HA]; omega⟩
    let A := diagramOfHeights HA
    have hA : IsStripDiagram (N + 1) A := isStripDiagram_iff_exists_heightProfile.mpr ⟨HA, hHA, rfl⟩
    have hmin : minStripDiagram ξ ⊆ A := (subset_iff_diagHeight_le hA
      (isStripDiagram_minStripDiagram ξ)).mpr fun k ↦ by
        rw [diagHeight_diagramOfHeights]; have := hle k; simp only [HA]; omega
    have hA'_eq : A' = shiftedStrip (N + 1) m ∪ translateDiagram (m, m) A := by
      rw [eq_diagramOfHeights_diagHeight hA', show diagHeight (N + 1) A' = fun k ↦ m + HA k by
        ext k; have := hle k; simp only [HA]; omega, diagramOfHeights_add_const]
    obtain ⟨hA'', houtA''⟩ := isStripDiagram_shifted_add (m := m) hA
    refine ⟨A \ minStripDiagram ξ, ⟨A, hA, hmin, houtA''.symm.trans
      ((by congr 1; exact hA'_eq.symm : _ = diagramOutline hA').trans houtA), rfl⟩, m, ?_⟩
    rw [hA'_eq, eq_shiftedStrip_union_translate_minStripDiagram hB' houtB,
      shiftedStrip_union_translate_sdiff hA.1]
  · rintro ⟨D, ⟨A, hA, hsub, houtA, rfl⟩, m, rfl⟩
    obtain ⟨hA', houtA'⟩ := isStripDiagram_shifted_add (m := m) hA
    obtain ⟨hB', houtB'⟩ := isStripDiagram_shifted_add (m := m) (isStripDiagram_minStripDiagram ξ)
    exact ⟨_, _, hA', hB', Finset.union_subset_union le_rfl (translateDiagram_subset_iff.mpr hsub),
      houtB'.trans (diagramOutline_minStripDiagram ξ), houtA'.trans houtA,
      (shiftedStrip_union_translate_sdiff hA.1).symm⟩
/-- Unconditional uniqueness of the canonical representative `D ∈ skewDiagrams N ξ η`. -/
theorem eq_of_mem_skewDiagrams_of_translateDiagram_eq (h₁ : D₁ ∈ skewDiagrams N ξ η)
    (h₂ : D₂ ∈ skewDiagrams N ξ η) {m₁ m₂ : ℕ}
    (heq : translateDiagram (m₁, m₁) D₁ = translateDiagram (m₂, m₂) D₂) : D₁ = D₂ :=
  injOn_card_skewDiagrams N ξ η h₁ h₂ (by simpa using congr_arg Finset.card heq)
/-- Every nonempty `D' ∈ rawSkewDiagrams N ξ η` has a unique `(D, m)` in `skewDiagrams N ξ η`. -/
theorem existsUnique_skewDiagrams_translate_of_nonempty (hD' : D' ∈ rawSkewDiagrams N ξ η)
    (hne : D'.Nonempty) :
    ∃! dm : Diagram × ℕ, dm.1 ∈ skewDiagrams N ξ η ∧ D' = translateDiagram (dm.2, dm.2) dm.1 := by
  obtain ⟨D, hD, m, rfl⟩ := mem_rawSkewDiagrams_iff_exists_skewDiagrams.mp hD'
  refine ⟨(D, m), ⟨hD, rfl⟩, ?_⟩; rintro ⟨D₂, m₂⟩ ⟨hD₂, heq⟩
  have hDeq : D₂ = D := eq_of_mem_skewDiagrams_of_translateDiagram_eq hD₂ hD heq.symm
  rw [hDeq] at heq ⊢; obtain ⟨p, hp⟩ := hne
  have hposZ : (0 : ℤ) < D.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, mem_translateDiagram.mp hp⟩
  have hs : ∀ r : ℕ, ∑ q ∈ translateDiagram (r, r) D, q.1 = (∑ q ∈ D, q.1) + D.card * (r : ℤ) :=
    fun r ↦ by rw [translateDiagram_def, Finset.sum_map]; simp [Finset.sum_add_distrib]
  have hsum_eq := congr_arg (fun S : Diagram ↦ ∑ q ∈ S, q.1) heq; rw [hs m, hs m₂] at hsum_eq
  have : (m : ℤ) = (m₂ : ℤ) := mul_left_cancel₀ hposZ.ne' (by linarith)
  exact Prod.ext rfl (by omega)
/-- Shifted shape $D_{X, n} = \bigcup_{0 \le j < n} ((j, j) + X)$. -/
def shiftedShape (X : Diagram) (n : ℕ) : Diagram :=
  (Finset.range n).biUnion fun j ↦ translateDiagram (j, j) X
lemma shiftedShape_def :
    shiftedShape X n = (Finset.range n).biUnion fun j ↦ translateDiagram (j, j) X := by rfl
@[simp] theorem mem_shiftedShape :
    p ∈ shiftedShape X n ↔ ∃ j < n, p - ((j : ℤ), (j : ℤ)) ∈ X := by simp [shiftedShape]
@[simp] theorem shiftedShape_zero (X : Diagram) : shiftedShape X 0 = ∅ := by ext p; simp
@[simp] theorem shiftedShape_one : shiftedShape X 1 = X := by ext p; simp [Prod.mk_zero_zero]
@[simp] theorem shiftedShape_baseRow : shiftedShape (baseRow M) n = shiftedStrip M n := by rfl

end Papers.arxiv_2605_29520
