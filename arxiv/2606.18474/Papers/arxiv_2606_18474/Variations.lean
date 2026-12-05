module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "Tuples as sets",
   arXiv:2606.18474, https://arxiv.org/abs/2606.18474v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18474.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Tuples as Sets: Problem Variations

This module formalizes the variations on set-theoretic tuple encodings studied in Section 6 of
Adrian Ducourtial, *Tuples as sets* (`arXiv:2606.18474v1`), under standard Lean axioms:

1. **The empty set**: allowing $\emptyset$ at every positive level and formalizing Wiener's
   ordered-pair map $f_W(x_1, x_2) = \{\{\emptyset, \{x_1\}\}, \{\{x_2\}\}\} \in D^\emptyset_3$,
   its membership in $\mathcal{F}^{(2),\emptyset}_3$, and its injectivity.
2. **Cardinality bounds**: restricting subsets and function families at each positive level to
   cardinality at most $c \ge 1$, embedding into the unrestricted hierarchy, characterizing
   $c = 1$ over nontrivial domains, and verifying $(2, 2)$ for $c = 2$.
3. **Finite atom domains**: proving $|D_0|^k \le |D_n|$ for good pairs over finite $D_0$.
4. **Total orders (pairwise-distinct tuples)**: defining Kuratowski's chain map in
   $\mathcal{F}^{(k)}_2$, restricting it to pairwise-distinct $k$-tuples $(D_0^k)^*$, proving
   its injectivity for all $k \ge 1$, and showing agreement with $f_K$ for $k = 2$.
5. **Multisets**: defining the iterated nonempty multiset hierarchy $\widetilde{D}_n$ and
   function classes $\widetilde{\mathcal{F}}^{(k)}_n$, proving membership of the binary-weighted
   encoding in $\widetilde{\mathcal{F}}^{(k)}_1$, and proving its injectivity for all $k \ge 1$.

The final paragraph of Section 6 (cumulativity) is an informal discussion without propositions.

## Main declarations

- `Papers.arxiv_2606_18474.IteratedFinset`, `Papers.arxiv_2606_18474.fnClassWithEmpty`,
  `Papers.arxiv_2606_18474.wienerFn`, `Papers.arxiv_2606_18474.wienerFn_mem_fnClassWithEmpty`,
  `Papers.arxiv_2606_18474.wienerFn_injective`.
- `Papers.arxiv_2606_18474.BoundedIteratedNonemptyFinset`,
  `Papers.arxiv_2606_18474.boundedFnClass`, `Papers.arxiv_2606_18474.IsBoundedGoodPair`,
  `Papers.arxiv_2606_18474.isGoodPair_of_isBoundedGoodPair`,
  `Papers.arxiv_2606_18474.isBoundedGoodPair_one_iff`,
  `Papers.arxiv_2606_18474.isBoundedGoodPair_two_two`,
  `Papers.arxiv_2606_18474.isGoodPair_card_le`.
- `Papers.arxiv_2606_18474.DistinctTuple`, `Papers.arxiv_2606_18474.kuratowskiChainRawFn`,
  `Papers.arxiv_2606_18474.kuratowskiChainRawFn_mem_fnClass`,
  `Papers.arxiv_2606_18474.kuratowskiChainFn`,
  `Papers.arxiv_2606_18474.kuratowskiChainFn_eq_raw`,
  `Papers.arxiv_2606_18474.kuratowskiChainFn_injective`,
  `Papers.arxiv_2606_18474.kuratowskiChainFn_two_eq`.
- `Papers.arxiv_2606_18474.NonemptyMultiset`,
  `Papers.arxiv_2606_18474.IteratedNonemptyMultiset`,
  `Papers.arxiv_2606_18474.multisetFnClass`, `Papers.arxiv_2606_18474.binaryMultisetFn`,
  `Papers.arxiv_2606_18474.binaryMultisetFn_mem_multisetFnClass`,
  `Papers.arxiv_2606_18474.binaryMultisetFn_injective`.

## Source correspondence

- Section 6 (`sec:var`, "The empty set"): `IteratedFinset`, `collectFnWithEmpty`,
  `fnClassWithEmpty`, `wienerFn`, `wienerFn_mem_fnClassWithEmpty`, `wienerFn_injective`.
- Section 6 (`sec:var`, "Cardinality"): `BoundedIteratedNonemptyFinset`,
  `toIteratedNonemptyFinset`, `toIteratedNonemptyFinset_injective`, `boundedCollectFn`,
  `boundedFnClass`, `IsBoundedGoodPair`, `isGoodPair_of_isBoundedGoodPair`,
  `isBoundedGoodPair_one_iff`, `isBoundedGoodPair_two_two`.
- Section 6 (`sec:var`, "Atoms"): `instFintypeIteratedNonemptyFinset`, `isGoodPair_card_le`.
- Section 6 (`sec:var`, "Total orders"): `DistinctTuple`, `kuratowskiChainRawFn`,
  `kuratowskiChainRawFn_mem_fnClass`, `kuratowskiChainFn`, `kuratowskiChainFn_eq_raw`,
  `kuratowskiChainFn_injective`, `kuratowskiChainFn_two_eq`.
- Section 6 (`sec:var`, "Multisets"): `NonemptyMultiset`, `IteratedNonemptyMultiset`,
  `multisetFnClass`, `binaryMultisetFn`, `binaryMultisetFn_mem_multisetFnClass`,
  `binaryMultisetFn_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18474

universe u

section EmptySetVariation

/-- Iterated finite subset hierarchy $D^\emptyset_n$ over $D_0$, allowing the empty set at every
positive level. -/
abbrev IteratedFinset (D₀ : Type u) : ℕ → Type u
  | 0 => D₀
  | n + 1 => Finset (IteratedFinset D₀ n)

/-- Form a map $D_0^k \to D^\emptyset_{n+1}$ from a finite (possibly empty) family $\mathcal{G}$
of maps $D_0^k \to D^\emptyset_n$ via $\mathbf{x} \mapsto \{g(\mathbf{x}) : g \in \mathcal{G}\}$. -/
noncomputable def collectFnWithEmpty {D₀ : Type u} {k n : ℕ}
    (G : Finset ((Fin k → D₀) → IteratedFinset D₀ n)) :
    (Fin k → D₀) → IteratedFinset D₀ (n + 1) :=
  let _ := Classical.decEq (IteratedFinset D₀ n)
  fun x ↦ G.image fun g ↦ g x

/-- Membership in `collectFnWithEmpty G x` characterizes values $g(\mathbf{x})$ for
$g \in \mathcal{G}$. -/
lemma mem_collectFnWithEmpty {D₀ : Type u} {k n : ℕ}
    (G : Finset ((Fin k → D₀) → IteratedFinset D₀ n)) (x : Fin k → D₀) (y : IteratedFinset D₀ n) :
    y ∈ collectFnWithEmpty G x ↔ ∃ g ∈ G, g x = y := by
  change y ∈ @Finset.image _ _ (Classical.decEq _) (fun g ↦ g x) G ↔ _
  exact @Finset.mem_image _ _ (Classical.decEq _) _ _ _

/-- Recursive function classes $\mathcal{F}^{(k),\emptyset}_n$ over $D_0$ generated from
coordinate projections by finite (possibly empty) set formation. -/
def fnClassWithEmpty (D₀ : Type u) (k : ℕ) :
    ∀ n : ℕ, Set ((Fin k → D₀) → IteratedFinset D₀ n)
  | 0 => { f | ∃ i : Fin k, f = projFn D₀ k i }
  | n + 1 =>
    { f | ∃ G : Finset ((Fin k → D₀) → IteratedFinset D₀ n),
        (∀ g ∈ G, g ∈ fnClassWithEmpty D₀ k n) ∧ f = collectFnWithEmpty G }

/-- Membership in $\mathcal{F}^{(k),\emptyset}_0$ characterizes the coordinate projections. -/
@[simp, grind =]
lemma mem_fnClassWithEmpty_zero_iff {D₀ : Type u} {k : ℕ}
    {f : (Fin k → D₀) → IteratedFinset D₀ 0} :
    f ∈ fnClassWithEmpty D₀ k 0 ↔ ∃ i : Fin k, f = projFn D₀ k i := Iff.rfl

/-- Membership in $\mathcal{F}^{(k),\emptyset}_{n+1}$ characterizes maps formed via
`collectFnWithEmpty` from finite subsets of $\mathcal{F}^{(k),\emptyset}_n$. -/
@[simp, grind =]
lemma mem_fnClassWithEmpty_succ_iff {D₀ : Type u} {k n : ℕ}
    {f : (Fin k → D₀) → IteratedFinset D₀ (n + 1)} :
    f ∈ fnClassWithEmpty D₀ k (n + 1) ↔ ∃ G : Finset ((Fin k → D₀) → IteratedFinset D₀ n),
      (∀ g ∈ G, g ∈ fnClassWithEmpty D₀ k n) ∧ f = collectFnWithEmpty G := Iff.rfl

/-- Wiener's ordered-pair function $f_W : D_0^2 \to D^\emptyset_3$ sending $(x_1, x_2)$ to
$\{\{\emptyset, \{x_1\}\}, \{\{x_2\}\}\}$. -/
noncomputable def wienerFn (D₀ : Type u) (x : Fin 2 → D₀) : IteratedFinset D₀ 3 :=
  let _ := Classical.decEq (IteratedFinset D₀ 1)
  let _ := Classical.decEq (IteratedFinset D₀ 2)
  {({(∅ : IteratedFinset D₀ 1), ({x 0} : IteratedFinset D₀ 1)} : IteratedFinset D₀ 2),
    ({({x 1} : IteratedFinset D₀ 1)} : IteratedFinset D₀ 2)}

/-- Membership characterization for Wiener's ordered-pair function $f_W(\mathbf{x})$. -/
lemma mem_wienerFn {D₀ : Type u} (x : Fin 2 → D₀) (s : IteratedFinset D₀ 2) :
    s ∈ wienerFn D₀ x ↔
      (∀ t : IteratedFinset D₀ 1, t ∈ s ↔ t = ∅ ∨ t = {x 0}) ∨ s = {{x 1}} := by
  have h_ext : ∀ a b : IteratedFinset D₀ 2, a = b ↔ ∀ t, t ∈ a ↔ t ∈ b := fun _ _ ↦ Finset.ext_iff
  change s ∈ (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
    (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
      (∅ : IteratedFinset D₀ 1) ({({x 0} : IteratedFinset D₀ 1)} : IteratedFinset D₀ 2))
    ({({({x 1} : IteratedFinset D₀ 1)} : IteratedFinset D₀ 2)} : IteratedFinset D₀ 3)) ↔ _
  rw [@Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton, h_ext]
  simp only [@Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton]

/-- Wiener's ordered-pair function $f_W$ belongs to $\mathcal{F}^{(2),\emptyset}_3$. -/
theorem wienerFn_mem_fnClassWithEmpty (D₀ : Type u) :
    wienerFn D₀ ∈ fnClassWithEmpty D₀ 2 3 := by
  classical
  let g₀ : (Fin 2 → D₀) → IteratedFinset D₀ 1 := collectFnWithEmpty (n := 0) ∅
  let g₁ : (Fin 2 → D₀) → IteratedFinset D₀ 1 := collectFnWithEmpty (n := 0) {projFn D₀ 2 0}
  let g₂ : (Fin 2 → D₀) → IteratedFinset D₀ 1 := collectFnWithEmpty (n := 0) {projFn D₀ 2 1}
  have hg₀ : g₀ ∈ fnClassWithEmpty D₀ 2 1 :=
    mem_fnClassWithEmpty_succ_iff.mpr ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), rfl⟩
  have hg₁ : g₁ ∈ fnClassWithEmpty D₀ 2 1 := mem_fnClassWithEmpty_succ_iff.mpr
    ⟨{projFn D₀ 2 0}, fun g hg ↦
      Finset.mem_singleton.mp hg ▸ mem_fnClassWithEmpty_zero_iff.mpr ⟨0, rfl⟩, rfl⟩
  have hg₂ : g₂ ∈ fnClassWithEmpty D₀ 2 1 := mem_fnClassWithEmpty_succ_iff.mpr
    ⟨{projFn D₀ 2 1}, fun g hg ↦
      Finset.mem_singleton.mp hg ▸ mem_fnClassWithEmpty_zero_iff.mpr ⟨1, rfl⟩, rfl⟩
  let h₁ : (Fin 2 → D₀) → IteratedFinset D₀ 2 := collectFnWithEmpty {g₀, g₁}
  let h₂ : (Fin 2 → D₀) → IteratedFinset D₀ 2 := collectFnWithEmpty {g₂}
  have hh₁ : h₁ ∈ fnClassWithEmpty D₀ 2 2 := mem_fnClassWithEmpty_succ_iff.mpr
    ⟨{g₀, g₁}, fun g hg ↦ (Finset.mem_insert.mp hg).elim (· ▸ hg₀)
      (fun hg' ↦ Finset.mem_singleton.mp hg' ▸ hg₁), rfl⟩
  have hh₂ : h₂ ∈ fnClassWithEmpty D₀ 2 2 := mem_fnClassWithEmpty_succ_iff.mpr
    ⟨{g₂}, fun g hg ↦ Finset.mem_singleton.mp hg ▸ hg₂, rfl⟩
  refine mem_fnClassWithEmpty_succ_iff.mpr ⟨{h₁, h₂}, fun h hh ↦
    (Finset.mem_insert.mp hh).elim (· ▸ hh₁) (fun hh' ↦ Finset.mem_singleton.mp hh' ▸ hh₂), ?_⟩
  funext x
  have hg₀x : g₀ x = ∅ := Finset.ext fun z ↦ by dsimp [g₀]; rw [mem_collectFnWithEmpty]; simp
  have hg₁x : g₁ x = {x 0} := Finset.ext fun z ↦ by
    dsimp [g₁]; rw [mem_collectFnWithEmpty]; simp [eq_comm]
  have hg₂x : g₂ x = {x 1} := Finset.ext fun z ↦ by
    dsimp [g₂]; rw [mem_collectFnWithEmpty]; simp [eq_comm]
  have hh₁x : ∀ t, t ∈ h₁ x ↔ t = ∅ ∨ t = {x 0} := fun t ↦ by
    dsimp [h₁]; rw [mem_collectFnWithEmpty]; simp [hg₀x, hg₁x, eq_comm]
  have hh₂x : h₂ x = {{x 1}} := Finset.ext fun t ↦ by
    dsimp [h₂]; rw [mem_collectFnWithEmpty]; simp [hg₂x, eq_comm]
  ext s
  rw [mem_wienerFn, mem_collectFnWithEmpty]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hs | hs)
    · exact ⟨h₁, Or.inl rfl, Finset.ext fun t ↦ (hh₁x t).trans (hs t).symm⟩
    · exact ⟨h₂, Or.inr rfl, hh₂x.trans hs.symm⟩
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact Or.inl hh₁x
    · exact Or.inr hh₂x

/-- Wiener's ordered-pair function $f_W : D_0^2 \to D^\emptyset_3$ is injective over every
domain $D_0$. -/
theorem wienerFn_injective (D₀ : Type u) : Function.Injective (wienerFn D₀) := by
  classical
  intro x y hxy
  have hmem_iff : ∀ s, s ∈ wienerFn D₀ x ↔ s ∈ wienerFn D₀ y := fun s ↦ by rw [hxy]
  have hx₀ : x 0 = y 0 := by
    let s₀ : IteratedFinset D₀ 2 := {∅, {x 0}}
    have hs₀ := (hmem_iff s₀).mp ((mem_wienerFn x s₀).mpr (Or.inl fun t ↦ by simp [s₀]))
    rcases (mem_wienerFn y s₀).mp hs₀ with h1 | h2
    · rcases (h1 {x 0}).mp (by simp [s₀]) with hemp | heq
      · exact absurd hemp (Finset.singleton_ne_empty (x 0))
      · exact Finset.singleton_injective heq
    · have hemp_mem : (∅ : IteratedFinset D₀ 1) ∈ s₀ := by simp [s₀]
      rw [h2, Finset.mem_singleton] at hemp_mem
      exact absurd hemp_mem.symm (Finset.singleton_ne_empty (y 1))
  have hx₁ : x 1 = y 1 := by
    let s₁ : IteratedFinset D₀ 2 := {{x 1}}
    have hs₁ := (hmem_iff s₁).mp ((mem_wienerFn x s₁).mpr (Or.inr rfl))
    rcases (mem_wienerFn y s₁).mp hs₁ with h1 | h2
    · have hemp_mem : (∅ : IteratedFinset D₀ 1) ∈ s₁ := (h1 ∅).mpr (Or.inl rfl)
      simp only [s₁, Finset.mem_singleton] at hemp_mem
      exact absurd hemp_mem.symm (Finset.singleton_ne_empty (x 1))
    · exact Finset.singleton_injective (Finset.singleton_injective h2)
  ext i; fin_cases i
  · exact hx₀
  · exact hx₁

end EmptySetVariation

section BoundedCardinalityAndAtoms

/-- Iterated hierarchy of finite nonempty subsets of cardinality at most $c$ over $D_0$. -/
abbrev BoundedIteratedNonemptyFinset (D₀ : Type u) (c : ℕ) : ℕ → Type u
  | 0 => D₀
  | n + 1 => { s : Finset (BoundedIteratedNonemptyFinset D₀ c n) // s.Nonempty ∧ s.card ≤ c }

/-- Forgetful embedding from the $c$-bounded hierarchy into `IteratedNonemptyFinset`. -/
noncomputable def toIteratedNonemptyFinset {D₀ : Type u} {c : ℕ} :
    ∀ {n : ℕ}, BoundedIteratedNonemptyFinset D₀ c n → IteratedNonemptyFinset D₀ n
  | 0, x => x
  | n + 1, s =>
    let _ := Classical.decEq (IteratedNonemptyFinset D₀ n)
    mkLevel (s.1.image toIteratedNonemptyFinset) (s.2.1.image _)

/-- At level $0$, `toIteratedNonemptyFinset` is the identity on $D_0$. -/
@[simp, grind =]
lemma toIteratedNonemptyFinset_zero {D₀ : Type u} {c : ℕ} (x : D₀) :
    toIteratedNonemptyFinset (D₀ := D₀) (c := c) (n := 0) x = x := by
  rw [toIteratedNonemptyFinset]

/-- Membership in `unLevel (toIteratedNonemptyFinset s)` at level $n + 1$ characterizes images
of members of $s$ under `toIteratedNonemptyFinset`. -/
@[simp, grind =]
lemma mem_unLevel_toIteratedNonemptyFinset_succ {D₀ : Type u} {c n : ℕ}
    (s : BoundedIteratedNonemptyFinset D₀ c (n + 1)) (y : IteratedNonemptyFinset D₀ n) :
    y ∈ unLevel (toIteratedNonemptyFinset s) ↔ ∃ x ∈ s.1, toIteratedNonemptyFinset x = y := by
  change y ∈ @Finset.image _ _ (Classical.decEq _) toIteratedNonemptyFinset s.1 ↔ _
  exact @Finset.mem_image _ _ (Classical.decEq _) _ _ _

/-- The forgetful embedding `toIteratedNonemptyFinset` is injective at every level $n$. -/
lemma toIteratedNonemptyFinset_injective {D₀ : Type u} {c : ℕ} :
    ∀ {n : ℕ}, Function.Injective (toIteratedNonemptyFinset (D₀ := D₀) (c := c) (n := n))
  | 0, _, _, h => by simpa using h
  | n + 1, s, t, hst => Subtype.ext <| Finset.ext fun x ↦ by
    have hmem : toIteratedNonemptyFinset x ∈ unLevel (toIteratedNonemptyFinset s) ↔
        toIteratedNonemptyFinset x ∈ unLevel (toIteratedNonemptyFinset t) := by rw [hst]
    rw [mem_unLevel_toIteratedNonemptyFinset_succ,
      mem_unLevel_toIteratedNonemptyFinset_succ] at hmem
    exact ⟨fun hx ↦ let ⟨_, hy, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩
        toIteratedNonemptyFinset_injective hyx ▸ hy,
      fun hx ↦ let ⟨_, hy, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩
        toIteratedNonemptyFinset_injective hyx ▸ hy⟩

/-- Form a map into the $(n + 1)$-st $c$-bounded level from a nonempty finite family of
cardinality at most $c$. -/
noncomputable def boundedCollectFn {D₀ : Type u} {c k n : ℕ}
    (G : Finset ((Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c n))
    (hG : G.Nonempty) (hGc : G.card ≤ c) :
    (Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c (n + 1) :=
  let _ := Classical.decEq (BoundedIteratedNonemptyFinset D₀ c n)
  fun x ↦ ⟨G.image fun g ↦ g x, hG.image _, le_trans Finset.card_image_le hGc⟩

/-- Membership in `(boundedCollectFn G hG hGc x).1` characterizes values $g(\mathbf{x})$ for
$g \in \mathcal{G}$. -/
@[simp, grind =]
lemma mem_val_boundedCollectFn {D₀ : Type u} {c k n : ℕ}
    (G : Finset ((Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c n))
    (hG : G.Nonempty) (hGc : G.card ≤ c) (x : Fin k → D₀)
    (y : BoundedIteratedNonemptyFinset D₀ c n) :
    y ∈ (boundedCollectFn G hG hGc x).1 ↔ ∃ g ∈ G, g x = y := by
  change y ∈ @Finset.image _ _ (Classical.decEq _) (fun g ↦ g x) G ↔ _
  exact @Finset.mem_image _ _ (Classical.decEq _) _ _ _

/-- Recursive function classes $\mathcal{F}^{(k),\le c}_n$ generated from coordinate projections
by nonempty families of cardinality at most $c$. -/
def boundedFnClass (D₀ : Type u) (c k : ℕ) :
    ∀ n : ℕ, Set ((Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c n)
  | 0 => { f | ∃ i : Fin k, f = projFn D₀ k i }
  | n + 1 =>
    { f | ∃ (G : Finset ((Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c n))
        (hG : G.Nonempty) (hGc : G.card ≤ c),
        (∀ g ∈ G, g ∈ boundedFnClass D₀ c k n) ∧ f = boundedCollectFn G hG hGc }

/-- Membership in $\mathcal{F}^{(k),\le c}_0$ characterizes the coordinate projections. -/
@[simp, grind =]
lemma mem_boundedFnClass_zero_iff {D₀ : Type u} {c k : ℕ}
    {f : (Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c 0} :
    f ∈ boundedFnClass D₀ c k 0 ↔ ∃ i : Fin k, f = projFn D₀ k i := Iff.rfl

/-- Membership in $\mathcal{F}^{(k),\le c}_{n+1}$ characterizes maps formed via
`boundedCollectFn` from nonempty subsets of $\mathcal{F}^{(k),\le c}_n$ of size at most $c$. -/
@[simp, grind =]
lemma mem_boundedFnClass_succ_iff {D₀ : Type u} {c k n : ℕ}
    {f : (Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c (n + 1)} :
    f ∈ boundedFnClass D₀ c k (n + 1) ↔
      ∃ (G : Finset ((Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c n))
        (hG : G.Nonempty) (hGc : G.card ≤ c),
        (∀ g ∈ G, g ∈ boundedFnClass D₀ c k n) ∧ f = boundedCollectFn G hG hGc := Iff.rfl

/-- Predicate stating that $c, k, n \ge 1$ and $\mathcal{F}^{(k),\le c}_n$ contains an injective
function over $D_0$. -/
def IsBoundedGoodPair (D₀ : Type u) (c k n : ℕ) : Prop :=
  1 ≤ c ∧ 1 ≤ k ∧ 1 ≤ n ∧ ∃ f ∈ boundedFnClass D₀ c k n, Function.Injective f

/-- Unfolding characterization of `IsBoundedGoodPair`. -/
@[simp, grind =]
lemma isBoundedGoodPair_iff {D₀ : Type u} {c k n : ℕ} :
    IsBoundedGoodPair D₀ c k n ↔
      1 ≤ c ∧ 1 ≤ k ∧ 1 ≤ n ∧ ∃ f ∈ boundedFnClass D₀ c k n, Function.Injective f := Iff.rfl

private lemma mem_unLevel_toIterated_boundedCollectFn {D₀ : Type u} {c k n : ℕ}
    (G : Finset ((Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c n))
    (hG : G.Nonempty) (hGc : G.card ≤ c) (x : Fin k → D₀) (y : IteratedNonemptyFinset D₀ n) :
    y ∈ unLevel (toIteratedNonemptyFinset (boundedCollectFn G hG hGc x)) ↔
      ∃ g ∈ G, toIteratedNonemptyFinset (g x) = y := by
  rw [mem_unLevel_toIteratedNonemptyFinset_succ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases (mem_val_boundedCollectFn G hG hGc x a).mp ha with ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g x, (mem_val_boundedCollectFn G hG hGc x (g x)).mpr ⟨g, hg, rfl⟩, rfl⟩

private lemma boundedFnClass_mem_fnClass {D₀ : Type u} {c k : ℕ} :
    ∀ {n : ℕ} {f : (Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ c n},
      f ∈ boundedFnClass D₀ c k n →
        (fun x ↦ toIteratedNonemptyFinset (f x)) ∈ fnClass D₀ k n
  | 0, _, hf => by
    rcases mem_boundedFnClass_zero_iff.mp hf with ⟨i, rfl⟩
    exact mem_fnClass_zero_iff.mpr ⟨i, funext fun x ↦ by simp⟩
  | n + 1, _, hf => by
    classical
    rcases mem_boundedFnClass_succ_iff.mp hf with ⟨G, hG, hGc, hG_sub, rfl⟩
    let G' := G.image fun g x ↦ toIteratedNonemptyFinset (g x)
    refine mem_fnClass_succ_iff.mpr ⟨G', hG.image _, fun g' hg' ↦ ?_, funext fun x ↦ ?_⟩
    · rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩
      exact boundedFnClass_mem_fnClass (hG_sub g hg)
    · apply levelExt; intro s
      rw [mem_unLevel_toIterated_boundedCollectFn, mem_unLevel_collectFn]
      simp only [G', Finset.mem_image]
      exact ⟨fun ⟨g, hg, hs⟩ ↦ ⟨_, ⟨g, hg, rfl⟩, hs⟩,
        fun ⟨_, ⟨g, hg, rfl⟩, hs⟩ ↦ ⟨g, hg, hs⟩⟩

/-- Every $c$-bounded good pair $(k, n)$ over $D_0$ is also an unrestricted good pair. -/
theorem isGoodPair_of_isBoundedGoodPair {D₀ : Type u} {c k n : ℕ}
    (h : IsBoundedGoodPair D₀ c k n) : IsGoodPair D₀ k n := by
  rcases isBoundedGoodPair_iff.mp h with ⟨_, hk, hn, f, hf, hf_inj⟩
  exact ⟨hk, hn, fun x ↦ toIteratedNonemptyFinset (f x), boundedFnClass_mem_fnClass hf,
    toIteratedNonemptyFinset_injective.comp hf_inj⟩

private lemma boundedFnClass_one_eq_iota {D₀ : Type u} {k : ℕ} :
    ∀ {n : ℕ} {f : (Fin k → D₀) → BoundedIteratedNonemptyFinset D₀ 1 n},
      f ∈ boundedFnClass D₀ 1 k n →
        ∃ i : Fin k, ∀ x, toIteratedNonemptyFinset (f x) = iota D₀ n (x i)
  | 0, _, hf => by
    rcases mem_boundedFnClass_zero_iff.mp hf with ⟨i, rfl⟩
    exact ⟨i, fun x ↦ by simp⟩
  | n + 1, _, hf => by
    rcases mem_boundedFnClass_succ_iff.mp hf with ⟨G, hG, hG1, hG_sub, rfl⟩
    let g := hG.choose
    have hg : g ∈ G := hG.choose_spec
    have hG_sing : G = {g} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hg, fun g' hg' ↦ Finset.card_le_one.mp hG1 g' hg' g hg⟩
    obtain ⟨i, hi⟩ := boundedFnClass_one_eq_iota (hG_sub g hg)
    refine ⟨i, fun x ↦ levelExt fun s ↦ ?_⟩
    rw [mem_unLevel_toIterated_boundedCollectFn, hG_sing, iota_succ, unLevel_mkLevel]
    simp [hi x, eq_comm]

/-- Over a nontrivial atom domain $D_0$ with cardinality bound $c = 1$, a pair $(k, n)$ is
$1$-bounded good if and only if $k = 1$ and $1 \le n$. -/
theorem isBoundedGoodPair_one_iff (D₀ : Type u) [Nontrivial D₀] {k n : ℕ} :
    IsBoundedGoodPair D₀ 1 k n ↔ k = 1 ∧ 1 ≤ n := by
  constructor
  · intro h
    rcases isBoundedGoodPair_iff.mp h with ⟨_, hk, hn, f, hf, hf_inj⟩
    refine ⟨?_, hn⟩
    obtain ⟨i, hi⟩ := boundedFnClass_one_eq_iota hf
    by_contra hk1
    have hk2 : 2 ≤ k := by omega
    let j : Fin k := if i = ⟨0, hk⟩ then ⟨1, hk2⟩ else ⟨0, hk⟩
    have hij : i ≠ j := by
      dsimp [j]; split_ifs with h0
      · intro heq; rw [h0] at heq; exact absurd (congrArg Fin.val heq) (by simp)
      · exact h0
    obtain ⟨a, b, hab⟩ := exists_pair_ne D₀
    let x : Fin k → D₀ := fun _ ↦ a
    let y : Fin k → D₀ := fun idx ↦ if idx = i then a else b
    have hfxy : f x = f y := toIteratedNonemptyFinset_injective (by rw [hi x, hi y]; simp [x, y])
    have hxj := congrFun (hf_inj hfxy) j
    simp [x, y, Ne.symm hij, hab] at hxj
  · rintro ⟨rfl, hn⟩
    refine isBoundedGoodPair_iff.mpr ⟨le_rfl, le_rfl, hn, ?_⟩
    induction n, hn using Nat.le_induction with
    | base =>
      let G₀ : Finset ((Fin 1 → D₀) → BoundedIteratedNonemptyFinset D₀ 1 0) := {projFn D₀ 1 0}
      let f₁ := boundedCollectFn (c := 1) G₀ (Finset.singleton_nonempty _) (by simp [G₀])
      refine ⟨f₁, mem_boundedFnClass_succ_iff.mpr ⟨G₀, Finset.singleton_nonempty _, by simp [G₀],
        fun g hg ↦ Finset.mem_singleton.mp hg ▸ mem_boundedFnClass_zero_iff.mpr ⟨0, rfl⟩, rfl⟩,
        fun x y hxy ↦ ?_⟩
      have hmem : x 0 ∈ (f₁ y).1 := by
        rw [← hxy]; dsimp [f₁]; rw [mem_val_boundedCollectFn]
        exact ⟨projFn D₀ 1 0, by simp [G₀], rfl⟩
      dsimp [f₁] at hmem; rw [mem_val_boundedCollectFn] at hmem
      rcases hmem with ⟨g, hg, hgx⟩
      rw [Finset.mem_singleton.mp hg] at hgx
      ext i; fin_cases i; exact hgx.symm
    | succ m _ ih =>
      rcases ih with ⟨f, hf, hf_inj⟩
      let f' := boundedCollectFn (c := 1) {f} (Finset.singleton_nonempty _) (by simp)
      refine ⟨f', mem_boundedFnClass_succ_iff.mpr ⟨{f}, Finset.singleton_nonempty _, by simp,
        fun g hg ↦ Finset.mem_singleton.mp hg ▸ hf, rfl⟩, fun x y hxy ↦ ?_⟩
      have hmem : f x ∈ (f' y).1 := by
        rw [← hxy]; dsimp [f']; rw [mem_val_boundedCollectFn]; exact ⟨f, by simp, rfl⟩
      dsimp [f'] at hmem; rw [mem_val_boundedCollectFn] at hmem
      rcases hmem with ⟨g, hg, hgx⟩
      exact hf_inj (Finset.mem_singleton.mp hg ▸ hgx).symm

/-- For cardinality bound $c = 2$, the pair $(2, 2)$ is $2$-bounded good over every domain $D_0$
via the bounded Kuratowski ordered-pair construction. -/
theorem isBoundedGoodPair_two_two (D₀ : Type u) : IsBoundedGoodPair D₀ 2 2 2 := by
  classical
  refine isBoundedGoodPair_iff.mpr ⟨by decide, by decide, by decide, ?_⟩
  let G₁ : Finset ((Fin 2 → D₀) → BoundedIteratedNonemptyFinset D₀ 2 0) := {projFn D₀ 2 0}
  let G₂ : Finset ((Fin 2 → D₀) → BoundedIteratedNonemptyFinset D₀ 2 0) :=
    {projFn D₀ 2 0, projFn D₀ 2 1}
  let g₁ := boundedCollectFn (c := 2) G₁ (Finset.singleton_nonempty _) (by simp [G₁])
  let g₂ := boundedCollectFn (c := 2) G₂ (Finset.insert_nonempty _ _)
    (le_trans (Finset.card_insert_le _ _) (by simp))
  have hg₁ : g₁ ∈ boundedFnClass D₀ 2 2 1 := mem_boundedFnClass_succ_iff.mpr
    ⟨G₁, Finset.singleton_nonempty _, by simp [G₁],
      fun g hg ↦ Finset.mem_singleton.mp hg ▸ mem_boundedFnClass_zero_iff.mpr ⟨0, rfl⟩, rfl⟩
  have hg₂ : g₂ ∈ boundedFnClass D₀ 2 2 1 := mem_boundedFnClass_succ_iff.mpr
    ⟨G₂, Finset.insert_nonempty _ _, le_trans (Finset.card_insert_le _ _) (by simp),
      fun g hg ↦ (Finset.mem_insert.mp hg).elim (· ▸ mem_boundedFnClass_zero_iff.mpr ⟨0, rfl⟩)
        (fun hg' ↦ Finset.mem_singleton.mp hg' ▸ mem_boundedFnClass_zero_iff.mpr ⟨1, rfl⟩), rfl⟩
  let f := boundedCollectFn (c := 2) {g₁, g₂} (Finset.insert_nonempty _ _)
    (le_trans (Finset.card_insert_le _ _) (by simp))
  refine ⟨f, mem_boundedFnClass_succ_iff.mpr ⟨{g₁, g₂}, Finset.insert_nonempty _ _,
    le_trans (Finset.card_insert_le _ _) (by simp), fun g hg ↦
      (Finset.mem_insert.mp hg).elim (· ▸ hg₁) (fun hg' ↦ Finset.mem_singleton.mp hg' ▸ hg₂),
    rfl⟩, ?_⟩
  have h_eq : ∀ x, toIteratedNonemptyFinset (f x) = kuratowskiFn D₀ x := fun x ↦ by
    have hg₁x : toIteratedNonemptyFinset (g₁ x) = mkLevel {x 0} (Finset.singleton_nonempty _) :=
      levelExt fun z ↦ by
        dsimp [g₁]; rw [mem_unLevel_toIterated_boundedCollectFn]; simp [G₁, eq_comm]
    have hg₂x : toIteratedNonemptyFinset (g₂ x) =
        mkLevel {x 0, x 1} (Finset.insert_nonempty _ _) :=
      levelExt fun z ↦ by
        dsimp [g₂]; rw [mem_unLevel_toIterated_boundedCollectFn]; simp [G₂, eq_comm]
    apply levelExt; intro s
    dsimp [f]
    rw [mem_unLevel_toIterated_boundedCollectFn, mem_unLevel_kuratowskiFn_iff_mkLevel]
    simp [hg₁x, hg₂x, eq_comm]
  intro x y hxy
  exact kuratowskiFn_injective D₀ (by rw [← h_eq x, ← h_eq y, hxy])

/-- Finiteness of each level $D_n$ of `IteratedNonemptyFinset` over a finite atom domain $D_0$. -/
noncomputable instance instFintypeIteratedNonemptyFinset (D₀ : Type u) [Fintype D₀] :
    ∀ n : ℕ, Fintype (IteratedNonemptyFinset D₀ n)
  | 0 => inferInstance
  | n + 1 => let _ := instFintypeIteratedNonemptyFinset D₀ n; inferInstance

/-- Over a finite atom domain $D_0$, any good pair $(k, n)$ satisfies $|D_0|^k \le |D_n|$. -/
theorem isGoodPair_card_le (D₀ : Type u) [Fintype D₀] {k n : ℕ} (h : IsGoodPair D₀ k n) :
    Fintype.card D₀ ^ k ≤ Fintype.card (IteratedNonemptyFinset D₀ n) := by
  rcases h with ⟨_, _, f, _, hf_inj⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf_inj

end BoundedCardinalityAndAtoms

section TotalOrdersAndMultisets

/-- The domain $(D_0^k)^*$ of $k$-tuples over $D_0$ with pairwise distinct components. -/
abbrev DistinctTuple (D₀ : Type u) (k : ℕ) : Type u :=
  { x : Fin k → D₀ // Function.Injective x }

private noncomputable def prefixLevelFn {D₀ : Type u} {k : ℕ} (i : Fin k)
    (x : Fin k → D₀) : IteratedNonemptyFinset D₀ 1 :=
  let _ := Classical.decEq D₀
  mkLevel ((Finset.Iic i).image x) ((Finset.nonempty_Iic (a := i)).image x)

private lemma mem_unLevel_prefixLevelFn {D₀ : Type u} {k : ℕ} (i : Fin k)
    (x : Fin k → D₀) (z : D₀) :
    z ∈ unLevel (prefixLevelFn i x) ↔ ∃ j ≤ i, x j = z := by
  change z ∈ @Finset.image _ _ (Classical.decEq D₀) x (Finset.Iic i) ↔ _
  rw [@Finset.mem_image _ _ (Classical.decEq D₀)]
  simp only [Finset.mem_Iic]

/-- Kuratowski's chain map $D_0^k \to D_2$ sending $(x_1, \dots, x_k)$ to
$\{\{x_1\}, \{x_1, x_2\}, \dots, \{x_1, \dots, x_k\}\}$ for $k \ge 1$. -/
noncomputable def kuratowskiChainRawFn (D₀ : Type u) (k : ℕ) (hk : 1 ≤ k)
    (x : Fin k → D₀) : IteratedNonemptyFinset D₀ 2 :=
  let _ := Classical.decEq (IteratedNonemptyFinset D₀ 1)
  mkLevel (Finset.univ.image fun i : Fin k ↦ prefixLevelFn i x)
    ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image _)

/-- Membership in `unLevel (kuratowskiChainRawFn D₀ k hk x)` characterizes the nonempty prefix
subsets $\{x_1, \dots, x_{i+1}\}$ for $i \in \mathrm{Fin}\ k$. -/
@[simp, grind =]
lemma mem_unLevel_kuratowskiChainRawFn {D₀ : Type u} {k : ℕ} (hk : 1 ≤ k)
    (x : Fin k → D₀) (s : IteratedNonemptyFinset D₀ 1) :
    s ∈ unLevel (kuratowskiChainRawFn D₀ k hk x) ↔
      ∃ i : Fin k, ∀ z : D₀, z ∈ unLevel s ↔ ∃ j ≤ i, x j = z := by
  change s ∈ @Finset.image _ _ (Classical.decEq _)
    (fun i : Fin k ↦ prefixLevelFn i x) Finset.univ ↔ _
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  exact ⟨fun ⟨i, _, h⟩ ↦ ⟨i, fun z ↦ h ▸ mem_unLevel_prefixLevelFn i x z⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i,
      levelExt fun z ↦ (mem_unLevel_prefixLevelFn i x z).trans (hi z).symm⟩⟩

/-- Kuratowski's chain map `kuratowskiChainRawFn` belongs to the function class
$\mathcal{F}^{(k)}_2$ for every $k \ge 1$. -/
theorem kuratowskiChainRawFn_mem_fnClass (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) :
    kuratowskiChainRawFn D₀ k hk ∈ fnClass D₀ k 2 := by
  classical
  have hpref_mem : ∀ i : Fin k, prefixLevelFn (D₀ := D₀) i ∈ fnClass D₀ k 1 := fun i ↦ by
    let Gᵢ := (Finset.Iic i).image (projFn D₀ k)
    have hGᵢ_ne : Gᵢ.Nonempty := (Finset.nonempty_Iic (a := i)).image (projFn D₀ k)
    have hmem : collectFn Gᵢ hGᵢ_ne ∈ fnClass D₀ k 1 := collectFn_mem_fnClass hGᵢ_ne fun g hg ↦ by
      rcases Finset.mem_image.mp hg with ⟨j, _, rfl⟩; exact projFn_mem_fnClass k j
    convert hmem using 1
    funext x; apply levelExt; intro z
    rw [mem_unLevel_prefixLevelFn, mem_unLevel_collectFn]
    simp only [Gᵢ, Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨projFn D₀ k j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
  let G := Finset.univ.image fun i : Fin k ↦ prefixLevelFn (D₀ := D₀) i
  have hG_ne : G.Nonempty := (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image _
  refine mem_fnClass_succ_iff.mpr ⟨G, hG_ne, fun g hg ↦ ?_, funext fun x ↦ levelExt fun s ↦ ?_⟩
  · rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩; exact hpref_mem i
  · rw [mem_unLevel_kuratowskiChainRawFn, mem_unLevel_collectFn]
    simp only [G, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨prefixLevelFn i, ⟨i, rfl⟩,
        levelExt fun z ↦ (mem_unLevel_prefixLevelFn i x z).trans (hi z).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, fun z ↦ mem_unLevel_prefixLevelFn i x z⟩

/-- Kuratowski's chain encoding $(x_1, \dots, x_k) \mapsto
\{\{x_1\}, \{x_1, x_2\}, \dots, \{x_1, \dots, x_k\}\} \in D_2$ on pairwise-distinct $k$-tuples. -/
noncomputable def kuratowskiChainFn (D₀ : Type u) (k : ℕ) (hk : 1 ≤ k)
    (x : DistinctTuple D₀ k) : IteratedNonemptyFinset D₀ 2 :=
  kuratowskiChainRawFn D₀ k hk x.1

/-- Kuratowski's chain encoding on `DistinctTuple D₀ k` agrees with `kuratowskiChainRawFn` on
the underlying $k$-tuple. -/
@[simp, grind =]
theorem kuratowskiChainFn_eq_raw (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) (x : DistinctTuple D₀ k) :
    kuratowskiChainFn D₀ k hk x = kuratowskiChainRawFn D₀ k hk x.1 := by
  rw [kuratowskiChainFn]

/-- Kuratowski's chain encoding on pairwise-distinct $k$-tuples $(D_0^k)^*$ is injective for
every $k \ge 1$. -/
theorem kuratowskiChainFn_injective (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (kuratowskiChainFn D₀ k hk) := by
  classical
  intro x y hxy
  let pref (z : DistinctTuple D₀ k) (i : Fin k) : Finset D₀ := (Finset.Iic i).image z.1
  have hpref_ne (z : DistinctTuple D₀ k) (i : Fin k) : (pref z i).Nonempty :=
    (Finset.nonempty_Iic (a := i)).image z.1
  have hcard_pref (z : DistinctTuple D₀ k) (i : Fin k) : (pref z i).card = i.val + 1 := by
    rw [Finset.card_image_of_injective _ z.2, Fin.card_Iic]
  have hmem_pref (z : DistinctTuple D₀ k) (i : Fin k) :
      mkLevel (pref z i) (hpref_ne z i) ∈ unLevel (kuratowskiChainRawFn D₀ k hk z.1) := by
    rw [mem_unLevel_kuratowskiChainRawFn]
    exact ⟨i, fun a ↦ by rw [unLevel_mkLevel]; simp [pref]⟩
  have hpref_eq (i : Fin k) : pref x i = pref y i := by
    have hxy' : kuratowskiChainRawFn D₀ k hk x.1 = kuratowskiChainRawFn D₀ k hk y.1 := by
      simpa using hxy
    rcases (mem_unLevel_kuratowskiChainRawFn hk y.1 _).mp (hxy' ▸ hmem_pref x i) with ⟨j, hj⟩
    have hset : pref x i = pref y j := Finset.ext fun a ↦ by
      have hja := hj a; rw [unLevel_mkLevel] at hja; simpa [pref] using hja
    have hc := congrArg Finset.card hset
    rw [hcard_pref x i, hcard_pref y j] at hc
    exact Fin.ext (Nat.succ.inj hc) ▸ hset
  apply Subtype.ext; ext i
  cases hi0 : i.val with
  | zero =>
    have hi_eq : i = ⟨0, hk⟩ := Fin.ext hi0
    subst hi_eq
    have hx_in : x.1 ⟨0, hk⟩ ∈ pref y ⟨0, hk⟩ := by
      rw [← hpref_eq ⟨0, hk⟩]; exact Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr le_rfl)
    rcases Finset.mem_image.mp hx_in with ⟨j, hj_le, hj_eq⟩
    have hj_le' : j ≤ ⟨0, hk⟩ := Finset.mem_Iic.mp hj_le
    have hj_eq0 : j = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp (Fin.le_def.mp hj_le'))
    exact (hj_eq0 ▸ hj_eq).symm
  | succ m =>
    have hm : m < k := by omega
    let iPrev : Fin k := ⟨m, hm⟩
    have hx_in : x.1 i ∈ pref y i := by
      rw [← hpref_eq i]; exact Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr le_rfl)
    rcases Finset.mem_image.mp hx_in with ⟨j, hj_le, hj_eq⟩
    have hj_le' : j ≤ i := Finset.mem_Iic.mp hj_le
    rcases Nat.of_le_succ (hi0 ▸ Fin.le_def.mp hj_le') with hj_prev | hj_eq_m
    · exfalso
      have hx_in_prev : x.1 i ∈ pref x iPrev := by
        rw [hpref_eq iPrev, ← hj_eq]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_Iic.mpr (Fin.le_def.mpr hj_prev), rfl⟩
      rcases Finset.mem_image.mp hx_in_prev with ⟨r, hr_le, hr_eq⟩
      have hr_le' : r ≤ iPrev := Finset.mem_Iic.mp hr_le
      have : i.val ≤ m := x.2 hr_eq ▸ Fin.le_def.mp hr_le'
      omega
    · exact (Fin.ext (hj_eq_m.trans hi0.symm) ▸ hj_eq).symm

/-- For $k = 2$, Kuratowski's chain encoding on pairwise-distinct pairs agrees with Kuratowski's
ordered-pair function $f_K$. -/
theorem kuratowskiChainFn_two_eq (D₀ : Type u) (x : DistinctTuple D₀ 2) :
    kuratowskiChainFn D₀ 2 (by decide) x = kuratowskiFn D₀ x.1 := by
  classical
  apply levelExt; intro s
  rw [kuratowskiChainFn_eq_raw, mem_unLevel_kuratowskiChainRawFn,
    mem_unLevel_kuratowskiFn_iff_mkLevel, Fin.exists_fin_two]
  have h0 (z : D₀) : (∃ j : Fin 2, j ≤ 0 ∧ x.1 j = z) ↔ z = x.1 0 := by
    rw [Fin.exists_fin_two]; simp [eq_comm]
  have h1 (z : D₀) : (∃ j : Fin 2, j ≤ 1 ∧ x.1 j = z) ↔ z = x.1 0 ∨ z = x.1 1 := by
    rw [Fin.exists_fin_two]; simp [eq_comm]
  constructor
  · rintro (hs0 | hs1)
    · exact Or.inl (levelExt fun z ↦ by rw [unLevel_mkLevel, Finset.mem_singleton, hs0 z, h0 z])
    · exact Or.inr (levelExt fun z ↦ by
        rw [unLevel_mkLevel, Finset.mem_insert, Finset.mem_singleton, hs1 z, h1 z])
  · rintro (rfl | rfl)
    · exact Or.inl fun z ↦ by rw [unLevel_mkLevel, Finset.mem_singleton, h0 z]
    · exact Or.inr fun z ↦ by
        rw [unLevel_mkLevel, Finset.mem_insert, Finset.mem_singleton, h1 z]

/-- The type of nonempty finite multisets of elements of $\alpha$. -/
abbrev NonemptyMultiset (α : Type u) : Type u := { m : Multiset α // m ≠ 0 }

/-- Iterated hierarchy $\widetilde{D}_n$ of nonempty finite multisets over $D_0$. -/
abbrev IteratedNonemptyMultiset (D₀ : Type u) : ℕ → Type u
  | 0 => D₀
  | n + 1 => NonemptyMultiset (IteratedNonemptyMultiset D₀ n)

/-- Recursive multiset function classes $\widetilde{\mathcal{F}}^{(k)}_n$ generated from
coordinate projections by nonempty finite multiset formation with multiplicity. -/
def multisetFnClass (D₀ : Type u) (k : ℕ) :
    ∀ n : ℕ, Set ((Fin k → D₀) → IteratedNonemptyMultiset D₀ n)
  | 0 => { f | ∃ i : Fin k, f = projFn D₀ k i }
  | n + 1 =>
    { f | ∃ (G : Multiset ((Fin k → D₀) → IteratedNonemptyMultiset D₀ n)) (hG : G ≠ 0),
        (∀ g ∈ G, g ∈ multisetFnClass D₀ k n) ∧
          f = fun x ↦ ⟨G.map fun g ↦ g x, by simpa using hG⟩ }

/-- Membership in $\widetilde{\mathcal{F}}^{(k)}_0$ characterizes the coordinate projections. -/
@[simp, grind =]
lemma mem_multisetFnClass_zero_iff {D₀ : Type u} {k : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyMultiset D₀ 0} :
    f ∈ multisetFnClass D₀ k 0 ↔ ∃ i : Fin k, f = projFn D₀ k i := Iff.rfl

/-- Membership in $\widetilde{\mathcal{F}}^{(k)}_{n+1}$ characterizes maps formed from nonempty
finite multisets of functions in $\widetilde{\mathcal{F}}^{(k)}_n$ via pointwise `Multiset.map`. -/
@[simp, grind =]
lemma mem_multisetFnClass_succ_iff {D₀ : Type u} {k n : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyMultiset D₀ (n + 1)} :
    f ∈ multisetFnClass D₀ k (n + 1) ↔
      ∃ (G : Multiset ((Fin k → D₀) → IteratedNonemptyMultiset D₀ n)) (hG : G ≠ 0),
        (∀ g ∈ G, g ∈ multisetFnClass D₀ k n) ∧
          f = fun x ↦ ⟨G.map fun g ↦ g x, by simpa using hG⟩ := Iff.rfl

/-- Binary-weighted multiset encoding $D_0^k \to \widetilde{D}_1$ sending $(x_1, \dots, x_k)$ to
the nonempty multiset in which $x_{i+1}$ is contributed with multiplicity $2^i$. -/
def binaryMultisetFn (D₀ : Type u) (k : ℕ) (hk : 1 ≤ k) (x : Fin k → D₀) :
    NonemptyMultiset D₀ :=
  ⟨∑ i : Fin k, Multiset.replicate (2 ^ i.val) (x i), fun hzero ↦
    Multiset.notMem_zero (x ⟨0, hk⟩) <| hzero ▸ Multiset.mem_sum.mpr
      ⟨⟨0, hk⟩, Finset.mem_univ _, by simp [Multiset.mem_replicate]⟩⟩

/-- Underlying multiset of `binaryMultisetFn D₀ k hk x`. -/
@[simp, grind =]
lemma val_binaryMultisetFn {D₀ : Type u} {k : ℕ} (hk : 1 ≤ k) (x : Fin k → D₀) :
    (binaryMultisetFn D₀ k hk x).1 = ∑ i : Fin k, Multiset.replicate (2 ^ i.val) (x i) := by
  rw [binaryMultisetFn]

private lemma multiset_map_sum {α β γ : Type*} (s : Finset α) (f : α → Multiset β) (h : β → γ) :
    (∑ a ∈ s, f a).map h = ∑ a ∈ s, (f a).map h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- The binary-weighted multiset encoding belongs to the first-level multiset function class
$\widetilde{\mathcal{F}}^{(k)}_1$ for every $k \ge 1$. -/
theorem binaryMultisetFn_mem_multisetFnClass (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) :
    binaryMultisetFn D₀ k hk ∈ multisetFnClass D₀ k 1 := by
  let G : Multiset ((Fin k → D₀) → IteratedNonemptyMultiset D₀ 0) :=
    ∑ i : Fin k, Multiset.replicate (2 ^ i.val) (fun x ↦ x i)
  have hG : G ≠ 0 := fun hzero ↦
    Multiset.notMem_zero (fun x : Fin k → D₀ ↦ x ⟨0, hk⟩) <| hzero ▸ Multiset.mem_sum.mpr
      ⟨⟨0, hk⟩, Finset.mem_univ _, by simp [Multiset.mem_replicate]⟩
  refine mem_multisetFnClass_succ_iff.mpr ⟨G, hG, fun g hg ↦ ?_, funext fun x ↦ ?_⟩
  · rcases Multiset.mem_sum.mp hg with ⟨i, _, hgi⟩
    exact Multiset.eq_of_mem_replicate hgi ▸ mem_multisetFnClass_zero_iff.mpr ⟨i, rfl⟩
  · apply Subtype.ext; rw [val_binaryMultisetFn]; dsimp [G]; rw [multiset_map_sum]; simp

private lemma count_binaryMultisetFn {D₀ : Type u} [DecidableEq D₀] {k : ℕ} (hk : 1 ≤ k)
    (x : Fin k → D₀) (a : D₀) :
    Multiset.count a (binaryMultisetFn D₀ k hk x).1 =
      ∑ i : Fin k, if decide (x i = a) then 2 ^ i.val else 0 := by
  rw [val_binaryMultisetFn, Multiset.count_sum']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.count_replicate]; by_cases h : x i = a <;> simp [h]

private lemma sum_two_pow_lt :
    ∀ (k : ℕ) (p : Fin k → Bool), (∑ i : Fin k, if p i then 2 ^ i.val else 0) < 2 ^ k
  | 0, _ => by simp
  | m + 1, p => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have ih := sum_two_pow_lt m (fun i ↦ p i.castSucc)
    have hlast : (if p (Fin.last m) then 2 ^ m else 0) ≤ 2 ^ m := by
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    omega

private lemma testBit_sum_two_pow :
    ∀ (k : ℕ) (p : Fin k → Bool) (j : Fin k),
      (∑ i : Fin k, if p i then 2 ^ i.val else 0).testBit j.val = p j
  | 0, _, j => Fin.elim0 j
  | k + 1, p, j => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := sum_two_pow_lt k (fun i ↦ p i.castSucc)
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.val_last]
      by_cases hlast : p (Fin.last k)
      · simp only [hlast, ↓reduceIte, Nat.add_comm]
        rw [← Nat.mul_one (2 ^ k), Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one,
          Nat.testBit_or, Nat.testBit_two_pow_self]; simp
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlt
    · simp only [Fin.val_castSucc]
      by_cases hlast : p (Fin.last k)
      · simp only [hlast, ↓reduceIte, Nat.add_comm]
        rw [← Nat.mul_one (2 ^ k), Nat.two_pow_add_eq_or_of_lt hlt, Nat.mul_one,
          Nat.testBit_or, Nat.testBit_two_pow_of_ne (Nat.ne_of_gt i.2)]
        simpa using testBit_sum_two_pow k (fun r ↦ p r.castSucc) i
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact testBit_sum_two_pow k (fun r ↦ p r.castSucc) i

/-- The binary-weighted multiset encoding $D_0^k \to \widetilde{D}_1$ is injective over every
domain $D_0$ and for every $k \ge 1$. -/
theorem binaryMultisetFn_injective (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (binaryMultisetFn D₀ k hk) := by
  classical
  intro x y hxy; ext j
  have hcnt := congrArg (fun m : NonemptyMultiset D₀ ↦ Multiset.count (x j) m.1) hxy
  rw [count_binaryMultisetFn hk x (x j), count_binaryMultisetFn hk y (x j)] at hcnt
  have hbit := congrArg (fun n : ℕ ↦ n.testBit j.val) hcnt
  rw [testBit_sum_two_pow, testBit_sum_two_pow] at hbit
  simp only [decide_true] at hbit
  exact (of_decide_eq_true hbit.symm).symm

end TotalOrdersAndMultisets

end Papers.arxiv_2606_18474
