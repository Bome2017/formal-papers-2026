module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanay Bhattacharjee, Ameya Panse, Jayalal
   Sarma, "A Hierarchy of Tinhofer Graphs: Separations and Membership Testing",
   arXiv:2605.19702, https://arxiv.org/abs/2605.19702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19702.Characterization
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.FineGrained.PowerTime
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.GraphIsomorphism

import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded-Remainder Combinatorics & Polynomial-Time Tinhofer Engine for `Proposition 1.5`

Provides the combinatorial bounded-remainder theorems and the polynomial-time deterministic
Tinhofer refinement and candidate-checking engine underlying Section 6 (`Proposition 1.5`,
`prop:introfptalgoforktin`, `k-tinhofer.tex:190-195, 728-733`) of Bhattacharjee, Panse, and Sarma
(`arXiv:2605.19702`), formalized under standard Lean axioms:

1. **Power-Exponential Time → FPT Bridge (`decidableInPowerExpTime_mem_FPT`,
   `computableInPowerExpTime_computableInFPTTime`)**: every parameterized problem decidable in time
   $O(2^{C (\kappa(x) + 1)^p} \cdot (|x| + 1)^e)$ belongs to `Cslib.Complexity.FPT enc κ`.
2. **Combinatorial Bounded-Remainder Analysis (`card_nonSingleton_le_two_mul_of_tinhoferReach`,
   `card_colorPreservingEquivs_le_factorial`)**: running Tinhofer's algorithm for
   `tinhoferTargetSteps n k` steps (`n` when `k = 0`, `n - (k + 1)` when `k ≥ 1`) preserves
   isomorphism whenever `G.tinhoferDeficiency ≤ k` and leaves at most $2k$ vertices in
   non-singleton stable color classes (at most $(2k)!$ candidate bijections).
3. **Compressed Polynomial-Time Color Refinement & Deterministic Tinhofer Loop**: encodes joint
   colorings with unary labels bounded by `2 * n`, proves polynomial-time computability of
   `detTinhoferRun`, `searchBranchBits`, and `checkCandidateBranch`, and sets up the parameterized
   promise instances `TinhoferDeficiencyGIPromise` and `TinhoferDeficiencySlicePromise`.
-/

public section

namespace Papers.arxiv_2605_19702

open PaperLib Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Power-Exponential Parameter Time Implies `FPT` -/

section PowerTimeBridge

/-- Any parameterized decision problem with a power-exponential parameter time bound
(`DecidableInPowerExpTime A enc κ p`, i.e., $O(2^{C (\kappa(a)+1)^p} (|a|+1)^e)$) belongs to
`Cslib.Complexity.FPT enc κ`. -/
theorem decidableInPowerExpTime_mem_FPT {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {κ : α → ℕ} {p : ℝ}
    (h : DecidableInPowerExpTime A enc κ p) :
    A ∈ FPT enc κ := by
  obtain ⟨C, e, h⟩ := h
  refine ⟨fun k => ⌈(2 : ℝ) ^ ((C : ℝ) * (k + 1 : ℝ) ^ p)⌉₊, e,
    h.mono 1 (fun a => ?_) fun _ => by positivity⟩
  have hceil : (2 : ℝ) ^ ((C : ℝ) * (κ a + 1 : ℝ) ^ p) ≤
      (⌈(2 : ℝ) ^ ((C : ℝ) * (κ a + 1 : ℝ) ^ p)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_right hceil
    (by positivity : (0 : ℝ) ≤ ((enc a).length + 1 : ℝ) ^ e)
  dsimp only
  push_cast
  linarith

/-- Any function computable in power-exponential parameter time (`ComputableInPowerExpTime`) is
computable in FPT time (`ComputableInFPTTime`). -/
theorem computableInPowerExpTime_computableInFPTTime {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β} {κ : α → ℕ} {p : ℝ}
    (hf : ComputableInPowerExpTime f encA encB κ p) :
    ComputableInFPTTime f encA encB κ := by
  obtain ⟨C, e, hf⟩ := hf
  obtain ⟨t, c, hfO, ht⟩ := hf.exists_computableInO
  let F : ℕ → ℕ := fun k => c * ⌈(2 : ℝ) ^ ((C : ℝ) * (k + 1 : ℝ) ^ p)⌉₊ + c
  have htle (a : α) : t a ≤ F (κ a) * ((encA a).length + 1) ^ e := by
    have hpow_pos : (1 : ℝ) ≤ ((encA a).length + 1 : ℝ) ^ e :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (encA a).length : (0 : ℝ) ≤ _)])
    have hceil : (2 : ℝ) ^ ((C : ℝ) * (κ a + 1 : ℝ) ^ p) ≤
        (⌈(2 : ℝ) ^ ((C : ℝ) * (κ a + 1 : ℝ) ^ p)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h1 : (t a : ℝ) ≤ (F (κ a) : ℝ) * ((encA a).length + 1 : ℝ) ^ e := by
      have hm1 := mul_le_mul_of_nonneg_right hceil
        (by positivity : (0 : ℝ) ≤ ((encA a).length + 1 : ℝ) ^ e)
      have hm2 := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg c)
      have hm3 := mul_le_mul_of_nonneg_left hpow_pos (Nat.cast_nonneg c)
      dsimp only [F]
      push_cast
      linarith [ht a]
    exact_mod_cast h1
  exact ComputableInO.computableInFPTTime (hfO.mono_le htle htle)

end PowerTimeBridge

/-! ### 2. Combinatorial Bounded-Remainder Analysis for `Proposition 1.5` -/

section BoundedRemainder

/-- Finite set of vertices belonging to non-singleton color classes of `f : V → β`. -/
noncomputable def nonSingletonFinset {V β : Type*} [Fintype V] (f : V → β) : Finset V :=
  @Finset.filter V (fun u => ∃ u' : V, u' ≠ u ∧ f u' = f u) (Classical.decPred _) Finset.univ

/-- Membership in `nonSingletonFinset f`. -/
@[simp]
theorem mem_nonSingletonFinset {V β : Type*} [Fintype V] {f : V → β} {u : V} :
    u ∈ nonSingletonFinset f ↔ ∃ u' : V, u' ≠ u ∧ f u' = f u := by
  classical
  have heq : nonSingletonFinset f =
      Finset.univ.filter (fun x => ∃ u' : V, u' ≠ x ∧ f u' = f x) := by
    unfold nonSingletonFinset
    congr 1
  rw [heq]
  simp

/-- Number of Tinhofer steps executed for an $n$-vertex graph at deficiency bound $k$:
* `n` steps when `k = 0` (since deficiency `0` means $G$ is $n$-Tinhofer, reaching discreteness);
* `n - (k + 1)` steps when `k ≥
  1` (since deficiency `≤ k` guarantees $(n - (k + 1))$-Tinhoferness). -/
@[expose]
def tinhoferTargetSteps (n k : ℕ) : ℕ :=
  if k = 0 then n else n - (k + 1)

/-- For every coloring `f : V → β` on a finite type `V`, the number of vertices in non-singleton
fibers is at most `2 * (|V| - blocks (ker f))`. -/
theorem card_nonSingletonFinset_le_two_mul_sub_blocks {V β : Type*} [Fintype V] (f : V → β) :
    (nonSingletonFinset f).card ≤
      2 * (Fintype.card V - Cslib.SetPartition.blocks (Setoid.ker f)) := by
  classical
  let fib (b : β) : Finset V := Finset.univ.filter fun v => f v = b
  let im : Finset β := Finset.univ.image f
  have him_blocks : im.card = Cslib.SetPartition.blocks (Setoid.ker f) := by
    rw [Cslib.SetPartition.blocks_ker, Nat.card_eq_fintype_card, ← Fintype.card_coe im]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun b => by simp [im])).symm
  let B₁ : Finset β := im.filter fun b => (fib b).card = 1
  let B₂ : Finset β := im.filter fun b => ¬ (fib b).card = 1
  have him_split : B₁.card + B₂.card = im.card :=
    Finset.card_filter_add_card_filter_not _
  have hfib_disj : ∀ S : Set β, S.PairwiseDisjoint fib := by
    intro S b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
    exact (Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2
  have hmem_nonSing : ∀ v : V, v ∈ nonSingletonFinset f ↔ ¬ (fib (f v)).card = 1 := by
    intro v
    have hv_mem : v ∈ fib (f v) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    simp only [mem_nonSingletonFinset]
    constructor
    · rintro ⟨u', hne, hfu'⟩ hcard1
      have hu'_mem : u' ∈ fib (f v) := Finset.mem_filter.mpr ⟨Finset.mem_univ u', hfu'⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      rw [hz] at hv_mem hu'_mem
      exact hne ((Finset.mem_singleton.mp hu'_mem).trans (Finset.mem_singleton.mp hv_mem).symm)
    · intro hne1
      have hpos : 0 < (fib (f v)).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
      have hgt1 : 1 < (fib (f v)).card := by omega
      obtain ⟨u', hu', hne⟩ := Finset.exists_mem_ne hgt1 v
      exact ⟨u', hne, (Finset.mem_filter.mp hu').2⟩
  have hB₂_eq : nonSingletonFinset f = B₂.biUnion fib := by
    ext v
    simp only [Finset.mem_biUnion, B₂, im, fib, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, hmem_nonSing v]
    constructor
    · intro h
      exact ⟨f v, ⟨⟨v, rfl⟩, h⟩, rfl⟩
    · rintro ⟨b, ⟨_, hb⟩, rfl⟩
      exact hb
  let singSet : Finset V := Finset.univ.filter fun v => ¬ (∃ u' : V, u' ≠ v ∧ f u' = f v)
  have hB₁_eq : singSet = B₁.biUnion fib := by
    ext v
    have hm := hmem_nonSing v
    simp only [mem_nonSingletonFinset] at hm
    simp only [singSet, Finset.mem_biUnion, B₁, im, fib, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hn
      have hc1 : (Finset.univ.filter (fun x => f x = f v)).card = 1 := not_not.mp (hm.not.mp hn)
      exact ⟨f v, ⟨⟨v, rfl⟩, hc1⟩, rfl⟩
    · rintro ⟨b, ⟨_, hc1⟩, rfl⟩
      exact hm.not.mpr (not_not.mpr hc1)
  have hns_eq : nonSingletonFinset f =
      Finset.univ.filter (fun u => ∃ u' : V, u' ≠ u ∧ f u' = f u) := by
    ext u; simp
  have hpart_V : (nonSingletonFinset f).card + singSet.card = Fintype.card V := by
    rw [hns_eq]
    simpa [singSet] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V))
        (p := fun u => ∃ u' : V, u' ≠ u ∧ f u' = f u))
  have hcard_sing : singSet.card = B₁.card := by
    rw [hB₁_eq,
      Finset.card_biUnion (fun b₁ _ b₂ _ hne => hfib_disj Set.univ trivial trivial hne)]
    have hsum1 : ∑ b ∈ B₁, (fib b).card = ∑ _b ∈ B₁, 1 :=
      Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2
    simpa using hsum1
  have hcard_non : 2 * B₂.card ≤ (nonSingletonFinset f).card := by
    rw [hB₂_eq,
      Finset.card_biUnion (fun b₁ _ b₂ _ hne => hfib_disj Set.univ trivial trivial hne)]
    have hge2 : ∀ b ∈ B₂, 2 ≤ (fib b).card := by
      intro b hb
      obtain ⟨him, hne1⟩ := Finset.mem_filter.mp hb
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp him
      have hpos : 0 < (fib (f v)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
      omega
    have hle := Finset.sum_le_sum hge2
    simpa [Nat.mul_comm] using hle
  omega

/-- Every finite vertex-colored graph with `G.tinhoferDeficiency ≤ k` is
`tinhoferTargetSteps (Fintype.card V) k`-Tinhofer. -/
theorem isKTinhofer_tinhoferTargetSteps {V α : Type*} [Fintype V] [DecidableEq V]
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] {k : ℕ}
    (hk : G.tinhoferDeficiency ≤ k) :
    G.IsKTinhofer (tinhoferTargetSteps (Fintype.card V) k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [tinhoferTargetSteps, ↓reduceIte]
    exact (tinhoferDeficiency_eq_zero_iff G).mp (Nat.eq_zero_of_le_zero hk)
  · simp only [tinhoferTargetSteps, Nat.ne_of_gt hk_pos, ↓reduceIte]
    exact (isKTinhofer_card_sub_succ_tinhoferDeficiency G).mono (by omega)

/-- After `tinhoferTargetSteps (Fintype.card V) k` valid Tinhofer steps from `(G, H)`, at most
`2 * k` vertices of `G` remain in non-singleton stable color classes (`k-tinhofer.tex:731-732`). -/
theorem card_nonSingleton_le_two_mul_of_tinhoferReach.{u, v} {V W : Type u} {α : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite]
    (H : VertexColoredGraph W α) [H.graph.LocallyFinite]
    (k : ℕ)
    {χ : V → IteratedColor α (tinhoferTargetSteps (Fintype.card V) k)}
    {ψ : W → IteratedColor α (tinhoferTargetSteps (Fintype.card V) k)}
    (hreach : TinhoferColorReach G.graph H.graph G.color H.color
      (tinhoferTargetSteps (Fintype.card V) k) χ ψ) :
    (nonSingletonFinset (G.graph.stableColoring χ)).card ≤ 2 * k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hbot : Setoid.ker (G.graph.stableColoring χ) = ⊥ :=
      hreach.ker_eq_bot_of_card_sub_one_le (by simp [tinhoferTargetSteps])
    have hemp : nonSingletonFinset (G.graph.stableColoring χ) = ∅ := by
      ext u
      simp only [mem_nonSingletonFinset, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro u' hne hcol
      have hp : Setoid.ker (G.graph.stableColoring χ) u' u := hcol
      rw [hbot] at hp
      exact hne hp
    simp [hemp]
  · by_cases hsmall : Fintype.card V ≤ k + 1
    · calc (nonSingletonFinset (G.graph.stableColoring χ)).card
          ≤ Fintype.card V := Finset.card_le_univ _
        _ ≤ 2 * k := by omega
    · have hV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      rcases hreach.ker_eq_bot_or_blocks_ge with hbot | hge
      · have hemp : nonSingletonFinset (G.graph.stableColoring χ) = ∅ := by
          ext u
          simp only [mem_nonSingletonFinset, Finset.notMem_empty, iff_false, not_exists, not_and]
          intro u' hne hcol
          have hp : Setoid.ker (G.graph.stableColoring χ) u' u := hcol
          rw [hbot] at hp
          exact hne hp
        simp [hemp]
      · have hb0 : 1 ≤ Cslib.SetPartition.blocks
            (Setoid.ker (G.graph.stableColoring G.color)) :=
          Cslib.SetPartition.blocks_pos _
        have ht : tinhoferTargetSteps (Fintype.card V) k = Fintype.card V - (k + 1) := by
          simp [tinhoferTargetSteps, Nat.ne_of_gt hk_pos]
        have hsub_le : Fintype.card V -
            Cslib.SetPartition.blocks (Setoid.ker (G.graph.stableColoring χ)) ≤ k := by
          omega
        exact (card_nonSingletonFinset_le_two_mul_sub_blocks (G.graph.stableColoring χ)).trans
          (Nat.mul_le_mul_left 2 hsub_le)

/-- Pure combinatorial $(2k)!$ bound of `Proposition 1.5` (`k-tinhofer.tex:732-733`): whenever at
most $m$ vertices of `G` lie in non-singleton stable color classes (in particular $m = 2k$ after
`tinhoferTargetSteps |V| k` Tinhofer steps), there are at most $m!$ bijections `V ≃ W` matching
round-$|V|$ refinement colors between `G` and `H`. -/
theorem card_colorPreservingEquivs_le_factorial {V W β : Type*}
    [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (H : SimpleGraph W) [H.LocallyFinite]
    (χ : V → β) (ψ : W → β) {m : ℕ}
    (hm : (nonSingletonFinset (G.stableColoring χ)).card ≤ m) :
    Nat.card {e : V ≃ W // ∀ v : V,
      H.refinementColoring ψ (Fintype.card V) (e v) =
        G.refinementColoring χ (Fintype.card V) v} ≤ m.factorial := by
  classical
  let Cand := {e : V ≃ W // ∀ v : V,
    H.refinementColoring ψ (Fintype.card V) (e v) =
      G.refinementColoring χ (Fintype.card V) v}
  rcases isEmpty_or_nonempty Cand with hE | ⟨⟨e₀, he₀⟩⟩
  · rw [Nat.card_eq_zero.mpr (Or.inl hE)]
    exact Nat.zero_le _
  · let NS := nonSingletonFinset (G.stableColoring χ)
    have hcol_eq : ∀ (e : V ≃ W),
        (∀ v : V, H.refinementColoring ψ (Fintype.card V) (e v) =
          G.refinementColoring χ (Fintype.card V) v) →
        ∀ v : V, G.stableColoring χ (e₀.symm (e v)) = G.stableColoring χ v := by
      intro e he v
      rw [SimpleGraph.stableColoring_eq]
      have h1 := he₀ (e₀.symm (e v))
      rw [e₀.apply_symm_apply] at h1
      exact h1.symm.trans (he v)
    have hfix : ∀ (c : Cand) (v : V), v ∉ NS → e₀.symm (c.1 v) = v := by
      intro ⟨e, he⟩ v hv
      by_contra hne
      exact hv (mem_nonSingletonFinset.mpr ⟨e₀.symm (e v), hne, hcol_eq e he v⟩)
    have hmem_of_col : ∀ {u v : V}, u ∈ NS → G.stableColoring χ v = G.stableColoring χ u →
        v ∈ NS := by
      intro u v hu hvu
      obtain ⟨u', hne, hu'⟩ := mem_nonSingletonFinset.mp hu
      by_cases hvu_eq : v = u
      · exact hvu_eq ▸ hu
      · exact mem_nonSingletonFinset.mpr ⟨u, Ne.symm hvu_eq, hvu.symm⟩
    let toPerm (c : Cand) : Equiv.Perm {u : V // u ∈ NS} :=
      { toFun := fun ⟨u, hu⟩ => ⟨e₀.symm (c.1 u), hmem_of_col hu (hcol_eq c.1 c.2 u)⟩
        invFun := fun ⟨u, hu⟩ => ⟨c.1.symm (e₀ u), by
          have hc : G.stableColoring χ u = G.stableColoring χ (c.1.symm (e₀ u)) := by
            have h1 := hcol_eq c.1 c.2 (c.1.symm (e₀ u))
            rwa [c.1.apply_symm_apply, e₀.symm_apply_apply] at h1
          exact hmem_of_col hu hc.symm⟩
        left_inv := fun ⟨u, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨u, _⟩ => Subtype.ext (by simp) }
    have hinj : Function.Injective toPerm := by
      intro c₁ c₂ h
      ext v
      by_cases hv : v ∈ NS
      · have hv_eq := congrArg (fun σ : Equiv.Perm {u : V // u ∈ NS} => (σ ⟨v, hv⟩).1) h
        dsimp [toPerm] at hv_eq
        exact e₀.symm.injective hv_eq
      · exact e₀.symm.injective ((hfix c₁ v hv).trans (hfix c₂ v hv).symm)
    have hcard_le : Nat.card Cand ≤ Nat.card (Equiv.Perm {u : V // u ∈ NS}) :=
      Nat.card_le_card_of_injective toPerm hinj
    rw [Nat.card_eq_fintype_card (α := Equiv.Perm {u : V // u ∈ NS}),
      Fintype.card_perm, Fintype.card_coe] at hcard_le
    exact hcard_le.trans (Nat.factorial_le hm)

end BoundedRemainder

/-! ### 3. Parameterized Complexity Instances & Compressed Polytime Tinhofer Engine -/

section ComplexityInstances

/-- Parameterized instance `(first, second, deficiencyBound)` of Graph Isomorphism with a
Tinhofer-deficiency upper bound `k = deficiencyBound` (`Proposition 1.5`,
`k-tinhofer.tex:190-195, 728-733`). -/
@[ext]
structure TinhoferDeficiencyGIInstance where
  /-- First input graph $G$. -/
  first : Graph
  /-- Second input graph $H$. -/
  second : Graph
  /-- Promised upper bound $k$ on the Tinhofer deficiency of $G$. -/
  deficiencyBound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `TinhoferDeficiencyGIInstance` as the framed tuple
`(first, second, deficiencyBound)`. -/
enc_structure encTinhoferDeficiencyGI : TinhoferDeficiencyGIInstance where
  first : encGraph,
  second : encGraph,
  deficiencyBound : encNat

/-- Extracting `first` from `TinhoferDeficiencyGIInstance` is polynomial-time. -/
theorem computableInPolyTime_tdgi_first :
    ComputableInPolyTime TinhoferDeficiencyGIInstance.first encTinhoferDeficiencyGI encGraph :=
  encTinhoferDeficiencyGI_first_polyTime id'

/-- Extracting `second` from `TinhoferDeficiencyGIInstance` is polynomial-time. -/
theorem computableInPolyTime_tdgi_second :
    ComputableInPolyTime TinhoferDeficiencyGIInstance.second encTinhoferDeficiencyGI encGraph :=
  encTinhoferDeficiencyGI_second_polyTime id'

/-- Extracting `deficiencyBound` (in binary `encNat`) from `TinhoferDeficiencyGIInstance` is
polynomial-time. -/
theorem computableInPolyTime_tdgi_deficiencyBound :
    ComputableInPolyTime TinhoferDeficiencyGIInstance.deficiencyBound
      encTinhoferDeficiencyGI encNat :=
  encTinhoferDeficiencyGI_deficiencyBound_polyTime id'

/-- Promise problem of **Graph Isomorphism with Bounded Tinhofer Deficiency** (`Proposition 1.5`):
given `(G, H, k)` under the promise `(uncoloredGraph G.induced).tinhoferDeficiency ≤ k`, decide
whether `G.induced` and `H.induced` are isomorphic. -/
@[expose]
def TinhoferDeficiencyGIPromise : PromiseProblem TinhoferDeficiencyGIInstance where
  yes := {x | (uncoloredGraph x.first.induced).tinhoferDeficiency ≤ x.deficiencyBound ∧
    Nonempty (x.first.induced ≃g x.second.induced)}
  no := {x | (uncoloredGraph x.first.induced).tinhoferDeficiency ≤ x.deficiencyBound ∧
    ¬ Nonempty (x.first.induced ≃g x.second.induced)}
  disjoint := Set.disjoint_left.mpr fun _ hyes hno => hno.2 hyes.2

/-- Constant-deficiency slice promise problem on standard `GraphIsomorphismInstance` pairs `(G, H)`
promised that `(uncoloredGraph G.induced).tinhoferDeficiency ≤ k`. -/
@[expose]
def TinhoferDeficiencySlicePromise (k : ℕ) : PromiseProblem GraphIsomorphismInstance where
  yes := {x | (uncoloredGraph x.first.induced).tinhoferDeficiency ≤ k ∧
    x ∈ GraphIsomorphism}
  no := {x | (uncoloredGraph x.first.induced).tinhoferDeficiency ≤ k ∧
    x ∉ GraphIsomorphism}
  disjoint := Set.disjoint_left.mpr fun _ hyes hno => hno.2 hyes.2

end ComplexityInstances

/-! ### 4. Compressed Color Refinement, Deterministic Tinhofer Loop & Candidate Checker -/

section Algorithm

/-- Encoding of a joint vertex coloring `(cG, cH) : List ℕ × List ℕ` with unary color labels. -/
private abbrev encJointColor : (List ℕ × List ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encList encUnary)

/-- Encoding of `(cG, cH, ok) : (List ℕ × List ℕ) × Bool`. -/
private abbrev encLoopState : ((List ℕ × List ℕ) × Bool) ↪ List Bool :=
  encPair encJointColor encBool

private lemma length_encList_unary_le {l : List ℕ} {B : ℕ} (hB : ∀ a ∈ l, a ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : a ≤ B := hB a (List.mem_cons_self ..)
    have htl := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    have ha_len : (encUnary a).length = a := by simp
    simp only [List.map_cons, List.sum_cons, List.length_cons, ha_len, Nat.add_mul, Nat.one_mul]
    omega

/-- Signature `(color_i, [deg_0(i), …, deg_B(i)])` of vertex index `i` in `K` under coloring
`c`. -/
@[expose]
def vertexSig (B : ℕ) (K : Graph) (c : List ℕ) (i : ℕ) : ℕ × List ℕ :=
  (c.getD i 0,
    (List.range (B + 1)).map fun col =>
      (List.range K.distinctVertices.length).countP fun j =>
        K.adjIndex i j && decide (c.getD j 0 = col))

/-- First component of `vertexSig B K c i`. -/
@[simp]
theorem vertexSig_fst (B : ℕ) (K : Graph) (c : List ℕ) (i : ℕ) :
    (vertexSig B K c i).1 = c.getD i 0 := rfl

/-- Length of the neighbor-count list `(vertexSig B K c i).2`. -/
@[simp]
theorem vertexSig_snd_length (B : ℕ) (K : Graph) (c : List ℕ) (i : ℕ) :
    (vertexSig B K c i).2.length = B + 1 := by
  simp [vertexSig]

/-- Entry `col ≤ B` of `(vertexSig B K c i).2`. -/
theorem vertexSig_snd_getD (B : ℕ) (K : Graph) (c : List ℕ) (i : ℕ) {col : ℕ} (hcol : col ≤ B) :
    (vertexSig B K c i).2.getD col 0 =
      (List.range K.distinctVertices.length).countP fun j =>
        K.adjIndex i j && decide (c.getD j 0 = col) := by
  have hlt : col < (vertexSig B K c i).2.length :=
    (vertexSig_snd_length B K c i) ▸ Nat.lt_succ_of_le hcol
  rw [List.getD_eq_getElem _ _ hlt]
  simp [vertexSig]

/-- One round of compressed color refinement on `(G, H)` with palette cap `2 * n`
(`n = G.distinctVertices.length`). -/
@[expose]
def compressRefineStep (GH : Graph × Graph) (s : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let G := GH.1
  let H := GH.2
  let n := G.distinctVertices.length
  let sigsG := (List.range n).map (vertexSig (2 * n) G s.1)
  let sigsH := (List.range n).map (vertexSig (2 * n) H s.2)
  let allSigs := sigsG ++ sigsH
  (sigsG.map fun sg => allSigs.idxOf sg, sigsH.map fun sh => allSigs.idxOf sh)

/-- Value of `(compressRefineStep GH s).1.getD i 0` for `i < GH.1.distinctVertices.length`. -/
theorem compressRefineStep_fst_getD (GH : Graph × Graph) (s : List ℕ × List ℕ) {i : ℕ}
    (hi : i < GH.1.distinctVertices.length) :
    (compressRefineStep GH s).1.getD i 0 =
      let n := GH.1.distinctVertices.length
      (((List.range n).map (vertexSig (2 * n) GH.1 s.1) ++
        (List.range n).map (vertexSig (2 * n) GH.2 s.2)).idxOf
          (vertexSig (2 * n) GH.1 s.1 i)) := by
  have hlt : i < (compressRefineStep GH s).1.length := by simp [compressRefineStep, hi]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [compressRefineStep]

/-- Value of `(compressRefineStep GH s).2.getD i 0` for `i < GH.1.distinctVertices.length`. -/
theorem compressRefineStep_snd_getD (GH : Graph × Graph) (s : List ℕ × List ℕ) {i : ℕ}
    (hi : i < GH.1.distinctVertices.length) :
    (compressRefineStep GH s).2.getD i 0 =
      let n := GH.1.distinctVertices.length
      (((List.range n).map (vertexSig (2 * n) GH.1 s.1) ++
        (List.range n).map (vertexSig (2 * n) GH.2 s.2)).idxOf
          (vertexSig (2 * n) GH.2 s.2 i)) := by
  have hlt : i < (compressRefineStep GH s).2.length := by simp [compressRefineStep, hi]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [compressRefineStep]

/-- Length and palette (`< 2 * n`) bounds for one step of `compressRefineStep`. -/
theorem compressRefineStep_bounds (GH : Graph × Graph) (s : List ℕ × List ℕ) :
    let n := GH.1.distinctVertices.length
    (compressRefineStep GH s).1.length = n ∧
      (compressRefineStep GH s).2.length = n ∧
      (∀ a ∈ (compressRefineStep GH s).1, a < 2 * n) ∧
      (∀ b ∈ (compressRefineStep GH s).2, b < 2 * n) := by
  dsimp only [compressRefineStep]
  set n := GH.1.distinctVertices.length
  set sigsG := (List.range n).map (vertexSig (2 * n) GH.1 s.1)
  set sigsH := (List.range n).map (vertexSig (2 * n) GH.2 s.2)
  have hlenG : sigsG.length = n := by simp [sigsG]
  have hlenH : sigsH.length = n := by simp [sigsH]
  have hall_len : (sigsG ++ sigsH).length = 2 * n := by
    rw [List.length_append, hlenG, hlenH]; omega
  refine ⟨by simp [hlenG], by simp [hlenH], ?_, ?_⟩
  · intro a ha
    obtain ⟨sg, hsg, rfl⟩ := List.mem_map.mp ha
    have hmem : sg ∈ sigsG ++ sigsH := List.mem_append_left _ hsg
    exact hall_len ▸ List.idxOf_lt_length_iff.mpr hmem
  · intro b hb
    obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp hb
    have hmem : sh ∈ sigsG ++ sigsH := List.mem_append_right _ hsh
    exact hall_len ▸ List.idxOf_lt_length_iff.mpr hmem

private lemma computableInPolyTime_compressRefineStep :
    ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => compressRefineStep p.1 p.2)
      (encPair (encPair encGraph encGraph) encJointColor) encJointColor := by
  let enc0 := encPair (encPair encGraph encGraph) encJointColor
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encUnary
  have hG0 : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => p.1.1) enc0 encGraph :=
    (fst _ _).comp (fst _ _)
  have hH0 : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => p.1.2) enc0 encGraph :=
    (snd _ _).comp (fst _ _)
  have hs1 : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => p.2.1) enc0 (encList encUnary) :=
    (fst _ _).comp (snd _ _)
  have hs2 : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => p.2.2) enc0 (encList encUnary) :=
    (snd _ _).comp (snd _ _)
  have hn : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => p.1.1.distinctVertices.length)
      enc0 encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG0)
  have hnH : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => p.1.2.distinctVertices.length)
      enc0 encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hH0)
  have hrange2n : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) =>
        List.range (2 * p.1.1.distinctVertices.length + 1))
      enc0 (encList encUnary) :=
    range.comp (unary_add' (unary_mul' (const 2) hn) (const 1))
  let encSig := encPair encUnary (encList encUnary)
  have hp_z : ComputableInPolyTime
      (fun z : (((Graph × Graph) × (List ℕ × List ℕ)) × ℕ) × ℕ => z.1.1)
      enc2 enc0 := (fst enc0 encUnary).comp (fst enc1 encUnary)
  have hp_w : ComputableInPolyTime
      (fun w : ((((Graph × Graph) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ => w.1.1.1)
      (encPair enc2 encUnary) enc0 := hp_z.comp (fst enc2 encUnary)
  have hi_w : ComputableInPolyTime
      (fun w : ((((Graph × Graph) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ => w.1.1.2)
      (encPair enc2 encUnary) encUnary :=
    (snd enc0 encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
  have hcol_w : ComputableInPolyTime
      (fun w : ((((Graph × Graph) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ => w.1.2)
      (encPair enc2 encUnary) encUnary :=
    (snd enc1 encUnary).comp (fst enc2 encUnary)
  have hj_w : ComputableInPolyTime
      (fun w : ((((Graph × Graph) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ => w.2)
      (encPair enc2 encUnary) encUnary := snd enc2 encUnary
  have hsigG : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) =>
        (List.range p.1.1.distinctVertices.length).map
          (vertexSig (2 * p.1.1.distinctVertices.length) p.1.1 p.2.1))
      enc0 (encList encSig) := by
    refine mapWithInput (range.comp hn) ?_
    refine ComputableInPolyTime.prod ?_ ?_
    · exact listGetDWithInput (hs1.comp (fst enc0 encUnary)) (snd enc0 encUnary) 0
    · refine mapWithInput (hrange2n.comp (fst enc0 encUnary)) ?_
      refine countPWithInput (range.comp (hn.comp hp_z)) ?_
      refine bool_and' ?_ ?_
      · exact Graph.computableInPolyTime_adjIndex (hG0.comp hp_w) hi_w hj_w
      · exact (listGetDWithInput (hs1.comp hp_w) hj_w 0).decide_eq' hcol_w
  have hsigH : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) =>
        (List.range p.1.1.distinctVertices.length).map
          (vertexSig (2 * p.1.1.distinctVertices.length) p.1.2 p.2.2))
      enc0 (encList encSig) := by
    refine mapWithInput (range.comp hn) ?_
    refine ComputableInPolyTime.prod ?_ ?_
    · exact listGetDWithInput (hs2.comp (fst enc0 encUnary)) (snd enc0 encUnary) 0
    · refine mapWithInput (hrange2n.comp (fst enc0 encUnary)) ?_
      refine countPWithInput (range.comp (hnH.comp hp_z)) ?_
      refine bool_and' ?_ ?_
      · exact Graph.computableInPolyTime_adjIndex (hH0.comp hp_w) hi_w hj_w
      · exact (listGetDWithInput (hs2.comp hp_w) hj_w 0).decide_eq' hcol_w
  have hall : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) =>
        (List.range p.1.1.distinctVertices.length).map
          (vertexSig (2 * p.1.1.distinctVertices.length) p.1.1 p.2.1) ++
        (List.range p.1.1.distinctVertices.length).map
          (vertexSig (2 * p.1.1.distinctVertices.length) p.1.2 p.2.2))
      enc0 (encList encSig) :=
    (listAppend encSig).comp (hsigG.prod hsigH)
  have hbeq_eq : (instBEqProd : BEq (ℕ × List ℕ)) = instBEqOfDecidableEq := by
    cases h1 : (instBEqProd : BEq (ℕ × List ℕ)) with | mk f₁ =>
    cases h2 : (instBEqOfDecidableEq : BEq (ℕ × List ℕ)) with | mk f₂ =>
    congr; funext x y
    apply Bool.eq_iff_iff.mpr
    have hl₁ : @LawfulBEq (ℕ × List ℕ) ⟨f₁⟩ := h1 ▸ inferInstance
    have hl₂ : @LawfulBEq (ℕ × List ℕ) ⟨f₂⟩ := h2 ▸ inferInstance
    exact (@beq_iff_eq _ ⟨f₁⟩ hl₁ x y).trans (@beq_iff_eq _ ⟨f₂⟩ hl₂ x y).symm
  refine ComputableInPolyTime.prod ?_ ?_
  · refine (mapWith (idxOfWithInput (hall.comp (fst enc0 encSig)) (snd enc0 encSig)) id'
      hsigG).of_enc_eq fun _ => ?_
    rw [hbeq_eq]; rfl
  · refine (mapWith (idxOfWithInput (hall.comp (fst enc0 encSig)) (snd enc0 encSig)) id'
      hsigH).of_enc_eq fun _ => ?_
    rw [hbeq_eq]; rfl

/-- Run `2 * n` rounds of compressed color refinement to reach joint stabilization on `(G, H)`. -/
@[expose]
def compressStabilize (GH : Graph × Graph) (s : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (compressRefineStep GH)^[2 * GH.1.distinctVertices.length] s

/-- Characterization of `compressStabilize` as `(2 * n)`-fold iteration of `compressRefineStep`. -/
theorem compressStabilize_eq (GH : Graph × Graph) (s : List ℕ × List ℕ) :
    compressStabilize GH s = (compressRefineStep GH)^[2 * GH.1.distinctVertices.length] s := rfl

private lemma length_encJointColor_le_of_bounds {s : List ℕ × List ℕ} {n : ℕ}
    (h1 : s.1.length ≤ n) (h2 : s.2.length ≤ n)
    (hb1 : ∀ a ∈ s.1, a ≤ 2 * n) (hb2 : ∀ b ∈ s.2, b ≤ 2 * n) :
    (encJointColor s).length ≤ 4 * (n * (4 * n + 1)) + 3 := by
  have heq : 2 * (2 * n) + 1 = 4 * n + 1 := by omega
  have hl1 : (encList encUnary s.1).length ≤ n * (4 * n + 1) := by
    have h := (length_encList_unary_le hb1).trans (Nat.mul_le_mul_right (2 * (2 * n) + 1) h1)
    rwa [heq] at h
  have hl2 : (encList encUnary s.2).length ≤ n * (4 * n + 1) := by
    have h := (length_encList_unary_le hb2).trans (Nat.mul_le_mul_right (2 * (2 * n) + 1) h2)
    rwa [heq] at h
  simp only [encJointColor, length_encPair]
  omega

private lemma computableInPolyTime_compressStabilize :
    ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => compressStabilize p.1 p.2)
      (encPair (encPair encGraph encGraph) encJointColor) encJointColor := by
  let encIn := encPair (encPair encGraph encGraph) encJointColor
  have hn : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => p.1.1.distinctVertices.length)
      encIn encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hcount : ComputableInPolyTime
      (fun p : (Graph × Graph) × (List ℕ × List ℕ) => 2 * p.1.1.distinctVertices.length)
      encIn encUnary := by fun_prop
  let bound (p : (Graph × Graph) × (List ℕ × List ℕ)) : ℕ :=
    let L := (encIn p).length
    L + (4 * (L * (4 * L + 1)) + 3)
  have hpoly : PolyBounded (fun p => (encIn p).length) bound := by
    refine .of_forall_le 24 2 fun p => ?_
    dsimp only [bound]
    set L := (encIn p).length
    nlinarith
  refine iterateWith (fst _ _) hcount (snd _ _) computableInPolyTime_compressRefineStep hpoly ?_
  intro p i _
  cases i with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq, bound]
    have hs_le : (encJointColor p.2).length ≤ (encIn p).length := by
      simp only [encIn, length_encPair]; omega
    omega
  | succ j =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl1, hl2, hb1, hb2⟩ :=
      compressRefineStep_bounds p.1 ((compressRefineStep p.1)^[j] p.2)
    have hn_le : p.1.1.distinctVertices.length ≤ (encIn p).length := by
      have hG := p.1.1.length_distinctVertices_le
      simp only [encIn, length_encPair]
      omega
    have hstep_len := length_encJointColor_le_of_bounds hl1.le hl2.le
      (fun a ha => (hb1 a ha).le) (fun b hb => (hb2 b hb).le)
    dsimp only [bound]
    set n := p.1.1.distinctVertices.length
    set L := (encIn p).length
    have hmul : n * (4 * n + 1) ≤ L * (4 * L + 1) :=
      Nat.mul_le_mul hn_le (by omega)
    omega

/-- One deterministic Tinhofer step on `(G, H)` and state `((cG, cH), ok)`:
picks the first index `u < n` in a non-singleton color class of `cG` (if any), pairs it with the
first index `w < n` of the same color in `cH` (setting `ok := false` if none exists), assigns both
the fresh color `2 * n`, and stabilizes via `compressStabilize`. -/
@[expose]
def detTinhoferStep (GH : Graph × Graph)
    (st : (List ℕ × List ℕ) × Bool) : (List ℕ × List ℕ) × Bool :=
  let n := GH.1.distinctVertices.length
  let cG := st.1.1
  let cH := st.1.2
  if !st.2 then
    (st.1, false)
  else
    match (List.range n).find? (fun u => decide (2 ≤ cG.count (cG.getD u 0))) with
    | none => (st.1, true)
    | some u =>
      let col := cG.getD u 0
      match (List.range n).find? (fun w => decide (cH.getD w 0 = col)) with
      | none => (st.1, false)
      | some w =>
        let cG' := (List.range n).map fun i => if i = u then 2 * n else cG.getD i 0
        let cH' := (List.range n).map fun j => if j = w then 2 * n else cH.getD j 0
        (compressStabilize GH (cG', cH'), true)

/-- `detTinhoferStep` propagates failure when `st.2 = false`. -/
@[simp]
theorem detTinhoferStep_false (GH : Graph × Graph) (s : List ℕ × List ℕ) :
    detTinhoferStep GH (s, false) = (s, false) := rfl

/-- `detTinhoferStep` behavior when `st.2 = true`. -/
theorem detTinhoferStep_true (GH : Graph × Graph) (s : List ℕ × List ℕ) :
    detTinhoferStep GH (s, true) =
      let n := GH.1.distinctVertices.length
      match (List.range n).find? (fun u => decide (2 ≤ s.1.count (s.1.getD u 0))) with
      | none => (s, true)
      | some u =>
        let col := s.1.getD u 0
        match (List.range n).find? (fun w => decide (s.2.getD w 0 = col)) with
        | none => (s, false)
        | some w =>
          let cG' := (List.range n).map fun i => if i = u then 2 * n else s.1.getD i 0
          let cH' := (List.range n).map fun j => if j = w then 2 * n else s.2.getD j 0
          (compressStabilize GH (cG', cH'), true) := rfl

private lemma computableInPolyTime_detTinhoferStep :
    ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) => detTinhoferStep p.1 p.2)
      (encPair (encPair encGraph encGraph) encLoopState) encLoopState := by
  let encIn := encPair (encPair encGraph encGraph) encLoopState
  have hn : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) => p.1.1.distinctVertices.length)
      encIn encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hcG : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) => p.2.1.1)
      encIn (encList encUnary) := by fun_prop
  have hcH : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) => p.2.1.2)
      encIn (encList encUnary) := by fun_prop
  have hok : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) => p.2.2)
      encIn encBool := by fun_prop
  have huOpt : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        (List.range p.1.1.distinctVertices.length).find?
          fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0)))
      encIn (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    refine unary_le' (const 2) ?_
    exact countWithInput (hcG.comp (fst _ _))
      (listGetDWithInput (hcG.comp (fst _ _)) (snd _ _) 0)
  have huVal : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        ((List.range p.1.1.distinctVertices.length).find?
          fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0)
      encIn encUnary :=
    optionGetDWithInput huOpt (const 0)
  have hcol : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        p.2.1.1.getD (((List.range p.1.1.distinctVertices.length).find?
          fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0) 0)
      encIn encUnary :=
    listGetDWithInput hcG huVal 0
  have hwOpt : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        (List.range p.1.1.distinctVertices.length).find?
          fun w => decide (p.2.1.2.getD w 0 =
            p.2.1.1.getD (((List.range p.1.1.distinctVertices.length).find?
              fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0) 0))
      encIn (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    exact (listGetDWithInput (hcH.comp (fst _ _)) (snd _ _) 0).decide_eq'
      (hcol.comp (fst _ _))
  have hwVal : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        ((List.range p.1.1.distinctVertices.length).find?
          fun w => decide (p.2.1.2.getD w 0 =
            p.2.1.1.getD (((List.range p.1.1.distinctVertices.length).find?
              fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0) 0)).getD 0)
      encIn encUnary :=
    optionGetDWithInput hwOpt (const 0)
  have hcG' : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        let n := p.1.1.distinctVertices.length
        let u := ((List.range n).find?
          fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0
        (List.range n).map fun i => if i = u then 2 * n else p.2.1.1.getD i 0)
      encIn (encList encUnary) := by
    refine mapWithInput (range.comp hn) ?_
    have hcond : ComputableInPolyTime
        (fun q : ((Graph × Graph) × ((List ℕ × List ℕ) × Bool)) × ℕ =>
          decide (q.2 = ((List.range q.1.1.1.distinctVertices.length).find?
            fun u => decide (2 ≤ q.1.2.1.1.count (q.1.2.1.1.getD u 0))).getD 0))
        (encPair encIn encUnary) encBool :=
      (snd encIn encUnary).decide_eq' (huVal.comp (fst encIn encUnary))
    exact (hcond.ite (unary_mul' (const 2) (hn.comp (fst encIn encUnary)))
      (listGetDWithInput (hcG.comp (fst encIn encUnary)) (snd encIn encUnary) 0)).of_enc_eq
      fun q => by
        by_cases h : q.2 = ((List.range q.1.1.1.distinctVertices.length).find?
          fun u => decide (2 ≤ q.1.2.1.1.count (q.1.2.1.1.getD u 0))).getD 0 <;> simp [h]
  have hcH' : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        let n := p.1.1.distinctVertices.length
        let col := p.2.1.1.getD (((List.range n).find?
          fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0) 0
        let w := ((List.range n).find? fun w => decide (p.2.1.2.getD w 0 = col)).getD 0
        (List.range n).map fun j => if j = w then 2 * n else p.2.1.2.getD j 0)
      encIn (encList encUnary) := by
    refine mapWithInput (range.comp hn) ?_
    have hcond : ComputableInPolyTime
        (fun q : ((Graph × Graph) × ((List ℕ × List ℕ) × Bool)) × ℕ =>
          decide (q.2 = ((List.range q.1.1.1.distinctVertices.length).find?
            fun w => decide (q.1.2.1.2.getD w 0 =
              q.1.2.1.1.getD (((List.range q.1.1.1.distinctVertices.length).find?
                fun u => decide (2 ≤ q.1.2.1.1.count (q.1.2.1.1.getD u 0))).getD 0) 0)).getD 0))
        (encPair encIn encUnary) encBool :=
      (snd encIn encUnary).decide_eq' (hwVal.comp (fst encIn encUnary))
    exact (hcond.ite (unary_mul' (const 2) (hn.comp (fst encIn encUnary)))
      (listGetDWithInput (hcH.comp (fst encIn encUnary)) (snd encIn encUnary) 0)).of_enc_eq
      fun q => by
        by_cases h : q.2 = ((List.range q.1.1.1.distinctVertices.length).find?
          fun w => decide (q.1.2.1.2.getD w 0 =
            q.1.2.1.1.getD (((List.range q.1.1.1.distinctVertices.length).find?
              fun u => decide (2 ≤ q.1.2.1.1.count (q.1.2.1.1.getD u 0))).getD 0) 0)).getD 0 <;>
          simp [h]
  have hstab_branch : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        let n := p.1.1.distinctVertices.length
        let u := ((List.range n).find?
          fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0
        let col := p.2.1.1.getD u 0
        let w := ((List.range n).find? fun w => decide (p.2.1.2.getD w 0 = col)).getD 0
        let cG' := (List.range n).map fun i => if i = u then 2 * n else p.2.1.1.getD i 0
        let cH' := (List.range n).map fun j => if j = w then 2 * n else p.2.1.2.getD j 0
        (compressStabilize p.1 (cG', cH'), true))
      encIn encLoopState :=
    (computableInPolyTime_compressStabilize.comp
      ((fst _ _).prod (hcG'.prod hcH'))).prod (const true)
  have huSome : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        ((List.range p.1.1.distinctVertices.length).find?
          fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).isSome)
      encIn encBool :=
    optionIsSome huOpt
  have hwSome : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        ((List.range p.1.1.distinctVertices.length).find?
          fun w => decide (p.2.1.2.getD w 0 =
            p.2.1.1.getD (((List.range p.1.1.distinctVertices.length).find?
              fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0) 0)).isSome)
      encIn encBool :=
    optionIsSome hwOpt
  have hcombined : ComputableInPolyTime
      (fun p : (Graph × Graph) × ((List ℕ × List ℕ) × Bool) =>
        if !p.2.2 then ((p.2.1, false))
        else if ((List.range p.1.1.distinctVertices.length).find?
            fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).isSome then
          if ((List.range p.1.1.distinctVertices.length).find?
              fun w => decide (p.2.1.2.getD w 0 =
                p.2.1.1.getD (((List.range p.1.1.distinctVertices.length).find?
                  fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0) 0)).isSome then
            let n := p.1.1.distinctVertices.length
            let u := ((List.range n).find?
              fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0))).getD 0
            let col := p.2.1.1.getD u 0
            let w := ((List.range n).find? fun w => decide (p.2.1.2.getD w 0 = col)).getD 0
            let cG' := (List.range n).map fun i => if i = u then 2 * n else p.2.1.1.getD i 0
            let cH' := (List.range n).map fun j => if j = w then 2 * n else p.2.1.2.getD j 0
            (compressStabilize p.1 (cG', cH'), true)
          else (p.2.1, false)
        else (p.2.1, true))
      encIn encLoopState :=
    (bool_not.comp hok).ite ((hcG.prod hcH).prod (const false))
      (huSome.ite (hwSome.ite hstab_branch ((hcG.prod hcH).prod (const false)))
        ((hcG.prod hcH).prod (const true)))
  refine hcombined.of_enc_eq fun p => ?_
  dsimp only [detTinhoferStep]
  cases h1 : p.2.2
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hu : (List.range p.1.1.distinctVertices.length).find?
        fun u => decide (2 ≤ p.2.1.1.count (p.2.1.1.getD u 0)) with
    | none => rfl
    | some u =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      cases hw : (List.range p.1.1.distinctVertices.length).find?
          fun w => decide (p.2.1.2.getD w 0 = p.2.1.1.getD u 0) <;> rfl

/-- Run the deterministic Tinhofer loop for `tinhoferTargetSteps n (min n k)` steps starting from
the stabilized uncolored joint state. -/
@[expose]
def detTinhoferRun (x : TinhoferDeficiencyGIInstance) : (List ℕ × List ℕ) × Bool :=
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let k' := min n x.deficiencyBound
  let t := tinhoferTargetSteps n k'
  let s₀ := compressStabilize (G, H) (List.replicate n 0, List.replicate n 0)
  let ok₀ := decide (n = H.distinctVertices.length)
  (detTinhoferStep (G, H))^[t] (s₀, ok₀)

private lemma compressStabilize_bounds (GH : Graph × Graph) (s : List ℕ × List ℕ)
    (hl1 : s.1.length ≤ GH.1.distinctVertices.length)
    (hl2 : s.2.length ≤ GH.1.distinctVertices.length)
    (hb1 : ∀ a ∈ s.1, a ≤ 2 * GH.1.distinctVertices.length)
    (hb2 : ∀ b ∈ s.2, b ≤ 2 * GH.1.distinctVertices.length) :
    (compressStabilize GH s).1.length ≤ GH.1.distinctVertices.length ∧
      (compressStabilize GH s).2.length ≤ GH.1.distinctVertices.length ∧
      (∀ a ∈ (compressStabilize GH s).1, a ≤ 2 * GH.1.distinctVertices.length) ∧
      (∀ b ∈ (compressStabilize GH s).2, b ≤ 2 * GH.1.distinctVertices.length) := by
  rw [compressStabilize_eq]
  rcases Nat.eq_zero_or_pos GH.1.distinctVertices.length with hn0 | hn_pos
  · rw [hn0] at hl1 hl2 hb1 hb2 ⊢
    exact ⟨hl1, hl2, hb1, hb2⟩
  · have hiter : (compressRefineStep GH)^[2 * GH.1.distinctVertices.length] s =
        compressRefineStep GH
          ((compressRefineStep GH)^[2 * GH.1.distinctVertices.length - 1] s) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * GH.1.distinctVertices.length)]
      exact Function.iterate_succ_apply' _ _ _
    rw [hiter]
    obtain ⟨h1, h2, h3, h4⟩ := compressRefineStep_bounds GH _
    exact ⟨h1.le, h2.le, fun a ha => (h3 a ha).le, fun b hb => (h4 b hb).le⟩

private lemma detTinhoferStep_bounds (GH : Graph × Graph) (st : (List ℕ × List ℕ) × Bool)
    (hl1 : st.1.1.length ≤ GH.1.distinctVertices.length)
    (hl2 : st.1.2.length ≤ GH.1.distinctVertices.length)
    (hb1 : ∀ a ∈ st.1.1, a ≤ 2 * GH.1.distinctVertices.length)
    (hb2 : ∀ b ∈ st.1.2, b ≤ 2 * GH.1.distinctVertices.length) :
    (detTinhoferStep GH st).1.1.length ≤ GH.1.distinctVertices.length ∧
      (detTinhoferStep GH st).1.2.length ≤ GH.1.distinctVertices.length ∧
      (∀ a ∈ (detTinhoferStep GH st).1.1, a ≤ 2 * GH.1.distinctVertices.length) ∧
      (∀ b ∈ (detTinhoferStep GH st).1.2, b ≤ 2 * GH.1.distinctVertices.length) := by
  rcases st with ⟨s, ok⟩
  cases ok
  · rw [detTinhoferStep_false]
    exact ⟨hl1, hl2, hb1, hb2⟩
  · rw [detTinhoferStep_true]
    dsimp only
    cases hu : (List.range GH.1.distinctVertices.length).find?
        fun u => decide (2 ≤ s.1.count (s.1.getD u 0)) with
    | none => exact ⟨hl1, hl2, hb1, hb2⟩
    | some u =>
      dsimp only
      cases hw : (List.range GH.1.distinctVertices.length).find?
          fun w => decide (s.2.getD w 0 = s.1.getD u 0) with
      | none => exact ⟨hl1, hl2, hb1, hb2⟩
      | some w =>
        dsimp only
        refine compressStabilize_bounds GH _ (by simp) (by simp) (fun a ha => ?_) (fun b hb => ?_)
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          split_ifs
          · exact le_rfl
          · by_cases hilt : i < s.1.length
            · exact hb1 _ (by rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem _)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hilt)]; exact Nat.zero_le _
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
          split_ifs
          · exact le_rfl
          · by_cases hjlt : j < s.2.length
            · exact hb2 _ (by rw [List.getD_eq_getElem _ _ hjlt]; exact List.getElem_mem _)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjlt)]; exact Nat.zero_le _

private lemma computableInPolyTime_detTinhoferRun :
    ComputableInPolyTime detTinhoferRun encTinhoferDeficiencyGI encLoopState := by
  have hG := computableInPolyTime_tdgi_first
  have hH := computableInPolyTime_tdgi_second
  have hk := computableInPolyTime_tdgi_deficiencyBound
  have hn : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance => x.first.distinctVertices.length)
      encTinhoferDeficiencyGI encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hnH : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance => x.second.distinctVertices.length)
      encTinhoferDeficiencyGI encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hH)
  have hk' : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance =>
        min x.first.distinctVertices.length x.deficiencyBound)
      encTinhoferDeficiencyGI encUnary :=
    binary_min_unary' hn hk
  have ht : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance =>
        tinhoferTargetSteps x.first.distinctVertices.length
          (min x.first.distinctVertices.length x.deficiencyBound))
      encTinhoferDeficiencyGI encUnary := by
    unfold tinhoferTargetSteps
    have hcond : ComputableInPolyTime
        (fun x : TinhoferDeficiencyGIInstance =>
          decide (min x.first.distinctVertices.length x.deficiencyBound = 0))
        encTinhoferDeficiencyGI encBool :=
      hk'.decide_eq' (const 0)
    exact (hcond.ite hn (unary_sub' hn (unary_add' hk' (const 1)))).of_enc_eq fun x => by
      by_cases h : min x.first.distinctVertices.length x.deficiencyBound = 0 <;> simp [h]
  have hinit : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance =>
        let n := x.first.distinctVertices.length
        (compressStabilize (x.first, x.second) (List.replicate n 0, List.replicate n 0),
          decide (n = x.second.distinctVertices.length)))
      encTinhoferDeficiencyGI encLoopState := by
    have hrep : ComputableInPolyTime
        (fun x : TinhoferDeficiencyGIInstance =>
          List.replicate x.first.distinctVertices.length (0 : ℕ))
        encTinhoferDeficiencyGI (encList encUnary) :=
      replicate hn (const 0)
    exact (computableInPolyTime_compressStabilize.comp
      ((hG.prod hH).prod (hrep.prod hrep))).prod (hn.decide_eq' hnH)
  let bound (x : TinhoferDeficiencyGIInstance) : ℕ :=
    let L := (encTinhoferDeficiencyGI x).length
    2 * (4 * (L * (4 * L + 1)) + 3) + 5
  have hpoly : PolyBounded (fun x => (encTinhoferDeficiencyGI x).length) bound := by
    refine .of_forall_le 40 2 fun x => ?_
    dsimp only [bound]
    set L := (encTinhoferDeficiencyGI x).length
    nlinarith
  refine (iterateWith_spec (hG.prod hH) ht hinit computableInPolyTime_detTinhoferStep
    (fun x _ st => st.1.1.length ≤ x.first.distinctVertices.length ∧
      st.1.2.length ≤ x.first.distinctVertices.length ∧
      (∀ a ∈ st.1.1, a ≤ 2 * x.first.distinctVertices.length) ∧
      (∀ b ∈ st.1.2, b ≤ 2 * x.first.distinctVertices.length))
    (fun x => ?_)
    (fun x _ st _ hinv => detTinhoferStep_bounds _ st hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2)
    hpoly (fun x _ st _ hinv => ?_)).1
  · refine compressStabilize_bounds (x.first, x.second) _ (by simp) (by simp)
      (fun a ha => by rw [(List.mem_replicate.mp ha).2]; exact Nat.zero_le _)
      (fun b hb => by rw [(List.mem_replicate.mp hb).2]; exact Nat.zero_le _)
  · have hlenJ := length_encJointColor_le_of_bounds hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2
    have hn_le : x.first.distinctVertices.length ≤ (encTinhoferDeficiencyGI x).length :=
      x.first.length_distinctVertices_le.trans (encTinhoferDeficiencyGI_first_length_le x)
    dsimp only [bound, encLoopState]
    set n := x.first.distinctVertices.length
    set L := (encTinhoferDeficiencyGI x).length
    have hmul : n * (4 * n + 1) ≤ L * (4 * L + 1) := Nat.mul_le_mul hn_le (by omega)
    rw [length_encPair]
    simp only [encBool_apply, List.length_singleton]
    omega

/-- Branch bit-budget `ν(x) = m ^ 2 + 1` where `m = min remG.length (2 * min n k)` (`≤ 2 * k`). -/
@[expose]
def searchBranchBits (x : TinhoferDeficiencyGIInstance) : ℕ :=
  let n := x.first.distinctVertices.length
  let k' := min n x.deficiencyBound
  let st := detTinhoferRun x
  let remG := (List.range n).filter fun i => decide (2 ≤ st.1.1.count (st.1.1.getD i 0))
  let m := min remG.length (2 * k')
  m * m + 1

/-- Explicit formula for `searchBranchBits x`. -/
theorem searchBranchBits_eq (x : TinhoferDeficiencyGIInstance) :
    searchBranchBits x =
      let n := x.first.distinctVertices.length
      let k' := min n x.deficiencyBound
      let st := detTinhoferRun x
      let remG := (List.range n).filter fun i => decide (2 ≤ st.1.1.count (st.1.1.getD i 0))
      let m := min remG.length (2 * k')
      m * m + 1 := rfl

/-- Check in polynomial time whether branch counter `r : ℕ` decodes to a valid adjacency-preserving
bijection `Fin n → Fin n` from `x.first` to `x.second`. -/
@[expose]
def checkCandidateBranch (p : TinhoferDeficiencyGIInstance × ℕ) : Bool :=
  let x := p.1
  let r := p.2
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let st := detTinhoferRun x
  let cG := st.1.1
  let cH := st.1.2
  if !st.2 || !decide (n = H.distinctVertices.length) then
    false
  else
    let remG := (List.range n).filter fun i => decide (2 ≤ cG.count (cG.getD i 0))
    let remH := (List.range n).filter fun j => decide (2 ≤ cH.count (cH.getD j 0))
    let m := remG.length
    let bits := r.bits
    let cand : List ℕ := (List.range n).map fun i =>
      if decide (2 ≤ cG.count (cG.getD i 0)) then
        let a := remG.idxOf i
        let b := (List.range m).countP fun c => bits.getD (m * a + c) false
        remH.getD b 0
      else
        ((List.range n).find? fun j => decide (cH.getD j 0 = cG.getD i 0)).getD 0
    Graph.enumeratesBool (List.range n) cand &&
      (List.range n).all fun i =>
        (List.range n).all fun j =>
          H.adjIndex (cand.getD i 0) (cand.getD j 0) == G.adjIndex i j

/-- Explicit characterization of `checkCandidateBranch (x, r)`. -/
theorem checkCandidateBranch_eq (x : TinhoferDeficiencyGIInstance) (r : ℕ) :
    checkCandidateBranch (x, r) =
      let G := x.first
      let H := x.second
      let n := G.distinctVertices.length
      let st := detTinhoferRun x
      let cG := st.1.1
      let cH := st.1.2
      if !st.2 || !decide (n = H.distinctVertices.length) then
        false
      else
        let remG := (List.range n).filter fun i => decide (2 ≤ cG.count (cG.getD i 0))
        let remH := (List.range n).filter fun j => decide (2 ≤ cH.count (cH.getD j 0))
        let m := remG.length
        let bits := r.bits
        let cand : List ℕ := (List.range n).map fun i =>
          if decide (2 ≤ cG.count (cG.getD i 0)) then
            let a := remG.idxOf i
            let b := (List.range m).countP fun c => bits.getD (m * a + c) false
            remH.getD b 0
          else
            ((List.range n).find? fun j => decide (cH.getD j 0 = cG.getD i 0)).getD 0
        Graph.enumeratesBool (List.range n) cand &&
          (List.range n).all fun i =>
            (List.range n).all fun j =>
              H.adjIndex (cand.getD i 0) (cand.getD j 0) == G.adjIndex i j := rfl

/-- `searchBranchBits` is computable in polynomial time (with unary output). -/
theorem computableInPolyTime_searchBranchBits :
    ComputableInPolyTime searchBranchBits encTinhoferDeficiencyGI encUnary := by
  have hn : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance => x.first.distinctVertices.length)
      encTinhoferDeficiencyGI encUnary :=
    (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_tdgi_first)
  have hk' : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance =>
        min x.first.distinctVertices.length x.deficiencyBound)
      encTinhoferDeficiencyGI encUnary :=
    binary_min_unary' hn computableInPolyTime_tdgi_deficiencyBound
  have hcG : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance => (detTinhoferRun x).1.1)
      encTinhoferDeficiencyGI (encList encUnary) :=
    (fst _ _).comp ((fst _ _).comp computableInPolyTime_detTinhoferRun)
  have hremG_len : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance =>
        ((List.range x.first.distinctVertices.length).filter fun i =>
          decide (2 ≤ (detTinhoferRun x).1.1.count ((detTinhoferRun x).1.1.getD i 0))).length)
      encTinhoferDeficiencyGI encUnary := by
    refine (length_list encUnary).comp (filterWithInput (range.comp hn) ?_)
    exact unary_le' (const 2)
      (countWithInput (hcG.comp (fst _ _))
        (listGetDWithInput (hcG.comp (fst _ _)) (snd _ _) 0))
  have hm_val : ComputableInPolyTime
      (fun x : TinhoferDeficiencyGIInstance =>
        min (((List.range x.first.distinctVertices.length).filter fun i =>
          decide (2 ≤ (detTinhoferRun x).1.1.count ((detTinhoferRun x).1.1.getD i 0))).length)
          (2 * min x.first.distinctVertices.length x.deficiencyBound))
      encTinhoferDeficiencyGI encUnary :=
    unary_min.comp (hremG_len.prod (unary_mul' (const 2) hk'))
  exact (unary_add' (unary_mul' hm_val hm_val) (const 1)).of_enc_eq fun _ => rfl

/-- `checkCandidateBranch` is computable in polynomial time. -/
theorem computableInPolyTime_checkCandidateBranch :
    ComputableInPolyTime checkCandidateBranch
      (encPair encTinhoferDeficiencyGI encNat) encBool := by
  let encIn := encPair encTinhoferDeficiencyGI encNat
  have hx : ComputableInPolyTime Prod.fst encIn encTinhoferDeficiencyGI := fst _ _
  have hr : ComputableInPolyTime Prod.snd encIn encNat := snd _ _
  have hbits : ComputableInPolyTime (fun p : TinhoferDeficiencyGIInstance × ℕ => p.2.bits)
      encIn encBits := natBits.comp hr
  have hG : ComputableInPolyTime (fun p : TinhoferDeficiencyGIInstance × ℕ => p.1.first)
      encIn encGraph := computableInPolyTime_tdgi_first.comp hx
  have hH : ComputableInPolyTime (fun p : TinhoferDeficiencyGIInstance × ℕ => p.1.second)
      encIn encGraph := computableInPolyTime_tdgi_second.comp hx
  have hn : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ => p.1.first.distinctVertices.length)
      encIn encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hnH : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ => p.1.second.distinctVertices.length)
      encIn encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hH)
  have hst := computableInPolyTime_detTinhoferRun.comp hx
  have hcG : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ => (detTinhoferRun p.1).1.1)
      encIn (encList encUnary) := (fst _ _).comp ((fst _ _).comp hst)
  have hcH : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ => (detTinhoferRun p.1).1.2)
      encIn (encList encUnary) := (snd _ _).comp ((fst _ _).comp hst)
  have hok : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ => (detTinhoferRun p.1).2)
      encIn encBool := (snd _ _).comp hst
  have hremG : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ =>
        (List.range p.1.first.distinctVertices.length).filter fun i =>
          decide (2 ≤ (detTinhoferRun p.1).1.1.count ((detTinhoferRun p.1).1.1.getD i 0)))
      encIn (encList encUnary) := by
    refine filterWithInput (range.comp hn) ?_
    exact unary_le' (const 2)
      (countWithInput (hcG.comp (fst _ _))
        (listGetDWithInput (hcG.comp (fst _ _)) (snd _ _) 0))
  have hremH : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ =>
        (List.range p.1.first.distinctVertices.length).filter fun j =>
          decide (2 ≤ (detTinhoferRun p.1).1.2.count ((detTinhoferRun p.1).1.2.getD j 0)))
      encIn (encList encUnary) := by
    refine filterWithInput (range.comp hn) ?_
    exact unary_le' (const 2)
      (countWithInput (hcH.comp (fst _ _))
        (listGetDWithInput (hcH.comp (fst _ _)) (snd _ _) 0))
  have hm : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ =>
        ((List.range p.1.first.distinctVertices.length).filter fun i =>
          decide (2 ≤ (detTinhoferRun p.1).1.1.count
            ((detTinhoferRun p.1).1.1.getD i 0))).length)
      encIn encUnary := (length_list encUnary).comp hremG
  have hcand_unary : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ =>
        let n := p.1.first.distinctVertices.length
        let cG := (detTinhoferRun p.1).1.1
        let cH := (detTinhoferRun p.1).1.2
        let remG := (List.range n).filter fun i => decide (2 ≤ cG.count (cG.getD i 0))
        let remH := (List.range n).filter fun j => decide (2 ≤ cH.count (cH.getD j 0))
        let m := remG.length
        (List.range n).map fun i =>
          if decide (2 ≤ cG.count (cG.getD i 0)) then
            let a := remG.idxOf i
            let b := (List.range m).countP fun c => p.2.bits.getD (m * a + c) false
            remH.getD b 0
          else
            ((List.range n).find? fun j => decide (cH.getD j 0 = cG.getD i 0)).getD 0)
      encIn (encList encUnary) := by
    refine mapWithInput (range.comp hn) ?_
    have hcond : ComputableInPolyTime
        (fun q : (TinhoferDeficiencyGIInstance × ℕ) × ℕ =>
          decide (2 ≤ (detTinhoferRun q.1.1).1.1.count
            ((detTinhoferRun q.1.1).1.1.getD q.2 0)))
        (encPair encIn encUnary) encBool :=
      unary_le' (const 2)
        (countWithInput (hcG.comp (fst _ _))
          (listGetDWithInput (hcG.comp (fst _ _)) (snd _ _) 0))
    have hthen : ComputableInPolyTime
        (fun q : (TinhoferDeficiencyGIInstance × ℕ) × ℕ =>
          let n := q.1.1.first.distinctVertices.length
          let cG := (detTinhoferRun q.1.1).1.1
          let cH := (detTinhoferRun q.1.1).1.2
          let remG := (List.range n).filter fun i => decide (2 ≤ cG.count (cG.getD i 0))
          let remH := (List.range n).filter fun j => decide (2 ≤ cH.count (cH.getD j 0))
          let m := remG.length
          let a := remG.idxOf q.2
          let b := (List.range m).countP fun c => q.1.2.bits.getD (m * a + c) false
          remH.getD b 0)
        (encPair encIn encUnary) encUnary := by
      have ha : ComputableInPolyTime
          (fun q : (TinhoferDeficiencyGIInstance × ℕ) × ℕ =>
            ((List.range q.1.1.first.distinctVertices.length).filter fun i =>
              decide (2 ≤ (detTinhoferRun q.1.1).1.1.count
                ((detTinhoferRun q.1.1).1.1.getD i 0))).idxOf q.2)
          (encPair encIn encUnary) encUnary :=
        idxOfWithInput (hremG.comp (fst _ _)) (snd _ _)
      have hb : ComputableInPolyTime
          (fun q : (TinhoferDeficiencyGIInstance × ℕ) × ℕ =>
            let m := ((List.range q.1.1.first.distinctVertices.length).filter fun i =>
              decide (2 ≤ (detTinhoferRun q.1.1).1.1.count
                ((detTinhoferRun q.1.1).1.1.getD i 0))).length
            let a := ((List.range q.1.1.first.distinctVertices.length).filter fun i =>
              decide (2 ≤ (detTinhoferRun q.1.1).1.1.count
                ((detTinhoferRun q.1.1).1.1.getD i 0))).idxOf q.2
            (List.range m).countP fun c => q.1.2.bits.getD (m * a + c) false)
          (encPair encIn encUnary) encUnary := by
        refine countPWithInput (range.comp (hm.comp (fst _ _))) ?_
        have hidx : ComputableInPolyTime
            (fun r : ((TinhoferDeficiencyGIInstance × ℕ) × ℕ) × ℕ =>
              ((List.range r.1.1.1.first.distinctVertices.length).filter fun i =>
                decide (2 ≤ (detTinhoferRun r.1.1.1).1.1.count
                  ((detTinhoferRun r.1.1.1).1.1.getD i 0))).length *
                ((List.range r.1.1.1.first.distinctVertices.length).filter fun i =>
                  decide (2 ≤ (detTinhoferRun r.1.1.1).1.1.count
                    ((detTinhoferRun r.1.1.1).1.1.getD i 0))).idxOf r.1.2 + r.2)
            (encPair (encPair encIn encUnary) encUnary) encUnary := by
          have hm' := hm.comp
            ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary))
          have ha' := ha.comp (fst (encPair encIn encUnary) encUnary)
          exact unary_add' (unary_mul' hm' ha') (snd (encPair encIn encUnary) encUnary)
        exact bitsGetDWithInput
          (hbits.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)))
          hidx false
      exact listGetDWithInput (hremH.comp (fst encIn encUnary)) hb 0
    have helse : ComputableInPolyTime
        (fun q : (TinhoferDeficiencyGIInstance × ℕ) × ℕ =>
          ((List.range q.1.1.first.distinctVertices.length).find? fun j =>
            decide ((detTinhoferRun q.1.1).1.2.getD j 0 =
              (detTinhoferRun q.1.1).1.1.getD q.2 0)).getD 0)
        (encPair encIn encUnary) encUnary := by
      refine optionGetDWithInput (findWithInput (range.comp (hn.comp (fst encIn encUnary))) ?_)
        (const 0)
      exact (listGetDWithInput
          (hcH.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)))
          (snd (encPair encIn encUnary) encUnary) 0).decide_eq'
        (listGetDWithInput
          (hcG.comp ((fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)))
          ((snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)) 0)
    exact hcond.ite hthen helse
  have hcand_nat : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ =>
        let n := p.1.first.distinctVertices.length
        let cG := (detTinhoferRun p.1).1.1
        let cH := (detTinhoferRun p.1).1.2
        let remG := (List.range n).filter fun i => decide (2 ≤ cG.count (cG.getD i 0))
        let remH := (List.range n).filter fun j => decide (2 ≤ cH.count (cH.getD j 0))
        let m := remG.length
        (List.range n).map fun i =>
          if decide (2 ≤ cG.count (cG.getD i 0)) then
            let a := remG.idxOf i
            let b := (List.range m).countP fun c => p.2.bits.getD (m * a + c) false
            remH.getD b 0
          else
            ((List.range n).find? fun j => decide (cH.getD j 0 = cG.getD i 0)).getD 0)
      encIn (encList encNat) :=
    (mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true) hcand_unary).of_enc_eq
      fun _ => congrArg (encList encNat) (List.map_id' _).symm
  have hrange_nat : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ => List.range p.1.first.distinctVertices.length)
      encIn (encList encNat) :=
    (mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true) (range.comp hn)).of_enc_eq
      fun _ => congrArg (encList encNat) (List.map_id' _).symm
  have henum : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ =>
        Graph.enumeratesBool (List.range p.1.first.distinctVertices.length)
          (let n := p.1.first.distinctVertices.length
           let cG := (detTinhoferRun p.1).1.1
           let cH := (detTinhoferRun p.1).1.2
           let remG := (List.range n).filter fun i => decide (2 ≤ cG.count (cG.getD i 0))
           let remH := (List.range n).filter fun j => decide (2 ≤ cH.count (cH.getD j 0))
           let m := remG.length
           (List.range n).map fun i =>
             if decide (2 ≤ cG.count (cG.getD i 0)) then
               let a := remG.idxOf i
               let b := (List.range m).countP fun c => p.2.bits.getD (m * a + c) false
               remH.getD b 0
             else
               ((List.range n).find? fun j => decide (cH.getD j 0 = cG.getD i 0)).getD 0))
      encIn encBool :=
    Graph.computableInPolyTime_enumeratesBool.comp (hrange_nat.prod hcand_nat)
  have hadjCheck : ComputableInPolyTime
      (fun p : TinhoferDeficiencyGIInstance × ℕ =>
        let n := p.1.first.distinctVertices.length
        let cG := (detTinhoferRun p.1).1.1
        let cH := (detTinhoferRun p.1).1.2
        let remG := (List.range n).filter fun i => decide (2 ≤ cG.count (cG.getD i 0))
        let remH := (List.range n).filter fun j => decide (2 ≤ cH.count (cH.getD j 0))
        let m := remG.length
        let cand := (List.range n).map fun i =>
          if decide (2 ≤ cG.count (cG.getD i 0)) then
            let a := remG.idxOf i
            let b := (List.range m).countP fun c => p.2.bits.getD (m * a + c) false
            remH.getD b 0
          else
            ((List.range n).find? fun j => decide (cH.getD j 0 = cG.getD i 0)).getD 0
        (List.range n).all fun i =>
          (List.range n).all fun j =>
            p.1.second.adjIndex (cand.getD i 0) (cand.getD j 0) == p.1.first.adjIndex i j)
      encIn encBool := by
    refine allWithInput (range.comp hn) ?_
    refine allWithInput (range.comp (hn.comp (fst _ _))) ?_
    have hi : ComputableInPolyTime
        (fun q : ((TinhoferDeficiencyGIInstance × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair encIn encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
    have hj : ComputableInPolyTime
        (fun q : ((TinhoferDeficiencyGIInstance × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair encIn encUnary) encUnary) encUnary := snd _ _
    have hci := listGetDWithInput (hcand_unary.comp ((fst _ _).comp (fst _ _))) hi 0
    have hcj := listGetDWithInput (hcand_unary.comp ((fst _ _).comp (fst _ _))) hj 0
    exact (Graph.computableInPolyTime_adjIndex (hH.comp ((fst _ _).comp (fst _ _))) hci hcj).beq
      (Graph.computableInPolyTime_adjIndex (hG.comp ((fst _ _).comp (fst _ _))) hi hj)
  unfold checkCandidateBranch
  exact (bool_or' (bool_not.comp hok) (bool_not.comp (hn.decide_eq' hnH))).ite
    (const false) (bool_and' henum hadjCheck)

end Algorithm

end Papers.arxiv_2605_19702
