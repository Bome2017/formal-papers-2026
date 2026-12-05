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

public import Papers.arxiv_2605_19702.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fintype.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Basic Properties, Algebraic Characterization, and Quotient/IR-Tree Analysis

Formalizes Section 3 (and the corresponding Theorem 1.1 and Theorem 1.2 restatables) of
Bhattacharjee, Panse, and Sarma (`arXiv:2605.19702`) under standard Lean axioms:

1. **Basic hierarchy properties (`Lemma 3.1`, `lemma:obs-k-tin`)**: downward monotonicity,
   equivalence of $n$-Tinhofer, $(n-1)$-Tinhofer, and Tinhofer, universality of $0$-Tinhofer, and
   exact step-count bounds for Tinhofer deficiency.
2. **Algebraic stabilizer characterization (`Theorem 1.1`, `introthmcharacterization`) and
   `Corollary 3.2` (`coroll:1-tin-ref`)**: $G$ is $(k+1)$-Tinhofer iff
   $\mathrm{Orb}(\mathrm{Aut}_S(G)) = P_S(G)$ for every $S \subseteq V(G)$ with $|S| \le k$;
   in particular $1$-Tinhofer coincides with Refinable.
3. **Quotient graphs and IR-trees (`Lemma 3.3`, `lemma:quot-graph`, and `Theorem 1.2`,
   `introthmcharacterizationirtree`)**:
   * proves the valid forward direction $(G, \pi_\gamma) \cong (H, \rho_\mu) \implies
     Q(G, \pi_\gamma) = Q(H, \rho_\mu)$ and the discrete-leaf converse;
   * disproves the literal biconditional of `Lemma 3.3` for every $k \ge 0$ (`not_lemma_quot_graph`)
     using $(\overline{K_k} \sqcup C_6)$ versus $(\overline{K_k} \sqcup (C_3 \sqcup C_3))$;
   * proves that the existential IR-tree quotient condition of `Theorem 1.2` holds universally for
     every finite colored graph (`forall_irtree_quotientGraph_match`), and disproves `Theorem 1.2`
     at $k = 0$ on $C_6 \sqcup (C_3 \sqcup C_3)$ (`not_introthmcharacterizationirtree_zero`; the
     general refutation for all $k \ge 0$ follows in `Separation.lean` once strict hierarchy
     witnesses for every $k$ are constructed).
-/

public section

namespace Papers.arxiv_2605_19702

open PaperLib

universe u v

/-! ### 1. Step Reflection, Block Growth, and `Lemma 3.1` (`lemma:obs-k-tin`) -/

section BasicProperties

variable {V W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Every valid Tinhofer step reflects color-preserving isomorphisms:
$G^{(m+1)} \cong H^{(m+1)} \implies G^{(m)} \cong H^{(m)}$. -/
theorem TinhoferColorStep.nonempty_iso_of_succ {β : Type v}
    {G₀ : SimpleGraph V} [G₀.LocallyFinite] {H₀ : SimpleGraph W} [H₀.LocallyFinite]
    {χ : V → β} {ψ : W → β} {χ' : V → β ⊕ Unit} {ψ' : W → β ⊕ Unit}
    (hstep : TinhoferColorStep G₀ H₀ χ ψ χ' ψ')
    (hiso : Nonempty (PaperLib.SimpleGraph.VertexColoredIso G₀ χ' H₀ ψ')) :
    Nonempty (PaperLib.SimpleGraph.VertexColoredIso G₀ χ H₀ ψ) := by
  obtain ⟨φ⟩ := hiso
  rcases hstep with ⟨_, rfl, rfl⟩ | ⟨u, w, _, href, rfl, rfl⟩
  · exact ⟨⟨φ.toIso, fun x => Sum.inl.inj (φ.color_apply x)⟩⟩
  · have hcol0 : ψ w = χ u := by
      have h0 := SimpleGraph.refinementColoring_eq_of_le (Nat.zero_le _) href
      rwa [SimpleGraph.refinementColoring_zero, SimpleGraph.refinementColoring_zero] at h0
    have hφu : φ u = w := by
      have hc := φ.color_apply u
      rw [PaperLib.SimpleGraph.individualizeVertex_self] at hc
      exact PaperLib.SimpleGraph.individualizeVertex_eq_inr_iff.mp hc
    refine ⟨⟨φ.toIso, fun x => ?_⟩⟩
    by_cases hxu : x = u
    · rw [hxu, φ.coe_toIso, hφu, hcol0]
    · have hφx : φ x ≠ w := fun h => hxu (φ.toEquiv.injective (h.trans hφu.symm))
      have hc := φ.color_apply x
      rwa [PaperLib.SimpleGraph.individualizeVertex_of_ne _ hφx,
        PaperLib.SimpleGraph.individualizeVertex_of_ne _ hxu, Sum.inl.injEq] at hc

/-- Equivalent reachability formulation of `IsKTinhofer`: every valid trace of length `m ≤ k`
starting from `H ≅ G` preserves color-preserving isomorphism. -/
theorem isKTinhofer_iff_forall_reach {α : Type v}
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] (k : ℕ) :
    G.IsKTinhofer k ↔
      ∀ ⦃U : Type u⦄ [Fintype U] [DecidableEq U] (H : VertexColoredGraph U α)
        [H.graph.LocallyFinite],
        Nonempty (ColoredIso G H) →
        ∀ ⦃m : ℕ⦄, m ≤ k →
        ∀ {χ : V → IteratedColor α m} {ψ : U → IteratedColor α m},
          TinhoferColorReach G.graph H.graph G.color H.color m χ ψ →
          Nonempty (PaperLib.SimpleGraph.VertexColoredIso G.graph χ H.graph ψ) := by
  constructor
  · intro hTin U _ _ H _ hGH m hmk χ ψ hreach
    induction hreach with
    | zero => exact hGH
    | @succ m' χ₁ ψ₁ χ₂ ψ₂ hprev hstep ih =>
      exact (hTin H hGH hmk hprev hstep).mpr (ih (Nat.le_of_succ_le hmk))
  · intro hAll U _ _ H _ hGH m hmk χ ψ χ' ψ' hprev hstep
    exact ⟨TinhoferColorStep.nonempty_iso_of_succ hstep,
      fun _ => hAll H hGH hmk (.succ hprev hstep)⟩

/-- Each Tinhofer step either stays discrete or strictly increases the number of stable blocks. -/
theorem TinhoferColorStep.ker_eq_bot_or_blocks_lt {β : Type v}
    {G₀ : SimpleGraph V} [G₀.LocallyFinite] {H₀ : SimpleGraph W} [H₀.LocallyFinite]
    {χ : V → β} {ψ : W → β} {χ' : V → β ⊕ Unit} {ψ' : W → β ⊕ Unit}
    (hstep : TinhoferColorStep G₀ H₀ χ ψ χ' ψ') :
    (Setoid.ker (G₀.stableColoring χ) = ⊥ ∧ Setoid.ker (G₀.stableColoring χ') = ⊥) ∨
      Cslib.SetPartition.blocks (Setoid.ker (G₀.stableColoring χ)) <
        Cslib.SetPartition.blocks (Setoid.ker (G₀.stableColoring χ')) := by
  rcases hstep with ⟨hbot, rfl, _⟩ | ⟨u, _, ⟨u', huu', hcol⟩, _, rfl, _⟩
  · left
    refine ⟨hbot, ?_⟩
    have hker : Setoid.ker (Sum.inl ∘ χ : V → β ⊕ Unit) = Setoid.ker χ := by
      ext x y
      simp [Setoid.ker_def]
    exact (PaperLib.SimpleGraph.ker_stableColoring_congr G₀ hker).trans hbot
  · right
    have hle_init : Setoid.ker (PaperLib.SimpleGraph.individualizeVertex χ u) ≤ Setoid.ker χ :=
      fun x y hxy => (PaperLib.SimpleGraph.ker_individualizeVertex_iff.mp hxy).2
    have hle : Setoid.ker (G₀.stableColoring (PaperLib.SimpleGraph.individualizeVertex χ u)) ≤
        Setoid.ker (G₀.stableColoring χ) :=
      PaperLib.SimpleGraph.ker_stableColoring_mono G₀ hle_init
    have hne : Setoid.ker (G₀.stableColoring (PaperLib.SimpleGraph.individualizeVertex χ u)) ≠
        Setoid.ker (G₀.stableColoring χ) := by
      intro heq
      have hpair : Setoid.ker (G₀.stableColoring χ) u' u := hcol
      rw [← heq] at hpair
      have hinit := G₀.ker_stableColoring_le hpair
      exact huu' ((PaperLib.SimpleGraph.ker_individualizeVertex_iff.mp hinit).1.mpr rfl)
    exact Cslib.SetPartition.blocks_lt_of_lt (lt_of_le_of_ne hle hne)

/-- After `m` valid Tinhofer steps from `(G₀, χ₀)`, either the stable partition is discrete or
its number of blocks is at least `blocks (ker (stableColoring χ₀)) + m`. -/
theorem TinhoferColorReach.ker_eq_bot_or_blocks_ge {α : Type v}
    {G₀ : SimpleGraph V} [G₀.LocallyFinite] {H₀ : SimpleGraph W} [H₀.LocallyFinite]
    {χ₀ : V → α} {ψ₀ : W → α} {m : ℕ}
    {χ : V → IteratedColor α m} {ψ : W → IteratedColor α m}
    (hreach : TinhoferColorReach G₀ H₀ χ₀ ψ₀ m χ ψ) :
    Setoid.ker (G₀.stableColoring χ) = ⊥ ∨
      Cslib.SetPartition.blocks (Setoid.ker (G₀.stableColoring χ₀)) + m ≤
        Cslib.SetPartition.blocks (Setoid.ker (G₀.stableColoring χ)) := by
  induction hreach with
  | zero => exact Or.inr (Nat.add_zero _).le
  | @succ m' χ₁ ψ₁ χ₂ ψ₂ _ hstep ih =>
    rcases TinhoferColorStep.ker_eq_bot_or_blocks_lt hstep with ⟨_, hbot'⟩ | hlt
    · exact Or.inl hbot'
    · rcases ih with hbot | hge
      · exfalso
        rcases hstep with ⟨_, rfl, _⟩ | ⟨u, _, ⟨u', huu', hcol⟩, _, _, _⟩
        · have hker :
              Setoid.ker (Sum.inl ∘ χ₁ : V → IteratedColor α m' ⊕ Unit) = Setoid.ker χ₁ := by
            ext x y
            simp [Setoid.ker_def]
          rw [PaperLib.SimpleGraph.ker_stableColoring_congr G₀ hker] at hlt
          exact lt_irrefl _ hlt
        · have hpair : Setoid.ker (G₀.stableColoring χ₁) u' u := hcol
          rw [hbot] at hpair
          exact huu' hpair
      · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt hge hlt))

/-- Any Tinhofer trace of length `m ≥ |V| - 1` reaches a discrete stable coloring on `G₀`. -/
theorem TinhoferColorReach.ker_eq_bot_of_card_sub_one_le {α : Type v}
    {G₀ : SimpleGraph V} [G₀.LocallyFinite] {H₀ : SimpleGraph W} [H₀.LocallyFinite]
    {χ₀ : V → α} {ψ₀ : W → α} {m : ℕ} (hm : Fintype.card V - 1 ≤ m)
    {χ : V → IteratedColor α m} {ψ : W → IteratedColor α m}
    (hreach : TinhoferColorReach G₀ H₀ χ₀ ψ₀ m χ ψ) :
    Setoid.ker (G₀.stableColoring χ) = ⊥ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact eq_bot_iff.mpr fun x => isEmptyElim x
  · rcases hreach.ker_eq_bot_or_blocks_ge with hbot | hge
    · exact hbot
    · have hb_pos : 0 < Cslib.SetPartition.blocks (Setoid.ker (G₀.stableColoring χ₀)) :=
        Cslib.SetPartition.blocks_pos _
      have hb_le : Cslib.SetPartition.blocks (Setoid.ker (G₀.stableColoring χ)) ≤
        Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using
          Cslib.SetPartition.blocks_le_card (Setoid.ker (G₀.stableColoring χ))
      have hb_eq : Cslib.SetPartition.blocks (⊥ : Setoid V) =
          Cslib.SetPartition.blocks (Setoid.ker (G₀.stableColoring χ)) := by
        rw [Cslib.SetPartition.blocks_bot, Nat.card_eq_fintype_card]
        omega
      exact (Cslib.SetPartition.eq_of_le_of_blocks_eq bot_le hb_eq).symm

/-- Downward monotonicity of the $k$-Tinhofer hierarchy (`Lemma 3.1`, bullets 1 & 3,
`k-tinhofer.tex:331-333`): if `G` is `k`-Tinhofer and `j ≤ k`, then `G` is `j`-Tinhofer. -/
theorem VertexColoredGraph.IsKTinhofer.mono {α : Type v}
    {G : VertexColoredGraph V α} [G.graph.LocallyFinite] {j k : ℕ}
    (hjk : j ≤ k) (h : G.IsKTinhofer k) : G.IsKTinhofer j :=
  fun _ _ _ H _ hGH _ hmj _ _ _ _ hprev hstep =>
    h H hGH (hmj.trans hjk) hprev hstep

/-- `Lemma 3.1` bullet 1 (`lemma:obs-k-tin`, `k-tinhofer.tex:331`): if `G` is $n$-Tinhofer, then
`G` is $k$-Tinhofer for every $1 \le k \le n - 1$ (and indeed every $k \le n$). -/
theorem lemma_obs_k_tin_of_card {α : Type v}
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] {k : ℕ}
    (hk : k ≤ Fintype.card V) (h : G.IsKTinhofer (Fintype.card V)) :
    G.IsKTinhofer k :=
  h.mono hk

/-- `Lemma 3.1` bullet 5 (`lemma:obs-k-tin`, `k-tinhofer.tex:335`): every vertex-colored graph is
$0$-Tinhofer. -/
theorem isKTinhofer_zero {α : Type v} (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    G.IsKTinhofer 0 := by
  intro _ _ _ _ _ _ m hm
  omega

/-- `Lemma 3.1` bullet 3 (`lemma:obs-k-tin`, `k-tinhofer.tex:333`): every $(k+1)$-Tinhofer graph
is $k$-Tinhofer. -/
theorem isKTinhofer_of_succ {α : Type v} (G : VertexColoredGraph V α) [G.graph.LocallyFinite]
    {k : ℕ} (h : G.IsKTinhofer (k + 1)) : G.IsKTinhofer k :=
  h.mono (Nat.le_succ k)

/-- If `G` is $(n - 1)$-Tinhofer, then `G` is Tinhofer (for all step counts $k \in \mathbb{N}$),
since after $n - 1$ steps the stable coloring is already discrete. -/
theorem VertexColoredGraph.IsKTinhofer.isTinhofer_of_card_sub_one {α : Type v}
    {G : VertexColoredGraph V α} [G.graph.LocallyFinite]
    (h : G.IsKTinhofer (Fintype.card V - 1)) : G.IsTinhofer := by
  intro k
  rw [isKTinhofer_iff_forall_reach] at h ⊢
  intro U _ _ H _ hGH m hmk χ ψ hreach
  induction hreach with
  | zero => exact hGH
  | @succ m' χ₁ ψ₁ χ₂ ψ₂ hprev hstep ih =>
    by_cases hm' : m' + 1 ≤ Fintype.card V - 1
    · exact h H hGH hm' (.succ hprev hstep)
    · have hbot : Setoid.ker (G.graph.stableColoring χ₁) = ⊥ :=
        hprev.ker_eq_bot_of_card_sub_one_le (by omega)
      rcases hstep with ⟨_, rfl, rfl⟩ | ⟨u, _, ⟨u', huu', hcol⟩, _, _, _⟩
      · obtain ⟨φ⟩ := ih (Nat.le_of_succ_le hmk)
        exact ⟨⟨φ.toIso, fun x => congrArg Sum.inl (φ.color_apply x)⟩⟩
      · exfalso
        have hpair : Setoid.ker (G.graph.stableColoring χ₁) u' u := hcol
        rw [hbot] at hpair
        exact huu' hpair

/-- `Lemma 3.1` bullet 2 (`lemma:obs-k-tin`, `k-tinhofer.tex:332`): an $n$-vertex graph is
$n$-Tinhofer if and only if it is Tinhofer. -/
theorem isKTinhofer_card_iff_isTinhofer {α : Type v}
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    G.IsKTinhofer (Fintype.card V) ↔ G.IsTinhofer :=
  ⟨fun h => (h.mono (Nat.sub_le _ 1)).isTinhofer_of_card_sub_one, fun h => h (Fintype.card V)⟩

/-- `Lemma 3.1` bullet 4 (`lemma:obs-k-tin`, `k-tinhofer.tex:334`): an $n$-vertex graph is
$(n - 1)$-Tinhofer if and only if it is $n$-Tinhofer. -/
theorem isKTinhofer_card_sub_one_iff_card {α : Type v}
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    G.IsKTinhofer (Fintype.card V - 1) ↔ G.IsKTinhofer (Fintype.card V) :=
  ⟨fun h => h.isTinhofer_of_card_sub_one (Fintype.card V),
    fun h => h.mono (Nat.sub_le _ 1)⟩

/-- Tinhofer deficiency never exceeds $|V(G)|$. -/
theorem tinhoferDeficiency_le_card {α : Type v}
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    G.tinhoferDeficiency ≤ Fintype.card V := by
  classical
  rw [VertexColoredGraph.tinhoferDeficiency_eq_sup]
  refine Finset.sup_le fun ℓ hℓ => ?_
  have hmem := (Finset.mem_filter.mp hℓ).1
  rw [Finset.mem_range] at hmem
  dsimp only [id_eq]
  omega

/-- Tinhofer deficiency equals `0` if and only if `G` is $n$-Tinhofer. -/
theorem tinhoferDeficiency_eq_zero_iff {α : Type v}
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    G.tinhoferDeficiency = 0 ↔ G.IsKTinhofer (Fintype.card V) := by
  classical
  rw [VertexColoredGraph.tinhoferDeficiency_eq_sup]
  constructor
  · intro h0
    by_contra hnot
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hcard | hcard
    · exact hnot (hcard ▸ isKTinhofer_zero G)
    · have hnot1 : ¬ G.IsKTinhofer (Fintype.card V - 1) :=
        fun h1 => hnot ((isKTinhofer_card_sub_one_iff_card G).mp h1)
      have hmem : 1 ∈ (Finset.range (Fintype.card V + 1)).filter
          (fun ℓ => ¬ G.IsKTinhofer (Fintype.card V - ℓ)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot1⟩
      have hle : 1 ≤ ((Finset.range (Fintype.card V + 1)).filter
          (fun ℓ => ¬ G.IsKTinhofer (Fintype.card V - ℓ))).sup id :=
        Finset.le_sup (f := id) hmem
      omega
  · intro hTin
    have hAll : ∀ k, G.IsKTinhofer k := (isKTinhofer_card_iff_isTinhofer G).mp hTin
    have hemp : (Finset.range (Fintype.card V + 1)).filter
        (fun ℓ => ¬ G.IsKTinhofer (Fintype.card V - ℓ)) = ∅ := by
      ext ℓ
      simp [hAll]
    simp [hemp]

/-- Every finite colored graph `G` with Tinhofer deficiency `d` is guaranteed to be
`(|V| - (d + 1))`-Tinhofer (`k-tinhofer.tex`, Section 6). -/
theorem isKTinhofer_card_sub_succ_tinhoferDeficiency {α : Type v}
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    G.IsKTinhofer (Fintype.card V - (G.tinhoferDeficiency + 1)) := by
  classical
  by_cases hle : G.tinhoferDeficiency + 1 ≤ Fintype.card V
  · by_contra hnot
    have hmem : G.tinhoferDeficiency + 1 ∈ (Finset.range (Fintype.card V + 1)).filter
        (fun ℓ => ¬ G.IsKTinhofer (Fintype.card V - ℓ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
    have hsup : G.tinhoferDeficiency + 1 ≤ G.tinhoferDeficiency := by
      conv_rhs => rw [VertexColoredGraph.tinhoferDeficiency_eq_sup]
      exact Finset.le_sup (f := id) hmem
    omega
  · have hsub : Fintype.card V - (G.tinhoferDeficiency + 1) = 0 := by omega
    rw [hsub]
    exact isKTinhofer_zero G

end BasicProperties

/-! ### 2. Algebraic Characterization (`Theorem 1.1` and `Corollary 3.2`) -/

section AlgebraicCharacterization

variable {V : Type u} [Fintype V] [DecidableEq V] {α : Type v}

/-- For every subset `S : Finset V`, $\mathrm{Orb}(\mathrm{Aut}_S(G))$ refines $P_S(G)$. -/
theorem stabilizerOrbitSetoid_le_stablePartitionAfter
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] (S : Finset V) :
    G.stabilizerOrbitSetoid S ≤ G.stablePartitionAfter S := by
  rw [VertexColoredGraph.stabilizerOrbitSetoid_eq_orbitSetoid,
    VertexColoredGraph.stablePartitionAfter_eq_ker_stableColoring,
    PaperLib.SimpleGraph.orbitSetoid_pointwiseStabilizer_eq]
  exact PaperLib.SimpleGraph.orbitSetoid_le_ker_stableColoring ⊤

private lemma reach_exists_finset_le {W : Type u} [Fintype W] [DecidableEq W]
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite]
    (H : VertexColoredGraph W α) [H.graph.LocallyFinite]
    {m : ℕ} {χ : V → IteratedColor α m} {ψ : W → IteratedColor α m}
    (hreach : TinhoferColorReach G.graph H.graph G.color H.color m χ ψ) :
    ∃ S : Finset V, S.card ≤ m ∧
      Setoid.ker χ =
        Setoid.ker (PaperLib.SimpleGraph.individualizeSet G.color (S : Set V)) := by
  induction hreach with
  | zero =>
    refine ⟨∅, le_rfl, Setoid.ext fun x y => ?_⟩
    rw [PaperLib.SimpleGraph.ker_individualizeSet_iff]
    simp [Setoid.ker_def]
  | @succ m' χ₁ ψ₁ χ₂ ψ₂ _ hstep ih =>
    obtain ⟨S, hScard, hker⟩ := ih
    rcases hstep with ⟨_, rfl, _⟩ | ⟨u, _, _, _, rfl, _⟩
    · refine ⟨S, hScard.trans (Nat.le_succ _), Setoid.ext fun x y => ?_⟩
      exact Sum.inl.inj_iff.trans (Setoid.ext_iff.mp hker x y)
    · refine ⟨insert u S, (Finset.card_insert_le u S).trans (Nat.add_le_add_right hScard 1),
        Setoid.ext fun x y => ?_⟩
      rw [PaperLib.SimpleGraph.ker_individualizeVertex_iff,
        PaperLib.SimpleGraph.ker_individualizeSet_iff]
      have hxy := (Setoid.ext_iff.mp hker x y).trans PaperLib.SimpleGraph.ker_individualizeSet_iff
      simp only [Finset.coe_insert, Set.mem_insert_iff]
      constructor
      · rintro ⟨huxy, hχ₁⟩
        obtain ⟨h1, h2, hcol⟩ := hxy.mp hχ₁
        refine ⟨?_, ?_, hcol⟩
        · rintro (rfl | hxS)
          · exact (huxy.mp rfl).symm
          · exact h1 hxS
        · rintro (rfl | hyS)
          · exact huxy.mpr rfl
          · exact h2 hyS
      · rintro ⟨h1, h2, hcol⟩
        refine ⟨⟨fun hxu => (h1 (Or.inl hxu)).symm.trans hxu,
          fun hyu => (h2 (Or.inl hyu)).trans hyu⟩,
          hxy.mpr ⟨fun hxS => h1 (Or.inr hxS), fun hyS => h2 (Or.inr hyS), hcol⟩⟩

private lemma greedy_singleton_trace (G : VertexColoredGraph V α) [G.graph.LocallyFinite]
    (S : Finset V) :
    ∃ (m : ℕ) (χ : V → IteratedColor α m) (S' : Finset V),
      S' ⊆ S ∧ m = S'.card ∧
      TinhoferColorReach G.graph G.graph G.color G.color m χ χ ∧
      Setoid.ker χ =
        Setoid.ker (PaperLib.SimpleGraph.individualizeSet G.color (S' : Set V)) ∧
      ∀ s ∈ S, ∀ x : V, G.stablePartitionAfter S' s x → s = x := by
  classical
  suffices ∀ r : ℕ, ∀ (m : ℕ) (χ : V → IteratedColor α m) (S' : Finset V),
      S' ⊆ S → (S \ S').card = r → m = S'.card →
      TinhoferColorReach G.graph G.graph G.color G.color m χ χ →
      Setoid.ker χ =
        Setoid.ker (PaperLib.SimpleGraph.individualizeSet G.color (S' : Set V)) →
      ∃ (m₂ : ℕ) (χ₂ : V → IteratedColor α m₂) (S₂ : Finset V),
        S₂ ⊆ S ∧ m₂ = S₂.card ∧
        TinhoferColorReach G.graph G.graph G.color G.color m₂ χ₂ χ₂ ∧
        Setoid.ker χ₂ =
          Setoid.ker (PaperLib.SimpleGraph.individualizeSet G.color (S₂ : Set V)) ∧
        ∀ s ∈ S, ∀ x : V, G.stablePartitionAfter S₂ s x → s = x by
    refine this (S \ ∅).card 0 G.color ∅ (Finset.empty_subset S) rfl rfl .zero
      (Setoid.ext fun x y => ?_)
    rw [PaperLib.SimpleGraph.ker_individualizeSet_iff]
    simp [Setoid.ker_def]
  intro r
  induction r with
  | zero =>
    intro m χ S' hsub hdiff hm hreach hker
    have hSS' : S = S' := by
      have hemp : S \ S' = ∅ := Finset.card_eq_zero.mp hdiff
      exact le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hsub
    subst hSS'
    refine ⟨m, χ, S, Finset.Subset.rfl, hm, hreach, hker, fun s hs x hsx => ?_⟩
    exact PaperLib.SimpleGraph.eq_of_ker_individualizeSet_of_mem hs
      (G.graph.ker_stableColoring_le hsx)
  | succ r ih =>
    intro m χ S' hsub hdiff hm hreach hker
    by_cases hdone : ∀ s ∈ S, ∀ x : V, G.stablePartitionAfter S' s x → s = x
    · exact ⟨m, χ, S', hsub, hm, hreach, hker, hdone⟩
    · push Not at hdone
      obtain ⟨s, hsS, x, hsx, hne⟩ := hdone
      have hs_notMem : s ∉ S' := fun hsS' =>
        hne (PaperLib.SimpleGraph.eq_of_ker_individualizeSet_of_mem hsS'
          (G.graph.ker_stableColoring_le hsx))
      have hker_stab : Setoid.ker (G.graph.stableColoring χ) = G.stablePartitionAfter S' :=
        PaperLib.SimpleGraph.ker_stableColoring_congr G.graph hker
      have hcol_xs : G.graph.stableColoring χ x = G.graph.stableColoring χ s := by
        have hpair : G.stablePartitionAfter S' x s := (G.stablePartitionAfter S').symm hsx
        rwa [← hker_stab] at hpair
      have hstep : TinhoferColorStep G.graph G.graph χ χ
          (PaperLib.SimpleGraph.individualizeVertex χ s)
          (PaperLib.SimpleGraph.individualizeVertex χ s) :=
        Or.inr ⟨s, s, ⟨x, Ne.symm hne, hcol_xs⟩, rfl, rfl, rfl⟩
      let S'' : Finset V := insert s S'
      have hsub'' : S'' ⊆ S := Finset.insert_subset hsS hsub
      have hdiff'' : (S \ S'').card = r := by
        have hmem_diff : s ∈ S \ S' := Finset.mem_sdiff.mpr ⟨hsS, hs_notMem⟩
        have heq_erase : S \ S'' = (S \ S').erase s := by
          ext z
          simp [S'', Finset.mem_sdiff, Finset.mem_erase, and_left_comm]
        rw [heq_erase, Finset.card_erase_of_mem hmem_diff, hdiff]
        rfl
      have hker'' : Setoid.ker (PaperLib.SimpleGraph.individualizeVertex χ s) =
          Setoid.ker (PaperLib.SimpleGraph.individualizeSet G.color (S'' : Set V)) := by
        refine Setoid.ext fun a b => ?_
        rw [PaperLib.SimpleGraph.ker_individualizeVertex_iff,
          PaperLib.SimpleGraph.ker_individualizeSet_iff]
        have hab := (Setoid.ext_iff.mp hker a b).trans PaperLib.SimpleGraph.ker_individualizeSet_iff
        simp only [S'', Finset.coe_insert, Set.mem_insert_iff]
        constructor
        · rintro ⟨hsab, hχ⟩
          obtain ⟨h1, h2, hcol⟩ := hab.mp hχ
          refine ⟨?_, ?_, hcol⟩
          · rintro (rfl | ha)
            · exact (hsab.mp rfl).symm
            · exact h1 ha
          · rintro (rfl | hb)
            · exact hsab.mpr rfl
            · exact h2 hb
        · rintro ⟨h1, h2, hcol⟩
          exact ⟨⟨fun has => (h1 (Or.inl has)).symm.trans has,
            fun hbs => (h2 (Or.inl hbs)).trans hbs⟩,
            hab.mpr ⟨fun ha => h1 (Or.inr ha), fun hb => h2 (Or.inr hb), hcol⟩⟩
      exact ih (m + 1) _ S'' hsub'' hdiff''
        (by rw [hm, Finset.card_insert_of_notMem hs_notMem]) (.succ hreach hstep) hker''

/-- **`Theorem 1.1` (`introthmcharacterization`, `k-tinhofer.tex:141-144, 351-356`)**:
A finite vertex-colored graph `G` is $(k + 1)$-Tinhofer if and only if for every subset
`S : Finset V` with `S.card ≤ k`, the stabilizer orbit partition $\mathrm{Orb}(\mathrm{Aut}_S(G))$
coincides with the individualized stable partition $P_S(G)$. -/
theorem introthmcharacterization (G : VertexColoredGraph V α) [G.graph.LocallyFinite] (k : ℕ) :
    G.IsKTinhofer (k + 1) ↔
      ∀ S : Finset V, S.card ≤ k →
        G.stabilizerOrbitSetoid S = G.stablePartitionAfter S := by
  constructor
  · intro hTin S hScard
    refine le_antisymm (stabilizerOrbitSetoid_le_stablePartitionAfter G S) fun u v huv => ?_
    by_cases huv_eq : u = v
    · subst huv_eq
      exact (G.stabilizerOrbitSetoid S).refl u
    obtain ⟨m, χ, S', hS'sub, hm_eq, hreach, hkerχ, hsing⟩ := greedy_singleton_trace G S
    have hPS : G.stablePartitionAfter S' = G.stablePartitionAfter S := by
      have hle1 : G.stablePartitionAfter S ≤ G.stablePartitionAfter S' := by
        have hinit : Setoid.ker (PaperLib.SimpleGraph.individualizeSet G.color (S : Set V)) ≤
            Setoid.ker (PaperLib.SimpleGraph.individualizeSet G.color (S' : Set V)) := by
          intro x y hxy
          obtain ⟨h1, h2, hcol⟩ := PaperLib.SimpleGraph.ker_individualizeSet_iff.mp hxy
          exact PaperLib.SimpleGraph.ker_individualizeSet_iff.mpr
            ⟨fun hx => h1 (hS'sub hx), fun hy => h2 (hS'sub hy), hcol⟩
        exact PaperLib.SimpleGraph.ker_stableColoring_mono G.graph hinit
      refine le_antisymm ?_ hle1
      refine G.graph.isGreatest_ker_stableColoring.2
        ⟨?_, G.graph.isEquitablePartition_ker_iff.mpr G.graph.isEquitable_stableColoring⟩
      intro x y hxy
      have hcol : G.color x = G.color y :=
        (PaperLib.SimpleGraph.ker_individualizeSet_iff.mp
          (G.graph.ker_stableColoring_le hxy)).2.2
      exact PaperLib.SimpleGraph.ker_individualizeSet_iff.mpr
        ⟨fun hxS => hsing x hxS y hxy,
          fun hyS => (hsing y hyS x ((G.stablePartitionAfter S').symm hxy)).symm, hcol⟩
    have hker_stab : Setoid.ker (G.graph.stableColoring χ) = G.stablePartitionAfter S' :=
      PaperLib.SimpleGraph.ker_stableColoring_congr G.graph hkerχ
    have huv' : G.graph.stableColoring χ v = G.graph.stableColoring χ u := by
      have hp : G.stablePartitionAfter S' v u := (hPS.symm ▸ (G.stablePartitionAfter S).symm huv)
      rwa [← hker_stab] at hp
    have href_uv : G.graph.refinementColoring χ (Fintype.card V + Fintype.card V) v =
        G.graph.refinementColoring χ (Fintype.card V + Fintype.card V) u := by
      have hst := G.graph.ker_stableColoring (χ₀ := χ)
        (m := Fintype.card V + Fintype.card V) (by omega)
      exact Setoid.ext_iff.mp hst v u |>.mpr huv'
    have hstep : TinhoferColorStep G.graph G.graph χ χ
        (PaperLib.SimpleGraph.individualizeVertex χ u)
        (PaperLib.SimpleGraph.individualizeVertex χ v) :=
      Or.inr ⟨u, v, ⟨v, Ne.symm huv_eq, huv'⟩, href_uv, rfl, rfl⟩
    have hm_le : m + 1 ≤ k + 1 := by
      have hcard_le : S'.card ≤ S.card := Finset.card_le_card hS'sub
      omega
    obtain ⟨φ⟩ := (isKTinhofer_iff_forall_reach G (k + 1)).mp hTin G
      ⟨PaperLib.SimpleGraph.VertexColoredIso.refl G.graph G.color⟩ hm_le (.succ hreach hstep)
    have hφu : φ u = v := by
      have hc := φ.color_apply u
      rw [PaperLib.SimpleGraph.individualizeVertex_self] at hc
      exact PaperLib.SimpleGraph.individualizeVertex_eq_inr_iff.mp hc
    have hφχ : ∀ x : V, χ (φ x) = χ x := by
      intro x
      by_cases hxu : x = u
      · rw [hxu, hφu]
        exact G.graph.ker_stableColoring_le huv'
      · have hφx : φ x ≠ v := fun h => hxu (φ.toEquiv.injective (h.trans hφu.symm))
        have hc := φ.color_apply x
        rwa [PaperLib.SimpleGraph.individualizeVertex_of_ne _ hφx,
          PaperLib.SimpleGraph.individualizeVertex_of_ne _ hxu, Sum.inl.injEq] at hc
    have hφS' : ∀ x : V,
        PaperLib.SimpleGraph.individualizeSet G.color (S' : Set V) (φ x) =
          PaperLib.SimpleGraph.individualizeSet G.color (S' : Set V) x :=
      fun x => (Setoid.ext_iff.mp hkerχ (φ x) x).mp (hφχ x)
    obtain ⟨hcolG, hfixS'⟩ :=
      (PaperLib.SimpleGraph.preserves_individualizeSet_iff φ.toIso).mp hφS'
    let aut : ColoredAut G := ⟨φ.toIso, hcolG⟩
    have haut_S' : aut ∈ G.stabilizerSubgroup S' := hfixS'
    have haut_S : aut ∈ G.stabilizerSubgroup S := by
      intro s hsS
      have horb : G.stabilizerOrbitSetoid S' s (aut s) := ⟨aut, haut_S', rfl⟩
      exact (hsing s hsS (aut s) (stabilizerOrbitSetoid_le_stablePartitionAfter G S' horb)).symm
    exact ⟨aut, haut_S, hφu⟩
  · intro hEq
    rw [isKTinhofer_iff_forall_reach]
    intro W _ _ H _ hGH m hmk χ ψ hreach
    induction hreach with
    | zero => exact hGH
    | @succ m' χ₁ ψ₁ χ₂ ψ₂ hprev hstep ih =>
      obtain ⟨θ⟩ := ih (Nat.le_of_succ_le hmk)
      rcases hstep with ⟨_, rfl, rfl⟩ | ⟨u, w, _, href, rfl, rfl⟩
      · exact ⟨⟨θ.toIso, fun x => congrArg Sum.inl (θ.color_apply x)⟩⟩
      · obtain ⟨S, hScard, hkerχ₁⟩ := reach_exists_finset_le G H hprev
        have hS_le : S.card ≤ k := by omega
        let v : V := θ.symm w
        have hθv : θ v = w := θ.apply_symm_apply w
        have href_v : G.graph.refinementColoring χ₁ (Fintype.card V + Fintype.card W) v =
            G.graph.refinementColoring χ₁ (Fintype.card V + Fintype.card W) u := by
          rw [← θ.refinementColoring_apply (Fintype.card V + Fintype.card W) v, hθv, href]
        have hstab_uv : G.graph.stableColoring χ₁ u = G.graph.stableColoring χ₁ v := by
          rw [SimpleGraph.stableColoring_eq]
          exact (SimpleGraph.refinementColoring_eq_of_le (Nat.le_add_right _ _) href_v).symm
        have hPS_uv : G.stablePartitionAfter S u v := by
          rw [VertexColoredGraph.stablePartitionAfter_eq_ker_stableColoring,
            ← PaperLib.SimpleGraph.ker_stableColoring_congr G.graph hkerχ₁]
          exact hstab_uv
        obtain ⟨β, hβS, hβu⟩ : G.stabilizerOrbitSetoid S u v := (hEq S hS_le).symm ▸ hPS_uv
        have hβ_ind : ∀ x : V,
            PaperLib.SimpleGraph.individualizeSet G.color (S : Set V) (β x) =
              PaperLib.SimpleGraph.individualizeSet G.color (S : Set V) x :=
          (PaperLib.SimpleGraph.preserves_individualizeSet_iff β.toIso).mpr ⟨β.map_color, hβS⟩
        have hβ_χ₁ : ∀ x : V, χ₁ (β x) = χ₁ x :=
          fun x => (Setoid.ext_iff.mp hkerχ₁ (β x) x).mpr (hβ_ind x)
        let φ' : G.graph ≃g H.graph := β.toIso.trans θ.toIso
        have hφ'u : φ' u = w := by
          change θ (β u) = w
          rw [hβu, hθv]
        refine ⟨⟨φ', fun x => ?_⟩⟩
        by_cases hxu : x = u
        · rw [hxu, hφ'u, PaperLib.SimpleGraph.individualizeVertex_self,
            PaperLib.SimpleGraph.individualizeVertex_self]
        · have hφ'x : φ' x ≠ w := fun h => hxu (φ'.injective (h.trans hφ'u.symm))
          rw [PaperLib.SimpleGraph.individualizeVertex_of_ne _ hφ'x,
            PaperLib.SimpleGraph.individualizeVertex_of_ne _ hxu]
          refine congrArg Sum.inl ?_
          change ψ₁ (θ (β x)) = χ₁ x
          rw [θ.color_apply (β x), hβ_χ₁ x]

/-- **`Corollary 3.2` (`coroll:1-tin-ref`, `k-tinhofer.tex:359-362`)**:
A finite vertex-colored graph is $1$-Tinhofer if and only if it is refinable. -/
theorem coroll_one_tinhofer_iff_isRefinable
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite] :
    G.IsKTinhofer 1 ↔ G.IsRefinable := by
  rw [introthmcharacterization G 0]
  have h0 : ∀ S : Finset V, S.card ≤ 0 ↔ S = ∅ := fun S =>
    ⟨fun h => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h), fun h => h ▸ le_rfl⟩
  simp only [h0, forall_eq, VertexColoredGraph.stabilizerOrbitSetoid_empty]
  have hstab : G.stablePartitionAfter ∅ = G.stablePartition := by
    refine PaperLib.SimpleGraph.ker_stableColoring_congr G.graph (Setoid.ext fun x y => ?_)
    rw [PaperLib.SimpleGraph.ker_individualizeSet_iff]
    simp [Setoid.ker_def]
  rw [hstab]
  rfl

end AlgebraicCharacterization

/-! ### 3. Quotient Graphs (`Lemma 3.3`) and IR-Trees (`Theorem 1.2`) -/

section QuotientAndIRTree

variable {V W : Type u} [Fintype V] [Fintype W] {β : Type v}

private lemma packedStableColor_congr_iso {G : VertexColoredGraph V β} [G.graph.LocallyFinite]
    {H : VertexColoredGraph W β} [H.graph.LocallyFinite] (φ : ColoredIso G H) (v : V) :
    packedStableColor H.graph H.color (φ v) = packedStableColor G.graph G.color v := by
  simp only [packedStableColor_eq_mk, SimpleGraph.stableColoring_eq]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have aux : ∀ {r₁ r₂ : ℕ}, r₁ = r₂ →
      (⟨r₂, H.graph.refinementColoring H.color r₂ (φ v)⟩ : PackedRefinementColor β) =
        ⟨r₁, G.graph.refinementColoring G.color r₁ v⟩ := by
    rintro r₁ _ rfl
    simp [φ.refinementColoring_apply]
  exact aux hcard

/-- Valid forward direction of `Lemma 3.3` (`lemma:quot-graph`, `k-tinhofer.tex:366-369`):
color-preservingly isomorphic graphs have identical quotient graphs $Q(G, \pi) = Q(H, \rho)$. -/
theorem quotientGraph_eq_of_coloredIso {G : VertexColoredGraph V β} [G.graph.LocallyFinite]
    {H : VertexColoredGraph W β} [H.graph.LocallyFinite]
    (hiso : Nonempty (ColoredIso G H)) :
    quotientGraph G = quotientGraph H := by
  classical
  obtain ⟨φ⟩ := hiso
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  ext c₁ c₂
  · simp only [quotientGraph_cellSize]
    refine Finset.card_bij (fun v _ => φ v)
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (packedStableColor_congr_iso φ v).trans (Finset.mem_filter.mp hv).2⟩)
      (fun u _ v _ huv => φ.toEquiv.injective huv)
      (fun w hw => ⟨φ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hp := packedStableColor_congr_iso φ (φ.symm w)
        rw [φ.apply_symm_apply] at hp
        exact hp.symm.trans (Finset.mem_filter.mp hw).2⟩,
        φ.apply_symm_apply w⟩)
  · by_cases hexG : ∃ v : V, packedStableColor G.graph G.color v = c₁
    · have hexH : ∃ w : W, packedStableColor H.graph H.color w = c₁ := by
        obtain ⟨v, hv⟩ := hexG
        exact ⟨φ v, (packedStableColor_congr_iso φ v).trans hv⟩
      rw [quotientGraph_edgeCount_of_exists G c₂ hexG,
        quotientGraph_edgeCount_of_exists H c₂ hexH]
      set v₀ := Classical.choose hexG
      set w₀ := Classical.choose hexH
      have hv₀ : packedStableColor G.graph G.color v₀ = c₁ := Classical.choose_spec hexG
      have hw₀ : packedStableColor H.graph H.color w₀ = c₁ := Classical.choose_spec hexH
      by_cases hc₂ : c₂.1 = Fintype.card V
      · obtain ⟨r₂, col₂⟩ := c₂
        dsimp only at hc₂
        subst hc₂
        have hw₀_φ : H.graph.stableColoring H.color w₀ =
            H.graph.stableColoring H.color (φ v₀) := by
          have hp := hw₀.trans (hv₀.symm.trans (packedStableColor_congr_iso φ v₀).symm)
          exact eq_of_heq (Sigma.ext_iff.mp hp).2
        have heq_w : ((H.graph.neighborFinset w₀).filter
            (fun u : W => packedStableColor H.graph H.color u = ⟨Fintype.card V, col₂⟩)).card =
            ((H.graph.neighborFinset (φ v₀)).filter
              (fun u : W =>
                packedStableColor H.graph H.color u = ⟨Fintype.card V, col₂⟩)).card := by
          have aux : ∀ {rW : ℕ} (hr : Fintype.card V = rW)
              (ψ_s : W → SimpleGraph.RefinementColor β rW)
              (heq_s : H.graph.IsEquitable ψ_s) (hw_eq : ψ_s w₀ = ψ_s (φ v₀)),
              ((H.graph.neighborFinset w₀).filter
                (fun u : W => (⟨rW, ψ_s u⟩ : PackedRefinementColor β) =
                  ⟨Fintype.card V, col₂⟩)).card =
              ((H.graph.neighborFinset (φ v₀)).filter
                (fun u : W => (⟨rW, ψ_s u⟩ : PackedRefinementColor β) =
                  ⟨Fintype.card V, col₂⟩)).card := by
            rintro _ rfl ψ_s heq_s hw_eq
            simpa only [Sigma.mk.injEq, true_and, heq_eq_eq] using
              (H.graph.isEquitable_iff_card_filter.mp heq_s) hw_eq col₂
          exact aux hcard (H.graph.stableColoring H.color) H.graph.isEquitable_stableColoring hw₀_φ
        rw [heq_w]
        refine Finset.card_bij (fun u _ => φ u)
          (fun u hu => by
            obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hu
            refine Finset.mem_filter.mpr ⟨?_, (packedStableColor_congr_iso φ u).trans hcol⟩
            exact (H.graph.mem_neighborFinset _ _).mpr
              (φ.adj_apply_iff.mpr ((G.graph.mem_neighborFinset _ _).mp hadj)))
          (fun u₁ _ u₂ _ h => φ.toEquiv.injective h)
          (fun z hz => by
            obtain ⟨hadj, hcol⟩ := Finset.mem_filter.mp hz
            refine ⟨φ.symm z, Finset.mem_filter.mpr ⟨?_, ?_⟩, φ.apply_symm_apply z⟩
            · have hadj' : H.graph.Adj (φ v₀) (φ (φ.symm z)) := by
                simpa only [φ.apply_symm_apply] using (H.graph.mem_neighborFinset _ _).mp hadj
              exact (G.graph.mem_neighborFinset _ _).mpr (φ.adj_apply_iff.mp hadj')
            · have hp := packedStableColor_congr_iso φ (φ.symm z)
              rw [φ.apply_symm_apply] at hp
              exact hp.symm.trans hcol)
      · have hempG : (G.graph.neighborFinset v₀).filter
            (fun u : V => packedStableColor G.graph G.color u = c₂) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h
          exact hc₂ (congrArg Sigma.fst h).symm
        have hempH : (H.graph.neighborFinset w₀).filter
            (fun u : W => packedStableColor H.graph H.color u = c₂) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h
          exact hc₂ ((congrArg Sigma.fst h).symm.trans hcard.symm)
        simp [hempG, hempH]
    · have hexH : ¬ ∃ w : W, packedStableColor H.graph H.color w = c₁ := by
        rintro ⟨w, hw⟩
        have hp := packedStableColor_congr_iso φ (φ.symm w)
        rw [φ.apply_symm_apply] at hp
        exact hexG ⟨φ.symm w, hp.symm.trans hw⟩
      rw [quotientGraph_edgeCount_of_not_exists G c₂ hexG,
        quotientGraph_edgeCount_of_not_exists H c₂ hexH]

/-- Valid discrete-leaf converse of `Lemma 3.3`: when `G` is discrete, quotient-graph equality
implies color-preserving isomorphism. -/
theorem nonempty_coloredIso_of_quotientGraph_eq_of_isDiscrete
    {G : VertexColoredGraph V β} [G.graph.LocallyFinite]
    {H : VertexColoredGraph W β} [H.graph.LocallyFinite]
    (hdisc : G.IsDiscrete) (hq : quotientGraph G = quotientGraph H) :
    Nonempty (ColoredIso G H) := by
  classical
  have hcard : Fintype.card V = Fintype.card W := by
    rcases isEmpty_or_nonempty V with hV | hV
    · by_contra hne
      have hCardV : Fintype.card V = 0 := Fintype.card_eq_zero
      have hpos : 0 < Fintype.card W :=
        Nat.pos_of_ne_zero fun hW => hne (hCardV.trans hW.symm)
      obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hpos
      have hcH : 0 < (quotientGraph H).cellSize (packedStableColor H.graph H.color w₀) := by
        simp only [quotientGraph_cellSize, Finset.card_pos]
        exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, rfl⟩⟩
      have hcG : (quotientGraph G).cellSize (packedStableColor H.graph H.color w₀) = 0 := by
        simp [quotientGraph_cellSize, Finset.eq_empty_of_isEmpty]
      rw [← hq, hcG] at hcH
      omega
    · obtain ⟨v₀⟩ := hV
      have hcG : 0 < (quotientGraph G).cellSize (packedStableColor G.graph G.color v₀) := by
        simp only [quotientGraph_cellSize, Finset.card_pos]
        exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, rfl⟩⟩
      rw [hq] at hcG
      simp only [quotientGraph_cellSize, Finset.card_pos] at hcG
      obtain ⟨w₀, hw₀⟩ := hcG
      have hfst := congrArg Sigma.fst (Finset.mem_filter.mp hw₀).2
      simpa only [packedStableColor_eq_mk] using hfst.symm
  have hhist : G.graph.colorHistogram G.color (Fintype.card V) =
      H.graph.colorHistogram H.color (Fintype.card V) := by
    have aux : ∀ {rW : ℕ} (hr : Fintype.card V = rW)
        (hcell : ∀ c : PackedRefinementColor β,
          (Finset.univ.filter (fun v : V =>
            (⟨Fintype.card V, G.graph.refinementColoring G.color (Fintype.card V) v⟩ :
              PackedRefinementColor β) = c)).card =
          (Finset.univ.filter (fun w : W =>
            (⟨rW, H.graph.refinementColoring H.color rW w⟩ :
              PackedRefinementColor β) = c)).card),
        G.graph.colorHistogram G.color (Fintype.card V) =
          H.graph.colorHistogram H.color (Fintype.card V) := by
      rintro _ rfl hcell
      rw [Multiset.ext]
      intro col
      have hc := hcell ⟨Fintype.card V, col⟩
      simp only [Sigma.mk.injEq, true_and, heq_eq_eq] at hc
      simpa only [SimpleGraph.colorHistogram_eq, Multiset.count_map, Finset.card_def,
        Finset.filter_val, eq_comm (a := col)] using hc
    refine aux hcard fun c => ?_
    simpa only [quotientGraph_cellSize, packedStableColor_eq_mk, SimpleGraph.stableColoring_eq]
      using congrFun (congrArg QuotientGraph.cellSize hq) c
  exact PaperLib.SimpleGraph.nonempty_vertexColoredIso_of_colorHistogram_eq_of_ker_eq_bot
    hdisc hhist

/-! #### Explicit Counterexample Family Refuting Literal `Lemma 3.3` for Every $k \ge 0$ -/

/-- Left counterexample graph $\overline{K_k} \sqcup C_6$ on `Fin k ⊕ Fin 6`. -/
abbrev quotCounterLeft (k : ℕ) : SimpleGraph (Fin k ⊕ Fin 6) :=
  (⊥ : SimpleGraph (Fin k)) ⊕g SimpleGraph.cycleGraph 6

/-- Right counterexample graph $\overline{K_k} \sqcup (C_3 \sqcup C_3)$ on
`Fin k ⊕ (Fin 3 ⊕ Fin 3)`. -/
abbrev quotCounterRight (k : ℕ) : SimpleGraph (Fin k ⊕ (Fin 3 ⊕ Fin 3)) :=
  (⊥ : SimpleGraph (Fin k)) ⊕g (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 3)

private lemma isRegularOfDegree_two_cycleGraph_six :
    (SimpleGraph.cycleGraph 6).IsRegularOfDegree 2 :=
  fun v => SimpleGraph.cycleGraph_degree_three_le (n := 3) (v := v)

private lemma isRegularOfDegree_two_cycleGraph_three :
    (SimpleGraph.cycleGraph 3).IsRegularOfDegree 2 :=
  fun v => SimpleGraph.cycleGraph_degree_three_le (n := 0) (v := v)

private lemma isRegularOfDegree_two_cycleThreeSum :
    (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 3).IsRegularOfDegree 2 := by
  rintro (u | w)
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sum_inl,
      Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    exact isRegularOfDegree_two_cycleGraph_three u
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sum_inr,
      Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    exact isRegularOfDegree_two_cycleGraph_three w

private def regularRightColor {k : ℕ} :
    (r : ℕ) → SimpleGraph.RefinementColor (IteratedColor Unit k) r
  | 0 => Nat.rec () (fun _ c => Sum.inl c) k
  | r + 1 => (regularRightColor r, Multiset.replicate 2 (regularRightColor r))

private lemma individualizeTuple_inr_of_forall_inl {k m : ℕ} {X : Type} [DecidableEq X]
    (γ : Fin m → Fin k ⊕ X) (hγ : ∀ t : Fin m, ∃ j : Fin k, γ t = Sum.inl j) (x : X) :
    individualizeTuple (V := Fin k ⊕ X) (fun _ => ()) γ (Sum.inr x) =
      Nat.rec () (fun _ c => Sum.inl c) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨j, hj⟩ := hγ (Fin.last m)
    have hne : (Sum.inr x : Fin k ⊕ X) ≠ γ (Fin.last m) := by simp [hj]
    rw [individualizeTuple_succ, PaperLib.SimpleGraph.individualizeVertex_of_ne _ hne,
      ih (fun t => γ t.castSucc) (fun t => hγ t.castSucc)]

private lemma individualizeTuple_inr_const {k : ℕ} {X : Type} [DecidableEq X] (x : X) :
    individualizeTuple (V := Fin k ⊕ X) (fun _ => ()) (fun i : Fin k => Sum.inl i) (Sum.inr x) =
      Nat.rec () (fun _ c => Sum.inl c) k :=
  individualizeTuple_inr_of_forall_inl _ (fun t => ⟨t, rfl⟩) x

private lemma individualizeTuple_inl_eq_aux {k m : ℕ} {X Y : Type}
    [DecidableEq X] [DecidableEq Y] (idx : Fin m → Fin k) (i : Fin k) :
    individualizeTuple (V := Fin k ⊕ X) (fun _ => ()) (fun t => Sum.inl (idx t)) (Sum.inl i) =
      individualizeTuple (V := Fin k ⊕ Y) (fun _ => ()) (fun t => Sum.inl (idx t))
        (Sum.inl i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hlast : i = idx (Fin.last m)
    · subst hlast
      rw [individualizeTuple_succ, individualizeTuple_succ,
        PaperLib.SimpleGraph.individualizeVertex_self,
        PaperLib.SimpleGraph.individualizeVertex_self]
    · have hneX : (Sum.inl i : Fin k ⊕ X) ≠ Sum.inl (idx (Fin.last m)) :=
        fun h => hlast (Sum.inl.inj h)
      have hneY : (Sum.inl i : Fin k ⊕ Y) ≠ Sum.inl (idx (Fin.last m)) :=
        fun h => hlast (Sum.inl.inj h)
      rw [individualizeTuple_succ, individualizeTuple_succ,
        PaperLib.SimpleGraph.individualizeVertex_of_ne _ hneX,
        PaperLib.SimpleGraph.individualizeVertex_of_ne _ hneY]
      exact congrArg Sum.inl (ih (fun t => idx t.castSucc))

private lemma individualizeTuple_inl_eq {k : ℕ} {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (i : Fin k) :
    individualizeTuple (V := Fin k ⊕ X) (fun _ => ()) (fun j : Fin k => Sum.inl j) (Sum.inl i) =
      individualizeTuple (V := Fin k ⊕ Y) (fun _ => ()) (fun j : Fin k => Sum.inl j)
        (Sum.inl i) :=
  individualizeTuple_inl_eq_aux id i

private lemma refinementColoring_bot_sum_inl {k : ℕ} {X : Type} [DecidableEq X]
    {GX : SimpleGraph X} [GX.LocallyFinite]
    (χ : Fin k ⊕ X → IteratedColor Unit k) :
    ∀ (r : ℕ) (i : Fin k),
      ((⊥ : SimpleGraph (Fin k)) ⊕g GX).refinementColoring χ r (Sum.inl i) =
        (⊥ : SimpleGraph (Fin k)).refinementColoring (χ ∘ Sum.inl) r i :=
  fun r i => SimpleGraph.refinementColoring_sum_inl χ r i

private lemma refinementColoring_two_regular_inr {k : ℕ} {X : Type} [DecidableEq X]
    {GX : SimpleGraph X} [GX.LocallyFinite] (hreg : GX.IsRegularOfDegree 2) :
    ∀ (r : ℕ) (x : X),
      ((⊥ : SimpleGraph (Fin k)) ⊕g GX).refinementColoring
        (individualizeTuple (fun _ => ()) (fun j : Fin k => Sum.inl j)) r (Sum.inr x) =
        regularRightColor (k := k) r := by
  intro r x
  rw [SimpleGraph.refinementColoring_sum_inr]
  induction r generalizing x with
  | zero =>
    rw [SimpleGraph.refinementColoring_zero]
    exact individualizeTuple_inr_const x
  | succ r ih =>
    rw [SimpleGraph.refinementColoring_succ, SimpleGraph.refineColoring_apply]
    change (GX.refinementColoring _ r x,
        (GX.neighborFinset x).val.map (GX.refinementColoring _ r)) =
      (regularRightColor (k := k) r, Multiset.replicate 2 (regularRightColor (k := k) r))
    have hfun : GX.refinementColoring
        ((individualizeTuple (fun _ => ()) (fun j : Fin k => Sum.inl j)) ∘ Sum.inr) r =
        fun _ => regularRightColor (k := k) r := funext ih
    rw [hfun, Multiset.map_const', Finset.card_val, SimpleGraph.card_neighborFinset_eq_degree,
      hreg.degree_eq]

private lemma not_hasTriangle_cycleGraph_six :
    ¬ ∃ a b c : Fin 6, (SimpleGraph.cycleGraph 6).Adj a b ∧
      (SimpleGraph.cycleGraph 6).Adj b c ∧ (SimpleGraph.cycleGraph 6).Adj a c := by
  decide

private lemma not_nonempty_iso_quotCounter (k : ℕ) :
    ¬ Nonempty (quotCounterLeft k ≃g quotCounterRight k) := by
  rintro ⟨φ⟩
  let w₀ : Fin k ⊕ (Fin 3 ⊕ Fin 3) := Sum.inr (Sum.inl 0)
  let w₁ : Fin k ⊕ (Fin 3 ⊕ Fin 3) := Sum.inr (Sum.inl 1)
  let w₂ : Fin k ⊕ (Fin 3 ⊕ Fin 3) := Sum.inr (Sum.inl 2)
  have h01 : (quotCounterRight k).Adj w₀ w₁ :=
    SimpleGraph.sum_adj_inr.mpr (SimpleGraph.sum_adj_inl.mpr (by decide))
  have h12 : (quotCounterRight k).Adj w₁ w₂ :=
    SimpleGraph.sum_adj_inr.mpr (SimpleGraph.sum_adj_inl.mpr (by decide))
  have h02 : (quotCounterRight k).Adj w₀ w₂ :=
    SimpleGraph.sum_adj_inr.mpr (SimpleGraph.sum_adj_inl.mpr (by decide))
  have g01 : (quotCounterLeft k).Adj (φ.symm w₀) (φ.symm w₁) := φ.symm.map_adj_iff.mpr h01
  have g12 : (quotCounterLeft k).Adj (φ.symm w₁) (φ.symm w₂) := φ.symm.map_adj_iff.mpr h12
  have g02 : (quotCounterLeft k).Adj (φ.symm w₀) (φ.symm w₂) := φ.symm.map_adj_iff.mpr h02
  rcases ha : φ.symm w₀ with i₀ | a₀ <;>
    rcases hb : φ.symm w₁ with i₁ | a₁ <;>
    rcases hc : φ.symm w₂ with i₂ | a₂
  all_goals rw [ha, hb] at g01; rw [hb, hc] at g12; rw [ha, hc] at g02
  all_goals simp only [SimpleGraph.sum_adj, SimpleGraph.bot_adj] at g01 g12 g02
  exact not_hasTriangle_cycleGraph_six ⟨a₀, a₁, a₂, g01, g12, g02⟩

private lemma quotientGraph_quotCounter_eq (k : ℕ) :
    quotientGraph ((uncoloredGraph (quotCounterLeft k)).afterSequence (fun i => Sum.inl i)) =
      quotientGraph ((uncoloredGraph (quotCounterRight k)).afterSequence (fun i => Sum.inl i)) := by
  let γ : Fin k → Fin k ⊕ Fin 6 := fun i => Sum.inl i
  let μ : Fin k → Fin k ⊕ (Fin 3 ⊕ Fin 3) := fun i => Sum.inl i
  let Gseq := (uncoloredGraph (quotCounterLeft k)).afterSequence γ
  let Hseq := (uncoloredGraph (quotCounterRight k)).afterSequence μ
  have hcardL : Fintype.card (Fin k ⊕ Fin 6) = k + 6 := by simp
  have hcardR : Fintype.card (Fin k ⊕ (Fin 3 ⊕ Fin 3)) = k + 6 := by simp
  let bij : (Fin 3 ⊕ Fin 3) ≃ Fin 6 :=
    { toFun := fun
        | .inl i => ⟨i.1, by omega⟩
        | .inr i => ⟨i.1 + 3, by omega⟩
      invFun := fun j => if h : j.1 < 3 then .inl ⟨j.1, h⟩ else .inr ⟨j.1 - 3, by omega⟩
      left_inv := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [hi]
        · have hnot : ¬ (i + 3 < 3) := by omega
          simp only [hnot, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq]
          omega
      right_inv := fun ⟨j, hj⟩ => by
        by_cases h : j < 3
        · simp [h]
        · simp only [h, ↓reduceDIte, Fin.mk.injEq]
          omega }
  let eqv : (Fin k ⊕ Fin 6) ≃ (Fin k ⊕ (Fin 3 ⊕ Fin 3)) :=
    (Equiv.refl (Fin k)).sumCongr bij.symm
  have hpack : ∀ u : Fin k ⊕ Fin 6,
      packedStableColor Hseq.graph Hseq.color (eqv u) =
        packedStableColor Gseq.graph Gseq.color u := by
    have hround : ∀ (r : ℕ) (u : Fin k ⊕ Fin 6),
        Hseq.graph.refinementColoring Hseq.color r (eqv u) =
          Gseq.graph.refinementColoring Gseq.color r u := by
      intro r u
      rcases u with i | x
      · dsimp only [eqv, Gseq, Hseq]
        rw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
          refinementColoring_bot_sum_inl, refinementColoring_bot_sum_inl]
        have hcol_eq : (individualizeTuple (fun _ => ()) μ ∘ Sum.inl) =
            (individualizeTuple (fun _ => ()) γ ∘ Sum.inl) :=
          funext fun j => (individualizeTuple_inl_eq j).symm
        rw [hcol_eq]
      · dsimp only [eqv, Gseq, Hseq]
        rw [Equiv.sumCongr_apply, Sum.map_inr,
          refinementColoring_two_regular_inr isRegularOfDegree_two_cycleThreeSum r (bij.symm x),
          refinementColoring_two_regular_inr isRegularOfDegree_two_cycleGraph_six r x]
    intro u
    simp only [packedStableColor_eq_mk, SimpleGraph.stableColoring_eq]
    have hcard_eq : Fintype.card (Fin k ⊕ Fin 6) = Fintype.card (Fin k ⊕ (Fin 3 ⊕ Fin 3)) :=
      hcardL.trans hcardR.symm
    have aux : ∀ {r₁ r₂ : ℕ}, r₁ = r₂ →
        (⟨r₂, Hseq.graph.refinementColoring Hseq.color r₂ (eqv u)⟩ :
          PackedRefinementColor (IteratedColor Unit k)) =
          ⟨r₁, Gseq.graph.refinementColoring Gseq.color r₁ u⟩ := by
      rintro r₁ _ rfl
      simp [hround r₁ u]
    exact aux hcard_eq
  have hdiff_aux : ∀ {V₀ : Type} [DecidableEq V₀] {m : ℕ} (τ : Fin m → V₀) (u v : V₀),
      (∃ t : Fin m, τ t = u) → (∀ s : Fin m, τ s ≠ v) →
      individualizeTuple (fun _ => ()) τ u ≠ individualizeTuple (fun _ => ()) τ v := by
    intro V₀ _ m
    induction m with
    | zero =>
      rintro τ u v ⟨t, _⟩ _
      exact t.elim0
    | succ m ihm =>
      rintro τ u v ⟨t, ht⟩ hnv
      have hlast_ne_v : v ≠ τ (Fin.last m) := (hnv (Fin.last m)).symm
      by_cases hulast : u = τ (Fin.last m)
      · rw [individualizeTuple_succ, individualizeTuple_succ, hulast,
          PaperLib.SimpleGraph.individualizeVertex_self,
          PaperLib.SimpleGraph.individualizeVertex_of_ne _ hlast_ne_v]
        simp
      · have ht_ne : t ≠ Fin.last m := fun h => hulast (ht.symm.trans (congrArg τ h))
        let t' : Fin m := ⟨t.1, Nat.lt_of_le_of_ne (Fin.le_last t) (Fin.val_ne_of_ne ht_ne)⟩
        have ht' : τ t'.castSucc = u := by
          have hc : t'.castSucc = t := Fin.ext rfl
          rw [hc, ht]
        rw [individualizeTuple_succ, individualizeTuple_succ,
          PaperLib.SimpleGraph.individualizeVertex_of_ne _ hulast,
          PaperLib.SimpleGraph.individualizeVertex_of_ne _ hlast_ne_v]
        intro heq
        exact ihm (fun s => τ s.castSucc) u v ⟨t', ht'⟩ (fun s => hnv s.castSucc)
          (Sum.inl.inj heq)
  classical
  ext c₁ c₂
  · simp only [quotientGraph_cellSize]
    refine Finset.card_bij (fun u _ => eqv u)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hpack u).trans (Finset.mem_filter.mp hu).2⟩)
      (fun u₁ _ u₂ _ h => eqv.injective h)
      (fun w hw => ⟨eqv.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hp := hpack (eqv.symm w)
        rw [eqv.apply_symm_apply] at hp
        exact hp.symm.trans (Finset.mem_filter.mp hw).2⟩,
        eqv.apply_symm_apply w⟩)
  · by_cases hexG : ∃ u : Fin k ⊕ Fin 6, packedStableColor Gseq.graph Gseq.color u = c₁
    · have hexH : ∃ w : Fin k ⊕ (Fin 3 ⊕ Fin 3),
          packedStableColor Hseq.graph Hseq.color w = c₁ := by
        obtain ⟨u, hu⟩ := hexG
        exact ⟨eqv u, (hpack u).trans hu⟩
      rw [quotientGraph_edgeCount_of_exists Gseq c₂ hexG,
        quotientGraph_edgeCount_of_exists Hseq c₂ hexH]
      set u₀ := Classical.choose hexG
      set w₀ := Classical.choose hexH
      have hu₀ : packedStableColor Gseq.graph Gseq.color u₀ = c₁ := Classical.choose_spec hexG
      have hw₀ : packedStableColor Hseq.graph Hseq.color w₀ = c₁ := Classical.choose_spec hexH
      have hrel : packedStableColor Gseq.graph Gseq.color u₀ =
          packedStableColor Gseq.graph Gseq.color (eqv.symm w₀) :=
        hu₀.trans (hw₀.symm.trans (by
          have hp := hpack (eqv.symm w₀)
          rw [eqv.apply_symm_apply] at hp
          exact hp))
      rcases u₀ with i₀ | x₀ <;> rcases hw_eq : eqv.symm w₀ with j₀ | y₀
      · have hneiG : Gseq.graph.neighborFinset (Sum.inl i₀) = ∅ := by
          ext z; cases z <;> simp [Gseq]
        have hw_inl : w₀ = Sum.inl j₀ := by
          simpa [eqv] using congrArg eqv hw_eq
        have hneiH : Hseq.graph.neighborFinset w₀ = ∅ := by
          rw [hw_inl]; ext z; cases z <;> simp [Hseq]
        simp [hneiG, hneiH]
      · exfalso
        rw [hw_eq] at hrel
        have hcol0 : Gseq.color (Sum.inl i₀) = Gseq.color (Sum.inr y₀) :=
          Gseq.graph.ker_stableColoring_le (eq_of_heq (Sigma.ext_iff.mp hrel).2)
        exact hdiff_aux γ (Sum.inl i₀) (Sum.inr y₀) ⟨i₀, rfl⟩ (fun s => by simp [γ]) hcol0
      · exfalso
        rw [hw_eq] at hrel
        have hcol0 : Gseq.color (Sum.inl j₀) = Gseq.color (Sum.inr x₀) :=
          (Gseq.graph.ker_stableColoring_le (eq_of_heq (Sigma.ext_iff.mp hrel).2)).symm
        exact hdiff_aux γ (Sum.inl j₀) (Sum.inr x₀) ⟨j₀, rfl⟩ (fun s => by simp [γ]) hcol0
      · have hw_inr : w₀ = Sum.inr (bij.symm y₀) := by
          simpa [eqv] using congrArg eqv hw_eq
        rw [hw_inr]
        have hallG : ∀ z ∈ Gseq.graph.neighborFinset (Sum.inr x₀),
            packedStableColor Gseq.graph Gseq.color z =
              ⟨k + 6, regularRightColor (k := k) (k + 6)⟩ := by
          intro z hz
          rcases z with i | x'
          · simp [Gseq] at hz
          · simp only [packedStableColor_eq_mk, SimpleGraph.stableColoring_eq, Gseq]
            have aux : ∀ {r : ℕ}, r = k + 6 →
                (⟨r, (quotCounterLeft k).refinementColoring (individualizeTuple (fun _ => ()) γ)
                  r (Sum.inr x')⟩ : PackedRefinementColor (IteratedColor Unit k)) =
                  ⟨k + 6, regularRightColor (k := k) (k + 6)⟩ := by
              rintro _ rfl
              rw [refinementColoring_two_regular_inr isRegularOfDegree_two_cycleGraph_six]
            exact aux hcardL
        have hallH : ∀ z ∈ Hseq.graph.neighborFinset (Sum.inr (bij.symm y₀)),
            packedStableColor Hseq.graph Hseq.color z =
              ⟨k + 6, regularRightColor (k := k) (k + 6)⟩ := by
          intro z hz
          rcases z with i | y'
          · simp [Hseq] at hz
          · simp only [packedStableColor_eq_mk, SimpleGraph.stableColoring_eq, Hseq]
            have aux : ∀ {r : ℕ}, r = k + 6 →
                (⟨r, (quotCounterRight k).refinementColoring (individualizeTuple (fun _ => ()) μ)
                  r (Sum.inr y')⟩ : PackedRefinementColor (IteratedColor Unit k)) =
                  ⟨k + 6, regularRightColor (k := k) (k + 6)⟩ := by
              rintro _ rfl
              rw [refinementColoring_two_regular_inr isRegularOfDegree_two_cycleThreeSum]
            exact aux hcardR
        by_cases hc₂ : c₂ = ⟨k + 6, regularRightColor (k := k) (k + 6)⟩
        · rw [Finset.filter_true_of_mem (fun z hz => (hallG z hz).trans hc₂.symm),
            Finset.filter_true_of_mem (fun z hz => (hallH z hz).trans hc₂.symm)]
          have hdegG : (Gseq.graph.neighborFinset (Sum.inr x₀)).card = 2 := by
            change ((quotCounterLeft k).neighborFinset (Sum.inr x₀)).card = 2
            rw [SimpleGraph.neighborFinset_sum_inr, Finset.card_map,
              SimpleGraph.card_neighborFinset_eq_degree]
            exact isRegularOfDegree_two_cycleGraph_six x₀
          have hdegH : (Hseq.graph.neighborFinset (Sum.inr (bij.symm y₀))).card = 2 := by
            change ((quotCounterRight k).neighborFinset (Sum.inr (bij.symm y₀))).card = 2
            rw [SimpleGraph.neighborFinset_sum_inr, Finset.card_map,
              SimpleGraph.card_neighborFinset_eq_degree]
            exact isRegularOfDegree_two_cycleThreeSum (bij.symm y₀)
          rw [hdegG, hdegH]
        · rw [Finset.filter_false_of_mem (fun z hz h => hc₂ (h.symm.trans (hallG z hz))),
            Finset.filter_false_of_mem (fun z hz h => hc₂ (h.symm.trans (hallH z hz)))]
          rfl
    · have hexH : ¬ ∃ w : Fin k ⊕ (Fin 3 ⊕ Fin 3),
          packedStableColor Hseq.graph Hseq.color w = c₁ := by
        rintro ⟨w, hw⟩
        have hp := hpack (eqv.symm w)
        rw [eqv.apply_symm_apply] at hp
        exact hexG ⟨eqv.symm w, hp.symm.trans hw⟩
      rw [quotientGraph_edgeCount_of_not_exists Gseq c₂ hexG,
        quotientGraph_edgeCount_of_not_exists Hseq c₂ hexH]

/-- **Refutation of literal `Lemma 3.3` (`lemma:quot-graph`, `k-tinhofer.tex:366-369`)**:
For every $k \ge 0$, there exist uncolored finite graphs $G = \overline{K_k} \sqcup C_6$ and
$H = \overline{K_k} \sqcup (C_3 \sqcup C_3)$ together with length-$k$ individualization sequences
$\gamma, \mu$ such that $Q(G, \pi_\gamma) = Q(H, \rho_\mu)$, yet $(G, \pi_\gamma) \not\cong
(H, \rho_\mu)$ (indeed $G \not\cong H$). -/
theorem not_lemma_quot_graph (k : ℕ) :
    ¬ ∀ (G : SimpleGraph (Fin k ⊕ Fin 6)) [G.LocallyFinite]
        (H : SimpleGraph (Fin k ⊕ (Fin 3 ⊕ Fin 3))) [H.LocallyFinite]
        (γ : Fin k → Fin k ⊕ Fin 6) (μ : Fin k → Fin k ⊕ (Fin 3 ⊕ Fin 3)),
        (Nonempty (ColoredIso ((uncoloredGraph G).afterSequence γ)
          ((uncoloredGraph H).afterSequence μ)) ↔
          quotientGraph ((uncoloredGraph G).afterSequence γ) =
            quotientGraph ((uncoloredGraph H).afterSequence μ)) := by
  intro hall
  obtain ⟨φ⟩ := (hall (quotCounterLeft k) (quotCounterRight k)
    (fun i => Sum.inl i) (fun i => Sum.inl i)).mpr (quotientGraph_quotCounter_eq k)
  exact not_nonempty_iso_quotCounter k ⟨φ.toIso⟩

/-- Non-vacuity witness for `not_lemma_quot_graph`: both counterexample graphs are nonempty,
2-regular on their 6-vertex components, have identical quotient graphs, and are non-isomorphic. -/
theorem nonvacuity_not_lemma_quot_graph (k : ℕ) :
    quotientGraph ((uncoloredGraph (quotCounterLeft k)).afterSequence (fun i => Sum.inl i)) =
      quotientGraph ((uncoloredGraph (quotCounterRight k)).afterSequence (fun i => Sum.inl i)) ∧
    ¬ Nonempty (ColoredIso
      ((uncoloredGraph (quotCounterLeft k)).afterSequence (fun i => Sum.inl i))
      ((uncoloredGraph (quotCounterRight k)).afterSequence (fun i => Sum.inl i))) :=
  ⟨quotientGraph_quotCounter_eq k, fun ⟨φ⟩ => not_nonempty_iso_quotCounter k ⟨φ.toIso⟩⟩

/-! #### Universal Forward Triviality and Refutation of `Theorem 1.2` -/

/-- Pushing an individualization sequence `γ : Fin k → V` forward along a color-preserving
isomorphism `φ : ColoredIso G H` yields a color-preserving isomorphism between
`G.afterSequence γ` and `H.afterSequence (φ ∘ γ)`. -/
def ColoredIso.afterSequence {V W : Type u} [DecidableEq V] [DecidableEq W] {α : Type v}
    {G : VertexColoredGraph V α} {H : VertexColoredGraph W α}
    (φ : ColoredIso G H) {k : ℕ} (γ : Fin k → V) :
    ColoredIso (G.afterSequence γ) (H.afterSequence (fun i => φ (γ i))) where
  toIso := φ.toIso
  map_color x := by
    rw [φ.coe_toIso]
    induction k with
    | zero => exact φ.color_apply x
    | succ k ih =>
      simp only [individualizeTuple_succ]
      have heq_iff : φ x = φ (γ (Fin.last k)) ↔ x = γ (Fin.last k) := φ.toEquiv.injective.eq_iff
      by_cases hx : x = γ (Fin.last k)
      · rw [hx, PaperLib.SimpleGraph.individualizeVertex_self,
          PaperLib.SimpleGraph.individualizeVertex_self]
      · rw [PaperLib.SimpleGraph.individualizeVertex_of_ne _ (heq_iff.not.mpr hx),
          PaperLib.SimpleGraph.individualizeVertex_of_ne _ hx]
        exact congrArg Sum.inl (ih (fun i => γ i.castSucc))

/-- Pushing a root-to-level-$k$ IR-tree path `γ ∈ Γ_Sel(G)` forward along `φ : ColoredIso G H`
produces a valid root-to-level-$k$ path `φ ∘ γ ∈ Γ_Sel(H)`. -/
theorem IsIRTreePath.map_iso [DecidableEq V] [DecidableEq W] {α : Type v}
    (Sel : CellSelector.{u, v} α)
    {G : VertexColoredGraph V α} [G.graph.LocallyFinite]
    {H : VertexColoredGraph W α} [H.graph.LocallyFinite]
    (φ : ColoredIso G H) {k : ℕ} {γ : Fin k → V} (hγ : IsIRTreePath Sel G γ) :
    IsIRTreePath Sel H (fun i => φ (γ i)) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hprev, hnd, hmem⟩ := hγ
    let γ_prev : Fin k → V := fun i => γ i.castSucc
    let φ_prev := φ.afterSequence γ_prev
    have hφ_prev_apply : ∀ z : V, φ_prev z = φ z := fun _ => rfl
    refine ⟨ih hprev, ?_, ?_⟩
    · intro hbotH
      apply hnd
      refine eq_bot_iff.mpr fun u₁ u₂ hu => ?_
      have hpG : packedStableColor (G.afterSequence γ_prev).graph
          (G.afterSequence γ_prev).color u₁ =
          packedStableColor (G.afterSequence γ_prev).graph
            (G.afterSequence γ_prev).color u₂ := by
        rw [packedStableColor_eq_mk, packedStableColor_eq_mk, show
          (G.afterSequence γ_prev).graph.stableColoring (G.afterSequence γ_prev).color u₁ =
            (G.afterSequence γ_prev).graph.stableColoring (G.afterSequence γ_prev).color u₂
          from hu]
      have hp : packedStableColor (H.afterSequence (fun i => φ (γ_prev i))).graph
          (H.afterSequence (fun i => φ (γ_prev i))).color (φ_prev u₁) =
          packedStableColor (H.afterSequence (fun i => φ (γ_prev i))).graph
            (H.afterSequence (fun i => φ (γ_prev i))).color (φ_prev u₂) :=
        (packedStableColor_congr_iso φ_prev u₁).trans
          (hpG.trans (packedStableColor_congr_iso φ_prev u₂).symm)
      rw [packedStableColor_eq_mk, packedStableColor_eq_mk,
        hφ_prev_apply u₁, hφ_prev_apply u₂] at hp
      have hcolH : H.graph.stableColoring (individualizeTuple H.color (fun i => φ (γ_prev i)))
          (φ u₁) =
          H.graph.stableColoring (individualizeTuple H.color (fun i => φ (γ_prev i))) (φ u₂) :=
        eq_of_heq (Sigma.ext_iff.mp hp).2
      have hpair : Setoid.ker
          (H.graph.stableColoring (individualizeTuple H.color (fun i => φ (γ_prev i))))
          (φ u₁) (φ u₂) := hcolH
      rw [hbotH] at hpair
      exact φ.toEquiv.injective hpair
    · change φ (γ (Fin.last k)) ∈
        Sel.select H.graph (individualizeTuple H.color (fun i => φ (γ_prev i)))
      rw [Sel.select_iso φ_prev]
      exact ⟨γ (Fin.last k), hmem, hφ_prev_apply _⟩

/-- **Universal IR-Tree Quotient Matching**: for **every** finite colored graph `G`, **every**
$k \ge 0$, **every** isomorphic graph `H ≅ G`, **every** isomorphism-invariant cell selector `Sel`,
and **every** root-to-level-$k$ path $\gamma$ in $\Gamma_{\mathrm{Sel}}(G)$, the image path
$\mu = \varphi \circ \gamma$ is a valid root-to-level-$k$ path in $\Gamma_{\mathrm{Sel}}(H)$ with
$Q(G, \pi_\gamma) = Q(H, \rho_\mu)$. -/
theorem forall_irtree_quotientGraph_match [DecidableEq V] [DecidableEq W] {α : Type v}
    (G : VertexColoredGraph V α) [G.graph.LocallyFinite]
    (H : VertexColoredGraph W α) [H.graph.LocallyFinite]
    (hGH : Nonempty (ColoredIso G H)) (Sel : CellSelector.{u, v} α)
    {k : ℕ} (γ : Fin k → V) (hγ : IsIRTreePath Sel G γ) :
    ∃ μ : Fin k → W, IsIRTreePath Sel H μ ∧
      quotientGraph (G.afterSequence γ) = quotientGraph (H.afterSequence μ) := by
  obtain ⟨φ⟩ := hGH
  exact ⟨fun i => φ (γ i), hγ.map_iso Sel φ,
    quotientGraph_eq_of_coloredIso ⟨φ.afterSequence γ⟩⟩

/-- Uncolored 12-vertex $2$-regular graph $C_6 \sqcup (C_3 \sqcup C_3)$, which is $0$-Tinhofer
and not $1$-Tinhofer (not refinable). -/
abbrev nonRefinableTwelveGraph : VertexColoredGraph (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) Unit :=
  uncoloredGraph (SimpleGraph.cycleGraph 6 ⊕g
    (SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 3))

/-- `nonRefinableTwelveGraph` is not $1$-Tinhofer (hence not refinable). -/
theorem not_isKTinhofer_one_nonRefinableTwelveGraph :
    ¬ nonRefinableTwelveGraph.IsKTinhofer 1 := by
  rw [coroll_one_tinhofer_iff_isRefinable]
  intro href
  have hreg : nonRefinableTwelveGraph.graph.IsRegularOfDegree 2 := by
    rintro (u | w)
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sum_inl,
        Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
      exact isRegularOfDegree_two_cycleGraph_six u
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sum_inr,
        Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
      exact isRegularOfDegree_two_cycleThreeSum w
  have hcol_const : ∀ (r : ℕ) (x y : Fin 6 ⊕ (Fin 3 ⊕ Fin 3)),
      nonRefinableTwelveGraph.graph.refinementColoring (fun _ => ()) r x =
        nonRefinableTwelveGraph.graph.refinementColoring (fun _ => ()) r y := by
    intro r
    induction r with
    | zero =>
      intro x y
      rw [SimpleGraph.refinementColoring_zero]
    | succ r ih =>
      intro x y
      simp only [SimpleGraph.refinementColoring_succ, SimpleGraph.refineColoring_apply]
      have hfun : nonRefinableTwelveGraph.graph.refinementColoring (fun _ => ()) r =
          fun _ => nonRefinableTwelveGraph.graph.refinementColoring (fun _ => ()) r (Sum.inl 0) :=
        funext fun z => ih z (Sum.inl 0)
      rw [ih x y, hfun, Multiset.map_const', Multiset.map_const', Finset.card_val,
        Finset.card_val, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq, hreg.degree_eq]
  obtain ⟨φ, hφ⟩ := (PaperLib.SimpleGraph.isRefinable_iff_forall_exists_aut.mp href)
    (Sum.inr (Sum.inl 0)) (Sum.inl 0)
    (by
      rw [SimpleGraph.stableColoring_eq]
      exact hcol_const (Fintype.card _) (Sum.inr (Sum.inl 0)) (Sum.inl 0))
  let w₀ : Fin 6 ⊕ (Fin 3 ⊕ Fin 3) := Sum.inr (Sum.inl 0)
  let w₁ : Fin 6 ⊕ (Fin 3 ⊕ Fin 3) := Sum.inr (Sum.inl 1)
  let w₂ : Fin 6 ⊕ (Fin 3 ⊕ Fin 3) := Sum.inr (Sum.inl 2)
  have h01 : nonRefinableTwelveGraph.graph.Adj (φ w₀) (φ w₁) :=
    φ.adj_apply_iff.mpr (SimpleGraph.sum_adj_inr.mpr (SimpleGraph.sum_adj_inl.mpr (by decide)))
  have h12 : nonRefinableTwelveGraph.graph.Adj (φ w₁) (φ w₂) :=
    φ.adj_apply_iff.mpr (SimpleGraph.sum_adj_inr.mpr (SimpleGraph.sum_adj_inl.mpr (by decide)))
  have h02 : nonRefinableTwelveGraph.graph.Adj (φ w₀) (φ w₂) :=
    φ.adj_apply_iff.mpr (SimpleGraph.sum_adj_inr.mpr (SimpleGraph.sum_adj_inl.mpr (by decide)))
  rw [show φ w₀ = Sum.inl 0 from hφ] at h01 h02
  rcases hb : φ w₁ with b | _ <;> rcases hc : φ w₂ with c | _
  all_goals rw [hb] at h01 h12; rw [hc] at h12 h02
  all_goals simp only [SimpleGraph.sum_adj] at h01 h12 h02
  exact not_hasTriangle_cycleGraph_six ⟨0, b, c, h01, h12, h02⟩

/-- **Refutation of `Theorem 1.2` (`introthmcharacterizationirtree`, `k-tinhofer.tex:162-165,
375`) at $k = 0$**: `nonRefinableTwelveGraph` has $12 \ge 0 + 1$ vertices and satisfies the
existential IR-tree quotient condition for every isomorphic graph $H$ and every
isomorphism-invariant
cell selector `Sel`, yet fails to be $(0 + 1)$-Tinhofer. (See `not_introthmcharacterizationirtree`
in `Separation.lean` for the refutation at every $k \ge 0$.) -/
theorem not_introthmcharacterizationirtree_zero :
    ¬ ∀ (G : VertexColoredGraph (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) Unit) [G.graph.LocallyFinite],
        0 + 1 ≤ Fintype.card (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) →
        (G.IsKTinhofer (0 + 1) ↔
          ∀ ⦃W : Type⦄ [Fintype W] [DecidableEq W]
            (H : VertexColoredGraph W Unit) [H.graph.LocallyFinite],
            Nonempty (ColoredIso G H) →
            ∀ (Sel : CellSelector.{0, 0} Unit) (γ : Fin 0 → Fin 6 ⊕ (Fin 3 ⊕ Fin 3)),
              IsIRTreePath Sel G γ →
              ∃ μ : Fin 0 → W, IsIRTreePath Sel H μ ∧
                quotientGraph (G.afterSequence γ) = quotientGraph (H.afterSequence μ)) := by
  intro hall
  have hcard : 0 + 1 ≤ Fintype.card (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)) := by decide
  have hTin : nonRefinableTwelveGraph.IsKTinhofer (0 + 1) :=
    (hall nonRefinableTwelveGraph hcard).mpr fun W _ _ H _ hGH Sel γ hγ =>
      forall_irtree_quotientGraph_match nonRefinableTwelveGraph H hGH Sel γ hγ
  exact not_isKTinhofer_one_nonRefinableTwelveGraph hTin

end QuotientAndIRTree

end Papers.arxiv_2605_19702

