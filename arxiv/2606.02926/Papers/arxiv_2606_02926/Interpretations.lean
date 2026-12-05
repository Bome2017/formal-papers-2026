module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Ojaswa Garg,
   Shawn Bowers, Bertram Ludäscher, "Diamonds Are Forever: Stabilization Semantics for
   Unrestricted Aggregation and Recursion in Logica", arXiv:2606.02926,
   https://arxiv.org/abs/2606.02926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Closeds
public import Papers.arxiv_2606_02926.FormalSystems

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Basic

/-!
# Static, Dramatic, Irreducible, and ω-Limit Interpretations in DO Semantics

This module formalizes Section 4 (Subsections 4.1–4.4) of Skvortsov et al., *Diamonds Are
Forever: Stabilization Semantics for Unrestricted Aggregation and Recursion in Logica*
(`arXiv:2606.02926`), under standard Lean axioms, using Mathlib's `EuclideanSpace` and
`TopologicalSpace.Compacts` Hausdorff extended metric space.

## Main definitions

- `NMFS.IsStaticInterp`, `NMFS.staticInterps`: static interpretations (Definition
  `def:static-interp`).
- `NMFS.SameSCC`, `NMFS.InTerminalSCC`: strongly connected components and terminal (sink) SCC
  membership in the derivation graph.
- `NMFS.IsFixpoint`: fixpoint states (Definition `def:fixpoint`).
- `NMFS.IsDramaticInterp`: dramatic interpretations (Definition `def:dramatic-interp`).
- `NMFS.HasIrreducibleTruth`: existence of the irreducible truth (Definition
  `def:irreducible-truth`).
- `NMFS.IsOmegaLimit`: topological `ω`-limit interpretations (Definition `def:omega-limit`).
- `ArgKind`, `TypedVal`, `TypedAtom`, `HerbrandEmbedding`, `CompactStates`: typed Herbrand base
  embedding `ρ : H → ℝ^k` and Hausdorff topology on compact subsets (Definition `def:hausdorff`).

## Main results

- `NMFS.theorem_static_sync_general` and `NMFS.theorem_static_sync`: static interpretations are
  precisely the nodes in terminal SCCs, and always exist for finite derivation graphs
  (Theorem `theorem:static-sync`).
- `NMFS.obs_fixpoint_is_interpretation`: every fixpoint is a static interpretation
  (Observation `obs:fixpoint-is-interpretation`).
- `NMFS.observe_static_in_dramatic`: characterization of eventually constant dramatic
  interpretations as static interpretations (Observation `observe:static_in_dramatic`).
- `NMFS.obs_irreducible_characterizes`, `NMFS.obs_irreducible_dramatic`, and
  `NMFS.obs_finite_irreducible`: irreducible truth characterizations (Section 4.4).
- `leftRight_static_without_irreducibleTruth`: witness from `main.tex:716-726` having a static
  interpretation but no irreducible truth.
- `NMFS.obs_omega_limit_unique` and `NMFS.obs_omega_limit_dramatic_tendsto`: uniqueness of
  `ω`-limit interpretations in Hausdorff spaces and convergence of all dramatic interpretations
  (`main.tex:677-679`).
- `hausdorffEMetricSpace_edist_eq_ofReal` and `HerbrandEmbedding.dist_ge_one_of_pred_ne`:
  Hausdorff distance agreement and predicate-level separation (`main.tex:652-675`).
-/

public section

namespace Papers.arxiv_2606_02926

universe u v

/-! ### 1. Static Interpretations, Terminal SCCs, and Fixpoints (Section 4.1) -/

namespace NMFS

variable {H : Type u} (S : NMFS H)

/-- A state of derivation `T` is a static interpretation of `S` if it belongs to every truth `M`
of `S` (Definition `def:static-interp`, `main.tex:557-562`). -/
def IsStaticInterp (T : Set H) : Prop :=
  S.IsState T ∧ ∀ M : Thesis H, S.Holds M → T ∈ M

/-- Characterization of static interpretations. -/
theorem isStaticInterp_iff {T : Set H} :
    S.IsStaticInterp T ↔ S.IsState T ∧ ∀ M : Thesis H, S.Holds M → T ∈ M :=
  Iff.rfl

/-- The set of all static interpretations of `S`. -/
def staticInterps : Thesis H :=
  {T | S.IsStaticInterp T}

/-- Mutual reachability relation defining strongly connected components (SCCs) of the derivation
graph. -/
def SameSCC (T₁ T₂ : Set H) : Prop :=
  S.Reachable T₁ T₂ ∧ S.Reachable T₂ T₁

/-- `SameSCC` is an equivalence relation on `Set H`. -/
theorem sameSCC_equivalence : Equivalence S.SameSCC :=
  ⟨fun T ↦ ⟨S.reachable_refl T, S.reachable_refl T⟩,
   fun h ↦ ⟨h.2, h.1⟩,
   fun h₁ h₂ ↦ ⟨S.reachable_trans h₁.1 h₂.1, S.reachable_trans h₂.2 h₁.2⟩⟩

/-- A derivation state `T` belongs to a terminal (sink) strongly connected component of the
derivation graph iff every state reachable from `T` can also reach `T` back. -/
def InTerminalSCC (T : Set H) : Prop :=
  S.IsState T ∧ ∀ T', S.Reachable T T' → S.Reachable T' T

/-- Equivalent characterization of terminal SCC membership: every state reachable from `T` lies
in the same SCC as `T`. -/
theorem inTerminalSCC_iff_sink_scc (T : Set H) :
    S.InTerminalSCC T ↔ S.IsState T ∧ ∀ T', S.Reachable T T' → S.SameSCC T T' := by
  constructor
  · rintro ⟨hT, hsink⟩
    exact ⟨hT, fun T' h ↦ ⟨h, hsink T' h⟩⟩
  · rintro ⟨hT, hsink⟩
    exact ⟨hT, fun T' h ↦ (hsink T' h).2⟩

/-- Terminal SCC membership is closed under reachability (`main.tex:800-803`). -/
theorem inTerminalSCC_of_reachable {T T' : Set H}
    (hT : S.InTerminalSCC T) (hreach : S.Reachable T T') : S.InTerminalSCC T' := by
  refine ⟨S.isState_of_reachable hT.1 hreach, fun U hU ↦ ?_⟩
  exact S.reachable_trans (hT.2 U (S.reachable_trans hreach hU)) hreach

/-- **General Static Interpretation Characterization** (generalizing Theorem
`theorem:static-sync` to arbitrary derivation graphs): a set `T` is a static interpretation of `S`
if and only if `T` is a derivation state in a terminal (sink) SCC. -/
theorem theorem_static_sync_general (T : Set H) :
    S.IsStaticInterp T ↔ S.InTerminalSCC T := by
  constructor
  · rintro ⟨hT, hall⟩
    refine ⟨hT, fun T' hTT' ↦ ?_⟩
    by_contra hnot
    have hholds : S.Holds {U : Set H | U ≠ T} := by
      rw [S.holds_iff]
      intro S₀ _
      by_cases hreach : S.Reachable S₀ T
      · refine ⟨T', S.reachable_trans hreach hTT', fun U hT'U heq ↦ ?_⟩
        exact hnot (heq ▸ hT'U)
      · refine ⟨S₀, S.reachable_refl S₀, fun U hS₀U heq ↦ ?_⟩
        exact hreach (heq ▸ hS₀U)
    exact hall {U : Set H | U ≠ T} hholds rfl
  · rintro ⟨hT, hsink⟩
    refine ⟨hT, fun M hM ↦ ?_⟩
    obtain ⟨Tⱼ, hTTⱼ, hstay⟩ := S.holds_iff.mp hM T hT
    exact hstay T (hsink Tⱼ hTTⱼ)

/-- In a system with a finite derivation graph, every derivation state can reach some state in a
terminal (sink) SCC (`main.tex:798-800`). -/
theorem exists_inTerminalSCC_reachable_of_finite (hfin : {T : Set H | S.IsState T}.Finite)
    {T₀ : Set H} (hT₀ : S.IsState T₀) :
    ∃ U, S.Reachable T₀ U ∧ S.InTerminalSCC U := by
  classical
  let allStates : Finset (Set H) := hfin.toFinset
  have hmem_all : ∀ {X}, S.IsState X → X ∈ allStates := fun hX ↦ hfin.mem_toFinset.mpr hX
  let reachFinset : Set H → Finset (Set H) := fun X ↦
    allStates.filter fun Y ↦ S.Reachable X Y
  have hmem_reach : ∀ {X Y}, S.IsState X → (Y ∈ reachFinset X ↔ S.Reachable X Y) := by
    intro X Y hX
    simp only [reachFinset, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmem_all (S.isState_of_reachable hX h), h⟩⟩
  have hne : (reachFinset T₀).Nonempty :=
    ⟨T₀, (hmem_reach hT₀).mpr (S.reachable_refl T₀)⟩
  obtain ⟨U, hU_mem, hU_min⟩ :=
    Finset.exists_min_image (reachFinset T₀) (fun X ↦ (reachFinset X).card) hne
  have hT₀U : S.Reachable T₀ U := (hmem_reach hT₀).mp hU_mem
  have hU_state : S.IsState U := S.isState_of_reachable hT₀ hT₀U
  refine ⟨U, hT₀U, hU_state, fun V hUV ↦ ?_⟩
  have hV_state : S.IsState V := S.isState_of_reachable hU_state hUV
  have hV_mem : V ∈ reachFinset T₀ := (hmem_reach hT₀).mpr (S.reachable_trans hT₀U hUV)
  have hsub : reachFinset V ⊆ reachFinset U := by
    intro W hW
    rw [hmem_reach hU_state]
    exact S.reachable_trans hUV ((hmem_reach hV_state).mp hW)
  have hcard_le : (reachFinset U).card ≤ (reachFinset V).card := hU_min V hV_mem
  have heq : reachFinset V = reachFinset U := Finset.eq_of_subset_of_card_le hsub hcard_le
  have hU_in_U : U ∈ reachFinset U := (hmem_reach hU_state).mpr (S.reachable_refl U)
  rw [← heq] at hU_in_U
  exact (hmem_reach hV_state).mp hU_in_U

/-- In a system with a finite derivation graph, the set of terminal SCC nodes is a truth. -/
theorem holds_inTerminalSCC_of_finite (hfin : {T : Set H | S.IsState T}.Finite) :
    S.Holds {T | S.InTerminalSCC T} := by
  rw [S.holds_iff]
  intro Tᵢ hTᵢ
  obtain ⟨U, hreach, hU⟩ := S.exists_inTerminalSCC_reachable_of_finite hfin hTᵢ
  exact ⟨U, hreach, fun V hUV ↦ S.inTerminalSCC_of_reachable hU hUV⟩

/-- **Theorem `theorem:static-sync`** (`main.tex:566-572`): if `(H, A, W)` has a finite derivation
graph, then static interpretations are precisely the nodes of the derivation graph belonging to
terminal (sink) strongly connected components, and at least one static interpretation exists. -/
theorem theorem_static_sync (hfin : {T : Set H | S.IsState T}.Finite) :
    (∀ T, S.IsStaticInterp T ↔ S.InTerminalSCC T) ∧ ∃ T, S.IsStaticInterp T := by
  refine ⟨S.theorem_static_sync_general, ?_⟩
  obtain ⟨U, _, hU⟩ := S.exists_inTerminalSCC_reachable_of_finite hfin S.isState_axioms
  exact ⟨U, (S.theorem_static_sync_general U).mpr hU⟩

/-- A state of derivation `T` is a fixpoint if `w(T) = T` for all rewrite rules `w ∈ W`
(Definition `def:fixpoint`, `main.tex:579-582`). -/
def IsFixpoint (T : Set H) : Prop :=
  S.IsState T ∧ ∀ w ∈ S.rules, w T = T

/-- Characterization of fixpoints. -/
theorem isFixpoint_iff {T : Set H} :
    S.IsFixpoint T ↔ S.IsState T ∧ ∀ w ∈ S.rules, w T = T :=
  Iff.rfl

/-- Every state reachable from a fixpoint equals that fixpoint. -/
theorem eq_of_isFixpoint_reachable {T T' : Set H}
    (hfix : S.IsFixpoint T) (hreach : S.Reachable T T') : T' = T := by
  refine S.reachable_induction (motive := fun U _ ↦ U = T) rfl ?_ hreach
  intro b c _ hstep ih
  subst ih
  rcases S.step_iff.mp hstep with ⟨w, hw, rfl⟩
  exact hfix.2 w hw

/-- **Observation `obs:fixpoint-is-interpretation`** (`main.tex:584-587`): every fixpoint is a
static interpretation. -/
theorem obs_fixpoint_is_interpretation {T : Set H} (hfix : S.IsFixpoint T) :
    S.IsStaticInterp T := by
  rw [S.theorem_static_sync_general]
  refine ⟨hfix.1, fun T' hreach ↦ ?_⟩
  rw [S.eq_of_isFixpoint_reachable hfix hreach]
  exact S.reachable_refl T

/-! ### 2. Dramatic Interpretations (Section 4.2) -/

/-- An infinite sequence `seq : ℕ → Set H` of derivation states is a dramatic interpretation of `S`
if for every truth `M` of `S`, there exists `n` such that `seq k ∈ M` for all `k > n`
(Definition `def:dramatic-interp`, `main.tex:624-627`). -/
def IsDramaticInterp (seq : ℕ → Set H) : Prop :=
  (∀ k, S.IsState (seq k)) ∧ ∀ M : Thesis H, S.Holds M → ∃ n : ℕ, ∀ k > n, seq k ∈ M

/-- **Observation `observe:static_in_dramatic`** (`main.tex:631-633`):
1. If a dramatic interpretation eventually stabilizes at `seq n` (i.e., `seq k = seq n` for all
   `k > n`), then `seq n` is a static interpretation.
2. Conversely, if `T` is a static interpretation, then the constant sequence `fun _ ↦ T` is a
   dramatic interpretation. -/
theorem observe_static_in_dramatic :
    (∀ (seq : ℕ → Set H) (n : ℕ), S.IsDramaticInterp seq →
      (∀ k > n, seq k = seq n) → S.IsStaticInterp (seq n)) ∧
    (∀ T : Set H, S.IsStaticInterp T → S.IsDramaticInterp (fun _ ↦ T)) := by
  refine ⟨?_, ?_⟩
  · intro seq n hseq hstab
    refine ⟨hseq.1 n, fun M hM ↦ ?_⟩
    obtain ⟨m, hm⟩ := hseq.2 M hM
    have hgt_m : max m n + 1 > m := Nat.lt_succ_of_le (le_max_left m n)
    have hgt_n : max m n + 1 > n := Nat.lt_succ_of_le (le_max_right m n)
    rw [← hstab (max m n + 1) hgt_n]
    exact hm (max m n + 1) hgt_m
  · intro T hT
    exact ⟨fun _ ↦ hT.1, fun M hM ↦ ⟨0, fun _ _ ↦ hT.2 M hM⟩⟩

/-! ### 3. Irreducible Truth (Section 4.4) -/

/-- The irreducible truth of `S` exists if the set `S.staticInterps` of all static interpretations
is itself a truth (Definition `def:irreducible-truth`, `main.tex:745-751`). -/
def HasIrreducibleTruth : Prop :=
  S.Holds S.staticInterps

/-- **Observation `obs:irreducible-characterizes`** (`main.tex:753-769`): if the irreducible truth
exists, then a thesis `M` holds if and only if `S.staticInterps ⊆ M`. -/
theorem obs_irreducible_characterizes (hirr : S.HasIrreducibleTruth) (M : Thesis H) :
    S.Holds M ↔ S.staticInterps ⊆ M := by
  constructor
  · intro hM T hT
    exact hT.2 M hM
  · intro hsub
    exact S.holds_mono hsub hirr

/-- **Observation (Section 4.4, `main.tex:774-788`)**: if the irreducible truth exists, then a
sequence of derivation states `seq` is a dramatic interpretation iff there exists `n` such that
`seq k ∈ S.staticInterps` for all `k > n`. -/
theorem obs_irreducible_dramatic (hirr : S.HasIrreducibleTruth)
    (seq : ℕ → Set H) (hstates : ∀ k, S.IsState (seq k)) :
    S.IsDramaticInterp seq ↔ ∃ n : ℕ, ∀ k > n, seq k ∈ S.staticInterps := by
  constructor
  · intro hseq
    exact hseq.2 S.staticInterps hirr
  · rintro ⟨n, hn⟩
    refine ⟨hstates, fun M hM ↦ ⟨n, fun k hk ↦ ?_⟩⟩
    exact (S.obs_irreducible_characterizes hirr M).mp hM (hn k hk)

/-- **Observation `obs:finite-irreducible`** (`main.tex:790-808`): if the derivation graph is
finite, then the irreducible truth exists and equals the set of nodes in terminal (sink) SCCs. -/
theorem obs_finite_irreducible (hfin : {T : Set H | S.IsState T}.Finite) :
    S.HasIrreducibleTruth ∧ S.staticInterps = {T | S.InTerminalSCC T} := by
  have heq : S.staticInterps = {T | S.InTerminalSCC T} := by
    ext T
    exact S.theorem_static_sync_general T
  refine ⟨?_, heq⟩
  change S.Holds S.staticInterps
  rw [heq]
  exact S.holds_inTerminalSCC_of_finite hfin

/-! ### 4. General ω-Limit Interpretations (Section 4.3) -/

/-- Given a topological space `𝒮 ⊆ 2^H` containing all derivation states, `T : 𝒮` is an
`ω`-limit interpretation of `S` if every open set `U ⊆ 𝒮` containing `T` induces a true thesis
(Definition `def:omega-limit`, `main.tex:645-648`). -/
def IsOmegaLimit (𝒮 : Set (Set H)) [TopologicalSpace 𝒮] (T : 𝒮) : Prop :=
  ∀ U : Set 𝒮, IsOpen U → T ∈ U → S.Holds (Subtype.val '' U)

/-- **Observation (Section 4.3, `main.tex:677-679`, part 1 — uniqueness)**: in any Hausdorff space
`𝒮`, an `ω`-limit interpretation is unique if it exists. -/
theorem obs_omega_limit_unique {𝒮 : Set (Set H)} [TopologicalSpace 𝒮] [T2Space 𝒮]
    {T₁ T₂ : 𝒮} (h₁ : S.IsOmegaLimit 𝒮 T₁) (h₂ : S.IsOmegaLimit 𝒮 T₂) : T₁ = T₂ := by
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hT₁, hT₂, hdisj⟩ := t2_separation hne
  have hM₁ : S.Holds (Subtype.val '' U₁) := h₁ U₁ hU₁ hT₁
  have hM₂ : S.Holds (Subtype.val '' U₂) := h₂ U₂ hU₂ hT₂
  have hconj : S.Holds ((Subtype.val '' U₁) ∩ (Subtype.val '' U₂)) :=
    S.truth_conjunction hM₁ hM₂
  have hempty : (Subtype.val '' U₁) ∩ (Subtype.val '' U₂) = ∅ := by
    rw [← Set.image_inter Subtype.val_injective, hdisj.inter_eq, Set.image_empty]
  rw [hempty] at hconj
  exact S.not_holds_empty hconj

/-- Every entry of a dramatic interpretation is a derivation state. -/
theorem IsDramaticInterp.isState {S : NMFS H} {seq : ℕ → Set H}
    (hseq : S.IsDramaticInterp seq) (k : ℕ) : S.IsState (seq k) :=
  hseq.1 k

/-- **Observation (Section 4.3, `main.tex:677-679`, part 2 — convergence of dramatic
interpretations)**: if `T : 𝒮` is an `ω`-limit interpretation of `S`, then every dramatic
interpretation `seq` converges to `T` in `𝒮`. -/
theorem obs_omega_limit_dramatic_tendsto {𝒮 : Set (Set H)} [TopologicalSpace 𝒮]
    (h𝒮 : ∀ X, S.IsState X → X ∈ 𝒮) {T : 𝒮} (hT : S.IsOmegaLimit 𝒮 T)
    {seq : ℕ → Set H} (hseq : S.IsDramaticInterp seq) :
    Filter.Tendsto (fun k ↦ (⟨seq k, h𝒮 (seq k) (hseq.isState k)⟩ : 𝒮)) Filter.atTop (nhds T) := by
  rw [tendsto_nhds]
  intro U hU hTU
  obtain ⟨n, hn⟩ := hseq.2 (Subtype.val '' U) (hT U hU hTU)
  refine Filter.mem_atTop_sets.mpr ⟨n + 1, fun k hk ↦ ?_⟩
  obtain ⟨y, hyU, hyval⟩ := hn k (Nat.lt_of_succ_le hk)
  have heq : (⟨seq k, h𝒮 (seq k) (hseq.isState k)⟩ : 𝒮) = y := Subtype.ext hyval.symm
  simpa [heq] using hyU

end NMFS

/-! ### 5. Left/Right Example: Static Interpretation Without Irreducible Truth (`main.tex:716`) -/

/-- Ground atoms for the `Left`/`Right`/`X` example (`main.tex:716-726`). -/
inductive LeftRightAtom where
  /-- The nullary predicate `Left()`. -/
  | left
  /-- The nullary predicate `Right()`. -/
  | right
  /-- The unary predicate `X(z)` for `z : ℤ`. -/
  | xVal (z : ℤ)
  deriving DecidableEq

/-- The `Left`/`Right`/`X` nonmonotonic formal system (`main.tex:716-726`):
- `w_Left(T)`: puts `Left` iff `Right ∉ T`.
- `w_Right(T)`: puts `Right` iff `Left ∉ T`.
- `w_X(T)`: if no `X(_)` is in `T`, sets `X(1)` when `Right ∈ T` and `X(-1)` when `Left ∈ T`;
  for existing `X(z) ∈ T`, updates `z > 0` to `z + 1` and keeps `z < 0`. -/
noncomputable def leftRightNMFS : NMFS LeftRightAtom := by
  classical
  let wLeft : Set LeftRightAtom → Set LeftRightAtom := fun T ↦
    if LeftRightAtom.right ∉ T then insert .left T else T \ {.left}
  let wRight : Set LeftRightAtom → Set LeftRightAtom := fun T ↦
    if LeftRightAtom.left ∉ T then insert .right T else T \ {.right}
  let wX : Set LeftRightAtom → Set LeftRightAtom := fun T ↦
    {a ∈ T | ∀ z, a ≠ .xVal z} ∪
      {a | ∃ z, a = .xVal z ∧
        ((z = 1 ∧ (∀ u, .xVal u ∉ T) ∧ .right ∈ T) ∨
         (z = -1 ∧ (∀ u, .xVal u ∉ T) ∧ .left ∈ T) ∨
         (∃ u > 0, .xVal u ∈ T ∧ z = u + 1) ∨
         (z < 0 ∧ .xVal z ∈ T))}
  exact ⟨∅, {wLeft, wRight, wX}⟩

/-- **Example (`main.tex:716-726`)**: the `Left`/`Right` system possesses a static interpretation
`{Left, X(-1)}` (a fixpoint), yet has no irreducible truth because states in the `Right` branch
cannot reach any static interpretation. -/
theorem leftRight_static_without_irreducibleTruth :
    leftRightNMFS.IsStaticInterp {.left, .xVal (-1)} ∧ ¬ leftRightNMFS.HasIrreducibleTruth := by
  classical
  let wLeft : Set LeftRightAtom → Set LeftRightAtom := fun T ↦
    if LeftRightAtom.right ∉ T then insert .left T else T \ {.left}
  let wRight : Set LeftRightAtom → Set LeftRightAtom := fun T ↦
    if LeftRightAtom.left ∉ T then insert .right T else T \ {.right}
  let wX : Set LeftRightAtom → Set LeftRightAtom := fun T ↦
    {a ∈ T | ∀ z, a ≠ .xVal z} ∪
      {a | ∃ z, a = .xVal z ∧
        ((z = 1 ∧ (∀ u, .xVal u ∉ T) ∧ .right ∈ T) ∨
         (z = -1 ∧ (∀ u, .xVal u ∉ T) ∧ .left ∈ T) ∨
         (∃ u > 0, .xVal u ∈ T ∧ z = u + 1) ∨
         (z < 0 ∧ .xVal z ∈ T))}
  have hS : leftRightNMFS = ⟨∅, {wLeft, wRight, wX}⟩ := rfl
  have hwL : wLeft ∈ leftRightNMFS.rules := by rw [hS]; exact Or.inl rfl
  have hwR : wRight ∈ leftRightNMFS.rules := by rw [hS]; exact Or.inr (Or.inl rfl)
  have hwX : wX ∈ leftRightNMFS.rules := by rw [hS]; exact Or.inr (Or.inr rfl)
  let TLeft : Set LeftRightAtom := {.left, .xVal (-1)}
  have hstep1 : leftRightNMFS.Reachable leftRightNMFS.axioms {.left} := by
    have hr := leftRightNMFS.reachable_rule (T := (∅ : Set LeftRightAtom)) hwL
    have heq : wLeft ∅ = {.left} := by simp [wLeft]
    simpa [hS, heq] using hr
  have hstep2 : leftRightNMFS.Reachable {.left} TLeft := by
    have hr := leftRightNMFS.reachable_rule (T := ({.left} : Set LeftRightAtom)) hwX
    have heq : wX {.left} = TLeft := by
      ext a
      cases a with
      | left => simp [wX, TLeft]
      | right => simp [wX, TLeft]
      | xVal z =>
        simp only [wX, TLeft, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff, reduceCtorEq, false_or, LeftRightAtom.xVal.injEq,
          exists_eq_left', false_and, not_false_eq_true, implies_true, true_and, and_false,
          exists_false, or_false]
        tauto
    rwa [heq] at hr
  have hTLeft_state : leftRightNMFS.IsState TLeft :=
    leftRightNMFS.isState_iff_reachable.mpr (leftRightNMFS.reachable_trans hstep1 hstep2)
  have hTLeft_fix : leftRightNMFS.IsFixpoint TLeft := by
    refine ⟨hTLeft_state, fun w hw ↦ ?_⟩
    rw [hS] at hw
    rcases hw with rfl | rfl | rfl
    · ext a
      cases a <;> simp [wLeft, TLeft]
    · ext a
      cases a <;> simp [wRight, TLeft]
    · ext a
      cases a with
      | left => simp [wX, TLeft]
      | right => simp [wX, TLeft]
      | xVal z =>
        simp only [wX, TLeft, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff, reduceCtorEq, false_or, LeftRightAtom.xVal.injEq,
          exists_eq_left']
        constructor
        · rintro (⟨h, hne⟩ | h)
          · exact absurd rfl (hne z)
          · rcases h with ⟨_, _, hR⟩ | ⟨_, hno, _⟩ | ⟨u, hu, hu_eq, rfl⟩ | ⟨_, hz⟩
            · exact absurd hR (by simp)
            · exact absurd rfl (hno (-1))
            · subst hu_eq; omega
            · exact hz
        · intro hz
          subst hz
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num, rfl⟩)))
  have hstatic : leftRightNMFS.IsStaticInterp TLeft :=
    leftRightNMFS.obs_fixpoint_is_interpretation hTLeft_fix
  have hno_irr : ¬ leftRightNMFS.HasIrreducibleTruth := by
    intro hirr
    let TRight : Set LeftRightAtom := {.right, .xVal 1}
    have hr1 : leftRightNMFS.Reachable leftRightNMFS.axioms {.right} := by
      have hr := leftRightNMFS.reachable_rule (T := (∅ : Set LeftRightAtom)) hwR
      have heq : wRight ∅ = {.right} := by simp [wRight]
      simpa [hS, heq] using hr
    have hr2 : leftRightNMFS.Reachable {.right} TRight := by
      have hr := leftRightNMFS.reachable_rule (T := ({.right} : Set LeftRightAtom)) hwX
      have heq : wX {.right} = TRight := by
        ext a
        cases a with
        | left => simp [wX, TRight]
        | right => simp [wX, TRight]
        | xVal z =>
          simp only [wX, TRight, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff, reduceCtorEq, false_or, LeftRightAtom.xVal.injEq,
            exists_eq_left', false_and, not_false_eq_true, implies_true, true_and, and_false,
            exists_false, or_false]
          tauto
      rwa [heq] at hr
    have hTRight_state : leftRightNMFS.IsState TRight :=
      leftRightNMFS.isState_iff_reachable.mpr (leftRightNMFS.reachable_trans hr1 hr2)
    have hwX_right : ∀ n : ℤ, 1 ≤ n →
        wX ({.right, .xVal n} : Set LeftRightAtom) = {.right, .xVal (n + 1)} := by
      intro n hn
      ext a
      cases a with
      | left => simp [wX]
      | right => simp [wX]
      | xVal z =>
        constructor
        · rintro (⟨_, hne⟩ | ⟨z', hz', hcase⟩)
          · exact absurd rfl (hne z)
          · cases hz'
            rcases hcase with ⟨_, hno, _⟩ | ⟨_, _, hL⟩ | ⟨u, _, hu, rfl⟩ | ⟨hzlt, hzmem⟩
            · exact absurd (Or.inr rfl) (hno n)
            · simp at hL
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
                LeftRightAtom.xVal.injEq, false_or] at hu
              subst hu; exact Or.inr rfl
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
                LeftRightAtom.xVal.injEq, false_or] at hzmem
              omega
        · intro hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
            LeftRightAtom.xVal.injEq, false_or] at hz
          subst hz
          exact Or.inr ⟨n + 1, rfl, Or.inr (Or.inr (Or.inl ⟨n, by omega, Or.inr rfl, rfl⟩))⟩
    have hreach_right : ∀ (n₀ : ℤ), 1 ≤ n₀ →
        ∀ V, leftRightNMFS.Reachable {.right, .xVal n₀} V →
          ∃ m : ℤ, n₀ ≤ m ∧ V = {.right, .xVal m} := by
      intro n₀ hn₀ V hV
      refine leftRightNMFS.reachable_induction
        (motive := fun W _ ↦ ∃ m : ℤ, n₀ ≤ m ∧ W = {.right, .xVal m})
        ⟨n₀, le_rfl, rfl⟩ ?_ hV
      intro b c _ hstep ih
      rcases ih with ⟨m, hm, rfl⟩
      rcases leftRightNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
      rw [hS] at hw
      rcases hw with rfl | rfl | rfl
      · refine ⟨m, hm, ?_⟩; ext a; cases a <;> simp [wLeft]
      · refine ⟨m, hm, ?_⟩; ext a; cases a <;> simp [wRight]
      · exact ⟨m + 1, by omega, hwX_right m (by omega)⟩
    obtain ⟨U, hRU, hU_stay⟩ := leftRightNMFS.holds_iff.mp hirr TRight hTRight_state
    have hU_static : leftRightNMFS.IsStaticInterp U := hU_stay U (leftRightNMFS.reachable_refl U)
    obtain ⟨n, hn, hUeq⟩ := hreach_right 1 le_rfl U hRU
    have hU_sink := (leftRightNMFS.theorem_static_sync_general U).mp hU_static
    have hstepX : leftRightNMFS.Reachable U (wX U) := leftRightNMFS.reachable_rule hwX
    have hwXU_eq : wX U = {.right, .xVal (n + 1)} := hUeq ▸ hwX_right n hn
    have hback : leftRightNMFS.Reachable {.right, .xVal (n + 1)} U := by
      rw [← hwXU_eq]
      exact hU_sink.2 (wX U) hstepX
    obtain ⟨m, hm, hUm⟩ := hreach_right (n + 1) (by omega) U hback
    rw [hUeq] at hUm
    have hmem : LeftRightAtom.xVal n ∈ ({.right, .xVal m} : Set LeftRightAtom) := by
      rw [← hUm]; exact Or.inr rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
      LeftRightAtom.xVal.injEq, false_or] at hmem
    omega
  exact ⟨hstatic, hno_irr⟩

/-! ### 6. Typed Herbrand Base and Hausdorff Topology (`def:hausdorff`, `main.tex:652-675`) -/

/-- Argument value kinds in Definition `def:hausdorff` (`main.tex:654`): strings, integers,
or reals. -/
inductive ArgKind where
  /-- String argument. -/
  | str
  /-- Integer argument. -/
  | int
  /-- Real argument. -/
  | real
  deriving DecidableEq, Repr

/-- Typed argument values in a Herbrand base (Definition `def:hausdorff`, `main.tex:654`). -/
inductive TypedVal where
  /-- A string value. -/
  | str (s : String)
  /-- An integer value. -/
  | int (z : ℤ)
  /-- A real value. -/
  | real (x : ℝ)

/-- Kind of a typed argument value. -/
def TypedVal.kind : TypedVal → ArgKind
  | .str _ => .str
  | .int _ => .int
  | .real _ => .real

/-- Real-valued encoding `r` of typed values into `ℝ` (Definition `def:hausdorff`, `main.tex:656`):
strings and integers are injected into `ℕ ⊆ ℝ` via `Encodable.encode`, while reals map by the
identity. -/
def TypedVal.encodeReal : TypedVal → ℝ
  | .str s => (Encodable.encode (s.toList.map Char.toNat) : ℝ)
  | .int z => (Encodable.encode z : ℝ)
  | .real x => x

/-- On any fixed argument kind (no mixed types in a position), `TypedVal.encodeReal` is
injective (`main.tex:656`). -/
theorem TypedVal.encodeReal_injective_of_kind_eq {v₁ v₂ : TypedVal}
    (hk : v₁.kind = v₂.kind) (heq : v₁.encodeReal = v₂.encodeReal) : v₁ = v₂ := by
  cases v₁ <;> cases v₂ <;> simp only [TypedVal.kind, reduceCtorEq] at hk
  · simp only [TypedVal.encodeReal, Nat.cast_inj] at heq
    have hlist := Encodable.encode_injective heq
    have hchars : Function.Injective (List.map Char.toNat) :=
      List.map_injective_iff.mpr fun _ _ h ↦ Char.ext (UInt32.toNat_inj.mp h)
    exact congrArg TypedVal.str (String.ext (hchars hlist))
  · simp only [TypedVal.encodeReal, Nat.cast_inj] at heq
    exact congrArg TypedVal.int (Encodable.encode_injective heq)
  · exact congrArg TypedVal.real heq

/-- A Euclidean Herbrand embedding `ρ : H → ℝ^k` satisfying Definition `def:hausdorff`
(`main.tex:652-661`): injective on ground atoms, with coordinate `0` encoding predicate symbols
injectively as natural numbers so atoms of distinct predicates sit at Euclidean distance `≥ 1`. -/
structure HerbrandEmbedding (Pred : Type u) (H : Type v) (k : ℕ) where
  /-- Predicate symbol of each ground atom. -/
  predOf : H → Pred
  /-- Injection `r` from predicate symbols into `ℕ`. -/
  predCode : Pred ↪ ℕ
  /-- Embedding `ρ : H → ℝ^k` (with Euclidean metric `EuclideanSpace ℝ (Fin k)`). -/
  embed : H → EuclideanSpace ℝ (Fin k)
  /-- Injectivity of `ρ` on the Herbrand base `H`. -/
  embed_injective : Function.Injective embed
  /-- Dimension `k ≥ 1` (at least one coordinate for the predicate code). -/
  dim_pos : 0 < k
  /-- Coordinate `0` of `ρ(h)` is the natural-number code `r(predOf h)`. -/
  embed_zero : ∀ h, embed h ⟨0, dim_pos⟩ = (predCode (predOf h) : ℝ)

namespace HerbrandEmbedding

variable {Pred : Type u} {H : Type v} {k : ℕ} (E : HerbrandEmbedding Pred H k)

/-- Facts from distinct predicates remain at Euclidean distance `≥ 1` (`main.tex:675`). -/
theorem dist_ge_one_of_pred_ne {h₁ h₂ : H} (hne : E.predOf h₁ ≠ E.predOf h₂) :
    (1 : ℝ) ≤ dist (E.embed h₁) (E.embed h₂) := by
  have hcode_ne : E.predCode (E.predOf h₁) ≠ E.predCode (E.predOf h₂) :=
    fun h ↦ hne (E.predCode.injective h)
  have hcoord : |E.embed h₁ ⟨0, E.dim_pos⟩ - E.embed h₂ ⟨0, E.dim_pos⟩| ≤
      dist (E.embed h₁) (E.embed h₂) := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (E.embed h₁ - E.embed h₂) ⟨0, E.dim_pos⟩
  have hdiff_ge : (1 : ℝ) ≤ |(E.predCode (E.predOf h₁) : ℝ) - (E.predCode (E.predOf h₂) : ℝ)| := by
    have hne_z : (E.predCode (E.predOf h₁) : ℤ) ≠ (E.predCode (E.predOf h₂) : ℤ) :=
      Int.ofNat_inj.not.mpr hcode_ne
    have h1z : (1 : ℤ) ≤ |(E.predCode (E.predOf h₁) : ℤ) - (E.predCode (E.predOf h₂) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hne_z)
    exact_mod_cast h1z
  rw [E.embed_zero h₁, E.embed_zero h₂] at hcoord
  exact hdiff_ge.trans hcoord

end HerbrandEmbedding

/-- Canonical typed Herbrand base with fixed per-predicate arity and argument kinds
(Definition `def:hausdorff`, `main.tex:654-656`). -/
structure TypedHerbrandSchema (Pred : Type u) (maxArity : ℕ) where
  /-- Injection of predicate symbols into `ℕ`. -/
  predCode : Pred ↪ ℕ
  /-- Arity of each predicate (at most `maxArity`). -/
  arity : Pred → ℕ
  /-- Every predicate has arity `≤ maxArity`. -/
  arity_le : ∀ P, arity P ≤ maxArity
  /-- Argument kind at each position `i < arity P`. -/
  argKind : (P : Pred) → Fin (arity P) → ArgKind

/-- Ground atoms of a `TypedHerbrandSchema`: a predicate `P` together with well-typed arguments. -/
@[ext]
structure TypedAtom {Pred : Type u} {maxArity : ℕ}
    (schema : TypedHerbrandSchema Pred maxArity) where
  /-- Predicate symbol `P`. -/
  pred : Pred
  /-- Tuple of argument values. -/
  args : Fin (schema.arity pred) → TypedVal
  /-- Typing invariant: argument `i` has kind `schema.argKind pred i`. -/
  wellTyped : ∀ i, (args i).kind = schema.argKind pred i

/-- Canonical `HerbrandEmbedding` `ρ(P(v₁, ..., vₙ)) = (r(P), r(v₁), ..., r(vₙ), 0, ..., 0)` into
`ℝ^(maxArity + 1)` (Definition `def:hausdorff`, `main.tex:656`). -/
noncomputable def TypedHerbrandSchema.embedding {Pred : Type u} {maxArity : ℕ}
    (schema : TypedHerbrandSchema Pred maxArity) :
    HerbrandEmbedding Pred (TypedAtom schema) (maxArity + 1) where
  predOf a := a.pred
  predCode := schema.predCode
  embed a := (WithLp.equiv 2 (Fin (maxArity + 1) → ℝ)).symm fun i ↦
    if hi0 : i.1 = 0 then (schema.predCode a.pred : ℝ)
    else if hi : i.1 - 1 < schema.arity a.pred then (a.args ⟨i.1 - 1, hi⟩).encodeReal
    else 0
  dim_pos := Nat.succ_pos maxArity
  embed_zero a := by simp
  embed_injective := by
    intro a₁ a₂ heq
    have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin (maxArity + 1) → ℝ)) heq)
      ⟨0, Nat.succ_pos maxArity⟩
    simp only [Equiv.apply_symm_apply, ↓reduceDIte, Nat.cast_inj] at h0
    have hpred : a₁.pred = a₂.pred := schema.predCode.injective h0
    rcases a₁ with ⟨p₁, args₁, wt₁⟩
    rcases a₂ with ⟨p₂, args₂, wt₂⟩
    dsimp only at hpred
    subst hpred
    congr 1
    funext j
    have hj_lt : j.1 + 1 < maxArity + 1 :=
      Nat.succ_lt_succ (lt_of_lt_of_le j.2 (schema.arity_le p₁))
    have hj := congrFun (congrArg (WithLp.equiv 2 (Fin (maxArity + 1) → ℝ)) heq)
      ⟨j.1 + 1, hj_lt⟩
    simp only [Equiv.apply_symm_apply, Nat.succ_ne_zero, ↓reduceDIte,
      Nat.add_sub_cancel, j.2] at hj
    exact TypedVal.encodeReal_injective_of_kind_eq ((wt₁ j).trans (wt₂ j).symm) hj

/-- The space `𝒮 ⊆ 2^H` of subsets whose image under `ρ : H → ℝ^k` is compact
(Definition `def:hausdorff`, `main.tex:658-660`). -/
def CompactStates {H : Type u} {k : ℕ} (ρ : H → EuclideanSpace ℝ (Fin k)) : Set (Set H) :=
  {T : Set H | IsCompact (ρ '' T)}

/-- Membership characterization for `CompactStates`. -/
theorem mem_compactStates_iff {H : Type u} {k : ℕ} {ρ : H → EuclideanSpace ℝ (Fin k)}
    {T : Set H} : T ∈ CompactStates ρ ↔ IsCompact (ρ '' T) :=
  Iff.rfl

/-- Every finite set of ground atoms belongs to `CompactStates ρ` (`main.tex:675`). -/
theorem finite_mem_compactStates {H : Type u} {k : ℕ} {ρ : H → EuclideanSpace ℝ (Fin k)}
    {T : Set H} (hT : T.Finite) : T ∈ CompactStates ρ :=
  (hT.image ρ).isCompact

/-- Canonical map sending a compact state `T : CompactStates ρ` to `TopologicalSpace.Compacts`. -/
def CompactStates.toCompacts {H : Type u} {k : ℕ} {ρ : H → EuclideanSpace ℝ (Fin k)}
    (T : CompactStates ρ) : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin k)) :=
  ⟨ρ '' T.1, T.2⟩

/-- When `ρ` is injective, `CompactStates.toCompacts` is injective. -/
theorem CompactStates.toCompacts_injective {H : Type u} {k : ℕ}
    {ρ : H → EuclideanSpace ℝ (Fin k)} (hρ : Function.Injective ρ) :
    Function.Injective (CompactStates.toCompacts (ρ := ρ)) := by
  intro T₁ T₂ h
  apply Subtype.ext
  exact Set.image_injective.mpr hρ (congrArg TopologicalSpace.Compacts.carrier h)

/-- The Hausdorff extended metric space on `CompactStates ρ` induced from
`TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin k))` (Definition `def:hausdorff`,
`main.tex:658-660`). Being an `EMetricSpace`, it automatically carries a Hausdorff (`T2Space`)
topology and agrees with `Metric.hausdorffDist` on all nonempty compact states. -/
@[instance_reducible]
noncomputable def hausdorffEMetricSpace {H : Type u} {k : ℕ}
    {ρ : H → EuclideanSpace ℝ (Fin k)} (hρ : Function.Injective ρ) :
    EMetricSpace (CompactStates ρ) :=
  EMetricSpace.induced (CompactStates.toCompacts (ρ := ρ))
    (CompactStates.toCompacts_injective hρ) inferInstance

/-- Extended distance in `hausdorffEMetricSpace` equals `Metric.hausdorffEDist`. -/
theorem hausdorffEMetricSpace_edist {H : Type u} {k : ℕ}
    {ρ : H → EuclideanSpace ℝ (Fin k)} (hρ : Function.Injective ρ)
    (T₁ T₂ : CompactStates ρ) :
    @EDist.edist _ (hausdorffEMetricSpace hρ).toEDist T₁ T₂ =
      Metric.hausdorffEDist (ρ '' T₁.1) (ρ '' T₂.1) :=
  TopologicalSpace.Compacts.edist_eq

/-- For nonempty compact states, the Hausdorff extended distance is finite and equals
`ENNReal.ofReal (Metric.hausdorffDist (ρ '' T₁) (ρ '' T₂))` (Definition `def:hausdorff`,
`main.tex:659`). -/
theorem hausdorffEMetricSpace_edist_eq_ofReal {H : Type u} {k : ℕ}
    {ρ : H → EuclideanSpace ℝ (Fin k)} (hρ : Function.Injective ρ)
    {T₁ T₂ : CompactStates ρ} (h₁ : T₁.1.Nonempty) (h₂ : T₂.1.Nonempty) :
    @EDist.edist _ (hausdorffEMetricSpace hρ).toEDist T₁ T₂ =
      ENNReal.ofReal (Metric.hausdorffDist (ρ '' T₁.1) (ρ '' T₂.1)) := by
  rw [hausdorffEMetricSpace_edist]
  have hfin : Metric.hausdorffEDist (ρ '' T₁.1) (ρ '' T₂.1) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (h₁.image ρ) (h₂.image ρ) T₁.2.isBounded T₂.2.isBounded
  rw [Metric.hausdorffDist, ENNReal.ofReal_toReal hfin]

/-- Metric-ball characterization of `ω`-limit interpretations in the Hausdorff topology:
`T*` is an `ω`-limit interpretation iff for every `ε > 0`, the thesis of compact states within
Hausdorff extended distance `< ENNReal.ofReal ε` of `T*` holds. -/
theorem isOmegaLimit_hausdorff_iff {H : Type u} {k : ℕ} (S : NMFS H)
    {ρ : H → EuclideanSpace ℝ (Fin k)} (hρ : Function.Injective ρ)
    (Tstar : CompactStates ρ) :
    @NMFS.IsOmegaLimit _ S (CompactStates ρ)
      (hausdorffEMetricSpace hρ).toUniformSpace.toTopologicalSpace Tstar ↔
      ∀ ε : ℝ, 0 < ε →
        S.Holds {T : Set H | T ∈ CompactStates ρ ∧
          Metric.hausdorffEDist (ρ '' T) (ρ '' Tstar.1) < ENNReal.ofReal ε} := by
  let _ : EMetricSpace (CompactStates ρ) := hausdorffEMetricSpace hρ
  constructor
  · intro hlim ε hε
    have hopen : IsOpen (Metric.eball Tstar (ENNReal.ofReal ε)) := Metric.isOpen_eball
    have hmem : Tstar ∈ Metric.eball Tstar (ENNReal.ofReal ε) :=
      Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hε)
    refine S.holds_mono ?_ (hlim _ hopen hmem)
    rintro T ⟨Y, hYball, rfl⟩
    exact ⟨Y.2, by simpa [Metric.mem_eball, hausdorffEMetricSpace_edist] using hYball⟩
  · intro hball U hU hTU
    obtain ⟨r, hrpos, hrsub⟩ := EMetric.isOpen_iff.mp hU Tstar hTU
    obtain ⟨ε, hεpos, hεlt⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < r := by
      by_cases htop : r = ⊤
      · exact ⟨1, one_pos, by simp [htop]⟩
      · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hrpos.ne' htop
        refine ⟨r.toReal / 2, half_pos hr_pos, ?_⟩
        have hlt : ENNReal.ofReal (r.toReal / 2) < ENNReal.ofReal r.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (half_lt_self hr_pos)
        rwa [ENNReal.ofReal_toReal htop] at hlt
    refine S.holds_mono ?_ (hball ε hεpos)
    rintro T ⟨hT, hdist⟩
    refine ⟨⟨T, hT⟩, hrsub ?_, rfl⟩
    rw [Metric.mem_eball, hausdorffEMetricSpace_edist]
    exact hdist.trans hεlt

end Papers.arxiv_2606_02926
