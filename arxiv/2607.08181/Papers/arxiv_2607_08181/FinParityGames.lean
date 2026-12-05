module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite Parity Games: Positional Determinacy and Bounded Bad-Priority Visits

Proves Zielonka's positional determinacy theorem for finite parity games
(`finParityGame_determinacy`) together with the pigeonhole bounded-visit corollary
(`bounded_bad_prio_visits`): along any finite path consistent with a positional winning strategy
for player `p` in a finite parity game on `V`, between visits to strictly smaller priorities any
bad priority `d` occurs at most `Fintype.card V` times.

## Main definitions

* `FinParityGame`: finite-arena parity game (`owner : V → Bool`, `prio : V → ℕ`,
  `edge : V → V → Prop`, totality `hasEdge`).
* `FinParityGame.IsValidStrat`: positional strategy keeping play inside a trap set `W`.
* `FinParityGame.FollowsStrat`, `FinParityGame.WinsParity`: infinite plays consistent with a
  positional strategy and the standard min-priority parity winning condition (`false` = even,
  `true` = odd).

## Main results

* `finParityGame_determinacy`: every finite parity game partitions `V` into winning regions
  `W₀ ⊔ W₁` with positional winning strategies `σ₀` (for player `false`) and `σ₁` (for player
  `true`).
* `bounded_bad_prio_visits`: every finite path consistent with a positional winning strategy for
  player `p` whose vertices all have priority `≥ d` (where `d` is losing for `p`) visits priority
  `d` at most `Fintype.card V` times.
-/

public section

namespace Papers.arxiv_2607_08181

universe u

/-- A parity game arena on vertex type `V`, where `owner v = false` denotes Player 0 (Even) and
`owner v = true` denotes Player 1 (Odd), with min-priority winning condition. -/
structure FinParityGame (V : Type u) where
  /-- Vertex ownership: `false` for Player 0 (Even), `true` for Player 1 (Odd). -/
  owner : V → Bool
  /-- Nonnegative integer priority assigned to each vertex. -/
  prio : V → ℕ
  /-- Directed edge relation stored as a set of vertex pairs. -/
  edges : Set (V × V)
  /-- Totality of the transition graph (no dead ends). -/
  hasEdge : ∀ v : V, ∃ w : V, (v, w) ∈ edges

namespace FinParityGame

variable {V : Type u}

/-- Directed edge predicate `(u, v) ∈ G.edges`. -/
abbrev edge (G : FinParityGame V) (u v : V) : Prop :=
  (u, v) ∈ G.edges

/-- A positional strategy `σ` for player `p` is valid on `W` if `σ` chooses a valid edge staying
in `W` from every `p`-owned vertex in `W`, and every opponent edge from `W` stays in `W`. -/
def IsValidStrat (G : FinParityGame V) (p : Bool) (W : Set V) (σ : V → V) : Prop :=
  (∀ v ∈ W, G.owner v = p → G.edge v (σ v) ∧ σ v ∈ W) ∧
  (∀ v ∈ W, G.owner v ≠ p → ∀ w, G.edge v w → w ∈ W)

theorem isValidStrat_iff {G : FinParityGame V} {p : Bool} {W : Set V} {σ : V → V} :
    G.IsValidStrat p W σ ↔
      (∀ v ∈ W, G.owner v = p → G.edge v (σ v) ∧ σ v ∈ W) ∧
      (∀ v ∈ W, G.owner v ≠ p → ∀ w, G.edge v w → w ∈ W) :=
  Iff.rfl

/-- An infinite play `π : ℕ → V` follows edges of `G` and agrees with `σ` on `p`-owned vertices. -/
def FollowsStrat (G : FinParityGame V) (p : Bool) (σ : V → V) (π : ℕ → V) : Prop :=
  ∀ n : ℕ, G.edge (π n) (π (n + 1)) ∧ (G.owner (π n) = p → π (n + 1) = σ (π n))

theorem followsStrat_iff {G : FinParityGame V} {p : Bool} {σ : V → V} {π : ℕ → V} :
    G.FollowsStrat p σ π ↔
      ∀ n : ℕ, G.edge (π n) (π (n + 1)) ∧ (G.owner (π n) = p → π (n + 1) = σ (π n)) :=
  Iff.rfl

/-- Standard min-priority parity winning condition for player `p` (`false` = even, `true` = odd). -/
def WinsParity (G : FinParityGame V) (p : Bool) (π : ℕ → V) : Prop :=
  ∃ d : ℕ, d % 2 = (if p then 1 else 0) ∧
    (∀ N : ℕ, ∃ n ≥ N, G.prio (π n) = d) ∧
    (∃ N : ℕ, ∀ n ≥ N, d ≤ G.prio (π n))

theorem winsParity_iff {G : FinParityGame V} {p : Bool} {π : ℕ → V} :
    G.WinsParity p π ↔
      ∃ d : ℕ, d % 2 = (if p then 1 else 0) ∧
        (∀ N : ℕ, ∃ n ≥ N, G.prio (π n) = d) ∧
        (∃ N : ℕ, ∀ n ≥ N, d ≤ G.prio (π n)) :=
  Iff.rfl

theorem winsParity_shift (G : FinParityGame V) (p : Bool) (π : ℕ → V) (k : ℕ) :
    G.WinsParity p (fun n ↦ π (n + k)) ↔ G.WinsParity p π := by
  constructor
  · rintro ⟨d, hpar, hinf, N, hge⟩
    refine ⟨d, hpar, fun M ↦ ?_, N + k, fun n hn ↦ ?_⟩
    · obtain ⟨m, hm, hpm⟩ := hinf M
      exact ⟨m + k, by omega, hpm⟩
    · have h1 := hge (n - k) (by omega)
      dsimp only at h1
      have heq : n - k + k = n := by omega
      rwa [heq] at h1
  · rintro ⟨d, hpar, hinf, N, hge⟩
    refine ⟨d, hpar, fun M ↦ ?_, N, fun n hn ↦ hge (n + k) (by omega)⟩
    obtain ⟨m, hm, hpm⟩ := hinf (M + k)
    have heq : m - k + k = m := by omega
    refine ⟨m - k, by omega, ?_⟩
    dsimp only
    rwa [heq]

theorem minInfPrio_unique {G : FinParityGame V} {π : ℕ → V} {d₁ d₂ : ℕ}
    (hinf1 : ∀ N, ∃ n ≥ N, G.prio (π n) = d₁) (hge1 : ∃ N, ∀ n ≥ N, d₁ ≤ G.prio (π n))
    (hinf2 : ∀ N, ∃ n ≥ N, G.prio (π n) = d₂) (hge2 : ∃ N, ∀ n ≥ N, d₂ ≤ G.prio (π n)) :
    d₁ = d₂ := by
  obtain ⟨N₁, hN₁⟩ := hge1
  obtain ⟨N₂, hN₂⟩ := hge2
  obtain ⟨n₁, hn₁, hp₁⟩ := hinf1 N₂
  obtain ⟨n₂, hn₂, hp₂⟩ := hinf2 N₁
  have h1 : d₂ ≤ d₁ := hp₁ ▸ hN₂ n₁ hn₁
  have h2 : d₁ ≤ d₂ := hp₂ ▸ hN₁ n₂ hn₂
  omega

theorem not_winsParity_both {G : FinParityGame V} {π : ℕ → V} :
    ¬ (G.WinsParity false π ∧ G.WinsParity true π) := by
  rintro ⟨⟨d₁, hpar1, hinf1, hge1⟩, ⟨d₂, hpar2, hinf2, hge2⟩⟩
  have heq := minInfPrio_unique hinf1 hge1 hinf2 hge2
  subst heq
  simp at hpar1 hpar2
  omega

theorem mem_of_isValidStrat {G : FinParityGame V} {p : Bool} {W : Set V} {σ : V → V}
    (hval : G.IsValidStrat p W σ) {π : ℕ → V} (h0 : π 0 ∈ W)
    (hfol : G.FollowsStrat p σ π) (n : ℕ) : π n ∈ W := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨hedge, hst⟩ := hfol n
    by_cases hown : G.owner (π n) = p
    · rw [hst hown]; exact (hval.1 (π n) ih hown).2
    · exact hval.2 (π n) ih hown (π (n + 1)) hedge

/-! ### Finite-Subgame Attractor and Zielonka Recursion -/

private def IsSubgame (G : FinParityGame V) (A : Finset V) : Prop :=
  ∀ v ∈ A, ∃ w ∈ A, G.edge v w

private def IsSubValidStrat (G : FinParityGame V) (A : Finset V) (p : Bool)
    (W : Finset V) (σ : V → V) : Prop :=
  W ⊆ A ∧
  (∀ v ∈ W, G.owner v = p → G.edge v (σ v) ∧ σ v ∈ W) ∧
  (∀ v ∈ W, G.owner v ≠ p → ∀ w ∈ A, G.edge v w → w ∈ W)

private def FollowsIn (G : FinParityGame V) (A : Finset V) (p : Bool)
    (σ : V → V) (π : ℕ → V) : Prop :=
  (∀ n : ℕ, π n ∈ A) ∧ G.FollowsStrat p σ π

private lemma sub_mem_of_valid {G : FinParityGame V} {A W : Finset V} {p : Bool} {σ : V → V}
    (hval : IsSubValidStrat G A p W σ) {π : ℕ → V} (h0 : π 0 ∈ W)
    (hfol : FollowsIn G A p σ π) (n : ℕ) : π n ∈ W := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨hedge, hst⟩ := hfol.2 n
    by_cases hown : G.owner (π n) = p
    · rw [hst hown]; exact (hval.2.1 (π n) ih hown).2
    · exact hval.2.2 (π n) ih hown (π (n + 1)) (hfol.1 (n + 1)) hedge

private noncomputable def attrStep (G : FinParityGame V) (A : Finset V) (p : Bool)
    (S : Finset V) : Finset V := by
  classical
  exact S ∪ A.filter fun v ↦
    (G.owner v = p ∧ ∃ w ∈ S, G.edge v w) ∨
    (G.owner v ≠ p ∧ ∀ w ∈ A, G.edge v w → w ∈ S)

private noncomputable def attrSeq (G : FinParityGame V) (A : Finset V) (p : Bool)
    (T : Finset V) : ℕ → Finset V
  | 0 => T
  | k + 1 => attrStep G A p (attrSeq G A p T k)

private lemma attrStep_subset_self {G : FinParityGame V} {A S : Finset V} {p : Bool} :
    S ⊆ attrStep G A p S := by
  classical
  intro v hv
  simp [attrStep, hv]

private lemma attrStep_subset_A {G : FinParityGame V} {A S : Finset V} {p : Bool}
    (hS : S ⊆ A) : attrStep G A p S ⊆ A := by
  classical
  intro v hv
  simp only [attrStep, Finset.mem_union, Finset.mem_filter] at hv
  rcases hv with hvS | ⟨hvA, _⟩
  · exact hS hvS
  · exact hvA

private lemma attrSeq_mono {G : FinParityGame V} {A T : Finset V} {p : Bool} :
    ∀ k : ℕ, attrSeq G A p T k ⊆ attrSeq G A p T (k + 1) :=
  fun _ ↦ attrStep_subset_self

private lemma attrSeq_subset_of_le {G : FinParityGame V} {A T : Finset V} {p : Bool}
    {j k : ℕ} (h : j ≤ k) : attrSeq G A p T j ⊆ attrSeq G A p T k := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj; exact Finset.Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (attrSeq_mono k)

private lemma attrSeq_subset_A {G : FinParityGame V} {A T : Finset V} {p : Bool}
    (hT : T ⊆ A) : ∀ k : ℕ, attrSeq G A p T k ⊆ A
  | 0 => hT
  | k + 1 => attrStep_subset_A (attrSeq_subset_A hT k)

private lemma attrStep_idem_of_eq {G : FinParityGame V} {A T : Finset V} {p : Bool} {k : ℕ}
    (heq : attrSeq G A p T (k + 1) = attrSeq G A p T k) :
    ∀ m ≥ k, attrSeq G A p T m = attrSeq G A p T k := by
  intro m hm
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hm
    subst hk; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · change attrStep G A p (attrSeq G A p T m) = _
      rw [ih (Nat.lt_succ_iff.mp hlt)]
      exact heq

private lemma attrSeq_stabilizes {G : FinParityGame V} {A T : Finset V} {p : Bool}
    (hT : T ⊆ A) : attrStep G A p (attrSeq G A p T A.card) = attrSeq G A p T A.card := by
  by_contra hne
  have hstrict : ∀ k ≤ A.card, (attrSeq G A p T k).card < (attrSeq G A p T (k + 1)).card := by
    intro k hk
    have hsub := attrSeq_mono (G := G) (A := A) (T := T) (p := p) k
    have hne_k : attrSeq G A p T (k + 1) ≠ attrSeq G A p T k := by
      intro heq
      have h1 := attrStep_idem_of_eq heq A.card hk
      have h2 := attrStep_idem_of_eq heq (A.card + 1) (Nat.le_succ_of_le hk)
      exact hne (h2.trans h1.symm)
    have hssub : attrSeq G A p T k ⊂ attrSeq G A p T (k + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_k.symm⟩
    exact Finset.card_lt_card hssub
  have hgrow : ∀ k ≤ A.card + 1, k ≤ (attrSeq G A p T k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hstrict k (by omega)
      omega
  have hcard_le : (attrSeq G A p T (A.card + 1)).card ≤ A.card :=
    Finset.card_le_card (attrSeq_subset_A hT (A.card + 1))
  have hge := hgrow (A.card + 1) (le_refl _)
  omega

/-- Finite attractor summary: `U = Attr_A(p, T)` with positional attractor strategy `τ` forcing
any `τ`-consistent play in `A` starting in `U` to reach `T` within `A.card` steps, while `A \ U`
is a closed subgame and a `p`-trap (so `p` has no edges from `A \ U` into `U`). -/
private lemma exists_attractor [DecidableEq V] {G : FinParityGame V} {A T : Finset V} {p : Bool}
    (hsub : IsSubgame G A) (hT : T ⊆ A) :
    ∃ (U : Finset V) (τ : V → V),
      T ⊆ U ∧ U ⊆ A ∧
      IsSubgame G (A \ U) ∧
      (∀ v ∈ A \ U, G.owner v = p → ∀ w ∈ A, G.edge v w → w ∈ A \ U) ∧
      (∀ v ∈ U \ T, G.owner v = p → G.edge v (τ v) ∧ τ v ∈ U) ∧
      (∀ v ∈ U \ T, G.owner v ≠ p → ∀ w ∈ A, G.edge v w → w ∈ U) ∧
      (∀ π : ℕ → V, (∀ n, π n ∈ A) →
        (∀ n, G.edge (π n) (π (n + 1)) ∧ (π n ∈ U \ T → G.owner (π n) = p → π (n + 1) = τ (π n))) →
        π 0 ∈ U → ∃ k ≤ A.card, π k ∈ T ∧ ∀ j < k, π j ∈ U \ T) := by
  classical
  let U := attrSeq G A p T A.card
  have hTU : T ⊆ U := attrSeq_subset_of_le (Nat.zero_le A.card)
  have hUA : U ⊆ A := attrSeq_subset_A hT A.card
  have hfix : attrStep G A p U = U := attrSeq_stabilizes hT
  have hrank : ∀ v ∈ U, ∃ k ≤ A.card, v ∈ attrSeq G A p T k := fun v hv ↦ ⟨A.card, le_refl _, hv⟩
  let rk : V → ℕ := fun v ↦
    if h : ∃ k, v ∈ attrSeq G A p T k then Nat.find h else 0
  have hrk_mem : ∀ v ∈ U, v ∈ attrSeq G A p T (rk v) := by
    intro v hv
    have hex : ∃ k, v ∈ attrSeq G A p T k := ⟨A.card, hv⟩
    simp only [rk, hex, ↓reduceDIte]
    exact Nat.find_spec hex
  have hrk_le : ∀ v ∈ U, rk v ≤ A.card := by
    intro v hv
    have hex : ∃ k, v ∈ attrSeq G A p T k := ⟨A.card, hv⟩
    simp only [rk, hex, ↓reduceDIte]
    exact Nat.find_min' hex hv
  have hrk_pos : ∀ v ∈ U \ T, 0 < rk v := by
    intro v hv
    obtain ⟨hvU, hvT⟩ := Finset.mem_sdiff.mp hv
    by_contra h0
    have hr0 : rk v = 0 := by omega
    have hm := hrk_mem v hvU
    rw [hr0] at hm
    exact hvT hm
  have hrk_step : ∀ v ∈ U \ T,
      (G.owner v = p ∧ ∃ w ∈ attrSeq G A p T (rk v - 1), G.edge v w) ∨
      (G.owner v ≠ p ∧ ∀ w ∈ A, G.edge v w → w ∈ attrSeq G A p T (rk v - 1)) := by
    intro v hv
    obtain ⟨hvU, _⟩ := Finset.mem_sdiff.mp hv
    have hpos := hrk_pos v hv
    have hex : ∃ k, v ∈ attrSeq G A p T k := ⟨A.card, hvU⟩
    have hm := hrk_mem v hvU
    have hnot : v ∉ attrSeq G A p T (rk v - 1) := by
      have hlt : rk v - 1 < rk v := by omega
      simp only [rk, hex, ↓reduceDIte] at hlt ⊢
      exact Nat.find_min hex hlt
    have heq : rk v = (rk v - 1) + 1 := by omega
    rw [heq] at hm
    simp only [attrSeq, attrStep, Finset.mem_union, Finset.mem_filter] at hm
    rcases hm with hm_prev | ⟨_, hcond⟩
    · exact False.elim (hnot hm_prev)
    · exact hcond
  let τ : V → V := fun v ↦
    if h : ∃ w ∈ attrSeq G A p T (rk v - 1), G.edge v w then Classical.choose h else v
  have hτ_spec : ∀ v ∈ U \ T, G.owner v = p →
      τ v ∈ attrSeq G A p T (rk v - 1) ∧ G.edge v (τ v) := by
    intro v hv hown
    rcases hrk_step v hv with ⟨_, hex⟩ | ⟨hne, _⟩
    · simp only [τ, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    · exact False.elim (hne hown)
  have htrap_p : ∀ v ∈ A \ U, G.owner v = p → ∀ w ∈ A, G.edge v w → w ∈ A \ U := by
    intro v hv hown w hwA hedge
    obtain ⟨hvA, hvU⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨hwA, fun hwU ↦ hvU ?_⟩
    rw [← hfix]
    simp only [attrStep, Finset.mem_union, Finset.mem_filter]
    exact Or.inr ⟨hvA, Or.inl ⟨hown, w, hwU, hedge⟩⟩
  have hsub_compl : IsSubgame G (A \ U) := by
    intro v hv
    obtain ⟨hvA, hvU⟩ := Finset.mem_sdiff.mp hv
    by_cases hown : G.owner v = p
    · obtain ⟨w, hwA, hedge⟩ := hsub v hvA
      exact ⟨w, htrap_p v hv hown w hwA hedge, hedge⟩
    · by_contra hno
      push Not at hno
      apply hvU
      rw [← hfix]
      simp only [attrStep, Finset.mem_union, Finset.mem_filter]
      refine Or.inr ⟨hvA, Or.inr ⟨hown, fun w hwA hedge ↦ ?_⟩⟩
      by_contra hwU
      exact hno w (Finset.mem_sdiff.mpr ⟨hwA, hwU⟩) hedge
  refine ⟨U, τ, hTU, hUA, hsub_compl, htrap_p, ?_, ?_, ?_⟩
  · intro v hv hown
    obtain ⟨hm, hedge⟩ := hτ_spec v hv hown
    have hvU := (Finset.mem_sdiff.mp hv).1
    exact ⟨hedge, attrSeq_subset_of_le (by have := hrk_le v hvU; omega) hm⟩
  · intro v hv hown w hwA hedge
    rcases hrk_step v hv with ⟨heq, _⟩ | ⟨_, hall⟩
    · exact False.elim (hown heq)
    · have hvU := (Finset.mem_sdiff.mp hv).1
      exact attrSeq_subset_of_le (by have := hrk_le v hvU; omega) (hall w hwA hedge)
  · intro π hπA hπstep hπ0
    -- Well-founded descent on `rk (π n)` along `π`.
    have hdesc : ∀ r : ℕ, ∀ n : ℕ, π n ∈ U → rk (π n) ≤ r →
        ∃ d ≤ r, π (n + d) ∈ T ∧ ∀ j < d, π (n + j) ∈ U \ T := by
      intro r
      induction r with
      | zero =>
        intro n hnU hr0
        have hr_eq : rk (π n) = 0 := Nat.eq_zero_of_le_zero hr0
        have hm := hrk_mem (π n) hnU
        rw [hr_eq] at hm
        exact ⟨0, le_refl _, hm, fun j hj ↦ by omega⟩
      | succ r ih =>
        intro n hnU hrle
        by_cases hT_now : π n ∈ T
        · exact ⟨0, Nat.zero_le _, hT_now, fun j hj ↦ by omega⟩
        · have hUT : π n ∈ U \ T := Finset.mem_sdiff.mpr ⟨hnU, hT_now⟩
          have hpos := hrk_pos (π n) hUT
          obtain ⟨hedge, hst⟩ := hπstep n
          have hnext_mem : π (n + 1) ∈ attrSeq G A p T (rk (π n) - 1) := by
            by_cases hown : G.owner (π n) = p
            · rw [hst hUT hown]
              exact (hτ_spec (π n) hUT hown).1
            · rcases hrk_step (π n) hUT with ⟨heq, _⟩ | ⟨_, hall⟩
              · exact False.elim (hown heq)
              · exact hall (π (n + 1)) (hπA (n + 1)) hedge
          have hnext_U : π (n + 1) ∈ U :=
            attrSeq_subset_of_le (by have := hrk_le (π n) hnU; omega) hnext_mem
          have hnext_rk : rk (π (n + 1)) ≤ r := by
            have hex : ∃ k, π (n + 1) ∈ attrSeq G A p T k := ⟨A.card, hnext_U⟩
            have hle' : rk (π (n + 1)) ≤ rk (π n) - 1 := by
              simp only [rk, hex, ↓reduceDIte]
              exact Nat.find_min' hex hnext_mem
            omega
          obtain ⟨d, hd, hdT, hdUT⟩ := ih (n + 1) hnext_U hnext_rk
          have hadd : n + (d + 1) = n + 1 + d := by omega
          refine ⟨d + 1, by omega, by rwa [hadd], fun j hj ↦ ?_⟩
          cases j with
          | zero => simpa using hUT
          | succ j =>
            have h1 := hdUT j (by omega)
            have hj_eq : n + (j + 1) = n + 1 + j := by omega
            rwa [hj_eq]
    obtain ⟨d, hd, hdT, hdUT⟩ := hdesc A.card 0 hπ0 (hrk_le (π 0) hπ0)
    exact ⟨d, hd, by simpa using hdT, fun j hj ↦ by simpa using hdUT j hj⟩

/-- Zielonka's positional determinacy theorem on any finite subgame `A`. -/
private lemma subgame_determinacy [DecidableEq V] (G : FinParityGame V) :
    ∀ (n : ℕ) (A : Finset V), A.card ≤ n → IsSubgame G A →
      ∃ (W₀ W₁ : Finset V) (σ₀ σ₁ : V → V),
        W₀ ∪ W₁ = A ∧ Disjoint W₀ W₁ ∧
        IsSubValidStrat G A false W₀ σ₀ ∧
        (∀ π, π 0 ∈ W₀ → FollowsIn G A false σ₀ π → G.WinsParity false π) ∧
        IsSubValidStrat G A true W₁ σ₁ ∧
        (∀ π, π 0 ∈ W₁ → FollowsIn G A true σ₁ π → G.WinsParity true π) := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA _
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    subst hA0
    refine ⟨∅, ∅, id, id, rfl, Finset.disjoint_empty_left _,
      ⟨Finset.Subset.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      ⟨Finset.Subset.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | succ n ih =>
    intro A hA hsub
    by_cases hAne : A.Nonempty
    · -- General player-indexed helper step: `d` = min priority in `A`, `p` = winner of `d`.
      let d := (A.image G.prio).min' (hAne.image G.prio)
      have hd_le : ∀ v ∈ A, d ≤ G.prio v := fun v hv ↦
        Finset.min'_le _ _ (Finset.mem_image_of_mem G.prio hv)
      have hd_ex : ∃ v ∈ A, G.prio v = d :=
        Finset.mem_image.mp (Finset.min'_mem _ (hAne.image G.prio))
      let p : Bool := decide (d % 2 = 1)
      have hp_par : d % 2 = if p then 1 else 0 := by
        dsimp only [p]
        by_cases h1 : d % 2 = 1
        · simp [h1]
        · have h0 : d % 2 = 0 := by omega
          simp [h0]
      let q : Bool := !p
      let D : Finset V := A.filter (fun v ↦ G.prio v = d)
      have hDA : D ⊆ A := Finset.filter_subset _ _
      have hDne : D.Nonempty := by
        obtain ⟨v, hvA, hvp⟩ := hd_ex
        exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hvp⟩⟩
      obtain ⟨U, τU, hDU, hUA, hsubA', htrap_p_A', hτU_p, hτU_q, hτU_reach⟩ :=
        exists_attractor hsub hDA
      let A' := A \ U
      have hA'_card : A'.card ≤ n := by
        have hUne : U.Nonempty := hDne.mono hDU
        have hpos : 0 < U.card := Finset.card_pos.mpr hUne
        have hsdiff : A'.card = A.card - U.card := Finset.card_sdiff_of_subset hUA
        omega
      -- Helper to unpack IH in `(p, q)` order.
      have hIH : ∀ (B : Finset V), B.card ≤ n → IsSubgame G B →
          ∃ (Wp Wq : Finset V) (σp σq : V → V),
            Wp ∪ Wq = B ∧ Disjoint Wp Wq ∧
            IsSubValidStrat G B p Wp σp ∧
            (∀ π, π 0 ∈ Wp → FollowsIn G B p σp π → G.WinsParity p π) ∧
            IsSubValidStrat G B q Wq σq ∧
            (∀ π, π 0 ∈ Wq → FollowsIn G B q σq π → G.WinsParity q π) := by
        intro B hB hsubB
        obtain ⟨W0, W1, s0, s1, hun, hdis, hv0, hw0, hv1, hw1⟩ := ih B hB hsubB
        cases hp : p
        · simp only [q, hp, Bool.not_false]
          exact ⟨W0, W1, s0, s1, hun, hdis, hv0, hw0, hv1, hw1⟩
        · simp only [q, hp, Bool.not_true]
          exact ⟨W1, W0, s1, s0, by rw [Finset.union_comm]; exact hun, hdis.symm,
            hv1, hw1, hv0, hw0⟩
      -- Helper to repack `(p, q)` result into `(false, true)`.
      have hPack : ∀ (Wp Wq : Finset V) (σp σq : V → V),
          Wp ∪ Wq = A → Disjoint Wp Wq →
          IsSubValidStrat G A p Wp σp →
          (∀ π, π 0 ∈ Wp → FollowsIn G A p σp π → G.WinsParity p π) →
          IsSubValidStrat G A q Wq σq →
          (∀ π, π 0 ∈ Wq → FollowsIn G A q σq π → G.WinsParity q π) →
          ∃ (W₀ W₁ : Finset V) (σ₀ σ₁ : V → V),
            W₀ ∪ W₁ = A ∧ Disjoint W₀ W₁ ∧
            IsSubValidStrat G A false W₀ σ₀ ∧
            (∀ π, π 0 ∈ W₀ → FollowsIn G A false σ₀ π → G.WinsParity false π) ∧
            IsSubValidStrat G A true W₁ σ₁ ∧
            (∀ π, π 0 ∈ W₁ → FollowsIn G A true σ₁ π → G.WinsParity true π) := by
        intro Wp Wq σp σq hun hdis hvp hwp hvq hwq
        cases hp : p
        · simp only [q, hp, Bool.not_false] at hvp hwp hvq hwq
          exact ⟨Wp, Wq, σp, σq, hun, hdis, hvp, hwp, hvq, hwq⟩
        · simp only [q, hp, Bool.not_true] at hvp hwp hvq hwq
          exact ⟨Wq, Wp, σq, σp, by rw [Finset.union_comm]; exact hun, hdis.symm,
            hvq, hwq, hvp, hwp⟩
      obtain ⟨Wp', Wq', σp', σq', hun', hdis', hvp', hwp', hvq', hwq'⟩ :=
        hIH A' hA'_card hsubA'
      by_cases hWq'_empty : Wq' = ∅
      · -- Case 1: `Wq' = ∅`, so player `p` wins all of `A`.
        have hWp'_eq : Wp' = A' := by simpa [hWq'_empty] using hun'
        let σp : V → V := fun v ↦
          if v ∈ A' then σp' v
          else if v ∈ U \ D then τU v
          else if h : ∃ w ∈ A, G.edge v w then Classical.choose h else v
        have hvp : IsSubValidStrat G A p A σp := by
          refine ⟨Finset.Subset.rfl, fun v hvA hown ↦ ?_, fun _ _ _ w hwA _ ↦ hwA⟩
          by_cases hvA' : v ∈ A'
          · simp only [σp, hvA', ↓reduceIte]
            have hvWp' : v ∈ Wp' := hWp'_eq ▸ hvA'
            obtain ⟨hedge, hmem⟩ := hvp'.2.1 v hvWp' hown
            exact ⟨hedge, (Finset.sdiff_subset (hvp'.1 hmem))⟩
          · have hvU : v ∈ U := by
              by_contra hnot; exact hvA' (Finset.mem_sdiff.mpr ⟨hvA, hnot⟩)
            by_cases hvD : v ∈ D
            · have hnotUD : v ∉ U \ D := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hvD
              have hex : ∃ w ∈ A, G.edge v w := hsub v hvA
              simp only [σp, hvA', ↓reduceIte, hnotUD, hex, ↓reduceDIte]
              have hsp := Classical.choose_spec hex
              exact ⟨hsp.2, hsp.1⟩
            · have hvUD : v ∈ U \ D := Finset.mem_sdiff.mpr ⟨hvU, hvD⟩
              simp only [σp, hvA', ↓reduceIte, hvUD]
              obtain ⟨hedge, hmU⟩ := hτU_p v hvUD hown
              exact ⟨hedge, hUA hmU⟩
        have hwp : ∀ π, π 0 ∈ A → FollowsIn G A p σp π → G.WinsParity p π := by
          intro π _ hfol
          by_cases hinfD : ∀ N : ℕ, ∃ k ≥ N, π k ∈ D
          · refine ⟨d, hp_par, fun N ↦ ?_, 0, fun n _ ↦ hd_le (π n) (hfol.1 n)⟩
            obtain ⟨k, hk, hkD⟩ := hinfD N
            exact ⟨k, hk, (Finset.mem_filter.mp hkD).2⟩
          · push Not at hinfD
            obtain ⟨N, hnoD⟩ := hinfD
            -- For all `n ≥ N`, `π n ∉ U` (otherwise `τU` forces a hit of `D`!).
            have hnotU : ∀ n ≥ N, π n ∉ U := by
              intro n hn hnU
              let π' : ℕ → V := fun j ↦ π (n + j)
              have hπ'step : ∀ j, G.edge (π' j) (π' (j + 1)) ∧
                  (π' j ∈ U \ D → G.owner (π' j) = p → π' (j + 1) = τU (π' j)) := by
                intro j
                obtain ⟨hedge, hst⟩ := hfol.2 (n + j)
                refine ⟨hedge, fun hUD hown ↦ ?_⟩
                change π (n + j) ∈ U \ D at hUD
                have hnotA' : π (n + j) ∉ A' := fun hm ↦
                  (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp hUD).1
                have heq := hst hown
                simp only [σp, hnotA', ↓reduceIte, hUD] at heq
                exact heq
              obtain ⟨k, _, hkD, _⟩ := hτU_reach π' (fun j ↦ hfol.1 (n + j)) hπ'step hnU
              exact hnoD (n + k) (by omega) hkD
            -- So the shifted play `fun j ↦ π (j + N)` stays inside `A'` following `σp'`.
            let πs : ℕ → V := fun j ↦ π (j + N)
            have hπs_in : ∀ j, πs j ∈ A' := fun j ↦
              Finset.mem_sdiff.mpr ⟨hfol.1 (j + N), hnotU (j + N) (by omega)⟩
            have hπs_fol : FollowsIn G A' p σp' πs := by
              refine ⟨hπs_in, fun j ↦ ?_⟩
              obtain ⟨hedge, hst⟩ := hfol.2 (j + N)
              refine ⟨by simpa [πs, Nat.add_assoc, Nat.add_comm 1 N] using hedge, fun hown ↦ ?_⟩
              have heq := hst hown
              have hmemA' : π (j + N) ∈ A' := hπs_in j
              simp only [σp, hmemA', ↓reduceIte] at heq
              simpa [πs, Nat.add_assoc, Nat.add_comm 1 N] using heq
            have hwin_s : G.WinsParity p πs := hwp' πs (hWp'_eq ▸ hπs_in 0) hπs_fol
            exact (winsParity_shift G p π N).mp hwin_s
        exact hPack A ∅ σp id (Finset.union_empty A) (Finset.disjoint_empty_right A) hvp hwp
          ⟨Finset.empty_subset A, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
            fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
          (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
      · -- Case 2: `Wq'.Nonempty`. Compute `B = Attr_A(q, Wq')` and recurse on `A \ B`.
        have hWq'ne : Wq'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWq'_empty
        have hWq'A : Wq' ⊆ A := hvq'.1.trans Finset.sdiff_subset
        obtain ⟨B, τB, hWq'B, hBA, hsubA'', htrap_q_A'', hτB_q, hτB_p, hτB_reach⟩ :=
          exists_attractor (p := q) hsub hWq'A
        let A'' := A \ B
        have hA''_card : A''.card ≤ n := by
          have hBne : B.Nonempty := hWq'ne.mono hWq'B
          have hpos : 0 < B.card := Finset.card_pos.mpr hBne
          have hsdiff : A''.card = A.card - B.card := Finset.card_sdiff_of_subset hBA
          omega
        obtain ⟨Wp'', Wq'', σp'', σq'', hun'', hdis'', hvp'', hwp'', hvq'', hwq''⟩ :=
          hIH A'' hA''_card hsubA''
        have hWq'_trap_in_A : IsSubValidStrat G A q Wq' σq' := by
          refine ⟨hWq'A, hvq'.2.1, fun v hvWq' hown w hwA hedge ↦ ?_⟩
          have hvA' : v ∈ A' := hvq'.1 hvWq'
          have hown_p : G.owner v = p := by
            dsimp only [q] at hown
            revert hown
            cases G.owner v <;> cases p <;> decide
          have hwA' : w ∈ A' := htrap_p_A' v hvA' hown_p w hwA hedge
          exact hvq'.2.2 v hvWq' hown w hwA' hedge
        -- Strategy for `p` on `Wp''`: just `σp''`!
        have hvp : IsSubValidStrat G A p Wp'' σp'' := by
          refine ⟨hvp''.1.trans Finset.sdiff_subset, hvp''.2.1, fun v hvWp'' hown w hwA hedge ↦ ?_⟩
          have hvA'' : v ∈ A'' := hvp''.1 hvWp''
          have hown_q : G.owner v = q := by
            dsimp only [q]
            revert hown
            cases G.owner v <;> cases p <;> decide
          have hwA'' : w ∈ A'' := htrap_q_A'' v hvA'' hown_q w hwA hedge
          exact hvp''.2.2 v hvWp'' hown w hwA'' hedge
        have hwp : ∀ π, π 0 ∈ Wp'' → FollowsIn G A p σp'' π → G.WinsParity p π := by
          intro π h0 hfol
          have hstay : ∀ k, π k ∈ Wp'' := fun k ↦ sub_mem_of_valid hvp h0 hfol k
          exact hwp'' π h0 ⟨fun k ↦ hvp''.1 (hstay k), hfol.2⟩
        -- Strategy for `q` on `B ∪ Wq''`.
        let σq : V → V := fun v ↦
          if v ∈ Wq' then σq' v
          else if v ∈ B \ Wq' then τB v
          else σq'' v
        have hvq : IsSubValidStrat G A q (B ∪ Wq'') σq := by
          refine ⟨Finset.union_subset hBA (hvq''.1.trans Finset.sdiff_subset), ?_, ?_⟩
          · intro v hv hown
            by_cases hvWq' : v ∈ Wq'
            · simp only [σq, hvWq', ↓reduceIte]
              obtain ⟨hedge, hm⟩ := hWq'_trap_in_A.2.1 v hvWq' hown
              exact ⟨hedge, Finset.mem_union_left _ (hWq'B hm)⟩
            · by_cases hvB : v ∈ B
              · have hvBW : v ∈ B \ Wq' := Finset.mem_sdiff.mpr ⟨hvB, hvWq'⟩
                simp only [σq, hvWq', ↓reduceIte, hvBW]
                obtain ⟨hedge, hmB⟩ := hτB_q v hvBW hown
                exact ⟨hedge, Finset.mem_union_left _ hmB⟩
              · have hvWq'' : v ∈ Wq'' := by
                  rcases Finset.mem_union.mp hv with h1 | h2
                  · exact False.elim (hvB h1)
                  · exact h2
                have hnotBW : v ∉ B \ Wq' := fun hm ↦ hvB (Finset.mem_sdiff.mp hm).1
                simp only [σq, hvWq', ↓reduceIte, hnotBW]
                obtain ⟨hedge, hm⟩ := hvq''.2.1 v hvWq'' hown
                exact ⟨hedge, Finset.mem_union_right _ hm⟩
          · intro v hv hown w hwA hedge
            by_cases hvWq' : v ∈ Wq'
            · exact Finset.mem_union_left _ (hWq'B (hWq'_trap_in_A.2.2 v hvWq' hown w hwA hedge))
            · by_cases hvB : v ∈ B
              · have hvBW : v ∈ B \ Wq' := Finset.mem_sdiff.mpr ⟨hvB, hvWq'⟩
                exact Finset.mem_union_left _ (hτB_p v hvBW hown w hwA hedge)
              · have hvWq'' : v ∈ Wq'' := by
                  rcases Finset.mem_union.mp hv with h1 | h2
                  · exact False.elim (hvB h1)
                  · exact h2
                by_cases hwB : w ∈ B
                · exact Finset.mem_union_left _ hwB
                · have hwA'' : w ∈ A'' := Finset.mem_sdiff.mpr ⟨hwA, hwB⟩
                  exact Finset.mem_union_right _ (hvq''.2.2 v hvWq'' hown w hwA'' hedge)
        have hwq : ∀ π, π 0 ∈ B ∪ Wq'' → FollowsIn G A q σq π → G.WinsParity q π := by
          intro π h0 hfol
          have hstay : ∀ k, π k ∈ B ∪ Wq'' := fun k ↦ sub_mem_of_valid hvq h0 hfol k
          by_cases hhitB : ∃ m : ℕ, π m ∈ B
          · obtain ⟨m, hmB⟩ := hhitB
            let πm : ℕ → V := fun j ↦ π (j + m)
            have hπm_step : ∀ j, G.edge (πm j) (πm (j + 1)) ∧
                (πm j ∈ B \ Wq' → G.owner (πm j) = q → πm (j + 1) = τB (πm j)) := by
              intro j
              obtain ⟨hedge, hst⟩ := hfol.2 (j + m)
              refine ⟨by simpa [πm, Nat.add_assoc, Nat.add_comm 1 m] using hedge,
                fun hBW hown ↦ ?_⟩
              change π (j + m) ∈ B \ Wq' at hBW
              have hnotWq' : π (j + m) ∉ Wq' := (Finset.mem_sdiff.mp hBW).2
              have heq := hst hown
              simp only [σq, hnotWq', ↓reduceIte, hBW] at heq
              simpa [πm, Nat.add_assoc, Nat.add_comm 1 m] using heq
            obtain ⟨k, _, hkWq', _⟩ := hτB_reach πm (fun j ↦ hfol.1 (j + m)) hπm_step
              (by simpa [πm] using hmB)
            -- From `k + m` onward, `π` stays inside `Wq'` following `σq'`.
            let πf : ℕ → V := fun j ↦ π (j + (k + m))
            have hπf0 : πf 0 ∈ Wq' := by simpa [πf, πm] using hkWq'
            have hπf_stay : ∀ j, πf j ∈ Wq' ∧
                G.edge (πf j) (πf (j + 1)) ∧
                (G.owner (πf j) = q → πf (j + 1) = σq' (πf j)) := by
              intro j
              induction j with
              | zero =>
                obtain ⟨hedge, hst⟩ := hfol.2 (0 + (k + m))
                refine ⟨hπf0, by simpa [πf, Nat.add_assoc, Nat.add_comm 1] using hedge,
                  fun hown ↦ ?_⟩
                have heq := hst hown
                simp only [σq, show π (0 + (k + m)) ∈ Wq' from hπf0, ↓reduceIte] at heq
                simpa [πf, Nat.add_assoc, Nat.add_comm 1] using heq
              | succ j ihj =>
                obtain ⟨hjWq', hjedge, hjst⟩ := ihj
                have hj1Wq' : πf (j + 1) ∈ Wq' := by
                  by_cases hown : G.owner (πf j) = q
                  · rw [hjst hown]; exact (hWq'_trap_in_A.2.1 _ hjWq' hown).2
                  · exact hWq'_trap_in_A.2.2 _ hjWq' hown _ (hfol.1 _) hjedge
                obtain ⟨hedge, hst⟩ := hfol.2 (j + 1 + (k + m))
                have hidx : j + 1 + 1 + (k + m) = j + 1 + (k + m) + 1 := by omega
                refine ⟨hj1Wq', by simpa [πf, hidx] using hedge,
                  fun hown ↦ ?_⟩
                have heq := hst hown
                simp only [σq, show π (j + 1 + (k + m)) ∈ Wq' from hj1Wq', ↓reduceIte] at heq
                simpa [πf, hidx] using heq
            have hwin_f : G.WinsParity q πf :=
              hwq' πf hπf0 ⟨fun j ↦ hvq'.1 (hπf_stay j).1, fun j ↦ (hπf_stay j).2⟩
            exact (winsParity_shift G q π (k + m)).mp hwin_f
          · push Not at hhitB
            have hπ_in_Wq'' : ∀ k, π k ∈ Wq'' := fun k ↦ by
              rcases Finset.mem_union.mp (hstay k) with hB | hW
              · exact False.elim (hhitB k hB)
              · exact hW
            have hπ_fol'' : FollowsIn G A'' q σq'' π := by
              refine ⟨fun k ↦ hvq''.1 (hπ_in_Wq'' k), fun k ↦ ?_⟩
              obtain ⟨hedge, hst⟩ := hfol.2 k
              refine ⟨hedge, fun hown ↦ ?_⟩
              have hnotB : π k ∉ B := hhitB k
              have hnotWq' : π k ∉ Wq' := fun hm ↦ hnotB (hWq'B hm)
              have hnotBW : π k ∉ B \ Wq' := fun hm ↦ hnotB (Finset.mem_sdiff.mp hm).1
              have heq := hst hown
              simp only [σq, hnotWq', ↓reduceIte, hnotBW] at heq
              exact heq
            exact hwq'' π (hπ_in_Wq'' 0) hπ_fol''
        have hun_all : Wp'' ∪ (B ∪ Wq'') = A := by
          ext v
          simp only [Finset.mem_union]
          constructor
          · rintro (hv | hv | hv)
            · exact hvp.1 hv
            · exact hBA hv
            · exact Finset.sdiff_subset (hvq''.1 hv)
          · intro hvA
            by_cases hvB : v ∈ B
            · exact Or.inr (Or.inl hvB)
            · have hvA'' : v ∈ A'' := Finset.mem_sdiff.mpr ⟨hvA, hvB⟩
              rw [← hun''] at hvA''
              rcases Finset.mem_union.mp hvA'' with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inr h2)
        have hdis_all : Disjoint Wp'' (B ∪ Wq'') := by
          rw [Finset.disjoint_union_right]
          refine ⟨Finset.disjoint_left.mpr fun v hv1 hv2 ↦
            (Finset.mem_sdiff.mp (hvp''.1 hv1)).2 hv2, hdis''⟩
        exact hPack Wp'' (B ∪ Wq'') σp'' σq hun_all hdis_all hvp hwp hvq hwq
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
      subst hA0
      refine ⟨∅, ∅, id, id, rfl, Finset.disjoint_empty_left _,
        ⟨Finset.Subset.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
          fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩,
        fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        ⟨Finset.Subset.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
          fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩,
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- **Positional Determinacy of Finite Parity Games** (Zielonka's Theorem): every finite parity
game `G` on `V` partitions `V` into winning regions `W₀ ⊔ W₁` with positional winning strategies
`σ₀` (for player `false` / Even) and `σ₁` (for player `true` / Odd). -/
theorem finParityGame_determinacy [Finite V] (G : FinParityGame V) :
    ∃ (W₀ W₁ : Set V) (σ₀ σ₁ : V → V),
      W₀ ∪ W₁ = Set.univ ∧ W₀ ∩ W₁ = ∅ ∧
      G.IsValidStrat false W₀ σ₀ ∧
      (∀ π, π 0 ∈ W₀ → G.FollowsStrat false σ₀ π → G.WinsParity false π) ∧
      G.IsValidStrat true W₁ σ₁ ∧
      (∀ π, π 0 ∈ W₁ → G.FollowsStrat true σ₁ π → G.WinsParity true π) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsub : IsSubgame G Finset.univ := fun v _ ↦ by
    obtain ⟨w, hw⟩ := G.hasEdge v
    exact ⟨w, Finset.mem_univ w, hw⟩
  obtain ⟨W0, W1, s0, s1, hun, hdis, hv0, hw0, hv1, hw1⟩ :=
    subgame_determinacy G (Fintype.card V) Finset.univ (le_refl _) hsub
  refine ⟨(W0 : Set V), (W1 : Set V), s0, s1, ?_, ?_,
    ⟨fun v hv hown ↦ hv0.2.1 v hv hown,
      fun v hv hown w hedge ↦ hv0.2.2 v hv hown w (Finset.mem_univ w) hedge⟩,
    fun π h0 hfol ↦ hw0 π h0 ⟨fun _ ↦ Finset.mem_univ _, hfol⟩,
    ⟨fun v hv hown ↦ hv1.2.1 v hv hown,
      fun v hv hown w hedge ↦ hv1.2.2 v hv hown w (Finset.mem_univ w) hedge⟩,
    fun π h0 hfol ↦ hw1 π h0 ⟨fun _ ↦ Finset.mem_univ _, hfol⟩⟩
  · ext v
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
    have hm : v ∈ W0 ∪ W1 := hun.symm ▸ Finset.mem_univ v
    exact Finset.mem_union.mp hm
  · ext v
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h0 h1 ↦ Finset.disjoint_left.mp hdis h0 h1

/-- **Bounded Bad-Priority Visits Corollary**: along any finite `σ`-consistent path in `W`
whose vertices all have priority `≥ d`, where `σ` is a positional winning strategy for player `p`
on `W` and `d` is a losing priority for `p`, priority `d` occurs at most `Fintype.card V` times. -/
theorem bounded_bad_prio_visits [Fintype V] {G : FinParityGame V} {p : Bool} {W : Set V}
    {σ : V → V}
    (hwin : ∀ π, π 0 ∈ W → G.FollowsStrat p σ π → G.WinsParity p π)
    {d : ℕ} (hbad : d % 2 ≠ if p then 1 else 0)
    {n : ℕ} (path : Fin (n + 1) → V)
    (h0 : path 0 ∈ W)
    (hstep : ∀ i : Fin n, G.edge (path i.castSucc) (path i.succ) ∧
      (G.owner (path i.castSucc) = p → path i.succ = σ (path i.castSucc)))
    (hge : ∀ i : Fin (n + 1), d ≤ G.prio (path i)) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ G.prio (path i) = d).card ≤ Fintype.card V := by
  classical
  by_contra hgt
  have hlt : Fintype.card V <
      (Finset.univ.filter fun i : Fin (n + 1) ↦ G.prio (path i) = d).card := by omega
  let S := Finset.univ.filter fun i : Fin (n + 1) ↦ G.prio (path i) = d
  have hlt' : Fintype.card V < Fintype.card S := by rwa [Fintype.card_coe]
  obtain ⟨⟨i, hiS⟩, ⟨j, hjS⟩, hne, hpeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : S ↦ path x.1) hlt'
  have hine : i ≠ j := fun h ↦ hne (Subtype.ext h)
  have hpi_d : G.prio (path i) = d := (Finset.mem_filter.mp hiS).2
  have hpj_d : G.prio (path j) = d := (Finset.mem_filter.mp hjS).2
  -- WLOG `i < j`.
  have hpair : ∃ a b : Fin (n + 1), a.1 < b.1 ∧ path a = path b ∧ G.prio (path a) = d := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hine) with hltij | hgtij
    · exact ⟨i, j, hltij, hpeq, hpi_d⟩
    · exact ⟨j, i, hgtij, hpeq.symm, hpj_d⟩
  obtain ⟨a, b, hab, hpa_pb, hpa_d⟩ := hpair
  let L := b.1 - a.1
  have hL_pos : 0 < L := by omega
  -- Define periodic infinite `σ`-consistent play looping `a .. b-1`.
  let idx : ℕ → Fin (n + 1) := fun k ↦
    if hk : k < a.1 then ⟨k, by omega⟩
    else ⟨a.1 + (k - a.1) % L, by
      have hm := Nat.mod_lt (k - a.1) hL_pos
      omega⟩
  let ρ : ℕ → V := fun k ↦ path (idx k)
  have hρ0 : ρ 0 ∈ W := by
    by_cases ha0 : 0 < a.1
    · have : idx 0 = 0 := Fin.ext (by simp [idx, ha0])
      simpa [ρ, this] using h0
    · have ha_eq : a.1 = 0 := by omega
      have : idx 0 = 0 := Fin.ext (by simp [idx, ha_eq])
      simpa [ρ, this] using h0
  have hρ_fol : G.FollowsStrat p σ ρ := by
    intro k
    by_cases hk : k < a.1
    · have hk1 : k + 1 ≤ a.1 := by omega
      have hidx_k : idx k = ⟨k, by omega⟩ := by simp [idx, hk]
      have hidx_k1 : idx (k + 1) = ⟨k + 1, by omega⟩ := by
        by_cases hk1_lt : k + 1 < a.1
        · simp [idx, hk1_lt]
        · have heq : k + 1 = a.1 := by omega
          apply Fin.ext
          simp [idx, heq]
      have hs := hstep ⟨k, by omega⟩
      simpa [ρ, hidx_k, hidx_k1] using hs
    · set r := (k - a.1) % L
      have hr_lt : r < L := Nat.mod_lt _ hL_pos
      have hidx_k : idx k = ⟨a.1 + r, by omega⟩ := by simp [idx, hk, r]
      have hnot_k1 : ¬ k + 1 < a.1 := by omega
      have hsub1 : k + 1 - a.1 = (k - a.1) + 1 := by omega
      have hs := hstep ⟨a.1 + r, by omega⟩
      by_cases hwrap : r + 1 < L
      · have hmod : ((k - a.1) + 1) % L = r + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
          have : r + 1 < L := hwrap
          exact Nat.mod_eq_of_lt this
        have hidx_k1 : idx (k + 1) = ⟨a.1 + (r + 1), by omega⟩ := by
          apply Fin.ext
          simp [idx, hnot_k1, hsub1, hmod]
        simpa [ρ, hidx_k, hidx_k1, Nat.add_assoc] using hs
      · have hr_eq : r + 1 = L := by omega
        have hmod : ((k - a.1) + 1) % L = 0 := by
          calc ((k - a.1) + 1) % L
              = (((k - a.1) % L) + 1) % L := by
                conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
                rw [Nat.add_mod]
            _ = (r + 1) % L := rfl
            _ = L % L := by rw [hr_eq]
            _ = 0 := Nat.mod_self L
        have hidx_k1 : idx (k + 1) = a := by
          apply Fin.ext
          simp [idx, hnot_k1, hsub1, hmod]
        have hb_eq : (⟨a.1 + r, by omega⟩ : Fin n).succ = b := by
          apply Fin.ext
          change a.1 + r + 1 = b.1
          omega
        rw [hb_eq, ← hpa_pb] at hs
        simpa [ρ, hidx_k, hidx_k1] using hs
  have hwin_ρ : G.WinsParity p ρ := hwin ρ hρ0 hρ_fol
  obtain ⟨d', hd'_par, hd'_inf, hd'_ge⟩ := hwin_ρ
  have hd_inf : ∀ N : ℕ, ∃ k ≥ N, G.prio (ρ k) = d := by
    intro N
    let t := N + 1
    have htl : t ≤ t * L := Nat.le_mul_of_pos_right t hL_pos
    refine ⟨a.1 + t * L, by omega, ?_⟩
    have hnot : ¬ a.1 + t * L < a.1 := by omega
    have hidx : idx (a.1 + t * L) = a := by
      apply Fin.ext
      simp [idx, hnot, Nat.mul_mod_left]
    simp [ρ, hidx, hpa_d]
  have hd_ge : ∃ N : ℕ, ∀ k ≥ N, d ≤ G.prio (ρ k) := ⟨0, fun k _ ↦ hge (idx k)⟩
  have heq_d : d' = d := minInfPrio_unique hd'_inf hd'_ge hd_inf hd_ge
  exact hbad (heq_d ▸ hd'_par)

end FinParityGame

end Papers.arxiv_2607_08181
