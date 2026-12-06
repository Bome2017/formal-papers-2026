module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Zhou, Hua Sun, "On the Computation
   Rate of All-Reduce", arXiv:2602.22482 (v1), https://arxiv.org/abs/2602.22482. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Communication Networks and All-Reduce Computation Rate

Operational model of one-hop point-to-point communication networks with arbitrary link bandwidths,
cut-set capacity $\overline{R}$, causal zero-error All-Reduce protocols over finite fields
$\mathbb{F}_q$, maximum computation rate $R^*$, and protocol composition primitives.

## Main declarations

- `Papers.arxiv_2602_22482.Network`: loopless directed link-bandwidth matrix $\beta_{ij} \in
  \mathbb{N}$ on a node type `V`, with lattice order, zero, addition, and scalar multiplication.
- `Papers.arxiv_2602_22482.cutCapacity`, `Papers.arxiv_2602_22482.cutSetBound`: directed cut
  capacity and minimum cut-set bound $\overline{R}$ over nonempty proper node subsets.
- `Papers.arxiv_2602_22482.tx`, `Papers.arxiv_2602_22482.AllReduceProtocol`,
  `Papers.arxiv_2602_22482.achievableRates`, `Papers.arxiv_2602_22482.maxComputationRate`:
  causal $N$-slot All-Reduce protocols computing $\sum_{k \in V} W_k \in \mathbb{F}_q^L$ at every
  node with zero error and the supremum computation rate $R^* = \sup L / N$.
- `Papers.arxiv_2602_22482.AllReduceProtocol.mono`,
  `Papers.arxiv_2602_22482.AllReduceProtocol.parallel`,
  `Papers.arxiv_2602_22482.AllReduceProtocol.timeExpand`,
  `Papers.arxiv_2602_22482.cutSetDeterminism`: monotonicity, parallel superposition, super-slot
  time expansion, and cut-set transcript determinism.

## Source correspondence

Corresponds to Section 2 (`System Model`, Eqs. (2)–(5), `main.tex:105–154`) and the cut-set
functional $\overline{R}$ in Section 3.1 (Eq. (6), `main.tex:191`) of `arXiv:2602.22482v1`.

## Formalization Notes

None.
-/

public section

open Finset BigOperators

namespace Papers.arxiv_2602_22482

/-! ### 1. Directed Bandwidth Networks and Cut-Set Capacity -/

/-- A one-hop communication network on node set `V`, specified by nonnegative integer link
bandwidths `bw i j` (in $\mathbb{F}_q$-symbols per network use) with no self-links. -/
@[ext]
structure Network (V : Type*) where
  /-- Bandwidth $\beta_{ij} \in \mathbb{N}$ of the directed link from `i` to `j`. -/
  bw : V → V → ℕ
  /-- Nodes do not transmit to themselves (`bw i i = 0`). -/
  loopless : ∀ i, bw i i = 0

namespace Network

variable {V : Type*}

instance : PartialOrder (Network V) where
  le N₁ N₂ := ∀ i j, N₁.bw i j ≤ N₂.bw i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ i j := (h₁₂ i j).trans (h₂₃ i j)
  le_antisymm _ _ h₁₂ h₂₁ := Network.ext <| funext fun i ↦ funext fun j ↦
    le_antisymm (h₁₂ i j) (h₂₁ i j)

/-- Definitional characterization of the linkwise partial order on networks. -/
lemma le_def {N₁ N₂ : Network V} : N₁ ≤ N₂ ↔ ∀ i j, N₁.bw i j ≤ N₂.bw i j := Iff.rfl

instance : Zero (Network V) where
  zero := ⟨fun _ _ ↦ 0, fun _ ↦ rfl⟩

@[simp, grind =] lemma zero_bw (i j : V) : (0 : Network V).bw i j = 0 := rfl

instance : Add (Network V) where
  add N₁ N₂ := ⟨fun i j ↦ N₁.bw i j + N₂.bw i j, fun i ↦ by simp [N₁.loopless, N₂.loopless]⟩

@[simp, grind =] lemma add_bw (N₁ N₂ : Network V) (i j : V) :
    (N₁ + N₂).bw i j = N₁.bw i j + N₂.bw i j := rfl

instance : SMul ℕ (Network V) where
  smul c N := ⟨fun i j ↦ c * N.bw i j, fun i ↦ by simp [N.loopless]⟩

@[simp, grind =] lemma smul_bw (c : ℕ) (N : Network V) (i j : V) :
    (c • N).bw i j = c * N.bw i j := rfl

/-- Total link bandwidth $\sum_{i, j} \beta_{ij}$ of a finite network `N`. -/
@[expose] def totalBw [Fintype V] (N : Network V) : ℕ := ∑ i : V, ∑ j : V, N.bw i j

/-- Definitional unfolding of `Network.totalBw`. -/
lemma totalBw_def [Fintype V] (N : Network V) :
    N.totalBw = ∑ i : V, ∑ j : V, N.bw i j := rfl

end Network

/-- All nonempty proper subsets $\mathcal{K} \subsetneq V$ of the node set. -/
@[expose] def properNonemptySubsets (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ S ≠ Finset.univ

/-- Definitional unfolding of `properNonemptySubsets`. -/
lemma properNonemptySubsets_def (V : Type*) [Fintype V] [DecidableEq V] :
    properNonemptySubsets V =
      Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ S ≠ Finset.univ := rfl

section CutSet

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp, grind =] lemma mem_properNonemptySubsets {S : Finset V} :
    S ∈ properNonemptySubsets V ↔ S.Nonempty ∧ S ≠ Finset.univ := by
  simp [properNonemptySubsets_def]

/-- When `V` has at least two nodes, `properNonemptySubsets V` is nonempty. -/
lemma properNonemptySubsets_nonempty (hK : 2 ≤ Fintype.card V) :
    (properNonemptySubsets V).Nonempty := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  refine ⟨{v}, mem_properNonemptySubsets.mpr ⟨Finset.singleton_nonempty v, fun h ↦ ?_⟩⟩
  have hcard := congrArg Finset.card h
  simp only [Finset.card_singleton, Finset.card_univ] at hcard
  omega

/-- Directed cut capacity $\sum_{i \in S, j \notin S} \beta_{ij}$ across cut `S`. -/
@[expose] def cutCapacity (N : Network V) (S : Finset V) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, N.bw i j

/-- Definitional unfolding of `cutCapacity`. -/
lemma cutCapacity_def (N : Network V) (S : Finset V) :
    cutCapacity N S = ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, N.bw i j := rfl

/-- Minimum cut-set bound $\overline{R} = \min_{\emptyset \subsetneq S \subsetneq V}
\sum_{i \in S, j \notin S} \beta_{ij}$ for a network with at least two nodes. -/
@[expose] def cutSetBound (N : Network V) (hK : 2 ≤ Fintype.card V) : ℝ :=
  (((properNonemptySubsets V).inf' (properNonemptySubsets_nonempty hK) (cutCapacity N) : ℕ) : ℝ)

/-- Definitional unfolding of `cutSetBound`. -/
lemma cutSetBound_def (N : Network V) (hK : 2 ≤ Fintype.card V) :
    cutSetBound N hK =
      (((properNonemptySubsets V).inf' (properNonemptySubsets_nonempty hK) (cutCapacity N) : ℕ) :
        ℝ) :=
  rfl

/-- `cutSetBound N hK` is at most the cut capacity of every nonempty proper subset `S`. -/
theorem cutSetBound_le_cutCapacity (N : Network V) (hK : 2 ≤ Fintype.card V)
    {S : Finset V} (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    cutSetBound N hK ≤ (cutCapacity N S : ℝ) := by
  rw [cutSetBound_def]
  exact Nat.cast_le.mpr
    (Finset.inf'_le (cutCapacity N) (mem_properNonemptySubsets.mpr ⟨hne, hnu⟩))

/-- `c ≤ cutSetBound N hK` iff `c ≤ cutCapacity N S` for all nonempty proper subsets `S`. -/
theorem le_cutSetBound_iff (N : Network V) (hK : 2 ≤ Fintype.card V) (c : ℝ) :
    c ≤ cutSetBound N hK ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → c ≤ (cutCapacity N S : ℝ) := by
  rw [cutSetBound_def]
  refine ⟨fun h S hne hnu ↦ h.trans (cutSetBound_le_cutCapacity N hK hne hnu), fun h ↦ ?_⟩
  obtain ⟨S, hS, hmin⟩ :=
    Finset.exists_mem_eq_inf' (properNonemptySubsets_nonempty hK) (cutCapacity N)
  rw [hmin]
  rw [mem_properNonemptySubsets] at hS
  exact h S hS.1 hS.2

end CutSet

/-! ### 2. Causal Zero-Error All-Reduce Protocols and Computation Rate -/

section Protocol

/-- Recursive evaluation of the transmitted vector $X_{ij}(t) \in F^{\beta_{ij}}$ at slot `t`
for causal encoders `encode` and node inputs `W`. -/
@[expose] def tx {V : Type*} (N : Network V) {F : Type*} {L n : ℕ}
    (encode : ∀ (t : Fin n) (i : V),
      (Fin L → F) →
      (Fin t.val → ∀ k : V, Fin (N.bw k i) → F) →
      (∀ j : V, Fin (N.bw i j) → F))
    (W : V → Fin L → F) : ∀ (t : ℕ), t < n → ∀ i j : V, Fin (N.bw i j) → F
  | t, ht => fun i j ↦
    encode ⟨t, ht⟩ i (W i) (fun s k ↦ tx N encode W s.val (s.isLt.trans ht) k i) j

/-- Unfolding equation for `tx` at slot `t`. -/
lemma tx_eq {V : Type*} (N : Network V) {F : Type*} {L n : ℕ}
    (encode : ∀ (t : Fin n) (i : V),
      (Fin L → F) →
      (Fin t.val → ∀ k : V, Fin (N.bw k i) → F) →
      (∀ j : V, Fin (N.bw i j) → F))
    (W : V → Fin L → F) (t : ℕ) (ht : t < n) (i j : V) :
    tx N encode W t ht i j =
      encode ⟨t, ht⟩ i (W i) (fun s k ↦ tx N encode W s.val (s.isLt.trans ht) k i) j := by
  rw [tx.eq_1 N]

/-- A causal zero-error All-Reduce protocol on network `N` over finite field `F` computing `L`
sum instances in `n` network uses. -/
structure AllReduceProtocol {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [AddCommMonoid F] (L n : ℕ) where
  /-- Causal encoder at slot `t` and node `i`, depending only on `W i` and prior receptions. -/
  encode : ∀ (t : Fin n) (i : V),
    (Fin L → F) →
    (Fin t.val → ∀ k : V, Fin (N.bw k i) → F) →
    (∀ j : V, Fin (N.bw i j) → F)
  /-- Zero-error decoder at node `i` after `n` network uses. -/
  decode : ∀ i : V,
    (Fin L → F) →
    (Fin n → ∀ k : V, Fin (N.bw k i) → F) →
    (Fin L → F)
  /-- Every node recovers $\sum_{k \in V} W_k$ without error for all inputs `W`. -/
  correct : ∀ (W : V → Fin L → F) (i : V),
    decode i (W i) (fun t k ↦ tx N encode W t.val t.isLt k i) =
      fun ℓ ↦ ∑ k : V, W k ℓ

/-- Set of achievable All-Reduce computation rates $R = L / n$ on network `N` over field `F`. -/
@[expose] def achievableRates {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [Field F] : Set ℝ :=
  {r : ℝ | ∃ (L n : ℕ), 0 < n ∧ Nonempty (AllReduceProtocol N F L n) ∧
    r = (L : ℝ) / (n : ℝ)}

/-- Definitional unfolding of `achievableRates`. -/
lemma achievableRates_def {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [Field F] :
    achievableRates N F =
      {r : ℝ | ∃ (L n : ℕ), 0 < n ∧ Nonempty (AllReduceProtocol N F L n) ∧
        r = (L : ℝ) / (n : ℝ)} := rfl

/-- Maximum All-Reduce computation rate $R^* = \sup R$ of network `N` over field `F`. -/
@[expose] noncomputable def maxComputationRate {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [Field F] : ℝ :=
  sSup (achievableRates N F)

/-- Definitional unfolding of `maxComputationRate`. -/
lemma maxComputationRate_def {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [Field F] :
    maxComputationRate N F = sSup (achievableRates N F) := rfl

/-- Rate `0` is always achievable using block length `L = 0` and `n = 1` slot. -/
theorem zero_mem_achievableRates {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [Field F] : (0 : ℝ) ∈ achievableRates N F := by
  refine ⟨0, 1, Nat.one_pos, ⟨⟨fun _ _ _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun W i ↦ ?_⟩⟩, by simp⟩
  ext ℓ
  exact Fin.elim0 ℓ

/-- The set of achievable rates is always nonempty. -/
lemma achievableRates_nonempty {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [Field F] : (achievableRates N F).Nonempty :=
  ⟨0, zero_mem_achievableRates N F⟩

/-- The maximum computation rate `maxComputationRate N F` is always nonnegative. -/
theorem maxComputationRate_nonneg {V : Type*} [Fintype V] (N : Network V)
    (F : Type*) [Field F] : 0 ≤ maxComputationRate N F :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Cut-set determinism: if two input assignments agree outside `S` and produce identical
transmissions across the cut `S → Sᶜ` up to slot `t`, then all nodes outside `S` transmit
identically up to slot `t`. -/
theorem cutSetDeterminism {V : Type*} [Fintype V] {N : Network V}
    {F : Type*} [AddCommMonoid F] {L n : ℕ} (P : AllReduceProtocol N F L n)
    (S : Finset V) {W₁ W₂ : V → Fin L → F}
    (hW : ∀ k ∉ S, W₁ k = W₂ k)
    (hcut : ∀ (t : ℕ) (ht : t < n), ∀ i ∈ S, ∀ j ∉ S,
      tx N P.encode W₁ t ht i j = tx N P.encode W₂ t ht i j) :
    ∀ (t : ℕ) (ht : t < n), ∀ k ∉ S, ∀ j : V,
      tx N P.encode W₁ t ht k j = tx N P.encode W₂ t ht k j := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht k hk j
    rw [tx_eq, tx_eq]
    have hWk : W₁ k = W₂ k := hW k hk
    have hhist :
        (fun (s : Fin t) (m : V) ↦ tx N P.encode W₁ s.val (s.isLt.trans ht) m k) =
        (fun (s : Fin t) (m : V) ↦ tx N P.encode W₂ s.val (s.isLt.trans ht) m k) := by
      funext s m
      by_cases hm : m ∈ S
      · exact hcut s.val (s.isLt.trans ht) m hm k hk
      · exact ih s.val s.isLt (s.isLt.trans ht) m hm k
    rw [hWk, hhist]

/-! ### 3. Protocol Composition: Monotonicity, Parallel Superposition, and Time Expansion -/

private def castVec {F : Type*} {a : ℕ} (b : ℕ) (v : Fin a → F) [Zero F] : Fin b → F :=
  fun x ↦ if hx : x.val < a then v ⟨x.val, hx⟩ else 0

private lemma castVec_left {F : Type*} {a b : ℕ} (h : a ≤ b) (v : Fin a → F) [Zero F]
    (x : Fin a) : castVec b v ⟨x.val, x.isLt.trans_le h⟩ = v x := by
  simp [castVec]

private def splitAdd {F : Type*} {a b : ℕ} (v : Fin (a + b) → F) :
    (Fin a → F) × (Fin b → F) :=
  (fun x ↦ v ⟨x.val, Nat.lt_add_right b x.isLt⟩,
   fun y ↦ v ⟨a + y.val, Nat.add_lt_add_left y.isLt a⟩)

private def joinAdd {F : Type*} {a b : ℕ} (u : Fin a → F) (v : Fin b → F) : Fin (a + b) → F :=
  Fin.addCases u v

@[simp] private lemma splitAdd_joinAdd_fst {F : Type*} {a b : ℕ}
    (u : Fin a → F) (v : Fin b → F) :
    (splitAdd (joinAdd u v)).1 = u := by
  ext x
  simp [splitAdd, joinAdd, Fin.addCases]

@[simp] private lemma splitAdd_joinAdd_snd {F : Type*} {a b : ℕ}
    (u : Fin a → F) (v : Fin b → F) :
    (splitAdd (joinAdd u v)).2 = v := by
  ext y
  simp [splitAdd, joinAdd, Fin.addCases]

private def splitMul {F : Type*} (D b : ℕ) (v : Fin (D * b) → F) :
    Fin D → Fin b → F :=
  fun d x ↦ v (finProdFinEquiv (d, x))

private def joinMul {F : Type*} (D b : ℕ) (u : Fin D → Fin b → F) :
    Fin (D * b) → F :=
  fun y ↦ u (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2

@[simp] private lemma splitMul_joinMul {F : Type*} (D b : ℕ) (u : Fin D → Fin b → F) :
    splitMul D b (joinMul D b u) = u := by
  ext d x
  simp [splitMul, joinMul]

@[simp] private lemma joinMul_splitMul {F : Type*} (D b : ℕ) (v : Fin (D * b) → F) :
    joinMul D b (splitMul D b v) = v := by
  ext y
  change v (finProdFinEquiv (finProdFinEquiv.symm y)) = v y
  rw [finProdFinEquiv.apply_symm_apply]

private lemma div_lt_of_lt_mul_left {t D n : ℕ} (ht : t < D * n) : t / D < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm D n ▸ ht)

private lemma mul_add_lt_mul_left {q n d D : ℕ} (hq : q < n) (hd : d < D) :
    q * D + d < D * n := by
  have h1 : q * D + d < (q + 1) * D := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hd _
  have h2 : (q + 1) * D ≤ D * n := by
    rw [Nat.mul_comm D n]
    exact Nat.mul_le_mul_right D hq
  exact lt_of_lt_of_le h1 h2

private lemma mul_add_lt_of_div (t : ℕ) {s d D : ℕ} (hs : s < t / D) (hd : d < D) :
    s * D + d < t := by
  have h1 : s * D + d < (s + 1) * D := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hd _
  have h2 : (s + 1) * D ≤ (t / D) * D := Nat.mul_le_mul_right D hs
  have h3 : (t / D) * D ≤ t := Nat.div_mul_le_self t D
  omega

private lemma encode_congr {V : Type*} {N : Network V} {F : Type*} {L n : ℕ}
    (encode : ∀ (t : Fin n) (i : V), (Fin L → F) →
      (Fin t.val → ∀ k : V, Fin (N.bw k i) → F) → (∀ j : V, Fin (N.bw i j) → F))
    {t₁ t₂ : Fin n} (ht : t₁.val = t₂.val) (i : V) (wi : Fin L → F)
    {h₁ : Fin t₁.val → ∀ k : V, Fin (N.bw k i) → F}
    {h₂ : Fin t₂.val → ∀ k : V, Fin (N.bw k i) → F}
    (hh : ∀ (s : ℕ) (hs₁ : s < t₁.val) (hs₂ : s < t₂.val) (k : V),
      h₁ ⟨s, hs₁⟩ k = h₂ ⟨s, hs₂⟩ k) :
    encode t₁ i wi h₁ = encode t₂ i wi h₂ := by
  obtain ⟨v₁, hv₁⟩ := t₁
  obtain ⟨v₂, hv₂⟩ := t₂
  dsimp only at ht
  subst ht
  congr 1
  funext s k
  exact hh s.val s.isLt s.isLt k

/-- Increasing link capacities preserves every valid All-Reduce protocol. -/
def AllReduceProtocol.mono {V : Type*} {N₁ N₂ : Network V} (hle : N₁ ≤ N₂)
    [Fintype V] {F : Type*} [AddCommMonoid F] {L n : ℕ}
    (P : AllReduceProtocol N₁ F L n) : AllReduceProtocol N₂ F L n where
  encode t i wi hist j :=
    castVec (N₂.bw i j)
      (P.encode t i wi (fun s k x ↦ hist s k ⟨x.val, x.isLt.trans_le (hle k i)⟩) j)
  decode i wi hist :=
    P.decode i wi (fun t k x ↦ hist t k ⟨x.val, x.isLt.trans_le (hle k i)⟩)
  correct W i := by
    let enc := fun (t : Fin n) (i : V) (wi : Fin L → F)
        (hist : Fin t.val → ∀ k : V, Fin (N₂.bw k i) → F) (j : V) ↦
      castVec (N₂.bw i j)
        (P.encode t i wi (fun s k x ↦ hist s k ⟨x.val, x.isLt.trans_le (hle k i)⟩) j)
    have htx : ∀ (t : ℕ) (ht : t < n) (u v : V) (x : Fin (N₁.bw u v)),
        tx N₂ enc W t ht u v ⟨x.val, x.isLt.trans_le (hle u v)⟩ =
        tx N₁ P.encode W t ht u v x := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht u v x
        rw [tx_eq N₂ enc W t ht u v, tx_eq N₁ P.encode W t ht u v]
        dsimp only [enc]
        rw [castVec_left (hle u v)]
        congr 1
        funext s k y
        exact ih s.val s.isLt (s.isLt.trans ht) k u y
    have hhist :
        (fun (t : Fin n) (k : V) (x : Fin (N₁.bw k i)) ↦
          tx N₂ enc W t.val t.isLt k i ⟨x.val, x.isLt.trans_le (hle k i)⟩) =
        (fun (t : Fin n) (k : V) (x : Fin (N₁.bw k i)) ↦
          tx N₁ P.encode W t.val t.isLt k i x) := by
      funext t k x
      exact htx t.val t.isLt k i x
    change P.decode i (W i)
      (fun (t : Fin n) (k : V) (x : Fin (N₁.bw k i)) ↦
        tx N₂ enc W t.val t.isLt k i ⟨x.val, x.isLt.trans_le (hle k i)⟩) =
      fun ℓ ↦ ∑ k : V, W k ℓ
    rw [hhist]
    exact P.correct W i

/-- Increasing link capacities cannot decrease the maximum computation rate. -/
theorem maxComputationRate_mono {V : Type*} [Fintype V] {N₁ N₂ : Network V} (hle : N₁ ≤ N₂)
    (F : Type*) [Field F] (hbdd : BddAbove (achievableRates N₂ F)) :
    maxComputationRate N₁ F ≤ maxComputationRate N₂ F := by
  refine csSup_le (achievableRates_nonempty N₁ F) fun r ⟨L, n, hn, ⟨P⟩, hr⟩ ↦ ?_
  exact le_csSup hbdd ⟨L, n, hn, ⟨P.mono hle⟩, hr⟩

/-- Parallel superposition of two `n`-slot protocols on networks `N₁` and `N₂` yields an
`n`-slot protocol on `N₁ + N₂` computing `L₁ + L₂` sum instances. -/
def AllReduceProtocol.parallel {V : Type*} [Fintype V] {N₁ N₂ : Network V}
    {F : Type*} [AddCommMonoid F] {L₁ L₂ n : ℕ}
    (P₁ : AllReduceProtocol N₁ F L₁ n) (P₂ : AllReduceProtocol N₂ F L₂ n) :
    AllReduceProtocol (N₁ + N₂) F (L₁ + L₂) n where
  encode t i wi hist j :=
    let w := splitAdd wi
    joinAdd
      (P₁.encode t i w.1 (fun s k ↦ (splitAdd (hist s k)).1) j)
      (P₂.encode t i w.2 (fun s k ↦ (splitAdd (hist s k)).2) j)
  decode i wi hist :=
    let w := splitAdd wi
    joinAdd
      (P₁.decode i w.1 (fun t k ↦ (splitAdd (hist t k)).1))
      (P₂.decode i w.2 (fun t k ↦ (splitAdd (hist t k)).2))
  correct W i := by
    let enc := fun (t : Fin n) (i : V) (wi : Fin (L₁ + L₂) → F)
        (hist : Fin t.val → ∀ k : V, Fin ((N₁ + N₂).bw k i) → F) (j : V) ↦
      joinAdd
        (P₁.encode t i (splitAdd wi).1 (fun s k ↦ (splitAdd (hist s k)).1) j)
        (P₂.encode t i (splitAdd wi).2 (fun s k ↦ (splitAdd (hist s k)).2) j)
    let W₁ : V → Fin L₁ → F := fun m ↦ (splitAdd (W m)).1
    let W₂ : V → Fin L₂ → F := fun m ↦ (splitAdd (W m)).2
    have htx : ∀ (t : ℕ) (ht : t < n) (u v : V),
        (splitAdd (tx (N₁ + N₂) enc W t ht u v)).1 = tx N₁ P₁.encode W₁ t ht u v ∧
        (splitAdd (tx (N₁ + N₂) enc W t ht u v)).2 = tx N₂ P₂.encode W₂ t ht u v := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht u v
        rw [tx_eq (N₁ + N₂) enc W t ht u v]
        have h1 :
            (fun (s : Fin t) (k : V) ↦
              (splitAdd (tx (N₁ + N₂) enc W s.val (s.isLt.trans ht) k u)).1) =
            (fun (s : Fin t) (k : V) ↦ tx N₁ P₁.encode W₁ s.val (s.isLt.trans ht) k u) :=
          funext fun s ↦ funext fun k ↦ (ih s.val s.isLt (s.isLt.trans ht) k u).1
        have h2 :
            (fun (s : Fin t) (k : V) ↦
              (splitAdd (tx (N₁ + N₂) enc W s.val (s.isLt.trans ht) k u)).2) =
            (fun (s : Fin t) (k : V) ↦ tx N₂ P₂.encode W₂ s.val (s.isLt.trans ht) k u) :=
          funext fun s ↦ funext fun k ↦ (ih s.val s.isLt (s.isLt.trans ht) k u).2
        refine ⟨?_, ?_⟩
        · dsimp only [enc]
          rw [splitAdd_joinAdd_fst, h1, ← tx_eq N₁ P₁.encode W₁ t ht u v]
        · dsimp only [enc]
          rw [splitAdd_joinAdd_snd, h2, ← tx_eq N₂ P₂.encode W₂ t ht u v]
    have hhist1 :
        (fun (t : Fin n) (k : V) ↦ (splitAdd (tx (N₁ + N₂) enc W t.val t.isLt k i)).1) =
        (fun (t : Fin n) (k : V) ↦ tx N₁ P₁.encode W₁ t.val t.isLt k i) :=
      funext fun t ↦ funext fun k ↦ (htx t.val t.isLt k i).1
    have hhist2 :
        (fun (t : Fin n) (k : V) ↦ (splitAdd (tx (N₁ + N₂) enc W t.val t.isLt k i)).2) =
        (fun (t : Fin n) (k : V) ↦ tx N₂ P₂.encode W₂ t.val t.isLt k i) :=
      funext fun t ↦ funext fun k ↦ (htx t.val t.isLt k i).2
    change joinAdd
      (P₁.decode i (W₁ i)
        (fun t k ↦ (splitAdd (tx (N₁ + N₂) enc W t.val t.isLt k i)).1))
      (P₂.decode i (W₂ i)
        (fun t k ↦ (splitAdd (tx (N₁ + N₂) enc W t.val t.isLt k i)).2)) =
      fun ℓ ↦ ∑ k : V, W k ℓ
    rw [hhist1, hhist2, P₁.correct W₁ i, P₂.correct W₂ i]
    ext ℓ
    rcases lt_or_ge ℓ.val L₁ with hlt | hge
    · have hℓ : ℓ = Fin.castAdd L₂ ⟨ℓ.val, hlt⟩ := Fin.ext rfl
      conv_lhs => rw [hℓ, joinAdd, Fin.addCases_left]
      simp [W₁, splitAdd]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge
      have hrlt : r < L₂ := by omega
      have hℓ : ℓ = Fin.natAdd L₁ ⟨r, hrlt⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
      conv_lhs => rw [hℓ, joinAdd, Fin.addCases_right]
      simp [W₂, splitAdd, hℓ]

/-- Super-slot time expansion: any `n`-slot protocol on the scaled network `D • N` (`D ≥ 1`)
can be simulated on `N` in `D * n` network uses by grouping `D` consecutive slots per super-slot. -/
def AllReduceProtocol.timeExpand {V : Type*} [Fintype V] {N : Network V}
    {F : Type*} [AddCommMonoid F] {L n : ℕ} (D : ℕ) (hD : 0 < D)
    (P : AllReduceProtocol (D • N) F L n) :
    AllReduceProtocol N F L (D * n) where
  encode t i wi hist j :=
    let superHist : Fin (t.val / D) → ∀ k : V, Fin (D * N.bw k i) → F := fun s k ↦
      joinMul D (N.bw k i) fun d ↦
        hist ⟨s.val * D + d.val, mul_add_lt_of_div t.val s.isLt d.isLt⟩ k
    splitMul D (N.bw i j)
      (P.encode ⟨t.val / D, div_lt_of_lt_mul_left t.isLt⟩ i wi superHist j)
      ⟨t.val % D, Nat.mod_lt t.val hD⟩
  decode i wi hist :=
    P.decode i wi fun q k ↦
      joinMul D (N.bw k i) fun d ↦
        hist ⟨q.val * D + d.val, mul_add_lt_mul_left q.isLt d.isLt⟩ k
  correct W i := by
    let enc : ∀ (t : Fin (D * n)) (i : V), (Fin L → F) →
        (Fin t.val → ∀ k : V, Fin (N.bw k i) → F) → ∀ j : V, Fin (N.bw i j) → F :=
      fun t i wi hist j ↦
        let superHist : Fin (t.val / D) → ∀ k : V, Fin (D * N.bw k i) → F := fun s k ↦
          joinMul D (N.bw k i) fun d ↦
            hist ⟨s.val * D + d.val, mul_add_lt_of_div t.val s.isLt d.isLt⟩ k
        splitMul D (N.bw i j)
          (P.encode ⟨t.val / D, div_lt_of_lt_mul_left t.isLt⟩ i wi superHist j)
          ⟨t.val % D, Nat.mod_lt t.val hD⟩
    have hsuper : ∀ (q : ℕ) (hq : q < n) (d : Fin D) (u v : V),
        tx N enc W (q * D + d.val) (mul_add_lt_mul_left hq d.isLt) u v =
          splitMul D (N.bw u v) (tx (D • N) P.encode W q hq u v) d := by
      intro q
      induction q using Nat.strong_induction_on with
      | ind q ih =>
        intro hq d u v
        have hqd := mul_add_lt_mul_left hq d.isLt
        rw [tx_eq N enc W (q * D + d.val) hqd u v,
          tx_eq (D • N) P.encode W q hq u v]
        have hdiv : (q * D + d.val) / D = q := by
          rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt d.isLt, add_zero]
        have hmod : (q * D + d.val) % D = d.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
        have henc := encode_congr P.encode
          (t₁ := ⟨(q * D + d.val) / D, div_lt_of_lt_mul_left hqd⟩)
          (t₂ := ⟨q, hq⟩) hdiv u (W u)
          (h₁ := fun s k ↦ joinMul D (N.bw k u) fun d' ↦
            tx N enc W (s.val * D + d'.val)
              ((mul_add_lt_of_div (q * D + d.val) s.isLt d'.isLt).trans hqd) k u)
          (h₂ := fun s k ↦ tx (D • N) P.encode W s.val (s.isLt.trans hq) k u)
          fun s hs₁ hs₂ k ↦ by
            have hinner :
                (fun d' : Fin D ↦
                  tx N enc W (s * D + d'.val)
                    ((mul_add_lt_of_div (q * D + d.val) hs₁ d'.isLt).trans hqd) k u) =
                splitMul D (N.bw k u)
                  (tx (D • N) P.encode W s (hs₂.trans hq) k u) :=
              funext fun d' ↦ ih s hs₂ (hs₂.trans hq) d' k u
            dsimp only
            rw [hinner, joinMul_splitMul]
        dsimp only [enc]
        rw [henc]
        have hr_eq : (⟨(q * D + d.val) % D, Nat.mod_lt _ hD⟩ : Fin D) = d := Fin.ext hmod
        rw [hr_eq]
    have hdecHist :
        (fun (q : Fin n) (k : V) ↦
          joinMul D (N.bw k i) fun d ↦
            tx N enc W (q.val * D + d.val) (mul_add_lt_mul_left q.isLt d.isLt) k i) =
        (fun (q : Fin n) (k : V) ↦
          tx (D • N) P.encode W q.val q.isLt k i) := by
      funext q k
      have hinner :
          (fun d : Fin D ↦
            tx N enc W (q.val * D + d.val) (mul_add_lt_mul_left q.isLt d.isLt) k i) =
          splitMul D (N.bw k i) (tx (D • N) P.encode W q.val q.isLt k i) :=
        funext fun d ↦ hsuper q.val q.isLt d k i
      rw [hinner, joinMul_splitMul]
    change P.decode i (W i)
      (fun (q : Fin n) (k : V) ↦ joinMul D (N.bw k i) fun d ↦
        tx N enc W (q.val * D + d.val) (mul_add_lt_mul_left q.isLt d.isLt) k i) =
      fun ℓ ↦ ∑ k : V, W k ℓ
    rw [hdecHist]
    exact P.correct W i

end Protocol

end Papers.arxiv_2602_22482
