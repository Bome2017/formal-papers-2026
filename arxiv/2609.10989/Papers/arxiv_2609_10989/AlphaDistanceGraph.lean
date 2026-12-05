module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, "Data
   Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
   Profiles", arXiv:2609.10989 (v1), https://arxiv.org/abs/2609.10989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10989.RedundancyBounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# $\alpha$-Pair-Distance Graphs, Cayley Structure, and Generation Profiles

Formalization of the first half of Section 5 (`\label{sec:invariants}`) of Anamika Singh and Abhay
Kumar Singh, *"Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and
Protection Profiles"* (`arXiv:2609.10989v1`):

1. **The $\alpha$-pair-distance graph and strictness criteria**: `alphaPairGraph`,
   `ServesAsPairFCSPC`, `ServesAsSystematicPairFCSPC`, `ServesAsHammingFCC`,
   `not_strict_fcspc_of_connected`, `not_strict_fcspc_of_lt_card_image`, and
   `servesAsPairFCSPC_of_component_partition`.
2. **Linear codes, Cayley structure, and generation profiles**: `pairGenSet`,
   `alphaPairGraph_iso_addCayley`, `span_pairGenSet_eq_closure`, `pairGenProfile` ($\gamma_C^p$),
   `disconnectionThreshold` ($\alpha_p^*(C)$), `hammingGenProfile` ($\gamma_C^H$),
   `hammingDisconnectionThreshold` ($\alpha_H^*(C)$), `alphaPairGraph_components_cosets`, and
   the ternary $[4, 2, 3]_3$ (`ternaryExampleCode`) and binary $[10, 3, 3]_2$ (`binaryTenCode`)
   examples.

## Main declarations

* `Papers.«arxiv-2609.10989».alphaPairGraph`, `Papers.«arxiv-2609.10989».ServesAsPairFCSPC`,
  `Papers.«arxiv-2609.10989».ServesAsSystematicPairFCSPC`,
  `Papers.«arxiv-2609.10989».ServesAsHammingFCC`,
  `Papers.«arxiv-2609.10989».not_strict_fcspc_of_connected`,
  `Papers.«arxiv-2609.10989».not_strict_fcspc_of_lt_card_image`,
  `Papers.«arxiv-2609.10989».servesAsPairFCSPC_of_component_partition`.
* `Papers.«arxiv-2609.10989».pairGenSet`,
  `Papers.«arxiv-2609.10989».alphaPairGraph_iso_addCayley`,
  `Papers.«arxiv-2609.10989».span_pairGenSet_eq_closure`,
  `Papers.«arxiv-2609.10989».pairGenProfile`, `Papers.«arxiv-2609.10989».disconnectionThreshold`,
  `Papers.«arxiv-2609.10989».hammingGenProfile`,
  `Papers.«arxiv-2609.10989».hammingDisconnectionThreshold`,
  `Papers.«arxiv-2609.10989».alphaPairGraph_components_cosets`,
  `Papers.«arxiv-2609.10989».ternaryExampleCode`,
  `Papers.«arxiv-2609.10989».ternaryExampleCode_properties`,
  `Papers.«arxiv-2609.10989».binaryTenCode`,
  `Papers.«arxiv-2609.10989».binaryTenCode_properties`.

## Source correspondence

* `\label{def:alpha-pair-graph}`, `\label{thm:alpha-connected-nonexistence}`,
  `\label{thm:alpha-components-nonexistence}`, `\label{thm:pair-existence}`:
  `alphaPairGraph`, `ServesAsPairFCSPC`, `ServesAsSystematicPairFCSPC`, `ServesAsHammingFCC`,
  `not_strict_fcspc_of_connected`, `not_strict_fcspc_of_lt_card_image`,
  `servesAsPairFCSPC_of_component_partition`.
* `\label{lem:cayley-pair}`, `\label{cor:cosets-pair}`, `\label{fig:cayley-ternary}`,
  `\label{exa:pair-gen-fun-and-gen-thres}`, `\label{fig:levels-10-3}`:
  `pairGenSet`, `alphaPairGraph_iso_addCayley`, `span_pairGenSet_eq_closure`,
  `alphaPairGraph_components_cosets`, `pairGenProfile`, `disconnectionThreshold`,
  `ternaryExampleCode_properties`, `binaryTenCode_properties`.
-/

@[expose] public section

namespace Papers.arxiv_2609_10989

open TauCeti Finset

/-! ### 1. The $\alpha$-Pair-Distance Graph and Strictness Criteria -/

section AlphaPairGraph

/-- The `α`-pair-distance graph `G_p^α(C)` on `C : Set (Fin n → F)`. -/
def alphaPairGraph {n : ℕ} {F : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (α : ℕ) : SimpleGraph C where
  Adj u v := u ≠ v ∧ bSymbolDist 2 u.1 v.1 ≤ α
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [bSymbolDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `alphaPairGraph`. -/
@[simp, grind =]
theorem alphaPairGraph_adj {n : ℕ} {F : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (α : ℕ) (u v : C) :
    (alphaPairGraph C α).Adj u v ↔ u ≠ v ∧ bSymbolDist 2 u.1 v.1 ≤ α := Iff.rfl

/-- A code `C : Set (Fin n → F)` serves as an `(f : d_d, d_f)_p`-FCSPC-DP via a bijection
`(Fin k → F) → C`. -/
def ServesAsPairFCSPC {n k : ℕ} {F β : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (f : (Fin k → F) → β) (d_d d_f : ℕ) : Prop :=
  ∃ c : (Fin k → F) → C, Function.Bijective c ∧
    (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ bSymbolDist 2 (c x₁).1 (c x₂).1) ∧
    (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (c x₁).1 (c x₂).1)

/-- Equivalence characterization of `ServesAsPairFCSPC`. -/
@[simp, grind =]
theorem servesAsPairFCSPC_iff {n k : ℕ} {F β : Type*} [DecidableEq F]
    {C : Set (Fin n → F)} {f : (Fin k → F) → β} {d_d d_f : ℕ} :
    ServesAsPairFCSPC C f d_d d_f ↔
      ∃ c : (Fin k → F) → C, Function.Bijective c ∧
        (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ bSymbolDist 2 (c x₁).1 (c x₂).1) ∧
        (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (c x₁).1 (c x₂).1) := Iff.rfl

/-- Monotonicity of `ServesAsPairFCSPC` in `d_d`. -/
theorem ServesAsPairFCSPC.mono_dd {n k : ℕ} {F β : Type*} [DecidableEq F]
    {C : Set (Fin n → F)} {f : (Fin k → F) → β} {d_d d_d' d_f : ℕ}
    (hle : d_d ≤ d_d') (h : ServesAsPairFCSPC C f d_d' d_f) :
    ServesAsPairFCSPC C f d_d d_f :=
  let ⟨c, hbij, hd, hf⟩ := h; ⟨c, hbij, fun x₁ x₂ hne ↦ hle.trans (hd x₁ x₂ hne), hf⟩

/-- Characterization of `ServesAsPairFCSPC` via an injective map into `Fin n → F` with image `C`.
-/
theorem servesAsPairFCSPC_iff_exists_inj_range {n k : ℕ} {F β : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    ServesAsPairFCSPC C f d_d d_f ↔
      ∃ c : (Fin k → F) → (Fin n → F), Function.Injective c ∧ Set.range c = C ∧
        (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ bSymbolDist 2 (c x₁) (c x₂)) ∧
        (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (c x₁) (c x₂)) := by
  rw [servesAsPairFCSPC_iff]
  refine ⟨fun ⟨c, hbij, hd, hf⟩ ↦ ⟨fun x ↦ (c x).1, Subtype.val_injective.comp hbij.injective,
      Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ (c x).2,
        fun hy ↦ let ⟨x, hx⟩ := hbij.surjective ⟨y, hy⟩; ⟨x, congrArg Subtype.val hx⟩⟩, hd, hf⟩,
    fun ⟨c, hinj, hrange, hd, hf⟩ ↦ ⟨fun x ↦ ⟨c x, hrange ▸ ⟨x, rfl⟩⟩,
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hrange ▸ hy; ⟨x, Subtype.ext hx⟩⟩, hd, hf⟩⟩

/-- A code `C : Set (Fin (k + r) → F)` serves as a systematic `(f : d_d, d_f)_p`-FCSPC-DP. -/
def ServesAsSystematicPairFCSPC {k r : ℕ} {F β : Type*} [DecidableEq F]
    (C : Set (Fin (k + r) → F)) (f : (Fin k → F) → β) (d_d d_f : ℕ) : Prop :=
  ∃ enc : (Fin k → F) → (Fin (k + r) → F), Set.range enc = C ∧ IsFCSPCDP f d_d d_f enc

/-- Equivalence characterization of `ServesAsSystematicPairFCSPC`. -/
@[simp, grind =]
theorem servesAsSystematicPairFCSPC_iff {k r : ℕ} {F β : Type*} [DecidableEq F]
    {C : Set (Fin (k + r) → F)} {f : (Fin k → F) → β} {d_d d_f : ℕ} :
    ServesAsSystematicPairFCSPC C f d_d d_f ↔
      ∃ enc : (Fin k → F) → (Fin (k + r) → F),
        Set.range enc = C ∧ IsFCSPCDP f d_d d_f enc := Iff.rfl

/-- Every systematic `(f : d_d, d_f)_p`-FCSPC-DP code serves as an `(f : d_d, d_f)_p`-FCSPC-DP.
-/
theorem ServesAsSystematicPairFCSPC.toServesAsPairFCSPC {k r : ℕ} {F β : Type*} [DecidableEq F]
    {C : Set (Fin (k + r) → F)} {f : (Fin k → F) → β} {d_d d_f : ℕ}
    (h : ServesAsSystematicPairFCSPC C f d_d d_f) : ServesAsPairFCSPC C f d_d d_f := by
  obtain ⟨enc, hrange, henc⟩ := h; rw [isFCSPCDP_iff] at henc
  exact (servesAsPairFCSPC_iff_exists_inj_range C f d_d d_f).mpr
    ⟨enc, henc.1.injective, hrange, henc.2.1, henc.2.2⟩

/-- Any systematic `(f : d_d, d_f)_p`-FCSPC-DP of redundancy `r` upper-bounds `optRedundancyPair`.
-/
theorem ServesAsSystematicPairFCSPC.optRedundancyPair_le {k r : ℕ} {F β : Type*} [DecidableEq F]
    {C : Set (Fin (k + r) → F)} {f : (Fin k → F) → β} {d_d d_f : ℕ}
    (h : ServesAsSystematicPairFCSPC C f d_d d_f) : optRedundancyPair F f d_d d_f ≤ r :=
  let ⟨_, _, henc⟩ := h; Papers.arxiv_2609_10989.optRedundancyPair_le henc

/-- A code `C : Set (Fin n → F)` serves as an `(f : d_d, d_f)_H`-FCC-DP. -/
def ServesAsHammingFCC {n k : ℕ} {F β : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (f : (Fin k → F) → β) (d_d d_f : ℕ) : Prop :=
  ∃ c : (Fin k → F) → C, Function.Bijective c ∧
    (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ hammingDist (c x₁).1 (c x₂).1) ∧
    (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ hammingDist (c x₁).1 (c x₂).1)

/-- Equivalence characterization of `ServesAsHammingFCC`. -/
@[simp, grind =]
theorem servesAsHammingFCC_iff {n k : ℕ} {F β : Type*} [DecidableEq F]
    {C : Set (Fin n → F)} {f : (Fin k → F) → β} {d_d d_f : ℕ} :
    ServesAsHammingFCC C f d_d d_f ↔
      ∃ c : (Fin k → F) → C, Function.Bijective c ∧
        (∀ x₁ x₂, x₁ ≠ x₂ → d_d ≤ hammingDist (c x₁).1 (c x₂).1) ∧
        (∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ hammingDist (c x₁).1 (c x₂).1) := Iff.rfl

private lemma eq_of_reachable_alphaPairGraph {n k : ℕ} {F β : Type*} [DecidableEq F]
    {C : Set (Fin n → F)} {f : (Fin k → F) → β} {α d_f : ℕ}
    (hdf : α < d_f) (e : (Fin k → F) ≃ C)
    (hf : ∀ x₁ x₂, f x₁ ≠ f x₂ → d_f ≤ bSymbolDist 2 (e x₁).1 (e x₂).1)
    {u v : C} (hreach : (alphaPairGraph C α).Reachable u v) : f (e.symm u) = f (e.symm v) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    have hab : f (e.symm a) = f (e.symm b) := by
      by_contra hne
      have h1 : d_f ≤ bSymbolDist 2 a.1 b.1 := by simpa using hf (e.symm a) (e.symm b) hne
      have h2 : bSymbolDist 2 a.1 b.1 ≤ α := ((alphaPairGraph_adj C α a b).mp hadj).2; omega
    exact hab.trans ih

/-- **Connected-graph nonexistence theorem** (`\label{thm:alpha-connected-nonexistence}`): if
`G_p^α(C)` is connected, then `C` cannot serve as a strict `(f : d_d, d_f)_p`-FCSPC for any `f`
taking at least two distinct values and any `d_f > α`. -/
theorem not_strict_fcspc_of_connected {n k : ℕ} {F β : Type*} [DecidableEq F]
    {C : Set (Fin n → F)} {f : (Fin k → F) → β} {α d_d d_f : ℕ}
    (hconn : (alphaPairGraph C α).Connected)
    (hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂) (hdf : α < d_f) :
    ¬ ServesAsPairFCSPC C f d_d d_f := by
  rintro ⟨c, hbij, -, hf⟩; obtain ⟨x₁, x₂, hne⟩ := hnc
  let e : (Fin k → F) ≃ C := Equiv.ofBijective c hbij
  have heq := eq_of_reachable_alphaPairGraph hdf e hf (hconn (e x₁) (e x₂))
  rw [e.symm_apply_apply x₁, e.symm_apply_apply x₂] at heq; exact hne heq

/-- **Component-counting nonexistence theorem** (`\label{thm:alpha-components-nonexistence}`): if
the number of connected components of `G_p^α(C)` is strictly less than `|Im(f)|`, then `C` cannot
serve as a strict `(f : d_d, d_f)_p`-FCSPC for any `d_f > α`. -/
theorem not_strict_fcspc_of_lt_card_image {n k : ℕ} {F β : Type*} [DecidableEq F] [Finite F]
    {C : Set (Fin n → F)} {f : (Fin k → F) → β} {α d_d d_f : ℕ}
    (hlt : Nat.card (alphaPairGraph C α).ConnectedComponent < Nat.card (Set.range f))
    (hdf : α < d_f) : ¬ ServesAsPairFCSPC C f d_d d_f := by
  rintro ⟨c, hbij, -, hf⟩; let e : (Fin k → F) ≃ C := Equiv.ofBijective c hbij
  have : Finite C := Finite.of_equiv (Fin k → F) e
  have : Finite (alphaPairGraph C α).ConnectedComponent :=
    Finite.of_surjective (alphaPairGraph C α).connectedComponentMk Quot.mk_surjective
  have : Finite (Set.range f) :=
    Finite.of_surjective (fun x ↦ ⟨f x, x, rfl⟩) (fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩)
  let _ := Fintype.ofFinite (alphaPairGraph C α).ConnectedComponent
  let _ := Fintype.ofFinite (Set.range f)
  let q : (alphaPairGraph C α).ConnectedComponent → Set.range f :=
    Quot.lift (fun u ↦ ⟨f (e.symm u), e.symm u, rfl⟩) fun u v hreach ↦
      Subtype.ext (eq_of_reachable_alphaPairGraph hdf e hf hreach)
  have hsurj : Function.Surjective q := fun ⟨_, x, rfl⟩ ↦
    ⟨(alphaPairGraph C α).connectedComponentMk (e x),
      Subtype.ext (congrArg f (e.symm_apply_apply x))⟩
  have hle : Nat.card (Set.range f) ≤ Nat.card (alphaPairGraph C α).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective q hsurj
  omega

/-- **Existence theorem via component partitioning** (`\label{thm:pair-existence}`): if
`d_p(C) = d_d < d_f` and `C` partitions into `E = |Im(f)|` pairwise disjoint unions `B_0, ...,
B_{E-1}` of connected components of `G_p^{d_f - 1}(C)` with `|B_i| = |f^{-1}(a_i)|`, then `C`
serves as a strict `(f : d_d, d_f)_p`-FCSPC. -/
theorem servesAsPairFCSPC_of_component_partition {n k E : ℕ} {F β : Type*} [DecidableEq F]
    [Finite F] {C : Set (Fin n → F)} {f : (Fin k → F) → β} {d_d d_f : ℕ}
    (hd : bSymbolMinDist 2 C = d_d) (hdf : d_d < d_f)
    (a : Fin E ≃ Set.range f) (B : Fin E → Set C)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) (hcover : (⋃ i, B i) = Set.univ)
    (hcomp : ∀ i (u v : C), (alphaPairGraph C (d_f - 1)).Reachable u v → u ∈ B i → v ∈ B i)
    (hcard : ∀ i, Nat.card (B i) = Nat.card {x : Fin k → F // f x = (a i).1}) :
    ServesAsPairFCSPC C f d_d d_f := by
  classical
  have hbij : ∀ i : Fin E, ∃ φ : {x : Fin k → F // f x = (a i).1} ≃ B i, True := fun i ↦ by
    obtain ⟨x₀, hx₀⟩ := (a i).2
    have : Nonempty {x : Fin k → F // f x = (a i).1} := ⟨⟨x₀, hx₀⟩⟩
    have : 0 < Nat.card {x : Fin k → F // f x = (a i).1} := Nat.card_pos
    have : Finite (B i) := Nat.finite_of_card_ne_zero (by rw [hcard i]; omega)
    exact ⟨Classical.choice (Finite.card_eq.mp (hcard i).symm), trivial⟩
  choose φ _ using hbij
  let idx : (Fin k → F) → Fin E := fun x ↦ a.symm ⟨f x, x, rfl⟩
  have hidx_spec : ∀ x, f x = (a (idx x)).1 := fun x ↦
    (congrArg Subtype.val (a.apply_symm_apply ⟨f x, x, rfl⟩)).symm
  let c : (Fin k → F) → C := fun x ↦ (φ (idx x) ⟨x, hidx_spec x⟩).1
  have hc_mem : ∀ x, c x ∈ B (idx x) := fun x ↦ (φ (idx x) ⟨x, hidx_spec x⟩).2
  have hc_inj : Function.Injective c := fun x₁ x₂ hce ↦ by
    have hidx_eq : idx x₁ = idx x₂ := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hc_mem x₁) (hce ▸ hc_mem x₂)
    have hphi : ∀ {i j : Fin E} {u : {x // f x = (a i).1}} {v : {x // f x = (a j).1}},
        i = j → (φ i u).1 = (φ j v).1 → u.1 = v.1 := by
      rintro i j u v rfl huv; exact congrArg Subtype.val ((φ i).injective (Subtype.ext huv))
    exact hphi hidx_eq hce
  have hc_surj : Function.Surjective c := fun u ↦ by
    rcases Set.mem_iUnion.mp (hcover ▸ Set.mem_univ u) with ⟨i, hui⟩
    obtain ⟨⟨x, hx⟩, hφ⟩ := (φ i).surjective ⟨u, hui⟩
    have hix : idx x = i := a.injective (Subtype.ext ((hidx_spec x).symm.trans hx))
    have hphi_val : ∀ {i j : Fin E} {u : {y // f y = (a i).1}} {v : {y // f y = (a j).1}},
        i = j → u.1 = v.1 → (φ i u).1 = (φ j v).1 := by
      rintro i j u v rfl huv; obtain rfl : u = v := Subtype.ext huv; rfl
    exact ⟨x, (hphi_val hix rfl).trans (congrArg Subtype.val hφ)⟩
  refine ⟨c, ⟨hc_inj, hc_surj⟩, fun x₁ x₂ hne ↦ ?_, fun x₁ x₂ hne ↦ ?_⟩
  · have hne' : (c x₁).1 ≠ (c x₂).1 := Subtype.val_injective.ne (hc_inj.ne hne)
    exact hd ▸ bSymbolMinDist_le (b := 2) (c x₁).2 (c x₂).2 hne'
  · have hidx_ne : idx x₁ ≠ idx x₂ := fun h ↦
      hne ((hidx_spec x₁).trans ((congrArg (fun i ↦ (a i).1) h).trans (hidx_spec x₂).symm))
    have hnot_adj : ¬ (alphaPairGraph C (d_f - 1)).Adj (c x₁) (c x₂) := fun hadj ↦
      Set.disjoint_right.mp (hdisj hidx_ne) (hc_mem x₂)
        (hcomp (idx x₁) (c x₁) (c x₂) hadj.reachable (hc_mem x₁))
    rw [alphaPairGraph_adj] at hnot_adj; have : 0 < d_f := Nat.zero_lt_of_lt hdf
    have hnot_le : ¬ bSymbolDist 2 (c x₁).1 (c x₂).1 ≤ d_f - 1 :=
      fun hle ↦ hnot_adj ⟨hc_inj.ne (fun h ↦ hidx_ne (congrArg idx h)), hle⟩
    omega

end AlphaPairGraph

/-! ### 2. Linear Codes: Cayley Structure, Generation Profiles, and Examples -/

section LinearCodesAndProfiles

/-- The symbol-pair generating set `S_α^p = {c ∈ C : 0 < w_p(c) ≤ α}` inside `C`. -/
def pairGenSet {n : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) : Set C :=
  {c : C | 0 < bSymbolWeight 2 c.1 ∧ bSymbolWeight 2 c.1 ≤ α}

/-- Membership characterization for `pairGenSet`. -/
@[simp, grind =]
theorem mem_pairGenSet {n : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) (c : C) :
    c ∈ pairGenSet C α ↔ 0 < bSymbolWeight 2 c.1 ∧ bSymbolWeight 2 c.1 ≤ α := Iff.rfl

/-- **Cayley graph isomorphism for `α`-pair-distance graphs** (`\label{lem:cayley-pair}`):
`G_p^α(C) ≅ Cay(C, S_α^p)`. -/
def alphaPairGraph_iso_addCayley {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) :
    alphaPairGraph (C : Set (Fin n → F)) α ≃g SimpleGraph.addCayley (pairGenSet C α) where
  toEquiv := Equiv.refl C
  map_rel_iff' {u v} := by
    simp only [alphaPairGraph_adj, SimpleGraph.addCayley_adj, mem_pairGenSet]
    have hdist : bSymbolDist 2 u.1 v.1 = bSymbolWeight 2 (u.1 - v.1) :=
      bSymbolDist_eq_bSymbolWeight_sub 2 u.1 v.1
    have hneg : bSymbolWeight 2 (-u.1 + v.1) = bSymbolWeight 2 (u.1 - v.1) := by
      rw [show -u.1 + v.1 = -(u.1 - v.1) by abel, bSymbolWeight_neg]
    have hne : u ≠ v → -u + v ≠ 0 := fun huv h ↦ huv (by simpa using (congrArg (u + ·) h).symm)
    have hpos : -u + v ≠ 0 → 0 < bSymbolWeight 2 (-u.1 + v.1) := fun h ↦
      (bSymbolWeight_pos_iff (by omega)).mpr (fun heq ↦ h (Subtype.ext (by simpa using heq)))
    refine ⟨fun ⟨huv, hmem⟩ ↦ ⟨huv, ?_⟩,
      fun ⟨huv, hle⟩ ↦ ⟨huv, Or.inl ⟨hpos (hne huv), ?_⟩⟩⟩
    · rcases hmem with hmem | hmem
      · have h' : bSymbolWeight 2 (-u.1 + v.1) ≤ α := hmem.2; rwa [hneg, ← hdist] at h'
      · have h' : bSymbolWeight 2 (-v.1 + u.1) ≤ α := hmem.2
        rw [show -v.1 + u.1 = u.1 - v.1 by abel, ← hdist] at h'; exact h'
    · change bSymbolWeight 2 (-u.1 + v.1) ≤ α; rwa [hneg, ← hdist]

private lemma hammingNorm_smul_eq_of_ne_zero {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (z : Fin n → F) : hammingNorm (a • z) = hammingNorm z := by
  rw [hammingNorm, hammingNorm]; congr 1; ext i; simp [ha]

/-- Nonzero scalar multiplication preserves symbol-pair weight over a division ring. -/
theorem bSymbolWeight_smul_eq_of_ne_zero {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (z : Fin n → F) :
    bSymbolWeight 2 (a • z) = bSymbolWeight 2 z := by
  rw [bSymbolWeight_def, bSymbolWeight_def, hammingNorm, hammingNorm]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · have hj := congrFun h j
    rw [bSymbolRead_apply] at hj ⊢
    exact (mul_eq_zero.mp hj).resolve_left ha
  · have hj := congrFun h j
    rw [bSymbolRead_apply] at hj ⊢
    simp [hj]

private lemma span_weightSet_eq_closure {n : ℕ} {F : Type*} [DivisionRing F]
    (C : LinearCode F (Fin n)) (w : (Fin n → F) → ℕ)
    (hw : ∀ {a : F}, a ≠ 0 → ∀ z, w (a • z) = w z) (α : ℕ) :
    (Submodule.span F {c : C | 0 < w c.1 ∧ w c.1 ≤ α}).toAddSubgroup =
      AddSubgroup.closure {c : C | 0 < w c.1 ∧ w c.1 ≤ α} := by
  let S : Set C := {c : C | 0 < w c.1 ∧ w c.1 ≤ α}
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).mpr Submodule.subset_span)
  have hsmul : ∀ (a : F) (x : C),
      x ∈ AddSubgroup.closure S → a • x ∈ AddSubgroup.closure S := fun a x hx ↦ by
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      by_cases ha : a = 0
      · subst ha; rw [zero_smul]; exact AddSubgroup.zero_mem _
      · refine AddSubgroup.subset_closure ?_
        change 0 < w (a • y.1) ∧ w (a • y.1) ≤ α; rw [hw ha y.1]; exact hy
    | zero => rw [smul_zero]; exact AddSubgroup.zero_mem _
    | add x y _ _ ihx ihy => rw [smul_add]; exact AddSubgroup.add_mem _ ihx ihy
    | neg x _ ihx => rw [smul_neg]; exact AddSubgroup.neg_mem _ ihx
  let M : Submodule F C :=
    { carrier := AddSubgroup.closure S, zero_mem' := AddSubgroup.zero_mem _,
      add_mem' := AddSubgroup.add_mem _, smul_mem' := hsmul }
  have hle : Submodule.span F S ≤ M :=
    Submodule.span_le.mpr fun _ hy ↦ AddSubgroup.subset_closure hy
  exact hle

/-- Over a division ring, the additive subgroup generated by `S_α^p` coincides with its linear
span. -/
theorem span_pairGenSet_eq_closure {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) :
    (Submodule.span F (pairGenSet C α)).toAddSubgroup = AddSubgroup.closure (pairGenSet C α) :=
  span_weightSet_eq_closure C (bSymbolWeight 2)
    (fun ha z ↦ bSymbolWeight_smul_eq_of_ne_zero ha z) α

/-- Over a division ring, the additive subgroup generated by `S_α^H` coincides with its linear
span. -/
theorem span_hammingGenSet_eq_closure {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) :
    (Submodule.span F (hammingGenSet C α)).toAddSubgroup =
      AddSubgroup.closure (hammingGenSet C α) :=
  span_weightSet_eq_closure C hammingNorm (fun ha z ↦ hammingNorm_smul_eq_of_ne_zero ha z) α

/-- The pair-generation profile `γ_C^p(α) = dim_F ⟨S_α^p⟩`. -/
noncomputable def pairGenProfile {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) : ℕ :=
  Module.finrank F (Submodule.span F (pairGenSet C α))

/-- Definitional expansion of `pairGenProfile`. -/
theorem pairGenProfile_def {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) :
    pairGenProfile C α = Module.finrank F (Submodule.span F (pairGenSet C α)) := rfl

/-- The disconnection threshold `α_p^*(C) = max {α ≥ d_p(C) : γ_C^p(α) < dim C}`. -/
noncomputable def disconnectionThreshold {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) : ℕ :=
  sSup {α : ℕ | pairGenProfile C α < Module.finrank F C}

/-- Definitional expansion of `disconnectionThreshold`. -/
theorem disconnectionThreshold_def {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) :
    disconnectionThreshold C = sSup {α : ℕ | pairGenProfile C α < Module.finrank F C} := rfl

/-- The Hamming generation profile `γ_C^H(α) = dim_F ⟨S_α^H⟩`. -/
noncomputable def hammingGenProfile {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) : ℕ :=
  Module.finrank F (Submodule.span F (hammingGenSet C α))

/-- Definitional expansion of `hammingGenProfile`. -/
theorem hammingGenProfile_def {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) :
    hammingGenProfile C α = Module.finrank F (Submodule.span F (hammingGenSet C α)) := rfl

/-- The Hamming disconnection threshold `α_H^*(C) = max {α ≥ d_H(C) : γ_C^H(α) < dim C}`. -/
noncomputable def hammingDisconnectionThreshold {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) : ℕ :=
  sSup {α : ℕ | hammingGenProfile C α < Module.finrank F C}

/-- Definitional expansion of `hammingDisconnectionThreshold`. -/
theorem hammingDisconnectionThreshold_def {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) :
    hammingDisconnectionThreshold C =
      sSup {α : ℕ | hammingGenProfile C α < Module.finrank F C} := rfl

/-- Monotonicity of `pairGenProfile`. -/
theorem pairGenProfile_mono {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) {α₁ α₂ : ℕ} (h : α₁ ≤ α₂) :
    pairGenProfile C α₁ ≤ pairGenProfile C α₂ :=
  Submodule.finrank_mono (Submodule.span_mono fun _ hc ↦ ⟨hc.1, hc.2.trans h⟩)

/-- Monotonicity of `hammingGenProfile`. -/
theorem hammingGenProfile_mono {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) {α₁ α₂ : ℕ} (h : α₁ ≤ α₂) :
    hammingGenProfile C α₁ ≤ hammingGenProfile C α₂ :=
  Submodule.finrank_mono (Submodule.span_mono fun _ hc ↦ ⟨hc.1, hc.2.trans h⟩)

/-- Upper bound `γ_C^p(α) ≤ dim C`. -/
theorem pairGenProfile_le_finrank {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) : pairGenProfile C α ≤ Module.finrank F C := by
  rw [pairGenProfile_def, ← finrank_top F C]; exact Submodule.finrank_mono le_top

/-- Upper bound `γ_C^H(α) ≤ dim C`. -/
theorem hammingGenProfile_le_finrank {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) : hammingGenProfile C α ≤ Module.finrank F C := by
  rw [hammingGenProfile_def, ← finrank_top F C]; exact Submodule.finrank_mono le_top

/-- At `α = 0`, `γ_C^p(0) = 0`. -/
@[simp]
theorem pairGenProfile_zero {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) : pairGenProfile C 0 = 0 := by
  have h0 : pairGenSet C 0 = ∅ := by
    ext c; simp only [mem_pairGenSet, Set.mem_empty_iff_false, iff_false, not_and, not_le]; omega
  rw [pairGenProfile_def, h0, Submodule.span_empty, finrank_bot]

/-- At `α = 0`, `γ_C^H(0) = 0`. -/
@[simp]
theorem hammingGenProfile_zero {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) : hammingGenProfile C 0 = 0 := by
  have h0 : hammingGenSet C 0 = ∅ := by
    ext c; simp only [mem_hammingGenSet, Set.mem_empty_iff_false, iff_false, not_and, not_le]; omega
  rw [hammingGenProfile_def, h0, Submodule.span_empty, finrank_bot]

private lemma finrank_span_weight_eq_of_le {n : ℕ} {F : Type*} [DivisionRing F]
    (C : LinearCode F (Fin n)) (w : (Fin n → F) → ℕ)
    (hw : ∀ z : Fin n → F, z ≠ 0 → 0 < w z ∧ w z ≤ n) {α : ℕ} (hα : n ≤ α) :
    Module.finrank F (Submodule.span F {c : C | 0 < w c.1 ∧ w c.1 ≤ α}) =
      Module.finrank F C := by
  have htop : Submodule.span F {c : C | 0 < w c.1 ∧ w c.1 ≤ α} = ⊤ := by
    rw [eq_top_iff]; intro c _
    by_cases hc : c = 0
    · subst hc; exact Submodule.zero_mem _
    · obtain ⟨hpos, hle⟩ := hw c.1 (fun h ↦ hc (Subtype.ext h))
      exact Submodule.subset_span ⟨hpos, hle.trans hα⟩
  rw [htop, finrank_top]

/-- For `n ≤ α`, `γ_C^p(α) = dim C`. -/
theorem pairGenProfile_eq_finrank_of_le {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) {α : ℕ} (hα : n ≤ α) :
    pairGenProfile C α = Module.finrank F C :=
  finrank_span_weight_eq_of_le C (bSymbolWeight 2)
    (fun z hz ↦ ⟨(bSymbolWeight_pos_iff (by omega)).mpr hz, bSymbolWeight_le 2 z⟩) hα

/-- For `n ≤ α`, `γ_C^H(α) = dim C`. -/
theorem hammingGenProfile_eq_finrank_of_le {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) {α : ℕ} (hα : n ≤ α) :
    hammingGenProfile C α = Module.finrank F C :=
  finrank_span_weight_eq_of_le C hammingNorm
    (fun z hz ↦ ⟨Nat.pos_of_ne_zero (hammingNorm_ne_zero_iff.mpr hz),
      by simpa using hammingNorm_le_card_fintype (x := z)⟩) hα

private lemma one_le_finrank_of_ne_bot {n : ℕ} {F : Type*} [DivisionRing F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) : 1 ≤ Module.finrank F C := by
  obtain ⟨v, hvC, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have h1 : 1 ≤ Module.finrank F (Submodule.span F {(⟨v, hvC⟩ : C)}) := by
    rw [finrank_span_singleton (fun h ↦ hv0 (congrArg Subtype.val h))]
  have htop : Module.finrank F (⊤ : Submodule F C) = Module.finrank F C := finrank_top F C
  exact h1.trans ((Submodule.finrank_mono le_top).trans htop.le)

private lemma le_sSup_profile_iff {n k : ℕ} (γ : ℕ → ℕ) (hk : 0 < k)
    (hmono : ∀ {a b}, a ≤ b → γ a ≤ γ b) (h0 : γ 0 = 0) (hn : ∀ α, n ≤ α → γ α = k) (α : ℕ) :
    α ≤ sSup {β : ℕ | γ β < k} ↔ γ α < k := by
  have hbdd : BddAbove {β : ℕ | γ β < k} := ⟨n, fun β hβ ↦ by
    change γ β < k at hβ; by_contra hlt; rw [hn β (by omega)] at hβ; omega⟩
  exact ⟨fun hle ↦ (hmono hle).trans_lt (Nat.sSup_mem ⟨0, by change γ 0 < k; omega⟩ hbdd),
    fun hlt ↦ le_csSup hbdd hlt⟩

private lemma sSup_profile_lt_of_ne_bot {n k : ℕ} (γ : ℕ → ℕ) (hk : 0 < k)
    (hmono : ∀ {a b}, a ≤ b → γ a ≤ γ b) (h0 : γ 0 = 0) (hn : ∀ α, n ≤ α → γ α = k) :
    sSup {β : ℕ | γ β < k} < n := by
  have hmem := (le_sSup_profile_iff γ hk hmono h0 hn _).mp le_rfl
  by_contra hge
  have hle := hmono (by omega : n ≤ sSup {β : ℕ | γ β < k})
  rw [hn n le_rfl] at hle; omega

/-- For a nonzero linear code `C ≠ ⊥`, `α_p^*(C) < n`. -/
theorem disconnectionThreshold_lt_of_ne_bot {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) : disconnectionThreshold C < n :=
  sSup_profile_lt_of_ne_bot (pairGenProfile C) (one_le_finrank_of_ne_bot hC)
    (pairGenProfile_mono C) (pairGenProfile_zero C) (fun _ ↦ pairGenProfile_eq_finrank_of_le C)

/-- For a nonzero linear code `C ≠ ⊥`, `α_H^*(C) < n`. -/
theorem hammingDisconnectionThreshold_lt_of_ne_bot {n : ℕ} {F : Type*} [DivisionRing F]
    [DecidableEq F] {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    hammingDisconnectionThreshold C < n :=
  sSup_profile_lt_of_ne_bot (hammingGenProfile C) (one_le_finrank_of_ne_bot hC)
    (hammingGenProfile_mono C) (hammingGenProfile_zero C)
    (fun _ ↦ hammingGenProfile_eq_finrank_of_le C)

/-- Characterization `α ≤ α_p^*(C) ↔ γ_C^p(α) < dim C` for `C ≠ ⊥`. -/
theorem le_disconnectionThreshold_iff {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) (α : ℕ) :
    α ≤ disconnectionThreshold C ↔ pairGenProfile C α < Module.finrank F C :=
  le_sSup_profile_iff (pairGenProfile C) (one_le_finrank_of_ne_bot hC)
    (pairGenProfile_mono C) (pairGenProfile_zero C) (fun _ ↦ pairGenProfile_eq_finrank_of_le C) α

/-- Characterization `α_p^*(C) < α ↔ γ_C^p(α) = dim C` for `C ≠ ⊥`. -/
theorem disconnectionThreshold_lt_iff {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) (α : ℕ) :
    disconnectionThreshold C < α ↔ pairGenProfile C α = Module.finrank F C := by
  have := pairGenProfile_le_finrank C α; have := le_disconnectionThreshold_iff hC α; omega

/-- Characterization `α ≤ α_H^*(C) ↔ γ_C^H(α) < dim C` for `C ≠ ⊥`. -/
theorem le_hammingDisconnectionThreshold_iff {n : ℕ} {F : Type*} [DivisionRing F]
    [DecidableEq F] {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) (α : ℕ) :
    α ≤ hammingDisconnectionThreshold C ↔ hammingGenProfile C α < Module.finrank F C :=
  le_sSup_profile_iff (hammingGenProfile C) (one_le_finrank_of_ne_bot hC)
    (hammingGenProfile_mono C) (hammingGenProfile_zero C)
    (fun _ ↦ hammingGenProfile_eq_finrank_of_le C) α

/-- Characterization `α_H^*(C) < α ↔ γ_C^H(α) = dim C` for `C ≠ ⊥`. -/
theorem hammingDisconnectionThreshold_lt_iff {n : ℕ} {F : Type*} [DivisionRing F]
    [DecidableEq F] {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) (α : ℕ) :
    hammingDisconnectionThreshold C < α ↔ hammingGenProfile C α = Module.finrank F C := by
  have := hammingGenProfile_le_finrank C α; have := le_hammingDisconnectionThreshold_iff hC α; omega

/-- Explicit formula for `disconnectionThreshold C`. -/
theorem disconnectionThreshold_eq_ite {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    disconnectionThreshold C =
      if pairGenProfile C (minPairDist (C : Set (Fin n → F))) = Module.finrank F C then
        minPairDist (C : Set (Fin n → F)) - 1
      else
        sSup {α : ℕ | minPairDist (C : Set (Fin n → F)) ≤ α ∧
          pairGenProfile C α < Module.finrank F C} := by
  have hpos := one_le_finrank_of_ne_bot hC
  obtain ⟨v, hvC, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hd_pos : 0 < minPairDist (C : Set (Fin n → F)) := by
    rw [minPairDist_eq_bSymbolMinDist, bSymbolMinDist_pos_iff (by omega)]
    exact ⟨v, hvC, 0, C.zero_mem, hv0⟩
  split_ifs with heq
  · have hlt := (disconnectionThreshold_lt_iff hC _).mpr heq
    have hge : minPairDist (C : Set (Fin n → F)) - 1 ≤ disconnectionThreshold C := by
      rw [le_disconnectionThreshold_iff hC]
      have hempty : pairGenSet C (minPairDist (C : Set (Fin n → F)) - 1) = ∅ := by
        ext c; simp only [mem_pairGenSet, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro hc_pos
        have hmin := bSymbolMinDist_le (b := 2) c.2 C.zero_mem
          ((bSymbolWeight_pos_iff (by omega)).mp hc_pos)
        rw [bSymbolDist_zero_right, ← minPairDist_eq_bSymbolMinDist] at hmin; omega
      rw [pairGenProfile_def, hempty, Submodule.span_empty, finrank_bot]; exact hpos
    omega
  · have hlt_prof : pairGenProfile C (minPairDist (C : Set (Fin n → F))) < Module.finrank F C :=
      lt_of_le_of_ne (pairGenProfile_le_finrank C _) heq
    have hbdd : BddAbove {α : ℕ | minPairDist (C : Set (Fin n → F)) ≤ α ∧
        pairGenProfile C α < Module.finrank F C} :=
      ⟨n, fun α hα ↦ by
        change minPairDist (C : Set (Fin n → F)) ≤ α ∧
          pairGenProfile C α < Module.finrank F C at hα
        by_contra hlt; rw [pairGenProfile_eq_finrank_of_le C (by omega)] at hα; omega⟩
    exact le_antisymm
      (le_csSup hbdd ⟨(le_disconnectionThreshold_iff hC _).mpr hlt_prof,
        (le_disconnectionThreshold_iff hC _).mp le_rfl⟩)
      (csSup_le ⟨minPairDist (C : Set (Fin n → F)), le_rfl, hlt_prof⟩ fun α hα ↦
        (le_disconnectionThreshold_iff hC α).mpr hα.2)

/-- A finite-dimensional vector space `V` over a finite field `F` has cardinality
`Fintype.card F ^ Module.finrank F V`. -/
theorem natCard_module_eq_pow_finrank {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] :
    Nat.card V = Fintype.card F ^ Module.finrank F V := by
  let b := Module.finBasis F V
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma natCard_closure_pairGenSet {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (C : LinearCode F (Fin n)) (α : ℕ) :
    Nat.card (AddSubgroup.closure (pairGenSet C α)) = Fintype.card F ^ pairGenProfile C α := by
  have h1 : Nat.card (AddSubgroup.closure (pairGenSet C α)) =
      Nat.card (Submodule.span F (pairGenSet C α)) :=
    Nat.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Submodule.mem_toAddSubgroup _).mp
      ((span_pairGenSet_eq_closure C α).symm ▸ hx)⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, (span_pairGenSet_eq_closure C α) ▸ (Submodule.mem_toAddSubgroup _).mpr hx⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [h1, pairGenProfile_def]
  exact natCard_module_eq_pow_finrank (F := F) (V := Submodule.span F (pairGenSet C α))

/-- Reachability in `G_p^α(C)` is equivalent to lying in the same coset of `⟨S_α^p⟩`. -/
theorem reachable_alphaPairGraph_iff {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) (u v : C) :
    (alphaPairGraph (C : Set (Fin n → F)) α).Reachable u v ↔
      u - v ∈ Submodule.span F (pairGenSet C α) := by
  have hiso := (alphaPairGraph_iso_addCayley C α).reachable_iff (u := u) (v := v)
  have hreach := SimpleGraph.reachable_addCayley_iff (s := pairGenSet C α)
    (u := alphaPairGraph_iso_addCayley C α u) (v := alphaPairGraph_iso_addCayley C α v)
  have hmem : (-(alphaPairGraph_iso_addCayley C α u) + alphaPairGraph_iso_addCayley C α v ∈
      AddSubgroup.closure (pairGenSet C α)) ↔ u - v ∈ Submodule.span F (pairGenSet C α) := by
    have hsp : (u - v ∈ Submodule.span F (pairGenSet C α)) ↔
        u - v ∈ AddSubgroup.closure (pairGenSet C α) := by
      rw [← Submodule.mem_toAddSubgroup, span_pairGenSet_eq_closure]
    rw [hsp]
    change -u + v ∈ AddSubgroup.closure (pairGenSet C α) ↔
      u - v ∈ AddSubgroup.closure (pairGenSet C α)
    rw [show u - v = -(-u + v) by abel]
    exact (AddSubgroup.neg_mem_iff _).symm
  exact hiso.symm.trans (hreach.trans hmem)

/-- Every connected component of `G_p^α(C)` has cardinality `q ^ γ_C^p(α)`. -/
theorem natCard_connectedComponent_alphaPairGraph {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (C : LinearCode F (Fin n)) (α : ℕ)
    (comp : (alphaPairGraph (C : Set (Fin n → F)) α).ConnectedComponent) :
    Nat.card comp.supp = Fintype.card F ^ pairGenProfile C α := by
  let iso := alphaPairGraph_iso_addCayley C α; let comp' := iso.connectedComponentEquiv comp
  have hsupp : Nat.card comp.supp = Nat.card comp'.supp :=
    Nat.card_congr ⟨fun ⟨u, hu⟩ ↦ ⟨iso u, by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
        exact congrArg iso.connectedComponentEquiv hu⟩,
      fun ⟨u, hu⟩ ↦ ⟨iso.symm u, by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
        exact iso.connectedComponentEquiv.injective (by simpa [comp'] using hu)⟩,
      fun ⟨u, _⟩ ↦ Subtype.ext (iso.symm_apply_apply u),
      fun ⟨u, _⟩ ↦ Subtype.ext (iso.apply_symm_apply u)⟩
  have : Finite C :=
    Nat.finite_of_card_ne_zero (by rw [natCard_module_eq_pow_finrank (F := F) (V := C)]; positivity)
  rw [hsupp, natCard_connectedComponent_addCayley (pairGenSet C α) comp',
    natCard_closure_pairGenSet]

/-- The total number of connected components of `G_p^α(C)` is `q ^ (dim C - γ_C^p(α))`. -/
theorem natCard_connectedComponents_alphaPairGraph {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (C : LinearCode F (Fin n)) (α : ℕ) :
    Nat.card (alphaPairGraph (C : Set (Fin n → F)) α).ConnectedComponent =
      Fintype.card F ^ (Module.finrank F C - pairGenProfile C α) := by
  have hC : Nat.card C = Fintype.card F ^ Module.finrank F C :=
    natCard_module_eq_pow_finrank (F := F) (V := C)
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hC]; positivity)
  rw [Nat.card_congr (alphaPairGraph_iso_addCayley C α).connectedComponentEquiv]
  have hmul := card_components_mul_closure_addCayley (pairGenSet C α)
  have hpow : Fintype.card F ^ Module.finrank F C =
      Fintype.card F ^ (Module.finrank F C - pairGenProfile C α) *
        Fintype.card F ^ pairGenProfile C α := by
    rw [← pow_add, Nat.sub_add_cancel (pairGenProfile_le_finrank C α)]
  rw [natCard_closure_pairGenSet, hC, hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos _) hmul

/-- Disconnectedness equivalence for `G_p^α(C)`: `G_p^α(C)` is disconnected iff `⟨S_α^p⟩ < ⊤` iff
`γ_C^p(α) < dim C`. -/
theorem not_connected_alphaPairGraph_iff {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (α : ℕ) :
    (¬ (alphaPairGraph (C : Set (Fin n → F)) α).Connected ↔
      Submodule.span F (pairGenSet C α) < ⊤) ∧
      (Submodule.span F (pairGenSet C α) < ⊤ ↔ pairGenProfile C α < Module.finrank F C) := by
  have hlt_iff : Submodule.span F (pairGenSet C α) < ⊤ ↔
      pairGenProfile C α < Module.finrank F C := by
    rw [pairGenProfile_def, ← finrank_top F C]
    exact ⟨fun h ↦ Submodule.finrank_lt_finrank_of_lt h,
      fun h ↦ lt_of_le_of_ne le_top (fun heq ↦ by rw [heq] at h; exact lt_irrefl _ h)⟩
  refine ⟨?_, hlt_iff⟩
  rw [(alphaPairGraph_iso_addCayley C α).connected_iff,
    SimpleGraph.connected_addCayley_iff_closure_eq_top, ← span_pairGenSet_eq_closure]
  have htop : (Submodule.span F (pairGenSet C α)).toAddSubgroup = ⊤ ↔
      Submodule.span F (pairGenSet C α) = ⊤ :=
    ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ (Submodule.mem_toAddSubgroup _).mp (h ▸ trivial),
     fun h ↦ by rw [h]; rfl⟩
  rw [htop, lt_top_iff_ne_top]

/-- **Coset decomposition of `G_p^α(C)`** (`\label{cor:cosets-pair}`). -/
theorem alphaPairGraph_components_cosets {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (C : LinearCode F (Fin n)) (α : ℕ) :
    (∀ u v : C, (alphaPairGraph (C : Set (Fin n → F)) α).Reachable u v ↔
      u - v ∈ Submodule.span F (pairGenSet C α)) ∧
    (∀ comp : (alphaPairGraph (C : Set (Fin n → F)) α).ConnectedComponent,
      Nat.card comp.supp = Fintype.card F ^ pairGenProfile C α) ∧
    (Nat.card (alphaPairGraph (C : Set (Fin n → F)) α).ConnectedComponent =
      Fintype.card F ^ (Module.finrank F C - pairGenProfile C α)) ∧
    ((¬ (alphaPairGraph (C : Set (Fin n → F)) α).Connected ↔
      Submodule.span F (pairGenSet C α) < ⊤) ∧
      (Submodule.span F (pairGenSet C α) < ⊤ ↔ pairGenProfile C α < Module.finrank F C)) :=
  ⟨reachable_alphaPairGraph_iff C α, natCard_connectedComponent_alphaPairGraph C α,
   natCard_connectedComponents_alphaPairGraph C α, not_connected_alphaPairGraph_iff C α⟩

/-! #### Examples 3 and 4: Ternary `[4, 2, 3]_3` and Binary `[10, 3, 3]_2` Linear Codes -/

/-- Characterization of `Matrix.generatedBy G` as the range of an explicit encoding agreeing with
`Matrix.vecMul · G`. -/
theorem range_eq_generatedBy {m n : ℕ} {F : Type*} [Field F]
    (G : Matrix (Fin m) (Fin n) F) (c : (Fin m → F) → (Fin n → F))
    (hc : ∀ a, Matrix.vecMul a G = c a) : Set.range c = G.generatedBy := by
  ext v; rw [SetLike.mem_coe, Matrix.mem_generatedBy_iff]; simp_rw [hc]; rfl

/-- Dimension and range characterization for a matrix-generated linear code admitting an injective
linear encoding. -/
theorem sysGeneratedCode_dim {k n : ℕ} {F : Type*} [Field F] [Finite F]
    (G : Matrix (Fin k) (Fin n) F) (c : (Fin k → F) → (Fin n → F))
    (hc : ∀ a, Matrix.vecMul a G = c a)
    (hadd : ∀ a b, c (a + b) = c a + c b) (hsmul : ∀ (r : F) a, c (r • a) = r • c a)
    (hinj : Function.Injective c) :
    Set.range c = Matrix.generatedBy G ∧ Module.finrank F (Matrix.generatedBy G) = k := by
  let _ := Fintype.ofFinite F
  have hrange : Set.range c = Matrix.generatedBy G := range_eq_generatedBy G c hc
  let fLin : (Fin k → F) →ₗ[F] Matrix.generatedBy G :=
    { toFun := fun a ↦ ⟨c a, by rw [← SetLike.mem_coe, ← hrange]; exact ⟨a, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (hadd a b)
      map_smul' := fun r a ↦ Subtype.ext (hsmul r a) }
  have hbij : Function.Bijective fLin :=
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ let ⟨a, ha⟩ := (Set.ext_iff.mp hrange v).mpr hv; ⟨a, Subtype.ext ha⟩⟩
  refine ⟨hrange, ?_⟩
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective fLin hbij),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Exact minimum symbol-pair distance of a linear code from a minimum-weight encoding witness. -/
theorem minPairDist_eq_of_encoding {k n d : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (c : (Fin k → F) → (Fin n → F)) (hc0 : c 0 = 0)
    (hrange : Set.range c = C) (x₀ : Fin k → F) (hx₀ : c x₀ ≠ 0)
    (hwt₀ : symbolPairWeight (c x₀) = d)
    (hwt : ∀ x : Fin k → F, x ≠ 0 → d ≤ symbolPairWeight (c x)) :
    minPairDist (C : Set (Fin n → F)) = d := by
  have hv0 : (0 : Fin n → F) ∈ (C : Set (Fin n → F)) := C.zero_mem
  have hv1 : c x₀ ∈ (C : Set (Fin n → F)) := hrange ▸ ⟨x₀, rfl⟩
  refine le_antisymm ?_ ?_
  · have hle := bSymbolMinDist_le (b := 2) hv1 hv0 hx₀
    rw [bSymbolDist_zero_right, ← symbolPairWeight_eq_bSymbolWeight, hwt₀] at hle; exact hle
  · have hnt : (C : Set (Fin n → F)).Nontrivial := ⟨c x₀, hv1, 0, hv0, hx₀⟩
    rw [minPairDist_eq_bSymbolMinDist, le_bSymbolMinDist_iff hnt]
    intro u hu v hv huv
    rw [bSymbolDist_eq_bSymbolWeight_sub, ← symbolPairWeight_eq_bSymbolWeight]
    obtain ⟨x, hx⟩ := (Set.ext_iff.mp hrange (u - v)).mpr (C.sub_mem hu hv)
    have hx_ne : x ≠ 0 := fun h ↦ huv (sub_eq_zero.mp (by rw [← hx, h, hc0]))
    rw [← hx]; exact hwt x hx_ne

private lemma finrank_span_pair_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u, v}) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg01 : g 0 = 0 ∧ g 1 = 0 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (g 0) with h0 | h0 <;>
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (g 1) with h1 | h1
      · exact ⟨h0, h1⟩
      · have hgv : v = 0 := by simpa [h0, h1] using hg
        exact absurd hgv hv
      · have hgu : u = 0 := by simpa [h0, h1] using hg
        exact absurd hgu hu
      · have huv0 : u + v = 0 := by simpa [h0, h1] using hg
        have hneg : -v = v := by
          rw [← neg_one_smul (ZMod 2) v, (by decide : (-1 : ZMod 2) = 1), one_smul]
        exact absurd ((eq_neg_of_add_eq_zero_left huv0).trans hneg) huv
    intro i; fin_cases i <;> [exact hg01.1; exact hg01.2]
  have hrange : Set.range ![u, v] = {u, v} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- The `[4, 2, 3]_3` linear symbol-pair code `C = ⟨(1, 1, 0, 0), (0, 1, 1, 1)⟩ ⊆ F_3^4`
(`\label{fig:cayley-ternary}`). -/
noncomputable def ternaryExampleCode : LinearCode (ZMod 3) (Fin 4) :=
  Matrix.generatedBy (![![1, 1, 0, 0], ![0, 1, 1, 1]] : Matrix (Fin 2) (Fin 4) (ZMod 3))

/-- Structural verification of `ternaryExampleCode` (`\label{fig:cayley-ternary}`): dimension `2`,
minimum pair-distance `3`, generator set `{(1,1,0,0), (2,2,0,0)}`, generation profile `1`, and `3`
disconnected components of size `3`. -/
theorem ternaryExampleCode_properties :
    Module.finrank (ZMod 3) ternaryExampleCode = 2 ∧
      minPairDist (ternaryExampleCode : Set (Fin 4 → ZMod 3)) = 3 ∧
      Subtype.val '' pairGenSet ternaryExampleCode 3 =
        ({![1, 1, 0, 0], ![2, 2, 0, 0]} : Set (Fin 4 → ZMod 3)) ∧
      pairGenProfile ternaryExampleCode 3 = 1 ∧
      Nat.card (alphaPairGraph (ternaryExampleCode : Set (Fin 4 → ZMod 3)) 3).ConnectedComponent =
        3 ∧
      (∀ comp : (alphaPairGraph (ternaryExampleCode : Set (Fin 4 → ZMod 3)) 3).ConnectedComponent,
        Nat.card comp.supp = 3) ∧
      ¬ (alphaPairGraph (ternaryExampleCode : Set (Fin 4 → ZMod 3)) 3).Connected := by
  let c : (Fin 2 → ZMod 3) → (Fin 4 → ZMod 3) := fun a ↦ ![a 0, a 0 + a 1, a 1, a 1]
  have hinj_c : Function.Injective c := fun a b hab ↦ funext fun i ↦ by
    fin_cases i
    · exact congrFun hab 0
    · exact congrFun hab 3
  obtain ⟨hrange', hdim'⟩ := sysGeneratedCode_dim
    (![![1, 1, 0, 0], ![0, 1, 1, 1]] : Matrix (Fin 2) (Fin 4) (ZMod 3)) c
    (fun a ↦ by ext i; fin_cases i <;> simp [c, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    (fun a b ↦ by ext i; fin_cases i <;> simp [c]; ring)
    (fun r a ↦ by ext i; fin_cases i <;> simp [c]; ring) hinj_c
  have hrange : Set.range c = ternaryExampleCode := hrange'
  have hdim : Module.finrank (ZMod 3) ternaryExampleCode = 2 := hdim'
  have hmin : minPairDist (ternaryExampleCode : Set (Fin 4 → ZMod 3)) = 3 :=
    minPairDist_eq_of_encoding ternaryExampleCode c (by ext i; fin_cases i <;> rfl) hrange
      ![1, 0] (by decide) (by decide) (by decide)
  have hv1 : (![1, 1, 0, 0] : Fin 4 → ZMod 3) ∈ ternaryExampleCode := by
    rw [← SetLike.mem_coe, ← hrange]; exact ⟨![1, 0], by decide⟩
  have hv2 : (![2, 2, 0, 0] : Fin 4 → ZMod 3) ∈ ternaryExampleCode := by
    rw [← SetLike.mem_coe, ← hrange]; exact ⟨![2, 0], by decide⟩
  have hS3 : Subtype.val '' pairGenSet ternaryExampleCode 3 =
      ({![1, 1, 0, 0], ![2, 2, 0, 0]} : Set (Fin 4 → ZMod 3)) := by
    have hchar : ∀ a : Fin 2 → ZMod 3,
        (0 < symbolPairWeight (c a) ∧ symbolPairWeight (c a) ≤ 3) ↔
          (c a = ![1, 1, 0, 0] ∨ c a = ![2, 2, 0, 0]) := by decide
    ext y
    simp only [Set.mem_image, mem_pairGenSet, Set.mem_insert_iff, Set.mem_singleton_iff,
      ← symbolPairWeight_eq_bSymbolWeight]
    constructor
    · rintro ⟨⟨y, hyC⟩, ⟨hpos, hle⟩, rfl⟩
      dsimp only at hpos hle ⊢
      obtain ⟨a, ha⟩ := (Set.ext_iff.mp hrange y).mpr (SetLike.mem_coe.mpr hyC)
      rw [← ha] at hpos hle ⊢
      exact (hchar a).mp ⟨hpos, hle⟩
    · rintro (rfl | rfl)
      · exact ⟨⟨![1, 1, 0, 0], hv1⟩, ⟨by dsimp only; decide, by dsimp only; decide⟩, rfl⟩
      · exact ⟨⟨![2, 2, 0, 0], hv2⟩, ⟨by dsimp only; decide, by dsimp only; decide⟩, rfl⟩
  have hprof : pairGenProfile ternaryExampleCode 3 = 1 := by
    have h2 : (⟨![2, 2, 0, 0], hv2⟩ : ternaryExampleCode) =
        (2 : ZMod 3) • ⟨![1, 1, 0, 0], hv1⟩ :=
      Subtype.ext (by decide : (![2, 2, 0, 0] : Fin 4 → ZMod 3) = (2 : ZMod 3) • ![1, 1, 0, 0])
    have hset : pairGenSet ternaryExampleCode 3 =
        {⟨![1, 1, 0, 0], hv1⟩, ⟨![2, 2, 0, 0], hv2⟩} := by
      ext u; rw [← Subtype.val_injective.mem_set_image, hS3]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    have hgen : Submodule.span (ZMod 3) (pairGenSet ternaryExampleCode 3) =
        Submodule.span (ZMod 3) {⟨![1, 1, 0, 0], hv1⟩} := by
      rw [hset]; refine le_antisymm (Submodule.span_le.mpr ?_)
        (Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp)))
      rintro u (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_singleton _)
      · rw [h2]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    rw [pairGenProfile_def, hgen]
    exact finrank_span_singleton
      (fun h ↦ absurd (congrArg Subtype.val h) (by decide : (![1, 1, 0, 0] : Fin 4 → ZMod 3) ≠ 0))
  refine ⟨hdim, hmin, hS3, hprof, ?_, ?_, ?_⟩
  · rw [natCard_connectedComponents_alphaPairGraph, hdim, hprof, ZMod.card]; norm_num
  · intro comp; rw [natCard_connectedComponent_alphaPairGraph, hprof, ZMod.card, pow_one]
  · rw [(not_connected_alphaPairGraph_iff ternaryExampleCode 3).1,
      (not_connected_alphaPairGraph_iff ternaryExampleCode 3).2, hdim, hprof]; omega

/-- The `[10, 3, 3]_2` block-disjoint linear symbol-pair code
(`\label{exa:pair-gen-fun-and-gen-thres}`). -/
noncomputable def binaryTenCode : LinearCode (ZMod 2) (Fin 10) :=
  Matrix.generatedBy
    (![![1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
       ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1]] : Matrix (Fin 3) (Fin 10) (ZMod 2))

/-- Structural verification of `binaryTenCode` (`\label{exa:pair-gen-fun-and-gen-thres}`,
`\label{fig:levels-10-3}`): dimension `3`, minimum pair-distance `3`, generation profile
`(1, 2, 3)` at `α = 3, 4, 5`, component counts `(4, 2, 1)`, and disconnection threshold `4`. -/
theorem binaryTenCode_properties :
    Module.finrank (ZMod 2) binaryTenCode = 3 ∧
      minPairDist (binaryTenCode : Set (Fin 10 → ZMod 2)) = 3 ∧
      pairGenProfile binaryTenCode 3 = 1 ∧
      pairGenProfile binaryTenCode 4 = 2 ∧
      pairGenProfile binaryTenCode 5 = 3 ∧
      Nat.card (alphaPairGraph (binaryTenCode : Set (Fin 10 → ZMod 2)) 3).ConnectedComponent = 4 ∧
      Nat.card (alphaPairGraph (binaryTenCode : Set (Fin 10 → ZMod 2)) 4).ConnectedComponent = 2 ∧
      Nat.card (alphaPairGraph (binaryTenCode : Set (Fin 10 → ZMod 2)) 5).ConnectedComponent = 1 ∧
      disconnectionThreshold binaryTenCode = 4 := by
  let c : (Fin 3 → ZMod 2) → (Fin 10 → ZMod 2) :=
    fun a ↦ ![a 0, a 0, 0, a 1, a 1, a 1, a 2, a 2, a 2, a 2]
  have hinj_c : Function.Injective c := fun a b hab ↦ funext fun i ↦ by
    fin_cases i
    · exact congrFun hab 0
    · exact congrFun hab 3
    · exact congrFun hab 6
  obtain ⟨hrange', hdim'⟩ := sysGeneratedCode_dim
    (![![1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1]] : Matrix (Fin 3) (Fin 10) (ZMod 2)) c
    (fun a ↦ by ext i; fin_cases i <;> simp [c, Matrix.vecMul, dotProduct, Fin.sum_univ_three])
    (fun a b ↦ by ext i; fin_cases i <;> rfl)
    (fun r a ↦ by ext i; fin_cases i <;> rfl) hinj_c
  have hrange : Set.range c = binaryTenCode := hrange'
  have hdim : Module.finrank (ZMod 2) binaryTenCode = 3 := hdim'
  have hC : binaryTenCode ≠ ⊥ := fun hbot ↦ by
    have hmem : c ![1, 0, 0] ∈ (⊥ : LinearCode (ZMod 2) (Fin 10)) := by
      rw [← hbot, ← SetLike.mem_coe, ← hrange]; exact ⟨![1, 0, 0], rfl⟩
    exact absurd ((Submodule.mem_bot (ZMod 2)).mp hmem) (by decide)
  have hmin : minPairDist (binaryTenCode : Set (Fin 10 → ZMod 2)) = 3 :=
    minPairDist_eq_of_encoding binaryTenCode c (by ext i; fin_cases i <;> rfl) hrange
      ![1, 0, 0] (by decide) (by decide) (by decide)
  let v0 : Fin 10 → ZMod 2 := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  let v1 : Fin 10 → ZMod 2 := ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0]
  let v2 : Fin 10 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
  have hv0 : v0 ∈ binaryTenCode := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨![1, 0, 0], rfl⟩
  have hv1 : v1 ∈ binaryTenCode := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨![0, 1, 0], rfl⟩
  have hv2 : v2 ∈ binaryTenCode := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨![0, 0, 1], rfl⟩
  let u0 : binaryTenCode := ⟨v0, hv0⟩; let u1 : binaryTenCode := ⟨v1, hv1⟩
  let u2 : binaryTenCode := ⟨v2, hv2⟩
  have hprof3 : pairGenProfile binaryTenCode 3 = 1 := by
    have hchar : ∀ a : Fin 3 → ZMod 2,
        (0 < symbolPairWeight (c a) ∧ symbolPairWeight (c a) ≤ 3) ↔ a = ![1, 0, 0] := by decide
    have hset : pairGenSet binaryTenCode 3 = {u0} := by
      ext u; obtain ⟨a, ha⟩ := (Set.ext_iff.mp hrange u.1).mpr u.2
      rw [mem_pairGenSet, Set.mem_singleton_iff, ← symbolPairWeight_eq_bSymbolWeight, ← ha, hchar a,
        Subtype.ext_iff, ← ha]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ hinj_c h⟩
    rw [pairGenProfile_def, hset]
    exact finrank_span_singleton (fun h ↦ absurd (congrArg Subtype.val h) (by decide : v0 ≠ 0))
  have hprof4 : pairGenProfile binaryTenCode 4 = 2 := by
    have hchar : ∀ a : Fin 3 → ZMod 2,
        (0 < symbolPairWeight (c a) ∧ symbolPairWeight (c a) ≤ 4) ↔
          (a = ![1, 0, 0] ∨ a = ![0, 1, 0]) := by decide
    have hset : pairGenSet binaryTenCode 4 = {u0, u1} := by
      ext u; obtain ⟨a, ha⟩ := (Set.ext_iff.mp hrange u.1).mpr u.2
      simp only [mem_pairGenSet, Set.mem_insert_iff, Set.mem_singleton_iff,
        ← symbolPairWeight_eq_bSymbolWeight, Subtype.ext_iff, ← ha, hchar a]
      constructor
      · rintro (h1 | h2)
        · left; exact h1 ▸ rfl
        · right; exact h2 ▸ rfl
      · rintro (h1 | h2)
        · left; exact hinj_c h1
        · right; exact hinj_c h2
    rw [pairGenProfile_def, hset]
    exact finrank_span_pair_zmod2 (fun h ↦ absurd (congrArg Subtype.val h) (by decide : v0 ≠ 0))
      (fun h ↦ absurd (congrArg Subtype.val h) (by decide : v1 ≠ 0))
      (fun h ↦ absurd (congrArg Subtype.val h) (by decide : v0 ≠ v1))
  have hprof5 : pairGenProfile binaryTenCode 5 = 3 := by
    have hspan5 : Submodule.span (ZMod 2) (pairGenSet binaryTenCode 5) = ⊤ := by
      rw [eq_top_iff]; intro u _; obtain ⟨a, ha⟩ := (Set.ext_iff.mp hrange u.1).mpr u.2
      have hu : u = a 0 • u0 + a 1 • u1 + a 2 • u2 := Subtype.ext (by
        rw [← ha]; ext i; fin_cases i <;> simp [c, u0, u1, u2, v0, v1, v2])
      have hu0 : u0 ∈ pairGenSet binaryTenCode 5 := by
        rw [mem_pairGenSet, ← symbolPairWeight_eq_bSymbolWeight]
        change 0 < symbolPairWeight v0 ∧ symbolPairWeight v0 ≤ 5; exact ⟨by decide, by decide⟩
      have hu1 : u1 ∈ pairGenSet binaryTenCode 5 := by
        rw [mem_pairGenSet, ← symbolPairWeight_eq_bSymbolWeight]
        change 0 < symbolPairWeight v1 ∧ symbolPairWeight v1 ≤ 5; exact ⟨by decide, by decide⟩
      have hu2 : u2 ∈ pairGenSet binaryTenCode 5 := by
        rw [mem_pairGenSet, ← symbolPairWeight_eq_bSymbolWeight]
        change 0 < symbolPairWeight v2 ∧ symbolPairWeight v2 ≤ 5; exact ⟨by decide, by decide⟩
      rw [hu]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _
        (Submodule.subset_span hu0)) (Submodule.smul_mem _ _ (Submodule.subset_span hu1)))
        (Submodule.smul_mem _ _ (Submodule.subset_span hu2))
    rw [pairGenProfile_def, hspan5, finrank_top, hdim]
  refine ⟨hdim, hmin, hprof3, hprof4, hprof5, ?_, ?_, ?_, ?_⟩
  · rw [natCard_connectedComponents_alphaPairGraph, hdim, hprof3, ZMod.card]; norm_num
  · rw [natCard_connectedComponents_alphaPairGraph, hdim, hprof4, ZMod.card]; norm_num
  · rw [natCard_connectedComponents_alphaPairGraph, hdim, hprof5, ZMod.card]; norm_num
  · have h1 : 4 ≤ disconnectionThreshold binaryTenCode := by
      rw [le_disconnectionThreshold_iff hC, hdim, hprof4]; omega
    have h2 : disconnectionThreshold binaryTenCode < 5 := by
      rw [disconnectionThreshold_lt_iff hC, hdim, hprof5]
    omega

end LinearCodesAndProfiles


end Papers.arxiv_2609_10989
