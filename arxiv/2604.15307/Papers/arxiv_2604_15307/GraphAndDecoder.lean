module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307
   (v1, 2026-04-16), https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Papers.arxiv_2604_15307.Defs

/-!
# Witness-Based CSS Distance Upper Bounds: Direct Search, Cycle-8 ETS, and Decoder Residuals

Formalization of Section 6 of Kenta Kasai, *Heuristic Search for Minimum-Distance Upper-Bound
Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`), establishing witness-based CSS
distance upper bounds from finite verified logical candidate sets, cycle-8-connected elementary
trapping sets (ETSs), and pure-type decoder-failure residuals, together with concrete verification
of the three representative ETS graphs in Figure 1.

## Main declarations

* **Direct CSS-search upper bounds**:
  `Papers.arxiv_2604_15307.directUpperBoundX`,
  `Papers.arxiv_2604_15307.directUpperBoundZ`,
  `Papers.arxiv_2604_15307.distX_le_directUpperBoundX`,
  `Papers.arxiv_2604_15307.distZ_le_directUpperBoundZ`,
  `Papers.arxiv_2604_15307.direct_css_upper_X`,
  `Papers.arxiv_2604_15307.direct_css_upper_X_nlat`,
  `Papers.arxiv_2604_15307.direct_css_upper_Z`,
  `Papers.arxiv_2604_15307.direct_css_upper_Z_nlat`.
* **Tanner graphs and cycle-8-connected ETSs**:
  `Papers.arxiv_2604_15307.tannerGraph`,
  `Papers.arxiv_2604_15307.tannerGraph_adj`,
  `Papers.arxiv_2604_15307.tannerGraph_isBipartiteWith`,
  `Papers.arxiv_2604_15307.activeChecks`,
  `Papers.arxiv_2604_15307.checkDegIn`,
  `Papers.arxiv_2604_15307.oddBoundary`,
  `Papers.arxiv_2604_15307.tannerSubgraphVertices`,
  `Papers.arxiv_2604_15307.IsETS`,
  `Papers.arxiv_2604_15307.IsCycle8ConnectedETS`.
* **Cycle-8 ETS syndrome and distance bounds**:
  `Papers.arxiv_2604_15307.mulVec_indicatorVec_eq_oddBoundary`,
  `Papers.arxiv_2604_15307.hammingWeight_mulVec_indicatorVec_of_isETS`,
  `Papers.arxiv_2604_15307.cycle8_b0_mem_checkedBy`,
  `Papers.arxiv_2604_15307.cycle8_b0_ne_zero`,
  `Papers.arxiv_2604_15307.cycle8_b0_upper`,
  `Papers.arxiv_2604_15307.cycle8_b2pair_mem_checkedBy`,
  `Papers.arxiv_2604_15307.cycle8_b2pair_upper`,
  `Papers.arxiv_2604_15307.cycle8_css_upper_X`,
  `Papers.arxiv_2604_15307.cycle8_css_upper_X_pair`,
  `Papers.arxiv_2604_15307.cycle8_css_upper_Z`,
  `Papers.arxiv_2604_15307.cycle8_css_upper_Z_pair`.
* **Representative Figure 1 ETS graphs**:
  `Papers.arxiv_2604_15307.fig1Matrix62`,
  `Papers.arxiv_2604_15307.fig1_62_isCycle8ConnectedETS`,
  `Papers.arxiv_2604_15307.fig1Matrix122`,
  `Papers.arxiv_2604_15307.fig1_122_isCycle8ConnectedETS`,
  `Papers.arxiv_2604_15307.fig1Matrix82`,
  `Papers.arxiv_2604_15307.fig1_82_isETS`,
  `Papers.arxiv_2604_15307.fig1_82_not_cycle8ConnectedETS`.
* **Decoder-failure residual upper bounds**:
  `Papers.arxiv_2604_15307.pauliWeight`,
  `Papers.arxiv_2604_15307.decoder_failure_upper_X`,
  `Papers.arxiv_2604_15307.decoder_failure_upper_Z`.

## Source correspondence

* Section 6.1 (`\label{sec:direct-css-search-en}`, Proposition `\label{prop:direct-css-upper-en}`):
  `directUpperBoundX`, `directUpperBoundZ`, `distX_le_directUpperBoundX`,
  `distZ_le_directUpperBoundZ`, `direct_css_upper_X`, `direct_css_upper_X_nlat`,
  `direct_css_upper_Z`, `direct_css_upper_Z_nlat`.
* Section 6.2 (`\label{sec:cycle8-ets-en}`, Definition `\label{def:cycle8-ets-en}`):
  `tannerGraph`, `tannerGraph_adj`, `tannerGraph_isBipartiteWith`, `activeChecks`, `checkDegIn`,
  `oddBoundary`, `tannerSubgraphVertices`, `IsETS`, `IsCycle8ConnectedETS`.
* Lemma 6.3:
  `mulVec_indicatorVec_eq_oddBoundary`, `hammingWeight_mulVec_indicatorVec_of_isETS`.
* Proposition 6.4:
  `cycle8_b0_mem_checkedBy`, `cycle8_b0_ne_zero`, `cycle8_b0_upper`.
* Proposition 6.5:
  `cycle8_b2pair_mem_checkedBy`, `cycle8_b2pair_upper`.
* Corollary 6.6:
  `cycle8_css_upper_X`, `cycle8_css_upper_X_pair`, `cycle8_css_upper_Z`,
  `cycle8_css_upper_Z_pair`.
* Figure 1:
  `fig1Matrix62`, `fig1_62_isCycle8ConnectedETS`, `fig1Matrix122`,
  `fig1_122_isCycle8ConnectedETS`, `fig1Matrix82`, `fig1_82_isETS`,
  `fig1_82_not_cycle8ConnectedETS`.
* Section 6.3 (`Proposition \label{prop:decoder-failure-upper-en}`):
  `pauliWeight`, `decoder_failure_upper_X`, `decoder_failure_upper_Z`.

## Formalization Notes

* Figure 1(c) (`\label{fig:cycle8-connected-ets-en}`, `ub_en.tex` lines 1029--1030, 1145--1190)
  displays the `(8, 2)` path-`4` attachment pattern (`fig1Matrix82`) under "representative
  cycle-8-connected ETS patterns". While `fig1Matrix82` is an `(8, 2)` ETS (`fig1_82_isETS`),
  its two path-`4` attachment variable nodes (`6` and `7`, TikZ `v7` and `v8`) do not lie on
  any `8`-cycle (`fig1_82_not_cycle8ConnectedETS`; the shortest cycle containing them has length
  `12`).
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Direct CSS-search upper bounds (Section 6.1) -/

/-- Minimum Hamming weight among a nonempty finite candidate set `WX` of `X`-type logical
representatives. -/
def directUpperBoundX {n : ℕ} (WX : Finset (Fin n → ZMod 2)) (hWX : WX.Nonempty) : ℕ :=
  (WX.image hammingWeight).min' (hWX.image hammingWeight)

/-- Minimum Hamming weight among a nonempty finite candidate set `WZ` of `Z`-type logical
representatives. -/
def directUpperBoundZ {n : ℕ} (WZ : Finset (Fin n → ZMod 2)) (hWZ : WZ.Nonempty) : ℕ :=
  (WZ.image hammingWeight).min' (hWZ.image hammingWeight)

/-- Defining equation for `directUpperBoundX`. -/
theorem directUpperBoundX_def {n : ℕ} (WX : Finset (Fin n → ZMod 2)) (hWX : WX.Nonempty) :
    directUpperBoundX WX hWX = (WX.image hammingWeight).min' (hWX.image hammingWeight) := by
  unfold directUpperBoundX
  rfl

/-- Defining equation for `directUpperBoundZ`. -/
theorem directUpperBoundZ_def {n : ℕ} (WZ : Finset (Fin n → ZMod 2)) (hWZ : WZ.Nonempty) :
    directUpperBoundZ WZ hWZ = (WZ.image hammingWeight).min' (hWZ.image hammingWeight) := by
  unfold directUpperBoundZ
  rfl

/-- If `WX` is a nonempty finite set of vectors in `\mathrm{Ker}(H_Z) \setminus \mathrm{Row}(H_X)`,
then `d_X` is at most the minimum Hamming weight over `WX`. -/
theorem distX_le_directUpperBoundX {rX rXLat rZ rZLat n : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n)
    {WX : Finset (Fin n → ZMod 2)} (hWX : WX.Nonempty)
    (hsub : ∀ x ∈ WX, C.HZ *ᵥ x = 0 ∧ x ∉ C.HX.generatedBy) :
    C.distX ≤ directUpperBoundX WX hWX := by
  rw [directUpperBoundX_def]
  have hmem : (WX.image hammingWeight).min' (hWX.image hammingWeight) ∈ WX.image hammingWeight :=
    Finset.min'_mem (WX.image hammingWeight) (hWX.image hammingWeight)
  obtain ⟨x, hxW, hxw⟩ := Finset.mem_image.mp hmem
  rw [← hxw]
  exact C.distX_le_of_mem ((C.mem_logicalRepsX_iff x).mpr (hsub x hxW))

/-- If `WZ` is a nonempty finite set of vectors in `\mathrm{Ker}(H_X) \setminus \mathrm{Row}(H_Z)`,
then `d_Z` is at most the minimum Hamming weight over `WZ`. -/
theorem distZ_le_directUpperBoundZ {rX rXLat rZ rZLat n : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n)
    {WZ : Finset (Fin n → ZMod 2)} (hWZ : WZ.Nonempty)
    (hsub : ∀ z ∈ WZ, C.HX *ᵥ z = 0 ∧ z ∉ C.HZ.generatedBy) :
    C.distZ ≤ directUpperBoundZ WZ hWZ := by
  rw [directUpperBoundZ_def]
  have hmem : (WZ.image hammingWeight).min' (hWZ.image hammingWeight) ∈ WZ.image hammingWeight :=
    Finset.min'_mem (WZ.image hammingWeight) (hWZ.image hammingWeight)
  obtain ⟨z, hzW, hzw⟩ := Finset.mem_image.mp hmem
  rw [← hzw]
  exact C.distZ_le_of_mem ((C.mem_logicalRepsZ_iff z).mpr (hsub z hzW))

/-- Any single vector `x ∈ \mathrm{Ker}(H_Z) \setminus \mathrm{Row}(H_X)` upper-bounds `d_X`
by its Hamming weight. -/
theorem direct_css_upper_X {rX rXLat rZ rZLat n : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n)
    {x : Fin n → ZMod 2} (hker : C.HZ *ᵥ x = 0) (hrow : x ∉ C.HX.generatedBy) :
    C.distX ≤ hammingWeight x :=
  C.distX_le_of_mem ((C.mem_logicalRepsX_iff x).mpr ⟨hker, hrow⟩)

/-- If `x ∈ \mathrm{Ker}(H_Z) \setminus \mathrm{Row}(H_X)` also lies outside
`\mathrm{Row}(\tilde{H}_X)`, then `d_X^{(\mathrm{nlat})} ≤ \mathrm{wt}(x)`. -/
theorem direct_css_upper_X_nlat {rX rXLat rZ rZLat n : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n)
    {x : Fin n → ZMod 2} (hker : C.HZ *ᵥ x = 0) (hrow : x ∉ C.HX.generatedBy)
    (hnlat : x ∉ C.HXLat.generatedBy) :
    C.distXNLat ≤ hammingWeight x :=
  C.distXNLat_le_of_mem ((C.mem_logicalRepsX_iff x).mpr ⟨hker, hrow⟩) hnlat

/-- Any single vector `z ∈ \mathrm{Ker}(H_X) \setminus \mathrm{Row}(H_Z)` upper-bounds `d_Z`
by its Hamming weight. -/
theorem direct_css_upper_Z {rX rXLat rZ rZLat n : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n)
    {z : Fin n → ZMod 2} (hker : C.HX *ᵥ z = 0) (hrow : z ∉ C.HZ.generatedBy) :
    C.distZ ≤ hammingWeight z :=
  C.distZ_le_of_mem ((C.mem_logicalRepsZ_iff z).mpr ⟨hker, hrow⟩)

/-- If `z ∈ \mathrm{Ker}(H_X) \setminus \mathrm{Row}(H_Z)` also lies outside
`\mathrm{Row}(\tilde{H}_Z)`, then `d_Z^{(\mathrm{nlat})} ≤ \mathrm{wt}(z)`. -/
theorem direct_css_upper_Z_nlat {rX rXLat rZ rZLat n : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n)
    {z : Fin n → ZMod 2} (hker : C.HX *ᵥ z = 0) (hrow : z ∉ C.HZ.generatedBy)
    (hnlat : z ∉ C.HZLat.generatedBy) :
    C.distZNLat ≤ hammingWeight z :=
  C.distZNLat_le_of_mem ((C.mem_logicalRepsZ_iff z).mpr ⟨hker, hrow⟩) hnlat

/-! ### Tanner graphs and cycle-8-connected ETSs (Section 6.2) -/

/-- The bipartite Tanner graph of a binary parity-check matrix `H`, with check nodes
`Sum.inl c` (`c : Fin m`) and variable nodes `Sum.inr v` (`v : Fin n`), adjacent if and
only if `H c v = 1`. -/
@[expose] def tannerGraph {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj u w := match u, w with
    | Sum.inl c, Sum.inr v => H c v = 1
    | Sum.inr v, Sum.inl c => H c v = 1
    | _, _ => False
  symm := ⟨fun u w h ↦ by rcases u with c | v <;> rcases w with c' | v' <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with c | v <;> exact h⟩

/-- Decidable adjacency instance for `tannerGraph`. -/
instance instDecidableRelTannerGraphAdj {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    DecidableRel (tannerGraph H).Adj
  | Sum.inl c, Sum.inr v => inferInstanceAs (Decidable (H c v = 1))
  | Sum.inr v, Sum.inl c => inferInstanceAs (Decidable (H c v = 1))
  | Sum.inl _, Sum.inl _ => isFalse not_false
  | Sum.inr _, Sum.inr _ => isFalse not_false

/-- Adjacency characterization for `tannerGraph`. -/
theorem tannerGraph_adj {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (u w : Fin m ⊕ Fin n) :
    (tannerGraph H).Adj u w ↔
      (∃ c v, u = Sum.inl c ∧ w = Sum.inr v ∧ H c v = 1) ∨
      (∃ c v, u = Sum.inr v ∧ w = Sum.inl c ∧ H c v = 1) := by
  cases u with
  | inl c =>
    cases w with
    | inl c' => simp [tannerGraph]
    | inr v => simp [tannerGraph]
  | inr v =>
    cases w with
    | inl c => simp [tannerGraph]
    | inr v' => simp [tannerGraph]

/-- Check-to-variable adjacency in `tannerGraph`. -/
@[simp]
theorem tannerGraph_adj_inl_inr {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (c : Fin m) (v : Fin n) :
    (tannerGraph H).Adj (Sum.inl c) (Sum.inr v) ↔ H c v = 1 :=
  Iff.rfl

/-- Variable-to-check adjacency in `tannerGraph`. -/
@[simp]
theorem tannerGraph_adj_inr_inl {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n) (c : Fin m) :
    (tannerGraph H).Adj (Sum.inr v) (Sum.inl c) ↔ H c v = 1 :=
  Iff.rfl

/-- No two check nodes are adjacent in `tannerGraph`. -/
@[simp]
theorem not_tannerGraph_adj_inl_inl {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (c₁ c₂ : Fin m) :
    ¬ (tannerGraph H).Adj (Sum.inl c₁) (Sum.inl c₂) :=
  not_false

/-- No two variable nodes are adjacent in `tannerGraph`. -/
@[simp]
theorem not_tannerGraph_adj_inr_inr {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v₁ v₂ : Fin n) :
    ¬ (tannerGraph H).Adj (Sum.inr v₁) (Sum.inr v₂) :=
  not_false

/-- The Tanner graph `tannerGraph H` is bipartite with check part `Set.range Sum.inl` and
variable part `Set.range Sum.inr`. -/
theorem tannerGraph_isBipartiteWith {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (tannerGraph H).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨c, hc⟩ ⟨v, hv⟩ ↦ Sum.inl_ne_inr (hc.trans hv.symm)
  mem_of_adj u w hadj := by
    cases u with
    | inl c =>
      cases w with
      | inl c' => exact hadj.elim
      | inr v => exact Or.inl ⟨⟨c, rfl⟩, ⟨v, rfl⟩⟩
    | inr v =>
      cases w with
      | inl c => exact Or.inr ⟨⟨v, rfl⟩, ⟨c, rfl⟩⟩
      | inr v' => exact hadj.elim

/-- Induced degree `d_S(c) = |N(c) \cap S|` of check node `c` inside variable set `S`. -/
@[expose] def checkDegIn {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) (c : Fin m) : ℕ :=
  (S.filter fun v ↦ H c v = 1).card

/-- Defining equation for `checkDegIn`. -/
theorem checkDegIn_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) (c : Fin m) :
    checkDegIn H S c = (S.filter fun v ↦ H c v = 1).card := by
  unfold checkDegIn
  rfl

/-- Set `\Gamma(S)` of check nodes adjacent to at least one variable node in `S`. -/
@[expose] def activeChecks {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun c ↦ 0 < checkDegIn H S c

/-- Defining equation for `activeChecks`. -/
theorem activeChecks_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) :
    activeChecks H S = Finset.univ.filter fun c ↦ 0 < checkDegIn H S c := by
  unfold activeChecks
  rfl

/-- Membership characterization for `activeChecks`. -/
@[simp]
theorem mem_activeChecks_iff {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) (c : Fin m) :
    c ∈ activeChecks H S ↔ ∃ v ∈ S, H c v = 1 := by
  simp [activeChecks_def, checkDegIn_def, Finset.card_pos, Finset.filter_nonempty_iff]

/-- Odd-check boundary `\partial S = \{c \in \Gamma(S) : d_S(c) \equiv 1 \pmod 2\}`. -/
@[expose] def oddBoundary {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) : Finset (Fin m) :=
  (activeChecks H S).filter fun c ↦ checkDegIn H S c % 2 = 1

/-- Defining equation for `oddBoundary`. -/
theorem oddBoundary_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) :
    oddBoundary H S = (activeChecks H S).filter fun c ↦ checkDegIn H S c % 2 = 1 := by
  unfold oddBoundary
  rfl

/-- Membership characterization for `oddBoundary`. -/
@[simp]
theorem mem_oddBoundary_iff {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) (c : Fin m) :
    c ∈ oddBoundary H S ↔ checkDegIn H S c % 2 = 1 := by
  rw [oddBoundary_def, Finset.mem_filter, mem_activeChecks_iff, and_iff_right_iff_imp]
  intro hmod
  have hpos : 0 < (S.filter fun v ↦ H c v = 1).card := by
    rw [← checkDegIn_def]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hv
  exact ⟨v, hv.1, hv.2⟩

/-- Vertex set `S \cup \Gamma(S)` of the Tanner subgraph induced by variable set `S`. -/
def tannerSubgraphVertices {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) : Set (Fin m ⊕ Fin n) :=
  Sum.inr '' (S : Set (Fin n)) ∪ Sum.inl '' (activeChecks H S : Set (Fin m))

/-- Defining equation for `tannerSubgraphVertices`. -/
theorem tannerSubgraphVertices_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) :
    tannerSubgraphVertices H S =
      Sum.inr '' (S : Set (Fin n)) ∪ Sum.inl '' (activeChecks H S : Set (Fin m)) := by
  unfold tannerSubgraphVertices
  rfl

/-- Check-node membership in `tannerSubgraphVertices`. -/
@[simp]
theorem mem_tannerSubgraphVertices_inl {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) (c : Fin m) :
    Sum.inl c ∈ tannerSubgraphVertices H S ↔ c ∈ activeChecks H S := by
  simp [tannerSubgraphVertices_def]

/-- Variable-node membership in `tannerSubgraphVertices`. -/
@[simp]
theorem mem_tannerSubgraphVertices_inr {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (S : Finset (Fin n)) (v : Fin n) :
    Sum.inr v ∈ tannerSubgraphVertices H S ↔ v ∈ S := by
  simp [tannerSubgraphVertices_def]

/-- Predicate asserting that variable subset `S` is an elementary trapping set (ETS) of type
`(a, b)` in the Tanner graph of `H`: `|S| = a`, `|\partial S| = b`, every active check
`c \in \Gamma(S)` satisfies `d_S(c) \in \{1, 2\}`, and the induced subgraph on `S \cup \Gamma(S)`
is connected. -/
def IsETS {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (a b : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = a ∧
  (oddBoundary H S).card = b ∧
  (∀ c ∈ activeChecks H S, checkDegIn H S c = 1 ∨ checkDegIn H S c = 2) ∧
  ((tannerGraph H).induce (tannerSubgraphVertices H S)).Connected

/-- Defining equation for `IsETS`. -/
theorem isETS_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (a b : ℕ) (S : Finset (Fin n)) :
    IsETS H a b S ↔
      S.card = a ∧
      (oddBoundary H S).card = b ∧
      (∀ c ∈ activeChecks H S, checkDegIn H S c = 1 ∨ checkDegIn H S c = 2) ∧
      ((tannerGraph H).induce (tannerSubgraphVertices H S)).Connected := by
  unfold IsETS
  rfl

/-- Predicate asserting that variable subset `S` is a cycle-8-connected ETS of type `(a, b)`:
`S` is an `(a, b)` ETS and equals the variable-node support of a nonempty chain of simple
`8`-cycles in `tannerGraph H` where each step `t + 1 ≤ k` overlaps the prefix union of supports
in at least one vertex. -/
def IsCycle8ConnectedETS {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (a b : ℕ) (S : Finset (Fin n)) : Prop :=
  IsETS H a b S ∧
  ∃ (k : ℕ) (v₀ : Fin (k + 1) → Fin m ⊕ Fin n)
    (p : ∀ t, (tannerGraph H).Walk (v₀ t) (v₀ t)),
    (∀ t, (p t).IsCycle ∧ (p t).length = 8) ∧
    (∀ (t : ℕ) (ht : t + 1 ≤ k),
      ∃ u, u ∈ (p ⟨t + 1, Nat.lt_succ_of_le ht⟩).support ∧
        ∃ j : Fin (k + 1), j.val ≤ t ∧ u ∈ (p j).support) ∧
    S = Finset.univ.filter fun v ↦ ∃ t, Sum.inr v ∈ (p t).support

/-- Defining equation for `IsCycle8ConnectedETS`. -/
theorem isCycle8ConnectedETS_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (a b : ℕ) (S : Finset (Fin n)) :
    IsCycle8ConnectedETS H a b S ↔
      IsETS H a b S ∧
      ∃ (k : ℕ) (v₀ : Fin (k + 1) → Fin m ⊕ Fin n)
        (p : ∀ t, (tannerGraph H).Walk (v₀ t) (v₀ t)),
        (∀ t, (p t).IsCycle ∧ (p t).length = 8) ∧
        (∀ (t : ℕ) (ht : t + 1 ≤ k),
          ∃ u, u ∈ (p ⟨t + 1, Nat.lt_succ_of_le ht⟩).support ∧
            ∃ j : Fin (k + 1), j.val ≤ t ∧ u ∈ (p j).support) ∧
        S = Finset.univ.filter fun v ↦ ∃ t, Sum.inr v ∈ (p t).support := by
  unfold IsCycle8ConnectedETS
  rfl

/-! ### Cycle-8 ETS syndrome and distance upper bounds (Lemma 6.3 – Corollary 6.6) -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (Nat.not_lt_zero n (Nat.succ_lt_succ_iff.mp (Nat.succ_lt_succ_iff.mp hn)))

/-- For any variable subset `S`, multiplying `H` by the indicator vector `\mathbf{1}_S` yields
the indicator vector of the odd-check boundary `\partial S`. -/
theorem mulVec_indicatorVec_eq_oddBoundary {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n)) :
    H *ᵥ indicatorVec S = indicatorVec (oddBoundary H S) := by
  ext c
  have hdot : (H *ᵥ indicatorVec S) c = ∑ v ∈ S, H c v :=
    dotProduct_indicatorVec_right (H c) S
  have hsum : (∑ v ∈ S, H c v) = (checkDegIn H S c : ZMod 2) := by
    have hite : ∀ v ∈ S, H c v = if H c v = 1 then (1 : ZMod 2) else 0 := by
      intro v _
      rcases zmod2_eq_zero_or_one (H c v) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    simp [checkDegIn_def]
  rw [hdot, hsum, indicatorVec_apply]
  simp_rw [mem_oddBoundary_iff]
  set k := checkDegIn H S c
  have hk : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
    have hdiv := Nat.div_add_mod k 2
    have hcast : (k : ZMod 2) = ((2 * (k / 2) + k % 2 : ℕ) : ZMod 2) := by rw [hdiv]
    rw [hcast, Nat.cast_add, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  rw [hk]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For an ETS `S` of type `(a, b)`, the induced check vector `H *ᵥ \mathbf{1}_S` has Hamming
weight `b`. -/
theorem hammingWeight_mulVec_indicatorVec_of_isETS {m n a b : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {S : Finset (Fin n)} (hS : IsETS H a b S) :
    hammingWeight (H *ᵥ indicatorVec S) = b := by
  rw [mulVec_indicatorVec_eq_oddBoundary, hammingWeight_indicator]
  exact (isETS_def H a b S).mp hS |>.2.1

/-- If `S` is a cycle-8-connected ETS of type `(a, 0)`, then `\mathbf{1}_S \in \mathrm{Ker}(H)`. -/
theorem cycle8_b0_mem_checkedBy {m n a : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    {S : Finset (Fin n)} (hS : IsCycle8ConnectedETS H a 0 S) :
    indicatorVec S ∈ H.checkedBy := by
  have hb : (oddBoundary H S).card = 0 :=
    ((isETS_def H a 0 S).mp ((isCycle8ConnectedETS_def H a 0 S).mp hS).1).2.1
  have hemp : oddBoundary H S = ∅ := Finset.card_eq_zero.mp hb
  rw [Matrix.mem_checkedBy_iff, mulVec_indicatorVec_eq_oddBoundary, hemp, indicatorVec_empty]

private lemma exists_inr_mem_support_of_not_nil {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {u w : Fin m ⊕ Fin n}
    (p : (tannerGraph H).Walk u w) (hp : ¬ p.Nil) :
    ∃ v : Fin n, Sum.inr v ∈ p.support := by
  cases p with
  | nil => exact (hp SimpleGraph.Walk.Nil.nil).elim
  | @cons _ y _ hadj q =>
    cases u with
    | inl c =>
      cases y with
      | inl c' => exact (not_tannerGraph_adj_inl_inl H c c' hadj).elim
      | inr v => exact ⟨v, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)⟩
    | inr v => exact ⟨v, SimpleGraph.Walk.start_mem_support _⟩

/-- If `S` is a cycle-8-connected ETS of type `(a, 0)`, then `\mathbf{1}_S \neq 0`. -/
theorem cycle8_b0_ne_zero {m n a : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    {S : Finset (Fin n)} (hS : IsCycle8ConnectedETS H a 0 S) :
    indicatorVec S ≠ 0 := by
  obtain ⟨_, k, v₀, p, hcyc, _, hSdef⟩ := (isCycle8ConnectedETS_def H a 0 S).mp hS
  have hnil : ¬ (p 0).Nil := (hcyc 0).1.not_nil
  obtain ⟨v, hv⟩ := exists_inr_mem_support_of_not_nil (p 0) hnil
  have hvS : v ∈ S := by
    rw [hSdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ v, 0, hv⟩
  intro hzero
  have hemp : S = ∅ := (indicatorVec_eq_zero_iff S).mp hzero
  rw [hemp] at hvS
  exact Finset.notMem_empty v hvS

/-- If `S` is a cycle-8-connected ETS of type `(a, 0)`, then `d(C(H)) ≤ a`. -/
theorem cycle8_b0_upper {m n a : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    {S : Finset (Fin n)} (hS : IsCycle8ConnectedETS H a 0 S) :
    classicalMinDist H ≤ a := by
  have hker : H *ᵥ indicatorVec S = 0 :=
    Matrix.mem_checkedBy_iff.mp (cycle8_b0_mem_checkedBy H hS)
  have hne : indicatorVec S ≠ 0 := cycle8_b0_ne_zero H hS
  have hcard : S.card = a :=
    ((isETS_def H a 0 S).mp ((isCycle8ConnectedETS_def H a 0 S).mp hS).1).1
  have hle : classicalMinDist H ≤ hammingWeight (indicatorVec S) :=
    classicalMinDist_le H hker hne
  rwa [hammingWeight_indicator, hcard] at hle

private lemma card_symmDiff_le_of_cycle8 {m n a₁ a₂ b₁ b₂ : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {S₁ S₂ : Finset (Fin n)}
    (hS₁ : IsCycle8ConnectedETS H a₁ b₁ S₁) (hS₂ : IsCycle8ConnectedETS H a₂ b₂ S₂) :
    (symmDiff S₁ S₂).card ≤ a₁ + a₂ := by
  have ha₁ : S₁.card = a₁ :=
    ((isETS_def H a₁ b₁ S₁).mp ((isCycle8ConnectedETS_def H a₁ b₁ S₁).mp hS₁).1).1
  have ha₂ : S₂.card = a₂ :=
    ((isETS_def H a₂ b₂ S₂).mp ((isCycle8ConnectedETS_def H a₂ b₂ S₂).mp hS₂).1).1
  rw [Finset.symmDiff_def, ← ha₁, ← ha₂]
  exact le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
      (Finset.card_le_card Finset.sdiff_subset))

/-- If `S₁` and `S₂` have the same odd-check boundary `\partial S_1 = \partial S_2`, then
`\mathbf{1}_{S_1 \triangle S_2} \in \mathrm{Ker}(H)`. -/
theorem cycle8_b2pair_mem_checkedBy {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {S₁ S₂ : Finset (Fin n)}
    (hbd : oddBoundary H S₁ = oddBoundary H S₂) :
    indicatorVec (symmDiff S₁ S₂) ∈ H.checkedBy := by
  rw [Matrix.mem_checkedBy_iff, indicatorVec_symmDiff, Matrix.mulVec_add,
    mulVec_indicatorVec_eq_oddBoundary, mulVec_indicatorVec_eq_oddBoundary, hbd]
  ext c
  change indicatorVec (oddBoundary H S₂) c + indicatorVec (oddBoundary H S₂) c = 0
  rcases zmod2_eq_zero_or_one (indicatorVec (oddBoundary H S₂) c) with h0 | h1
  · rw [h0, zero_add]
  · rw [h1]
    decide

/-- If `S₁, S₂` are cycle-8-connected ETSs of types `(a₁, 2)` and `(a₂, 2)` with
`\partial S_1 = \partial S_2` and `S_1 \triangle S_2 \neq \emptyset`, then
`d(C(H)) ≤ |S_1 \triangle S_2| ≤ a_1 + a_2`. -/
theorem cycle8_b2pair_upper {m n a₁ a₂ : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {S₁ S₂ : Finset (Fin n)}
    (hS₁ : IsCycle8ConnectedETS H a₁ 2 S₁) (hS₂ : IsCycle8ConnectedETS H a₂ 2 S₂)
    (hbd : oddBoundary H S₁ = oddBoundary H S₂)
    (hne : symmDiff S₁ S₂ ≠ ∅) :
    classicalMinDist H ≤ (symmDiff S₁ S₂).card ∧ (symmDiff S₁ S₂).card ≤ a₁ + a₂ := by
  have hker : H *ᵥ indicatorVec (symmDiff S₁ S₂) = 0 :=
    Matrix.mem_checkedBy_iff.mp (cycle8_b2pair_mem_checkedBy H hbd)
  have hvec : indicatorVec (symmDiff S₁ S₂) ≠ 0 :=
    mt (indicatorVec_eq_zero_iff (symmDiff S₁ S₂)).mp hne
  have hdist : classicalMinDist H ≤ (symmDiff S₁ S₂).card := by
    have hle := classicalMinDist_le H hker hvec
    rwa [hammingWeight_indicator] at hle
  exact ⟨hdist, card_symmDiff_le_of_cycle8 hS₁ hS₂⟩

/-- CSS `X`-distance upper bound from a cycle-8-connected `(a, 0)` ETS in `H_Z` outside
`\mathrm{Row}(H_X)`. -/
theorem cycle8_css_upper_X {rX rXLat rZ rZLat n a : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n) {S : Finset (Fin n)}
    (hS : IsCycle8ConnectedETS C.HZ a 0 S)
    (hrow : indicatorVec S ∉ C.HX.generatedBy) :
    C.distX ≤ a := by
  have hker : C.HZ *ᵥ indicatorVec S = 0 :=
    Matrix.mem_checkedBy_iff.mp (cycle8_b0_mem_checkedBy C.HZ hS)
  have ha : S.card = a :=
    ((isETS_def C.HZ a 0 S).mp ((isCycle8ConnectedETS_def C.HZ a 0 S).mp hS).1).1
  have hle := direct_css_upper_X C hker hrow
  rwa [hammingWeight_indicator, ha] at hle

/-- CSS `X`-distance upper bound from a pair of cycle-8-connected `(a₁, 2)` and `(a₂, 2)` ETSs
in `H_Z` with matching odd boundary whose symmetric difference lies outside `\mathrm{Row}(H_X)`. -/
theorem cycle8_css_upper_X_pair {rX rXLat rZ rZLat n a₁ a₂ : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n) {S₁ S₂ : Finset (Fin n)}
    (hS₁ : IsCycle8ConnectedETS C.HZ a₁ 2 S₁)
    (hS₂ : IsCycle8ConnectedETS C.HZ a₂ 2 S₂)
    (hbd : oddBoundary C.HZ S₁ = oddBoundary C.HZ S₂)
    (hrow : indicatorVec (symmDiff S₁ S₂) ∉ C.HX.generatedBy) :
    C.distX ≤ (symmDiff S₁ S₂).card ∧ (symmDiff S₁ S₂).card ≤ a₁ + a₂ := by
  have hker : C.HZ *ᵥ indicatorVec (symmDiff S₁ S₂) = 0 :=
    Matrix.mem_checkedBy_iff.mp (cycle8_b2pair_mem_checkedBy C.HZ hbd)
  have hdist : C.distX ≤ (symmDiff S₁ S₂).card := by
    have hle := direct_css_upper_X C hker hrow
    rwa [hammingWeight_indicator] at hle
  exact ⟨hdist, card_symmDiff_le_of_cycle8 hS₁ hS₂⟩

/-- CSS `Z`-distance upper bound from a cycle-8-connected `(a, 0)` ETS in `H_X` outside
`\mathrm{Row}(H_Z)`. -/
theorem cycle8_css_upper_Z {rX rXLat rZ rZLat n a : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n) {S : Finset (Fin n)}
    (hS : IsCycle8ConnectedETS C.HX a 0 S)
    (hrow : indicatorVec S ∉ C.HZ.generatedBy) :
    C.distZ ≤ a := by
  have hker : C.HX *ᵥ indicatorVec S = 0 :=
    Matrix.mem_checkedBy_iff.mp (cycle8_b0_mem_checkedBy C.HX hS)
  have ha : S.card = a :=
    ((isETS_def C.HX a 0 S).mp ((isCycle8ConnectedETS_def C.HX a 0 S).mp hS).1).1
  have hle := direct_css_upper_Z C hker hrow
  rwa [hammingWeight_indicator, ha] at hle

/-- CSS `Z`-distance upper bound from a pair of cycle-8-connected `(a₁, 2)` and `(a₂, 2)` ETSs
in `H_X` with matching odd boundary whose symmetric difference lies outside `\mathrm{Row}(H_Z)`. -/
theorem cycle8_css_upper_Z_pair {rX rXLat rZ rZLat n a₁ a₂ : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n) {S₁ S₂ : Finset (Fin n)}
    (hS₁ : IsCycle8ConnectedETS C.HX a₁ 2 S₁)
    (hS₂ : IsCycle8ConnectedETS C.HX a₂ 2 S₂)
    (hbd : oddBoundary C.HX S₁ = oddBoundary C.HX S₂)
    (hrow : indicatorVec (symmDiff S₁ S₂) ∉ C.HZ.generatedBy) :
    C.distZ ≤ (symmDiff S₁ S₂).card ∧ (symmDiff S₁ S₂).card ≤ a₁ + a₂ := by
  have hker : C.HX *ᵥ indicatorVec (symmDiff S₁ S₂) = 0 :=
    Matrix.mem_checkedBy_iff.mp (cycle8_b2pair_mem_checkedBy C.HX hbd)
  have hdist : C.distZ ≤ (symmDiff S₁ S₂).card := by
    have hle := direct_css_upper_Z C hker hrow
    rwa [hammingWeight_indicator] at hle
  exact ⟨hdist, card_symmDiff_le_of_cycle8 hS₁ hS₂⟩

/-! ### Representative Figure 1 ETS patterns -/

private def cycle8 {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : Fin m ⊕ Fin n)
    (h₀ : (tannerGraph H).Adj u₀ u₁) (h₁ : (tannerGraph H).Adj u₁ u₂)
    (h₂ : (tannerGraph H).Adj u₂ u₃) (h₃ : (tannerGraph H).Adj u₃ u₄)
    (h₄ : (tannerGraph H).Adj u₄ u₅) (h₅ : (tannerGraph H).Adj u₅ u₆)
    (h₆ : (tannerGraph H).Adj u₆ u₇) (h₇ : (tannerGraph H).Adj u₇ u₀) :
    (tannerGraph H).Walk u₀ u₀ :=
  SimpleGraph.Walk.cons' u₀ u₁ u₀ h₀
    (SimpleGraph.Walk.cons' u₁ u₂ u₀ h₁
      (SimpleGraph.Walk.cons' u₂ u₃ u₀ h₂
        (SimpleGraph.Walk.cons' u₃ u₄ u₀ h₃
          (SimpleGraph.Walk.cons' u₄ u₅ u₀ h₄
            (SimpleGraph.Walk.cons' u₅ u₆ u₀ h₅
              (SimpleGraph.Walk.cons' u₆ u₇ u₀ h₆
                (SimpleGraph.Walk.cons' u₇ u₀ u₀ h₇ SimpleGraph.Walk.nil)))))))

private def path6 {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (u₀ u₁ u₂ u₃ u₄ u₅ u₆ : Fin m ⊕ Fin n)
    (h₀ : (tannerGraph H).Adj u₀ u₁) (h₁ : (tannerGraph H).Adj u₁ u₂)
    (h₂ : (tannerGraph H).Adj u₂ u₃) (h₃ : (tannerGraph H).Adj u₃ u₄)
    (h₄ : (tannerGraph H).Adj u₄ u₅) (h₅ : (tannerGraph H).Adj u₅ u₆) :
    (tannerGraph H).Walk u₀ u₆ :=
  SimpleGraph.Walk.cons' u₀ u₁ u₆ h₀
    (SimpleGraph.Walk.cons' u₁ u₂ u₆ h₁
      (SimpleGraph.Walk.cons' u₂ u₃ u₆ h₂
        (SimpleGraph.Walk.cons' u₃ u₄ u₆ h₃
          (SimpleGraph.Walk.cons' u₄ u₅ u₆ h₄
            (SimpleGraph.Walk.cons' u₅ u₆ u₆ h₅ SimpleGraph.Walk.nil)))))

private lemma isCycle_cycle8 {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : Fin m ⊕ Fin n)
    (h₀ : (tannerGraph H).Adj u₀ u₁) (h₁ : (tannerGraph H).Adj u₁ u₂)
    (h₂ : (tannerGraph H).Adj u₂ u₃) (h₃ : (tannerGraph H).Adj u₃ u₄)
    (h₄ : (tannerGraph H).Adj u₄ u₅) (h₅ : (tannerGraph H).Adj u₅ u₆)
    (h₆ : (tannerGraph H).Adj u₆ u₇) (h₇ : (tannerGraph H).Adj u₇ u₀)
    (hnodup : [u₀, u₁, u₂, u₃, u₄, u₅, u₆, u₇].Nodup) :
    (cycle8 H u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).IsCycle ∧
    (cycle8 H u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇).length = 8 := by
  refine ⟨?_, rfl⟩
  let q := SimpleGraph.Walk.cons' u₁ u₂ u₀ h₁
    (SimpleGraph.Walk.cons' u₂ u₃ u₀ h₂
      (SimpleGraph.Walk.cons' u₃ u₄ u₀ h₃
        (SimpleGraph.Walk.cons' u₄ u₅ u₀ h₄
          (SimpleGraph.Walk.cons' u₅ u₆ u₀ h₅
            (SimpleGraph.Walk.cons' u₆ u₇ u₀ h₆
              (SimpleGraph.Walk.cons' u₇ u₀ u₀ h₇ SimpleGraph.Walk.nil))))))
  change (SimpleGraph.Walk.cons h₀ q).IsCycle
  rw [SimpleGraph.Walk.cons_isCycle_iff q h₀, SimpleGraph.Walk.isPath_def]
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
    not_or, not_false_eq_true, and_true] at hnodup
  rcases hnodup with ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩, ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
  refine ⟨?_, ?_⟩
  · simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.nodup_nil, List.mem_cons, not_or, List.not_mem_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨h12, h13, h14, h15, h16, h17, Ne.symm h01⟩,
      ⟨h23, h24, h25, h26, h27, Ne.symm h02⟩, ⟨h34, h35, h36, h37, Ne.symm h03⟩,
      ⟨h45, h46, h47, Ne.symm h04⟩, ⟨h56, h57, Ne.symm h05⟩, ⟨h67, Ne.symm h06⟩, Ne.symm h07⟩
  · simp only [q, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, not_or, not_and]
    refine ⟨⟨fun h _ ↦ h01 h, fun h _ ↦ h02 h⟩,
      ⟨fun h _ ↦ h02 h, fun h _ ↦ h03 h⟩,
      ⟨fun h _ ↦ h03 h, fun h _ ↦ h04 h⟩,
      ⟨fun h _ ↦ h04 h, fun h _ ↦ h05 h⟩,
      ⟨fun h _ ↦ h05 h, fun h _ ↦ h06 h⟩,
      ⟨fun h _ ↦ h06 h, fun h _ ↦ h07 h⟩,
      ⟨fun h _ ↦ h07 h, fun _ h ↦ h17 h⟩⟩

private lemma mem_tannerSubgraphVertices_of_walk {m n : ℕ}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {S : Finset (Fin n)}
    {a b : Fin m ⊕ Fin n} (p : (tannerGraph H).Walk a b) (hp : ¬ p.Nil)
    (hsub : ∀ v : Fin n, Sum.inr v ∈ p.support → v ∈ S)
    {u : Fin m ⊕ Fin n} (hu : u ∈ p.support) :
    u ∈ tannerSubgraphVertices H S := by
  cases u with
  | inr v => exact (mem_tannerSubgraphVertices_inr H S v).mpr (hsub v hu)
  | inl c =>
    rw [mem_tannerSubgraphVertices_inl, mem_activeChecks_iff]
    obtain ⟨y, hy, hadj⟩ := SimpleGraph.adj_of_mem_walk_support p hp hu
    cases y with
    | inl c' => exact (not_tannerGraph_adj_inl_inl H c c' hadj).elim
    | inr v => exact ⟨v, hsub v hy, (tannerGraph_adj_inl_inr H c v).mp hadj⟩

private lemma connected_tannerSubgraph_of_walkChain {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n))
    (k : ℕ) (a b : Fin (k + 1) → Fin m ⊕ Fin n)
    (p : ∀ t : Fin (k + 1), (tannerGraph H).Walk (a t) (b t))
    (hne : ∀ t, ¬ (p t).Nil)
    (hoverlap : ∀ (t : ℕ) (ht : t + 1 ≤ k),
      ∃ u, u ∈ (p ⟨t + 1, Nat.lt_succ_of_le ht⟩).support ∧
        ∃ j : Fin (k + 1), j.val ≤ t ∧ u ∈ (p j).support)
    (hvar : ∀ v ∈ S, ∃ t : Fin (k + 1), Sum.inr v ∈ (p t).support)
    (hsub : ∀ t : Fin (k + 1), ∀ v : Fin n, Sum.inr v ∈ (p t).support → v ∈ S) :
    ((tannerGraph H).induce (tannerSubgraphVertices H S)).Connected := by
  let V₀ := tannerSubgraphVertices H S
  let G₀ := (tannerGraph H).induce V₀
  have hp_sub : ∀ (t : Fin (k + 1)) {u}, u ∈ (p t).support → u ∈ V₀ :=
    fun t {_} hu ↦ mem_tannerSubgraphVertices_of_walk (p t) (hne t) (hsub t) hu
  have hwalk_reach : ∀ (t : Fin (k + 1)) {x y},
      (hx : x ∈ (p t).support) → (hy : y ∈ (p t).support) →
      G₀.Reachable ⟨x, hp_sub t hx⟩ ⟨y, hp_sub t hy⟩ := by
    intro t x y hx hy
    have hmem : ∀ z ∈ (p t).support, z ∈ V₀ := fun z hz ↦ hp_sub t hz
    exact ((p t).induce V₀ hmem).reachable_of_mem_support
      (by simpa using hx) (by simpa using hy)
  let root : V₀ := ⟨a 0, hp_sub 0 (SimpleGraph.Walk.start_mem_support (p 0))⟩
  have hchain_reach : ∀ (t : ℕ) (ht : t < k + 1) {u : Fin m ⊕ Fin n}
      (hu : u ∈ (p ⟨t, ht⟩).support), G₀.Reachable root ⟨u, hp_sub ⟨t, ht⟩ hu⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht u hu
      cases t with
      | zero =>
        exact hwalk_reach ⟨0, ht⟩ (SimpleGraph.Walk.start_mem_support (p ⟨0, ht⟩)) hu
      | succ t' =>
        have htk : t' + 1 ≤ k := Nat.lt_succ_iff.mp ht
        obtain ⟨w, hw_next, j, hjle, hw_prev⟩ := hoverlap t' htk
        have hr1 : G₀.Reachable root ⟨w, hp_sub j hw_prev⟩ :=
          ih j.val (Nat.lt_succ_of_le hjle) j.isLt hw_prev
        have hr2 : G₀.Reachable ⟨w, hp_sub ⟨t' + 1, ht⟩ hw_next⟩
            ⟨u, hp_sub ⟨t' + 1, ht⟩ hu⟩ :=
          hwalk_reach ⟨t' + 1, ht⟩ hw_next hu
        exact hr1.trans hr2
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, ?_⟩
  rintro ⟨x, hx⟩
  rcases x with c | v
  · rw [mem_tannerSubgraphVertices_inl, mem_activeChecks_iff] at hx
    obtain ⟨v, hvS, hcv⟩ := hx
    obtain ⟨t, hvt⟩ := hvar v hvS
    have hr : G₀.Reachable root ⟨Sum.inr v, hp_sub t hvt⟩ :=
      hchain_reach t.val t.isLt hvt
    have hadj : G₀.Adj ⟨Sum.inr v, hp_sub t hvt⟩ ⟨Sum.inl c, hx⟩ :=
      (tannerGraph_adj_inr_inl H v c).mpr hcv
    exact hr.trans hadj.reachable
  · rw [mem_tannerSubgraphVertices_inr] at hx
    obtain ⟨t, hvt⟩ := hvar v hx
    exact hchain_reach t.val t.isLt hvt

/-- Parity-check matrix (`10 × 6`) of the `(6, 2)` ETS in Figure 1 (two connected `8`-cycles). -/
@[expose] def fig1Matrix62 : Matrix (Fin 10) (Fin 6) (ZMod 2) :=
  Matrix.of fun c v ↦ match c.val, v.val with
    | 0, 1 | 0, 2 => 1
    | 1, 2 | 1, 3 => 1
    | 2, 0 | 2, 3 => 1
    | 3, 0 | 3, 1 => 1
    | 4, 2 | 4, 4 => 1
    | 5, 4 | 5, 5 => 1
    | 6, 3 | 6, 5 => 1
    | 7, 1 | 7, 5 => 1
    | 8, 0 => 1
    | 9, 4 => 1
    | _, _ => 0

/-- The full variable set of `fig1Matrix62` is a cycle-8-connected ETS of type `(6, 2)`. -/
theorem fig1_62_isCycle8ConnectedETS :
    IsCycle8ConnectedETS fig1Matrix62 6 2 Finset.univ := by
  let H := fig1Matrix62
  let v₀ : Fin 2 → Fin 10 ⊕ Fin 6 := fun t ↦ if t.val = 0 then Sum.inr 1 else Sum.inr 2
  let p0 : (tannerGraph H).Walk (Sum.inr 1) (Sum.inr 1) :=
    cycle8 H (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inl 1)
      (Sum.inr 3) (Sum.inl 2) (Sum.inr 0) (Sum.inl 3)
      rfl rfl rfl rfl rfl rfl rfl rfl
  let p1 : (tannerGraph H).Walk (Sum.inr 2) (Sum.inr 2) :=
    cycle8 H (Sum.inr 2) (Sum.inl 4) (Sum.inr 4) (Sum.inl 5)
      (Sum.inr 5) (Sum.inl 6) (Sum.inr 3) (Sum.inl 1)
      rfl rfl rfl rfl rfl rfl rfl rfl
  let p : ∀ t : Fin 2, (tannerGraph H).Walk (v₀ t) (v₀ t)
    | ⟨0, _⟩ => p0
    | ⟨1, _⟩ => p1
  have hcyc : ∀ t : Fin 2, (p t).IsCycle ∧ (p t).length = 8 := by
    intro t
    fin_cases t
    · exact isCycle_cycle8 H (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inl 1)
        (Sum.inr 3) (Sum.inl 2) (Sum.inr 0) (Sum.inl 3)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    · exact isCycle_cycle8 H (Sum.inr 2) (Sum.inl 4) (Sum.inr 4) (Sum.inl 5)
        (Sum.inr 5) (Sum.inl 6) (Sum.inr 3) (Sum.inl 1)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hoverlap : ∀ (t : ℕ) (ht : t + 1 ≤ 1),
      ∃ u, u ∈ (p ⟨t + 1, Nat.lt_succ_of_le ht⟩).support ∧
        ∃ j : Fin 2, j.val ≤ t ∧ u ∈ (p j).support := by
    intro t ht
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    exact ⟨Sum.inr 2, (by decide : Sum.inr 2 ∈ p1.support),
      ⟨0, Nat.zero_le 0, (by decide : Sum.inr 2 ∈ p0.support)⟩⟩
  have hSdef : (Finset.univ : Finset (Fin 6)) =
      Finset.univ.filter fun v ↦ ∃ t : Fin 2, Sum.inr v ∈ (p t).support := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  have hconn : ((tannerGraph H).induce (tannerSubgraphVertices H Finset.univ)).Connected :=
    connected_tannerSubgraph_of_walkChain H Finset.univ 1 v₀ v₀ p
      (fun t ↦ (hcyc t).1.not_nil) hoverlap
      (fun v _ ↦ by
        have hv : v ∈ Finset.univ.filter fun v ↦ ∃ t : Fin 2, Sum.inr v ∈ (p t).support :=
          hSdef ▸ Finset.mem_univ v
        exact (Finset.mem_filter.mp hv).2)
      (fun _ v _ ↦ Finset.mem_univ v)
  refine ⟨⟨rfl, by decide, ?_, hconn⟩, 1, v₀, p, hcyc, hoverlap, hSdef⟩
  intro c _
  fin_cases c <;> decide

/-- Parity-check matrix (`19 × 12`) of the `(12, 2)` ETS in Figure 1 (five connected
`8`-cycles). -/
@[expose] def fig1Matrix122 : Matrix (Fin 19) (Fin 12) (ZMod 2) :=
  Matrix.of fun c v ↦ match c.val, v.val with
    | 0, 0 | 0, 1 => 1
    | 1, 2 | 1, 3 => 1
    | 2, 4 | 2, 5 => 1
    | 3, 6 | 3, 7 => 1
    | 4, 8 | 4, 9 => 1
    | 5, 10 | 5, 11 => 1
    | 6, 0 | 6, 2 => 1
    | 7, 2 | 7, 4 => 1
    | 8, 4 | 8, 6 => 1
    | 9, 6 | 9, 8 => 1
    | 10, 8 | 10, 10 => 1
    | 11, 1 | 11, 3 => 1
    | 12, 3 | 12, 5 => 1
    | 13, 5 | 13, 7 => 1
    | 14, 7 | 14, 9 => 1
    | 15, 9 | 15, 11 => 1
    | 16, 0 | 16, 11 => 1
    | 17, 1 => 1
    | 18, 10 => 1
    | _, _ => 0

private def fig1Cycle122 (t : Fin 5) :
    (tannerGraph fig1Matrix122).Walk
      (Sum.inr ⟨2 * t.val, by omega⟩) (Sum.inr ⟨2 * t.val, by omega⟩) :=
  match t with
  | ⟨0, _⟩ =>
    cycle8 fig1Matrix122 (Sum.inr 0) (Sum.inl 6) (Sum.inr 2) (Sum.inl 1)
      (Sum.inr 3) (Sum.inl 11) (Sum.inr 1) (Sum.inl 0)
      rfl rfl rfl rfl rfl rfl rfl rfl
  | ⟨1, _⟩ =>
    cycle8 fig1Matrix122 (Sum.inr 2) (Sum.inl 7) (Sum.inr 4) (Sum.inl 2)
      (Sum.inr 5) (Sum.inl 12) (Sum.inr 3) (Sum.inl 1)
      rfl rfl rfl rfl rfl rfl rfl rfl
  | ⟨2, _⟩ =>
    cycle8 fig1Matrix122 (Sum.inr 4) (Sum.inl 8) (Sum.inr 6) (Sum.inl 3)
      (Sum.inr 7) (Sum.inl 13) (Sum.inr 5) (Sum.inl 2)
      rfl rfl rfl rfl rfl rfl rfl rfl
  | ⟨3, _⟩ =>
    cycle8 fig1Matrix122 (Sum.inr 6) (Sum.inl 9) (Sum.inr 8) (Sum.inl 4)
      (Sum.inr 9) (Sum.inl 14) (Sum.inr 7) (Sum.inl 3)
      rfl rfl rfl rfl rfl rfl rfl rfl
  | ⟨4, _⟩ =>
    cycle8 fig1Matrix122 (Sum.inr 8) (Sum.inl 10) (Sum.inr 10) (Sum.inl 5)
      (Sum.inr 11) (Sum.inl 15) (Sum.inr 9) (Sum.inl 4)
      rfl rfl rfl rfl rfl rfl rfl rfl

/-- The full variable set of `fig1Matrix122` is a cycle-8-connected ETS of type `(12, 2)`. -/
theorem fig1_122_isCycle8ConnectedETS :
    IsCycle8ConnectedETS fig1Matrix122 12 2 Finset.univ := by
  let H := fig1Matrix122
  let v₀ : Fin 5 → Fin 19 ⊕ Fin 12 := fun t ↦ Sum.inr ⟨2 * t.val, by omega⟩
  let p : ∀ t : Fin 5, (tannerGraph H).Walk (v₀ t) (v₀ t) := fig1Cycle122
  have hcyc : ∀ t : Fin 5, (p t).IsCycle ∧ (p t).length = 8 := by
    intro t
    fin_cases t
    · exact isCycle_cycle8 H (Sum.inr 0) (Sum.inl 6) (Sum.inr 2) (Sum.inl 1)
        (Sum.inr 3) (Sum.inl 11) (Sum.inr 1) (Sum.inl 0)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    · exact isCycle_cycle8 H (Sum.inr 2) (Sum.inl 7) (Sum.inr 4) (Sum.inl 2)
        (Sum.inr 5) (Sum.inl 12) (Sum.inr 3) (Sum.inl 1)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    · exact isCycle_cycle8 H (Sum.inr 4) (Sum.inl 8) (Sum.inr 6) (Sum.inl 3)
        (Sum.inr 7) (Sum.inl 13) (Sum.inr 5) (Sum.inl 2)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    · exact isCycle_cycle8 H (Sum.inr 6) (Sum.inl 9) (Sum.inr 8) (Sum.inl 4)
        (Sum.inr 9) (Sum.inl 14) (Sum.inr 7) (Sum.inl 3)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    · exact isCycle_cycle8 H (Sum.inr 8) (Sum.inl 10) (Sum.inr 10) (Sum.inl 5)
        (Sum.inr 11) (Sum.inl 15) (Sum.inr 9) (Sum.inl 4)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hoverlap : ∀ (t : ℕ) (ht : t + 1 ≤ 4),
      ∃ u, u ∈ (p ⟨t + 1, Nat.lt_succ_of_le ht⟩).support ∧
        ∃ j : Fin 5, j.val ≤ t ∧ u ∈ (p j).support := by
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht3 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht3 with ht2 | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht2 with ht1 | rfl
        · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht1
          exact ⟨Sum.inr 2, (by decide : Sum.inr 2 ∈ (fig1Cycle122 1).support),
            ⟨0, Nat.zero_le 0, (by decide : Sum.inr 2 ∈ (fig1Cycle122 0).support)⟩⟩
        · exact ⟨Sum.inr 4, (by decide : Sum.inr 4 ∈ (fig1Cycle122 2).support),
            ⟨1, le_rfl, (by decide : Sum.inr 4 ∈ (fig1Cycle122 1).support)⟩⟩
      · exact ⟨Sum.inr 6, (by decide : Sum.inr 6 ∈ (fig1Cycle122 3).support),
          ⟨2, le_rfl, (by decide : Sum.inr 6 ∈ (fig1Cycle122 2).support)⟩⟩
    · exact ⟨Sum.inr 8, (by decide : Sum.inr 8 ∈ (fig1Cycle122 4).support),
        ⟨3, le_rfl, (by decide : Sum.inr 8 ∈ (fig1Cycle122 3).support)⟩⟩
  have hSdef : (Finset.univ : Finset (Fin 12)) =
      Finset.univ.filter fun v ↦ ∃ t : Fin 5, Sum.inr v ∈ (p t).support := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨4, by decide⟩
  have hconn : ((tannerGraph H).induce (tannerSubgraphVertices H Finset.univ)).Connected :=
    connected_tannerSubgraph_of_walkChain H Finset.univ 4 v₀ v₀ p
      (fun t ↦ (hcyc t).1.not_nil) hoverlap
      (fun v _ ↦ by
        have hv : v ∈ Finset.univ.filter fun v ↦ ∃ t : Fin 5, Sum.inr v ∈ (p t).support :=
          hSdef ▸ Finset.mem_univ v
        exact (Finset.mem_filter.mp hv).2)
      (fun _ v _ ↦ Finset.mem_univ v)
  refine ⟨⟨rfl, by decide, ?_, hconn⟩, 4, v₀, p, hcyc, hoverlap, hSdef⟩
  intro c _
  fin_cases c <;> decide

/-- Parity-check matrix (`13 × 8`) of the `(8, 2)` ETS in Figure 1 (path-4 attachment on a
`(6, 2)` core). -/
@[expose] def fig1Matrix82 : Matrix (Fin 13) (Fin 8) (ZMod 2) :=
  Matrix.of fun c v ↦ match c.val, v.val with
    | 0, 1 | 0, 2 => 1
    | 1, 2 | 1, 3 => 1
    | 2, 0 | 2, 3 => 1
    | 3, 0 | 3, 1 => 1
    | 4, 2 | 4, 4 => 1
    | 5, 4 | 5, 5 => 1
    | 6, 3 | 6, 5 => 1
    | 7, 1 | 7, 5 => 1
    | 8, 0 | 8, 7 => 1
    | 9, 4 | 9, 6 => 1
    | 10, 6 | 10, 7 => 1
    | 11, 7 => 1
    | 12, 6 => 1
    | _, _ => 0

/-- The full variable set of `fig1Matrix82` is an ETS of type `(8, 2)`. -/
theorem fig1_82_isETS : IsETS fig1Matrix82 8 2 Finset.univ := by
  let H := fig1Matrix82
  let a : Fin 3 → Fin 13 ⊕ Fin 8
    | ⟨0, _⟩ => Sum.inr 1
    | ⟨1, _⟩ => Sum.inr 2
    | ⟨2, _⟩ => Sum.inr 0
  let b : Fin 3 → Fin 13 ⊕ Fin 8
    | ⟨0, _⟩ => Sum.inr 1
    | ⟨1, _⟩ => Sum.inr 2
    | ⟨2, _⟩ => Sum.inr 4
  let p0 : (tannerGraph H).Walk (Sum.inr 1) (Sum.inr 1) :=
    cycle8 H (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) (Sum.inl 1)
      (Sum.inr 3) (Sum.inl 2) (Sum.inr 0) (Sum.inl 3)
      rfl rfl rfl rfl rfl rfl rfl rfl
  let p1 : (tannerGraph H).Walk (Sum.inr 2) (Sum.inr 2) :=
    cycle8 H (Sum.inr 2) (Sum.inl 4) (Sum.inr 4) (Sum.inl 5)
      (Sum.inr 5) (Sum.inl 6) (Sum.inr 3) (Sum.inl 1)
      rfl rfl rfl rfl rfl rfl rfl rfl
  let p2 : (tannerGraph H).Walk (Sum.inr 0) (Sum.inr 4) :=
    path6 H (Sum.inr 0) (Sum.inl 8) (Sum.inr 7) (Sum.inl 10)
      (Sum.inr 6) (Sum.inl 9) (Sum.inr 4)
      rfl rfl rfl rfl rfl rfl
  let p : ∀ t : Fin 3, (tannerGraph H).Walk (a t) (b t)
    | ⟨0, _⟩ => p0
    | ⟨1, _⟩ => p1
    | ⟨2, _⟩ => p2
  have hne : ∀ t : Fin 3, ¬ (p t).Nil := by
    intro t
    fin_cases t <;> exact SimpleGraph.Walk.not_nil_cons
  have hoverlap : ∀ (t : ℕ) (ht : t + 1 ≤ 2),
      ∃ u, u ∈ (p ⟨t + 1, Nat.lt_succ_of_le ht⟩).support ∧
        ∃ j : Fin 3, j.val ≤ t ∧ u ∈ (p j).support := by
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht1 | rfl
    · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht1
      exact ⟨Sum.inr 2, (by decide : Sum.inr 2 ∈ p1.support),
        ⟨0, Nat.zero_le 0, (by decide : Sum.inr 2 ∈ p0.support)⟩⟩
    · exact ⟨Sum.inr 0, (by decide : Sum.inr 0 ∈ p2.support),
        ⟨0, Nat.zero_le 1, (by decide : Sum.inr 0 ∈ p0.support)⟩⟩
  have hvar : ∀ v ∈ (Finset.univ : Finset (Fin 8)),
      ∃ t : Fin 3, Sum.inr v ∈ (p t).support := by
    intro v _
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  have hconn : ((tannerGraph H).induce (tannerSubgraphVertices H Finset.univ)).Connected :=
    connected_tannerSubgraph_of_walkChain H Finset.univ 2 a b p
      hne hoverlap hvar (fun _ v _ ↦ Finset.mem_univ v)
  refine ⟨rfl, by decide, ?_, hconn⟩
  intro c _
  fin_cases c <;> decide

/-- The `(8, 2)` ETS `fig1Matrix82` of Figure 1(c) is not cycle-`8`-connected: variable nodes `6`
and `7` (TikZ `v7` and `v8`) lie on a path-`4` attachment and belong to no simple `8`-cycle in
`tannerGraph fig1Matrix82`. -/
theorem fig1_82_not_cycle8ConnectedETS :
    ¬ IsCycle8ConnectedETS fig1Matrix82 8 2 Finset.univ := by
  rintro ⟨_, k, v₀, p, hcyc, _, hSdef⟩
  have hv6 : (6 : Fin 8) ∈ Finset.univ.filter fun v ↦ ∃ t, Sum.inr v ∈ (p t).support :=
    hSdef ▸ Finset.mem_univ (6 : Fin 8)
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hv6).2
  let H := fig1Matrix82
  have haux : ∀ w : (tannerGraph H).Walk (.inr 6) (.inr 6),
      w.IsCycle → w.length = 8 → False := by
    intro w hwc hwl
    rcases w with _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h34,
        _ | ⟨h45, _ | ⟨h56, _ | ⟨h67, _ | ⟨h70, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [SimpleGraph.Walk.length_cons] at hwl
    have hinl : ∀ {c x}, (tannerGraph H).Adj (.inl c) x → ∃ v, x = .inr v ∧ H c v = 1 :=
      fun {_ x} h ↦ match x with | .inl _ => h.elim | .inr v => ⟨v, rfl, h⟩
    have hinr : ∀ {v x}, (tannerGraph H).Adj (.inr v) x → ∃ c, x = .inl c ∧ H c v = 1 :=
      fun {_ x} h ↦ match x with | .inl c => ⟨c, rfl, h⟩ | .inr _ => h.elim
    obtain ⟨c0, rfl, e01⟩ := hinr h01
    obtain ⟨v1, rfl, e12⟩ := hinl h12
    obtain ⟨c1, rfl, e23⟩ := hinr h23
    obtain ⟨v2, rfl, e34⟩ := hinl h34
    obtain ⟨c2, rfl, e45⟩ := hinr h45
    obtain ⟨v3, rfl, e56⟩ := hinl h56
    obtain ⟨c3, rfl, e67⟩ := hinr h67
    have hp := ((SimpleGraph.Walk.cons_isCycle_iff _ h01).mp hwc).1
    simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.nodup_cons, List.nodup_nil, List.mem_cons,
      List.not_mem_nil, not_or, not_false_eq_true, and_true] at hp
    have hc03 : c0 ≠ c3 := fun h ↦ by simp [h] at hp
    have hv16 : v1 ≠ 6 := fun h ↦ by simp [h] at hp
    have hv36 : v3 ≠ 6 := fun h ↦ by simp [h] at hp
    have hv12 : v1 ≠ v2 := fun h ↦ by simp [h] at hp
    have hv23 : v2 ≠ v3 := fun h ↦ by simp [h] at hp
    have hc01 : c0 ≠ c1 := fun h ↦ by simp [h] at hp
    have hc23 : c2 ≠ c3 := fun h ↦ by simp [h] at hp
    have hn6 : ∀ c : Fin 13, H c 6 = 1 → c = 9 ∨ c = 10 ∨ c = 12 := by decide
    have hn12 : ∀ v : Fin 8, H 12 v = 1 → v = 6 := by decide
    have hn9 : ∀ v : Fin 8, H 9 v = 1 → v = 4 ∨ v = 6 := by decide
    have hn10 : ∀ v : Fin 8, H 10 v = 1 → v = 6 ∨ v = 7 := by decide
    have hn7 : ∀ c : Fin 13, H c 7 = 1 → c = 8 ∨ c = 10 ∨ c = 11 := by decide
    have hn11 : ∀ v : Fin 8, H 11 v = 1 → v = 7 := by decide
    have hn8 : ∀ v : Fin 8, H 8 v = 1 → v = 0 ∨ v = 7 := by decide
    have hn40 : ∀ c : Fin 13, ¬ (H c 4 = 1 ∧ H c 0 = 1) := by decide
    have hc0_910 : c0 = 9 ∨ c0 = 10 := by
      rcases hn6 c0 e01 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (hn12 v1 e12) hv16
    have hc3_910 : c3 = 9 ∨ c3 = 10 := by
      rcases hn6 c3 h70 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (hn12 v3 e67) hv36
    rcases hc0_910 with rfl | rfl <;> rcases hc3_910 with rfl | rfl
    · exact hc03 rfl
    · have hv1 : v1 = 4 := (hn9 v1 e12).resolve_right hv16
      have hv3 : v3 = 7 := (hn10 v3 e67).resolve_left hv36
      subst hv1 hv3
      have hc2 : c2 = 8 := by
        rcases hn7 c2 e56 with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hc23
        · exact absurd (hn11 v2 e45) hv23
      subst hc2
      have hv2 : v2 = 0 := (hn8 v2 e45).resolve_right hv23
      subst hv2
      exact hn40 c1 ⟨e23, e34⟩
    · have hv1 : v1 = 7 := (hn10 v1 e12).resolve_left hv16
      have hv3 : v3 = 4 := (hn9 v3 e67).resolve_right hv36
      subst hv1 hv3
      have hc1 : c1 = 8 := by
        rcases hn7 c1 e23 with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hc01.symm
        · exact absurd (hn11 v2 e34).symm hv12
      subst hc1
      have hv2 : v2 = 0 := (hn8 v2 e34).resolve_right hv12.symm
      subst hv2
      exact hn40 c2 ⟨e56, e45⟩
    · exact hc03 rfl
  exact haux ((p t).rotate (Sum.inr 6) ht) ((hcyc t).1.rotate ht)
    (by rw [SimpleGraph.Walk.length_rotate, (hcyc t).2])

/-! ### Decoder-failure residual upper bounds (Section 6.3) -/

/-- Symplectic (Pauli) weight of a CSS Pauli error pair `(e_X, e_Z)`, counting qubits on which
at least one of `e_X` or `e_Z` is nonzero. -/
def pauliWeight {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun i ↦ e.1 i ≠ 0 ∨ e.2 i ≠ 0).card

/-- Defining equation for `pauliWeight`. -/
theorem pauliWeight_def {n : ℕ} (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    pauliWeight e = (Finset.univ.filter fun i ↦ e.1 i ≠ 0 ∨ e.2 i ≠ 0).card := by
  unfold pauliWeight
  rfl

/-- For a pure `X`-type Pauli pair `(x, z)` (`z = 0`), the Pauli weight equals the Hamming weight
of `x`. -/
theorem pauliWeight_pureX {n : ℕ} {x z : Fin n → ZMod 2} (hz : z = 0) :
    pauliWeight (x, z) = hammingWeight x := by
  rw [pauliWeight_def, hammingWeight_def]
  congr 1
  ext i
  simp [hz]

/-- For a pure `Z`-type Pauli pair `(x, z)` (`x = 0`), the Pauli weight equals the Hamming weight
of `z`. -/
theorem pauliWeight_pureZ {n : ℕ} {x z : Fin n → ZMod 2} (hx : x = 0) :
    pauliWeight (x, z) = hammingWeight z := by
  rw [pauliWeight_def, hammingWeight_def]
  congr 1
  ext i
  simp [hx]

/-- Decoder-failure upper bound on the `X` side: if true error `e` and estimated error `eHat`
have the same observed CSS syndrome and the residual `\Delta = e + \hat{e}` is pure `X`-type
and outside `\mathrm{Row}(H_X)`, then `d_X ≤ \mathrm{wt}(\Delta)`. -/
theorem decoder_failure_upper_X {rX rXLat rZ rZLat n : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n)
    (e eHat : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hsyn : (C.HZ *ᵥ e.1, C.HX *ᵥ e.2) = (C.HZ *ᵥ eHat.1, C.HX *ᵥ eHat.2))
    (hpure : (e + eHat).2 = 0)
    (hrow : (e + eHat).1 ∉ C.HX.generatedBy) :
    C.distX ≤ pauliWeight (e + eHat) := by
  have hkerZ : C.HZ *ᵥ (e + eHat).1 = 0 := by
    have h1 : C.HZ *ᵥ e.1 = C.HZ *ᵥ eHat.1 := congrArg Prod.fst hsyn
    rw [Prod.fst_add, Matrix.mulVec_add, h1]
    ext i
    change (C.HZ *ᵥ eHat.1) i + (C.HZ *ᵥ eHat.1) i = 0
    rcases zmod2_eq_zero_or_one ((C.HZ *ᵥ eHat.1) i) with h0 | h1'
    · rw [h0, zero_add]
    · rw [h1']
      decide
  have hwt : pauliWeight (e + eHat) = hammingWeight (e + eHat).1 := by
    have hpair : e + eHat = ((e + eHat).1, (e + eHat).2) := rfl
    rw [hpair, pauliWeight_pureX hpure]
  rw [hwt]
  exact direct_css_upper_X C hkerZ hrow

/-- Decoder-failure upper bound on the `Z` side: if true error `e` and estimated error `eHat`
have the same observed CSS syndrome and the residual `\Delta = e + \hat{e}` is pure `Z`-type
and outside `\mathrm{Row}(H_Z)`, then `d_Z ≤ \mathrm{wt}(\Delta)`. -/
theorem decoder_failure_upper_Z {rX rXLat rZ rZLat n : ℕ}
    (C : CSSDecomposition rX rXLat rZ rZLat n)
    (e eHat : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (hsyn : (C.HZ *ᵥ e.1, C.HX *ᵥ e.2) = (C.HZ *ᵥ eHat.1, C.HX *ᵥ eHat.2))
    (hpure : (e + eHat).1 = 0)
    (hrow : (e + eHat).2 ∉ C.HZ.generatedBy) :
    C.distZ ≤ pauliWeight (e + eHat) := by
  have hkerX : C.HX *ᵥ (e + eHat).2 = 0 := by
    have h2 : C.HX *ᵥ e.2 = C.HX *ᵥ eHat.2 := congrArg Prod.snd hsyn
    rw [Prod.snd_add, Matrix.mulVec_add, h2]
    ext i
    change (C.HX *ᵥ eHat.2) i + (C.HX *ᵥ eHat.2) i = 0
    rcases zmod2_eq_zero_or_one ((C.HX *ᵥ eHat.2) i) with h0 | h1'
    · rw [h0, zero_add]
    · rw [h1']
      decide
  have hwt : pauliWeight (e + eHat) = hammingWeight (e + eHat).2 := by
    have hpair : e + eHat = ((e + eHat).1, (e + eHat).2) := rfl
    rw [hpair, pauliWeight_pureZ hpure]
  rw [hwt]
  exact direct_css_upper_Z C hkerX hrow

end Papers.arxiv_2604_15307

end
