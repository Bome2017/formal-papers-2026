module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12569.DoubleHexagonStrip
public import Papers.arxiv_2609_12569.PeriodicTilings

/-!
# Period-3 Bijection Between Endpoint-Periodic Tilings and Double-Hexagon Strips
(`arXiv:2609.12569`)

Shifted enumeration bridge $H_n = A_n^{(3)} = |\mathcal{T}_n^{(3)}|$ and the explicit constructive
bijection $\Phi_n : \mathcal{T}_n^{(3)} \to \mathcal{H}_n$ between period-$3$ endpoint-periodic
RM-tilings of a $1 \times n$ board and single/double-hexagon tilings of an $n$-cell double-hexagon
strip, corresponding to Corollary `\ref{thm:hexagon-RM}` and Theorem `\ref{thm:period3-bijection}`
of `main.tex` (`arXiv:2609.12569`, Section 7).

Under $\Phi_n$, each RM tile of length $j \in \{1, 2, 3, 4\}$ with $1$-based right endpoint $s$
is replaced by the hexagonal configuration in cells $\{s - j, \ldots, s - 1\}$ ($0$-based):
* $j = 1$: single hexagon $[s]$ (no double-hexagon edges);
* $j = 2$: double hexagon $[s - 1, s]$ (`{s(s - 2, s - 1)}`);
* $j = 3$ (when $s \not\equiv 2 \pmod 3$): $[s - 1] \cup [s - 2, s]$ (`{s(s - 3, s - 1)}`);
* $j = 4$ (when $s \equiv 1 \pmod 3$): $[s - 3, s - 1] \cup [s - 2, s]$
  (`{s(s - 4, s - 2), s(s - 3, s - 1)}`).

## Main declarations

* `RotatingMemoryFib.doubleHexagonCount_eq_shiftedRMFib`,
  `RotatingMemoryFib.card_rmTiling_three_eq_doubleHexagonCount`: shifted enumeration bridge
  $H_n = A_n^{(3)} = |\mathcal{T}_n^{(3)}|$.
* `RotatingMemoryFib.rmTileHexEdges`, `RotatingMemoryFib.rmTileHexEdges_def`,
  `RotatingMemoryFib.rmTileHexEdges_zero`, `RotatingMemoryFib.rmTileHexEdges_one`,
  `RotatingMemoryFib.rmTileHexEdges_two`, `RotatingMemoryFib.rmTileHexEdges_three`,
  `RotatingMemoryFib.rmTileHexEdges_four`, `RotatingMemoryFib.rmTileHexEdges_of_five_le`:
  explicit tilewise double-hexagon replacement table in $0$-based cell indices.
* `RotatingMemoryFib.doubleHexagonTerminalEdges`,
  `RotatingMemoryFib.doubleHexagonTerminalEdges_def`,
  `RotatingMemoryFib.doubleHexagonTerminalEdges_image_val`,
  `RotatingMemoryFib.doubleHexagonPrefix`, `RotatingMemoryFib.doubleHexagonPrefix_def`,
  `RotatingMemoryFib.mem_doubleHexagonPrefix_val`,
  `RotatingMemoryFib.doubleHexagonAppendTerminal`,
  `RotatingMemoryFib.doubleHexagonAppendTerminal_def`,
  `RotatingMemoryFib.doubleHexagonAppendTerminal_val`,
  `RotatingMemoryFib.doubleHexagonLastLen`, `RotatingMemoryFib.doubleHexagonLastLen_def`,
  `RotatingMemoryFib.doubleHexagonLastLen_appendTerminal`,
  `RotatingMemoryFib.doubleHexagonAppendTerminal_prefix`,
  `RotatingMemoryFib.doubleHexagonTilingStepEquiv`,
  `RotatingMemoryFib.doubleHexagonTilingStepEquiv_def`,
  `RotatingMemoryFib.doubleHexagonTilingStepEquiv_apply_fst_val`,
  `RotatingMemoryFib.doubleHexagonTilingStepEquiv_apply_snd`,
  `RotatingMemoryFib.doubleHexagonTilingStepEquiv_symm_apply`: terminal configuration analysis
  and step decomposition equivalence for `DoubleHexagonTiling n`.
* `RotatingMemoryFib.period3TilingToDoubleHexagon`,
  `RotatingMemoryFib.period3TilingToDoubleHexagon_zero`,
  `RotatingMemoryFib.period3TilingToDoubleHexagon_succ`,
  `RotatingMemoryFib.doubleHexagonToPeriod3Tiling`,
  `RotatingMemoryFib.doubleHexagonToPeriod3Tiling_zero`,
  `RotatingMemoryFib.doubleHexagonToPeriod3Tiling_succ`,
  `RotatingMemoryFib.period3TilingToDoubleHexagon_left_inv`,
  `RotatingMemoryFib.period3TilingToDoubleHexagon_right_inv`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_def`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_apply`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_symm_apply`: constructive bijection
  $\Phi_n : \mathcal{T}_n^{(3)} \simeq \mathcal{H}_n$.
* `RotatingMemoryFib.period3TilingEquivDoubleHexagon_map_val`: full tilewise table correspondence
  identifying the image of `(period3TilingEquivDoubleHexagon n t).1` under `Fin.val` with the
  biUnion of `rmTileHexEdges` over the blocks of `t`.
* `RotatingMemoryFib.singleRMTiling`, `RotatingMemoryFib.singleRMTiling_def`,
  `RotatingMemoryFib.singleRMTiling_toCompositionAsSet`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_witness_one`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_witness_two`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_witness_three`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_witness_four`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_witness_one_three`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_witness_three_one`: concrete small-$n$
  witnesses for $n = 1, 2, 3, 4$, checking length-$3$ and length-$4$ tiles explicitly.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Section 7):
* Corollary `\label{thm:hexagon-RM}`: `RotatingMemoryFib.doubleHexagonCount_eq_shiftedRMFib`,
  `RotatingMemoryFib.card_rmTiling_three_eq_doubleHexagonCount`.
* Theorem `\label{thm:period3-bijection}`: `RotatingMemoryFib.rmTileHexEdges`,
  `RotatingMemoryFib.doubleHexagonTilingStepEquiv`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon`,
  `RotatingMemoryFib.period3TilingEquivDoubleHexagon_map_val`, and the small-$n$ witnesses.

-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

/-! ### Shifted Count Bridge -/

section ShiftedBridge

/-- The number `H_n` of double-hexagon strip tilings of length `n` equals the shifted period-`3`
rotating-memory Fibonacci number `shiftedRMFib 3 n`. -/
theorem doubleHexagonCount_eq_shiftedRMFib (n : ℕ) :
    doubleHexagonCount n = shiftedRMFib 3 n := by
  rw [doubleHexagonCount_eq_rotatingMemoryFib, shiftedRMFib_eq]

/-- The cardinality of period-`3` RM-tilings of length `n` equals the double-hexagon strip tiling
count `doubleHexagonCount n`. -/
theorem card_rmTiling_three_eq_doubleHexagonCount (n : ℕ) :
    Fintype.card (RMTiling 3 n) = doubleHexagonCount n := by
  rw [card_rmTiling, doubleHexagonCount_eq_shiftedRMFib]

end ShiftedBridge

/-! ### Explicit Tilewise Replacement Table -/

section TileReplacementTable

/-- Double-hexagon edges (in `0`-based cell indices) assigned to an RM tile of length `j` ending
at `1`-based board position `s`. -/
def rmTileHexEdges (s j : ℕ) : Finset (Sym2 ℕ) :=
  match j with
  | 1 => ∅
  | 2 => {s(s - 2, s - 1)}
  | 3 => {s(s - 3, s - 1)}
  | 4 => {s(s - 4, s - 2), s(s - 3, s - 1)}
  | _ => ∅

/-- Definitional formula for `rmTileHexEdges`. -/
theorem rmTileHexEdges_def (s j : ℕ) :
    rmTileHexEdges s j =
      match j with
      | 1 => ∅
      | 2 => {s(s - 2, s - 1)}
      | 3 => {s(s - 3, s - 1)}
      | 4 => {s(s - 4, s - 2), s(s - 3, s - 1)}
      | _ => ∅ := rfl

/-- Tile replacement at length `0` is empty. -/
@[simp, grind =]
theorem rmTileHexEdges_zero (s : ℕ) : rmTileHexEdges s 0 = ∅ := rfl

/-- Tile replacement at length `1` (`[s]`) produces no double-hexagon edges. -/
@[simp, grind =]
theorem rmTileHexEdges_one (s : ℕ) : rmTileHexEdges s 1 = ∅ := rfl

/-- Tile replacement at length `2` (`[s - 1, s]`) produces `{s(s - 2, s - 1)}`. -/
@[simp, grind =]
theorem rmTileHexEdges_two (s : ℕ) : rmTileHexEdges s 2 = {s(s - 2, s - 1)} := rfl

/-- Tile replacement at length `3` (`[s - 1] ∪ [s - 2, s]`) produces `{s(s - 3, s - 1)}`. -/
@[simp, grind =]
theorem rmTileHexEdges_three (s : ℕ) : rmTileHexEdges s 3 = {s(s - 3, s - 1)} := rfl

/-- Tile replacement at length `4` (`[s - 3, s - 1] ∪ [s - 2, s]`) produces
`{s(s - 4, s - 2), s(s - 3, s - 1)}`. -/
@[simp, grind =]
theorem rmTileHexEdges_four (s : ℕ) :
    rmTileHexEdges s 4 = {s(s - 4, s - 2), s(s - 3, s - 1)} := rfl

/-- Tile replacement at any length `j ≥ 5` is empty. -/
theorem rmTileHexEdges_of_five_le (s : ℕ) {j : ℕ} (hj : 5 ≤ j) : rmTileHexEdges s j = ∅ := by
  rcases j with _ | _ | _ | _ | _ | k <;> first | omega | rfl

end TileReplacementTable

/-! ### Terminal Strip Decomposition for Double-Hexagon Tilings -/

section HexagonStepDecomposition

/-- Terminal double-hexagon edges on `Fin n` corresponding to an RM tile of length `j` ending at
the rightmost cell `n` (`1`-based). -/
def doubleHexagonTerminalEdges (n j : ℕ) : Finset (Sym2 (Fin n)) :=
  match j with
  | 1 => ∅
  | 2 => if _h : 2 ≤ n then {s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)} else ∅
  | 3 => if _h : 3 ≤ n then {s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)} else ∅
  | 4 =>
    if _h : 4 ≤ n then
      {s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩), s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)}
    else ∅
  | _ => ∅

/-- Definitional formula for `doubleHexagonTerminalEdges`. -/
theorem doubleHexagonTerminalEdges_def (n j : ℕ) :
    doubleHexagonTerminalEdges n j =
      match j with
      | 1 => ∅
      | 2 => if _h : 2 ≤ n then {s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)} else ∅
      | 3 => if _h : 3 ≤ n then {s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)} else ∅
      | 4 =>
        if _h : 4 ≤ n then
          {s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩), s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)}
        else ∅
      | _ => ∅ := rfl

/-- Terminal double-hexagon edges at length `0` are empty. -/
@[simp, grind =]
theorem doubleHexagonTerminalEdges_zero (n : ℕ) : doubleHexagonTerminalEdges n 0 = ∅ := rfl

/-- Terminal double-hexagon edges at length `1` are empty. -/
@[simp, grind =]
theorem doubleHexagonTerminalEdges_one (n : ℕ) : doubleHexagonTerminalEdges n 1 = ∅ := rfl

/-- Terminal double-hexagon edges at length `2` when `2 ≤ n`. -/
@[simp, grind =]
theorem doubleHexagonTerminalEdges_two (n : ℕ) (hn : 2 ≤ n) :
    doubleHexagonTerminalEdges n 2 = {s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)} := by
  rw [doubleHexagonTerminalEdges_def]; simp [hn]

/-- Terminal double-hexagon edges at length `3` when `3 ≤ n`. -/
@[simp, grind =]
theorem doubleHexagonTerminalEdges_three (n : ℕ) (hn : 3 ≤ n) :
    doubleHexagonTerminalEdges n 3 = {s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)} := by
  rw [doubleHexagonTerminalEdges_def]; simp [hn]

/-- Terminal double-hexagon edges at length `4` when `4 ≤ n`. -/
@[simp, grind =]
theorem doubleHexagonTerminalEdges_four (n : ℕ) (hn : 4 ≤ n) :
    doubleHexagonTerminalEdges n 4 =
      {s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩), s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)} := by
  rw [doubleHexagonTerminalEdges_def]; simp [hn]

/-- Pushing `doubleHexagonTerminalEdges n j` (`j ≤ n`, `j ≤ 4`) to `Sym2 ℕ` via `Fin.val`
recovers `rmTileHexEdges n j`. -/
theorem doubleHexagonTerminalEdges_image_val {n j : ℕ} (hjn : j ≤ n) (hj4 : j ≤ 4) :
    (doubleHexagonTerminalEdges n j).image (Sym2.map Fin.val) = rmTileHexEdges n j := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
    rfl | rfl | rfl | rfl | rfl <;> simp [hjn, Finset.image_insert]

/-- Restrict a double-hexagon tiling `T : DoubleHexagonTiling n` to the prefix strip on `m` cells
(`m ≤ n`). -/
def doubleHexagonPrefix {m n : ℕ} (hmn : m ≤ n) (T : DoubleHexagonTiling n) :
    DoubleHexagonTiling m :=
  ⟨Finset.univ.filter fun e : Sym2 (Fin m) ↦ (Fin.castLEEmb hmn).sym2Map e ∈ T.1, by
    classical
    have hM := doubleHexagonTiling_isMatchingSet n T
    rw [SimpleGraph.mem_matchingFinsets, SimpleGraph.isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
    · have he' := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      have hadj := hM.1 (Finset.mem_coe.mpr he')
      induction e using Sym2.ind with | _ a b =>
        have hadj' : (doubleHexagonGraph n).Adj (Fin.castLE hmn a) (Fin.castLE hmn b) := hadj
        simp only [SimpleGraph.mem_edgeSet, doubleHexagonGraph_adj_iff] at hadj' ⊢
        exact hadj'
    · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      have hdisj := hM.2 h1' h2' fun heq ↦ hne ((Fin.castLEEmb hmn).sym2Map.injective heq)
      exact Set.disjoint_left.mp hdisj
        (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)⟩

/-- Definitional formula for the underlying edge finset of `doubleHexagonPrefix`. -/
theorem doubleHexagonPrefix_def {m n : ℕ} (hmn : m ≤ n) (T : DoubleHexagonTiling n) :
    (doubleHexagonPrefix hmn T).1 =
      Finset.univ.filter fun e : Sym2 (Fin m) ↦ (Fin.castLEEmb hmn).sym2Map e ∈ T.1 := rfl

/-- Membership characterization for `(doubleHexagonPrefix hmn T).1`. -/
@[simp, grind =]
theorem mem_doubleHexagonPrefix_val {m n : ℕ} (hmn : m ≤ n) (T : DoubleHexagonTiling n)
    (e : Sym2 (Fin m)) :
    e ∈ (doubleHexagonPrefix hmn T).1 ↔ (Fin.castLEEmb hmn).sym2Map e ∈ T.1 := by
  rw [doubleHexagonPrefix_def]; simp

private lemma mem_map_castLEEmb_prefix_iff {m n : ℕ} (hmn : m ≤ n)
    (T : DoubleHexagonTiling n) (e : Sym2 (Fin n)) :
    e ∈ (doubleHexagonPrefix hmn T).1.map (Fin.castLEEmb hmn).sym2Map ↔
      e ∈ T.1 ∧ ∀ v ∈ e, (v : ℕ) < m := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [mem_doubleHexagonPrefix_val] at he'
    refine ⟨he', fun v hv ↦ ?_⟩
    obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hv; exact u.isLt
  · rintro ⟨heT, hlt⟩
    induction e using Sym2.ind with | _ a b =>
    refine ⟨s(⟨a, hlt a (Sym2.mem_mk_left a b)⟩, ⟨b, hlt b (Sym2.mem_mk_right a b)⟩), ?_, ?_⟩
    · rw [mem_doubleHexagonPrefix_val]
      simpa [Function.Embedding.sym2Map_apply, Sym2.map_mk] using heT
    · simp [Function.Embedding.sym2Map_apply, Sym2.map_mk]

private lemma notMem_map_castLEEmb_of_le {m n : ℕ} (hmn : m ≤ n)
    (N : Finset (Sym2 (Fin m))) {e : Sym2 (Fin n)} {k : Fin n}
    (hk_mem : k ∈ e) (hk_ge : m ≤ (k : ℕ)) :
    e ∉ N.map (Fin.castLEEmb hmn).sym2Map := by
  intro hmem
  obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp hmem
  obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hk_mem
  have hv_lt : (v : ℕ) < m := v.isLt
  have hval : (Fin.castLEEmb hmn v : ℕ) = (k : ℕ) := congrArg Fin.val hv
  simp only [Fin.coe_castLEEmb, Fin.val_castLE] at hval; omega

private lemma prefix_map_castLEEmb_union {m n : ℕ} (hmn : m ≤ n)
    (N : Finset (Sym2 (Fin m))) (E : Finset (Sym2 (Fin n)))
    (hE : ∀ e ∈ E, ∃ k ∈ e, m ≤ (k : ℕ)) :
    (Finset.univ.filter fun e' : Sym2 (Fin m) ↦
      (Fin.castLEEmb hmn).sym2Map e' ∈ N.map (Fin.castLEEmb hmn).sym2Map ∪ E) = N := by
  ext e'
  rw [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun heT ↦
    ⟨Finset.mem_univ _, Or.inl (Finset.mem_map.mpr ⟨e', heT, rfl⟩)⟩⟩
  rcases h with hN | hE_mem
  · obtain ⟨a, ha, ha_eq⟩ := Finset.mem_map.mp hN
    exact ((Fin.castLEEmb hmn).sym2Map.injective ha_eq) ▸ ha
  · obtain ⟨k, hk_mem, hk_ge⟩ := hE _ hE_mem
    obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hk_mem
    have hv_lt : (v : ℕ) < m := v.isLt
    have hval : (Fin.castLEEmb hmn v : ℕ) = (k : ℕ) := congrArg Fin.val hv
    simp only [Fin.coe_castLEEmb, Fin.val_castLE] at hval; omega

private lemma isMatchingSet_union_disjoint_range {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset (Sym2 V)}
    (hA : G.IsMatchingSet (A : Set (Sym2 V))) (hB : G.IsMatchingSet (B : Set (Sym2 V)))
    (hdisj : ∀ e₁ ∈ A, ∀ e₂ ∈ B, Disjoint (e₁ : Set V) (e₂ : Set V)) :
    G.IsMatchingSet ((A ∪ B : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [SimpleGraph.isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with hAe | hBe
    · exact hA.1 (Finset.mem_coe.mpr hAe)
    · exact hB.1 (Finset.mem_coe.mpr hBe)
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp h₁) with h1A | h1B <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp h₂) with h2A | h2B
    · exact hA.2 h1A h2A hne
    · exact hdisj e₁ h1A e₂ h2B
    · exact (hdisj e₂ h2A e₁ h1B).symm
    · exact hB.2 h1B h2B hne

private lemma endpointMaxLen_three_le_four (n : ℕ) : endpointMaxLen 3 n ≤ 4 := by
  rw [endpointMaxLen_eq]; have hmod : (n + 1) % 3 < 3 := Nat.mod_lt _ (by decide); omega

private lemma isMatchingSet_map_castLEEmb {m n : ℕ} (hmn : m ≤ n)
    (T' : DoubleHexagonTiling m) :
    (doubleHexagonGraph n).IsMatchingSet
      ((T'.1.map (Fin.castLEEmb hmn).sym2Map : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
  have hM := doubleHexagonTiling_isMatchingSet m T'
  rw [SimpleGraph.isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
    have hadj := hM.1 (Finset.mem_coe.mpr he')
    induction e' using Sym2.ind with | _ a b =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, SimpleGraph.mem_edgeSet,
        doubleHexagonGraph_adj_iff]
      simpa [doubleHexagonGraph_adj_iff] using hadj
  · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₁)
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₂)
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp hw₁
    obtain ⟨u₂, hu₂, heq⟩ := Sym2.mem_map.mp hw₂
    exact Set.disjoint_left.mp (hM.2 ha₁ ha₂ fun h ↦ hne (congrArg _ h)) hu₁
      (((Fin.castLEEmb hmn).injective heq) ▸ hu₂)

private lemma isMatchingSet_doubleHexagonTerminalEdges {n j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ min n (endpointMaxLen 3 n)) :
    (doubleHexagonGraph n).IsMatchingSet
      ((doubleHexagonTerminalEdges n j : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
  have hjn : j ≤ n := hj2.trans (min_le_left _ _)
  have hjL : j ≤ endpointMaxLen 3 n := hj2.trans (min_le_right _ _)
  have hL4 : endpointMaxLen 3 n ≤ 4 := endpointMaxLen_three_le_four n
  rw [endpointMaxLen_eq] at hjL
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
  · simp
  · simp only [doubleHexagonTerminalEdges_two n hjn, Finset.coe_singleton,
      SimpleGraph.isMatchingSet_singleton_iff, SimpleGraph.mem_edgeSet, doubleHexagonGraph_adj_iff]
    omega
  · simp only [doubleHexagonTerminalEdges_three n hjn, Finset.coe_singleton,
      SimpleGraph.isMatchingSet_singleton_iff, SimpleGraph.mem_edgeSet, doubleHexagonGraph_adj_iff]
    omega
  · simp only [doubleHexagonTerminalEdges_four n hjn]
    rw [SimpleGraph.isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;>
        simp only [SimpleGraph.mem_edgeSet, doubleHexagonGraph_adj_iff] <;> omega
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact (hne rfl).elim
      · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        simp only [SetLike.mem_coe, Sym2.mem_iff, Fin.ext_iff] at hv₁ hv₂; omega
      · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        simp only [SetLike.mem_coe, Sym2.mem_iff, Fin.ext_iff] at hv₁ hv₂; omega
      · exact (hne rfl).elim

private lemma forall_ge_sub_mem_doubleHexagonTerminalEdges (n j : ℕ) (hjn : j ≤ n) :
    ∀ e ∈ doubleHexagonTerminalEdges n j, ∀ v ∈ e, n - j ≤ (v : ℕ) := by
  intro e he v hv
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j) with
    rfl | rfl | rfl | rfl | rfl | hj5
  · simp at he
  · simp at he
  · simp only [doubleHexagonTerminalEdges_two n hjn, Finset.mem_singleton] at he
    subst he; simp only [Sym2.mem_iff, Fin.ext_iff] at hv; omega
  · simp only [doubleHexagonTerminalEdges_three n hjn, Finset.mem_singleton] at he
    subst he; simp only [Sym2.mem_iff, Fin.ext_iff] at hv; omega
  · simp only [doubleHexagonTerminalEdges_four n hjn, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp only [Sym2.mem_iff, Fin.ext_iff] at hv <;> omega
  · have h5 : doubleHexagonTerminalEdges n j = ∅ := by
      rcases j with _ | _ | _ | _ | _ | k <;> first | omega | rfl
    rw [h5] at he; simp at he

/-- Extend a prefix tiling `T' : DoubleHexagonTiling (n - j)` by appending the terminal
double-hexagon configuration of RM length `j` (`1 ≤ j ≤ min n (endpointMaxLen 3 n)`). -/
def doubleHexagonAppendTerminal {n j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ min n (endpointMaxLen 3 n)) (T' : DoubleHexagonTiling (n - j)) :
    DoubleHexagonTiling n :=
  ⟨T'.1.map (Fin.castLEEmb (Nat.sub_le n j)).sym2Map ∪ doubleHexagonTerminalEdges n j, by
    classical
    have hjn : j ≤ n := hj2.trans (min_le_left _ _)
    rw [SimpleGraph.mem_matchingFinsets]
    refine isMatchingSet_union_disjoint_range
      (isMatchingSet_map_castLEEmb (Nat.sub_le n j) T')
      (isMatchingSet_doubleHexagonTerminalEdges hj1 hj2) ?_
    intro e₁ h₁ e₂ h₂
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp h₁
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hv₁
    have hge := forall_ge_sub_mem_doubleHexagonTerminalEdges n j hjn e₂ h₂ _ hv₂
    have hlt : (u : ℕ) < n - j := u.isLt
    simp only [Fin.coe_castLEEmb, Fin.val_castLE] at hge; omega⟩

/-- Definitional formula for the underlying edge finset of `doubleHexagonAppendTerminal`. -/
theorem doubleHexagonAppendTerminal_def {n j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ min n (endpointMaxLen 3 n)) (T' : DoubleHexagonTiling (n - j)) :
    (doubleHexagonAppendTerminal hj1 hj2 T').1 =
      T'.1.map (Fin.castLEEmb (Nat.sub_le n j)).sym2Map ∪ doubleHexagonTerminalEdges n j := rfl

/-- Simplification of the underlying edge finset of `doubleHexagonAppendTerminal`. -/
@[simp, grind =]
theorem doubleHexagonAppendTerminal_val {n j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ min n (endpointMaxLen 3 n)) (T' : DoubleHexagonTiling (n - j)) :
    (doubleHexagonAppendTerminal hj1 hj2 T').1 =
      T'.1.map (Fin.castLEEmb (Nat.sub_le n j)).sym2Map ∪ doubleHexagonTerminalEdges n j := rfl

/-- Terminal RM tile length `j ∈ {1, 2, 3, 4}` read off from cell `n - 1` of
`T : DoubleHexagonTiling n`. -/
def doubleHexagonLastLen (n : ℕ) (T : DoubleHexagonTiling n) : ℕ :=
  if h2 : 2 ≤ n then
    if s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1 then 2
    else if h3 : 3 ≤ n then
      if s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1 then
        if h4 : 4 ≤ n then
          if s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩) ∈ T.1 then 4 else 3
        else 3
      else 1
    else 1
  else 1

/-- Definitional formula for `doubleHexagonLastLen`. -/
theorem doubleHexagonLastLen_def (n : ℕ) (T : DoubleHexagonTiling n) :
    doubleHexagonLastLen n T =
      if h2 : 2 ≤ n then
        if s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1 then 2
        else if h3 : 3 ≤ n then
          if s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1 then
            if h4 : 4 ≤ n then
              if s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩) ∈ T.1 then 4 else 3
            else 3
          else 1
        else 1
      else 1 := rfl

/-- `doubleHexagonLastLen n T` is always at least `1`. -/
theorem one_le_doubleHexagonLastLen (n : ℕ) (T : DoubleHexagonTiling n) :
    1 ≤ doubleHexagonLastLen n T := by
  rw [doubleHexagonLastLen_def]; split_ifs <;> omega

/-- For `1 ≤ n`, `doubleHexagonLastLen n T` is at most `n`. -/
theorem doubleHexagonLastLen_le {n : ℕ} (hn : 1 ≤ n) (T : DoubleHexagonTiling n) :
    doubleHexagonLastLen n T ≤ n := by
  rw [doubleHexagonLastLen_def]; split_ifs <;> omega

/-- `doubleHexagonLastLen n T` satisfies the period-`3` endpoint bound `endpointMaxLen 3 n`. -/
theorem doubleHexagonLastLen_le_endpointMaxLen {n : ℕ} (T : DoubleHexagonTiling n) :
    doubleHexagonLastLen n T ≤ endpointMaxLen 3 n := by
  rw [doubleHexagonLastLen_def, endpointMaxLen_eq]
  split_ifs with h2 he2 h3 he3 h4 he4
  · omega
  · have h3' := doubleHexagonTiling_double_adj T he3
    have h4' := doubleHexagonTiling_double_adj T he4
    simp only [doubleHexagonGraph_adj_iff] at h3' h4'; omega
  · have h3' := doubleHexagonTiling_double_adj T he3
    simp only [doubleHexagonGraph_adj_iff] at h3'; omega
  · have h3' := doubleHexagonTiling_double_adj T he3
    simp only [doubleHexagonGraph_adj_iff] at h3'; omega
  · omega
  · omega
  · omega

/-- Combined upper bound `doubleHexagonLastLen n T ≤ min n (endpointMaxLen 3 n)`. -/
theorem doubleHexagonLastLen_le_min {n : ℕ} (hn : 1 ≤ n) (T : DoubleHexagonTiling n) :
    doubleHexagonLastLen n T ≤ min n (endpointMaxLen 3 n) :=
  le_min (doubleHexagonLastLen_le hn T) (doubleHexagonLastLen_le_endpointMaxLen T)

private lemma doubleHexagonLastLen_eq_one {n : ℕ} (T : DoubleHexagonTiling n)
    (h2not : ∀ h2 : 2 ≤ n, s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ T.1)
    (h3not : ∀ h3 : 3 ≤ n, s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∉ T.1) :
    doubleHexagonLastLen n T = 1 := by
  rw [doubleHexagonLastLen_def]
  by_cases h2 : 2 ≤ n
  · by_cases h3 : 3 ≤ n
    · simp [h2, h2not h2, h3, h3not h3]
    · simp [h2, h2not h2, h3]
  · simp [h2]

private lemma doubleHexagonLastLen_eq_two {n : ℕ} (h2 : 2 ≤ n) (T : DoubleHexagonTiling n)
    (he2 : s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1) :
    doubleHexagonLastLen n T = 2 := by
  rw [doubleHexagonLastLen_def]; simp [h2, he2]

private lemma doubleHexagonLastLen_eq_three {n : ℕ} (h3 : 3 ≤ n) (T : DoubleHexagonTiling n)
    (hne2 : s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ T.1)
    (he3 : s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1)
    (hne4 : ∀ h4 : 4 ≤ n, s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩) ∉ T.1) :
    doubleHexagonLastLen n T = 3 := by
  rw [doubleHexagonLastLen_def]
  by_cases h4 : 4 ≤ n
  · simp [show 2 ≤ n by omega, h3, hne2, he3, h4, hne4 h4]
  · simp [show 2 ≤ n by omega, h3, hne2, he3, h4]

private lemma doubleHexagonLastLen_eq_four {n : ℕ} (h4 : 4 ≤ n) (T : DoubleHexagonTiling n)
    (hne2 : s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ T.1)
    (he3 : s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1)
    (he4 : s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩) ∈ T.1) :
    doubleHexagonLastLen n T = 4 := by
  rw [doubleHexagonLastLen_def]
  simp [show 2 ≤ n by omega, show 3 ≤ n by omega, h4, hne2, he3, he4]

/-- Appending a terminal configuration of length `j` yields `doubleHexagonLastLen = j`. -/
@[simp, grind =]
theorem doubleHexagonLastLen_appendTerminal {n j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ min n (endpointMaxLen 3 n)) (T' : DoubleHexagonTiling (n - j)) :
    doubleHexagonLastLen n (doubleHexagonAppendTerminal hj1 hj2 T') = j := by
  have hjn : j ≤ n := hj2.trans (min_le_left _ _)
  have hjL : j ≤ endpointMaxLen 3 n := hj2.trans (min_le_right _ _)
  have hL4 : endpointMaxLen 3 n ≤ 4 := endpointMaxLen_three_le_four n
  rw [endpointMaxLen_eq] at hjL
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
  · refine doubleHexagonLastLen_eq_one _ (fun h2 hmem ↦ ?_) (fun h3 hmem ↦ ?_)
    · rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_one,
        Finset.union_empty] at hmem
      exact notMem_map_castLEEmb_of_le (Nat.sub_le n 1) T'.1 (Sym2.mem_mk_right _ _)
        (by simp) hmem
    · rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_one,
        Finset.union_empty] at hmem
      exact notMem_map_castLEEmb_of_le (Nat.sub_le n 1) T'.1 (Sym2.mem_mk_right _ _)
        (by simp) hmem
  · refine doubleHexagonLastLen_eq_two hjn _ ?_
    rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_two n hjn]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · refine doubleHexagonLastLen_eq_three hjn _ ?_ ?_ (fun h4 hmem ↦ ?_)
    · rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_three n hjn,
        Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨notMem_map_castLEEmb_of_le (Nat.sub_le n 3) T'.1 (Sym2.mem_mk_right _ _)
        (by simp; omega), fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> simp only [Fin.ext_iff] at h <;> omega
    · rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_three n hjn]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_three n hjn,
        Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with hmap | heq
      · exact notMem_map_castLEEmb_of_le (Nat.sub_le n 3) T'.1 (Sym2.mem_mk_right _ _)
          (by simp; omega) hmap
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> simp only [Fin.ext_iff] at h <;> omega
  · refine doubleHexagonLastLen_eq_four hjn _ ?_ ?_ ?_
    · rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_four n hjn,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨notMem_map_castLEEmb_of_le (Nat.sub_le n 4) T'.1 (Sym2.mem_mk_right _ _)
        (by simp; omega), not_or.mpr ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [Fin.ext_iff] at h <;> omega
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> simp only [Fin.ext_iff] at h <;> omega
    · rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_four n hjn]
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rw [doubleHexagonAppendTerminal_val, doubleHexagonTerminalEdges_four n hjn]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

private lemma vertex_ne_of_disjoint_pair {n : ℕ} {e : Sym2 (Fin n)} {a b v : Fin n}
    (hd : Disjoint (e : Set (Fin n)) (s(a, b) : Set (Fin n))) (hv : v ∈ e) :
    v ≠ a ∧ v ≠ b :=
  ⟨fun h ↦ Set.disjoint_left.mp hd hv (h ▸ Sym2.mem_mk_left a b),
   fun h ↦ Set.disjoint_left.mp hd hv (h ▸ Sym2.mem_mk_right a b)⟩

private lemma mem_sym2_of_val {n : ℕ} {M : Finset (Sym2 (Fin n))} {a b : Fin n}
    (hab : s(a, b) ∈ M) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hai : (a : ℕ) = i) (hbj : (b : ℕ) = j) :
    s(⟨i, hi⟩, ⟨j, hj⟩) ∈ M := by
  obtain rfl : a = ⟨i, hi⟩ := Fin.ext hai
  obtain rfl : b = ⟨j, hj⟩ := Fin.ext hbj
  exact hab

private lemma prefix_union_one {n : ℕ} (T : DoubleHexagonTiling n)
    (h2not : ∀ h : 2 ≤ n, s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ T.1)
    (h3not : ∀ h : 3 ≤ n, s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∉ T.1) :
    (doubleHexagonPrefix (Nat.sub_le n 1) T).1.map (Fin.castLEEmb (Nat.sub_le n 1)).sym2Map ∪
      doubleHexagonTerminalEdges n 1 = T.1 := by
  rw [doubleHexagonTerminalEdges_one, Finset.union_empty]
  ext e; rw [mem_map_castLEEmb_prefix_iff]
  refine ⟨And.left, fun heT ↦ ⟨heT, fun v hv ↦ ?_⟩⟩
  have hvlt := v.isLt; by_contra hge
  have hvv : (v : ℕ) = n - 1 := by omega
  have hadj_e := (doubleHexagonTiling_isMatchingSet n T).1 (Finset.mem_coe.mpr heT)
  induction e using Sym2.ind with | _ a b =>
    have hadj : (doubleHexagonGraph n).Adj a b := hadj_e
    rw [doubleHexagonGraph_adj_iff] at hadj
    have halt := a.isLt; have hblt := b.isLt
    simp only [Sym2.mem_iff] at hv
    rcases hv with hva | hvb
    · have ha_val : (a : ℕ) = n - 1 := hva ▸ hvv
      rcases hadj with h | h | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · exact h2not (by omega) (mem_sym2_of_val (Sym2.eq_swap ▸ heT) _ _ (by omega) ha_val)
      · omega
      · exact h3not (by omega) (mem_sym2_of_val (Sym2.eq_swap ▸ heT) _ _ (by omega) ha_val)
    · have hb_val : (b : ℕ) = n - 1 := hvb ▸ hvv
      rcases hadj with h | h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h2not (by omega) (mem_sym2_of_val heT _ _ (by omega) hb_val)
      · omega
      · exact h3not (by omega) (mem_sym2_of_val heT _ _ (by omega) hb_val)
      · omega

private lemma prefix_union_two {n : ℕ} (h2 : 2 ≤ n) (T : DoubleHexagonTiling n)
    (he2 : s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1) :
    (doubleHexagonPrefix (Nat.sub_le n 2) T).1.map (Fin.castLEEmb (Nat.sub_le n 2)).sym2Map ∪
      doubleHexagonTerminalEdges n 2 = T.1 := by
  have hM := doubleHexagonTiling_isMatchingSet n T
  rw [doubleHexagonTerminalEdges_two n h2]; ext e
  rw [Finset.mem_union, mem_map_castLEEmb_prefix_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ h.elim And.left fun heq ↦ heq ▸ he2, fun heT ↦ ?_⟩
  by_cases heq : e = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
  · exact Or.inr heq
  · refine Or.inl ⟨heT, fun v hv ↦ ?_⟩
    obtain ⟨hv1, hv2⟩ := vertex_ne_of_disjoint_pair (hM.2 heT he2 heq) hv
    simp only [ne_eq, Fin.ext_iff] at hv1 hv2; have hvlt := v.isLt; omega

private lemma prefix_union_three {n : ℕ} (h3 : 3 ≤ n) (T : DoubleHexagonTiling n)
    (he3 : s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1)
    (h4not : ∀ h4 : 4 ≤ n, s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩) ∉ T.1) :
    (doubleHexagonPrefix (Nat.sub_le n 3) T).1.map (Fin.castLEEmb (Nat.sub_le n 3)).sym2Map ∪
      doubleHexagonTerminalEdges n 3 = T.1 := by
  have hM := doubleHexagonTiling_isMatchingSet n T
  rw [doubleHexagonTerminalEdges_three n h3]; ext e
  rw [Finset.mem_union, mem_map_castLEEmb_prefix_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ h.elim And.left fun heq ↦ heq ▸ he3, fun heT ↦ ?_⟩
  by_cases heq : e = s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)
  · exact Or.inr heq
  · refine Or.inl ⟨heT, fun v hv ↦ ?_⟩
    have hdisj := hM.2 heT he3 heq
    obtain ⟨hv3, hv1⟩ := vertex_ne_of_disjoint_pair hdisj hv
    have hv2 : v ≠ ⟨n - 2, by omega⟩ := by
      intro hv2_eq
      have hv2_val : (v : ℕ) = n - 2 := congrArg Fin.val hv2_eq
      have hadj_e := hM.1 (Finset.mem_coe.mpr heT)
      induction e using Sym2.ind with | _ a b =>
        have hadj : (doubleHexagonGraph n).Adj a b := hadj_e
        rw [doubleHexagonGraph_adj_iff] at hadj
        obtain ⟨ha3, ha1⟩ := vertex_ne_of_disjoint_pair hdisj (Sym2.mem_mk_left a b)
        obtain ⟨hb3, hb1⟩ := vertex_ne_of_disjoint_pair hdisj (Sym2.mem_mk_right a b)
        simp only [ne_eq, Fin.ext_iff] at ha3 ha1 hb3 hb1
        have halt := a.isLt; have hblt := b.isLt
        simp only [Sym2.mem_iff] at hv
        rcases hv with hva | hvb
        · have ha_val : (a : ℕ) = n - 2 := hva ▸ hv2_val
          rcases hadj with h | h | ⟨h, _⟩ | ⟨h, _⟩
          · exact hb1 (by omega)
          · exact hb3 (by omega)
          · omega
          · exact h4not (by omega) (mem_sym2_of_val (Sym2.eq_swap ▸ heT) _ _ (by omega) ha_val)
        · have hb_val : (b : ℕ) = n - 2 := hvb ▸ hv2_val
          rcases hadj with h | h | ⟨h, _⟩ | ⟨h, _⟩
          · exact ha3 (by omega)
          · exact ha1 (by omega)
          · exact h4not (by omega) (mem_sym2_of_val heT _ _ (by omega) hb_val)
          · omega
    simp only [ne_eq, Fin.ext_iff] at hv3 hv2 hv1; have hvlt := v.isLt; omega

private lemma prefix_union_four {n : ℕ} (h4 : 4 ≤ n) (T : DoubleHexagonTiling n)
    (he3 : s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1)
    (he4 : s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩) ∈ T.1) :
    (doubleHexagonPrefix (Nat.sub_le n 4) T).1.map (Fin.castLEEmb (Nat.sub_le n 4)).sym2Map ∪
      doubleHexagonTerminalEdges n 4 = T.1 := by
  have hM := doubleHexagonTiling_isMatchingSet n T
  rw [doubleHexagonTerminalEdges_four n h4]; ext e
  rw [Finset.mem_union, mem_map_castLEEmb_prefix_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ h.elim And.left fun h' ↦ h'.elim (· ▸ he4) (· ▸ he3), fun heT ↦ ?_⟩
  by_cases heq4 : e = s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩)
  · exact Or.inr (Or.inl heq4)
  · by_cases heq3 : e = s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)
    · exact Or.inr (Or.inr heq3)
    · refine Or.inl ⟨heT, fun v hv ↦ ?_⟩
      obtain ⟨hv4, hv2⟩ := vertex_ne_of_disjoint_pair (hM.2 heT he4 heq4) hv
      obtain ⟨hv3, hv1⟩ := vertex_ne_of_disjoint_pair (hM.2 heT he3 heq3) hv
      simp only [ne_eq, Fin.ext_iff] at hv4 hv3 hv2 hv1; have hvlt := v.isLt; omega

private lemma doubleHexagonAppendTerminal_prefix_aux {n j : ℕ} (hn : 1 ≤ n)
    (T : DoubleHexagonTiling n) (hj : doubleHexagonLastLen n T = j)
    (hres :
      (doubleHexagonPrefix (Nat.sub_le n j) T).1.map (Fin.castLEEmb (Nat.sub_le n j)).sym2Map ∪
        doubleHexagonTerminalEdges n j = T.1) :
    doubleHexagonAppendTerminal (one_le_doubleHexagonLastLen n T)
        (doubleHexagonLastLen_le_min hn T)
        (doubleHexagonPrefix (Nat.sub_le n (doubleHexagonLastLen n T)) T) = T := by
  subst hj; exact doubleHexagonTiling_ext hres

/-- Reconstructing a `DoubleHexagonTiling n` (`1 ≤ n`) from its terminal RM tile length and
prefix tiling recovers the original tiling. -/
theorem doubleHexagonAppendTerminal_prefix {n : ℕ} (hn : 1 ≤ n) (T : DoubleHexagonTiling n) :
    doubleHexagonAppendTerminal (one_le_doubleHexagonLastLen n T)
        (doubleHexagonLastLen_le_min hn T)
        (doubleHexagonPrefix (Nat.sub_le n (doubleHexagonLastLen n T)) T) = T := by
  by_cases h2 : 2 ≤ n
  · by_cases he2 : s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1
    · exact doubleHexagonAppendTerminal_prefix_aux hn T (doubleHexagonLastLen_eq_two h2 T he2)
        (prefix_union_two h2 T he2)
    · by_cases h3 : 3 ≤ n
      · by_cases he3 : s(⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩) ∈ T.1
        · by_cases h4 : 4 ≤ n
          · by_cases he4 : s(⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩) ∈ T.1
            · exact doubleHexagonAppendTerminal_prefix_aux hn T
                (doubleHexagonLastLen_eq_four h4 T he2 he3 he4) (prefix_union_four h4 T he3 he4)
            · exact doubleHexagonAppendTerminal_prefix_aux hn T
                (doubleHexagonLastLen_eq_three h3 T he2 he3 (fun _ ↦ he4))
                (prefix_union_three h3 T he3 (fun _ ↦ he4))
          · exact doubleHexagonAppendTerminal_prefix_aux hn T
              (doubleHexagonLastLen_eq_three h3 T he2 he3 (fun h ↦ absurd h h4))
              (prefix_union_three h3 T he3 (fun h ↦ absurd h h4))
        · exact doubleHexagonAppendTerminal_prefix_aux hn T
            (doubleHexagonLastLen_eq_one T (fun _ ↦ he2) (fun _ ↦ he3))
            (prefix_union_one T (fun _ ↦ he2) (fun _ ↦ he3))
      · exact doubleHexagonAppendTerminal_prefix_aux hn T
          (doubleHexagonLastLen_eq_one T (fun _ ↦ he2) (fun h ↦ absurd h h3))
          (prefix_union_one T (fun _ ↦ he2) (fun h ↦ absurd h h3))
  · exact doubleHexagonAppendTerminal_prefix_aux hn T
      (doubleHexagonLastLen_eq_one T (fun h ↦ absurd h h2) (fun h ↦ absurd (by omega) h2))
      (prefix_union_one T (fun h ↦ absurd h h2) (fun h ↦ absurd (by omega) h2))

private lemma doubleHexagonPrefix_heq {m₁ m₂ n : ℕ} (hm : m₁ = m₂) (h1 : m₁ ≤ n) (h2 : m₂ ≤ n)
    (T : DoubleHexagonTiling n) :
    doubleHexagonPrefix h1 T ≍ doubleHexagonPrefix h2 T := by
  subst hm; rfl

/-- Last-block step decomposition equivalence for `DoubleHexagonTiling n` when `1 ≤ n`. -/
def doubleHexagonTilingStepEquiv {n : ℕ} (hn : 1 ≤ n) :
    DoubleHexagonTiling n ≃
      Σ j : {j : ℕ // 1 ≤ j ∧ j ≤ min n (endpointMaxLen 3 n)},
        DoubleHexagonTiling (n - j.1) where
  toFun T :=
    ⟨⟨doubleHexagonLastLen n T, one_le_doubleHexagonLastLen n T,
      doubleHexagonLastLen_le_min hn T⟩,
      doubleHexagonPrefix (Nat.sub_le n (doubleHexagonLastLen n T)) T⟩
  invFun p := doubleHexagonAppendTerminal p.1.2.1 p.1.2.2 p.2
  left_inv T := doubleHexagonAppendTerminal_prefix hn T
  right_inv p := by
    rcases p with ⟨⟨j, hj1, hj2⟩, T'⟩
    have hfst : doubleHexagonLastLen n (doubleHexagonAppendTerminal hj1 hj2 T') = j :=
      doubleHexagonLastLen_appendTerminal hj1 hj2 T'
    refine Sigma.ext (Subtype.ext hfst) ?_
    refine (doubleHexagonPrefix_heq (congrArg (n - ·) hfst) _ (Nat.sub_le n j) _).trans ?_
    refine heq_of_eq ?_
    apply doubleHexagonTiling_ext
    rw [doubleHexagonPrefix_def, doubleHexagonAppendTerminal_val]
    exact prefix_map_castLEEmb_union (Nat.sub_le n j) T'.1
      (doubleHexagonTerminalEdges n j) (fun e he ↦ by
        obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by
          induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
        exact ⟨v, hv, forall_ge_sub_mem_doubleHexagonTerminalEdges n j (hj2.trans (min_le_left _ _))
          e he v hv⟩)

/-- Definitional formula for `doubleHexagonTilingStepEquiv`. -/
theorem doubleHexagonTilingStepEquiv_def {n : ℕ} (hn : 1 ≤ n) :
    doubleHexagonTilingStepEquiv hn =
      { toFun := fun T ↦
          ⟨⟨doubleHexagonLastLen n T, one_le_doubleHexagonLastLen n T,
            doubleHexagonLastLen_le_min hn T⟩,
            doubleHexagonPrefix (Nat.sub_le n (doubleHexagonLastLen n T)) T⟩
        invFun := fun p ↦ doubleHexagonAppendTerminal p.1.2.1 p.1.2.2 p.2
        left_inv := (doubleHexagonTilingStepEquiv hn).left_inv
        right_inv := (doubleHexagonTilingStepEquiv hn).right_inv } := rfl

/-- First projection of `doubleHexagonTilingStepEquiv hn T` extracts `doubleHexagonLastLen n T`. -/
@[grind =]
theorem doubleHexagonTilingStepEquiv_apply_fst_val {n : ℕ} (hn : 1 ≤ n)
    (T : DoubleHexagonTiling n) :
    (doubleHexagonTilingStepEquiv hn T).1.1 = doubleHexagonLastLen n T := rfl

/-- Second projection of `doubleHexagonTilingStepEquiv hn T` extracts `doubleHexagonPrefix`. -/
@[grind =]
theorem doubleHexagonTilingStepEquiv_apply_snd {n : ℕ} (hn : 1 ≤ n)
    (T : DoubleHexagonTiling n) :
    (doubleHexagonTilingStepEquiv hn T).2 =
      doubleHexagonPrefix (Nat.sub_le n (doubleHexagonLastLen n T)) T := rfl

/-- Inverse of `doubleHexagonTilingStepEquiv hn` applies `doubleHexagonAppendTerminal`. -/
@[grind =]
theorem doubleHexagonTilingStepEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (p : Σ j : {j : ℕ // 1 ≤ j ∧ j ≤ min n (endpointMaxLen 3 n)},
      DoubleHexagonTiling (n - j.1)) :
    (doubleHexagonTilingStepEquiv hn).symm p =
      doubleHexagonAppendTerminal p.1.2.1 p.1.2.2 p.2 := rfl

end HexagonStepDecomposition

/-! ### Explicit Bijection and Tilewise Table Correspondence -/

section ExplicitBijection

/-- Forward map `Φ_n : RMTiling 3 n → DoubleHexagonTiling n` defined constructively by strong
recursion on `n` via last-tile decomposition. -/
def period3TilingToDoubleHexagon : (n : ℕ) → RMTiling 3 n → DoubleHexagonTiling n
  | 0, _ => default
  | n + 1, t =>
    let hn : 1 ≤ n + 1 := Nat.succ_pos n
    (doubleHexagonTilingStepEquiv hn).symm
      ⟨⟨t.lastLen hn, t.lastLen_pos hn, t.lastLen_le_min hn⟩,
        period3TilingToDoubleHexagon (n + 1 - t.lastLen hn) (t.dropLast hn)⟩
termination_by n => n
decreasing_by
  exact Nat.sub_lt (Nat.succ_pos n) (t.lastLen_pos (Nat.succ_pos n))

/-- Inverse map `Φ_n⁻¹ : DoubleHexagonTiling n → RMTiling 3 n` defined constructively by strong
recursion on `n` by inspecting the terminal configuration at cell `n - 1`. -/
def doubleHexagonToPeriod3Tiling : (n : ℕ) → DoubleHexagonTiling n → RMTiling 3 n
  | 0, _ => default
  | n + 1, T =>
    let hn : 1 ≤ n + 1 := Nat.succ_pos n
    let p := doubleHexagonTilingStepEquiv hn T
    (rmTilingStepEquiv (k := 3) hn).symm
      ⟨p.1, doubleHexagonToPeriod3Tiling (n + 1 - p.1.1) p.2⟩
termination_by n => n
decreasing_by
  exact Nat.sub_lt (Nat.succ_pos n) p.1.2.1

/-- Base case `n = 0` of `period3TilingToDoubleHexagon`. -/
@[simp, grind =]
theorem period3TilingToDoubleHexagon_zero (t : RMTiling 3 0) :
    period3TilingToDoubleHexagon 0 t = default := by
  rw [period3TilingToDoubleHexagon]

/-- Recursive step of `period3TilingToDoubleHexagon` at `n + 1`. -/
@[simp, grind =]
theorem period3TilingToDoubleHexagon_succ (n : ℕ) (t : RMTiling 3 (n + 1)) :
    period3TilingToDoubleHexagon (n + 1) t =
      (doubleHexagonTilingStepEquiv (Nat.succ_pos n)).symm
        ⟨⟨t.lastLen (Nat.succ_pos n), t.lastLen_pos (Nat.succ_pos n),
            t.lastLen_le_min (Nat.succ_pos n)⟩,
          period3TilingToDoubleHexagon (n + 1 - t.lastLen (Nat.succ_pos n))
            (t.dropLast (Nat.succ_pos n))⟩ := by
  rw [period3TilingToDoubleHexagon]

/-- Recursive step of `period3TilingToDoubleHexagon` for any positive `1 ≤ n`. -/
theorem period3TilingToDoubleHexagon_of_pos {n : ℕ} (hn : 1 ≤ n) (t : RMTiling 3 n) :
    period3TilingToDoubleHexagon n t =
      (doubleHexagonTilingStepEquiv hn).symm
        ⟨⟨t.lastLen hn, t.lastLen_pos hn, t.lastLen_le_min hn⟩,
          period3TilingToDoubleHexagon (n - t.lastLen hn) (t.dropLast hn)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact period3TilingToDoubleHexagon_succ m t

/-- Base case `n = 0` of `doubleHexagonToPeriod3Tiling`. -/
@[simp, grind =]
theorem doubleHexagonToPeriod3Tiling_zero (T : DoubleHexagonTiling 0) :
    doubleHexagonToPeriod3Tiling 0 T = default := by
  rw [doubleHexagonToPeriod3Tiling]

/-- Recursive step of `doubleHexagonToPeriod3Tiling` at `n + 1`. -/
@[simp, grind =]
theorem doubleHexagonToPeriod3Tiling_succ (n : ℕ) (T : DoubleHexagonTiling (n + 1)) :
    doubleHexagonToPeriod3Tiling (n + 1) T =
      (rmTilingStepEquiv (k := 3) (Nat.succ_pos n)).symm
        ⟨(doubleHexagonTilingStepEquiv (Nat.succ_pos n) T).1,
          doubleHexagonToPeriod3Tiling
            (n + 1 - (doubleHexagonTilingStepEquiv (Nat.succ_pos n) T).1.1)
            (doubleHexagonTilingStepEquiv (Nat.succ_pos n) T).2⟩ := by
  rw [doubleHexagonToPeriod3Tiling]

/-- Left inverse `doubleHexagonToPeriod3Tiling n (period3TilingToDoubleHexagon n t) = t`, proved
by strong induction on `n`. -/
theorem period3TilingToDoubleHexagon_left_inv (n : ℕ) (t : RMTiling 3 n) :
    doubleHexagonToPeriod3Tiling n (period3TilingToDoubleHexagon n t) = t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [period3TilingToDoubleHexagon_zero, doubleHexagonToPeriod3Tiling_zero]
      exact Subsingleton.elim _ _
    · rw [period3TilingToDoubleHexagon_succ, doubleHexagonToPeriod3Tiling_succ,
        (doubleHexagonTilingStepEquiv (Nat.succ_pos m)).apply_symm_apply]
      dsimp only
      rw [ih (m + 1 - t.lastLen (Nat.succ_pos m))
        (Nat.sub_lt (Nat.succ_pos m) (t.lastLen_pos (Nat.succ_pos m)))
        (t.dropLast (Nat.succ_pos m))]
      have hp :
          (⟨⟨t.lastLen (Nat.succ_pos m), t.lastLen_pos (Nat.succ_pos m),
              t.lastLen_le_min (Nat.succ_pos m)⟩,
            t.dropLast (Nat.succ_pos m)⟩ :
            Σ j : {j : ℕ // 1 ≤ j ∧ j ≤ min (m + 1) (endpointMaxLen 3 (m + 1))},
              RMTiling 3 (m + 1 - j.1)) =
            rmTilingStepEquiv (k := 3) (Nat.succ_pos m) t := by
        refine Sigma.ext (Subtype.ext (rmTilingStepEquiv_apply_fst_val _ t).symm) ?_
        exact heq_of_eq (rmTilingStepEquiv_apply_snd _ t).symm
      rw [hp]
      exact (rmTilingStepEquiv (k := 3) (Nat.succ_pos m)).symm_apply_apply t

private lemma period3TilingToDoubleHexagon_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {t₁ : RMTiling 3 m₁} {t₂ : RMTiling 3 m₂} (ht : t₁ ≍ t₂) :
    period3TilingToDoubleHexagon m₁ t₁ ≍ period3TilingToDoubleHexagon m₂ t₂ := by
  subst hm; cases ht; rfl

/-- Right inverse `period3TilingToDoubleHexagon n (doubleHexagonToPeriod3Tiling n T) = T`, proved
by strong induction on `n`. -/
theorem period3TilingToDoubleHexagon_right_inv (n : ℕ) (T : DoubleHexagonTiling n) :
    period3TilingToDoubleHexagon n (doubleHexagonToPeriod3Tiling n T) = T := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [doubleHexagonToPeriod3Tiling_zero, period3TilingToDoubleHexagon_zero]
      apply doubleHexagonTiling_ext; rw [doubleHexagonTiling_default_val]; ext e
      induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a
    · rw [doubleHexagonToPeriod3Tiling_succ, period3TilingToDoubleHexagon_succ]
      set hn := Nat.succ_pos m
      set p := doubleHexagonTilingStepEquiv hn T
      set t := (rmTilingStepEquiv (k := 3) hn).symm
        ⟨p.1, doubleHexagonToPeriod3Tiling (m + 1 - p.1.1) p.2⟩
      have hstep : rmTilingStepEquiv (k := 3) hn t =
          ⟨p.1, doubleHexagonToPeriod3Tiling (m + 1 - p.1.1) p.2⟩ :=
        (rmTilingStepEquiv (k := 3) hn).apply_symm_apply _
      have hj : t.lastLen hn = p.1.1 := by
        rw [← rmTilingStepEquiv_apply_fst_val hn t, hstep]
      have hdrop : t.dropLast hn ≍ doubleHexagonToPeriod3Tiling (m + 1 - p.1.1) p.2 := by
        have hsnd : (rmTilingStepEquiv (k := 3) hn t).2 = t.dropLast hn :=
          rmTilingStepEquiv_apply_snd hn t
        rw [← hsnd]; exact (Sigma.ext_iff.mp hstep).2
      have hrec := period3TilingToDoubleHexagon_heq (congrArg (m + 1 - ·) hj) hdrop
      have hih : period3TilingToDoubleHexagon (m + 1 - p.1.1)
          (doubleHexagonToPeriod3Tiling (m + 1 - p.1.1) p.2) = p.2 :=
        ih (m + 1 - p.1.1) (Nat.sub_lt hn p.1.2.1) p.2
      have hp_eq :
          (⟨⟨t.lastLen hn, t.lastLen_pos hn, t.lastLen_le_min hn⟩,
              period3TilingToDoubleHexagon (m + 1 - t.lastLen hn) (t.dropLast hn)⟩ :
            Σ j : {j : ℕ // 1 ≤ j ∧ j ≤ min (m + 1) (endpointMaxLen 3 (m + 1))},
              DoubleHexagonTiling (m + 1 - j.1)) = p :=
        Sigma.ext (Subtype.ext hj) (hrec.trans (heq_of_eq hih))
      rw [hp_eq]
      exact (doubleHexagonTilingStepEquiv hn).symm_apply_apply T

/-- Explicit constructive bijection `Φ_n : RMTiling 3 n ≃ DoubleHexagonTiling n`. -/
def period3TilingEquivDoubleHexagon (n : ℕ) : RMTiling 3 n ≃ DoubleHexagonTiling n where
  toFun := period3TilingToDoubleHexagon n
  invFun := doubleHexagonToPeriod3Tiling n
  left_inv := period3TilingToDoubleHexagon_left_inv n
  right_inv := period3TilingToDoubleHexagon_right_inv n

/-- Definitional formula for `period3TilingEquivDoubleHexagon`. -/
theorem period3TilingEquivDoubleHexagon_def (n : ℕ) :
    period3TilingEquivDoubleHexagon n =
      { toFun := period3TilingToDoubleHexagon n
        invFun := doubleHexagonToPeriod3Tiling n
        left_inv := period3TilingToDoubleHexagon_left_inv n
        right_inv := period3TilingToDoubleHexagon_right_inv n } := rfl

/-- Evaluation of `period3TilingEquivDoubleHexagon`. -/
@[simp, grind =]
theorem period3TilingEquivDoubleHexagon_apply (n : ℕ) (t : RMTiling 3 n) :
    period3TilingEquivDoubleHexagon n t = period3TilingToDoubleHexagon n t := rfl

/-- Evaluation of `(period3TilingEquivDoubleHexagon n).symm`. -/
@[simp, grind =]
theorem period3TilingEquivDoubleHexagon_symm_apply (n : ℕ) (T : DoubleHexagonTiling n) :
    (period3TilingEquivDoubleHexagon n).symm T = doubleHexagonToPeriod3Tiling n T := rfl

private lemma rmTiling_appendLast_blocks {k m j : ℕ} (t : RMTiling k m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ endpointMaxLen k (m + j)) :
    (t.appendLast hj1 hj2).toCompositionAsSet.toComposition.blocks =
      t.toCompositionAsSet.toComposition.blocks ++ [j] := by
  have h1 : (t.appendLast hj1 hj2).toCompositionAsSet.toComposition =
      (rmTilingEquivRotatingComposition k (m + j) (t.appendLast hj1 hj2)).toComposition :=
    (rmTilingEquivRotatingComposition_apply_toComposition k (m + j) _).symm
  have h2 : (rmTilingEquivRotatingComposition k (m + j) (t.appendLast hj1 hj2)).toComposition =
      ((rmTilingEquivRotatingComposition k m t).appendLast hj1 hj2).toComposition := by
    have heq : rmTilingEquivRotatingComposition k (m + j) (t.appendLast hj1 hj2) =
        (rmTilingEquivRotatingComposition k m t).appendLast hj1 hj2 := by
      change (rmTilingEquivRotatingComposition k (m + j))
        ((rmTilingEquivRotatingComposition k (m + j)).symm _) = _
      exact (rmTilingEquivRotatingComposition k (m + j)).apply_symm_apply _
    rw [heq]
  have h3 : ((rmTilingEquivRotatingComposition k m t).appendLast hj1 hj2).toComposition.blocks =
      (rmTilingEquivRotatingComposition k m t).toComposition.blocks ++ [j] := rfl
  rw [h1, h2, h3, rmTilingEquivRotatingComposition_apply_toComposition]

private lemma compositionAsSet_blocksFun_eq_getElem {n : ℕ} (c : CompositionAsSet n)
    (i : Fin c.length) :
    c.blocksFun i =
      c.blocks[(i : ℕ)]'(by rw [CompositionAsSet.blocks_length]; exact i.isLt) := by
  change c.blocksFun i = (List.ofFn c.blocksFun)[(i : ℕ)]'(by simp)
  rw [List.getElem_ofFn]

private lemma biUnion_rmTileHexEdges_appendLast {k m j : ℕ} (t : RMTiling k m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ endpointMaxLen k (m + j)) :
    (Finset.univ : Finset (Fin (t.appendLast hj1 hj2).toCompositionAsSet.length)).biUnion (fun i ↦
      rmTileHexEdges ((t.appendLast hj1 hj2).toCompositionAsSet.boundary
        ⟨(i : ℕ) + 1, (t.appendLast hj1 hj2).toCompositionAsSet.lt_length i⟩ : ℕ)
        ((t.appendLast hj1 hj2).toCompositionAsSet.blocksFun i)) =
    (Finset.univ : Finset (Fin t.toCompositionAsSet.length)).biUnion (fun i ↦
      rmTileHexEdges (t.toCompositionAsSet.boundary
        ⟨(i : ℕ) + 1, t.toCompositionAsSet.lt_length i⟩ : ℕ)
        (t.toCompositionAsSet.blocksFun i)) ∪
      rmTileHexEdges (m + j) j := by
  set c := (t.appendLast hj1 hj2).toCompositionAsSet
  set c' := t.toCompositionAsSet
  have hblocks : c.blocks = c'.blocks ++ [j] := by
    rw [← CompositionAsSet.toComposition_blocks, ← CompositionAsSet.toComposition_blocks]
    exact rmTiling_appendLast_blocks t hj1 hj2
  have hlen : c.length = c'.length + 1 := by
    rw [← CompositionAsSet.blocks_length, ← CompositionAsSet.blocks_length, hblocks]; simp
  have hc_len : c'.length < c.length := by omega
  have hblk_lt : ∀ i : Fin c'.length, c.blocksFun ⟨i, by omega⟩ = c'.blocksFun i := by
    intro i
    rw [compositionAsSet_blocksFun_eq_getElem c ⟨i, by omega⟩,
      compositionAsSet_blocksFun_eq_getElem c' i]
    simp only [hblocks]
    exact List.getElem_append_left (by rw [CompositionAsSet.blocks_length]; exact i.isLt)
  have hblk_last : c.blocksFun ⟨c'.length, hc_len⟩ = j := by
    rw [compositionAsSet_blocksFun_eq_getElem c ⟨c'.length, hc_len⟩]
    have hcl : c'.blocks.length = c'.length := CompositionAsSet.blocks_length c'
    have hget : (c'.blocks ++ [j])[c'.blocks.length]'(by simp) = j := by simp
    have hget' : (c'.blocks ++ [j])[c'.length]'(by simp [hcl]) = j := by
      simpa only [hcl] using hget
    simpa only [hblocks] using hget'
  have hbd_lt : ∀ i : Fin c'.length,
      (c.boundary ⟨(i : ℕ) + 1, c.lt_length ⟨i, by omega⟩⟩ : ℕ) =
        (c'.boundary ⟨(i : ℕ) + 1, c'.lt_length i⟩ : ℕ) := by
    intro i
    rw [← c.blocks_partial_sum (c.lt_length ⟨i, by omega⟩),
      ← c'.blocks_partial_sum (c'.lt_length i), hblocks, List.take_append_of_le_length]
    rw [CompositionAsSet.blocks_length]; exact i.isLt
  have hbd_last :
      (c.boundary ⟨c'.length + 1, c.lt_length ⟨c'.length, hc_len⟩⟩ : ℕ) = m + j := by
    have heq : (⟨c'.length + 1, c.lt_length ⟨c'.length, hc_len⟩⟩ : Fin c.boundaries.card) =
        ⟨c.length, c.length_lt_card_boundaries⟩ := Fin.ext hlen.symm
    rw [heq, c.boundary_length]; simp
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨a, ha⟩
    have ha_lt : (a : ℕ) < c'.length + 1 := hlen ▸ a.isLt
    by_cases hlt : (a : ℕ) < c'.length
    · left; refine ⟨⟨a, hlt⟩, ?_⟩
      have ha_eq : a = ⟨a.1, by omega⟩ := Fin.ext rfl
      rw [ha_eq] at ha; rw [hbd_lt ⟨a.1, hlt⟩, hblk_lt ⟨a.1, hlt⟩] at ha; exact ha
    · right
      have ha_eq : a = ⟨c'.length, hc_len⟩ := Fin.ext (by dsimp only; omega)
      rw [ha_eq] at ha; rwa [hbd_last, hblk_last] at ha
  · rintro (⟨i, hi⟩ | he)
    · refine ⟨⟨i, by omega⟩, ?_⟩; rw [hbd_lt i, hblk_lt i]; exact hi
    · refine ⟨⟨c'.length, hc_len⟩, ?_⟩; rwa [hbd_last, hblk_last]

private lemma biUnion_rmTileHexEdges_cast {k m n : ℕ} (h : m = n) (t : RMTiling k m) :
    (Finset.univ : Finset (Fin (RMTiling.cast h t).toCompositionAsSet.length)).biUnion (fun i ↦
      rmTileHexEdges ((RMTiling.cast h t).toCompositionAsSet.boundary
        ⟨(i : ℕ) + 1, (RMTiling.cast h t).toCompositionAsSet.lt_length i⟩ : ℕ)
        ((RMTiling.cast h t).toCompositionAsSet.blocksFun i)) =
    (Finset.univ : Finset (Fin t.toCompositionAsSet.length)).biUnion (fun i ↦
      rmTileHexEdges (t.toCompositionAsSet.boundary
        ⟨(i : ℕ) + 1, t.toCompositionAsSet.lt_length i⟩ : ℕ)
        (t.toCompositionAsSet.blocksFun i)) := by
  subst h; rw [RMTiling.cast_rfl]

private lemma image_val_map_castLEEmb {m n : ℕ} (hmn : m ≤ n) (M : Finset (Sym2 (Fin m))) :
    (M.map (Fin.castLEEmb hmn).sym2Map).image (Sym2.map Fin.val) = M.image (Sym2.map Fin.val) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.sym2Map_apply]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩; rw [Sym2.map_map]; rfl
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Sym2.map (Fin.castLEEmb hmn) a, ⟨a, ha, rfl⟩, ?_⟩; rw [Sym2.map_map]; rfl

/-- Tilewise replacement correspondence for `period3TilingEquivDoubleHexagon`: for every period-`3`
RM-tiling `t : RMTiling 3 n`, pushing `(period3TilingEquivDoubleHexagon n t).1` to `Finset (Sym2 ℕ)`
via `Fin.val` yields the union of `rmTileHexEdges` over all blocks of `t`. -/
theorem period3TilingEquivDoubleHexagon_map_val (n : ℕ) (t : RMTiling 3 n) :
    (period3TilingEquivDoubleHexagon n t).1.image (Sym2.map Fin.val) =
      (Finset.univ : Finset (Fin t.toCompositionAsSet.length)).biUnion fun i ↦
        rmTileHexEdges
          (t.toCompositionAsSet.boundary ⟨(i : ℕ) + 1, t.toCompositionAsSet.lt_length i⟩ : ℕ)
          (t.toCompositionAsSet.blocksFun i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [period3TilingEquivDoubleHexagon_apply, period3TilingToDoubleHexagon_zero,
        doubleHexagonTiling_default_val, Finset.image_empty]
      have hlen : t.toCompositionAsSet.length = 0 := by
        rw [← CompositionAsSet.toComposition_length]
        exact t.toCompositionAsSet.toComposition.length_eq_zero.mpr rfl
      have hempty : (Finset.univ : Finset (Fin t.toCompositionAsSet.length)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i _; have hi : (i : ℕ) < t.toCompositionAsSet.length := i.isLt; omega
      rw [hempty, Finset.biUnion_empty]
    · set hn := Nat.succ_pos m
      set j := t.lastLen hn
      set t' := t.dropLast hn
      have hj_pos : 1 ≤ j := t.lastLen_pos hn
      have hj_le : j ≤ m + 1 := t.lastLen_le hn
      have hj_end : j ≤ endpointMaxLen 3 (m + 1) := t.lastLen_le_endpointMaxLen hn
      have hj4 : j ≤ 4 := hj_end.trans (endpointMaxLen_three_le_four (m + 1))
      have hval_lhs : (period3TilingEquivDoubleHexagon (m + 1) t).1 =
          (period3TilingEquivDoubleHexagon (m + 1 - j) t').1.map
              (Fin.castLEEmb (Nat.sub_le (m + 1) j)).sym2Map ∪
            doubleHexagonTerminalEdges (m + 1) j := by
        rw [period3TilingEquivDoubleHexagon_apply, period3TilingToDoubleHexagon_succ,
          doubleHexagonTilingStepEquiv_symm_apply, doubleHexagonAppendTerminal_val]
        rfl
      rw [hval_lhs, Finset.image_union, image_val_map_castLEEmb,
        doubleHexagonTerminalEdges_image_val hj_le hj4,
        ih (m + 1 - j) (Nat.sub_lt hn hj_pos) t']
      have ht_cast :
          RMTiling.cast (Nat.sub_add_cancel hj_le)
            (t'.appendLast hj_pos (by rw [Nat.sub_add_cancel hj_le]; exact hj_end)) = t :=
        RMTiling.appendLast_dropLast t hn
      conv_rhs =>
        rw [← ht_cast, biUnion_rmTileHexEdges_cast,
          biUnion_rmTileHexEdges_appendLast t' hj_pos
            (by rw [Nat.sub_add_cancel hj_le]; exact hj_end),
          Nat.sub_add_cancel hj_le]

end ExplicitBijection

/-! ### Concrete Small-n Witnesses -/

section SmallWitnesses

/-- Single-tile period-`3` RM-tiling of length `n` when `1 ≤ n ≤ endpointMaxLen 3 n`. -/
def singleRMTiling {n : ℕ} (hn1 : 1 ≤ n) (hnL : n ≤ endpointMaxLen 3 n) :
    RMTiling 3 n :=
  RMTiling.mk (Composition.single n hn1).toCompositionAsSet (by
    rw [isRMTiling_toCompositionAsSet_iff, isRotatingComposition_iff]
    intro i
    have hi0 : (i : ℕ) = 0 := by
      have hi := i.isLt
      simp only [Composition.single_length] at hi
      omega
    have hsz : (Composition.single n hn1).sizeUpTo ((i : ℕ) + 1) = n := by
      rw [hi0]; simpa using (Composition.single n hn1).sizeUpTo_length
    rw [Composition.single_blocksFun, hsz]; exact hnL)

/-- Definitional formula for the underlying `CompositionAsSet` of `singleRMTiling`. -/
theorem singleRMTiling_def {n : ℕ} (hn1 : 1 ≤ n) (hnL : n ≤ endpointMaxLen 3 n) :
    (singleRMTiling hn1 hnL).toCompositionAsSet =
      (Composition.single n hn1).toCompositionAsSet := rfl

/-- Simplification of `(singleRMTiling hn1 hnL).toCompositionAsSet`. -/
@[simp, grind =]
theorem singleRMTiling_toCompositionAsSet {n : ℕ} (hn1 : 1 ≤ n)
    (hnL : n ≤ endpointMaxLen 3 n) :
    (singleRMTiling hn1 hnL).toCompositionAsSet =
      (Composition.single n hn1).toCompositionAsSet := rfl

private lemma singleRMTiling_lastLen {m : ℕ} (hmL : m + 1 ≤ endpointMaxLen 3 (m + 1)) :
    (singleRMTiling (Nat.succ_pos m) hmL).lastLen (Nat.succ_pos m) = m + 1 := by
  rw [RMTiling.lastLen_eq_blocksFun, compositionAsSet_blocksFun_eq_getElem]
  simp

private lemma period3TilingToDoubleHexagon_eq_empty_of_zero {n : ℕ} (h0 : n = 0)
    (t : RMTiling 3 n) :
    (period3TilingToDoubleHexagon n t).1 = ∅ := by
  subst h0; rw [period3TilingToDoubleHexagon_zero, doubleHexagonTiling_default_val]

private lemma doubleHexagonAppendTerminal_val_eq_of_eq {m n j₁ j₂ : ℕ} (hj : j₁ = j₂)
    (hsub : n - j₁ = m) (hj1₁ : 1 ≤ j₁) (hj2₁ : j₁ ≤ min n (endpointMaxLen 3 n))
    (T₁ : DoubleHexagonTiling (n - j₁)) (T₂ : DoubleHexagonTiling m) (hT : T₁ ≍ T₂) :
    (doubleHexagonAppendTerminal hj1₁ hj2₁ T₁).1 =
      T₂.1.map (Fin.castLEEmb (by omega : m ≤ n)).sym2Map ∪
        doubleHexagonTerminalEdges n j₂ := by
  subst hj; subst hsub; cases hT; rfl

private lemma period3TilingEquivDoubleHexagon_singleRMTiling {m : ℕ}
    (hmL : m + 1 ≤ endpointMaxLen 3 (m + 1)) :
    (period3TilingEquivDoubleHexagon (m + 1) (singleRMTiling (Nat.succ_pos m) hmL)).1 =
      doubleHexagonTerminalEdges (m + 1) (m + 1) := by
  rw [period3TilingEquivDoubleHexagon_apply, period3TilingToDoubleHexagon_succ,
    doubleHexagonTilingStepEquiv_symm_apply, doubleHexagonAppendTerminal_val]
  dsimp only
  have hj := singleRMTiling_lastLen hmL
  have hpre :
      (period3TilingToDoubleHexagon (m + 1 - (singleRMTiling (Nat.succ_pos m) hmL).lastLen
          (Nat.succ_pos m))
        ((singleRMTiling (Nat.succ_pos m) hmL).dropLast (Nat.succ_pos m))).1 = ∅ :=
    period3TilingToDoubleHexagon_eq_empty_of_zero (by rw [hj]; omega) _
  rw [hpre, Finset.map_empty, Finset.empty_union, hj]

private lemma period3TilingEquivDoubleHexagon_appendLast {m j : ℕ} (t' : RMTiling 3 m)
    (hj1 : 1 ≤ j) (hj2 : j ≤ endpointMaxLen 3 (m + j)) :
    (period3TilingEquivDoubleHexagon (m + j) (t'.appendLast hj1 hj2)).1 =
      (period3TilingEquivDoubleHexagon m t').1.map (Fin.castLEEmb (Nat.le_add_right m j)).sym2Map ∪
        doubleHexagonTerminalEdges (m + j) j := by
  have hn : 1 ≤ m + j := by omega
  rw [period3TilingEquivDoubleHexagon_apply, period3TilingToDoubleHexagon_of_pos hn,
    doubleHexagonTilingStepEquiv_symm_apply]
  dsimp only
  have hlast : (t'.appendLast hj1 hj2).lastLen hn = j := RMTiling.lastLen_appendLast t' hj1 hj2
  have hdrop_eq : (t'.appendLast hj1 hj2).dropLast hn ≍ t' := by
    have h := RMTiling.dropLast_appendLast t' hj1 hj2
    have hcast : ∀ {a b : ℕ} (hab : a = b) (x : RMTiling 3 a), RMTiling.cast hab x ≍ x := by
      intro a b hab x; subst hab; rw [RMTiling.cast_rfl]
    exact (hcast _ _).symm.trans (heq_of_eq h)
  have hrec :
      period3TilingToDoubleHexagon (m + j - (t'.appendLast hj1 hj2).lastLen hn)
          ((t'.appendLast hj1 hj2).dropLast hn) ≍
        period3TilingEquivDoubleHexagon m t' :=
    period3TilingToDoubleHexagon_heq (by rw [hlast]; omega) hdrop_eq
  exact doubleHexagonAppendTerminal_val_eq_of_eq hlast (by rw [hlast]; omega)
    ((t'.appendLast hj1 hj2).lastLen_pos hn) ((t'.appendLast hj1 hj2).lastLen_le_min hn) _
    (period3TilingEquivDoubleHexagon m t') hrec

/-- Small-`n` witness at `n = 1`: the single tile `[1]` maps to `∅`, matching `rmTileHexEdges 1 1`.
-/
theorem period3TilingEquivDoubleHexagon_witness_one :
    let t := singleRMTiling (n := 1) (by decide) (by simp)
    (period3TilingEquivDoubleHexagon 1 t).1 = ∅ ∧
      (period3TilingEquivDoubleHexagon 1 t).1.image (Sym2.map Fin.val) = rmTileHexEdges 1 1 := by
  intro t
  have h1 : (period3TilingEquivDoubleHexagon 1 t).1 = ∅ := by
    rw [period3TilingEquivDoubleHexagon_singleRMTiling, doubleHexagonTerminalEdges_one]
  refine ⟨h1, ?_⟩
  rw [h1, Finset.image_empty, rmTileHexEdges_one]

/-- Small-`n` witness at `n = 2`: the single length-`2` tile `[2]` maps to `{s(0, 1)}`, matching
`rmTileHexEdges 2 2`. -/
theorem period3TilingEquivDoubleHexagon_witness_two :
    let t := singleRMTiling (n := 2) (by decide) (by simp)
    (period3TilingEquivDoubleHexagon 2 t).1 = {s(0, 1)} ∧
      (period3TilingEquivDoubleHexagon 2 t).1.image (Sym2.map Fin.val) = rmTileHexEdges 2 2 := by
  intro t
  have h2 : (period3TilingEquivDoubleHexagon 2 t).1 = {s(0, 1)} := by
    rw [period3TilingEquivDoubleHexagon_singleRMTiling, doubleHexagonTerminalEdges_two 2 le_rfl]
    rfl
  refine ⟨h2, ?_⟩
  rw [h2, Finset.image_singleton, Sym2.map_mk, rmTileHexEdges_two]; rfl

/-- Small-`n` witness at `n = 3`: the single length-`3` tile `[3]` maps bijectively to `{s(0, 2)}`,
matching `rmTileHexEdges 3 3`. -/
theorem period3TilingEquivDoubleHexagon_witness_three :
    let t := singleRMTiling (n := 3) (by decide) (by simp)
    let T := period3TilingEquivDoubleHexagon 3 t
    T.1 = {s(0, 2)} ∧
      T.1.image (Sym2.map Fin.val) = rmTileHexEdges 3 3 ∧
      (period3TilingEquivDoubleHexagon 3).symm T = t := by
  intro t T
  have h3 : T.1 = {s(0, 2)} := by
    change (period3TilingEquivDoubleHexagon 3 t).1 = {s(0, 2)}
    rw [period3TilingEquivDoubleHexagon_singleRMTiling, doubleHexagonTerminalEdges_three 3 le_rfl]
    rfl
  refine ⟨h3, ?_, (period3TilingEquivDoubleHexagon 3).symm_apply_apply t⟩
  rw [h3, Finset.image_singleton, Sym2.map_mk, rmTileHexEdges_three]; rfl

/-- Small-`n` witness at `n = 4`: the single length-`4` tile `[4]` maps bijectively to
`{s(0, 2), s(1, 3)}`, matching `rmTileHexEdges 4 4`. -/
theorem period3TilingEquivDoubleHexagon_witness_four :
    let t := singleRMTiling (n := 4) (by decide) (by simp)
    let T := period3TilingEquivDoubleHexagon 4 t
    T.1 = {s(0, 2), s(1, 3)} ∧
      T.1.image (Sym2.map Fin.val) = rmTileHexEdges 4 4 ∧
      (period3TilingEquivDoubleHexagon 4).symm T = t := by
  intro t T
  have h4 : T.1 = {s(0, 2), s(1, 3)} := by
    change (period3TilingEquivDoubleHexagon 4 t).1 = {s(0, 2), s(1, 3)}
    rw [period3TilingEquivDoubleHexagon_singleRMTiling, doubleHexagonTerminalEdges_four 4 le_rfl]
    rfl
  refine ⟨h4, ?_, (period3TilingEquivDoubleHexagon 4).symm_apply_apply t⟩
  rw [h4, Finset.image_insert, Finset.image_singleton, Sym2.map_mk, Sym2.map_mk,
    rmTileHexEdges_four]
  rfl

/-- Small-`n` witness at `n = 4` for the two-tile decomposition `[1, 3]`: a length-`1` tile at
`s = 1` followed by a length-`3` tile at `s = 4` maps to `{s(1, 3)}`, matching
`rmTileHexEdges 1 1 ∪ rmTileHexEdges 4 3`. -/
theorem period3TilingEquivDoubleHexagon_witness_one_three :
    let t := (singleRMTiling (n := 1) (by decide) (by simp)).appendLast (j := 3)
      (by decide) (by simp)
    (period3TilingEquivDoubleHexagon 4 t).1 = {s(1, 3)} ∧
      (period3TilingEquivDoubleHexagon 4 t).1.image (Sym2.map Fin.val) =
        rmTileHexEdges 1 1 ∪ rmTileHexEdges 4 3 := by
  intro t
  have hres : (period3TilingEquivDoubleHexagon (1 + 3) t).1 = {s(1, 3)} := by
    rw [period3TilingEquivDoubleHexagon_appendLast, period3TilingEquivDoubleHexagon_witness_one.1,
      Finset.map_empty, Finset.empty_union, doubleHexagonTerminalEdges_three 4 (by decide)]
    rfl
  refine ⟨hres, ?_⟩
  rw [hres, Finset.image_singleton, Sym2.map_mk, rmTileHexEdges_one, rmTileHexEdges_three,
    Finset.empty_union]
  rfl

/-- Small-`n` witness at `n = 4` for the two-tile decomposition `[3, 1]`: a length-`3` tile at
`s = 3` followed by a length-`1` tile at `s = 4` maps to `{s(0, 2)}`, matching
`rmTileHexEdges 3 3 ∪ rmTileHexEdges 4 1`. -/
theorem period3TilingEquivDoubleHexagon_witness_three_one :
    let t := (singleRMTiling (n := 3) (by decide) (by simp)).appendLast (j := 1)
      (by decide) (by simp)
    (period3TilingEquivDoubleHexagon 4 t).1 = {s(0, 2)} ∧
      (period3TilingEquivDoubleHexagon 4 t).1.image (Sym2.map Fin.val) =
        rmTileHexEdges 3 3 ∪ rmTileHexEdges 4 1 := by
  intro t
  have hres : (period3TilingEquivDoubleHexagon (3 + 1) t).1 = {s(0, 2)} := by
    rw [period3TilingEquivDoubleHexagon_appendLast,
      period3TilingEquivDoubleHexagon_witness_three.1,
      doubleHexagonTerminalEdges_one, Finset.union_empty, Finset.map_singleton]
    rfl
  refine ⟨hres, ?_⟩
  rw [hres, Finset.image_singleton, Sym2.map_mk, rmTileHexEdges_three, rmTileHexEdges_one,
    Finset.union_empty]
  rfl

end SmallWitnesses

end Papers.arxiv_2609_12569.RotatingMemoryFib
