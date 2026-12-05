module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Close
public import Papers.arxiv_2609_31549.Sharpness

/-!
# Proper `2`-Colorability of Shift-Chains (`r ≥ 4`), Question 9.5, and Figure 2 Witness

Proves the main theorem of the paper: every `r`-shift-chain of
uniformity `r ≥ 4` over an arbitrary linear order `V` (with zero finiteness restriction on `V`) is
properly `2`-colorable, resolving Pálvölgyi's Question 9.5
affirmatively with optimal threshold `r₀ = 4`. Also formalizes the complete `10`-vertex, `5`-edge
Figure 2 witness exercising all three stages of the algorithm.

## Main declarations

- **Main Theorem**:
  - `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isTwoColorable_fin_four`: proper
    `2`-colorability of finite `4`-shift-chains on `Fin n`.
  - `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isTwoColorable_four`,
    `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isTwoColorable`,
    `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isColorable_two`: proper `2`-colorability of
    all `r`-shift-chains (`4 ≤ r`) on `Hypergraph V` over any linear order `V`.
  - `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isTwoColorable`,
    `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isColorable_two`: proper `2`-colorability
    of all `r`-shift-chains (`4 ≤ r`) on `TauCeti.UniformHypergraph r V`.
- **Pálvölgyi's Question 9.5 and threshold optimality**:
  - `Papers.arxiv_2609_31549.exists_shiftChain_twoColorable_threshold`: affirmative existence
    of `r₀ = 4` answering Question 9.5.
  - `Papers.arxiv_2609_31549.forall_shiftChain_isTwoColorable_iff_four_le`: sharp
    characterization showing `4 ≤ r₀` is both necessary and sufficient.
- **Figure 2 end-to-end three-stage witness**:
  - `Papers.arxiv_2609_31549.figTwoShiftChain`,
    `Papers.arxiv_2609_31549.isShiftChain_figTwoShiftChain`,
    `Papers.arxiv_2609_31549.figTwoShiftChain_three_stage_witness`: explicit `Fin 10`
    `4`-shift-chain witness verifying Stage 1 (`greedyStepCount = 3` and `(3, 4)`-edge),
    Stage 2 (`retreatStepCount = 1` and `(2, 3)`-edge), and Stage 3 (`closeStepCount = 1`,
    `finalInsertedSwitches = {wallAfter 5}`, and proper `2`-coloring).

## Source correspondence

Coverage of `main.tex`:
- Pálvölgyi's Question 9.5 and Main Theorem:
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isTwoColorable_fin_four`,
  `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isTwoColorable_four`,
  `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isTwoColorable`,
  `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isColorable_two`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isTwoColorable`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isColorable_two`,
  `Papers.arxiv_2609_31549.exists_shiftChain_twoColorable_threshold`,
  `Papers.arxiv_2609_31549.forall_shiftChain_isTwoColorable_iff_four_le`.
- Figure 2:
  `Papers.arxiv_2609_31549.figTwoShiftChain`,
  `Papers.arxiv_2609_31549.isShiftChain_figTwoShiftChain`,
  `Papers.arxiv_2609_31549.figTwoShiftChain_three_stage_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31549

open Hypergraph
open TauCeti (UniformHypergraph)
open scoped Finset

/-! ### Main Theorem: `2`-colorability (`r ≥ 4`) -/

namespace UniformChain

/-- **Main Theorem (`\label{thm:shift_chain_2col}`, finite `4`-uniform case).** Every finite
`4`-shift-chain `H : TauCeti.UniformHypergraph 4 (Fin n)` is properly `2`-colorable via
`finalColoring hH`. -/
theorem IsShiftChain.isTwoColorable_fin_four {n : ℕ} {H : UniformHypergraph 4 (Fin n)}
    (hH : IsShiftChain H) : H.toHypergraph.IsTwoColorable :=
  ⟨finalColoring hH, isProperColoring_finalColoring hH⟩

end UniformChain

namespace SetChain

/-- **Main Theorem (`\label{thm:shift_chain_2col}`, general `4`-uniform case).** Every
`4`-shift-chain `H : Hypergraph V` over an arbitrary linear order `V` is properly
`2`-colorable. -/
theorem IsShiftChain.isTwoColorable_four {V : Type*} [LinearOrder V] {H : Hypergraph V}
    (hH : IsShiftChain H 4) : H.IsTwoColorable :=
  isTwoColorable_of_forall_fin (fun _ _ _ hH₀ ↦ hH₀.isTwoColorable_fin_four) hH

/-- **Main Theorem (`\label{thm:shift_chain_2col}`, `Hypergraph` carrier).** Every
`r`-shift-chain `H : Hypergraph V` of uniformity `4 ≤ r` over an arbitrary linear order `V` is
properly `2`-colorable. -/
theorem IsShiftChain.isTwoColorable {V : Type*} [LinearOrder V] {H : Hypergraph V} {r : ℕ}
    (hH : IsShiftChain H r) (hr : 4 ≤ r) : H.IsTwoColorable :=
  hH.isTwoColorable_of_le hr fun _ h₀ ↦ h₀.isTwoColorable_four

/-- **Main Theorem (`\label{thm:shift_chain_2col}`, `IsColorable H 2` form).** Every
`r`-shift-chain `H : Hypergraph V` of uniformity `4 ≤ r` over an arbitrary linear order `V`
admits a proper `Fin 2`-coloring. -/
theorem IsShiftChain.isColorable_two {V : Type*} [LinearOrder V] {H : Hypergraph V} {r : ℕ}
    (hH : IsShiftChain H r) (hr : 4 ≤ r) : IsColorable H 2 :=
  isColorable_two_iff_isTwoColorable.mpr (hH.isTwoColorable hr)

end SetChain

namespace UniformChain

/-- **Main Theorem (`\label{thm:shift_chain_2col}`, `TauCeti.UniformHypergraph` carrier).**
Every `r`-shift-chain `H : TauCeti.UniformHypergraph r V` of uniformity `4 ≤ r` over an arbitrary
linear order `V` is properly `2`-colorable. -/
theorem IsShiftChain.isTwoColorable {V : Type*} [LinearOrder V] {r : ℕ}
    {H : UniformHypergraph r V} (hH : IsShiftChain H) (hr : 4 ≤ r) :
    H.toHypergraph.IsTwoColorable :=
  (isShiftChain_toHypergraph_iff.mpr hH).isTwoColorable hr

/-- **Main Theorem (`\label{thm:shift_chain_2col}`, `UniformHypergraph` `IsColorable 2` form).**
Every `r`-shift-chain `H : TauCeti.UniformHypergraph r V` of uniformity `4 ≤ r` over an arbitrary
linear order `V` admits a proper `Fin 2`-coloring. -/
theorem IsShiftChain.isColorable_two {V : Type*} [LinearOrder V] {r : ℕ}
    {H : UniformHypergraph r V} (hH : IsShiftChain H) (hr : 4 ≤ r) :
    IsColorable H.toHypergraph 2 :=
  isColorable_two_iff_isTwoColorable.mpr (hH.isTwoColorable hr)

end UniformChain

/-! ### Affirmative resolution of Question 9.5 and sharpness -/

universe u

/-- **Affirmative answer to Pálvölgyi's Question 9.5.** There
exists `r₀ : ℕ` (witnessed by `r₀ = 4`) such that for every `r ≥ r₀`, every `r`-shift-chain
over any linear order `V : Type u` is properly `2`-colorable. -/
theorem exists_shiftChain_twoColorable_threshold :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ {V : Type u} [LinearOrder V] {H : Hypergraph V},
      SetChain.IsShiftChain H r → H.IsTwoColorable :=
  ⟨4, fun _ hr _ _ _ hH ↦ hH.isTwoColorable hr⟩

/-- **Optimality of the uniformity threshold `r₀ = 4`.** Every
`r`-shift-chain of uniformity `r ≥ r₀` is properly `2`-colorable if and only if `4 ≤ r₀`. -/
theorem forall_shiftChain_isTwoColorable_iff_four_le {r₀ : ℕ} :
    (∀ r ≥ r₀, ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      UniformChain.IsShiftChain H → H.toHypergraph.IsTwoColorable) ↔ 4 ≤ r₀ := by
  refine ⟨fun h ↦ ?_, fun hr₀ r hr n H hH ↦ hH.isTwoColorable (hr₀.trans hr)⟩
  by_contra hlt
  exact UniformChain.not_isTwoColorable_smithNineVertexShiftChain
    (h 3 (by omega) 9 UniformChain.smithNineVertexShiftChain
      UniformChain.isShiftChain_smithNineVertexShiftChain)

/-! ### Figure 2 end-to-end three-stage algorithm witness -/

section FigureTwoWitness

private lemma card_quad_lt {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    #({a, b, c, d} : Finset (Fin n)) = 4 := by
  rw [Finset.card_insert_of_notMem
      (by simp [ne_of_lt hab, ne_of_lt (hab.trans hbc), ne_of_lt ((hab.trans hbc).trans hcd)]),
    Finset.card_insert_of_notMem (by simp [ne_of_lt hbc, ne_of_lt (hbc.trans hcd)]),
    Finset.card_pair (ne_of_lt hcd)]

private lemma orderEmbOfFin_quad_apply {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hc4 : #({a, b, c, d} : Finset (Fin n)) = 4) (i : Fin 4) :
    ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hc4 i =
      match i with | 0 => a | 1 => b | 2 => c | 3 => d := by
  let g : Fin 4 → Fin n := fun | 0 => a | 1 => b | 2 => c | 3 => d
  have hg : g = ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hc4 :=
    Finset.orderEmbOfFin_unique hc4 (fun k ↦ by fin_cases k <;> simp [g]) fun j k hjk ↦ by
      fin_cases j <;> fin_cases k <;>
        simp_all [g, hab.trans hbc, hbc.trans hcd, (hab.trans hbc).trans hcd]
  exact (congrFun hg i).symm

private lemma edgeLt_quad_lt {n : ℕ} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin n}
    (hab₁ : a₁ < b₁) (hbc₁ : b₁ < c₁) (hcd₁ : c₁ < d₁)
    (hab₂ : a₂ < b₂) (hbc₂ : b₂ < c₂) (hcd₂ : c₂ < d₂)
    (hc₁ : #({a₁, b₁, c₁, d₁} : Finset (Fin n)) = 4)
    (hc₂ : #({a₂, b₂, c₂, d₂} : Finset (Fin n)) = 4)
    (hle : a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂ ∧ d₁ ≤ d₂)
    (hlt : a₁ < a₂ ∨ b₁ < b₂ ∨ c₁ < c₂ ∨ d₁ < d₂) :
    UniformChain.EdgeLt ({a₁, b₁, c₁, d₁} : Finset (Fin n)) {a₂, b₂, c₂, d₂} hc₁ hc₂ := by
  rw [UniformChain.edgeLt_iff_edgeLe_and_exists_lt]
  have h1 := orderEmbOfFin_quad_apply hab₁ hbc₁ hcd₁ hc₁
  have h2 := orderEmbOfFin_quad_apply hab₂ hbc₂ hcd₂ hc₂
  refine ⟨UniformChain.edgeLe_iff.mpr fun i ↦ match i with
      | 0 => by simpa [h1 0, h2 0] using hle.1
      | 1 => by simpa [h1 1, h2 1] using hle.2.1
      | 2 => by simpa [h1 2, h2 2] using hle.2.2.1
      | 3 => by simpa [h1 3, h2 3] using hle.2.2.2, ?_⟩
  rcases hlt with ha | hb | hc | hd
  exacts [⟨0, by simpa [h1 0, h2 0] using ha⟩, ⟨1, by simpa [h1 1, h2 1] using hb⟩,
    ⟨2, by simpa [h1 2, h2 2] using hc⟩, ⟨3, by simpa [h1 3, h2 3] using hd⟩]

private def figTwoEdgeVec : Fin 5 → Finset (Fin 10)
  | 0 => {0, 1, 2, 3}
  | 1 => {1, 2, 5, 6}
  | 2 => {3, 4, 5, 6}
  | 3 => {3, 4, 5, 9}
  | 4 => {6, 7, 8, 9}

private lemma figTwoEdgeVec_card (i : Fin 5) : #(figTwoEdgeVec i) = 4 := by
  fin_cases i <;> exact card_quad_lt (by decide) (by decide) (by decide)

private lemma figTwoEdgeVec_step (k : Fin 4) :
    UniformChain.EdgeLt (figTwoEdgeVec ⟨k.1, by omega⟩) (figTwoEdgeVec ⟨k.1 + 1, by omega⟩)
      (figTwoEdgeVec_card _) (figTwoEdgeVec_card _) := by
  fin_cases k <;>
    exact edgeLt_quad_lt (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ (by decide) (by decide)

private lemma figTwoEdgeVec_strictMono {i j : Fin 5} (hij : i < j) :
    UniformChain.EdgeLt (figTwoEdgeVec i) (figTwoEdgeVec j)
      (figTwoEdgeVec_card i) (figTwoEdgeVec_card j) := by
  obtain ⟨b, hb⟩ := j
  induction b with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ m ih =>
    have hm : m < 5 := Nat.lt_of_succ_lt hb
    have hstep := figTwoEdgeVec_step ⟨m, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Fin.lt_def.mp hij) with hlt | heq
    · exact (ih hm (Fin.lt_def.mpr hlt)).trans hstep
    · obtain rfl : i = ⟨m, hm⟩ := Fin.ext heq; exact hstep

private lemma figTwoEdgeVec_injective : Function.Injective figTwoEdgeVec := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ((figTwoEdgeVec_strictMono hlt).ne hij).elim
  · rfl
  · exact ((figTwoEdgeVec_strictMono hgt).ne hij.symm).elim

/-- The `10`-vertex, `5`-edge `4`-shift-chain of Figure 2 (`\label{fig:algo_def}`, `0`-indexed
rendering of `{{1,2,3,4}, {2,3,6,7}, {4,5,6,7}, {4,5,6,10}, {7,8,9,10}}`). -/
@[expose]
def figTwoShiftChain : UniformHypergraph 4 (Fin 10) where
  edges := {{0, 1, 2, 3}, {1, 2, 5, 6}, {3, 4, 5, 6}, {3, 4, 5, 9}, {6, 7, 8, 9}}
  edge_card := fun e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      exact card_quad_lt (by decide) (by decide) (by decide)

lemma figTwoShiftChain_def :
    figTwoShiftChain.edges =
      {{0, 1, 2, 3}, {1, 2, 5, 6}, {3, 4, 5, 6}, {3, 4, 5, 9}, {6, 7, 8, 9}} := rfl

private lemma figTwoShiftChain_edges_eq_image :
    figTwoShiftChain.edges = Finset.univ.image figTwoEdgeVec := by
  ext e
  simp only [figTwoShiftChain_def, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [figTwoEdgeVec]⟩
  rintro (rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

@[simp]
theorem card_edges_figTwoShiftChain : #figTwoShiftChain.edges = 5 := by
  rw [figTwoShiftChain_edges_eq_image, Finset.card_image_of_injective _ figTwoEdgeVec_injective,
    Finset.card_univ, Fintype.card_fin]

/-- `figTwoShiftChain` is a `4`-shift-chain. -/
theorem isShiftChain_figTwoShiftChain : UniformChain.IsShiftChain figTwoShiftChain := by
  rw [UniformChain.isShiftChain_iff]
  intro e he f hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (figTwoShiftChain_edges_eq_image ▸ he)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (figTwoShiftChain_edges_eq_image ▸ hf)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Or.inl (figTwoEdgeVec_strictMono hlt).edgeLe
  · exact Or.inl (UniformChain.EdgeLe.refl _ _)
  · exact Or.inr (figTwoEdgeVec_strictMono hgt).edgeLe

private lemma greedyWall_succ_eq_of_minEdge {n : ℕ}
    {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H) {i : ℕ}
    (hne : (edgesAfterWall H (greedyWall (by decide) hH i)).Nonempty)
    {e : Finset (Fin n)} (he : #e = 4)
    (hmin : hH.minEdge (edgesAfterWall H (greedyWall (by decide) hH i))
      (edgesAfterWall_subset_edges H _) hne = e) :
    greedyWall (by decide) hH (i + 1) = wallBefore (e.orderEmbOfFin he 3) := by
  have hob : ∀ {a b : Finset (Fin n)} (ha : #a = 4) (hb : #b = 4), a = b →
      a.orderEmbOfFin ha 3 = b.orderEmbOfFin hb 3 := by rintro a _ ha hb rfl; rfl
  rw [greedyWall_succ_def, dite_eq_left hne]
  exact congrArg wallBefore (hob _ he hmin)

private lemma retreatWall_succ_eq_of_maxEdge {n : ℕ}
    {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posTwoEdges H (retreatColoring H hH t)).Nonempty)
    {e : Finset (Fin n)} (he : #e = 4)
    (hmax : retreatActiveEdge H hH t hne = e) :
    retreatWall H hH (t + 1) = fun j ↦
      if j = retreatActiveIdx H hH t hne then wallBefore (e.orderEmbOfFin he 2)
      else retreatWall H hH t j := by
  have hob : ∀ {a b : Finset (Fin n)} (ha : #a = 4) (hb : #b = 4), a = b →
      a.orderEmbOfFin ha 2 = b.orderEmbOfFin hb 2 := by rintro a _ ha hb rfl; rfl
  rw [retreatWall_succ_of_nonempty H hH hne]
  ext j; split_ifs with hji
  · rw [hob (card_retreatActiveEdge H hH t hne) he hmax]
  · rfl

private lemma closeSwitches_succ_eq_of_minEdge {n : ℕ}
    {H : UniformHypergraph 4 (Fin n)} (hH : UniformChain.IsShiftChain H) {t : ℕ}
    (hne : (posOneEdges H (closeColoring H hH t)).Nonempty)
    {e : Finset (Fin n)} (he : #e = 4)
    (hmin : closeActiveEdge H hH t hne = e) :
    closeSwitches H hH (t + 1) =
      insert (wallAfter (e.orderEmbOfFin he 2)) (closeSwitches H hH t) := by
  have hob : ∀ {a b : Finset (Fin n)} (ha : #a = 4) (hb : #b = 4), a = b →
      a.orderEmbOfFin ha 2 = b.orderEmbOfFin hb 2 := by rintro a _ ha hb rfl; rfl
  rw [closeSwitches_succ_of_nonempty H hH hne, closeActiveWall_def,
    hob (card_closeActiveEdge H hH t hne) he hmin]

/-- **End-to-end three-stage witness on Figure 2.** On
`figTwoShiftChain`:
1. Stage 1 runs for `greedyStepCount = 3` steps and leaves `{3, 4, 5, 9}` as a monochromatic
   `(3, 4)`-edge (`p = 2`) in `greedyColoring`;
2. Stage 2 runs for `retreatStepCount = 1` step and leaves `{1, 2, 5, 6}` as a monochromatic
   `(2, 3)`-edge (`p = 1`) in `retreatFinalColoring`;
3. Stage 3 runs for `closeStepCount = 1` step, inserts `finalInsertedSwitches = {wallAfter 5}`,
   and terminates in the proper `2`-coloring `finalColoring isShiftChain_figTwoShiftChain`. -/
theorem figTwoShiftChain_three_stage_witness :
    let H := figTwoShiftChain
    let hH := isShiftChain_figTwoShiftChain
    greedyStepCount (by decide) hH = 3 ∧
      ({3, 4, 5, 9} : Finset (Fin 10)) ∈ monochromaticEdges H (greedyColoring (by decide) hH) ∧
      IsPosEdge H (greedyColoring (by decide) hH) 2 {3, 4, 5, 9} ∧
      retreatStepCount hH = 1 ∧
      ({1, 2, 5, 6} : Finset (Fin 10)) ∈ monochromaticEdges H (retreatFinalColoring hH) ∧
      IsPosEdge H (retreatFinalColoring hH) 1 {1, 2, 5, 6} ∧
      closeStepCount hH = 1 ∧
      finalInsertedSwitches hH = {wallAfter 5} ∧
      H.toHypergraph.IsProperColoring (finalColoring hH) := by
  intro H hH
  have hc₀ : #({0, 1, 2, 3} : Finset (Fin 10)) = 4 := by decide
  have hc₁ : #({1, 2, 5, 6} : Finset (Fin 10)) = 4 := by decide
  have hc₂ : #({3, 4, 5, 6} : Finset (Fin 10)) = 4 := by decide
  have hc₃ : #({3, 4, 5, 9} : Finset (Fin 10)) = 4 := by decide
  have hc₄ : #({6, 7, 8, 9} : Finset (Fin 10)) = 4 := by decide
  have hu₀ := orderEmbOfFin_quad_apply (a := (0 : Fin 10)) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) hc₀
  have hu₁ := orderEmbOfFin_quad_apply (a := (1 : Fin 10)) (b := 2) (c := 5) (d := 6)
    (by decide) (by decide) (by decide) hc₁
  have hu₂ := orderEmbOfFin_quad_apply (a := (3 : Fin 10)) (b := 4) (c := 5) (d := 6)
    (by decide) (by decide) (by decide) hc₂
  have hu₃ := orderEmbOfFin_quad_apply (a := (3 : Fin 10)) (b := 4) (c := 5) (d := 9)
    (by decide) (by decide) (by decide) hc₃
  have hu₄ := orderEmbOfFin_quad_apply (a := (6 : Fin 10)) (b := 7) (c := 8) (d := 9)
    (by decide) (by decide) (by decide) hc₄
  have hw0 : edgesAfterWall H (greedyWall (by decide) hH 0) = H.edges := by
    rw [greedyWall_zero]; exact edgesAfterWall_bot_of_one_le H (by decide)
  have hne0 : (edgesAfterWall H (greedyWall (by decide) hH 0)).Nonempty := by
    rw [hw0]; exact ⟨{0, 1, 2, 3}, by simp [H, figTwoShiftChain_def]⟩
  have hmin0 : hH.minEdge (edgesAfterWall H (greedyWall (by decide) hH 0))
      (edgesAfterWall_subset_edges H _) hne0 = {0, 1, 2, 3} := by
    symm
    refine hH.eq_minEdge_of_mem_of_le _ _ hne0 (by rw [hw0]; simp [H, figTwoShiftChain_def])
      fun g hg ↦ ?_
    rw [hw0, figTwoShiftChain_edges_eq_image] at hg
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact UniformChain.EdgeLe.refl _ _
    · exact (figTwoEdgeVec_strictMono (Fin.succ_pos k)).edgeLe
  have hx1 : greedyWall (by decide) hH 1 = wallBefore 3 :=
    (greedyWall_succ_eq_of_minEdge hH hne0 hc₀ hmin0).trans (congrArg wallBefore (hu₀ 3))
  have hw1 : edgesAfterWall H (greedyWall (by decide) hH 1) =
      {{3, 4, 5, 6}, {3, 4, 5, 9}, {6, 7, 8, 9}} := by
    rw [hx1, edgesAfterWall_def]; change figTwoShiftChain.edges.filter _ = _
    simp only [figTwoShiftChain_def, Finset.filter_insert, Finset.filter_singleton]; decide
  have hne1 : (edgesAfterWall H (greedyWall (by decide) hH 1)).Nonempty :=
    hw1.symm ▸ Finset.insert_nonempty _ _
  have hmin1 : hH.minEdge (edgesAfterWall H (greedyWall (by decide) hH 1))
      (edgesAfterWall_subset_edges H _) hne1 = {3, 4, 5, 6} := by
    symm
    refine hH.eq_minEdge_of_mem_of_le _ _ hne1 (by rw [hw1]; simp) fun g hg ↦ ?_
    rw [hw1] at hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    exacts [UniformChain.EdgeLe.refl _ _, (figTwoEdgeVec_step 2).edgeLe,
      ((figTwoEdgeVec_step 2).trans (figTwoEdgeVec_step 3)).edgeLe]
  have hx2 : greedyWall (by decide) hH 2 = wallBefore 6 :=
    (greedyWall_succ_eq_of_minEdge hH hne1 hc₂ hmin1).trans (congrArg wallBefore (hu₂ 3))
  have hw2 : edgesAfterWall H (greedyWall (by decide) hH 2) = {{6, 7, 8, 9}} := by
    rw [hx2, edgesAfterWall_def]; change figTwoShiftChain.edges.filter _ = _
    simp only [figTwoShiftChain_def, Finset.filter_insert, Finset.filter_singleton]; decide
  have hne2 : (edgesAfterWall H (greedyWall (by decide) hH 2)).Nonempty :=
    hw2.symm ▸ Finset.singleton_nonempty _
  have hmin2 : hH.minEdge (edgesAfterWall H (greedyWall (by decide) hH 2))
      (edgesAfterWall_subset_edges H _) hne2 = {6, 7, 8, 9} :=
    Finset.mem_singleton.mp (hw2.subset (hH.minEdge_mem _ _ hne2))
  have hx3 : greedyWall (by decide) hH 3 = wallBefore 9 :=
    (greedyWall_succ_eq_of_minEdge hH hne2 hc₄ hmin2).trans (congrArg wallBefore (hu₄ 3))
  have hw3 : edgesAfterWall H (greedyWall (by decide) hH 3) = ∅ := by
    rw [hx3, edgesAfterWall_def]; change figTwoShiftChain.edges.filter _ = _
    simp only [figTwoShiftChain_def, Finset.filter_insert, Finset.filter_singleton]; decide
  have hs : greedyStepCount (by decide) hH = 3 := le_antisymm
    ((edgesAfterWall_greedyWall_eq_empty_iff (by decide) hH).mp hw3)
    ((edgesAfterWall_greedyWall_nonempty_iff (by decide) hH).mp hne2)
  have hicc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hX : greedySwitches (by decide) hH = {wallBefore 3, wallBefore 6, wallBefore 9} := by
    rw [greedySwitches_def, hs, hicc, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, hx1, hx2, hx3]
  have hf34_mono : ({3, 4, 5, 9} : Finset (Fin 10)) ∈
      monochromaticEdges H (greedyColoring (by decide) hH) := by
    rw [mem_monochromaticEdges_iff, greedyColoring_def, hX, isMonochromatic_def]
    refine ⟨by simp [H, figTwoShiftChain_def], fun u hu v hv ↦ ?_⟩
    revert u v; decide
  have hf34_pos : IsPosEdge H (greedyColoring (by decide) hH) 2 {3, 4, 5, 9} :=
    isPosEdge_two_of_mem_mono_greedyColoring hH hf34_mono
  have hret0 : posTwoEdges H (retreatColoring H hH 0) = {{3, 4, 5, 9}} := by
    ext e; rw [retreatColoring_zero, mem_posTwoEdges_iff]
    refine ⟨fun he ↦ Finset.mem_singleton.mpr ?_, fun he ↦ Finset.mem_singleton.mp he ▸ hf34_pos⟩
    have hm := he.mem_edges; change e ∈ figTwoShiftChain.edges at hm
    simp only [figTwoShiftChain_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd he.isMonochromatic (by
      rw [greedyColoring_def, hX, isMonochromatic_def]; decide)
  have hret_ne0 : (posTwoEdges H (retreatColoring H hH 0)).Nonempty :=
    hret0.symm ▸ Finset.singleton_nonempty _
  have hret_e0 : retreatActiveEdge H hH 0 hret_ne0 = {3, 4, 5, 9} :=
    Finset.mem_singleton.mp (hret0.subset (retreatActiveEdge_mem_posTwoEdges H hH 0 hret_ne0))
  have hret_i0 : retreatActiveIdx H hH 0 hret_ne0 = 2 := by
    have hfilt : ((Finset.Icc 1 (greedyStepCount (by decide) hH)).filter
        fun j ↦ EdgeContainsWall (retreatActiveEdge H hH 0 hret_ne0) (retreatWall H hH 0 j)) =
        {2, 3} := by
      rw [hret_e0, hs, hicc]; ext j
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hj, hc⟩ ↦ ?_, ?_⟩
      · rcases hj with rfl | rfl | rfl
        · rw [retreatWall_zero, ite_eq_left (by omega : 1 ≤ greedyStepCount (by decide) hH),
            hx1] at hc
          exact absurd hc (by decide)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨by simp, ?_⟩
          rw [retreatWall_zero, ite_eq_left (by omega : 2 ≤ greedyStepCount (by decide) hH), hx2]
          decide
        · refine ⟨by simp, ?_⟩
          rw [retreatWall_zero, ite_eq_left (by omega : 3 ≤ greedyStepCount (by decide) hH), hx3]
          decide
    rw [retreatActiveIdx_def]
    refine le_antisymm (Finset.min'_le _ 2 (hfilt ▸ by simp)) ?_
    have hmem := hfilt.subset (Finset.min'_mem _ (retreatActiveIdx_nonempty H hH 0 hret_ne0))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h2 | h3 <;> omega
  have hy_step1 : retreatWall H hH 1 = fun j ↦
      if j = 2 then wallBefore 5 else retreatWall H hH 0 j := by
    rw [retreatWall_succ_eq_of_maxEdge hH hret_ne0 hc₃ hret_e0, hret_i0, hu₃ 2]
  have hY1 : retreatSwitches H hH 1 = {wallBefore 3, wallBefore 5, wallBefore 9} := by
    rw [retreatSwitches_def, hs, hicc, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, hy_step1]
    simp only [retreatWall_zero, hs, ite_true, show (1 : ℕ) ≠ 2 by decide, ite_false,
      show (3 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≤ 3 by decide,
      show (3 : ℕ) ≤ 3 by decide, hx1, hx3]
  have hret1 : posTwoEdges H (retreatColoring H hH 1) = ∅ := by
    rw [posTwoEdges_def, Finset.filter_eq_empty_iff]
    intro e he hpos; change e ∈ figTwoShiftChain.edges at he
    have hmono := hpos.isMonochromatic
    rw [retreatColoring_def, hY1, isMonochromatic_def] at hmono
    simp only [figTwoShiftChain_def, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact absurd hmono (by decide)
    · have hsw := hpos.hasPosition_of_mem (by
        rw [retreatColoring_def, hY1, edgeSwitches_coloringOfSwitches]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by decide⟩)
      have h0 : VertexLtWall (({1, 2, 5, 6} : Finset (Fin 10)).orderEmbOfFin hc₁ 2)
          (wallBefore 3) := hsw.1
      rw [hu₁ 2] at h0; exact absurd h0 (by decide)
    · exact absurd hmono (by decide)
    · exact absurd hmono (by decide)
    · exact absurd hmono (by decide)
  have ht1 : retreatStepCount hH = 1 := le_antisymm
    ((posTwoEdges_retreatColoring_eq_empty_iff hH).mp hret1)
    ((posTwoEdges_retreatColoring_nonempty_iff hH).mp hret_ne0)
  have hY : retreatFinalSwitches hH = {wallBefore 3, wallBefore 5, wallBefore 9} := by
    rw [retreatFinalSwitches_def, ht1, hY1]
  have hf23_mono : ({1, 2, 5, 6} : Finset (Fin 10)) ∈
      monochromaticEdges H (retreatFinalColoring hH) := by
    rw [mem_monochromaticEdges_iff, retreatFinalColoring_def, retreatColoring_def, ←
      retreatFinalSwitches_def, hY, isMonochromatic_def]
    refine ⟨by simp [H, figTwoShiftChain_def], fun u hu v hv ↦ ?_⟩
    revert u v; decide
  have hf23_pos : IsPosEdge H (retreatFinalColoring hH) 1 {1, 2, 5, 6} :=
    isPosEdge_one_of_mem_mono_retreatFinal hH hf23_mono
  have hcl0 : posOneEdges H (closeColoring H hH 0) = {{1, 2, 5, 6}} := by
    ext e; rw [closeColoring_zero, mem_posOneEdges_iff]
    refine ⟨fun he ↦ Finset.mem_singleton.mpr ?_, fun he ↦ Finset.mem_singleton.mp he ▸ hf23_pos⟩
    have hm := he.mem_edges; change e ∈ figTwoShiftChain.edges at hm
    simp only [figTwoShiftChain_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd he.isMonochromatic (by
      rw [retreatFinalColoring_def, retreatColoring_def, ← retreatFinalSwitches_def, hY,
        isMonochromatic_def]; decide)
  have hcl_ne0 : (posOneEdges H (closeColoring H hH 0)).Nonempty :=
    hcl0.symm ▸ Finset.singleton_nonempty _
  have hcl_e0 : closeActiveEdge H hH 0 hcl_ne0 = {1, 2, 5, 6} :=
    Finset.mem_singleton.mp (hcl0.subset (closeActiveEdge_mem_posOneEdges H hH 0 hcl_ne0))
  have hZ1 : closeSwitches H hH 1 = {wallAfter 5} := by
    rw [closeSwitches_succ_eq_of_minEdge hH hcl_ne0 hc₁ hcl_e0, closeSwitches_zero, hu₁ 2]; rfl
  have hcl1 : posOneEdges H (closeColoring H hH 1) = ∅ := by
    rw [posOneEdges_def, Finset.filter_eq_empty_iff]
    intro e he hpos; change e ∈ figTwoShiftChain.edges at he
    have hmono := hpos.isMonochromatic
    rw [closeColoring_def, hY, hZ1, isMonochromatic_def] at hmono
    simp only [figTwoShiftChain_def, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact absurd hmono (by decide)
  have ht2 : closeStepCount hH = 1 := le_antisymm
    ((posOneEdges_closeColoring_eq_empty_iff hH).mp hcl1)
    ((posOneEdges_closeColoring_nonempty_iff hH).mp hcl_ne0)
  have hZ : finalInsertedSwitches hH = {wallAfter 5} := by
    rw [finalInsertedSwitches_def, ht2, hZ1]
  exact ⟨hs, hf34_mono, hf34_pos, ht1, hf23_mono, hf23_pos, ht2, hZ,
    isProperColoring_finalColoring hH⟩

end FigureTwoWitness

end Papers.arxiv_2609_31549
