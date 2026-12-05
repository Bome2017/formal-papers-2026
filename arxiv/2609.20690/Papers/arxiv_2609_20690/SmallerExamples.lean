module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "A counterexample to the
   quantum Hedetniemi conjecture", arXiv:2609.20690, https://arxiv.org/abs/2609.20690v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20690.BaseGraph
public import Papers.arxiv_2609_20690.ProductColoring
public import Papers.arxiv_2609_20690.SmallOrbitsBase

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_20690.CStarPositivity
import Papers.arxiv_2609_20690.SmallCholesky0
import Papers.arxiv_2609_20690.SmallCholesky1
import Papers.arxiv_2609_20690.SmallCholesky2
import Papers.arxiv_2609_20690.SmallCholesky3

/-!
# Smaller Counterexamples on 788 Base Vertices (`arXiv:2609.20690`, Appendix `sec:smaller`)

Formalizes Appendix `sec:smaller` (`\label{sec:smaller}`, Table 1 `\label{tab:weights}`, lines
1390–1615) of
`arXiv:2609.20690`: `smallBaseGraph` ($F_0$), `smallG0` (`card_smallG0`), `smallH0`
(`card_smallH0`), `smallG0Prime` (`card_smallG0Prime`), `lem_small_certificate` (`smallM0`),
`smallPrimeMatrix`, `cor_smaller_G0`, `cor_smaller_G0Prime`, `cor_smaller`, `hedetniemi_fails_1184`.
Source discrepancies: None. -/

namespace Papers.arxiv_2609_20690
universe u
open scoped Finset Matrix

@[expose] public section
/-- Base blowup parameter `t₀ = 394` for the smaller counterexamples. -/
def smallT0 : ℕ := 394
/-- Base graph order `p₀ = 2 * t₀ = 788`. -/
def smallP0 : ℕ := 788
/-- Product color bound `c₀ = 3 * t₀ + 2 = 1184`. -/
def smallC0 : ℕ := 1184
/-- The `788`-vertex induced base graph `F₀` obtained from `baseGraph` via `smallCoord`. -/
def smallBaseGraph : SimpleGraph (Fin 788) := baseGraph.comap smallCoord
/-- Decidable adjacency instance for `smallBaseGraph`. -/
instance instDecidableRelSmallBaseGraphAdj : DecidableRel smallBaseGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (baseGraph.Adj (smallCoord u) (smallCoord v)))
/-- The distinguished vertex `v* ∈ Fin 788` with coordinate `ν_{v*} = 996`. -/
def smallVStar : Fin 788 := ⟨760, by decide⟩
/-- The lexicographic blowup `G₀ = F₀[K_{394}]`. -/
def smallG0 : SimpleGraph (Fin 788 × Fin 394) := smallBaseGraph.lexProd (⊤ : SimpleGraph (Fin 394))
/-- The gadget graph `H₀ = H_{394}`. -/
def smallH0 : SimpleGraph (GadgetVertex 394) := gadgetGraph 394
/-- Vertex subset of `G₀` obtained by deleting the `155` vertices `(v*, j)` with `239 ≤ j`. -/
def smallPrimeSet : Set (Fin 788 × Fin 394) := {p | ¬ (p.1 = smallVStar ∧ 239 ≤ p.2.val)}
/-- Decidable membership instance for `smallPrimeSet`. -/
instance instDecidablePredMemSmallPrimeSet : DecidablePred (· ∈ smallPrimeSet) :=
  fun p ↦ inferInstanceAs (Decidable (¬ (p.1 = smallVStar ∧ 239 ≤ p.2.val)))
/-- The `310317`-vertex induced subgraph `G'₀` of `G₀` on `smallPrimeSet`. -/
def smallG0Prime : SimpleGraph (↥smallPrimeSet) := smallG0.induce smallPrimeSet
/-- Increasing enumeration of `V₀ = {v ∈ [1024] : v / 16 ∉ smallI} \ {112..123}`. -/
def v0List' : List ℕ :=
  [1, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 31, 32,
   33, 35, 36, 37, 38, 39, 41, 43, 44, 45, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62,
   63].flatMap fun b ↦ if b == 7 then [124, 125, 126, 127] else (List.range 16).map (16 * b + ·)
/-- Lookup helper for Table 1 diagonal weights, returning `74` outside the table. -/
def lookupDiagWeight (k : ℕ) : List (ℕ × ℕ) → ℤ
  | [] => 74 | (a, w) :: rest => if a == k then (w : ℤ) else lookupDiagWeight k rest
/-- Table 1 exceptional coordinates `ν_v` and diagonal weights `w_v ≠ 74`. -/
def smallDiagWeightList : List (ℕ × ℕ) := [(26, 72), (185, 72), (193, 73), (291, 73), (349, 73),
  (351, 75), (587, 73), (663, 73), (785, 72), (868, 72), (932, 72), (964, 72), (992, 69),
  (994, 75), (996, 60), (998, 75), (1004, 73), (1006, 75), (1012, 72), (1019, 72)]
/-- Table 1 exceptional vertex indices `v ∈ Fin 788` and diagonal weights `w_v ≠ 74`. -/
def smallDiagExceptionIdx : List (ℕ × ℕ) := [(10, 72), (109, 72), (117, 73), (215, 73), (273, 73),
  (275, 75), (447, 73), (507, 73), (597, 72), (648, 72), (712, 72), (744, 72), (756, 69),
  (758, 75), (760, 60), (762, 75), (768, 73), (770, 75), (776, 72), (783, 72)]
/-- Diagonal congruence weight `w_u` (`74` outside Table 1) indexed by `u : Fin 788`. -/
def smallDiagWeight (u : Fin 788) : ℤ := lookupDiagWeight (smallCoord u).val smallDiagWeightList
/-- Fiber size `s_u` in `G'₀`: `239` at `smallVStar` and `394` elsewhere. -/
def smallFiberSize (u : Fin 788) : ℤ := if u = smallVStar then 239 else 394
/-- Integer `788 × 788` kernel matrix reconstructed from the equivariant blocks `kiBlock z`. -/
def smallKernelInt : Matrix (Fin 788) (Fin 788) ℤ := Matrix.of fun u v ↦ kiBlock (⟨u.val % 4,
  by omega⟩ ^^^ ⟨v.val % 4, by omega⟩) ⟨u.val / 4, by omega⟩ ⟨v.val / 4, by omega⟩
/-- Real `788 × 788` kernel matrix `smallKernel` for `F₀` and `G'₀`. -/
def smallKernel : Matrix (Fin 788) (Fin 788) ℝ := smallKernelInt.map Int.cast
/-- Congruence matrix `W` with `W u x = w_u` when `x.1.1 = u` and `0` otherwise. -/
def smallCongruenceMatrix : Matrix (Fin 788) (↥smallPrimeSet) ℝ :=
  Matrix.of fun u x ↦ if u = x.1.1 then (smallDiagWeight u : ℝ) else 0
/-- Positive-semidefinite certificate matrix `M̃ = Wᵀ * smallKernel * W` on `G'₀`. -/
def smallPrimeMatrix : Matrix (↥smallPrimeSet) (↥smallPrimeSet) ℝ :=
  smallCongruenceMatrixᵀ * smallKernel * smallCongruenceMatrix
/-- Bundled `1184`-color Hedetniemi counterexample statement on `(X, smallH0)`. -/
abbrev IsSmallerCounterexample {V : Type} (X : SimpleGraph V) : Prop :=
  ((X.tensorProd smallH0).Colorable 1184 ∧ (X.tensorProd smallH0).chromaticNumber ≤ 1184) ∧
  ((∀ {A : Type u} [CStarAlgebra A] [Nontrivial A] (P : V → Fin 1184 → A),
      ¬ IsCStarColoring X 1184 P) ∧ ¬ IsCStarColorable X 1184) ∧
  ((∀ {A : Type u} [CStarAlgebra A] [Nontrivial A] (P : GadgetVertex 394 → Fin 1184 → A),
      ¬ IsCStarColoring smallH0 1184 P) ∧ ¬ IsCStarColorable smallH0 1184 ∧
    cstarChromaticNumber smallH0 = 1185 ∧ quantumChromaticNumber smallH0 = 1185 ∧
    smallH0.chromaticNumber = 1185) ∧
  (∀ (π : ∀ {W : Type}, SimpleGraph W → ℕ∞),
    (∀ {W : Type} (Y : SimpleGraph W), cstarChromaticNumber Y ≤ π Y ∧ π Y ≤ Y.chromaticNumber) →
    π (X.tensorProd smallH0) ≤ 1184 ∧ (1184 : ℕ∞) < 1185 ∧ min (π X) (π smallH0) = 1185)
/-- Explicit `1184 < 1185` Hedetniemi failure for a graph invariant `π` on `(X, smallH0)`. -/
abbrev HedetniemiFails1184On (π : ∀ {W : Type}, SimpleGraph W → ℕ∞) {V : Type}
    (X : SimpleGraph V) : Prop := π (X.tensorProd smallH0) ≤ 1184 ∧
  min (π X) (π smallH0) = 1185 ∧ π (X.tensorProd smallH0) < min (π X) (π smallH0)
end
private lemma walk_comap_length {V W : Type*} {G : SimpleGraph W} (f : V → W) {a b : V}
    (p : (G.comap f).Walk a b) : (p.map (SimpleGraph.Hom.comap f G)).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]
private lemma khatBlockReal_all_psd (a : Fin 4) : (khatBlockReal a).PosSemidef := by
  fin_cases a <;> first | exact khatBlockReal_0_posSemidef | exact khatBlockReal_1_posSemidef |
    exact khatBlockReal_2_posSemidef | exact khatBlockReal_3_posSemidef
private lemma sum_eq_single_univ {n : ℕ} {α : Type*} [AddCommMonoid α] (w : Fin n) (f : Fin n → α)
    (hw : ∀ s, s ≠ w → f s = 0) : (∑ s : Fin n, f s) = f w :=
  Finset.sum_eq_single w (fun s _ hs ↦ hw s hs) fun hm ↦ absurd (Finset.mem_univ w) hm
public section
theorem smallBaseGraph_def : smallBaseGraph = baseGraph.comap smallCoord := rfl
@[simp, grind =] theorem smallBaseGraph_adj (u v : Fin 788) :
    smallBaseGraph.Adj u v ↔ baseGraph.Adj (smallCoord u) (smallCoord v) := Iff.rfl
@[simp, grind =] theorem mem_smallPrimeSet (p : Fin 788 × Fin 394) :
    p ∈ smallPrimeSet ↔ ¬ (p.1 = smallVStar ∧ 239 ≤ p.2.val) := Iff.rfl
theorem smallG0Prime_def : smallG0Prime = smallG0.induce smallPrimeSet := rfl
@[simp, grind =] theorem smallG0Prime_adj (x y : ↥smallPrimeSet) :
    smallG0Prime.Adj x y ↔ smallG0.Adj x.1 y.1 := Iff.rfl
theorem smallVStar_def : smallVStar = ⟨760, by decide⟩ := rfl
theorem smallG0_def : smallG0 = smallBaseGraph.lexProd (⊤ : SimpleGraph (Fin 394)) := rfl
theorem smallH0_def : smallH0 = gadgetGraph 394 := rfl
theorem smallDiagWeight_def (u : Fin 788) :
    smallDiagWeight u = lookupDiagWeight (smallCoord u).val smallDiagWeightList := rfl
theorem smallFiberSize_def (u : Fin 788) :
    smallFiberSize u = if u = smallVStar then 239 else 394 := rfl
theorem smallKernelInt_apply (u v : Fin 788) : smallKernelInt u v = kiBlock (⟨u.val % 4,
    by omega⟩ ^^^ ⟨v.val % 4, by omega⟩) ⟨u.val / 4, by omega⟩ ⟨v.val / 4, by omega⟩ := rfl
theorem smallKernel_def : smallKernel = smallKernelInt.map Int.cast := rfl
theorem smallKernel_apply (u v : Fin 788) : smallKernel u v = (smallKernelInt u v : ℝ) := rfl
theorem smallCongruenceMatrix_apply (u : Fin 788) (x : ↥smallPrimeSet) :
    smallCongruenceMatrix u x = if u = x.1.1 then (smallDiagWeight u : ℝ) else 0 := rfl
theorem smallPrimeMatrix_def : smallPrimeMatrix =
    smallCongruenceMatrixᵀ * smallKernel * smallCongruenceMatrix := rfl
theorem smallDiagExceptionIdx_lt : ∀ x ∈ smallDiagExceptionIdx.map Prod.fst, x < 788 := by decide
/-- `smallBaseGraph` has no closed walk of length `3` or `5`. -/
theorem smallBaseGraph_no_closed_walk_three_or_five (u : Fin 788) (w : smallBaseGraph.Walk u u) :
    w.length ≠ 3 ∧ w.length ≠ 5 := by
  have h := baseGraph_no_closed_walk_three_or_five (smallCoord u)
    (w.map (SimpleGraph.Hom.comap smallCoord baseGraph))
  exact ⟨fun h3 ↦ h.1 ((walk_comap_length (G := baseGraph) (⇑smallCoord) w).trans h3),
    fun h5 ↦ h.2 ((walk_comap_length (G := baseGraph) (⇑smallCoord) w).trans h5)⟩
/-- Exact vertex count `|V(G₀)| = 310472`. -/
theorem card_smallG0 : Fintype.card (Fin 788 × Fin 394) = 310472 := by simp
/-- Exact vertex count `|V(H₀)| = 934177`. -/
theorem card_smallH0 : Fintype.card (GadgetVertex 394) = 934177 := card_gadgetVertex 394
/-- Exact vertex count `|V(G'₀)| = 310317`. -/
theorem card_smallG0Prime : Fintype.card (↥smallPrimeSet) = 310317 := by
  let f : Fin 155 → Fin 788 × Fin 394 := fun k ↦ (smallVStar, ⟨239 + k.val, by omega⟩)
  let dropped : Finset (Fin 788 × Fin 394) := (Finset.univ : Finset (Fin 155)).map
    ⟨f, fun _ _ h ↦ Fin.ext <| by have := congrArg (·.2.val) h; dsimp [f] at this; omega⟩
  let e : ↥smallPrimeSet ≃ {p : Fin 788 × Fin 394 // p ∉ dropped} :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p, fun hm ↦ by
        rcases Finset.mem_map.mp hm with ⟨k, _, hk⟩
        have h2 : 239 + k.val = p.2.val := congrArg (·.2.val) hk
        exact hp ⟨(congrArg Prod.fst hk).symm, by omega⟩⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p, fun ⟨h1, h2⟩ ↦ hp <| Finset.mem_map.mpr
        ⟨⟨p.2.val - 239, by omega⟩, Finset.mem_univ _,
          Prod.ext h1.symm (Fin.ext (show 239 + (p.2.val - 239) = p.2.val by omega))⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin]
end
private def v0FilterPred (n : ℕ) : Bool :=
  !([0, 2, 4, 8, 23, 24, 30, 34, 40, 42, 46, 50, 53, 61].contains (n / 16)) && !(112 ≤ n && n ≤ 123)
private theorem v0List'_eq_filter : v0List' = (List.range 1024).filter v0FilterPred := by
  decide +kernel
private def checkV0Grouped : List ℕ → Bool
  | [] => true | a0 :: a1 :: a2 :: a3 :: rest => (a0 % 4 == 0) && (a1 == a0 + 1) &&
    (a2 == a0 + 2) && (a3 == a0 + 3) && checkV0Grouped rest
  | _ => false
private def checkV0Properties (v0 : List ℕ) : Bool :=
  (v0.length == 788) && checkV0Grouped v0 && (v0.getD 760 0 == 996) && (v0.zipIdx).all (fun (c, i) ↦
    lookupDiagWeight c smallDiagWeightList == lookupDiagWeight i smallDiagExceptionIdx) &&
  ((smallDiagExceptionIdx.map fun (idx, w) ↦ (v0.getD idx 0, w)) == smallDiagWeightList)
private theorem checkV0Properties_ok : checkV0Properties v0List' = true := by decide +kernel
private theorem v0List'_len : v0List'.length = 788 := by decide +kernel
private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
private lemma v0List'_mem_iff (n : ℕ) :
    n ∈ v0List' ↔ n < 1024 ∧ (n / 16) ∉ smallI ∧ ¬ (112 ≤ n ∧ n ≤ 123) := by
  have hI (k : ℕ) : k ∈ smallI ↔ k ∈ [0, 2, 4, 8, 23, 24, 30, 34, 40, 42, 46, 50, 53, 61] := by
    change k ∈ ({0, 2, 4, 8, 23, 24, 30, 34, 40, 42, 46, 50, 53, 61} : Finset ℕ) ↔ _; simp
  rw [v0List'_eq_filter, List.mem_filter, List.mem_range, v0FilterPred, Bool.and_eq_true,
    Bool.not_eq_true', Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, ← hI]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun h ↦ by simp [h] at h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
  by_cases ha : 112 ≤ n <;> by_cases hb : n ≤ 123 <;> simp [ha, hb] at h3 ⊢
private def v0Coord (u : Fin 788) : Fin 1024 :=
  have hu : u.val < v0List'.length := by rw [v0List'_len]; exact u.isLt
  ⟨v0List'.getD u.val 0, ((v0List'_mem_iff _).mp (by
    rw [getD_eq_getElem _ _ hu]; exact List.getElem_mem hu)).1⟩
private lemma v0Coord_strictMono : StrictMono v0Coord := fun u v huv ↦ by
  have hu : u.val < v0List'.length := by rw [v0List'_len]; exact u.isLt
  have hv : v.val < v0List'.length := by rw [v0List'_len]; exact v.isLt
  have hp : v0List'.Pairwise (· < ·) := by
    rw [v0List'_eq_filter]; exact List.pairwise_lt_range.filter v0FilterPred
  change v0List'.getD u.val 0 < v0List'.getD v.val 0
  rw [getD_eq_getElem _ _ hu, getD_eq_getElem _ _ hv]
  exact (List.pairwise_iff_getElem.mp hp) u.val v.val hu hv huv
private lemma v0Coord_mem_iff (v : Fin 1024) :
    (∃ u : Fin 788, v0Coord u = v) ↔ (v.val / 16) ∉ smallI ∧ ¬ (112 ≤ v.val ∧ v.val ≤ 123) := by
  refine ⟨fun ⟨u, h⟩ ↦ ?_, fun ⟨hI, hband⟩ ↦ ?_⟩
  · subst h; have hu : u.val < v0List'.length := by rw [v0List'_len]; exact u.isLt
    exact ((v0List'_mem_iff _).mp (by
      change v0List'.getD u.val 0 ∈ v0List'
      rw [getD_eq_getElem _ _ hu]; exact List.getElem_mem hu)).2
  · obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp ((v0List'_mem_iff v.val).mpr ⟨v.isLt, hI, hband⟩)
    exact ⟨⟨i, by rw [← v0List'_len]; exact hi⟩,
      Fin.ext (by change v0List'.getD i 0 = v.val; rwa [getD_eq_getElem _ _ hi])⟩
private lemma list_attach_map_eq {α β : Type*} (l : List α) {P : α → Prop}
    (f : ∀ x, P x → β) (g : α → β) (h : ∀ x hx, f x hx = g x) (hp : ∀ x ∈ l, P x) :
    (l.attachWith P hp).map (fun p ↦ f p.1 p.2) = l.map g := by
  induction l with | nil => rfl | cons a rest ih =>
    exact congrArg₂ (· :: ·) (h a (hp a List.mem_cons_self))
      (ih fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))
public section
/-- `smallCoord u` agrees elementwise with `v0List'`. -/
theorem smallCoord_eq_v0List' (u : Fin 788) : (smallCoord u).val = v0List'.getD u.val 0 := by
  have aux {f' g' : Fin 788 → Fin 1024} (hf' : StrictMono f') (hg' : StrictMono g')
      (hr' : ∀ y, (∃ u, f' u = y) ↔ ∃ v, g' v = y) {k : ℕ} (hk : k < 788)
      (ih : ∀ j (hj : j < k), f' ⟨j, hj.trans hk⟩ = g' ⟨j, hj.trans hk⟩)
      (hlt : f' ⟨k, hk⟩ < g' ⟨k, hk⟩) : False := by
    obtain ⟨j, hj⟩ := (hr' (f' ⟨k, hk⟩)).mp ⟨⟨k, hk⟩, rfl⟩
    have hjk : j.val < k := hg'.lt_iff_lt.mp (hj.symm ▸ hlt)
    exact Nat.ne_of_lt hjk (congrArg Fin.val (hf'.injective ((ih j.val hjk).trans hj)))
  have hr (v : Fin 1024) := (smallCoord_mem_iff v).trans (v0Coord_mem_iff v).symm
  have heq : ∀ w : Fin 788, smallCoord w = v0Coord w := fun ⟨k, hk⟩ ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
    rcases lt_trichotomy (smallCoord ⟨k, hk⟩) (v0Coord ⟨k, hk⟩) with h1 | h2 | h3
    · exact (aux smallCoord_strictMono v0Coord_strictMono hr hk
        (fun j hj ↦ ih j hj (hj.trans hk)) h1).elim
    · exact h2
    · exact (aux v0Coord_strictMono smallCoord_strictMono (fun y ↦ (hr y).symm) hk
        (fun j hj ↦ (ih j hj (hj.trans hk)).symm) h3).elim
  exact congrArg Fin.val (heq u)
/-- The coordinate of `smallVStar` (`⟨760, _⟩`) is `996`. -/
theorem smallCoord_smallVStar : smallCoord smallVStar = ⟨996, by decide⟩ :=
  Fin.ext <| by rw [smallCoord_eq_v0List']; decide +kernel
/-- The `20` indices `[10, 109, ..., 783]` map under `smallCoord` to the Table 1 coordinates. -/
theorem smallCoord_table1_exceptions :
    (smallDiagExceptionIdx.attach.map fun p ↦
      ((smallCoord ⟨p.1.1, smallDiagExceptionIdx_lt p.1.1 (List.mem_map_of_mem p.2)⟩).val,
        p.1.2)) = smallDiagWeightList := by
  have hc := checkV0Properties_ok; simp only [checkV0Properties, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.2]; exact list_attach_map_eq smallDiagExceptionIdx
    (fun (p : ℕ × ℕ) (hp : p ∈ smallDiagExceptionIdx) ↦
      ((smallCoord ⟨p.1, smallDiagExceptionIdx_lt p.1 (List.mem_map_of_mem hp)⟩).val, p.2))
    (fun x ↦ (v0List'.getD x.1 0, x.2)) (fun p hp ↦ Prod.ext (smallCoord_eq_v0List'
      ⟨p.1, smallDiagExceptionIdx_lt p.1 (List.mem_map_of_mem hp)⟩) rfl) (fun _ h ↦ h)
/-- Index-based characterization of `smallDiagWeight u`. -/
theorem smallDiagWeight_eq_lookupIdx (u : Fin 788) :
    smallDiagWeight u = lookupDiagWeight u.val smallDiagExceptionIdx := by
  rw [smallDiagWeight_def, smallCoord_eq_v0List']; have h := checkV0Properties_ok
  simp only [checkV0Properties, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hu : u.val < v0List'.length := by rw [v0List'_len]; exact u.isLt
  have heq := h.1.2 (v0List'[u.val], u.val)
    (List.mem_iff_getElem.mpr ⟨u.val, by simp [hu], by simp⟩)
  rwa [getD_eq_getElem _ _ hu]
end
private def sumPairs' : List (ℕ × ℤ) → ℤ | [] => 0 | (_, v) :: rest => v + sumPairs' rest
private lemma sumPairs'_eq : ∀ r, sumPairs' r = sumPairs r
  | [] => by rw [sumPairs_nil]; rfl | (_, _) :: rest => by simp [sumPairs', sumPairs'_eq rest]
private lemma sum_fin_eq_list_range {n : ℕ} (f : ℕ → ℤ) :
    (∑ i : Fin n, f i.val) = ((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]; induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
private def smallStepsMask : ℕ := smallBaseStepsList.foldl (fun acc x ↦ acc ||| (1 <<< x)) 0
private def cosetList' : List ℕ := (List.range 197).map fun i ↦ v0List'.getD (4 * i) 0
private theorem cosetList'_getD {i : ℕ} (hi : i < 197) : cosetList'.getD i 0 =
    v0List'.getD (4 * i) 0 := by
  rw [getD_eq_getElem _ _ (by simp [cosetList', hi])]; simp [cosetList']
private theorem smallStepsMask_spec :
    ∀ d < 1024, smallStepsMask.testBit d = true → d ∈ smallBaseStepsList := by
  have h : (List.range 1024).all (fun d ↦ !smallStepsMask.testBit d ||
      smallBaseStepsList.contains d) = true := by decide +kernel
  intro d hd ht; have h1 := (List.all_eq_true.mp h) d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h1
  rcases h1 with hf | hm <;> [exact absurd ht (by simp [hf]); exact hm]
private def checkTableOk (z : ℕ) (tbl : List (List (ℕ × ℤ))) : Bool :=
  (tbl.length == 197) && (tbl.zipIdx).all fun (r, i) ↦ validSparseRowFrom 0 r &&
    r.all fun (j, v) ↦ (v == 0) || (i == j && z == 0) ||
      let d := (cosetList'.getD i 0) ^^^ (cosetList'.getD j 0 + z)
      (d < 1024) && smallStepsMask.testBit d
private def primeBaseSW : ℤ := 394 * 74
private def primeBaseSW2 : ℤ := 394 * 74 * 74
private def primeSW (u w : ℤ) : ℤ := (if u == 760 then 239 else 394) * w
private def primeSW2 (u w : ℤ) : ℤ := (if u == 760 then 239 else 394) * w * w
private def kiRowSumNat (u : ℕ) : ℤ := sumPairs' ((decodeKiTable 0).getD (u / 4) []) +
  sumPairs' ((decodeKiTable 1).getD (u / 4) []) + sumPairs' ((decodeKiTable 2).getD (u / 4) []) +
  sumPairs' ((decodeKiTable 3).getD (u / 4) [])
private def kiEntryNat (u v : ℕ) : ℤ := let z := (u % 4) ^^^ (v % 4)
  evalSparse (v / 4) ((if z == 0 then decodeKiTable 0 else if z == 1 then decodeKiTable 1
    else if z == 2 then decodeKiTable 2 else decodeKiTable 3).getD (u / 4) [])
private def sumBlk (tbl : List (List (ℕ × ℤ))) : ℤ :=
  ((List.range 197).map fun i ↦ sumPairs' (tbl.getD i [])).sum
private def checkTablesPrimeAux : Bool :=
  let t0 := decodeKiTable 0; let t1 := decodeKiTable 1
  let t2 := decodeKiTable 2; let t3 := decodeKiTable 3
  let s2 := (smallDiagExceptionIdx.map fun (u, w) ↦ (primeSW u w - primeBaseSW) * kiRowSumNat u).sum
  let s3 := (smallDiagExceptionIdx.map fun (u, wu) ↦ (smallDiagExceptionIdx.map fun (v, wv) ↦
    (primeSW u wu - primeBaseSW) * (primeSW v wv - primeBaseSW) * kiEntryNat u v).sum).sum
  let trP := primeBaseSW2 * 400025192 + (smallDiagExceptionIdx.map fun (u, w) ↦
    (primeSW2 u w - primeBaseSW2) * evalSparse (u / 4) (t0.getD (u / 4) [])).sum
  let tr0 := ((List.range 197).map fun i ↦ evalSparse i (t0.getD i [])).sum
  checkTableOk 0 t0 && checkTableOk 1 t1 && checkTableOk 2 t2 && checkTableOk 3 t3 &&
  (tr0 == 100006298) && (sumBlk t0 + sumBlk t1 + sumBlk t2 + sumBlk t3 == 300625448) &&
  (primeBaseSW * primeBaseSW * 1202501792 + 2 * primeBaseSW * s2 + s3 == 1020438248076309916) &&
  (trP == 861856613478706)
private theorem checkTablesPrime_facts :
    (∀ z : Fin 4, checkTableOk z.val (decodeKiTable z.val) = true) ∧
    ((List.range 197).map fun i ↦ evalSparse i ((decodeKiTable 0).getD i [])).sum = 100006298 ∧
    (sumBlk (decodeKiTable 0) + sumBlk (decodeKiTable 1) + sumBlk (decodeKiTable 2) +
      sumBlk (decodeKiTable 3) = 300625448) ∧
    primeBaseSW * primeBaseSW * 1202501792 + 2 * primeBaseSW *
      (smallDiagExceptionIdx.map fun (u, w) ↦ (primeSW u w - primeBaseSW) * kiRowSumNat u).sum +
      (smallDiagExceptionIdx.map fun (u, wu) ↦ (smallDiagExceptionIdx.map fun (v, wv) ↦
        (primeSW u wu - primeBaseSW) * (primeSW v wv - primeBaseSW) * kiEntryNat u v).sum).sum =
      1020438248076309916 ∧
    primeBaseSW2 * 400025192 + (smallDiagExceptionIdx.map fun (u, w) ↦ (primeSW2 u w -
      primeBaseSW2) * evalSparse (u / 4) ((decodeKiTable 0).getD (u / 4) [])).sum =
      861856613478706 := by
  have ht : checkTablesPrimeAux = true := by decide +kernel
  simp only [checkTablesPrimeAux, Bool.and_eq_true, beq_iff_eq] at ht
  exact ⟨fun z ↦ by fin_cases z <;> simp [ht.1.1.1.1], ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
private theorem checkV0Grouped_spec :
    ∀ (l : List ℕ), checkV0Grouped l = true → ∀ i x, 4 * i + x < l.length → x < 4 →
      l.getD (4 * i) 0 % 4 = 0 ∧ l.getD (4 * i + x) 0 = l.getD (4 * i) 0 + x
  | [], _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | a0 :: a1 :: a2 :: a3 :: rest, h, i, x, hlt, hx => by
    simp only [checkV0Grouped, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hr⟩; rcases i with _ | i
    · rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
        simp [List.getD, h0, h1, h2, h3]
    · rw [show 4 * (i + 1) = 4 * i + 4 by omega, show 4 * i + 4 + x = 4 * i + x + 4 by omega]
      exact checkV0Grouped_spec rest hr i x (by simp only [List.length_cons] at hlt; omega) hx
  | [_], h, _, _, _, _ | [_, _], h, _, _, _, _ | [_, _, _], h, _, _, _, _ => by
    simp [checkV0Grouped] at h
private theorem evalSparse_mem_eq {lo : ℕ} :
    ∀ r, validSparseRowFrom lo r = true → ∀ {c v}, (c, v) ∈ r → evalSparse c r = v
  | [], _, _, _, h => nomatch h | (c', _) :: rest, h, c, v, hc => by
    simp only [validSparseRowFrom_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hc with heq | hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp [evalSparse_eq_zero_of_lt rest h.2 c (Nat.lt_succ_self c)]
    · have hm := validSparseRowFrom_mem rest h.2 (c, v) hmem
      simp [evalSparse_cons, beq_false_of_ne (by omega : c' ≠ c), evalSparse_mem_eq rest h.2 hmem]
private theorem evalSparse_eq_zero_of_not_mem (j : ℕ) :
    ∀ r, (∀ v, (j, v) ∉ r) → evalSparse j r = 0
  | [], _ => rfl | (c, v) :: rest, h => by
    have hne : (c == j) = false := beq_false_of_ne fun e ↦ h v (e ▸ List.mem_cons_self)
    simp only [evalSparse_cons, hne, Bool.false_eq_true, ↓reduceIte, zero_add]
    exact evalSparse_eq_zero_of_not_mem j rest fun w hw ↦ h w (List.mem_cons_of_mem _ hw)
private lemma xor_block_eq (a b x y : ℕ) (ha : a % 4 = 0) (hb : b % 4 = 0) (hx : x < 4)
    (hy : y < 4) : (a + x) ^^^ (b + y) = a ^^^ (b + (x ^^^ y)) := by
  have hxy : x ^^^ y < 4 := (by decide : ∀ u < 4, ∀ v < 4, u ^^^ v < 4) x hx y hy
  apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor]; rcases k with _ | _ | k
  · simp only [Nat.testBit_zero, show (a + x) % 2 = x % 2 by omega,
      show (b + y) % 2 = y % 2 by omega, show a % 2 = 0 by omega,
      show (b + (x ^^^ y)) % 2 = (x ^^^ y) % 2 by omega]
    exact (by decide : ∀ u < 4, ∀ v < 4, (decide (u % 2 = 1) ^^ decide (v % 2 = 1)) =
      (decide ((0 : ℕ) = 1) ^^ decide ((u ^^^ v) % 2 = 1))) x hx y hy
  · simp only [Nat.testBit_succ, Nat.testBit_zero, show ((a + x) / 2) % 2 = (x / 2) % 2 by omega,
      show ((b + y) / 2) % 2 = (y / 2) % 2 by omega, show (a / 2) % 2 = 0 by omega,
      show ((b + (x ^^^ y)) / 2) % 2 = ((x ^^^ y) / 2) % 2 by omega]
    exact (by decide : ∀ u < 4, ∀ v < 4, (decide ((u / 2) % 2 = 1) ^^ decide ((v / 2) % 2 = 1)) =
      (decide ((0 : ℕ) = 1) ^^ decide (((u ^^^ v) / 2) % 2 = 1))) x hx y hy
  · simp only [Nat.testBit_succ, Nat.div_div_eq_div_mul, show (2 : ℕ) * 2 = 4 by norm_num]
    rw [show (a + x) / 4 = a / 4 by omega, show (b + y) / 4 = b / 4 by omega,
      show (b + (x ^^^ y)) / 4 = b / 4 by omega]
public section
/-- `smallKernelInt` is symmetric. -/
theorem smallKernelInt_isSymm : smallKernelInt.IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, smallKernelInt_apply]
  rw [show ∀ x y : Fin 4, x ^^^ y = y ^^^ x by decide, kiBlock_symm]
/-- `smallKernel` is symmetric. -/
theorem smallKernel_isSymm : smallKernel.IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, smallKernel_apply, Int.cast_inj]
  exact smallKernelInt_isSymm.apply u v
/-- `smallKernel` is positive semidefinite via Walsh--Hadamard block-diagonalization. -/
theorem smallKernel_posSemidef : smallKernel.PosSemidef := by
  let wl (a : Fin 4) : Matrix (Fin 197) (Fin 788) ℝ := Matrix.of fun i u ↦
    if u.val / 4 = i.val then (1 / 2 : ℝ) * (walshSign a.val (u.val % 4) : ℝ) else 0
  have orth (x y z : Fin 4) : (∑ a : Fin 4, walshSign a.val x.val * walshSign a.val y.val *
      walshSign a.val z.val) = if x ^^^ y = z then 4 else 0 := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have heq : smallKernel = ∑ a : Fin 4, (wl a)ᴴ * khatBlockReal a * wl a := by
    ext u v; set i : Fin 197 := ⟨u.val / 4, by omega⟩; set j : Fin 197 := ⟨v.val / 4, by omega⟩
    set x : Fin 4 := ⟨u.val % 4, by omega⟩; set y : Fin 4 := ⟨v.val % 4, by omega⟩
    have hmul (a : Fin 4) : ((wl a)ᴴ * khatBlockReal a * wl a) u v = (1 / 4 : ℝ) *
        (walshSign a.val x.val : ℝ) * (walshSign a.val y.val : ℝ) * khatBlockReal a i j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, wl, Matrix.of_apply]
      simp_rw [show ∀ r : Fin 197, (∑ s : Fin 197, (if u.val / 4 = s.val then (1 / 2 : ℝ) *
          (walshSign a.val (u.val % 4) : ℝ) else 0) * khatBlockReal a s r) =
          (1 / 2 : ℝ) * (walshSign a.val x.val : ℝ) * khatBlockReal a i r from fun r ↦ by
        rw [sum_eq_single_univ i _ fun s hsi ↦ by
          simp [show u.val / 4 ≠ s.val from fun e ↦ hsi (Fin.ext e.symm)]]; simp [i, x]]
      rw [sum_eq_single_univ j _ fun r hrj ↦ by
        simp [show v.val / 4 ≠ r.val from fun e ↦ hrj (Fin.ext e.symm)]]; simp [j, y]; ring
    simp_rw [Matrix.sum_apply, hmul, khatBlockReal_apply, khatBlock_apply, Int.cast_sum,
      Int.cast_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [show ∀ z : Fin 4, (∑ a : Fin 4, (1 / 4 : ℝ) * (walshSign a.val x.val : ℝ) *
        (walshSign a.val y.val : ℝ) * ((walshSign a.val z.val : ℝ) * (kiBlock z i j : ℝ))) =
        (if x ^^^ y = z then (1 : ℝ) else 0) * (kiBlock z i j : ℝ) from fun z ↦ by
      simp_rw [show ∀ a : Fin 4, (1 / 4 : ℝ) * (walshSign a.val x.val : ℝ) *
          (walshSign a.val y.val : ℝ) * ((walshSign a.val z.val : ℝ) * (kiBlock z i j : ℝ)) =
          ((1 / 4 : ℝ) * (kiBlock z i j : ℝ)) * ((walshSign a.val x.val * walshSign a.val y.val *
            walshSign a.val z.val : ℤ) : ℝ) from fun a ↦ by push_cast; ring,
        ← Finset.mul_sum, ← Int.cast_sum, orth x y z]; split_ifs <;> [ring; norm_num]]
    rw [sum_eq_single_univ (x ^^^ y) _ fun z hz' ↦ by simp [hz'.symm]]
    simp [smallKernel_apply, smallKernelInt_apply, i, j, x, y]
  rw [heq]; exact Matrix.posSemidef_sum Finset.univ fun a _ ↦
    (khatBlockReal_all_psd a).conjTranspose_mul_mul_same (wl a)
/-- `smallKernelInt` vanishes on distinct nonadjacent vertex pairs of `smallBaseGraph`. -/
theorem smallKernelInt_support (u v : Fin 788) (hne : u ≠ v) (hnad : ¬ smallBaseGraph.Adj u v) :
    smallKernelInt u v = 0 := by
  have hnot : (smallCoord u).val ^^^ (smallCoord v).val ∉ smallBaseStepsList := fun hm ↦ hnad <| by
    rw [← (by decide : baseStepsList.map Fin.val = smallBaseStepsList), List.mem_map] at hm
    rcases hm with ⟨s, hs, hv⟩; rw [smallBaseGraph_adj, baseGraph_adj, mem_baseSteps_iff]
    exact (Fin.ext <| (Fin.xor_val_of_two_pow (w := 10) (smallCoord u) (smallCoord v)).trans
      hv.symm : smallCoord u ^^^ smallCoord v = s) ▸ hs
  let i : Fin 197 := ⟨u.val / 4, by omega⟩; let j : Fin 197 := ⟨v.val / 4, by omega⟩
  let x : Fin 4 := ⟨u.val % 4, by omega⟩; let y : Fin 4 := ⟨v.val % 4, by omega⟩
  generalize hz_eq : x ^^^ y = z
  have hz_val : z.val = x.val ^^^ y.val := hz_eq ▸ Fin.xor_val_of_two_pow (w := 2) x y
  have hne_pair : ¬ (i.val = j.val ∧ z.val = 0) := fun ⟨hij, hz0⟩ ↦ hne <| Fin.ext <| by
    have hxy := congrArg Fin.val ((by decide : ∀ a b : Fin 4, a ^^^ b = 0 → a = b) x y
      (Fin.ext (by change (x ^^^ y).val = 0; rw [hz_eq]; exact hz0)))
    dsimp [i, j, x, y] at hij hxy; omega
  have hv0 : checkV0Grouped v0List' = true := by
    have hp := checkV0Properties_ok
    simp only [checkV0Properties, Bool.and_eq_true] at hp; exact hp.1.1.1.2
  have hsp (w : Fin 788) := checkV0Grouped_spec v0List' hv0 (w.val / 4) (w.val % 4)
    (by rw [v0List'_len]; omega) (Nat.mod_lt _ (by decide))
  have hxor : (smallCoord u).val ^^^ (smallCoord v).val =
      cosetList'.getD i.val 0 ^^^ (cosetList'.getD j.val 0 + z.val) := by
    rw [cosetList'_getD i.isLt, cosetList'_getD j.isLt, smallCoord_eq_v0List',
      smallCoord_eq_v0List', ← Nat.div_add_mod u.val 4, ← Nat.div_add_mod v.val 4,
      (hsp u).2, (hsp v).2, hz_val]
    exact xor_block_eq _ _ _ _ (hsp u).1 (hsp v).1 x.isLt y.isLt
  have hsupp := checkTablesPrime_facts.1 z; rw [smallKernelInt_apply, kiBlock_apply, hz_eq]
  change evalSparse j.val ((decodeKiTable z.val).getD i.val []) = 0
  by_cases hj_mem : ∃ val, (j.val, val) ∈ (decodeKiTable z.val).getD i.val []
  · rcases hj_mem with ⟨val, hval⟩
    simp only [checkTableOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hsupp
    have hi_tbl : i.val < (decodeKiTable z.val).length := by rw [hsupp.1]; exact i.isLt
    have hr := hsupp.2 _ (List.getElem_mem (n := i.val) (by simp [hi_tbl]))
    simp only [List.getElem_zipIdx, Nat.zero_add] at hr
    have hval' := getD_eq_getElem _ _ hi_tbl ▸ hval
    rcases hr.2 (j.val, val) hval' with (rfl | hdiag) | ⟨hd, htb⟩
    · rw [getD_eq_getElem _ _ hi_tbl]; exact evalSparse_mem_eq _ hr.1 hval'
    · exact absurd hdiag hne_pair
    · exact absurd (hxor ▸ smallStepsMask_spec _ hd htb) hnot
  · push Not at hj_mem; exact evalSparse_eq_zero_of_not_mem j.val _ hj_mem
/-- `smallKernel` is supported on `smallBaseGraph`. -/
theorem smallKernel_isSupportedOn : IsSupportedOn smallBaseGraph smallKernel :=
  isSupportedOn_iff.mpr ⟨smallKernel_isSymm, fun u v hne hnad ↦ by
    simp [smallKernel_apply, smallKernelInt_support u v hne hnad]⟩
end
private def fin788Equiv : Fin 197 × Fin 4 ≃ Fin 788 where
  toFun p := ⟨4 * p.1.val + p.2.val, by omega⟩
  invFun u := (⟨u.val / 4, by omega⟩, ⟨u.val % 4, by omega⟩)
  left_inv _ := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv _ := Fin.ext (by dsimp; omega)
private lemma smallKernelInt_fin788Equiv (p q : Fin 197 × Fin 4) :
    smallKernelInt (fin788Equiv p) (fin788Equiv q) = kiBlock (p.2 ^^^ q.2) p.1 q.1 := by
  have hl : ∀ r : Fin 197 × Fin 4, (⟨(fin788Equiv r).val % 4, by omega⟩ : Fin 4) = r.2 ∧
      (⟨(fin788Equiv r).val / 4, by omega⟩ : Fin 197) = r.1 := fun _ ↦
    ⟨Fin.ext (by dsimp [fin788Equiv]; omega), Fin.ext (by dsimp [fin788Equiv]; omega)⟩
  rw [smallKernelInt_apply, (hl p).1, (hl q).1, (hl p).2, (hl q).2]
private theorem sum_xor_fin4_single (x : Fin 4) (f : Fin 4 → ℤ) :
    (∑ y : Fin 4, f (x ^^^ y)) = ∑ z : Fin 4, f z := by
  fin_cases x <;> simp [Fin.sum_univ_four] <;> ring
private theorem kiBlock_row_sum (z : Fin 4) (i : Fin 197) :
    (∑ j : Fin 197, kiBlock z i j) = sumPairs' ((decodeKiTable z.val).getD i.val []) := by
  rw [sumPairs'_eq]; simp_rw [kiBlock_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ evalSparse j ((decodeKiTable z.val).getD i.val []))]
  exact sum_evalSparse_eq_sumPairs _ fun p hp ↦
    (validSparseRowFrom_mem _ (checkKiSymm_row z i).1 p hp).2
public section
/-- Exact trace `tr(smallKernelInt) = 400025192`. -/
theorem smallKernelInt_trace : smallKernelInt.trace = 400025192 := by
  have hd : (∑ i : Fin 197, kiBlock 0 i i) = 100006298 := by
    have h0 := checkTablesPrime_facts.2.1; rw [← sum_fin_eq_list_range] at h0
    simpa [kiBlock_apply] using h0
  have htr : smallKernelInt.trace = ∑ u : Fin 788, smallKernelInt u u := rfl
  rw [htr, ← Equiv.sum_comp fin788Equiv, Fintype.sum_prod_type]
  simp_rw [smallKernelInt_fin788Equiv, show ∀ x : Fin 4, x ^^^ x = 0 by decide, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hd]; norm_num
/-- Exact entry sum `sum(smallKernelInt) = 1202501792`. -/
theorem smallKernelInt_sum : (∑ u : Fin 788, ∑ v : Fin 788, smallKernelInt u v) = 1202501792 := by
  have hblk (z : ℕ) : sumBlk (decodeKiTable z) =
      ∑ i : Fin 197, sumPairs' ((decodeKiTable z).getD i.val []) :=
    (sum_fin_eq_list_range fun i ↦ sumPairs' ((decodeKiTable z).getD i [])).symm
  have htot := checkTablesPrime_facts.2.2.1; rw [hblk 0, hblk 1, hblk 2, hblk 3] at htot
  have h4 : (∑ z : Fin 4, ∑ x : Fin 197, ∑ a : Fin 197, kiBlock z x a) = 300625448 := by
    simp_rw [kiBlock_row_sum]; rw [Fin.sum_univ_four]; simpa [add_assoc] using htot
  rw [← Equiv.sum_comp fin788Equiv]
  simp_rw [← Equiv.sum_comp fin788Equiv, smallKernelInt_fin788Equiv, Fintype.sum_prod_type]
  have h1 : (∑ x : Fin 197, ∑ y : Fin 4, ∑ a : Fin 197, ∑ b : Fin 4, kiBlock (y ^^^ b) x a) =
      4 * ∑ z : Fin 4, ∑ x : Fin 197, ∑ a : Fin 197, kiBlock z x a := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    simp_rw [show ∀ x a : Fin 197, (∑ y : Fin 4, ∑ b : Fin 4, kiBlock (y ^^^ b) x a) =
        4 * ∑ z : Fin 4, kiBlock z x a from fun x a ↦ by
      simp_rw [sum_xor_fin4_single _ (fun z ↦ kiBlock z x a), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [h1, h4]; norm_num
/-- Exact trace `tr(smallKernel) = 400025192`. -/
theorem smallKernel_trace : smallKernel.trace = 400025192 := by
  rw [show smallKernel.trace = ((smallKernelInt.trace : ℤ) : ℝ) by
    simp [smallKernel_def, Matrix.trace], smallKernelInt_trace]; norm_num
/-- Exact entry sum `matrixSum smallKernel = 1202501792`. -/
theorem smallKernel_matrixSum : matrixSum smallKernel = 1202501792 := by
  rw [show matrixSum smallKernel = ((∑ u : Fin 788, ∑ v : Fin 788, smallKernelInt u v : ℤ) : ℝ) by
    simp [matrixSum_def, smallKernel_apply], smallKernelInt_sum]; norm_num
/-- Positive semidefinite integer certificate lemma for `F₀` (`lem:small-certificate`),
instantiated directly via `smallKernel` and `smallKernelInt` (matching `smallM0`). -/
theorem lem_small_certificate : ∃ M₀ : Matrix (Fin 788) (Fin 788) ℝ,
    (∃ M₀Int : Matrix (Fin 788) (Fin 788) ℤ, M₀ = M₀Int.map Int.cast) ∧ M₀.PosSemidef ∧
    IsSupportedOn smallBaseGraph M₀ ∧ M₀.trace = 400025192 ∧ matrixSum M₀ = 1202501792 ∧
    394 * matrixSum M₀ - 1184 * M₀.trace = 155878720 ∧
    0 < (394 : ℝ) * matrixSum M₀ - 1184 * M₀.trace := by
  refine ⟨smallKernel, ⟨smallKernelInt, smallKernel_def⟩, smallKernel_posSemidef,
    smallKernel_isSupportedOn, smallKernel_trace, smallKernel_matrixSum, ?_, ?_⟩ <;>
    · rw [smallKernel_matrixSum, smallKernel_trace]; norm_num
/-- Entrywise formula `M̃_{(u, j), (v, ℓ)} = w_u (M₀)_{uv} w_v` for `smallPrimeMatrix`. -/
theorem smallPrimeMatrix_apply (x y : ↥smallPrimeSet) : smallPrimeMatrix x y =
    (smallDiagWeight x.1.1 : ℝ) * smallKernel x.1.1 y.1.1 * (smallDiagWeight y.1.1 : ℝ) := by
  rw [smallPrimeMatrix_def, Matrix.mul_apply, sum_eq_single_univ y.1.1 _ fun u hu ↦ by
      simp [smallCongruenceMatrix_apply, hu], Matrix.mul_apply, sum_eq_single_univ x.1.1 _
    fun v hv ↦ by simp [smallCongruenceMatrix_apply, hv]]; simp [smallCongruenceMatrix_apply]
/-- `smallPrimeMatrix` is positive semidefinite. -/
theorem smallPrimeMatrix_posSemidef : smallPrimeMatrix.PosSemidef := by
  rw [smallPrimeMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial smallCongruenceMatrix]
  exact smallKernel_posSemidef.conjTranspose_mul_mul_same smallCongruenceMatrix
/-- `smallPrimeMatrix` is supported on `smallG0Prime`. -/
theorem smallPrimeMatrix_isSupportedOn : IsSupportedOn smallG0Prime smallPrimeMatrix := by
  refine isSupportedOn_iff.mpr ⟨Matrix.isHermitian_iff_isSymm.mp
    smallPrimeMatrix_posSemidef.isHermitian, fun x y hne hnad ↦ ?_⟩
  rw [smallG0Prime_adj, smallG0_def, lexProd_top_adj, not_or] at hnad
  rw [smallPrimeMatrix_apply, smallKernel_isSupportedOn.2 x.1.1 y.1.1 (fun heq ↦ hnad.2 ⟨heq,
    fun hs ↦ hne (Subtype.ext (Prod.ext heq hs))⟩) hnad.1, mul_zero, zero_mul]
end
private def smallPrimeFiber (u : Fin 788) : Finset (Fin 394) :=
  Finset.univ.filter fun j ↦ ¬ (u = smallVStar ∧ 239 ≤ j.val)
private lemma sum_smallPrimeSet_fst (g : Fin 788 → ℝ) :
    (∑ x : ↥smallPrimeSet, g x.1.1) = ∑ u : Fin 788, (smallFiberSize u : ℝ) * g u := by
  let e : (↥smallPrimeSet) ≃ Σ u : Fin 788, ↥(smallPrimeFiber u) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, by
        simpa [smallPrimeFiber] using (mem_smallPrimeSet x.1).mp x.2⟩
      invFun := fun p ↦ ⟨(p.1, p.2.1), by simpa [smallPrimeFiber] using p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hc : ((smallPrimeFiber u).card : ℤ) = smallFiberSize u := by
    rw [smallFiberSize_def]; by_cases hu : u = smallVStar
    · subst hu
      have hsub : smallPrimeFiber smallVStar = (Finset.univ : Finset (Fin 239)).image
          (Fin.castLE (by decide : 239 ≤ 394)) := by
        ext j; simp only [smallPrimeFiber, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩,
          fun ⟨k, hk⟩ ↦ (congrArg Fin.val hk) ▸ k.isLt⟩
      rw [hsub, Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin]; simp
    · rw [show smallPrimeFiber u = Finset.univ by ext j; simp [smallPrimeFiber, hu],
        Finset.card_univ, Fintype.card_fin]; simp [hu]
  change (∑ _ : ↥(smallPrimeFiber u), g u) = (smallFiberSize u : ℝ) * g u
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    ← Int.cast_natCast (smallPrimeFiber u).card, hc]
private lemma ite_beq_760_eq (u : Fin 788) (a b : ℤ) :
    (if ((u.val : ℤ) == 760) then a else b) = (if u = smallVStar then a else b) := by
  by_cases h : u = smallVStar; · subst h; rfl
  · simp [h, beq_false_of_ne (show (u.val : ℤ) ≠ 760 from
      fun e ↦ h (Fin.ext (by rw [smallVStar_def]; exact_mod_cast e)))]
private lemma sum_fin_ite_mem_list {n : ℕ} (f : ℕ → ℤ) :
    ∀ (l : List ℕ), l.Nodup → (∀ x ∈ l, x < n) →
      (∑ u : Fin n, if u.val ∈ l then f u.val else 0) = (l.map f).sum
  | [], _, _ => by simp
  | a :: rest, hnd, hlt => by
    have ha_lt : a < n := hlt a List.mem_cons_self
    have ih := sum_fin_ite_mem_list f rest (List.nodup_cons.mp hnd).2
      fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)
    simp_rw [show ∀ u : Fin n, (if u.val ∈ a :: rest then f u.val else 0) =
        (if u = ⟨a, ha_lt⟩ then f a else 0) + (if u.val ∈ rest then f u.val else 0) from fun u ↦ by
      by_cases hua : u = ⟨a, ha_lt⟩; · subst hua; simp [(List.nodup_cons.mp hnd).1]
      · by_cases hmem : u.val ∈ rest <;>
          simp [List.mem_cons, show u.val ≠ a from fun e ↦ hua (Fin.ext e), hua, hmem],
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih, List.map_cons,
      List.sum_cons]
private lemma sum_fin_exc (f : Fin 788 → ℤ) :
    (∑ u : Fin 788, if u.val ∈ smallDiagExceptionIdx.map Prod.fst then f u else 0) =
      (smallDiagExceptionIdx.map fun (u, _) ↦ if hu : u < 788 then f ⟨u, hu⟩ else 0).sum := by
  have h := sum_fin_ite_mem_list (fun u ↦ if hu : u < 788 then f ⟨u, hu⟩ else 0)
    (smallDiagExceptionIdx.map Prod.fst) (by decide) smallDiagExceptionIdx_lt
  rw [List.map_map] at h; refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans h
  by_cases hm : u.val ∈ smallDiagExceptionIdx.map Prod.fst <;> simp [hm]
private lemma lookupDiagWeight_not_mem (l : List (ℕ × ℕ)) (k : ℕ) (hk : k ∉ l.map Prod.fst) :
    lookupDiagWeight k l = 74 := by
  induction l with | nil => rfl | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    simp [lookupDiagWeight, beq_false_of_ne (Ne.symm hk.1), ih hk.2]
private lemma hdl_exc : ∀ p ∈ smallDiagExceptionIdx,
    lookupDiagWeight p.1 smallDiagExceptionIdx = (p.2 : ℤ) := by decide
private lemma not_vStar_of_not_exc {u : Fin 788} (hu : u.val ∉ smallDiagExceptionIdx.map Prod.fst) :
    u ≠ smallVStar := fun h ↦ hu (by rw [h, smallVStar_def]; decide)
public section
/-- Exact trace `tr(smallPrimeMatrix) = 861856613478706`. -/
theorem smallPrimeMatrix_trace : smallPrimeMatrix.trace = 861856613478706 := by
  have htr : smallPrimeMatrix.trace =
      ((∑ u : Fin 788, smallFiberSize u * smallDiagWeight u ^ 2 * smallKernelInt u u : ℤ) : ℝ) := by
    rw [Matrix.trace, Finset.sum_congr rfl fun x _ ↦
      show smallPrimeMatrix.diag x = (smallDiagWeight x.1.1 : ℝ) ^ 2 * smallKernel x.1.1 x.1.1 by
        rw [Matrix.diag, smallPrimeMatrix_apply]; ring,
      sum_smallPrimeSet_fst (fun u ↦ (smallDiagWeight u : ℝ) ^ 2 * smallKernel u u)]
    simp only [smallKernel_apply, Int.cast_sum, Int.cast_mul, Int.cast_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let exc := smallDiagExceptionIdx.map Prod.fst
  let f2 (u : ℕ) : ℤ := (primeSW2 u (lookupDiagWeight u smallDiagExceptionIdx) - primeBaseSW2) *
    evalSparse (u / 4) ((decodeKiTable 0).getD (u / 4) [])
  have hsplit : (∑ u : Fin 788, smallFiberSize u * smallDiagWeight u ^ 2 * smallKernelInt u u) =
      primeBaseSW2 * smallKernelInt.trace + ∑ u : Fin 788, if u.val ∈ exc then f2 u.val else 0 := by
    change _ = primeBaseSW2 * (∑ u : Fin 788, smallKernelInt u u) + _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smallDiagWeight_eq_lookupIdx, smallFiberSize_def]; by_cases hu : u.val ∈ exc
    · simp only [hu, ↓reduceIte, f2, primeSW2, ite_beq_760_eq u,
        show smallKernelInt u u = evalSparse (u.val / 4) ((decodeKiTable 0).getD (u.val / 4) []) by
          rw [smallKernelInt_apply, kiBlock_apply, show ∀ x : Fin 4, x ^^^ x = 0 by decide]; rfl]
      ring
    · simp only [hu, ↓reduceIte, add_zero, lookupDiagWeight_not_mem _ _ hu,
        not_vStar_of_not_exc hu, primeBaseSW2]; ring
  rw [htr, hsplit, smallKernelInt_trace,
    sum_fin_ite_mem_list f2 exc (by decide) smallDiagExceptionIdx_lt,
    show primeBaseSW2 * 400025192 + (exc.map f2).sum = 861856613478706 by
      rw [← checkTablesPrime_facts.2.2.2.2, List.map_map]
      exact congrArg (primeBaseSW2 * 400025192 + ·) (congrArg List.sum (List.map_congr_left
        fun ⟨u, w⟩ hp ↦ by simp only [Function.comp_apply, f2, hdl_exc (u, w) hp]))]; norm_num
/-- Exact entry sum `matrixSum smallPrimeMatrix = 1020438248076309916`. -/
theorem smallPrimeMatrix_sum : matrixSum smallPrimeMatrix = 1020438248076309916 := by
  let sw (u : Fin 788) : ℤ := smallFiberSize u * smallDiagWeight u
  have hsum : matrixSum smallPrimeMatrix =
      ((∑ u : Fin 788, ∑ v : Fin 788, sw u * smallKernelInt u v * sw v : ℤ) : ℝ) := by
    rw [matrixSum_def, Finset.sum_congr rfl fun x _ ↦
      show (∑ y : ↥smallPrimeSet, smallPrimeMatrix x y) = (smallDiagWeight x.1.1 : ℝ) *
          ∑ v : Fin 788, (smallFiberSize v : ℝ) * (smallKernel x.1.1 v * (smallDiagWeight v : ℝ)) by
        rw [← sum_smallPrimeSet_fst (fun v ↦ smallKernel x.1.1 v * (smallDiagWeight v : ℝ)),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [smallPrimeMatrix_apply]; ring,
      sum_smallPrimeSet_fst (fun u ↦ (smallDiagWeight u : ℝ) *
        ∑ v : Fin 788, (smallFiberSize v : ℝ) * (smallKernel u v * (smallDiagWeight v : ℝ)))]
    simp only [smallKernel_apply, sw, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let exc := smallDiagExceptionIdx.map Prod.fst
  let δNat (u : ℕ) : ℤ := primeSW u (lookupDiagWeight u smallDiagExceptionIdx) - primeBaseSW
  let δ (u : Fin 788) : ℤ := if u.val ∈ exc then δNat u.val else 0
  have hsw_eq (u : Fin 788) : sw u = primeBaseSW + δ u := by
    simp only [sw, smallFiberSize_def, smallDiagWeight_eq_lookupIdx, δ]; by_cases hu : u.val ∈ exc
    · simp only [hu, ↓reduceIte, δNat, primeSW, ite_beq_760_eq u]; ring
    · simp [hu, lookupDiagWeight_not_mem _ _ hu, not_vStar_of_not_exc hu, primeBaseSW]
  have hbilin : (∑ u : Fin 788, ∑ v : Fin 788, sw u * smallKernelInt u v * sw v) =
      primeBaseSW * primeBaseSW * (∑ u : Fin 788, ∑ v : Fin 788, smallKernelInt u v) +
      2 * primeBaseSW * (∑ u : Fin 788, δ u * ∑ v : Fin 788, smallKernelInt u v) +
      ∑ u : Fin 788, ∑ v : Fin 788, δ u * δ v * smallKernelInt u v := by
    simp_rw [show ∀ u v : Fin 788, sw u * smallKernelInt u v * sw v =
        primeBaseSW * primeBaseSW * smallKernelInt u v + primeBaseSW * (δ u * smallKernelInt u v) +
        primeBaseSW * (δ v * smallKernelInt u v) + δ u * δ v * smallKernelInt u v from fun u v ↦ by
      rw [hsw_eq u, hsw_eq v]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ u : Fin 788, ∑ v : Fin 788, δ v * smallKernelInt u v) =
        ∑ u : Fin 788, δ u * ∑ v : Fin 788, smallKernelInt u v by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
          rw [smallKernelInt_isSymm.apply v u]]; ring
  have hrowK (u : ℕ) (hu : u < 788) : kiRowSumNat u = ∑ v : Fin 788, smallKernelInt ⟨u, hu⟩ v := by
    rw [← Equiv.sum_comp fin788Equiv, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [show ∀ (y : Fin 4) (j : Fin 197), smallKernelInt ⟨u, hu⟩ (fin788Equiv (j, y)) =
        kiBlock (⟨u % 4, by omega⟩ ^^^ y) ⟨u / 4, by omega⟩ j from fun y j ↦ by
      rw [show (⟨u, hu⟩ : Fin 788) = fin788Equiv (⟨u / 4, by omega⟩, ⟨u % 4, by omega⟩) from
        Fin.ext (by dsimp [fin788Equiv]; omega), smallKernelInt_fin788Equiv],
      kiBlock_row_sum _ ⟨u / 4, by omega⟩, sum_xor_fin4_single ⟨u % 4, by omega⟩
        (fun z ↦ sumPairs' ((decodeKiTable z.val).getD (u / 4) [])), Fin.sum_univ_four]
    simp only [kiRowSumNat, add_assoc]; rfl
  have hentK (u v : ℕ) (hu : u < 788) (hv : v < 788) :
      kiEntryNat u v = smallKernelInt ⟨u, hu⟩ ⟨v, hv⟩ := by
    let x : Fin 4 := ⟨u % 4, by omega⟩; let y : Fin 4 := ⟨v % 4, by omega⟩
    generalize hz_eq : x ^^^ y = z
    have hxor : (u % 4) ^^^ (v % 4) = z.val := (hz_eq ▸ Fin.xor_val_of_two_pow (w := 2) x y).symm
    rw [kiEntryNat, smallKernelInt_apply, kiBlock_apply, hz_eq, hxor]; fin_cases z <;> rfl
  have ht2 : (∑ u : Fin 788, δ u * ∑ v : Fin 788, smallKernelInt u v) =
      (smallDiagExceptionIdx.map fun (u, w) ↦ (primeSW u w - primeBaseSW) * kiRowSumNat u).sum := by
    rw [Finset.sum_congr rfl fun u _ ↦ show δ u * ∑ v : Fin 788, smallKernelInt u v =
        if u.val ∈ exc then δNat u.val * ∑ v : Fin 788, smallKernelInt u v else 0 by
      by_cases hm : u.val ∈ exc <;> simp [δ, hm], sum_fin_exc]
    exact congrArg List.sum (List.map_congr_left fun ⟨u, w⟩ hp ↦ by
      have hu := smallDiagExceptionIdx_lt u (List.mem_map_of_mem hp)
      simp [hu, δNat, hdl_exc (u, w) hp, hrowK u hu])
  have ht3 : (∑ u : Fin 788, ∑ v : Fin 788, δ u * δ v * smallKernelInt u v) =
      (smallDiagExceptionIdx.map fun (u, wu) ↦ (smallDiagExceptionIdx.map fun (v, wv) ↦
        (primeSW u wu - primeBaseSW) * (primeSW v wv - primeBaseSW) * kiEntryNat u v).sum).sum := by
    rw [Finset.sum_congr rfl fun u _ ↦ show (∑ v : Fin 788, δ u * δ v * smallKernelInt u v) =
        if u.val ∈ exc then δNat u.val * ∑ v : Fin 788, if v.val ∈ exc then
          δNat v.val * smallKernelInt u v else 0 else 0 by
      by_cases hu : u.val ∈ exc
      · simp only [δ, hu, ↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v.val ∈ exc <;> [ (simp [hv]; ring); simp [hv] ]
      · simp [δ, hu], sum_fin_exc]
    exact congrArg List.sum (List.map_congr_left fun ⟨u, wu⟩ hpu ↦ by
      have hu := smallDiagExceptionIdx_lt u (List.mem_map_of_mem hpu)
      simp only [hu, ↓reduceDIte]; rw [sum_fin_exc, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun ⟨v, wv⟩ hpv ↦ by
        have hv := smallDiagExceptionIdx_lt v (List.mem_map_of_mem hpv)
        simp only [hv, ↓reduceDIte, δNat, hdl_exc (u, wu) hpu, hdl_exc (v, wv) hpv,
          hentK u v hu hv]; ring))
  rw [hsum, hbilin, smallKernelInt_sum, ht2, ht3, checkTablesPrime_facts.2.2.2.1]; norm_num
/-- Exact gap `sum(M̃) - 1184 * tr(M̃) = 17717522012` and positivity
`1184 * tr(M̃) < sum(M̃)`. -/
theorem smallPrimeMatrix_gap : matrixSum smallPrimeMatrix - 1184 * smallPrimeMatrix.trace =
    17717522012 ∧ (1184 : ℝ) * smallPrimeMatrix.trace < matrixSum smallPrimeMatrix := by
  rw [smallPrimeMatrix_sum, smallPrimeMatrix_trace]; exact ⟨by norm_num, by norm_num⟩
end
private lemma smallG0Prime_no_cstarColoring {B : Type*} [CStarAlgebra B] [Nontrivial B]
    (P : ↥smallPrimeSet → Fin 1184 → B) : ¬ IsCStarColoring smallG0Prime 1184 P := fun hP ↦ by
  have hle := lem_psd (k := 1184) (by decide) smallPrimeMatrix_posSemidef
    smallPrimeMatrix_isSupportedOn hP
  have hgp := smallPrimeMatrix_gap.2; norm_num at hle hgp; linarith
private theorem mk_smallerCounterexampleOn {V : Type} (X : SimpleGraph V)
    (hprod : (X.tensorProd smallH0).Colorable 1184 ∧ (X.tensorProd smallH0).chromaticNumber ≤ 1184)
    (hX_no : ∀ {A : Type u} [CStarAlgebra A] [Nontrivial A] (P : V → Fin 1184 → A),
      ¬ IsCStarColoring X 1184 P) (hX_not : ¬ IsCStarColorable X 1184) :
    IsSmallerCounterexample.{u} X := by
  obtain ⟨hH_not, _, hH_cstar, hH_q, hH_chi⟩ := prop_H 394
  have hcs {W : Type} {Y : SimpleGraph W} (hY : ¬ IsCStarColorable Y 1184) :
      (1185 : ℕ∞) ≤ cstarChromaticNumber Y := by
    rw [show (1185 : ℕ∞) = ((1185 : ℕ) : ℕ∞) by norm_num, natCast_le_cstarChromaticNumber_iff]
    exact fun k hk ↦ Classical.byContradiction fun hlt ↦
      hY (hk.mono (Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)))
  refine ⟨hprod, ⟨hX_no, hX_not⟩, ⟨fun P ↦ not_isCStarColoring_gadgetGraph 394 P, hH_not,
    hH_cstar, hH_q, hH_chi⟩, fun π hπ ↦ ⟨(hπ (X.tensorProd smallH0)).2.trans hprod.2,
      by exact_mod_cast Nat.lt_succ_self 1184, le_antisymm ((min_le_right _ _).trans
        ((hπ smallH0).2.trans (by rw [smallH0_def, hH_chi]; norm_num)))
        (le_min ((hcs hX_not).trans (hπ X).1) ((hcs hH_not).trans (hπ smallH0).1))⟩⟩
public section
/-- Corollary `cor:smaller` for `X = G₀ = F₀[K_{394}]`. -/
theorem cor_smaller_G0 : IsSmallerCounterexample.{u} smallG0 := by
  obtain ⟨M₀, _, hpsd, hsupp, _, _, _, hgap⟩ := lem_small_certificate
  have hgp : (1184 : ℝ) * M₀.trace < 394 * matrixSum M₀ := by norm_num at hgap ⊢; linarith
  exact mk_smallerCounterexampleOn smallG0 (prop_product (t := 394) smallBaseGraph
      smallBaseGraph_no_closed_walk_three_or_five)
    (fun P ↦ not_isCStarColoring_lexProd_top_of_lt (by decide : 1 ≤ 394) hpsd hsupp hgp P)
    (not_isCStarColorable_lexProd_top_of_lt (by decide : 1 ≤ 394) hpsd hsupp hgp)
/-- Corollary `cor:smaller` for `X = G'₀` (`310317` vertices). -/
theorem cor_smaller_G0Prime : IsSmallerCounterexample.{u} smallG0Prime := by
  let hom : smallG0Prime.tensorProd smallH0 →g smallG0.tensorProd smallH0 :=
    (SimpleGraph.Embedding.induce smallPrimeSet).toHom.tensorProdMap SimpleGraph.Hom.id
  exact mk_smallerCounterexampleOn smallG0Prime ⟨(cor_smaller_G0.{u}).1.1.of_hom hom,
    (SimpleGraph.chromaticNumber_mono_of_hom hom).trans (cor_smaller_G0.{u}).1.2⟩
    (fun P ↦ smallG0Prime_no_cstarColoring.{u} P)
    (fun ⟨_, _, _, P, hP⟩ ↦ smallG0Prime_no_cstarColoring.{0} P hP)
/-- Combined Corollary `cor:smaller` for both `X = G₀` and `X = G'₀`. -/
theorem cor_smaller : (Fintype.card (Fin 788 × Fin 394) = 310472 ∧
      Fintype.card (↥smallPrimeSet) = 310317 ∧ Fintype.card (GadgetVertex 394) = 934177) ∧
    IsSmallerCounterexample.{u} smallG0 ∧ IsSmallerCounterexample.{u} smallG0Prime :=
  ⟨⟨card_smallG0, card_smallG0Prime, card_smallH0⟩, cor_smaller_G0.{u}, cor_smaller_G0Prime.{u}⟩
/-- Explicit `1184`-color Hedetniemi counterexamples for `cstarChromaticNumber` and
`quantumChromaticNumber` on `G₀ × H₀` and `G'₀ × H₀`. -/
theorem hedetniemi_fails_1184 :
    HedetniemiFails1184On (fun {W} ↦ cstarChromaticNumber (V := W)) smallG0 ∧
    HedetniemiFails1184On (fun {W} ↦ quantumChromaticNumber (V := W)) smallG0 ∧
    HedetniemiFails1184On (fun {W} ↦ cstarChromaticNumber (V := W)) smallG0Prime ∧
    HedetniemiFails1184On (fun {W} ↦ quantumChromaticNumber (V := W)) smallG0Prime := by
  have mk {V : Type} {X : SimpleGraph V} (hX : IsSmallerCounterexample.{0} X)
      {π : ∀ {W : Type}, SimpleGraph W → ℕ∞} (hπ : ∀ {W : Type} (Y : SimpleGraph W),
        cstarChromaticNumber Y ≤ π Y ∧ π Y ≤ Y.chromaticNumber) : HedetniemiFails1184On π X :=
    let h := hX.2.2.2 π hπ; ⟨h.1, h.2.2, (h.1.trans_lt h.2.1).trans_eq h.2.2.symm⟩
  have hcs {W : Type} (Y : SimpleGraph W) : cstarChromaticNumber Y ≤ Y.chromaticNumber :=
    (cstarChromaticNumber_le_quantumChromaticNumber Y).trans
      (quantumChromaticNumber_le_chromaticNumber Y)
  have hq {W : Type} (Y : SimpleGraph W) : cstarChromaticNumber Y ≤ quantumChromaticNumber Y ∧
      quantumChromaticNumber Y ≤ Y.chromaticNumber :=
    ⟨cstarChromaticNumber_le_quantumChromaticNumber Y, quantumChromaticNumber_le_chromaticNumber Y⟩
  exact ⟨mk cor_smaller_G0.{0} fun Y ↦ ⟨le_rfl, hcs Y⟩, mk cor_smaller_G0.{0} hq,
    mk cor_smaller_G0Prime.{0} fun Y ↦ ⟨le_rfl, hcs Y⟩, mk cor_smaller_G0Prime.{0} hq⟩
end
end Papers.arxiv_2609_20690
