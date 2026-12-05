module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Locally bipartite
   subgraphs via multicolor Ramsey numbers", arXiv:2608.02522v2, https://arxiv.org/abs/2608.02522v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Odd-Cycle Ramsey Numbers, $\chi$-Amenability, and Strict Vector Chromatic Number

This module develops, in Lean with standard Lean axioms, the core definitions and foundational API
for the multicolor odd-cycle Ramsey numbers, odd-girth homomorphism lifting, $\chi$-amenable graph
parameters, and the strict vector chromatic number.

## Main declarations

- **Odd-cycle family freeness and odd-girth homomorphism lifting**:
  `IsOddCycleFamilyFree`, `isOddCycleFamilyFree_def`, `isOddCycleFamilyFree_zero`,
  `IsOddCycleFamilyFree.anti`, `IsOddCycleFamilyFree.anti_left`, `IsOddCycleFamilyFree.of_iso`,
  `eoddGirth_le_of_hom`, `isOddCycleFamilyFree_iff_le_eoddGirth`, `IsOddCycleFamilyFree.of_hom`,
  `isOddCycleFamilyFree_div_iff_le_eoddGirth`.
- **Multicolor odd-cycle Ramsey numbers and inverse color complexity**:
  `HasOddCycleFreeEdgeColoring`, `oddCycleFamilyRamsey`, `oddCycleRamsey`,
  `lt_oddCycleFamilyRamsey_iff`, `oddCycleFamilyRamsey_le_iff`,
  `oddCycleFamilyRamsey_zero_colors`, `three_le_oddCycleFamilyRamsey`,
  `oddCycleFamilyRamsey_le_oddCycleRamsey`, `oddCycleRamsey_three_le_three_mul_factorial`,
  `oddCycleFamilyRamsey_le_three_mul_factorial`, `minOddCycleFreeColors`,
  `one_le_minOddCycleFreeColors`, `minOddCycleFreeColors_zero`,
  `minOddCycleFreeColors_mono_right`, `minOddCycleFreeColors_le_iff_lt_oddCycleFamilyRamsey`.
- **$\chi$-amenability and strict vector chromatic number**:
  `IsChiAmenable`, `IsChiAmenable.iSup_fin_le_prod`, `strictVectorMatrixSet`,
  `strictVectorChromaticNumber`, `exists_mem_strictVectorMatrixSet_eq`,
  `strictVectorChromaticNumber_eq_sSup_eigenvalues₀_zero`,
  `strictVectorChromaticNumber_eq_lovaszTheta_compl`.

## Source correspondence

Corresponds to `general.tex`:
- Section 1 (`\label{thm:meta}`, `\label{thm:amenable}`, `\label{thm:ramsey}`): odd-cycle family
  $\mathcal{O}_p = \{C_3, C_5, \dots, C_{2p+1}\}$, multicolor Ramsey numbers $R_k(\mathcal{O}_p)$
  and $R_k(C_\ell)$, and classical Greenwood–Gleason factorial upper bound $R_k(C_3) \le 3 k!$.
- Section 2 (`\label{sec:meta}`, `\label{def:amenability}`): $\chi$-amenable graph parameters,
  iterated union submultiplicativity, and homomorphism lifting of odd-girth bounds.
- Section 3.2: inverse color-complexity function $a_r(n)$ (`minOddCycleFreeColors`) and its Galois
  correspondence with $R_k(\mathcal{O}_p)$.
- Section 4 (`\label{sec:amenable}`, `\label{def:vartheta}`): strict vector chromatic number
  $\overline{\vartheta}(G) = \vartheta(\overline{G})$.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator SimpleGraph

namespace Papers.arxiv_2608_02522

universe u

/-! ### 1. Odd-Cycle Family $\mathcal{O}_r$ and Homomorphism / Subgraph Odd-Girth Lifting -/

section OddCycleFamily

/-- A simple graph `G` is $\mathcal{O}_r$-free if it contains no copy of the odd cycle graph
`SimpleGraph.cycleGraph (2 * i + 1)` for any `1 ≤ i ≤ r`. -/
def IsOddCycleFamilyFree (r : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ r → ¬ (SimpleGraph.cycleGraph (2 * i + 1) ⊑ G)

/-- Definitional unfolding of `IsOddCycleFamilyFree`. -/
theorem isOddCycleFamilyFree_def (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsOddCycleFamilyFree r G ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ r → ¬ (SimpleGraph.cycleGraph (2 * i + 1) ⊑ G) :=
  Iff.rfl

/-- Every simple graph is $\mathcal{O}_0$-free, as the family of excluded odd cycles is empty. -/
@[simp]
theorem isOddCycleFamilyFree_zero {V : Type*} (G : SimpleGraph V) :
    IsOddCycleFamilyFree 0 G :=
  fun _ hi1 hi0 ↦ absurd (hi1.trans hi0) (by decide)

/-- Subgraph antitonicity of `IsOddCycleFamilyFree`: deleting edges preserves
$\mathcal{O}_r$-freeness. -/
theorem IsOddCycleFamilyFree.anti {r : ℕ} {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (h : IsOddCycleFamilyFree r G₂) : IsOddCycleFamilyFree r G₁ :=
  fun i hi1 hir hcont ↦ h i hi1 hir (hcont.trans ⟨SimpleGraph.Copy.ofLE G₁ G₂ hle⟩)

/-- Parameter antitonicity of `IsOddCycleFamilyFree`: shrinking the excluded odd-cycle bound `r`
preserves freeness. -/
theorem IsOddCycleFamilyFree.anti_left {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {V : Type*}
    {G : SimpleGraph V} (h : IsOddCycleFamilyFree r₂ G) : IsOddCycleFamilyFree r₁ G :=
  fun i hi1 hir1 ↦ h i hi1 (hir1.trans hr)

/-- Pullback of `IsOddCycleFamilyFree` along graph containment `G ⊑ H`. -/
theorem IsOddCycleFamilyFree.of_isContained {r : ℕ} {U W : Type*}
    {G : SimpleGraph U} {H : SimpleGraph W} (hGH : G ⊑ H) (hH : IsOddCycleFamilyFree r H) :
    IsOddCycleFamilyFree r G :=
  fun i hi1 hir hcont ↦ hH i hi1 hir (hcont.trans hGH)

/-- Graph isomorphisms preserve `IsOddCycleFamilyFree`. -/
theorem IsOddCycleFamilyFree.of_iso {r : ℕ} {U W : Type*}
    {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) (hH : IsOddCycleFamilyFree r H) :
    IsOddCycleFamilyFree r G :=
  hH.of_isContained e.isContained

/-- Equivalence of `IsOddCycleFamilyFree` across a graph isomorphism. -/
theorem isOddCycleFamilyFree_congr {r : ℕ} {U W : Type*}
    {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) :
    IsOddCycleFamilyFree r G ↔ IsOddCycleFamilyFree r H :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- The edgeless graph `⊥` is $\mathcal{O}_r$-free for every `r`. -/
@[simp]
theorem isOddCycleFamilyFree_bot (r : ℕ) (V : Type*) :
    IsOddCycleFamilyFree r (⊥ : SimpleGraph V) := by
  intro i hi1 _ ⟨f⟩
  have hadj : (SimpleGraph.cycleGraph (2 * i + 1)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj']
    right
    simp
  exact f.toHom.map_adj hadj

/-- Any simple graph on at most two vertices is $\mathcal{O}_r$-free for every `r`. -/
theorem isOddCycleFamilyFree_of_card_le_two (r : ℕ) {V : Type*} [Fintype V]
    (hV : Fintype.card V ≤ 2) (G : SimpleGraph V) : IsOddCycleFamilyFree r G := by
  intro i hi1 _ ⟨f⟩
  have hcard := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin] at hcard
  omega

/-- Any graph homomorphism `f : G →g H` satisfies `H.eoddGirth ≤ G.eoddGirth`: every odd cycle in
`G` maps to a closed odd walk of the same length in `H`. -/
theorem eoddGirth_le_of_hom {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : G →g H) : H.eoddGirth ≤ G.eoddGirth := by
  rw [SimpleGraph.le_eoddGirth]
  intro a w _ hodd
  have hlen : (w.map f).length = w.length := w.length_map f
  have hle := (w.map f).eoddGirth_le_length_of_odd (hlen.symm ▸ hodd)
  rwa [hlen] at hle

/-- A simple graph `G` is $\mathcal{O}_r$-free if and only if its extended odd girth is at least
`2 * r + 3`. -/
theorem isOddCycleFamilyFree_iff_le_eoddGirth {r : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsOddCycleFamilyFree r G ↔ ((2 * r + 3 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
  constructor
  · intro hfree
    rw [SimpleGraph.le_eoddGirth]
    intro a w hw hodd
    have h3 : 3 ≤ w.length := hw.three_le_length
    obtain ⟨i, hi⟩ := hodd
    have hi1 : 1 ≤ i := by omega
    by_cases hir : i ≤ r
    · exfalso
      exact hfree i hi1 hir
        ((SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < 2 * i + 1)).mpr
          ⟨a, w, hw, hi⟩)
    · exact ENat.natCast_le_natCast.mpr (by omega)
  · intro hg i hi1 hir hcont
    obtain ⟨v, p, hp, hlen⟩ :=
      (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < 2 * i + 1)).mp hcont
    have hodd : Odd p.length := ⟨i, hlen⟩
    have hle : ((2 * r + 3 : ℕ) : ℕ∞) ≤ ((2 * i + 1 : ℕ) : ℕ∞) :=
      hg.trans (hlen ▸ hp.eoddGirth_le_length hodd)
    have hnat : 2 * r + 3 ≤ 2 * i + 1 := ENat.natCast_le_natCast.mp hle
    omega

/-- Pullback of `IsOddCycleFamilyFree` along an arbitrary graph homomorphism `f : G →g H`. -/
theorem IsOddCycleFamilyFree.of_hom {r : ℕ} {U W : Type*} {G : SimpleGraph U}
    {H : SimpleGraph W} (f : G →g H) (hH : IsOddCycleFamilyFree r H) :
    IsOddCycleFamilyFree r G := by
  rw [isOddCycleFamilyFree_iff_le_eoddGirth] at hH ⊢
  exact hH.trans (eoddGirth_le_of_hom f)

/-- For any odd integer `g ≥ 5`, a simple graph `G` is $\mathcal{O}_{(g - 3) / 2}$-free if and
only if its extended odd girth is at least `g`. -/
theorem isOddCycleFamilyFree_div_iff_le_eoddGirth {g : ℕ} (hg5 : 5 ≤ g) (hodd : Odd g)
    {V : Type*} {G : SimpleGraph V} :
    IsOddCycleFamilyFree ((g - 3) / 2) G ↔ (g : ℕ∞) ≤ G.eoddGirth := by
  obtain ⟨k, hk⟩ := hodd
  have hcalc : 2 * ((g - 3) / 2) + 3 = g := by omega
  rw [isOddCycleFamilyFree_iff_le_eoddGirth, hcalc]

end OddCycleFamily

/-! ### 2. Multicolor Odd-Cycle Ramsey Numbers and Inverse Color Complexity -/

section OddCycleRamsey

/-- The complete graph `K_n` admits a `k`-edge-coloring in which every color class is
$\mathcal{O}_r$-free. -/
def HasOddCycleFreeEdgeColoring (r n k : ℕ) : Prop :=
  ∃ C : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin k),
    ∀ c : Fin k, IsOddCycleFamilyFree r (C.labelGraph c)

/-- Definitional unfolding of `HasOddCycleFreeEdgeColoring`. -/
theorem hasOddCycleFreeEdgeColoring_def (r n k : ℕ) :
    HasOddCycleFreeEdgeColoring r n k ↔
      ∃ C : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin k),
        ∀ c : Fin k, IsOddCycleFamilyFree r (C.labelGraph c) :=
  Iff.rfl

/-- Antitonicity of `HasOddCycleFreeEdgeColoring` in the vertex count `n`. -/
theorem HasOddCycleFreeEdgeColoring.anti_mid {r n₁ n₂ k : ℕ} (hn : n₁ ≤ n₂)
    (h : HasOddCycleFreeEdgeColoring r n₂ k) : HasOddCycleFreeEdgeColoring r n₁ k := by
  obtain ⟨C, hC⟩ := h
  let g : SimpleGraph.Copy (⊤ : SimpleGraph (Fin n₁)) (⊤ : SimpleGraph (Fin n₂)) :=
    ⟨⟨Fin.castLEEmb hn, by simp⟩, (Fin.castLEEmb hn).injective⟩
  refine ⟨C.pullback g.toHom, fun c ↦ ?_⟩
  exact (hC c).of_isContained (g.isContained_labelGraph_pullback C c)

/-- Monotonicity of `HasOddCycleFreeEdgeColoring` in the number of colors `k`. -/
theorem HasOddCycleFreeEdgeColoring.mono_right {r n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasOddCycleFreeEdgeColoring r n k₁) : HasOddCycleFreeEdgeColoring r n k₂ := by
  obtain ⟨C, hC⟩ := h
  let emb : Fin k₁ ↪ Fin k₂ := Fin.castLEEmb hk
  refine ⟨C.compRight emb, fun c ↦ ?_⟩
  by_cases hc : c.val < k₁
  · let c₀ : Fin k₁ := ⟨c.val, hc⟩
    have heq : emb c₀ = c := Fin.ext rfl
    rw [← heq, C.labelGraph_compRight_of_injective emb.injective c₀]
    exact hC c₀
  · have hbot : (C.compRight emb).labelGraph c = ⊥ := by
      ext x y
      simp only [SimpleGraph.EdgeLabeling.labelGraph_adj, SimpleGraph.EdgeLabeling.compRight_apply,
        SimpleGraph.bot_adj, iff_false, not_exists]
      intro hxy hEq
      have hlt : (emb (C ⟨s(x, y), hxy⟩)).val < k₁ := (C ⟨s(x, y), hxy⟩).isLt
      rw [hEq] at hlt
      exact hc hlt
    rw [hbot]
    exact isOddCycleFamilyFree_bot r (Fin n)

/-- Antitonicity of `HasOddCycleFreeEdgeColoring` in the excluded odd-cycle parameter `r`. -/
theorem HasOddCycleFreeEdgeColoring.anti_left {r₁ r₂ n k : ℕ} (hr : r₁ ≤ r₂)
    (h : HasOddCycleFreeEdgeColoring r₂ n k) : HasOddCycleFreeEdgeColoring r₁ n k := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun c ↦ (hC c).anti_left hr⟩

/-- On `0` vertices, `HasOddCycleFreeEdgeColoring r 0 k` holds for all `r` and `k`. -/
@[simp]
theorem hasOddCycleFreeEdgeColoring_zero_vertices (r k : ℕ) :
    HasOddCycleFreeEdgeColoring r 0 k := by
  have hemp : IsEmpty (⊤ : SimpleGraph (Fin 0)).edgeSet := by
    refine ⟨fun ⟨e, _⟩ ↦ ?_⟩
    induction e using Sym2.inductionOn with | hf x _ => exact Fin.elim0 x
  exact ⟨default, fun _ ↦ isOddCycleFamilyFree_of_card_le_two r (by simp) _⟩

/-- On `1` vertex, `HasOddCycleFreeEdgeColoring r 1 k` holds for all `r` and `k`. -/
@[simp]
theorem hasOddCycleFreeEdgeColoring_one_vertex (r k : ℕ) :
    HasOddCycleFreeEdgeColoring r 1 k := by
  have hemp : IsEmpty (⊤ : SimpleGraph (Fin 1)).edgeSet := by
    refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.inductionOn with | hf x y => exact he (Subsingleton.elim x y)
  exact ⟨default, fun _ ↦ isOddCycleFamilyFree_of_card_le_two r (by simp) _⟩

/-- On `2` vertices with at least `1` color, `HasOddCycleFreeEdgeColoring r 2 k` holds. -/
theorem hasOddCycleFreeEdgeColoring_two_vertices {r k : ℕ} (hk : 1 ≤ k) :
    HasOddCycleFreeEdgeColoring r 2 k :=
  ⟨fun _ ↦ ⟨0, hk⟩, fun _ ↦ isOddCycleFamilyFree_of_card_le_two r (by simp) _⟩

/-- For `r = 0` and `1 ≤ k`, `K_n` admits an $\mathcal{O}_0$-free `k`-edge-coloring. -/
theorem hasOddCycleFreeEdgeColoring_zero_family {n k : ℕ} (hk : 1 ≤ k) :
    HasOddCycleFreeEdgeColoring 0 n k :=
  ⟨fun _ ↦ ⟨0, hk⟩, fun _ ↦ isOddCycleFamilyFree_zero _⟩

/-- For `r = 0`, `K_n` admits an $\mathcal{O}_0$-free `1`-edge-coloring. -/
@[simp]
theorem hasOddCycleFreeEdgeColoring_zero_one (n : ℕ) :
    HasOddCycleFreeEdgeColoring 0 n 1 :=
  hasOddCycleFreeEdgeColoring_zero_family le_rfl

/-- The multicolor Ramsey number $R_k(\mathcal{O}_p)$ of the odd-cycle family $\mathcal{O}_p$,
defined as the least `N : ℕ` for which `K_N` admits no $\mathcal{O}_p$-free `k`-edge-coloring. -/
noncomputable def oddCycleFamilyRamsey (p k : ℕ) : ℕ :=
  sInf {N : ℕ | ¬ HasOddCycleFreeEdgeColoring p N k}

/-- Definitional unfolding of `oddCycleFamilyRamsey`. -/
theorem oddCycleFamilyRamsey_def (p k : ℕ) :
    oddCycleFamilyRamsey p k = sInf {N : ℕ | ¬ HasOddCycleFreeEdgeColoring p N k} :=
  rfl

/-- The multicolor cycle Ramsey number $R_k(C_\ell)$, defined via `SimpleGraph.edgeRamseyNumber`
for `k` copies of `SimpleGraph.cycleGraph ℓ`. -/
noncomputable def oddCycleRamsey (ℓ k : ℕ) : ℕ :=
  SimpleGraph.edgeRamseyNumber (fun _ : Fin k ↦ SimpleGraph.cycleGraph ℓ)

/-- Definitional unfolding of `oddCycleRamsey`. -/
theorem oddCycleRamsey_def (ℓ k : ℕ) :
    oddCycleRamsey ℓ k =
      SimpleGraph.edgeRamseyNumber (fun _ : Fin k ↦ SimpleGraph.cycleGraph ℓ) :=
  rfl

/-- Consistency of `oddCycleRamsey 3 k` with the multicolor triangle Ramsey number
`SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ 3)`. -/
theorem oddCycleRamsey_three_eq_multicolorCliqueRamsey (k : ℕ) :
    oddCycleRamsey 3 k = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ 3) := by
  simp only [oddCycleRamsey_def, SimpleGraph.multicolorCliqueRamsey_def,
    SimpleGraph.cycleGraph_three_eq_top]

/-- At `N = oddCycleRamsey (2 * i + 1) k` with `1 ≤ i ≤ p`, `K_N` admits no $\mathcal{O}_p$-free
`k`-edge-coloring. -/
theorem not_hasOddCycleFreeEdgeColoring_oddCycleRamsey {p i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p)
    (k : ℕ) : ¬ HasOddCycleFreeEdgeColoring p (oddCycleRamsey (2 * i + 1) k) k := by
  rintro ⟨C, hC⟩
  have hR := SimpleGraph.isEdgeRamsey_top_edgeRamseyNumber
    (fun _ : Fin k ↦ SimpleGraph.cycleGraph (2 * i + 1))
  rw [← oddCycleRamsey_def, SimpleGraph.isEdgeRamsey_iff] at hR
  obtain ⟨c, hc⟩ := hR C
  exact hC c i hi1 hip hc

/-- For `1 ≤ p`, the set `{N : ℕ | ¬ HasOddCycleFreeEdgeColoring p N k}` is nonempty. -/
theorem nonempty_not_hasOddCycleFreeEdgeColoring {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    {N : ℕ | ¬ HasOddCycleFreeEdgeColoring p N k}.Nonempty :=
  ⟨oddCycleRamsey (2 * p + 1) k, not_hasOddCycleFreeEdgeColoring_oddCycleRamsey hp le_rfl k⟩

/-- Attainment of `oddCycleFamilyRamsey`: for `1 ≤ p`, `K_{R_k(\mathcal{O}_p)}` admits no
$\mathcal{O}_p$-free `k`-edge-coloring. -/
theorem not_hasOddCycleFreeEdgeColoring_oddCycleFamilyRamsey {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    ¬ HasOddCycleFreeEdgeColoring p (oddCycleFamilyRamsey p k) k :=
  Nat.sInf_mem (nonempty_not_hasOddCycleFreeEdgeColoring hp k)

/-- Upper-threshold characterization of `oddCycleFamilyRamsey` for `1 ≤ p`. -/
theorem oddCycleFamilyRamsey_le_iff {p k n : ℕ} (hp : 1 ≤ p) :
    oddCycleFamilyRamsey p k ≤ n ↔ ¬ HasOddCycleFreeEdgeColoring p n k := by
  refine ⟨fun hle hn ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact not_hasOddCycleFreeEdgeColoring_oddCycleFamilyRamsey hp k (hn.anti_mid hle)

/-- Strict lower-bound Galois characterization of `oddCycleFamilyRamsey` for `1 ≤ p`. -/
theorem lt_oddCycleFamilyRamsey_iff {p k n : ℕ} (hp : 1 ≤ p) :
    n < oddCycleFamilyRamsey p k ↔ HasOddCycleFreeEdgeColoring p n k := by
  rw [← not_le, oddCycleFamilyRamsey_le_iff hp, not_not]

/-- Antitonicity of `oddCycleFamilyRamsey` in `p` (`1 ≤ p₁ ≤ p₂`). -/
theorem oddCycleFamilyRamsey_anti_left {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) (k : ℕ) :
    oddCycleFamilyRamsey p₂ k ≤ oddCycleFamilyRamsey p₁ k := by
  rw [oddCycleFamilyRamsey_le_iff (hp₁.trans hp)]
  exact fun h ↦ not_hasOddCycleFreeEdgeColoring_oddCycleFamilyRamsey hp₁ k (h.anti_left hp)

/-- Monotonicity of `oddCycleFamilyRamsey` in the number of colors `k` (`1 ≤ p`). -/
theorem oddCycleFamilyRamsey_mono_right {p k₁ k₂ : ℕ} (hp : 1 ≤ p) (hk : k₁ ≤ k₂) :
    oddCycleFamilyRamsey p k₁ ≤ oddCycleFamilyRamsey p k₂ := by
  rw [oddCycleFamilyRamsey_le_iff hp]
  exact fun h ↦ not_hasOddCycleFreeEdgeColoring_oddCycleFamilyRamsey hp k₂ (h.mono_right hk)

/-- With `0` colors and `1 ≤ p`, `oddCycleFamilyRamsey p 0 = 2`. -/
theorem oddCycleFamilyRamsey_zero_colors {p : ℕ} (hp : 1 ≤ p) :
    oddCycleFamilyRamsey p 0 = 2 := by
  refine le_antisymm ((oddCycleFamilyRamsey_le_iff hp).mpr ?_) ?_
  · rintro ⟨C, -⟩
    exact Fin.elim0 (C ⟨s(0, 1), by decide⟩)
  · rw [Nat.add_one_le_iff, lt_oddCycleFamilyRamsey_iff hp]
    exact hasOddCycleFreeEdgeColoring_one_vertex p 0

/-- For `1 ≤ p` and `1 ≤ k`, `3 ≤ oddCycleFamilyRamsey p k`. -/
theorem three_le_oddCycleFamilyRamsey {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    3 ≤ oddCycleFamilyRamsey p k := by
  rw [Nat.add_one_le_iff, lt_oddCycleFamilyRamsey_iff hp]
  exact hasOddCycleFreeEdgeColoring_two_vertices hk

/-- For `1 ≤ i ≤ p`, `oddCycleFamilyRamsey p k ≤ oddCycleRamsey (2 * i + 1) k`. -/
theorem oddCycleFamilyRamsey_le_oddCycleRamsey_of_le {p i k : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    oddCycleFamilyRamsey p k ≤ oddCycleRamsey (2 * i + 1) k :=
  Nat.sInf_le (not_hasOddCycleFreeEdgeColoring_oddCycleRamsey hi1 hip k)

/-- Since $C_{2p+1} \in \mathcal{O}_p$ for `1 ≤ p`,
`oddCycleFamilyRamsey p k ≤ oddCycleRamsey (2 * p + 1) k`. -/
theorem oddCycleFamilyRamsey_le_oddCycleRamsey {p k : ℕ} (hp : 1 ≤ p) :
    oddCycleFamilyRamsey p k ≤ oddCycleRamsey (2 * p + 1) k :=
  oddCycleFamilyRamsey_le_oddCycleRamsey_of_le hp le_rfl

private lemma multicolorCliqueRamsey_update_two_le (m : ℕ) (f : Fin (m + 2) → ℕ)
    (i : Fin (m + 2)) :
    SimpleGraph.multicolorCliqueRamsey (Function.update f i 2) ≤
      SimpleGraph.multicolorCliqueRamsey (fun j : Fin (m + 1) ↦ f (i.succAbove j)) := by
  set M := SimpleGraph.multicolorCliqueRamsey (fun j : Fin (m + 1) ↦ f (i.succAbove j))
  rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff]
  intro C
  by_cases hex : ∃ e : (⊤ : SimpleGraph (Fin M)).edgeSet, C e = i
  · obtain ⟨⟨e, he⟩, hCe⟩ := hex
    induction e using Sym2.inductionOn with | hf u v =>
    have hadj : (C.labelGraph i).Adj u v :=
      (SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr ⟨he, hCe⟩
    refine ⟨i, ?_⟩
    rw [Function.update_self]
    refine ⟨⟨⟨fun x ↦ if x = 0 then u else v, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
    · fin_cases x <;> fin_cases y
      exacts [(hxy rfl).elim, hadj, hadj.symm, (hxy rfl).elim]
    · fin_cases x <;> fin_cases y
      exacts [rfl, (he hxy).elim, (he hxy.symm).elim, rfl]
  · push Not at hex
    let C' : (⊤ : SimpleGraph (Fin M)).EdgeLabeling (Fin (m + 1)) :=
      fun e ↦ (Fin.exists_succAbove_eq (hex e)).choose
    have hC'_eq : C'.compRight i.succAbove = C := by
      funext e
      exact (Fin.exists_succAbove_eq (hex e)).choose_spec
    obtain ⟨j, hj⟩ := SimpleGraph.isEdgeRamsey_iff.mp
      (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey
        (fun j : Fin (m + 1) ↦ f (i.succAbove j))) C'
    have hlg : C.labelGraph (i.succAbove j) = C'.labelGraph j := by
      rw [← hC'_eq]
      exact C'.labelGraph_compRight_of_injective (Fin.succAbove_right_injective) j
    refine ⟨i.succAbove j, ?_⟩
    rw [Function.update_of_ne (Fin.succAbove_ne i j), hlg]
    exact hj

/-- **Greenwood–Gleason classical upper bound for multicolor triangle Ramsey numbers**:
for every `1 ≤ k`, `oddCycleRamsey 3 k ≤ 3 * k.factorial`. -/
theorem oddCycleRamsey_three_le_three_mul_factorial {k : ℕ} (hk : 1 ≤ k) :
    oddCycleRamsey 3 k ≤ 3 * k.factorial := by
  rw [oddCycleRamsey_three_eq_multicolorCliqueRamsey]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [SimpleGraph.multicolorCliqueRamsey_unique]
    decide
  | succ m ih =>
    have hrec := SimpleGraph.multicolorCliqueRamsey_add_card_le
      (k := fun _ : Fin (m + 2) ↦ 3) (fun _ ↦ by decide)
    rw [Fintype.card_fin] at hrec
    change SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m + 2) ↦ 3) + (m + 2) ≤
      2 + ∑ i : Fin (m + 2),
        SimpleGraph.multicolorCliqueRamsey (Function.update (fun _ : Fin (m + 2) ↦ 3) i 2) at hrec
    have hsum : ∑ i : Fin (m + 2),
        SimpleGraph.multicolorCliqueRamsey (Function.update (fun _ : Fin (m + 2) ↦ 3) i 2) ≤
        (m + 2) * SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m + 1) ↦ 3) := by
      calc ∑ i : Fin (m + 2),
            SimpleGraph.multicolorCliqueRamsey (Function.update (fun _ : Fin (m + 2) ↦ 3) i 2)
          ≤ ∑ _i : Fin (m + 2),
              SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m + 1) ↦ 3) :=
            Finset.sum_le_sum fun i _ ↦
              multicolorCliqueRamsey_update_two_le m (fun _ ↦ 3) i
        _ = (m + 2) * SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m + 1) ↦ 3) := by
            simp
    have hle1 : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m + 2) ↦ 3) ≤
        (m + 2) * SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m + 1) ↦ 3) := by
      omega
    calc SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m + 2) ↦ 3)
        ≤ (m + 2) * SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m + 1) ↦ 3) := hle1
      _ ≤ (m + 2) * (3 * (m + 1).factorial) := Nat.mul_le_mul_left (m + 2) ih
      _ = 3 * (m + 2).factorial := by rw [Nat.factorial_succ (m + 1)]; ring

/-- **Factorial upper bound for $R_k(\mathcal{O}_p)$**: for `1 ≤ p` and `1 ≤ k`,
`oddCycleFamilyRamsey p k ≤ 3 * k.factorial`. -/
theorem oddCycleFamilyRamsey_le_three_mul_factorial {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    oddCycleFamilyRamsey p k ≤ 3 * k.factorial :=
  (oddCycleFamilyRamsey_le_oddCycleRamsey_of_le le_rfl hp).trans
    (oddCycleRamsey_three_le_three_mul_factorial hk)

/-- The inverse color-complexity function $a_r(n)$: the minimum positive number of colors `a ≥ 1`
in an $\mathcal{O}_r$-free edge-coloring of `K_n`. -/
noncomputable def minOddCycleFreeColors (r n : ℕ) : ℕ :=
  sInf {a : ℕ | 1 ≤ a ∧ HasOddCycleFreeEdgeColoring r n a}

/-- Definitional unfolding of `minOddCycleFreeColors`. -/
theorem minOddCycleFreeColors_def (r n : ℕ) :
    minOddCycleFreeColors r n = sInf {a : ℕ | 1 ≤ a ∧ HasOddCycleFreeEdgeColoring r n a} :=
  rfl

/-- Assigning each edge of `K_n` a distinct color witnesses that
`{a : ℕ | 1 ≤ a ∧ HasOddCycleFreeEdgeColoring r n a}` is nonempty for all `r, n : ℕ`. -/
theorem nonempty_minOddCycleFreeColors_set (r n : ℕ) :
    {a : ℕ | 1 ≤ a ∧ HasOddCycleFreeEdgeColoring r n a}.Nonempty := by
  classical
  let m := Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet
  let eqv : (⊤ : SimpleGraph (Fin n)).edgeSet ≃ Fin m := Fintype.equivFin _
  let C : (⊤ : SimpleGraph (Fin n)).EdgeLabeling (Fin (m + 1)) :=
    fun e ↦ Fin.castSucc (eqv e)
  have hC_inj : Function.Injective C := (Fin.castSucc_injective m).comp eqv.injective
  refine ⟨m + 1, Nat.succ_pos m, C, fun c i hi1 _ ⟨f⟩ ↦ ?_⟩
  let u₀ : Fin (2 * i + 1) := ⟨0, by omega⟩
  let u₁ : Fin (2 * i + 1) := ⟨1, by omega⟩
  let u₂ : Fin (2 * i + 1) := ⟨2 * i, by omega⟩
  have hadj₁ : (SimpleGraph.cycleGraph (2 * i + 1)).Adj u₀ u₁ := by
    rw [SimpleGraph.cycleGraph_adj']
    right
    simp [u₀, u₁]
  have hadj₂ : (SimpleGraph.cycleGraph (2 * i + 1)).Adj u₀ u₂ := by
    rw [SimpleGraph.cycleGraph_adj']
    left
    change ((0 : Fin (2 * i + 1)) - ⟨2 * i, by omega⟩).val = 1
    have hsub : (0 : Fin (2 * i + 1)) - ⟨2 * i, by omega⟩ = ⟨1, by omega⟩ := by
      apply Fin.eq_of_val_eq
      rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def]; omega)]
      simp
    rw [hsub]
  obtain ⟨hne₁, hget₁⟩ :=
    (SimpleGraph.EdgeLabeling.labelGraph_adj (f u₀) (f u₁)).mp (f.toHom.map_adj hadj₁)
  obtain ⟨hne₂, hget₂⟩ :=
    (SimpleGraph.EdgeLabeling.labelGraph_adj (f u₀) (f u₂)).mp (f.toHom.map_adj hadj₂)
  have heq_edge : (⟨s(f u₀, f u₁), hne₁⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) =
      ⟨s(f u₀, f u₂), hne₂⟩ :=
    hC_inj (hget₁.trans hget₂.symm)
  have hsym : s(f u₀, f u₁) = s(f u₀, f u₂) := congrArg Subtype.val heq_edge
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨_, h12⟩ | ⟨h02, _⟩
  · have hval : (1 : ℕ) = 2 * i := congrArg Fin.val (f.injective h12)
    omega
  · have hval : (0 : ℕ) = 2 * i := congrArg Fin.val (f.injective h02)
    omega

/-- Attainment of `minOddCycleFreeColors`: `1 ≤ minOddCycleFreeColors r n`. -/
theorem one_le_minOddCycleFreeColors (r n : ℕ) : 1 ≤ minOddCycleFreeColors r n :=
  (Nat.sInf_mem (nonempty_minOddCycleFreeColors_set r n)).1

/-- Attainment of `minOddCycleFreeColors`: `K_n` admits an $\mathcal{O}_r$-free edge-coloring
with `minOddCycleFreeColors r n` colors. -/
theorem hasOddCycleFreeEdgeColoring_minOddCycleFreeColors (r n : ℕ) :
    HasOddCycleFreeEdgeColoring r n (minOddCycleFreeColors r n) :=
  (Nat.sInf_mem (nonempty_minOddCycleFreeColors_set r n)).2

/-- Upper-bound characterization of `minOddCycleFreeColors` for `1 ≤ k`. -/
theorem minOddCycleFreeColors_le_iff {r n k : ℕ} (hk : 1 ≤ k) :
    minOddCycleFreeColors r n ≤ k ↔ HasOddCycleFreeEdgeColoring r n k :=
  ⟨fun hle ↦ (hasOddCycleFreeEdgeColoring_minOddCycleFreeColors r n).mono_right hle,
    fun h ↦ Nat.sInf_le ⟨hk, h⟩⟩

/-- For `r = 0`, `minOddCycleFreeColors 0 n = 1` for every `n : ℕ`. -/
@[simp]
theorem minOddCycleFreeColors_zero (n : ℕ) : minOddCycleFreeColors 0 n = 1 :=
  le_antisymm
    ((minOddCycleFreeColors_le_iff le_rfl).mpr (hasOddCycleFreeEdgeColoring_zero_one n))
    (one_le_minOddCycleFreeColors 0 n)

/-- Monotonicity of `minOddCycleFreeColors` in the vertex count `n`. -/
theorem minOddCycleFreeColors_mono_right {r n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    minOddCycleFreeColors r n₁ ≤ minOddCycleFreeColors r n₂ :=
  (minOddCycleFreeColors_le_iff (one_le_minOddCycleFreeColors r n₂)).mpr
    ((hasOddCycleFreeEdgeColoring_minOddCycleFreeColors r n₂).anti_mid hn)

/-- Monotonicity of `minOddCycleFreeColors` in the excluded cycle parameter `r`. -/
theorem minOddCycleFreeColors_mono_left {r₁ r₂ n : ℕ} (hr : r₁ ≤ r₂) :
    minOddCycleFreeColors r₁ n ≤ minOddCycleFreeColors r₂ n :=
  (minOddCycleFreeColors_le_iff (one_le_minOddCycleFreeColors r₂ n)).mpr
    ((hasOddCycleFreeEdgeColoring_minOddCycleFreeColors r₂ n).anti_left hr)

/-- **Inverse Galois equivalence between $a_p(n)$ and $R_k(\mathcal{O}_p)$**: for `1 ≤ p` and
`1 ≤ k`, `minOddCycleFreeColors p n ≤ k ↔ n < oddCycleFamilyRamsey p k`. -/
theorem minOddCycleFreeColors_le_iff_lt_oddCycleFamilyRamsey {p n k : ℕ} (hp : 1 ≤ p)
    (hk : 1 ≤ k) :
    minOddCycleFreeColors p n ≤ k ↔ n < oddCycleFamilyRamsey p k := by
  rw [minOddCycleFreeColors_le_iff hk, lt_oddCycleFamilyRamsey_iff hp]

end OddCycleRamsey

/-! ### 3. $\chi$-Amenability and Strict Vector Chromatic Number -/

section ChiAmenable

/-- A real-valued finite graph parameter `f` is **$\chi$-amenable** if it is nonnegative,
submultiplicative under graph unions on a common vertex set, and admits a constant `C ≥ 1` such
that every finite graph `G` contains a subgraph `G'` satisfying `f G / C ≤ f G'` and
`χ(G') ≤ C * f G'`. -/
def IsChiAmenable (f : ∀ {V : Type u} [Fintype V], SimpleGraph V → ℝ) : Prop :=
  (∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 0 ≤ f G) ∧
  (∀ {V : Type u} [Fintype V] (G₁ G₂ : SimpleGraph V), f (G₁ ⊔ G₂) ≤ f G₁ * f G₂) ∧
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ G' : G.Subgraph,
      ∀ [Fintype G'.verts],
        f G / C ≤ f G'.coe ∧ (G'.coe.chromaticNumber.toNat : ℝ) ≤ C * f G'.coe

/-- Definitional unfolding of `IsChiAmenable`. -/
theorem isChiAmenable_def (f : ∀ {V : Type u} [Fintype V], SimpleGraph V → ℝ) :
    IsChiAmenable f ↔
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 0 ≤ f G) ∧
      (∀ {V : Type u} [Fintype V] (G₁ G₂ : SimpleGraph V), f (G₁ ⊔ G₂) ≤ f G₁ * f G₂) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        ∃ G' : G.Subgraph,
          ∀ [Fintype G'.verts],
            f G / C ≤ f G'.coe ∧ (G'.coe.chromaticNumber.toNat : ℝ) ≤ C * f G'.coe :=
  Iff.rfl

/-- Iterated union submultiplicativity of a $\chi$-amenable graph parameter over a nonempty finite
index family `Fin K` (`1 ≤ K`). -/
theorem IsChiAmenable.iSup_fin_le_prod {f : ∀ {V : Type u} [Fintype V], SimpleGraph V → ℝ}
    (hf : IsChiAmenable f) {V : Type u} [Fintype V] {K : ℕ} (hK : 1 ≤ K)
    (H : Fin K → SimpleGraph V) :
    f (⨆ i : Fin K, H i) ≤ ∏ i : Fin K, f (H i) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  clear hK
  induction m with
  | zero =>
    have hiSup : (⨆ i : Fin 1, H i) = H 0 := by
      apply le_antisymm
      · exact iSup_le fun i ↦ by rw [Subsingleton.elim i 0]
      · exact le_iSup H 0
    rw [hiSup, Fin.prod_univ_one]
  | succ m ih =>
    have hiSup : (⨆ i : Fin (m + 2), H i) = H 0 ⊔ ⨆ j : Fin (m + 1), H j.succ := by
      apply le_antisymm
      · refine iSup_le (Fin.cases le_sup_left fun j ↦ ?_)
        exact (le_iSup (fun k : Fin (m + 1) ↦ H k.succ) j).trans le_sup_right
      · exact sup_le (le_iSup H 0) (iSup_le fun j ↦ le_iSup H j.succ)
    rw [hiSup, Fin.prod_univ_succ]
    calc f (H 0 ⊔ ⨆ j : Fin (m + 1), H j.succ)
        ≤ f (H 0) * f (⨆ j : Fin (m + 1), H j.succ) := hf.2.1 _ _
      _ ≤ f (H 0) * ∏ j : Fin (m + 1), f (H j.succ) :=
          mul_le_mul_of_nonneg_left (ih (fun j ↦ H j.succ)) (hf.1 (H 0))

end ChiAmenable

section StrictVectorChromaticNumber

/-- The feasible matrix set $\mathcal{M}_G$ for the strict vector chromatic number: real
positive-semidefinite matrices `M` with unit diagonal vanishing on non-adjacent distinct vertex
pairs of `G`. -/
def strictVectorMatrixSet {V : Type*} (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {M : Matrix V V ℝ | M.PosSemidef ∧ (∀ u : V, M u u = 1) ∧
    ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0}

/-- Definitional unfolding of `strictVectorMatrixSet`. -/
theorem strictVectorMatrixSet_def {V : Type*} (G : SimpleGraph V) :
    strictVectorMatrixSet G =
      {M : Matrix V V ℝ | M.PosSemidef ∧ (∀ u : V, M u u = 1) ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0} :=
  rfl

/-- Membership characterization for `strictVectorMatrixSet`. -/
@[simp, grind =]
theorem mem_strictVectorMatrixSet_iff {V : Type*} {G : SimpleGraph V} {M : Matrix V V ℝ} :
    M ∈ strictVectorMatrixSet G ↔
      M.PosSemidef ∧ (∀ u : V, M u u = 1) ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0 :=
  Iff.rfl

/-- The identity matrix belongs to `strictVectorMatrixSet G`. -/
theorem one_mem_strictVectorMatrixSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (1 : Matrix V V ℝ) ∈ strictVectorMatrixSet G :=
  ⟨Matrix.PosSemidef.one, Matrix.one_apply_eq,
    fun _ _ huv _ ↦ Matrix.one_apply_ne huv⟩

/-- `strictVectorMatrixSet G` is always nonempty. -/
theorem strictVectorMatrixSet_nonempty {V : Type*} (G : SimpleGraph V) :
    (strictVectorMatrixSet G).Nonempty := by
  classical
  exact ⟨1, one_mem_strictVectorMatrixSet G⟩

/-- Monotonicity of `strictVectorMatrixSet` under subgraph inclusion `G₁ ≤ G₂`. -/
theorem strictVectorMatrixSet_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    strictVectorMatrixSet G₁ ⊆ strictVectorMatrixSet G₂ :=
  fun _ ⟨hpsd, hdiag, hoff⟩ ↦ ⟨hpsd, hdiag, fun u v huv hna ↦ hoff u v huv (fun ha ↦ hna (hle ha))⟩

/-- `strictVectorMatrixSet G` is closed in `Matrix V V ℝ`. -/
theorem isClosed_strictVectorMatrixSet {V : Type*} (G : SimpleGraph V) :
    IsClosed (strictVectorMatrixSet G) := by
  have h1 : IsClosed {M : Matrix V V ℝ | M.PosSemidef} := isClosed_setOfPred_posSemidef
  have h2 : IsClosed {M : Matrix V V ℝ | ∀ u : V, M u u = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_eq (continuous_id.matrix_elem u u) continuous_const
  have h3 : IsClosed {M : Matrix V V ℝ | ∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq (continuous_id.matrix_elem u v) continuous_const
  exact h1.inter (h2.inter h3)

/-- `strictVectorMatrixSet G` is compact in `Matrix V V ℝ`. -/
theorem isCompact_strictVectorMatrixSet {V : Type*} (G : SimpleGraph V) :
    IsCompact (strictVectorMatrixSet G) := by
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset
    (isClosed_strictVectorMatrixSet G) fun M ⟨hpsd, hdiag, _⟩ ↦ Set.mem_matrix.mpr fun u v ↦ ?_
  have hle : ‖M u v‖ ≤ 1 := hpsd.norm_le_one_of_apply_self_eq_one (hdiag u) (hdiag v)
  rwa [Real.norm_eq_abs, abs_le] at hle

/-- The **strict vector chromatic number** $\overline{\vartheta}(G)$ of a finite simple graph `G`,
defined as the supremum of the Euclidean operator norm `‖M‖` over `M ∈ strictVectorMatrixSet G`. -/
noncomputable def strictVectorChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  sSup ((fun M : Matrix V V ℝ ↦ ‖M‖) '' strictVectorMatrixSet G)

/-- Definitional unfolding of `strictVectorChromaticNumber` under any `[DecidableEq V]`. -/
theorem strictVectorChromaticNumber_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    strictVectorChromaticNumber G =
      sSup ((fun M : Matrix V V ℝ ↦ ‖M‖) '' strictVectorMatrixSet G) :=
  rfl

/-- Boundedness of operator norms on `strictVectorMatrixSet G`. -/
theorem bddAbove_image_strictVectorMatrixSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    BddAbove ((fun M : Matrix V V ℝ ↦ ‖M‖) '' strictVectorMatrixSet G) :=
  (isCompact_strictVectorMatrixSet G).bddAbove_image continuous_norm.continuousOn

/-- Every feasible matrix `M ∈ strictVectorMatrixSet G` satisfies
`‖M‖ ≤ strictVectorChromaticNumber G`. -/
theorem norm_le_strictVectorChromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} (hM : M ∈ strictVectorMatrixSet G) :
    ‖M‖ ≤ strictVectorChromaticNumber G := by
  rw [strictVectorChromaticNumber_def]
  exact le_csSup (bddAbove_image_strictVectorMatrixSet G) ⟨M, hM, rfl⟩

/-- **Attainment of the strict vector chromatic number**: there exists `M ∈ strictVectorMatrixSet G`
achieving `‖M‖ = strictVectorChromaticNumber G`. -/
theorem exists_mem_strictVectorMatrixSet_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ M ∈ strictVectorMatrixSet G, ‖M‖ = strictVectorChromaticNumber G := by
  obtain ⟨M, hM, hmax⟩ := (isCompact_strictVectorMatrixSet G).exists_isMaxOn
    (strictVectorMatrixSet_nonempty G) continuous_norm.continuousOn
  refine ⟨M, hM, le_antisymm (norm_le_strictVectorChromaticNumber hM) ?_⟩
  rw [strictVectorChromaticNumber_def]
  exact csSup_le ((strictVectorMatrixSet_nonempty G).image _)
    (by rintro _ ⟨M', hM', rfl⟩; exact hmax hM')

/-- On a nonempty finite vertex set with decidable equality, every `M ∈ strictVectorMatrixSet G`
has Euclidean operator norm equal to its largest eigenvalue `λ_max(M)`. -/
theorem l2_opNorm_eq_eigenvalues₀_zero_of_mem_strictVectorMatrixSet {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : M ∈ strictVectorMatrixSet G) :
    ‖M‖ = hM.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hM.1.l2_opNorm_eq_eigenvalues₀_zero

/-- On a nonempty finite vertex set with decidable equality, `strictVectorChromaticNumber G`
equals the supremum of largest eigenvalues `λ_max(M)` over `M ∈ strictVectorMatrixSet G`. -/
theorem strictVectorChromaticNumber_eq_sSup_eigenvalues₀_zero {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] (G : SimpleGraph V) :
    strictVectorChromaticNumber G =
      sSup {r : ℝ | ∃ (M : Matrix V V ℝ) (hM : M ∈ strictVectorMatrixSet G),
        r = hM.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩} := by
  rw [strictVectorChromaticNumber_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨M, hM, hr⟩ ↦ ⟨M, hM, hr.symm.trans hM.1.l2_opNorm_eq_eigenvalues₀_zero⟩,
    fun ⟨M, hM, hr⟩ ↦ ⟨M, hM, hM.1.l2_opNorm_eq_eigenvalues₀_zero.trans hr.symm⟩⟩

/-- **Duality identity $\overline{\vartheta}(G) = \vartheta(\overline{G})$**: for every finite
simple graph `G`, the strict vector chromatic number equals the Lovász $\vartheta$-number of the
complement graph `Gᶜ`. -/
theorem strictVectorChromaticNumber_eq_lovaszTheta_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    strictVectorChromaticNumber G = Gᶜ.lovaszTheta := by
  classical
  by_cases hV : IsEmpty V
  · have h1 : strictVectorChromaticNumber G = 0 := by
      obtain ⟨M, _, hM_eq⟩ := exists_mem_strictVectorMatrixSet_eq G
      have hM0 : M = 0 := Matrix.ext fun i ↦ isEmptyElim i
      rw [← hM_eq, hM0, norm_zero]
    have hemp : Gᶜ.lovaszThetaSet = ∅ := Set.ext fun B ↦ by
      simp only [SimpleGraph.mem_lovaszThetaSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ htr
      have h0 : B.trace = 0 := by simp [Matrix.trace]
      linarith
    rw [h1, SimpleGraph.lovaszTheta_def, hemp, Set.image_empty, Real.sSup_empty]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    apply le_antisymm
    · obtain ⟨M, hM, hM_eq⟩ := exists_mem_strictVectorMatrixSet_eq G
      rcases hM with ⟨hM_psd, hM_diag, hM_off⟩
      let lam : ℝ := hM_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
      have hnorm_eq : ‖M‖ = lam := hM_psd.l2_opNorm_eq_eigenvalues₀_zero
      let eqv : Fin (Fintype.card V) ≃ V :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      let u : V → ℝ :=
        (hM_psd.isHermitian.eigenvectorBasis (eqv ⟨0, Fintype.card_pos⟩)).ofLp
      have hu_norm : u ⬝ᵥ u = 1 := by
        have hsq := congrArg (· ^ 2)
          (hM_psd.isHermitian.eigenvectorBasis.norm_eq_one (eqv ⟨0, Fintype.card_pos⟩))
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          one_pow] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        simpa only [dotProduct, sq] using hsq
      have hu_eig : M *ᵥ u = lam • u := by
        have h := hM_psd.isHermitian.mulVec_eigenvectorBasis (eqv ⟨0, Fintype.card_pos⟩)
        rwa [hM_psd.isHermitian.eigenvalues_apply_equivOfCardEq] at h
      let B : Matrix V V ℝ := Matrix.diagonal u * M * Matrix.diagonal u
      have hB_mem : B ∈ Gᶜ.lovaszThetaSet := by
        refine ⟨?_, ?_, fun i j ⟨hne, hna⟩ ↦ ?_⟩
        · have hD : (Matrix.diagonal u)ᴴ = Matrix.diagonal u := by
            rw [Matrix.diagonal_conjTranspose]; rfl
          simpa only [B, hD] using hM_psd.conjTranspose_mul_mul_same (Matrix.diagonal u)
        · simpa only [B, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
            Matrix.mul_diagonal, hM_diag, mul_one, dotProduct] using hu_norm
        · simp [B, Matrix.diagonal_mul, Matrix.mul_diagonal, hM_off i j hne hna]
      have hB_sum : (∑ i : V, ∑ j : V, B i j) = lam := by
        have hquad : (∑ i : V, ∑ j : V, B i j) = u ⬝ᵥ (M *ᵥ u) := by
          simp only [B, Matrix.diagonal_mul, Matrix.mul_diagonal, dotProduct, Matrix.mulVec,
            Finset.mul_sum, mul_assoc]
        rw [hquad, hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one]
      rw [← hM_eq, hnorm_eq, ← hB_sum]
      exact SimpleGraph.sum_le_lovaszTheta hB_mem
    · obtain ⟨Y, hY_mem, hY_sum⟩ := Gᶜ.exists_mem_lovaszThetaSet_eq_lovaszTheta
      obtain ⟨C, hC_psd, hC_diag, hC_zero, hC_quad⟩ :=
        SimpleGraph.exists_posSemidef_diag_one_quadForm_eq_of_mem_lovaszThetaSet_compl hY_mem
      have hC_mem : C ∈ strictVectorMatrixSet G := ⟨hC_psd, hC_diag, hC_zero⟩
      let x : V → ℝ := fun u ↦ Real.sqrt (Y.diag u)
      have hx_norm : x ⬝ᵥ x = 1 :=
        (Finset.sum_congr rfl fun _ _ ↦ Real.mul_self_sqrt hY_mem.1.diag_nonneg).trans hY_mem.2.1
      have hx_C : x ⬝ᵥ (C *ᵥ x) = Gᶜ.lovaszTheta := by
        rw [← hY_sum, ← hC_quad]
        simp only [x, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      have hC_symm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC_psd.isHermitian
      have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero hC_symm x
      rw [hx_C, hx_norm, mul_one] at hray
      have heig_eq : hC_symm.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = ‖C‖ :=
        hC_psd.l2_opNorm_eq_eigenvalues₀_zero.symm
      rw [heig_eq] at hray
      exact hray.trans (norm_le_strictVectorChromaticNumber hC_mem)

/-- Nonnegativity of `strictVectorChromaticNumber G`. -/
theorem strictVectorChromaticNumber_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ strictVectorChromaticNumber G := by
  classical
  obtain ⟨M, _, hM_eq⟩ := exists_mem_strictVectorMatrixSet_eq G
  exact hM_eq ▸ norm_nonneg M

/-- On an empty vertex type, `strictVectorChromaticNumber G = 0`. -/
@[simp]
theorem strictVectorChromaticNumber_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : strictVectorChromaticNumber G = 0 := by
  classical
  obtain ⟨M, _, hM_eq⟩ := exists_mem_strictVectorMatrixSet_eq G
  have hM0 : M = 0 := Matrix.ext fun i ↦ isEmptyElim i
  rw [← hM_eq, hM0, norm_zero]

/-- On any nonempty finite vertex set, `1 ≤ strictVectorChromaticNumber G`. -/
theorem one_le_strictVectorChromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ strictVectorChromaticNumber G := by
  rw [strictVectorChromaticNumber_eq_lovaszTheta_compl]
  exact Gᶜ.one_le_lovaszTheta

/-- Subgraph monotonicity of `strictVectorChromaticNumber`. -/
theorem strictVectorChromaticNumber_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) :
    strictVectorChromaticNumber G₁ ≤ strictVectorChromaticNumber G₂ := by
  classical
  rw [strictVectorChromaticNumber_def, strictVectorChromaticNumber_def]
  exact csSup_le_csSup (bddAbove_image_strictVectorMatrixSet G₂)
    ((strictVectorMatrixSet_nonempty G₁).image _)
    (Set.image_mono (strictVectorMatrixSet_mono hle))

/-- Graph-isomorphism invariance of `strictVectorChromaticNumber`. -/
theorem strictVectorChromaticNumber_congr {U W : Type*} [Fintype U] [Fintype W]
    {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) :
    strictVectorChromaticNumber G = strictVectorChromaticNumber H := by
  rw [strictVectorChromaticNumber_eq_lovaszTheta_compl,
    strictVectorChromaticNumber_eq_lovaszTheta_compl]
  exact SimpleGraph.lovaszTheta_congr
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
        exact and_congr e.injective.ne_iff (not_congr e.map_rel_iff) }

end StrictVectorChromaticNumber

end Papers.arxiv_2608_02522
