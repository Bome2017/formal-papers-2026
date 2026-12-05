module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.28083/README.md.
-/

public import Mathlib.Order.Minimal
public import Papers.arxiv_2608_28083.CombinatorialFormula
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.List.Chain
import Mathlib.Order.Sum.Order

/-!
# HHHKR Lexicographic Order and Admissible Paths for Binomial Edge Ideals

This module develops in Lean with standard axioms the HHHKR lexicographic order and admissible-path
foundations for binomial edge ideals (`Preliminaries.tex`):
- The HHHKR lexicographic monomial order `binomLexOrder` satisfying
  $x_i > x_j > y_i > y_j$ for $i < j$ in `V`.
- Admissible paths `IsAdmissiblePath`, chordlessness (`not_adj_of_idx_add_two_le`), auxiliary
  monomials $u_\pi$ (`admissibleAuxExp`, `admissibleAuxMonomial`), admissible binomials
  $u_\pi f_{ij}$ (`admissibleBinomial`, `admissibleGroebnerSet`), and generation of
  `binomialEdgeIdeal G K` (`span_admissibleGroebnerSet`).
- Leading and trailing exponents, monicity, and leading-exponent minimality
  (`IsAdmissiblePath.eq_of_degree_le`).

## Main declarations

- `Papers.«arxiv-2608.28083».binomLexOrder`,
  `Papers.«arxiv-2608.28083».IsAdmissiblePath`,
  `Papers.«arxiv-2608.28083».admissibleAuxExp`,
  `Papers.«arxiv-2608.28083».admissibleAuxMonomial`,
  `Papers.«arxiv-2608.28083».admissibleBinomial`,
  `Papers.«arxiv-2608.28083».admissibleGroebnerSet`,
  `Papers.«arxiv-2608.28083».span_admissibleGroebnerSet`,
  `Papers.«arxiv-2608.28083».IsAdmissiblePath.eq_of_degree_le`.

## Source correspondence

- `Preliminaries.tex` (lines 75–86): `binomLexOrder`, `IsAdmissiblePath`, `admissibleAuxExp`,
  `admissibleAuxMonomial`, `admissibleBinomial`, `admissibleGroebnerSet`,
  `span_admissibleGroebnerSet`, `IsAdmissiblePath.eq_of_degree_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_28083

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. The HHHKR Lexicographic Order and Admissible Paths -/

section BinomLexOrder

/-- Lexicographic variable precedence for the HHHKR binomial-edge monomial order on `V ⊕ V`
given `[LinearOrder V]`: `Sum.inl v` represents $x_v$, `Sum.inr v` represents $y_v$, and
$x_i > x_j > y_i > y_j$ whenever $i < j$ in `V`. -/
abbrev BinomLexIdx (V : Type*) : Type _ := V ⊕ₗ V

/-- Underlying `MonomialOrder` on `V ⊕ₗ V`. -/
noncomputable def binomLexOrderAux (V : Type*) [LinearOrder V] [WellFoundedGT V] :
    MonomialOrder (V ⊕ₗ V) :=
  MonomialOrder.lex

/-- Additive equivalence transporting exponents from `V ⊕ V` to `V ⊕ₗ V`. -/
def sumLexFinsuppEquiv (V : Type*) : ((V ⊕ V) →₀ ℕ) ≃+ ((V ⊕ₗ V) →₀ ℕ) :=
  Finsupp.domCongr (toLex.symm : V ⊕ₗ V ≃ V ⊕ V)

/-- The HHHKR lexicographic monomial order on `(V ⊕ V) →₀ ℕ` satisfying
$x_i > x_j$ ($i < j$), $x_i > y_j$, and $y_i > y_j$ ($i < j$). -/
noncomputable def binomLexOrder (V : Type*) [LinearOrder V] [WellFoundedGT V] :
    MonomialOrder (V ⊕ V) where
  syn := (binomLexOrderAux V).syn
  addCommMonoidSyn := (binomLexOrderAux V).addCommMonoidSyn
  linearOrderSyn := (binomLexOrderAux V).linearOrderSyn
  isOrderedAddMonoid_syn := (binomLexOrderAux V).isOrderedAddMonoid_syn
  toSyn := (sumLexFinsuppEquiv V).trans (binomLexOrderAux V).toSyn
  toSyn_monotone := by
    intro a b hab
    exact (binomLexOrderAux V).toSyn_monotone (fun z ↦ hab (ofLex z))
  wellFoundedLT_syn := (binomLexOrderAux V).wellFoundedLT_syn

private theorem sumLexFinsuppEquiv_apply {V : Type*} (d : (V ⊕ V) →₀ ℕ) (z : V ⊕ₗ V) :
    sumLexFinsuppEquiv V d z = d (ofLex z) :=
  Finsupp.equivMapDomain_apply _ _ _

private theorem sumLexFinsuppEquiv_single {V : Type*} (z : V ⊕ V) (n : ℕ) :
    sumLexFinsuppEquiv V (Finsupp.single z n) = Finsupp.single (toLex z) n := by
  classical
  ext w
  rw [sumLexFinsuppEquiv_apply, Finsupp.single_apply, Finsupp.single_apply]
  have heq : (z = ofLex w) ↔ (toLex z = w) :=
    ⟨fun h ↦ by subst h; rfl, fun h ↦ by subst h; rfl⟩
  simp only [heq]

/-- In `binomLexOrder V`, `d₁ ≺ d₂` holds iff `sumLexFinsuppEquiv V d₁ < sumLexFinsuppEquiv V d₂`
in `Lex ((V ⊕ₗ V) →₀ ℕ)`. -/
theorem binomLexOrder_lt_iff {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {d₁ d₂ : (V ⊕ V) →₀ ℕ} :
    d₁ ≺[binomLexOrder V] d₂ ↔
      toLex (sumLexFinsuppEquiv V d₁) < toLex (sumLexFinsuppEquiv V d₂) := by
  change (binomLexOrderAux V).toSyn (sumLexFinsuppEquiv V d₁) <
    (binomLexOrderAux V).toSyn (sumLexFinsuppEquiv V d₂) ↔ _
  exact MonomialOrder.lex_lt_iff

/-- In `binomLexOrder V`, `d₁ ≼ d₂` holds iff `sumLexFinsuppEquiv V d₁ ≤ sumLexFinsuppEquiv V d₂`
in `Lex ((V ⊕ₗ V) →₀ ℕ)`. -/
theorem binomLexOrder_le_iff {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {d₁ d₂ : (V ⊕ V) →₀ ℕ} :
    d₁ ≼[binomLexOrder V] d₂ ↔
      toLex (sumLexFinsuppEquiv V d₁) ≤ toLex (sumLexFinsuppEquiv V d₂) := by
  change (binomLexOrderAux V).toSyn (sumLexFinsuppEquiv V d₁) ≤
    (binomLexOrderAux V).toSyn (sumLexFinsuppEquiv V d₂) ↔ _
  exact MonomialOrder.lex_le_iff

/-- Explicit coordinate-wise characterization of `d₁ ≺[binomLexOrder V] d₂`: there exists a first
coordinate `z₀` in `V ⊕ₗ V` where `d₁` and `d₂` differ, and `d₁ (ofLex z₀) < d₂ (ofLex z₀)`. -/
theorem binomLexOrder_lt_iff_exists {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {d₁ d₂ : (V ⊕ V) →₀ ℕ} :
    d₁ ≺[binomLexOrder V] d₂ ↔
      ∃ z₀ : V ⊕ₗ V, (∀ z < z₀, d₁ (ofLex z) = d₂ (ofLex z)) ∧ d₁ (ofLex z₀) < d₂ (ofLex z₀) := by
  rw [binomLexOrder_lt_iff, Finsupp.Lex.lt_iff]
  rfl

/-- Ordering on single variables in `binomLexOrder V`: `X z₂ ≺ X z₁` iff `toLex z₁ < toLex z₂`. -/
theorem binomLexOrder_single_lt_iff {V : Type*} [LinearOrder V] [WellFoundedGT V]
    (z₁ z₂ : V ⊕ V) :
    Finsupp.single z₂ 1 ≺[binomLexOrder V] Finsupp.single z₁ 1 ↔
      (toLex z₁ : V ⊕ₗ V) < toLex z₂ := by
  rw [binomLexOrder_lt_iff, sumLexFinsuppEquiv_single, sumLexFinsuppEquiv_single]
  exact Finsupp.Lex.single_lt_iff (α := V ⊕ₗ V) (a := toLex z₁) (b := toLex z₂)

/-- Every `x`-variable strictly dominates every `y`-variable in `binomLexOrder V`. -/
theorem binomLexOrder_inr_lt_inl {V : Type*} [LinearOrder V] [WellFoundedGT V] (i j : V) :
    Finsupp.single (Sum.inr j) 1 ≺[binomLexOrder V] Finsupp.single (Sum.inl i) 1 := by
  rw [binomLexOrder_single_lt_iff]
  exact Sum.Lex.inl_lt_inr i j

/-- Leading exponent of `binomEdgeGen K i j = x_i y_j - x_j y_i` when `i < j`. -/
theorem degree_binomEdgeGen_of_lt {V : Type*} [LinearOrder V] [WellFoundedGT V] (K : Type*)
    [CommRing K] [Nontrivial K] {i j : V} (hij : i < j) :
    (binomLexOrder V).degree (binomEdgeGen K i j) =
      Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 := by
  classical
  let d₁ : (V ⊕ V) →₀ ℕ := Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1
  let d₂ : (V ⊕ V) →₀ ℕ := Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1
  have hgen : binomEdgeGen K i j = MvPolynomial.monomial d₁ 1 - MvPolynomial.monomial d₂ 1 := by
    simp only [binomEdgeGen_def, xVar_def, yVar_def, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one, d₁, d₂]
  have hlt : d₂ ≺[binomLexOrder V] d₁ := by
    rw [binomLexOrder_lt_iff_exists]
    refine ⟨toLex (Sum.inl i), fun z hz ↦ ?_, ?_⟩
    · rcases hz_eq : ofLex z with u | u
      · have hz' : toLex (Sum.inl u : V ⊕ V) < toLex (Sum.inl i) := by
          simpa [← hz_eq] using hz
        have hui : u < i := Sum.Lex.inl_lt_inl_iff.mp hz'
        have huj : u ≠ j := (hui.trans hij).ne
        simp [d₁, d₂, hui.ne, huj]
      · have hz' : toLex (Sum.inr u : V ⊕ V) < toLex (Sum.inl i) := by
          simpa [← hz_eq] using hz
        exact False.elim (Sum.Lex.not_inr_lt_inl hz')
    · have hij' : i ≠ j := hij.ne
      simp [d₁, d₂, hij']
  have hsub' : MvPolynomial.monomial d₁ (1 : K) - MvPolynomial.monomial d₂ 1 =
      MvPolynomial.monomial d₁ 1 + MvPolynomial.monomial d₂ (-1) := by
    rw [sub_eq_add_neg]
    congr 1
    rw [← neg_one_smul K (MvPolynomial.monomial d₂ (1 : K)), MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  rw [hgen, hsub']
  have hdeg_neg : (binomLexOrder V).degree (MvPolynomial.monomial d₂ (-1 : K)) = d₂ := by
    rw [MonomialOrder.degree_monomial, ite_eq_right (neg_ne_zero.mpr one_ne_zero)]
  have hdeg_pos : (binomLexOrder V).degree (MvPolynomial.monomial d₁ (1 : K)) = d₁ := by
    rw [MonomialOrder.degree_monomial, ite_eq_right one_ne_zero]
  rw [MonomialOrder.degree_add_of_lt (by rwa [hdeg_neg, hdeg_pos]), hdeg_pos]

/-- `binomEdgeGen K i j` is monic in `binomLexOrder V` when `i < j`. -/
theorem monic_binomEdgeGen_of_lt {V : Type*} [LinearOrder V] [WellFoundedGT V] (K : Type*)
    [CommRing K] [Nontrivial K] {i j : V} (hij : i < j) :
    (binomLexOrder V).Monic (binomEdgeGen K i j) := by
  classical
  let d₁ : (V ⊕ V) →₀ ℕ := Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1
  let d₂ : (V ⊕ V) →₀ ℕ := Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1
  have hgen : binomEdgeGen K i j = MvPolynomial.monomial d₁ 1 - MvPolynomial.monomial d₂ 1 := by
    simp only [binomEdgeGen_def, xVar_def, yVar_def, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one, d₁, d₂]
  have hne : d₂ ≠ d₁ := by
    intro h
    have := DFunLike.congr_fun h (Sum.inl i)
    simp [d₁, d₂, hij.ne] at this
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, degree_binomEdgeGen_of_lt K hij,
    hgen, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  change (if d₁ = d₁ then (1 : K) else 0) - (if d₂ = d₁ then (1 : K) else 0) = 1
  simp [hne]

end BinomLexOrder

section AdmissiblePaths

/-- **HHHKR Admissible Path**: a sequence of vertices `π : List V` from `i` to `j` with `i < j` is
an admissible path in `G` if:
1. `π.head? = some i` and `π.getLast? = some j` (`π` connects `i` to `j` with `i < j`);
2. `π` is a path in `G` (`π.IsChain G.Adj` and `π.Nodup`);
3. every internal vertex `v` of `π` satisfies `v < i ∨ j < v`;
4. `π` is minimal (no proper sublist starting at `i` and ending at `j` is a `G.Adj`-chain). -/
structure IsAdmissiblePath {V : Type*} [LinearOrder V] (G : SimpleGraph V) (i j : V)
    (π : List V) : Prop where
  /-- `i < j`. -/
  lt : i < j
  /-- `π` starts at `i`. -/
  head : π.head? = some i
  /-- `π` ends at `j`. -/
  last : π.getLast? = some j
  /-- Consecutive vertices of `π` are adjacent in `G`. -/
  chain : π.IsChain G.Adj
  /-- Vertices of `π` are pairwise distinct. -/
  nodup : π.Nodup
  /-- Every internal vertex satisfies `v < i` or `j < v`. -/
  internal_out : ∀ v ∈ π, v ≠ i → v ≠ j → v < i ∨ j < v
  /-- No proper subset of internal vertices induces a valid path in `G` from `i` to `j`. -/
  minimal : ∀ π' : List V, List.Sublist π' π → π'.length < π.length →
    π'.head? = some i → π'.getLast? = some j → ¬ π'.IsChain G.Adj

/-- Unfolding lemma for `IsAdmissiblePath`. -/
theorem isAdmissiblePath_iff {V : Type*} [LinearOrder V] (G : SimpleGraph V) {i j : V}
    {π : List V} :
    IsAdmissiblePath G i j π ↔
      i < j ∧ π.head? = some i ∧ π.getLast? = some j ∧ π.IsChain G.Adj ∧ π.Nodup ∧
      (∀ v ∈ π, v ≠ i → v ≠ j → v < i ∨ j < v) ∧
      (∀ π' : List V, List.Sublist π' π → π'.length < π.length →
        π'.head? = some i → π'.getLast? = some j → ¬ π'.IsChain G.Adj) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Every edge `G.Adj i j` with `i < j` gives a $2$-vertex admissible path `[i, j]`. -/
theorem isAdmissiblePath_pair {V : Type*} [LinearOrder V] (G : SimpleGraph V) {i j : V}
    (hij : i < j) (hadj : G.Adj i j) : IsAdmissiblePath G i j [i, j] := by
  refine ⟨hij, rfl, rfl, List.isChain_pair.mpr hadj, ?_, ?_, ?_⟩
  · simp [hij.ne]
  · intro v hv hvi hvj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> contradiction
  · intro π' hsub hlen hhead hlast
    have hsub2 : 2 ≤ π'.length := by
      rcases π' with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp at hhead
      · simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact False.elim (hij.ne (hhead.symm.trans hlast))
      · simp
    simp only [List.length_cons, List.length_nil] at hlen
    omega

/-- In an admissible path `π`, non-consecutive vertices are non-adjacent in `G` (i.e. `π` is
chordless). -/
theorem IsAdmissiblePath.not_adj_of_idx_add_two_le {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {i j : V} {π : List V} (hπ : IsAdmissiblePath G i j π)
    {a b : ℕ} (ha : a + 2 ≤ b) (hb : b < π.length) : ¬ G.Adj π[a] π[b] := by
  intro hadj
  let π' := π.take (a + 1) ++ π.drop b
  have hpi_ne : π ≠ [] := by intro h; have := hπ.head; simp [h] at this
  have ha_lt : a < π.length := by omega
  have hsub : List.Sublist π' π := by
    have htake : List.Sublist (π.take (a + 1)) (π.take b) := by
      have hmin : π.take (a + 1) = (π.take b).take (a + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [hmin]
      exact (List.take_prefix (a + 1) (π.take b)).sublist
    have h1 := htake.append (List.Sublist.refl (π.drop b))
    rwa [List.take_append_drop] at h1
  have hlen : π'.length < π.length := by
    simp only [π', List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : a + 1 ≤ π.length)]
    omega
  have hhead : π'.head? = some i := by
    have hne_take : π.take (a + 1) ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
    rw [List.head?_append_of_ne_nil _ hne_take]
    have hhead_pi := hπ.head
    rcases π with _ | ⟨x, xs⟩
    · exact False.elim (hpi_ne rfl)
    · have hhead_x : x = i := by simpa using hhead_pi
      simp [List.take_succ_cons, hhead_x]
  have hlast : π'.getLast? = some j := by
    have hne_drop : π.drop b ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
    rw [List.getLast?_append_of_ne_nil _ hne_drop, List.getLast?_drop]
    have hndrop : ¬ π.length ≤ b := by omega
    simp only [hndrop, ↓reduceIte]
    exact hπ.last
  have hchain : π'.IsChain G.Adj := by
    have h1 : (π.take (a + 1)).IsChain G.Adj := hπ.chain.take (a + 1)
    have h2 : (π.drop b).IsChain G.Adj := hπ.chain.drop b
    refine h1.append h2 fun x hx y hy ↦ ?_
    have hx' : x = π[a] := by
      have hne : π.take (a + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
      rw [← hx, List.getLast_take]
      · simp [List.getElem?_eq_getElem ha_lt]
    have hy' : y = π[b] := by
      rw [List.head?_drop, List.getElem?_eq_getElem hb, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    rw [hx', hy']
    exact hadj
  exact hπ.minimal π' hsub hlen hhead hlast hchain

/-- The auxiliary monomial exponent $u_\pi$ associated with a path `π : List V` from `i` to `j`:
`∑ v ∈ internal, if j < v then single (Sum.inl v) 1 else if v < i then single (Sum.inr v) 1 else 0`.
-/
noncomputable def admissibleAuxExp {V : Type*} [LinearOrder V] (i j : V) (π : List V) :
    (V ⊕ V) →₀ ℕ :=
  (π.tail.dropLast).foldr
    (fun v acc ↦
      if j < v then Finsupp.single (Sum.inl v) 1 + acc
      else if v < i then Finsupp.single (Sum.inr v) 1 + acc
      else acc)
    0

/-- Definitional formula for `admissibleAuxExp`. -/
theorem admissibleAuxExp_def {V : Type*} [LinearOrder V] (i j : V) (π : List V) :
    admissibleAuxExp i j π =
      (π.tail.dropLast).foldr
        (fun v acc ↦
          if j < v then Finsupp.single (Sum.inl v) 1 + acc
          else if v < i then Finsupp.single (Sum.inr v) 1 + acc
          else acc)
        0 := rfl

private theorem admissibleAuxExp_eq_sum_nodup {V : Type*} [LinearOrder V] (i j : V) (π : List V)
    (hnodup : π.Nodup) :
    admissibleAuxExp i j π =
      ∑ v ∈ (π.tail.dropLast).toFinset,
        (if j < v then Finsupp.single (Sum.inl v) 1
         else if v < i then Finsupp.single (Sum.inr v) 1 else 0) := by
  classical
  have hnd : (π.tail.dropLast).Nodup := hnodup.tail.sublist (List.dropLast_sublist _)
  rw [admissibleAuxExp_def]
  have hgen : ∀ l : List V, l.Nodup →
      l.foldr (fun v acc ↦
        if j < v then Finsupp.single (Sum.inl v) 1 + acc
        else if v < i then Finsupp.single (Sum.inr v) 1 + acc
        else acc) 0 =
        ∑ v ∈ l.toFinset,
          (if j < v then Finsupp.single (Sum.inl v) 1
           else if v < i then Finsupp.single (Sum.inr v) 1 else 0) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : a ∉ t := (List.nodup_cons.mp hl).1
      have ht : t.Nodup := (List.nodup_cons.mp hl).2
      simp only [List.foldr_cons, List.toFinset_cons]
      rw [Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih ht]
      split_ifs <;> simp
  exact hgen π.tail.dropLast hnd

/-- Entry values of `admissibleAuxExp i j π` when `IsAdmissiblePath G i j π`. -/
theorem IsAdmissiblePath.admissibleAuxExp_apply {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {i j : V} {π : List V} (hπ : IsAdmissiblePath G i j π) (v : V) :
    admissibleAuxExp i j π (Sum.inl v) = (if v ∈ π ∧ j < v then 1 else 0) ∧
    admissibleAuxExp i j π (Sum.inr v) = (if v ∈ π ∧ v < i then 1 else 0) := by
  classical
  have hpi_ne : π ≠ [] := by intro h; have := hπ.head; simp [h] at this
  have hhead_mem : π.head hpi_ne = i := List.head_of_head?_eq_some hπ.head
  have hlast_mem : π.getLast hpi_ne = j := List.getLast_of_getLast?_eq_some hπ.last
  have hlen2 : 2 ≤ π.length := by
    rcases π with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact False.elim (hpi_ne rfl)
    · have hh : a = i := by simpa using hπ.head
      have hl : a = j := by simpa using hπ.last
      exact False.elim (hπ.lt.ne (hh.symm.trans hl))
    · simp
  have hdecomp : π = i :: (π.tail.dropLast ++ [j]) := by
    have h1 : π.head hpi_ne :: π.tail = π := List.cons_head_tail hpi_ne
    have htail_ne : π.tail ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_tail]; omega
    have h2 : π.tail.dropLast ++ [π.tail.getLast htail_ne] = π.tail :=
      List.dropLast_append_getLast htail_ne
    have hgl : π.tail.getLast htail_ne = j := by
      rw [List.getLast_tail htail_ne]; exact hlast_mem
    rw [hhead_mem] at h1
    rw [hgl] at h2
    conv_lhs => rw [← h1, ← h2]
  have hmem_int : v ∈ π.tail.dropLast ↔ v ∈ π ∧ v ≠ i ∧ v ≠ j := by
    have hnd : π.Nodup := hπ.nodup
    have hpi_mem : ∀ x, x ∈ π ↔ x = i ∨ x ∈ π.tail.dropLast ∨ x = j := by
      intro x
      conv_lhs => rw [hdecomp]
      simp [List.mem_cons, List.mem_append]
    rw [hpi_mem v]
    refine ⟨fun hv ↦ ⟨Or.inr (Or.inl hv), ?_, ?_⟩, fun ⟨hmem, hni, hnj⟩ ↦ ?_⟩
    · intro hvi; subst hvi
      have hnd' := hnd
      conv at hnd' => rw [hdecomp]
      exact (List.nodup_cons.mp hnd').1 (List.mem_append_left _ hv)
    · intro hvj; subst hvj
      have hnd' := hnd
      conv at hnd' => rw [hdecomp]
      have hnd_tail := (List.nodup_cons.mp hnd').2
      exact (List.nodup_append.mp hnd_tail).2.2 v hv v (List.mem_singleton_self _) rfl
    · rcases hmem with rfl | hv | rfl
      · contradiction
      · exact hv
      · contradiction
  rw [admissibleAuxExp_eq_sum_nodup i j π hπ.nodup]
  change (∑ w ∈ (π.tail.dropLast).toFinset,
      (if j < w then Finsupp.single (Sum.inl w) 1
       else if w < i then Finsupp.single (Sum.inr w) 1 else 0)) (Sum.inl v) = _ ∧
    (∑ w ∈ (π.tail.dropLast).toFinset,
      (if j < w then Finsupp.single (Sum.inl w) 1
       else if w < i then Finsupp.single (Sum.inr w) 1 else 0)) (Sum.inr v) = _
  have hsum_apply : ∀ (S : Finset V) (f : V → (V ⊕ V) →₀ ℕ) (z : V ⊕ V),
      (∑ w ∈ S, f w) z = ∑ w ∈ S, f w z := by
    intro S f z
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih]
  rw [hsum_apply, hsum_apply]
  have hnot_both : ∀ w : V, ¬ (j < w ∧ w < i) := fun w h ↦
    (h.2.trans hπ.lt).not_gt h.1
  constructor
  · have hsingle : (∑ w ∈ (π.tail.dropLast).toFinset,
        (if j < w then Finsupp.single (Sum.inl w) 1
         else if w < i then Finsupp.single (Sum.inr w) 1 else 0) (Sum.inl v)) =
        if v ∈ (π.tail.dropLast).toFinset ∧ j < v then 1 else 0 := by
      by_cases hv : v ∈ (π.tail.dropLast).toFinset ∧ j < v
      · rw [ite_eq_left hv, Finset.sum_eq_single v]
        · simp [hv.2]
        · intro w _ hwv; split_ifs <;> simp [hwv]
        · intro hnot; exact False.elim (hnot hv.1)
      · rw [ite_eq_right hv, Finset.sum_eq_zero]
        intro w hw
        split_ifs with h1 h2
        · simp only [Finsupp.single_apply, Sum.inl.injEq]
          exact ite_eq_right (fun (heq : w = v) ↦ hv ⟨heq ▸ hw, heq ▸ h1⟩)
        · simp
        · simp
    rw [hsingle]
    by_cases h1 : v ∈ (π.tail.dropLast).toFinset ∧ j < v
    · have h2 : v ∈ π ∧ j < v := ⟨(hmem_int.mp (List.mem_toFinset.mp h1.1)).1, h1.2⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (v ∈ π ∧ j < v) := fun h ↦ by
        apply h1
        have hne_i : v ≠ i := fun heq ↦ by subst heq; exact hπ.lt.not_gt h.2
        have hne_j : v ≠ j := fun heq ↦ by subst heq; exact lt_irrefl _ h.2
        exact ⟨List.mem_toFinset.mpr (hmem_int.mpr ⟨h.1, hne_i, hne_j⟩), h.2⟩
      rw [ite_eq_right h1, ite_eq_right h2]
  · have hsingle : (∑ w ∈ (π.tail.dropLast).toFinset,
        (if j < w then Finsupp.single (Sum.inl w) 1
         else if w < i then Finsupp.single (Sum.inr w) 1 else 0) (Sum.inr v)) =
        if v ∈ (π.tail.dropLast).toFinset ∧ v < i then 1 else 0 := by
      by_cases hv : v ∈ (π.tail.dropLast).toFinset ∧ v < i
      · rw [ite_eq_left hv, Finset.sum_eq_single v]
        · have hnjv : ¬ j < v := fun h ↦ hnot_both v ⟨h, hv.2⟩
          simp [hnjv, hv.2]
        · intro w _ hwv; split_ifs <;> simp [hwv]
        · intro hnot; exact False.elim (hnot hv.1)
      · rw [ite_eq_right hv, Finset.sum_eq_zero]
        intro w hw
        split_ifs with h1 h2
        · simp
        · simp only [Finsupp.single_apply, Sum.inr.injEq]
          exact ite_eq_right (fun (heq : w = v) ↦ hv ⟨heq ▸ hw, heq ▸ h2⟩)
        · simp
    rw [hsingle]
    by_cases h1 : v ∈ (π.tail.dropLast).toFinset ∧ v < i
    · have h2 : v ∈ π ∧ v < i := ⟨(hmem_int.mp (List.mem_toFinset.mp h1.1)).1, h1.2⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (v ∈ π ∧ v < i) := fun h ↦ by
        apply h1
        have hne_i : v ≠ i := fun heq ↦ by subst heq; exact lt_irrefl _ h.2
        have hne_j : v ≠ j := fun heq ↦ by subst heq; exact hπ.lt.not_gt h.2
        exact ⟨List.mem_toFinset.mpr (hmem_int.mpr ⟨h.1, hne_i, hne_j⟩), h.2⟩
      rw [ite_eq_right h1, ite_eq_right h2]

/-- The auxiliary monomial $u_\pi \in K[\{x_v, y_v\}]$ associated with a path `π` from `i` to `j`.
-/
noncomputable def admissibleAuxMonomial {V : Type*} [LinearOrder V] (K : Type*) [CommSemiring K]
    (i j : V) (π : List V) : MvPolynomial (V ⊕ V) K :=
  MvPolynomial.monomial (admissibleAuxExp i j π) 1

/-- Definitional formula for `admissibleAuxMonomial`. -/
theorem admissibleAuxMonomial_def {V : Type*} [LinearOrder V] (K : Type*) [CommSemiring K]
    (i j : V) (π : List V) :
    admissibleAuxMonomial K i j π = MvPolynomial.monomial (admissibleAuxExp i j π) 1 := rfl

/-- The admissible binomial $u_\pi f_{ij}$ associated with an admissible path `π` from `i` to `j`.
-/
noncomputable def admissibleBinomial {V : Type*} [LinearOrder V] (K : Type*) [CommRing K]
    (i j : V) (π : List V) : MvPolynomial (V ⊕ V) K :=
  admissibleAuxMonomial K i j π * binomEdgeGen K i j

/-- Definitional formula for `admissibleBinomial`. -/
theorem admissibleBinomial_def {V : Type*} [LinearOrder V] (K : Type*) [CommRing K]
    (i j : V) (π : List V) :
    admissibleBinomial K i j π = admissibleAuxMonomial K i j π * binomEdgeGen K i j := rfl

/-- The HHHKR Gröbner basis $\mathcal{B}(G) = \{ u_\pi f_{ij} \mid \pi \text{ admissible} \}$
of the binomial edge ideal `binomialEdgeIdeal G K`. -/
def admissibleGroebnerSet {V : Type*} [LinearOrder V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] : Set (MvPolynomial (V ⊕ V) K) :=
  {p | ∃ (i j : V) (π : List V), IsAdmissiblePath G i j π ∧ p = admissibleBinomial K i j π}

/-- Definitional characterization of `admissibleGroebnerSet`. -/
theorem mem_admissibleGroebnerSet_iff {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {K : Type*} [CommRing K] {p : MvPolynomial (V ⊕ V) K} :
    p ∈ admissibleGroebnerSet G K ↔
      ∃ (i j : V) (π : List V), IsAdmissiblePath G i j π ∧ p = admissibleBinomial K i j π :=
  Iff.rfl

/-- Leading exponent of `admissibleBinomial K i j π` in `binomLexOrder V` when
`IsAdmissiblePath G i j π`. -/
theorem IsAdmissiblePath.degree_admissibleBinomial {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {G : SimpleGraph V} (K : Type*) [CommRing K] [Nontrivial K] {i j : V} {π : List V}
    (hπ : IsAdmissiblePath G i j π) :
    (binomLexOrder V).degree (admissibleBinomial K i j π) =
      admissibleAuxExp i j π + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 := by
  classical
  have hmul : (binomLexOrder V).leadingCoeff
        (MvPolynomial.monomial (admissibleAuxExp i j π) (1 : K)) *
      (binomLexOrder V).leadingCoeff (binomEdgeGen K i j) ≠ 0 := by
    rw [MonomialOrder.leadingCoeff_monomial, (monic_binomEdgeGen_of_lt K hπ.lt).leadingCoeff_eq_one,
      mul_one]
    exact one_ne_zero
  rw [admissibleBinomial_def, admissibleAuxMonomial_def,
    (binomLexOrder V).degree_mul_of_mul_leadingCoeff_ne_zero hmul,
    MonomialOrder.degree_monomial, ite_eq_right one_ne_zero,
    degree_binomEdgeGen_of_lt K hπ.lt, add_assoc]

/-- Every `admissibleBinomial K i j π` is nonzero and monic in `binomLexOrder V`. -/
theorem IsAdmissiblePath.monic_admissibleBinomial {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {G : SimpleGraph V} (K : Type*) [CommRing K] [Nontrivial K] {i j : V} {π : List V}
    (hπ : IsAdmissiblePath G i j π) :
    (binomLexOrder V).Monic (admissibleBinomial K i j π) := by
  rw [admissibleBinomial_def, admissibleAuxMonomial_def]
  exact MonomialOrder.monic_monomial_one.mul (monic_binomEdgeGen_of_lt K hπ.lt)

private theorem path_prod_mul_binomEdgeGen_mem {V : Type*} {G : SimpleGraph V} (K : Type*)
    [CommRing K] (c : V → V ⊕ V) (hc : ∀ v : V, c v = Sum.inl v ∨ c v = Sum.inr v) :
    ∀ (p : List V) (a b : V), p.head? = some a → p.getLast? = some b → p.IsChain G.Adj →
      (p.tail.dropLast.map (fun v ↦ (MvPolynomial.X (c v) : MvPolynomial (V ⊕ V) K))).prod *
        binomEdgeGen K a b ∈ binomialEdgeIdeal G K := by
  intro p
  induction p with
  | nil => intro a b ha; simp at ha
  | cons x xs ih =>
    intro a b ha hb hchain
    rw [List.head?_cons, Option.some.injEq] at ha; subst ha
    rcases xs with _ | ⟨y, zs⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hb; subst hb
      simp
    · rcases zs with _ | ⟨z, zs'⟩
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb
        subst hb
        have hadj : G.Adj x y := (List.isChain_cons_cons.mp hchain).1
        simp only [List.tail_cons, List.dropLast_singleton, List.map_nil, List.prod_nil, one_mul]
        exact binomEdgeGen_mem_binomialEdgeIdeal K hadj
      · have hadj : G.Adj x y := (List.isChain_cons_cons.mp hchain).1
        have hchain' : (y :: z :: zs').IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
        have hlast' : (y :: z :: zs').getLast? = some b := by simpa using hb
        have ih' := ih y b rfl hlast' hchain'
        have htail_eq : (x :: y :: z :: zs').tail.dropLast =
            y :: (y :: z :: zs').tail.dropLast := rfl
        rw [htail_eq, List.map_cons, List.prod_cons, mul_assoc]
        set P : MvPolynomial (V ⊕ V) K :=
          ((y :: z :: zs').tail.dropLast.map (fun v ↦ MvPolynomial.X (c v))).prod
        rcases hc y with hcy | hcy
        · have hid : (MvPolynomial.X (c y) : MvPolynomial (V ⊕ V) K) * binomEdgeGen K x b =
              xVar y * binomEdgeGen K x b := by rw [hcy]; rfl
          have hdet : xVar y * binomEdgeGen K x b =
              xVar b * binomEdgeGen K x y + xVar x * binomEdgeGen K y b := by
            simp only [binomEdgeGen_def]; ring
          rw [mul_left_comm, hid, hdet, mul_add]
          refine add_mem ?_ ?_
          · have h1 : P * (xVar b * binomEdgeGen K x y) = (P * xVar b) * binomEdgeGen K x y := by
              ring
            rw [h1]
            exact Ideal.mul_mem_left _ _ (binomEdgeGen_mem_binomialEdgeIdeal K hadj)
          · have h2 : P * (xVar x * binomEdgeGen K y b) = xVar x * (P * binomEdgeGen K y b) := by
              ring
            rw [h2]
            exact Ideal.mul_mem_left _ _ ih'
        · have hid : (MvPolynomial.X (c y) : MvPolynomial (V ⊕ V) K) * binomEdgeGen K x b =
              yVar y * binomEdgeGen K x b := by rw [hcy]; rfl
          have hdet : yVar y * binomEdgeGen K x b =
              yVar b * binomEdgeGen K x y + yVar x * binomEdgeGen K y b := by
            simp only [binomEdgeGen_def]; ring
          rw [mul_left_comm, hid, hdet, mul_add]
          refine add_mem ?_ ?_
          · have h1 : P * (yVar b * binomEdgeGen K x y) = (P * yVar b) * binomEdgeGen K x y := by
              ring
            rw [h1]
            exact Ideal.mul_mem_left _ _ (binomEdgeGen_mem_binomialEdgeIdeal K hadj)
          · have h2 : P * (yVar x * binomEdgeGen K y b) = yVar x * (P * binomEdgeGen K y b) := by
              ring
            rw [h2]
            exact Ideal.mul_mem_left _ _ ih'

/-- For every admissible path `π` from `i` to `j`,
`admissibleBinomial K i j π ∈ binomialEdgeIdeal G K`. -/
theorem IsAdmissiblePath.admissibleBinomial_mem_binomialEdgeIdeal {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (K : Type*) [CommRing K] {i j : V} {π : List V}
    (hπ : IsAdmissiblePath G i j π) :
    admissibleBinomial K i j π ∈ binomialEdgeIdeal G K := by
  classical
  let c : V → V ⊕ V := fun v ↦ if j < v then Sum.inl v else Sum.inr v
  have hc : ∀ v : V, c v = Sum.inl v ∨ c v = Sum.inr v := fun v ↦ by
    dsimp only [c]; split_ifs <;> simp
  have hpi_ne : π ≠ [] := by intro h; have := hπ.head; simp [h] at this
  have hhead_mem : π.head hpi_ne = i := List.head_of_head?_eq_some hπ.head
  have hlast_mem : π.getLast hpi_ne = j := List.getLast_of_getLast?_eq_some hπ.last
  have hlen2 : 2 ≤ π.length := by
    rcases π with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact False.elim (hpi_ne rfl)
    · have hh : a = i := by simpa using hπ.head
      have hl : a = j := by simpa using hπ.last
      exact False.elim (hπ.lt.ne (hh.symm.trans hl))
    · simp
  have hdecomp : π = i :: (π.tail.dropLast ++ [j]) := by
    have h1 : π.head hpi_ne :: π.tail = π := List.cons_head_tail hpi_ne
    have htail_ne : π.tail ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_tail]; omega
    have h2 : π.tail.dropLast ++ [π.tail.getLast htail_ne] = π.tail :=
      List.dropLast_append_getLast htail_ne
    have hgl : π.tail.getLast htail_ne = j := by
      rw [List.getLast_tail htail_ne]; exact hlast_mem
    rw [hhead_mem] at h1
    rw [hgl] at h2
    conv_lhs => rw [← h1, ← h2]
  have hint_out : ∀ v ∈ π.tail.dropLast, j < v ∨ v < i := by
    intro v hv
    have hv_mem : v ∈ π := by
      rw [hdecomp]
      simp [hv]
    have hvi : v ≠ i := by
      intro heq; subst heq
      have hnd := hπ.nodup
      rw [hdecomp] at hnd
      exact (List.nodup_cons.mp hnd).1 (List.mem_append_left _ hv)
    have hvj : v ≠ j := by
      intro heq; subst heq
      have hnd := hπ.nodup
      rw [hdecomp] at hnd
      exact (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 v hv v
        (List.mem_singleton_self _) rfl
    exact (hπ.internal_out v hv_mem hvi hvj).symm
  have hmon_eq : admissibleAuxMonomial K i j π =
      (π.tail.dropLast.map (fun v ↦ (MvPolynomial.X (c v) : MvPolynomial (V ⊕ V) K))).prod := by
    rw [admissibleAuxMonomial_def, admissibleAuxExp_def]
    have key : ∀ l : List V, (∀ v ∈ l, j < v ∨ v < i) →
        (MvPolynomial.monomial (l.foldr (fun v acc ↦
          if j < v then Finsupp.single (Sum.inl v) 1 + acc
          else if v < i then Finsupp.single (Sum.inr v) 1 + acc
          else acc) 0) (1 : K)) =
          (l.map (fun v ↦ (MvPolynomial.X (c v) : MvPolynomial (V ⊕ V) K))).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha := hl a List.mem_cons_self
        have ih' := ih fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)
        simp only [List.foldr_cons, List.map_cons, List.prod_cons, ← ih']
        dsimp only [c]
        rcases ha with hja | hai
        · rw [ite_eq_left hja, ite_eq_left hja]
          change MvPolynomial.monomial (Finsupp.single (Sum.inl a) 1 + _) (1 : K) =
            MvPolynomial.X (Sum.inl a) * _
          rw [MvPolynomial.X, ← mul_one (1 : K), ← MvPolynomial.monomial_mul_monomial, mul_one]
        · have hnja : ¬ j < a := fun h ↦ lt_asymm (hai.trans hπ.lt) h
          rw [ite_eq_right hnja, ite_eq_left hai, ite_eq_right hnja]
          change MvPolynomial.monomial (Finsupp.single (Sum.inr a) 1 + _) (1 : K) =
            MvPolynomial.X (Sum.inr a) * _
          rw [MvPolynomial.X, ← mul_one (1 : K), ← MvPolynomial.monomial_mul_monomial, mul_one]
    exact key π.tail.dropLast hint_out
  rw [admissibleBinomial_def, hmon_eq]
  exact path_prod_mul_binomEdgeGen_mem K c hc π i j hπ.head hπ.last hπ.chain

/-- Every `admissibleBinomial K i j π` is nonzero. -/
theorem IsAdmissiblePath.admissibleBinomial_ne_zero {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {G : SimpleGraph V} (K : Type*) [CommRing K] [Nontrivial K] {i j : V} {π : List V}
    (hπ : IsAdmissiblePath G i j π) :
    admissibleBinomial K i j π ≠ 0 :=
  (hπ.monic_admissibleBinomial K).ne_zero

/-- The admissible binomials `admissibleGroebnerSet G K` span `binomialEdgeIdeal G K`. -/
theorem span_admissibleGroebnerSet {V : Type*} [LinearOrder V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] :
    Ideal.span (admissibleGroebnerSet G K) = binomialEdgeIdeal G K := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro p ⟨i, j, π, hπ, rfl⟩
    exact hπ.admissibleBinomial_mem_binomialEdgeIdeal K
  · rw [binomialEdgeIdeal_def, Ideal.span_le]
    rintro p ⟨i, j, hij, rfl⟩
    rcases lt_or_gt_of_ne (G.ne_of_adj hij) with hij_lt | hji_lt
    · have hadm : IsAdmissiblePath G i j [i, j] :=
        ⟨hij_lt, rfl, rfl, List.isChain_pair.mpr hij, by simp [hij_lt.ne],
          by intro v hv hvi hvj; simp at hv; tauto,
          fun π' hsub hlen hhead hlast hchain ↦ by
            rcases π' with _ | ⟨x, _ | ⟨y, ys⟩⟩
            · simp only [List.head?_nil, reduceCtorEq] at hhead
            · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
              subst hhead; exact G.ne_of_adj hij hlast
            · simp only [List.length_cons, List.length_nil] at hlen; omega⟩
      have hbin : admissibleBinomial K i j [i, j] = binomEdgeGen K i j := by
        have haux : admissibleAuxExp i j [i, j] = 0 := by
          ext z
          rcases z with v | v
          · rw [(hadm.admissibleAuxExp_apply v).1]
            split_ifs with h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl
              · exact False.elim (hij_lt.not_gt h.2)
              · exact False.elim (lt_irrefl _ h.2)
            · rfl
          · rw [(hadm.admissibleAuxExp_apply v).2]
            split_ifs with h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl
              · exact False.elim (lt_irrefl _ h.2)
              · exact False.elim (hij_lt.not_gt h.2)
            · rfl
        rw [admissibleBinomial_def, admissibleAuxMonomial_def, haux, MvPolynomial.monomial_zero',
          map_one, one_mul]
      rw [← hbin]
      exact Ideal.subset_span ⟨i, j, [i, j], hadm, rfl⟩
    · have hadm : IsAdmissiblePath G j i [j, i] :=
        ⟨hji_lt, rfl, rfl, List.isChain_pair.mpr hij.symm, by simp [hji_lt.ne],
          by intro v hv hvj hvi; simp at hv; tauto,
          fun π' hsub hlen hhead hlast hchain ↦ by
            rcases π' with _ | ⟨x, _ | ⟨y, ys⟩⟩
            · simp only [List.head?_nil, reduceCtorEq] at hhead
            · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
              subst hhead; exact G.ne_of_adj hij.symm hlast
            · simp only [List.length_cons, List.length_nil] at hlen; omega⟩
      have hbin : admissibleBinomial K j i [j, i] = binomEdgeGen K j i := by
        have haux : admissibleAuxExp j i [j, i] = 0 := by
          ext z
          rcases z with v | v
          · rw [(hadm.admissibleAuxExp_apply v).1]
            split_ifs with h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl
              · exact False.elim (hji_lt.not_gt h.2)
              · exact False.elim (lt_irrefl _ h.2)
            · rfl
          · rw [(hadm.admissibleAuxExp_apply v).2]
            split_ifs with h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h.1 with rfl | rfl
              · exact False.elim (lt_irrefl _ h.2)
              · exact False.elim (hji_lt.not_gt h.2)
            · rfl
        rw [admissibleBinomial_def, admissibleAuxMonomial_def, haux, MvPolynomial.monomial_zero',
          map_one, one_mul]
      have hneg : binomEdgeGen K i j = -admissibleBinomial K j i [j, i] := by
        rw [hbin]; simp only [binomEdgeGen_def]; ring
      rw [hneg]
      exact Submodule.neg_mem _ (Ideal.subset_span ⟨j, i, [j, i], hadm, rfl⟩)

/-- Trailing monomial exponent of `admissibleBinomial K i j π`:
`admissibleAuxExp i j π + single (Sum.inl j) 1 + single (Sum.inr i) 1`. -/
noncomputable def IsAdmissiblePath.trailingExp_admissibleBinomial {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {i j : V} {π : List V} (_ : IsAdmissiblePath G i j π) :
    (V ⊕ V) →₀ ℕ :=
  admissibleAuxExp i j π + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1

/-- Explicit two-term binomial expansion of `admissibleBinomial K i j π`. -/
theorem IsAdmissiblePath.admissibleBinomial_eq_sub {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (K : Type*) [CommRing K] {i j : V} {π : List V} (_ : IsAdmissiblePath G i j π) :
    admissibleBinomial K i j π =
      MvPolynomial.monomial
        (admissibleAuxExp i j π + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) 1 -
      MvPolynomial.monomial
        (admissibleAuxExp i j π + Finsupp.single (Sum.inl j) 1 +
          Finsupp.single (Sum.inr i) 1) 1 := by
  rw [admissibleBinomial_def, admissibleAuxMonomial_def, binomEdgeGen_def, xVar_def, yVar_def]
  change MvPolynomial.monomial (admissibleAuxExp i j π) (1 : K) *
      (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) -
       MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr i)) = _
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, mul_sub]
  simp only [MvPolynomial.monomial_mul_monomial, mul_one, add_assoc]

/-- The support of `admissibleBinomial K i j π` is contained in `{leadingExp, trailingExp}`. -/
theorem IsAdmissiblePath.support_admissibleBinomial_subset {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (K : Type*) [CommRing K] {i j : V} {π : List V}
    (hπ : IsAdmissiblePath G i j π) :
    (admissibleBinomial K i j π).support ⊆
      {admissibleAuxExp i j π + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1,
       admissibleAuxExp i j π + Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr i) 1} := by
  rw [hπ.admissibleBinomial_eq_sub K, sub_eq_add_neg]
  refine MvPolynomial.support_add.trans ?_
  intro x hx
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx))
  · rw [MvPolynomial.support_neg] at hx
    exact Or.inr (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx))

/-- **Minimality of leading exponents (reducedness of $\mathcal{B}(G)$)**: if `π₁` and `π₂` are
admissible paths with `deg (u_{π₁} f_{i₁ j₁}) ≤ deg (u_{π₂} f_{i₂ j₂})`, then
`i₁ = i₂`, `j₁ = j₂`, and `π₁ = π₂`. -/
theorem IsAdmissiblePath.eq_of_degree_le {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {i₁ j₁ i₂ j₂ : V} {π₁ π₂ : List V}
    (h₁ : IsAdmissiblePath G i₁ j₁ π₁) (h₂ : IsAdmissiblePath G i₂ j₂ π₂)
    (hle : admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl i₁) 1 +
      Finsupp.single (Sum.inr j₁) 1 ≤
      admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl i₂) 1 +
      Finsupp.single (Sum.inr j₂) 1) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ π₁ = π₂ := by
  classical
  have hmem₁ : ∀ v : V,
      ((admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl i₁) 1 +
          Finsupp.single (Sum.inr j₁) 1 : (V ⊕ V) →₀ ℕ) (Sum.inl v)) =
        if v = i₁ ∨ (v ∈ π₁ ∧ j₁ < v) then 1 else 0 := by
    intro v
    simp only [Finsupp.add_apply, (h₁.admissibleAuxExp_apply v).1, Finsupp.single_apply]
    by_cases hv1 : v = i₁
    · subst hv1; simp [h₁.lt.not_gt]
    · by_cases hv2 : v ∈ π₁ ∧ j₁ < v
      · simp [hv1, hv2, Ne.symm hv1]
      · simp [hv1, hv2, Ne.symm hv1]
  have hmem₁_r : ∀ v : V,
      ((admissibleAuxExp i₁ j₁ π₁ + Finsupp.single (Sum.inl i₁) 1 +
          Finsupp.single (Sum.inr j₁) 1 : (V ⊕ V) →₀ ℕ) (Sum.inr v)) =
        if v = j₁ ∨ (v ∈ π₁ ∧ v < i₁) then 1 else 0 := by
    intro v
    simp only [Finsupp.add_apply, (h₁.admissibleAuxExp_apply v).2, Finsupp.single_apply]
    by_cases hv1 : v = j₁
    · subst hv1; simp [h₁.lt.not_gt]
    · by_cases hv2 : v ∈ π₁ ∧ v < i₁
      · simp [hv1, hv2, Ne.symm hv1]
      · simp [hv1, hv2, Ne.symm hv1]
  have hmem₂ : ∀ v : V,
      ((admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl i₂) 1 +
          Finsupp.single (Sum.inr j₂) 1 : (V ⊕ V) →₀ ℕ) (Sum.inl v)) =
        if v = i₂ ∨ (v ∈ π₂ ∧ j₂ < v) then 1 else 0 := by
    intro v
    simp only [Finsupp.add_apply, (h₂.admissibleAuxExp_apply v).1, Finsupp.single_apply]
    by_cases hv1 : v = i₂
    · subst hv1; simp [h₂.lt.not_gt]
    · by_cases hv2 : v ∈ π₂ ∧ j₂ < v
      · simp [hv1, hv2, Ne.symm hv1]
      · simp [hv1, hv2, Ne.symm hv1]
  have hmem₂_r : ∀ v : V,
      ((admissibleAuxExp i₂ j₂ π₂ + Finsupp.single (Sum.inl i₂) 1 +
          Finsupp.single (Sum.inr j₂) 1 : (V ⊕ V) →₀ ℕ) (Sum.inr v)) =
        if v = j₂ ∨ (v ∈ π₂ ∧ v < i₂) then 1 else 0 := by
    intro v
    simp only [Finsupp.add_apply, (h₂.admissibleAuxExp_apply v).2, Finsupp.single_apply]
    by_cases hv1 : v = j₂
    · subst hv1; simp [h₂.lt.not_gt]
    · by_cases hv2 : v ∈ π₂ ∧ v < i₂
      · simp [hv1, hv2, Ne.symm hv1]
      · simp [hv1, hv2, Ne.symm hv1]
  have hinl : ∀ v, v = i₁ ∨ (v ∈ π₁ ∧ j₁ < v) → v = i₂ ∨ (v ∈ π₂ ∧ j₂ < v) := by
    intro v hv
    have hvle := hle (Sum.inl v)
    rw [hmem₁ v, hmem₂ v, ite_eq_left hv] at hvle
    by_contra hnot
    rw [ite_eq_right hnot] at hvle
    omega
  have hinr : ∀ v, v = j₁ ∨ (v ∈ π₁ ∧ v < i₁) → v = j₂ ∨ (v ∈ π₂ ∧ v < i₂) := by
    intro v hv
    have hvle := hle (Sum.inr v)
    rw [hmem₁_r v, hmem₂_r v, ite_eq_left hv] at hvle
    by_contra hnot
    rw [ite_eq_right hnot] at hvle
    omega
  have hi_eq : i₁ = i₂ := by
    rcases hinl i₁ (Or.inl rfl) with rfl | ⟨_, hj₂i₁⟩
    · rfl
    · have hj₁j₂ : j₁ = j₂ ∨ (j₁ ∈ π₂ ∧ j₁ < i₂) := hinr j₁ (Or.inl rfl)
      rcases hj₁j₂ with rfl | ⟨_, hj₁i₂⟩
      · exact False.elim ((hj₂i₁.trans h₁.lt).false)
      · exact False.elim (((h₂.lt.trans hj₂i₁).trans (h₁.lt.trans hj₁i₂)).false)
  subst hi_eq
  have hj_eq : j₁ = j₂ := by
    rcases hinr j₁ (Or.inl rfl) with rfl | ⟨_, hj₁i⟩
    · rfl
    · exact False.elim ((h₁.lt.trans hj₁i).false)
  subst hj_eq
  have hpi1_ne : π₁ ≠ [] := by intro h; have := h₁.head; simp [h] at this
  have hpi2_ne : π₂ ≠ [] := by intro h; have := h₂.head; simp [h] at this
  have hsub_mem : ∀ v ∈ π₁, v ∈ π₂ := by
    intro v hv
    by_cases hvi : v = i₁
    · subst hvi
      have hhead2 := List.head_of_head?_eq_some h₂.head
      rw [← hhead2]
      exact List.head_mem hpi2_ne
    · by_cases hvj : v = j₁
      · subst hvj
        have hlast2 := List.getLast_of_getLast?_eq_some h₂.last
        rw [← hlast2]
        exact List.getLast_mem hpi2_ne
      · rcases h₁.internal_out v hv hvi hvj with hvi_lt | hvj_gt
        · rcases hinr v (Or.inr ⟨hv, hvi_lt⟩) with rfl | ⟨hv₂, _⟩
          · exact False.elim (hvj rfl)
          · exact hv₂
        · rcases hinl v (Or.inr ⟨hv, hvj_gt⟩) with rfl | ⟨hv₂, _⟩
          · exact False.elim (hvi rfl)
          · exact hv₂
  have hpi_eq : π₁ = π₂ := by
    have hidx_adj : ∀ {a b : ℕ} (ha : a < π₂.length) (hb : b < π₂.length),
        G.Adj (π₂[a]'ha) (π₂[b]'hb) → a + 1 = b ∨ b + 1 = a := by
      intro a b ha hb hadj
      rcases lt_trichotomy a b with hab | rfl | hba
      · by_cases hstep : a + 1 = b
        · exact Or.inl hstep
        · exact False.elim (h₂.not_adj_of_idx_add_two_le (by omega) hb hadj)
      · exact False.elim (G.ne_of_adj hadj rfl)
      · by_cases hstep : b + 1 = a
        · exact Or.inr hstep
        · exact False.elim (h₂.not_adj_of_idx_add_two_le (by omega) ha hadj.symm)
    have hprefix : ∀ k, (hk : k < π₁.length) →
        ∃ hk2 : k < π₂.length, π₁[k]'hk = π₂[k]'hk2 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rcases k with _ | k
        · have hk2 : 0 < π₂.length := List.length_pos_of_ne_nil hpi2_ne
          refine ⟨hk2, ?_⟩
          have h1 : π₁[0]'hk = i₁ := by
            have := List.head_of_head?_eq_some h₁.head
            rwa [List.head_eq_getElem hpi1_ne] at this
          have h2 : π₂[0]'hk2 = i₁ := by
            have := List.head_of_head?_eq_some h₂.head
            rwa [List.head_eq_getElem hpi2_ne] at this
          exact h1.trans h2.symm
        · obtain ⟨hk2, heqk⟩ := ih k (Nat.lt_succ_self k) (by omega)
          have hmem_k1 : π₁[k + 1]'hk ∈ π₂ := hsub_mem _ (List.getElem_mem hk)
          obtain ⟨b, hb, hpb⟩ := List.mem_iff_getElem.mp hmem_k1
          have hadj1 : G.Adj (π₁[k]'(by omega)) (π₁[k + 1]'hk) := by
            have hc := h₁.chain
            rw [List.isChain_iff_getElem] at hc
            exact hc k hk
          have hadj2 : G.Adj (π₂[k]'hk2) (π₂[b]'hb) := by
            rw [← heqk, hpb]; exact hadj1
          rcases hidx_adj hk2 hb hadj2 with hinc | hdec
          · subst hinc
            exact ⟨hb, hpb.symm⟩
          · have hb_lt : b < k + 1 := by omega
            have hpb_eq : π₁[b]'(by omega) = π₂[b]'hb := (ih b hb_lt (by omega)).2
            have hdup : π₁[b]'(by omega) = π₁[k + 1]'hk := hpb_eq.trans hpb
            have hne_idx : b ≠ k + 1 := by omega
            have hinj := List.nodup_iff_injective_getElem.mp h₁.nodup
            have heq_fin : (⟨b, by omega⟩ : Fin π₁.length) = ⟨k + 1, hk⟩ := hinj hdup
            exact False.elim (hne_idx (congrArg Fin.val heq_fin))
    have hlen_le : π₁.length ≤ π₂.length := by
      by_contra hgt
      push Not at hgt
      have hm : π₂.length - 1 < π₁.length := by omega
      have hpos2 : 0 < π₂.length := List.length_pos_of_ne_nil hpi2_ne
      obtain ⟨hk2m, heq_m⟩ := hprefix (π₂.length - 1) hm
      have hlast2 : π₂[π₂.length - 1]'hk2m = j₁ := by
        have := List.getLast_of_getLast?_eq_some h₂.last
        rwa [List.getLast_eq_getElem hpi2_ne] at this
      have hlast1 : π₁[π₁.length - 1]'(by omega) = j₁ := by
        have := List.getLast_of_getLast?_eq_some h₁.last
        rwa [List.getLast_eq_getElem hpi1_ne] at this
      have hdup : π₁[π₂.length - 1]'hm = π₁[π₁.length - 1]'(by omega) :=
        heq_m.trans (hlast2.trans hlast1.symm)
      have hne_idx : π₂.length - 1 ≠ π₁.length - 1 := by omega
      have hinj := List.nodup_iff_injective_getElem.mp h₁.nodup
      have heq_fin : (⟨π₂.length - 1, hm⟩ : Fin π₁.length) = ⟨π₁.length - 1, by omega⟩ :=
        hinj hdup
      exact hne_idx (congrArg Fin.val heq_fin)
    have hlen_eq : π₁.length = π₂.length := by
      refine le_antisymm hlen_le ?_
      have hpos1 : 0 < π₁.length := List.length_pos_of_ne_nil hpi1_ne
      have hpos2 : 0 < π₂.length := List.length_pos_of_ne_nil hpi2_ne
      obtain ⟨hk2, heqm⟩ := hprefix (π₁.length - 1) (by omega)
      have hlast1 : π₁[π₁.length - 1]'(by omega) = j₁ := by
        have := List.getLast_of_getLast?_eq_some h₁.last
        rwa [List.getLast_eq_getElem hpi1_ne] at this
      have hlast2 : π₂[π₂.length - 1]'(by omega) = j₁ := by
        have := List.getLast_of_getLast?_eq_some h₂.last
        rwa [List.getLast_eq_getElem hpi2_ne] at this
      have hdup : π₂[π₁.length - 1]'hk2 = π₂[π₂.length - 1]'(by omega) :=
        heqm.symm.trans (hlast1.trans hlast2.symm)
      have hinj := List.nodup_iff_injective_getElem.mp h₂.nodup
      have heq_fin : (⟨π₁.length - 1, hk2⟩ : Fin π₂.length) =
          ⟨π₂.length - 1, by omega⟩ := hinj hdup
      have heq_nat : π₁.length - 1 = π₂.length - 1 := congrArg Fin.val heq_fin
      omega
    exact List.ext_getElem hlen_eq fun k hk1 hk2 ↦ (hprefix k hk1).2
  exact ⟨rfl, rfl, hpi_eq⟩

end AdmissiblePaths

end Papers.arxiv_2608_28083
