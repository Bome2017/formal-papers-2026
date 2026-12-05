module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Cristina Dalfó,
   Mónica Reyes, "On the achromatic index of Johnson graphs $J(n,2)$", arXiv:2608.05056 (v1),
   https://arxiv.org/abs/2608.05056v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_05056.TokenGraphBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pairing Involution, Boxes, and Double-Box Edges on $\mathbb{Z}_n$ for Even $n$

This module formalizes the geometric decomposition of `johnsonGraph (ZMod n) 2` into boxes and
double-boxes for even `n ≥ 6` from Araujo-Pardo, Dalfó, and Reyes,
*On the achromatic index of Johnson graphs $J(n, 2)$* (`arXiv:2608.05056v1`, Subsection 2.1,
"The case of even $n$", lines 521–764):

1. **Pairing involution $p$ and parity-$0$ representative $I$ on $\mathbb{Z}_n$**:
   Defines the fixed-point-free pairing involution `evenPair` ($2k \leftrightarrow 2k + 1$) and
   its parity-$0$ representative `evenCenter` ($I = \{0, 2, \dots, n - 2\}$), proving involution,
   fixed-point freeness, parity-flip, and equality of central vertices $\{r, p(r)\}$.
2. **Boxes $B_r \cong K_{n - 2}$ and $1$-factorizations**:
   Defines the box vertex set `boxVerts heven r` ($\mathbb{Z}_n \setminus \{r, p(r)\}$) of even
   cardinality $n - 2$, constructs a $1$-factorization `evenBoxFactorization` with $n - 3$ factors,
   proves the box-ownership incidence property `exists_edge_evenBoxFactorization`, and establishes
   edge embeddings and projections between `boxVerts heven r` and `{x : ZMod n // x ≠ r}`.
3. **Double-boxes $\mathcal{DB}_{i(i + 1)}$ and central edges**:
   Defines the central edges `doubleBoxEdge` joining the central vertex $\{i_0, p(i_0)\}$ to
   vertices `specialVert` in $B_{i_0}$ and $B_{p(i_0)}$, together with the complement bijection
   `doubleBoxEquiv` on $n - 3$ remaining vertices.

## Main declarations

- **Pairing involution and index set $I$**:
  `Papers.arxiv_2608_05056.evenPair`, `Papers.arxiv_2608_05056.evenPair_def`,
  `Papers.arxiv_2608_05056.castHom_evenPair`, `Papers.arxiv_2608_05056.evenPair_evenPair`,
  `Papers.arxiv_2608_05056.evenPair_involutive`, `Papers.arxiv_2608_05056.evenPair_injective`,
  `Papers.arxiv_2608_05056.evenPair_ne`, `Papers.arxiv_2608_05056.evenCenter`,
  `Papers.arxiv_2608_05056.evenCenter_def`, `Papers.arxiv_2608_05056.castHom_evenCenter`,
  `Papers.arxiv_2608_05056.evenCenter_evenPair`,
  `Papers.arxiv_2608_05056.pairSubtype_evenPair_eq_iff`.
- **Boxes $B_r$ and $1$-factorizations**:
  `Papers.arxiv_2608_05056.boxVerts`, `Papers.arxiv_2608_05056.card_boxVerts`,
  `Papers.arxiv_2608_05056.even_card_boxVerts`,
  `Papers.arxiv_2608_05056.evenBoxFactorization`,
  `Papers.arxiv_2608_05056.isKFactorization_evenBoxFactorization`,
  `Papers.arxiv_2608_05056.exists_edge_evenBoxFactorization`,
  `Papers.arxiv_2608_05056.boxToFiberEmb`, `Papers.arxiv_2608_05056.boxEdgeToFiber`,
  `Papers.arxiv_2608_05056.fiberVertToBox`, `Papers.arxiv_2608_05056.fiberEdgeToBox`.
- **Double-box central edges**:
  `Papers.arxiv_2608_05056.doubleBoxEquiv`, `Papers.arxiv_2608_05056.specialVert`,
  `Papers.arxiv_2608_05056.doubleBoxFiberEdge`, `Papers.arxiv_2608_05056.doubleBoxEdge`,
  `Papers.arxiv_2608_05056.mem_central_doubleBoxEdge`,
  `Papers.arxiv_2608_05056.mem_box_doubleBoxEdge`.

## Source correspondence

Corresponds to `FINALOnlyJhonsonGraphs_250726_.tex`
(`arXiv:2608.05056v1`), Subsection 2.1 (`\subsubsection{The case of even $n$}`, lines 521–764):
- Pairing involution $p : \mathbb{Z}_n \to \mathbb{Z}_n$ and even index set $I$ (lines 525–580):
  `Papers.arxiv_2608_05056.evenPair`, `Papers.arxiv_2608_05056.evenCenter`.
- Boxes $B_r \cong K_{n - 2}$ and $1$-factorizations into $n - 3$ matchings (lines 581–708):
  `Papers.arxiv_2608_05056.boxVerts`, `Papers.arxiv_2608_05056.evenBoxFactorization`,
  `Papers.arxiv_2608_05056.isKFactorization_evenBoxFactorization`.
- Double-boxes $\mathcal{DB}_{i(i + 1)}$ and edges incident with central vertex $i(i + 1)$
  (lines 709–764): `Papers.arxiv_2608_05056.doubleBoxEdge`,
  `Papers.arxiv_2608_05056.specialVert`, `Papers.arxiv_2608_05056.doubleBoxEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05056

open Finset SimpleGraph

/-! ### 1. Pairing Involution $p$ and Parity-$0$ Representative $I$ on `ZMod n` -/

section PairingAndBoxes

/-- Fixed-point-free pairing involution $p$ on `ZMod n` for even `n`, matching `2k ↔ 2k + 1`. -/
def evenPair {n : ℕ} (heven : Even n) (x : ZMod n) : ZMod n :=
  if ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0 then x + 1 else x - 1

/-- Definitional expansion of `evenPair`. -/
lemma evenPair_def {n : ℕ} (heven : Even n) (x : ZMod n) :
    evenPair heven x =
      if ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0 then x + 1 else x - 1 := by
  rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- Applying `evenPair` flips parity modulo `2`. -/
theorem castHom_evenPair {n : ℕ} (heven : Even n) (x : ZMod n) :
    ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (evenPair heven x) =
      ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x + 1 := by
  rw [evenPair_def]
  split_ifs with hx
  · rw [map_add, map_one, hx]
  · rw [map_sub, map_one, zmod2_eq_one_of_ne_zero hx]
    decide

/-- Applying `evenPair` twice returns the original element. -/
@[simp]
theorem evenPair_evenPair {n : ℕ} (heven : Even n) (x : ZMod n) :
    evenPair heven (evenPair heven x) = x := by
  by_cases hx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0
  · have hpx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (x + 1) ≠ 0 := by
      rw [map_add, map_one, hx, zero_add]
      decide
    simp only [evenPair_def, hx, ↓reduceIte, hpx]
    ring
  · have hpx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (x - 1) = 0 := by
      rw [map_sub, map_one, zmod2_eq_one_of_ne_zero hx]
      decide
    simp only [evenPair_def, hx, ↓reduceIte, hpx]
    ring

/-- `evenPair` is an involution on `ZMod n`. -/
theorem evenPair_involutive {n : ℕ} (heven : Even n) :
    Function.Involutive (evenPair heven) :=
  evenPair_evenPair heven

/-- `evenPair` is injective on `ZMod n`. -/
theorem evenPair_injective {n : ℕ} (heven : Even n) :
    Function.Injective (evenPair heven) :=
  (evenPair_involutive heven).injective

private lemma one_ne_zero_of_even {n : ℕ} (heven : Even n) : (1 : ZMod n) ≠ 0 := by
  intro h1
  have h1' : ((1 : ℕ) : ZMod n) = 0 := by simpa using h1
  rw [CharP.cast_eq_zero_iff (ZMod n) n 1] at h1'
  have hn1 : n = 1 := Nat.eq_one_of_dvd_one h1'
  subst hn1
  exact Nat.not_even_one heven

/-- `evenPair` has no fixed points for even `n`. -/
theorem evenPair_ne {n : ℕ} (heven : Even n) (x : ZMod n) : evenPair heven x ≠ x := by
  intro h
  have h1 := one_ne_zero_of_even heven
  rw [evenPair_def] at h
  split_ifs at h
  · exact h1 (by calc (1 : ZMod n) = (x + 1) - x := by ring
      _ = 0 := sub_eq_zero.mpr h)
  · exact h1 (by calc (1 : ZMod n) = x - (x - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm)

/-- Canonical parity-`0` representative in $I$ of the pair `{x, evenPair heven x}`. -/
def evenCenter {n : ℕ} (heven : Even n) (x : ZMod n) : ZMod n :=
  if ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0 then x else evenPair heven x

/-- Definitional expansion of `evenCenter`. -/
lemma evenCenter_def {n : ℕ} (heven : Even n) (x : ZMod n) :
    evenCenter heven x =
      if ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0 then x else evenPair heven x := by
  rfl

/-- `evenCenter heven x` always has parity `0` modulo `2`. -/
theorem castHom_evenCenter {n : ℕ} (heven : Even n) (x : ZMod n) :
    ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) (evenCenter heven x) = 0 := by
  rw [evenCenter_def]
  split_ifs with hx
  · exact hx
  · rw [castHom_evenPair, zmod2_eq_one_of_ne_zero hx]
    decide

/-- `evenCenter` is invariant under `evenPair`. -/
@[simp]
theorem evenCenter_evenPair {n : ℕ} (heven : Even n) (x : ZMod n) :
    evenCenter heven (evenPair heven x) = evenCenter heven x := by
  rw [evenCenter_def, evenCenter_def]
  split_ifs with h1 h2 h3
  · rw [castHom_evenPair, h2] at h1
    exact absurd h1 (by decide)
  · rfl
  · exact evenPair_evenPair heven x
  · rw [castHom_evenPair, zmod2_eq_one_of_ne_zero h3] at h1
    exact absurd (by decide : (1 : ZMod 2) + 1 = 0) h1

/-- When `x` has parity `0` modulo `2`, `evenPair heven x = x + 1`. -/
theorem evenPair_eq_add_one_of_castHom_eq_zero {n : ℕ} (heven : Even n) {x : ZMod n}
    (hx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0) :
    evenPair heven x = x + 1 := by
  simp [evenPair_def, hx]

/-- Every element `x : ZMod n` equals either `evenCenter heven x` or
`evenPair heven (evenCenter heven x)`. -/
theorem eq_evenCenter_or_eq_evenPair {n : ℕ} (heven : Even n) (x : ZMod n) :
    x = evenCenter heven x ∨ x = evenPair heven (evenCenter heven x) := by
  rw [evenCenter_def]
  split_ifs with hx
  · exact Or.inl rfl
  · exact Or.inr (evenPair_evenPair heven x).symm

/-- When `x` has parity `0` modulo `2`, `evenCenter heven x = x`. -/
theorem evenCenter_eq_self_of_castHom_eq_zero {n : ℕ} (heven : Even n) {x : ZMod n}
    (hx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0) :
    evenCenter heven x = x := by
  simp [evenCenter_def, hx]

/-- When `x` has nonzero parity modulo `2`, `evenCenter heven x = x - 1`. -/
theorem evenCenter_eq_sub_one_of_castHom_ne_zero {n : ℕ} (heven : Even n) {x : ZMod n}
    (hx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x ≠ 0) :
    evenCenter heven x = x - 1 := by
  simp only [evenCenter_def, evenPair_def, hx, ↓reduceIte]

/-- Two central vertices `{x, p(x)}` and `{y, p(y)}` coincide iff their parity-`0`
representatives coincide. -/
theorem pairSubtype_evenPair_eq_iff {n : ℕ} (heven : Even n) (x y : ZMod n) :
    pairSubtype (evenPair_ne heven x).symm = pairSubtype (evenPair_ne heven y).symm ↔
      evenCenter heven x = evenCenter heven y := by
  rw [pairSubtype_eq_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨hxy, _⟩)
    · rfl
    · rw [hxy, evenCenter_evenPair]
  · intro hc
    rcases eq_evenCenter_or_eq_evenPair heven x with hx | hx <;>
      rcases eq_evenCenter_or_eq_evenPair heven y with hy | hy
    · exact Or.inl ⟨hx.trans (hc.trans hy.symm),
        congrArg (evenPair heven) (hx.trans (hc.trans hy.symm))⟩
    · exact Or.inr ⟨calc x = evenCenter heven x := hx
          _ = evenCenter heven y := hc
          _ = evenPair heven (evenPair heven (evenCenter heven y)) := (evenPair_evenPair _ _).symm
          _ = evenPair heven y := congrArg (evenPair heven) hy.symm,
        calc evenPair heven x = evenPair heven (evenCenter heven x) := congrArg (evenPair heven) hx
          _ = evenPair heven (evenCenter heven y) := congrArg (evenPair heven) hc
          _ = y := hy.symm⟩
    · exact Or.inr ⟨calc x = evenPair heven (evenCenter heven x) := hx
          _ = evenPair heven (evenCenter heven y) := congrArg (evenPair heven) hc
          _ = evenPair heven y := congrArg (evenPair heven) hy.symm,
        calc evenPair heven x = evenPair heven (evenPair heven (evenCenter heven x)) :=
            congrArg (evenPair heven) hx
          _ = evenCenter heven x := evenPair_evenPair _ _
          _ = evenCenter heven y := hc
          _ = y := hy.symm⟩
    · exact Or.inl ⟨hx.trans ((congrArg (evenPair heven) hc).trans hy.symm),
        congrArg (evenPair heven) (hx.trans ((congrArg (evenPair heven) hc).trans hy.symm))⟩

/-! ### 2. Boxes $B_r$, $1$-Factorizations, and Fiber Embeddings -/

/-- Vertex set of the box $B_r$ in `ZMod n`: elements distinct from `r` and `evenPair heven r`. -/
abbrev boxVerts {n : ℕ} (heven : Even n) (r : ZMod n) : Type :=
  {x : ZMod n // x ≠ r ∧ x ≠ evenPair heven r}

/-- Definitional expansion of `boxVerts`. -/
lemma boxVerts_def {n : ℕ} (heven : Even n) (r : ZMod n) :
    boxVerts heven r = {x : ZMod n // x ≠ r ∧ x ≠ evenPair heven r} :=
  rfl

/-- Membership in `boxVerts` is invariant under replacing `r` by `evenCenter heven r`. -/
theorem mem_boxVerts_evenCenter {n : ℕ} (heven : Even n) (r x : ZMod n) :
    (x ≠ evenCenter heven r ∧ x ≠ evenPair heven (evenCenter heven r)) ↔
      (x ≠ r ∧ x ≠ evenPair heven r) := by
  rw [evenCenter_def]
  split_ifs with hr
  · rfl
  · rw [evenPair_evenPair, and_comm]

/-- Each box vertex set `boxVerts heven r` has cardinality `n - 2`. -/
theorem card_boxVerts {n : ℕ} [NeZero n] (heven : Even n) (r : ZMod n) :
    Fintype.card (boxVerts heven r) = n - 2 := by
  have heq : boxVerts heven r ≃ {x : ZMod n // x ∉ ({r, evenPair heven r} : Finset (ZMod n))} :=
    Equiv.subtypeEquivRight fun x ↦ by simp [Finset.mem_insert, Finset.mem_singleton, not_or]
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl, ZMod.card, Fintype.card_coe,
    Finset.card_pair (evenPair_ne heven r).symm]

/-- For even `n ≥ 2`, `boxVerts heven r` has even cardinality. -/
theorem even_card_boxVerts {n : ℕ} (hn : 2 ≤ n) [NeZero n] (heven : Even n) (r : ZMod n) :
    Even (Fintype.card (boxVerts heven r)) := by
  rw [card_boxVerts heven r]
  obtain ⟨k, rfl⟩ := heven
  refine ⟨k - 1, by omega⟩

/-- Nonzero natural numbers strictly below `n` cast to nonzero elements of `ZMod n`. -/
theorem zmod_natCast_ne_zero {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hkn] at hv
  omega

/-- Canonical witness vertex `r + 2` in `boxVerts heven r` for even `n ≥ 6`. -/
def boxVertsDefault {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (r : ZMod n) :
    boxVerts heven r :=
  ⟨r + 2, by
    refine ⟨?_, ?_⟩
    · intro h
      exact zmod_natCast_ne_zero (n := n) (k := 2) (by omega) (by omega)
        (by calc ((2 : ℕ) : ZMod n) = (r + 2) - r := by push_cast; ring
          _ = 0 := sub_eq_zero.mpr h)
    · rw [evenPair_def]
      split_ifs
      · intro h
        exact zmod_natCast_ne_zero (n := n) (k := 1) (by omega) (by omega)
          (by calc ((1 : ℕ) : ZMod n) = (r + 2) - (r + 1) := by push_cast; ring
            _ = 0 := sub_eq_zero.mpr h)
      · intro h
        exact zmod_natCast_ne_zero (n := n) (k := 3) (by omega) (by omega)
          (by calc ((3 : ℕ) : ZMod n) = (r + 2) - (r - 1) := by push_cast; ring
            _ = 0 := sub_eq_zero.mpr h)⟩

private noncomputable def boxFactor {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n)
    (r : ZMod n) :
    Σ' (H : Fin (n - 3) → SimpleGraph (boxVerts heven r)),
      (⊤ : SimpleGraph (boxVerts heven r)).IsKFactorization 1 H := by
  classical
  have hcard : Fintype.card (boxVerts heven r) - 1 = n - 3 := by
    rw [card_boxVerts heven r]
    omega
  have hex := exists_isKFactorization_top_of_even_card (even_card_boxVerts (by omega) heven r)
  exact ⟨hex.choose ∘ (finCongr hcard).symm, hex.choose_spec.comp_equiv (finCongr hcard).symm⟩

/-- Chosen `1`-factorization of the complete box graph on `boxVerts heven r` into `n - 3`
matchings for even `n ≥ 6`. -/
noncomputable def evenBoxFactorization {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n)
    (r : ZMod n) : Fin (n - 3) → SimpleGraph (boxVerts heven r) :=
  (boxFactor hn heven r).1

/-- `evenBoxFactorization hn heven r` is a `1`-factorization of `⊤` on `boxVerts heven r`. -/
theorem isKFactorization_evenBoxFactorization {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n)
    (r : ZMod n) :
    (⊤ : SimpleGraph (boxVerts heven r)).IsKFactorization 1
      (evenBoxFactorization hn heven r) :=
  (boxFactor hn heven r).2

/-- Box-ownership incidence property: every vertex `v : boxVerts heven r` and every color
coordinate `k : Fin (n - 3)` is incident with an edge in `B_r` of factor `k`. -/
theorem exists_edge_evenBoxFactorization {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n)
    (r : ZMod n) (v : boxVerts heven r) (k : Fin (n - 3)) :
    ∃ (w : boxVerts heven r) (hvw : (⊤ : SimpleGraph (boxVerts heven r)).Adj v w),
      (isKFactorization_evenBoxFactorization hn heven r).lineGraphColoring ⟨s(v, w), hvw⟩ = k := by
  have hk := (isKFactorization_evenBoxFactorization hn heven r).isKFactor k
  obtain ⟨w, hw⟩ := Set.encard_eq_one.mp (hk.encard_neighborSet v)
  have hadj : (evenBoxFactorization hn heven r k).Adj v w := by
    rw [← mem_neighborSet, hw]
    exact Set.mem_singleton w
  refine ⟨w, hk.le hadj, ?_⟩
  rw [IsKFactorization.lineGraphColoring_eq_iff]
  exact hadj

/-- Canonical inclusion of `boxVerts heven r` into `{x : ZMod n // x ≠ r}`. -/
def boxToFiberEmb {n : ℕ} (heven : Even n) (r : ZMod n) :
    boxVerts heven r ↪ {x : ZMod n // x ≠ r} :=
  ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

/-- Underlying `ZMod n` value of `boxToFiberEmb heven r u`. -/
@[simp]
theorem boxToFiberEmb_coe {n : ℕ} (heven : Even n) (r : ZMod n) (u : boxVerts heven r) :
    (boxToFiberEmb heven r u).1 = u.1 := by
  rfl

/-- Inclusion of an edge of `B_r` into the `r`-th fiber complete graph on `{x : ZMod n // x ≠ r}`.
-/
def boxEdgeToFiber {n : ℕ} (heven : Even n) (r : ZMod n)
    (e : (⊤ : SimpleGraph (boxVerts heven r)).edgeSet) :
    (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).edgeSet :=
  ⟨e.1.map (boxToFiberEmb heven r), by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    simpa [Sym2.map_mk] using (boxToFiberEmb heven r).injective.ne he⟩

/-- Underlying `Sym2` value of `boxEdgeToFiber heven r e`. -/
@[simp]
theorem boxEdgeToFiber_val {n : ℕ} (heven : Even n) (r : ZMod n)
    (e : (⊤ : SimpleGraph (boxVerts heven r)).edgeSet) :
    (boxEdgeToFiber heven r e : Sym2 {x : ZMod n // x ≠ r}) =
      e.1.map (boxToFiberEmb heven r) := by
  rfl

/-- No edge embedded from `B_r` is incident to `evenPair heven r`. -/
theorem pr_notMem_boxEdgeToFiber {n : ℕ} (heven : Even n) (r : ZMod n)
    (e : (⊤ : SimpleGraph (boxVerts heven r)).edgeSet) :
    ⟨evenPair heven r, evenPair_ne heven r⟩ ∉
      (boxEdgeToFiber heven r e : Sym2 {x : ZMod n // x ≠ r}) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  simp only [boxEdgeToFiber_val, Sym2.map_mk, Sym2.mem_iff, Subtype.ext_iff, boxToFiberEmb_coe]
  rintro (h | h)
  · exact u.2.2 h.symm
  · exact v.2.2 h.symm

/-- Retraction from `{x : ZMod n // x ≠ r}` to `boxVerts heven r` sending `p(r)` to
`boxVertsDefault`. -/
def fiberVertToBox {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (r : ZMod n)
    (u : {x : ZMod n // x ≠ r}) : boxVerts heven r :=
  if h : u.1 = evenPair heven r then boxVertsDefault hn heven r else ⟨u.1, u.2, h⟩

/-- On vertices distinct from `evenPair heven r`, `fiberVertToBox` preserves the underlying value.
-/
theorem fiberVertToBox_coe {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (r : ZMod n)
    {u : {x : ZMod n // x ≠ r}} (hu : u ≠ ⟨evenPair heven r, evenPair_ne heven r⟩) :
    (fiberVertToBox hn heven r u).1 = u.1 := by
  have hne : u.1 ≠ evenPair heven r := fun h ↦ hu (Subtype.ext h)
  simp [fiberVertToBox, hne]

/-- `fiberVertToBox` is a left inverse to `boxToFiberEmb`. -/
theorem fiberVertToBox_boxToFiberEmb {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (r : ZMod n)
    (u : boxVerts heven r) :
    fiberVertToBox hn heven r (boxToFiberEmb heven r u) = u := by
  apply Subtype.ext
  exact fiberVertToBox_coe hn heven r (fun h ↦ u.2.2 (congrArg Subtype.val h))

/-- Projection of a non-central fiber edge (avoiding `p(r)`) to an edge of the box `B_r`. -/
def fiberEdgeToBox {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (r : ZMod n)
    (f : (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).edgeSet)
    (hf : ⟨evenPair heven r, evenPair_ne heven r⟩ ∉ (f : Sym2 {x : ZMod n // x ≠ r})) :
    (⊤ : SimpleGraph (boxVerts heven r)).edgeSet :=
  ⟨f.1.map (fiberVertToBox hn heven r), by
    rcases f with ⟨f, hf'⟩
    induction f using Sym2.ind with | _ u v =>
    have hu : u ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ := fun h ↦ hf (h ▸ Sym2.mem_mk_left u v)
    have hv : v ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ := fun h ↦ hf (h ▸ Sym2.mem_mk_right u v)
    simp only [Sym2.map_mk, mem_edgeSet, top_adj, ne_eq]
    rw [Subtype.ext_iff, fiberVertToBox_coe hn heven r hu, fiberVertToBox_coe hn heven r hv]
    exact Subtype.coe_ne_coe.mpr hf'⟩

/-- `fiberEdgeToBox` is a left inverse to `boxEdgeToFiber`. -/
theorem fiberEdgeToBox_boxEdgeToFiber {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (r : ZMod n)
    (e : (⊤ : SimpleGraph (boxVerts heven r)).edgeSet) :
    fiberEdgeToBox hn heven r (boxEdgeToFiber heven r e)
      (pr_notMem_boxEdgeToFiber heven r e) = e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  apply Subtype.ext
  change (boxEdgeToFiber heven r ⟨s(u, v), he⟩ : Sym2 _).map (fiberVertToBox hn heven r) = s(u, v)
  rw [boxEdgeToFiber_val, Sym2.map_mk, Sym2.map_mk,
    fiberVertToBox_boxToFiberEmb, fiberVertToBox_boxToFiberEmb]

/-- Line-graph adjacency of non-central fiber edges lifts to `boxVerts heven r`. -/
theorem lineGraph_adj_fiberEdgeToBox {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (r : ZMod n)
    {f₁ f₂ : (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).edgeSet}
    (hf₁ : ⟨evenPair heven r, evenPair_ne heven r⟩ ∉ (f₁ : Sym2 {x : ZMod n // x ≠ r}))
    (hf₂ : ⟨evenPair heven r, evenPair_ne heven r⟩ ∉ (f₂ : Sym2 {x : ZMod n // x ≠ r}))
    (hadj : (⊤ : SimpleGraph {x : ZMod n // x ≠ r}).lineGraph.Adj f₁ f₂) :
    (⊤ : SimpleGraph (boxVerts heven r)).lineGraph.Adj
      (fiberEdgeToBox hn heven r f₁ hf₁) (fiberEdgeToBox hn heven r f₂ hf₂) := by
  obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
  have hne' : fiberEdgeToBox hn heven r f₁ hf₁ ≠ fiberEdgeToBox hn heven r f₂ hf₂ := by
    intro heq
    apply hne
    rcases f₁ with ⟨f₁, hf₁'⟩
    rcases f₂ with ⟨f₂, hf₂'⟩
    induction f₁ using Sym2.ind with | _ u₁ v₁ =>
    induction f₂ using Sym2.ind with | _ u₂ v₂ =>
    have hu₁ : u₁ ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ :=
      fun h ↦ hf₁ (h ▸ Sym2.mem_mk_left u₁ v₁)
    have hv₁ : v₁ ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ :=
      fun h ↦ hf₁ (h ▸ Sym2.mem_mk_right u₁ v₁)
    have hu₂ : u₂ ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ :=
      fun h ↦ hf₂ (h ▸ Sym2.mem_mk_left u₂ v₂)
    have hv₂ : v₂ ≠ ⟨evenPair heven r, evenPair_ne heven r⟩ :=
      fun h ↦ hf₂ (h ▸ Sym2.mem_mk_right u₂ v₂)
    have hval := congrArg Subtype.val heq
    simp only [fiberEdgeToBox, Sym2.map_mk, Sym2.eq_iff] at hval
    apply Subtype.ext
    rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : u₁ = u₂ := Subtype.ext (by
        rw [← fiberVertToBox_coe hn heven r hu₁, ← fiberVertToBox_coe hn heven r hu₂, h1])
      have h2' : v₁ = v₂ := Subtype.ext (by
        rw [← fiberVertToBox_coe hn heven r hv₁, ← fiberVertToBox_coe hn heven r hv₂, h2])
      exact congrArg₂ (fun a b ↦ s(a, b)) h1' h2'
    · have h1' : u₁ = v₂ := Subtype.ext (by
        rw [← fiberVertToBox_coe hn heven r hu₁, ← fiberVertToBox_coe hn heven r hv₂, h1])
      have h2' : v₁ = u₂ := Subtype.ext (by
        rw [← fiberVertToBox_coe hn heven r hv₁, ← fiberVertToBox_coe hn heven r hu₂, h2])
      exact (congrArg₂ (fun a b ↦ s(a, b)) h1' h2').trans Sym2.eq_swap
  refine lineGraph_adj_iff_exists.mpr ⟨hne', fiberVertToBox hn heven r w, ?_, ?_⟩
  · dsimp only [fiberEdgeToBox]; exact Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩
  · dsimp only [fiberEdgeToBox]; exact Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩

/-! ### 3. Double-Box Central Edges and Complement Bijection -/

/-- Bijection between the `n - 3` non-target vertices of `boxVerts heven i₀` and `Fin (n - 3)`. -/
noncomputable def doubleBoxEquiv {n : ℕ} (hn : 6 ≤ n) [NeZero n] (heven : Even n)
    (i₀ : ZMod n) (t : boxVerts heven i₀) : {x : boxVerts heven i₀ // x ≠ t} ≃ Fin (n - 3) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_boxVerts heven i₀]
    omega)

/-- Non-central endpoint `{r, t}` of a central edge in double-box $\mathcal{DB}_{i_0, p(i_0)}$,
where `r = i₀` for `s = false` and `r = p(i₀)` for `s = true`. -/
def specialVert {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (t : boxVerts heven i₀) : {s : Finset (ZMod n) // s.card = 2} :=
  pairSubtype (show (if s then evenPair heven i₀ else i₀) ≠ t.1 by
    cases s <;> [exact t.2.1.symm; exact t.2.2.symm])

/-- Definitional expansion of `specialVert`. -/
lemma specialVert_def {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (t : boxVerts heven i₀) :
    specialVert heven i₀ s t =
      pairSubtype (show (if s then evenPair heven i₀ else i₀) ≠ t.1 by
        cases s <;> [exact t.2.1.symm; exact t.2.2.symm]) := by
  rfl

/-- Underlying finset of `specialVert heven i₀ s t`. -/
@[simp]
theorem specialVert_val {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (t : boxVerts heven i₀) :
    (specialVert heven i₀ s t).1 = {if s then evenPair heven i₀ else i₀, t.1} := by
  rw [specialVert_def, pairSubtype_val]

/-- Fiber edge in `{x : ZMod n // x ≠ r}` corresponding to the central edge joining `{i₀, p(i₀)}`
to `{r, j}`. -/
def doubleBoxFiberEdge {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (j : boxVerts heven i₀) :
    (⊤ : SimpleGraph {x : ZMod n // x ≠ (if s then evenPair heven i₀ else i₀)}).edgeSet :=
  let r := if s then evenPair heven i₀ else i₀
  have hjr : j.1 ≠ r := by dsimp only [r]; cases s <;> [exact j.2.1; exact j.2.2]
  have hne : (⟨evenPair heven r, evenPair_ne heven r⟩ : {x : ZMod n // x ≠ r}) ≠ ⟨j.1, hjr⟩ := by
    rw [ne_eq, Subtype.ext_iff]
    dsimp only [r]
    cases s
    · exact j.2.2.symm
    · simp only [↓reduceIte, evenPair_evenPair]
      exact j.2.1.symm
  ⟨s(⟨evenPair heven r, evenPair_ne heven r⟩, ⟨j.1, hjr⟩), hne⟩

/-- Underlying `Sym2` value of `doubleBoxFiberEdge heven i₀ s j`. -/
@[simp]
theorem doubleBoxFiberEdge_val {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (j : boxVerts heven i₀) :
    (doubleBoxFiberEdge heven i₀ s j :
        Sym2 {x : ZMod n // x ≠ (if s then evenPair heven i₀ else i₀)}) =
      s(⟨evenPair heven (if s then evenPair heven i₀ else i₀),
          evenPair_ne heven (if s then evenPair heven i₀ else i₀)⟩,
        ⟨j.1, by cases s <;> [exact j.2.1; exact j.2.2]⟩) := by
  rfl

/-- Edge of `johnsonGraph (ZMod n) 2` in double-box $\mathcal{DB}_{i_0, p(i_0)}$ joining the
central vertex `{i₀, p(i₀)}` to `specialVert heven i₀ s j`. -/
noncomputable def doubleBoxEdge {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (j : boxVerts heven i₀) : (johnsonGraph (ZMod n) 2).edgeSet :=
  (johnsonTwoEdgeEquiv (ZMod n)).symm
    ⟨if s then evenPair heven i₀ else i₀, doubleBoxFiberEdge heven i₀ s j⟩

/-- Definitional expansion of `doubleBoxEdge`. -/
lemma doubleBoxEdge_def {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (j : boxVerts heven i₀) :
    doubleBoxEdge heven i₀ s j =
      (johnsonTwoEdgeEquiv (ZMod n)).symm
        ⟨if s then evenPair heven i₀ else i₀, doubleBoxFiberEdge heven i₀ s j⟩ := by
  rfl

/-- Underlying `Sym2` value of `doubleBoxEdge heven i₀ s j` as the unordered pair of vertices
`{i₀, p(i₀)}` and `specialVert heven i₀ s j`. -/
theorem doubleBoxEdge_coe {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (j : boxVerts heven i₀) :
    (doubleBoxEdge heven i₀ s j : Sym2 {s : Finset (ZMod n) // s.card = 2}) =
      s(pairSubtype (evenPair_ne heven i₀).symm, specialVert heven i₀ s j) := by
  rw [doubleBoxEdge_def, johnsonTwoEdgeEquiv_symm_apply_coe, doubleBoxFiberEdge_val, Sym2.map_mk]
  congr 1
  exact (pairSubtype_evenPair_eq_iff heven _ i₀).mpr
    (by cases s <;> simp [evenCenter_evenPair])

/-- Every `doubleBoxEdge heven i₀ s j` is incident with the central vertex `{i₀, p(i₀)}`. -/
theorem mem_central_doubleBoxEdge {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (j : boxVerts heven i₀) :
    pairSubtype (evenPair_ne heven i₀).symm ∈
      (doubleBoxEdge heven i₀ s j : Sym2 {s : Finset (ZMod n) // s.card = 2}) := by
  rw [doubleBoxEdge_coe]
  exact Sym2.mem_mk_left _ _

/-- Every `doubleBoxEdge heven i₀ s j` is incident with `specialVert heven i₀ s j`. -/
theorem mem_box_doubleBoxEdge {n : ℕ} (heven : Even n) (i₀ : ZMod n) (s : Bool)
    (j : boxVerts heven i₀) :
    specialVert heven i₀ s j ∈
      (doubleBoxEdge heven i₀ s j : Sym2 {s : Finset (ZMod n) // s.card = 2}) := by
  rw [doubleBoxEdge_coe]
  exact Sym2.mem_mk_right _ _

/-- Decomposes `r` into `if decide (r ≠ evenCenter heven r) then p(i₀) else i₀`. -/
theorem doubleBox_evenCenter_self_if_side {n : ℕ} (heven : Even n) (r : ZMod n) :
    let i₀ := evenCenter heven r
    let s := decide (r ≠ i₀)
    r = if s then evenPair heven i₀ else i₀ := by
  intro i₀ s
  by_cases hrc : r = i₀
  · rw [show s = false from decide_eq_false (not_not.mpr hrc)]; exact hrc
  · rw [show s = true from decide_eq_true hrc]
    exact (eq_evenCenter_or_eq_evenPair heven r).resolve_left hrc

/-- Decomposes `evenPair heven r` into `if decide (p(r) ≠ i₀) then p(i₀) else i₀`. -/
theorem doubleBox_evenCenter_if_side {n : ℕ} (heven : Even n) (r : ZMod n) :
    let i₀ := evenCenter heven r
    let s := decide (evenPair heven r ≠ i₀)
    evenPair heven r = if s then evenPair heven i₀ else i₀ := by
  simpa [evenCenter_evenPair] using doubleBox_evenCenter_self_if_side heven (evenPair heven r)

/-- Equality criterion for `(johnsonTwoEdgeEquiv (ZMod n)).symm` from endpoint equality. -/
theorem johnsonTwoEdgeEquiv_symm_eq_of_val {n : ℕ} {r₁ r₂ : ZMod n}
    {f₁ : (⊤ : SimpleGraph {x : ZMod n // x ≠ r₁}).edgeSet}
    {f₂ : (⊤ : SimpleGraph {x : ZMod n // x ≠ r₂}).edgeSet}
    {u₁ v₁ : {x : ZMod n // x ≠ r₁}} {u₂ v₂ : {x : ZMod n // x ≠ r₂}}
    (hf₁ : (f₁ : Sym2 {x : ZMod n // x ≠ r₁}) = s(u₁, v₁))
    (hf₂ : (f₂ : Sym2 {x : ZMod n // x ≠ r₂}) = s(u₂, v₂))
    (h1 : pairSubtype u₁.2.symm = pairSubtype u₂.2.symm)
    (h2 : pairSubtype v₁.2.symm = pairSubtype v₂.2.symm) :
    (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r₁, f₁⟩ =
      (johnsonTwoEdgeEquiv (ZMod n)).symm ⟨r₂, f₂⟩ := by
  apply Subtype.ext
  rw [johnsonTwoEdgeEquiv_symm_apply_coe, johnsonTwoEdgeEquiv_symm_apply_coe, hf₁, hf₂,
    Sym2.map_mk, Sym2.map_mk, h1, h2]

end PairingAndBoxes

end Papers.arxiv_2608_05056
