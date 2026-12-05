module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.PatternsBranchUnion

/-!
# Small-`k` Counterexamples for Section 3.3 Color-Forcing Constructions

Genuine-carrier counterexamples showing that the `k ≥ 1` lower bound stated in
Definitions `dfn:construct-matching`, `dfn:construct-crossing`, `dfn:construct-ptwo`, and
`dfn:two-mono-cherries` (and Lemmata `lemma:separated-edges`, `lemma:overtop-edges`,
`lemma:crossing-edges`, `lemma:ptwo`, and `lemma:two-mono-cherries`) of `arXiv:2606.16955` fails at
small `k`: `sepP4` (`separated`, `k = 1`), `overtopFin5` (`overtop`, `k = 1`), `crossingFin5`
(`crossing`, `k = 1`), `K₃` and `ptwoP4` (`ptwo`, `k = 1, 2, 3`), and `c4Graph`
(`two-mono-cherries`, `k = 1`).
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

private lemma map_pair_eq_sym2_endpoints {W V : Type*} [LinearOrder W] [LinearOrder V]
    {F : SimpleGraph W} {Z : SimpleGraph V} (φ : OrderedIndCopy F Z)
    {a b : W} (hab : a < b) {x y : V} (hxy : x < y)
    (heq : Sym2.map φ s(a, b) = s(x, y)) : φ a = x ∧ φ b = y :=
  sym2_eq_of_ordered_pair (φ.strictMono hab) hxy heq

private lemma map_pair_eq_map_pair_endpoints {W V : Type*} [LinearOrder W] [LinearOrder V]
    {F : SimpleGraph W} {Z : SimpleGraph V} (φ₀ φ₁ : OrderedIndCopy F Z)
    {a b c d : W} (hab : a < b) (hcd : c < d)
    (heq : Sym2.map φ₁ s(a, b) = Sym2.map φ₀ s(c, d)) : φ₁ a = φ₀ c ∧ φ₁ b = φ₀ d :=
  sym2_eq_of_ordered_pair (φ₁.strictMono hab) (φ₀.strictMono hcd) heq

/-! ### 1. Separated Matching (`dfn:construct-matching` / `lemma:separated-edges`, `k = 1`) -/

/-- Ordered path graph `P₄` (`0 - 1 - 2 - 3`) on `Fin 4`. -/
def sepP4 : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)
  symm := ⟨fun _ _ h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- Adjacency characterization of `sepP4`. -/
@[simp] theorem sepP4_adj (u v : Fin 4) :
    sepP4.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) := by rfl

/-- Distinguished edge `e = 01` of `sepP4`. -/
def sepE : sepP4.edgeSet := ⟨s(0, 1), by simp⟩
/-- Distinguished edge `e' = 23` of `sepP4`. -/
def sepE' : sepP4.edgeSet := ⟨s(2, 3), by simp⟩
/-- Distinguished middle edge `f = 12` of `sepP4`. -/
def sepF : sepP4.edgeSet := ⟨s(1, 2), by simp⟩

/-- Underlying unordered pair of `sepE`. -/
@[simp] theorem sepE_coe : sepE.1 = s(0, 1) := by rfl
/-- Underlying unordered pair of `sepE'`. -/
@[simp] theorem sepE'_coe : sepE'.1 = s(2, 3) := by rfl
/-- Underlying unordered pair of `sepF`. -/
@[simp] theorem sepF_coe : sepF.1 = s(1, 2) := by rfl

/-- The edges `sepE = 01` and `sepE' = 23` form a separated matching in `sepP4`. -/
theorem sepP4_isSeparatedEdges : IsSeparatedEdges sepE sepE' := by
  rw [isSeparatedEdges_iff, sepE_coe, sepE'_coe, edgeMax_mk, edgeMin_mk]; decide

/-- The edge `sepF = 12` is a suitable third edge of `sepP4` (`f ∈ E(F₀) \ {e, e'}`). -/
theorem sepP4_suitable : sepF ≠ sepE ∧ sepF ≠ sepE' := by
  constructor <;> (intro h; have h1 := congrArg Subtype.val h; simp at h1)

/-- In `sepP4`, the construction `Z_F^k(e, e'; f)` from `dfn:construct-matching` is impossible for
`k = 1`: `F₁` enforces `¬ Z.Adj (F₀ 2) x₂` while `F₂` enforces `Z.Adj (F₀ 2) x₂`. -/
theorem separated_k_eq_one_impossible {V : Type*} [LinearOrder V] {Z : SimpleGraph V}
    (F₀ F₁ F₂ : OrderedIndCopy sepP4 Z) (x₂ y₂ : V)
    (_hx₀ : F₀ 3 < x₂) (hxy : x₂ < y₂)
    (hF₁e : Sym2.map F₁ sepE.1 = Sym2.map F₀ sepE'.1)
    (hF₁e' : Sym2.map F₁ sepE'.1 = s(x₂, y₂))
    (hF₂e : Sym2.map F₂ sepE.1 = Sym2.map F₀ sepF.1)
    (hF₂e' : Sym2.map F₂ sepE'.1 = s(x₂, y₂)) : False := by
  simp only [sepE_coe, sepE'_coe, sepF_coe] at hF₁e hF₁e' hF₂e hF₂e'
  obtain ⟨hF₁0, _⟩ := map_pair_eq_map_pair_endpoints F₀ F₁
    (by decide : (0 : Fin 4) < 1) (by decide : (2 : Fin 4) < 3) hF₁e
  obtain ⟨hF₁2, _⟩ := map_pair_eq_sym2_endpoints F₁ (by decide : (2 : Fin 4) < 3) hxy hF₁e'
  obtain ⟨_, hF₂1⟩ := map_pair_eq_map_pair_endpoints F₀ F₂
    (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) hF₂e
  obtain ⟨hF₂2, _⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (2 : Fin 4) < 3) hxy hF₂e'
  have hnot : ¬ Z.Adj (F₀ 2) x₂ := by rw [← hF₁0, ← hF₁2, F₁.map_adj_iff, sepP4_adj]; decide
  have hadj : Z.Adj (F₀ 2) x₂ := by rw [← hF₂1, ← hF₂2, F₂.map_adj_iff, sepP4_adj]; decide
  exact hnot hadj

/-! ### 2. Overtop Matching (`dfn:construct-matching` / `lemma:overtop-edges`, `k = 1`) -/

/-- Five-vertex ordered graph with edges `01, 12, 23, 14` (`overtop` counterexample). -/
def overtopFin5 : SimpleGraph (Fin 5) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(1, 4)
  symm := ⟨fun _ _ h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- Adjacency characterization of `overtopFin5`. -/
@[simp] theorem overtopFin5_adj (u v : Fin 5) :
    overtopFin5.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(1, 4) := by rfl

/-- Distinguished edge `e = 23` of `overtopFin5`. -/
def overtopE : overtopFin5.edgeSet := ⟨s(2, 3), by simp⟩
/-- Distinguished edge `e' = 14` of `overtopFin5`. -/
def overtopE' : overtopFin5.edgeSet := ⟨s(1, 4), by simp⟩
/-- Distinguished edge `f = 01` of `overtopFin5`. -/
def overtopF : overtopFin5.edgeSet := ⟨s(0, 1), by simp⟩

/-- Underlying unordered pair of `overtopE`. -/
@[simp] theorem overtopE_coe : overtopE.1 = s(2, 3) := by rfl
/-- Underlying unordered pair of `overtopE'`. -/
@[simp] theorem overtopE'_coe : overtopE'.1 = s(1, 4) := by rfl
/-- Underlying unordered pair of `overtopF`. -/
@[simp] theorem overtopF_coe : overtopF.1 = s(0, 1) := by rfl

/-- The edges `overtopE = 23` and `overtopE' = 14` form an overtop matching in `overtopFin5`. -/
theorem overtopFin5_isOvertopEdges : IsOvertopEdges overtopE overtopE' := by
  rw [isOvertopEdges_iff, overtopE_coe, overtopE'_coe, edgeMin_mk, edgeMin_mk,
    edgeMax_mk, edgeMax_mk]
  decide

/-- The edge `overtopF = 01` is a suitable third edge of `overtopFin5` (`f ∈ E(F₀) \ {e, e'}`). -/
theorem overtopFin5_suitable : overtopF ≠ overtopE ∧ overtopF ≠ overtopE' := by
  constructor <;> (intro h; have h1 := congrArg Subtype.val h; simp at h1)

/-- In `overtopFin5`, the `overtop` variant of `Z_F^k(e, e'; f)` (`dfn:construct-matching`) is
impossible for `k = 1`: `F₁` enforces `Z.Adj x₂ (F₀ 1)` while `F₂` enforces `¬ Z.Adj x₂ (F₀ 1)`. -/
theorem overtop_k_eq_one_impossible {V : Type*} [LinearOrder V] {Z : SimpleGraph V}
    (F₀ F₁ F₂ : OrderedIndCopy overtopFin5 Z) (x₂ y₂ : V)
    (hx₀ : x₂ < F₀ 0) (hy₀ : F₀ 4 < y₂)
    (hF₁e : Sym2.map F₁ overtopE.1 = Sym2.map F₀ overtopE'.1)
    (hF₁e' : Sym2.map F₁ overtopE'.1 = s(x₂, y₂))
    (hF₂e : Sym2.map F₂ overtopE.1 = Sym2.map F₀ overtopF.1)
    (hF₂e' : Sym2.map F₂ overtopE'.1 = s(x₂, y₂)) : False := by
  have hxy : x₂ < y₂ :=
    hx₀.trans ((F₀.strictMono (by decide : (0 : Fin 5) < 4)).trans hy₀)
  simp only [overtopE_coe, overtopE'_coe, overtopF_coe] at hF₁e hF₁e' hF₂e hF₂e'
  obtain ⟨hF₁2, _⟩ := map_pair_eq_map_pair_endpoints F₀ F₁
    (by decide : (2 : Fin 5) < 3) (by decide : (1 : Fin 5) < 4) hF₁e
  obtain ⟨hF₁1, _⟩ := map_pair_eq_sym2_endpoints F₁ (by decide : (1 : Fin 5) < 4) hxy hF₁e'
  obtain ⟨_, hF₂3⟩ := map_pair_eq_map_pair_endpoints F₀ F₂
    (by decide : (2 : Fin 5) < 3) (by decide : (0 : Fin 5) < 1) hF₂e
  obtain ⟨hF₂1, _⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (1 : Fin 5) < 4) hxy hF₂e'
  have hadj : Z.Adj x₂ (F₀ 1) := by rw [← hF₁1, ← hF₁2, F₁.map_adj_iff, overtopFin5_adj]; decide
  have hnot : ¬ Z.Adj x₂ (F₀ 1) := by rw [← hF₂1, ← hF₂3, F₂.map_adj_iff, overtopFin5_adj]; decide
  exact hnot hadj

/-! ### 3. Crossing Matching (`dfn:construct-crossing` / `lemma:crossing-edges`, `k = 1`) -/

/-- Five-vertex ordered graph with edges `02, 13, 34` (`crossing` counterexample). -/
def crossingFin5 : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(3, 4)
  symm := ⟨fun _ _ h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- Adjacency characterization of `crossingFin5`. -/
@[simp] theorem crossingFin5_adj (u v : Fin 5) :
    crossingFin5.Adj u v ↔
      s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(3, 4) := by rfl

/-- Distinguished edge `e = 02` of `crossingFin5`. -/
def crossingE : crossingFin5.edgeSet := ⟨s(0, 2), by simp⟩
/-- Distinguished edge `e' = 13` of `crossingFin5`. -/
def crossingE' : crossingFin5.edgeSet := ⟨s(1, 3), by simp⟩
/-- Distinguished edge `f = 34` of `crossingFin5`. -/
def crossingF : crossingFin5.edgeSet := ⟨s(3, 4), by simp⟩

/-- Underlying unordered pair of `crossingE`. -/
@[simp] theorem crossingE_coe : crossingE.1 = s(0, 2) := by rfl
/-- Underlying unordered pair of `crossingE'`. -/
@[simp] theorem crossingE'_coe : crossingE'.1 = s(1, 3) := by rfl
/-- Underlying unordered pair of `crossingF`. -/
@[simp] theorem crossingF_coe : crossingF.1 = s(3, 4) := by rfl

/-- The edges `crossingE = 02` and `crossingE' = 13` form a crossing matching in `crossingFin5`. -/
theorem crossingFin5_isCrossingEdges : IsCrossingEdges crossingE crossingE' := by
  rw [isCrossingEdges_iff, crossingE_coe, crossingE'_coe, edgeMin_mk, edgeMin_mk,
    edgeMax_mk, edgeMax_mk]
  decide

/-- The edge `crossingF = 34` is a suitable third edge of `crossingFin5` (`f ∈ E(F₀) \ {e, e'}`).
-/
theorem crossingFin5_suitable : crossingF ≠ crossingE ∧ crossingF ≠ crossingE' := by
  constructor <;> (intro h; have h1 := congrArg Subtype.val h; simp at h1)

/-- In `crossingFin5`, the construction `Z_F^k(e, e'; f)` from `dfn:construct-crossing` is
impossible for `k = 1`: `F₂` enforces `x₃ = F₂ 0 < F₂ 1 = x₂`, contradicting `x₂ < F₀ 3 < x₃`. -/
theorem crossing_k_eq_one_impossible {V : Type*} [LinearOrder V] {Z : SimpleGraph V}
    (F₀ F₂ : OrderedIndCopy crossingFin5 Z) (x₂ y₂ x₃ y₃ : V)
    (_hx₂_lo : F₀ 1 < x₂) (hx₂_hi : x₂ < F₀ 3)
    (hx₃_lo : F₀ 3 < x₃) (_hx₃_hi : x₃ < F₀ 4)
    (hxy₂ : x₂ < y₂) (hxy₃ : x₃ < y₃)
    (hF₂e : Sym2.map F₂ crossingE.1 = s(x₃, y₃))
    (hF₂e' : Sym2.map F₂ crossingE'.1 = s(x₂, y₂)) : False := by
  simp only [crossingE_coe, crossingE'_coe] at hF₂e hF₂e'
  obtain ⟨hF₂0, _⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (0 : Fin 5) < 2) hxy₃ hF₂e
  obtain ⟨hF₂1, _⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (1 : Fin 5) < 3) hxy₂ hF₂e'
  have hlt₁ : x₃ < x₂ := by rw [← hF₂0, ← hF₂1]; exact F₂.strictMono (by decide : (0 : Fin 5) < 1)
  exact lt_asymm hlt₁ (hx₂_hi.trans hx₃_lo)

/-! ### 4. Monotone 2-Path `ptwo` (`dfn:construct-ptwo` / `lemma:ptwo`, `k = 1, 2, 3`) -/

/-- Distinguished edge `e = 01` of `K₃ := ⊤ : SimpleGraph (Fin 3)`. -/
def k3E : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by simp⟩
/-- Distinguished edge `e' = 12` of `K₃ := ⊤ : SimpleGraph (Fin 3)`. -/
def k3E' : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by simp⟩
/-- Distinguished edge `f = 02` of `K₃ := ⊤ : SimpleGraph (Fin 3)`. -/
def k3F : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by simp⟩

/-- Underlying unordered pair of `k3E`. -/
@[simp] theorem k3E_coe : k3E.1 = s(0, 1) := by rfl
/-- Underlying unordered pair of `k3E'`. -/
@[simp] theorem k3E'_coe : k3E'.1 = s(1, 2) := by rfl
/-- Underlying unordered pair of `k3F`. -/
@[simp] theorem k3F_coe : k3F.1 = s(0, 2) := by rfl

/-- The edges `k3E = 01` and `k3E' = 12` form a monotone 2-path in `K₃`. -/
theorem k3_isPTwoEdges : IsPTwoEdges k3E k3E' := by
  rw [isPTwoEdges_iff, k3E_coe, k3E'_coe, edgeMax_mk, edgeMin_mk]; decide

/-- The edge `k3F = 02` is a suitable third edge of `K₃` (`f ∈ E(F₀) \ {e, e'}`). -/
theorem k3_suitable : k3F ≠ k3E ∧ k3F ≠ k3E' := by
  constructor <;> (intro h; have h1 := congrArg Subtype.val h; simp at h1)

/-- On `K₃`, the larger endpoint of `k3F = 02` is `2`. -/
theorem k3F_edgeMax : edgeMax k3F.1 = (2 : Fin 3) := by rw [k3F_coe, edgeMax_mk]; decide

/-- For `K₃` and `k = 1`, `e_{k+2} = e₃` in `dfn:construct-ptwo` joins `max f = F₀ 2` to
`x_{k+1} = x₂ = F₀ 2`, producing a self-loop outside `Z.edgeSet`. -/
theorem ptwo_k_eq_one_self_loop {V : Type*} [LinearOrder V] (Z : SimpleGraph V)
    (F₀ : OrderedIndCopy (⊤ : SimpleGraph (Fin 3)) Z) :
    s(F₀ (edgeMax k3F.1), F₀ 2) ∉ Z.edgeSet := by
  rw [k3F_edgeMax, SimpleGraph.mem_edgeSet]
  exact Z.loopless.irrefl (F₀ 2)

/-- For `K₃` and `k = 2`, copies `F₂` and `F₃` in `dfn:construct-ptwo` satisfy `F₂ = F₃`, so the
system cannot consist of `5` distinct copies `{F₀, ..., F₄}`. -/
theorem ptwo_k_eq_two_k3_collapse {V : Type*} [LinearOrder V] {Z : SimpleGraph V}
    (F₀ F₂ F₃ : OrderedIndCopy (⊤ : SimpleGraph (Fin 3)) Z) (x₃ x₄ : V)
    (hx₀ : F₀ 2 < x₃) (hx₃₄ : x₃ < x₄)
    (hF₂e : Sym2.map F₂ k3E.1 = s(F₀ 2, x₃))
    (hF₂e' : Sym2.map F₂ k3E'.1 = s(x₃, x₄))
    (hF₃e : Sym2.map F₃ k3E.1 = s(F₀ 2, x₃))
    (hF₃e' : Sym2.map F₃ k3E'.1 = s(x₃, x₄)) : F₂ = F₃ := by
  simp only [k3E_coe, k3E'_coe] at hF₂e hF₂e' hF₃e hF₃e'
  obtain ⟨h20, h21⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (0 : Fin 3) < 1) hx₀ hF₂e
  obtain ⟨_, h22⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (1 : Fin 3) < 2) hx₃₄ hF₂e'
  obtain ⟨h30, h31⟩ := map_pair_eq_sym2_endpoints F₃ (by decide : (0 : Fin 3) < 1) hx₀ hF₃e
  obtain ⟨_, h32⟩ := map_pair_eq_sym2_endpoints F₃ (by decide : (1 : Fin 3) < 2) hx₃₄ hF₃e'
  ext v; fin_cases v
  · exact h20.trans h30.symm
  · exact h21.trans h31.symm
  · exact h22.trans h32.symm

/-- Any two ordered induced copies sharing three distinct vertices `a < b < c` fail
`HasCleanIntersection`. -/
theorem ptwo_k_eq_two_not_clean {W V : Type*} [LinearOrder W] [LinearOrder V]
    {F : SimpleGraph W} {Z : SimpleGraph V}
    (F₂ F₃ : OrderedIndCopy F Z) {a b c : V}
    (hab : a < b) (hbc : b < c)
    (hsub : ({a, b, c} : Set V) ⊆ Set.range F₂ ∩ Set.range F₃) :
    ¬ HasCleanIntersection Z (Set.range F₂) (Set.range F₃) := by
  intro hclean
  have hfin : (Set.range F₂ ∩ Set.range F₃).Finite := by
    rcases hclean with hs | ⟨u, v, _, heq⟩
    · exact hs.finite
    · rw [heq]; exact (Set.finite_singleton v).insert u
  have hle : ({a, b, c} : Set V).ncard ≤ (Set.range F₂ ∩ Set.range F₃).ncard :=
    Set.ncard_le_ncard hsub hfin
  have hle2 : (Set.range F₂ ∩ Set.range F₃).ncard ≤ 2 := hclean.ncard_le_two
  have hac : a < c := hab.trans hbc
  have hcard : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab.ne, hac.ne]),
      Set.ncard_insert_of_notMem (by simp [hbc.ne]), Set.ncard_singleton]
  omega

/-- Four-vertex ordered graph with edges `03, 12, 23` (`ptwo` counterexample for `k = 2, 3`). -/
def ptwoP4 : SimpleGraph (Fin 4) where
  Adj u v := s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)
  symm := ⟨fun _ _ h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- Adjacency characterization of `ptwoP4`. -/
@[simp] theorem ptwoP4_adj (u v : Fin 4) :
    ptwoP4.Adj u v ↔ s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) := by rfl

/-- Distinguished edge `e = 12` of `ptwoP4`. -/
def ptwoE : ptwoP4.edgeSet := ⟨s(1, 2), by simp⟩
/-- Distinguished edge `e' = 23` of `ptwoP4`. -/
def ptwoE' : ptwoP4.edgeSet := ⟨s(2, 3), by simp⟩
/-- Distinguished edge `f = 03` of `ptwoP4`. -/
def ptwoF : ptwoP4.edgeSet := ⟨s(0, 3), by simp⟩

/-- Underlying unordered pair of `ptwoE`. -/
@[simp] theorem ptwoE_coe : ptwoE.1 = s(1, 2) := by rfl
/-- Underlying unordered pair of `ptwoE'`. -/
@[simp] theorem ptwoE'_coe : ptwoE'.1 = s(2, 3) := by rfl
/-- Underlying unordered pair of `ptwoF`. -/
@[simp] theorem ptwoF_coe : ptwoF.1 = s(0, 3) := by rfl

/-- The edges `ptwoE = 12` and `ptwoE' = 23` form a monotone 2-path in `ptwoP4`. -/
theorem ptwoP4_isPTwoEdges : IsPTwoEdges ptwoE ptwoE' := by
  rw [isPTwoEdges_iff, ptwoE_coe, ptwoE'_coe, edgeMax_mk, edgeMin_mk]; decide

/-- The edge `ptwoF = 03` is a suitable third edge of `ptwoP4` (`f ∈ E(F₀) \ {e, e'}`). -/
theorem ptwoP4_suitable : ptwoF ≠ ptwoE ∧ ptwoF ≠ ptwoE' := by
  constructor <;> (intro h; have h1 := congrArg Subtype.val h; simp at h1)

/-- On `ptwoP4`, the larger endpoint of `ptwoF = 03` is `3`. -/
theorem ptwoP4_edgeMax : edgeMax ptwoF.1 = (3 : Fin 4) := by rw [ptwoF_coe, edgeMax_mk]; decide

/-- On `ptwoP4` at `k = 2`, copies `F₂` and `F₃` in `dfn:construct-ptwo` share `{F₀ 3, x₃, x₄}`
and therefore violate `HasCleanIntersection`. -/
theorem ptwo_k_eq_two_ptwoP4_not_clean {V : Type*} [LinearOrder V] {Z : SimpleGraph V}
    (F₀ F₂ F₃ : OrderedIndCopy ptwoP4 Z) (x₃ x₄ : V)
    (hx₀ : F₀ 3 < x₃) (hx₃₄ : x₃ < x₄)
    (hF₂e : Sym2.map F₂ ptwoE.1 = s(F₀ 3, x₃))
    (hF₂e' : Sym2.map F₂ ptwoE'.1 = s(x₃, x₄))
    (hF₃e : Sym2.map F₃ ptwoE.1 = s(F₀ 3, x₃))
    (hF₃e' : Sym2.map F₃ ptwoE'.1 = s(x₃, x₄)) :
    ¬ HasCleanIntersection Z (Set.range F₂) (Set.range F₃) := by
  simp only [ptwoE_coe, ptwoE'_coe] at hF₂e hF₂e' hF₃e hF₃e'
  obtain ⟨h21, h22⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (1 : Fin 4) < 2) hx₀ hF₂e
  obtain ⟨_, h23⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (2 : Fin 4) < 3) hx₃₄ hF₂e'
  obtain ⟨h31, h32⟩ := map_pair_eq_sym2_endpoints F₃ (by decide : (1 : Fin 4) < 2) hx₀ hF₃e
  obtain ⟨_, h33⟩ := map_pair_eq_sym2_endpoints F₃ (by decide : (2 : Fin 4) < 3) hx₃₄ hF₃e'
  refine ptwo_k_eq_two_not_clean F₂ F₃ hx₀ hx₃₄ ?_
  rintro v (rfl | rfl | rfl)
  · exact ⟨⟨1, h21⟩, ⟨1, h31⟩⟩
  · exact ⟨⟨2, h22⟩, ⟨2, h32⟩⟩
  · exact ⟨⟨3, h23⟩, ⟨3, h33⟩⟩

/-- In `ptwoP4`, the construction `Y_F^k(e, e'; f)` from `dfn:construct-ptwo` is impossible for
`k = 3`: `F₄` enforces `Z.Adj (F₀ 3) x₄` (via `e₅ = (max f) x₄`) while `F₂` enforces
`¬ Z.Adj (F₀ 3) x₄` (since `¬ ptwoP4.Adj 1 3`). -/
theorem ptwo_k_eq_three_impossible {V : Type*} [LinearOrder V] {Z : SimpleGraph V}
    (F₀ F₂ F₄ : OrderedIndCopy ptwoP4 Z) (x₃ x₄ x₅ : V)
    (hx₀ : F₀ 3 < x₃) (hx₃₄ : x₃ < x₄) (_hx₄₅ : x₄ < x₅)
    (hF₂e : Sym2.map F₂ ptwoE.1 = s(F₀ 3, x₃))
    (hF₂e' : Sym2.map F₂ ptwoE'.1 = s(x₃, x₄))
    (hF₄e : Sym2.map F₄ ptwoE.1 = s(F₀ 3, x₄)) : False := by
  have h04 : F₀ 3 < x₄ := hx₀.trans hx₃₄
  simp only [ptwoE_coe, ptwoE'_coe] at hF₂e hF₂e' hF₄e
  obtain ⟨hF₂1, _⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (1 : Fin 4) < 2) hx₀ hF₂e
  obtain ⟨_, hF₂3⟩ := map_pair_eq_sym2_endpoints F₂ (by decide : (2 : Fin 4) < 3) hx₃₄ hF₂e'
  obtain ⟨hF₄1, hF₄2⟩ := map_pair_eq_sym2_endpoints F₄ (by decide : (1 : Fin 4) < 2) h04 hF₄e
  have hnot : ¬ Z.Adj (F₀ 3) x₄ := by rw [← hF₂1, ← hF₂3, F₂.map_adj_iff, ptwoP4_adj]; decide
  have hadj : Z.Adj (F₀ 3) x₄ := by rw [← hF₄1, ← hF₄2, F₄.map_adj_iff, ptwoP4_adj]; decide
  exact hnot hadj

/-! ### 5. Alternating Two-Cherry (`dfn:two-mono-cherries` / `lemma:two-mono-cherries`, `k = 1`) -/

/-- Four-cycle `C₄` on `Fin 4` with edges `01, 02, 13, 23`. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3)
  symm := ⟨fun _ _ h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- Adjacency characterization of `c4Graph`. -/
@[simp] theorem c4Graph_adj (u v : Fin 4) :
    c4Graph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 3) := by rfl

/-- Left-cherry first edge `e₀ = 01` of `c4Graph`. -/
def c4E₀ : c4Graph.edgeSet := ⟨s(0, 1), by simp⟩
/-- Left-cherry second edge `e₁ = 02` of `c4Graph`. -/
def c4E₁ : c4Graph.edgeSet := ⟨s(0, 2), by simp⟩
/-- Right-cherry first edge `e₀' = 23` of `c4Graph`. -/
def c4E₀' : c4Graph.edgeSet := ⟨s(2, 3), by simp⟩
/-- Right-cherry second edge `e₁' = 13` of `c4Graph`. -/
def c4E₁' : c4Graph.edgeSet := ⟨s(1, 3), by simp⟩
/-- Suitable target edge `f = 13` of `c4Graph`. -/
def c4F : c4Graph.edgeSet := ⟨s(1, 3), by simp⟩

/-- Underlying unordered pair of `c4E₀`. -/
@[simp] theorem c4E₀_coe : c4E₀.1 = s(0, 1) := by rfl
/-- Underlying unordered pair of `c4E₁`. -/
@[simp] theorem c4E₁_coe : c4E₁.1 = s(0, 2) := by rfl
/-- Underlying unordered pair of `c4E₀'`. -/
@[simp] theorem c4E₀'_coe : c4E₀'.1 = s(2, 3) := by rfl
/-- Underlying unordered pair of `c4E₁'`. -/
@[simp] theorem c4E₁'_coe : c4E₁'.1 = s(1, 3) := by rfl
/-- Underlying unordered pair of `c4F`. -/
@[simp] theorem c4F_coe : c4F.1 = s(1, 3) := by rfl

/-- The edges `c4E₀ = 01` and `c4E₁ = 02` form a left cherry in `c4Graph`. -/
theorem c4_isLCherryEdges : IsLCherryEdges c4E₀ c4E₁ := by
  rw [isLCherryEdges_iff, c4E₀_coe, c4E₁_coe, edgeMin_mk, edgeMin_mk, edgeMax_mk, edgeMax_mk]
  decide

/-- The edges `c4E₀' = 23` and `c4E₁' = 13` form a right cherry in `c4Graph`. -/
theorem c4_isRCherryEdges : IsRCherryEdges c4E₀' c4E₁' := by
  rw [isRCherryEdges_iff, c4E₀'_coe, c4E₁'_coe, edgeMax_mk, edgeMax_mk, edgeMin_mk, edgeMin_mk]
  decide

/-- The edge `c4F = 13` satisfies the suitability conditions of `dfn:two-mono-cherries`:
`f ∈ E(F₀) \ {e₀, e₁, x₁ x₂}` and `min f ≠ x₀`. -/
theorem c4_suitable :
    c4F ≠ c4E₀ ∧ c4F ≠ c4E₁ ∧
    c4F.1 ≠ s(edgeMax c4E₀.1, edgeMax c4E₁.1) ∧
    edgeMin c4F.1 ≠ edgeMin c4E₀.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have h1 := congrArg Subtype.val h; simp at h1
  · intro h; have h1 := congrArg Subtype.val h; simp at h1
  · rw [c4F_coe, c4E₀_coe, c4E₁_coe, edgeMax_mk, edgeMax_mk]; decide
  · rw [c4F_coe, c4E₀_coe, edgeMin_mk, edgeMin_mk]; decide

/-- In `c4Graph`, the alternating construction `Z_F^k(e₀, e₁, e₀', e₁'; f)` from
`dfn:two-mono-cherries` is impossible for `k = 1`: `y₁ ∈ {1, 2} \ f` forces `y₁ = 2`, so the edge
`ẽ₂ = (min f) y₁ = s(F₀ 1, F₀ 2)` of `F₁` (playing either `e₀'` per `dfn:two-mono-cherries` or
`e₁'`) forces `Z.Adj (F₀ 1) (F₀ 2)`, contradicting `¬ c4Graph.Adj 1 2`. -/
theorem two_mono_cherries_k_eq_one_impossible {V : Type*} [LinearOrder V] {Z : SimpleGraph V}
    (F₀ F₁ : OrderedIndCopy c4Graph Z) (y₁ : Fin 4)
    (hy₁_mem : y₁ ∈ ({1, 2} : Set (Fin 4))) (hy₁_not : y₁ ∉ c4F.1)
    (hF₁e : Sym2.map F₁ c4E₀'.1 = s(F₀ (edgeMin c4F.1), F₀ y₁) ∨
      Sym2.map F₁ c4E₁'.1 = s(F₀ (edgeMin c4F.1), F₀ y₁)) : False := by
  rw [c4F_coe, Sym2.mem_iff] at hy₁_not
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy₁_mem
  have hy₁ : y₁ = 2 := by
    rcases hy₁_mem with rfl | rfl
    · exact absurd (Or.inl rfl) hy₁_not
    · rfl
  have hmin : edgeMin c4F.1 = 1 := by rw [c4F_coe, edgeMin_mk]; decide
  rw [hy₁, hmin] at hF₁e
  have hed : s(F₀ 1, F₀ 2) ∈ Z.edgeSet := by
    rcases hF₁e with h | h
    · rw [← h]; exact F₁.toGraphEmbedding.map_mem_edgeSet_iff.mpr c4E₀'.2
    · rw [← h]; exact F₁.toGraphEmbedding.map_mem_edgeSet_iff.mpr c4E₁'.2
  rw [SimpleGraph.mem_edgeSet, F₀.map_adj_iff, c4Graph_adj] at hed
  revert hed; decide

end Papers.arxiv_2606_16955
