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
public import Mathlib.Order.Sum.Order
import Mathlib.Basic.Finite.Sum

/-!
# Color-Forcing System for Simultaneous Monochromatic Cherries (`two-mono-cherries`)

Explicit constructive forcing `F`-system and conformity proof when `F` simultaneously contains
a monochromatic left cherry `e₀, e₁` and a monochromatic right cherry `e₀', e₁'`, from
Section 3.3 (`dfn:two-mono-cherries`, `lemma:two-mono-cherries`) of `arXiv:2606.16955`:

* `TwoCherryBranchIdx`, `TwoCherryBase`, `twoMonoCherriesBranchCopy`,
  `twoMonoCherriesBranchGraph`, `twoMonoCherriesBranchCopies`, `twoMonoCherriesBranch_isSCycle`:
  alternating `S`-cycle branch gadget `Z_F^k(e₀, e₁, e₀', e₁'; f)` of length `2 * k + 1`
  (`2 ≤ k`).
* `twoMonoCherriesSystemGraph`, `twoMonoCherriesSystemCopies`,
  `extInl_mem_twoMonoCherriesSystemCopies`, `twoMonoCherriesSystem_isIndCopyIn`,
  `twoMonoCherriesSystem_forcing`, `twoMonoCherriesSystem_isConform`: free amalgamation
  `B_F^k(F₀, e₀, e₁, e₀', e₁')` over `extInl`, forcing monochromaticity under homogeneity plus
  non-strict min- and max-coloring on the base copy, and `n`-conformity
  (`lemma:two-mono-cherries`).
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Three-Point Order Map and Cyclic Index Helpers -/

section Helpers

private noncomputable def mapThree {W A : Type*} (u₁ u₂ _u₃ : W) (v₁ v₂ v₃ : A) (w : W) : A := by
  classical
  exact if w = u₁ then v₁ else if w = u₂ then v₂ else v₃

private lemma mapThree_eval {W A : Type*} [Preorder W] {u₁ u₂ u₃ : W}
    (h12 : u₁ < u₂) (h23 : u₂ < u₃) (v₁ v₂ v₃ : A) :
    mapThree u₁ u₂ u₃ v₁ v₂ v₃ u₁ = v₁ ∧ mapThree u₁ u₂ u₃ v₁ v₂ v₃ u₂ = v₂ ∧
    mapThree u₁ u₂ u₃ v₁ v₂ v₃ u₃ = v₃ := by
  have h13 := h12.trans h23
  refine ⟨?_, ?_, ?_⟩ <;> simp [mapThree, h12.ne', h13.ne', h23.ne']

private lemma mapThree_strictMono {W A : Type*} [LinearOrder W] [LinearOrder A]
    {u₁ u₂ u₃ : W} (h12 : u₁ < u₂) (h23 : u₂ < u₃) {v₁ v₂ v₃ : A} (hv12 : v₁ < v₂)
    (hv23 : v₂ < v₃) : ∀ a ∈ ({u₁, u₂, u₃} : Finset W), ∀ b ∈ ({u₁, u₂, u₃} : Finset W),
      a < b → mapThree u₁ u₂ u₃ v₁ v₂ v₃ a < mapThree u₁ u₂ u₃ v₁ v₂ v₃ b := by
  obtain ⟨e1, e2, e3⟩ := mapThree_eval h12 h23 v₁ v₂ v₃
  have h13 := h12.trans h23; have hv13 := hv12.trans hv23
  intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact (lt_irrefl _ hab).elim
    | exact (lt_asymm hab (by first | exact h12 | exact h23 | exact h13)).elim
    | (rw [e1, e2]; exact hv12) | (rw [e1, e3]; exact hv13) | (rw [e2, e3]; exact hv23)

private lemma mapThree_image {W A : Type*} [LinearOrder W] {u₁ u₂ u₃ : W}
    (h12 : u₁ < u₂) (h23 : u₂ < u₃) (v₁ v₂ v₃ : A) :
    mapThree u₁ u₂ u₃ v₁ v₂ v₃ '' (({u₁, u₂, u₃} : Finset W) : Set W) = {v₁, v₂, v₃} := by
  obtain ⟨e1, e2, e3⟩ := mapThree_eval h12 h23 v₁ v₂ v₃
  ext z; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> tauto, by rintro (rfl | rfl | rfl); exacts
    [⟨u₁, Or.inl rfl, e1⟩, ⟨u₂, Or.inr (Or.inl rfl), e2⟩, ⟨u₃, Or.inr (Or.inr rfl), e3⟩]⟩

private lemma two_cyclicSucc_zero {l : ℕ} {i : Fin l} (hl : 2 ≤ l) (hi : i.1 = 0) :
    cyclicSucc i = ⟨1, hl⟩ :=
  Fin.ext (by change (i.1 + 1) % l = 1; rw [hi]; exact Nat.mod_eq_of_lt hl)
private lemma two_cyclicSucc_eq_succ {l : ℕ} {i : Fin l} (hi : i.1 + 1 < l) :
    cyclicSucc i = ⟨i.1 + 1, hi⟩ :=
  Fin.ext (by change (i.1 + 1) % l = i.1 + 1; exact Nat.mod_eq_of_lt hi)
private lemma two_cyclicSucc_last {l : ℕ} {i : Fin l} (hl : 1 ≤ l) (hi : i.1 = l - 1) :
    cyclicSucc i = ⟨0, hl⟩ :=
  Fin.ext (by change (i.1 + 1) % l = 0; rw [hi, show l - 1 + 1 = l by omega, Nat.mod_self])

end Helpers

/-! ### 2. Branch Index, Base Order, and Alternating Skeleton (`dfn:two-mono-cherries`) -/

section TwoMonoCherriesDef

/-- Branch index of the two-monochromatic-cherries construction: ordered edges `f` of `F` not in
`{e₀, e₁, x₁ x₂}` and satisfying `min f ≠ x₀`. -/
abbrev TwoCherryBranchIdx {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₀ e₁ : F.edgeSet) : Type _ :=
  { f : OrderedEdge F //
    f.toEdgeSet ≠ e₀ ∧ f.toEdgeSet ≠ e₁ ∧
    f.toEdgeSet.1 ≠ s(edgeMax e₀.1, edgeMax e₁.1) ∧ edgeMin f.toEdgeSet.1 ≠ edgeMin e₀.1 }

/-- Base vertex order for a single branch `Z_F^k(e₀, e₁, e₀', e₁'; f)` (`dfn:two-mono-cherries`),
extending `W` with `k - 1` strictly smaller even vertices `y_{2k-2} < ... < y₂` and `k - 1`
strictly larger odd vertices `y₃ < ... < y_{2k-1}`. -/
abbrev TwoCherryBase (W : Type*) (k : ℕ) : Type _ := (Fin (k - 1))ᵒᵈ ⊕ₗ (W ⊕ₗ Fin (k - 1))

private noncomputable def twoCherryY₁ {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e₀ e₁ : F.edgeSet) (f : OrderedEdge F) : W := by
  classical
  exact if edgeMax e₁.1 ∈ f.toEdgeSet.1 then edgeMax e₀.1 else edgeMax e₁.1

private noncomputable def twoCherryStart {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e₀ e₁ : F.edgeSet) (f : OrderedEdge F) : F.edgeSet := by
  classical
  exact if edgeMax e₁.1 ∈ f.toEdgeSet.1 then e₀ else e₁

private def twoL {W : Type*} {k : ℕ} (t : Fin (k - 1)) : TwoCherryBase W k :=
  toLex (Sum.inl (OrderDual.toDual t))
private def twoM {W : Type*} [LinearOrder W] {k : ℕ} : W ↪o TwoCherryBase W k :=
  OrderEmbedding.ofStrictMono (fun w => toLex (Sum.inr (toLex (Sum.inl w))))
    fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr h)
private def twoR {W : Type*} {k : ℕ} (t : Fin (k - 1)) : TwoCherryBase W k :=
  toLex (Sum.inr (toLex (Sum.inr t)))
private def twoTag {W : Type*} {k : ℕ} (z : TwoCherryBase W k) : ℕ :=
  match ofLex z with
  | Sum.inl t => 2 * (OrderDual.ofDual t).1 + 2
  | Sum.inr p => match ofLex p with | Sum.inl _ => 0 | Sum.inr t => 2 * t.1 + 3

private noncomputable def twoPt {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e₀ e₁ : F.edgeSet) (k : ℕ) (br : TwoCherryBranchIdx F e₀ e₁) (m : ℕ) :
    TwoCherryBase W k :=
  if m = 0 then twoM (edgeMin e₀.1)
  else if m = 1 then twoM (twoCherryY₁ e₀ e₁ br.1)
  else if m % 2 = 0 then
    if h : m / 2 - 1 < k - 1 then twoL ⟨m / 2 - 1, h⟩ else twoM (edgeMin e₀.1)
  else if h : (m - 1) / 2 - 1 < k - 1 then twoR ⟨(m - 1) / 2 - 1, h⟩ else twoM (edgeMin e₀.1)

private noncomputable def twoX {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e₀ e₁ : F.edgeSet) (k : ℕ) (br : TwoCherryBranchIdx F e₀ e₁)
    (j : Fin (2 * k + 1)) : TwoCherryBase W k :=
  if j.1 = 0 ∨ j.1 = 2 * k then twoM (edgeMin br.1.toEdgeSet.1)
  else if j.1 % 2 = 0 then twoPt e₀ e₁ k br j.1 else twoPt e₀ e₁ k br (j.1 - 1)

private noncomputable def twoY {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e₀ e₁ : F.edgeSet) (k : ℕ) (br : TwoCherryBranchIdx F e₀ e₁)
    (j : Fin (2 * k + 1)) : TwoCherryBase W k :=
  if j.1 = 0 then twoM (edgeMax br.1.toEdgeSet.1)
  else if j.1 = 2 * k then twoPt e₀ e₁ k br (2 * k - 1)
  else if j.1 % 2 = 0 then twoPt e₀ e₁ k br (j.1 - 1) else twoPt e₀ e₁ k br j.1

section InternalLemmas
variable {W : Type*} [LinearOrder W] {F : SimpleGraph W}
  {e₀ e₁ : F.edgeSet} {k : ℕ} {br : TwoCherryBranchIdx F e₀ e₁}

private lemma twoCherryY₁_notMem (hlch : IsLCherryEdges e₀ e₁)
    (br' : TwoCherryBranchIdx F e₀ e₁) :
    twoCherryY₁ e₀ e₁ br'.1 ∉ br'.1.toEdgeSet.1 := by
  have h12 : edgeMax e₀.1 < edgeMax e₁.1 := (isLCherryEdges_iff.mp hlch).2
  dsimp only [twoCherryY₁]; split_ifs with hmem
  · intro hmem0; apply br'.2.2.2.1
    induction heq : br'.1.toEdgeSet.1 using Sym2.ind with
    | _ a b =>
      rw [heq, Sym2.mem_iff] at hmem hmem0
      rcases hmem0 with rfl | rfl <;> rcases hmem with h1 | h1
      exacts [absurd h1.symm h12.ne, by rw [← h1],
        by rw [← h1, Sym2.eq_swap], absurd h1.symm h12.ne]
  · exact hmem

private lemma twoCherryY₁_gt_min (hlch : IsLCherryEdges e₀ e₁) (f : OrderedEdge F) :
    edgeMin e₀.1 < twoCherryY₁ e₀ e₁ f := by
  have h12 := (isLCherryEdges_iff.mp hlch).2; dsimp only [twoCherryY₁]
  split_ifs; exacts [edgeMin_lt_edgeMax e₀, (edgeMin_lt_edgeMax e₀).trans h12]

private lemma twoCherryStart_spec (hlch : IsLCherryEdges e₀ e₁) (f : OrderedEdge F) :
    (twoCherryStart e₀ e₁ f = e₀ ∨ twoCherryStart e₀ e₁ f = e₁) ∧
    edgeMin (twoCherryStart e₀ e₁ f).1 = edgeMin e₀.1 ∧
    edgeMax (twoCherryStart e₀ e₁ f).1 = twoCherryY₁ e₀ e₁ f := by
  have hlch1 := (isLCherryEdges_iff.mp hlch).1; dsimp only [twoCherryStart, twoCherryY₁]
  split_ifs; exacts [⟨Or.inl rfl, rfl, rfl⟩, ⟨Or.inr rfl, hlch1.symm, rfl⟩]

private lemma twoTag_twoM (w : W) : twoTag (twoM w : TwoCherryBase W k) = 0 := rfl
private lemma twoPt_zero : twoPt e₀ e₁ k br 0 = twoM (edgeMin e₀.1) := by simp [twoPt]
private lemma twoPt_one : twoPt e₀ e₁ k br 1 = twoM (twoCherryY₁ e₀ e₁ br.1) := by simp [twoPt]
private lemma twoPt_even {m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ 2 * k - 2) (heven : m % 2 = 0) :
    twoPt e₀ e₁ k br m = twoL ⟨m / 2 - 1, by omega⟩ := by
  dsimp only [twoPt]; split_ifs <;> first | omega | rfl
private lemma twoPt_odd {m : ℕ} (hm3 : 3 ≤ m) (hmk : m ≤ 2 * k - 1) (hodd : m % 2 = 1) :
    twoPt e₀ e₁ k br m = twoR ⟨(m - 1) / 2 - 1, by omega⟩ := by
  dsimp only [twoPt]; split_ifs <;> first | omega | rfl

private lemma twoTag_twoPt {m : ℕ} (hmk : m ≤ 2 * k - 1) :
    twoTag (twoPt e₀ e₁ k br m) = if m ≤ 1 then 0 else m := by
  rcases eq_or_ne m 0 with rfl | hm0; · rw [twoPt_zero, twoTag_twoM]; rfl
  rcases eq_or_ne m 1 with rfl | hm1; · rw [twoPt_one, twoTag_twoM]; rfl
  rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
  · rw [twoPt_even (by omega) (by omega) heven, ite_eq_right_iff.mpr (by omega)]
    change 2 * (m / 2 - 1) + 2 = m; omega
  · rw [twoPt_odd (by omega) hmk hodd, ite_eq_right_iff.mpr (by omega)]
    change 2 * ((m - 1) / 2 - 1) + 3 = m; omega

private lemma twoPt_prev_lt_odd (hlch : IsLCherryEdges e₀ e₁) (_hk : 2 ≤ k)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ 2 * k - 1) (hodd : m % 2 = 1) :
    twoPt e₀ e₁ k br (m - 1) < twoPt e₀ e₁ k br m := by
  by_cases hm_eq : m = 1
  · subst hm_eq; rw [show 1 - 1 = 0 by rfl, twoPt_zero, twoPt_one]
    exact twoM.strictMono (twoCherryY₁_gt_min hlch br.1)
  · rw [twoPt_even (by omega) (by omega) (by omega), twoPt_odd (by omega) hmk hodd]
    exact Sum.Lex.inl_lt_inr _ _

private lemma twoPt_odd_order (hlch : IsLCherryEdges e₀ e₁) (hk : 2 ≤ k)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < 2 * k - 1) (hodd : m % 2 = 1) :
    twoPt e₀ e₁ k br (m + 1) < twoPt e₀ e₁ k br (m - 1) ∧
    twoPt e₀ e₁ k br (m - 1) < twoPt e₀ e₁ k br m := by
  refine ⟨?_, twoPt_prev_lt_odd hlch hk hm1 (by omega) hodd⟩
  rcases eq_or_ne m 1 with rfl | hm_ne
  · rw [show 1 + 1 = 2 by rfl, show 1 - 1 = 0 by rfl, twoPt_even (by omega) (by omega)
      (by decide), twoPt_zero]; exact Sum.Lex.inl_lt_inr _ _
  · rw [twoPt_even (by omega) (by omega) (by omega), twoPt_even (by omega) (by omega) (by omega)]
    exact Sum.Lex.inl_lt_inl_iff.mpr
      (OrderDual.toDual_lt_toDual.mpr (Fin.mk_lt_mk.mpr (by omega)))

private lemma twoPt_even_order (hk : 2 ≤ k)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_lt : m < 2 * k) (heven : m % 2 = 0) :
    twoPt e₀ e₁ k br m < twoPt e₀ e₁ k br (m - 1) ∧
    twoPt e₀ e₁ k br (m - 1) < twoPt e₀ e₁ k br (m + 1) := by
  rcases eq_or_ne m 2 with rfl | hm_ne
  · rw [show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl, twoPt_even (by omega) (by omega)
      (by decide), twoPt_one, twoPt_odd (by omega) (by omega) (by decide)]
    exact ⟨Sum.Lex.inl_lt_inr _ _, Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)⟩
  · rw [twoPt_even hm2 (by omega) heven, twoPt_odd (by omega) (by omega) (by omega),
      twoPt_odd (by omega) (by omega) (by omega)]
    exact ⟨Sum.Lex.inl_lt_inr _ _,
      Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by omega)))⟩

private lemma twoX_zero_or_last {j : Fin (2 * k + 1)} (hj : j.1 = 0 ∨ j.1 = 2 * k) :
    twoX e₀ e₁ k br j = twoM (edgeMin br.1.toEdgeSet.1) := by dsimp only [twoX]; split_ifs; rfl
private lemma twoX_even {j : Fin (2 * k + 1)} (hj0 : j.1 ≠ 0) (hjk : j.1 ≠ 2 * k)
    (heven : j.1 % 2 = 0) : twoX e₀ e₁ k br j = twoPt e₀ e₁ k br j.1 := by
  dsimp only [twoX]; split_ifs <;> first | rfl | omega
private lemma twoX_odd {j : Fin (2 * k + 1)} (hodd : j.1 % 2 = 1) :
    twoX e₀ e₁ k br j = twoPt e₀ e₁ k br (j.1 - 1) := by
  dsimp only [twoX]; split_ifs <;> first | rfl | omega
private lemma twoY_zero {j : Fin (2 * k + 1)} (hj0 : j.1 = 0) :
    twoY e₀ e₁ k br j = twoM (edgeMax br.1.toEdgeSet.1) := by simp [twoY, hj0]
private lemma twoY_last (hk : 2 ≤ k) {j : Fin (2 * k + 1)} (hjk : j.1 = 2 * k) :
    twoY e₀ e₁ k br j = twoPt e₀ e₁ k br (2 * k - 1) := by
  dsimp only [twoY]; split_ifs <;> first | rfl | omega
private lemma twoY_even {j : Fin (2 * k + 1)} (hj0 : j.1 ≠ 0) (hjk : j.1 ≠ 2 * k)
    (heven : j.1 % 2 = 0) : twoY e₀ e₁ k br j = twoPt e₀ e₁ k br (j.1 - 1) := by
  dsimp only [twoY]; split_ifs <;> first | rfl | omega
private lemma twoY_odd {j : Fin (2 * k + 1)} (hodd : j.1 % 2 = 1) :
    twoY e₀ e₁ k br j = twoPt e₀ e₁ k br j.1 := by
  dsimp only [twoY]; split_ifs <;> first | rfl | omega
private lemma twoX_one (hk : 2 ≤ k) : twoX e₀ e₁ k br ⟨1, by omega⟩ = twoM (edgeMin e₀.1) := by
  rw [twoX_odd (j := ⟨1, by omega⟩) rfl]; exact twoPt_zero
private lemma twoY_one (hk : 2 ≤ k) :
    twoY e₀ e₁ k br ⟨1, by omega⟩ = twoM (twoCherryY₁ e₀ e₁ br.1) := by
  rw [twoY_odd (j := ⟨1, by omega⟩) rfl]; exact twoPt_one

private lemma twoX_lt_twoY (hlch : IsLCherryEdges e₀ e₁) (hk : 2 ≤ k) (j : Fin (2 * k + 1)) :
    twoX e₀ e₁ k br j < twoY e₀ e₁ k br j := by
  have hj := j.isLt
  by_cases hj0 : j.1 = 0
  · rw [twoX_zero_or_last (Or.inl hj0), twoY_zero hj0]
    exact twoM.strictMono (edgeMin_lt_edgeMax br.1.toEdgeSet)
  · by_cases hjk : j.1 = 2 * k
    · rw [twoX_zero_or_last (Or.inr hjk), twoY_last hk hjk,
        twoPt_odd (by omega) le_rfl (by omega)]
      exact Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)
    · rcases Nat.mod_two_eq_zero_or_one j.1 with heven | hodd
      · rw [twoX_even hj0 hjk heven, twoY_even hj0 hjk heven]
        exact (twoPt_even_order hk (by omega) (by omega) heven).1
      · rw [twoX_odd hodd, twoY_odd hodd]
        exact twoPt_prev_lt_odd hlch hk (by omega) (by omega) hodd

private lemma twoTag_twoX (hk : 2 ≤ k) (j : Fin (2 * k + 1)) : twoTag (twoX e₀ e₁ k br j) =
    if j.1 ≤ 1 ∨ j.1 = 2 * k then 0 else if j.1 % 2 = 0 then j.1 else j.1 - 1 := by
  have hj := j.isLt; dsimp only [twoX]; split_ifs
  all_goals first | (rw [twoTag_twoM]; omega) | rw [twoTag_twoM] |
    (rw [twoTag_twoPt (by omega)]; split_ifs <;> omega)

private lemma twoTag_twoY (hk : 2 ≤ k) (j : Fin (2 * k + 1)) : twoTag (twoY e₀ e₁ k br j) =
    if j.1 ≤ 2 then 0 else if j.1 = 2 * k then 2 * k - 1
    else if j.1 % 2 = 0 then j.1 - 1 else j.1 := by
  have hj := j.isLt; dsimp only [twoY]; split_ifs
  all_goals first | (rw [twoTag_twoM]; omega) | rw [twoTag_twoM] |
    (rw [twoTag_twoPt (by omega)]; split_ifs <;> omega)

private lemma twoX_twoY_valid (hlch : IsLCherryEdges e₀ e₁) (hk : 2 ≤ k) :
    let x := twoX e₀ e₁ k br; let y := twoY e₀ e₁ k br
    (∀ i j : Fin (2 * k + 1), x i = x j → y i = y j → i = j) ∧
    (∀ i j : Fin (2 * k + 1), i ≠ j → (x i = x j ∨ x i = y j ∨ y i = x j ∨ y i = y j) →
      j = cyclicSucc i ∨ i = cyclicSucc j) ∧
    (∀ j : Fin (2 * k + 1), (x j ∈ Set.range (twoM : W ↪o TwoCherryBase W k) ∧
        y j ∈ Set.range (twoM : W ↪o TwoCherryBase W k)) ↔
      j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩) ∧
    (∀ a ∈ Set.range (twoM : W ↪o TwoCherryBase W k), (∃ j, a = x j ∨ a = y j) →
      a = x ⟨0, by omega⟩ ∨ a = y ⟨0, by omega⟩ ∨
      a = x ⟨1, by omega⟩ ∨ a = y ⟨1, by omega⟩) := by
  intro x y
  let u₁ := edgeMin br.1.toEdgeSet.1; let u₂ := edgeMax br.1.toEdgeSet.1
  let u₃ := edgeMin e₀.1; let u₄ := twoCherryY₁ e₀ e₁ br.1
  have hy₁_not : u₄ ∉ br.1.toEdgeSet.1 := twoCherryY₁_notMem hlch br
  have hu12 : u₁ < u₂ := edgeMin_lt_edgeMax br.1.toEdgeSet; have hu13 : u₁ ≠ u₃ := br.2.2.2.2
  have hu14 : u₁ ≠ u₄ := fun h => hy₁_not (h ▸ edgeMin_mem br.1.toEdgeSet.1)
  have hu24 : u₂ ≠ u₄ := fun h => hy₁_not (h ▸ edgeMax_mem br.1.toEdgeSet.1)
  have hu34 : u₃ < u₄ := twoCherryY₁_gt_min hlch br.1
  have hx0_mem : ∀ {r : Fin (2 * k + 1)}, twoTag (x r) = 0 → r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 * k := by
    intro r hr; rw [twoTag_twoX hk r] at hr; have := r.isLt; split_ifs at hr <;> omega
  have hy0_mem : ∀ {r : Fin (2 * k + 1)}, twoTag (y r) = 0 → r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 := by
    intro r hr; rw [twoTag_twoY hk r] at hr; have := r.isLt; split_ifs at hr <;> omega
  have htag0 : ∀ {z : TwoCherryBase W k} {r : Fin (2 * k + 1)},
      (z = twoX e₀ e₁ k br r ∨ z = twoY e₀ e₁ k br r) → twoTag z = 0 →
      (z = twoM u₁ ∧ (r.1 = 0 ∨ r.1 = 2 * k)) ∨ (z = twoM u₂ ∧ r.1 = 0) ∨
      (z = twoM u₃ ∧ r.1 = 1) ∨ (z = twoM u₄ ∧ (r.1 = 1 ∨ r.1 = 2)) := by
    rintro z r (rfl | rfl) htz
    · rcases hx0_mem htz with h0 | h1 | h2k
      exacts [Or.inl ⟨twoX_zero_or_last (Or.inl h0), Or.inl h0⟩,
        Or.inr (Or.inr (Or.inl ⟨by rw [twoX_odd (by omega), h1, twoPt_zero], h1⟩)),
        Or.inl ⟨twoX_zero_or_last (Or.inr h2k), Or.inr h2k⟩]
    · rcases hy0_mem htz with h0 | h1 | h2
      exacts [Or.inr (Or.inl ⟨twoY_zero h0, h0⟩),
        Or.inr (Or.inr (Or.inr ⟨by rw [twoY_odd (by omega), h1, twoPt_one], Or.inl h1⟩)),
        Or.inr (Or.inr (Or.inr
          ⟨by rw [twoY_even (by omega) (by omega) (by omega), h2, twoPt_one], Or.inr h2⟩))]
  have hconsec : ∀ i j : Fin (2 * k + 1), i ≠ j →
      (x i = x j ∨ x i = y j ∨ y i = x j ∨ y i = y j) → j = cyclicSucc i ∨ i = cyclicSucc j := by
    have hsucc_lt : ∀ {a b : Fin (2 * k + 1)}, a.1 + 1 = b.1 → b = cyclicSucc a := fun hab =>
      ((two_cyclicSucc_eq_succ (by omega)).trans (Fin.ext hab)).symm
    have hsucc_02k : ∀ {a b : Fin (2 * k + 1)}, a.1 = 2 * k → b.1 = 0 → b = cyclicSucc a :=
      fun ha hb => ((two_cyclicSucc_last (by omega) ha).trans (Fin.ext hb.symm)).symm
    have htag_case : ∀ {i j : Fin (2 * k + 1)} {zi zj : TwoCherryBase W k}, i ≠ j →
        (zi = twoX e₀ e₁ k br i ∨ zi = twoY e₀ e₁ k br i) →
        (zj = twoX e₀ e₁ k br j ∨ zj = twoY e₀ e₁ k br j) → zi = zj →
        j = cyclicSucc i ∨ i = cyclicSucc j := by
      intro i j zi zj hij hzi hzj heq
      by_cases htz : twoTag zi = 0
      · rcases htag0 hzi htz with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
          rcases htag0 hzj (heq ▸ htz) with ⟨heq', hj⟩ | ⟨heq', hj⟩ | ⟨heq', hj⟩ | ⟨heq', hj⟩
        all_goals have hM := twoM.injective (heq.trans heq')
        all_goals first
          | exact absurd hM hu12.ne | exact absurd hM hu12.ne.symm
          | exact absurd hM hu13 | exact absurd hM hu13.symm | exact absurd hM hu14
          | exact absurd hM hu14.symm | exact absurd hM hu24 | exact absurd hM hu24.symm
          | exact absurd hM hu34.ne | exact absurd hM hu34.ne.symm
          | exact (hij (Fin.ext (hi.trans hj.symm))).elim
          | exact Or.inl (hsucc_lt (by omega)) | exact Or.inr (hsucc_lt (by omega))
          | (rcases hi with hi | hi <;> rcases hj with hj | hj <;> first
              | exact (hij (Fin.ext (hi.trans hj.symm))).elim
              | exact Or.inl (hsucc_02k hi hj) | exact Or.inr (hsucc_02k hj hi)
              | exact Or.inl (hsucc_lt (by omega)) | exact Or.inr (hsucc_lt (by omega)))
      · have hloc : ∀ {r : Fin (2 * k + 1)} {zr : TwoCherryBase W k},
            (zr = twoX e₀ e₁ k br r ∨ zr = twoY e₀ e₁ k br r) → twoTag zr = twoTag zi →
            r.1 = twoTag zi ∨ r.1 = twoTag zi + 1 := by
          intro r zr hzr htr; have := r.isLt
          rcases hzr with rfl | rfl
          · rw [twoTag_twoX hk r] at htr; split_ifs at htr <;> omega
          · rw [twoTag_twoY hk r] at htr; split_ifs at htr <;> omega
        rcases hloc hzi rfl with ha | ha <;>
          rcases hloc hzj (congrArg twoTag heq.symm) with hb | hb
        exacts [(hij (Fin.ext (ha.trans hb.symm))).elim, Or.inl (hsucc_lt (by omega)),
          Or.inr (hsucc_lt (by omega)), (hij (Fin.ext (ha.trans hb.symm))).elim]
    rintro i j hij (h | h | h | h) <;> exact htag_case hij (by tauto) (by tauto) h
  have hstep_ne : ∀ a : Fin (2 * k + 1),
      x a = x (cyclicSucc a) → y a = y (cyclicSucc a) → False := by
    intro a hx hy; dsimp only [x, y] at hx hy
    by_cases ha0 : a.1 = 0
    · rw [two_cyclicSucc_zero (by omega) ha0, twoY_zero ha0, twoY_one hk] at hy
      exact hu24 (twoM.injective hy)
    by_cases hak : a.1 = 2 * k
    · rw [two_cyclicSucc_last (by omega) hak, twoY_last hk hak, twoY_zero rfl,
        twoPt_odd (by omega) le_rfl (by omega)] at hy; cases toLex.injective hy
    rw [two_cyclicSucc_eq_succ (l := 2 * k + 1) (i := a) (by omega)] at hx hy
    have htx := congrArg twoTag hx; have hty := congrArg twoTag hy
    rw [twoTag_twoX hk a, twoTag_twoX hk ⟨a.1 + 1, by omega⟩] at htx
    rw [twoTag_twoY hk a, twoTag_twoY hk ⟨a.1 + 1, by omega⟩] at hty
    have := a.isLt; dsimp only at htx hty; split_ifs at htx <;> split_ifs at hty <;> omega
  refine ⟨fun i j hx hy => by_contra fun hij =>
      (hconsec i j hij (Or.inl hx)).elim (fun h => hstep_ne i (h ▸ hx) (h ▸ hy))
        (fun h => hstep_ne j (h ▸ hx.symm) (h ▸ hy.symm)),
    hconsec, fun j => ⟨fun ⟨⟨_, hwx⟩, ⟨_, hwy⟩⟩ => ?_, ?_⟩, ?_⟩
  · rcases hx0_mem (by rw [← hwx]; rfl) with h0 | h1 | h2k <;>
      rcases hy0_mem (by rw [← hwy]; rfl) with g0 | g1 | g2 <;>
      first | exact Or.inl (Fin.ext h0) | exact Or.inr (Fin.ext h1) | (exfalso; omega)
  · rintro (rfl | rfl)
    · exact ⟨⟨u₁, (twoX_zero_or_last (Or.inl rfl)).symm⟩, ⟨u₂, (twoY_zero rfl).symm⟩⟩
    · exact ⟨⟨u₃, (twoX_one hk).symm⟩, ⟨u₄, (twoY_one hk).symm⟩⟩
  · rintro _ ⟨w, rfl⟩ ⟨j, hj | hj⟩
    · rcases hx0_mem (by rw [← hj]; rfl) with h0 | h1 | h2k
      exacts [Or.inl (hj.trans (congrArg x (Fin.ext h0))),
        Or.inr (Or.inr (Or.inl (hj.trans (congrArg x (Fin.ext h1))))),
        Or.inl (hj.trans ((twoX_zero_or_last (Or.inr h2k)).trans
          (twoX_zero_or_last (Or.inl rfl)).symm))]
    · rcases hy0_mem (by rw [← hj]; rfl) with h0 | h1 | h2
      exacts [Or.inr (Or.inl (hj.trans (congrArg y (Fin.ext h0)))),
        Or.inr (Or.inr (Or.inr (hj.trans (congrArg y (Fin.ext h1))))),
        Or.inr (Or.inr (Or.inr (hj.trans (by
          dsimp only [y]
          rw [twoY_even (by omega) (by omega) (by omega), h2, twoPt_one, twoY_one hk]))))]

end InternalLemmas

private def twoK {W : Type*} [Fintype W] [LinearOrder W] {F : SimpleGraph W}
    (e₀ e₁ e₀' e₁' : F.edgeSet) (k : ℕ) (i : Fin (2 * k + 1)) : Finset W :=
  if i.1 = 0 then Finset.univ
  else if i.1 % 2 = 1 then {edgeMin e₁'.1, edgeMin e₀'.1, edgeMax e₀'.1}
  else {edgeMin e₀.1, edgeMax e₀.1, edgeMax e₁.1}

private noncomputable def twoIota {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e₀ e₁ e₀' e₁' : F.edgeSet) (k : ℕ) (br : TwoCherryBranchIdx F e₀ e₁)
    (i : Fin (2 * k + 1)) : W → TwoCherryBase W k :=
  if i.1 = 0 then twoM
  else if i.1 % 2 = 1 then
    if i.1 < 2 * k - 1 then
      mapThree (edgeMin e₁'.1) (edgeMin e₀'.1) (edgeMax e₀'.1)
        (twoPt e₀ e₁ k br (i.1 + 1)) (twoPt e₀ e₁ k br (i.1 - 1)) (twoPt e₀ e₁ k br i.1)
    else mapThree (edgeMin e₁'.1) (edgeMin e₀'.1) (edgeMax e₀'.1)
        (twoPt e₀ e₁ k br (2 * k - 2)) (twoM (edgeMin br.1.toEdgeSet.1))
        (twoPt e₀ e₁ k br (2 * k - 1))
  else if i.1 < 2 * k then
    mapThree (edgeMin e₀.1) (edgeMax e₀.1) (edgeMax e₁.1)
      (twoPt e₀ e₁ k br i.1) (twoPt e₀ e₁ k br (i.1 - 1)) (twoPt e₀ e₁ k br (i.1 + 1))
  else mapThree (edgeMin e₀.1) (edgeMax e₀.1) (edgeMax e₁.1)
      (twoM (edgeMin br.1.toEdgeSet.1)) (twoM (edgeMax br.1.toEdgeSet.1))
      (twoPt e₀ e₁ k br (2 * k - 1))

private lemma twoIota_zero {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e₀ e₁ e₀' e₁' : F.edgeSet) (k : ℕ) (br : TwoCherryBranchIdx F e₀ e₁)
    {i : Fin (2 * k + 1)} (hi0 : i.1 = 0) : twoIota e₀ e₁ e₀' e₁' k br i = twoM := by
  simp [twoIota, hi0]

private lemma twoMono {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁')
    (k : ℕ) (hk : 2 ≤ k) (br : TwoCherryBranchIdx F e₀ e₁) (i : Fin (2 * k + 1)) :
    ∀ a ∈ twoK e₀ e₁ e₀' e₁' k i, ∀ b ∈ twoK e₀ e₁ e₀' e₁' k i,
      a < b → twoIota e₀ e₁ e₀' e₁' k br i a < twoIota e₀ e₁ e₀' e₁' k br i b := by
  have hlch2 := (isLCherryEdges_iff.mp hlch).2; have hrch2 := (isRCherryEdges_iff.mp hrch).2
  intro a ha b hb hab; dsimp only [twoK, twoIota] at ha hb ⊢
  split_ifs at ha hb ⊢ with hi0 hodd hlt1 hlt2
  · exact twoM.strictMono hab
  · obtain ⟨h1, h2⟩ := twoPt_odd_order hlch hk (by omega) hlt1 hodd
    exact mapThree_strictMono hrch2 (edgeMin_lt_edgeMax e₀') h1 h2 a ha b hb hab
  · rw [twoPt_even (by omega) le_rfl (by omega), twoPt_odd (by omega) le_rfl (by omega)]
    exact mapThree_strictMono hrch2 (edgeMin_lt_edgeMax e₀') (Sum.Lex.inl_lt_inr _ _)
      (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)) a ha b hb hab
  · obtain ⟨h1, h2⟩ :=
      twoPt_even_order (e₀ := e₀) (e₁ := e₁) (br := br) hk (by omega) hlt2 (by omega)
    exact mapThree_strictMono (edgeMin_lt_edgeMax e₀) hlch2 h1 h2 a ha b hb hab
  · rw [twoPt_odd (by omega) le_rfl (by omega)]
    exact mapThree_strictMono (edgeMin_lt_edgeMax e₀) hlch2
      (twoM.strictMono (edgeMin_lt_edgeMax br.1.toEdgeSet))
      (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)) a ha b hb hab

/-- The `i`-th copy embedding of a single alternating two-monochromatic-cherries branch
`Z_F^k(e₀, e₁, e₀', e₁'; f)` (`dfn:two-mono-cherries`). -/
noncomputable def twoMonoCherriesBranchCopy {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁')
    (k : ℕ) (hk : 2 ≤ k) (br : TwoCherryBranchIdx F e₀ e₁) (i : Fin (2 * k + 1)) :
    W ↪o ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W :=
  extCopyMap i (twoK e₀ e₁ e₀' e₁' k i) (twoIota e₀ e₁ e₀' e₁' k br i)
    (twoMono F e₀ e₁ hlch e₀' e₁' hrch k hk br i)

/-- Ambient subgraph of a single alternating two-monochromatic-cherries branch
`Z_F^k(e₀, e₁, e₀', e₁'; f)` (`dfn:two-mono-cherries`). -/
noncomputable def twoMonoCherriesBranchGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁')
    (k : ℕ) (hk : 2 ≤ k) (br : TwoCherryBranchIdx F e₀ e₁) :
    Subgraph (⊤ : SimpleGraph (ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W)) :=
  ⨆ i : Fin (2 * k + 1),
    copySubgraph F (twoMonoCherriesBranchCopy F e₀ e₁ hlch e₀' e₁' hrch k hk br i)

/-- Copy family of a single alternating two-monochromatic-cherries branch
`Z_F^k(e₀, e₁, e₀', e₁'; f)` (`dfn:two-mono-cherries`). -/
noncomputable def twoMonoCherriesBranchCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁')
    (k : ℕ) (hk : 2 ≤ k) (br : TwoCherryBranchIdx F e₀ e₁) :
    Set (W ↪o ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W) :=
  Set.range (twoMonoCherriesBranchCopy F e₀ e₁ hlch e₀' e₁' hrch k hk br)

/-- Ambient subgraph of the full alternating two-monochromatic-cherries system
`B_F^k(F₀, e₀, e₁, e₀', e₁')` (`dfn:two-mono-cherries`). -/
noncomputable def twoMonoCherriesSystemGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁') (k : ℕ) (hk : 2 ≤ k) :
    Subgraph (⊤ : SimpleGraph (ExtVert W (TwoCherryBranchIdx F e₀ e₁)
      (ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W))) :=
  branchUnionGraph F (twoMonoCherriesBranchGraph F e₀ e₁ hlch e₀' e₁' hrch k hk)
    (fun br => twoMonoCherriesBranchCopy F e₀ e₁ hlch e₀' e₁' hrch k hk br ⟨0, by omega⟩)

/-- Copy family of the full alternating two-monochromatic-cherries system
`B_F^k(F₀, e₀, e₁, e₀', e₁')` (`dfn:two-mono-cherries`). -/
noncomputable def twoMonoCherriesSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁') (k : ℕ) (hk : 2 ≤ k) :
    Set (W ↪o ExtVert W (TwoCherryBranchIdx F e₀ e₁)
      (ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W)) :=
  branchUnionCopies (twoMonoCherriesBranchCopies F e₀ e₁ hlch e₀' e₁' hrch k hk)
    (fun br => twoMonoCherriesBranchCopy F e₀ e₁ hlch e₀' e₁' hrch k hk br ⟨0, by omega⟩)

end TwoMonoCherriesDef

/-! ### 3. `S`-Cycle Verification, Forcing, and Conformity (`lemma:two-mono-cherries`) -/

section TwoMonoCherriesProofs

private lemma twoIota_img {W : Type*} [Fintype W] [LinearOrder W]
    {F : SimpleGraph W} {e₀ e₁ : F.edgeSet} (hlch : IsLCherryEdges e₀ e₁)
    {e₀' e₁' : F.edgeSet} (hrch : IsRCherryEdges e₀' e₁')
    {k : ℕ} (hk : 2 ≤ k) (br : TwoCherryBranchIdx F e₀ e₁)
    {i : Fin (2 * k + 1)} (hi0 : i ≠ ⟨0, by omega⟩) :
    twoIota e₀ e₁ e₀' e₁' k br i '' (twoK e₀ e₁ e₀' e₁' k i : Set W) =
      {twoX e₀ e₁ k br i, twoY e₀ e₁ k br i,
        twoX e₀ e₁ k br (cyclicSucc i), twoY e₀ e₁ k br (cyclicSucc i)} := by
  have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
  have hlch2 := (isLCherryEdges_iff.mp hlch).2; have hrch2 := (isRCherryEdges_iff.mp hrch).2
  have hi := i.isLt; dsimp only [twoK, twoIota]; split_ifs with hi0_eq hodd hlt1 hlt2
  · exact absurd hi0_eq hi0'
  · rw [mapThree_image hrch2 (edgeMin_lt_edgeMax e₀'),
      two_cyclicSucc_eq_succ (l := 2 * k + 1) (i := i) (by omega), twoX_odd hodd, twoY_odd hodd,
      twoX_even (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
      twoY_even (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
    dsimp only; rw [Nat.add_sub_cancel]
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · have hi_eq : i.1 = 2 * k - 1 := by omega
    rw [mapThree_image hrch2 (edgeMin_lt_edgeMax e₀'),
      two_cyclicSucc_eq_succ (l := 2 * k + 1) (i := i) (by omega), twoX_odd hodd, twoY_odd hodd,
      twoX_zero_or_last (Or.inr (by dsimp; omega)), twoY_last hk (by dsimp; omega), hi_eq,
      show 2 * k - 1 - 1 = 2 * k - 2 by omega]
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · rw [mapThree_image (edgeMin_lt_edgeMax e₀) hlch2,
      two_cyclicSucc_eq_succ (l := 2 * k + 1) (i := i) (by omega),
      twoX_even hi0' hlt2.ne (by omega), twoY_even hi0' hlt2.ne (by omega),
      twoX_odd (by dsimp; omega), twoY_odd (by dsimp; omega)]
    dsimp only; rw [Nat.add_sub_cancel]
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · have hi_eq : i.1 = 2 * k := by omega
    rw [mapThree_image (edgeMin_lt_edgeMax e₀) hlch2, two_cyclicSucc_last (by omega) hi_eq,
      twoX_zero_or_last (Or.inr hi_eq), twoY_last hk hi_eq,
      twoX_zero_or_last (Or.inl rfl), twoY_zero rfl]
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma two_hedge_spec {W : Type*} [Fintype W] [LinearOrder W]
    {F : SimpleGraph W} {e₀ e₁ : F.edgeSet} (hlch : IsLCherryEdges e₀ e₁)
    {e₀' e₁' : F.edgeSet} (hrch : IsRCherryEdges e₀' e₁')
    {k : ℕ} (hk : 2 ≤ k) (br : TwoCherryBranchIdx F e₀ e₁) (i : Fin (2 * k + 1)) :
    ∃ g₁ g₂ : F.edgeSet,
      ((i.1 = 0 ∧ g₁ = br.1.toEdgeSet ∧ g₂ = twoCherryStart e₀ e₁ br.1) ∨
        (i.1 ≠ 0 ∧ ((g₁ = e₀ ∧ g₂ = e₁) ∨ (g₁ = e₁ ∧ g₂ = e₀) ∨
          (g₁ = e₀' ∧ g₂ = e₁') ∨ (g₁ = e₁' ∧ g₂ = e₀')))) ∧
      edgeMin g₁.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧ edgeMax g₁.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧
      edgeMin g₂.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧ edgeMax g₂.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧
      twoIota e₀ e₁ e₀' e₁' k br i (edgeMin g₁.1) = twoX e₀ e₁ k br i ∧
      twoIota e₀ e₁ e₀' e₁' k br i (edgeMax g₁.1) = twoY e₀ e₁ k br i ∧
      twoIota e₀ e₁ e₀' e₁' k br i (edgeMin g₂.1) = twoX e₀ e₁ k br (cyclicSucc i) ∧
      twoIota e₀ e₁ e₀' e₁' k br i (edgeMax g₂.1) = twoY e₀ e₁ k br (cyclicSucc i) := by
  have hlch1 := (isLCherryEdges_iff.mp hlch).1; have hlch2 := (isLCherryEdges_iff.mp hlch).2
  have hrch1 := (isRCherryEdges_iff.mp hrch).1; have hrch2 := (isRCherryEdges_iff.mp hrch).2
  have hi := i.isLt
  by_cases hi0 : i.1 = 0
  · obtain ⟨_, hmin, hmax⟩ := twoCherryStart_spec hlch br.1
    have hι0 := twoIota_zero e₀ e₁ e₀' e₁' k br hi0
    have hmem : ∀ w : W, w ∈ twoK e₀ e₁ e₀' e₁' k i := fun w => by simp [twoK, hi0]
    refine ⟨br.1.toEdgeSet, twoCherryStart e₀ e₁ br.1, Or.inl ⟨hi0, rfl, rfl⟩,
      hmem _, hmem _, hmem _, hmem _,
      by rw [hι0, twoX_zero_or_last (Or.inl hi0)], by rw [hι0, twoY_zero hi0],
      by rw [hι0, two_cyclicSucc_zero (by omega) hi0, twoX_one hk, hmin],
      by rw [hι0, two_cyclicSucc_zero (by omega) hi0, twoY_one hk, hmax]⟩
  · by_cases hodd : i.1 % 2 = 1
    · have hmem : edgeMin e₀'.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧
          edgeMax e₀'.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧ edgeMin e₁'.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧
          edgeMax e₁'.1 ∈ twoK e₀ e₁ e₀' e₁' k i := by simp [twoK, hi0, hodd, ← hrch1]
      by_cases hlt1 : i.1 < 2 * k - 1
      · have hs := two_cyclicSucc_eq_succ (l := 2 * k + 1) (i := i) (by omega)
        have hι : twoIota e₀ e₁ e₀' e₁' k br i = mapThree (edgeMin e₁'.1) (edgeMin e₀'.1)
            (edgeMax e₀'.1) (twoPt e₀ e₁ k br (i.1 + 1)) (twoPt e₀ e₁ k br (i.1 - 1))
            (twoPt e₀ e₁ k br i.1) := by dsimp only [twoIota]; split_ifs; rfl
        obtain ⟨ev1, ev2, ev3⟩ := mapThree_eval hrch2 (edgeMin_lt_edgeMax e₀')
          (twoPt e₀ e₁ k br (i.1 + 1)) (twoPt e₀ e₁ k br (i.1 - 1)) (twoPt e₀ e₁ k br i.1)
        refine ⟨e₀', e₁', Or.inr ⟨hi0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, hmem.1, hmem.2.1,
          hmem.2.2.1, hmem.2.2.2, by rw [hι, ev2, twoX_odd hodd], by rw [hι, ev3, twoY_odd hodd],
          by rw [hι, ev1, hs, twoX_even (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)],
          by rw [hι, ← hrch1, ev3, hs, twoY_even (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega)]; dsimp only; rw [Nat.add_sub_cancel]⟩
      · have hi_eq : i.1 = 2 * k - 1 := by omega
        have hs := two_cyclicSucc_eq_succ (l := 2 * k + 1) (i := i) (by omega)
        have hι : twoIota e₀ e₁ e₀' e₁' k br i = mapThree (edgeMin e₁'.1) (edgeMin e₀'.1)
            (edgeMax e₀'.1) (twoPt e₀ e₁ k br (2 * k - 2)) (twoM (edgeMin br.1.toEdgeSet.1))
            (twoPt e₀ e₁ k br (2 * k - 1)) := by dsimp only [twoIota]; split_ifs; rfl
        obtain ⟨ev1, ev2, ev3⟩ := mapThree_eval hrch2 (edgeMin_lt_edgeMax e₀') (twoPt e₀ e₁ k br
          (2 * k - 2)) (twoM (edgeMin br.1.toEdgeSet.1)) (twoPt e₀ e₁ k br (2 * k - 1))
        refine ⟨e₁', e₀', Or.inr ⟨hi0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, hmem.2.2.1,
          hmem.2.2.2, hmem.1, hmem.2.1,
          by rw [hι, ev1, twoX_odd hodd, hi_eq, show 2 * k - 1 - 1 = 2 * k - 2 by omega],
          by rw [hι, ← hrch1, ev3, twoY_odd hodd, hi_eq],
          by rw [hι, ev2, hs, twoX_zero_or_last (Or.inr (by dsimp; omega))],
          by rw [hι, ev3, hs, twoY_last hk (by dsimp; omega)]⟩
    · have heven : i.1 % 2 = 0 := by omega
      have hmem : edgeMin e₀.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧
          edgeMax e₀.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧ edgeMin e₁.1 ∈ twoK e₀ e₁ e₀' e₁' k i ∧
          edgeMax e₁.1 ∈ twoK e₀ e₁ e₀' e₁' k i := by simp [twoK, hi0, hodd, ← hlch1]
      by_cases hlt2 : i.1 < 2 * k
      · have hs := two_cyclicSucc_eq_succ (l := 2 * k + 1) (i := i) (by omega)
        have hι : twoIota e₀ e₁ e₀' e₁' k br i = mapThree (edgeMin e₀.1) (edgeMax e₀.1)
            (edgeMax e₁.1) (twoPt e₀ e₁ k br i.1) (twoPt e₀ e₁ k br (i.1 - 1))
            (twoPt e₀ e₁ k br (i.1 + 1)) := by dsimp only [twoIota]; split_ifs; rfl
        obtain ⟨ev1, ev2, ev3⟩ := mapThree_eval (edgeMin_lt_edgeMax e₀) hlch2
          (twoPt e₀ e₁ k br i.1) (twoPt e₀ e₁ k br (i.1 - 1)) (twoPt e₀ e₁ k br (i.1 + 1))
        refine ⟨e₀, e₁, Or.inr ⟨hi0, Or.inl ⟨rfl, rfl⟩⟩, hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2,
          by rw [hι, ev1, twoX_even hi0 hlt2.ne heven],
          by rw [hι, ev2, twoY_even hi0 hlt2.ne heven],
          by rw [hι, ← hlch1, ev1, hs, twoX_odd (by dsimp; omega)]
             dsimp only; rw [Nat.add_sub_cancel],
          by rw [hι, ev3, hs, twoY_odd (by dsimp; omega)]⟩
      · have hi_eq : i.1 = 2 * k := by omega
        have hs := two_cyclicSucc_last (l := 2 * k + 1) (i := i) (by omega) hi_eq
        have hι : twoIota e₀ e₁ e₀' e₁' k br i = mapThree (edgeMin e₀.1) (edgeMax e₀.1)
            (edgeMax e₁.1) (twoM (edgeMin br.1.toEdgeSet.1)) (twoM (edgeMax br.1.toEdgeSet.1))
            (twoPt e₀ e₁ k br (2 * k - 1)) := by dsimp only [twoIota]; split_ifs; rfl
        obtain ⟨ev1, ev2, ev3⟩ := mapThree_eval (edgeMin_lt_edgeMax e₀) hlch2
          (twoM (edgeMin br.1.toEdgeSet.1)) (twoM (edgeMax br.1.toEdgeSet.1))
          (twoPt e₀ e₁ k br (2 * k - 1))
        refine ⟨e₁, e₀, Or.inr ⟨hi0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, hmem.2.2.1, hmem.2.2.2,
          hmem.1, hmem.2.1, by rw [hι, ← hlch1, ev1, twoX_zero_or_last (Or.inr hi_eq)],
          by rw [hι, ev3, twoY_last hk hi_eq],
          by rw [hι, ev1, hs, twoX_zero_or_last (Or.inl rfl)], by rw [hι, ev2, hs, twoY_zero rfl]⟩

private theorem twoMonoCherriesBranch_isSCycleWith {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁')
    (k : ℕ) (hk : 2 ≤ k) (br : TwoCherryBranchIdx F e₀ e₁) :
    let xV : Fin (2 * k + 1) → ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W :=
      fun j => extInl (twoX e₀ e₁ k br j)
    let yV : Fin (2 * k + 1) → ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W :=
      fun j => extInl (twoY e₀ e₁ k br j)
    have hxyV : ∀ j : Fin (2 * k + 1), xV j ≠ yV j :=
      fun j h => (twoX_lt_twoY hlch hk j).ne (extInl.injective h)
    IsSCycleWith (twoMonoCherriesBranchGraph F e₀ e₁ hlch e₀' e₁' hrch k hk br) F
      (skeletonOfPairs xV yV hxyV) (fun j => s(xV j, yV j))
      (twoMonoCherriesBranchCopy F e₀ e₁ hlch e₀' e₁' hrch k hk br) := by
  intro xV yV hxyV
  let Af := TwoCherryBase W k; let Vf := ExtVert Af (Fin (2 * k + 1)) W
  let φ := twoMonoCherriesBranchCopy F e₀ e₁ hlch e₀' e₁' hrch k hk br
  let eS : Fin (2 * k + 1) → Sym2 Vf := fun j => s(xV j, yV j)
  let S : Subgraph (⊤ : SimpleGraph Vf) := skeletonOfPairs xV yV hxyV
  have hxy := twoX_lt_twoY (br := br) hlch hk
  obtain ⟨hxy_inj, hconsec_A, hrange_both, hrange_vert⟩ := twoX_twoY_valid (br := br) hlch hk
  have hι0 := twoIota_zero e₀ e₁ e₀' e₁' k br (i := ⟨0, by omega⟩) rfl
  have hconsecV : ∀ i j : Fin (2 * k + 1), i ≠ j → (∃ v : Vf, v ∈ eS i ∧ v ∈ eS j) →
      j = cyclicSucc i ∨ i = cyclicSucc j := by
    rintro i j hij ⟨v, hvi, hvj⟩; simp only [eS, xV, yV, Sym2.mem_iff] at hvi hvj
    apply hconsec_A i j hij; rcases hvi with rfl | rfl <;> rcases hvj with h2 | h2
    exacts [Or.inl (extInl.injective h2), Or.inr (Or.inl (extInl.injective h2)),
      Or.inr (Or.inr (Or.inl (extInl.injective h2))),
      Or.inr (Or.inr (Or.inr (extInl.injective h2)))]
  have hSkel : IsSCycleSkeleton S eS :=
    { three_le := by omega, mem_edgeSet := skeletonOfPairs_mem_edgeSet xV yV hxyV
      edge_inj := fun i j hij => by
        obtain ⟨hx, hy⟩ := sym2_eq_of_ordered_pair
          ((extInl : Af ↪o Vf).strictMono (hxy i)) ((extInl : Af ↪o Vf).strictMono (hxy j)) hij
        exact hxy_inj i j (extInl.injective hx) (extInl.injective hy)
      edge_surj := fun _ _ hadj => skeletonOfPairs_edge_surj xV yV hxyV hadj
      no_isolated := skeletonOfPairs_no_isolated xV yV hxyV, consecutive := hconsecV
      at_most_two_edges := fun _ _ _ _ hij hjk hik hi hj hk' =>
        IsSCycleSkeleton.at_most_two_edges_of_four_le (by omega) hconsecV hij hjk hik hi hj hk' }
  have hφ_mem : ∀ (i : Fin (2 * k + 1)) {w : W} (hw : w ∈ twoK e₀ e₁ e₀' e₁' k i) {a : Af},
      twoIota e₀ e₁ e₀' e₁' k br i w = a → φ i w = extInl a := fun i _ hw _ ha =>
    (extCopyMap_of_mem (twoMono F e₀ e₁ hlch e₀' e₁' hrch k hk br i) hw).trans
      (congrArg extInl ha)
  have hedge : ∀ i j : Fin (2 * k + 1),
      eS j ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet ↔ j = i ∨ j = cyclicSucc i := by
    intro i j; refine ⟨fun hed => ?_, ?_⟩
    · rw [mem_edgeSet, Subgraph.spanningCoe_adj, copySubgraph_adj] at hed
      obtain ⟨u, v, hu, hv, _⟩ := hed; dsimp only [φ, twoMonoCherriesBranchCopy, xV, yV] at hu hv
      have hm := twoMono F e₀ e₁ hlch e₀' e₁' hrch k hk br i
      have huK := (extCopyMap_mem_range_extInl_iff hm).mp ⟨_, hu.symm⟩
      have hvK := (extCopyMap_mem_range_extInl_iff hm).mp ⟨_, hv.symm⟩
      have hιu := extInl.injective ((extCopyMap_of_mem hm huK).symm.trans hu)
      have hιv := extInl.injective ((extCopyMap_of_mem hm hvK).symm.trans hv)
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; rw [hι0] at hιu hιv
        rcases (hrange_both j).mp ⟨⟨u, hιu⟩, ⟨v, hιv⟩⟩ with h0 | h1
        exacts [Or.inl h0, Or.inr (by rw [h1, two_cyclicSucc_zero (by omega) rfl])]
      · have hxu := (twoIota_img hlch hrch hk br hi0).subset ⟨u, huK, hιu⟩
        have hyv := (twoIota_img hlch hrch hk br hi0).subset ⟨v, hvK, hιv⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxu hyv
        by_cases hji : j = i; · exact Or.inl hji
        by_cases hjs : j = cyclicSucc i; · exact Or.inr hjs
        exfalso; let x := twoX e₀ e₁ k br; let y := twoY e₀ e₁ k br
        have hxy' : ∀ t, x t < y t := hxy
        have hpair_or : ∀ {r r' : Fin (2 * k + 1)}, j ≠ r' →
            (x j = x r ∨ x j = y r ∨ x j = x r' ∨ x j = y r') →
            (y j = x r ∨ y j = y r ∨ y j = x r' ∨ y j = y r') →
            (x j = x r ∨ x j = y r ∨ y j = x r ∨ y j = y r) := by
          rintro r r' hjr' (hx | hx | hx | hx) (hy | hy | hy | hy)
          all_goals first
            | exact Or.inl hx | exact Or.inr (Or.inl hx)
            | exact Or.inr (Or.inr (Or.inl hy)) | exact Or.inr (Or.inr (Or.inr hy))
            | exact absurd (hx.trans hy.symm) (hxy' j).ne | exact absurd (hxy_inj j r' hx hy) hjr'
            | exact absurd ((hx ▸ hy ▸ hxy' j).trans (hxy' r')) (lt_irrefl _)
        have h1 := (hconsec_A j i hji (hpair_or hjs hxu hyv)).elim id fun h => absurd h hjs
        have h2 := (hconsec_A j (cyclicSucc i) hjs
          (hpair_or hji (by tauto) (by tauto))).elim
          (fun h => absurd (cyclicSucc_injective h.symm) hji) id
        exact cyclicSucc_three_ne (by omega) j (by rw [← h1, ← h2])
    · obtain ⟨g₁, g₂, _, ha1, hb1, ha2, hb2, hx1, hy1, hx2, hy2⟩ :=
        two_hedge_spec hlch hrch hk br i
      rintro (hj_eq | hj_eq) <;> rw [hj_eq]
      exacts [copySubgraph_mem_edgeSet_of_endpoints F _ (edgeMin_adj_edgeMax g₁)
          (hφ_mem i ha1 hx1) (hφ_mem i hb1 hy1),
        copySubgraph_mem_edgeSet_of_endpoints F _ (edgeMin_adj_edgeMax g₂)
          (hφ_mem i ha2 hx2) (hφ_mem i hb2 hy2)]
  have hvs : ∀ i : Fin (2 * k + 1),
      Set.range (φ i) ∩ S.verts = {v : Vf | v ∈ eS i ∨ v ∈ eS (cyclicSucc i)} := by
    intro i; ext v; refine ⟨?_, ?_⟩
    · rintro ⟨⟨w, hw⟩, hvS⟩
      obtain ⟨j, hjv⟩ := Set.mem_iUnion.mp (hSkel.no_isolated hvS)
      simp only [Set.mem_ofPred_eq, eS, xV, yV, Sym2.mem_iff] at hjv
      obtain ⟨a, ha_eq, rfl⟩ : ∃ a, (a = twoX e₀ e₁ k br j ∨ a = twoY e₀ e₁ k br j) ∧
          v = extInl a := by rcases hjv with rfl | rfl <;> exact ⟨_, by tauto, rfl⟩
      dsimp only [φ, twoMonoCherriesBranchCopy] at hw
      have hm := twoMono F e₀ e₁ hlch e₀' e₁' hrch k hk br i
      have hwK := (extCopyMap_mem_range_extInl_iff hm).mp ⟨a, hw.symm⟩
      have haK : a ∈ twoIota e₀ e₁ e₀' e₁' k br i '' (twoK e₀ e₁ e₀' e₁' k i : Set W) :=
        ⟨w, hwK, extInl.injective ((extCopyMap_of_mem hm hwK).symm.trans hw)⟩
      have haS : a = twoX e₀ e₁ k br i ∨ a = twoY e₀ e₁ k br i ∨
          a = twoX e₀ e₁ k br (cyclicSucc i) ∨ a = twoY e₀ e₁ k br (cyclicSucc i) := by
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0; rw [hι0] at haK; obtain ⟨w', _, hwa⟩ := haK
          rw [two_cyclicSucc_zero (by omega) rfl]; exact hrange_vert a ⟨w', hwa⟩ ⟨j, ha_eq⟩
        · rw [twoIota_img hlch hrch hk br hi0] at haK
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using haK
      simp only [eS, xV, yV, Sym2.mem_iff]; rcases haS with rfl | rfl | rfl | rfl <;> tauto
    · intro hv
      have hv_in : ∀ m : Fin (2 * k + 1), v ∈ eS m → m = i ∨ m = cyclicSucc i →
          v ∈ Set.range (φ i) ∧ v ∈ S.verts := fun m hvm hm => by
        have hedS := hSkel.mem_edgeSet m; have hedF := (hedge i m).mpr hm
        simp only [eS, xV, yV, Sym2.mem_iff] at hvm
        rcases hvm with rfl | rfl <;> rw [mem_edgeSet, Subgraph.spanningCoe_adj] at hedS hedF
        exacts [⟨hedF.fst_mem, hedS.fst_mem⟩, ⟨hedF.snd_mem, hedS.snd_mem⟩]
      exact hv.elim (fun h => hv_in i h (Or.inl rfl))
        (fun h => hv_in (cyclicSucc i) h (Or.inr rfl))
  have hinter : ∀ i j : Fin (2 * k + 1), i ≠ j → Set.range (φ i) ∩ Set.range (φ j) =
      {v : Vf | v ∈ eS i ∨ v ∈ eS (cyclicSucc i)} ∩
      {v : Vf | v ∈ eS j ∨ v ∈ eS (cyclicSucc j)} := by
    intro i j hij
    refine Set.Subset.antisymm ?_ fun v ⟨hvi, hvj⟩ =>
      ⟨((Set.ext_iff.mp (hvs i) v).mpr hvi).1, ((Set.ext_iff.mp (hvs j) v).mpr hvj).1⟩
    intro v ⟨hvi, hvj⟩
    have hv_in : v ∈ Set.range (φ i) ∩ Set.range (φ j) := ⟨hvi, hvj⟩
    dsimp only [φ, twoMonoCherriesBranchCopy] at hv_in; rw [range_extCopyMap_inter hij] at hv_in
    obtain ⟨a, ⟨ha_i, ha_j⟩, rfl⟩ := hv_in
    have hm_verts : ∀ r : Fin (2 * k + 1), r ≠ ⟨0, by omega⟩ →
        a ∈ twoIota e₀ e₁ e₀' e₁' k br r '' (twoK e₀ e₁ e₀' e₁' k r : Set W) →
        (extInl a : Vf) ∈ S.verts := fun r hr0 har => by
      rw [twoIota_img hlch hrch hk br hr0] at har; rcases har with rfl | rfl | rfl | rfl
      exacts [(hSkel.mem_edgeSet r).fst_mem, (hSkel.mem_edgeSet r).snd_mem,
        (hSkel.mem_edgeSet (cyclicSucc r)).fst_mem, (hSkel.mem_edgeSet (cyclicSucc r)).snd_mem]
    have hvS : (extInl a : Vf) ∈ S.verts :=
      if hj0 : j = ⟨0, by omega⟩ then hm_verts i (fun h => hij (h.trans hj0.symm)) ha_i
      else hm_verts j hj0 ha_j
    exact ⟨(Set.ext_iff.mp (hvs i) (extInl a)).mp ⟨hvi, hvS⟩,
      (Set.ext_iff.mp (hvs j) (extInl a)).mp ⟨hvj, hvS⟩⟩
  exact IsSCycleWith.of_five_le (by omega) hSkel rfl hedge hvs hinter

/-- Each alternating two-monochromatic-cherries branch forms an `S`-cycle of length `2 * k + 1`
(`dfn:two-mono-cherries`). -/
theorem twoMonoCherriesBranch_isSCycle {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁')
    (k : ℕ) (hk : 2 ≤ k) (br : TwoCherryBranchIdx F e₀ e₁) :
    ∃ S, IsSCycle (twoMonoCherriesBranchGraph F e₀ e₁ hlch e₀' e₁' hrch k hk br) F
      (twoMonoCherriesBranchCopies F e₀ e₁ hlch e₀' e₁' hrch k hk br) S (2 * k + 1) :=
  ⟨_, _, _, rfl, twoMonoCherriesBranch_isSCycleWith F e₀ e₁ hlch e₀' e₁' hrch k hk br⟩

/-- The distinguished base copy `extInl` belongs to `twoMonoCherriesSystemCopies`. -/
theorem extInl_mem_twoMonoCherriesSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁') (k : ℕ) (hk : 2 ≤ k) :
    (extInl : W ↪o ExtVert W (TwoCherryBranchIdx F e₀ e₁)
      (ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W)) ∈
      twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k hk :=
  extInl_mem_branchUnionCopies _ _

/-- Every copy in `twoMonoCherriesSystemCopies` is an ordered induced copy of `F` in
`twoMonoCherriesSystemGraph`. -/
theorem twoMonoCherriesSystem_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁') (k : ℕ) (hk : 2 ≤ k) :
    ∀ φ ∈ twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k hk,
      IsIndCopyIn (twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk) F φ :=
  branchUnion_isIndCopyIn (fun _ => ⟨⟨0, by omega⟩, rfl⟩)
    (fun br _ ⟨i, hi⟩ => hi ▸
      (twoMonoCherriesBranch_isSCycleWith F e₀ e₁ hlch e₀' e₁' hrch k hk br).ind_copy i)

/-- Color-forcing lemma (`lemma:two-mono-cherries` Part 1): if `e₀, e₁` (`lcherry`) and `e₀', e₁'`
(`rcherry`) are each monochromatic in a `twoMonoCherriesSystemCopies`-homogeneous coloring `ψ`,
and `ψ` is non-strictly min-colored and non-strictly max-colored on the base copy `extInl`, then
every copy in `twoMonoCherriesSystemCopies` is monochromatic under `ψ`. -/
theorem twoMonoCherriesSystem_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁') (k : ℕ) (hk : 2 ≤ k)
    {ψ : (twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk) F
        (twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k hk)) ψ)
    (heqL : ∃ g₁ ∈ copySet (twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk) F
        (twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k hk),
      ψ (g₁.mapEdge e₀) = ψ (g₁.mapEdge e₁))
    (heqR : ∃ g₂ ∈ copySet (twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk) F
        (twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k hk),
      ψ (g₂.mapEdge e₀') = ψ (g₂.mapEdge e₁'))
    (hmin : IsNonStrictMinColored F
      (pullbackColoring ((twoMonoCherriesSystem_isIndCopyIn F e₀ e₁ hlch e₀' e₁' hrch k hk
        extInl (extInl_mem_twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k
          hk)).toOrderedIndCopy).toGraphEmbedding ψ))
    (hmax : IsNonStrictMaxColored F
      (pullbackColoring ((twoMonoCherriesSystem_isIndCopyIn F e₀ e₁ hlch e₀' e₁' hrch k hk
        extInl (extInl_mem_twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k
          hk)).toOrderedIndCopy).toGraphEmbedding ψ)) :
    ∀ g ∈ copySet (twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk) F
        (twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k hk),
      IsMonochromatic F (pullbackColoring g.toGraphEmbedding ψ) := by
  let B := twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk
  let ℬ := twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k hk
  let Bf := twoMonoCherriesBranchGraph F e₀ e₁ hlch e₀' e₁' hrch k hk
  let hψ₀ : ∀ br : TwoCherryBranchIdx F e₀ e₁,
      twoMonoCherriesBranchCopy F e₀ e₁ hlch e₀' e₁' hrch k hk br ⟨0, by omega⟩ ∈
        twoMonoCherriesBranchCopies F e₀ e₁ hlch e₀' e₁' hrch k hk br :=
    fun _ => ⟨⟨0, by omega⟩, rfl⟩
  let hBf : ∀ br, ∀ φ ∈ twoMonoCherriesBranchCopies F e₀ e₁ hlch e₀' e₁' hrch k hk br,
      IsIndCopyIn (Bf br) F φ := fun br _ ⟨i, hi⟩ =>
    hi ▸ (twoMonoCherriesBranch_isSCycleWith F e₀ e₁ hlch e₀' e₁' hrch k hk br).ind_copy i
  let f₀ := (twoMonoCherriesSystem_isIndCopyIn F e₀ e₁ hlch e₀' e₁' hrch k hk extInl
    (extInl_mem_branchUnionCopies _ _)).toOrderedIndCopy
  have hf₀ : f₀ ∈ copySet B F ℬ := extInl_mem_branchUnionCopies _ _
  obtain ⟨g₁, hg₁, hgeL⟩ := heqL; obtain ⟨g₂, hg₂, hgeR⟩ := heqR
  have hf₀_L : ψ (f₀.mapEdge e₀) = ψ (f₀.mapEdge e₁) := (hhom g₁ hg₁ f₀ hf₀ e₀ e₁).mp hgeL
  have hf₀_R : ψ (f₀.mapEdge e₀') = ψ (f₀.mapEdge e₁') := (hhom g₂ hg₂ f₀ hf₀ e₀' e₁').mp hgeR
  have hmono₀ : IsMonochromatic F (pullbackColoring f₀.toGraphEmbedding ψ) := by
    have hmap_f0 : ∀ e : F.edgeSet, pullbackColoring f₀.toGraphEmbedding ψ e = ψ (f₀.mapEdge e) :=
      fun e => by rw [pullbackColoring_apply]; rfl
    have hcol : ∀ f : F.edgeSet, ψ (f₀.mapEdge e₀) = ψ (f₀.mapEdge f) := by
      intro f
      rcases eq_or_ne f e₀ with rfl | hf0; · rfl
      rcases eq_or_ne f e₁ with rfl | hf1; · exact hf₀_L
      by_cases hf_x12 : f.1 = s(edgeMax e₀.1, edgeMax e₁.1)
      · have hres := hmax f e₁ (by
          rw [hf_x12, edgeMax_mk, max_eq_right ((isLCherryEdges_iff.mp hlch).2).le])
        rw [hmap_f0, hmap_f0] at hres; exact hf₀_L.trans hres.symm
      by_cases hf_min : edgeMin f.1 = edgeMin e₀.1
      · have hres := hmin f e₀ hf_min; rw [hmap_f0, hmap_f0] at hres; exact hres.symm
      let br : TwoCherryBranchIdx F e₀ e₁ := ⟨OrderedEdge.ofEdgeSet f,
        by simp [hf0], by simp [hf1], by simp [hf_x12], by simp [hf_min]⟩
      let hSw := twoMonoCherriesBranch_isSCycleWith F e₀ e₁ hlch e₀' e₁' hrch k hk br
      let χ : (Bf br).coe.edgeSet → C := pullbackColoring (branchUnionEmb hψ₀ hBf br) ψ
      have hmap₀ : ∀ e' : F.edgeSet,
          χ ((hSw.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge e') = ψ (f₀.mapEdge e') :=
        fun e' => branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ br e'
      let φ := twoMonoCherriesBranchCopy F e₀ e₁ hlch e₀' e₁' hrch k hk br
      let e_start := twoCherryStart e₀ e₁ br.1
      obtain ⟨he_cases, _, _⟩ := twoCherryStart_spec hlch br.1
      obtain ⟨g0a, g0b, ⟨_, hg0a_eq, hg0b_eq⟩ | ⟨h0, _⟩,
          ha1, hb1, ha2, hb2, hx1, hy1, hx2, hy2⟩ :=
        two_hedge_spec hlch hrch hk br ⟨0, by omega⟩; swap; · exact absurd rfl h0
      have hmk : ∀ (i : Fin (2 * k + 1)) (g : F.edgeSet) {u v : TwoCherryBase W k},
          edgeMin g.1 ∈ twoK e₀ e₁ e₀' e₁' k i → edgeMax g.1 ∈ twoK e₀ e₁ e₀' e₁' k i →
          twoIota e₀ e₁ e₀' e₁' k br i (edgeMin g.1) = u →
          twoIota e₀ e₁ e₀' e₁' k br i (edgeMax g.1) = v →
          Sym2.map (φ i) g.1 = s(extInl u, extInl v) := fun i g _ _ ha hb hx hy =>
        have hm := twoMono F e₀ e₁ hlch e₀' e₁' hrch k hk br i
        map_edge_eq_of_endpoints (φ i) g ((extCopyMap_of_mem hm ha).trans (congrArg extInl hx))
          ((extCopyMap_of_mem hm hb).trans (congrArg extInl hy))
      have hchain := scycle_forcing_chain (e_start := e_start) (f := br.1.toEdgeSet) (by omega)
        hSw (branchUnion_pullback_isHomogeneous hψ₀ hBf hhom br)
        (by rw [← hg0a_eq]; exact hmk _ g0a ha1 hb1 hx1 hy1)
        (by dsimp only [e_start]
            rw [← hg0b_eq, ← two_cyclicSucc_zero (i := ⟨0, by omega⟩) (by omega) rfl]
            exact hmk _ g0b ha2 hb2 hx2 hy2)
        (fun i hi1 => by
          obtain ⟨g₁', g₂', hpair, h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩ :=
            two_hedge_spec hlch hrch hk br i
          have hcol12 : χ ((hSw.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge g₁') =
              χ ((hSw.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge g₂') := by
            rcases hpair with ⟨hi0, _⟩ | ⟨_, ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩⟩
            · exact absurd hi0 (by omega)
            all_goals rw [hg1, hg2, hmap₀, hmap₀]
            exacts [hf₀_L, hf₀_L.symm, hf₀_R, hf₀_R.symm]
          exact ⟨g₁', g₂', hcol12, hmk i g₁' h1a h1b hi1a hi1b, hmk i g₂' h2a h2b hi2a hi2b⟩)
      dsimp only [χ, e_start] at hmap₀ hchain
      rw [hmap₀ _, hmap₀ br.1.toEdgeSet, OrderedEdge.toEdgeSet_ofEdgeSet] at hchain
      rcases he_cases with hse | hse <;> rw [hse] at hchain
      exacts [hchain, hf₀_L.trans hchain]
    intro a b; rw [hmap_f0 a, hmap_f0 b]; exact (hcol a).symm.trans (hcol b)
  exact fun g hg => isMonochromatic_pullback_of_isHomogeneous hhom hf₀ hmono₀ hg

/-- `n`-conformity of the alternating two-monochromatic-cherries system
(`lemma:two-mono-cherries` Part 2). -/
theorem twoMonoCherriesSystem_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₀ e₁ : F.edgeSet) (hlch : IsLCherryEdges e₀ e₁)
    (e₀' e₁' : F.edgeSet) (hrch : IsRCherryEdges e₀' e₁') (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (hbound : max (5 : ℕ∞)
      (max (min (F.eoddGirth + 1) ((2 * n + 2 : ℕ) : ℕ∞)) ((n + 3 : ℕ) : ℕ∞)) ≤ k) :
    IsConform F (twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk).coe
      (copySet (twoMonoCherriesSystemGraph F e₀ e₁ hlch e₀' e₁' hrch k hk) F
        (twoMonoCherriesSystemCopies F e₀ e₁ hlch e₀' e₁' hrch k hk)) n := by
  have : Finite (TwoCherryBranchIdx F e₀ e₁) := Subtype.finite
  have : Finite (Fin (k - 1))ᵒᵈ := Finite.of_equiv (Fin (k - 1)) OrderDual.toDual
  have : Finite (W ⊕ₗ Fin (k - 1)) := Finite.of_equiv (W ⊕ Fin (k - 1)) toLex
  have : Finite (TwoCherryBase W k) := Finite.of_equiv _ toLex
  have : Finite (Fin (2 * k + 1) ×ₗ W) := Finite.of_equiv _ toLex
  have : Finite (ExtVert (TwoCherryBase W k) (Fin (2 * k + 1)) W) := Finite.of_equiv _ toLex
  have h5 : 5 ≤ k := ENat.natCast_le_natCast.mp ((le_max_left _ _).trans hbound)
  have hn3 : n + 3 ≤ k :=
    ENat.natCast_le_natCast.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hbound))
  have hl_bound : max (10 : ℕ∞)
      (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞)) ((2 * n + 6 : ℕ) : ℕ∞)) ≤
        ((2 * k + 1 : ℕ) : ℕ∞) := by
    refine max_le (show ((10 : ℕ) : ℕ∞) ≤ _ from ENat.natCast_le_natCast.mpr (by omega))
      (max_le ?_ (ENat.natCast_le_natCast.mpr (by omega)))
    rcases min_le_iff.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hbound)) with h1 | h2
    · refine (min_le_left _ _).trans ?_
      by_cases htop : F.eoddGirth = ⊤; · rw [htop] at h1; simp at h1
      have hg : (F.eoddGirth.toNat : ℕ∞) = F.eoddGirth := ENat.natCast_toNat htop
      rw [← hg] at h1 ⊢
      have hg1 : F.eoddGirth.toNat + 1 ≤ k :=
        ENat.natCast_le_natCast.mp (by simpa [Nat.cast_add] using h1)
      simpa [Nat.cast_add, Nat.cast_mul] using (ENat.natCast_le_natCast.mpr (by omega) :
        ((2 * F.eoddGirth.toNat + 2 : ℕ) : ℕ∞) ≤ ((2 * k + 1 : ℕ) : ℕ∞))
    · have h2' : 2 * n + 2 ≤ k := ENat.natCast_le_natCast.mp h2
      exact (min_le_right _ _).trans (ENat.natCast_le_natCast.mpr (by omega))
  exact branchUnion_isConform (fun _ => ⟨⟨0, by omega⟩, rfl⟩)
    (fun br _ ⟨i, hi⟩ => hi ▸
      (twoMonoCherriesBranch_isSCycleWith F e₀ e₁ hlch e₀' e₁' hrch k hk br).ind_copy i)
    (fun br => isConform_of_isSCycleWith n
      (twoMonoCherriesBranch_isSCycleWith F e₀ e₁ hlch e₀' e₁' hrch k hk br) hl_bound)

end TwoMonoCherriesProofs

end Papers.arxiv_2606_16955
