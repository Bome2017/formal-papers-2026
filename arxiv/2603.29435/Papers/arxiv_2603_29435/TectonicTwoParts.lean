module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29435.Tectonic
import Mathlib.Tactic.NormNum

/-!
# The K ≤ 2 Tectonic Proof of Bessenrodt's Bijection

This module formalizes §3.3 of *On the combinatorics of the refined 1-leg DT/PT correspondence*,
giving an explicit, constructive hook-type-preserving bijection
`ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ` for every Young diagram `μ` with at most two
distinct parts (`numDistinctParts μ ≤ 2`) under standard Lean axioms, using the tectonic
dissection and π-rotation construction of §3.3 rather than corner-removal fiber counting.

## Main declarations

* `bessenrodtEquivZero`, `bessenrodtEquivOne`: explicit `K = 0` and `K = 1` (single rectangle with
  π-rotation of the overlapping copy) hook-type-preserving equivalences.
* `bessenrodtEquivThick`, `bessenrodtEquivSemithick`: explicit piecewise tectonic dissection and
  π-rotation equivalences for Case II (`x₁ ≤ x₀ ∧ y₁ ≤ y₀`) and Case III (`x₁ ≤ x₀ ∧ y₀ ≤ y₁`)
  with `K = 2`.
* `bessenrodtEquivOfNumDistinctPartsLeTwo`, `bessenrodtEquivOfNumDistinctPartsLeTwo_hookType`:
  unified constructive hook-type-preserving bijection for all `μ` with `numDistinctParts μ ≤ 2`.
* `figThickDiagram`, `example_fig_thick`, `figSemithickDiagram`, `example_fig_semithick`:
  explicit verification on `(19^9, 13^4)` (`fig:thick`) and `(14^2, 10^3)` (`fig:semithick`).
* `twoParts_strict_case_boundary_counterexample`, `figSemithick_drawing5_lit_counterexample`:
  concrete Lean witnesses for the omitted boundary equalities (`x₀ = x₁ ∨ y₀ = y₁`, witnessed by
  `(4, 2)`) and the literal Drawing 5 TikZ overlap in `fig:semithick` (`66 ≠ 58` cells).

## Source correspondence

* §3.3, `K = 0, 1`: `bessenrodtEquivZero`, `bessenrodtEquivOne`.
* §3.3, Case I–III (`K = 2`) and Figures `fig:thick`, `fig:semithick`: `bessenrodtEquivThick`,
  `bessenrodtEquivSemithick`, `bessenrodtEquivOfNumDistinctPartsLeTwo`, `example_fig_thick`,
  `example_fig_semithick`.

## Formalization Notes

* §3.3 (`main.tex:627–631, 635, 766`): the Case I–III trichotomy is stated with strict
  inequalities, omitting boundary equalities such as `(4, 2)` (`x₀ = x₁ = 2, y₀ = y₁ = 1`,
  witnessed by `twoParts_strict_case_boundary_counterexample`); the formalization covers all weak
  inequalities `≤`.
* §3.3, `fig:semithick` Drawing 5 (`main.tex:826, 830`): the literal TikZ placement of the green
  rectangle `P_2` at `{4, 0}` with height `3` overlaps `A` at `{4, 0}` on `[4, 8) × [0, 2)` and
  has total box area `66 ≠ 58` (`figSemithick_drawing5_lit_counterexample`).
-/

public section

namespace Papers.arxiv_2603_29435

private def mkExt (μ : YoungDiagram) (c : ℕ × ℕ) (hc : c ∉ μ) : ExternalCell μ := ⟨c, hc⟩

private def mkInt (μ : YoungDiagram) (c : ℕ × ℕ) (hc : c ∈ μ) : InternalCell μ := ⟨c, hc⟩

private theorem mkExt_val (μ : YoungDiagram) (c : ℕ × ℕ) (hc : c ∉ μ) :
    (mkExt μ c hc).1 = c := rfl

private theorem mkInt_val (μ : YoungDiagram) (c : ℕ × ℕ) (hc : c ∈ μ) :
    (mkInt μ c hc).1 = c := rfl

private theorem extCell_ext {μ : YoungDiagram} {x y : ExternalCell μ} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

private theorem intCell_ext {μ : YoungDiagram} {x y : InternalCell μ} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

private theorem extHookType_eq (μ : YoungDiagram) (x : ExternalCell μ) :
    extHookType μ x = (extArmLength μ x.1, extLegLength μ x.1) := rfl

private theorem intHookType_eq (μ : YoungDiagram) (x : InternalCell μ) :
    intHookType μ x = (μ.armLength x.1, μ.legLength x.1) := rfl

private def sumVal {μ : YoungDiagram} : ExternalCell ⊥ ⊕ InternalCell μ → (ℕ × ℕ) ⊕ (ℕ × ℕ)
  | Sum.inl c => Sum.inl c.1
  | Sum.inr c => Sum.inr c.1

private theorem sumVal_inl {μ : YoungDiagram} (c : ExternalCell ⊥) :
    sumVal (μ := μ) (Sum.inl c) = Sum.inl c.1 := rfl

private theorem sumVal_inr {μ : YoungDiagram} (c : InternalCell μ) :
    sumVal (μ := μ) (Sum.inr c) = Sum.inr c.1 := rfl

/-! ### `K = 0` and `K = 1` Constructive Tectonic Bijections -/

/-- `K = 0`: Bessenrodt bijection for the empty Young diagram (`numDistinctParts μ = 0`). -/
def bessenrodtEquivZero {μ : YoungDiagram} (hμ : numDistinctParts μ = 0) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ where
  toFun c := Sum.inl (mkExt ⊥ c.1 (YoungDiagram.notMem_bot c.1))
  invFun x := match x with
    | Sum.inl c => mkExt μ c.1 ((numDistinctParts_eq_zero_iff.mp hμ) ▸ c.2)
    | Sum.inr c =>
        absurd ((numDistinctParts_eq_zero_iff.mp hμ) ▸ c.2) (YoungDiagram.notMem_bot c.1)
  left_inv _ := rfl
  right_inv x := match x with
    | Sum.inl _ => rfl
    | Sum.inr c =>
        absurd ((numDistinctParts_eq_zero_iff.mp hμ) ▸ c.2) (YoungDiagram.notMem_bot c.1)

theorem bessenrodtEquivZero_hookType {μ : YoungDiagram} (hμ : numDistinctParts μ = 0)
    (x : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (bessenrodtEquivZero hμ x) = extHookType μ x := by
  have hbot : μ = ⊥ := numDistinctParts_eq_zero_iff.mp hμ
  subst hbot
  rfl

private theorem numDistinctParts_eq_one_spec {μ : YoungDiagram} (hμ : numDistinctParts μ = 1) :
    0 < μ.rowLen 0 ∧ 0 < μ.colLen 0 ∧
    (∀ b, μ.rowLen b = if b < μ.colLen 0 then μ.rowLen 0 else 0) ∧
    (∀ a, μ.colLen a = if a < μ.rowLen 0 then μ.colLen 0 else 0) := by
  let i₀ : Fin (numDistinctParts μ + 1) := ⟨0, by omega⟩
  let j₀ : Fin (numDistinctParts μ + 1) := ⟨0, by omega⟩
  have hcol0 : 0 < μ.colLen 0 := by
    by_contra h0; have : μ.colLen 0 = 0 := by omega
    have hbot : μ = ⊥ := by
      ext ⟨i, j⟩
      exact ⟨fun hc ↦ absurd (YoungDiagram.lt_colLen_zero_of_mem hc) (by omega),
        fun hc ↦ absurd hc (YoungDiagram.notMem_bot _)⟩
    have := numDistinctParts_eq_zero_iff.mpr hbot; omega
  have hrow0 : 0 < μ.rowLen 0 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol0)
  have hbc1 : boundaryCol μ 1 = μ.rowLen 0 := by
    simpa [hμ] using boundaryCol_numDistinctParts μ
  have hbr1 : boundaryRow μ 1 = μ.colLen 0 := by
    simpa [hμ] using boundaryRow_numDistinctParts μ
  have hrow : ∀ b, μ.rowLen b = if b < μ.colLen 0 then μ.rowLen 0 else 0 := fun b ↦ by
    split_ifs with hb
    · have hmem : (b, 0) ∈ plateLatticeCells μ i₀ j₀ := by
        rw [mem_plateLatticeCells]; simp [i₀, j₀, hμ, hbc1, hbr1, hrow0, hb]
      simpa [j₀, hμ, hbc1] using rowLen_of_mem_plateLatticeCells hmem
    · exact μ.rowLen_eq_zero_of_colLen_le (not_lt.mp hb)
  have hcol : ∀ a, μ.colLen a = if a < μ.rowLen 0 then μ.colLen 0 else 0 := fun a ↦ by
    rw [YoungDiagram.colLen, Nat.find_eq_iff]
    split_ifs with ha
    · refine ⟨?_, fun n hn ↦ ?_⟩
      · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow,
          ite_eq_right (lt_irrefl _)]
        exact Nat.not_lt_zero _
      · rw [not_not, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow, ite_eq_left hn]
        exact ha
    · refine ⟨?_, fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow]
      split_ifs; omega
  exact ⟨hrow0, hcol0, hrow, hcol⟩

private def oneFwdCoord (h w b a : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  if b < h then Sum.inl (b, a - w)
  else if a < w then
    if b < 2 * h then Sum.inr (2 * h - 1 - b, w - 1 - a)
    else Sum.inl (b - h, a)
  else Sum.inl (b, a)

private def oneInvInlCoord (h w v u : ℕ) : ℕ × ℕ :=
  if v < h then (v, u + w)
  else if u < w then (v + h, u)
  else (v, u)

private theorem oneFwd_left_inv_coord {h w b a : ℕ} (hnc : h ≤ b ∨ w ≤ a) :
    Sum.elim (oneInvInlCoord h w).uncurry
      (fun p : ℕ × ℕ ↦ (2 * h - 1 - p.1, w - 1 - p.2))
      (oneFwdCoord h w b a) = (b, a) := by
  dsimp only [oneFwdCoord]
  split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair]
  all_goals
    first
    | (dsimp only [oneInvInlCoord]; split_ifs <;> ext <;> omega)
    | (ext <;> omega)

private theorem oneFwd_right_inv_inl_coord {h w : ℕ} (_hh : 0 < h) (_hw : 0 < w) (v u : ℕ) :
    let p := oneInvInlCoord h w v u
    oneFwdCoord h w p.1 p.2 = Sum.inl (v, u) := by
  dsimp only [oneInvInlCoord]
  split_ifs <;> dsimp only [oneFwdCoord]
  · rw [ite_eq_left (by omega)]; congr 1; ext <;> omega
  · split_ifs <;> first | (exfalso; omega) | (congr 1; ext <;> omega)
  · split_ifs; rfl

private theorem oneFwdCoord_mem {μ : YoungDiagram} (hμ : numDistinctParts μ = 1)
    {b a : ℕ} {p : ℕ × ℕ}
    (hp : oneFwdCoord (μ.colLen 0) (μ.rowLen 0) b a = Sum.inr p) : p ∈ μ := by
  have ⟨_, _, hrow, _⟩ := numDistinctParts_eq_one_spec hμ
  dsimp only [oneFwdCoord] at hp
  split_ifs at hp
  obtain rfl := Sum.inr.inj hp
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rw [hrow (2 * μ.colLen 0 - 1 - b), ite_eq_left (by omega)]
  omega

private def oneFwd {μ : YoungDiagram} (hμ : numDistinctParts μ = 1) (c : ExternalCell μ) :
    ExternalCell ⊥ ⊕ InternalCell μ :=
  match hp : oneFwdCoord (μ.colLen 0) (μ.rowLen 0) c.1.1 c.1.2 with
  | Sum.inl p => Sum.inl (mkExt ⊥ p (YoungDiagram.notMem_bot p))
  | Sum.inr p => Sum.inr (mkInt μ p (oneFwdCoord_mem hμ hp))

private theorem oneFwd_val {μ : YoungDiagram} (hμ : numDistinctParts μ = 1) (c : ExternalCell μ) :
    sumVal (oneFwd hμ c) = oneFwdCoord (μ.colLen 0) (μ.rowLen 0) c.1.1 c.1.2 := by
  dsimp only [oneFwd]
  split
  · next p hp => rw [sumVal_inl, mkExt_val, hp]
  · next p hp => rw [sumVal_inr, mkInt_val, hp]

private theorem oneInvInlCoord_notMem {μ : YoungDiagram} (hμ : numDistinctParts μ = 1)
    (v u : ℕ) : oneInvInlCoord (μ.colLen 0) (μ.rowLen 0) v u ∉ μ := by
  have ⟨_, _, hrow, _⟩ := numDistinctParts_eq_one_spec hμ
  dsimp only [oneInvInlCoord]
  rw [YoungDiagram.mem_iff_lt_rowLen]
  split_ifs with hv hu
  · dsimp only; rw [hrow v, ite_eq_left hv]; omega
  · dsimp only; rw [hrow (v + μ.colLen 0), ite_eq_right (by omega)]; omega
  · dsimp only; rw [hrow v]; split_ifs; omega

private theorem oneInvInrCoord_notMem {μ : YoungDiagram} (hμ : numDistinctParts μ = 1)
    {b' a' : ℕ} (hb' : (b', a') ∈ μ) :
    (2 * μ.colLen 0 - 1 - b', μ.rowLen 0 - 1 - a') ∉ μ := by
  have ⟨_, _, hrow, _⟩ := numDistinctParts_eq_one_spec hμ
  rw [YoungDiagram.mem_iff_lt_rowLen, hrow b'] at hb'
  have hb'_lt : b' < μ.colLen 0 := by split_ifs at hb' <;> omega
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rw [hrow (2 * μ.colLen 0 - 1 - b'), ite_eq_right (by omega)]
  exact Nat.not_lt_zero _

private def oneInv {μ : YoungDiagram} (hμ : numDistinctParts μ = 1)
    (x : ExternalCell ⊥ ⊕ InternalCell μ) : ExternalCell μ :=
  match x with
  | Sum.inl c => mkExt μ (oneInvInlCoord (μ.colLen 0) (μ.rowLen 0) c.1.1 c.1.2)
      (oneInvInlCoord_notMem hμ c.1.1 c.1.2)
  | Sum.inr c => mkExt μ (2 * μ.colLen 0 - 1 - c.1.1, μ.rowLen 0 - 1 - c.1.2)
      (oneInvInrCoord_notMem hμ c.2)

/-- `K = 1`: Bessenrodt bijection for a single-rectangle Young diagram
(`numDistinctParts μ = 1`), sliding the lower plate by `y₀` and rotating the overlapping
`y₀ × x₀` rectangle by π into `InternalCell μ`. -/
def bessenrodtEquivOne {μ : YoungDiagram} (hμ : numDistinctParts μ = 1) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ where
  toFun := oneFwd hμ
  invFun := oneInv hμ
  left_inv c := by
    have ⟨_, _, hrow, _⟩ := numDistinctParts_eq_one_spec hμ
    have hnc : μ.colLen 0 ≤ c.1.1 ∨ μ.rowLen 0 ≤ c.1.2 := by
      have hc : (c.1.1, c.1.2) ∉ μ := c.2
      rw [YoungDiagram.mem_iff_lt_rowLen, hrow] at hc
      split_ifs at hc <;> omega
    have hinv_val : ∀ y : ExternalCell ⊥ ⊕ InternalCell μ,
        (oneInv hμ y).1 = Sum.elim (oneInvInlCoord (μ.colLen 0) (μ.rowLen 0)).uncurry
          (fun p : ℕ × ℕ ↦ (2 * μ.colLen 0 - 1 - p.1, μ.rowLen 0 - 1 - p.2))
          (sumVal y) := by
      rintro (y | y)
      · exact mkExt_val _ _ _
      · exact mkExt_val _ _ _
    apply extCell_ext
    rw [hinv_val, oneFwd_val]
    exact oneFwd_left_inv_coord hnc
  right_inv y := by
    have ⟨hw, hh, hrow, _⟩ := numDistinctParts_eq_one_spec hμ
    rcases y with c | c
    · have hcoord := oneFwd_right_inv_inl_coord hh hw c.1.1 c.1.2
      have hval := oneFwd_val hμ (oneInv hμ (Sum.inl c))
      have hinl : (oneInv hμ (Sum.inl c)).1 =
          oneInvInlCoord (μ.colLen 0) (μ.rowLen 0) c.1.1 c.1.2 := mkExt_val _ _ _
      rw [hinl, hcoord] at hval
      cases hp : oneFwd hμ (oneInv hμ (Sum.inl c)) with
      | inl p =>
          rw [hp, sumVal_inl] at hval
          exact congrArg Sum.inl (extCell_ext (Sum.inl.inj hval))
      | inr p => rw [hp, sumVal_inr] at hval; cases hval
    · have hc : (c.1.1, c.1.2) ∈ μ := c.2
      rw [YoungDiagram.mem_iff_lt_rowLen, hrow] at hc
      have hb'_lt : c.1.1 < μ.colLen 0 := by split_ifs at hc <;> omega
      have ha'_lt : c.1.2 < μ.rowLen 0 := by rw [ite_eq_left hb'_lt] at hc; exact hc
      have hcoord : oneFwdCoord (μ.colLen 0) (μ.rowLen 0)
          (2 * μ.colLen 0 - 1 - c.1.1) (μ.rowLen 0 - 1 - c.1.2) = Sum.inr c.1 := by
        dsimp only [oneFwdCoord]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        congr 1; ext <;> omega
      have hval := oneFwd_val hμ (oneInv hμ (Sum.inr c))
      have hinr : (oneInv hμ (Sum.inr c)).1 =
          (2 * μ.colLen 0 - 1 - c.1.1, μ.rowLen 0 - 1 - c.1.2) := mkExt_val _ _ _
      rw [hinr, hcoord] at hval
      cases hp : oneFwd hμ (oneInv hμ (Sum.inr c)) with
      | inl p => rw [hp, sumVal_inl] at hval; cases hval
      | inr p =>
          rw [hp, sumVal_inr] at hval
          exact congrArg Sum.inr (intCell_ext (Sum.inr.inj hval))

theorem bessenrodtEquivOne_hookType {μ : YoungDiagram} (hμ : numDistinctParts μ = 1)
    (x : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (bessenrodtEquivOne hμ x) = extHookType μ x := by
  have ⟨_hw, _hh, hrow, hcol⟩ := numDistinctParts_eq_one_spec hμ
  have hnc : μ.colLen 0 ≤ x.1.1 ∨ μ.rowLen 0 ≤ x.1.2 := by
    have hc : (x.1.1, x.1.2) ∉ μ := x.2
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow] at hc; split_ifs at hc <;> omega
  dsimp only [bessenrodtEquivOne, Equiv.coe_fn_mk, oneFwd]
  split
  next p hp =>
    rw [Sum.elim_inl, extHookType_bot, mkExt_val, extHookType_eq, extArmLength_eq, extLegLength_eq,
      hrow x.1.1, hcol x.1.2]
    dsimp only [oneFwdCoord] at hp
    split_ifs at hp <;> obtain rfl := Sum.inl.inj hp <;> split_ifs <;> ext <;> dsimp only <;> omega
  next p hp =>
    rw [Sum.elim_inr, intHookType_eq, mkInt_val, YoungDiagram.armLength_def,
      YoungDiagram.legLength_def, extHookType_eq, extArmLength_eq, extLegLength_eq]
    dsimp only [oneFwdCoord] at hp
    split_ifs at hp
    obtain rfl := Sum.inr.inj hp
    dsimp only
    rw [hrow (2 * μ.colLen 0 - 1 - x.1.1), hcol (μ.rowLen 0 - 1 - x.1.2), hrow x.1.1, hcol x.1.2,
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    ext <;> dsimp only <;> omega

/-! ### `K = 2` Characterization and Membership Helpers -/

private structure TwoPartsSpec (μ : YoungDiagram) where
  x₀ : ℕ
  x₁ : ℕ
  y₀ : ℕ
  y₁ : ℕ
  hx₀ : 0 < x₀
  hx₁ : 0 < x₁
  hy₀ : 0 < y₀
  hy₁ : 0 < y₁
  rowLen_eq : ∀ b, μ.rowLen b = if b < y₀ then x₀ + x₁ else if b < y₀ + y₁ then x₀ else 0
  colLen_eq : ∀ a, μ.colLen a = if a < x₀ then y₀ + y₁ else if a < x₀ + x₁ then y₀ else 0

private def twoPartsSpecOfEq {μ : YoungDiagram} (hμ : numDistinctParts μ = 2) :
    TwoPartsSpec μ :=
  let i₀ : Fin (numDistinctParts μ) := ⟨0, by omega⟩
  let i₁ : Fin (numDistinctParts μ) := ⟨1, by omega⟩
  let x₀ := tileWidth μ i₀
  let x₁ := tileWidth μ i₁
  let y₀ := tileHeight μ i₀
  let y₁ := tileHeight μ i₁
  have hx₀ : 0 < x₀ := tileWidth_pos i₀
  have hx₁ : 0 < x₁ := tileWidth_pos i₁
  have hy₀ : 0 < y₀ := tileHeight_pos i₀
  have hy₁ : 0 < y₁ := tileHeight_pos i₁
  have hbc1 : boundaryCol μ 1 = x₀ := by simp [x₀, i₀, tileWidth_def]
  have hbc2 : boundaryCol μ 2 = x₀ + x₁ := by
    have htw1 : x₁ = boundaryCol μ 2 - x₀ := by
      simpa [x₁, i₁, hbc1] using tileWidth_def μ i₁
    have hle : boundaryCol μ 1 ≤ boundaryCol μ 2 :=
      boundaryCol_le_boundaryCol (by omega) (by omega)
    rw [hbc1] at hle; omega
  have hbr1 : boundaryRow μ 1 = y₀ := by
    simp [y₀, i₀, boundaryRow_succ (show 0 < numDistinctParts μ by omega)]
  have hbr2 : boundaryRow μ 2 = y₀ + y₁ := by
    simp [y₁, i₁, boundaryRow_succ (show 1 < numDistinctParts μ by omega), hbr1]
  have hrow : ∀ b, μ.rowLen b = if b < y₀ then x₀ + x₁ else if b < y₀ + y₁ then x₀ else 0 :=
    fun b ↦ by
      split_ifs with h1 h2
      · have hc : (b, 0) ∈ plateLatticeCells μ ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          rw [mem_plateLatticeCells]; simp [hμ, hbc1, hbr1, hx₀, h1]
        simpa [hμ, hbc2] using rowLen_of_mem_plateLatticeCells hc
      · have hc : (b, 0) ∈ plateLatticeCells μ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          rw [mem_plateLatticeCells]; simp [hμ, hbc1, hbr1, hbr2, hx₀, show y₀ ≤ b by omega, h2]
        simpa [hμ, hbc1] using rowLen_of_mem_plateLatticeCells hc
      · exact μ.rowLen_eq_zero_of_colLen_le
          ((boundaryRow_numDistinctParts μ).symm ▸ hμ ▸ hbr2 ▸ not_lt.mp h2)
  have hcol : ∀ a, μ.colLen a = if a < x₀ then y₀ + y₁ else if a < x₀ + x₁ then y₀ else 0 :=
    fun a ↦ by
      rw [YoungDiagram.colLen, Nat.find_eq_iff]
      split_ifs with h1 h2
      · refine ⟨?_, fun n hn ↦ ?_⟩
        · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow,
            ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]; exact Nat.not_lt_zero _
        · rw [not_not, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow]
          split_ifs <;> omega
      · refine ⟨?_, fun n hn ↦ ?_⟩
        · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow,
            ite_eq_right (lt_irrefl _), ite_eq_left (by omega)]; exact h1
        · rw [not_not, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow,
            ite_eq_left hn]
          exact h2
      · refine ⟨?_, fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hrow, ite_eq_left hy₀]
        exact h2
  ⟨x₀, x₁, y₀, y₁, hx₀, hx₁, hy₀, hy₁, hrow, hcol⟩

private abbrev twoPartsSpecTranspose {μ : YoungDiagram} (s : TwoPartsSpec μ) :
    TwoPartsSpec μ.transpose :=
  { x₀ := s.y₀
    x₁ := s.y₁
    y₀ := s.x₀
    y₁ := s.x₁
    hx₀ := s.hy₀
    hx₁ := s.hy₁
    hy₀ := s.hx₀
    hy₁ := s.hx₁
    rowLen_eq := fun b ↦ by rw [YoungDiagram.rowLen_transpose, s.colLen_eq]
    colLen_eq := fun a ↦ by rw [YoungDiagram.colLen_transpose, s.rowLen_eq] }

private theorem mem_twoParts_top {μ : YoungDiagram} (s : TwoPartsSpec μ) {b a : ℕ}
    (hb : b < s.y₀) (ha : a < s.x₀ + s.x₁) : (b, a) ∈ μ := by
  rw [YoungDiagram.mem_iff_lt_rowLen, s.rowLen_eq, ite_eq_left hb]; exact ha

private theorem mem_twoParts_left {μ : YoungDiagram} (s : TwoPartsSpec μ) {b a : ℕ}
    (hb : b < s.y₀ + s.y₁) (ha : a < s.x₀) : (b, a) ∈ μ := by
  rw [YoungDiagram.mem_iff_lt_rowLen, s.rowLen_eq]; split_ifs <;> omega

private theorem notMem_twoParts {μ : YoungDiagram} (s : TwoPartsSpec μ) {b a : ℕ}
    (h1 : s.y₀ ≤ b ∨ s.x₀ + s.x₁ ≤ a) (h2 : s.y₀ + s.y₁ ≤ b ∨ s.x₀ ≤ a) : (b, a) ∉ μ := by
  rw [YoungDiagram.mem_iff_lt_rowLen, s.rowLen_eq]; split_ifs <;> omega

private theorem mem_twoParts_iff {μ : YoungDiagram} (s : TwoPartsSpec μ) {b a : ℕ} :
    (b, a) ∈ μ ↔ (b < s.y₀ ∧ a < s.x₀ + s.x₁) ∨ (b < s.y₀ + s.y₁ ∧ a < s.x₀) := by
  rw [YoungDiagram.mem_iff_lt_rowLen, s.rowLen_eq]; split_ifs <;> omega

private theorem notMem_twoParts_iff {μ : YoungDiagram} (s : TwoPartsSpec μ) {b a : ℕ} :
    (b, a) ∉ μ ↔ (s.y₀ ≤ b ∨ s.x₀ + s.x₁ ≤ a) ∧ (s.y₀ + s.y₁ ≤ b ∨ s.x₀ ≤ a) := by
  rw [mem_twoParts_iff s]; omega

private theorem isThinPartition_of_twoPartsSpec {μ : YoungDiagram} (hμ : numDistinctParts μ = 2)
    (h : tileWidth μ ⟨0, by omega⟩ ≤ tileWidth μ ⟨1, by omega⟩ ∧
      tileHeight μ ⟨0, by omega⟩ ≤ tileHeight μ ⟨1, by omega⟩) :
    IsThinPartition μ := by
  rw [isThinPartition_iff_boundary]
  intro n hn
  have hn0 : n = 0 := by omega
  subst hn0
  have hbc1 : boundaryCol μ 1 = tileWidth μ ⟨0, by omega⟩ := by simp [tileWidth_def]
  have hbr1 : boundaryRow μ 1 = tileHeight μ ⟨0, by omega⟩ := by
    simp [boundaryRow_succ (show 0 < numDistinctParts μ by omega)]
  rw [hbc1, hbr1]
  exact h

/-! ### Case II (`x₁ ≤ x₀ ∧ y₁ ≤ y₀`): Thick Partition Tectonic Bijection -/

private def thickFwdCoord (x₀ x₁ y₀ y₁ b a : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  if a < x₀ then
    if b - (y₀ + y₁) < y₀ then
      if a < x₁ then Sum.inr (y₀ - 1 - (b - (y₀ + y₁)), x₀ + x₁ - 1 - a)
      else if b - (y₀ + y₁) < y₁ then
        Sum.inr (y₀ + y₁ - 1 - (b - (y₀ + y₁)), x₀ - 1 - a)
      else Sum.inr (y₀ + y₁ - 1 - (b - (y₀ + y₁)), x₀ + x₁ - 1 - a)
    else Sum.inl (b - (y₀ + y₁), a)
  else if a < x₀ + x₁ then
    if b < y₀ + y₁ then Sum.inr (y₀ + y₁ - 1 - (b - y₀), x₀ - 1 - (a - x₀))
    else if b - y₀ < y₀ then Sum.inr (y₀ + y₁ - 1 - (b - y₀), x₀ + x₁ - 1 - a)
    else Sum.inl (b - y₀, a)
  else if b < y₀ then Sum.inl (b, a - (x₀ + x₁))
  else if b < y₀ + y₁ then
    if a - x₀ < x₀ + x₁ then Sum.inr (y₀ + y₁ - 1 - b, x₀ + x₁ - 1 - (a - x₀))
    else Sum.inl (b, a - x₀)
  else Sum.inl (b, a)

private def thickInvInlCoord (x₀ x₁ y₀ y₁ v u : ℕ) : ℕ × ℕ :=
  if v < y₀ then (v, u + x₀ + x₁)
  else if v < y₀ + y₁ then
    if u < x₀ then (v + y₀ + y₁, u)
    else if u < x₀ + x₁ then (v + y₀, u)
    else (v, u + x₀)
  else if u < x₀ then (v + y₀ + y₁, u)
  else if u < x₀ + x₁ then (v + y₀, u)
  else (v, u)

private def thickInvInrCoord (x₀ x₁ y₀ y₁ b' a' : ℕ) : ℕ × ℕ :=
  if b' < y₀ then
    if a' < x₀ then
      if y₀ + y₁ - 1 - b' < y₀ then
        if x₀ + x₁ - 1 - a' < x₀ then (y₀ + y₁ - 1 - b' + y₀ + y₁, x₀ + x₁ - 1 - a')
        else (y₀ + y₁ - 1 - b' + y₀, x₀ + x₁ - 1 - a')
      else (y₀ + y₁ - 1 - b', x₀ + x₁ - 1 - a' + x₀)
    else (y₀ - 1 - b' + y₀ + y₁, x₀ + x₁ - 1 - a')
  else if x₀ - 1 - a' < x₁ then (y₀ + y₁ - 1 - b' + y₀, x₀ - 1 - a' + x₀)
  else (y₀ + y₁ - 1 - b' + y₀ + y₁, x₀ - 1 - a')

private theorem thickFwdCoord_mem {μ : YoungDiagram} (s : TwoPartsSpec μ) (hy : s.y₁ ≤ s.y₀)
    {b a : ℕ} (hc : (b, a) ∉ μ) {p : ℕ × ℕ}
    (hp : thickFwdCoord s.x₀ s.x₁ s.y₀ s.y₁ b a = Sum.inr p) : p ∈ μ := by
  have hx₀ := s.hx₀; have hx₁ := s.hx₁; have hy₀ := s.hy₀; have hy₁ := s.hy₁
  have hnc := (notMem_twoParts_iff s).mp hc
  dsimp only [thickFwdCoord] at hp
  split_ifs at hp <;> obtain rfl := Sum.inr.inj hp
  · exact mem_twoParts_top s (by omega) (by omega)
  · exact mem_twoParts_left s (by omega) (by omega)
  · exact mem_twoParts_top s (by omega) (by omega)
  · exact mem_twoParts_left s (by omega) (by omega)
  · exact mem_twoParts_top s (by omega) (by omega)
  · exact mem_twoParts_top s (by omega) (by omega)

private theorem thickInvInlCoord_notMem {μ : YoungDiagram} (s : TwoPartsSpec μ) (v u : ℕ) :
    thickInvInlCoord s.x₀ s.x₁ s.y₀ s.y₁ v u ∉ μ := by
  have hy₀ := s.hy₀; have hy₁ := s.hy₁
  dsimp only [thickInvInlCoord]
  split_ifs
  · exact notMem_twoParts s (Or.inr (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inr (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))

private theorem thickInvInrCoord_notMem {μ : YoungDiagram} (s : TwoPartsSpec μ)
    {b' a' : ℕ} (hb' : (b', a') ∈ μ) :
    thickInvInrCoord s.x₀ s.x₁ s.y₀ s.y₁ b' a' ∉ μ := by
  have hx₀ := s.hx₀; have hx₁ := s.hx₁; have hy₀ := s.hy₀; have hy₁ := s.hy₁
  have hmem := (mem_twoParts_iff s).mp hb'
  dsimp only [thickInvInrCoord]
  split_ifs
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inr (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))

private theorem thick_left_inv_coord (x₀ x₁ y₀ y₁ : ℕ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₀) (hy : y₁ ≤ y₀) {b a : ℕ}
    (h1 : y₀ ≤ b ∨ x₀ + x₁ ≤ a) (h2 : y₀ + y₁ ≤ b ∨ x₀ ≤ a) :
    Sum.elim (thickInvInlCoord x₀ x₁ y₀ y₁).uncurry (thickInvInrCoord x₀ x₁ y₀ y₁).uncurry
      (thickFwdCoord x₀ x₁ y₀ y₁ b a) = (b, a) := by
  dsimp only [thickFwdCoord]
  split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair]
  all_goals
    first
    | (dsimp only [thickInvInlCoord]; split_ifs <;> ext <;> omega)
    | (dsimp only [thickInvInrCoord]; split_ifs <;> ext <;> omega)

private theorem thick_right_inv_inl_coord (x₀ x₁ y₀ y₁ : ℕ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (_hy₀ : 0 < y₀) (_hy₁ : 0 < y₁) (hx : x₁ ≤ x₀) (hy : y₁ ≤ y₀) (v u : ℕ) :
    let p := thickInvInlCoord x₀ x₁ y₀ y₁ v u
    thickFwdCoord x₀ x₁ y₀ y₁ p.1 p.2 = Sum.inl (v, u) := by
  dsimp only [thickInvInlCoord]
  split_ifs
  all_goals
    dsimp only [thickFwdCoord]
    split_ifs
    all_goals first | rfl | (exfalso; omega) | (congr 1; ext <;> omega)

private theorem thick_right_inv_inr_coord (x₀ x₁ y₀ y₁ : ℕ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₀) (hy : y₁ ≤ y₀) {b' a' : ℕ}
    (hmem : (b' < y₀ ∧ a' < x₀ + x₁) ∨ (b' < y₀ + y₁ ∧ a' < x₀)) :
    let p := thickInvInrCoord x₀ x₁ y₀ y₁ b' a'
    thickFwdCoord x₀ x₁ y₀ y₁ p.1 p.2 = Sum.inr (b', a') := by
  dsimp only [thickInvInrCoord]
  split_ifs
  all_goals
    dsimp only [thickFwdCoord]
    split_ifs
    all_goals first | (exfalso; omega) | (congr 1; ext <;> omega)

private def thickFwd {μ : YoungDiagram} (s : TwoPartsSpec μ) (hy : s.y₁ ≤ s.y₀)
    (c : ExternalCell μ) : ExternalCell ⊥ ⊕ InternalCell μ :=
  match hp : thickFwdCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2 with
  | Sum.inl p => Sum.inl (mkExt ⊥ p (YoungDiagram.notMem_bot p))
  | Sum.inr p => Sum.inr (mkInt μ p (thickFwdCoord_mem s hy c.2 hp))

private theorem thickFwd_val {μ : YoungDiagram} (s : TwoPartsSpec μ) (hy : s.y₁ ≤ s.y₀)
    (c : ExternalCell μ) :
    sumVal (thickFwd s hy c) = thickFwdCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2 := by
  dsimp only [thickFwd]
  split
  · next p hp => rw [sumVal_inl, mkExt_val, hp]
  · next p hp => rw [sumVal_inr, mkInt_val, hp]

private def thickInv {μ : YoungDiagram} (s : TwoPartsSpec μ)
    (y : ExternalCell ⊥ ⊕ InternalCell μ) : ExternalCell μ :=
  match y with
  | Sum.inl c => mkExt μ (thickInvInlCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2)
      (thickInvInlCoord_notMem s c.1.1 c.1.2)
  | Sum.inr c => mkExt μ (thickInvInrCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2)
      (thickInvInrCoord_notMem s c.2)

private theorem thick_left_inv {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    (hy : s.y₁ ≤ s.y₀) (c : ExternalCell μ) : thickInv s (thickFwd s hy c) = c := by
  obtain ⟨h1, h2⟩ := (notMem_twoParts_iff s (b := c.1.1) (a := c.1.2)).mp c.2
  have hval : ∀ y : ExternalCell ⊥ ⊕ InternalCell μ,
      (thickInv s y).1 = Sum.elim (thickInvInlCoord s.x₀ s.x₁ s.y₀ s.y₁).uncurry
        (thickInvInrCoord s.x₀ s.x₁ s.y₀ s.y₁).uncurry (sumVal y) := by
    rintro (y | y)
    · exact mkExt_val _ _ _
    · exact mkExt_val _ _ _
  apply extCell_ext
  rw [hval, thickFwd_val]
  exact thick_left_inv_coord s.x₀ s.x₁ s.y₀ s.y₁ s.hx₀ s.hx₁ s.hy₀ s.hy₁ hx hy h1 h2

private theorem thick_right_inv {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    (hy : s.y₁ ≤ s.y₀) (y : ExternalCell ⊥ ⊕ InternalCell μ) :
    thickFwd s hy (thickInv s y) = y := by
  rcases y with c | c
  · have hcoord :=
      thick_right_inv_inl_coord s.x₀ s.x₁ s.y₀ s.y₁ s.hx₀ s.hx₁ s.hy₀ s.hy₁ hx hy c.1.1 c.1.2
    have hval := thickFwd_val s hy (thickInv s (Sum.inl c))
    have hinl : (thickInv s (Sum.inl c)).1 =
        thickInvInlCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2 := mkExt_val _ _ _
    rw [hinl, hcoord] at hval
    cases hp : thickFwd s hy (thickInv s (Sum.inl c)) with
    | inl p =>
        rw [hp, sumVal_inl] at hval
        exact congrArg Sum.inl (extCell_ext (Sum.inl.inj hval))
    | inr p => rw [hp, sumVal_inr] at hval; cases hval
  · have hmem := (mem_twoParts_iff s (b := c.1.1) (a := c.1.2)).mp c.2
    have hcoord :=
      thick_right_inv_inr_coord s.x₀ s.x₁ s.y₀ s.y₁ s.hx₀ s.hx₁ s.hy₀ s.hy₁ hx hy hmem
    have hval := thickFwd_val s hy (thickInv s (Sum.inr c))
    have hinr : (thickInv s (Sum.inr c)).1 =
        thickInvInrCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2 := mkExt_val _ _ _
    rw [hinr, hcoord] at hval
    cases hp : thickFwd s hy (thickInv s (Sum.inr c)) with
    | inl p => rw [hp, sumVal_inl] at hval; cases hval
    | inr p =>
        rw [hp, sumVal_inr] at hval
        exact congrArg Sum.inr (intCell_ext (Sum.inr.inj hval))

private theorem thick_hookType {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    (hy : s.y₁ ≤ s.y₀) (c : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (thickFwd s hy c) = extHookType μ c := by
  have hx₀ := s.hx₀; have hx₁ := s.hx₁; have hy₀ := s.hy₀; have hy₁ := s.hy₁
  have hnc := (notMem_twoParts_iff s (b := c.1.1) (a := c.1.2)).mp c.2
  dsimp only [thickFwd]
  split
  next p hp =>
    rw [Sum.elim_inl, extHookType_bot, mkExt_val, extHookType_eq, extArmLength_eq,
      extLegLength_eq, s.rowLen_eq, s.colLen_eq]
    dsimp only [thickFwdCoord] at hp
    split_ifs at hp
    all_goals obtain rfl := Sum.inl.inj hp; split_ifs <;> ext <;> dsimp only <;> omega
  next p hp =>
    rw [Sum.elim_inr, intHookType_eq, mkInt_val, YoungDiagram.armLength_def,
      YoungDiagram.legLength_def, extHookType_eq, extArmLength_eq, extLegLength_eq,
      s.rowLen_eq, s.colLen_eq, s.rowLen_eq, s.colLen_eq]
    dsimp only [thickFwdCoord] at hp
    split_ifs at hp
    all_goals obtain rfl := Sum.inr.inj hp; split_ifs <;> ext <;> dsimp only <;> omega

/-- Case II (`x₁ ≤ x₀ ∧ y₁ ≤ y₀`, including equality): explicit 8-piece tectonic dissection and
π-rotation bijection for `K = 2`. -/
def bessenrodtEquivThick {μ : YoungDiagram} (hμ : numDistinctParts μ = 2)
    (hx : tileWidth μ ⟨1, by omega⟩ ≤ tileWidth μ ⟨0, by omega⟩)
    (hy : tileHeight μ ⟨1, by omega⟩ ≤ tileHeight μ ⟨0, by omega⟩) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ where
  toFun := thickFwd (twoPartsSpecOfEq hμ) hy
  invFun := thickInv (twoPartsSpecOfEq hμ)
  left_inv := thick_left_inv (twoPartsSpecOfEq hμ) hx hy
  right_inv := thick_right_inv (twoPartsSpecOfEq hμ) hx hy

theorem bessenrodtEquivThick_hookType {μ : YoungDiagram} (hμ : numDistinctParts μ = 2)
    (hx : tileWidth μ ⟨1, by omega⟩ ≤ tileWidth μ ⟨0, by omega⟩)
    (hy : tileHeight μ ⟨1, by omega⟩ ≤ tileHeight μ ⟨0, by omega⟩)
    (c : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (bessenrodtEquivThick hμ hx hy c) =
      extHookType μ c :=
  thick_hookType (twoPartsSpecOfEq hμ) hx hy c

/-! ### Case III (`x₁ ≤ x₀ ∧ y₀ ≤ y₁`): Semithick Partition Tectonic Bijection -/

private def semithickFwdCoord (x₀ x₁ y₀ y₁ b a : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  if a < x₀ then
    if b - (y₀ + y₁) < y₀ then Sum.inr (y₀ + y₁ - 1 - (b - (y₀ + y₁)), x₀ - 1 - a)
    else Sum.inl (b - (y₀ + y₁), a)
  else if a < x₀ + x₁ then
    if b < y₀ + y₁ then
      if b - y₀ < y₀ then Sum.inr (y₀ - 1 - (b - y₀), x₀ + x₁ - 1 - (a - x₀))
      else Sum.inr (y₀ + y₁ - 1 - (b - y₀), x₀ - 1 - (a - x₀))
    else Sum.inl (b - y₀, a)
  else if b < y₀ then Sum.inl (b, a - (x₀ + x₁))
  else if b < y₀ + y₁ then
    if a - x₀ < x₀ ∧ b < y₁ then Sum.inr (y₀ + y₁ - 1 - b, x₀ - 1 - (a - x₀))
    else if a - x₀ < x₀ + x₁ ∧ y₁ ≤ b then Sum.inr (y₀ + y₁ - 1 - b, x₀ + x₁ - 1 - (a - x₀))
    else Sum.inl (b, a - x₀)
  else Sum.inl (b, a)

private def semithickInvInlCoord (x₀ x₁ y₀ y₁ v u : ℕ) : ℕ × ℕ :=
  if v < y₀ then (v, u + x₀ + x₁)
  else if v < y₁ then
    if u < x₀ then (v + y₀ + y₁, u) else (v, u + x₀)
  else if v < y₀ + y₁ then
    if u < x₀ then (v + y₀ + y₁, u)
    else if u < x₀ + x₁ then (v + y₀, u)
    else (v, u + x₀)
  else if u < x₀ then (v + y₀ + y₁, u)
  else if u < x₀ + x₁ then (v + y₀, u)
  else (v, u)

private def semithickInvInrCoord (x₀ x₁ y₀ y₁ b' a' : ℕ) : ℕ × ℕ :=
  if b' < y₀ then
    if a' < x₀ then (y₀ + y₁ - 1 - b', x₀ + x₁ - 1 - a' + x₀)
    else (y₀ - 1 - b' + y₀, x₀ + x₁ - 1 - a' + x₀)
  else if y₀ + y₁ - 1 - b' < y₀ then (y₀ + y₁ - 1 - b' + y₀ + y₁, x₀ - 1 - a')
  else if x₀ - 1 - a' < x₁ then (y₀ + y₁ - 1 - b' + y₀, x₀ - 1 - a' + x₀)
  else (y₀ + y₁ - 1 - b', x₀ - 1 - a' + x₀)

private theorem semithickFwdCoord_mem {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    {b a : ℕ} (hc : (b, a) ∉ μ) {p : ℕ × ℕ}
    (hp : semithickFwdCoord s.x₀ s.x₁ s.y₀ s.y₁ b a = Sum.inr p) : p ∈ μ := by
  have hx₀ := s.hx₀; have hx₁ := s.hx₁; have hy₀ := s.hy₀; have hy₁ := s.hy₁
  have hnc := (notMem_twoParts_iff s).mp hc
  dsimp only [semithickFwdCoord] at hp
  split_ifs at hp <;> obtain rfl := Sum.inr.inj hp
  · exact mem_twoParts_left s (by omega) (by omega)
  · exact mem_twoParts_top s (by omega) (by omega)
  · exact mem_twoParts_left s (by omega) (by omega)
  · exact mem_twoParts_left s (by omega) (by omega)
  · exact mem_twoParts_top s (by omega) (by omega)

private theorem semithickInvInlCoord_notMem {μ : YoungDiagram} (s : TwoPartsSpec μ) (v u : ℕ) :
    semithickInvInlCoord s.x₀ s.x₁ s.y₀ s.y₁ v u ∉ μ := by
  have hy₀ := s.hy₀; have hy₁ := s.hy₁
  dsimp only [semithickInvInlCoord]
  split_ifs
  · exact notMem_twoParts s (Or.inr (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))

private theorem semithickInvInrCoord_notMem {μ : YoungDiagram} (s : TwoPartsSpec μ)
    {b' a' : ℕ} (hb' : (b', a') ∈ μ) :
    semithickInvInrCoord s.x₀ s.x₁ s.y₀ s.y₁ b' a' ∉ μ := by
  have hx₀ := s.hx₀; have hx₁ := s.hx₁; have hy₀ := s.hy₀; have hy₁ := s.hy₁
  have hmem := (mem_twoParts_iff s).mp hb'
  dsimp only [semithickInvInrCoord]
  split_ifs
  · exact notMem_twoParts s (Or.inr (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inl (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inr (by omega))
  · exact notMem_twoParts s (Or.inl (by omega)) (Or.inr (by omega))

private theorem semithick_left_inv_coord (x₀ x₁ y₀ y₁ : ℕ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₀) (hy : y₀ ≤ y₁) {b a : ℕ}
    (h1 : y₀ ≤ b ∨ x₀ + x₁ ≤ a) (h2 : y₀ + y₁ ≤ b ∨ x₀ ≤ a) :
    Sum.elim (semithickInvInlCoord x₀ x₁ y₀ y₁).uncurry
      (semithickInvInrCoord x₀ x₁ y₀ y₁).uncurry
      (semithickFwdCoord x₀ x₁ y₀ y₁ b a) = (b, a) := by
  dsimp only [semithickFwdCoord]
  split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair]
  all_goals
    first
    | (dsimp only [semithickInvInlCoord]; split_ifs <;> ext <;> omega)
    | (dsimp only [semithickInvInrCoord]; split_ifs <;> ext <;> omega)

private theorem semithick_right_inv_inl_coord (x₀ x₁ y₀ y₁ : ℕ) (_hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hy₀ : 0 < y₀) (_hy₁ : 0 < y₁) (hx : x₁ ≤ x₀) (_hy : y₀ ≤ y₁) (v u : ℕ) :
    let p := semithickInvInlCoord x₀ x₁ y₀ y₁ v u
    semithickFwdCoord x₀ x₁ y₀ y₁ p.1 p.2 = Sum.inl (v, u) := by
  dsimp only [semithickInvInlCoord]
  split_ifs
  all_goals
    dsimp only [semithickFwdCoord]
    split_ifs
    all_goals first | rfl | (exfalso; omega) | (congr 1; ext <;> omega)

private theorem semithick_right_inv_inr_coord (x₀ x₁ y₀ y₁ : ℕ) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) (hx : x₁ ≤ x₀) (hy : y₀ ≤ y₁) {b' a' : ℕ}
    (hmem : (b' < y₀ ∧ a' < x₀ + x₁) ∨ (b' < y₀ + y₁ ∧ a' < x₀)) :
    let p := semithickInvInrCoord x₀ x₁ y₀ y₁ b' a'
    semithickFwdCoord x₀ x₁ y₀ y₁ p.1 p.2 = Sum.inr (b', a') := by
  dsimp only [semithickInvInrCoord]
  split_ifs
  all_goals
    dsimp only [semithickFwdCoord]
    split_ifs
    all_goals first | (exfalso; omega) | (congr 1; ext <;> omega)

private def semithickFwd {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    (c : ExternalCell μ) : ExternalCell ⊥ ⊕ InternalCell μ :=
  match hp : semithickFwdCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2 with
  | Sum.inl p => Sum.inl (mkExt ⊥ p (YoungDiagram.notMem_bot p))
  | Sum.inr p => Sum.inr (mkInt μ p (semithickFwdCoord_mem s hx c.2 hp))

private theorem semithickFwd_val {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    (c : ExternalCell μ) :
    sumVal (semithickFwd s hx c) = semithickFwdCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2 := by
  dsimp only [semithickFwd]
  split
  · next p hp => rw [sumVal_inl, mkExt_val, hp]
  · next p hp => rw [sumVal_inr, mkInt_val, hp]

private def semithickInv {μ : YoungDiagram} (s : TwoPartsSpec μ)
    (y : ExternalCell ⊥ ⊕ InternalCell μ) : ExternalCell μ :=
  match y with
  | Sum.inl c => mkExt μ (semithickInvInlCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2)
      (semithickInvInlCoord_notMem s c.1.1 c.1.2)
  | Sum.inr c => mkExt μ (semithickInvInrCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2)
      (semithickInvInrCoord_notMem s c.2)

private theorem semithick_left_inv {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    (hy : s.y₀ ≤ s.y₁) (c : ExternalCell μ) :
    semithickInv s (semithickFwd s hx c) = c := by
  obtain ⟨h1, h2⟩ := (notMem_twoParts_iff s (b := c.1.1) (a := c.1.2)).mp c.2
  have hval : ∀ y : ExternalCell ⊥ ⊕ InternalCell μ,
      (semithickInv s y).1 = Sum.elim (semithickInvInlCoord s.x₀ s.x₁ s.y₀ s.y₁).uncurry
        (semithickInvInrCoord s.x₀ s.x₁ s.y₀ s.y₁).uncurry (sumVal y) := by
    rintro (y | y)
    · exact mkExt_val _ _ _
    · exact mkExt_val _ _ _
  apply extCell_ext
  rw [hval, semithickFwd_val]
  exact semithick_left_inv_coord s.x₀ s.x₁ s.y₀ s.y₁ s.hx₀ s.hx₁ s.hy₀ s.hy₁ hx hy h1 h2

private theorem semithick_right_inv {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    (hy : s.y₀ ≤ s.y₁) (y : ExternalCell ⊥ ⊕ InternalCell μ) :
    semithickFwd s hx (semithickInv s y) = y := by
  rcases y with c | c
  · have hcoord :=
      semithick_right_inv_inl_coord s.x₀ s.x₁ s.y₀ s.y₁ s.hx₀ s.hx₁ s.hy₀ s.hy₁ hx hy c.1.1 c.1.2
    have hval := semithickFwd_val s hx (semithickInv s (Sum.inl c))
    have hinl : (semithickInv s (Sum.inl c)).1 =
        semithickInvInlCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2 := mkExt_val _ _ _
    rw [hinl, hcoord] at hval
    cases hp : semithickFwd s hx (semithickInv s (Sum.inl c)) with
    | inl p =>
        rw [hp, sumVal_inl] at hval
        exact congrArg Sum.inl (extCell_ext (Sum.inl.inj hval))
    | inr p => rw [hp, sumVal_inr] at hval; cases hval
  · have hmem := (mem_twoParts_iff s (b := c.1.1) (a := c.1.2)).mp c.2
    have hcoord :=
      semithick_right_inv_inr_coord s.x₀ s.x₁ s.y₀ s.y₁ s.hx₀ s.hx₁ s.hy₀ s.hy₁ hx hy hmem
    have hval := semithickFwd_val s hx (semithickInv s (Sum.inr c))
    have hinr : (semithickInv s (Sum.inr c)).1 =
        semithickInvInrCoord s.x₀ s.x₁ s.y₀ s.y₁ c.1.1 c.1.2 := mkExt_val _ _ _
    rw [hinr, hcoord] at hval
    cases hp : semithickFwd s hx (semithickInv s (Sum.inr c)) with
    | inl p => rw [hp, sumVal_inl] at hval; cases hval
    | inr p =>
        rw [hp, sumVal_inr] at hval
        exact congrArg Sum.inr (intCell_ext (Sum.inr.inj hval))

private theorem semithick_hookType {μ : YoungDiagram} (s : TwoPartsSpec μ) (hx : s.x₁ ≤ s.x₀)
    (hy : s.y₀ ≤ s.y₁) (c : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (semithickFwd s hx c) = extHookType μ c := by
  have hx₀ := s.hx₀; have hx₁ := s.hx₁; have hy₀ := s.hy₀; have hy₁ := s.hy₁
  have hnc := (notMem_twoParts_iff s (b := c.1.1) (a := c.1.2)).mp c.2
  dsimp only [semithickFwd]
  split
  next p hp =>
    rw [Sum.elim_inl, extHookType_bot, mkExt_val, extHookType_eq, extArmLength_eq,
      extLegLength_eq, s.rowLen_eq, s.colLen_eq]
    dsimp only [semithickFwdCoord] at hp
    split_ifs at hp
    all_goals obtain rfl := Sum.inl.inj hp; split_ifs <;> ext <;> dsimp only <;> omega
  next p hp =>
    rw [Sum.elim_inr, intHookType_eq, mkInt_val, YoungDiagram.armLength_def,
      YoungDiagram.legLength_def, extHookType_eq, extArmLength_eq, extLegLength_eq,
      s.rowLen_eq, s.colLen_eq, s.rowLen_eq, s.colLen_eq]
    dsimp only [semithickFwdCoord] at hp
    split_ifs at hp
    all_goals obtain rfl := Sum.inr.inj hp; split_ifs <;> ext <;> dsimp only <;> omega

/-- Case III (`x₁ ≤ x₀ ∧ y₀ ≤ y₁`, including equality): explicit 6-piece tectonic dissection and
π-rotation bijection for `K = 2`. -/
def bessenrodtEquivSemithick {μ : YoungDiagram} (hμ : numDistinctParts μ = 2)
    (hx : tileWidth μ ⟨1, by omega⟩ ≤ tileWidth μ ⟨0, by omega⟩)
    (hy : tileHeight μ ⟨0, by omega⟩ ≤ tileHeight μ ⟨1, by omega⟩) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ where
  toFun := semithickFwd (twoPartsSpecOfEq hμ) hx
  invFun := semithickInv (twoPartsSpecOfEq hμ)
  left_inv := semithick_left_inv (twoPartsSpecOfEq hμ) hx hy
  right_inv := semithick_right_inv (twoPartsSpecOfEq hμ) hx hy

theorem bessenrodtEquivSemithick_hookType {μ : YoungDiagram} (hμ : numDistinctParts μ = 2)
    (hx : tileWidth μ ⟨1, by omega⟩ ≤ tileWidth μ ⟨0, by omega⟩)
    (hy : tileHeight μ ⟨0, by omega⟩ ≤ tileHeight μ ⟨1, by omega⟩)
    (c : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (bessenrodtEquivSemithick hμ hx hy c) =
      extHookType μ c :=
  semithick_hookType (twoPartsSpecOfEq hμ) hx hy c

/-! ### Transpose Reduction and Unified `K ≤ 2` Tectonic Theorem -/

private def extCellTransposeEquiv (μ : YoungDiagram) :
    ExternalCell μ ≃ ExternalCell μ.transpose where
  toFun c := mkExt μ.transpose c.1.swap (by simpa [YoungDiagram.mem_transpose] using c.2)
  invFun c := mkExt μ c.1.swap (by simpa [YoungDiagram.mem_transpose] using c.2)
  left_inv c := extCell_ext (Prod.swap_swap c.1)
  right_inv c := extCell_ext (Prod.swap_swap c.1)

private def intCellTransposeEquiv (μ : YoungDiagram) :
    InternalCell μ.transpose ≃ InternalCell μ where
  toFun c := mkInt μ c.1.swap (by simpa [YoungDiagram.mem_transpose] using c.2)
  invFun c := mkInt μ.transpose c.1.swap (by simpa [YoungDiagram.mem_transpose] using c.2)
  left_inv c := intCell_ext (Prod.swap_swap c.1)
  right_inv c := intCell_ext (Prod.swap_swap c.1)

private def extBotSwapEquiv :
    ExternalCell (⊥ : YoungDiagram) ≃ ExternalCell (⊥ : YoungDiagram) where
  toFun c := mkExt ⊥ c.1.swap (YoungDiagram.notMem_bot _)
  invFun c := mkExt ⊥ c.1.swap (YoungDiagram.notMem_bot _)
  left_inv c := extCell_ext (Prod.swap_swap c.1)
  right_inv c := extCell_ext (Prod.swap_swap c.1)

private theorem extHookType_bot_swap (c : ExternalCell ⊥) :
    extHookType ⊥ (extBotSwapEquiv c) = (extHookType ⊥ c).swap := by
  rw [extHookType_bot, extHookType_bot]
  rfl

private theorem extHookType_transpose (μ : YoungDiagram) (c : ExternalCell μ) :
    extHookType μ.transpose (extCellTransposeEquiv μ c) = (extHookType μ c).swap := by
  have hval : (extCellTransposeEquiv μ c).1 = c.1.swap := mkExt_val _ _ _
  rw [extHookType_eq, extHookType_eq, extArmLength_eq, extLegLength_eq, extArmLength_eq,
    extLegLength_eq, hval, YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose]
  rfl

private theorem intHookType_transpose (μ : YoungDiagram) (c : InternalCell μ.transpose) :
    intHookType μ (intCellTransposeEquiv μ c) = (intHookType μ.transpose c).swap := by
  have hval : (intCellTransposeEquiv μ c).1 = c.1.swap := mkInt_val _ _ _
  rw [intHookType_eq, intHookType_eq, hval, ← YoungDiagram.legLength_transpose μ c.1,
    ← YoungDiagram.armLength_transpose μ c.1]
  rfl

private def semithickTransposeEquiv {μ : YoungDiagram} (s : TwoPartsSpec μ)
    (hx : s.x₀ ≤ s.x₁) (hy : s.y₁ ≤ s.y₀) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ :=
  let st := twoPartsSpecTranspose s
  let f : ExternalCell μ.transpose ≃ ExternalCell ⊥ ⊕ InternalCell μ.transpose :=
    { toFun := semithickFwd st hy
      invFun := semithickInv st
      left_inv := semithick_left_inv st hy hx
      right_inv := semithick_right_inv st hy hx }
  (extCellTransposeEquiv μ).trans (f.trans (extBotSwapEquiv.sumCongr (intCellTransposeEquiv μ)))

private theorem semithickTransposeEquiv_hookType {μ : YoungDiagram} (s : TwoPartsSpec μ)
    (hx : s.x₀ ≤ s.x₁) (hy : s.y₁ ≤ s.y₀) (c : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (semithickTransposeEquiv s hx hy c) =
      extHookType μ c := by
  let st := twoPartsSpecTranspose s
  let f : ExternalCell μ.transpose ≃ ExternalCell ⊥ ⊕ InternalCell μ.transpose :=
    { toFun := semithickFwd st hy
      invFun := semithickInv st
      left_inv := semithick_left_inv st hy hx
      right_inv := semithick_right_inv st hy hx }
  have hf := semithick_hookType st hy hx (extCellTransposeEquiv μ c)
  change Sum.elim (extHookType ⊥) (intHookType μ.transpose)
    (f (extCellTransposeEquiv μ c)) = _ at hf
  rw [extHookType_transpose] at hf
  cases hy' : f (extCellTransposeEquiv μ c) with
  | inl y =>
      rw [hy'] at hf; dsimp only [Sum.elim_inl] at hf
      have hmap : semithickTransposeEquiv s hx hy c = Sum.inl (extBotSwapEquiv y) := by
        dsimp only [semithickTransposeEquiv, Equiv.trans_apply]
        change (extBotSwapEquiv.sumCongr (intCellTransposeEquiv μ))
          (f (extCellTransposeEquiv μ c)) = _
        rw [hy']; rfl
      rw [hmap, Sum.elim_inl, extHookType_bot_swap, hf, Prod.swap_swap]
  | inr y =>
      rw [hy'] at hf; dsimp only [Sum.elim_inr] at hf
      have hmap : semithickTransposeEquiv s hx hy c = Sum.inr (intCellTransposeEquiv μ y) := by
        dsimp only [semithickTransposeEquiv, Equiv.trans_apply]
        change (extBotSwapEquiv.sumCongr (intCellTransposeEquiv μ))
          (f (extCellTransposeEquiv μ c)) = _
        rw [hy']; rfl
      rw [hmap, Sum.elim_inr, intHookType_transpose, hf, Prod.swap_swap]

/-- Helper equivalence for `K = 2` dispatching over all four weak-inequality quadrants via
`bessenrodtEquivThin`, `bessenrodtEquivThick`, `bessenrodtEquivSemithick`, and transpose duality. -/
noncomputable def bessenrodtEquivTwoParts {μ : YoungDiagram} (hμ : numDistinctParts μ = 2) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ :=
  let s := twoPartsSpecOfEq hμ
  if hx : s.x₀ ≤ s.x₁ then
    if hy : s.y₀ ≤ s.y₁ then
      bessenrodtEquivThin (isThinPartition_of_twoPartsSpec hμ ⟨hx, hy⟩)
    else
      semithickTransposeEquiv s hx (Nat.le_of_not_ge hy)
  else
    if hy : s.y₀ ≤ s.y₁ then
      bessenrodtEquivSemithick hμ (Nat.le_of_not_ge hx) hy
    else
      bessenrodtEquivThick hμ (Nat.le_of_not_ge hx) (Nat.le_of_not_ge hy)

theorem bessenrodtEquivTwoParts_hookType {μ : YoungDiagram} (hμ : numDistinctParts μ = 2)
    (c : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (bessenrodtEquivTwoParts hμ c) = extHookType μ c := by
  dsimp only [bessenrodtEquivTwoParts]
  split_ifs with hx hy hy'
  · exact bessenrodtEquivThin_hookType _ c
  · exact semithickTransposeEquiv_hookType (twoPartsSpecOfEq hμ) hx (Nat.le_of_not_ge hy) c
  · exact bessenrodtEquivSemithick_hookType hμ (Nat.le_of_not_ge hx) hy' c
  · exact bessenrodtEquivThick_hookType hμ (Nat.le_of_not_ge hx) (Nat.le_of_not_ge hy') c

/-- Unified §3.3 constructive tectonic bijection for every Young diagram `μ` with
`numDistinctParts μ ≤ 2`. -/
noncomputable def bessenrodtEquivOfNumDistinctPartsLeTwo {μ : YoungDiagram}
    (hμ : numDistinctParts μ ≤ 2) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ :=
  if h0 : numDistinctParts μ = 0 then bessenrodtEquivZero h0
  else if h1 : numDistinctParts μ = 1 then bessenrodtEquivOne h1
  else bessenrodtEquivTwoParts (by omega)

theorem bessenrodtEquivOfNumDistinctPartsLeTwo_hookType {μ : YoungDiagram}
    (hμ : numDistinctParts μ ≤ 2) (c : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (bessenrodtEquivOfNumDistinctPartsLeTwo hμ c) =
      extHookType μ c := by
  dsimp only [bessenrodtEquivOfNumDistinctPartsLeTwo]
  split_ifs with h0 h1
  · exact bessenrodtEquivZero_hookType h0 c
  · exact bessenrodtEquivOne_hookType h1 c
  · exact bessenrodtEquivTwoParts_hookType (by omega) c

/-! ### Concrete Witnesses: `fig:thick`, `fig:semithick`, and §3.3 Errata -/

/-- The thick diagram `(19^9, 13^4)` (`x₀ = 13 > 6 = x₁`, `y₀ = 9 > 4 = y₁`) of `fig:thick`. -/
def figThickDiagram : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate 9 19 ++ List.replicate 4 13) (by decide)

/-- The semithick diagram `(14^2, 10^3)` (`x₀ = 10 > 4 = x₁`, `y₀ = 2 < 3 = y₁`) of
`fig:semithick`. -/
def figSemithickDiagram : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate 2 14 ++ List.replicate 3 10) (by decide)

theorem numDistinctParts_figThick : numDistinctParts figThickDiagram = 2 := by
  rw [numDistinctParts_def, distinctParts_def, figThickDiagram,
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
  decide

private theorem tileDims_figThick :
    tileWidth figThickDiagram ⟨0, by rw [numDistinctParts_figThick]; omega⟩ = 13 ∧
    tileWidth figThickDiagram ⟨1, by rw [numDistinctParts_figThick]; omega⟩ = 6 ∧
    tileHeight figThickDiagram ⟨0, by rw [numDistinctParts_figThick]; omega⟩ = 9 ∧
    tileHeight figThickDiagram ⟨1, by rw [numDistinctParts_figThick]; omega⟩ = 4 := by
  have hK := numDistinctParts_figThick
  have hrl : figThickDiagram.rowLens = List.replicate 9 19 ++ List.replicate 4 13 := by
    rw [figThickDiagram, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
  have hdp : distinctParts figThickDiagram = [19, 13] := by
    rw [distinctParts_def, hrl]; decide
  have hbc1 : boundaryCol figThickDiagram 1 = 13 := by
    rw [boundaryCol_of_pos_le (μ := figThickDiagram) (r := 1) (by omega) (by simp [hK])]
    simp only [hK, hdp]; rfl
  have hbc2 : boundaryCol figThickDiagram 2 = 19 := by
    rw [boundaryCol_of_pos_le (μ := figThickDiagram) (r := 2) (by omega) (by simp [hK])]
    simp only [hK, hdp]; rfl
  have hht0 : tileHeight figThickDiagram ⟨0, by rw [hK]; omega⟩ = 9 := by
    rw [tileHeight_def, distinctPart_def, hrl]; simp [hdp]
  have hht1 : tileHeight figThickDiagram ⟨1, by rw [hK]; omega⟩ = 4 := by
    rw [tileHeight_def, distinctPart_def, hrl]; simp [hdp]
  refine ⟨?_, ?_, hht0, hht1⟩
  · simp [tileWidth_def, hbc1]
  · simp [tileWidth_def, hbc1, hbc2]

/-- Verification of `bessenrodtEquivThick` on the `fig:thick` diagram `(19^9, 13^4)`. -/
theorem example_fig_thick :
    numDistinctParts figThickDiagram = 2 ∧
    ∃ hx : tileWidth figThickDiagram ⟨1, by rw [numDistinctParts_figThick]; omega⟩ ≤
        tileWidth figThickDiagram ⟨0, by rw [numDistinctParts_figThick]; omega⟩,
      ∃ hy : tileHeight figThickDiagram ⟨1, by rw [numDistinctParts_figThick]; omega⟩ ≤
          tileHeight figThickDiagram ⟨0, by rw [numDistinctParts_figThick]; omega⟩,
        ∀ c : ExternalCell figThickDiagram,
          Sum.elim (extHookType ⊥) (intHookType figThickDiagram)
            (bessenrodtEquivThick numDistinctParts_figThick hx hy c) =
              extHookType figThickDiagram c := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := tileDims_figThick
  exact ⟨numDistinctParts_figThick, by omega, by omega, fun c ↦
    bessenrodtEquivThick_hookType numDistinctParts_figThick _ _ c⟩

theorem numDistinctParts_figSemithick : numDistinctParts figSemithickDiagram = 2 := by
  rw [numDistinctParts_def, distinctParts_def, figSemithickDiagram,
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
  decide

private theorem tileDims_figSemithick :
    tileWidth figSemithickDiagram ⟨0, by rw [numDistinctParts_figSemithick]; omega⟩ = 10 ∧
    tileWidth figSemithickDiagram ⟨1, by rw [numDistinctParts_figSemithick]; omega⟩ = 4 ∧
    tileHeight figSemithickDiagram ⟨0, by rw [numDistinctParts_figSemithick]; omega⟩ = 2 ∧
    tileHeight figSemithickDiagram ⟨1, by rw [numDistinctParts_figSemithick]; omega⟩ = 3 := by
  have hK := numDistinctParts_figSemithick
  have hrl : figSemithickDiagram.rowLens = List.replicate 2 14 ++ List.replicate 3 10 := by
    rw [figSemithickDiagram, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
  have hdp : distinctParts figSemithickDiagram = [14, 10] := by
    rw [distinctParts_def, hrl]; decide
  have hbc1 : boundaryCol figSemithickDiagram 1 = 10 := by
    rw [boundaryCol_of_pos_le (μ := figSemithickDiagram) (r := 1) (by omega) (by simp [hK])]
    simp only [hK, hdp]; rfl
  have hbc2 : boundaryCol figSemithickDiagram 2 = 14 := by
    rw [boundaryCol_of_pos_le (μ := figSemithickDiagram) (r := 2) (by omega) (by simp [hK])]
    simp only [hK, hdp]; rfl
  have hht0 : tileHeight figSemithickDiagram ⟨0, by rw [hK]; omega⟩ = 2 := by
    rw [tileHeight_def, distinctPart_def, hrl]; simp [hdp]
  have hht1 : tileHeight figSemithickDiagram ⟨1, by rw [hK]; omega⟩ = 3 := by
    rw [tileHeight_def, distinctPart_def, hrl]; simp [hdp]
  refine ⟨?_, ?_, hht0, hht1⟩
  · simp [tileWidth_def, hbc1]
  · simp [tileWidth_def, hbc1, hbc2]

/-- Verification of `bessenrodtEquivSemithick` on `fig:semithick` `(14^2, 10^3)`. -/
theorem example_fig_semithick :
    numDistinctParts figSemithickDiagram = 2 ∧
    ∃ hx : tileWidth figSemithickDiagram ⟨1, by rw [numDistinctParts_figSemithick]; omega⟩ ≤
        tileWidth figSemithickDiagram ⟨0, by rw [numDistinctParts_figSemithick]; omega⟩,
      ∃ hy : tileHeight figSemithickDiagram ⟨0, by rw [numDistinctParts_figSemithick]; omega⟩ ≤
          tileHeight figSemithickDiagram ⟨1, by rw [numDistinctParts_figSemithick]; omega⟩,
        ∀ c : ExternalCell figSemithickDiagram,
          Sum.elim (extHookType ⊥) (intHookType figSemithickDiagram)
            (bessenrodtEquivSemithick numDistinctParts_figSemithick hx hy c) =
              extHookType figSemithickDiagram c := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := tileDims_figSemithick
  exact ⟨numDistinctParts_figSemithick, by omega, by omega, fun c ↦
    bessenrodtEquivSemithick_hookType numDistinctParts_figSemithick _ _ c⟩

/-- Counterexample for the strict-inequality trichotomy in §3.3 (`main.tex:627–631`): the
partition `μ = (4, 2)` has `K = 2` distinct parts with `x₀ = x₁ = 2` and `y₀ = y₁ = 1`, so it
violates all three strict cases, while `bessenrodtEquivTwoParts` covers it via `≤`. -/
theorem twoParts_strict_case_boundary_counterexample :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [4, 2] (by decide)
    ∃ hK : numDistinctParts μ = 2,
      let x₀ := tileWidth μ ⟨0, by rw [hK]; omega⟩
      let x₁ := tileWidth μ ⟨1, by rw [hK]; omega⟩
      let y₀ := tileHeight μ ⟨0, by rw [hK]; omega⟩
      let y₁ := tileHeight μ ⟨1, by rw [hK]; omega⟩
      x₀ = 2 ∧ x₁ = 2 ∧ y₀ = 1 ∧ y₁ = 1 ∧
      ¬ (x₀ < x₁ ∧ y₀ < y₁) ∧ ¬ (x₁ < x₀ ∧ y₁ < y₀) ∧
      ¬ (x₁ < x₀ ∧ y₀ < y₁) ∧ ¬ (x₀ < x₁ ∧ y₁ < y₀) := by
  intro μ
  have hrl : μ.rowLens = [4, 2] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
  have hdp : distinctParts μ = [4, 2] := by rw [distinctParts_def, hrl]; decide
  have hK : numDistinctParts μ = 2 := by simp [numDistinctParts_def, hdp]
  have hbc1 : boundaryCol μ 1 = 2 := by
    rw [boundaryCol_of_pos_le (μ := μ) (r := 1) (by omega) (by simp [hK])]
    simp only [hK, hdp]; rfl
  have hbc2 : boundaryCol μ 2 = 4 := by
    rw [boundaryCol_of_pos_le (μ := μ) (r := 2) (by omega) (by simp [hK])]
    simp only [hK, hdp]; rfl
  have hx0 : tileWidth μ ⟨0, by rw [hK]; omega⟩ = 2 := by simp [tileWidth_def, hbc1]
  have hx1 : tileWidth μ ⟨1, by rw [hK]; omega⟩ = 2 := by simp [tileWidth_def, hbc1, hbc2]
  have hy0 : tileHeight μ ⟨0, by rw [hK]; omega⟩ = 1 := by
    rw [tileHeight_def, distinctPart_def, hrl]; simp [hdp]
  have hy1 : tileHeight μ ⟨1, by rw [hK]; omega⟩ = 1 := by
    rw [tileHeight_def, distinctPart_def, hrl]; simp [hdp]
  refine ⟨hK, hx0, hx1, hy0, hy1, ?_⟩
  omega

/-- Counterexample for the literal TikZ coordinates in `fig:semithick` Drawing 5
(`main.tex:826–832`): `A = [4, 14) × [0, 2)` and the green `P₂ = [4, 8) × [0, 3)` overlap on
`[4, 8) × [0, 2)` and the six drawn boxes have area `66 ≠ 58 = figSemithickDiagram.card`. -/
theorem figSemithick_drawing5_lit_counterexample :
    let A := Finset.Ico 4 14 ×ˢ Finset.Ico 0 2
    let B₁_top := Finset.Ico 8 14 ×ˢ Finset.Ico 2 3
    let B₁_bot := Finset.Ico 4 10 ×ˢ Finset.Ico 3 5
    let P₂_green := Finset.Ico 4 8 ×ˢ Finset.Ico 0 3
    let B₂ := Finset.Ico 10 14 ×ˢ Finset.Ico 3 5
    let P₂_orange := Finset.Ico 0 4 ×ˢ Finset.Ico 3 5
    (4, 0) ∈ A ∩ P₂_green ∧
    A.card + B₁_top.card + B₁_bot.card + P₂_green.card + B₂.card + P₂_orange.card = 66 ∧
    figSemithickDiagram.card = 58 := by
  refine ⟨by decide, by decide, ?_⟩
  have hcol : figSemithickDiagram.colLen 0 ≤ 5 := by
    rw [YoungDiagram.colLen, Nat.find_le_iff]
    refine ⟨5, le_rfl, ?_⟩
    rw [YoungDiagram.mem_cells, figSemithickDiagram, YoungDiagram.mem_ofRowLens]
    simp
  rw [YoungDiagram.card_eq_sum_range_rowLen figSemithickDiagram hcol]
  have hfig : figSemithickDiagram = YoungDiagram.ofRowLens [14, 14, 10, 10, 10] (by decide) := rfl
  have hrl : ∀ (i : ℕ) (hi : i < 5), figSemithickDiagram.rowLen i =
      ([14, 14, 10, 10, 10] : List ℕ)[i]'(by simp; omega) := fun i hi ↦ by
    rw [hfig]
    exact YoungDiagram.rowLen_ofRowLens (w := [14, 14, 10, 10, 10]) (hw := by decide)
      ⟨i, by simpa using hi⟩
  have hsum : ∑ i ∈ Finset.range 5, figSemithickDiagram.rowLen i =
      ∑ i : Fin 5, ([14, 14, 10, 10, 10] : List ℕ)[i.1]'(by simp) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ hrl i.1 i.2
  rw [hsum]; decide

end Papers.arxiv_2603_29435
