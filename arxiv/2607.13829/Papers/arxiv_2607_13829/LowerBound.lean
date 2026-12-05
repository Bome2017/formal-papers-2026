module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "The inversion number of a
   path-reversed tournament: Resolving a conjecture of Belkhechine, Bouaziz, Boudabbous, and
   Pouzet", arXiv:2607.13829, https://arxiv.org/abs/2607.13829. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13829.Defs
public import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Linear-Algebraic Lower Bound for the Inversion Number of $Q_n$

This module formalizes the $\mathbb{F}_2$ linear-algebraic lower bound
$\mathrm{inv}(Q_n) \ge \lfloor (n - 1) / 2 \rfloor$ for the path-reversed tournament $Q_n$
(`pathReversedTournament n`):

1. **Parity inner-product identity**:
   for any linear order $\sigma$ on `Fin n` and any binary vector assignment
   $x : \mathrm{Fin}\, n \to \mathrm{Fin}\, k \to \mathbb{Z}/2\mathbb{Z}$ realizing $\sigma$ from
   $Q_n$, distinct vertices $i \ne j$ satisfy
   $x_i \cdot x_j = \varepsilon_\sigma(i, j) + \mathbf{1}_{|i - j| = 1}$ in $\mathbb{Z}/2\mathbb{Z}$
   (`relOrderFlip`, `consecIndicator`, `dotProduct_eq_relOrderFlip_add_consec`).
2. **Predecessor-difference pivot**:
   ordering `Fin n` along $\sigma$ via `sigmaOrderIso`, taking the immediate $\sigma$-predecessor
   `predOpt`, the difference vector `diffVec` ($y_v = x_v + x_{q(v)}$ with $x_{\mathrm{none}} = 0$),
   and the pivot label `pivotLabel` ($h(v) = \max\{v + 1, q(v) + 1\}$), yielding the unit-pivot
   orthogonality identity `dotProduct_diffVec_eq` for $t + 1 > h(v)$.
3. **Forced pivot set and fixed-order rank bound**:
   the set `forcedPivotSet` of pivot labels strictly below $n$, the lower-triangular unit-diagonal
   Gram matrix `pivotGramMatrix` witnessing $\mathrm{rank}_{\mathbb{F}_2}(C) = |\mathcal{H}(\sigma)|
   \le k$, and the fixed-order lower bounds `card_forcedPivotSet_le_of_invertVec`,
   `card_forcedPivotSet_le_of_invertList`, and `card_forcedPivotSet_le_fixedOrderInvNum`.
4. **Augmented-path fiber counting**:
   at most two positions along the augmented $\sigma$-path share any given pivot label $h$,
   giving `(n - 1) / 2 ≤ (forcedPivotSet σ).card` (`div_two_le_card_forcedPivotSet`) and
   `(n - 1) / 2 ≤ (pathReversedTournament n).invNum`
   (`div_two_le_invNum_pathReversedTournament`).
-/

@[expose] public section

namespace Papers.arxiv_2607_13829

/-! ### 1. Parity Inner-Product Identity -/

section ParityIdentity

/-- Indicator in `ZMod 2` recording whether distinct vertices `i, j : Fin n` have opposite
relative order in the natural order on `Fin n` and in the linear order `σ`. -/
noncomputable def relOrderFlip {n : ℕ} (σ : LinearOrder (Fin n)) (i j : Fin n) : ZMod 2 :=
  @ite (ZMod 2)
    ((@LT.lt (Fin n) instLTFin i j ∧ @LT.lt (Fin n) σ.toLT j i) ∨
      (@LT.lt (Fin n) instLTFin j i ∧ @LT.lt (Fin n) σ.toLT i j))
    (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `relOrderFlip`. -/
lemma relOrderFlip_def {n : ℕ} (σ : LinearOrder (Fin n)) (i j : Fin n) :
    relOrderFlip σ i j =
      @ite (ZMod 2)
        ((@LT.lt (Fin n) instLTFin i j ∧ @LT.lt (Fin n) σ.toLT j i) ∨
          (@LT.lt (Fin n) instLTFin j i ∧ @LT.lt (Fin n) σ.toLT i j))
        (Classical.propDecidable _) 1 0 :=
  rfl

/-- `relOrderFlip σ` is symmetric in its two vertex arguments. -/
theorem relOrderFlip_symm {n : ℕ} (σ : LinearOrder (Fin n)) (i j : Fin n) :
    relOrderFlip σ i j = relOrderFlip σ j i := by
  rw [relOrderFlip_def, relOrderFlip_def]
  by_cases h1 : @LT.lt (Fin n) instLTFin i j ∧ @LT.lt (Fin n) σ.toLT j i <;>
    by_cases h2 : @LT.lt (Fin n) instLTFin j i ∧ @LT.lt (Fin n) σ.toLT i j <;>
    simp [h1, h2]

/-- When `i < j` in the natural order on `Fin n`, `relOrderFlip σ i j` simplifies to the
indicator of `j < i` in `σ`. -/
theorem relOrderFlip_of_lt {n : ℕ} (σ : LinearOrder (Fin n)) {i j : Fin n}
    (hij : @LT.lt (Fin n) instLTFin i j) :
    relOrderFlip σ i j =
      @ite (ZMod 2) (@LT.lt (Fin n) σ.toLT j i) (Classical.propDecidable _) 1 0 := by
  rw [relOrderFlip_def]
  have hval : (i : ℕ) < (j : ℕ) := hij
  have hn : ¬ (@LT.lt (Fin n) instLTFin j i ∧ @LT.lt (Fin n) σ.toLT i j) := by
    intro h
    have hval' : (j : ℕ) < (i : ℕ) := h.1
    omega
  by_cases hji : @LT.lt (Fin n) σ.toLT j i
  · simp [hij, hji]
  · simp [hij, hji, hn]

/-- Indicator in `ZMod 2` recording whether `i, j : Fin n` are consecutive (`|i - j| = 1`). -/
def consecIndicator {n : ℕ} (i j : Fin n) : ZMod 2 :=
  if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0

/-- Definitional unfolding of `consecIndicator`. -/
lemma consecIndicator_def {n : ℕ} (i j : Fin n) :
    consecIndicator i j =
      if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 :=
  rfl

/-- `consecIndicator` is symmetric in its two vertex arguments. -/
theorem consecIndicator_symm {n : ℕ} (i j : Fin n) :
    consecIndicator i j = consecIndicator j i := by
  rw [consecIndicator_def, consecIndicator_def]
  simp only [or_comm]

/-- When `i < j` in `Fin n`, `consecIndicator i j` simplifies to the indicator of `i + 1 = j`. -/
theorem consecIndicator_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    consecIndicator i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by
  rw [consecIndicator_def]
  have hn : (j : ℕ) + 1 ≠ (i : ℕ) := by
    have hval : (i : ℕ) < (j : ℕ) := hij
    omega
  simp [hn]

/-- Every element of `ZMod 2` is either `0` or `1`. -/
private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact .inl rfl
  · exact .inr rfl

/-- Characterization of `(pathReversedTournament n).invertVec x = Digraph.ofLinearOrder σ` in
terms of inner products `dotProduct (x i) (x j)` in `ZMod 2`. -/
private lemma invertVec_ofLinearOrder_iff {n k : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2)
    (hx : (pathReversedTournament n).invertVec x = Digraph.ofLinearOrder σ) (i j : Fin n) :
    (dotProduct (x i) (x j) = 1 ∧ (pathReversedTournament n).Adj j i) ∨
      (dotProduct (x i) (x j) = 0 ∧ (pathReversedTournament n).Adj i j) ↔
      @LT.lt (Fin n) σ.toLT i j := by
  have hadj :
      ((pathReversedTournament n).invertVec x).Adj i j ↔
        (Digraph.ofLinearOrder σ).Adj i j := by
    rw [hx]
  rw [Digraph.invertVec_adj, Digraph.ofLinearOrder_adj] at hadj
  rw [← hadj]
  rcases zmod_two_eq_zero_or_one (dotProduct (x i) (x j)) with hdot | hdot
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp [hdot, h01]
  · simp [hdot]

/-- Helper proving `dotProduct_eq_relOrderFlip_add_consec` under `i < j` in `Fin n`. -/
private lemma dotProduct_eq_relOrderFlip_add_consec_of_lt {n k : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2)
    (hx : (pathReversedTournament n).invertVec x = Digraph.ofLinearOrder σ)
    {i j : Fin n} (hij : @LT.lt (Fin n) instLTFin i j) :
    dotProduct (x i) (x j) = relOrderFlip σ i j + consecIndicator i j := by
  have hadj := invertVec_ofLinearOrder_iff σ x hx i j
  rw [relOrderFlip_of_lt σ hij, consecIndicator_of_lt hij]
  have hval_lt : (i : ℕ) < (j : ℕ) := hij
  have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hval_lt) with hfar | hsucc
  · have hconsec : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    have hQij : (pathReversedTournament n).Adj i j := pathReversedTournament_adj_of_add_one_lt hfar
    have hQji : ¬ (pathReversedTournament n).Adj j i := by
      rw [pathReversedTournament_adj, not_or]
      exact ⟨by omega, by omega⟩
    simp only [hconsec, ↓reduceIte, add_zero]
    rcases @lt_or_gt_of_ne (Fin n) σ i j hne with hσij | hσji
    · have hnσji : ¬ @LT.lt (Fin n) σ.toLT j i := @lt_asymm (Fin n) σ.toPreorder i j hσij
      simp only [hnσji, ↓reduceIte]
      rcases hadj.mpr hσij with ⟨hdot, hadj_ji⟩ | ⟨hdot, _⟩
      · exact (hQji hadj_ji).elim
      · exact hdot
    · simp only [hσji, ↓reduceIte]
      have hnσij : ¬ @LT.lt (Fin n) σ.toLT i j := @lt_asymm (Fin n) σ.toPreorder j i hσji
      rcases zmod_two_eq_zero_or_one (dotProduct (x i) (x j)) with hdot | hdot
      · exact (hnσij (hadj.mp (.inr ⟨hdot, hQij⟩))).elim
      · exact hdot
  · have hj_eq : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hsucc.symm
    have hQji : (pathReversedTournament n).Adj j i := by
      rw [hj_eq]
      exact pathReversedTournament_adj_succ (by omega)
    have hQij : ¬ (pathReversedTournament n).Adj i j := by
      rw [hj_eq]
      exact not_pathReversedTournament_adj_succ (by omega)
    have hsucc' : (i : ℕ) + 1 = (j : ℕ) := hsucc
    simp only [hsucc', ↓reduceIte]
    rcases @lt_or_gt_of_ne (Fin n) σ i j hne with hσij | hσji
    · have hnσji : ¬ @LT.lt (Fin n) σ.toLT j i := @lt_asymm (Fin n) σ.toPreorder i j hσij
      simp only [hnσji, ↓reduceIte, zero_add]
      rcases hadj.mpr hσij with ⟨hdot, _⟩ | ⟨_, hadj_ij⟩
      · exact hdot
      · exact (hQij hadj_ij).elim
    · simp only [hσji, ↓reduceIte]
      have hnσij : ¬ @LT.lt (Fin n) σ.toLT i j := @lt_asymm (Fin n) σ.toPreorder j i hσji
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11]
      rcases zmod_two_eq_zero_or_one (dotProduct (x i) (x j)) with hdot | hdot
      · exact hdot
      · exact (hnσij (hadj.mp (.inl ⟨hdot, hQji⟩))).elim

/-- For any vector assignment `x` transforming `pathReversedTournament n` into
`Digraph.ofLinearOrder σ` and any distinct vertices `i ≠ j`, the inner product
`dotProduct (x i) (x j)` equals `relOrderFlip σ i j + consecIndicator i j` in `ZMod 2`. -/
lemma dotProduct_eq_relOrderFlip_add_consec {n k : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2)
    (hx : (pathReversedTournament n).invertVec x = Digraph.ofLinearOrder σ)
    {i j : Fin n} (hne : i ≠ j) :
    dotProduct (x i) (x j) = relOrderFlip σ i j + consecIndicator i j := by
  have hval_ne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hne
  rcases lt_or_gt_of_ne hval_ne with hij | hji
  · exact dotProduct_eq_relOrderFlip_add_consec_of_lt σ x hx hij
  · rw [dotProduct_comm (x i) (x j), relOrderFlip_symm σ i j, consecIndicator_symm i j]
    exact dotProduct_eq_relOrderFlip_add_consec_of_lt σ x hx hji

end ParityIdentity

/-! ### 2. Predecessor-Difference Pivot -/

section PredecessorPivot

/-- Canonical strict-order isomorphism identifying `(Fin n, <)` with `(Fin n, σ.lt)` by sorting
the vertices of `Fin n` in increasing `σ`-order. -/
noncomputable def sigmaOrderIso {n : ℕ} (σ : LinearOrder (Fin n)) :
    RelIso (@LT.lt (Fin n) instLTFin) (fun a b : Fin n ↦ @LT.lt (Fin n) σ.toLT a b) :=
  let e :
      @OrderIso (Fin n) (Fin n) (@Fin.instLinearOrder n).toPreorder.toLE σ.toPreorder.toLE :=
    @Fintype.orderIsoFinOfCardEq (Fin n) σ (inferInstance : Fintype (Fin n)) n
      (Fintype.card_fin n)
  { toEquiv := e.toEquiv
    map_rel_iff' := by
      intro a b
      change @LT.lt (Fin n) σ.toLT (e a) (e b) ↔
        @LT.lt (Fin n) (@Fin.instLinearOrder n).toLT a b
      rw [@lt_iff_le_not_ge (Fin n) σ.toPreorder,
        @lt_iff_le_not_ge (Fin n) (@Fin.instLinearOrder n).toPreorder]
      exact and_congr e.map_rel_iff (not_congr e.map_rel_iff) }

/-- `sigmaOrderIso σ` preserves and reflects strict inequality between `<` on `Fin n` and `σ`. -/
@[simp] theorem sigmaOrderIso_lt_iff {n : ℕ} (σ : LinearOrder (Fin n)) (a b : Fin n) :
    @LT.lt (Fin n) σ.toLT (sigmaOrderIso σ a) (sigmaOrderIso σ b) ↔
      @LT.lt (Fin n) instLTFin a b :=
  (sigmaOrderIso σ).map_rel_iff

/-- The inverse `(sigmaOrderIso σ).symm` preserves and reflects strict inequality between `σ` and
`<` on `Fin n`. -/
@[simp] theorem sigmaOrderIso_symm_lt_iff {n : ℕ} (σ : LinearOrder (Fin n)) (u v : Fin n) :
    @LT.lt (Fin n) instLTFin ((sigmaOrderIso σ).symm u) ((sigmaOrderIso σ).symm v) ↔
      @LT.lt (Fin n) σ.toLT u v := by
  have h := (sigmaOrderIso σ).map_rel_iff (a := (sigmaOrderIso σ).symm u)
    (b := (sigmaOrderIso σ).symm v)
  simpa using h.symm

/-- `sigmaOrderIso σ` preserves and reflects non-strict inequality between `≤` on `Fin n` and
`σ`. -/
@[simp] theorem sigmaOrderIso_le_iff {n : ℕ} (σ : LinearOrder (Fin n)) (a b : Fin n) :
    @LE.le (Fin n) σ.toLE (sigmaOrderIso σ a) (sigmaOrderIso σ b) ↔
      @LE.le (Fin n) instLEFin a b := by
  rw [@le_iff_lt_or_eq (Fin n) σ.toPartialOrder,
    @le_iff_lt_or_eq (Fin n) (@Fin.instLinearOrder n).toPartialOrder]
  simp [(sigmaOrderIso σ).injective.eq_iff]

/-- The inverse `(sigmaOrderIso σ).symm` preserves and reflects non-strict inequality between `σ`
and `≤` on `Fin n`. -/
@[simp] theorem sigmaOrderIso_symm_le_iff {n : ℕ} (σ : LinearOrder (Fin n)) (u v : Fin n) :
    @LE.le (Fin n) instLEFin ((sigmaOrderIso σ).symm u) ((sigmaOrderIso σ).symm v) ↔
      @LE.le (Fin n) σ.toLE u v := by
  have h := sigmaOrderIso_le_iff σ ((sigmaOrderIso σ).symm u) ((sigmaOrderIso σ).symm v)
  simpa using h.symm

/-- Equivalence between `sigmaOrderIso σ i = u` and `i = (sigmaOrderIso σ).symm u`. -/
theorem sigmaOrderIso_apply_eq {n : ℕ} (σ : LinearOrder (Fin n)) (i u : Fin n) :
    sigmaOrderIso σ i = u ↔ i = (sigmaOrderIso σ).symm u :=
  (sigmaOrderIso σ).eq_symm_apply.symm

/-- Equivalence between `(sigmaOrderIso σ).symm u = i` and `u = sigmaOrderIso σ i`. -/
theorem sigmaOrderIso_symm_apply_eq {n : ℕ} (σ : LinearOrder (Fin n)) (u i : Fin n) :
    (sigmaOrderIso σ).symm u = i ↔ u = sigmaOrderIso σ i :=
  (sigmaOrderIso σ).symm_apply_eq

/-- Immediate `σ`-predecessor of `v : Fin n` in the augmented order, returning `none` when `v` is
the `σ`-minimum element and `some u` for the immediate predecessor `u` of `v` otherwise. -/
noncomputable def predOpt {n : ℕ} (σ : LinearOrder (Fin n)) (v : Fin n) : Option (Fin n) :=
  let idx := (sigmaOrderIso σ).symm v
  if h : (idx : ℕ) = 0 then none
  else some (sigmaOrderIso σ
    ⟨(idx : ℕ) - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) idx.isLt⟩)

/-- Definitional unfolding of `predOpt`. -/
lemma predOpt_def {n : ℕ} (σ : LinearOrder (Fin n)) (v : Fin n) :
    predOpt σ v =
      let idx := (sigmaOrderIso σ).symm v
      if h : (idx : ℕ) = 0 then none
      else some (sigmaOrderIso σ
        ⟨(idx : ℕ) - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) idx.isLt⟩) :=
  rfl

/-- `predOpt σ v = none` if and only if `v` has no strict predecessor under `σ`. -/
theorem predOpt_eq_none_iff {n : ℕ} (σ : LinearOrder (Fin n)) (v : Fin n) :
    predOpt σ v = none ↔ ∀ w : Fin n, ¬ @LT.lt (Fin n) σ.toLT w v := by
  rw [predOpt_def]
  dsimp only
  split_ifs with h0
  · refine ⟨fun _ w hlt ↦ ?_, fun _ ↦ rfl⟩
    have hlt' : @LT.lt (Fin n) instLTFin ((sigmaOrderIso σ).symm w) ((sigmaOrderIso σ).symm v) :=
      (sigmaOrderIso_symm_lt_iff σ w v).mpr hlt
    have hval : ((sigmaOrderIso σ).symm w : ℕ) < ((sigmaOrderIso σ).symm v : ℕ) := hlt'
    omega
  · refine ⟨fun hfalse ↦ False.elim hfalse, fun hmin ↦ False.elim ?_⟩
    have hpos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 v
    let w : Fin n := sigmaOrderIso σ ⟨0, hpos⟩
    have hlt' : @LT.lt (Fin n) instLTFin ((sigmaOrderIso σ).symm w) ((sigmaOrderIso σ).symm v) := by
      simp only [w, RelIso.symm_apply_apply]
      exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero h0)
    exact hmin w ((sigmaOrderIso_symm_lt_iff σ w v).mp hlt')

/-- If `predOpt σ v = some u`, then `u` is strictly before `v` in `σ`. -/
theorem predOpt_eq_some_lt {n : ℕ} {σ : LinearOrder (Fin n)} {v u : Fin n}
    (h : predOpt σ v = some u) : @LT.lt (Fin n) σ.toLT u v := by
  rw [predOpt_def] at h
  dsimp only at h
  split_ifs at h with h0
  · obtain ⟨rfl⟩ := Option.some.inj h
    rw [← sigmaOrderIso_symm_lt_iff, RelIso.symm_apply_apply]
    exact Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)

/-- If `predOpt σ v = some u`, then `u ≠ v`. -/
theorem predOpt_eq_some_ne {n : ℕ} {σ : LinearOrder (Fin n)} {v u : Fin n}
    (h : predOpt σ v = some u) : u ≠ v :=
  @ne_of_lt (Fin n) σ.toPreorder u v (predOpt_eq_some_lt h)

/-- Any vertex `t` distinct from both `v` and its immediate `σ`-predecessor `u` compares identically
under `σ` with `u` and with `v`. -/
theorem predOpt_eq_some_lt_iff {n : ℕ} {σ : LinearOrder (Fin n)} {v u t : Fin n}
    (h : predOpt σ v = some u) (htu : t ≠ u) (htv : t ≠ v) :
    @LT.lt (Fin n) σ.toLT t u ↔ @LT.lt (Fin n) σ.toLT t v := by
  rw [predOpt_def] at h
  dsimp only at h
  split_ifs at h with h0
  · obtain ⟨rfl⟩ := Option.some.inj h
    rw [← sigmaOrderIso_symm_lt_iff, ← sigmaOrderIso_symm_lt_iff, RelIso.symm_apply_apply]
    have htu' : ((sigmaOrderIso σ).symm t : ℕ) ≠
        (((sigmaOrderIso σ).symm v : ℕ) - 1) := by
      intro heq
      apply htu
      rw [← (sigmaOrderIso σ).apply_symm_apply t]
      congr 1
      exact Fin.ext heq
    have htv' : ((sigmaOrderIso σ).symm t : ℕ) ≠ ((sigmaOrderIso σ).symm v : ℕ) := by
      intro heq
      exact htv ((sigmaOrderIso σ).symm.injective (Fin.ext heq))
    change ((sigmaOrderIso σ).symm t : ℕ) < ((sigmaOrderIso σ).symm v : ℕ) - 1 ↔
      ((sigmaOrderIso σ).symm t : ℕ) < ((sigmaOrderIso σ).symm v : ℕ)
    omega

/-- Extension of a vertex vector assignment `x : Fin n → Fin k → ZMod 2` to `Option (Fin n)`
sending the formal initial symbol `none` to `0`. -/
def augVec {n k : ℕ} (x : Fin n → Fin k → ZMod 2) : Option (Fin n) → (Fin k → ZMod 2)
  | none => 0
  | some u => x u

/-- Definitional unfolding of `augVec`. -/
lemma augVec_def {n k : ℕ} (x : Fin n → Fin k → ZMod 2) (o : Option (Fin n)) :
    augVec x o = match o with | none => 0 | some u => x u :=
  rfl

/-- `augVec x` evaluates to `0` on `none`. -/
@[simp] theorem augVec_none {n k : ℕ} (x : Fin n → Fin k → ZMod 2) : augVec x none = 0 :=
  rfl

/-- `augVec x` evaluates to `x u` on `some u`. -/
@[simp] theorem augVec_some {n k : ℕ} (x : Fin n → Fin k → ZMod 2) (u : Fin n) :
    augVec x (some u) = x u :=
  rfl

/-- Predecessor-difference vector `diffVec σ x v = x v + augVec x (predOpt σ v)` over `ZMod 2`. -/
noncomputable def diffVec {n k : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2) (v : Fin n) : Fin k → ZMod 2 :=
  x v + augVec x (predOpt σ v)

/-- Definitional unfolding of `diffVec`. -/
lemma diffVec_def {n k : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2) (v : Fin n) :
    diffVec σ x v = x v + augVec x (predOpt σ v) :=
  rfl

/-- 1-based label of an optional vertex (`none ↦ 0`, `some u ↦ u + 1`). -/
def optVertexLabel {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some u => (u : ℕ) + 1

/-- Definitional unfolding of `optVertexLabel`. -/
lemma optVertexLabel_def {n : ℕ} (o : Option (Fin n)) :
    optVertexLabel o = match o with | none => 0 | some u => (u : ℕ) + 1 :=
  rfl

/-- `optVertexLabel` evaluates to `0` on `none`. -/
@[simp] theorem optVertexLabel_none {n : ℕ} : optVertexLabel (none : Option (Fin n)) = 0 :=
  rfl

/-- `optVertexLabel` evaluates to `(u : ℕ) + 1` on `some u`. -/
@[simp] theorem optVertexLabel_some {n : ℕ} (u : Fin n) :
    optVertexLabel (some u) = (u : ℕ) + 1 :=
  rfl

/-- Every `optVertexLabel o` for `o : Option (Fin n)` is at most `n`. -/
theorem optVertexLabel_le {n : ℕ} (o : Option (Fin n)) : optVertexLabel o ≤ n := by
  cases o with
  | none => exact Nat.zero_le n
  | some u => exact u.isLt

/-- Pivot label `pivotLabel σ v = max (v + 1) (optVertexLabel (predOpt σ v))` in `1, ..., n`. -/
noncomputable def pivotLabel {n : ℕ} (σ : LinearOrder (Fin n)) (v : Fin n) : ℕ :=
  max ((v : ℕ) + 1) (optVertexLabel (predOpt σ v))

/-- Definitional unfolding of `pivotLabel`. -/
lemma pivotLabel_def {n : ℕ} (σ : LinearOrder (Fin n)) (v : Fin n) :
    pivotLabel σ v = max ((v : ℕ) + 1) (optVertexLabel (predOpt σ v)) :=
  rfl

/-- Every pivot label satisfies `1 ≤ pivotLabel σ v`. -/
theorem one_le_pivotLabel {n : ℕ} (σ : LinearOrder (Fin n)) (v : Fin n) :
    1 ≤ pivotLabel σ v := by
  rw [pivotLabel_def]
  exact le_max_of_le_left (Nat.succ_pos _)

/-- Every pivot label satisfies `pivotLabel σ v ≤ n`. -/
theorem pivotLabel_le {n : ℕ} (σ : LinearOrder (Fin n)) (v : Fin n) :
    pivotLabel σ v ≤ n := by
  rw [pivotLabel_def]
  exact max_le v.isLt (optVertexLabel_le _)

/-- Predecessor-difference pivot identity: when `pivotLabel σ v < (t : ℕ) + 1`, the inner
product `dotProduct (diffVec σ x v) (x t)` equals `1` if `(t : ℕ) + 1 = pivotLabel σ v + 1` and
`0` otherwise. -/
lemma dotProduct_diffVec_eq {n k : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2)
    (hx : (pathReversedTournament n).invertVec x = Digraph.ofLinearOrder σ)
    {v t : Fin n} (ht : pivotLabel σ v < (t : ℕ) + 1) :
    dotProduct (diffVec σ x v) (x t) =
      if (t : ℕ) + 1 = pivotLabel σ v + 1 then 1 else 0 := by
  rw [diffVec_def, add_dotProduct]
  simp_rw [pivotLabel_def] at ht ⊢
  by_cases hnone : predOpt σ v = none
  · simp only [hnone, augVec_none, zero_dotProduct, add_zero, optVertexLabel_none, Nat.max_zero]
      at ht ⊢
    have hvt : @LT.lt (Fin n) instLTFin v t := Fin.lt_def.mpr (by omega)
    have hvt_ne : v ≠ t := Fin.ne_of_val_ne (by omega)
    rw [dotProduct_eq_relOrderFlip_add_consec σ x hx hvt_ne,
      relOrderFlip_of_lt σ hvt, consecIndicator_of_lt hvt]
    have hmin : ¬ @LT.lt (Fin n) σ.toLT t v := (predOpt_eq_none_iff σ v).mp hnone t
    simp only [hmin, ↓reduceIte, zero_add]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  · obtain ⟨u, hpred⟩ := Option.ne_none_iff_exists'.mp hnone
    simp only [hpred, augVec_some, optVertexLabel_some] at ht ⊢
    have hvt : @LT.lt (Fin n) instLTFin v t := Fin.lt_def.mpr (by omega)
    have hut : @LT.lt (Fin n) instLTFin u t := Fin.lt_def.mpr (by omega)
    have hvt_ne : v ≠ t := Fin.ne_of_val_ne (by omega)
    have hut_ne : u ≠ t := Fin.ne_of_val_ne (by omega)
    have huv_ne : u ≠ v := predOpt_eq_some_ne hpred
    rw [dotProduct_eq_relOrderFlip_add_consec σ x hx hvt_ne,
      dotProduct_eq_relOrderFlip_add_consec σ x hx hut_ne,
      relOrderFlip_of_lt σ hvt, relOrderFlip_of_lt σ hut]
    have hlt_iff : @LT.lt (Fin n) σ.toLT t u ↔ @LT.lt (Fin n) σ.toLT t v :=
      predOpt_eq_some_lt_iff hpred hut_ne.symm hvt_ne.symm
    have hflip_eq :
        @ite (ZMod 2) (@LT.lt (Fin n) σ.toLT t v) (Classical.propDecidable _) 1 0 =
          @ite (ZMod 2) (@LT.lt (Fin n) σ.toLT t u) (Classical.propDecidable _) 1 0 := by
      by_cases htv_σ : @LT.lt (Fin n) σ.toLT t v
      · have htu_σ : @LT.lt (Fin n) σ.toLT t u := hlt_iff.mpr htv_σ
        simp [htv_σ, htu_σ]
      · have htu_σ : ¬ @LT.lt (Fin n) σ.toLT t u := fun h ↦ htv_σ (hlt_iff.mp h)
        simp [htv_σ, htu_σ]
    rw [← hflip_eq]
    have haa : ∀ a b c : ZMod 2, (a + b) + (a + c) = b + c := by
      intro a b c
      rcases zmod_two_eq_zero_or_one a with rfl | rfl
      · simp
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        calc
          (1 + b) + (1 + c) = (1 + 1) + (b + c) := by ring
          _ = 0 + (b + c) := by rw [h11]
          _ = b + c := zero_add _
    rw [haa, consecIndicator_of_lt hvt, consecIndicator_of_lt hut]
    have huv_val : (u : ℕ) ≠ (v : ℕ) := Fin.val_ne_of_ne huv_ne
    clear hvt hut hvt_ne hut_ne huv_ne hlt_iff
    simp only [Nat.max_def] at ht ⊢
    split_ifs at ht ⊢ <;> first | decide | (exfalso; omega)

end PredecessorPivot

/-! ### 3. Forced Pivot Set and Fixed-Order Rank Lower Bound -/

section FixedOrderLowerBound

/-- Set of forced pivot labels `pivotLabel σ v` strictly smaller than `n`. -/
noncomputable def forcedPivotSet {n : ℕ} (σ : LinearOrder (Fin n)) : Finset ℕ :=
  ((Finset.univ : Finset (Fin n)).image (pivotLabel σ)).filter (· < n)

/-- Definitional unfolding of `forcedPivotSet`. -/
lemma forcedPivotSet_def {n : ℕ} (σ : LinearOrder (Fin n)) :
    forcedPivotSet σ =
      ((Finset.univ : Finset (Fin n)).image (pivotLabel σ)).filter (· < n) :=
  rfl

/-- Membership characterization for `forcedPivotSet σ`. -/
@[simp] theorem mem_forcedPivotSet {n : ℕ} (σ : LinearOrder (Fin n)) (h : ℕ) :
    h ∈ forcedPivotSet σ ↔ h < n ∧ ∃ v : Fin n, pivotLabel σ v = h := by
  rw [forcedPivotSet_def, Finset.mem_filter, Finset.mem_image]
  simp [and_comm]

/-- Gram matrix `C i j = dotProduct (diffVec σ x (vSeq i)) (x ⟨hSeq j, hh j⟩)` over `ZMod 2`
associated to sequences of pivot vertices `vSeq` and pivot labels `hSeq`. -/
noncomputable def pivotGramMatrix {n k a : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2) (vSeq : Fin a → Fin n) (hSeq : Fin a → ℕ)
    (hh : ∀ j, hSeq j < n) : Matrix (Fin a) (Fin a) (ZMod 2) :=
  Matrix.of fun i j ↦ dotProduct (diffVec σ x (vSeq i)) (x ⟨hSeq j, hh j⟩)

/-- Definitional unfolding of `pivotGramMatrix`. -/
lemma pivotGramMatrix_def {n k a : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2) (vSeq : Fin a → Fin n) (hSeq : Fin a → ℕ)
    (hh : ∀ j, hSeq j < n) :
    pivotGramMatrix σ x vSeq hSeq hh =
      Matrix.of fun i j ↦ dotProduct (diffVec σ x (vSeq i)) (x ⟨hSeq j, hh j⟩) :=
  rfl

/-- Entry evaluation of `pivotGramMatrix`. -/
@[simp] theorem pivotGramMatrix_apply {n k a : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2) (vSeq : Fin a → Fin n) (hSeq : Fin a → ℕ)
    (hh : ∀ j, hSeq j < n) (i j : Fin a) :
    pivotGramMatrix σ x vSeq hSeq hh i j =
      dotProduct (diffVec σ x (vSeq i)) (x ⟨hSeq j, hh j⟩) :=
  rfl

/-- If `x : Fin n → Fin k → ZMod 2` transforms `pathReversedTournament n` into
`Digraph.ofLinearOrder σ`, then `(forcedPivotSet σ).card ≤ k`. -/
theorem card_forcedPivotSet_le_of_invertVec {n k : ℕ} (σ : LinearOrder (Fin n))
    (x : Fin n → Fin k → ZMod 2)
    (hx : (pathReversedTournament n).invertVec x = Digraph.ofLinearOrder σ) :
    (forcedPivotSet σ).card ≤ k := by
  classical
  set a : ℕ := (forcedPivotSet σ).card
  let hEmb : Fin a ↪o ℕ := (forcedPivotSet σ).orderEmbOfFin rfl
  let hSeq : Fin a → ℕ := fun i ↦ hEmb i
  have hmem : ∀ i : Fin a, hSeq i ∈ forcedPivotSet σ := fun i ↦
    Finset.orderEmbOfFin_mem (forcedPivotSet σ) rfl i
  have hh : ∀ j : Fin a, hSeq j < n := fun j ↦
    ((mem_forcedPivotSet σ (hSeq j)).mp (hmem j)).1
  have hex : ∀ i : Fin a, ∃ v : Fin n, pivotLabel σ v = hSeq i := fun i ↦
    ((mem_forcedPivotSet σ (hSeq i)).mp (hmem i)).2
  let vSeq : Fin a → Fin n := fun i ↦ Classical.choose (hex i)
  have hvSeq : ∀ i : Fin a, pivotLabel σ (vSeq i) = hSeq i := fun i ↦
    Classical.choose_spec (hex i)
  let C : Matrix (Fin a) (Fin a) (ZMod 2) := pivotGramMatrix σ x vSeq hSeq hh
  have hdiag : ∀ i : Fin a, C i i = 1 := by
    intro i
    change pivotGramMatrix σ x vSeq hSeq hh i i = 1
    rw [pivotGramMatrix_apply]
    have hv_eq : pivotLabel σ (vSeq i) = hSeq i := hvSeq i
    have hti : pivotLabel σ (vSeq i) < (⟨hSeq i, hh i⟩ : Fin n).1 + 1 := by
      dsimp only
      omega
    rw [dotProduct_diffVec_eq σ x hx hti]
    simp [hv_eq]
  have hlower : C.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hlt_seq : hSeq i < hSeq j := hEmb.strictMono hij'
    change pivotGramMatrix σ x vSeq hSeq hh i j = 0
    rw [pivotGramMatrix_apply]
    have hv_eq : pivotLabel σ (vSeq i) = hSeq i := hvSeq i
    have htj : pivotLabel σ (vSeq i) < (⟨hSeq j, hh j⟩ : Fin n).1 + 1 := by
      dsimp only
      omega
    rw [dotProduct_diffVec_eq σ x hx htj]
    have hne_val : hSeq j ≠ pivotLabel σ (vSeq i) := by omega
    simp [hne_val]
  have hdet : C.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular C hlower]
    simp [hdiag]
  have hdet_nzd : C.det ∈ nonZeroDivisors (ZMod 2) :=
    hdet ▸ one_mem (nonZeroDivisors (ZMod 2))
  have hrankC : C.rank = a := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_mem_nonZeroDivisors hdet_nzd
  let Y : Matrix (Fin a) (Fin k) (ZMod 2) := Matrix.of fun i r ↦ diffVec σ x (vSeq i) r
  let Z : Matrix (Fin a) (Fin k) (ZMod 2) := Matrix.of fun j r ↦ x ⟨hSeq j, hh j⟩ r
  have hCYZ : C = Y * Matrix.transpose Z := by
    ext i j
    simp only [C, pivotGramMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Y, Z,
      Matrix.of_apply]
    rfl
  have hrank_le : C.rank ≤ k := by
    rw [hCYZ]
    exact (Matrix.rank_mul_le_left Y (Matrix.transpose Z)).trans (Matrix.rank_le_width Y)
  omega

/-- If an inversion list `L` transforms `pathReversedTournament n` into `Digraph.ofLinearOrder σ`,
then `(forcedPivotSet σ).card ≤ L.length`. -/
theorem card_forcedPivotSet_le_of_invertList {n : ℕ} (σ : LinearOrder (Fin n))
    (L : List (Set (Fin n)))
    (hL : (pathReversedTournament n).invertList L = Digraph.ofLinearOrder σ) :
    (forcedPivotSet σ).card ≤ L.length := by
  classical
  let X : Fin L.length → Set (Fin n) := L.get
  have hofFn : List.ofFn X = L := List.ofFn_get L
  have hvec :
      (pathReversedTournament n).invertVec (fun v t ↦ if v ∈ X t then (1 : ZMod 2) else 0) =
        Digraph.ofLinearOrder σ := by
    rw [← Digraph.invertList_ofFn_eq_invertVec, hofFn, hL]
  exact card_forcedPivotSet_le_of_invertVec σ
    (fun v t ↦ if v ∈ X t then (1 : ZMod 2) else 0) hvec

/-- For every linear order `σ` on `Fin n`, `(forcedPivotSet σ).card` is a lower bound for
`fixedOrderInvNum (pathReversedTournament n) σ`. -/
theorem card_forcedPivotSet_le_fixedOrderInvNum (n : ℕ) (σ : LinearOrder (Fin n)) :
    (forcedPivotSet σ).card ≤ fixedOrderInvNum (pathReversedTournament n) σ := by
  obtain ⟨L, hlen, hL⟩ :=
    exists_invertList_fixedOrderInvNum (isTournament_pathReversedTournament n) σ
  exact (card_forcedPivotSet_le_of_invertList σ L hL).trans hlen

end FixedOrderLowerBound

/-! ### 4. Augmented-Path Counting Lower Bound -/

section PathCounting

/-- For every `h` with `1 ≤ h ≤ n`, at most two positions `r : Fin n` along the `σ`-sorted
enumeration have `pivotLabel σ (sigmaOrderIso σ r) = h`. -/
private lemma card_fiber_pivotLabel_le_two {n : ℕ} (σ : LinearOrder (Fin n))
    {h : ℕ} (hh1 : 1 ≤ h) (hhn : h ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ pivotLabel σ (sigmaOrderIso σ r) = h).card ≤ 2 := by
  let u₀ : Fin n := ⟨h - 1, by omega⟩
  let r₀ : Fin n := (sigmaOrderIso σ).symm u₀
  let S : Finset (Fin n) :=
    Finset.univ.filter fun r : Fin n ↦ pivotLabel σ (sigmaOrderIso σ r) = h
  have hsub : S.image Fin.val ⊆ ({(r₀ : ℕ), (r₀ : ℕ) + 1} : Finset ℕ) := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨r, hr, rfl⟩ := hm
    rw [Finset.mem_filter] at hr
    have hpiv :
        max ((sigmaOrderIso σ r : ℕ) + 1)
          (optVertexLabel (predOpt σ (sigmaOrderIso σ r))) = h := by
      simpa [pivotLabel_def] using hr.2
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases max_cases ((sigmaOrderIso σ r : ℕ) + 1)
        (optVertexLabel (predOpt σ (sigmaOrderIso σ r))) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · left
      have hval_u : (sigmaOrderIso σ r : ℕ) = (u₀ : ℕ) := by
        dsimp only [u₀]
        omega
      have hr_eq : r = r₀ := by
        rw [← (sigmaOrderIso σ).symm_apply_apply r]
        exact congrArg (sigmaOrderIso σ).symm (Fin.ext hval_u)
      exact congrArg Fin.val hr_eq
    · right
      have hopt : optVertexLabel (predOpt σ (sigmaOrderIso σ r)) = h := hmax.symm.trans hpiv
      rw [predOpt_def] at hopt
      dsimp only at hopt
      split_ifs at hopt with hr0
      · rw [optVertexLabel_none] at hopt
        omega
      · rw [optVertexLabel_some] at hopt
        simp only [RelIso.symm_apply_apply] at hopt hr0
        have hval_u : (sigmaOrderIso σ ⟨(r : ℕ) - 1,
            Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos) r.isLt⟩ : ℕ) =
            (u₀ : ℕ) := by
          dsimp only [u₀]
          omega
        have hidx_eq2 : (⟨(r : ℕ) - 1,
            Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos) r.isLt⟩ : Fin n) =
            r₀ := by
          rw [← (sigmaOrderIso σ).symm_apply_apply ⟨(r : ℕ) - 1, _⟩]
          exact congrArg (sigmaOrderIso σ).symm (Fin.ext hval_u)
        have hidx_val : (r : ℕ) - 1 = (r₀ : ℕ) := congrArg Fin.val hidx_eq2
        omega
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ ({(r₀ : ℕ), (r₀ : ℕ) + 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- For every linear order `σ` on `Fin n`, `(forcedPivotSet σ).card` is at least `(n - 1) / 2`. -/
lemma div_two_le_card_forcedPivotSet (n : ℕ) (σ : LinearOrder (Fin n)) :
    (n - 1) / 2 ≤ (forcedPivotSet σ).card := by
  by_cases hn2 : n ≤ 2
  · have h0 : (n - 1) / 2 = 0 := by omega
    rw [h0]
    exact Nat.zero_le _
  · have hn_pos : 1 ≤ n := by omega
    let f : Fin n → ℕ := fun r ↦ pivotLabel σ (sigmaOrderIso σ r)
    let S_lt : Finset (Fin n) := Finset.univ.filter fun r ↦ f r < n
    let S_eq : Finset (Fin n) := Finset.univ.filter fun r ↦ f r = n
    have hpart : S_lt.card + (Finset.univ.filter fun r ↦ ¬ (f r < n)).card = n := by
      simpa [S_lt] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun r ↦ f r < n))
    have hnot_lt_eq : (Finset.univ.filter fun r ↦ ¬ (f r < n)) = S_eq := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_eq]
      have hle : f r ≤ n := pivotLabel_le σ (sigmaOrderIso σ r)
      omega
    have hSeq_le : S_eq.card ≤ 2 := card_fiber_pivotLabel_le_two σ hn_pos le_rfl
    have hSlt_ge : n - 2 ≤ S_lt.card := by
      rw [hnot_lt_eq] at hpart
      omega
    have hmaps : ∀ r ∈ S_lt, f r ∈ forcedPivotSet σ := by
      intro r hr
      rw [Finset.mem_filter] at hr
      exact (mem_forcedPivotSet σ (f r)).mpr ⟨hr.2, sigmaOrderIso σ r, rfl⟩
    have hfib :
        S_lt.card = ∑ h ∈ forcedPivotSet σ, (S_lt.filter fun r ↦ f r = h).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hsum_le :
        (∑ h ∈ forcedPivotSet σ, (S_lt.filter fun r ↦ f r = h).card) ≤
          ∑ _h ∈ forcedPivotSet σ, 2 := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      obtain ⟨hhn, v, _⟩ := (mem_forcedPivotSet σ h).mp hh
      have hh1 : 1 ≤ h := by
        have h1v := one_le_pivotLabel σ v
        omega
      have hsub : S_lt.filter (fun r ↦ f r = h) ⊆ Finset.univ.filter (fun r ↦ f r = h) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hr.2
      exact (Finset.card_le_card hsub).trans (card_fiber_pivotLabel_le_two σ hh1 (le_of_lt hhn))
    have hSlt_le : S_lt.card ≤ 2 * (forcedPivotSet σ).card := by
      rw [hfib]
      refine hsum_le.trans ?_
      simp [mul_comm]
    omega

/-- Main lower bound: for every `n : ℕ`, the inversion number of `pathReversedTournament n` is at
least `(n - 1) / 2`. -/
theorem div_two_le_invNum_pathReversedTournament (n : ℕ) :
    (n - 1) / 2 ≤ (pathReversedTournament n).invNum := by
  obtain ⟨σ, hσ⟩ := exists_fixedOrderInvNum_le_invNum (isTournament_pathReversedTournament n)
  exact (div_two_le_card_forcedPivotSet n σ).trans
    ((card_forcedPivotSet_le_fixedOrderInvNum n σ).trans hσ)

end PathCounting

end Papers.arxiv_2607_13829
