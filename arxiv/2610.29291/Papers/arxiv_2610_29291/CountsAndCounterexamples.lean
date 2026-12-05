module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.ReducedTableaux
public import Papers.arxiv_2610_29291.Monotonicity
public import Papers.arxiv_2610_29291.Examples

import Mathlib.Data.Nat.Bitwise

/-!
# Exact Evaluations, Table 2 Witnesses, and Monotonicity Counterexamples

Verified column-mask dynamic programming evaluator for `ltCount` on list-specified Young diagrams,
together with Table 2 family witnesses (Section 1), small-`n` totals (Section 4), four
non-monotonicity counterexamples on wide partitions (Section 5), and exact counts for
`(5, 4, 3, 3)` and `(6, 5, 4, 3, 3)` (Section 6).

## Main declarations

- `Papers.arxiv_2610_29291.evalLtCount`,
  `Papers.arxiv_2610_29291.ltCount_ofRowLens_eq_evalLtCount`.
- `Papers.arxiv_2610_29291.diagram54421`, `diagram8864422`, `diagram998766` (and their
  `card_*`, `isLatin_*`, `isWide_*` witnesses).
- `Papers.arxiv_2610_29291.totalLtCount_two`, `Papers.arxiv_2610_29291.totalLtCount_three`.
- `Papers.arxiv_2610_29291.counterexample_add_box_bottom_row`,
  `counterexample_prepend_equal_top_row`, `counterexample_prepend_longer_top_row`,
  `counterexample_dominance_order_wide`.
- `Papers.arxiv_2610_29291.ltCount_diagram5433`, `ltCount_ofRowLens_65433`.

## Source correspondence

Corresponds to Table 2 and Sections 4--6 of Daugherty et al. (`arXiv:2610.29291`).
-/

public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset
open YoungDiagram (IsWide IsLatin LatinTableau ltCount isLatin_iff_ltCount_pos)

/-! ### Verified Column-Mask Dynamic Programming Evaluator for `ltCount` -/

/-- Add `(k, v)` into an association list, merging counts when key `k` is already present. -/
@[expose] def assocAdd {α : Type*} [DecidableEq α] : List (α × ℕ) → α → ℕ → List (α × ℕ)
  | [], k, v => [(k, v)]
  | (k₀, v₀) :: xs, k, v =>
    if k₀ = k then (k₀, v₀ + v) :: xs else (k₀, v₀) :: assocAdd xs k v

/-- Evaluate an association list at key `q` by summing matching weights. -/
@[expose] def assocEval {α : Type*} [DecidableEq α] : List (α × ℕ) → α → ℕ
  | [], _ => 0
  | (k, v) :: xs, q => (if k = q then v else 0) + assocEval xs q

/-- Update entry `c` of `st : List ℕ` by bitwise OR with `bit`, padding with `0`s if needed. -/
@[expose] def orColMask : List ℕ → ℕ → ℕ → List ℕ
  | [], 0, bit => [bit]
  | [], c + 1, bit => 0 :: orColMask [] c bit
  | x :: xs, 0, bit => (x ||| bit) :: xs
  | x :: xs, c + 1, bit => x :: orColMask xs c bit

private theorem getD_orColMask (st : List ℕ) (c bit j : ℕ) :
    (orColMask st c bit).getD j 0 = if j = c then st.getD j 0 ||| bit else st.getD j 0 := by
  induction st generalizing c j with
  | nil => induction c generalizing j with
    | zero => cases j <;> simp [orColMask]
    | succ c ih =>
      cases j with | zero => simp [orColMask] | succ j => simpa [orColMask] using ih j
  | cons x xs ih => cases c with
    | zero => cases j <;> simp [orColMask]
    | succ c =>
      cases j with | zero => simp [orColMask] | succ j => simpa [orColMask] using ih c j

/-- Process symbols `0 .. vBound - 1` for column `c` of a row of length `rlen`. -/
@[expose] def stepRowSym (rlen c : ℕ) (st : List ℕ) (rmask cnt : ℕ) :
    ℕ → List ((List ℕ × ℕ) × ℕ) → List ((List ℕ × ℕ) × ℕ)
  | 0, acc => acc
  | v + 1, acc =>
    let acc' := stepRowSym rlen c st rmask cnt v acc
    if ((st.getD c 0 ||| rmask).testBit v) then acc'
    else assocAdd acc' (orColMask st c (1 <<< v), rmask ||| (1 <<< v)) cnt

/-- Process column `c` across all active `(st, rmask)` states. -/
@[expose] def stepRowCol (rlen c : ℕ) : List ((List ℕ × ℕ) × ℕ) → List ((List ℕ × ℕ) × ℕ)
  | [] => []
  | ((st, rmask), cnt) :: rest => stepRowSym rlen c st rmask cnt rlen (stepRowCol rlen c rest)

/-- Run columns `0 .. k - 1` of a row of length `rlen`. -/
@[expose] def runRowCols (rlen : ℕ) : ℕ → List ((List ℕ × ℕ) × ℕ) → List ((List ℕ × ℕ) × ℕ)
  | 0, init => init
  | c + 1, init => stepRowCol rlen c (runRowCols rlen c init)

/-- Project `(st, rmask)` states back to column-mask states `st`. -/
@[expose] def projectRowStates : List ((List ℕ × ℕ) × ℕ) → List (List ℕ × ℕ)
  | [] => []
  | ((st, _), cnt) :: rest => assocAdd (projectRowStates rest) st cnt

/-- Advance column-mask states by inserting one row of length `rlen`. -/
@[expose] def stepRow (rlen : ℕ) (states : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  projectRowStates (runRowCols rlen rlen (states.map fun (st, cnt) ↦ ((st, 0), cnt)))

/-- Bottom-up dynamic program over a list of row lengths `[r_0, r_1, ...]`. -/
@[expose] def dpRows : List ℕ → List (List ℕ × ℕ)
  | [] => [([], 1)]
  | r :: rs => stepRow r (dpRows rs)

/-- Total weight of all states in an association list. -/
@[expose] def sumWeights {α : Type*} : List (α × ℕ) → ℕ
  | [] => 0
  | (_, cnt) :: rest => cnt + sumWeights rest

/-- Step over symbols `0 .. vBound - 1` for column `c` in the permanent DP. -/
@[expose] def stepPermSym (m c forb mask val : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | v + 1, acc =>
    let acc' := stepPermSym m c forb mask val v acc
    if ((forb ||| mask).testBit v) then acc' else assocAdd acc' (mask ||| (1 <<< v)) val

/-- Step over column `c` across all active row-mask states in the permanent DP. -/
@[expose] def stepPermCol (m c forb : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (mask, val) :: rest => stepPermSym m c forb mask val m (stepPermCol m c forb rest)

/-- Run columns `0 .. k - 1` of the `m × m` availability-matrix permanent DP. -/
@[expose] def runPermCols (m : ℕ) (st : List ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, init => init
  | c + 1, init => stepPermCol m c (st.getD c 0) (runPermCols m st c init)

/-- Evaluate the permanent of an `m × m` availability matrix from column forbidden masks `st`. -/
@[expose] def evalPerm (m : ℕ) (st : List ℕ) : ℕ := sumWeights (runPermCols m st m [(0, 1)])

/-- Sum `evalPerm m st` weighted by multiplicity across all states `(st, cnt)`. -/
@[expose] def sumPermStates (m : ℕ) : List (List ℕ × ℕ) → ℕ
  | [] => 0
  | (st, cnt) :: rest => cnt * evalPerm m st + sumPermStates m rest

/-- Computable exact count of Latin tableaux for a sorted row-length list `L`. -/
@[expose] def evalLtCount (L : List ℕ) : ℕ :=
  match L with | [] => 1 | m :: rs => sumPermStates m (dpRows rs)

private def weightSum {α : Type*} : List (α × ℕ) → (α → ℕ) → ℕ
  | [], _ => 0
  | (a, cnt) :: rest, f => cnt * f a + weightSum rest f

private theorem weightSum_assocAdd {α : Type*} [DecidableEq α] (xs : List (α × ℕ)) (k : α)
    (v : ℕ) (f : α → ℕ) : weightSum (assocAdd xs k v) f = weightSum xs f + v * f k := by
  induction xs with
  | nil => simp [assocAdd, weightSum]
  | cons p xs ih =>
    rcases p with ⟨k₀, v₀⟩; dsimp only [assocAdd]
    by_cases hk : k₀ = k <;> simp [hk, weightSum, ih] <;> ring

private theorem weightSum_projectRowStates (ys : List ((List ℕ × ℕ) × ℕ)) (f : List ℕ → ℕ) :
    weightSum (projectRowStates ys) f = weightSum ys (fun p ↦ f p.1) := by
  induction ys with
  | nil => rfl | cons q ys ih => simp [projectRowStates, weightSum, weightSum_assocAdd, ih]; ring

private theorem finset_range_succ_eq (v : ℕ) :
    Finset.range (v + 1) = insert v (Finset.range v) := by
  ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega

private theorem weightSum_stepPermSym (m c forb mask val v : ℕ) (acc : List (ℕ × ℕ))
    (f : ℕ → ℕ) :
    weightSum (stepPermSym m c forb mask val v acc) f = weightSum acc f +
      val * ∑ u ∈ (Finset.range v).filter (fun u ↦ !((forb ||| mask).testBit u)),
        f (mask ||| (1 <<< u)) := by
  induction v with
  | zero => simp [stepPermSym]
  | succ v ih =>
    dsimp only [stepPermSym]; rw [finset_range_succ_eq, Finset.filter_insert]
    by_cases hbit : (forb ||| mask).testBit v
    · simp only [hbit, ↓reduceIte, Bool.not_true, Bool.false_eq_true, ih]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [weightSum_assocAdd, ih, Finset.sum_insert (by simp)]; ring

private theorem weightSum_stepPermCol (m c forb : ℕ) (xs : List (ℕ × ℕ)) (f : ℕ → ℕ) :
    weightSum (stepPermCol m c forb xs) f = weightSum xs (fun mask ↦
      ∑ u ∈ (Finset.range m).filter (fun u ↦ !((forb ||| mask).testBit u)),
        f (mask ||| (1 <<< u))) := by
  induction xs with
  | nil => rfl | cons p xs ih => simp only [stepPermCol, weightSum_stepPermSym, ih, weightSum]; ring

private theorem weightSum_stepRowSym (rlen c : ℕ) (st : List ℕ) (rmask cnt v : ℕ)
    (acc : List ((List ℕ × ℕ) × ℕ)) (f : List ℕ × ℕ → ℕ) :
    weightSum (stepRowSym rlen c st rmask cnt v acc) f = weightSum acc f +
      cnt * ∑ u ∈ (Finset.range v).filter (fun u ↦ !((st.getD c 0 ||| rmask).testBit u)),
        f (orColMask st c (1 <<< u), rmask ||| (1 <<< u)) := by
  induction v with
  | zero => simp [stepRowSym]
  | succ v ih =>
    dsimp only [stepRowSym]; rw [finset_range_succ_eq, Finset.filter_insert]
    by_cases hbit : (st.getD c 0 ||| rmask).testBit v
    · simp only [hbit, ↓reduceIte, Bool.not_true, Bool.false_eq_true, ih]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [weightSum_assocAdd, ih, Finset.sum_insert (by simp)]; ring

private theorem weightSum_stepRowCol (rlen c : ℕ) (xs : List ((List ℕ × ℕ) × ℕ))
    (f : List ℕ × ℕ → ℕ) :
    weightSum (stepRowCol rlen c xs) f = weightSum xs (fun p ↦
      ∑ u ∈ (Finset.range rlen).filter (fun u ↦ !((p.1.getD c 0 ||| p.2).testBit u)),
        f (orColMask p.1 c (1 <<< u), p.2 ||| (1 <<< u))) := by
  induction xs with
  | nil => rfl | cons q xs ih => simp only [stepRowCol, weightSum_stepRowSym, ih, weightSum]; ring

private def maskOf : ∀ {k m : ℕ}, (Fin k → Fin m) → ℕ
  | 0, _, _ => 0
  | k + 1, _, g => maskOf (fun c : Fin k ↦ g c.castSucc) ||| (1 <<< (g (Fin.last k)).val)

private theorem testBit_maskOf : ∀ {k m : ℕ} (g : Fin k → Fin m) (u : ℕ),
    (maskOf g).testBit u = true ↔ ∃ c : Fin k, (g c).val = u
  | 0, _, _, u => by simp [maskOf]
  | k + 1, _, g, u => by
    simp only [maskOf, Nat.testBit_lor, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq]
    rw [testBit_maskOf (fun c : Fin k ↦ g c.castSucc) u]
    refine ⟨?_, ?_⟩
    · rintro (⟨c, hc⟩ | hlast); exacts [⟨c.castSucc, hc⟩, ⟨Fin.last k, hlast⟩]
    · rintro ⟨c, hc⟩; cases c using Fin.lastCases with
      | last => exact Or.inr hc | cast c => exact Or.inl ⟨c, hc⟩

private theorem maskOf_snoc {k m : ℕ} (g : Fin k → Fin m) (u : Fin m) :
    maskOf (Fin.snoc (α := fun _ ↦ Fin m) g u) = maskOf g ||| (1 <<< u.val) := by
  dsimp only [maskOf]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

private def applyPartial (st : List ℕ) : ∀ {k m : ℕ}, (Fin k → Fin m) → List ℕ
  | 0, _, _ => st
  | k + 1, _, g =>
    orColMask (applyPartial st (fun c : Fin k ↦ g c.castSucc)) k (1 <<< (g (Fin.last k)).val)

private theorem getD_applyPartial (st : List ℕ) :
    ∀ {k m : ℕ} (g : Fin k → Fin m) (c : ℕ), (applyPartial st g).getD c 0 =
      if h : c < k then st.getD c 0 ||| (1 <<< (g ⟨c, h⟩).val) else st.getD c 0
  | 0, _, _, c => by simp [applyPartial]
  | k + 1, _, g, c => by
    dsimp only [applyPartial]
    rw [getD_orColMask, getD_applyPartial st (fun i : Fin k ↦ g i.castSucc) c]
    by_cases hck : c = k
    · subst hck; have hlast : (⟨c, Nat.lt_succ_self c⟩ : Fin (c + 1)) = Fin.last c := rfl
      simp [hlast]
    · by_cases hlt : c < k + 1
      · simp [hck, hlt, show c < k by omega]
      · simp [hck, hlt, show ¬ c < k by omega]

private theorem applyPartial_snoc (st : List ℕ) {k m : ℕ} (g : Fin k → Fin m) (u : Fin m) :
    applyPartial st (Fin.snoc (α := fun _ ↦ Fin m) g u) =
      orColMask (applyPartial st g) k (1 <<< u.val) := by
  dsimp only [applyPartial]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

private abbrev PartialPerm (m : ℕ) (st : List ℕ) (k : ℕ) : Type :=
  { g : Fin k → Fin m //
    Function.Injective g ∧ ∀ c : Fin k, !((st.getD c.val 0).testBit (g c).val) }

private instance instUniquePartialPermZero (m : ℕ) (st : List ℕ) : Unique (PartialPerm m st 0) :=
  ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun c ↦ Fin.elim0 c⟩,
   fun _ ↦ Subtype.ext (funext fun c ↦ Fin.elim0 c)⟩

private def partialPermSuccEquiv (m : ℕ) (st : List ℕ) (k : ℕ) :
    (Σ g : PartialPerm m st k, { u : Fin m // !((st.getD k 0 ||| maskOf g.1).testBit u.val) }) ≃
      PartialPerm m st (k + 1) where
  toFun p :=
    have hbit : !((st.getD k 0).testBit p.2.1.val) = true ∧
        (maskOf p.1.1).testBit p.2.1.val = false := by simpa [Nat.testBit_lor] using p.2.2
    have hne : ∀ c : Fin k, p.1.1 c ≠ p.2.1 := fun c hc ↦ Bool.false_ne_true <|
      hbit.2 ▸ (testBit_maskOf p.1.1 p.2.1.val).mpr ⟨c, congrArg Fin.val hc⟩
    ⟨Fin.snoc (α := fun _ ↦ Fin m) p.1.1 p.2.1, fun a b hab ↦ by
      cases a using Fin.lastCases with
      | last => cases b using Fin.lastCases with
        | last => rfl | cast b => exact absurd (by simpa using hab.symm) (hne b)
      | cast a => cases b using Fin.lastCases with
        | last => exact absurd (by simpa using hab) (hne a)
        | cast b => exact congrArg Fin.castSucc (p.1.2.1 (by simpa using hab)),
      fun c ↦ by cases c using Fin.lastCases with
        | last => simpa using hbit.1 | cast c => simpa using p.1.2.2 c⟩
  invFun h :=
    let g0 : Fin k → Fin m := fun c ↦ h.1 c.castSucc; let u : Fin m := h.1 (Fin.last k)
    have hum : (maskOf g0).testBit u.val = false := Bool.eq_false_iff.mpr fun htrue ↦ by
      obtain ⟨c, hc⟩ := (testBit_maskOf g0 u.val).mp htrue
      exact (Fin.castSucc_lt_last c).ne (h.2.1 (Fin.ext hc))
    ⟨⟨g0, fun _ _ hab ↦ Fin.castSucc_injective k (h.2.1 hab), fun c ↦ h.2.2 c.castSucc⟩,
      ⟨u, by simp only [Nat.testBit_lor, Bool.not_or, Bool.and_eq_true, hum, Bool.not_false,
        and_true]; simpa using h.2.2 (Fin.last k)⟩⟩
  left_inv p := by
    rcases p with ⟨⟨g, hg⟩, ⟨u, hu⟩⟩
    have hsn : (fun c : Fin k ↦ Fin.snoc (α := fun _ ↦ Fin m) g u c.castSucc) = g :=
      funext fun c ↦ by simp
    refine Sigma.ext (Subtype.ext hsn)
      ((Subtype.heq_iff_coe_eq fun x ↦ by dsimp only; rw [hsn]).mpr (by simp))
  right_inv h := Subtype.ext (funext fun c ↦ by cases c using Fin.lastCases <;> simp)

private noncomputable def partialPermAvailEquiv {μ : YoungDiagram} (m : ℕ) (T : LatinTableau μ)
    (st : List ℕ)
    (hst : ∀ c v : ℕ, (st.getD c 0).testBit v = decide (∃ i < μ.colLen c, T.val i c = v + 1)) :
    PartialPerm m st m ≃
      { σ : Equiv.Perm (Fin m) // ∀ c : Fin m, availMatrix m T c (σ c) = 1 } where
  toFun g :=
    ⟨Equiv.ofBijective g.1 ((Fintype.bijective_iff_injective_and_card g.1).mpr ⟨g.2.1, rfl⟩),
      fun c ↦ by
        have hb := g.2.2 c; rw [hst] at hb; rw [availMatrix_apply]
        split_ifs with hex
        · simp only [Equiv.ofBijective_apply] at hex; simp [hex] at hb
        · rfl⟩
  invFun σ := ⟨σ.1, σ.1.injective, fun c ↦ by
    have hav := σ.2 c; rw [availMatrix_apply] at hav; rw [hst]
    by_cases hex : ∃ i < μ.colLen c.val, T.val i c.val = (σ.1 c).val + 1 <;> simp [hex] at hav ⊢⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)

private theorem sum_filter_range_eq_subtype (m : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    (∑ u ∈ (Finset.range m).filter (fun u ↦ p u = true), f u) =
      ∑ u : { u : Fin m // p u.val = true }, f u.1.val :=
  (Finset.sum_bij (fun u _ ↦ u.1.val)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.1.isLt, u.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h)) (fun x hx ↦ ⟨⟨⟨x,
      Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩, (Finset.mem_filter.mp hx).2⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

private theorem weightSum_runPermCols (m : ℕ) (st : List ℕ) (k : ℕ) (f : ℕ → ℕ) :
    weightSum (runPermCols m st k [(0, 1)]) f = ∑ g : PartialPerm m st k, f (maskOf g.1) := by
  induction k generalizing f with
  | zero => rw [Fintype.sum_unique]; simp [runPermCols, weightSum, maskOf]
  | succ k ih =>
    rw [runPermCols, weightSum_stepPermCol, ih]
    simp_rw [sum_filter_range_eq_subtype m _ (fun u ↦ f (maskOf _ ||| (1 <<< u)))]
    refine (Fintype.sum_sigma (f := fun p : Σ g : PartialPerm m st k,
      { u : Fin m // !((st.getD k 0 ||| maskOf g.1).testBit u.val) = true } ↦
        f (maskOf p.1.1 ||| (1 <<< p.2.1.val)))).symm.trans <|
      Fintype.sum_equiv (partialPermSuccEquiv m st k) _ _ fun p ↦ ?_
    rw [show (partialPermSuccEquiv m st k p).1 = Fin.snoc (α := fun _ ↦ Fin m) p.1.1 p.2.1
      from rfl, maskOf_snoc]

private theorem weightSum_runRowCols (rlen : ℕ) (st : List ℕ) (k : ℕ) (f : List ℕ × ℕ → ℕ) :
    weightSum (runRowCols rlen k [((st, 0), 1)]) f =
      ∑ g : PartialPerm rlen st k, f (applyPartial st g.1, maskOf g.1) := by
  induction k generalizing f with
  | zero => rw [Fintype.sum_unique]; simp [runRowCols, weightSum, applyPartial, maskOf]
  | succ k ih =>
    rw [runRowCols, weightSum_stepRowCol, ih]
    trans ∑ g : PartialPerm rlen st k,
        ∑ u : { u : Fin rlen // !((st.getD k 0 ||| maskOf g.1).testBit u.val) = true },
          f (orColMask (applyPartial st g.1) k (1 <<< u.1.val), maskOf g.1 ||| (1 <<< u.1.val))
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hget : (applyPartial st g.1).getD k 0 = st.getD k 0 := by rw [getD_applyPartial]; simp
      dsimp only; simp_rw [hget]; exact sum_filter_range_eq_subtype _ _ _
    · refine (Fintype.sum_sigma (f := fun p : Σ g : PartialPerm rlen st k,
        { u : Fin rlen // !((st.getD k 0 ||| maskOf g.1).testBit u.val) = true } ↦
          f (orColMask (applyPartial st p.1.1) k (1 <<< p.2.1.val),
            maskOf p.1.1 ||| (1 <<< p.2.1.val)))).symm.trans <|
        Fintype.sum_equiv (partialPermSuccEquiv rlen st k) _ _ fun p ↦ ?_
      rw [show (partialPermSuccEquiv rlen st k p).1 =
        Fin.snoc (α := fun _ ↦ Fin rlen) p.1.1 p.2.1 from rfl, applyPartial_snoc, maskOf_snoc]

private theorem weightSum_runRowCols_map (rlen k : ℕ) (xs : List (List ℕ × ℕ))
    (f : List ℕ × ℕ → ℕ) :
    weightSum (runRowCols rlen k (xs.map fun (st, cnt) ↦ ((st, 0), cnt))) f =
      weightSum xs (fun st ↦ weightSum (runRowCols rlen k [((st, 0), 1)]) f) := by
  induction k generalizing f with
  | zero =>
    simp only [runRowCols]; induction xs with | nil => rfl | cons _ _ ih => simp [weightSum, ih]
  | succ k ih => simp only [runRowCols, weightSum_stepRowCol]; exact ih _

private theorem weightSum_stepRow (rlen : ℕ) (xs : List (List ℕ × ℕ)) (f : List ℕ → ℕ) :
    weightSum (stepRow rlen xs) f =
      weightSum xs (fun st ↦ ∑ g : PartialPerm rlen st rlen, f (applyPartial st g.1)) := by
  rw [stepRow, weightSum_projectRowStates, weightSum_runRowCols_map]
  congr 1; ext st; exact weightSum_runRowCols rlen st rlen (fun p ↦ f p.1)

private theorem ofRowLens_nil_eq_bot (h : ([] : List ℕ).SortedGE) :
    YoungDiagram.ofRowLens [] h = ⊥ :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by simp [rowLen_ofRowLens_eq_getD]

private theorem eraseRow_ofRowLens_cons (r : ℕ) (rs : List ℕ) (h : (r :: rs).SortedGE) :
    eraseRow (YoungDiagram.ofRowLens (r :: rs) h) 0 =
      YoungDiagram.ofRowLens rs (List.sortedGE_cons.mp h).2 :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by simp [rowLen_ofRowLens_eq_getD]

private theorem rowLen_zero_ofRowLens_cons (r : ℕ) (rs : List ℕ) (h : (r :: rs).SortedGE) :
    (YoungDiagram.ofRowLens (r :: rs) h).rowLen 0 = r := by
  simp [rowLen_ofRowLens_eq_getD]

private theorem avail_subtype_heq {μ : YoungDiagram} {m : ℕ} {T₁ T₂ : LatinTableau μ}
    (hT : T₁ = T₂)
    {σ₁ : { σ : Equiv.Perm (Fin m) // ∀ c : Fin m, availMatrix m T₁ c (σ c) = 1 }}
    {σ₂ : { σ : Equiv.Perm (Fin m) // ∀ c : Fin m, availMatrix m T₂ c (σ c) = 1 }}
    (hσ : σ₁.1 = σ₂.1) : HEq σ₁ σ₂ := by subst hT; exact heq_of_eq (Subtype.ext hσ)

private theorem mem_eraseRow_zero_iff {lam : YoungDiagram} {i j : ℕ} (hi : i ≠ 0) :
    (i - 1, j) ∈ eraseRow lam 0 ↔ (i, j) ∈ lam := by
  simp [mem_eraseRow, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]

private def eraseTopInv {lam : YoungDiagram} (T : LatinTableau (eraseRow lam 0))
    (σ : { σ : Equiv.Perm (Fin (lam.rowLen 0)) //
      ∀ c : Fin (lam.rowLen 0), availMatrix (lam.rowLen 0) T c (σ c) = 1 }) :
    LatinTableau lam :=
  LatinTableau.mkOfRowIcc
    (fun i j ↦ if i = 0 then (if hj : j < lam.rowLen 0 then (σ.1 ⟨j, hj⟩).val + 1 else 0)
      else T.val (i - 1) j)
    (fun i j hij ↦ by
      by_cases hi : i = 0
      · subst hi; simp [YoungDiagram.mem_iff_lt_rowLen.not.mp hij]
      · simp [hi, T.val_eq_zero_of_notMem _ _ ((mem_eraseRow_zero_iff hi).not.mpr hij)])
    (fun i j hij ↦ by
      by_cases hi : i = 0
      · subst hi; have hj := YoungDiagram.mem_iff_lt_rowLen.mp hij
        simp [hj, (σ.1 ⟨j, hj⟩).isLt]
      · simpa [hi, rowLen_eraseRow, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using
          T.val_mem_Icc_rowLen ((mem_eraseRow_zero_iff hi).mpr hij))
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
      dsimp only at heq; by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte, YoungDiagram.mem_iff_lt_rowLen.mp hj₁,
          YoungDiagram.mem_iff_lt_rowLen.mp hj₂] at heq
        exact congrArg Fin.val (σ.1.injective (Fin.ext (Nat.succ.inj heq)))
      · simp only [hi, ↓reduceIte] at heq
        exact T.row_injOn _ ((mem_eraseRow_zero_iff hi).mpr hj₁)
          ((mem_eraseRow_zero_iff hi).mpr hj₂) heq)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
      have hav : ∀ {i}, i ≠ 0 → (i, j) ∈ lam → (hj : j < lam.rowLen 0) →
          T.val (i - 1) j ≠ (σ.1 ⟨j, hj⟩).val + 1 := fun {i} h hmem hj ↦
        (availMatrix_eq_one_iff T ⟨j, hj⟩ (σ.1 ⟨j, hj⟩)).mp (σ.2 ⟨j, hj⟩) (i - 1)
          (YoungDiagram.mem_iff_lt_colLen.mp ((mem_eraseRow_zero_iff h).mpr hmem))
      dsimp only at heq; by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
      · omega
      · subst h1; simp only [↓reduceIte, h2, YoungDiagram.mem_iff_lt_rowLen.mp hi₁] at heq
        exact absurd heq.symm (hav h2 hi₂ (YoungDiagram.mem_iff_lt_rowLen.mp hi₁))
      · subst h2; simp only [h1, ↓reduceIte, YoungDiagram.mem_iff_lt_rowLen.mp hi₂] at heq
        exact absurd heq (hav h1 hi₁ (YoungDiagram.mem_iff_lt_rowLen.mp hi₂))
      · simp only [h1, h2, ↓reduceIte] at heq
        have := T.col_injOn j ((mem_eraseRow_zero_iff h1).mpr hi₁)
          ((mem_eraseRow_zero_iff h2).mpr hi₂) heq; omega)

private noncomputable def eraseTopEquiv {lam μ : YoungDiagram} {r : ℕ}
    (hrow0 : lam.rowLen 0 = r) (heq : eraseRow lam 0 = μ) :
    LatinTableau lam ≃
      Σ T : LatinTableau μ,
        { σ : Equiv.Perm (Fin r) // ∀ c : Fin r, availMatrix r T c (σ c) = 1 } := by
  subst heq; subst hrow0; exact
    { toFun := fun S ↦
        let f : Fin (lam.rowLen 0) → Fin (lam.rowLen 0) := fun c ↦ ⟨S.val 0 c.val - 1, by
          have hc := S.val_mem_Icc_rowLen (YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt)
          rw [Finset.mem_Icc] at hc; omega⟩
        have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ Fin.ext <|
          let hm₁ := YoungDiagram.mem_iff_lt_rowLen.mpr c₁.isLt
          let hm₂ := YoungDiagram.mem_iff_lt_rowLen.mpr c₂.isLt
          S.row_injOn 0 hm₁ hm₂
            (Nat.pred_inj (S.val_pos hm₁) (S.val_pos hm₂) (congrArg Fin.val heq))
        ⟨eraseRowTableau 0 S, ⟨Equiv.ofBijective f
            ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩), fun c ↦ by
          rw [availMatrix_eq_one_iff]; intro i hi
          have hme : (i, c.val) ∈ eraseRow lam 0 := YoungDiagram.mem_iff_lt_colLen.mpr hi
          rw [eraseRowTableau_val, ite_eq_left hme]; simp only [Nat.not_lt_zero, ↓reduceIte]
          have hpos := S.val_pos (YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt)
          have hσc : S.val 0 c.val - 1 + 1 = S.val 0 c.val := by omega
          change _ ≠ S.val 0 c.val - 1 + 1; rw [hσc]
          exact S.col_ne (mem_eraseRow.mp hme) (YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt)
            (Nat.succ_ne_zero i)⟩⟩
      invFun := fun p ↦ eraseTopInv p.1 p.2
      left_inv := fun S ↦ by
        ext i j
        refine (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j).trans ?_
        by_cases hi : i = 0
        · subst hi; by_cases hj : j < lam.rowLen 0
          · have h1 := S.val_pos (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
            simp only [↓reduceIte, hj, ↓reduceDIte, Equiv.ofBijective_apply]; omega
          · simp [hj, S.val_eq_zero_of_notMem 0 j (YoungDiagram.mem_iff_lt_rowLen.not.mpr hj)]
        · simp only [hi, ↓reduceIte, eraseRowTableau_val, Nat.not_lt_zero,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
          by_cases hmem : (i - 1, j) ∈ eraseRow lam 0
          · simp [hmem]
          · simp [hmem, S.val_eq_zero_of_notMem i j ((mem_eraseRow_zero_iff hi).not.mp hmem)]
      right_inv := fun ⟨T, σ⟩ ↦ by
        have hfst : eraseRowTableau 0 (eraseTopInv T σ) = T := by
          ext i j; rw [eraseRowTableau_val]
          by_cases hm : (i, j) ∈ eraseRow lam 0
          · simp only [hm, ↓reduceIte, Nat.not_lt_zero]
            exact (LatinTableau.mkOfRowIcc_val _ _ _ _ _ (i + 1) j).trans (by simp)
          · simp [hm, T.val_eq_zero_of_notMem i j hm]
        refine Sigma.ext hfst (avail_subtype_heq hfst (Equiv.ext fun c ↦ Fin.ext ?_))
        have h0 : (eraseTopInv T σ).val 0 c.val = (σ.1 c).val + 1 :=
          (LatinTableau.mkOfRowIcc_val _ _ _ _ _ 0 c.val).trans (by simp [c.isLt])
        change (eraseTopInv T σ).val 0 c.val - 1 = (σ.1 c).val
        rw [h0]; exact Nat.add_sub_cancel _ 1 }

private theorem eraseTopEquiv_fst_val {lam μ : YoungDiagram} {r : ℕ}
    (hrow0 : lam.rowLen 0 = r) (heq : eraseRow lam 0 = μ) (S : LatinTableau lam) (i c : ℕ) :
    (eraseTopEquiv hrow0 heq S).1.val i c = S.val (i + 1) c := by
  subst heq; subst hrow0; change (eraseRowTableau 0 S).val i c = S.val (i + 1) c
  rw [eraseRowTableau_val]
  by_cases hm : (i, c) ∈ eraseRow lam 0
  · simp [hm]
  · simp [hm, S.val_eq_zero_of_notMem (i + 1) c (by simpa using hm)]

private theorem eraseTopEquiv_snd_val {lam μ : YoungDiagram} {r : ℕ}
    (hrow0 : lam.rowLen 0 = r) (heq : eraseRow lam 0 = μ) (S : LatinTableau lam) (c : Fin r) :
    ((eraseTopEquiv hrow0 heq S).2.1 c).val + 1 = S.val 0 c.val := by
  subst heq; subst hrow0; change S.val 0 c.val - 1 + 1 = S.val 0 c.val
  have hpos := S.val_pos (YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt); omega

private theorem dpRows_spec (rs : List ℕ) (hrs : rs.SortedGE) :
    ∃ enc : LatinTableau (YoungDiagram.ofRowLens rs hrs) → List ℕ,
      (∀ (T : LatinTableau (YoungDiagram.ofRowLens rs hrs)) (c v : ℕ),
        ((enc T).getD c 0).testBit v =
          decide (∃ i < (YoungDiagram.ofRowLens rs hrs).colLen c, T.val i c = v + 1)) ∧
      (∀ f : List ℕ → ℕ, weightSum (dpRows rs) f =
        ∑ T : LatinTableau (YoungDiagram.ofRowLens rs hrs), f (enc T)) := by
  classical
  induction rs with
  | nil =>
    have hbot : YoungDiagram.ofRowLens [] hrs = ⊥ := ofRowLens_nil_eq_bot hrs
    refine ⟨fun _ ↦ [], fun T c v ↦ ?_, fun f ↦ ?_⟩
    · simp [hbot]
    · have hcard : Fintype.card (LatinTableau (YoungDiagram.ofRowLens [] hrs)) = 1 := by
        rw [← YoungDiagram.ltCount_def, hbot, YoungDiagram.ltCount_bot]
      simp [dpRows, weightSum, hcard]
  | cons r rs ih =>
    have hrs' : rs.SortedGE := (List.sortedGE_cons.mp hrs).2
    obtain ⟨enc₀, henc₀_bit, henc₀_sum⟩ := ih hrs'
    let lam := YoungDiagram.ofRowLens (r :: rs) hrs; let μ := YoungDiagram.ofRowLens rs hrs'
    have hrow0 : lam.rowLen 0 = r := rowLen_zero_ofRowLens_cons r rs hrs
    have heq : eraseRow lam 0 = μ := eraseRow_ofRowLens_cons r rs hrs
    let eTop := eraseTopEquiv hrow0 heq
    let enc : LatinTableau lam → List ℕ := fun S ↦ applyPartial (enc₀ (eTop S).1) (eTop S).2.1
    refine ⟨enc, fun S c v ↦ ?_, fun f ↦ ?_⟩
    · dsimp only [enc]; rw [getD_applyPartial]
      by_cases hcr : c < r
      · simp only [hcr, ↓reduceDIte, Nat.testBit_lor, henc₀_bit, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow]
        have hmem : (0, c) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; exact hcr)
        have hcol_er : (YoungDiagram.ofRowLens rs hrs').colLen c =
            (YoungDiagram.ofRowLens (r :: rs) hrs).colLen c - 1 := by
          change μ.colLen c = lam.colLen c - 1; rw [← heq, colLen_eraseRow, ite_eq_left hmem]
        have hcol_pos : 0 < (YoungDiagram.ofRowLens (r :: rs) hrs).colLen c :=
          YoungDiagram.mem_iff_lt_colLen.mp hmem
        have hfst i : (eTop S).1.val i c = S.val (i + 1) c := eraseTopEquiv_fst_val hrow0 heq S i c
        have hsnd : ((eTop S).2.1 ⟨c, hcr⟩).val + 1 = S.val 0 c :=
          eraseTopEquiv_snd_val hrow0 heq S ⟨c, hcr⟩
        rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hv⟩ ↦ ⟨i + 1, by omega, (hfst i).symm ▸ hv⟩)
            (fun heqv ↦ ⟨0, hcol_pos, hsnd ▸ heqv ▸ rfl⟩),
          fun ⟨i, hi, hv⟩ ↦ match i with
            | 0 => Or.inr (by omega) | i + 1 => Or.inl ⟨i, by omega, (hfst i) ▸ hv⟩⟩
      · simp only [hcr, ↓reduceDIte, henc₀_bit]
        have hlam0 : (YoungDiagram.ofRowLens (r :: rs) hrs).colLen c = 0 :=
          Nat.eq_zero_of_le_zero <| Nat.le_of_not_lt fun hlt ↦ hcr <| hrow0 ▸
            YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
        have hμ0 : (YoungDiagram.ofRowLens rs hrs').colLen c = 0 := by
          rw [show YoungDiagram.ofRowLens rs hrs' =
              eraseRow (YoungDiagram.ofRowLens (r :: rs) hrs) 0 from heq.symm,
            colLen_eraseRow, hlam0]; split_ifs <;> rfl
        simp [hlam0, hμ0]
    · rw [dpRows, weightSum_stepRow, henc₀_sum]
      have hinner : ∀ T : LatinTableau μ,
          (∑ g : PartialPerm r (enc₀ T) r, f (applyPartial (enc₀ T) g.1)) =
            ∑ σ : { σ : Equiv.Perm (Fin r) // ∀ c : Fin r, availMatrix r T c (σ c) = 1 },
              f (applyPartial (enc₀ T) σ.1) := fun T ↦
        Fintype.sum_equiv (partialPermAvailEquiv r T (enc₀ T) (henc₀_bit T)) _ _ fun _ ↦ rfl
      simp_rw [hinner]
      refine (Fintype.sum_sigma (f := fun p : Σ T : LatinTableau μ,
        { σ : Equiv.Perm (Fin r) // ∀ c : Fin r, availMatrix r T c (σ c) = 1 } ↦
          f (applyPartial (enc₀ p.1) p.2.1))).symm.trans <|
        Fintype.sum_equiv eTop.symm _ _ fun p ↦ by dsimp only [enc]; rw [eTop.apply_symm_apply]

private theorem evalPerm_eq_permanent_availMatrix {μ : YoungDiagram} (m : ℕ)
    (T : LatinTableau μ) (st : List ℕ)
    (hst : ∀ c v : ℕ, (st.getD c 0).testBit v = decide (∃ i < μ.colLen c, T.val i c = v + 1)) :
    evalPerm m st = Matrix.permanent (availMatrix m T) := by
  classical
  have hsw : ∀ xs : List (ℕ × ℕ), sumWeights xs = weightSum xs (fun _ ↦ 1) := fun xs ↦ by
    induction xs with | nil => rfl | cons _ _ ih => simp [sumWeights, weightSum, ih]
  rw [evalPerm, hsw, weightSum_runPermCols]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    permanent_availMatrix_eq_card]
  exact Fintype.card_congr (partialPermAvailEquiv m T st hst)

/-- Exact verification of the column-mask dynamic programming evaluator: for every weakly
decreasing list of row lengths `L`, `ltCount (YoungDiagram.ofRowLens L hL) = evalLtCount L`. -/
theorem ltCount_ofRowLens_eq_evalLtCount (L : List ℕ) (hL : L.SortedGE) :
    ltCount (YoungDiagram.ofRowLens L hL) = evalLtCount L := by
  classical
  cases L with
  | nil =>
    have hrect : YoungDiagram.ofRowLens [] hL = rectDiagram 0 0 :=
      (ofRowLens_nil_eq_bot hL).trans <|
        YoungDiagram.rowLen_injective <| funext fun i ↦ by simp [rowLen_rectDiagram]
    rw [hrect, ltCount_rectDiagram_zero, evalLtCount]
  | cons m rs =>
    have hrs : rs.SortedGE := (List.sortedGE_cons.mp hL).2
    obtain ⟨enc, henc_bit, henc_sum⟩ := dpRows_spec rs hrs
    let lam := YoungDiagram.ofRowLens (m :: rs) hL; let μ := YoungDiagram.ofRowLens rs hrs
    have hrow0 : lam.rowLen 0 = m := rowLen_zero_ofRowLens_cons m rs hL
    have heq : eraseRow lam 0 = μ := eraseRow_ofRowLens_cons m rs hL
    have hsp : ∀ xs, sumPermStates m xs = weightSum xs (evalPerm m) := fun xs ↦ by
      induction xs with | nil => rfl | cons _ _ ih => simp [sumPermStates, weightSum, ih]
    rw [evalLtCount, hsp, henc_sum, ltCount_eq_sum_permanent_availMatrix lam 0, hrow0]
    let eCast : LatinTableau (eraseRow lam 0) ≃ LatinTableau μ :=
      ⟨fun T ↦ castLatinTableau heq T, fun T ↦ castLatinTableau heq.symm T,
        fun T ↦ by ext i j; simp, fun T ↦ by ext i j; simp⟩
    refine Fintype.sum_equiv eCast _ _ fun T ↦ ?_
    rw [evalPerm_eq_permanent_availMatrix m (eCast T) (enc (eCast T)) (henc_bit (eCast T))]
    refine congrArg Matrix.permanent (Matrix.ext fun c v ↦ ?_)
    have hcol : (eraseRow lam 0).colLen c.val = μ.colLen c.val := by rw [heq]
    simp [availMatrix_apply, eCast, hcol]

private theorem ltCount_ofRowLens_eval {L : List ℕ} {hL : L.SortedGE} {n : ℕ}
    (h : evalLtCount L = n) : ltCount (YoungDiagram.ofRowLens L hL) = n :=
  (ltCount_ofRowLens_eq_evalLtCount L hL).trans h

private theorem test_eval_65321 : evalLtCount [6, 5, 3, 2, 1] = 584 := by decide
private theorem test_eval_65433 : evalLtCount [6, 5, 4, 3, 3] = 576 := by decide

/-! ### Smallest Family Shapes from Table 2 -/

private theorem colLen_zero_ofRowLens_of_pos (L : List ℕ) (hL : L.SortedGE)
    (hpos : ∀ x ∈ L, 0 < x) : (YoungDiagram.ofRowLens L hL).colLen 0 = L.length := by
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens hpos]

private theorem rowLen_ofRowLens_eq_zero (L : List ℕ) (hL : L.SortedGE) {i : ℕ}
    (hi : L.length ≤ i) : (YoungDiagram.ofRowLens L hL).rowLen i = 0 := by
  rw [rowLen_ofRowLens_eq_getD, List.getD_eq_default _ _ hi]

private theorem card_ofRowLens (L : List ℕ) (hL : L.SortedGE) :
    (YoungDiagram.ofRowLens L hL).card = L.sum := by
  have hle : (YoungDiagram.ofRowLens L hL).colLen 0 ≤ L.length := Nat.le_of_not_lt fun hlt ↦ by
    have hm := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    rw [rowLen_ofRowLens_eq_getD, List.getD_eq_default _ _ le_rfl] at hm; omega
  rw [YoungDiagram.card_eq_sum_range_rowLen _ hle]
  simp only [rowLen_ofRowLens_eq_getD, ← Fin.sum_univ_eq_sum_range]; simp

/-- The Young diagram `(5, 4, 4, 2, 1)` of size `16`. -/
@[expose] def diagram54421 : YoungDiagram := YoungDiagram.ofRowLens [5, 4, 4, 2, 1] (by decide)

/-- Definitional formula for `diagram54421`. -/
theorem diagram54421_def : diagram54421 = YoungDiagram.ofRowLens [5, 4, 4, 2, 1] (by decide) := rfl

/-- Number of boxes in `(5, 4, 4, 2, 1)` is `16`. -/
@[simp] theorem card_diagram54421 : diagram54421.card = 16 := by
  rw [diagram54421_def, card_ofRowLens]; decide

/-- The Young diagram `(5, 4, 4, 2, 1)` is Latin via the repeated-part gap construction with
repeated part `4` at row `1` and gap `3`. -/
theorem isLatin_diagram54421 : IsLatin diagram54421 := by
  rw [diagram54421_def]
  refine isLatin_of_repeated_part_exists_gap (r := 1) (p := 4) (m := 3)
    (by rw [colLen_zero_ofRowLens_of_pos _ _ (by decide)]; decide)
    (by simp [rowLen_ofRowLens_eq_getD]) (by simp [rowLen_ofRowLens_eq_getD]) ?_
    (by decide) (by decide) ?_ ?_
  · intro i₁ i₂ h12 hi₂ hne
    have hi₂_lt : i₂ < 5 := by
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
      by_contra! hge; rw [rowLen_ofRowLens_eq_zero _ _ (by simpa using hge)] at hlt; omega
    have hi₁_lt : i₁ < 5 := by omega
    interval_cases i₁ <;> interval_cases i₂ <;> simp_all [rowLen_ofRowLens_eq_getD]
  all_goals
    intro j; rcases Nat.lt_or_ge j 5 with hj | hj
    · interval_cases j <;> simp [rowLen_ofRowLens_eq_getD]
    · rw [rowLen_ofRowLens_eq_zero _ _ (by simpa using hj)]; decide

/-- The Young diagram `(5, 4, 4, 2, 1)` is wide. -/
theorem isWide_diagram54421 : IsWide diagram54421 := isLatin_diagram54421.isWide

/-- The Young diagram `(8, 8, 6, 4, 4, 2, 2)` of size `34`. -/
@[expose] def diagram8864422 : YoungDiagram :=
  YoungDiagram.ofRowLens [8, 8, 6, 4, 4, 2, 2] (by decide)

/-- Definitional formula for `diagram8864422`. -/
theorem diagram8864422_def :
    diagram8864422 = YoungDiagram.ofRowLens [8, 8, 6, 4, 4, 2, 2] (by decide) := rfl

/-- Number of boxes in `(8, 8, 6, 4, 4, 2, 2)` is `34`. -/
@[simp] theorem card_diagram8864422 : diagram8864422.card = 34 := by
  rw [diagram8864422_def, card_ofRowLens]; decide

/-- The Young diagram `(8, 8, 6, 4, 4, 2, 2)` is Latin via the GCD-multiplicity construction with
common divisor `2` and maximum multiplicity `2`. -/
theorem isLatin_diagram8864422 : IsLatin diagram8864422 := by
  rw [diagram8864422_def]
  refine isLatin_of_gcd_ge_maxMult (w := 2) (by decide) (fun i ↦ ?_) fun k _ ↦ ?_
  · rcases Nat.lt_or_ge i 7 with hi | hi
    · interval_cases i <;> simp [rowLen_ofRowLens_eq_getD]
    · rw [rowLen_ofRowLens_eq_zero _ _ (by simpa using hi)]; simp
  · rw [YoungDiagram.rowMult_def, colLen_zero_ofRowLens_of_pos _ _ (by decide)]
    simp_rw [rowLen_ofRowLens_eq_getD]; rcases Nat.lt_or_ge k 9 with hk9 | hk9
    · interval_cases k <;> decide
    · rw [Finset.filter_eq_empty_iff.mpr (fun i hi ↦ by
        have hi7 : i < 7 := Finset.mem_range.mp hi; interval_cases i <;> simp <;> omega),
        Finset.card_empty]; omega

/-- The Young diagram `(8, 8, 6, 4, 4, 2, 2)` is wide. -/
theorem isWide_diagram8864422 : IsWide diagram8864422 := isLatin_diagram8864422.isWide

/-- The Young diagram `(9, 9, 8, 7, 6, 6)` of size `45`. -/
@[expose] def diagram998766 : YoungDiagram :=
  YoungDiagram.ofRowLens [9, 9, 8, 7, 6, 6] (by decide)

/-- Definitional formula for `diagram998766`. -/
theorem diagram998766_def :
    diagram998766 = YoungDiagram.ofRowLens [9, 9, 8, 7, 6, 6] (by decide) := rfl

/-- Number of boxes in `(9, 9, 8, 7, 6, 6)` is `45`. -/
@[simp] theorem card_diagram998766 : diagram998766.card = 45 := by
  rw [diagram998766_def, card_ofRowLens]; decide

/-- The Young diagram `(9, 9, 8, 7, 6, 6)` is Latin, as its height `6` is at most its last row
length `6`. -/
theorem isLatin_diagram998766 : IsLatin diagram998766 := by
  rw [diagram998766_def]; refine isLatin_of_colLen_le_rowLen_last ?_
  rw [colLen_zero_ofRowLens_of_pos _ _ (by decide)]; simp [rowLen_ofRowLens_eq_getD]

/-- The Young diagram `(9, 9, 8, 7, 6, 6)` is wide. -/
theorem isWide_diagram998766 : IsWide diagram998766 := isLatin_diagram998766.isWide

/-! ### Small-Order Total Counts `LT(2)` and `LT(3)` (Section 4) -/

private def partOf {n : ℕ} (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    n.Partition :=
  ⟨(L : Multiset ℕ), fun hx ↦ hpos _ (Multiset.mem_coe.mp hx), by simpa using hsum⟩

private theorem partOf_ne_of_length_ne {n : ℕ} {L₁ L₂ : List ℕ} {h1 h1s h2 h2s}
    (hne : L₁.length ≠ L₂.length) : partOf (n := n) L₁ h1 h1s ≠ partOf L₂ h2 h2s := fun h ↦
  hne (by simpa [partOf] using congrArg (fun q : n.Partition ↦ q.parts.card) h)

private theorem ofPartition_partOf_ofRowLens {n : ℕ} (L : List ℕ) (hL : L.SortedGE)
    (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    YoungDiagram.ofPartition (partOf L hpos hsum) = YoungDiagram.ofRowLens L hL :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    have hsort : (L : Multiset ℕ).sort (· ≥ ·) = L := List.Perm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort _ _) hL.pairwise
      (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq])
    rw [YoungDiagram.rowLen_ofPartition, partOf, hsort, rowLen_ofRowLens_eq_getD]

private theorem part_eq_of_sort {n : ℕ} {p : n.Partition} {L : List ℕ}
    (h : p.parts.sort (· ≥ ·) = L) {hp hs} : p = partOf L hp hs :=
  Nat.Partition.ext (by rw [← Multiset.sort_eq p.parts (· ≥ ·), h]; rfl)

private theorem partition_sort_spec {n : ℕ} (p : n.Partition) :
    (p.parts.sort (· ≥ ·)).SortedGE ∧ (∀ x ∈ p.parts.sort (· ≥ ·), 0 < x) ∧
      (p.parts.sort (· ≥ ·)).sum = n :=
  ⟨(Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE,
    fun _ hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx),
    by simp⟩

private theorem list_two_cases (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = 2) :
    L = [2] ∨ L = [1, 1] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; exact Or.inl (by simp [hsum])
  · have := hpos a (by simp); have := hpos b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inr (by simp [show a = 1 by omega, show b = 1 by omega])
  · have := hpos a (by simp); have := hpos b (by simp); have := hpos c (by simp)
    simp only [List.sum_cons] at hsum; omega

private theorem list_three_cases (L : List ℕ) (hL : L.SortedGE) (hpos : ∀ x ∈ L, 0 < x)
    (hsum : L.sum = 3) : L = [3] ∨ L = [2, 1] ∨ L = [1, 1, 1] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; exact Or.inl (by simp [hsum])
  · have := hpos a (by simp); have := hpos b (by simp)
    have := (List.sortedGE_cons.mp hL).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inr (Or.inl (by simp [show a = 2 by omega, show b = 1 by omega]))
  · have := hpos a (by simp); have := hpos b (by simp); have := hpos c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inr (Or.inr (by simp [show a = 1 by omega, show b = 1 by omega,
      show c = 1 by omega]))
  · have := hpos a (by simp); have := hpos b (by simp); have := hpos c (by simp)
    have := hpos d (by simp); simp only [List.sum_cons] at hsum; omega

/-- The total number of Latin tableaux over all partitions of `2` equals `2`. -/
theorem totalLtCount_two : totalLtCount 2 = 2 := by
  let p2 := partOf (n := 2) [2] (by decide) (by decide)
  let p11 := partOf (n := 2) [1, 1] (by decide) (by decide)
  have huniv : (Finset.univ : Finset (2 : ℕ).Partition) = {p2, p11} := by
    ext p; obtain ⟨_, hpos, hsum⟩ := partition_sort_spec p
    rcases list_two_cases _ hpos hsum with h | h <;> simp [p2, p11, part_eq_of_sort h]
  rw [totalLtCount_def, huniv, Finset.sum_pair (partOf_ne_of_length_ne (by decide)),
    ofPartition_partOf_ofRowLens [2] (by decide), ofPartition_partOf_ofRowLens [1, 1] (by decide),
    ltCount_ofRowLens_eq_evalLtCount, ltCount_ofRowLens_eq_evalLtCount]; decide

/-- The total number of Latin tableaux over all partitions of `3` equals `7`. -/
theorem totalLtCount_three : totalLtCount 3 = 7 := by
  let p3 := partOf (n := 3) [3] (by decide) (by decide)
  let p21 := partOf (n := 3) [2, 1] (by decide) (by decide)
  let p111 := partOf (n := 3) [1, 1, 1] (by decide) (by decide)
  have huniv : (Finset.univ : Finset (3 : ℕ).Partition) = {p3, p21, p111} := by
    ext p; obtain ⟨hL, hpos, hsum⟩ := partition_sort_spec p
    rcases list_three_cases _ hL hpos hsum with h | h | h <;>
      simp [p3, p21, p111, part_eq_of_sort h]
  rw [totalLtCount_def, huniv, Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨partOf_ne_of_length_ne (by decide), partOf_ne_of_length_ne (by decide)⟩),
    Finset.sum_pair (partOf_ne_of_length_ne (by decide)),
    ofPartition_partOf_ofRowLens [3] (by decide), ofPartition_partOf_ofRowLens [2, 1] (by decide),
    ofPartition_partOf_ofRowLens [1, 1, 1] (by decide), ltCount_ofRowLens_eq_evalLtCount,
    ltCount_ofRowLens_eq_evalLtCount, ltCount_ofRowLens_eq_evalLtCount]; decide

/-! ### Non-Monotonicity Counterexamples on Wide Partitions (Section 5) -/

private theorem ofRowLens_cons_eq_insertRow (r : ℕ) (L : List ℕ) (hL : L.SortedGE)
    (hrL : (r :: L).SortedGE) :
    YoungDiagram.ofRowLens (r :: L) hrL = (YoungDiagram.ofRowLens L hL).insertRow r := by
  have hm : (YoungDiagram.ofRowLens L hL).rowLen 0 ≤ r := by
    rw [rowLen_ofRowLens_eq_getD]
    cases L with
    | nil => simp
    | cons a as => simpa using (List.sortedGE_cons.mp hrL).1 a List.mem_cons_self
  exact YoungDiagram.rowLen_injective <| funext fun i ↦ by
    cases i <;> simp [rowLen_ofRowLens_eq_getD, YoungDiagram.rowLen_insertRow_zero_of_le hm,
      YoungDiagram.rowLen_insertRow_succ hm]

private theorem sum_range_rowLen_ofRowLens_of_le (L : List ℕ) (hL : L.SortedGE) {k : ℕ}
    (hk : L.length ≤ k) :
    ∑ i ∈ Finset.range k, (YoungDiagram.ofRowLens L hL).rowLen i =
      ∑ i ∈ Finset.range L.length, (YoungDiagram.ofRowLens L hL).rowLen i := by
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hk) fun i _ hi ↦ ?_).symm
  rw [rowLen_ofRowLens_eq_zero L hL (Nat.le_of_not_lt (by simpa using hi))]

/-- Adding a box to the bottom row can decrease the number of Latin tableaux between wide
partitions: `(4, 4, 2, 2)` has `8` Latin tableaux whereas `(4, 4, 2, 1)` has `12`. -/
theorem counterexample_add_box_bottom_row :
    let μ := YoungDiagram.ofRowLens [4, 4, 2, 1] (by decide)
    let lam := YoungDiagram.ofRowLens [4, 4, 2, 2] (by decide)
    IsWide μ ∧ IsWide lam ∧ ltCount lam = 8 ∧ ltCount μ = 12 ∧ ltCount lam < ltCount μ := by
  intro μ lam
  have hμ : ltCount μ = 12 := ltCount_ofRowLens_eval (by decide)
  have hlam : ltCount lam = 8 := ltCount_ofRowLens_eval (by decide)
  exact ⟨(isLatin_iff_ltCount_pos.mpr (by omega)).isWide,
    (isLatin_iff_ltCount_pos.mpr (by omega)).isWide, hlam, hμ, by omega⟩

/-- Prepending a top row of equal length can decrease the number of Latin tableaux between wide
partitions: `(3, 3, 2)` has `4` Latin tableaux whereas `(3, 2)` has `6`. -/
theorem counterexample_prepend_equal_top_row :
    let μ := YoungDiagram.ofRowLens [3, 2] (by decide)
    let lam := YoungDiagram.ofRowLens [3, 3, 2] (by decide)
    IsWide μ ∧ IsWide lam ∧ lam = μ.insertRow 3 ∧
      ltCount lam = 4 ∧ ltCount μ = 6 ∧ ltCount lam < ltCount μ := by
  intro μ lam
  have hμ : ltCount μ = 6 := ltCount_ofRowLens_eval (by decide)
  have hlam : ltCount lam = 4 := ltCount_ofRowLens_eval (by decide)
  exact ⟨(isLatin_iff_ltCount_pos.mpr (by omega)).isWide,
    (isLatin_iff_ltCount_pos.mpr (by omega)).isWide,
    ofRowLens_cons_eq_insertRow 3 [3, 2] (by decide) (by decide),
    hlam, hμ, by omega⟩

/-- Prepending a strictly longer top row can decrease the number of Latin tableaux between wide
partitions: `(5, 4, 4, 3, 1)` has `32` Latin tableaux whereas `(4, 4, 3, 1)` has `40`. -/
theorem counterexample_prepend_longer_top_row :
    let μ := YoungDiagram.ofRowLens [4, 4, 3, 1] (by decide)
    let lam := YoungDiagram.ofRowLens [5, 4, 4, 3, 1] (by decide)
    IsWide μ ∧ IsWide lam ∧ lam = μ.insertRow 5 ∧
      ltCount lam = 32 ∧ ltCount μ = 40 ∧ ltCount lam < ltCount μ := by
  intro μ lam
  have hμ : ltCount μ = 40 := ltCount_ofRowLens_eval (by decide)
  have hlam : ltCount lam = 32 := ltCount_ofRowLens_eval (by decide)
  exact ⟨(isLatin_iff_ltCount_pos.mpr (by omega)).isWide,
    (isLatin_iff_ltCount_pos.mpr (by omega)).isWide,
    ofRowLens_cons_eq_insertRow 5 [4, 4, 3, 1] (by decide) (by decide),
    hlam, hμ, by omega⟩

/-- Dominance order on wide partitions does not preserve `ltCount`: at size `17`, `(7, 4, 3, 2, 1)`
dominates `(6, 5, 3, 2, 1)`, yet `ltCount (7, 4, 3, 2, 1) = 486 < 584 = ltCount (6, 5, 3, 2, 1)`. -/
theorem counterexample_dominance_order_wide :
    let μ := YoungDiagram.ofRowLens [6, 5, 3, 2, 1] (by decide)
    let lam := YoungDiagram.ofRowLens [7, 4, 3, 2, 1] (by decide)
    IsWide μ ∧ IsWide lam ∧ μ.card = 17 ∧ lam.card = 17 ∧ lam.Dominates μ ∧
      ltCount lam = 486 ∧ ltCount μ = 584 ∧ ltCount lam < ltCount μ := by
  intro μ lam
  have hμ : ltCount μ = 584 := ltCount_ofRowLens_eval test_eval_65321
  have heq_ext : lam = extStaircase 5 2 := YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rcases Nat.lt_or_ge i 5 with hi | hi
    · interval_cases i <;> simp [lam, rowLen_ofRowLens_eq_getD, rowLen_extStaircase]
    · dsimp only [lam]
      rw [rowLen_ofRowLens_eq_zero _ _ (by simpa using hi), rowLen_extStaircase]
      split_ifs <;> omega
  have hlam : ltCount lam = 486 := by rw [heq_ext, ltCount_extStaircase]; decide
  have hcardμ : μ.card = 17 := by dsimp only [μ]; rw [card_ofRowLens]; decide
  have hcardlam : lam.card = 17 := by dsimp only [lam]; rw [card_ofRowLens]; decide
  have hdom : lam.Dominates μ := by
    rw [YoungDiagram.dominates_iff]; intro k; rcases Nat.lt_or_ge k 5 with hk | hk
    · interval_cases k <;> simp [Finset.sum_range_succ, lam, μ, rowLen_ofRowLens_eq_getD]
    · dsimp only [lam, μ]
      rw [sum_range_rowLen_ofRowLens_of_le [7, 4, 3, 2, 1] _ (by simpa using hk),
        sum_range_rowLen_ofRowLens_of_le [6, 5, 3, 2, 1] _ (by simpa using hk)]
      simp [Finset.sum_range_succ, rowLen_ofRowLens_eq_getD]
  exact ⟨(isLatin_iff_ltCount_pos.mpr (by omega)).isWide,
    (isLatin_iff_ltCount_pos.mpr (by omega)).isWide, hcardμ, hcardlam, hdom, hlam, hμ, by omega⟩

/-! ### Exact Counts for `(5, 4, 3, 3)` and `(6, 5, 4, 3, 3)` (Section 6) -/

/-- The Young diagram `(5, 4, 3, 3)` has exactly `144` Latin tableaux. -/
theorem ltCount_diagram5433 : ltCount diagram5433 = 144 := by
  have heq : diagram5433 = YoungDiagram.ofRowLens [5, 4, 3, 3] (by decide) :=
    YoungDiagram.rowLen_injective <| funext fun i ↦ by
      rcases Nat.lt_or_ge i 4 with hi | hi
      · interval_cases i <;> simp [rowLen_diagram5433, rowLen_ofRowLens_eq_getD]
      · rw [rowLen_ofRowLens_eq_zero _ _ (by simpa using hi), rowLen_diagram5433]
        split_ifs <;> omega
  rw [heq]; exact ltCount_ofRowLens_eval (by decide)

/-- The Young diagram `(6, 5, 4, 3, 3)` has exactly `576` Latin tableaux. -/
theorem ltCount_ofRowLens_65433 :
    ltCount (YoungDiagram.ofRowLens [6, 5, 4, 3, 3] (by decide)) = 576 :=
  ltCount_ofRowLens_eval test_eval_65433

end Papers.arxiv_2610_29291
