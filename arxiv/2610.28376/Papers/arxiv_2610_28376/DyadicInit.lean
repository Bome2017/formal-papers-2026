module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.ConstructionShrink
public import Papers.arxiv_2610_28376.DyadicColouring

/-!
# Dyadic Dummy Areas, Covering Expansion, and Initial State on $\mathbb{R}$

This module provides the outer dyadic square areas and initial $\mathbb{R}$-covering setup for
Subsection 4.8 (`sec:extend`, `thm:Lason-counterex`) under standard Lean axioms:

- Dyadic outer type-$\mathrm{a}$ square areas `leftDummy i` and `rightDummy i` with their
  witness margins and overlap-freeness.
- Two-sided covering expansion (`isAdmissibleCovering_expand`, `expandConstrState`) preserving
  admissibility and witness margins.
- Initial covering `realInitCovering`, shortest monochromatic interval length
  `lmin_dyadicBaseColouring`, and initial state `realInitState`.

## Main declarations

- `Papers.«arxiv-2610.28376».leftDummy`, `Papers.«arxiv-2610.28376».rightDummy`: dyadic outer
  type-$\mathrm{a}$ square areas.
- `Papers.«arxiv-2610.28376».isAdmissibleCovering_expand`,
  `Papers.«arxiv-2610.28376».expandConstrState`: two-sided covering expansion.
- `Papers.«arxiv-2610.28376».realCenterArea`, `Papers.«arxiv-2610.28376».realInitCovering`,
  `Papers.«arxiv-2610.28376».lmin_dyadicBaseColouring`,
  `Papers.«arxiv-2610.28376».realInitState`: initial $\mathbb{R}$ covering setup.

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsection 4.8 (`sec:extend`,
  `fig:base-col-R`, `thm:Lason-counterex`).

-/

public section

namespace Papers.arxiv_2610_28376

open Function MeasureTheory Set
open scoped ENNReal

/-! ### Dyadic dummy square areas (`leftDummy`, `rightDummy`) -/

/-- Left-ray type-$\mathrm{a}$ dyadic square area $[-2^i + 1, -2^{i-1} + 1]$ for $i \ge 2$. -/
def leftDummy (i : ℕ) : SquareArea :=
  ⟨-(2 : ℝ) ^ i + 1, -(2 : ℝ) ^ (i - 1) + 1, .typeA,
    dyadicLeftColour (i + 1), dyadicLeftColour i, dyadicLeftColour (i - 1)⟩

/-- Right-ray type-$\mathrm{a}$ dyadic square area $[2^{i-1} - 1, 2^i - 1]$ for $i \ge 2$. -/
def rightDummy (i : ℕ) : SquareArea :=
  ⟨(2 : ℝ) ^ (i - 1) - 1, (2 : ℝ) ^ i - 1, .typeA,
    dyadicRightColour (i - 1), dyadicRightColour i, dyadicRightColour (i + 1)⟩

@[simp]
theorem leftDummy_x (i : ℕ) : (leftDummy i).x = -(2 : ℝ) ^ i + 1 := by rfl

@[simp]
theorem leftDummy_y (i : ℕ) : (leftDummy i).y = -(2 : ℝ) ^ (i - 1) + 1 := by rfl

@[simp]
theorem leftDummy_kind (i : ℕ) : (leftDummy i).kind = .typeA := by rfl

@[simp]
theorem rightDummy_x (i : ℕ) : (rightDummy i).x = (2 : ℝ) ^ (i - 1) - 1 := by rfl

@[simp]
theorem rightDummy_y (i : ℕ) : (rightDummy i).y = (2 : ℝ) ^ i - 1 := by rfl

@[simp]
theorem rightDummy_kind (i : ℕ) : (rightDummy i).kind = .typeA := by rfl

private lemma two_pow_pred_eq {i : ℕ} (hi : 1 ≤ i) :
    (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
  cases i with
  | zero => omega
  | succ n => rw [pow_succ']; simp

theorem leftDummy_length {i : ℕ} (hi : 1 ≤ i) :
    (leftDummy i).length = (2 : ℝ) ^ (i - 1) := by
  rw [SquareArea.length_eq, leftDummy_x, leftDummy_y]
  have hpow := two_pow_pred_eq hi
  linarith

theorem rightDummy_length {i : ℕ} (hi : 1 ≤ i) :
    (rightDummy i).length = (2 : ℝ) ^ (i - 1) := by
  rw [SquareArea.length_eq, rightDummy_x, rightDummy_y]
  have hpow := two_pow_pred_eq hi
  linarith

theorem leftDummy_validWit_base {i : ℕ} (hi : 2 ≤ i) :
    (leftDummy i).ValidWit dyadicBaseColouring 1 := by
  rw [leftDummy, SquareArea.validWit_typeA_iff, isTypeAWit_def]
  have hperm : IsColourPerm (dyadicLeftColour (i + 1)) (dyadicLeftColour i)
      (dyadicLeftColour (i - 1)) := by
    have h := isColourPerm_dyadicLeftColour (i - 1)
    rwa [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at h
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 2) := one_le_pow₀ (by norm_num)
  have hpow1 : (2 : ℝ) ^ (i - 1) = 2 * (2 : ℝ) ^ (i - 2) := by
    simpa [show i - 1 - 1 = i - 2 by omega] using two_pow_pred_eq (i := i - 1) (by omega)
  have hpow2 : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := two_pow_pred_eq (by omega)
  have hpow3 : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ']
  refine ⟨hperm, by linarith, by norm_num, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact dyadicBaseColouring_of_mem_left (by omega) ⟨by linarith [ht.1], ht.2⟩
  · exact dyadicBaseColouring_of_mem_left (by omega) ht
  · have ht' : t ∈ Ico (-(2 : ℝ) ^ (i - 1) + 1) (-(2 : ℝ) ^ (i - 1 - 1) + 1) := by
      rw [show i - 1 - 1 = i - 2 by omega]
      exact ⟨ht.1, by linarith [ht.2]⟩
    exact dyadicBaseColouring_of_mem_left (by omega) ht'

theorem rightDummy_validWit_base {i : ℕ} (hi : 2 ≤ i) :
    (rightDummy i).ValidWit dyadicBaseColouring 1 := by
  rw [rightDummy, SquareArea.validWit_typeA_iff, isTypeAWit_def]
  have hperm : IsColourPerm (dyadicRightColour (i - 1)) (dyadicRightColour i)
      (dyadicRightColour (i + 1)) := by
    have h := isColourPerm_dyadicRightColour (i - 1)
    rwa [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at h
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 2) := one_le_pow₀ (by norm_num)
  have hpow1 : (2 : ℝ) ^ (i - 1) = 2 * (2 : ℝ) ^ (i - 2) := by
    simpa [show i - 1 - 1 = i - 2 by omega] using two_pow_pred_eq (i := i - 1) (by omega)
  have hpow2 : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := two_pow_pred_eq (by omega)
  have hpow3 : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ']
  refine ⟨hperm, by linarith, by norm_num, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht' : t ∈ Ico ((2 : ℝ) ^ (i - 1 - 1) - 1) ((2 : ℝ) ^ (i - 1) - 1) := by
      rw [show i - 1 - 1 = i - 2 by omega]
      exact ⟨by linarith [ht.1], ht.2⟩
    exact dyadicBaseColouring_of_mem_right (by omega) ht'
  · exact dyadicBaseColouring_of_mem_right (by omega) ht
  · exact dyadicBaseColouring_of_mem_right (by omega) ⟨ht.1, by linarith [ht.2]⟩

theorem leftDummy_validWit_of_eqOn {i : ℕ} (hi : 2 ≤ i) {g : ℝ → Colour}
    (hg : ∀ t : ℝ, t ≤ -(2 : ℝ) ^ (i - 2) + 1 → g t = dyadicBaseColouring t) :
    (leftDummy i).ValidWit g 1 := by
  refine (leftDummy_validWit_base hi).congr_Ico fun t ht ↦ hg t ?_
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 2) := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (i - 1) = 2 * (2 : ℝ) ^ (i - 2) := by
    simpa [show i - 1 - 1 = i - 2 by omega] using two_pow_pred_eq (i := i - 1) (by omega)
  rw [leftDummy_y] at ht
  linarith [ht.2]

theorem rightDummy_validWit_of_eqOn {i : ℕ} (hi : 2 ≤ i) {g : ℝ → Colour}
    (hg : ∀ t : ℝ, (2 : ℝ) ^ (i - 2) - 1 ≤ t → g t = dyadicBaseColouring t) :
    (rightDummy i).ValidWit g 1 := by
  refine (rightDummy_validWit_base hi).congr_Ico fun t ht ↦ hg t ?_
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 2) := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (i - 1) = 2 * (2 : ℝ) ^ (i - 2) := by
    simpa [show i - 1 - 1 = i - 2 by omega] using two_pow_pred_eq (i := i - 1) (by omega)
  rw [rightDummy_x] at ht
  linarith [ht.1]

theorem overlapFree_leftDummy {i : ℕ} (hi : 1 ≤ i) :
    OverlapFree (leftDummy (i + 1)) (leftDummy i) := by
  rw [overlapFree_def, leftDummy_x, leftDummy_y, leftDummy_x, leftDummy_y]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
  have hpow1 : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := two_pow_pred_eq hi
  have hpow2 : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ']
  rw [Nat.add_sub_cancel]
  exact ⟨by linarith, rfl, by linarith⟩

theorem overlapFree_rightDummy {i : ℕ} (hi : 1 ≤ i) :
    OverlapFree (rightDummy i) (rightDummy (i + 1)) := by
  rw [overlapFree_def, rightDummy_x, rightDummy_y, rightDummy_x, rightDummy_y]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
  have hpow1 : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := two_pow_pred_eq hi
  have hpow2 : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ']
  rw [Nat.add_sub_cancel]
  exact ⟨by linarith, rfl, by linarith⟩

/-! ### Covering expansion (`isAdmissibleCovering_expand`, `expandConstrState`) -/

theorem isAdmissibleCovering_expand {g : ℝ → Colour} {S : List SquareArea} {L R : SquareArea}
    (hlen : 2 ≤ S.length) (hS : IsAdmissibleCovering g S)
    (hL_val : L.Valid g) (hR_val : R.Valid g)
    (hL_kind : L.kind = .typeA) (hR_kind : R.kind = .typeA)
    (hL_free : OverlapFree L (S[0]'(by omega)))
    (hR_free : OverlapFree (S[S.length - 1]'(by omega)) R) :
    IsAdmissibleCovering g (L :: (S ++ [R])) := by
  rw [isAdmissibleCovering_def]
  have hlen' : (L :: (S ++ [R])).length = S.length + 2 := by simp
  have hfirst : (L :: (S ++ [R]))[0]'(by omega) = L := rfl
  have hlast : (L :: (S ++ [R]))[(L :: (S ++ [R])).length - 1]'(by omega) = R := by simp
  have hmid : ∀ (k : ℕ) (hk : k < S.length),
      (L :: (S ++ [R]))[k + 1]'(by simp; omega) = S[k]'hk := fun k hk ↦ by
    rw [List.getElem_cons_succ, List.getElem_append_left hk]
  refine ⟨by omega, fun I hI ↦ ?_, by rw [hfirst, hL_kind], by rw [hlast, hR_kind],
    fun i hi ↦ ?_, fun i hi hbl ↦ ?_, fun i hi hbr ↦ ?_⟩
  · simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hI
    rcases hI with rfl | hIS | rfl
    · exact hL_val
    · exact hS.valid hIS
    · exact hR_val
  · cases i with
    | zero =>
      have h1 : (L :: (S ++ [R]))[1]'hi = S[0]'(by omega) := hmid 0 (by omega)
      rw [hfirst, h1]
      exact (admissiblePair_def _ _).mpr (Or.inl hL_free)
    | succ k =>
      have hi' : k + 1 + 1 < S.length + 2 := hlen' ▸ hi
      by_cases hk : k + 1 < S.length
      · have ha : (L :: (S ++ [R]))[k + 1]'(by simp; omega) = S[k]'(by omega) :=
          hmid k (by omega)
        have hb : (L :: (S ++ [R]))[k + 2]'hi = S[k + 1]'hk := hmid (k + 1) hk
        rw [ha, hb]
        exact hS.pair k hk
      · have hkeq : k = S.length - 1 := by omega
        have ha : (L :: (S ++ [R]))[k + 1]'(by simp; omega) = S[S.length - 1]'(by omega) := by
          have := hmid k (by omega)
          simpa [hkeq] using this
        have hb : (L :: (S ++ [R]))[k + 2]'hi = R := by
          have heq : k + 2 = (L :: (S ++ [R])).length - 1 := by rw [hlen']; omega
          simpa only [heq] using hlast
        rw [ha, hb]
        exact (admissiblePair_def _ _).mpr (Or.inl hR_free)
  · cases i with
    | zero =>
      rw [hfirst, hL_kind] at hbl
      exact absurd hbl SquareAreaKind.not_isTypeBl_typeA
    | succ k =>
      have hi' : k + 1 < S.length + 2 := hlen' ▸ hi
      by_cases hk : k < S.length
      · have hk1 : (L :: (S ++ [R]))[k + 1]'hi = S[k]'hk := hmid k hk
        have hbl' : (S[k]'hk).kind.isTypeBl := by simpa [hk1] using hbl
        obtain ⟨hkn, ho⟩ := hS.bl_overlaps hk hbl'
        refine ⟨by rw [hlen']; omega, ?_⟩
        have hk2 : (L :: (S ++ [R]))[k + 2]'(by rw [hlen']; omega) = S[k + 1]'hkn :=
          hmid (k + 1) hkn
        simpa only [hk1, hk2] using ho
      · have hkeq : k + 1 = (L :: (S ++ [R])).length - 1 := by rw [hlen']; omega
        have hRk : (L :: (S ++ [R]))[k + 1]'hi = R := by simpa only [hkeq] using hlast
        rw [hRk, hR_kind] at hbl
        exact absurd hbl SquareAreaKind.not_isTypeBl_typeA
  · cases i with
    | zero =>
      rw [hfirst, hL_kind] at hbr
      exact absurd hbr SquareAreaKind.not_isTypeBr_typeA
    | succ k =>
      have hi' : k + 1 < S.length + 2 := hlen' ▸ hi
      by_cases hk : k < S.length
      · have hk1 : (L :: (S ++ [R]))[k + 1]'hi = S[k]'hk := hmid k hk
        have hbr' : (S[k]'hk).kind.isTypeBr := by simpa [hk1] using hbr
        obtain ⟨hk0, ho⟩ := hS.br_overlaps hk hbr'
        refine ⟨Nat.succ_pos k, ?_⟩
        have hk_prev : (L :: (S ++ [R]))[k]'(by rw [hlen']; omega) = S[k - 1]'(by omega) := by
          cases k with
          | zero => omega
          | succ k' => exact hmid k' (by omega)
        simpa only [Nat.add_sub_cancel, hk1, hk_prev] using ho
      · have hkeq : k + 1 = (L :: (S ++ [R])).length - 1 := by rw [hlen']; omega
        have hRk : (L :: (S ++ [R]))[k + 1]'hi = R := by simpa only [hkeq] using hlast
        rw [hRk, hR_kind] at hbr
        exact absurd hbr SquareAreaKind.not_isTypeBr_typeA

/-- Prepend and append outer type-$\mathrm{a}$ dummy areas to a `ConstrState k`. -/
noncomputable def expandConstrState {k : ℕ} (st : ConstrState k) (L R : SquareArea)
    (hL_wit : L.ValidWit st.g (deltaSeq k / 4))
    (hR_wit : R.ValidWit st.g (deltaSeq k / 4))
    (hL_kind : L.kind = .typeA) (hR_kind : R.kind = .typeA)
    (hL_free : OverlapFree L (st.S[0]'(by have := st.hlen; omega)))
    (hR_free : OverlapFree (st.S[st.S.length - 1]'(by have := st.hlen; omega)) R) :
    ConstrState k where
  g := st.g
  S := L :: (st.S ++ [R])
  plan := .chooseLongest
  hg := st.hg
  hlen := by simp; have := st.hlen; omega
  hS := isAdmissibleCovering_expand (by have := st.hlen; omega) st.hS
    ((SquareArea.valid_def _ _).mpr ⟨_, hL_wit⟩)
    ((SquareArea.valid_def _ _).mpr ⟨_, hR_wit⟩)
    hL_kind hR_kind hL_free hR_free
  hwit K hK := by
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hK
    rcases hK with rfl | hKS | rfl
    · exact hL_wit
    · exact st.hwit K hKS
    · exact hR_wit
  hlmin := st.hlmin
  hplan := constrPlanInv_chooseLongest _

@[simp]
theorem expandConstrState_g {k : ℕ} (st : ConstrState k) (L R : SquareArea)
    (hL_wit hR_wit hL_kind hR_kind hL_free hR_free) :
    (expandConstrState st L R hL_wit hR_wit hL_kind hR_kind hL_free hR_free).g = st.g := by
  rfl

@[simp]
theorem expandConstrState_S {k : ℕ} (st : ConstrState k) (L R : SquareArea)
    (hL_wit hR_wit hL_kind hR_kind hL_free hR_free) :
    (expandConstrState st L R hL_wit hR_wit hL_kind hR_kind hL_free hR_free).S =
      L :: (st.S ++ [R]) := by
  rfl

/-! ### Initial covering on $\mathbb{R}$ and $\ell_{\min}(g) = 1$ (`sec:extend`) -/

/-- Central type-$\mathrm{b}^{\mathrm{left}}$ square area $[-1, 2]$ for `dyadicBaseColouring`. -/
def realCenterArea : SquareArea :=
  ⟨-1, 2, .typeBl 1, .G, .B, .R⟩

@[simp]
theorem realCenterArea_x : realCenterArea.x = -1 := by rfl

@[simp]
theorem realCenterArea_y : realCenterArea.y = 2 := by rfl

/-- Initial 5-element covering
$([-7, -3], [-3, -1], [-1, 2], [1, 3], [3, 7])$ for `dyadicBaseColouring` (`fig:base-col-R`). -/
def realInitCovering : List SquareArea :=
  [leftDummy 3, leftDummy 2, realCenterArea, rightDummy 2, rightDummy 3]

private lemma realCenterArea_validWit_base :
    realCenterArea.ValidWit dyadicBaseColouring 1 := by
  rw [realCenterArea, SquareArea.validWit_typeBl_iff, isTypeBlWit_def, isColourPerm_iff]
  refine ⟨⟨by decide, by decide, by decide⟩, by norm_num, by norm_num, by norm_num,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := dyadicBaseColouring_of_mem_left (i := 2) (by omega) (x := t)
      ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
    simpa [dyadicLeftColour_two] using h
  · rcases ht with ht | ht
    · have h := dyadicBaseColouring_of_mem_left (i := 1) (by omega) (x := t)
        ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
      simpa [dyadicLeftColour_one] using h
    · have h := dyadicBaseColouring_of_mem_right (i := 2) (by omega) (x := t)
        ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
      simpa [dyadicRightColour_two] using h
  · have h := dyadicBaseColouring_of_mem_right (i := 1) (by omega) (x := t)
      ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
    simpa [dyadicRightColour_one] using h

private lemma realInitCovering_validWit_one :
    ∀ K ∈ realInitCovering, K.ValidWit dyadicBaseColouring 1 := by
  intro K hK
  simp only [realInitCovering, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl
  · exact leftDummy_validWit_base (by omega)
  · exact leftDummy_validWit_base (by omega)
  · exact realCenterArea_validWit_base
  · exact rightDummy_validWit_base (by omega)
  · exact rightDummy_validWit_base (by omega)

theorem isAdmissibleCovering_realInitCovering :
    IsAdmissibleCovering dyadicBaseColouring realInitCovering := by
  rw [isAdmissibleCovering_def]
  refine ⟨by decide,
    fun I hI ↦ (SquareArea.valid_def _ _).mpr ⟨1, realInitCovering_validWit_one I hI⟩,
    rfl, rfl, fun i hi ↦ ?_, fun i hi hbl ↦ ?_, fun i hi hbr ↦ ?_⟩
  · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [realInitCovering] at hi; omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · exact (admissiblePair_def _ _).mpr (Or.inl (overlapFree_leftDummy (i := 2) (by omega)))
    · exact (admissiblePair_def _ _).mpr (Or.inl (by
        simp [realInitCovering, realCenterArea, leftDummy, overlapFree_def]; norm_num))
    · refine (admissiblePair_def _ _).mpr (Or.inr ((admissibleOverlap_def _ _).mpr (Or.inl ?_)))
      rw [isBlAOverlap_def]
      refine ⟨1, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp [realInitCovering, realCenterArea, rightDummy, dyadicRightColour_one]
      · simp [realInitCovering, realCenterArea, rightDummy, dyadicRightColour_two]
      · simp [realInitCovering, realCenterArea, rightDummy]
      · simp [realInitCovering, realCenterArea, rightDummy]
        norm_num
    · exact (admissiblePair_def _ _).mpr (Or.inl (overlapFree_rightDummy (i := 2) (by omega)))
  · have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      simp [realInitCovering] at hi; omega
    rcases hi5 with rfl | rfl | rfl | rfl | rfl
    · simp [realInitCovering] at hbl
    · simp [realInitCovering] at hbl
    · refine ⟨by decide, ?_⟩
      simp [realInitCovering, realCenterArea, rightDummy, overlaps_def]
      norm_num
    · simp [realInitCovering] at hbl
    · simp [realInitCovering] at hbl
  · have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      simp [realInitCovering] at hi; omega
    rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
      simp [realInitCovering, realCenterArea] at hbr

/-- Exact shortest monochromatic interval length $\ell_{\min}(g) = \delta_0 = 1$ for
`dyadicBaseColouring`. -/
theorem lmin_dyadicBaseColouring :
    lmin dyadicBaseColouring = ENNReal.ofReal (deltaSeq 0) := by
  rw [deltaSeq_zero]
  apply le_antisymm
  · refine (lmin_le_of_maximal_Ico (a := 0) (b := 1) (c := .R) (by norm_num)
      (fun t ht ↦ ?_) ⟨1, by norm_num, fun t ht ↦ ?_, fun t ht ↦ ?_⟩).trans_eq (by norm_num)
    · have h := dyadicBaseColouring_of_mem_right (i := 1) (by omega) (x := t)
        ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
      simpa [dyadicRightColour_one] using h
    · have h := dyadicBaseColouring_of_mem_left (i := 1) (by omega) (x := t)
        ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
      rw [h, dyadicLeftColour_one]; decide
    · have h := dyadicBaseColouring_of_mem_right (i := 2) (by omega) (x := t)
        ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩
      rw [h, dyadicRightColour_two]; decide
  · refine le_lmin_of_cover fun x ↦ ?_
    rcases le_or_gt 0 x with hx | hx
    · set i := Nat.log 2 ⌊x + 1⌋₊ + 1
      have hi1 : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le _)
      have hfl_ge : 1 ≤ ⌊x + 1⌋₊ := Nat.le_floor (by push_cast; linarith)
      have hpow_le : 2 ^ (i - 1) ≤ ⌊x + 1⌋₊ := Nat.pow_log_le_self 2 (by omega)
      have hpow_lt : ⌊x + 1⌋₊ < 2 ^ i := Nat.lt_pow_succ_log_self (by norm_num) _
      have hxl : (2 : ℝ) ^ (i - 1) - 1 ≤ x := by
        have h1 : ((2 ^ (i - 1) : ℕ) : ℝ) ≤ (⌊x + 1⌋₊ : ℝ) := Nat.cast_le.mpr hpow_le
        have h2 : (⌊x + 1⌋₊ : ℝ) ≤ x + 1 := Nat.floor_le (by linarith)
        push_cast at h1; linarith
      have hxr : x < (2 : ℝ) ^ i - 1 := by
        by_contra hnot; push Not at hnot
        have : 2 ^ i ≤ ⌊x + 1⌋₊ := Nat.le_floor (by push_cast; linarith)
        omega
      refine ⟨Ico ((2 : ℝ) ^ (i - 1) - 1) ((2 : ℝ) ^ i - 1), ordConnected_Ico, ⟨hxl, hxr⟩,
        fun t ht ↦ ?_, ?_⟩
      · rw [dyadicBaseColouring_of_mem_right hi1 ht,
          dyadicBaseColouring_of_mem_right hi1 ⟨hxl, hxr⟩]
      · rw [Real.volume_Ico]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := two_pow_pred_eq hi1
        linarith
    · set i := Nat.log 2 (⌈1 - x⌉₊ - 1) + 1
      have hi1 : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le _)
      have hcl_gt : 1 < ⌈1 - x⌉₊ := by
        by_contra hnot; push Not at hnot
        have h1 : 1 - x ≤ (⌈1 - x⌉₊ : ℝ) := Nat.le_ceil (1 - x)
        have h2 : (⌈1 - x⌉₊ : ℝ) ≤ 1 := by exact_mod_cast hnot
        linarith
      have hpow_le : 2 ^ (i - 1) ≤ ⌈1 - x⌉₊ - 1 := Nat.pow_log_le_self 2 (by omega)
      have hpow_lt : ⌈1 - x⌉₊ - 1 < 2 ^ i := Nat.lt_pow_succ_log_self (by norm_num) _
      have hxl : -(2 : ℝ) ^ i + 1 ≤ x := by
        have h1 : 1 - x ≤ (⌈1 - x⌉₊ : ℝ) := Nat.le_ceil (1 - x)
        have h2 : (⌈1 - x⌉₊ : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at h2; linarith
      have hxr : x < -(2 : ℝ) ^ (i - 1) + 1 := by
        by_contra hnot; push Not at hnot
        have : ⌈1 - x⌉₊ ≤ 2 ^ (i - 1) := Nat.ceil_le.mpr (by push_cast; linarith)
        omega
      refine ⟨Ico (-(2 : ℝ) ^ i + 1) (-(2 : ℝ) ^ (i - 1) + 1), ordConnected_Ico, ⟨hxl, hxr⟩,
        fun t ht ↦ ?_, ?_⟩
      · rw [dyadicBaseColouring_of_mem_left hi1 ht,
          dyadicBaseColouring_of_mem_left hi1 ⟨hxl, hxr⟩]
      · rw [Real.volume_Ico]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := two_pow_pred_eq hi1
        linarith

/-- Initial $k = 0$ construction state on $\mathbb{R}$ for `thm:Lason-counterex`. -/
noncomputable def realInitState : ConstrState 0 where
  g := dyadicBaseColouring
  S := realInitCovering
  plan := .chooseLongest
  hg := measurable_dyadicBaseColouring
  hlen := by simp [realInitCovering]
  hS := isAdmissibleCovering_realInitCovering
  hwit K hK := by
    rw [deltaSeq_zero]
    exact (realInitCovering_validWit_one K hK).mono (by norm_num) (by norm_num)
  hlmin := Or.inl lmin_dyadicBaseColouring
  hplan := constrPlanInv_chooseLongest _

@[simp]
theorem realInitState_g : realInitState.g = dyadicBaseColouring := by
  rfl

@[simp]
theorem realInitState_S : realInitState.S = realInitCovering := by
  rfl

@[simp]
theorem realInitState_plan : realInitState.plan = .chooseLongest := by
  rfl

theorem realInitCovering_def :
    realInitCovering =
      [leftDummy 3, leftDummy 2, realCenterArea, rightDummy 2, rightDummy 3] := by
  rfl

theorem realInitCovering_interiorMaxLen :
    interiorMaxLen realInitCovering ≤ 3 / ((0 : ℕ) + 1 : ℝ) := by
  refine interiorMaxLen_le (by norm_num) fun i hi1 hi_lt ↦ ?_
  have hi3 : i = 1 ∨ i = 2 ∨ i = 3 := by simp [realInitCovering] at hi_lt; omega
  rcases hi3 with rfl | rfl | rfl <;>
    simp [realInitCovering, realCenterArea, leftDummy, rightDummy, SquareArea.length_eq] <;>
    norm_num

end Papers.arxiv_2610_28376
