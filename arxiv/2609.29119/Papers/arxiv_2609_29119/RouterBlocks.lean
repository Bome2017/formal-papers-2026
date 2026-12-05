module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29119.FourierCircuits
public import Papers.arxiv_2609_29119.PainlessCQT
public import Papers.arxiv_2609_29119.Adjoints
import Mathlib.Tactic

/-!
# Disjoint Packed-Pair Coordinates, Multi-Band Packing, and Forward Router Layer

This module formalizes the unordered packed-pair coordinate partition of `Fin L`, ragged multi-band
complex family packing/unpacking (`packBandFamily`, `unpackBandFamily`), and the forward multi-band
CQT router block layer (`routerBlockLayer`) from Section 3.1 of Franchino, Moliner, and Välimäki
(arXiv:2609.29119v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29119.pairComplexCount`, `Papers.arxiv_2609_29119.pairBaseIdx`,
  `Papers.arxiv_2609_29119.pairRep`, `Papers.arxiv_2609_29119.packedPairEquiv`: disjoint
  decomposition of `Fin L` into unordered packed pairs `{q, (-q) mod L}` of size `1` or `2`.
* `Papers.arxiv_2609_29119.slotDecompose`, `Papers.arxiv_2609_29119.bandSlotEquiv`,
  `Papers.arxiv_2609_29119.packBandFamily`, `Papers.arxiv_2609_29119.unpackBandFamily`:
  flattening and unflattening between ragged multi-band complex families
  `(l : Λ) → Fin (fb.bandLen l) → ℂ` and packed real vectors
  `Fin (2 * (bandList.map fb.bandLen).sum) → ℝ`.
* `Papers.arxiv_2609_29119.allBandSlots`, `Papers.arxiv_2609_29119.pairSlotList`,
  `Papers.arxiv_2609_29119.routerInEquiv`, `Papers.arxiv_2609_29119.routerBlockLayer`,
  `Papers.arxiv_2609_29119.routerBlockLayer_maxWidth_le`,
  `Papers.arxiv_2609_29119.routerBlockLayer_eval`: disjoint partition of active filterbank slots
  across packed-pair blocks and genuine `BlockLayer` realization of the forward packed router with
  real block width bounded by `factorisationWidthBound r (maxFanOut fb)`.

## Source correspondence

* `\label{thm:factorisation}`, `\label{eq:width}` (Section 3.1, Theorem 1, Equation 12,
  lines 350–417) ↔ `packedPairEquiv`, `packBandFamily`, `unpackBandFamily`, `routerBlockLayer`,
  `routerBlockLayer_maxWidth_le`, `routerBlockLayer_eval`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 1. Disjoint Unordered Packed-Pair Coordinate Equivalence -/

/-- Number of distinct complex bins (`1` at DC `b = 0` or Nyquist `2b = L`, `2` otherwise) in the
unordered packed pair indexed by `b : Fin (L / 2 + 1)`. -/
def pairComplexCount (L : ℕ) (b : Fin (L / 2 + 1)) : ℕ :=
  if b.val = 0 ∨ 2 * b.val = L then 1 else 2

theorem pairComplexCount_def (L : ℕ) (b : Fin (L / 2 + 1)) :
    pairComplexCount L b = if b.val = 0 ∨ 2 * b.val = L then 1 else 2 := by
  rfl

theorem pairComplexCount_le_two (L : ℕ) (b : Fin (L / 2 + 1)) :
    pairComplexCount L b ≤ 2 := by
  dsimp [pairComplexCount]
  split_ifs <;> omega

theorem two_mul_pairComplexCount_le_four (L : ℕ) (b : Fin (L / 2 + 1)) :
    2 * pairComplexCount L b ≤ 4 := by
  have h := pairComplexCount_le_two L b
  omega

/-- Canonical base packed bin `q₀ = b ∈ Fin L` for unordered pair index `b : Fin (L / 2 + 1)`. -/
def pairBaseIdx (L : ℕ) [NeZero L] (b : Fin (L / 2 + 1)) : Fin L :=
  ⟨b.val, by have := NeZero.pos L; omega⟩

@[simp, grind =]
theorem pairBaseIdx_val (L : ℕ) [NeZero L] (b : Fin (L / 2 + 1)) :
    (pairBaseIdx L b).val = b.val := by
  rfl

private lemma pairRep_lt {L : ℕ} [NeZero L] (q : Fin L) :
    min q.val (negModPackedIdx L q.val).val < L / 2 + 1 := by
  rw [negModPackedIdx_val]
  have hq := q.isLt
  have hL := NeZero.pos L
  rw [Nat.mod_eq_of_lt hq]
  rcases eq_or_lt_of_le (Nat.zero_le q.val) with hq0 | hqpos
  · simp [← hq0]
  · rw [Nat.mod_eq_of_lt (by omega : L - q.val < L)]
    omega

/-- Canonical representative `min(q, (-q) mod L) ∈ Fin (L / 2 + 1)` of the unordered packed pair
containing `q : Fin L`. -/
def pairRep (L : ℕ) [NeZero L] (q : Fin L) : Fin (L / 2 + 1) :=
  ⟨min q.val (negModPackedIdx L q.val).val, pairRep_lt q⟩

@[simp, grind =]
theorem pairRep_val (L : ℕ) [NeZero L] (q : Fin L) :
    (pairRep L q).val = min q.val (negModPackedIdx L q.val).val := by
  rfl

private lemma packedPairEquiv_toFun_lt {L : ℕ} [NeZero L]
    (p : Σ b : Fin (L / 2 + 1), Fin (pairComplexCount L b)) :
    (if p.2.val = 0 then p.1.val else L - p.1.val) < L := by
  have hL := NeZero.pos L
  have hb := p.1.isLt
  have hc : p.2.val < if p.1.val = 0 ∨ 2 * p.1.val = L then 1 else 2 := p.2.isLt
  split_ifs at hc ⊢ <;> omega

private lemma packedPairEquiv_invFun_zero_lt {L : ℕ} (q : Fin L) (h : 2 * q.val ≤ L) :
    q.val < L / 2 + 1 := by
  omega

private lemma packedPairEquiv_invFun_one_lt {L : ℕ} (q : Fin L) (h : ¬2 * q.val ≤ L) :
    L - q.val < L / 2 + 1 := by
  have := q.isLt
  omega

private lemma packedPairEquiv_invFun_one_count {L : ℕ} (q : Fin L) (h : ¬2 * q.val ≤ L) :
    1 < pairComplexCount L ⟨L - q.val, packedPairEquiv_invFun_one_lt q h⟩ := by
  have := q.isLt
  dsimp [pairComplexCount]
  split_ifs <;> omega

private def packedPairToFun (L : ℕ) [NeZero L]
    (p : Σ b : Fin (L / 2 + 1), Fin (pairComplexCount L b)) : Fin L :=
  ⟨if p.2.val = 0 then p.1.val else L - p.1.val, packedPairEquiv_toFun_lt p⟩

private def packedPairInvFun (L : ℕ) (q : Fin L) :
    Σ b : Fin (L / 2 + 1), Fin (pairComplexCount L b) :=
  if h : 2 * q.val ≤ L then
    ⟨⟨q.val, packedPairEquiv_invFun_zero_lt q h⟩,
      ⟨0, by dsimp [pairComplexCount]; split_ifs <;> omega⟩⟩
  else
    ⟨⟨L - q.val, packedPairEquiv_invFun_one_lt q h⟩,
      ⟨1, packedPairEquiv_invFun_one_count q h⟩⟩

private lemma packedPairInvFun_of_le {L : ℕ} (q : Fin L) (h : 2 * q.val ≤ L) :
    packedPairInvFun L q =
      ⟨⟨q.val, packedPairEquiv_invFun_zero_lt q h⟩,
        ⟨0, by dsimp [pairComplexCount]; split_ifs <;> omega⟩⟩ := by
  dsimp [packedPairInvFun]
  by_cases h' : 2 * q.val ≤ L
  · simp [h']
  · exact absurd h h'

private lemma packedPairInvFun_of_gt {L : ℕ} (q : Fin L) (h : ¬2 * q.val ≤ L) :
    packedPairInvFun L q =
      ⟨⟨L - q.val, packedPairEquiv_invFun_one_lt q h⟩,
        ⟨1, packedPairEquiv_invFun_one_count q h⟩⟩ := by
  dsimp [packedPairInvFun]
  by_cases h' : 2 * q.val ≤ L
  · exact absurd h' h
  · simp [h']

private lemma packedPairToFun_zero {L : ℕ} [NeZero L] (b : Fin (L / 2 + 1))
    (h : 0 < pairComplexCount L b) :
    packedPairToFun L ⟨b, ⟨0, h⟩⟩ = pairBaseIdx L b := by
  ext; simp [packedPairToFun, pairBaseIdx]

private lemma packedPairToFun_one {L : ℕ} [NeZero L] (b : Fin (L / 2 + 1))
    (h : 1 < pairComplexCount L b) :
    packedPairToFun L ⟨b, ⟨1, h⟩⟩ = ⟨L - b.val, packedPairEquiv_toFun_lt ⟨b, ⟨1, h⟩⟩⟩ := by
  ext; simp [packedPairToFun]

/-- Coordinate equivalence `(Σ b : Fin (L / 2 + 1), Fin (pairComplexCount L b)) ≃ Fin L`
partitioning `Fin L` into `L / 2 + 1` disjoint unordered packed pairs `{b, L - b}`. -/
def packedPairEquiv (L : ℕ) [NeZero L] :
    (Σ b : Fin (L / 2 + 1), Fin (pairComplexCount L b)) ≃ Fin L where
  toFun := packedPairToFun L
  invFun := packedPairInvFun L
  left_inv p := by
    rcases p with ⟨b, c⟩
    have hb := b.isLt
    by_cases hc0 : c.val = 0
    · have hceq : c = ⟨0, hc0 ▸ c.isLt⟩ := Fin.ext hc0
      rw [hceq, packedPairToFun_zero, packedPairInvFun_of_le _ (by simp; omega)]
      refine Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff ?_).mpr rfl)
      congr 1
    · have hc_lt : c.val < if b.val = 0 ∨ 2 * b.val = L then 1 else 2 := c.isLt
      have hnot : ¬(b.val = 0 ∨ 2 * b.val = L) := by
        intro hor
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hor hn)] at hc_lt
        omega
      have hc1 : c.val = 1 := by
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)] at hc_lt
        omega
      have h1 : 1 < pairComplexCount L b := hc1 ▸ c.isLt
      have hceq : c = ⟨1, h1⟩ := Fin.ext hc1
      rw [hceq, packedPairToFun_one, packedPairInvFun_of_gt _ (by dsimp; omega)]
      have hb_eq : (⟨L - (L - b.val), by omega⟩ : Fin (L / 2 + 1)) = b := by
        ext; dsimp; omega
      refine Sigma.ext hb_eq ((Fin.heq_ext_iff (congrArg (pairComplexCount L) hb_eq)).mpr rfl)
  right_inv q := by
    by_cases h : 2 * q.val ≤ L
    · rw [packedPairInvFun_of_le q h, packedPairToFun_zero]; ext; rfl
    · rw [packedPairInvFun_of_gt q h, packedPairToFun_one]; ext; dsimp; have := q.isLt; omega

@[simp]
theorem packedPairEquiv_apply_zero (L : ℕ) [NeZero L] (b : Fin (L / 2 + 1))
    (h : 0 < pairComplexCount L b) :
    packedPairEquiv L ⟨b, ⟨0, h⟩⟩ = pairBaseIdx L b :=
  packedPairToFun_zero b h

@[simp]
theorem packedPairEquiv_apply_one (L : ℕ) [NeZero L] (b : Fin (L / 2 + 1))
    (h : 1 < pairComplexCount L b) :
    packedPairEquiv L ⟨b, ⟨1, h⟩⟩ = negModPackedIdx L (pairBaseIdx L b).val := by
  have hb := b.isLt
  have hnot : ¬(b.val = 0 ∨ 2 * b.val = L) := by
    intro hor
    have h' : 1 < if b.val = 0 ∨ 2 * b.val = L then 1 else 2 := h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hor hn)] at h'
    omega
  rw [packedPairEquiv, Equiv.coe_fn_mk, packedPairToFun_one]
  ext
  simp only [negModPackedIdx_val, pairBaseIdx_val]
  rw [Nat.mod_eq_of_lt (by omega : b.val < L), Nat.mod_eq_of_lt (by omega : L - b.val < L)]

private lemma pairBaseIdx_eq_negModPackedIdx_iff {L : ℕ} [NeZero L] (b : Fin (L / 2 + 1)) :
    pairBaseIdx L b = negModPackedIdx L (pairBaseIdx L b).val ↔ b.val = 0 ∨ 2 * b.val = L := by
  have hL := NeZero.pos L
  have hb := b.isLt
  simp only [Fin.ext_iff, pairBaseIdx_val, negModPackedIdx_val]
  rw [Nat.mod_eq_of_lt (by omega : b.val < L)]
  rcases eq_or_lt_of_le (Nat.zero_le b.val) with hb0 | hbpos
  · simp [← hb0]
  · rw [Nat.mod_eq_of_lt (by omega : L - b.val < L)]
    omega

/-- The coordinate count `pairComplexCount L b` equals the cardinality of `packedPair L b`. -/
theorem pairComplexCount_eq_card_packedPair (L : ℕ) [NeZero L] (b : Fin (L / 2 + 1)) :
    pairComplexCount L b = (packedPair L (pairBaseIdx L b)).card := by
  rw [packedPair_def, pairComplexCount_def]
  by_cases h : pairBaseIdx L b = negModPackedIdx L (pairBaseIdx L b).val
  · have hor := (pairBaseIdx_eq_negModPackedIdx_iff b).mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hor hn), ← h, Finset.pair_eq_singleton,
      Finset.card_singleton]
  · have hor : ¬(b.val = 0 ∨ 2 * b.val = L) :=
      fun hor ↦ h ((pairBaseIdx_eq_negModPackedIdx_iff b).mpr hor)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hor), Finset.card_pair h]

@[simp]
theorem pairRep_pairBaseIdx (L : ℕ) [NeZero L] (b : Fin (L / 2 + 1)) :
    pairRep L (pairBaseIdx L b) = b := by
  have hL := NeZero.pos L
  have hb := b.isLt
  ext
  simp only [pairRep_val, pairBaseIdx_val, negModPackedIdx_val]
  rw [Nat.mod_eq_of_lt (by omega : b.val < L)]
  rcases eq_or_lt_of_le (Nat.zero_le b.val) with hb0 | hbpos
  · simp [← hb0]
  · rw [Nat.mod_eq_of_lt (by omega : L - b.val < L)]
    omega

/-- Two bins `k mod L` and `b` share the same canonical pair representative `pairRep` if and
only if they induce the same unordered packed pair `packedPair`. -/
theorem pairRep_modPackedIdx_eq (L : ℕ) [NeZero L] (k : ℕ) (b : Fin (L / 2 + 1)) :
    pairRep L (modPackedIdx L k) = b ↔
      packedPair L (modPackedIdx L k) = packedPair L (pairBaseIdx L b) := by
  set q := modPackedIdx L k
  constructor
  · intro hrep
    have hmin : min q.val (negModPackedIdx L q.val).val = b.val := congrArg Fin.val hrep
    rcases min_cases q.val (negModPackedIdx L q.val).val with ⟨hq, _⟩ | ⟨hneg, _⟩
    · have hqeq : q = pairBaseIdx L b := Fin.ext (hq.symm.trans hmin)
      rw [hqeq]
    · have hnegeq : negModPackedIdx L q.val = pairBaseIdx L b := Fin.ext (hneg.symm.trans hmin)
      rw [← packedPair_negModPackedIdx, hnegeq]
  · intro hpair
    have hmem : q ∈ packedPair L (pairBaseIdx L b) := by
      rw [← hpair]
      simp [mem_packedPair_iff]
    rcases (mem_packedPair_iff (pairBaseIdx L b) q).mp hmem with hq | hq
    · rw [hq]
      exact pairRep_pairBaseIdx L b
    · rw [hq]
      have hL := NeZero.pos L
      have hb := b.isLt
      ext
      simp only [pairRep_val, pairBaseIdx_val, negModPackedIdx_val]
      rw [Nat.mod_eq_of_lt (by omega : b.val < L)]
      rcases eq_or_lt_of_le (Nat.zero_le b.val) with hb0 | hbpos
      · simp [← hb0]
      · have hmod1 : (L - b.val) % L = L - b.val := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (L - (L - b.val)) % L = L - (L - b.val) := Nat.mod_eq_of_lt (by omega)
        simp only [hmod1, hmod2]
        omega

/-- Every coordinate `packedPairEquiv L ⟨b, c⟩` has canonical pair representative `b`. -/
@[simp]
theorem pairRep_packedPairEquiv (L : ℕ) [NeZero L]
    (p : Σ b : Fin (L / 2 + 1), Fin (pairComplexCount L b)) :
    pairRep L (packedPairEquiv L p) = p.1 := by
  rcases p with ⟨b, c⟩
  rcases eq_or_lt_of_le (Nat.zero_le c.val) with hc0 | hcpos
  · have hceq : c = ⟨0, hc0 ▸ c.isLt⟩ := Fin.ext hc0.symm
    rw [hceq, packedPairEquiv_apply_zero, pairRep_pairBaseIdx]
  · have hc := c.isLt
    have h1 : 1 < pairComplexCount L b := lt_of_le_of_lt hcpos hc
    have hc1 : c = ⟨1, h1⟩ := by
      have hle := pairComplexCount_le_two L b
      ext; dsimp; omega
    rw [hc1, packedPairEquiv_apply_one, ← modPackedIdx_coe_fin (negModPackedIdx L _),
      pairRep_modPackedIdx_eq, modPackedIdx_coe_fin, packedPair_negModPackedIdx]

/-! ### 2. Multi-Band Complex Family Packing and Unpacking -/

private lemma slotDecompose_tail_lt {Λ : Type*} (dim : Λ → ℕ) (a : Λ) (rest : List Λ)
    (k : Fin ((a :: rest).map dim).sum) (h : ¬k.val < dim a) :
    k.val - dim a < (rest.map dim).sum := by
  have hk := k.isLt
  simp only [List.map_cons, List.sum_cons] at hk
  omega

/-- Recursive decomposition of a flattened slot index `Fin (l.map dim).sum` into a band position
`i : Fin l.length` and local slot `Fin (dim l[i])`. -/
def slotDecompose {Λ : Type*} (dim : Λ → ℕ) :
    (l : List Λ) → Fin (l.map dim).sum → Σ i : Fin l.length, Fin (dim l[i])
  | [], k => Fin.elim0 (by simpa using k)
  | a :: rest, k =>
    if h : k.val < dim a then
      ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨k.val, h⟩⟩
    else
      let r := slotDecompose dim rest ⟨k.val - dim a, slotDecompose_tail_lt dim a rest k h⟩
      ⟨⟨r.1.val + 1, Nat.succ_lt_succ r.1.isLt⟩, r.2⟩

private lemma slotDecompose_cons_of_lt {Λ : Type*} (dim : Λ → ℕ) (a : Λ) (rest : List Λ)
    (k : Fin ((a :: rest).map dim).sum) (h : k.val < dim a) :
    slotDecompose dim (a :: rest) k = ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨k.val, h⟩⟩ := by
  dsimp [slotDecompose]
  by_cases h' : k.val < dim a
  · simp [h']
  · exact absurd h h'

private lemma slotDecompose_cons_of_ge {Λ : Type*} (dim : Λ → ℕ) (a : Λ) (rest : List Λ)
    (k : Fin ((a :: rest).map dim).sum) (h : ¬k.val < dim a) :
    slotDecompose dim (a :: rest) k =
      let r := slotDecompose dim rest ⟨k.val - dim a, slotDecompose_tail_lt dim a rest k h⟩
      ⟨⟨r.1.val + 1, Nat.succ_lt_succ r.1.isLt⟩, r.2⟩ := by
  dsimp [slotDecompose]
  by_cases h' : k.val < dim a
  · exact absurd h' h
  · simp [h']

private lemma slotDecompose_sliceOffset {Λ : Type*} (dim : Λ → ℕ) :
    (l : List Λ) → (i : Fin l.length) → (j : Fin (dim l[i])) →
    slotDecompose dim l ⟨sliceOffset l dim i.val + j.val, sliceOffset_add_lt l dim i j⟩ = ⟨i, j⟩
  | [], i, _ => Fin.elim0 i
  | a :: rest, ⟨0, hi⟩, j => by
    have hoff : sliceOffset (a :: rest) dim 0 = 0 := by simp [sliceOffset_def]
    have hj : sliceOffset (a :: rest) dim 0 + j.val < dim a := by
      rw [hoff, Nat.zero_add]; exact j.isLt
    rw [slotDecompose_cons_of_lt dim a rest _ hj]
    refine Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr ?_)
    dsimp; omega
  | a :: rest, ⟨i' + 1, hi⟩, j => by
    have hoff : sliceOffset (a :: rest) dim (i' + 1) = dim a + sliceOffset rest dim i' := by
      simp [sliceOffset_def]
    have hnot : ¬sliceOffset (a :: rest) dim (i' + 1) + j.val < dim a := by rw [hoff]; omega
    rw [slotDecompose_cons_of_ge dim a rest _ hnot]
    dsimp only
    have harg : (⟨sliceOffset (a :: rest) dim (i' + 1) + j.val - dim a,
        slotDecompose_tail_lt dim a rest
          ⟨sliceOffset (a :: rest) dim (i' + 1) + j.val,
            sliceOffset_add_lt (a :: rest) dim ⟨i' + 1, hi⟩ j⟩ hnot⟩ :
          Fin (rest.map dim).sum) =
        ⟨sliceOffset rest dim i' + j.val,
          sliceOffset_add_lt rest dim ⟨i', Nat.lt_of_succ_lt_succ hi⟩ j⟩ := by
      ext; dsimp; omega
    rw [harg, slotDecompose_sliceOffset dim rest ⟨i', Nat.lt_of_succ_lt_succ hi⟩ j]

private lemma sliceOffset_slotDecompose {Λ : Type*} (dim : Λ → ℕ) :
    (l : List Λ) → (k : Fin (l.map dim).sum) →
    sliceOffset l dim (slotDecompose dim l k).1.val + (slotDecompose dim l k).2.val = k.val
  | [], k => Fin.elim0 (by simpa using k)
  | a :: rest, k => by
    by_cases h : k.val < dim a
    · rw [slotDecompose_cons_of_lt dim a rest k h]
      simp [sliceOffset_def]
    · rw [slotDecompose_cons_of_ge dim a rest k h]
      dsimp only
      have ih := sliceOffset_slotDecompose dim rest
        ⟨k.val - dim a, slotDecompose_tail_lt dim a rest k h⟩
      rw [sliceOffset_def] at ih ⊢
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Equivalence `(Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) ≃
Fin (bandList.map fb.bandLen).sum` concatenating all band slots along `bandList`. -/
def bandSlotEquiv {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (bandList : List Λ) :
    (Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) ≃
      Fin (bandList.map fb.bandLen).sum where
  toFun p := ⟨sliceOffset bandList fb.bandLen p.1.val + p.2.val,
    sliceOffset_add_lt bandList fb.bandLen p.1 p.2⟩
  invFun k := slotDecompose fb.bandLen bandList k
  left_inv p := slotDecompose_sliceOffset fb.bandLen bandList p.1 p.2
  right_inv k := Fin.ext (sliceOffset_slotDecompose fb.bandLen bandList k)

@[simp]
theorem bandSlotEquiv_apply_val {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) :
    (bandSlotEquiv fb bandList p).val = sliceOffset bandList fb.bandLen p.1.val + p.2.val := by
  rfl

/-- Pack a multi-band complex coefficient family `c : (l : Λ) → Fin (fb.bandLen l) → ℂ` into a
flat real vector of length `2 * (bandList.map fb.bandLen).sum`. -/
def packBandFamily {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    Fin (2 * (bandList.map fb.bandLen).sum) → ℝ :=
  unpackSignal fun idx ↦
    let p := (bandSlotEquiv fb bandList).symm idx
    c bandList[p.1] p.2

/-- Unpack a flat real vector of length `2 * (bandList.map fb.bandLen).sum` into a multi-band
complex coefficient family `(l : Λ) → Fin (fb.bandLen l) → ℂ`. -/
noncomputable def unpackBandFamily {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (y : Fin (2 * (bandList.map fb.bandLen).sum) → ℝ)
    (l : Λ) (m : Fin (fb.bandLen l)) : ℂ := by
  classical
  exact if h : l ∈ bandList then
    let i : Fin bandList.length := ⟨bandList.idxOf l, List.idxOf_lt_length_iff.mpr h⟩
    let m' : Fin (fb.bandLen bandList[i]) :=
      Fin.cast (congrArg fb.bandLen (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)).symm) m
    packSignal y (bandSlotEquiv fb bandList ⟨i, m'⟩)
  else 0

theorem packBandFamily_def {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    packBandFamily fb bandList c =
      unpackSignal fun idx ↦
        let p := (bandSlotEquiv fb bandList).symm idx
        c bandList[p.1] p.2 := by
  rfl

/-- Unpacking a packed multi-band coefficient family recovers `c` whenever `bandList` covers `Λ`. -/
theorem unpackBandFamily_packBandFamily {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hMem : ∀ l : Λ, l ∈ bandList)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    unpackBandFamily fb bandList (packBandFamily fb bandList c) = c := by
  classical
  ext l m
  dsimp [unpackBandFamily, packBandFamily]
  simp only [hMem l, ↓reduceDIte, packSignal_unpackSignal]
  have hlt : bandList.idxOf l < bandList.length := List.idxOf_lt_length_iff.mpr (hMem l)
  have hl : bandList[bandList.idxOf l] = l := List.getElem_idxOf hlt
  have heq : (bandSlotEquiv fb bandList).symm
      (bandSlotEquiv fb bandList
        ⟨⟨bandList.idxOf l, hlt⟩, Fin.cast (congrArg fb.bandLen hl.symm) m⟩) =
      ⟨⟨bandList.idxOf l, hlt⟩, Fin.cast (congrArg fb.bandLen hl.symm) m⟩ :=
    (bandSlotEquiv fb bandList).symm_apply_apply _
  have hstep : ∀ (p q : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])),
      p = q → c bandList[p.1] p.2 = c bandList[q.1] q.2 := by
    rintro _ _ rfl; rfl
  have haux : ∀ (l' : Λ) (hl' : l' = l),
      c l' (Fin.cast (congrArg fb.bandLen hl'.symm) m) = c l m := by
    rintro _ rfl; rfl
  exact (hstep _ _ heq).trans (haux bandList[bandList.idxOf l] hl)

/-- Packing an unpacked flat real vector recovers `y` whenever `bandList` has no duplicates. -/
theorem packBandFamily_unpackBandFamily {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hNodup : bandList.Nodup)
    (y : Fin (2 * (bandList.map fb.bandLen).sum) → ℝ) :
    packBandFamily fb bandList (unpackBandFamily fb bandList y) = y := by
  classical
  have hinner :
      (fun idx : Fin (bandList.map fb.bandLen).sum ↦
        let p := (bandSlotEquiv fb bandList).symm idx
        unpackBandFamily fb bandList y bandList[p.1] p.2) = packSignal y := by
    ext idx
    dsimp only
    set p := (bandSlotEquiv fb bandList).symm idx
    change unpackBandFamily fb bandList y bandList[p.1] p.2 = packSignal y idx
    have hmem : bandList[p.1] ∈ bandList := List.getElem_mem p.1.isLt
    simp only [unpackBandFamily, hmem, ↓reduceDIte]
    have hlt : bandList.idxOf bandList[p.1] < bandList.length := List.idxOf_lt_length_iff.mpr hmem
    have hget : bandList[bandList.idxOf bandList[p.1]] = bandList[p.1] := List.getElem_idxOf hlt
    have hidx : (⟨bandList.idxOf bandList[p.1], hlt⟩ : Fin bandList.length) = p.1 :=
      Fin.ext ((hNodup.getElem_inj_iff).mp hget)
    have hpair : (⟨⟨bandList.idxOf bandList[p.1], hlt⟩,
        Fin.cast (congrArg fb.bandLen hget.symm) p.2⟩ :
        Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) = p :=
      Sigma.ext hidx
        ((Fin.heq_ext_iff
          (congrArg (fun j : Fin bandList.length ↦ fb.bandLen bandList[j]) hidx)).mpr rfl)
    rw [hpair, Equiv.apply_symm_apply]
  rw [packBandFamily_def, hinner, unpackSignal_packSignal]

/-- Sum identity `(l.map fun a ↦ 2 * dim a).sum = 2 * (l.map dim).sum`. -/
theorem sum_map_two_mul {Λ : Type*} (l : List Λ) (dim : Λ → ℕ) :
    (l.map fun a ↦ 2 * dim a).sum = 2 * (l.map dim).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.mul_add]

private lemma sliceOffset_two_mul {Λ : Type*} (l : List Λ) (dim : Λ → ℕ) (i : ℕ) :
    sliceOffset l (fun a ↦ 2 * dim a) i = 2 * sliceOffset l dim i := by
  induction l generalizing i with
  | nil => simp [sliceOffset_def]
  | cons a rest ih =>
    cases i with
    | zero => simp [sliceOffset_def]
    | succ i' =>
      have h1 := ih i'
      rw [sliceOffset_def, sliceOffset_def] at h1 ⊢
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
      omega

/-- Exact evaluation of a list direct-sum circuit on `packBandFamily fb bandList c`. -/
theorem directSumList_eval_packBandFamily {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (circ : (l : Λ) → LayeredCircuit (2 * fb.bandLen l) (2 * fb.bandLen l))
    (op : (l : Λ) → Matrix (Fin (fb.bandLen l)) (Fin (fb.bandLen l)) ℂ)
    (hcirc : ∀ l ∈ bandList, ∀ v : Fin (fb.bandLen l) → ℂ,
      packSignal ((circ l).eval (unpackSignal v)) = (op l).mulVec v)
    (D : ℕ) (hD : ∀ l ∈ bandList, (circ l).depth ≤ D)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    ((LayeredCircuit.directSumList (fun l ↦ 2 * fb.bandLen l) circ D bandList hD).castDims
        (sum_map_two_mul bandList fb.bandLen) (sum_map_two_mul bandList fb.bandLen)).eval
      (packBandFamily fb bandList c) =
    packBandFamily fb bandList (fun l ↦ (op l).mulVec (c l)) := by
  ext idx
  let p := (bandSlotEquiv fb bandList).symm ⟨idx.val / 2, by omega⟩
  have hq : bandSlotEquiv fb bandList p = ⟨idx.val / 2, by omega⟩ := Equiv.apply_symm_apply _ _
  have hqval : sliceOffset bandList fb.bandLen p.1.val + p.2.val = idx.val / 2 :=
    congrArg Fin.val hq
  let jSlice : Fin (2 * fb.bandLen bandList[p.1]) := ⟨2 * p.2.val + idx.val % 2, by omega⟩
  have hidx_eq :
      finCongr (sum_map_two_mul bandList fb.bandLen).symm idx =
        ⟨sliceOffset bandList (fun l ↦ 2 * fb.bandLen l) p.1.val + jSlice.val,
          sliceOffset_add_lt bandList (fun l ↦ 2 * fb.bandLen l) p.1 jSlice⟩ := by
    ext
    dsimp [jSlice]
    rw [sliceOffset_two_mul]
    omega
  rw [LayeredCircuit.eval_castDims, hidx_eq, LayeredCircuit.eval_directSumList_slice]
  have hslice_in :
      (fun k : Fin (2 * fb.bandLen bandList[p.1]) ↦
        packBandFamily fb bandList c
          (finCongr (sum_map_two_mul bandList fb.bandLen)
            ⟨sliceOffset bandList (fun l ↦ 2 * fb.bandLen l) p.1.val + k.val,
              sliceOffset_add_lt bandList (fun l ↦ 2 * fb.bandLen l) p.1 k⟩)) =
      unpackSignal (c bandList[p.1]) := by
    ext k
    rw [packBandFamily_def, unpackSignal_def, unpackSignal_def]
    simp only [finCongr_apply, Fin.val_cast]
    have hdiv : (sliceOffset bandList (fun l ↦ 2 * fb.bandLen l) p.1.val + k.val) / 2 =
        sliceOffset bandList fb.bandLen p.1.val + k.val / 2 := by
      rw [sliceOffset_two_mul]; omega
    have hmod : (sliceOffset bandList (fun l ↦ 2 * fb.bandLen l) p.1.val + k.val) % 2 =
        k.val % 2 := by
      rw [sliceOffset_two_mul]; omega
    have hlt_k : k.val / 2 < fb.bandLen bandList[p.1] := by omega
    have hlt_sum : (sliceOffset bandList (fun l ↦ 2 * fb.bandLen l) p.1.val + k.val) / 2 <
        (bandList.map fb.bandLen).sum :=
      hdiv ▸ sliceOffset_add_lt bandList fb.bandLen p.1 ⟨k.val / 2, hlt_k⟩
    have harg :
        (bandSlotEquiv fb bandList).symm
          ⟨(sliceOffset bandList (fun l ↦ 2 * fb.bandLen l) p.1.val + k.val) / 2, hlt_sum⟩ =
        ⟨p.1, ⟨k.val / 2, hlt_k⟩⟩ := by
      apply (bandSlotEquiv fb bandList).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext hdiv
    have hstep : ∀ (q₁ q₂ : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])),
        q₁ = q₂ → c bandList[q₁.1] q₁.2 = c bandList[q₂.1] q₂.2 := by
      rintro _ _ rfl; rfl
    simp only [hmod]
    split_ifs <;> congr 1 <;> exact hstep _ _ harg
  rw [hslice_in]
  have hout := congrArg unpackSignal
    (hcirc bandList[p.1] (List.getElem_mem p.1.isLt) (c bandList[p.1]))
  rw [unpackSignal_packSignal] at hout
  rw [hout]
  rw [packBandFamily_def, unpackSignal_def, unpackSignal_def]
  dsimp only [jSlice, p]
  have hmod2 : (2 * ((bandSlotEquiv fb bandList).symm ⟨idx.val / 2, by omega⟩).2.val +
      idx.val % 2) % 2 = idx.val % 2 := by omega
  have hdiv2 : (2 * ((bandSlotEquiv fb bandList).symm ⟨idx.val / 2, by omega⟩).2.val +
      idx.val % 2) / 2 = ((bandSlotEquiv fb bandList).symm ⟨idx.val / 2, by omega⟩).2.val := by
    omega
  simp only [hmod2, hdiv2]

/-! ### 3. Disjoint Active-Slot Partition and Forward Router `BlockLayer` -/

/-- Complete enumeration of all `(bandIndex, localSlot)` pairs along `bandList`. -/
def allBandSlots {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (bandList : List Λ) :
    List (Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) :=
  (List.finRange bandList.length).flatMap fun i ↦
    (List.finRange (fb.bandLen bandList[i])).map fun m ↦ ⟨i, m⟩

theorem mem_allBandSlots {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) :
    List.Mem p (allBandSlots fb bandList) := by
  dsimp [allBandSlots]
  exact List.mem_flatMap.mpr
    ⟨p.1, List.mem_finRange p.1, List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

theorem nodup_allBandSlots {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (bandList : List Λ) :
    (allBandSlots fb bandList).Nodup := by
  dsimp [allBandSlots]
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · exact (List.nodup_finRange _).map fun m₁ m₂ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · refine List.Pairwise.imp_of_mem (fun {i₁} _ {i₂} _ hne p hp₁ hp₂ ↦ ?_)
      (List.nodup_finRange bandList.length)
    rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨_, _, h2⟩
    exact hne (Sigma.mk.inj_iff.mp h2).1.symm

/-- Ordered list of active filterbank slots `(i, m)` across `bandList` whose assigned bin `k` has
nonzero window `g_{l, k} ≠ 0` and accesses the unordered packed pair `b : Fin (L / 2 + 1)`. -/
noncomputable def pairSlotList {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (b : Fin (L / 2 + 1)) :
    List (Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) := by
  classical
  exact (allBandSlots fb bandList).filter fun p ↦
    match fb.slotBin bandList[p.1] p.2 with
    | none => false
    | some k => decide (fb.window bandList[p.1] k ≠ 0 ∧ pairRep L (modPackedIdx L k.val) = b)

theorem nodup_pairSlotList {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (b : Fin (L / 2 + 1)) :
    (pairSlotList fb bandList b).Nodup := by
  classical
  exact (nodup_allBandSlots fb bandList).filter _

private lemma list_mem_filter_iff {α : Type*} (pred : α → Bool) (l : List α) (a : α) :
    List.Mem a (l.filter pred) ↔ List.Mem a l ∧ pred a = true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  | cons hd tl ih =>
    simp only [List.filter_cons]
    split_ifs with hpred
    · constructor
      · intro hmem
        cases hmem with
        | head _ => exact ⟨List.Mem.head _, hpred⟩
        | tail _ hmem' => exact ⟨List.Mem.tail _ (ih.mp hmem').1, (ih.mp hmem').2⟩
      · rintro ⟨hmem, ha⟩
        cases hmem with
        | head _ => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail _ (ih.mpr ⟨htl, ha⟩)
    · constructor
      · intro hmem
        exact ⟨List.Mem.tail _ (ih.mp hmem).1, (ih.mp hmem).2⟩
      · rintro ⟨hmem, ha⟩
        cases hmem with
        | head _ => simp [hpred] at ha
        | tail _ htl => exact ih.mpr ⟨htl, ha⟩

theorem mem_pairSlotList_iff {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (b : Fin (L / 2 + 1))
    (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) :
    List.Mem p (pairSlotList fb bandList b) ↔
      ∃ k : Fin (2 * L),
        fb.slotBin bandList[p.1] p.2 = some k ∧
          fb.window bandList[p.1] k ≠ 0 ∧
          pairRep L (modPackedIdx L k.val) = b := by
  classical
  dsimp only [pairSlotList]
  rw [list_mem_filter_iff]
  simp only [mem_allBandSlots, true_and]
  cases fb.slotBin bandList[p.1] p.2 with
  | none => simp
  | some k => simp [decide_eq_true_eq]

private def slotToBandPair {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) :
    Σ l : Λ, Fin (fb.bandLen l) :=
  ⟨bandList[p.1], p.2⟩

private lemma slotToBandPair_injective {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hNodup : bandList.Nodup) :
    Function.Injective (slotToBandPair fb bandList) := by
  rintro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ heq
  dsimp [slotToBandPair] at heq
  have hi : i₁ = i₂ := Fin.ext ((hNodup.getElem_inj_iff).mp (Sigma.mk.inj_iff.mp heq).1)
  subst hi
  have hm : m₁ = m₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  subst hm
  rfl

private noncomputable def bandPairToSlot {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hMem : ∀ l : Λ, l ∈ bandList)
    (s : Σ l : Λ, Fin (fb.bandLen l)) :
    Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i]) := by
  classical
  have hlt : bandList.idxOf s.1 < bandList.length := List.idxOf_lt_length_iff.mpr (hMem s.1)
  let i : Fin bandList.length := ⟨bandList.idxOf s.1, hlt⟩
  exact ⟨i, Fin.cast (congrArg fb.bandLen (List.getElem_idxOf hlt).symm) s.2⟩

private lemma slotToBandPair_bandPairToSlot {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hMem : ∀ l : Λ, l ∈ bandList) (s : Σ l : Λ, Fin (fb.bandLen l)) :
    slotToBandPair fb bandList (bandPairToSlot fb bandList hMem s) = s := by
  classical
  dsimp [slotToBandPair, bandPairToSlot]
  have hlt : bandList.idxOf s.1 < bandList.length := List.idxOf_lt_length_iff.mpr (hMem s.1)
  have hi : bandList[bandList.idxOf s.1] = s.1 := List.getElem_idxOf hlt
  refine Sigma.ext hi ((Fin.heq_ext_iff (congrArg fb.bandLen hi)).mpr ?_)
  dsimp only
  exact Fin.val_cast _ _

private lemma bandPairToSlot_slotToBandPair {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hNodup : bandList.Nodup) (hMem : ∀ l : Λ, l ∈ bandList)
    (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) :
    bandPairToSlot fb bandList hMem (slotToBandPair fb bandList p) = p :=
  slotToBandPair_injective fb bandList hNodup
    (slotToBandPair_bandPairToSlot fb bandList hMem (slotToBandPair fb bandList p))

private lemma slotBin_bandPairToSlot {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (bandList : List Λ) (hMem : ∀ l : Λ, l ∈ bandList) (s : Σ l : Λ, Fin (fb.bandLen l)) :
    fb.slotBin bandList[(bandPairToSlot fb bandList hMem s).1]
        (bandPairToSlot fb bandList hMem s).2 = fb.slotBin s.1 s.2 ∧
      fb.window bandList[(bandPairToSlot fb bandList hMem s).1] = fb.window s.1 := by
  classical
  dsimp [bandPairToSlot]
  have hlt : bandList.idxOf s.1 < bandList.length := List.idxOf_lt_length_iff.mpr (hMem s.1)
  have hi : bandList[bandList.idxOf s.1] = s.1 := List.getElem_idxOf hlt
  have haux : ∀ (l : Λ) (hl : l = s.1),
      fb.slotBin l (Fin.cast (congrArg fb.bandLen hl.symm) s.2) = fb.slotBin s.1 s.2 ∧
      fb.window l = fb.window s.1 := by
    rintro _ rfl; exact ⟨rfl, rfl⟩
  exact haux bandList[bandList.idxOf s.1] hi

/-- The number of active slots in `pairSlotList fb bandList b` equals `pairFanOut fb b`. -/
theorem length_pairSlotList_eq_pairFanOut {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (hNodup : bandList.Nodup) (hMem : ∀ l : Λ, l ∈ bandList) (b : Fin (L / 2 + 1)) :
    (pairSlotList fb bandList b).length = pairFanOut fb (pairBaseIdx L b) := by
  classical
  rw [pairFanOut_def, ← List.toFinset_card_of_nodup (nodup_pairSlotList fb bandList b)]
  symm
  refine Finset.card_bij'
    (fun s _ ↦ bandPairToSlot fb bandList hMem s)
    (fun p _ ↦ slotToBandPair fb bandList p)
    ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_pairActiveSlots_iff] at hs
    rcases hs with ⟨k, hslot, hw, hpair⟩
    have hsb := slotBin_bandPairToSlot fb bandList hMem s
    rw [List.mem_toFinset]
    exact (mem_pairSlotList_iff fb bandList b _).mpr
      ⟨k, hsb.1.trans hslot, by rw [hsb.2]; exact hw, (pairRep_modPackedIdx_eq L k.val b).mpr hpair⟩
  · intro p hp
    rcases (mem_pairSlotList_iff fb bandList b p).mp (List.mem_toFinset.mp hp) with
      ⟨k, hslot, hw, hrep⟩
    rw [mem_pairActiveSlots_iff]
    exact ⟨k, hslot, hw, (pairRep_modPackedIdx_eq L k.val b).mp hrep⟩
  · intro s _
    exact slotToBandPair_bandPairToSlot fb bandList hMem s
  · intro p _
    exact bandPairToSlot_slotToBandPair fb bandList hNodup hMem p

/-- Distinct pairs `(b, r)` index distinct active slots `(pairSlotList fb bandList b)[r]`. -/
theorem pairSlotList_getElem_injective {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) :
    Function.Injective fun q : Σ b : Fin (L / 2 + 1), Fin (pairSlotList fb bandList b).length ↦
      (pairSlotList fb bandList q.1)[q.2] := by
  rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ heq
  dsimp only at heq
  let p := (pairSlotList fb bandList b₁)[r₁]
  have hp₁ : List.Mem p (pairSlotList fb bandList b₁) := List.getElem_mem r₁.isLt
  have hp₂ : List.Mem p (pairSlotList fb bandList b₂) := by
    change List.Mem (pairSlotList fb bandList b₁)[r₁] (pairSlotList fb bandList b₂)
    rw [heq]; exact List.getElem_mem r₂.isLt
  rcases (mem_pairSlotList_iff fb bandList b₁ p).mp hp₁ with ⟨k₁, hslot₁, _, hrep₁⟩
  rcases (mem_pairSlotList_iff fb bandList b₂ p).mp hp₂ with ⟨k₂, hslot₂, _, hrep₂⟩
  rw [hslot₁] at hslot₂
  have hk : k₁ = k₂ := Option.some.inj hslot₂
  have hb : b₁ = b₂ := hrep₁.symm.trans (hk ▸ hrep₂)
  subst hb
  have hr : r₁ = r₂ := Fin.ext (((nodup_pairSlotList fb bandList b₁).getElem_inj_iff).mp heq)
  subst hr
  rfl

/-- Input coordinate equivalence
`(Σ b : Fin (L / 2 + 1), Fin (2 * pairComplexCount L b)) ≃ Fin (2 * L)` routing unpacked
packed-spectrum entries to the unordered packed-pair blocks of `routerBlockLayer`. -/
def routerInEquiv (L : ℕ) [NeZero L] :
    (Σ b : Fin (L / 2 + 1), Fin (2 * pairComplexCount L b)) ≃ Fin (2 * L) where
  toFun p :=
    let u := unpackIndexEquiv (pairComplexCount L p.1) p.2
    (unpackIndexEquiv L).symm (packedPairEquiv L ⟨p.1, u.1⟩, u.2)
  invFun j :=
    let v := unpackIndexEquiv L j
    let bc := (packedPairEquiv L).symm v.1
    ⟨bc.1, (unpackIndexEquiv (pairComplexCount L bc.1)).symm (bc.2, v.2)⟩
  left_inv p := by
    rcases p with ⟨b, idx⟩
    dsimp only
    rw [Equiv.apply_symm_apply]; dsimp only; rw [Equiv.symm_apply_apply]; dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv j := by
    dsimp only
    rw [Equiv.apply_symm_apply]; dsimp only; rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

@[simp]
theorem routerInEquiv_apply (L : ℕ) [NeZero L]
    (p : Σ b : Fin (L / 2 + 1), Fin (2 * pairComplexCount L b)) :
    routerInEquiv L p =
      let u := unpackIndexEquiv (pairComplexCount L p.1) p.2
      (unpackIndexEquiv L).symm (packedPairEquiv L ⟨p.1, u.1⟩, u.2) := by
  rfl

@[simp]
theorem routerInEquiv_symm_apply (L : ℕ) [NeZero L] (j : Fin (2 * L)) :
    (routerInEquiv L).symm j =
      let v := unpackIndexEquiv L j
      let bc := (packedPairEquiv L).symm v.1
      ⟨bc.1, (unpackIndexEquiv (pairComplexCount L bc.1)).symm (bc.2, v.2)⟩ := by
  rfl

private noncomputable def routerBlockMatA {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (b : Fin (L / 2 + 1)) :
    Matrix (Fin (pairSlotList fb bandList b).length) (Fin (pairComplexCount L b)) ℂ :=
  Matrix.of fun r c ↦
    let p := (pairSlotList fb bandList b)[r]
    match fb.slotBin bandList[p.1] p.2 with
    | none => 0
    | some k =>
      if packedPairEquiv L ⟨b, c⟩ = modPackedIdx L k.val then
        (2 : ℂ)⁻¹ * (fb.window bandList[p.1] k : ℂ) * (1 - Complex.I * twiddleFactor L k.val)
      else 0

private noncomputable def routerBlockMatB {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (b : Fin (L / 2 + 1)) :
    Matrix (Fin (pairSlotList fb bandList b).length) (Fin (pairComplexCount L b)) ℂ :=
  Matrix.of fun r c ↦
    let p := (pairSlotList fb bandList b)[r]
    match fb.slotBin bandList[p.1] p.2 with
    | none => 0
    | some k =>
      if packedPairEquiv L ⟨b, c⟩ = negModPackedIdx L k.val then
        (2 : ℂ)⁻¹ * (fb.window bandList[p.1] k : ℂ) * (1 + Complex.I * twiddleFactor L k.val)
      else 0

private noncomputable def routerOutSrcAux {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) (parity : Fin 2) :
    (opt : Option (Fin (2 * L))) → fb.slotBin bandList[p.1] p.2 = opt →
    Option ((Σ b : Fin (L / 2 + 1), Fin (2 * (pairSlotList fb bandList b).length)) × Bool)
  | none, _ => none
  | some k, hslot => by
    classical
    exact if h : fb.window bandList[p.1] k ≠ 0 then
      let b := pairRep L (modPackedIdx L k.val)
      have hp : List.Mem p (pairSlotList fb bandList b) :=
        (mem_pairSlotList_iff fb bandList b p).mpr ⟨k, hslot, h, rfl⟩
      let r : Fin (pairSlotList fb bandList b).length :=
        ⟨(pairSlotList fb bandList b).idxOf p, List.idxOf_lt_length_iff.mpr hp⟩
      some (⟨b, (unpackIndexEquiv (pairSlotList fb bandList b).length).symm (r, parity)⟩, false)
    else none

private lemma routerOutSrcAux_eq_none {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) (parity : Fin 2)
    (opt : Option (Fin (2 * L))) (hslot : fb.slotBin bandList[p.1] p.2 = opt)
    (hnone : opt = none) :
    routerOutSrcAux fb bandList p parity opt hslot = none := by
  subst hnone; rfl

private lemma routerOutSrcAux_eq_some {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (p : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])) (parity : Fin 2)
    (opt : Option (Fin (2 * L))) (hslot : fb.slotBin bandList[p.1] p.2 = opt)
    (k : Fin (2 * L)) (hsome : opt = some k) :
    routerOutSrcAux fb bandList p parity opt hslot =
      routerOutSrcAux fb bandList p parity (some k) (hslot.trans hsome) := by
  subst hsome; rfl

private noncomputable def routerOutSrc {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (idx : Fin (2 * (bandList.map fb.bandLen).sum)) :
    Option ((Σ b : Fin (L / 2 + 1), Fin (2 * (pairSlotList fb bandList b).length)) × Bool) :=
  let u := unpackIndexEquiv (bandList.map fb.bandLen).sum idx
  let p := (bandSlotEquiv fb bandList).symm u.1
  routerOutSrcAux fb bandList p u.2 (fb.slotBin bandList[p.1] p.2) rfl

private lemma routerOutSrc_noDup {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) :
    ∀ j₁ j₂ p s₁ s₂,
      routerOutSrc fb bandList j₁ = some (p, s₁) →
      routerOutSrc fb bandList j₂ = some (p, s₂) → j₁ = j₂ := by
  classical
  intro j₁ j₂ outP s₁ s₂ h₁ h₂
  rcases outP with ⟨b, outIdx⟩
  let u₁ := unpackIndexEquiv (bandList.map fb.bandLen).sum j₁
  let p₁ := (bandSlotEquiv fb bandList).symm u₁.1
  let u₂ := unpackIndexEquiv (bandList.map fb.bandLen).sum j₂
  let p₂ := (bandSlotEquiv fb bandList).symm u₂.1
  dsimp only [routerOutSrc] at h₁ h₂
  cases hsb₁ : fb.slotBin bandList[p₁.1] p₁.2 with
  | none =>
    rw [routerOutSrcAux_eq_none fb bandList p₁ u₁.2 _ rfl hsb₁] at h₁
    cases h₁
  | some k₁ =>
    rw [routerOutSrcAux_eq_some fb bandList p₁ u₁.2 _ rfl k₁ hsb₁] at h₁
    dsimp only [routerOutSrcAux] at h₁
    split_ifs at h₁ with hw₁
    · cases hsb₂ : fb.slotBin bandList[p₂.1] p₂.2 with
      | none =>
        rw [routerOutSrcAux_eq_none fb bandList p₂ u₂.2 _ rfl hsb₂] at h₂
        cases h₂
      | some k₂ =>
        rw [routerOutSrcAux_eq_some fb bandList p₂ u₂.2 _ rfl k₂ hsb₂] at h₂
        dsimp only [routerOutSrcAux] at h₂
        split_ifs at h₂ with hw₂
        have h1' := (Prod.mk.inj (Option.some.inj h₁)).1
        have h2' := (Prod.mk.inj (Option.some.inj h₂)).1
        have hb₁ : pairRep L (modPackedIdx L k₁.val) = b := (Sigma.mk.inj_iff.mp h1').1
        have hb₂ : pairRep L (modPackedIdx L k₂.val) = b := (Sigma.mk.inj_iff.mp h2').1
        have hpair_aux : ∀ {b' : Fin (L / 2 + 1)} (_ : b' = b)
            (r' : Fin (pairSlotList fb bandList b').length) (par' : Fin 2),
            (⟨b', (unpackIndexEquiv _).symm (r', par')⟩ :
              Σ b'' : Fin (L / 2 + 1), Fin (2 * (pairSlotList fb bandList b'').length)) =
              ⟨b, outIdx⟩ →
            r'.val = (unpackIndexEquiv _ outIdx).1.val ∧
              par' = (unpackIndexEquiv _ outIdx).2 := by
          rintro b' rfl r' par' heq
          have hidx := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have hp' := congrArg (unpackIndexEquiv _) hidx
          rw [Equiv.apply_symm_apply] at hp'
          exact ⟨congrArg (fun x ↦ x.1.val) hp', congrArg Prod.snd hp'⟩
        have hres₁ := hpair_aux hb₁ _ u₁.2 h1'
        have hres₂ := hpair_aux hb₂ _ u₂.2 h2'
        have hr₁ : (pairSlotList fb bandList b).idxOf p₁ =
            (unpackIndexEquiv _ outIdx).1.val := by
          have := hres₁.1; dsimp only at this; rwa [hb₁] at this
        have hr₂ : (pairSlotList fb bandList b).idxOf p₂ =
            (unpackIndexEquiv _ outIdx).1.val := by
          have := hres₂.1; dsimp only at this; rwa [hb₂] at this
        have hp₁_mem : List.Mem p₁ (pairSlotList fb bandList b) :=
          (mem_pairSlotList_iff fb bandList b p₁).mpr ⟨k₁, hsb₁, hw₁, hb₁⟩
        have hp₂_mem : List.Mem p₂ (pairSlotList fb bandList b) :=
          (mem_pairSlotList_iff fb bandList b p₂).mpr ⟨k₂, hsb₂, hw₂, hb₂⟩
        have hlt₁ := List.idxOf_lt_length_iff.mpr hp₁_mem
        have hlt₂ := List.idxOf_lt_length_iff.mpr hp₂_mem
        have hp_eq : p₁ = p₂ := by
          rw [← List.getElem_idxOf hlt₁, ← List.getElem_idxOf hlt₂]
          congr 1
          exact hr₁.trans hr₂.symm
        exact (unpackIndexEquiv _).injective
          (Prod.ext ((bandSlotEquiv fb bandList).symm.injective hp_eq)
            (hres₁.2.trans hres₂.2.symm))

/-- Genuine `BlockLayer` realizing the packed multi-band CQT router `Z ↦ {R_λ Z}_λ` with
`L / 2 + 1` independent blocks corresponding to the unordered packed pairs `{b, L - b}`. -/
noncomputable def routerBlockLayer {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) :
    BlockLayer (2 * L) (2 * (bandList.map fb.bandLen).sum) where
  numBlocks := L / 2 + 1
  inDim b := 2 * pairComplexCount L b
  outDim b := 2 * (pairSlotList fb bandList b).length
  mat b := conjLinearToRealMatrix (routerBlockMatA fb bandList b) (routerBlockMatB fb bandList b)
  inSrc p := some (routerInEquiv L p, false)
  inNoDup _ _ _ _ _ h₁ h₂ :=
    (routerInEquiv L).injective
      ((Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm)
  outSrc := routerOutSrc fb bandList
  outNoDup := routerOutSrc_noDup fb bandList

/-- The real block width of `routerBlockLayer` is bounded by `factorisationWidthBound r D`. -/
theorem routerBlockLayer_maxWidth_le {L r : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ)
    (hNodup : bandList.Nodup) (hMem : ∀ l : Λ, l ∈ bandList) :
    (routerBlockLayer fb bandList).maxWidth ≤ factorisationWidthBound r (maxFanOut fb) := by
  rw [BlockLayer.maxWidth_def]
  refine Finset.sup_le fun b _ ↦ Nat.max_le.mpr ⟨?_, ?_⟩
  · dsimp [routerBlockLayer]
    exact le_trans (two_mul_pairComplexCount_le_four L b)
      (four_le_factorisationWidthBound r (maxFanOut fb))
  · dsimp [routerBlockLayer]
    rw [length_pairSlotList_eq_pairFanOut fb bandList hNodup hMem b]
    exact le_trans (two_mul_pairFanOut_le_two_mul_maxFanOut fb (pairBaseIdx L b))
      (two_mul_fanOut_le_factorisationWidthBound r (maxFanOut fb))

private lemma routerBlockMat_eval {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (b : Fin (L / 2 + 1))
    (r : Fin (pairSlotList fb bandList b).length) (Z : Fin L → ℂ) :
    ((routerBlockMatA fb bandList b).mulVec (fun c ↦ Z (packedPairEquiv L ⟨b, c⟩)) +
      (routerBlockMatB fb bandList b).mulVec (star fun c ↦ Z (packedPairEquiv L ⟨b, c⟩))) r =
      let p := (pairSlotList fb bandList b)[r]
      bandRouter fb bandList[p.1] Z p.2 := by
  rw [bandRouter_def]
  dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, routerBlockMatA, routerBlockMatB,
    Matrix.of_apply]
  set p := (pairSlotList fb bandList b)[r]
  rcases (mem_pairSlotList_iff fb bandList b p).mp (List.getElem_mem r.isLt) with
    ⟨k, hslot, _, hrep⟩
  rw [hslot]
  dsimp only []
  have hpair : packedPair L (modPackedIdx L k.val) = packedPair L (pairBaseIdx L b) :=
    (pairRep_modPackedIdx_eq L k.val b).mp hrep
  have hexA : ∃ c₀ : Fin (pairComplexCount L b),
      packedPairEquiv L ⟨b, c₀⟩ = modPackedIdx L k.val := by
    let pA := (packedPairEquiv L).symm (modPackedIdx L k.val)
    have hb0 : pA.1 = b := by
      have h := pairRep_packedPairEquiv L pA
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans hrep
    refine ⟨Fin.cast (congrArg (pairComplexCount L) hb0) pA.2, ?_⟩
    have hsig : (⟨b, Fin.cast (congrArg (pairComplexCount L) hb0) pA.2⟩ :
        Σ b' : Fin (L / 2 + 1), Fin (pairComplexCount L b')) = pA :=
      Sigma.ext hb0.symm ((Fin.heq_ext_iff (congrArg (pairComplexCount L) hb0.symm)).mpr rfl)
    rw [hsig, Equiv.apply_symm_apply]
  have hexB : ∃ c₁ : Fin (pairComplexCount L b),
      packedPairEquiv L ⟨b, c₁⟩ = negModPackedIdx L k.val := by
    have hrepB : pairRep L (negModPackedIdx L k.val) = b := by
      rw [← modPackedIdx_coe_fin (negModPackedIdx L k.val), pairRep_modPackedIdx_eq,
        modPackedIdx_coe_fin, ← negModPackedIdx_modPackedIdx k.val, packedPair_negModPackedIdx]
      exact hpair
    let pB := (packedPairEquiv L).symm (negModPackedIdx L k.val)
    have hb1 : pB.1 = b := by
      have h := pairRep_packedPairEquiv L pB
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans hrepB
    refine ⟨Fin.cast (congrArg (pairComplexCount L) hb1) pB.2, ?_⟩
    have hsig : (⟨b, Fin.cast (congrArg (pairComplexCount L) hb1) pB.2⟩ :
        Σ b' : Fin (L / 2 + 1), Fin (pairComplexCount L b')) = pB :=
      Sigma.ext hb1.symm ((Fin.heq_ext_iff (congrArg (pairComplexCount L) hb1.symm)).mpr rfl)
    rw [hsig, Equiv.apply_symm_apply]
  rcases hexA with ⟨c₀, hc₀⟩
  rcases hexB with ⟨c₁, hc₁⟩
  have huniqA : ∀ c : Fin (pairComplexCount L b),
      packedPairEquiv L ⟨b, c⟩ = modPackedIdx L k.val ↔ c = c₀ := fun c ↦
    ⟨fun hc ↦ eq_of_heq (Sigma.mk.inj_iff.mp ((packedPairEquiv L).injective (hc.trans hc₀.symm))).2,
     fun h ↦ h ▸ hc₀⟩
  have huniqB : ∀ c : Fin (pairComplexCount L b),
      packedPairEquiv L ⟨b, c⟩ = negModPackedIdx L k.val ↔ c = c₁ := fun c ↦
    ⟨fun hc ↦ eq_of_heq (Sigma.mk.inj_iff.mp ((packedPairEquiv L).injective (hc.trans hc₁.symm))).2,
     fun h ↦ h ▸ hc₁⟩
  simp_rw [huniqA, huniqB]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hc₀, hc₁,
    Pi.star_apply]
  ring

private lemma routerBlockLayer_blockInput {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (Z : Fin L → ℂ)
    (b : Fin (L / 2 + 1)) (i : Fin (2 * pairComplexCount L b)) :
    BlockLayer.blockInput (routerBlockLayer fb bandList) (unpackSignal Z) b i =
      unpackSignal (fun c : Fin (pairComplexCount L b) ↦ Z (packedPairEquiv L ⟨b, c⟩)) i := by
  dsimp only [routerBlockLayer]
  rw [BlockLayer.blockInput_def]
  change (unpackSignal Z) (routerInEquiv L ⟨b, i⟩) =
    unpackSignal (fun c : Fin (pairComplexCount L b) ↦ Z (packedPairEquiv L ⟨b, c⟩)) i
  rw [routerInEquiv_apply, unpackSignal_def, unpackSignal_def]
  dsimp only
  have hfst : (unpackIndexEquiv (pairComplexCount L b) i).1 = ⟨i.val / 2, by omega⟩ :=
    Fin.ext (unpackIndexEquiv_fst (pairComplexCount L b) i)
  have hdiv : ((unpackIndexEquiv L).symm
      (packedPairEquiv L ⟨b, (unpackIndexEquiv (pairComplexCount L b) i).1⟩,
        (unpackIndexEquiv (pairComplexCount L b) i).2)).val / 2 =
      (packedPairEquiv L ⟨b, ⟨i.val / 2, by omega⟩⟩).val := by
    rw [unpackIndexEquiv_symm_val, hfst, unpackIndexEquiv_snd]
    dsimp only
    omega
  have hmod : ((unpackIndexEquiv L).symm
      (packedPairEquiv L ⟨b, (unpackIndexEquiv (pairComplexCount L b) i).1⟩,
        (unpackIndexEquiv (pairComplexCount L b) i).2)).val % 2 = i.val % 2 := by
    rw [unpackIndexEquiv_symm_val, unpackIndexEquiv_snd]
    dsimp only
    omega
  simp only [hmod]
  split_ifs <;> congr 2 <;> ext <;> exact hdiv

/-- Exact evaluation of `routerBlockLayer`: on any unpacked spectrum `P⁻¹ Z`, it outputs the
packed multi-band routed spectra `{R_λ Z}_λ`. -/
theorem routerBlockLayer_eval {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (bandList : List Λ) (Z : Fin L → ℂ) :
    (routerBlockLayer fb bandList).eval (unpackSignal Z) =
      packBandFamily fb bandList (fun l ↦ bandRouter fb l Z) := by
  classical
  ext idx
  let u := unpackIndexEquiv (bandList.map fb.bandLen).sum idx
  let p := (bandSlotEquiv fb bandList).symm u.1
  have hp_idx : (bandSlotEquiv fb bandList).symm ⟨idx.val / 2, by omega⟩ = p :=
    congrArg (bandSlotEquiv fb bandList).symm
      (Fin.ext (unpackIndexEquiv_fst (bandList.map fb.bandLen).sum idx).symm)
  have hband_eq :
      bandRouter fb bandList[((bandSlotEquiv fb bandList).symm ⟨idx.val / 2, by omega⟩).1] Z
          ((bandSlotEquiv fb bandList).symm ⟨idx.val / 2, by omega⟩).2 =
        bandRouter fb bandList[p.1] Z p.2 := by
    have hstep : ∀ (q₁ q₂ : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])),
        q₁ = q₂ → bandRouter fb bandList[q₁.1] Z q₁.2 = bandRouter fb bandList[q₂.1] Z q₂.2 := by
      rintro _ _ rfl; rfl
    exact hstep _ _ hp_idx
  have hcases : fb.slotBin bandList[p.1] p.2 = none ∨
      ∃ k : Fin (2 * L), fb.slotBin bandList[p.1] p.2 = some k := by
    cases fb.slotBin bandList[p.1] p.2 with
    | none => exact Or.inl rfl
    | some k => exact Or.inr ⟨k, rfl⟩
  rcases hcases with hsb | ⟨k, hsb⟩
  · have hsrc : (routerBlockLayer fb bandList).outSrc idx = none :=
      routerOutSrcAux_eq_none fb bandList p u.2 _ rfl hsb
    rw [BlockLayer.eval_def, hsrc]
    dsimp only
    rw [packBandFamily_def, unpackSignal_def]
    dsimp only
    rw [hband_eq, bandRouter_def, hsb]
    split_ifs <;> rfl
  · by_cases hw : fb.window bandList[p.1] k = 0
    · have hsrc : (routerBlockLayer fb bandList).outSrc idx = none := by
        change routerOutSrc fb bandList idx = none
        dsimp only [routerOutSrc]
        rw [routerOutSrcAux_eq_some fb bandList p u.2 _ rfl k hsb]
        dsimp only [routerOutSrcAux]
        split_ifs with hnz
        · exact absurd hw hnz
        · rfl
      rw [BlockLayer.eval_def, hsrc]
      dsimp only
      rw [packBandFamily_def, unpackSignal_def]
      dsimp only
      rw [hband_eq, bandRouter_def, hsb]
      dsimp only
      rw [hw]
      split_ifs <;> simp
    · have hp_mem := (mem_pairSlotList_iff fb bandList _ p).mpr ⟨k, hsb, hw, rfl⟩
      have hlt := List.idxOf_lt_length_iff.mpr hp_mem
      let b := pairRep L (modPackedIdx L k.val)
      let outIdx : Fin (2 * (pairSlotList fb bandList b).length) :=
        (unpackIndexEquiv (pairSlotList fb bandList b).length).symm
          (⟨(pairSlotList fb bandList b).idxOf p, hlt⟩, u.2)
      have hsrc : (routerBlockLayer fb bandList).outSrc idx = some (⟨b, outIdx⟩, false) := by
        change routerOutSrc fb bandList idx = some (⟨b, outIdx⟩, false)
        dsimp only [routerOutSrc]
        rw [routerOutSrcAux_eq_some fb bandList p u.2 _ rfl k hsb]
        dsimp only [routerOutSrcAux]
        split_ifs with hnz
        · rfl
        · exact absurd hw hnz
      rw [BlockLayer.eval_def, hsrc]
      dsimp only
      have hbo : (routerBlockLayer fb bandList).blockOutput (unpackSignal Z) b outIdx =
          ((routerBlockLayer fb bandList).mat b).mulVec
            ((routerBlockLayer fb bandList).blockInput (unpackSignal Z) b) outIdx :=
        congrFun (BlockLayer.blockOutput_def (routerBlockLayer fb bandList) (unpackSignal Z) b)
          outIdx
      rw [hbo]
      have hbi : BlockLayer.blockInput (routerBlockLayer fb bandList) (unpackSignal Z) b =
          unpackSignal (fun c : Fin (pairComplexCount L b) ↦ Z (packedPairEquiv L ⟨b, c⟩)) :=
        funext (routerBlockLayer_blockInput fb bandList Z b)
      rw [hbi]
      have hmat := congrArg unpackSignal
        (packSignal_conjLinearToRealMatrix_mulVec
          (routerBlockMatA fb bandList b) (routerBlockMatB fb bandList b)
          (fun c ↦ Z (packedPairEquiv L ⟨b, c⟩)))
      rw [unpackSignal_packSignal] at hmat
      change (conjLinearToRealMatrix (routerBlockMatA fb bandList b)
          (routerBlockMatB fb bandList b)).mulVec
          (unpackSignal (fun c : Fin (pairComplexCount L b) ↦
            Z (packedPairEquiv L ⟨b, c⟩))) outIdx = _
      rw [hmat]
      have hval := congrArg (fun v ↦ unpackSignal v outIdx)
        (funext fun r ↦ routerBlockMat_eval fb bandList b r Z)
      dsimp only at hval
      rw [hval, packBandFamily_def, unpackSignal_def, unpackSignal_def]
      dsimp only
      have hmod2 : outIdx.val % 2 = idx.val % 2 := by
        dsimp only [outIdx, u]
        rw [unpackIndexEquiv_symm_val, unpackIndexEquiv_snd]
        dsimp only
        omega
      have hdiv2 : outIdx.val / 2 = (pairSlotList fb bandList b).idxOf p := by
        dsimp only [outIdx, u]
        rw [unpackIndexEquiv_symm_val, unpackIndexEquiv_snd]
        dsimp only
        omega
      let rOut : Fin (pairSlotList fb bandList b).length := ⟨outIdx.val / 2, by omega⟩
      have hget_out : (pairSlotList fb bandList b)[rOut] = p :=
        (congrArg (fun r : Fin (pairSlotList fb bandList b).length ↦
          (pairSlotList fb bandList b)[r]) (Fin.ext hdiv2 : rOut = ⟨_, hlt⟩)).trans
          (List.getElem_idxOf hlt)
      have hband_out :
          bandRouter fb bandList[((pairSlotList fb bandList b)[rOut]).1] Z
              ((pairSlotList fb bandList b)[rOut]).2 =
            bandRouter fb bandList[p.1] Z p.2 := by
        have hstep : ∀ (q₁ q₂ : Σ i : Fin bandList.length, Fin (fb.bandLen bandList[i])),
            q₁ = q₂ →
              bandRouter fb bandList[q₁.1] Z q₁.2 = bandRouter fb bandList[q₂.1] Z q₂.2 := by
          rintro _ _ rfl; rfl
        exact hstep _ _ hget_out
      rw [hband_eq, hband_out]
      simp only [hmod2]

end Papers.arxiv_2609_29119
