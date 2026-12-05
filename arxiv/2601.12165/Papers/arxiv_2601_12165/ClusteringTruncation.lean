module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.FactorizationAndEGap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Cylinder FQHE Wavefunctions and Approximation Lemma (`lm:truncated Laughlin`)

Formalization of Sections 4.3.1--4.3.2 (`FQHS_as_MPS_Arxiv.tex`, lines 1632--1679): elementary
root-tiling blocks `elemBound`, truncated segmentations `isTruncSeg` (`𝓜_{b,N}(I, l)`), truncated
cylinder wavefunctions `cylTruncWavefn` (`eq:truncfact`), exact renewal splitting of `isTruncSeg`,
long-elementary-block renewal forcing, and Lemma 4.1 (`lm:truncated Laughlin`).

## Main declarations

- `elemBound`, `irredSegLen_voidSegment`, `elemBound_voidSegment`: orbital boundary positions
  `P_k = q k + b_{k-1}` (`P_0 = 0`) of elementary blocks `[P_k, P_{k+1})` and telescoping identity
  `D_{b[u,v), v-u} = P_v - P_{u+1}`.
- `monomerActiveLen`, `isTruncSeg`, `cylTruncWavefn`, `isTruncSeg_append_iff`: truncated
  segmentations `𝓜_{b,N}(I, l)` (`eq:truncfact`) and exact splitting across renewal cuts.
- `hasBoundaryAt_of_isTruncSeg_long_elem`: long elementary block `P_{k+1} - P_k ≥ l` (`1 ≤ k < N`)
  forces a renewal boundary at `k`.
- `norm_sq_cylWavefn_sub_trunc_singleton_le`, `norm_cylWavefn_sub_trunc_le`: Lemma 4.1
  (`lm:truncated Laughlin`, `L1648`--`L1655`).

## Formalization Notes

None (see `Papers/arxiv_2601_12165/ObservableWordBounds.lean` for the counterexample to two-sided
`eq:longblockfactor`).
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. Elementary Blocks, Telescoping Segment Length, and Truncated Wavefunctions -/

section ElementaryBlocksAndTruncation

/-- Orbital boundary `P_k` (`0 ≤ k ≤ N`) of the `k`-th elementary block `[P_k, P_{k+1})` in the
root tiling of `(N, b)`: `P_0 = 0` and `P_k = q k + b_{k-1}` for `1 ≤ k ≤ N` (`q N + b.lastVal` for
`k > N`). -/
@[expose] def elemBound (q : ℕ) {N : ℕ} (b : OrdPartition N) (k : ℕ) : ℕ :=
  if hk : 0 < k ∧ k ≤ N then q * k + b ⟨k - 1, by omega⟩
  else if k = 0 then 0 else q * N + b.lastVal

@[simp] theorem elemBound_zero (q : ℕ) {N : ℕ} (b : OrdPartition N) : elemBound q b 0 = 0 := by
  simp [elemBound]

theorem elemBound_of_pos_le (q : ℕ) {N : ℕ} (b : OrdPartition N) {k : ℕ} (hk0 : 0 < k)
    (hkN : k ≤ N) : elemBound q b k = q * k + b ⟨k - 1, by omega⟩ := by
  simp [elemBound, hk0, hkN]

@[simp] theorem elemBound_self (q : ℕ) {N : ℕ} (b : OrdPartition N) :
    elemBound q b N = q * N + b.lastVal := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [elemBound]
  · rw [elemBound_of_pos_le q b hN le_rfl, b.lastVal_of_pos hN]

/-- Elementary block `k < N` has orbital width `P_{k+1} - P_k ≥ q`. -/
theorem elemBound_step_ge (q : ℕ) {N : ℕ} (b : OrdPartition N) {k : ℕ} (hk : k < N) :
    elemBound q b k + q ≤ elemBound q b (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [elemBound_zero, zero_add, zero_add, elemBound_of_pos_le q b one_pos (by omega)]; omega
  · rw [elemBound_of_pos_le q b hk0 hk.le, elemBound_of_pos_le q b (by omega) (by omega)]
    have hmono : b ⟨k - 1, by omega⟩ ≤ b ⟨k, hk⟩ := b.monotone (Fin.mk_le_mk.mpr (by omega))
    have heq : (⟨k + 1 - 1, by omega⟩ : Fin N) = ⟨k, hk⟩ := Fin.ext (by simp)
    rw [heq, mul_add, mul_one]; omega

/-- Quantitative monotonicity `P_{k₁} + q * (k₂ - k₁) ≤ P_{k₂}` for `k₁ ≤ k₂ ≤ N`. -/
theorem elemBound_add_mul_le (q : ℕ) {N : ℕ} (b : OrdPartition N) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (h2N : k₂ ≤ N) :
    elemBound q b k₁ + q * (k₂ - k₁) ≤ elemBound q b k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
      have ih' := ih (by omega) (by omega)
      have hstep := elemBound_step_ge q b (k := k₁ + d) (by omega)
      rw [mul_add, mul_one, ← add_assoc]
      exact (Nat.add_le_add_right ih' q).trans (by simpa [add_assoc] using hstep)

/-- Monotonicity of `elemBound q b` on `{0, ..., N}` (in fact on all `ℕ`). -/
theorem elemBound_mono (q : ℕ) {N : ℕ} (b : OrdPartition N) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    elemBound q b k₁ ≤ elemBound q b k₂ := by
  by_cases h2N : k₂ ≤ N
  · exact (Nat.le_add_right _ _).trans (elemBound_add_mul_le q b h12 h2N)
  · have heq2 : elemBound q b k₂ = q * N + b.lastVal := by
      simp [elemBound, show ¬ k₂ ≤ N from h2N, show k₂ ≠ 0 by omega]
    rw [heq2, ← elemBound_self q b]
    by_cases h1N : k₁ ≤ N
    · exact (Nat.le_add_right _ _).trans (elemBound_add_mul_le q b h1N le_rfl)
    · have heq1 : elemBound q b k₁ = q * N + b.lastVal := by
        simp [elemBound, show ¬ k₁ ≤ N from h1N, show k₁ ≠ 0 by omega]
      rw [heq1, elemBound_self]

/-- Telescoping formula for `irredSegLen` of any void segment `voidSegment b u v`:
`D_{b[u,v), v - u} = P_v - P_{u + 1}` (`0 ≤ u < v ≤ N`). -/
theorem irredSegLen_voidSegment (q : ℕ) {N u v : ℕ} (b : OrdPartition N) (huv : u < v)
    (hv : v ≤ N) :
    irredSegLen q (voidSegment b u v hv) = elemBound q b v - elemBound q b (u + 1) := by
  have hpos : 0 < v - u := Nat.sub_pos_of_lt huv
  rw [irredSegLen_def, (voidSegment b u v hv).lastVal_of_pos hpos,
    (voidSegment b u v hv).headVal_of_pos hpos,
    elemBound_of_pos_le q b (by omega) hv, elemBound_of_pos_le q b (by omega) (by omega)]
  simp only [voidSegment_apply]
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · simp only [lt_irrefl, false_and, ↓reduceDIte, Nat.sub_zero, zero_add, mul_one]
    have hle : b ⟨0, by omega⟩ ≤ b ⟨v - 1, by omega⟩ :=
      b.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hidx1 : (⟨1 - 1, by omega⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext (by simp)
    rw [hidx1]
    have hq_eq : q * v = q * (v - 1) + q := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ v by omega), mul_add, mul_one]
    omega
  · have hcond : 0 < u ∧ u ≤ N := ⟨hu0, by omega⟩
    simp only [hcond, and_self, ↓reduceDIte]
    have hidx : (⟨u + (v - u - 1), by omega⟩ : Fin N) = ⟨v - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    have hidx0 : (⟨u + 0, by omega⟩ : Fin N) = ⟨u, by omega⟩ := Fin.ext (by simp)
    have hidx1 : (⟨u + 1 - 1, by omega⟩ : Fin N) = ⟨u, by omega⟩ := Fin.ext (by simp)
    rw [hidx, hidx0, hidx1]
    have hb1 : b ⟨u - 1, by omega⟩ ≤ b ⟨u, by omega⟩ := b.monotone (Fin.mk_le_mk.mpr (by omega))
    have hb2 : b ⟨u, by omega⟩ ≤ b ⟨v - 1, by omega⟩ := b.monotone (Fin.mk_le_mk.mpr (by omega))
    have hq_eq : q * v = q * (u + 1) + q * (v - u - 1) := by
      rw [← mul_add]; congr 1; omega
    omega

/-- Shift compatibility of `elemBound` on `voidSegment b u v`:
for `0 ≤ k ≤ v - u`,
`elemBound q (voidSegment b u v hv) k = elemBound q b (u + k) - elemBound q b u`. -/
theorem elemBound_voidSegment (q : ℕ) {N u v : ℕ} (b : OrdPartition N) (hv : v ≤ N)
    {k : ℕ} (hk : k ≤ v - u) :
    elemBound q (voidSegment b u v hv) k = elemBound q b (u + k) - elemBound q b u := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [elemBound_of_pos_le q _ hk0 hk, voidSegment_apply]
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · simp [elemBound_of_pos_le q b hk0 (by omega)]
    · have hcond : 0 < u ∧ u ≤ N := ⟨hu0, by omega⟩
      simp only [hcond, and_self, ↓reduceDIte]
      rw [elemBound_of_pos_le q b (by omega) (by omega),
        elemBound_of_pos_le q b hu0 (by omega)]
      have hle : b ⟨u - 1, by omega⟩ ≤ b ⟨u + (k - 1), by omega⟩ :=
        b.monotone (Fin.mk_le_mk.mpr (by omega))
      have hidx : (⟨u + k - 1, by omega⟩ : Fin N) = ⟨u + (k - 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, mul_add]; omega

/-- Irreducible segment length `D_{b^{(j)}, N_j}` of the unique segment of `seg : Segmentation N`
covering monomer `x` (`0` if `x ≥ N`). -/
@[expose] def monomerActiveLen (q : ℕ) {N : ℕ} (b : OrdPartition N) (seg : Segmentation N)
    (x : ℕ) : ℕ :=
  if hx : x < N then
    let sp := (seg.locateMonomer hx).1
    elemBound q b (sp.M₁ + sp.M₂) - elemBound q b (sp.M₁ + 1)
  else 0

/-- Definitional unfolding of `monomerActiveLen`. -/
theorem monomerActiveLen_def (q : ℕ) {N : ℕ} (b : OrdPartition N) (seg : Segmentation N)
    (x : ℕ) :
    monomerActiveLen q b seg x =
      if hx : x < N then
        let sp := (seg.locateMonomer hx).1
        elemBound q b (sp.M₁ + sp.M₂) - elemBound q b (sp.M₁ + 1)
      else 0 := rfl

/-- For `x < N` and any `sp : MonomerSplit N x`, `monomerActiveLen` on `sp.toSeg` equals
`irredSegLen` of the active block `[sp.M₁, sp.M₁ + sp.M₂)`. -/
theorem monomerActiveLen_toSeg (q : ℕ) {N x : ℕ} (hx : x < N) (b : OrdPartition N)
    (sp : MonomerSplit N x) :
    monomerActiveLen q b sp.toSeg x =
      irredSegLen q (voidSegment b sp.M₁ (sp.M₁ + sp.M₂) (by have := sp.sum_eq; omega)) := by
  have heq : (sp.toSeg.locateMonomer hx).1 = sp :=
    MonomerSplit.toSeg_injective (sp.toSeg.locateMonomer hx).2
  simp only [monomerActiveLen, hx, ↓reduceDIte, heq]
  exact (irredSegLen_voidSegment q b (u := sp.M₁) (v := sp.M₁ + sp.M₂)
    (by have := sp.M₂_pos; omega) (by have := sp.sum_eq; omega)).symm

/-- Truncated segmentation predicate `seg ∈ 𝓜_{b,N}(I, l)` (`FQHS_as_MPS_Arxiv.tex`, line 1637):
every segment of `seg` intersecting `I` has irreducible decay length strictly less than `l`. -/
@[expose] def isTruncSeg (q : ℕ) {N : ℕ} (b : OrdPartition N) (I : Finset ℕ) (l : ℕ)
    (seg : Segmentation N) : Prop :=
  ∀ x ∈ I, monomerActiveLen q b seg x < l

/-- Definitional unfolding of `isTruncSeg`. -/
theorem isTruncSeg_def (q : ℕ) {N : ℕ} (b : OrdPartition N) (I : Finset ℕ) (l : ℕ)
    (seg : Segmentation N) :
    isTruncSeg q b I l seg ↔ ∀ x ∈ I, monomerActiveLen q b seg x < l := Iff.rfl

/-- Decidability of `isTruncSeg`. -/
instance instDecidableIsTruncSeg (q : ℕ) {N : ℕ} (b : OrdPartition N) (I : Finset ℕ) (l : ℕ)
    (seg : Segmentation N) : Decidable (isTruncSeg q b I l seg) := by
  unfold isTruncSeg; infer_instance

/-- Restriction of a monomer index set `I` to `[u, v)`, shifted to `0`-indexed
`{0, ..., v - u - 1}`. -/
@[expose] def subMonomerSet (I : Finset ℕ) (u v : ℕ) : Finset ℕ :=
  (I.filter fun x ↦ u ≤ x ∧ x < v).image (· - u)

@[simp] theorem mem_subMonomerSet_iff {I : Finset ℕ} {u v y : ℕ} :
    y ∈ subMonomerSet I u v ↔ y < v - u ∧ u + y ∈ I := by
  simp only [subMonomerSet, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxI, hux, hxv⟩, rfl⟩
    exact ⟨by omega, by rwa [Nat.add_sub_of_le hux]⟩
  · rintro ⟨hy, huy⟩
    exact ⟨u + y, ⟨huy, Nat.le_add_right u y, by omega⟩, Nat.add_sub_cancel_left u y⟩

/-- Truncated cylinder wavefunction `Ψ_{b,N}^{(I, l)}` (`eq:truncfact`, line 1643). -/
@[expose] def cylTruncWavefn (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (I : Finset ℕ) (l : ℕ) : CylSectorSpace q γ N :=
  ∑ seg ∈ Finset.univ.filter (isTruncSeg q b I l), cylSegWavefn q γ b seg

theorem cylTruncWavefn_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (I : Finset ℕ) (l : ℕ) :
    cylTruncWavefn q γ b I l =
      ∑ seg ∈ Finset.univ.filter (isTruncSeg q b I l), cylSegWavefn q γ b seg := by rfl

/-- Squared norm of `cylTruncWavefn` (`1 ≤ q`). -/
theorem norm_sq_cylTruncWavefn {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (I : Finset ℕ) (l : ℕ) :
    ‖cylTruncWavefn q γ b I l‖ ^ 2 =
      ∑ seg ∈ Finset.univ.filter (isTruncSeg q b I l), ‖cylSegWavefn q γ b seg‖ ^ 2 := by
  rw [cylTruncWavefn_def]
  exact norm_sq_sum_orthogonal_finset _ _ fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne

/-- Truncation never increases the Hilbert-space norm:
`‖Ψ_{b,N}^{(I, l)}‖ ≤ ‖Ψ_{b,N}‖` (`1 ≤ q`). -/
theorem norm_cylTruncWavefn_le {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (I : Finset ℕ) (l : ℕ) :
    ‖cylTruncWavefn q γ b I l‖ ≤ ‖cylWavefn q γ b‖ := by
  have hsq : ‖cylTruncWavefn q γ b I l‖ ^ 2 ≤ ‖cylWavefn q γ b‖ ^ 2 := by
    rw [norm_sq_cylTruncWavefn hq γ b I l, norm_sq_cylWavefn_eq_sum_segWavefn hq γ b]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (cylTruncWavefn q γ b I l), norm_nonneg (cylWavefn q γ b)]

/-- Exact splitting of `monomerActiveLen` across `Segmentation.append` (`0 ≤ k ≤ N`). -/
theorem monomerActiveLen_append_left (q : ℕ) {N k x : ℕ} (hk : k ≤ N) (hx : x < k)
    (b : OrdPartition N) (s₁ : Segmentation k) (s₂ : Segmentation (N - k)) :
    monomerActiveLen q b ((s₁.append s₂).cast (Nat.add_sub_of_le hk)) x =
      monomerActiveLen q (voidSegment b 0 k hk) s₁ x := by
  have hxN : x < N := hx.trans_le hk
  have hx0 : x < k - 0 := by omega
  let s₁' : Segmentation (k - 0) := s₁.cast (Nat.sub_zero k).symm
  let sp₁ := (s₁'.locateMonomer hx0).1
  have hsp₁_to : sp₁.toSeg = s₁' := (s₁'.locateMonomer hx0).2
  let sp : MonomerSplit N x :=
    { M₁ := sp₁.M₁
      M₂ := sp₁.M₂
      M₃ := sp₁.M₃ + (N - k)
      sum_eq := by have := sp₁.sum_eq; omega
      M₂_pos := sp₁.M₂_pos
      le_idx := sp₁.le_idx
      idx_lt := sp₁.idx_lt
      leftSeg := sp₁.leftSeg
      rightSeg := sp₁.rightSeg.append s₂ }
  have hsp_to : sp.toSeg = (s₁.append s₂).cast (Nat.add_sub_of_le hk) := by
    have hp := congrArg Segmentation.parts hsp₁_to
    simp only [MonomerSplit.parts_toSeg, s₁', Segmentation.parts_cast] at hp
    refine Segmentation.ext ?_
    simp only [MonomerSplit.parts_toSeg, Segmentation.parts_cast, Segmentation.parts_append, sp]
    rw [← List.append_assoc, hp]
  have h1 : monomerActiveLen q (voidSegment b 0 k hk) s₁ x =
      monomerActiveLen q (voidSegment b 0 k hk) s₁' x := by
    have hs_eq : s₁' = s₁ := by ext; rfl
    rw [hs_eq]
  rw [← hsp_to, monomerActiveLen_toSeg q hxN b sp, h1, ← hsp₁_to,
    monomerActiveLen_toSeg q hx0 (voidSegment b 0 k hk) sp₁,
    irredSegLen_voidSegment q b (by have := sp.M₂_pos; omega) (by have := sp.sum_eq; omega),
    irredSegLen_voidSegment q _ (by have := sp₁.M₂_pos; omega) (by have := sp₁.sum_eq; omega),
    elemBound_voidSegment q b hk (by have := sp₁.sum_eq; omega),
    elemBound_voidSegment q b hk (by have := sp₁.sum_eq; have := sp₁.M₂_pos; omega)]
  simp [sp]

/-- Right-side splitting of `monomerActiveLen` across `Segmentation.append` (`0 ≤ k ≤ x < N`). -/
theorem monomerActiveLen_append_right (q : ℕ) {N k x : ℕ} (hk : k ≤ x) (hx : x < N)
    (b : OrdPartition N) (s₁ : Segmentation k) (s₂ : Segmentation (N - k)) :
    monomerActiveLen q b ((s₁.append s₂).cast (Nat.add_sub_of_le (hk.trans hx.le))) x =
      monomerActiveLen q (voidSegment b k N le_rfl) s₂ (x - k) := by
  have hkN : k ≤ N := hk.trans hx.le
  have hxk : x - k < N - k := by omega
  let sp₂ := (s₂.locateMonomer hxk).1
  have hsp₂_to : sp₂.toSeg = s₂ := (s₂.locateMonomer hxk).2
  let sp : MonomerSplit N x :=
    { M₁ := k + sp₂.M₁
      M₂ := sp₂.M₂
      M₃ := sp₂.M₃
      sum_eq := by have := sp₂.sum_eq; omega
      M₂_pos := sp₂.M₂_pos
      le_idx := by have := sp₂.le_idx; omega
      idx_lt := by have := sp₂.idx_lt; omega
      leftSeg := s₁.append sp₂.leftSeg
      rightSeg := sp₂.rightSeg }
  have hsp_to : sp.toSeg = (s₁.append s₂).cast (Nat.add_sub_of_le hkN) := by
    ext
    have hp := congrArg Segmentation.parts hsp₂_to
    simp only [MonomerSplit.parts_toSeg] at hp
    simp [sp, ← hp, List.append_assoc]
  rw [← hsp_to, monomerActiveLen_toSeg q hx b sp, ← hsp₂_to,
    monomerActiveLen_toSeg q hxk (voidSegment b k N le_rfl) sp₂,
    irredSegLen_voidSegment q b (by have := sp.M₂_pos; omega) (by have := sp.sum_eq; omega),
    irredSegLen_voidSegment q _ (by have := sp₂.M₂_pos; omega) (by have := sp₂.sum_eq; omega),
    elemBound_voidSegment q b le_rfl (by have := sp₂.sum_eq; omega),
    elemBound_voidSegment q b le_rfl (by have := sp₂.sum_eq; have := sp₂.M₂_pos; omega)]
  have hle1 : elemBound q b k ≤ elemBound q b (k + (sp₂.M₁ + 1)) :=
    elemBound_mono q b (Nat.le_add_right _ _)
  have hle2 : elemBound q b (k + (sp₂.M₁ + 1)) ≤ elemBound q b (k + (sp₂.M₁ + sp₂.M₂)) :=
    elemBound_mono q b (by have := sp₂.M₂_pos; omega)
  dsimp only [sp]; simp only [Nat.add_assoc]; omega

/-- Exact factorization of `isTruncSeg` across a renewal boundary `k ≤ N` (`0 < l`). -/
theorem isTruncSeg_append_iff (q : ℕ) {N k l : ℕ} (hl : 0 < l) (hk : k ≤ N)
    (b : OrdPartition N) (I : Finset ℕ) (s₁ : Segmentation k) (s₂ : Segmentation (N - k)) :
    isTruncSeg q b I l ((s₁.append s₂).cast (Nat.add_sub_of_le hk)) ↔
      isTruncSeg q (voidSegment b 0 k hk) (subMonomerSet I 0 k) l s₁ ∧
        isTruncSeg q (voidSegment b k N le_rfl) (subMonomerSet I k N) l s₂ := by
  constructor
  · intro h
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨hyk, hyI⟩ := mem_subMonomerSet_iff.mp hy
      rw [zero_add] at hyI
      rw [← monomerActiveLen_append_left q hk (by omega) b s₁ s₂]
      exact h y hyI
    · obtain ⟨hyk, hyI⟩ := mem_subMonomerSet_iff.mp hy
      have heq : k + y - k = y := Nat.add_sub_cancel_left k y
      rw [← heq, ← monomerActiveLen_append_right q (Nat.le_add_right k y) (by omega) b s₁ s₂]
      exact h (k + y) hyI
  · rintro ⟨h₁, h₂⟩ x hxI
    by_cases hxN : x < N
    · by_cases hxk : x < k
      · rw [monomerActiveLen_append_left q hk hxk b s₁ s₂]
        exact h₁ x (mem_subMonomerSet_iff.mpr ⟨by omega, by simpa using hxI⟩)
      · have hge := not_lt.mp hxk
        rw [monomerActiveLen_append_right q hge hxN b s₁ s₂]
        exact h₂ (x - k) (mem_subMonomerSet_iff.mpr ⟨by omega, by rwa [Nat.add_sub_of_le hge]⟩)
    · simp [monomerActiveLen, hxN, hl]

/-- Long elementary block lemma: if `1 ≤ k < N`, `k ∈ I`, and `l ≤ P_{k+1} - P_k`, then EVERY
truncated segmentation `seg ∈ 𝓜_{b,N}(I, l)` has a renewal boundary at `k`
(`seg.hasBoundaryAt k`). -/
theorem hasBoundaryAt_of_isTruncSeg_long_elem {q N k l : ℕ} (_hk1 : 1 ≤ k) (hkN : k < N)
    (b : OrdPartition N) {I : Finset ℕ} (hkI : k ∈ I)
    (hlong : l ≤ elemBound q b (k + 1) - elemBound q b k)
    {seg : Segmentation N} (hseg : isTruncSeg q b I l seg) :
    seg.hasBoundaryAt k := by
  let sp := (seg.locateMonomer hkN).1
  have hsp_to : sp.toSeg = seg := (seg.locateMonomer hkN).2
  rw [← hsp_to, sp.hasBoundaryAt_toSeg_iff hkN]
  by_contra hne
  have hlt : sp.M₁ < k := lt_of_le_of_ne sp.le_idx hne
  have hact := hseg k hkI
  rw [← hsp_to, monomerActiveLen_toSeg q hkN b sp,
    irredSegLen_voidSegment q b (by have := sp.M₂_pos; omega) (by have := sp.sum_eq; omega)] at hact
  have h1 : elemBound q b (sp.M₁ + 1) ≤ elemBound q b k := elemBound_mono q b (by omega)
  have h2 : elemBound q b (k + 1) ≤ elemBound q b (sp.M₁ + sp.M₂) :=
    elemBound_mono q b (by have := sp.idx_lt; omega)
  omega

end ElementaryBlocksAndTruncation

/-! ### 2. Lemma 4.1 (`lm:truncated Laughlin`): Approximation by Truncated Wavefunctions -/

section TruncatedApproximation

private lemma sum_Ico_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (l N : ℕ) :
    ∑ k ∈ Finset.Ico l (N + 1), ((k : ℝ) + 1) * r ^ k ≤
      2 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
  by_cases hlN : l ≤ N
  · have hbij : ∑ k ∈ Finset.Ico l (N + 1), ((k : ℝ) + 1) * r ^ k =
        r ^ l * ∑ j ∈ Finset.range (N - l + 1), ((l : ℝ) + 1 + (j : ℝ)) * r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - l)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
        (fun k₁ h₁ k₂ h₂ h ↦ by
          have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
        (fun j hj ↦ ⟨l + j, Finset.mem_Ico.mpr
          ⟨Nat.le_add_right l j, by have := Finset.mem_range.mp hj; omega⟩,
          Nat.add_sub_cancel_left l j⟩)
        fun k hk ↦ by
          have hlk := (Finset.mem_Ico.mp hk).1
          conv_lhs => rw [← Nat.add_sub_of_le hlk, pow_add]
          push_cast [Nat.cast_sub hlk]; ring
    rw [hbij]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hgeom : ∑ j ∈ Finset.range (N - l + 1), r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr1.ne, div_eq_mul_inv, div_eq_mul_inv]
      have hnn : 0 ≤ r ^ (N - l + 1) := pow_nonneg hr0 _
      have hneg : (r - 1)⁻¹ = -(1 - r)⁻¹ := by rw [← neg_sub, inv_neg]
      rw [hneg]; nlinarith [inv_pos.mpr h1r]
    have hlin : ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
      have hid : ∀ m : ℕ, (1 - r) ^ 2 * ∑ j ∈ Finset.range (m + 1), (j : ℝ) * r ^ j =
          r - r ^ (m + 1) * (1 + (m : ℝ) * (1 - r)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
      rw [le_div_iff₀' (sq_pos_of_pos h1r), hid (N - l)]
      have hnn : 0 ≤ r ^ (N - l + 1) * (1 + ((N - l : ℕ) : ℝ) * (1 - r)) :=
        mul_nonneg (pow_nonneg hr0 _) (add_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg _) h1r.le))
      linarith
    have hsplit : ∑ j ∈ Finset.range (N - l + 1), ((l : ℝ) + 1 + (j : ℝ)) * r ^ j =
        ((l : ℝ) + 1) * (∑ j ∈ Finset.range (N - l + 1), r ^ j) +
          ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hl_le : (l : ℝ) + 1 ≤ (l : ℝ) ^ 2 + 1 + 1 := by nlinarith
    have h1r_le : 1 / (1 - r) ≤ 1 / (1 - r) ^ 2 := by
      rw [div_le_div_iff₀ h1r (sq_pos_of_pos h1r)]; nlinarith [hr0]
    have hcomb : ((l : ℝ) + 1) * (∑ j ∈ Finset.range (N - l + 1), r ^ j) +
          ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j ≤
        2 / (1 - r) ^ 2 * ((l : ℝ) ^ 2 + 1) := by
      have ha : ((l : ℝ) + 1) * (∑ j ∈ Finset.range (N - l + 1), r ^ j) ≤
          ((l : ℝ) + 1) * (1 / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left (hgeom.trans h1r_le) (by positivity)
      have hl_sq : (l : ℝ) + 1 + 1 ≤ 2 * ((l : ℝ) ^ 2 + 1) := by
        rcases eq_or_ne l 0 with rfl | hl0
        · norm_num
        · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero hl0
          nlinarith
      let c := 1 / (1 - r) ^ 2
      have hc_pos : 0 < c := div_pos zero_lt_one (sq_pos_of_pos h1r)
      have hsum_c : ((l : ℝ) + 1) * (∑ j ∈ Finset.range (N - l + 1), r ^ j) +
            ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j ≤
          ((l : ℝ) + 1 + 1) * c := by
        dsimp only [c]; linarith
      exact hsum_c.trans ((mul_le_mul_of_nonneg_right hl_sq hc_pos.le).trans_eq
        (by dsimp [c]; ring))
    calc r ^ l * (((l : ℝ) + 1) * ∑ j ∈ Finset.range (N - l + 1), r ^ j +
            ∑ j ∈ Finset.range (N - l + 1), (j : ℝ) * r ^ j)
        ≤ r ^ l * (2 / (1 - r) ^ 2 * ((l : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hcomb (pow_nonneg hr0 l)
      _ = 2 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Single-monomer truncation error bound (`FQHS_as_MPS_Arxiv.tex`, lines 1658--1675):
`‖Ψ_{b,N} - Ψ_{b,N}^{({x}, l)}‖² ≤ (3 / (1 - e^{-C_q(γ)})²) (l² + 1) e^{-C_q(γ) l} ‖Ψ_{b,N}‖²`. -/
theorem norm_sq_cylWavefn_sub_trunc_singleton_le {q N l : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) (x : ℕ) :
    ‖cylWavefn q γ b - cylTruncWavefn q γ b {x} l‖ ^ 2 ≤
      3 / (1 - Real.exp (-cylDecayRate q γ)) ^ 2 * ((l : ℝ) ^ 2 + 1) *
        Real.exp (-cylDecayRate q γ * (l : ℝ)) * ‖cylWavefn q γ b‖ ^ 2 := by
  classical
  let r := Real.exp (-cylDecayRate q γ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  have hrl : r ^ l = Real.exp (-cylDecayRate q γ * (l : ℝ)) := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsub_eq : cylWavefn q γ b - cylTruncWavefn q γ b {x} l =
      ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
        cylSegWavefn q γ b seg := by
    rw [cylTruncWavefn_def, cylWavefn_eq_sum_segWavefn hq γ b,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (isTruncSeg q b {x} l),
      add_sub_cancel_left]
  rw [hsub_eq, norm_sq_sum_orthogonal_finset _ _
    (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)]
  by_cases hx : x < N
  · let _ : Fintype (MonomerSplit N x) :=
      Fintype.ofEquiv (Segmentation N) (monomerSplitEquiv hx).symm
    let badSplit (sp : MonomerSplit N x) : Prop :=
      l ≤ irredSegLen q (voidSegment b sp.M₁ (sp.M₁ + sp.M₂) (by have := sp.sum_eq; omega))
    let _ : DecidablePred badSplit := fun _ ↦ inferInstanceAs (Decidable (_ ≤ _))
    have hbij : ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
          ‖cylSegWavefn q γ b seg‖ ^ 2 =
        ∑ sp ∈ Finset.univ.filter badSplit, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun sp _ ↦ sp.toSeg)
        (fun sp hsp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [isTruncSeg, Finset.mem_singleton, forall_eq, not_lt,
            monomerActiveLen_toSeg q hx b sp]
          exact (Finset.mem_filter.mp hsp).2⟩)
        (fun _ _ _ _ h ↦ MonomerSplit.toSeg_injective h)
        (fun seg hseg ↦ by
          let sp := (seg.locateMonomer hx).1
          have hto : sp.toSeg = seg := (seg.locateMonomer hx).2
          have hn := (Finset.mem_filter.mp hseg).2
          simp only [isTruncSeg, Finset.mem_singleton, forall_eq, not_lt, ← hto,
            monomerActiveLen_toSeg q hx b sp] at hn
          exact ⟨sp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, hto⟩)
        fun _ _ ↦ rfl
    rw [hbij]
    let dom := (Finset.range (N + 1)).sigma fun k ↦ Finset.Ico (x - k) (min (x + 1) N)
    let fiber (p : Σ _ : ℕ, ℕ) : Finset (MonomerSplit N x) :=
      Finset.univ.filter fun sp ↦ badSplit sp ∧ sp.M₂ - 1 = p.1 ∧ sp.M₁ = p.2
    have hpart : ∑ sp ∈ Finset.univ.filter badSplit, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
        ∑ p ∈ dom, ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext sp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Sigma.exists, dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, fiber]
        exact ⟨fun hb ↦ ⟨sp.M₂ - 1, sp.M₁,
          ⟨by have := sp.sum_eq; have := sp.M₂_pos; omega,
           by have := sp.idx_lt; omega,
           lt_min (Nat.lt_succ_of_le sp.le_idx) (by have := sp.le_idx; omega)⟩, hb, rfl, rfl⟩,
          fun ⟨_, _, _, hb, _, _⟩ ↦ hb⟩
      · intro p₁ _ p₂ _ hne s hs₁ hs₂ y hy
        obtain ⟨_, _, h1a, h1b⟩ := Finset.mem_filter.mp (hs₁ hy)
        obtain ⟨_, _, h2a, h2b⟩ := Finset.mem_filter.mp (hs₂ hy)
        exact False.elim (hne (Sigma.ext (h1a.symm.trans h2a) (heq_of_eq (h1b.symm.trans h2b))))
    let wt (k : ℕ) : ℝ := if k < l then r ^ l else r ^ k
    have hslice : ∀ p ∈ dom,
        ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 ≤ wt p.1 * ‖cylWavefn q γ b‖ ^ 2 := by
      intro p hp
      by_cases hne_f : (fiber p).Nonempty
      · obtain ⟨sp₀, hsp₀⟩ := hne_f
        obtain ⟨_, hb₀, hk₀, hm₁₀⟩ := Finset.mem_filter.mp hsp₀
        set k := p.1; set m₁ := p.2; set m₂ := k + 1
        have hm₁_le : m₁ ≤ x := hm₁₀ ▸ sp₀.le_idx
        have hm₂_0 : sp₀.M₂ = m₂ := by have := sp₀.M₂_pos; omega
        have hx_lt : x < m₁ + m₂ := by have := sp₀.idx_lt; omega
        have hsum_le : m₁ + m₂ ≤ N := by have := sp₀.sum_eq; omega
        set m₃ := N - (m₁ + m₂)
        have hmsum : m₁ + m₂ + m₃ = N := by omega
        let c₁ : OrdPartition m₁ := (voidSegment b 0 m₁ (by omega)).cast (Nat.sub_zero m₁)
        let c₂ : OrdPartition m₂ :=
          (voidSegment b m₁ (m₁ + m₂) hsum_le).cast (Nat.add_sub_cancel_left m₁ m₂)
        let c₃ : OrdPartition m₃ := (voidSegment b (m₁ + m₂) N le_rfl).cast (by omega)
        have hb_m : l ≤ irredSegLen q (voidSegment b m₁ (m₁ + m₂) hsum_le) := by
          dsimp only [badSplit] at hb₀
          rw [irredSegLen_voidSegment q b (by have := sp₀.M₂_pos; omega)
              (by have := sp₀.sum_eq; omega)] at hb₀
          rw [irredSegLen_voidSegment q b (by omega) hsum_le, ← hm₁₀, ← hm₂_0]
          exact hb₀
        have hd_ge_l : l ≤ irredSegLen q c₂ := by
          have h1 : irredSegLen q c₂ = irredSegLen q (voidSegment b m₁ (m₁ + m₂) hsum_le) := by
            rw [irredSegLen_def, irredSegLen_def, c₂.lastVal_of_pos (by omega),
              c₂.headVal_of_pos (by omega),
              (voidSegment b m₁ (m₁ + m₂) hsum_le).lastVal_of_pos (by omega),
              (voidSegment b m₁ (m₁ + m₂) hsum_le).headVal_of_pos (by omega)]
            simp [c₂]
          rw [h1]; exact hb_m
        have hslice_eq : ∑ sp ∈ fiber p, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
            ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2 := by
          rw [norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₁,
            norm_sq_cylWavefn_eq_sum_segWavefn hq γ c₃, Finset.sum_mul, Finset.sum_mul]
          simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; symm
          refine Finset.sum_bij
            (fun lr _ ↦
              { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                le_idx := hm₁_le, idx_lt := hx_lt, leftSeg := lr.1, rightSeg := lr.2 })
            (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨hb_m, by simp [m₂, k], rfl⟩⟩)
            (fun lr₁ _ lr₂ _ h ↦ by
              cases lr₁; cases lr₂
              simp only [MonomerSplit.mk.injEq, heq_eq_eq, true_and] at h
              exact Prod.ext h.1 h.2)
            (fun sp hsp ↦ by
              obtain ⟨_, _, hk_eq, hm₁_eq⟩ := Finset.mem_filter.mp hsp
              have hm₂_eq : sp.M₂ = m₂ := by have := sp.M₂_pos; omega
              have hm₃_eq : sp.M₃ = m₃ := by have := sp.sum_eq; omega
              cases sp; dsimp only at hm₁_eq hm₂_eq hm₃_eq
              subst hm₁_eq; subst hm₂_eq; subst hm₃_eq
              exact ⟨⟨_, _⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
            fun lr _ ↦ by
              have hm := norm_sq_cylSegWavefn_monomerSplit hq hx γ b
                { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                  le_idx := hm₁_le, idx_lt := hx_lt, leftSeg := lr.1, rightSeg := lr.2 }
              dsimp only at hm; exact hm.symm
        rw [hslice_eq]
        have hirr : ‖cylIrredWavefn q γ c₂‖ ^ 2 ≤ wt k := by
          dsimp [wt]; split_ifs with hkl
          · refine (norm_sq_cylIrredWavefn_le_of_pos hq (by omega) hγ c₂).trans ?_
            rw [hrl]; refine Real.exp_le_exp.mpr ?_
            have hd_le : (l : ℝ) ≤ (irredSegLen q c₂ : ℝ) := Nat.cast_le.mpr hd_ge_l
            nlinarith
          · refine (norm_sq_cylIrredWavefn_le_q_pred hq (by omega) hγ c₂).trans ?_
            dsimp [r]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            have hk_le : (k : ℝ) ≤ ((q * (m₂ - 1) : ℕ) : ℝ) := by
              simp only [m₂, Nat.add_sub_cancel]
              exact_mod_cast Nat.le_mul_of_pos_left k hq
            nlinarith
        have hout := norm_sq_cylWavefn_three_voidSegment_le hq hmsum γ b
        dsimp only at hout
        calc ‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2
            = ‖cylIrredWavefn q γ c₂‖ ^ 2 * (‖cylWavefn q γ c₁‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2) :=
              by ring
          _ ≤ wt k * ‖cylWavefn q γ b‖ ^ 2 :=
              mul_le_mul hirr hout (by positivity) (by dsimp [wt]; split_ifs <;> positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.sum_empty]
        exact mul_nonneg (by dsimp [wt]; split_ifs <;> positivity) (sq_nonneg _)
    have hsum_dom : ∑ p ∈ dom, wt p.1 * ‖cylWavefn q γ b‖ ^ 2 ≤
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * wt k) * ‖cylWavefn q γ b‖ ^ 2 := by
      rw [Finset.sum_sigma, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hcard : ((Finset.Ico (x - k) (min (x + 1) N)).card : ℝ) ≤ (k : ℝ) + 1 := by
        rw [Nat.card_Ico]; exact_mod_cast (show min (x + 1) N - (x - k) ≤ k + 1 by omega)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard (by dsimp [wt]; split_ifs <;> positivity)) (sq_nonneg _)
    -- Note at k = 0, `m₂ = 1`, `irredSegLen = 0 < 1 ≤ l`, so `fiber ⟨0, _⟩ = ∅`!
    -- Even without excluding k = 0: `∑_{k < l} (k + 1) r^l = l(l+1)/2 r^l ≤ (l^2 + 1) r^l`!
    have hwt_sum : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * wt k ≤
        3 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (· < l)]
      have hlow : ∑ k ∈ (Finset.range (N + 1)).filter (· < l), ((k : ℝ) + 1) * wt k ≤
          1 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
        have hsub : (Finset.range (N + 1)).filter (· < l) ⊆ Finset.range l := fun k hk ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        have h1 : ∑ k ∈ (Finset.range (N + 1)).filter (· < l), ((k : ℝ) + 1) * wt k ≤
            ∑ k ∈ Finset.range l, (l : ℝ) * r ^ l := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg (by positivity) (by dsimp [wt]; split_ifs <;> positivity)).trans ?_
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkl := Finset.mem_range.mp hk
          simp only [wt, hkl, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ l))
            (pow_nonneg hr_pos.le l)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at h1
        have h1r : (1 : ℝ) ≤ 1 / (1 - r) ^ 2 := by
          rw [one_le_div (sq_pos_of_pos (sub_pos.mpr hr_lt))]
          nlinarith [sub_pos.mpr hr_lt]
        calc ∑ k ∈ (Finset.range (N + 1)).filter (· < l), ((k : ℝ) + 1) * wt k
            ≤ (l : ℝ) * (l : ℝ) * r ^ l := h1
          _ ≤ 1 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
              rw [one_mul]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le l); linarith
          _ ≤ 1 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) :=
              mul_le_mul_of_nonneg_right h1r (by positivity)
      have hhigh : ∑ k ∈ (Finset.range (N + 1)).filter (¬ · < l), ((k : ℝ) + 1) * wt k ≤
          2 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l) := by
        have heq_set : (Finset.range (N + 1)).filter (¬ · < l) = Finset.Ico l (N + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [heq_set]
        have heq_sum : ∑ k ∈ Finset.Ico l (N + 1), ((k : ℝ) + 1) * wt k =
            ∑ k ∈ Finset.Ico l (N + 1), ((k : ℝ) + 1) * r ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [wt, not_lt.mpr (Finset.mem_Ico.mp hk).1]
        rw [heq_sum]
        exact sum_Ico_succ_mul_pow_le hr_pos.le hr_lt l N
      exact (add_le_add hlow hhigh).trans_eq (by ring)
    calc ∑ sp ∈ Finset.univ.filter badSplit, ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2
        ≤ ∑ p ∈ dom, wt p.1 * ‖cylWavefn q γ b‖ ^ 2 := hpart ▸ Finset.sum_le_sum hslice
      _ ≤ (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * wt k) * ‖cylWavefn q γ b‖ ^ 2 := hsum_dom
      _ ≤ (3 / (1 - r) ^ 2 * (((l : ℝ) ^ 2 + 1) * r ^ l)) * ‖cylWavefn q γ b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hwt_sum (sq_nonneg _)
      _ = 3 / (1 - Real.exp (-cylDecayRate q γ)) ^ 2 * ((l : ℝ) ^ 2 + 1) *
            Real.exp (-cylDecayRate q γ * (l : ℝ)) * ‖cylWavefn q γ b‖ ^ 2 := by
          rw [hrl]; ring
  · have hall : Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro seg _; simp [isTruncSeg, monomerActiveLen, hx, show 0 < l by omega]
    rw [hall, Finset.sum_empty]; positivity

/-- Lemma 4.1 (`lm:truncated Laughlin`, `FQHS_as_MPS_Arxiv.tex`, line 1653): for `1 ≤ q`,
`0 < C_q(γ)`, any root `(N, b)`, monomer set `I`, and `1 ≤ l`:
`‖Ψ_{b,N} - Ψ_{b,N}^{(I, l)}‖ ≤
  (√3 / (1 - e^{-C_q(γ)})) √|I| √(l² + 1) e^{-C_q(γ) l / 2} ‖Ψ_{b,N}‖`. -/
theorem norm_cylWavefn_sub_trunc_le {q N l : ℕ} (hq : 1 ≤ q) (hl : 1 ≤ l)
    {γ : ℝ} [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) (I : Finset ℕ) :
    ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ≤
      Real.sqrt 3 / (1 - Real.exp (-cylDecayRate q γ)) *
        Real.sqrt (I.card : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 1) *
        Real.exp (-cylDecayRate q γ * (l : ℝ) / 2) * ‖cylWavefn q γ b‖ := by
  classical
  have h1r : 0 < 1 - Real.exp (-cylDecayRate q γ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hsub_eq : cylWavefn q γ b - cylTruncWavefn q γ b I l =
      ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b I l seg),
        cylSegWavefn q γ b seg := by
    rw [cylTruncWavefn_def, cylWavefn_eq_sum_segWavefn hq γ b,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (isTruncSeg q b I l),
      add_sub_cancel_left]
  have hunion : ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ^ 2 ≤
      ∑ x ∈ I, ‖cylWavefn q γ b - cylTruncWavefn q γ b {x} l‖ ^ 2 := by
    rw [hsub_eq, norm_sq_sum_orthogonal_finset _ _
      (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)]
    have hpoint : ∀ x ∈ I, ‖cylWavefn q γ b - cylTruncWavefn q γ b {x} l‖ ^ 2 =
        ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
          ‖cylSegWavefn q γ b seg‖ ^ 2 := fun x _ ↦ by
      have heq : cylWavefn q γ b - cylTruncWavefn q γ b {x} l =
          ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
            cylSegWavefn q γ b seg := by
        rw [cylTruncWavefn_def, cylWavefn_eq_sum_segWavefn hq γ b,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (isTruncSeg q b {x} l),
          add_sub_cancel_left]
      rw [heq, norm_sq_sum_orthogonal_finset _ _
        (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne)]
    rw [Finset.sum_congr rfl hpoint]
    calc ∑ seg ∈ Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b I l seg),
            ‖cylSegWavefn q γ b seg‖ ^ 2
        ≤ ∑ seg ∈ I.biUnion (fun x ↦
            Finset.univ.filter (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg)),
            ‖cylSegWavefn q γ b seg‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun seg hseg ↦ by
            have hn := (Finset.mem_filter.mp hseg).2
            simp only [isTruncSeg, not_forall] at hn
            obtain ⟨x, hxI, hxl⟩ := hn
            exact Finset.mem_biUnion.mpr ⟨x, hxI, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [isTruncSeg, hxl]⟩⟩) (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ∑ x ∈ I, ∑ seg ∈ Finset.univ.filter
            (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg),
            ‖cylSegWavefn q γ b seg‖ ^ 2 := by
          let S (x : ℕ) := Finset.univ.filter
            (fun seg : Segmentation N ↦ ¬ isTruncSeg q b {x} l seg)
          change ∑ seg ∈ I.biUnion S, ‖cylSegWavefn q γ b seg‖ ^ 2 ≤
            ∑ x ∈ I, ∑ seg ∈ S x, ‖cylSegWavefn q γ b seg‖ ^ 2
          clear hsub_eq hpoint
          induction I using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha,
              show S a ∪ s.biUnion S = S a ∪ (s.biUnion S \ S a) from
                Finset.union_sdiff_self_eq_union.symm,
              Finset.sum_union disjoint_sdiff_self_right]
            exact add_le_add le_rfl ((Finset.sum_le_sum_of_subset_of_nonneg
              Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _).trans ih)
  let B := Real.sqrt 3 / (1 - Real.exp (-cylDecayRate q γ)) *
    Real.sqrt (I.card : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 1) *
    Real.exp (-cylDecayRate q γ * (l : ℝ) / 2) * ‖cylWavefn q γ b‖
  have hB_nn : 0 ≤ B := by positivity
  have hsq : ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ^ 2 ≤ B ^ 2 := by
    calc ‖cylWavefn q γ b - cylTruncWavefn q γ b I l‖ ^ 2
        ≤ ∑ x ∈ I, ‖cylWavefn q γ b - cylTruncWavefn q γ b {x} l‖ ^ 2 := hunion
      _ ≤ ∑ _x ∈ I, 3 / (1 - Real.exp (-cylDecayRate q γ)) ^ 2 * ((l : ℝ) ^ 2 + 1) *
            Real.exp (-cylDecayRate q γ * (l : ℝ)) * ‖cylWavefn q γ b‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ norm_sq_cylWavefn_sub_trunc_singleton_le hq hl hγ b x
      _ = B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          dsimp only [B]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
          have hexp : Real.exp ((2 : ℕ) * (-cylDecayRate q γ * (l : ℝ) / 2)) =
              Real.exp (-cylDecayRate q γ * (l : ℝ)) := by congr 1; push_cast; ring
          rw [hexp]; ring
  nlinarith [norm_nonneg (cylWavefn q γ b - cylTruncWavefn q γ b I l)]

end TruncatedApproximation


end Papers.arxiv_2601_12165

end
