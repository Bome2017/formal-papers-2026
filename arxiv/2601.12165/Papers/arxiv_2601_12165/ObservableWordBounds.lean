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

public import Papers.arxiv_2601_12165.ClusteringTruncation
public import Papers.arxiv_2601_12165.LocalObservables

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bosonic Observable Norm Bounds, Tailored Truncation, and Long-Block Erratum

Formalization of Lemma 4.2 (`lm:norms observables`, `FQHS_as_MPS_Arxiv.tex`, lines 1683--1723),
Corollary 4.3 (`cor:difference norm truncation`, lines 1732--1754), active-orbital decomposition of
`cylOdot`, and the explicit counterexample to the literal two-sided three-factor formula
`eq:longblockfactor` (`L1858`).

## Main declarations

- `cylOdot_active_orbital_split`: active-orbital decomposition of `cylOdot q γ b₁ u v`.
- `norm_sq_pow_numOp_cylWavefn_le_of_two_le`, `wordNormConst`, `norm_word_cylWavefn_le`,
  `norm_word_cylTruncWavefn_le`: Lemma 4.2 (`lm:norms observables`) with explicit universal
  `(q, γ)`-independent constants depending only on word lengths `|X|` and `|Y|`.
- `elemBlockIdx`, `truncIntervalAB`, `cylWavefnABWith`, `cylWavefnAB`,
  `norm_cylWavefn_sub_cylWavefnAB_le`: Corollary 4.3 (`cor:difference norm truncation`).
- `erratum_longblockfactor_two_sided_counterexample`: counterexample to literal two-sided
  `eq:longblockfactor` (`L1858`) at `q = 2, N = 3, b = (0, 100, 100)`.

## Formalization Notes

- **`eq:longblockfactor` & Lemma 4.4(2) (`FQHS_as_MPS_Arxiv.tex`, lines 1786, 1846, 1851, 1858)**:
  Because `D_{b(u+1,v), v-u} = P_v - P_{u+1}` omits the leading elementary block `e_{u+1}`, a long
  elementary block `k` (`P_{k+1} - P_k ≥ l`, `k ≥ 1`) forces a renewal boundary at `k` (before the
  long block), NOT at `k + 1` (after the long block): monomer `k` can merge rightward with `k + 1`
  at zero void penalty. `erratum_longblockfactor_two_sided_counterexample` proves that for
  `q = 2, N = 3, b = (0, 100, 100)`, `d_{AB} = 105, l_{AB} = 35`, partition `λ = (0, 103, 103)`
  appears with nonzero coefficient in `Ψ_{b,3}^{(AB)}` (`canonicalSeg = [1, 2]`), whereas any
  three-factor state `(u₁ ⊙ Ψ̂_{b[1,2)}) ⊙ u₃` assigns zero amplitude to `λ`. The true one-sided
  factorization `Ψ_{b,N}^{(AB)} = Ψ_{b[0,k)}^{(AB)} ⊙ Ψ_{b[k,N)}^{(AB)}` still yields zero
  truncated covariance in Proposition 4.6. See `README.md#formalization-notes`.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open InnerProductSpace
open scoped ComplexConjugate ENNReal

/-! ### 3. Lemma 4.2 (`lm:norms observables`): Bosonic & Fermionic Observable Norm Bounds -/

section BosonicObservableBounds

/-- Pairwise orthogonality of `(cylSectorNumOp q γ N z ^ s) (cylSegWavefn q γ b seg)` across
distinct segmentations `seg₁ ≠ seg₂` (`1 ≤ q`). -/
theorem inner_pow_numOp_cylSegWavefn_of_ne {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (z s : ℕ) {seg₁ seg₂ : Segmentation N} (hne : seg₁ ≠ seg₂) :
    ⟪(cylSectorNumOp q γ N z ^ s) (cylSegWavefn q γ b seg₁),
        (cylSectorNumOp q γ N z ^ s) (cylSegWavefn q γ b seg₂)⟫_ℂ = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact absurd (seg₁.eq_empty.trans seg₂.eq_empty.symm) hne
  · rw [cylSegWavefn_eq_sum_irredDecomp hq hN γ b seg₁,
      cylSegWavefn_eq_sum_irredDecomp hq hN γ b seg₂, map_sum, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun mu₁ hmu₁ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun mu₂ hmu₂ ↦ ?_
    have hne_mu : mu₁.1 ≠ mu₂.1 := by
      intro h0
      have hsub : mu₁ = mu₂ := Subtype.ext h0
      subst hsub
      exact hne ((Finset.mem_filter.mp hmu₁).2.trans (Finset.mem_filter.mp hmu₂).2.symm)
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    by_cases hv₁ : Odd q → StrictMono mu₁.1
    · by_cases hv₂ : Odd q → StrictMono mu₂.1
      · let s₁ : SectorPart q N := ⟨mu₁.1, hv₁⟩
        let s₂ : SectorPart q N := ⟨mu₂.1, hv₂⟩
        have hs_ne : s₁ ≠ s₂ := fun h0 : s₁ = s₂ ↦
          hne_mu (congrArg (fun x : SectorPart q N ↦ x.1) h0)
        rw [show cylSectorFromOrd q γ mu₁.1 = cylSectorOrbital q γ N s₁ from
            cylSectorFromOrd_of_sectorPart q γ s₁,
          show cylSectorFromOrd q γ mu₂.1 = cylSectorOrbital q γ N s₂ from
            cylSectorFromOrd_of_sectorPart q γ s₂,
          pow_cylSectorNumOp_orbital, pow_cylSectorNumOp_orbital,
          inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N) s₁ s₂,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hs_ne), mul_zero, mul_zero, mul_zero, mul_zero]
      · push Not at hv₂
        rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ hv₂.1 hv₂.2, map_zero, inner_zero_right,
          mul_zero, mul_zero]
    · push Not at hv₁
      rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ hv₁.1 hv₁.2, map_zero, inner_zero_left,
        mul_zero, mul_zero]

/-- Monotonicity `‖n_z^s Ψ_{b,N}^{(I, l)}‖ ≤ ‖n_z^s Ψ_{b,N}‖`
(`FQHS_as_MPS_Arxiv.tex`, line 1720). -/
theorem norm_pow_numOp_cylTruncWavefn_le {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (I : Finset ℕ) (l z s : ℕ) :
    ‖(cylSectorNumOp q γ N z ^ s) (cylTruncWavefn q γ b I l)‖ ≤
      ‖(cylSectorNumOp q γ N z ^ s) (cylWavefn q γ b)‖ := by
  classical
  have hsq : ‖(cylSectorNumOp q γ N z ^ s) (cylTruncWavefn q γ b I l)‖ ^ 2 ≤
      ‖(cylSectorNumOp q γ N z ^ s) (cylWavefn q γ b)‖ ^ 2 := by
    rw [cylTruncWavefn_def, cylWavefn_eq_sum_segWavefn hq γ b, map_sum, map_sum,
      norm_sq_sum_orthogonal_finset _ _
        (fun _ _ _ _ hne ↦ inner_pow_numOp_cylSegWavefn_of_ne hq γ b z s hne),
      norm_sq_sum_orthogonal_finset _ _
        (fun _ _ _ _ hne ↦ inner_pow_numOp_cylSegWavefn_of_ne hq γ b z s hne)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg ((cylSectorNumOp q γ N z ^ s) (cylTruncWavefn q γ b I l)),
    norm_nonneg ((cylSectorNumOp q γ N z ^ s) (cylWavefn q γ b))]

/-- Active-orbital decomposition of `cylOdot q γ b₁ u v`: whenever `u` has active orbitals strictly
below `S := q * N₁ + b₁.lastVal`, any active orbital `lam` of `cylOdot q γ b₁ u v` splits uniquely
into active orbitals `mu₁` of `u` and `mu₂` of `v` via `concatOrd mu₁.1 (shiftOrdPart S mu₂.1)`. -/
theorem cylOdot_active_orbital_split {q N₁ N₂ : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (u : CylSectorSpace q γ N₁) (v : CylSectorSpace q γ N₂)
    (hu : ∀ mu₁ : SectorPart q N₁,
      ⟪cylSectorOrbital q γ N₁ mu₁, u⟫_ℂ ≠ 0 → ∀ i : Fin N₁, mu₁.1 i < q * N₁ + b₁.lastVal)
    (lam : SectorPart q (N₁ + N₂))
    (hne : ⟪cylSectorOrbital q γ (N₁ + N₂) lam, cylOdot q γ b₁ u v⟫_ℂ ≠ 0) :
    ∃ (mu₁ : SectorPart q N₁) (mu₂ : SectorPart q N₂)
      (hle : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁.1 i ≤ shiftOrdPart (q * N₁ + b₁.lastVal) mu₂.1 j),
      ⟪cylSectorOrbital q γ N₁ mu₁, u⟫_ℂ ≠ 0 ∧
      ⟪cylSectorOrbital q γ N₂ mu₂, v⟫_ℂ ≠ 0 ∧
      lam.1 = concatOrd mu₁.1 (shiftOrdPart (q * N₁ + b₁.lastVal) mu₂.1) hle := by
  by_contra! hall
  apply hne
  let S := q * N₁ + b₁.lastVal
  let f : CylSectorSpace q γ N₂ →L[ℂ] ℂ :=
    (innerSL ℂ (cylSectorOrbital q γ (N₁ + N₂) lam)).comp (cylOdot q γ b₁ u)
  change f v = 0
  have hf_basis : ∀ mu₂ : SectorPart q N₂,
      ⟪cylSectorOrbital q γ N₂ mu₂, v⟫_ℂ ≠ 0 → f (cylSectorOrbital q γ N₂ mu₂) = 0 := by
    intro mu₂ hmu₂
    let g : CylSectorSpace q γ N₁ →L[ℂ] ℂ :=
      (innerSL ℂ (cylSectorOrbital q γ (N₁ + N₂) lam)).comp
        ((cylOdot q γ b₁).flip (cylSectorOrbital q γ N₂ mu₂))
    change g u = 0
    have hg_basis : ∀ mu₁ : SectorPart q N₁,
        ⟪cylSectorOrbital q γ N₁ mu₁, u⟫_ℂ ≠ 0 → g (cylSectorOrbital q γ N₁ mu₁) = 0 := by
      intro mu₁ hmu₁
      have hlt : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁.1 i < (shiftSectorPart S mu₂).1 j := fun i j ↦ by
        rw [shiftSectorPart_coe, shiftOrdPart_apply]
        exact (hu mu₁ hmu₁ i).trans_le (Nat.le_add_right S (mu₂.1 j))
      have hle_s : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁.1 i ≤ (shiftSectorPart S mu₂).1 j :=
        fun i j ↦ (hlt i j).le
      have hle : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁.1 i ≤ shiftOrdPart S mu₂.1 j := fun i j ↦ by
        simpa only [shiftSectorPart_coe] using hle_s i j
      simp only [g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        innerSL_apply_apply]
      rw [cylOdot_apply, cylOrbitalShift_orbital,
        cylSymmTensorProd_orbital_of_lt q γ mu₁ (shiftSectorPart S mu₂) hlt hle_s]
      let catS : SectorPart q (N₁ + N₂) :=
        ⟨concatOrd mu₁.1 (shiftSectorPart S mu₂).1 hle_s,
          fun hq ↦ concatOrd_strictMono hlt (mu₁.2 hq) ((shiftSectorPart S mu₂).2 hq)⟩
      change ⟪cylSectorOrbital q γ (N₁ + N₂) lam, cylSectorOrbital q γ (N₁ + N₂) catS⟫_ℂ = 0
      rw [orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ (N₁ + N₂)) lam catS]
      refine ite_eq_right_iff.mpr fun heq ↦ ?_
      have hval : lam.1 = concatOrd mu₁.1 (shiftOrdPart S mu₂.1) hle := by
        have hv := congrArg (fun x : SectorPart q (N₁ + N₂) ↦ x.1) heq
        exact hv.trans (OrdPartition.ext (funext fun k ↦ by
          change concatOrd mu₁.1 (shiftSectorPart S mu₂).1 hle_s k = _
          by_cases hk : k.1 < N₁
          · simp [concatOrd_apply_lt _ _ _ hk]
          · simp [concatOrd_apply_ge _ _ _ (not_lt.mp hk), shiftSectorPart_coe]))
      exact absurd hval (hall mu₁ mu₂ hle hmu₁ hmu₂)
    have hsu := g.hasSum ((cylSectorBasis q γ N₁).hasSum_repr u)
    have hzu : (fun mu₁ ↦ g ((cylSectorBasis q γ N₁).repr u mu₁ • cylSectorBasis q γ N₁ mu₁)) =
        fun _ ↦ 0 := funext fun mu₁ ↦ by
      by_cases hc : (cylSectorBasis q γ N₁).repr u mu₁ = 0
      · simp [hc]
      · simp only [map_smul, coe_cylSectorBasis,
          hg_basis mu₁ (by simpa [HilbertBasis.repr_apply_apply] using hc), smul_zero]
    exact hsu.unique (hzu ▸ hasSum_zero)
  have hsv := f.hasSum ((cylSectorBasis q γ N₂).hasSum_repr v)
  have hzv : (fun mu₂ ↦ f ((cylSectorBasis q γ N₂).repr v mu₂ • cylSectorBasis q γ N₂ mu₂)) =
      fun _ ↦ 0 := funext fun mu₂ ↦ by
    by_cases hc : (cylSectorBasis q γ N₂).repr v mu₂ = 0
    · simp [hc]
    · simp only [map_smul, coe_cylSectorBasis,
        hf_basis mu₂ (by simpa [HilbertBasis.repr_apply_apply] using hc), smul_zero]
  exact hsv.unique (hzv ▸ hasSum_zero)

private lemma occ_le_active_block {q N idx : ℕ} (hq : 1 ≤ q) (_hidx : idx < N)
    (γ : ℝ) [Fact (0 < γ)] (b : OrdPartition N) {z : ℕ}
    (hz_lo : elemBound q b idx ≤ z) (hz_hi : z < elemBound q b (idx + 1))
    (sp : MonomerSplit N idx) (lam : SectorPart q N)
    (hne : (cylSectorBasis q γ N).repr (cylSegWavefn q γ b sp.toSeg) lam ≠ 0) :
    lam.1.occ z ≤ sp.M₂ := by
  let c₁ : OrdPartition sp.M₁ :=
    (voidSegment b 0 sp.M₁ (by have := sp.sum_eq; omega)).cast (Nat.sub_zero sp.M₁)
  let c₂ : OrdPartition sp.M₂ :=
    (voidSegment b sp.M₁ (sp.M₁ + sp.M₂) (by have := sp.sum_eq; omega)).cast
      (Nat.add_sub_cancel_left sp.M₁ sp.M₂)
  let c₃ : OrdPartition sp.M₃ :=
    (voidSegment b (sp.M₁ + sp.M₂) N le_rfl).cast (by have := sp.sum_eq; omega)
  have hb := bConcat_three_voidSegment sp.sum_eq b
  change (bConcat (bConcat c₁ c₂) c₃).cast sp.sum_eq = b at hb
  let u₁ := cylSegWavefn q γ c₁ sp.leftSeg
  let u₂ := cylIrredWavefn q γ c₂
  let u₃ := cylSegWavefn q γ c₃ sp.rightSeg
  have hu12_eq : cylOdot q γ c₁ u₁ u₂ =
      cylSegWavefn q γ (bConcat c₁ c₂)
        (sp.leftSeg.append (Segmentation.single sp.M₂ sp.M₂_pos)) := by
    rw [cylSegWavefn_append hq γ c₁ c₂, cylSegWavefn_single]
  have hseg_eq : cylSegWavefn q γ b sp.toSeg =
      cylSectorCast q γ sp.sum_eq (cylOdot q γ (bConcat c₁ c₂) (cylOdot q γ c₁ u₁ u₂) u₃) := by
    conv_lhs => rw [← hb]
    rw [MonomerSplit.toSeg_def]
    rw [← cylSegWavefn_cast_eq, cylSegWavefn_append hq γ (bConcat c₁ c₂) c₃, hu12_eq]
  rw [HilbertBasis.repr_apply_apply, coe_cylSectorBasis, hseg_eq] at hne
  let lam' : SectorPart q (sp.M₁ + sp.M₂ + sp.M₃) := lam.cast sp.sum_eq.symm
  have horb_cast : cylSectorCast q γ sp.sum_eq (cylSectorOrbital q γ _ lam') =
      cylSectorOrbital q γ N lam := by
    rw [cylSectorCast_orbital]; congr 1
  rw [← horb_cast, LinearIsometry.inner_map_map] at hne
  have hu12_lt : ∀ mu : SectorPart q (sp.M₁ + sp.M₂),
      ⟪cylSectorOrbital q γ (sp.M₁ + sp.M₂) mu, cylOdot q γ c₁ u₁ u₂⟫_ℂ ≠ 0 →
      ∀ i : Fin (sp.M₁ + sp.M₂), mu.1 i < q * (sp.M₁ + sp.M₂) + (bConcat c₁ c₂).lastVal := by
    rw [hu12_eq]; exact cylSegWavefn_orbital_lt hq γ (bConcat c₁ c₂) _
  obtain ⟨mu₁₂, mu₃, hle₁₂, hmu₁₂, _, hlam'_eq⟩ :=
    cylOdot_active_orbital_split γ (bConcat c₁ c₂) _ u₃ hu12_lt lam' hne
  obtain ⟨mu₁, mu₂, hle₁, hmu₁, _, hmu₁₂_eq⟩ :=
    cylOdot_active_orbital_split γ c₁ u₁ u₂ (cylSegWavefn_orbital_lt hq γ c₁ sp.leftSeg) mu₁₂ hmu₁₂
  have hc_last0 : ∀ {M : ℕ} (h0 : M = 0) (p : OrdPartition M), p.lastVal = 0 := by
    rintro _ rfl p; exact p.lastVal_zero
  have hS₁ : q * sp.M₁ + c₁.lastVal = elemBound q b sp.M₁ := by
    rcases Nat.eq_zero_or_pos sp.M₁ with h0 | hpos
    · rw [hc_last0 h0 c₁]; simp [h0]
    · rw [c₁.lastVal_of_pos hpos, elemBound_of_pos_le q b hpos (by have := sp.sum_eq; omega)]
      simp [c₁, voidSegment_apply]
  have hS₁₂ : q * (sp.M₁ + sp.M₂) + (bConcat c₁ c₂).lastVal =
      elemBound q b (sp.M₁ + sp.M₂) := by
    have hpos : 0 < sp.M₁ + sp.M₂ := by have := sp.M₂_pos; omega
    rw [elemBound_of_pos_le q b hpos (by have := sp.sum_eq; omega),
      (bConcat c₁ c₂).lastVal_of_pos hpos]
    have hge : sp.M₁ ≤ sp.M₁ + sp.M₂ - 1 := by have := sp.M₂_pos; omega
    rw [bConcat_apply_ge c₁ c₂ (k := ⟨sp.M₁ + sp.M₂ - 1, by omega⟩) hge]
    rcases Nat.eq_zero_or_pos sp.M₁ with h0 | hm₁
    · rw [hc_last0 h0 c₁]; simp [h0, c₂, voidSegment_apply]
    · rw [c₁.lastVal_of_pos hm₁]
      simp only [c₁, c₂, OrdPartition.cast_apply, Fin.val_cast, voidSegment_apply,
        lt_irrefl, false_and, ↓reduceDIte]
      have hm1_c : 0 < sp.M₁ ∧ sp.M₁ ≤ N := ⟨hm₁, by have := sp.sum_eq; omega⟩
      simp only [hm1_c, and_self, ↓reduceDIte]
      have hsub_lt : sp.M₁ + sp.M₂ - 1 < N := by have := sp.sum_eq; have := sp.M₂_pos; omega
      have hle_b : b ⟨sp.M₁ - 1, by omega⟩ ≤ b ⟨sp.M₁ + sp.M₂ - 1, hsub_lt⟩ :=
        b.monotone (Fin.mk_le_mk.mpr (by have := sp.M₂_pos; omega))
      have hidx_eq : (⟨sp.M₁ + (sp.M₁ + sp.M₂ - 1 - sp.M₁), by omega⟩ : Fin N) =
          ⟨sp.M₁ + sp.M₂ - 1, hsub_lt⟩ := Fin.ext (by simp; omega)
      have hidx_eq2 : (⟨0 + (sp.M₁ - 1), by omega⟩ : Fin N) = ⟨sp.M₁ - 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hidx_eq, hidx_eq2, Nat.sub_zero, Nat.add_sub_of_le hle_b]
  have hrange : ∀ i : Fin N, lam.1 i = z → sp.M₁ ≤ i.1 ∧ i.1 < sp.M₁ + sp.M₂ := by
    intro i hi
    have hi' : lam'.1 ⟨i.1, by have := sp.sum_eq; omega⟩ = z := hi
    rw [hlam'_eq] at hi'
    refine ⟨?_, ?_⟩
    · by_contra hlt1
      have hlt_12 : i.1 < sp.M₁ + sp.M₂ := by omega
      rw [concatOrd_apply_lt _ _ _ (k := ⟨i.1, _⟩) hlt_12, hmu₁₂_eq,
        concatOrd_apply_lt _ _ _ (k := ⟨i.1, hlt_12⟩) (not_le.mp hlt1)] at hi'
      dsimp only at hi'
      have hlt_S₁ := cylSegWavefn_orbital_lt hq γ c₁ sp.leftSeg mu₁ hmu₁ ⟨i.1, not_le.mp hlt1⟩
      rw [hS₁] at hlt_S₁
      have hS₁_le : elemBound q b sp.M₁ ≤ elemBound q b idx := elemBound_mono q b sp.le_idx
      omega
    · by_contra hge12
      rw [concatOrd_apply_ge _ _ _ (k := ⟨i.1, _⟩) (not_lt.mp hge12), shiftOrdPart_apply,
        hS₁₂] at hi'
      have hS₁₂_ge : elemBound q b (idx + 1) ≤ elemBound q b (sp.M₁ + sp.M₂) :=
        elemBound_mono q b sp.idx_lt
      omega
  rw [OrdPartition.occ_def]
  calc ((Finset.univ.filter fun i : Fin N ↦ lam.1 i = z).card)
      = ((Finset.univ.filter fun i : Fin N ↦ lam.1 i = z).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Ico sp.M₁ (sp.M₁ + sp.M₂)).card := by
        refine Finset.card_le_card fun m hm ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_Ico.mpr (hrange i (Finset.mem_filter.mp hi).2)
    _ = sp.M₂ := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Elementary bound `∑_{k=0}^{N-1} (k + 1)^m exp(-c k) ≤ 9 (2 m)^m / (min c 1)^{m + 1}` for all
`m ≥ 1` and `c > 0` (collapsing to `9 (2 m)^m` whenever `1 ≤ c`). -/
private lemma sum_range_succ_pow_mul_exp_le {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ m * Real.exp (-c * (k : ℝ)) ≤
      9 * (2 * (m : ℝ)) ^ m / (min c 1) ^ (m + 1) := by
  let c0 := min c 1
  have hc0_pos : 0 < c0 := lt_min hc zero_lt_one
  have hc0_le1 : c0 ≤ 1 := min_le_right c 1
  have hc0_lec : c0 ≤ c := min_le_left c 1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let q0 := Real.exp (-(c0 / 2))
  have hq0_pos : 0 < q0 := Real.exp_pos _
  have hq0_lt1 : q0 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ k ∈ Finset.range N,
      ((k : ℝ) + 1) ^ m * Real.exp (-c * (k : ℝ)) ≤
        Real.exp (c0 / 2) * (2 * (m : ℝ) / c0) ^ m * q0 ^ k := by
    intro k _
    set t : ℝ := (k : ℝ) + 1
    have ht_pos : 0 < t := by positivity
    have hu : c0 / (2 * (m : ℝ)) * t ≤ Real.exp (c0 / (2 * (m : ℝ)) * t) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hpow := pow_le_pow_left₀ (by positivity) hu m
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have hexp_eq : (m : ℝ) * (c0 / (2 * (m : ℝ)) * t) = c0 * t / 2 := by
      field_simp [hm_pos.ne']
    rw [hexp_eq] at hpow
    have ht_pow : t ^ m ≤ (2 * (m : ℝ) / c0) ^ m * Real.exp (c0 * t / 2) := by
      have hpos_f : 0 < (c0 / (2 * (m : ℝ))) ^ m := by positivity
      rw [← inv_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀' hpos_f]; linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hexp_c : Real.exp (-c * (k : ℝ)) ≤ Real.exp (-c0 * (k : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc t ^ m * Real.exp (-c * (k : ℝ))
        ≤ ((2 * (m : ℝ) / c0) ^ m * Real.exp (c0 * t / 2)) * Real.exp (-c0 * (k : ℝ)) :=
          mul_le_mul ht_pow hexp_c (Real.exp_pos _).le (by positivity)
      _ = Real.exp (c0 / 2) * (2 * (m : ℝ) / c0) ^ m * q0 ^ k := by
          dsimp only [t, q0]
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
          have hid : c0 * ((k : ℝ) + 1) / 2 + -c0 * (k : ℝ) =
              c0 / 2 + (k : ℝ) * (-(c0 / 2)) := by ring
          rw [hid, Real.exp_add]; ring
  have hgeom : ∑ k ∈ Finset.range N, q0 ^ k ≤ 1 / (1 - q0) := by
    rw [geom_sum_eq hq0_lt1.ne]
    have hnn : 0 ≤ q0 ^ N := pow_nonneg hq0_pos.le N
    have h1 : q0 ^ N - 1 ≤ 0 := sub_nonpos.mpr (pow_le_one₀ hq0_pos.le hq0_lt1.le)
    have hneg : (q0 - 1)⁻¹ = -(1 - q0)⁻¹ := by rw [← neg_sub, inv_neg]
    rw [div_eq_mul_inv, hneg, one_div]; nlinarith [inv_pos.mpr (sub_pos.mpr hq0_lt1)]
  have h1q0_ge : c0 / 3 ≤ 1 - q0 := by
    have hle : (1 + c0 / 2) * q0 ≤ 1 := by
      dsimp only [q0]
      calc (1 + c0 / 2) * Real.exp (-(c0 / 2))
          ≤ Real.exp (c0 / 2) * Real.exp (-(c0 / 2)) :=
            mul_le_mul_of_nonneg_right
              ((add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hq0_le : q0 ≤ 1 / (1 + c0 / 2) := (le_div_iff₀' (by positivity)).mpr hle
    have hsub : c0 / 2 / (1 + c0 / 2) ≤ 1 - q0 := by
      have : 1 - 1 / (1 + c0 / 2) = c0 / 2 / (1 + c0 / 2) := by
        field_simp [show (1 + c0 / 2) ≠ 0 by positivity]; ring
      linarith
    have hden : 1 + c0 / 2 ≤ 3 / 2 := by linarith
    have hdiv : c0 / 3 ≤ c0 / 2 / (1 + c0 / 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact hdiv.trans hsub
  have hexp_c0 : Real.exp (c0 / 2) ≤ 3 := by
    calc Real.exp (c0 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hratio : Real.exp (c0 / 2) * (1 / (1 - q0)) ≤ 9 / c0 := by
    have hinv : 1 / (1 - q0) ≤ 3 / c0 := by
      rw [div_le_div_iff₀ (sub_pos.mpr hq0_lt1) hc0_pos]; linarith
    calc Real.exp (c0 / 2) * (1 / (1 - q0))
        ≤ 3 * (3 / c0) := mul_le_mul hexp_c0 hinv (by positivity) (by norm_num)
      _ = 9 / c0 := by ring
  calc ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ m * Real.exp (-c * (k : ℝ))
      ≤ ∑ k ∈ Finset.range N, Real.exp (c0 / 2) * (2 * (m : ℝ) / c0) ^ m * q0 ^ k :=
        Finset.sum_le_sum hterm
    _ = (2 * (m : ℝ) / c0) ^ m * (Real.exp (c0 / 2) * ∑ k ∈ Finset.range N, q0 ^ k) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (2 * (m : ℝ) / c0) ^ m * (9 / c0) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le).trans hratio) (by positivity)
    _ = 9 * (2 * (m : ℝ)) ^ m / c0 ^ (m + 1) := by
        rw [div_pow, pow_succ]; field_simp [hc0_pos.ne']

/-- Universal `(q, γ)`-independent bound on `‖n_z^s Ψ_{b,N}‖²` (`FQHS_as_MPS_Arxiv.tex`, line
1715) valid for all `2 ≤ q` and `0 < C_q(γ)` using the `-(3/2)(N_2 - 1)` irreducible decay slack
(`norm_sq_cylIrredWavefn_slack_le_of_pos`). -/
theorem norm_sq_pow_numOp_cylWavefn_le_of_two_le {q N : ℕ} (hq : 2 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) (z s : ℕ) :
    ‖(cylSectorNumOp q γ N z ^ s) (cylWavefn q γ b)‖ ^ 2 ≤
      9 * (2 * (2 * (s : ℝ) + 1)) ^ (2 * s + 1) * ‖cylWavefn q γ b‖ ^ 2 := by
  classical
  have hq1 : 1 ≤ q := by omega
  let M_const : ℝ := 9 * (2 * (2 * (s : ℝ) + 1)) ^ (2 * s + 1)
  have hM_ge1 : (1 : ℝ) ≤ M_const := by
    dsimp only [M_const]
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hp : (1 : ℝ) ≤ (2 * (2 * (s : ℝ) + 1)) ^ (2 * s + 1) :=
      one_le_pow₀ (by linarith)
    linarith
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [pow_zero]
    change ‖cylWavefn q γ b‖ ^ 2 ≤ M_const * ‖cylWavefn q γ b‖ ^ 2
    exact le_mul_of_one_le_left (sq_nonneg _) hM_ge1
  · by_cases hz_top : z < elemBound q b N
    · have hN_pos : 1 ≤ N := by
        rcases Nat.eq_zero_or_pos N with rfl | h; · simp at hz_top
        exact h
      let filt := (Finset.range N).filter fun k ↦ elemBound q b k ≤ z
      have hne_f : filt.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, by simp⟩⟩
      let idx := filt.sup id
      obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_sup filt hne_f id
      dsimp only [id] at hk₀_eq
      have hidx_mem : idx ∈ filt := by dsimp [idx]; rw [hk₀_eq]; exact hk₀_mem
      have hidx_lt : idx < N := Finset.mem_range.mp (Finset.mem_filter.mp hidx_mem).1
      have hz_lo : elemBound q b idx ≤ z := (Finset.mem_filter.mp hidx_mem).2
      have hz_hi : z < elemBound q b (idx + 1) := by
        by_contra! hge
        by_cases h1 : idx + 1 < N
        · have hmem1 : idx + 1 ∈ filt :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hge⟩
          have hle1 : idx + 1 ≤ idx := Finset.le_sup (f := id) hmem1
          omega
        · have heqN : idx + 1 = N := by omega
          rw [heqN] at hge; omega
      conv_lhs =>
        rw [cylWavefn_eq_sum_segWavefn hq1 γ b, map_sum,
          norm_sq_sum_orthogonal_finset _ _
            (fun _ _ _ _ hne ↦ inner_pow_numOp_cylSegWavefn_of_ne hq1 γ b z s hne)]
      let eSplit : MonomerSplit N idx ≃ Segmentation N :=
        Equiv.ofBijective MonomerSplit.toSeg
          ⟨MonomerSplit.toSeg_injective,
            fun seg ↦ ⟨(seg.locateMonomer hidx_lt).1, (seg.locateMonomer hidx_lt).2⟩⟩
      let _ : Fintype (MonomerSplit N idx) :=
        Fintype.ofEquiv (Segmentation N) eSplit.symm
      have hbij : ∑ seg : Segmentation N,
            ‖(cylSectorNumOp q γ N z ^ s) (cylSegWavefn q γ b seg)‖ ^ 2 =
          ∑ sp : MonomerSplit N idx,
            ‖(cylSectorNumOp q γ N z ^ s) (cylSegWavefn q γ b sp.toSeg)‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun sp _ ↦ sp.toSeg) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ MonomerSplit.toSeg_injective h)
          (fun seg _ ↦ ⟨(seg.locateMonomer hidx_lt).1, Finset.mem_univ _,
            (seg.locateMonomer hidx_lt).2⟩)
          fun _ _ ↦ rfl
      rw [hbij]
      have hsp_bound : ∀ sp : MonomerSplit N idx,
          ‖(cylSectorNumOp q γ N z ^ s) (cylSegWavefn q γ b sp.toSeg)‖ ^ 2 ≤
            (sp.M₂ : ℝ) ^ (2 * s) * ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
        intro sp
        set v := cylSegWavefn q γ b sp.toSeg
        have hsum_v_le : ∀ S : Finset (SectorPart q N),
            ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr v lam‖ ^ 2 ≤ ‖v‖ ^ 2 := fun S ↦ by
          rw [← (cylSectorBasis q γ N).repr.norm_map v]
          simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow
            (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((cylSectorBasis q γ N).repr v) S
        have hfin : ∀ S : Finset (SectorPart q N),
            ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr ((cylSectorNumOp q γ N z ^ s) v) lam‖ ^ 2 ≤
              (sp.M₂ : ℝ) ^ (2 * s) * ‖v‖ ^ 2 := by
          intro S
          calc ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr ((cylSectorNumOp q γ N z ^ s) v) lam‖ ^ 2
              ≤ ∑ lam ∈ S, (sp.M₂ : ℝ) ^ (2 * s) * ‖(cylSectorBasis q γ N).repr v lam‖ ^ 2 := by
                refine Finset.sum_le_sum fun lam _ ↦ ?_
                rw [repr_pow_cylSectorNumOp, norm_mul, norm_pow, Complex.norm_natCast, mul_pow,
                  ← pow_mul, mul_comm s 2]
                by_cases hc : (cylSectorBasis q γ N).repr v lam = 0
                · simp [hc]
                · gcongr
                  exact_mod_cast occ_le_active_block hq1 hidx_lt γ b hz_lo hz_hi sp lam hc
            _ = (sp.M₂ : ℝ) ^ (2 * s) * ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr v lam‖ ^ 2 := by
                rw [← Finset.mul_sum]
            _ ≤ (sp.M₂ : ℝ) ^ (2 * s) * ‖v‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (hsum_v_le S) (by positivity)
        have hrepr_hs : HasSum (fun lam : SectorPart q N ↦
            ‖(cylSectorBasis q γ N).repr ((cylSectorNumOp q γ N z ^ s) v) lam‖ ^ 2)
            (‖(cylSectorNumOp q γ N z ^ s) v‖ ^ 2) := by
          set w := (cylSectorNumOp q γ N z ^ s) v
          let hclm : CylSectorSpace q γ N →L[ℝ] ℝ :=
            RCLike.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
          have hin0 := hclm.hasSum ((cylSectorBasis q γ N).hasSum_repr w)
          have hclm_w : hclm w = ‖w‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
          rw [hclm_w] at hin0
          refine hin0.congr_fun fun lam ↦ ?_
          simp only [hclm, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_restrictScalars', RCLike.reCLM_apply, innerSL_apply_apply]
          rw [inner_smul_right, ← inner_conj_symm, ← HilbertBasis.repr_apply_apply,
            Complex.mul_conj', ← Complex.ofReal_pow]
          exact (RCLike.ofReal_re (K := ℂ) _).symm
        exact le_of_tendsto hrepr_hs (Filter.Eventually.of_forall hfin)
      calc ∑ sp : MonomerSplit N idx,
              ‖(cylSectorNumOp q γ N z ^ s) (cylSegWavefn q γ b sp.toSeg)‖ ^ 2
          ≤ ∑ sp : MonomerSplit N idx,
              (sp.M₂ : ℝ) ^ (2 * s) * ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 :=
            Finset.sum_le_sum fun sp _ ↦ hsp_bound sp
        _ ≤ M_const * ‖cylWavefn q γ b‖ ^ 2 := by
            let dom := (Finset.range N).sigma fun k ↦ Finset.Ico (idx - k) (min (idx + 1) N)
            let fiber (p : Σ _ : ℕ, ℕ) : Finset (MonomerSplit N idx) :=
              Finset.univ.filter fun sp ↦ sp.M₂ - 1 = p.1 ∧ sp.M₁ = p.2
            have hpart : ∑ sp : MonomerSplit N idx,
                  (sp.M₂ : ℝ) ^ (2 * s) * ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
                ∑ p ∈ dom, ∑ sp ∈ fiber p,
                  (sp.M₂ : ℝ) ^ (2 * s) * ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 := by
              rw [← Finset.sum_biUnion]
              · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext sp
                simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, Sigma.exists, dom,
                  Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico, fiber, Finset.mem_filter,
                  true_and]
                exact ⟨sp.M₂ - 1, sp.M₁,
                  ⟨by have := sp.sum_eq; have := sp.M₂_pos; omega,
                   by have := sp.idx_lt; omega,
                   lt_min (Nat.lt_succ_of_le sp.le_idx) (by have := sp.le_idx; omega)⟩,
                  rfl, rfl⟩
              · intro p₁ _ p₂ _ hne t ht₁ ht₂ x hx
                obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp (ht₁ hx)
                obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp (ht₂ hx)
                exact False.elim (hne (Sigma.ext (h1a.symm.trans h2a)
                  (heq_of_eq (h1b.symm.trans h2b))))
            rw [hpart]
            have hslice : ∀ p ∈ dom,
                ∑ sp ∈ fiber p, (sp.M₂ : ℝ) ^ (2 * s) * ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 ≤
                  ((p.1 : ℝ) + 1) ^ (2 * s) * Real.exp (-1 * (p.1 : ℝ)) *
                    ‖cylWavefn q γ b‖ ^ 2 := by
              intro p _
              by_cases hne_f : (fiber p).Nonempty
              · obtain ⟨sp₀, hsp₀⟩ := hne_f
                obtain ⟨_, hk₀, hm₁₀⟩ := Finset.mem_filter.mp hsp₀
                set k := p.1; set m₁ := p.2; set m₂ := k + 1
                have hm₁_le : m₁ ≤ idx := hm₁₀ ▸ sp₀.le_idx
                have hidx_lt2 : idx < m₁ + m₂ := by have := sp₀.idx_lt; have := sp₀.M₂_pos; omega
                have hsum_le : m₁ + m₂ ≤ N := by have := sp₀.sum_eq; have := sp₀.M₂_pos; omega
                set m₃ := N - (m₁ + m₂)
                have hmsum : m₁ + m₂ + m₃ = N := by omega
                let c₁ : OrdPartition m₁ :=
                  (voidSegment b 0 m₁ (by omega)).cast (Nat.sub_zero m₁)
                let c₂ : OrdPartition m₂ :=
                  (voidSegment b m₁ (m₁ + m₂) hsum_le).cast (Nat.add_sub_cancel_left m₁ m₂)
                let c₃ : OrdPartition m₃ :=
                  (voidSegment b (m₁ + m₂) N le_rfl).cast (by omega)
                have hslice_eq : ∑ sp ∈ fiber p,
                      (sp.M₂ : ℝ) ^ (2 * s) * ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2 =
                    ((k : ℝ) + 1) ^ (2 * s) *
                      (‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 *
                        ‖cylWavefn q γ c₃‖ ^ 2) := by
                  rw [norm_sq_cylWavefn_eq_sum_segWavefn hq1 γ c₁,
                    norm_sq_cylWavefn_eq_sum_segWavefn hq1 γ c₃, Finset.sum_mul, Finset.sum_mul,
                    Finset.mul_sum]
                  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; symm
                  refine Finset.sum_bij
                    (fun lr _ ↦
                      { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                        le_idx := hm₁_le, idx_lt := hidx_lt2, leftSeg := lr.1, rightSeg := lr.2 })
                    (fun _ _ ↦ Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, ⟨by dsimp [m₂, k], rfl⟩⟩)
                    (fun lr₁ _ lr₂ _ h ↦ by
                      cases lr₁; cases lr₂
                      simp only [MonomerSplit.mk.injEq, heq_eq_eq, true_and] at h
                      exact Prod.ext h.1 h.2)
                    (fun sp hsp ↦ by
                      obtain ⟨_, hk_eq, hm₁_eq⟩ := Finset.mem_filter.mp hsp
                      have hm₂_eq : sp.M₂ = m₂ := by have := sp.M₂_pos; omega
                      have hm₃_eq : sp.M₃ = m₃ := by have := sp.sum_eq; omega
                      cases sp; dsimp only at hm₁_eq hm₂_eq hm₃_eq
                      subst hm₁_eq; subst hm₂_eq; subst hm₃_eq
                      exact ⟨⟨_, _⟩,
                        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
                    fun lr _ ↦ by
                      have hm := norm_sq_cylSegWavefn_monomerSplit hq1 hidx_lt γ b
                        { M₁ := m₁, M₂ := m₂, M₃ := m₃, sum_eq := hmsum, M₂_pos := by omega,
                          le_idx := hm₁_le, idx_lt := hidx_lt2, leftSeg := lr.1, rightSeg := lr.2 }
                      dsimp only at hm ⊢
                      rw [hm]; push_cast [m₂]; ring
                rw [hslice_eq]
                have hirr : ‖cylIrredWavefn q γ c₂‖ ^ 2 ≤ Real.exp (-1 * (k : ℝ)) := by
                  refine (norm_sq_cylIrredWavefn_slack_le_of_pos hq (by omega) hγ c₂).trans
                    (Real.exp_le_exp.mpr ?_)
                  have hd_nn : 0 ≤ cylDecayRate q γ * (irredSegLen q c₂ : ℝ) :=
                    mul_nonneg hγ.le (Nat.cast_nonneg _)
                  have hm2_sub : (m₂ : ℝ) - 1 = (k : ℝ) := by push_cast [m₂]; ring
                  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                  rw [hm2_sub]; linarith
                have hout := norm_sq_cylWavefn_three_voidSegment_le hq1 hmsum γ b
                dsimp only at hout
                calc ((k : ℝ) + 1) ^ (2 * s) *
                        (‖cylWavefn q γ c₁‖ ^ 2 * ‖cylIrredWavefn q γ c₂‖ ^ 2 *
                          ‖cylWavefn q γ c₃‖ ^ 2)
                    = ((k : ℝ) + 1) ^ (2 * s) *
                        (‖cylIrredWavefn q γ c₂‖ ^ 2 *
                          (‖cylWavefn q γ c₁‖ ^ 2 * ‖cylWavefn q γ c₃‖ ^ 2)) := by ring
                  _ ≤ ((k : ℝ) + 1) ^ (2 * s) *
                        (Real.exp (-1 * (k : ℝ)) * ‖cylWavefn q γ b‖ ^ 2) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul hirr hout (by positivity) (Real.exp_pos _).le) (by positivity)
                  _ = ((k : ℝ) + 1) ^ (2 * s) * Real.exp (-1 * (k : ℝ)) *
                        ‖cylWavefn q γ b‖ ^ 2 := by ring
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.sum_empty]
                positivity
            calc ∑ p ∈ dom, ∑ sp ∈ fiber p,
                    (sp.M₂ : ℝ) ^ (2 * s) * ‖cylSegWavefn q γ b sp.toSeg‖ ^ 2
                ≤ ∑ p ∈ dom, ((p.1 : ℝ) + 1) ^ (2 * s) * Real.exp (-1 * (p.1 : ℝ)) *
                    ‖cylWavefn q γ b‖ ^ 2 := Finset.sum_le_sum hslice
              _ = ∑ k ∈ Finset.range N, ∑ _m₁ ∈ Finset.Ico (idx - k) (min (idx + 1) N),
                    ((k : ℝ) + 1) ^ (2 * s) * Real.exp (-1 * (k : ℝ)) *
                      ‖cylWavefn q γ b‖ ^ 2 := by rw [Finset.sum_sigma]
              _ ≤ (∑ k ∈ Finset.range N,
                    ((k : ℝ) + 1) ^ (2 * s + 1) * Real.exp (-1 * (k : ℝ))) *
                    ‖cylWavefn q γ b‖ ^ 2 := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  have hcard : ((Finset.Ico (idx - k) (min (idx + 1) N)).card : ℝ) ≤
                      (k : ℝ) + 1 := by
                    rw [Nat.card_Ico]
                    exact_mod_cast (show min (idx + 1) N - (idx - k) ≤ k + 1 by omega)
                  calc ((Finset.Ico (idx - k) (min (idx + 1) N)).card : ℝ) *
                          (((k : ℝ) + 1) ^ (2 * s) * Real.exp (-1 * (k : ℝ)) *
                            ‖cylWavefn q γ b‖ ^ 2)
                      ≤ ((k : ℝ) + 1) *
                          (((k : ℝ) + 1) ^ (2 * s) * Real.exp (-1 * (k : ℝ)) *
                            ‖cylWavefn q γ b‖ ^ 2) :=
                        mul_le_mul_of_nonneg_right hcard (by positivity)
                    _ = ((k : ℝ) + 1) ^ (2 * s + 1) * Real.exp (-1 * (k : ℝ)) *
                          ‖cylWavefn q γ b‖ ^ 2 := by rw [pow_succ]; ring
              _ ≤ M_const * ‖cylWavefn q γ b‖ ^ 2 := by
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                  have hle := sum_range_succ_pow_mul_exp_le (m := 2 * s + 1) (by omega)
                    zero_lt_one N
                  simpa [M_const] using hle
    · have hz_ge := not_lt.mp hz_top
      have hzero : (cylSectorNumOp q γ N z ^ s) (cylWavefn q γ b) = 0 := by
        rw [cylWavefn_def, map_sum]
        refine Finset.sum_eq_zero fun lam _ ↦ ?_
        rw [map_smul]
        by_cases hv : Odd q → StrictMono lam.1
        · let lamS : SectorPart q N := ⟨lam.1, hv⟩
          rw [show cylSectorFromOrd q γ lam.1 = cylSectorOrbital q γ N lamS from
            cylSectorFromOrd_of_sectorPart q γ lamS, pow_cylSectorNumOp_orbital]
          have hocc0 : lamS.1.occ z = 0 := by
            rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hi
            have hlt := domLE_rootPart_lt hq1 lam.2 i
            rw [elemBound_self] at hz_ge
            change lam.1 i = z at hi; omega
          simp [hocc0, zero_pow hs_pos.ne']
        · push Not at hv
          rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ hv.1 hv.2, map_zero, smul_zero]
      rw [hzero, norm_zero, sq, zero_mul]; positivity

/-- Explicit universal word-norm constant `wordNormConst kx ky` depending ONLY on `kx = |X|` and
`ky = |Y|` (independent of `q`, `γ`, `N`, `b`, `I`, and `l`). -/
@[expose] def wordNormConst (kx ky : ℕ) : ℝ :=
  let m := kx + ky
  Real.sqrt (1 + ((kx + 1 : ℝ) ^ kx * 2 ^ m) *
    ((m + 1 : ℝ) * (9 * (2 * (2 * (m : ℝ) + 1)) ^ (2 * m + 1))))

/-- Definitional unfolding of `wordNormConst`. -/
theorem wordNormConst_def (kx ky : ℕ) :
    wordNormConst kx ky =
      let m := kx + ky
      Real.sqrt (1 + ((kx + 1 : ℝ) ^ kx * 2 ^ m) *
        ((m + 1 : ℝ) * (9 * (2 * (2 * (m : ℝ) + 1)) ^ (2 * m + 1)))) := rfl

theorem wordNormConst_pos (kx ky : ℕ) : 0 < wordNormConst kx ky := by
  unfold wordNormConst; exact Real.sqrt_pos.mpr (by positivity)

theorem one_le_wordNormConst (kx ky : ℕ) : 1 ≤ wordNormConst kx ky := by
  unfold wordNormConst
  rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
  exact le_add_of_nonneg_right (by positivity)

/-- Lemma 4.2 (`lm:norms observables`, `FQHS_as_MPS_Arxiv.tex`, lines 1688--1692), untruncated
state: for `1 ≤ q` and `0 < C_q(γ)`, `‖c_X^* c_Y Ψ_{b,N}‖ ≤ wordNormConst |X| |Y| * ‖Ψ_{b,N}‖`. -/
theorem norm_word_cylWavefn_le {q N : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) (X Y : List ℕ) :
    ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
        (coreOfSector q γ N (cylWavefn q γ b)) : CylFockSpace q γ)‖ ≤
      wordNormConst X.length Y.length * ‖cylWavefn q γ b‖ := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · calc ‖((cylCreateList 1 γ X * cylAnnihilList 1 γ Y)
            (coreOfSector 1 γ N (cylWavefn 1 γ b)) : CylFockSpace 1 γ)‖
        ≤ 1 * ‖cylWavefn 1 γ b‖ := by
          rw [one_mul]
          exact norm_cylCreateList_annihilList_coreOfSector_le_of_odd odd_one γ X Y N _
      _ ≤ wordNormConst X.length Y.length * ‖cylWavefn 1 γ b‖ :=
          mul_le_mul_of_nonneg_right (one_le_wordNormConst _ _) (norm_nonneg _)
  · set v := cylWavefn q γ b
    set m := X.length + Y.length
    let M_num : ℝ := 9 * (2 * (2 * (m : ℝ) + 1)) ^ (2 * m + 1)
    have hM_ge1 : (1 : ℝ) ≤ M_num := by
      dsimp only [M_num]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hp : (1 : ℝ) ≤ (2 * (2 * (m : ℝ) + 1)) ^ (2 * m + 1) := one_le_pow₀ (by linarith)
      linarith
    have hsq := norm_sq_cylCreateList_annihilList_coreOfSector_le q γ X Y N v
    have hcard_le : ((X ++ Y).toFinset.card : ℝ) ≤ (m : ℝ) := by
      have hc : (X ++ Y).toFinset.card ≤ m :=
        (List.toFinset_card_le (X ++ Y)).trans_eq (List.length_append)
      exact_mod_cast hc
    have hsum_num : ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ N z ^ m) v‖ ^ 2 ≤
        (m : ℝ) * M_num * ‖v‖ ^ 2 := by
      calc ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ N z ^ m) v‖ ^ 2
          ≤ ∑ _z ∈ (X ++ Y).toFinset, M_num * ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun z _ ↦ norm_sq_pow_numOp_cylWavefn_le_of_two_le hq2 hγ b z m
        _ = ((X ++ Y).toFinset.card : ℝ) * (M_num * ‖v‖ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (M_num * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (m : ℝ) * M_num * ‖v‖ ^ 2 := by ring
    have hv_le : ‖v‖ ^ 2 ≤ M_num * ‖v‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hM_ge1
    have htot_sq : ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
          (coreOfSector q γ N v) : CylFockSpace q γ)‖ ^ 2 ≤
        (wordNormConst X.length Y.length * ‖v‖) ^ 2 := by
      rw [mul_pow, wordNormConst, Real.sq_sqrt (by positivity)]
      have h1 : ‖v‖ ^ 2 + ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ N z ^ m) v‖ ^ 2 ≤
          ((m : ℝ) + 1) * M_num * ‖v‖ ^ 2 := by linarith
      calc ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
              (coreOfSector q γ N v) : CylFockSpace q γ)‖ ^ 2
          ≤ ((X.length + 1 : ℝ) ^ X.length * 2 ^ m) *
              (((m : ℝ) + 1) * M_num * ‖v‖ ^ 2) :=
            hsq.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ ≤ (1 + ((X.length + 1 : ℝ) ^ X.length * 2 ^ m) * (((m : ℝ) + 1) * M_num)) *
              ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg ((cylCreateList q γ X * cylAnnihilList q γ Y)
      (coreOfSector q γ N v) : CylFockSpace q γ),
      mul_nonneg (wordNormConst_pos X.length Y.length).le (norm_nonneg v)]

/-- Lemma 4.2 (`lm:norms observables`, `FQHS_as_MPS_Arxiv.tex`, lines 1689--1692), truncated state:
for `1 ≤ q` and `0 < C_q(γ)`,
`‖c_X^* c_Y Ψ_{b,N}^{(I, l)}‖ ≤ wordNormConst |X| |Y| * ‖Ψ_{b,N}‖`. -/
theorem norm_word_cylTruncWavefn_le {q N : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) (I : Finset ℕ) (l : ℕ) (X Y : List ℕ) :
    ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
        (coreOfSector q γ N (cylTruncWavefn q γ b I l)) : CylFockSpace q γ)‖ ≤
      wordNormConst X.length Y.length * ‖cylWavefn q γ b‖ := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · calc ‖((cylCreateList 1 γ X * cylAnnihilList 1 γ Y)
            (coreOfSector 1 γ N (cylTruncWavefn 1 γ b I l)) : CylFockSpace 1 γ)‖
        ≤ ‖cylTruncWavefn 1 γ b I l‖ :=
          norm_cylCreateList_annihilList_coreOfSector_le_of_odd odd_one γ X Y N _
      _ ≤ 1 * ‖cylWavefn 1 γ b‖ := by
          rw [one_mul]; exact norm_cylTruncWavefn_le le_rfl γ b I l
      _ ≤ wordNormConst X.length Y.length * ‖cylWavefn 1 γ b‖ :=
          mul_le_mul_of_nonneg_right (one_le_wordNormConst _ _) (norm_nonneg _)
  · set vt := cylTruncWavefn q γ b I l
    set v := cylWavefn q γ b
    set m := X.length + Y.length
    let M_num : ℝ := 9 * (2 * (2 * (m : ℝ) + 1)) ^ (2 * m + 1)
    have hM_ge1 : (1 : ℝ) ≤ M_num := by
      dsimp only [M_num]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hp : (1 : ℝ) ≤ (2 * (2 * (m : ℝ) + 1)) ^ (2 * m + 1) := one_le_pow₀ (by linarith)
      linarith
    have hsq := norm_sq_cylCreateList_annihilList_coreOfSector_le q γ X Y N vt
    have hcard_le : ((X ++ Y).toFinset.card : ℝ) ≤ (m : ℝ) := by
      have hc : (X ++ Y).toFinset.card ≤ m :=
        (List.toFinset_card_le (X ++ Y)).trans_eq (List.length_append)
      exact_mod_cast hc
    have hvt_le : ‖vt‖ ^ 2 ≤ M_num * ‖v‖ ^ 2 := by
      have h1 : ‖vt‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg vt) (norm_cylTruncWavefn_le hq γ b I l) 2
      exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) hM_ge1)
    have hsum_num : ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ N z ^ m) vt‖ ^ 2 ≤
        (m : ℝ) * M_num * ‖v‖ ^ 2 := by
      calc ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ N z ^ m) vt‖ ^ 2
          ≤ ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ N z ^ m) v‖ ^ 2 :=
            Finset.sum_le_sum fun z _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              (norm_pow_numOp_cylTruncWavefn_le hq γ b I l z m) 2
        _ ≤ ∑ _z ∈ (X ++ Y).toFinset, M_num * ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun z _ ↦ norm_sq_pow_numOp_cylWavefn_le_of_two_le hq2 hγ b z m
        _ = ((X ++ Y).toFinset.card : ℝ) * (M_num * ‖v‖ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (M_num * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (m : ℝ) * M_num * ‖v‖ ^ 2 := by ring
    have htot_sq : ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
          (coreOfSector q γ N vt) : CylFockSpace q γ)‖ ^ 2 ≤
        (wordNormConst X.length Y.length * ‖v‖) ^ 2 := by
      rw [mul_pow, wordNormConst, Real.sq_sqrt (by positivity)]
      have h1 : ‖vt‖ ^ 2 + ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ N z ^ m) vt‖ ^ 2 ≤
          ((m : ℝ) + 1) * M_num * ‖v‖ ^ 2 := by linarith
      calc ‖((cylCreateList q γ X * cylAnnihilList q γ Y)
              (coreOfSector q γ N vt) : CylFockSpace q γ)‖ ^ 2
          ≤ ((X.length + 1 : ℝ) ^ X.length * 2 ^ m) *
              (((m : ℝ) + 1) * M_num * ‖v‖ ^ 2) :=
            hsq.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ ≤ (1 + ((X.length + 1 : ℝ) ^ X.length * 2 ^ m) * (((m : ℝ) + 1) * M_num)) *
              ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg ((cylCreateList q γ X * cylAnnihilList q γ Y)
      (coreOfSector q γ N vt) : CylFockSpace q γ),
      mul_nonneg (wordNormConst_pos X.length Y.length).le (norm_nonneg v)]

end BosonicObservableBounds

/-! ### 4. Corollary 4.3 (`cor:difference norm truncation`): `(A, B)`-Tailored Truncation -/

section TailoredTruncationAB

/-- Unique elementary block index `0 ≤ k < N` covering orbital `z < P_N` (`0` if `N = 0`, `N - 1`
if `z ≥ P_N`). -/
@[expose] def elemBlockIdx (q : ℕ) {N : ℕ} (b : OrdPartition N) (z : ℕ) : ℕ :=
  ((Finset.range N).filter fun k ↦ elemBound q b k ≤ z).sup id

theorem elemBlockIdx_lt {q N : ℕ} (hN : 1 ≤ N) (b : OrdPartition N) (z : ℕ) :
    elemBlockIdx q b z < N := by
  let filt := (Finset.range N).filter fun k ↦ elemBound q b k ≤ z
  have hne : filt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, by simp⟩⟩
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_sup filt hne id
  dsimp only [id] at hk₀_eq
  change filt.sup id < N
  rw [hk₀_eq]
  exact Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1

theorem elemBound_elemBlockIdx_le {q N : ℕ} (b : OrdPartition N) (z : ℕ) :
    elemBound q b (elemBlockIdx q b z) ≤ z := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [elemBlockIdx]
  · let filt := (Finset.range N).filter fun k ↦ elemBound q b k ≤ z
    have hne : filt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, by simp⟩⟩
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_sup filt hne id
    dsimp only [id] at hk₀_eq
    change elemBound q b (filt.sup id) ≤ z
    rw [hk₀_eq]
    exact (Finset.mem_filter.mp hk₀_mem).2

theorem lt_elemBound_elemBlockIdx_succ {q N : ℕ} (b : OrdPartition N) {z : ℕ}
    (hz : z < elemBound q b N) :
    z < elemBound q b (elemBlockIdx q b z + 1) := by
  have hN : 1 ≤ N := by rcases Nat.eq_zero_or_pos N with rfl | h; · simp at hz
                        exact h
  have hk_lt : elemBlockIdx q b z < N := elemBlockIdx_lt (q := q) hN b z
  by_contra! hge
  by_cases h1 : elemBlockIdx q b z + 1 < N
  · have hmem : elemBlockIdx q b z + 1 ∈ (Finset.range N).filter (elemBound q b · ≤ z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hge⟩
    have hle : elemBlockIdx q b z + 1 ≤ elemBlockIdx q b z := Finset.le_sup (f := id) hmem
    omega
  · have heq : elemBlockIdx q b z + 1 = N := by omega
    rw [heq] at hge; omega

theorem elemBlockIdx_mono (q : ℕ) {N : ℕ} (b : OrdPartition N) {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) :
    elemBlockIdx q b z₁ ≤ elemBlockIdx q b z₂ :=
  Finset.sup_mono fun _ hk ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans h⟩

/-- Lipschitz bound `elemBlockIdx q b z₂ - elemBlockIdx q b z₁ ≤ z₂ - z₁` (`1 ≤ q`, all `N, b`). -/
theorem elemBlockIdx_sub_le {q N : ℕ} (hq : 1 ≤ q) (b : OrdPartition N) {z₁ z₂ : ℕ}
    (h12 : z₁ ≤ z₂) :
    elemBlockIdx q b z₂ - elemBlockIdx q b z₁ ≤ z₂ - z₁ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [elemBlockIdx]
  · by_cases hlt : elemBlockIdx q b z₁ < elemBlockIdx q b z₂
    · have hz1_lt : z₁ < elemBound q b N := by
        by_contra! hge1
        have hN1 : N - 1 ∈ (Finset.range N).filter (elemBound q b · ≤ z₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            (elemBound_mono q b (Nat.sub_le N 1)).trans hge1⟩
        have hle1 : N - 1 ≤ elemBlockIdx q b z₁ := Finset.le_sup (f := id) hN1
        have hlt2 := elemBlockIdx_lt (q := q) hN b z₂
        omega
      have hz1_hi := lt_elemBound_elemBlockIdx_succ b hz1_lt
      have hk2_lt := elemBlockIdx_lt (q := q) hN b z₂
      have hk2_lo := elemBound_elemBlockIdx_le (q := q) b z₂
      have hstep := elemBound_add_mul_le q b (show elemBlockIdx q b z₁ + 1 ≤ elemBlockIdx q b z₂
        by omega) hk2_lt.le
      have hmul : elemBlockIdx q b z₂ - (elemBlockIdx q b z₁ + 1) ≤
          q * (elemBlockIdx q b z₂ - (elemBlockIdx q b z₁ + 1)) :=
        Nat.le_mul_of_pos_left _ hq
      omega
    · omega

/-- Tailored monomer truncation interval `I_{AB}` (`FQHS_as_MPS_Arxiv.tex`, line 1741). -/
@[expose] def truncIntervalAB (q : ℕ) {N : ℕ} (b : OrdPartition N) (A B : LocalObs) : Finset ℕ :=
  (Finset.Icc (elemBlockIdx q b A.maxSupp - obsDist A B)
    (elemBlockIdx q b B.minSupp + obsDist A B)).filter (· < N)

/-- Cardinality bound `#(truncIntervalAB q b A B) ≤ 3 * obsDist A B + 1` (`1 ≤ q`,
`A.maxSupp < B.minSupp`). -/
theorem card_truncIntervalAB_le {q N : ℕ} (hq : 1 ≤ q) (b : OrdPartition N) {A B : LocalObs}
    (hsep : A.maxSupp < B.minSupp) :
    (truncIntervalAB q b A B).card ≤ 3 * obsDist A B + 1 := by
  have hd_eq : obsDist A B = B.minSupp - A.maxSupp := obsDist_eq_sub_of_maxSupp_lt_minSupp hsep
  have hdiff : elemBlockIdx q b B.minSupp - elemBlockIdx q b A.maxSupp ≤ obsDist A B :=
    hd_eq ▸ elemBlockIdx_sub_le hq b hsep.le
  have hmono : elemBlockIdx q b A.maxSupp ≤ elemBlockIdx q b B.minSupp :=
    elemBlockIdx_mono q b hsep.le
  calc (truncIntervalAB q b A B).card
      ≤ (Finset.Icc (elemBlockIdx q b A.maxSupp - obsDist A B)
          (elemBlockIdx q b B.minSupp + obsDist A B)).card := Finset.card_filter_le _ _
    _ = elemBlockIdx q b B.minSupp + obsDist A B + 1 -
          (elemBlockIdx q b A.maxSupp - obsDist A B) := Nat.card_Icc _ _
    _ ≤ 3 * obsDist A B + 1 := by omega

/-- `(A, B)`-tailored truncated cylinder wavefunction `Ψ_{b,N}^{(I_{AB}, l)}` with custom
truncation length `l`. -/
@[expose] def cylWavefnABWith (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (A B : LocalObs) (l : ℕ) : CylSectorSpace q γ N :=
  cylTruncWavefn q γ b (truncIntervalAB q b A B) l

/-- Definitional unfolding of `cylWavefnABWith`. -/
theorem cylWavefnABWith_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (A B : LocalObs) (l : ℕ) :
    cylWavefnABWith q γ b A B l = cylTruncWavefn q γ b (truncIntervalAB q b A B) l := rfl

/-- Canonical `(A, B)`-tailored truncated cylinder wavefunction `Ψ_{b,N}^{(AB)}`
(`l_{AB} = d_{AB}/3`,
`FQHS_as_MPS_Arxiv.tex`, line 1742). -/
@[expose] def cylWavefnAB (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (A B : LocalObs) : CylSectorSpace q γ N :=
  cylWavefnABWith q γ b A B (obsDist A B / 3)

/-- Definitional unfolding of `cylWavefnAB`. -/
theorem cylWavefnAB_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N)
    (A B : LocalObs) :
    cylWavefnAB q γ b A B = cylWavefnABWith q γ b A B (obsDist A B / 3) := rfl

/-- Corollary 4.3 (`cor:difference norm truncation`, `FQHS_as_MPS_Arxiv.tex`, lines 1746--1751):
for `1 ≤ q` and `0 < C_q(γ)`, there exists `C > 0` depending only on `q` and `γ` such that for all
`A, B ∈ 𝓞_loc` with `A.maxSupp < B.minSupp` and all roots `(N, b)`,
`‖Ψ_{b,N} - Ψ_{b,N}^{(AB)}‖ ≤ C * d_{AB}^{3/2} * exp(-C_q(γ) d_{AB} / 6) * ‖Ψ_{b,N}‖`. -/
theorem norm_cylWavefn_sub_cylWavefnAB_le {q : ℕ} (hq : 1 ≤ q) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) :
    ∃ C > 0, ∀ {N : ℕ} (b : OrdPartition N) {A B : LocalObs}, A.maxSupp < B.minSupp →
      ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ≤
        C * (obsDist A B : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-cylDecayRate q γ * (obsDist A B : ℝ) / 6) * ‖cylWavefn q γ b‖ := by
  let C := max (Real.exp (cylDecayRate q γ / 3))
    (Real.sqrt 3 / (1 - Real.exp (-cylDecayRate q γ)) * 2 * Real.sqrt 2 *
      Real.exp (cylDecayRate q γ / 3))
  have h1r : 0 < 1 - Real.exp (-cylDecayRate q γ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  refine ⟨C, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), ?_⟩
  intro N b A B hsep
  set d := obsDist A B
  have hd_pos : 1 ≤ d := by
    have hd_eq := obsDist_eq_sub_of_maxSupp_lt_minSupp hsep; omega
  have hdR_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hrpow_eq : (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]
    congr 1; norm_num
  by_cases hd3 : 3 ≤ d
  · set l := d / 3
    have hl1 : 1 ≤ l := by omega
    have hl_le : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d 3
    have hd_le_3l : (d : ℝ) ≤ 3 * (l : ℝ) + 2 := by
      have hnat : d ≤ 3 * l + 2 := by omega
      exact_mod_cast hnat
    have hcard : ((truncIntervalAB q b A B).card : ℝ) ≤ 4 * (d : ℝ) := by
      have hc := card_truncIntervalAB_le hq b hsep
      have hc' : (truncIntervalAB q b A B).card ≤ 4 * d := by omega
      exact_mod_cast hc'
    have hsqrt_I : Real.sqrt ((truncIntervalAB q b A B).card : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      calc Real.sqrt ((truncIntervalAB q b A B).card : ℝ)
          ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt hcard
        _ = 2 * Real.sqrt (d : ℝ) := by
            have hs4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [Real.sqrt_mul (by norm_num), hs4]
    have hsqrt_l : Real.sqrt ((l : ℝ) ^ 2 + 1) ≤ Real.sqrt 2 * (d : ℝ) := by
      have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
      have h1 : (l : ℝ) ^ 2 + 1 ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt ((l : ℝ) ^ 2 + 1)
          ≤ Real.sqrt (2 * (d : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 2 * (d : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hexp_l : Real.exp (-cylDecayRate q γ * (l : ℝ) / 2) ≤
        Real.exp (cylDecayRate q γ / 3) * Real.exp (-cylDecayRate q γ * (d : ℝ) / 6) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith
    have h41 := norm_cylWavefn_sub_trunc_le hq hl1 hγ b (truncIntervalAB q b A B)
    refine h41.trans ?_
    have hC2 : Real.sqrt 3 / (1 - Real.exp (-cylDecayRate q γ)) * 2 * Real.sqrt 2 *
        Real.exp (cylDecayRate q γ / 3) ≤ C := le_max_right _ _
    calc Real.sqrt 3 / (1 - Real.exp (-cylDecayRate q γ)) *
            Real.sqrt ((truncIntervalAB q b A B).card : ℝ) * Real.sqrt ((l : ℝ) ^ 2 + 1) *
            Real.exp (-cylDecayRate q γ * (l : ℝ) / 2) * ‖cylWavefn q γ b‖
        ≤ Real.sqrt 3 / (1 - Real.exp (-cylDecayRate q γ)) *
            (2 * Real.sqrt (d : ℝ)) * (Real.sqrt 2 * (d : ℝ)) *
            (Real.exp (cylDecayRate q γ / 3) * Real.exp (-cylDecayRate q γ * (d : ℝ) / 6)) *
            ‖cylWavefn q γ b‖ := by
          gcongr
      _ = (Real.sqrt 3 / (1 - Real.exp (-cylDecayRate q γ)) * 2 * Real.sqrt 2 *
            Real.exp (cylDecayRate q γ / 3)) * ((d : ℝ) * Real.sqrt (d : ℝ)) *
            Real.exp (-cylDecayRate q γ * (d : ℝ) / 6) * ‖cylWavefn q γ b‖ := by ring
      _ ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) *
            Real.exp (-cylDecayRate q γ * (d : ℝ) / 6) * ‖cylWavefn q γ b‖ := by
          rw [hrpow_eq]; gcongr
  · -- Small-distance regime `1 ≤ d ≤ 2`: orthogonal projection gives `‖Ψ - Ψ^{(AB)}‖ ≤ ‖Ψ‖`.
    have hd_le2 : (d : ℝ) ≤ 2 := by exact_mod_cast (by omega : d ≤ 2)
    have hsub_le : ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ≤ ‖cylWavefn q γ b‖ := by
      classical
      have hsq : ‖cylWavefn q γ b - cylWavefnAB q γ b A B‖ ^ 2 ≤ ‖cylWavefn q γ b‖ ^ 2 := by
        have heq : cylWavefn q γ b - cylWavefnAB q γ b A B =
            ∑ seg ∈ Finset.univ.filter
                (fun seg : Segmentation _ ↦ ¬ isTruncSeg q b (truncIntervalAB q b A B) (d / 3) seg),
              cylSegWavefn q γ b seg := by
          rw [cylWavefnAB, cylWavefnABWith, cylTruncWavefn_def, cylWavefn_eq_sum_segWavefn hq γ b,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (isTruncSeg q b (truncIntervalAB q b A B) (d / 3)),
            add_sub_cancel_left]
        rw [heq, norm_sq_sum_orthogonal_finset _ _
          (fun _ _ _ _ hne ↦ inner_cylSegWavefn_of_ne hq γ b hne),
          norm_sq_cylWavefn_eq_sum_segWavefn hq γ b]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      nlinarith [norm_nonneg (cylWavefn q γ b - cylWavefnAB q γ b A B),
        norm_nonneg (cylWavefn q γ b)]
    have hge1 : 1 ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) *
        Real.exp (-cylDecayRate q γ * (d : ℝ) / 6) := by
      have hC1 : Real.exp (cylDecayRate q γ / 3) ≤ C := le_max_left _ _
      have hrp1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.one_le_rpow hdR_ge1 (by norm_num)
      have hexp1 : 1 ≤ Real.exp (cylDecayRate q γ / 3) *
          Real.exp (-cylDecayRate q γ * (d : ℝ) / 6) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      calc (1 : ℝ) ≤ Real.exp (cylDecayRate q γ / 3) * 1 *
              Real.exp (-cylDecayRate q γ * (d : ℝ) / 6) := by linarith
        _ ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (-cylDecayRate q γ * (d : ℝ) / 6) := by
            gcongr
    exact hsub_le.trans (le_mul_of_one_le_left (norm_nonneg _) hge1)

end TailoredTruncationAB

/-! ### 5. Erratum Counterexample to Two-Sided `eq:longblockfactor` (`L1858`) -/

section LongBlockErratum

private lemma wCoeff_two_zero_pair_ones :
    wCoeff 2 (0 : OrdPartition 2) ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩ = -2 := by
  let lam11 : OrdPartition 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩
  have hms0 : monomialSymm 2 ℂ (0 : OrdPartition 2) = 1 := by
    have h := occFact_smul_monomialSymm 2 ℂ (0 : OrdPartition 2)
    have hocc : (0 : OrdPartition 2).occFact = 2 := by
      have hle : ∀ i : Fin 2, (0 : OrdPartition 2) i ≤ 0 := fun _ ↦ le_rfl
      rw [(0 : OrdPartition 2).occFact_eq_prod_of_le hle, Finset.prod_range_one]
      have hc : (0 : OrdPartition 2).occ 0 = 2 := by decide
      rw [hc]; rfl
    have hsum : (∑ σ : Equiv.Perm (Fin 2),
        ∏ j : Fin 2, (MvPolynomial.X (σ j) : MvPolynomial (Fin 2) ℂ) ^ (0 : OrdPartition 2) j) =
        (2 : ℂ) • (1 : MvPolynomial (Fin 2) ℂ) := by
      simp [Fintype.card_perm, Algebra.smul_def, map_ofNat]
    rw [hocc, hsum] at h
    exact smul_right_injective (MvPolynomial (Fin 2) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h
  have hvand := congrArg (MvPolynomial.aeval (![1, 2] : Fin 2 → ℂ))
    (monomialSymm_mul_vandermonde_eq_mps_partitions 2 2 0)
  rw [map_mul, hms0, map_one, one_mul] at hvand
  have hlhs : MvPolynomial.aeval (![1, 2] : Fin 2 → ℂ)
      (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i,
        ((MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) - MvPolynomial.X j) ^ 2) = 1 := by
    rw [Fin.prod_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_empty]; norm_num
  let rPart : { lam : OrdPartition 2 // lam ⪯ rootPart 2 2 0 } := ⟨rootPart 2 2 0, domLE_refl _⟩
  have hdom11 : lam11 ⪯ rootPart 2 2 0 := by
    refine ⟨by simp [OrdPartition.weight_def, Fin.sum_univ_two, rootPart_apply, lam11], fun k ↦ ?_⟩
    fin_cases k <;> decide
  let lPart : { lam : OrdPartition 2 // lam ⪯ rootPart 2 2 0 } := ⟨lam11, hdom11⟩
  have hne_rl : rPart ≠ lPart := fun h ↦ by
    have h0 := congrArg (fun x : { lam : OrdPartition 2 // _ } ↦ x.1 0) h
    simp [rPart, lPart, rootPart_apply, lam11] at h0
  have huniv : (Finset.univ : Finset { lam : OrdPartition 2 // lam ⪯ rootPart 2 2 0 }) =
      {rPart, lPart} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hwt : x.1 0 + x.1 1 = 2 := by
      simpa [OrdPartition.weight_def, Fin.sum_univ_two, rootPart_apply] using x.2.1
    have hm : x.1 0 ≤ x.1 1 := x.1.monotone (by decide : (0 : Fin 2) ≤ 1)
    rcases (by omega : x.1 0 = 0 ∨ x.1 0 = 1) with h0 | h1
    · left; refine Subtype.ext (OrdPartition.ext (funext fun i ↦ ?_))
      fin_cases i <;> [exact h0; (change x.1 1 = 2 * 1 + 0; omega)]
    · right; refine Subtype.ext (OrdPartition.ext (funext fun i ↦ ?_))
      fin_cases i <;> [exact h1; (change x.1 1 = 1; omega)]
  have huniv_perm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (by omega : (σ 0).1 = 0 ∨ (σ 0).1 = 1) with h0 | h0
    · left; refine Equiv.ext fun i ↦ Fin.ext ?_
      fin_cases i
      · exact h0
      · have hne : (σ 1).1 ≠ (σ 0).1 := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
        change (σ 1).1 = 1; omega
    · right; refine Equiv.ext fun i ↦ Fin.ext ?_
      fin_cases i
      · exact h0
      · have hne : (σ 1).1 ≠ (σ 0).1 := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
        change (σ 1).1 = 0; omega
  have hocc_r : rPart.1.occFact = 1 :=
    (rootPart 2 2 0).occFact_eq_one_of_strictMono (rootPart_strictMono (by decide) 0)
  have hocc_l : lam11.occFact = 2 := by
    have hle : ∀ i : Fin 2, lam11 i ≤ 1 := fun _ ↦ le_rfl
    rw [lam11.occFact_eq_prod_of_le hle, Finset.prod_range_succ, Finset.prod_range_one]
    have hc0 : lam11.occ 0 = 0 := by decide
    have hc1 : lam11.occ 1 = 2 := by decide
    rw [hc0, hc1]; rfl
  rw [hlhs, map_smul, map_sum, huniv, Finset.sum_pair hne_rl] at hvand
  have hrhs : (-1 : ℂ) ^ (2 * (2 * (2 - 1) / 2)) •
      ((MvPolynomial.aeval (![1, 2] : Fin 2 → ℂ))
        ((wCoeff 2 0 rPart.1 / (rPart.1.occFact : ℂ)) •
          ∑ σ : Equiv.Perm (Fin 2), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2) •
            ∏ j : Fin 2, (MvPolynomial.X (σ j) : MvPolynomial (Fin 2) ℂ) ^ rPart.1 j) +
       (MvPolynomial.aeval (![1, 2] : Fin 2 → ℂ))
        ((wCoeff 2 0 lPart.1 / (lPart.1.occFact : ℂ)) •
          ∑ σ : Equiv.Perm (Fin 2), (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2) •
            ∏ j : Fin 2, (MvPolynomial.X (σ j) : MvPolynomial (Fin 2) ℂ) ^ lPart.1 j)) =
      5 + 2 * wCoeff 2 0 lam11 := by
    have hocc : (rootPart 2 2 0).occFact = 1 := hocc_r
    dsimp only [rPart, lPart]
    simp only [map_smul, smul_eq_mul, wCoeff_rootPart, hocc, hocc_l, Nat.cast_one,
      Nat.cast_ofNat, div_one, one_mul, huniv_perm2,
      Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    have hz00 : (0 : OrdPartition 2).toFun 0 = 0 := rfl
    have hz01 : (0 : OrdPartition 2).toFun 1 = 0 := rfl
    simp only [map_add, map_smul, smul_eq_mul, Fin.prod_univ_two, rootPart_apply, lam11,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Equiv.Perm.sign_one,
      Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
      map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hz00, hz01]
    norm_num; ring
  rw [hrhs] at hvand
  exact eq_of_sub_eq_zero (by linear_combination -hvand / 2)

/-- Single-orbital number observable `c_x^* c_x` as a `LocalObs` supported on `{x}`. -/
@[expose] def LocalObs.ofOrbital (x : ℕ) : LocalObs where
  createList := [x]
  annihilList := [x]
  createList_ne_nil := List.cons_ne_nil _ _
  annihilList_ne_nil := List.cons_ne_nil _ _

@[simp] theorem LocalObs.ofOrbital_supp (x : ℕ) : (LocalObs.ofOrbital x).supp = {x} := by
  simp [LocalObs.supp_def, LocalObs.ofOrbital]

@[simp] theorem LocalObs.ofOrbital_minSupp (x : ℕ) : (LocalObs.ofOrbital x).minSupp = x := by
  simp [LocalObs.minSupp_def]

@[simp] theorem LocalObs.ofOrbital_maxSupp (x : ℕ) : (LocalObs.ofOrbital x).maxSupp = x := by
  simp [LocalObs.maxSupp_def]

/-- Explicit counterexample to the literal two-sided three-factor formula `eq:longblockfactor`
(`FQHS_as_MPS_Arxiv.tex`, line 1858): at `q = 2, N = 3, b = (0, 100, 100)` with
`A = c_0^* c_0`, `B = c_{105}^* c_{105}` (`d_{AB} = 105`, `l_{AB} = 35`), elementary block `1`
(`[2, 104)`, 1-indexed `M = 2`) has length `102 ≥ 35`, yet `Ψ_{b, 3}^{(AB)}` has nonzero overlap
with `Φ_{(0, 103, 103)}` (`canonicalSeg = [1, 2]`), whereas any three-factor state
`(u₁ ⊙ Ψ̂_{b[1,2)}) ⊙ u₃` has zero overlap with `Φ_{(0, 103, 103)}`! -/
theorem erratum_longblockfactor_two_sided_counterexample (γ : ℝ) [Fact (0 < γ)] :
    let b : OrdPartition 3 :=
      ⟨fun i ↦ if i.1 = 0 then 0 else 100, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all⟩
    let A := LocalObs.ofOrbital 0
    let B := LocalObs.ofOrbital 105
    let lam : SectorPart 2 3 :=
      ⟨⟨fun i ↦ if i.1 = 0 then 0 else 103, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all⟩, fun hodd ↦ absurd hodd (by decide)⟩
    obsDist A B = 105 ∧
      obsDist A B / 3 ≤ elemBound 2 b 2 - elemBound 2 b 1 ∧
      ⟪cylSectorOrbital 2 γ 3 lam, cylWavefnAB 2 γ b A B⟫_ℂ ≠ 0 ∧
      ∀ (u₁ u₃ : CylSectorSpace 2 γ 1),
        (∀ mu₁ : SectorPart 2 1,
          ⟪cylSectorOrbital 2 γ 1 mu₁, u₁⟫_ℂ ≠ 0 → ∀ i : Fin 1, mu₁.1 i < 2) →
        ⟪cylSectorOrbital 2 γ 3 lam,
          cylOdot 2 γ (voidSegment b 0 2 (by decide))
            (cylOdot 2 γ (voidSegment b 0 1 (by decide)) u₁
              (cylIrredWavefn 2 γ (voidSegment b 1 2 (by decide))))
            u₃⟫_ℂ = 0 := by
  intro b A B lam
  have hd : obsDist A B = 105 := by
    have hsep : A.maxSupp < B.minSupp := by simp [A, B]
    rw [obsDist_eq_sub_of_maxSupp_lt_minSupp hsep]; simp [A, B]
  have hlong : obsDist A B / 3 ≤ elemBound 2 b 2 - elemBound 2 b 1 := by
    rw [hd, elemBound_of_pos_le 2 b (by decide) (by decide),
      elemBound_of_pos_le 2 b (by decide) (by decide)]
    simp [b]
  refine ⟨hd, hlong, ?_, ?_⟩
  · -- Show `⟪Φ_lam, Ψ_{b,3}^{(AB)}⟫ = cylCoeff 2 γ b lam.1 ≠ 0` via `seg₁₂ = [1, 2]`.
    let seg₁₂ : Segmentation 3 :=
      ⟨[1, 2], fun m hm ↦ by simp at hm; omega, by decide⟩
    have hdom : lam.1 ⪯ rootPart 2 3 b := by
      refine ⟨by simp [OrdPartition.weight_def, Fin.sum_univ_three, lam, b, rootPart_apply],
        fun k ↦ ?_⟩
      fin_cases k <;> decide
    let b₁ : OrdPartition 1 := 0
    let b₂ : OrdPartition 2 := ⟨fun _ ↦ 100, fun _ _ _ ↦ le_rfl⟩
    let nu₁ : OrdPartition 1 := 0
    let nu₂ : OrdPartition 2 := ⟨fun _ ↦ 101, fun _ _ _ ↦ le_rfl⟩
    have hnu₁_eq : nu₁ = rootPart 2 1 b₁ := by ext i; fin_cases i; rfl
    have hdom₁ : nu₁ ⪯ rootPart 2 1 b₁ := hnu₁_eq ▸ domLE_refl _
    have hb_cat : b = (bConcat b₁ b₂).cast (by decide : 1 + 2 = 3) := by
      ext k; fin_cases k <;>
        simp [b, b₁, b₂, bConcat_apply_lt, bConcat_apply_ge, OrdPartition.lastVal_of_pos]
    have hlam_cat : lam.1 =
        (partConcat 2 b₁ nu₁ nu₂ hdom₁).cast (by decide : 1 + 2 = 3) := by
      ext k; fin_cases k <;>
        simp [lam, b₁, nu₁, nu₂, partConcat_apply_lt, partConcat_apply_ge,
          OrdPartition.lastVal_of_pos]
    have hdom₂ : nu₂ ⪯ rootPart 2 2 b₂ := by
      refine ⟨by simp [OrdPartition.weight_def, Fin.sum_univ_two, nu₂, b₂, rootPart_apply],
        fun k ↦ ?_⟩
      fin_cases k <;> decide
    have hirr₂ : isIrreducible 2 b₂ nu₂ := by
      intro s hren
      have hs1 := hren.1; have hs2 := hren.2.1
      obtain rfl : s = 1 := by omega
      have hpre := (hasRenewalAt_iff_prefixSum_eq hdom₂ le_rfl (by decide : 1 < 2)).mp hren
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} := by
        ext j; fin_cases j <;> simp
      rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at hpre
      simp [nu₂, b₂, rootPart_apply] at hpre
    have hd_lam : IrredDecomp 2 b lam.1 [1, 2] :=
      IrredDecomp.cons (by decide : 1 + 2 = 3) le_rfl (by decide) b lam.1 b₁ nu₁ b₂ nu₂
        hdom₁ (fun s ⟨hs1, hs1', _⟩ ↦ by omega) hb_cat hlam_cat
        (IrredDecomp.single (by decide) b₂ nu₂ hdom₂ hirr₂)
    have hcan : seg₁₂ = canonicalSeg 2 (by decide) b hdom :=
      (irredDecomp_iff_eq_canonicalSeg (by decide) hdom seg₁₂).mp hd_lam
    have htrunc : isTruncSeg 2 b (truncIntervalAB 2 b A B) (obsDist A B / 3) seg₁₂ := by
      intro x hx
      rw [hd]
      by_cases hx3 : x < 3
      · rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
        · let sp₀ : MonomerSplit 3 0 :=
            { M₁ := 0, M₂ := 1, M₃ := 2, sum_eq := rfl, M₂_pos := le_rfl,
              le_idx := le_rfl, idx_lt := one_pos, leftSeg := Segmentation.empty,
              rightSeg := Segmentation.single 2 (by decide) }
          have hsp₀ : sp₀.toSeg = seg₁₂ := Segmentation.ext rfl
          rw [← hsp₀, monomerActiveLen_toSeg 2 (by decide) b sp₀,
            irredSegLen_voidSegment 2 b (by decide) (by decide)]
          simp [sp₀]
        · let sp₁ : MonomerSplit 3 1 :=
            { M₁ := 1, M₂ := 2, M₃ := 0, sum_eq := rfl, M₂_pos := by decide,
              le_idx := le_rfl, idx_lt := by decide,
              leftSeg := Segmentation.single 1 le_rfl, rightSeg := Segmentation.empty }
          have hsp₁ : sp₁.toSeg = seg₁₂ := Segmentation.ext rfl
          rw [← hsp₁, monomerActiveLen_toSeg 2 (by decide) b sp₁,
            irredSegLen_voidSegment 2 b (by decide) (by decide),
            elemBound_of_pos_le 2 b (by decide) (by decide),
            elemBound_of_pos_le 2 b (by decide) (by decide)]
          simp [sp₁, b]
        · let sp₂ : MonomerSplit 3 2 :=
            { M₁ := 1, M₂ := 2, M₃ := 0, sum_eq := rfl, M₂_pos := by decide,
              le_idx := by decide, idx_lt := by decide,
              leftSeg := Segmentation.single 1 le_rfl, rightSeg := Segmentation.empty }
          have hsp₂ : sp₂.toSeg = seg₁₂ := Segmentation.ext rfl
          rw [← hsp₂, monomerActiveLen_toSeg 2 (by decide) b sp₂,
            irredSegLen_voidSegment 2 b (by decide) (by decide),
            elemBound_of_pos_le 2 b (by decide) (by decide),
            elemBound_of_pos_le 2 b (by decide) (by decide)]
          simp [sp₂, b]
      · simp [monomerActiveLen_def, hx3]
    classical
    rw [cylWavefnAB, cylWavefnABWith, cylTruncWavefn_def, inner_sum,
      Finset.sum_eq_single seg₁₂
        (fun seg _ hne ↦ by
          rw [inner_cylSectorOrbital_cylSegWavefn (by decide) (by decide),
            dite_eq_left_of_eq_true (eq_true hdom),
            ite_eq_right_iff.mpr fun h ↦ absurd (h.trans hcan.symm) hne])
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrunc⟩) hnot),
      inner_cylSectorOrbital_cylSegWavefn (by decide) (by decide)]
    simp only [hdom, ↓reduceDIte, hcan, ↓reduceIte]
    have hc_eq : cylCoeff 2 γ b lam.1 = cylCoeff 2 γ (bConcat b₁ b₂)
        (partConcat 2 b₁ nu₁ nu₂ hdom₁) := by
      have hce : ∀ {M K : ℕ} (h : M = K) (p q0 : OrdPartition M),
          cylCoeff 2 γ (p.cast h) (q0.cast h) = cylCoeff 2 γ p q0 := by
        intro M K h p q0; subst h
        have hp : p.cast rfl = p := by ext i; rfl
        have hq0 : q0.cast rfl = q0 := by ext i; rfl
        rw [hp, hq0]
      rw [hb_cat, hlam_cat, hce]
    rw [hc_eq, cylCoeff_partConcat (by decide) γ b₁ b₂ nu₁ nu₂ hdom₁ hdom₂]
    have hc1 : cylCoeff 2 γ b₁ nu₁ = 1 := hnu₁_eq ▸ cylCoeff_rootPart (by decide) γ b₁
    rw [hc1, one_mul, cylCoeff_def, div_ne_zero_iff]
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (by rw [cylGeomWeight_def]; positivity)) ?_,
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr nu₂.occFact_pos)).ne'⟩
    have hocc_b2 : b₂.occFact = (0 : OrdPartition 2).occFact := by
      have h1 : ∀ i : Fin 2, b₂ i ≤ 100 := fun _ ↦ le_rfl
      have h2 : ∀ i : Fin 2, (0 : OrdPartition 2) i ≤ 0 := fun _ ↦ le_rfl
      rw [b₂.occFact_eq_prod_of_le h1, (0 : OrdPartition 2).occFact_eq_prod_of_le h2,
        Finset.prod_range_succ, Finset.prod_range_one]
      have hlow : ∏ j ∈ Finset.range 100, Nat.factorial (b₂.occ j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hj100 : j < 100 := Finset.mem_range.mp hj
          have h0 : b₂.occ j = 0 := by
            rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _; dsimp [b₂]; omega
          rw [h0, Nat.factorial_zero]
      have hc100 : b₂.occ 100 = 2 := by decide
      have hc0 : (0 : OrdPartition 2).occ 0 = 2 := by decide
      rw [hlow, one_mul, hc100, hc0]
    have hw_eq : wCoeff 2 b₂ nu₂ =
        wCoeff 2 (0 : OrdPartition 2) ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩ := by
      rw [wCoeff_def, wCoeff_def, hocc_b2]
      have hsum_eq :
          (∑ τ : Equiv.Perm (Fin 2),
            ⟪fockVac, toFock (wProdWith 2 2 (fun j ↦ (nu₂ j : ℤ))
              (fun j ↦ (b₂ (τ j) : ℤ)) coreVac)⟫_ℂ) =
          ∑ τ : Equiv.Perm (Fin 2),
            ⟪fockVac, toFock (wProdWith 2 2 (fun _ ↦ (1 : ℤ))
              (fun j ↦ (((0 : OrdPartition 2) (τ j) : ℕ) : ℤ)) coreVac)⟫_ℂ := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [wProdWith_def, wProdWith_def]
        have hfn : (fun j : Fin 2 ↦ (nu₂ j : ℤ) - (b₂ (τ j) : ℤ)) =
            fun j : Fin 2 ↦ (1 : ℤ) - (((0 : OrdPartition 2) (τ j) : ℕ) : ℤ) :=
          funext fun _ ↦ rfl
        rw [hfn]
      exact congrArg ((1 / ((0 : OrdPartition 2).occFact : ℂ)) * ·) hsum_eq
    rw [hw_eq, wCoeff_two_zero_pair_ones]
    norm_num
  · intro u₁ u₃ hu₁
    by_contra hne_in
    let vb₁₂ := voidSegment b 0 2 (by decide)
    have h12_lt : ∀ mu : SectorPart 2 (1 + 1),
        ⟪cylSectorOrbital 2 γ (1 + 1) mu,
          cylOdot 2 γ (voidSegment b 0 1 (by decide)) u₁
            (cylIrredWavefn 2 γ (voidSegment b 1 2 (by decide)))⟫_ℂ ≠ 0 →
        ∀ i : Fin 2, mu.1 i < 2 * 2 + vb₁₂.lastVal := by
      intro mu hmu i
      have hu₁' : ∀ mu₁ : SectorPart 2 1,
          ⟪cylSectorOrbital 2 γ 1 mu₁, u₁⟫_ℂ ≠ 0 →
          ∀ j : Fin 1, mu₁.1 j < 2 * 1 + (voidSegment b 0 1 (by decide)).lastVal := by
        intro mu₁ h1 j
        have hl0 : (voidSegment b 0 1 (by decide)).lastVal = 0 := by
          rw [OrdPartition.lastVal_of_pos _ one_pos]; simp [voidSegment_apply, b]
        rw [hl0]; simpa using hu₁ mu₁ h1 j
      obtain ⟨m₁, m₂, hle, hm₁, hm₂, hmu_eq⟩ :=
        cylOdot_active_orbital_split γ (voidSegment b 0 1 (by decide)) u₁ _ hu₁' mu hmu
      have hl_vb12 : vb₁₂.lastVal = 100 := by
        rw [OrdPartition.lastVal_of_pos _ (by decide)]; simp [vb₁₂, voidSegment_apply, b]
      have hl_vb01 : (voidSegment b 0 1 (by decide)).lastVal = 0 := by
        rw [OrdPartition.lastVal_of_pos _ one_pos]; simp [voidSegment_apply, b]
      have hm₂_lt := cylIrredWavefn_orbital_lt (by decide) γ (voidSegment b 1 2 (by decide))
        m₂ hm₂ 0
      have hl_vb12_seg : (voidSegment b 1 2 (by decide)).lastVal = 100 := by
        rw [OrdPartition.lastVal_of_pos _ one_pos]; simp [voidSegment_apply, b]
      rw [hl_vb12_seg] at hm₂_lt
      rw [hl_vb12]
      fin_cases i
      · dsimp only
        have h0 := congrArg (fun p : OrdPartition 2 ↦ p ⟨0, by decide⟩) hmu_eq
        rw [concatOrd_apply_lt _ _ _ (by decide : (⟨0, by decide⟩ : Fin (1 + 1)).1 < 1)] at h0
        have hm1_lt := hu₁ m₁ hm₁ ⟨0, by decide⟩
        rw [h0]; dsimp only at hm1_lt ⊢; omega
      · dsimp only
        have h1 := congrArg (fun p : OrdPartition 2 ↦ p ⟨1, by decide⟩) hmu_eq
        rw [concatOrd_apply_ge _ _ _ (by decide : 1 ≤ (⟨1, by decide⟩ : Fin (1 + 1)).1),
          shiftOrdPart_apply, hl_vb01] at h1
        have hm2_0 : m₂.1 ⟨(⟨1, by decide⟩ : Fin (1 + 1)).1 - 1, by decide⟩ = m₂.1 0 := rfl
        rw [h1, hm2_0]; omega
    obtain ⟨mu₁₂, mu₃, _, _, _, hlam_eq⟩ :=
      cylOdot_active_orbital_split γ vb₁₂ _ u₃ h12_lt lam hne_in
    have h2 := congrArg (fun p : OrdPartition 3 ↦ p 2) hlam_eq
    rw [concatOrd_apply_ge _ _ _ (by decide : 2 ≤ (2 : Fin 3).1), shiftOrdPart_apply] at h2
    have hl_vb12 : vb₁₂.lastVal = 100 := by
      rw [OrdPartition.lastVal_of_pos _ (by decide)]; simp [vb₁₂, voidSegment_apply, b]
    rw [hl_vb12] at h2
    have hlam2 : lam.1 2 = 103 := rfl
    rw [hlam2] at h2; omega

end LongBlockErratum

end Papers.arxiv_2601_12165

end
