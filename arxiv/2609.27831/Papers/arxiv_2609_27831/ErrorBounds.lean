module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomonori Kouya,
"Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel AMX-INT8
and Arm SVE2-i8mm", arXiv:2609.27831 (2026-08-19), https://arxiv.org/abs/2609.27831.
Original paper copyright (c) 2026 Tomonori Kouya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2609_27831.Defs
public import Papers.arxiv_2609_27831.ModuliConfig

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Exact Recovery, Forward Rounding Error, and Conservative CRT Reduction

This module formalizes under standard Lean axioms the end-to-end correctness and accuracy
theorems for the five-stage Ozaki Scheme II matrix multiplication pipeline from Tomonori Kouya,
*Ozaki Scheme II Is Fast on CPUs Too: Multiple-Precision Matrix Multiplication on Intel AMX-INT8
and Arm SVE2-i8mm* (`arXiv:2609.27831`, Sections 2.2, 4.2–4.4, and 7.7):

1. **End-to-end RNS/CRT exactness**:
   - `ozakiIIGemm_eq_rescaleAndRound_exactIntMatMul` and
     `ozakiIIGemmDefault_eq_rescaleAndRound_exactIntMatMul`: whenever `m : Fin L → ℕ` consists of
     positive pairwise coprime moduli satisfying `2 * K * 2 ^ (2 * t) < Int.rnsProd m`, Stages
     (2)–(4) recover `exactIntMatMul t e f A B` with zero modular or CRT error, reducing
     `ozakiIIGemm` to `rescaleAndRound p t e f (exactIntMatMul t e f A B)`.
   - `ozakiIIGemmDefault_amxModuliPool_eq` and `ozakiIIGemmDefault_fp64ModuliPool4096_eq`:
     end-to-end pipeline exactness on any Table 2 prefix (`2 ^ (2 * t + 14) < (pool.take L).prod`)
     at `K = 4096`.
   - `ozakiIIGemm_intCast_eq_mul`: when `A` and `B` are integer matrices bounded by `2 ^ t`,
     `K * 2 ^ (2 * t) ≤ 2 ^ p`, and `2 * K * 2 ^ (2 * t) < Int.rnsProd m`, `ozakiIIGemm` evaluates
     the exact integer matrix product `A0 * B0` without any rounding error.
2. **Forward quantization + rounding and sub-1-ULP accuracy**:
   - `abs_ozakiIIGemm_sub_mul_le_half_ulp` and `abs_ozakiIIGemmDefault_sub_mul_le`: entrywise
     forward error bounds combining final IEEE-754 precision-`p` rounding (`unitRoundoff p`) and
     `t`-bit shared-exponent quantization (`2 ^ (-t) + 2 ^ (-(2 * t + 2))`).
   - `abs_ozakiIIGemmDefault_sub_mul_defaultWidth_le`,
     `abs_ozakiIIGemmDefault_sub_mul_le_five_quarters_ulp`, and
     `abs_ozakiIIGemmDefault_sub_mul_lt_ulp_of_isBinaryFloat`: at internal width
     `t = ozakiInternalWidth p g K = p + g + ⌈log₂ K⌉` with `g ≥ 16`, the factor `K` cancels
     against `2 ^ (-t)`, yielding `≤ (5 / 4) * binadeUlp p ((A * B) i j)` unconditionally and
     `≤ (3 / 4) * binadeUlp p ((A * B) i j) < binadeUlp p ((A * B) i j)` whenever `(A * B) i j`
     lies on the precision-`p` binary grid (or stays at least `binadeUlp / 4` below its upper
     binade boundary) and no severe cancellation beyond 13 binades occurs.
3. **Conservative `α - 1` direct CRT reduction**:
   - `directCrtConservativeRem`, `directCrtConservativeReduce`,
     `directCrtConservativeRem_mem_Ico`, and `directCrtConservativeReduce_eq_directCrtRemExact`:
     given a quotient estimate `αhat` within `±1` of `Int.directCrtQuotExact m u`, the conservative
     remainder `R = S - (αhat - 1) * P` lies in `[0, 3 * P)` and at most two subtractions of `P`
     recover `Int.directCrtRemExact m u ∈ [0, P)` without multiple-precision division.

## Main declarations

- `Papers.arxiv_2609_27831.ozakiIIGemm_eq_rescaleAndRound_exactIntMatMul`,
  `Papers.arxiv_2609_27831.ozakiIIGemmDefault_eq_rescaleAndRound_exactIntMatMul`,
  `Papers.arxiv_2609_27831.ozakiIIGemmDefault_amxModuliPool_eq`,
  `Papers.arxiv_2609_27831.ozakiIIGemmDefault_fp64ModuliPool4096_eq`,
  `Papers.arxiv_2609_27831.ozakiIIGemm_intCast_eq_mul`.
- `Papers.arxiv_2609_27831.abs_ozakiIIGemm_sub_mul_le_half_ulp`,
  `Papers.arxiv_2609_27831.abs_ozakiIIGemmDefault_sub_mul_le`,
  `Papers.arxiv_2609_27831.abs_ozakiIIGemmDefault_sub_mul_defaultWidth_le`,
  `Papers.arxiv_2609_27831.abs_ozakiIIGemmDefault_sub_mul_le_five_quarters_ulp`,
  `Papers.arxiv_2609_27831.abs_ozakiIIGemmDefault_sub_mul_lt_ulp`,
  `Papers.arxiv_2609_27831.abs_ozakiIIGemmDefault_sub_mul_lt_ulp_of_isBinaryFloat`.
- `Papers.arxiv_2609_27831.directCrtConservativeRem`,
  `Papers.arxiv_2609_27831.directCrtConservativeReduce`,
  `Papers.arxiv_2609_27831.directCrtConservativeRem_mem_Ico`,
  `Papers.arxiv_2609_27831.directCrtConservativeReduce_eq_directCrtRemExact`.

## Source correspondence

- `paper_en.tex` (`arXiv:2609.27831`):
  -  (lines 163–179),  (lines 403–420),
     (lines 916–920): `abs_ozakiIIGemm_sub_mul_le_half_ulp`,
    `abs_ozakiIIGemmDefault_sub_mul_le`, `abs_ozakiIIGemmDefault_sub_mul_defaultWidth_le`,
    `abs_ozakiIIGemmDefault_sub_mul_le_five_quarters_ulp`,
    `abs_ozakiIIGemmDefault_sub_mul_lt_ulp`,
    `abs_ozakiIIGemmDefault_sub_mul_lt_ulp_of_isBinaryFloat`.
  -  (lines 424–432) and :
    `ozakiIIGemm_eq_rescaleAndRound_exactIntMatMul`,
    `ozakiIIGemmDefault_eq_rescaleAndRound_exactIntMatMul`,
    `ozakiIIGemmDefault_amxModuliPool_eq`, `ozakiIIGemmDefault_fp64ModuliPool4096_eq`,
    `ozakiIIGemm_intCast_eq_mul`.
  -  (lines 528–532): `directCrtConservativeRem`,
    `directCrtConservativeReduce`, `directCrtConservativeRem_mem_Ico`,
    `directCrtConservativeReduce_eq_directCrtRemExact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27831

open PaperLib

/-! ### 1. End-to-end RNS/CRT exactness of `ozakiIIGemm` and `ozakiIIGemmDefault` -/

section EndToEndExactness

/-- Under positive pairwise coprime moduli `m` satisfying `2 * K * 2 ^ (2 * t) < Int.rnsProd m`
and entry bounds `|A i k| ≤ 2 ^ e i`, `|B k j| ≤ 2 ^ f j`, Stages (2)–(4) recover
`exactIntMatMul t e f A B` without modular or CRT error, reducing `ozakiIIGemm` to
`rescaleAndRound p t e f (exactIntMatMul t e f A B)`. -/
theorem ozakiIIGemm_eq_rescaleAndRound_exactIntMatMul {I K J : Type*} [Fintype K]
    (p t : ℕ) {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    {e : I → ℤ} {f : J → ℤ} {A : Matrix I K ℝ} {B : Matrix K J ℝ}
    (ha : ∀ i k, |A i k| ≤ (2 : ℝ) ^ e i) (hb : ∀ k j, |B k j| ≤ (2 : ℝ) ^ f j)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * t) < Int.rnsProd m) :
    ozakiIIGemm p t m e f A B = rescaleAndRound p t e f (exactIntMatMul t e f A B) := by
  rw [ozakiIIGemm_def, exactIntMatMul_def]
  congr 1
  refine crtReconstructMatrix_residue_mul_eq hm hcop (quantizeRow t e A) (quantizeCol t f B) ?_
  intro i j
  have hmul : |exactIntMatMul t e f A B i j| ≤ (Fintype.card K : ℤ) * 2 ^ (2 * t) :=
    abs_exactIntMatMul_le (fun k ↦ ha i k) (fun k ↦ hb k j)
  rw [← exactIntMatMul_def]
  linarith

/-- Unconditional end-to-end RNS/CRT exactness of `ozakiIIGemmDefault` using the canonical MPFR
shared exponents `rowSharedExp A` and `colSharedExp B` whenever
`2 * K * 2 ^ (2 * t) < Int.rnsProd m`. -/
theorem ozakiIIGemmDefault_eq_rescaleAndRound_exactIntMatMul {I K J : Type*} [Fintype K]
    (p t : ℕ) {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * t) < Int.rnsProd m) :
    ozakiIIGemmDefault p t m A B =
      rescaleAndRound p t (rowSharedExp A) (colSharedExp B)
        (exactIntMatMul t (rowSharedExp A) (colSharedExp B) A B) := by
  rw [ozakiIIGemmDefault_def]
  exact ozakiIIGemm_eq_rescaleAndRound_exactIntMatMul p t hm hcop
    (fun i k ↦ abs_entry_le_zpow_rowSharedExp A i k)
    (fun k j ↦ abs_entry_le_zpow_colSharedExp B k j) hprod

private lemma pairwise_coprime_take_getElem {l : List ℕ} (hcop : l.Pairwise Nat.Coprime)
    {L : ℕ} (hL : L ≤ l.length) :
    Pairwise fun a b : Fin L ↦
      Nat.Coprime (l[a.val]'(lt_of_lt_of_le a.isLt hL)) (l[b.val]'(lt_of_lt_of_le b.isLt hL)) := by
  intro a b hab
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact List.pairwise_iff_getElem.mp hcop a.val b.val (lt_of_lt_of_le a.isLt hL)
      (lt_of_lt_of_le b.isLt hL) hlt
  · exact absurd (Fin.ext heq) hab
  · exact (List.pairwise_iff_getElem.mp hcop b.val a.val (lt_of_lt_of_le b.isLt hL)
      (lt_of_lt_of_le a.isLt hL) hgt).symm

private lemma rnsProd_take_getElem_eq {l : List ℕ} :
    ∀ {L : ℕ} (hL : L ≤ l.length),
      Int.rnsProd (fun ℓ : Fin L ↦ l[ℓ.val]'(lt_of_lt_of_le ℓ.isLt hL)) = (l.take L).prod
  | 0, _ => by simp [Int.rnsProd]
  | L + 1, hL => by
    have hL' : L ≤ l.length := Nat.le_of_succ_le hL
    unfold Int.rnsProd
    rw [Fin.prod_univ_castSucc]
    change Int.rnsProd (fun ℓ : Fin L ↦ l[ℓ.val]'(lt_of_lt_of_le ℓ.isLt hL')) * l[L]'hL =
      (l.take (L + 1)).prod
    rw [rnsProd_take_getElem_eq hL', List.take_succ_eq_append_getElem hL, List.prod_append,
      List.prod_singleton]

private lemma two_mul_4096_lt_rnsProd {L t P : ℕ} {m : Fin L → ℕ}
    (hprod_eq : Int.rnsProd m = P) (hP : 2 ^ (2 * t + 14) < P) :
    2 * (Fintype.card (Fin 4096) : ℤ) * 2 ^ (2 * t) < Int.rnsProd m := by
  rw [Fintype.card_fin, hprod_eq]
  have h13 : (2 : ℤ) * (4096 : ℕ) * 2 ^ (2 * t) = ((2 ^ (2 * t + 13) : ℕ) : ℤ) := by
    have h8192 : (8192 : ℤ) = (2 : ℤ) ^ 13 := by norm_num
    push_cast
    rw [pow_add, mul_comm ((2 : ℤ) ^ (2 * t)) ((2 : ℤ) ^ 13), ← h8192]
  have h13_lt : 2 ^ (2 * t + 13) < P :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hP
  have hP_int : ((2 ^ (2 * t + 13) : ℕ) : ℤ) < (P : ℤ) := by exact_mod_cast h13_lt
  linarith

/-- End-to-end exactness of `ozakiIIGemmDefault` over any Table 2 prefix `L ≤ 329` of
`amxModuliPool` at `K = 4096` whenever `2 ^ (2 * t + 14) < (amxModuliPool.take L).prod`. -/
theorem ozakiIIGemmDefault_amxModuliPool_eq {I J : Type*} {L : ℕ} (p t : ℕ)
    (hL : L ≤ amxModuliPool.length)
    (hprod : 2 ^ (2 * t + 14) < (amxModuliPool.take L).prod)
    (A : Matrix I (Fin 4096) ℝ) (B : Matrix (Fin 4096) J ℝ) :
    let m : Fin L → ℕ := fun ℓ ↦ amxModuliPool[ℓ.val]'(lt_of_lt_of_le ℓ.isLt hL)
    ozakiIIGemmDefault p t m A B =
      rescaleAndRound p t (rowSharedExp A) (colSharedExp B)
        (exactIntMatMul t (rowSharedExp A) (colSharedExp B) A B) := by
  intro m
  exact ozakiIIGemmDefault_eq_rescaleAndRound_exactIntMatMul p t
    (fun ℓ ↦ (amxModuliPool_pos_and_le _ (List.getElem_mem _)).1)
    (pairwise_coprime_take_getElem amxModuliPool_pairwise_coprime hL) A B
    (two_mul_4096_lt_rnsProd (rnsProd_take_getElem_eq hL) hprod)

/-- End-to-end exactness of `ozakiIIGemmDefault` over any Table 2 prefix `L ≤ 194` of
`fp64ModuliPool4096` at `K = 4096` whenever
`2 ^ (2 * t + 14) < (fp64ModuliPool4096.take L).prod`. -/
theorem ozakiIIGemmDefault_fp64ModuliPool4096_eq {I J : Type*} {L : ℕ} (p t : ℕ)
    (hL : L ≤ fp64ModuliPool4096.length)
    (hprod : 2 ^ (2 * t + 14) < (fp64ModuliPool4096.take L).prod)
    (A : Matrix I (Fin 4096) ℝ) (B : Matrix (Fin 4096) J ℝ) :
    let m : Fin L → ℕ := fun ℓ ↦ fp64ModuliPool4096[ℓ.val]'(lt_of_lt_of_le ℓ.isLt hL)
    ozakiIIGemmDefault p t m A B =
      rescaleAndRound p t (rowSharedExp A) (colSharedExp B)
        (exactIntMatMul t (rowSharedExp A) (colSharedExp B) A B) := by
  intro m
  refine ozakiIIGemmDefault_eq_rescaleAndRound_exactIntMatMul p t (fun ℓ ↦ ?_)
    (pairwise_coprime_take_getElem fp64ModuliPool4096_pairwise_coprime hL) A B
    (two_mul_4096_lt_rnsProd (rnsProd_take_getElem_eq hL) hprod)
  have hb := fp64ModuliPool4096_bounds _ (List.getElem_mem (lt_of_lt_of_le ℓ.isLt hL))
  omega

/-- Exact integer matrix multiplication regime: when `A` and `B` have integer entries bounded by
`2 ^ t`, shared exponents equal `t`, `1 ≤ p`, `K * 2 ^ (2 * t) ≤ 2 ^ p`, and
`2 * K * 2 ^ (2 * t) < Int.rnsProd m`, `ozakiIIGemm` computes `(A0 * B0)` with zero error. -/
theorem ozakiIIGemm_intCast_eq_mul {I K J : Type*} [Fintype K] {p t : ℕ} (hp : 1 ≤ p)
    {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (A0 : Matrix I K ℤ) (B0 : Matrix K J ℤ)
    (hA0 : ∀ i k, (A0 i k).natAbs ≤ 2 ^ t) (hB0 : ∀ k j, (B0 k j).natAbs ≤ 2 ^ t)
    (hp_fit : Fintype.card K * 2 ^ (2 * t) ≤ 2 ^ p)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * t) < Int.rnsProd m) :
    ozakiIIGemm p t m (fun _ ↦ (t : ℤ)) (fun _ ↦ (t : ℤ))
      (A0.map Int.cast) (B0.map Int.cast) = (A0 * B0).map Int.cast := by
  have ha : ∀ i k, |((A0.map Int.cast : Matrix I K ℝ) i k)| ≤ (2 : ℝ) ^ (t : ℤ) := by
    intro i k
    simp only [Matrix.map_apply, ← Int.cast_abs, Int.abs_eq_natAbs, zpow_natCast]
    exact_mod_cast hA0 i k
  have hb : ∀ k j, |((B0.map Int.cast : Matrix K J ℝ) k j)| ≤ (2 : ℝ) ^ (t : ℤ) := by
    intro k j
    simp only [Matrix.map_apply, ← Int.cast_abs, Int.abs_eq_natAbs, zpow_natCast]
    exact_mod_cast hB0 k j
  rw [ozakiIIGemm_eq_rescaleAndRound_exactIntMatMul p t hm hcop ha hb hprod]
  have hqA : quantizeRow t (fun _ : I ↦ (t : ℤ)) (A0.map Int.cast) = A0 := by
    ext i k
    simp only [quantizeRow_apply, Matrix.map_apply, FloatingPoint.intQuantize_def, sub_self,
      zpow_zero, mul_one, FloatingPoint.roundEven_intCast]
  have hqB : quantizeCol t (fun _ : J ↦ (t : ℤ)) (B0.map Int.cast) = B0 := by
    ext k j
    simp only [quantizeCol_apply, Matrix.map_apply, FloatingPoint.intQuantize_def, sub_self,
      zpow_zero, mul_one, FloatingPoint.roundEven_intCast]
  ext i j
  rw [rescaleAndRound_apply, exactIntMatMul_def, hqA, hqB, Matrix.map_apply]
  have hexp : (t : ℤ) + (t : ℤ) - 2 * (t : ℤ) = 0 := by ring
  rw [hexp, zpow_zero, mul_one]
  refine FloatingPoint.rnBinade_intCast_of_natAbs_le_two_pow hp ?_
  have habs : |(A0 * B0) i j| ≤ (Fintype.card K : ℤ) * 2 ^ (2 * t) := by
    have hmul : |exactIntMatMul t (fun _ : I ↦ (t : ℤ)) (fun _ : J ↦ (t : ℤ))
        (A0.map Int.cast) (B0.map Int.cast) i j| ≤ (Fintype.card K : ℤ) * 2 ^ (2 * t) :=
      abs_exactIntMatMul_le (ha i) (fun k ↦ hb k j)
    rw [exactIntMatMul_def, hqA, hqB] at hmul
    exact hmul
  rw [Int.abs_eq_natAbs] at habs
  exact le_trans (by exact_mod_cast habs) hp_fit

end EndToEndExactness

/-! ### 2. Forward quantization + IEEE-754 rescaling error and sub-1-ULP accuracy -/

section ForwardErrorBounds

private lemma sum_intQuantize_equivFin_symm (K : Type*) [Fintype K]
    (t : ℕ) (e f : ℤ) (a b : K → ℝ) :
    (∑ k : K, (FloatingPoint.intQuantize t e (a k) : ℝ) *
        (FloatingPoint.intQuantize t f (b k) : ℝ)) =
      ∑ idx : Fin (Fintype.card K),
        (FloatingPoint.intQuantize t e (a ((Fintype.equivFin K).symm idx)) : ℝ) *
          (FloatingPoint.intQuantize t f (b ((Fintype.equivFin K).symm idx)) : ℝ) :=
  (Fintype.sum_equiv (Fintype.equivFin K).symm _ _ (fun _ ↦ rfl)).symm

private lemma sum_mul_equivFin_symm (K : Type*) [Fintype K] (a b : K → ℝ) :
    (∑ k : K, a k * b k) =
      ∑ idx : Fin (Fintype.card K),
        a ((Fintype.equivFin K).symm idx) * b ((Fintype.equivFin K).symm idx) :=
  (Fintype.sum_equiv (Fintype.equivFin K).symm _ _ (fun _ ↦ rfl)).symm

private lemma abs_intQuantize_fintype_dot_sub_le {K : Type*} [Fintype K]
    {t : ℕ} {e f : ℤ} {a b : K → ℝ}
    (ha : ∀ k, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k, |b k| ≤ (2 : ℝ) ^ f) :
    |(∑ k : K, (FloatingPoint.intQuantize t e (a k) : ℝ) *
          (FloatingPoint.intQuantize t f (b k) : ℝ)) *
        (2 : ℝ) ^ (e + f - 2 * (t : ℤ)) - ∑ k : K, a k * b k| ≤
      (Fintype.card K : ℝ) * (2 : ℝ) ^ (e + f) *
        ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  rw [sum_intQuantize_equivFin_symm K, sum_mul_equivFin_symm K]
  exact FloatingPoint.abs_intQuantize_dot_sub_le (fun idx ↦ ha _) (fun idx ↦ hb _)

private lemma abs_rnBinade_intQuantize_fintype_dot_sub_le_half_ulp {K : Type*} [Fintype K]
    (p t : ℕ) {e f : ℤ} {a b : K → ℝ}
    (ha : ∀ k, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k, |b k| ≤ (2 : ℝ) ^ f) :
    |FloatingPoint.rnBinade p
        ((∑ k : K, (FloatingPoint.intQuantize t e (a k) : ℝ) *
            (FloatingPoint.intQuantize t f (b k) : ℝ)) *
          (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) -
      ∑ k : K, a k * b k| ≤
      FloatingPoint.binadeUlp p
        ((∑ k : K, (FloatingPoint.intQuantize t e (a k) : ℝ) *
            (FloatingPoint.intQuantize t f (b k) : ℝ)) *
          (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) / 2 +
        (Fintype.card K : ℝ) * (2 : ℝ) ^ (e + f) *
          ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  rw [sum_intQuantize_equivFin_symm K, sum_mul_equivFin_symm K]
  exact FloatingPoint.abs_rnBinade_intQuantize_dot_sub_le_half_ulp p
    (fun idx ↦ ha _) (fun idx ↦ hb _)

private lemma abs_rnBinade_intQuantize_fintype_dot_sub_le {K : Type*} [Fintype K]
    (p t : ℕ) {e f : ℤ} {a b : K → ℝ}
    (ha : ∀ k, |a k| ≤ (2 : ℝ) ^ e) (hb : ∀ k, |b k| ≤ (2 : ℝ) ^ f) :
    |FloatingPoint.rnBinade p
        ((∑ k : K, (FloatingPoint.intQuantize t e (a k) : ℝ) *
            (FloatingPoint.intQuantize t f (b k) : ℝ)) *
          (2 : ℝ) ^ (e + f - 2 * (t : ℤ))) -
      ∑ k : K, a k * b k| ≤
      (Fintype.card K : ℝ) * (2 : ℝ) ^ (e + f) *
        (FloatingPoint.unitRoundoff p + (2 : ℝ) ^ (-(t : ℤ)) +
          (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  rw [sum_intQuantize_equivFin_symm K, sum_mul_equivFin_symm K]
  exact FloatingPoint.abs_rnBinade_intQuantize_dot_sub_le p
    (fun idx ↦ ha _) (fun idx ↦ hb _)

/-- Explicit half-ULP plus quantization error bound for `ozakiIIGemm` under exact RNS/CRT
reconstruction (`2 * K * 2 ^ (2 * t) < Int.rnsProd m`). -/
theorem abs_ozakiIIGemm_sub_mul_le_half_ulp {I K J : Type*} [Fintype K]
    (p t : ℕ) {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    {e : I → ℤ} {f : J → ℤ} {A : Matrix I K ℝ} {B : Matrix K J ℝ}
    (ha : ∀ i k, |A i k| ≤ (2 : ℝ) ^ e i) (hb : ∀ k j, |B k j| ≤ (2 : ℝ) ^ f j)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * t) < Int.rnsProd m) (i : I) (j : J) :
    |ozakiIIGemm p t m e f A B i j - (A * B) i j| ≤
      FloatingPoint.binadeUlp p (unroundedRescale t e f (exactIntMatMul t e f A B) i j) / 2 +
        (Fintype.card K : ℝ) * (2 : ℝ) ^ (e i + f j) *
          ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  rw [ozakiIIGemm_eq_rescaleAndRound_exactIntMatMul p t hm hcop ha hb hprod,
    rescaleAndRound_apply, unroundedRescale_apply, exactIntMatMul_apply, Matrix.mul_apply]
  push_cast
  exact abs_rnBinade_intQuantize_fintype_dot_sub_le_half_ulp p t (ha i) (fun k ↦ hb k j)

/-- Closed-form forward error bound for `ozakiIIGemmDefault` on canonical MPFR shared exponents
`rowSharedExp A` and `colSharedExp B` whenever `2 * K * 2 ^ (2 * t) < Int.rnsProd m`. -/
theorem abs_ozakiIIGemmDefault_sub_mul_le {I K J : Type*} [Fintype K]
    (p t : ℕ) {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * t) < Int.rnsProd m) (i : I) (j : J) :
    |ozakiIIGemmDefault p t m A B i j - (A * B) i j| ≤
      (Fintype.card K : ℝ) * (2 : ℝ) ^ (rowSharedExp A i + colSharedExp B j) *
        (FloatingPoint.unitRoundoff p + (2 : ℝ) ^ (-(t : ℤ)) +
          (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by
  rw [ozakiIIGemmDefault_def,
    ozakiIIGemm_eq_rescaleAndRound_exactIntMatMul p t hm hcop
      (fun i' k ↦ abs_entry_le_zpow_rowSharedExp A i' k)
      (fun k j' ↦ abs_entry_le_zpow_colSharedExp B k j') hprod,
    rescaleAndRound_apply, exactIntMatMul_apply, Matrix.mul_apply]
  push_cast
  exact abs_rnBinade_intQuantize_fintype_dot_sub_le p t
    (abs_entry_le_zpow_rowSharedExp A i) (fun k ↦ abs_entry_le_zpow_colSharedExp B k j)

private lemma card_mul_zpow_neg_width_le {K p g : ℕ} :
    (K : ℝ) * (2 : ℝ) ^ (-(ozakiInternalWidth p g K : ℤ)) ≤
      (2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hclog : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 K : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) K
  calc (K : ℝ) * (2 : ℝ) ^ (-(ozakiInternalWidth p g K : ℤ))
      ≤ (2 : ℝ) ^ (Nat.clog 2 K : ℤ) * (2 : ℝ) ^ (-(ozakiInternalWidth p g K : ℤ)) :=
        mul_le_mul_of_nonneg_right hclog (by positivity)
    _ = (2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) := by
        rw [← zpow_add₀ h2ne, ozakiInternalWidth_def]
        congr 1; push_cast; ring

private lemma card_mul_zpow_neg_two_width_le {K p g : ℕ} :
    (K : ℝ) * (2 : ℝ) ^ (-(2 * (ozakiInternalWidth p g K : ℤ) + 2)) ≤
      (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2)) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hclog : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 K : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) K
  have h1 : (2 : ℝ) ^ (Nat.clog 2 K : ℤ) ≤ (2 : ℝ) ^ (2 * (Nat.clog 2 K : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  calc (K : ℝ) * (2 : ℝ) ^ (-(2 * (ozakiInternalWidth p g K : ℤ) + 2))
      ≤ (2 : ℝ) ^ (2 * (Nat.clog 2 K : ℤ)) *
          (2 : ℝ) ^ (-(2 * (ozakiInternalWidth p g K : ℤ) + 2)) :=
        mul_le_mul_of_nonneg_right (le_trans hclog h1) (by positivity)
    _ = (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2)) := by
        rw [← zpow_add₀ h2ne, ozakiInternalWidth_def]
        congr 1; push_cast; ring

/-- At internal significand width `t = ozakiInternalWidth p g K = p + g + ⌈log₂ K⌉`, the
inner-dimension factor `K` cancels against `2 ^ (-t)`, bounding the entrywise error of
`ozakiIIGemmDefault` by half an output ULP plus
`(2 ^ (-(p + g)) + 2 ^ (-(2p + 2g + 2))) * 2 ^ (e_i + f_j)`. -/
theorem abs_ozakiIIGemmDefault_sub_mul_defaultWidth_le {I K J : Type*} [Fintype K]
    (p g : ℕ) {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * ozakiInternalWidth p g (Fintype.card K)) <
      Int.rnsProd m) (i : I) (j : J) :
    let t := ozakiInternalWidth p g (Fintype.card K)
    let e := rowSharedExp A
    let f := colSharedExp B
    |ozakiIIGemmDefault p t m A B i j - (A * B) i j| ≤
      FloatingPoint.binadeUlp p (unroundedRescale t e f (exactIntMatMul t e f A B) i j) / 2 +
        (2 : ℝ) ^ (e i + f j) *
          ((2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) + (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2))) := by
  dsimp only
  set t := ozakiInternalWidth p g (Fintype.card K)
  set e := rowSharedExp A
  set f := colSharedExp B
  have h1 := abs_ozakiIIGemm_sub_mul_le_half_ulp p t hm hcop
    (fun i' k ↦ abs_entry_le_zpow_rowSharedExp A i' k)
    (fun k j' ↦ abs_entry_le_zpow_colSharedExp B k j') hprod i j
  rw [← ozakiIIGemmDefault_def] at h1
  have hq_sum : (Fintype.card K : ℝ) * ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) ≤
      (2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) + (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2)) := by
    rw [mul_add]
    exact add_le_add card_mul_zpow_neg_width_le card_mul_zpow_neg_two_width_le
  have hscale : (Fintype.card K : ℝ) * (2 : ℝ) ^ (e i + f j) *
      ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) ≤
      (2 : ℝ) ^ (e i + f j) *
        ((2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) + (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2))) := by
    calc (Fintype.card K : ℝ) * (2 : ℝ) ^ (e i + f j) *
          ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ)))
        = (2 : ℝ) ^ (e i + f j) * ((Fintype.card K : ℝ) *
            ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ)))) := by ring
      _ ≤ (2 : ℝ) ^ (e i + f j) *
            ((2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) + (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2))) :=
          mul_le_mul_of_nonneg_left hq_sum (by positivity)
  linarith

private lemma quantization_error_le_quarter_ulp {I K J : Type*} [Fintype K]
    {p g : ℕ} (hg : ozakiDefaultGuardBits ≤ g)
    (A : Matrix I K ℝ) (B : Matrix K J ℝ) {i : I} {j : J}
    (hne : (A * B) i j ≠ 0)
    (hcancel : (2 : ℝ) ^ (rowSharedExp A i + colSharedExp B j) ≤ (2 : ℝ) ^ 13 * |(A * B) i j|) :
    let t := ozakiInternalWidth p g (Fintype.card K)
    let e := rowSharedExp A
    let f := colSharedExp B
    (2 : ℝ) ^ (e i + f j) *
        ((2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) + (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2))) ≤
      FloatingPoint.binadeUlp p ((A * B) i j) / 4 ∧
      |unroundedRescale t e f (exactIntMatMul t e f A B) i j - (A * B) i j| ≤
        FloatingPoint.binadeUlp p ((A * B) i j) / 4 := by
  dsimp only
  set t := ozakiInternalWidth p g (Fintype.card K)
  set e := rowSharedExp A
  set f := colSharedExp B
  set cScaled : ℝ := unroundedRescale t e f (exactIntMatMul t e f A B) i j
  set cExact : ℝ := (A * B) i j
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hg16 : 16 ≤ g := by simpa [ozakiDefaultGuardBits_def] using hg
  have hquant_small : (2 : ℝ) ^ (e i + f j) *
      ((2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) + (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2))) ≤
      (2 : ℝ) ^ (e i + f j) * (2 : ℝ) ^ (-(p : ℤ) - 15) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hp1 : (2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(p : ℤ) - 16) :=
      zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have hp2 : (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2)) ≤ (2 : ℝ) ^ (-(p : ℤ) - 16) :=
      zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have hsum : (2 : ℝ) ^ (-(p : ℤ) - 16) + (2 : ℝ) ^ (-(p : ℤ) - 16) =
        (2 : ℝ) ^ (-(p : ℤ) - 15) := by
      rw [← two_mul]
      calc (2 : ℝ) * (2 : ℝ) ^ (-(p : ℤ) - 16)
          = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(p : ℤ) - 16) := by rw [zpow_one]
        _ = (2 : ℝ) ^ (-(p : ℤ) - 15) := by rw [← zpow_add₀ h2ne]; congr 1; ring
    linarith
  have hulp_exact : FloatingPoint.binadeUlp p cExact =
      (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1 - (p : ℤ)) :=
    FloatingPoint.binadeUlp_of_ne_zero p hne
  have hscale_ulp : (2 : ℝ) ^ (e i + f j) * (2 : ℝ) ^ (-(p : ℤ) - 15) ≤
      FloatingPoint.binadeUlp p cExact / 4 := by
    calc (2 : ℝ) ^ (e i + f j) * (2 : ℝ) ^ (-(p : ℤ) - 15)
        ≤ ((2 : ℝ) ^ 13 * |cExact|) * (2 : ℝ) ^ (-(p : ℤ) - 15) :=
          mul_le_mul_of_nonneg_right hcancel (by positivity)
      _ ≤ ((2 : ℝ) ^ 13 * (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1)) *
            (2 : ℝ) ^ (-(p : ℤ) - 15) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (FloatingPoint.abs_lt_zpow_binadeExponent_add_one hne).le (by positivity)
      _ = FloatingPoint.binadeUlp p cExact / 4 := by
          rw [hulp_exact]
          have h13 : ((2 : ℝ) ^ 13 : ℝ) = (2 : ℝ) ^ (13 : ℤ) := by norm_num
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
          rw [h13, h4, div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ h2ne, ← zpow_add₀ h2ne,
            ← zpow_add₀ h2ne]
          congr 1; omega
  have hq_bound := le_trans hquant_small hscale_ulp
  refine ⟨hq_bound, ?_⟩
  have hq_err := abs_intQuantize_fintype_dot_sub_le (t := t)
    (abs_entry_le_zpow_rowSharedExp A i) (fun k ↦ abs_entry_le_zpow_colSharedExp B k j)
  have hq_id : (∑ k : K, (FloatingPoint.intQuantize t (rowSharedExp A i) (A i k) : ℝ) *
      (FloatingPoint.intQuantize t (colSharedExp B j) (B k j) : ℝ)) *
      (2 : ℝ) ^ (rowSharedExp A i + colSharedExp B j - 2 * (t : ℤ)) -
      ∑ k : K, A i k * B k j = cScaled - cExact := by
    simp only [cScaled, cExact, unroundedRescale_apply, exactIntMatMul_apply, Matrix.mul_apply]
    push_cast; rfl
  rw [hq_id] at hq_err
  have hprod_le : (Fintype.card K : ℝ) * (2 : ℝ) ^ (e i + f j) *
      ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) ≤
      (2 : ℝ) ^ (e i + f j) *
        ((2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) + (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2))) := by
    calc (Fintype.card K : ℝ) * (2 : ℝ) ^ (e i + f j) *
          ((2 : ℝ) ^ (-(t : ℤ)) + (2 : ℝ) ^ (-(2 * t + 2 : ℤ)))
        = (2 : ℝ) ^ (e i + f j) * ((Fintype.card K : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) +
            (Fintype.card K : ℝ) * (2 : ℝ) ^ (-(2 * t + 2 : ℤ))) := by ring
      _ ≤ (2 : ℝ) ^ (e i + f j) *
            ((2 : ℝ) ^ (-((p + g : ℕ) : ℤ)) + (2 : ℝ) ^ (-(2 * ((p + g : ℕ) : ℤ) + 2))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add card_mul_zpow_neg_width_le card_mul_zpow_neg_two_width_le)
            (by positivity)
  exact le_trans hq_err (le_trans hprod_le hq_bound)

private lemma binadeUlp_unroundedRescale_le_two_mul {I K J : Type*} [Fintype K]
    {p g : ℕ} (A : Matrix I K ℝ) (B : Matrix K J ℝ) {i : I} {j : J}
    (hne : (A * B) i j ≠ 0)
    (hdiff : |unroundedRescale (ozakiInternalWidth p g (Fintype.card K))
        (rowSharedExp A) (colSharedExp B)
        (exactIntMatMul (ozakiInternalWidth p g (Fintype.card K))
          (rowSharedExp A) (colSharedExp B) A B) i j - (A * B) i j| ≤
      FloatingPoint.binadeUlp p ((A * B) i j) / 4) :
    FloatingPoint.binadeUlp p (unroundedRescale (ozakiInternalWidth p g (Fintype.card K))
        (rowSharedExp A) (colSharedExp B)
        (exactIntMatMul (ozakiInternalWidth p g (Fintype.card K))
          (rowSharedExp A) (colSharedExp B) A B) i j) ≤
      2 * FloatingPoint.binadeUlp p ((A * B) i j) := by
  set cScaled : ℝ := unroundedRescale (ozakiInternalWidth p g (Fintype.card K))
    (rowSharedExp A) (colSharedExp B)
    (exactIntMatMul (ozakiInternalWidth p g (Fintype.card K))
      (rowSharedExp A) (colSharedExp B) A B) i j
  set cExact : ℝ := (A * B) i j
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hulp_exact : FloatingPoint.binadeUlp p cExact =
      (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1 - (p : ℤ)) :=
    FloatingPoint.binadeUlp_of_ne_zero p hne
  by_cases hsc0 : cScaled = 0
  · rw [hsc0, FloatingPoint.binadeUlp_zero]
    have hpos := FloatingPoint.binadeUlp_pos p hne; linarith
  · rw [FloatingPoint.binadeUlp_of_ne_zero p hsc0, hulp_exact]
    have htri : |cScaled| ≤ |cExact| + |cScaled - cExact| := by
      simpa [sub_add_cancel] using abs_add_le cExact (cScaled - cExact)
    have hulp_le_two_pow : FloatingPoint.binadeUlp p cExact ≤
        (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1) := by
      rw [hulp_exact]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hlt_next : |cScaled| < (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 2) := by
      have hlt1 := FloatingPoint.abs_lt_zpow_binadeExponent_add_one hne
      have hdouble : (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 2) =
          2 * (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1) := by
        have : FloatingPoint.binadeExponent cExact + 2 =
            1 + (FloatingPoint.binadeExponent cExact + 1) := by ring
        rw [this, zpow_add₀ h2ne, zpow_one]
      linarith [FloatingPoint.binadeUlp_pos p hne]
    have hexp_le : FloatingPoint.binadeExponent cScaled ≤
        FloatingPoint.binadeExponent cExact + 1 := by
      have hle1 := FloatingPoint.zpow_binadeExponent_le_abs hsc0
      have hpow_lt : (2 : ℝ) ^ FloatingPoint.binadeExponent cScaled <
          (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 2) := lt_of_le_of_lt hle1 hlt_next
      have hexp_lt := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
      omega
    calc (2 : ℝ) ^ (FloatingPoint.binadeExponent cScaled + 1 - (p : ℤ))
        ≤ (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 2 - (p : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 * (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1 - (p : ℤ)) := by
          have : FloatingPoint.binadeExponent cExact + 2 - (p : ℤ) =
              1 + (FloatingPoint.binadeExponent cExact + 1 - (p : ℤ)) := by ring
          rw [this, zpow_add₀ h2ne, zpow_one]

private lemma binadeUlp_unroundedRescale_le_self {I K J : Type*} [Fintype K]
    {p g : ℕ} (A : Matrix I K ℝ) (B : Matrix K J ℝ) {i : I} {j : J}
    (hne : (A * B) i j ≠ 0)
    (hdiff : |unroundedRescale (ozakiInternalWidth p g (Fintype.card K))
        (rowSharedExp A) (colSharedExp B)
        (exactIntMatMul (ozakiInternalWidth p g (Fintype.card K))
          (rowSharedExp A) (colSharedExp B) A B) i j - (A * B) i j| ≤
      FloatingPoint.binadeUlp p ((A * B) i j) / 4)
    (hmargin : |(A * B) i j| + FloatingPoint.binadeUlp p ((A * B) i j) / 4 <
      (2 : ℝ) ^ (FloatingPoint.binadeExponent ((A * B) i j) + 1)) :
    FloatingPoint.binadeUlp p (unroundedRescale (ozakiInternalWidth p g (Fintype.card K))
        (rowSharedExp A) (colSharedExp B)
        (exactIntMatMul (ozakiInternalWidth p g (Fintype.card K))
          (rowSharedExp A) (colSharedExp B) A B) i j) ≤
      FloatingPoint.binadeUlp p ((A * B) i j) := by
  set cScaled : ℝ := unroundedRescale (ozakiInternalWidth p g (Fintype.card K))
    (rowSharedExp A) (colSharedExp B)
    (exactIntMatMul (ozakiInternalWidth p g (Fintype.card K))
      (rowSharedExp A) (colSharedExp B) A B) i j
  set cExact : ℝ := (A * B) i j
  have hulp_exact : FloatingPoint.binadeUlp p cExact =
      (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1 - (p : ℤ)) :=
    FloatingPoint.binadeUlp_of_ne_zero p hne
  by_cases hsc0 : cScaled = 0
  · rw [hsc0, FloatingPoint.binadeUlp_zero]
    exact (FloatingPoint.binadeUlp_pos p hne).le
  · rw [FloatingPoint.binadeUlp_of_ne_zero p hsc0, hulp_exact]
    have htri : |cScaled| ≤ |cExact| + |cScaled - cExact| := by
      simpa [sub_add_cancel] using abs_add_le cExact (cScaled - cExact)
    have hlt_same : |cScaled| < (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1) := by
      linarith
    have hexp_le : FloatingPoint.binadeExponent cScaled ≤
        FloatingPoint.binadeExponent cExact := by
      have hle1 := FloatingPoint.zpow_binadeExponent_le_abs hsc0
      have hpow_lt : (2 : ℝ) ^ FloatingPoint.binadeExponent cScaled <
          (2 : ℝ) ^ (FloatingPoint.binadeExponent cExact + 1) := lt_of_le_of_lt hle1 hlt_same
      have hexp_lt := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
      omega
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Unconditional ULP-scaled accuracy theorem: with `1 ≤ p`, default guard bits
`g ≥ 16` (`ozakiDefaultGuardBits`), internal width `t = ozakiInternalWidth p g K`, and exact
RNS/CRT reconstruction, whenever `(A * B) i j ≠ 0` and
`(2 : ℝ) ^ (rowSharedExp A i + colSharedExp B j) ≤ 2 ^ 13 * |(A * B) i j|`, the end-to-end error
is at most `(5 / 4) * FloatingPoint.binadeUlp p ((A * B) i j)`. -/
theorem abs_ozakiIIGemmDefault_sub_mul_le_five_quarters_ulp {I K J : Type*} [Fintype K]
    {p g : ℕ} (hg : ozakiDefaultGuardBits ≤ g) {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * ozakiInternalWidth p g (Fintype.card K)) <
      Int.rnsProd m)
    {i : I} {j : J} (hne : (A * B) i j ≠ 0)
    (hcancel : (2 : ℝ) ^ (rowSharedExp A i + colSharedExp B j) ≤ (2 : ℝ) ^ 13 * |(A * B) i j|) :
    let t := ozakiInternalWidth p g (Fintype.card K)
    |ozakiIIGemmDefault p t m A B i j - (A * B) i j| ≤
      (5 / 4) * FloatingPoint.binadeUlp p ((A * B) i j) := by
  dsimp only
  have hmain := abs_ozakiIIGemmDefault_sub_mul_defaultWidth_le p g hm hcop A B hprod i j
  obtain ⟨hq_bound, hdiff_c⟩ := quantization_error_le_quarter_ulp (p := p) hg A B hne hcancel
  have hulp_scaled := binadeUlp_unroundedRescale_le_two_mul (p := p) (g := g) A B hne hdiff_c
  linarith

/-- Strict sub-1-ULP accuracy theorem: whenever the exact product entry
`(A * B) i j ≠ 0` stays at least `binadeUlp p ((A * B) i j) / 4` below its upper binade boundary
(in particular whenever `(A * B) i j` is a precision-`p` binary float) and no severe cancellation
beyond 13 binades occurs, `ozakiIIGemmDefault` with `g ≥ 16` satisfies
`|ozakiIIGemmDefault p (ozakiInternalWidth p g K) m A B i j - (A * B) i j| ≤
(3 / 4) * FloatingPoint.binadeUlp p ((A * B) i j) < FloatingPoint.binadeUlp p ((A * B) i j)`. -/
theorem abs_ozakiIIGemmDefault_sub_mul_lt_ulp {I K J : Type*} [Fintype K]
    {p g : ℕ} (hg : ozakiDefaultGuardBits ≤ g) {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * ozakiInternalWidth p g (Fintype.card K)) <
      Int.rnsProd m)
    {i : I} {j : J} (hne : (A * B) i j ≠ 0)
    (hcancel : (2 : ℝ) ^ (rowSharedExp A i + colSharedExp B j) ≤ (2 : ℝ) ^ 13 * |(A * B) i j|)
    (hmargin : |(A * B) i j| + FloatingPoint.binadeUlp p ((A * B) i j) / 4 <
      (2 : ℝ) ^ (FloatingPoint.binadeExponent ((A * B) i j) + 1)) :
    let t := ozakiInternalWidth p g (Fintype.card K)
    |ozakiIIGemmDefault p t m A B i j - (A * B) i j| <
      FloatingPoint.binadeUlp p ((A * B) i j) := by
  dsimp only
  have hmain := abs_ozakiIIGemmDefault_sub_mul_defaultWidth_le p g hm hcop A B hprod i j
  obtain ⟨hq_bound, hdiff_c⟩ := quantization_error_le_quarter_ulp (p := p) hg A B hne hcancel
  have hulp_scaled := binadeUlp_unroundedRescale_le_self (p := p) (g := g) A B hne hdiff_c hmargin
  have hulp_pos := FloatingPoint.binadeUlp_pos p hne
  linarith

/-- Strict sub-1-ULP accuracy when `(A * B) i j` is a nonzero precision-`p` binary float
(`FloatingPoint.IsBinaryFloat p ((A * B) i j)`). -/
theorem abs_ozakiIIGemmDefault_sub_mul_lt_ulp_of_isBinaryFloat {I K J : Type*} [Fintype K]
    {p g : ℕ} (hp : 1 ≤ p) (hg : ozakiDefaultGuardBits ≤ g) {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (A : Matrix I K ℝ) (B : Matrix K J ℝ)
    (hprod : 2 * (Fintype.card K : ℤ) * 2 ^ (2 * ozakiInternalWidth p g (Fintype.card K)) <
      Int.rnsProd m)
    {i : I} {j : J} (hne : (A * B) i j ≠ 0)
    (hbf : FloatingPoint.IsBinaryFloat p ((A * B) i j))
    (hcancel : (2 : ℝ) ^ (rowSharedExp A i + colSharedExp B j) ≤ (2 : ℝ) ^ 13 * |(A * B) i j|) :
    let t := ozakiInternalWidth p g (Fintype.card K)
    |ozakiIIGemmDefault p t m A B i j - (A * B) i j| <
      FloatingPoint.binadeUlp p ((A * B) i j) := by
  refine abs_ozakiIIGemmDefault_sub_mul_lt_ulp hg hm hcop A B hprod hne hcancel ?_
  rcases (FloatingPoint.isBinaryFloat_iff p ((A * B) i j)).mp hbf with
    h0 | ⟨e0, m0, hm_lo, hm_hi, hrep⟩
  · exact absurd h0 hne
  · have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e0 + 1 - (p : ℤ)) := by positivity
    have habs_c : |(A * B) i j| = (m0.natAbs : ℝ) * (2 : ℝ) ^ (e0 + 1 - (p : ℤ)) := by
      rw [hrep, abs_mul, abs_of_pos hpow_pos, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp only [Int.cast_natCast]
    have he0_eq : FloatingPoint.binadeExponent ((A * B) i j) = e0 := by
      rw [FloatingPoint.binadeExponent_eq_iff hne]
      constructor
      · rw [habs_c]
        have hlo_r : ((2 ^ (p - 1) : ℕ) : ℝ) ≤ (m0.natAbs : ℝ) := by exact_mod_cast hm_lo
        calc (2 : ℝ) ^ e0 = ((2 ^ (p - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (e0 + 1 - (p : ℤ)) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ h2ne]
              congr 1; omega
          _ ≤ (m0.natAbs : ℝ) * (2 : ℝ) ^ (e0 + 1 - (p : ℤ)) :=
              mul_le_mul_of_nonneg_right hlo_r hpow_pos.le
      · rw [habs_c]
        have hhi_r : (m0.natAbs : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hm_hi
        calc (m0.natAbs : ℝ) * (2 : ℝ) ^ (e0 + 1 - (p : ℤ))
            < ((2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ (e0 + 1 - (p : ℤ)) :=
              mul_lt_mul_of_pos_right hhi_r hpow_pos
          _ = (2 : ℝ) ^ (e0 + 1) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ h2ne]
              congr 1; ring
    have hm_le : (m0.natAbs : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) - 1 := by
      have : m0.natAbs ≤ 2 ^ p - 1 := Nat.le_sub_one_of_lt hm_hi
      have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      exact_mod_cast this
    have hulp_eq : FloatingPoint.binadeUlp p ((A * B) i j) = (2 : ℝ) ^ (e0 + 1 - (p : ℤ)) := by
      rw [FloatingPoint.binadeUlp_of_ne_zero p hne, he0_eq]
    rw [habs_c, hulp_eq, he0_eq]
    have hupper : ((2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ (e0 + 1 - (p : ℤ)) = (2 : ℝ) ^ (e0 + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ h2ne]
      congr 1; ring
    nlinarith

end ForwardErrorBounds

/-! ### 3. Conservative `α - 1` direct CRT reduction -/

section ConservativeDirectCrt

/-- Conservative shifted CRT remainder `R = S - (αhat - 1) * P` using `αhat - 1`
(, lines 529–531) to avoid multiple-precision division. -/
def directCrtConservativeRem {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) (αhat : ℤ) : ℤ :=
  Int.directCrtSum m u - (αhat - 1) * (Int.rnsProd m : ℤ)

theorem directCrtConservativeRem_def {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) (αhat : ℤ) :
    directCrtConservativeRem m u αhat =
      Int.directCrtSum m u - (αhat - 1) * (Int.rnsProd m : ℤ) := by rfl

/-- Branch-free reduction of `R ∈ [0, 3P)` into `[0, P)` by at most two subtractions of `P`. -/
def directCrtConservativeReduce {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) (αhat : ℤ) : ℤ :=
  let P : ℤ := Int.rnsProd m
  let R := directCrtConservativeRem m u αhat
  if R < P then R else if R < 2 * P then R - P else R - 2 * P

theorem directCrtConservativeReduce_def {L : ℕ} (m : Fin L → ℕ) (u : Fin L → ℤ) (αhat : ℤ) :
    directCrtConservativeReduce m u αhat =
      let P : ℤ := Int.rnsProd m
      let R := directCrtConservativeRem m u αhat
      if R < P then R else if R < 2 * P then R - P else R - 2 * P := by rfl

/-- Whenever `|αhat - Int.directCrtQuotExact m u| ≤ 1` and all moduli are positive, the
conservative remainder `R = S - (αhat - 1) * P` lies in `[0, 3 * P)`. -/
theorem directCrtConservativeRem_mem_Ico {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : Fin L → ℤ) (αhat : ℤ)
    (hα : |αhat - Int.directCrtQuotExact m u| ≤ 1) :
    0 ≤ directCrtConservativeRem m u αhat ∧
      directCrtConservativeRem m u αhat < 3 * (Int.rnsProd m : ℤ) := by
  have hP_pos : (0 : ℤ) < Int.rnsProd m := Int.natCast_pos.mpr (Int.rnsProd_pos hm)
  have hdiv : Int.directCrtSum m u =
      Int.directCrtQuotExact m u * (Int.rnsProd m : ℤ) + Int.directCrtRemExact m u := by
    linarith [Int.directCrtQuotExact_mul_add_rem m u]
  have hrem0 : 0 ≤ Int.directCrtRemExact m u := Int.directCrtRemExact_nonneg hm u
  have hremP : Int.directCrtRemExact m u < (Int.rnsProd m : ℤ) := Int.directCrtRemExact_lt hm u
  have hα_bounds := abs_le.mp hα
  rw [directCrtConservativeRem_def, hdiv]
  have hR_eq : Int.directCrtQuotExact m u * (Int.rnsProd m : ℤ) + Int.directCrtRemExact m u -
      (αhat - 1) * (Int.rnsProd m : ℤ) =
      Int.directCrtRemExact m u +
        (Int.directCrtQuotExact m u - αhat + 1) * (Int.rnsProd m : ℤ) := by ring
  rw [hR_eq]
  have hk_lo : (0 : ℤ) ≤ Int.directCrtQuotExact m u - αhat + 1 := by omega
  have hk_hi : Int.directCrtQuotExact m u - αhat + 1 ≤ 2 := by omega
  constructor
  · nlinarith
  · nlinarith

/-- At most two subtractions of `P` reduce `directCrtConservativeRem m u αhat` to the exact
canonical remainder `Int.directCrtRemExact m u ∈ [0, P)`. -/
theorem directCrtConservativeReduce_eq_directCrtRemExact {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (u : Fin L → ℤ) (αhat : ℤ)
    (hα : |αhat - Int.directCrtQuotExact m u| ≤ 1) :
    directCrtConservativeReduce m u αhat = Int.directCrtRemExact m u := by
  obtain ⟨hR0, hR3⟩ := directCrtConservativeRem_mem_Ico hm u αhat hα
  have hmod : directCrtConservativeRem m u αhat % (Int.rnsProd m : ℤ) =
      Int.directCrtRemExact m u % (Int.rnsProd m : ℤ) := by
    rw [directCrtConservativeRem_def, ← Int.directCrtQuotExact_mul_add_rem m u]
    have hrewrite :
        (Int.rnsProd m : ℤ) * Int.directCrtQuotExact m u + Int.directCrtRemExact m u -
            (αhat - 1) * (Int.rnsProd m : ℤ) =
          Int.directCrtRemExact m u +
            (Int.directCrtQuotExact m u - (αhat - 1)) * (Int.rnsProd m : ℤ) := by ring
    rw [hrewrite, Int.add_mul_emod_self_right]
  have hP_pos : (0 : ℤ) < Int.rnsProd m := Int.natCast_pos.mpr (Int.rnsProd_pos hm)
  have hrem0 : 0 ≤ Int.directCrtRemExact m u := Int.directCrtRemExact_nonneg hm u
  have hremP : Int.directCrtRemExact m u < (Int.rnsProd m : ℤ) := Int.directCrtRemExact_lt hm u
  rw [directCrtConservativeReduce_def]
  dsimp only
  set R := directCrtConservativeRem m u αhat
  set P : ℤ := (Int.rnsProd m : ℤ)
  split_ifs with h1 h2
  · have hmod' : R % P = Int.directCrtRemExact m u % P := hmod
    rw [Int.emod_eq_of_lt hR0 h1, Int.emod_eq_of_lt hrem0 hremP] at hmod'
    exact hmod'
  · have hmod' : (R - P) % P = Int.directCrtRemExact m u % P := by
      rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]; exact hmod
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt hrem0 hremP] at hmod'
    exact hmod'
  · have hmod' : (R - 2 * P) % P = Int.directCrtRemExact m u % P := by
      rw [Int.sub_emod, Int.mul_emod_left, sub_zero, Int.emod_emod]; exact hmod
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt hrem0 hremP] at hmod'
    exact hmod'

end ConservativeDirectCrt

end Papers.arxiv_2609_27831
