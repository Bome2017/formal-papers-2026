module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Ingrosso,
   "A Note on Additive Diameter", arXiv:2609.06023 (v1), https://arxiv.org/abs/2609.06023v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_06023.Averaging
public import Papers.arxiv_2609_06023.Basic
public import Papers.arxiv_2609_06023.BorelReduction
public import Papers.arxiv_2609_06023.UpperRightBlock
import Mathlib.Algebra.Ring.Parity

/-!
# Additive Diameter Bounds for Large Subspaces of $\mathfrak{sl}_n(\mathbb{C})$

This module formalizes Section 2.5 (auxiliary middle-block diameter bounds of Jezernik and Špenko)
and Section 3 (`\label{prop:corrected53}` and `\label{cor:allsubspaces}`) of Ernesto Ingrosso,
"A Note on Additive Diameter" (`arXiv:2609.06023v1`).

## Main declarations

* `middleUpperRightBlock`: the middle upper-right block subspace $\mathcal{B} \le
  \mathfrak{sl}_n(\mathbb{C})$ defined in Section 2.5 ($B_{m,m}$ for odd $n$ and
  $B_{m,m} + B_{m+1,m+1}$ for even $n$, with $1$-indexed $m = \lfloor (n + 1) / 2 \rfloor$).
* `slConjAddDiam_middleUpperRightBlock_le_eight`: Section 2.5 (`[JezernikSpenko, Lemma 5.1]`),
  proving $\mathrm{diam}^{\mathrm{SL}_n(\mathbb{C})}_+(\mathfrak{sl}_n(\mathbb{C}),
  \mathcal{B}) \le 8$.
* `slConjAddDiam_le_eight_of_isUpperRightBlockClosed_of_finrank_gt`,
  `slConjAddDiam_le_eight_of_finrank_gt`: Section 2.5 (`[JezernikSpenko, Proposition 5.2]` and its
  Borel-reduced consequence), proving
  $\mathrm{diam}^{\mathrm{SL}_n(\mathbb{C})}_+(\mathfrak{sl}_n(\mathbb{C}), U) \le 8$
  whenever $\dim U > \frac{3n^2}{4} + \frac{n}{2}$.
* `slConjAddDiam_le_eight_mul_ceil_of_isUpperRightBlockClosed`,
  `exists_slConjAddDiam_le_of_isUpperRightBlockClosed`: **Proposition 3.2**, proving that for $0
  < \varepsilon < 1/3$, $n > 9/\varepsilon^2$,
  and any upper-right-block-closed subspace $U \le \mathfrak{sl}_n(\mathbb{C})$ with
  $\dim U > \varepsilon n^2$,
  $\mathrm{diam}^{\mathrm{SL}_n(\mathbb{C})}_+(\mathfrak{sl}_n(\mathbb{C}), U) \le
  8\lceil 4/\varepsilon \rceil \le \frac{32}{\varepsilon} + 8$.
* `slConjAddDiam_le_eight_mul_ceil_of_finrank_gt`,
  `exists_slConjAddDiam_le_of_finrank_gt`: **Corollary 3.3**,
  removing the upper-right-block-closedness assumption via Proposition 2.1.

## Source correspondence

* Section 2.5: `middleUpperRightBlock`, `slConjAddDiam_middleUpperRightBlock_le_eight`,
  `slConjAddDiam_le_eight_of_isUpperRightBlockClosed_of_finrank_gt`,
  `slConjAddDiam_le_eight_of_finrank_gt`.
* Section 3, `\label{prop:corrected53}`:
  `slConjAddDiam_le_eight_mul_ceil_of_isUpperRightBlockClosed`,
  `exists_slConjAddDiam_le_of_isUpperRightBlockClosed`.
* Section 3, `\label{cor:allsubspaces}`:
  `slConjAddDiam_le_eight_mul_ceil_of_finrank_gt`,
  `exists_slConjAddDiam_le_of_finrank_gt`.
-/

@[expose] public section

namespace Papers.arxiv_2609_06023

open LieAlgebra.SpecialLinear Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

section AuxiliaryMiddleBlockBounds

private lemma mem_sl_trace_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} :
    M ∈ sl (Fin n) ℂ ↔ M.trace = 0 :=
  LinearMap.mem_ker.trans (by rw [Matrix.traceLinearMap_apply])

private lemma sum_diag_eq_zero_of_mem_sl {n : ℕ} (X : sl (Fin n) ℂ) :
    ∑ p : Fin n, X.1 p p = 0 := by
  have h := mem_sl_trace_iff.mp X.2
  rwa [Matrix.trace] at h

private lemma subsingleton_sl_of_not_two_le {n : ℕ} (hn2 : ¬ 2 ≤ n) :
    Subsingleton (sl (Fin n) ℂ) := by
  refine ⟨fun X Y ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · exact Fin.elim0 i
  · have hi0 : i = ⟨0, hn1⟩ := Fin.ext (Nat.lt_one_iff.mp (by omega))
    have hj0 : j = ⟨0, hn1⟩ := Fin.ext (Nat.lt_one_iff.mp (by omega))
    rw [hi0, hj0]
    have hX : ∑ r : Fin n, X.1 r r = 0 := sum_diag_eq_zero_of_mem_sl X
    have hY : ∑ r : Fin n, Y.1 r r = 0 := sum_diag_eq_zero_of_mem_sl Y
    have huniv : (Finset.univ : Finset (Fin n)) = {⟨0, hn1⟩} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (Nat.lt_one_iff.mp (by omega))
    rw [huniv, Finset.sum_singleton] at hX hY
    exact hX.trans hY.symm

/-- **Section 2.5 (`\mathcal B`)**: for `n ≥ 1`, putting `0`-indexed `m₀ = (n - 1) / 2`
(corresponding to `1`-indexed `m = ⌊(n + 1) / 2⌋`), `middleUpperRightBlock n` equals
`upperRightBlock m₀ m₀` when `n` is odd and
`upperRightBlock m₀ m₀ ⊔ upperRightBlock ⟨n / 2, _⟩ ⟨n / 2, _⟩` when `n` is even
(and `⊥` for `n = 0`). -/
def middleUpperRightBlock (n : ℕ) : Submodule ℂ (sl (Fin n) ℂ) :=
  if hn : 1 ≤ n then
    let m₀ : Fin n := ⟨(n - 1) / 2, by omega⟩
    if Even n then
      upperRightBlock m₀ m₀ ⊔ upperRightBlock ⟨n / 2, by omega⟩ ⟨n / 2, by omega⟩
    else
      upperRightBlock m₀ m₀
  else
    ⊥

private def glOfSqZero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (hN : N * N = 0) :
    Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := 1 + N
  inv := 1 - N
  val_inv := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hN, sub_zero,
      sub_add_cancel]
  inv_val := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hN, add_zero,
      add_sub_cancel_right]

private lemma glConjRep_glOfSqZero_val {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ)
    (hN : N * N = 0) (X : sl (Fin n) ℂ) :
    (glConjRep n (MulOpposite.op (glOfSqZero N hN)) X).1 =
      X.1 + (X.1 * N - N * X.1) - N * X.1 * N := by
  have hval : (glOfSqZero N hN : Matrix (Fin n) (Fin n) ℂ) = 1 + N := rfl
  have hinv : ((glOfSqZero N hN : Matrix (Fin n) (Fin n) ℂ))⁻¹ = 1 - N :=
    Matrix.inv_eq_right_inv (glOfSqZero N hN).val_inv
  change ((glOfSqZero N hN : Matrix (Fin n) (Fin n) ℂ))⁻¹ * X.1 *
    (glOfSqZero N hN : Matrix (Fin n) (Fin n) ℂ) = _
  rw [hinv, hval, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

private def leftHalfIdx {n : ℕ} (_hn2 : 2 ≤ n) (a : Fin (n / 2)) : Fin n :=
  ⟨a.val, by omega⟩

private def rightHalfIdx {n : ℕ} (_hn2 : 2 ≤ n) (a : Fin (n / 2)) : Fin n :=
  ⟨n - n / 2 + a.val, by omega⟩

private lemma leftHalfIdx_injective {n : ℕ} (hn2 : 2 ≤ n) :
    Function.Injective (leftHalfIdx hn2) := by
  intro a b h
  have hv := congrArg Fin.val h
  exact Fin.ext hv

private lemma rightHalfIdx_injective {n : ℕ} (hn2 : 2 ≤ n) :
    Function.Injective (rightHalfIdx hn2) := by
  intro a b h
  have hv := congrArg Fin.val h
  dsimp only [rightHalfIdx] at hv
  exact Fin.ext (by omega)

private lemma leftHalfIdx_ne_rightHalfIdx {n : ℕ} (hn2 : 2 ≤ n) (a b : Fin (n / 2)) :
    leftHalfIdx hn2 a ≠ rightHalfIdx hn2 b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [leftHalfIdx, rightHalfIdx] at hv
  have ha := a.2
  omega

private lemma single_left_right_mem_middleUpperRightBlock {n : ℕ} (hn2 : 2 ≤ n)
    (a b : Fin (n / 2)) :
    single (leftHalfIdx hn2 a) (rightHalfIdx hn2 b)
      (leftHalfIdx_ne_rightHalfIdx hn2 a b) 1 ∈ middleUpperRightBlock n := by
  have hn1 : 1 ≤ n := by omega
  let m₀ : Fin n := ⟨(n - 1) / 2, by omega⟩
  have ha_le : leftHalfIdx hn2 a ≤ m₀ := by
    change a.val ≤ (n - 1) / 2
    have ha := a.2
    omega
  have hb_ge : m₀ ≤ rightHalfIdx hn2 b := by
    change (n - 1) / 2 ≤ n - n / 2 + b.val
    omega
  have hmem : single (leftHalfIdx hn2 a) (rightHalfIdx hn2 b)
      (leftHalfIdx_ne_rightHalfIdx hn2 a b) 1 ∈ upperRightBlock m₀ m₀ :=
    single_mem_upperRightBlock _ ha_le hb_ge 1
  simp only [middleUpperRightBlock, hn1, ↓reduceDIte]
  split_ifs
  · exact Submodule.mem_sup_left hmem
  · exact hmem

private def lowerLeftMat {n : ℕ} (_hn2 : 2 ≤ n)
    (f : Fin (n / 2) → Fin (n / 2) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if hi : n - n / 2 ≤ i.val then
      if hj : j.val < n / 2 then
        f ⟨i.val - (n - n / 2), by omega⟩ ⟨j.val, hj⟩
      else 0
    else 0

private lemma lowerLeftMat_sq_zero {n : ℕ} (hn2 : 2 ≤ n)
    (f : Fin (n / 2) → Fin (n / 2) → ℂ) :
    lowerLeftMat hn2 f * lowerLeftMat hn2 f = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  dsimp only [lowerLeftMat]
  simp only [Matrix.of_apply]
  by_cases hr : r.val < n / 2
  · have hnotR : ¬ (n - n / 2 ≤ r.val) := by omega
    simp [hr, hnotR]
  · simp [hr]

private lemma single_mul_apply_eq {n : ℕ} (p q : Fin n) (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (Matrix.single p q (1 : ℂ) * M) i j = if i = p then M q j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hip : i = p
  · subst hip
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hrq
      simp [hrq.symm]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · simp only [hip, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [Ne.symm hip]

private lemma mul_single_apply_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n)
    (i j : Fin n) :
    (M * Matrix.single p q (1 : ℂ)) i j = if j = q then M i p else 0 := by
  rw [Matrix.mul_apply]
  by_cases hjq : j = q
  · subst hjq
    rw [Finset.sum_eq_single p]
    · simp
    · intro r _ hrp
      simp [hrp.symm]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · simp only [hjq, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [Ne.symm hjq]

private lemma lowerLeftMat_apply_right_left {n : ℕ} (hn2 : 2 ≤ n)
    (f : Fin (n / 2) → Fin (n / 2) → ℂ) (a b : Fin (n / 2)) :
    lowerLeftMat hn2 f (rightHalfIdx hn2 a) (leftHalfIdx hn2 b) = f a b := by
  dsimp only [lowerLeftMat, rightHalfIdx, leftHalfIdx]
  have hi : n - n / 2 ≤ n - n / 2 + a.val := by omega
  have hj : b.val < n / 2 := b.2
  simp only [Matrix.of_apply, hi, hj, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private def lowerLeftDiagGL {n : ℕ} (hn2 : 2 ≤ n) (w : Fin (n / 2) → ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  glOfSqZero (lowerLeftMat hn2 fun c d ↦ if c = d then w c else 0)
    (lowerLeftMat_sq_zero hn2 _)

private lemma glConjRep_lowerLeftDiagGL_single {n : ℕ} (hn2 : 2 ≤ n) (w : Fin (n / 2) → ℂ)
    (a b : Fin (n / 2)) :
    let L := leftHalfIdx hn2
    let R := rightHalfIdx hn2
    glConjRep n (MulOpposite.op (lowerLeftDiagGL hn2 w))
        (single (L a) (R b) (leftHalfIdx_ne_rightHalfIdx hn2 a b) 1) =
      single (L a) (R b) (leftHalfIdx_ne_rightHalfIdx hn2 a b) 1 -
        single (R a) (L b) (leftHalfIdx_ne_rightHalfIdx hn2 b a).symm (w a * w b) +
        ⟨w b • Matrix.single (L a) (L b) 1 - w a • Matrix.single (R a) (R b) 1, by
          rw [mem_sl_trace_iff, trace_sub, trace_smul, trace_smul]
          by_cases hab : a = b
          · subst hab
            simp [Matrix.trace]
          · have hLaLb : L a ≠ L b := (leftHalfIdx_injective hn2).ne hab
            have hRaRb : R a ≠ R b := (rightHalfIdx_injective hn2).ne hab
            have ht1 : (Matrix.single (L a) (L b) (1 : ℂ)).trace = 0 := by
              rw [Matrix.trace]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              simp only [Matrix.diag_apply, Matrix.single_apply, ite_eq_right_iff, and_imp]
              rintro rfl hrb
              exact absurd hrb.symm hLaLb
            have ht2 : (Matrix.single (R a) (R b) (1 : ℂ)).trace = 0 := by
              rw [Matrix.trace]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              simp only [Matrix.diag_apply, Matrix.single_apply, ite_eq_right_iff, and_imp]
              rintro rfl hrb
              exact absurd hrb.symm hRaRb
            rw [ht1, ht2, smul_zero, smul_zero, sub_self]⟩ := by
  intro L R
  apply Subtype.ext
  let f : Fin (n / 2) → Fin (n / 2) → ℂ := fun c d ↦ if c = d then w c else 0
  let N : Matrix (Fin n) (Fin n) ℂ := lowerLeftMat hn2 f
  change (glConjRep n (MulOpposite.op (glOfSqZero N (lowerLeftMat_sq_zero hn2 f)))
    (single (L a) (R b) (leftHalfIdx_ne_rightHalfIdx hn2 a b) 1)).1 = _
  rw [glConjRep_glOfSqZero_val]
  have hEN : ∀ p q : Fin n,
      (Matrix.single (L a) (R b) (1 : ℂ) * N) p q =
        w b * Matrix.single (L a) (L b) (1 : ℂ) p q := by
    intro p q
    rw [single_mul_apply_eq]
    by_cases hp : p = L a
    · subst hp
      dsimp only [N, lowerLeftMat, R, rightHalfIdx, L, leftHalfIdx, f]
      have hRb : n - n / 2 ≤ n - n / 2 + b.val := by omega
      simp only [Matrix.of_apply, ↓reduceIte, hRb, ↓reduceDIte]
      by_cases hq : q.val < n / 2
      · simp only [hq, ↓reduceDIte]
        have hidx : (⟨n - n / 2 + b.val - (n - n / 2), by omega⟩ : Fin (n / 2)) = b := by
          apply Fin.ext
          dsimp only
          omega
        rw [hidx]
        by_cases hbq : b = ⟨q.val, hq⟩
        · have hq_eq : q = ⟨b.val, by omega⟩ := by
            apply Fin.ext
            have hv := congrArg Fin.val hbq
            dsimp only at hv ⊢
            exact hv.symm
          rw [← hbq, hq_eq]
          simp
        · have hq_ne : (⟨b.val, by omega⟩ : Fin n) ≠ q := fun h ↦ by
            apply hbq
            apply Fin.ext
            have hv := congrArg Fin.val h
            dsimp only at hv ⊢
            exact hv
          simp [hbq, hq_ne]
      · have hq_ne : (⟨b.val, by omega⟩ : Fin n) ≠ q := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact hq (hv ▸ b.2)
        simp [hq, hq_ne]
    · simp [hp, Ne.symm hp]
  have hNE : ∀ p q : Fin n,
      (N * Matrix.single (L a) (R b) (1 : ℂ)) p q =
        w a * Matrix.single (R a) (R b) (1 : ℂ) p q := by
    intro p q
    rw [mul_single_apply_eq]
    by_cases hq : q = R b
    · subst hq
      dsimp only [N, lowerLeftMat, R, rightHalfIdx, L, leftHalfIdx, f]
      have hLa : a.val < n / 2 := a.2
      simp only [Matrix.of_apply, ↓reduceIte, hLa, ↓reduceDIte]
      by_cases hp : n - n / 2 ≤ p.val
      · simp only [hp, ↓reduceDIte]
        have hLa_fin : (⟨a.val, hLa⟩ : Fin (n / 2)) = a := Fin.ext rfl
        rw [hLa_fin]
        by_cases hpa : (⟨p.val - (n - n / 2), by omega⟩ : Fin (n / 2)) = a
        · have hp_eq : p = ⟨n - n / 2 + a.val, by omega⟩ := by
            apply Fin.ext
            have hv := congrArg Fin.val hpa
            dsimp only at hv ⊢
            omega
          simp only [hpa, ↓reduceIte]
          rw [hp_eq]
          simp
        · have hp_ne : (⟨n - n / 2 + a.val, by omega⟩ : Fin n) ≠ p := fun h ↦ by
            apply hpa
            apply Fin.ext
            have hv := congrArg Fin.val h
            dsimp only at hv ⊢
            omega
          simp [hpa, hp_ne]
      · have hp_ne : (⟨n - n / 2 + a.val, by omega⟩ : Fin n) ≠ p := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        simp [hp, hp_ne]
    · simp [hq, Ne.symm hq]
  ext i j
  change ((single (L a) (R b) (leftHalfIdx_ne_rightHalfIdx hn2 a b) 1).1 i j +
    ((Matrix.single (L a) (R b) (1 : ℂ) * N) i j -
      (N * Matrix.single (L a) (R b) (1 : ℂ)) i j) -
    (N * Matrix.single (L a) (R b) (1 : ℂ) * N) i j) =
    (single (L a) (R b) (leftHalfIdx_ne_rightHalfIdx hn2 a b) 1).1 i j -
      (single (R a) (L b) (leftHalfIdx_ne_rightHalfIdx hn2 b a).symm (w a * w b)).1 i j +
      (w b * Matrix.single (L a) (L b) (1 : ℂ) i j -
        w a * Matrix.single (R a) (R b) (1 : ℂ) i j)
  have hNEN : (N * Matrix.single (L a) (R b) (1 : ℂ) * N) i j =
      (single (R a) (L b) (leftHalfIdx_ne_rightHalfIdx hn2 b a).symm (w a * w b)).1 i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (R b)]
    · rw [hNE i (R b)]
      by_cases hi : R a = i
      · subst hi
        simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one, val_single, true_and]
        dsimp only [N, lowerLeftMat, R, rightHalfIdx, L, leftHalfIdx, f]
        have hRb : n - n / 2 ≤ n - n / 2 + b.val := by omega
        simp only [Matrix.of_apply, hRb, ↓reduceDIte]
        by_cases hj : j.val < n / 2
        · simp only [hj, ↓reduceDIte]
          have hidx : (⟨n - n / 2 + b.val - (n - n / 2), by omega⟩ : Fin (n / 2)) = b := by
            apply Fin.ext
            dsimp only
            omega
          rw [hidx]
          by_cases hbj : b = ⟨j.val, hj⟩
          · have hj_eq : j = ⟨b.val, by omega⟩ := by
              apply Fin.ext
              have hv := congrArg Fin.val hbj
              dsimp only at hv ⊢
              exact hv.symm
            rw [← hbj, hj_eq]
            simp
          · have hj_ne : (⟨b.val, by omega⟩ : Fin n) ≠ j := fun h ↦ by
              apply hbj
              apply Fin.ext
              have hv := congrArg Fin.val h
              dsimp only at hv ⊢
              exact hv
            simp [hbj, hj_ne]
        · have hj_ne : (⟨b.val, by omega⟩ : Fin n) ≠ j := fun h ↦ by
            have hv := congrArg Fin.val h
            dsimp only at hv
            exact hj (hv ▸ b.2)
          simp [hj, hj_ne]
      · simp [hi, val_single]
    · intro r _ hr
      have h0 : (N * Matrix.single (L a) (R b) (1 : ℂ)) i r = 0 := by
        rw [mul_single_apply_eq]
        simp [hr]
      rw [h0, zero_mul]
    · intro hb
      exact absurd (Finset.mem_univ (R b)) hb
  rw [hEN i j, hNE i j, hNEN]
  ring

private def lowerLeftShiftGL {n : ℕ} (hn2 : 2 ≤ n) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  glOfSqZero (lowerLeftMat hn2 fun c d ↦ if d.val = c.val + 1 then 1 else 0)
    (lowerLeftMat_sq_zero hn2 _)

private lemma glConjRep_lowerLeftShiftGL_single {n : ℕ} (hn2 : 2 ≤ n)
    (c : Fin (n / 2)) (hc : c.val + 1 < n / 2) :
    let L := leftHalfIdx hn2
    let R := rightHalfIdx hn2
    let c' : Fin (n / 2) := ⟨c.val + 1, hc⟩
    glConjRep n (MulOpposite.op (lowerLeftShiftGL hn2))
        (single (L c') (R c) (leftHalfIdx_ne_rightHalfIdx hn2 c' c) 1) =
      single (L c') (R c) (leftHalfIdx_ne_rightHalfIdx hn2 c' c) 1 -
        single (R c) (L c') (leftHalfIdx_ne_rightHalfIdx hn2 c' c).symm 1 +
        singleSubSingle (L c') (R c) 1 := by
  intro L R c'
  apply Subtype.ext
  let f : Fin (n / 2) → Fin (n / 2) → ℂ := fun a d ↦ if d.val = a.val + 1 then 1 else 0
  let N : Matrix (Fin n) (Fin n) ℂ := lowerLeftMat hn2 f
  change (glConjRep n (MulOpposite.op (glOfSqZero N (lowerLeftMat_sq_zero hn2 f)))
    (single (L c') (R c) (leftHalfIdx_ne_rightHalfIdx hn2 c' c) 1)).1 = _
  rw [glConjRep_glOfSqZero_val]
  have hEN : ∀ p q : Fin n,
      (Matrix.single (L c') (R c) (1 : ℂ) * N) p q =
        Matrix.single (L c') (L c') (1 : ℂ) p q := by
    intro p q
    rw [single_mul_apply_eq]
    by_cases hp : p = L c'
    · subst hp
      dsimp only [N, lowerLeftMat, R, rightHalfIdx, L, leftHalfIdx, f, c']
      have hRc : n - n / 2 ≤ n - n / 2 + c.val := by omega
      simp only [Matrix.of_apply, ↓reduceIte, hRc, ↓reduceDIte]
      have hsub : n - n / 2 + c.val - (n - n / 2) = c.val := by omega
      by_cases hq : q.val < n / 2
      · simp only [hq, ↓reduceDIte, hsub]
        by_cases hcq : q.val = c.val + 1
        · have hq_eq : (⟨c.val + 1, by omega⟩ : Fin n) = q := by
            apply Fin.ext
            dsimp only
            exact hcq.symm
          simp only [hcq, ↓reduceIte]
          rw [hq_eq]
          simp
        · have hq_ne : (⟨c.val + 1, by omega⟩ : Fin n) ≠ q := fun h ↦ by
            apply hcq
            have hv := congrArg Fin.val h
            dsimp only at hv
            exact hv.symm
          simp [hcq, hq_ne]
      · have hq_ne : (⟨c.val + 1, by omega⟩ : Fin n) ≠ q := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        simp [hq, hq_ne]
    · simp [hp, Ne.symm hp]
  have hNE : ∀ p q : Fin n,
      (N * Matrix.single (L c') (R c) (1 : ℂ)) p q =
        Matrix.single (R c) (R c) (1 : ℂ) p q := by
    intro p q
    rw [mul_single_apply_eq]
    by_cases hq : q = R c
    · subst hq
      dsimp only [N, lowerLeftMat, R, rightHalfIdx, L, leftHalfIdx, f, c']
      simp only [Matrix.of_apply, ↓reduceIte, hc, ↓reduceDIte]
      by_cases hp : n - n / 2 ≤ p.val
      · simp only [hp, ↓reduceDIte]
        by_cases hpc : c.val + 1 = p.val - (n - n / 2) + 1
        · have hp_eq : (⟨n - n / 2 + c.val, by omega⟩ : Fin n) = p := by
            apply Fin.ext
            dsimp only
            omega
          simp only [hpc, ↓reduceIte]
          rw [hp_eq]
          simp
        · have hpc' : c.val ≠ p.val - (n - n / 2) := by omega
          have hp_ne : (⟨n - n / 2 + c.val, by omega⟩ : Fin n) ≠ p := fun h ↦ by
            have hv := congrArg Fin.val h
            dsimp only at hv
            exact hpc' (by omega)
          simp [hpc', hp_ne]
      · have hp_ne : (⟨n - n / 2 + c.val, by omega⟩ : Fin n) ≠ p := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        simp [hp, hp_ne]
    · simp [hq, Ne.symm hq]
  ext i j
  change ((single (L c') (R c) (leftHalfIdx_ne_rightHalfIdx hn2 c' c) 1).1 i j +
    ((Matrix.single (L c') (R c) (1 : ℂ) * N) i j -
      (N * Matrix.single (L c') (R c) (1 : ℂ)) i j) -
    (N * Matrix.single (L c') (R c) (1 : ℂ) * N) i j) =
    (single (L c') (R c) (leftHalfIdx_ne_rightHalfIdx hn2 c' c) 1).1 i j -
      (single (R c) (L c') (leftHalfIdx_ne_rightHalfIdx hn2 c' c).symm 1).1 i j +
      (singleSubSingle (L c') (R c) 1).1 i j
  have hNEN : (N * Matrix.single (L c') (R c) (1 : ℂ) * N) i j =
      (single (R c) (L c') (leftHalfIdx_ne_rightHalfIdx hn2 c' c).symm 1).1 i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (R c)]
    · rw [hNE i (R c)]
      by_cases hi : R c = i
      · subst hi
        simp only [Matrix.single_apply, and_self, ↓reduceIte, one_mul, val_single, true_and]
        dsimp only [N, lowerLeftMat, R, rightHalfIdx, L, leftHalfIdx, f, c']
        have hRc : n - n / 2 ≤ n - n / 2 + c.val := by omega
        have hsub : n - n / 2 + c.val - (n - n / 2) = c.val := by omega
        simp only [Matrix.of_apply, hRc, ↓reduceDIte]
        by_cases hj : j.val < n / 2
        · simp only [hj, ↓reduceDIte, hsub]
          by_cases hcj : j.val = c.val + 1
          · simp only [hcj, ↓reduceIte]
            have hj_eq : j = ⟨c.val + 1, by omega⟩ := by
              apply Fin.ext
              dsimp only
              exact hcj
            rw [hj_eq]
            simp
          · have hj_ne : (⟨c.val + 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
              apply hcj
              have hv := congrArg Fin.val h
              dsimp only at hv
              exact hv.symm
            simp [hcj, hj_ne]
        · have hj_ne : (⟨c.val + 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          simp [hj, hj_ne]
      · simp [hi, val_single]
    · intro r _ hr
      have h0 : (N * Matrix.single (L c') (R c) (1 : ℂ)) i r = 0 := by
        rw [mul_single_apply_eq]
        simp [hr]
      rw [h0, zero_mul]
    · intro hc_mem
      exact absurd (Finset.mem_univ (R c)) hc_mem
  rw [hEN i j, hNE i j, hNEN, val_singleSubSingle, Matrix.sub_apply]
  ring

private lemma single_qp_sq_zero {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    Matrix.single q p (1 : ℂ) * Matrix.single q p (1 : ℂ) = 0 := by
  ext i j
  rw [single_mul_apply_eq, Matrix.zero_apply]
  by_cases hi : i = q
  · simp [hi, hpq.symm]
  · simp [hi]

private def oppositeTransvectionGL {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  glOfSqZero (Matrix.single q p 1) (single_qp_sq_zero hpq)

private lemma glConjRep_oppositeTransvectionGL_single {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    glConjRep n (MulOpposite.op (oppositeTransvectionGL hpq)) (single p q hpq 1) =
      single p q hpq 1 - single q p hpq.symm 1 + singleSubSingle p q 1 := by
  apply Subtype.ext
  let N : Matrix (Fin n) (Fin n) ℂ := Matrix.single q p 1
  have hN2 : N * N = 0 := single_qp_sq_zero hpq
  change (glConjRep n (MulOpposite.op (glOfSqZero N hN2)) (single p q hpq 1)).1 = _
  rw [glConjRep_glOfSqZero_val]
  have hEN : Matrix.single p q (1 : ℂ) * N = Matrix.single p p 1 := by
    ext i j
    rw [single_mul_apply_eq]
    by_cases hi : i = p
    · simp [N, hi, Matrix.single_apply]
    · simp [hi, Ne.symm hi]
  have hNE : N * Matrix.single p q (1 : ℂ) = Matrix.single q q 1 := by
    ext i j
    rw [mul_single_apply_eq]
    by_cases hj : j = q
    · simp [N, hj, Matrix.single_apply]
    · simp [hj, Ne.symm hj]
  have hNEN : N * Matrix.single p q (1 : ℂ) * N = Matrix.single q p 1 := by
    rw [hNE]
    ext i j
    rw [single_mul_apply_eq]
    by_cases hi : i = q
    · subst hi
      simp [N]
    · simp [hi, Ne.symm hi]
  change (single p q hpq 1).1 + (Matrix.single p q 1 * N - N * Matrix.single p q 1) -
    N * Matrix.single p q 1 * N = _
  rw [hNEN, hEN, hNE]
  ext i j
  simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub,
    val_single, val_singleSubSingle, Matrix.add_apply, Matrix.sub_apply]
  ring

private def swapLRPerm {n : ℕ} (hn2 : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun p :=
    if hpL : p.val < n / 2 then
      ⟨n - n / 2 + p.val, by omega⟩
    else if hpR : n - n / 2 ≤ p.val then
      ⟨p.val - (n - n / 2), by omega⟩
    else
      p
  invFun p :=
    if hpL : p.val < n / 2 then
      ⟨n - n / 2 + p.val, by omega⟩
    else if hpR : n - n / 2 ≤ p.val then
      ⟨p.val - (n - n / 2), by omega⟩
    else
      p
  left_inv p := by
    by_cases hpL : p.val < n / 2
    · have hnotL : ¬ (n - n / 2 + p.val < n / 2) := by omega
      have hR : n - n / 2 ≤ n - n / 2 + p.val := by omega
      simp only [hpL, ↓reduceDIte, hnotL, hR]
      apply Fin.ext
      dsimp only
      omega
    · by_cases hpR : n - n / 2 ≤ p.val
      · have hL : p.val - (n - n / 2) < n / 2 := by
          have hp_lt := p.2
          omega
        simp only [hpL, hpR, ↓reduceDIte, hL]
        apply Fin.ext
        dsimp only
        omega
      · simp [hpL, hpR]
  right_inv p := by
    by_cases hpL : p.val < n / 2
    · have hnotL : ¬ (n - n / 2 + p.val < n / 2) := by omega
      have hR : n - n / 2 ≤ n - n / 2 + p.val := by omega
      simp only [hpL, ↓reduceDIte, hnotL, hR]
      apply Fin.ext
      dsimp only
      omega
    · by_cases hpR : n - n / 2 ≤ p.val
      · have hL : p.val - (n - n / 2) < n / 2 := by
          have hp_lt := p.2
          omega
        simp only [hpL, hpR, ↓reduceDIte, hL]
        apply Fin.ext
        dsimp only
        omega
      · simp [hpL, hpR]

private lemma swapLRPerm_left {n : ℕ} (hn2 : 2 ≤ n) (a : Fin (n / 2)) :
    swapLRPerm hn2 (leftHalfIdx hn2 a) = rightHalfIdx hn2 a := by
  dsimp only [swapLRPerm, leftHalfIdx, rightHalfIdx, Equiv.coe_fn_mk]
  simp [a.2]

private lemma swapLRPerm_right {n : ℕ} (hn2 : 2 ≤ n) (a : Fin (n / 2)) :
    swapLRPerm hn2 (rightHalfIdx hn2 a) = leftHalfIdx hn2 a := by
  dsimp only [swapLRPerm, leftHalfIdx, rightHalfIdx, Equiv.coe_fn_mk]
  have hnotL : ¬ (n - n / 2 + a.val < n / 2) := by omega
  have hR : n - n / 2 ≤ n - n / 2 + a.val := by omega
  simp only [hnotL, hR, ↓reduceDIte]
  apply Fin.ext
  dsimp only
  omega

private def swapLRGL {n : ℕ} (hn2 : 2 ≤ n) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if j = swapLRPerm hn2 i then 1 else 0
  have hP2 : P * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (swapLRPerm hn2 i)]
    · have invol : swapLRPerm hn2 (swapLRPerm hn2 i) = i := (swapLRPerm hn2).left_inv i
      by_cases hij : i = j
      · subst hij
        simp [P, invol]
      · simp [P, invol, hij, Ne.symm hij]
    · intro r _ hri
      simp [P, hri]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  ⟨P, P, hP2, hP2⟩

private lemma glConjRep_swapLRGL_single {n : ℕ} (hn2 : 2 ≤ n)
    {p q : Fin n} (hpq : p ≠ q) :
    glConjRep n (MulOpposite.op (swapLRGL hn2)) (single p q hpq 1) =
      single (swapLRPerm hn2 p) (swapLRPerm hn2 q) ((swapLRPerm hn2).injective.ne hpq) 1 := by
  apply Subtype.ext
  let τ := swapLRPerm hn2
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if j = τ i then (1 : ℂ) else 0
  have hP_val : (swapLRGL hn2 : Matrix (Fin n) (Fin n) ℂ) = P := rfl
  have hP_inv : ((swapLRGL hn2 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = P :=
    Matrix.inv_eq_right_inv (swapLRGL hn2).val_inv
  have invol : ∀ x : Fin n, τ (τ x) = x := τ.left_inv
  change ((swapLRGL hn2 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * (single p q hpq 1).1 *
    (swapLRGL hn2 : Matrix (Fin n) (Fin n) ℂ) =
      (single (τ p) (τ q) (τ.injective.ne hpq) 1).1
  rw [hP_inv, hP_val, val_single, val_single]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · simp only [P, Matrix.of_apply, Matrix.single_apply, and_self, ↓reduceIte, mul_one]
      by_cases hi : p = τ i
      · by_cases hj : j = τ q
        · simp [hi, hj, invol i]
        · simp [hi, hj, Ne.symm hj, invol i]
      · have hpi : τ p ≠ i := fun h ↦ hi (by rw [← h, invol])
        simp [hi, hpi]
    · intro r _ hrp
      simp [P, hrp.symm]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · intro r _ hrq
    have h0 : (P * Matrix.single p q (1 : ℂ)) i r = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [P, hrq.symm]
    rw [h0, zero_mul]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

private lemma val_sum_sl_aux {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → sl (Fin n) ℂ) :
    ((∑ x ∈ s, f x : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ∑ x ∈ s, (f x : Matrix (Fin n) (Fin n) ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private lemma sl_eq_sum_units_and_diag_base {n : ℕ} (base : Fin n) (X : sl (Fin n) ℂ) :
    X = (∑ p : Fin n, ∑ q : Fin n, if h : p ≠ q then single p q h (X.1 p q) else 0) +
      ∑ p : Fin n, singleSubSingle p base (X.1 p p) := by
  apply Subtype.ext
  have hrhs :
      ((∑ p : Fin n, ∑ q : Fin n, if h : p ≠ q then single p q h (X.1 p q) else 0) +
        ∑ p : Fin n, singleSubSingle p base (X.1 p p)).1 =
      (∑ p : Fin n, ∑ q : Fin n, (if h : p ≠ q then single p q h (X.1 p q) else 0).1) +
        ∑ p : Fin n, (singleSubSingle p base (X.1 p p)).1 := by
    change ((∑ p : Fin n, ∑ q : Fin n, if h : p ≠ q then single p q h (X.1 p q) else 0).1 +
      (∑ p : Fin n, singleSubSingle p base (X.1 p p)).1) = _
    rw [val_sum_sl_aux, val_sum_sl_aux]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ val_sum_sl_aux _ _
  rw [hrhs]
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    have hoff0 :
        (∑ p : Fin n, ∑ q : Fin n,
          (if h : p ≠ q then single p q h (X.1 p q) else 0).1 i i) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      split_ifs with h
      · rw [val_single, Matrix.single_apply, ite_eq_right_iff]
        rintro ⟨rfl, rfl⟩
        exact absurd rfl h
      · rfl
    rw [hoff0, zero_add]
    rcases eq_or_ne i base with rfl | hib
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hself : (singleSubSingle i i (X.1 i i)).1 i i = 0 := by simp [val_singleSubSingle]
      rw [hself, zero_add]
      have hrest :
          (∑ p ∈ Finset.univ.erase i, (singleSubSingle p i (X.1 p p)).1 i i) =
            - ∑ p ∈ Finset.univ.erase i, X.1 p p := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpi : p ≠ i := (Finset.mem_erase.mp hp).1
        simp [val_singleSubSingle, hpi]
      rw [hrest]
      have htr : ∑ p : Fin n, X.1 p p = 0 := sum_diag_eq_zero_of_mem_sl X
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at htr
      exact eq_neg_of_add_eq_zero_left htr
    · rw [Finset.sum_eq_single i]
      · simp [val_singleSubSingle, hib.symm]
      · intro p _ hpi
        simp [val_singleSubSingle, hpi, hib.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  · have hdiag0 : (∑ p : Fin n, (singleSubSingle p base (X.1 p p)).1 i j) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
      have h1 : ¬ (p = i ∧ p = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
      have h2 : ¬ (base = i ∧ base = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
      simp [h1, h2]
    rw [hdiag0, add_zero, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [hij, val_single]
    · intro q _ hqj
      split_ifs
      · simp [val_single, hqj]
      · rfl
    · intro hj
      exact absurd (Finset.mem_univ j) hj
    · intro p _ hpi
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      split_ifs
      · simp [val_single, hpi]
      · rfl
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- **Section 2.5 (`[JezernikSpenko, Lemma 5.1]`)**: The `SL_n(ℂ)`-additive diameter of
`sl_n(ℂ)` with respect to `middleUpperRightBlock n` (`\mathcal B`) is at most `8`. -/
theorem slConjAddDiam_middleUpperRightBlock_le_eight (n : ℕ) :
    slConjAddDiam (middleUpperRightBlock n) ≤ 8 := by
  rw [← glConjAddDiam_eq_slConjAddDiam]
  by_cases hn2 : 2 ≤ n
  · set k : ℕ := n / 2
    have hk1 : 1 ≤ k := by omega
    let L := leftHalfIdx hn2
    let R := rightHalfIdx hn2
    let B := middleUpperRightBlock n
    let zero_k : Fin k := ⟨0, hk1⟩
    let l₀ : Fin n := L zero_k
    let mid : Fin n := ⟨k, by omega⟩
    have hl₀_ne_mid : l₀ ≠ mid := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [l₀, L, leftHalfIdx, zero_k, mid] at hv
      omega
    let g₀ : Matrix.GeneralLinearGroup (Fin n) ℂ := 1
    let g₁ : Matrix.GeneralLinearGroup (Fin n) ℂ := swapLRGL hn2
    let g₂ : Matrix.GeneralLinearGroup (Fin n) ℂ := lowerLeftDiagGL hn2 fun _ ↦ 1
    let g₃ : Matrix.GeneralLinearGroup (Fin n) ℂ := lowerLeftDiagGL hn2 fun c ↦ (c.val : ℂ)
    let g₄ : Matrix.GeneralLinearGroup (Fin n) ℂ := lowerLeftShiftGL hn2
    let g₅ : Matrix.GeneralLinearGroup (Fin n) ℂ := oppositeTransvectionGL hl₀_ne_mid
    let g_vec : Fin 6 → Matrix.GeneralLinearGroup (Fin n) ℂ := ![g₀, g₁, g₂, g₃, g₄, g₅]
    let W : Submodule ℂ (sl (Fin n) ℂ) :=
      ⨆ r : Fin 6, groupTranslate (glConjRep n) B (MulOpposite.op (g_vec r))
    have hmem_W : ∀ (r : Fin 6) {X : sl (Fin n) ℂ},
        X ∈ B → glConjRep n (MulOpposite.op (g_vec r)) X ∈ W := by
      intro r X hX
      exact Submodule.mem_iSup_of_mem r (Submodule.mem_map_of_mem hX)
    have hLR_W : ∀ a b : Fin k, single (L a) (R b) (leftHalfIdx_ne_rightHalfIdx hn2 a b) 1 ∈ W := by
      intro a b
      simpa [g_vec, g₀] using hmem_W 0 (single_left_right_mem_middleUpperRightBlock hn2 a b)
    have hRL_W : ∀ a b : Fin k,
        single (R a) (L b) (leftHalfIdx_ne_rightHalfIdx hn2 b a).symm 1 ∈ W := by
      intro a b
      have h := hmem_W 1 (single_left_right_mem_middleUpperRightBlock hn2 a b)
      change glConjRep n (MulOpposite.op g₁) _ ∈ W at h
      rw [glConjRep_swapLRGL_single hn2] at h
      have h1 : swapLRPerm hn2 (L a) = R a := swapLRPerm_left hn2 a
      have h2 : swapLRPerm hn2 (R b) = L b := swapLRPerm_right hn2 b
      convert h using 1
      apply Subtype.ext
      rw [val_single, val_single, h1, h2]
    have hdiff_W : ∀ a b : Fin k,
        (⟨Matrix.single (L a) (L b) 1 - Matrix.single (R a) (R b) 1, by
          rw [mem_sl_trace_iff, trace_sub]
          by_cases hab : a = b
          · subst hab
            simp [Matrix.trace]
          · have hLaLb : L a ≠ L b := (leftHalfIdx_injective hn2).ne hab
            have hRaRb : R a ≠ R b := (rightHalfIdx_injective hn2).ne hab
            have ht1 : (Matrix.single (L a) (L b) (1 : ℂ)).trace = 0 := by
              rw [Matrix.trace]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              simp only [Matrix.diag_apply, Matrix.single_apply, ite_eq_right_iff, and_imp]
              rintro rfl hrb
              exact absurd hrb.symm hLaLb
            have ht2 : (Matrix.single (R a) (R b) (1 : ℂ)).trace = 0 := by
              rw [Matrix.trace]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              simp only [Matrix.diag_apply, Matrix.single_apply, ite_eq_right_iff, and_imp]
              rintro rfl hrb
              exact absurd hrb.symm hRaRb
            rw [ht1, ht2, sub_self]⟩ : sl (Fin n) ℂ) ∈ W := by
      intro a b
      have h2 := hmem_W 2 (single_left_right_mem_middleUpperRightBlock hn2 a b)
      change glConjRep n (MulOpposite.op g₂) _ ∈ W at h2
      rw [glConjRep_lowerLeftDiagGL_single hn2 (fun _ ↦ 1) a b] at h2
      have hsub := W.add_mem (W.sub_mem h2 (hLR_W a b)) (hRL_W a b)
      convert hsub using 1
      apply Subtype.ext
      ext i j
      simp [val_single]
      ring
    have hdiag_LR_W : ∀ a : Fin k, singleSubSingle (L a) (R a) 1 ∈ W := by
      intro a
      convert hdiff_W a a using 1
      apply Subtype.ext
      simp [val_singleSubSingle]
    have hLL_W : ∀ {a b : Fin k} (hab : a ≠ b),
        single (L a) (L b) ((leftHalfIdx_injective hn2).ne hab) 1 ∈ W := by
      intro a b hab
      have h3 := hmem_W 3 (single_left_right_mem_middleUpperRightBlock hn2 a b)
      change glConjRep n (MulOpposite.op g₃) _ ∈ W at h3
      rw [glConjRep_lowerLeftDiagGL_single hn2 (fun c ↦ (c.val : ℂ)) a b] at h3
      have hrl_smul : single (R a) (L b) (leftHalfIdx_ne_rightHalfIdx hn2 b a).symm
          ((a.val : ℂ) * (b.val : ℂ)) ∈ W := by
        have hsm : single (R a) (L b) (leftHalfIdx_ne_rightHalfIdx hn2 b a).symm
            ((a.val : ℂ) * (b.val : ℂ)) =
            ((a.val : ℂ) * (b.val : ℂ)) •
              single (R a) (L b) (leftHalfIdx_ne_rightHalfIdx hn2 b a).symm 1 :=
          Subtype.ext <| by
            ext i j
            simp [val_single, Matrix.single_apply]
        rw [hsm]
        exact W.smul_mem _ (hRL_W a b)
      have hcomb := W.sub_mem (W.add_mem (W.sub_mem h3 (hLR_W a b)) hrl_smul)
        (W.smul_mem (a.val : ℂ) (hdiff_W a b))
      have hcomb_eq :
          ((b.val : ℂ) - (a.val : ℂ)) •
            single (L a) (L b) ((leftHalfIdx_injective hn2).ne hab) 1 ∈ W := by
        convert hcomb using 1
        apply Subtype.ext
        ext i j
        change ((b.val : ℂ) - (a.val : ℂ)) * Matrix.single (L a) (L b) (1 : ℂ) i j = _
        simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, SetLike.val_smul, val_single,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, L, R]
        ring
      have hne_c : (b.val : ℂ) - (a.val : ℂ) ≠ 0 := by
        refine sub_ne_zero.mpr ?_
        exact Nat.cast_injective.ne (Fin.val_ne_of_ne hab.symm)
      have hinv := W.smul_mem ((b.val : ℂ) - (a.val : ℂ))⁻¹ hcomb_eq
      rwa [smul_smul, inv_mul_cancel₀ hne_c, one_smul] at hinv
    have hRR_W : ∀ {a b : Fin k} (hab : a ≠ b),
        single (R a) (R b) ((rightHalfIdx_injective hn2).ne hab) 1 ∈ W := by
      intro a b hab
      have hsub := W.sub_mem (hLL_W hab) (hdiff_W a b)
      convert hsub using 1
      apply Subtype.ext
      ext i j
      simp [val_single]
    have hdiag_step_W : ∀ (c : Fin k) (hc : c.val + 1 < k),
        singleSubSingle (L ⟨c.val + 1, hc⟩) (L c) 1 ∈ W := by
      intro c hc
      let c' : Fin k := ⟨c.val + 1, hc⟩
      have h4 := hmem_W 4 (single_left_right_mem_middleUpperRightBlock hn2 c' c)
      change glConjRep n (MulOpposite.op g₄) _ ∈ W at h4
      rw [glConjRep_lowerLeftShiftGL_single hn2 c hc] at h4
      have h1 : singleSubSingle (L c') (R c) 1 ∈ W := by
        have hs := W.add_mem (W.sub_mem h4 (hLR_W c' c)) (hRL_W c c')
        convert hs using 1
        apply Subtype.ext
        ext i j
        simp [val_single, val_singleSubSingle]
        ring
      have h2 := W.sub_mem h1 (hdiag_LR_W c)
      convert h2 using 1
      apply Subtype.ext
      ext i j
      simp [val_singleSubSingle, c']
    have hdiag_L0_W : ∀ a : Fin k, singleSubSingle (L a) l₀ 1 ∈ W := by
      intro ⟨m, hm⟩
      induction m with
      | zero =>
        have h0 : singleSubSingle l₀ l₀ (1 : ℂ) = 0 :=
          Subtype.ext <| by simp [val_singleSubSingle]
        change singleSubSingle l₀ l₀ 1 ∈ W
        rw [h0]
        exact W.zero_mem
      | succ m ih =>
        have hm_lt : m < k := Nat.lt_of_succ_lt hm
        have hprev : singleSubSingle (L ⟨m, hm_lt⟩) l₀ 1 ∈ W := ih hm_lt
        have hstep : singleSubSingle (L ⟨m + 1, hm⟩) (L ⟨m, hm_lt⟩) 1 ∈ W :=
          hdiag_step_W ⟨m, hm_lt⟩ hm
        have hadd := W.add_mem hstep hprev
        convert hadd using 1
        apply Subtype.ext
        ext i j
        simp [val_singleSubSingle]
    have hdiag_R0_W : ∀ a : Fin k, singleSubSingle (R a) l₀ 1 ∈ W := by
      intro a
      have hsub := W.sub_mem (hdiag_L0_W a) (hdiag_LR_W a)
      convert hsub using 1
      apply Subtype.ext
      ext i j
      simp [val_singleSubSingle]
    have htri_idx : ∀ p : Fin n,
        (∃ a : Fin k, p = L a) ∨ (∃ b : Fin k, p = R b) ∨ (¬ Even n ∧ p = mid) := by
      intro p
      by_cases hpL : p.val < k
      · exact Or.inl ⟨⟨p.val, hpL⟩, Fin.ext rfl⟩
      · by_cases hpR : n - k ≤ p.val
        · refine Or.inr (Or.inl ⟨⟨p.val - (n - k), by omega⟩, ?_⟩)
          apply Fin.ext
          dsimp [R, rightHalfIdx]
          omega
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · intro hev
            obtain ⟨r, hr⟩ := hev
            omega
          · apply Fin.ext
            dsimp [mid]
            omega
    have hodd_Lmid_B : ¬ Even n → ∀ a : Fin k,
        single (L a) mid (by
          intro h
          have hv := congrArg Fin.val h
          dsimp [L, leftHalfIdx, mid] at hv
          have := a.2
          omega) 1 ∈ B := by
      intro hnot_ev a
      have hn1 : 1 ≤ n := by omega
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnot_ev
      have hm₀_eq : (n - 1) / 2 = k := by omega
      let m₀ : Fin n := ⟨(n - 1) / 2, by omega⟩
      have ha_le : L a ≤ m₀ := by
        change a.val ≤ (n - 1) / 2
        have := a.2
        omega
      have hmid_ge : m₀ ≤ mid := by
        change (n - 1) / 2 ≤ k
        omega
      simp only [B, middleUpperRightBlock, hn1, ↓reduceDIte, hnot_ev, ↓reduceIte]
      exact single_mem_upperRightBlock _ ha_le hmid_ge 1
    have hodd_midR_B : ∀ (hnot_ev : ¬ Even n) (b : Fin k),
        single mid (R b) (by
          intro h
          have hv := congrArg Fin.val h
          dsimp [R, rightHalfIdx, mid] at hv
          obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnot_ev
          omega) 1 ∈ B := by
      intro hnot_ev b
      have hn1 : 1 ≤ n := by omega
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnot_ev
      let m₀ : Fin n := ⟨(n - 1) / 2, by omega⟩
      have hmid_le : mid ≤ m₀ := by
        change k ≤ (n - 1) / 2
        omega
      have hb_ge : m₀ ≤ R b := by
        change (n - 1) / 2 ≤ n - k + b.val
        omega
      simp only [B, middleUpperRightBlock, hn1, ↓reduceDIte, hnot_ev, ↓reduceIte]
      exact single_mem_upperRightBlock _ hmid_le hb_ge 1
    have hodd_mid_units : ∀ (hnot_ev : ¬ Even n) (a : Fin k),
        single (L a) mid (by
            intro h
            have hv := congrArg Fin.val h
            dsimp [L, leftHalfIdx, mid] at hv
            have := a.2
            omega) 1 ∈ W ∧
          single (R a) mid (by
            intro h
            have hv := congrArg Fin.val h
            dsimp [R, rightHalfIdx, mid] at hv
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnot_ev
            omega) 1 ∈ W ∧
          single mid (R a) (by
            intro h
            have hv := congrArg Fin.val h
            dsimp [R, rightHalfIdx, mid] at hv
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnot_ev
            omega) 1 ∈ W ∧
          single mid (L a) (by
            intro h
            have hv := congrArg Fin.val h
            dsimp [L, leftHalfIdx, mid] at hv
            have := a.2
            omega) 1 ∈ W := by
      intro hnot_ev a
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hnot_ev
      have hswap_mid : swapLRPerm hn2 mid = mid := by
        dsimp only [swapLRPerm, mid, Equiv.coe_fn_mk]
        split_ifs with h1 h2
        · exfalso
          omega
        · exfalso
          omega
        · rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [g_vec, g₀] using hmem_W 0 (hodd_Lmid_B hnot_ev a)
      · have hs := hmem_W 1 (hodd_Lmid_B hnot_ev a)
        change glConjRep n (MulOpposite.op g₁) _ ∈ W at hs
        rw [glConjRep_swapLRGL_single hn2] at hs
        convert hs using 1
        apply Subtype.ext
        rw [val_single, val_single, swapLRPerm_left hn2 a, hswap_mid]
      · simpa [g_vec, g₀] using hmem_W 0 (hodd_midR_B hnot_ev a)
      · have hs := hmem_W 1 (hodd_midR_B hnot_ev a)
        change glConjRep n (MulOpposite.op g₁) _ ∈ W at hs
        rw [glConjRep_swapLRGL_single hn2] at hs
        convert hs using 1
        apply Subtype.ext
        rw [val_single, val_single, hswap_mid, swapLRPerm_right hn2 a]
    have hoff_all_W : ∀ (p q : Fin n) (hpq : p ≠ q), single p q hpq 1 ∈ W := by
      intro p q hpq
      rcases htri_idx p with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨hnot_ev, rfl⟩
      · rcases htri_idx q with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨hnot_ev, rfl⟩
        · have hab : a ≠ b := fun h ↦ hpq (congrArg L h)
          exact hLL_W hab
        · exact hLR_W a b
        · exact (hodd_mid_units hnot_ev a).1
      · rcases htri_idx q with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨hnot_ev, rfl⟩
        · exact hRL_W a b
        · have hab : a ≠ b := fun h ↦ hpq (congrArg R h)
          exact hRR_W hab
        · exact (hodd_mid_units hnot_ev a).2.1
      · rcases htri_idx q with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨_, rfl⟩
        · exact (hodd_mid_units hnot_ev b).2.2.2
        · exact (hodd_mid_units hnot_ev b).2.2.1
        · exact absurd rfl hpq
    have hdiag_all_W : ∀ p : Fin n, singleSubSingle p l₀ 1 ∈ W := by
      intro p
      rcases htri_idx p with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨hnot_ev, rfl⟩
      · exact hdiag_L0_W a
      · exact hdiag_R0_W a
      · have h5 := hmem_W 5 (hodd_Lmid_B hnot_ev zero_k)
        change glConjRep n (MulOpposite.op g₅) (single l₀ mid hl₀_ne_mid 1) ∈ W at h5
        rw [glConjRep_oppositeTransvectionGL_single hl₀_ne_mid] at h5
        have h1 : single l₀ mid hl₀_ne_mid 1 ∈ W := (hodd_mid_units hnot_ev zero_k).1
        have h2 : single mid l₀ hl₀_ne_mid.symm 1 ∈ W := (hodd_mid_units hnot_ev zero_k).2.2.2
        have hl0_mid : singleSubSingle l₀ mid 1 ∈ W := by
          have hs := W.add_mem (W.sub_mem h5 h1) h2
          convert hs using 1
          apply Subtype.ext
          ext i j
          simp [val_single, val_singleSubSingle]
          ring
        have hneg := W.neg_mem hl0_mid
        convert hneg using 1
        apply Subtype.ext
        ext i j
        simp [val_singleSubSingle]
    have hW_top : W = ⊤ := by
      apply top_le_iff.mp
      intro X _
      rw [sl_eq_sum_units_and_diag_base l₀ X]
      refine W.add_mem (W.sum_mem fun p _ ↦ W.sum_mem fun q _ ↦ ?_) (W.sum_mem fun p _ ↦ ?_)
      · split_ifs with hpq
        · have hsm : single p q hpq (X.1 p q) = X.1 p q • single p q hpq 1 :=
            Subtype.ext <| by
              ext i j
              simp [val_single, Matrix.single_apply]
          rw [hsm]
          exact W.smul_mem _ (hoff_all_W p q hpq)
        · exact W.zero_mem
      · have hsm : singleSubSingle p l₀ (X.1 p p) = X.1 p p • singleSubSingle p l₀ 1 :=
          Subtype.ext <| by
            ext i j
            simp [val_singleSubSingle, Matrix.single_apply, mul_sub]
        rw [hsm]
        exact W.smul_mem _ (hdiag_all_W p)
    have hle6 : glConjAddDiam B ≤ (6 : ℕ) :=
      groupAddDiam_le_of_iSup_eq_top (by omega) hW_top
    exact le_trans hle6 (by norm_num)
  · have hsub : Subsingleton (sl (Fin n) ℂ) := subsingleton_sl_of_not_two_le hn2
    have hspan : (⨆ _ : Fin 1, groupTranslate (glConjRep n) (middleUpperRightBlock n) 1) = ⊤ :=
      Subsingleton.elim _ _
    exact le_trans (groupAddDiam_le_of_iSup_eq_top le_rfl hspan) (by norm_num)

/-- **Section 2.5 (`[JezernikSpenko, Proposition 5.2]`)**: If `U ≤ sl_n(ℂ)` is upper right block
closed and `dim U > 3 n^2 / 4 + n / 2`, then `slConjAddDiam U ≤ 8`. -/
theorem slConjAddDiam_le_eight_of_isUpperRightBlockClosed_of_finrank_gt {n : ℕ}
    {U : Submodule ℂ (sl (Fin n) ℂ)} (hU : IsUpperRightBlockClosed U)
    (hdim : (3 : ℝ) * (n : ℝ) ^ 2 / 4 + (n : ℝ) / 2 < (Module.finrank ℂ U : ℝ)) :
    slConjAddDiam U ≤ 8 := by
  by_cases hn2 : 2 ≤ n
  · have hn1 : 1 ≤ n := by omega
    have hdim_le := finrank_le_card_offDiagSupport_add_of_isUpperRightBlockClosed hU
    have hS_sub := offDiagSupport_subset_offDiagPairs U
    suffices hmid_le : middleUpperRightBlock n ≤ U by
      exact le_trans (groupAddDiam_mono (slConjRep n) hmid_le)
        (slConjAddDiam_middleUpperRightBlock_le_eight n)
    by_cases hev : Even n
    · have ⟨k, hk_add⟩ := hev
      have hn_eq : n = 2 * k := by omega
      have hk1 : 1 ≤ k := by omega
      let L_rect : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p ↦ k ≤ p.1.val ∧ p.2.val < k
      have hL_sub : L_rect ⊆ offDiagPairs n := by
        intro p hp
        simp only [L_rect, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [mem_offDiagPairs_iff]
        intro heq
        have hv := congrArg Fin.val heq
        omega
      have hL_card : L_rect.card = k * k := by
        have hbij : L_rect.card = (Finset.univ : Finset (Fin k × Fin k)).card := by
          symm
          refine Finset.card_bij
            (fun q _ ↦ (⟨k + q.1.val, by omega⟩, ⟨q.2.val, by omega⟩))
            (fun q _ ↦ ?_)
            (fun q₁ _ q₂ _ h ↦ ?_)
            (fun p hp ↦ ?_)
          · simp only [L_rect, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, q.2.2⟩
          · have h1 := congrArg (fun x : Fin n × Fin n ↦ x.1.val) h
            have h2 := congrArg (fun x : Fin n × Fin n ↦ x.2.val) h
            dsimp at h1 h2
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
          · simp only [L_rect, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨(⟨p.1.val - k, by omega⟩, ⟨p.2.val, hp.2⟩), Finset.mem_univ _,
              Prod.ext (Fin.ext ?_) (Fin.ext rfl)⟩
            dsimp
            omega
        rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hnot_disj : ¬ Disjoint (offDiagSupport U) L_rect := by
        intro hdisj
        have hunion_sub : offDiagSupport U ∪ L_rect ⊆ offDiagPairs n :=
          Finset.union_subset hS_sub hL_sub
        have hsum_le : (offDiagSupport U).card + L_rect.card ≤ (offDiagPairs n).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hunion_sub
        rw [hL_card, card_offDiagPairs] at hsum_le
        have hfin_nat : Module.finrank ℂ U ≤ 3 * k * k - 1 := by
          have hnn : n * (n - 1) + n = 4 * k * k := by
            have h1 : n * (n - 1) + n = n * (n - 1 + 1) := by ring
            have h2 : n - 1 + 1 = n := by omega
            rw [h1, h2, hn_eq]
            ring
          have hdim_add : Module.finrank ℂ U + 1 ≤ (offDiagSupport U).card + n := by omega
          have hadd1 : Module.finrank ℂ U + 1 ≤ 3 * k * k := by nlinarith
          omega
        have hfin_real : (Module.finrank ℂ U : ℝ) ≤ 3 * (k : ℝ) ^ 2 - 1 := by
          have hk_pos : 1 ≤ 3 * k * k := by nlinarith
          have hc : (Module.finrank ℂ U : ℝ) ≤ ((3 * k * k - 1 : ℕ) : ℝ) := by
            exact_mod_cast hfin_nat
          rw [Nat.cast_sub hk_pos] at hc
          push_cast at hc
          nlinarith
        have hn_real : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hn_eq
        rw [hn_real] at hdim
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
      obtain ⟨⟨i, j⟩, hij_S, hij_L⟩ := Finset.not_disjoint_iff.mp hnot_disj
      simp only [L_rect, Finset.mem_filter, Finset.mem_univ, true_and] at hij_L
      obtain ⟨hij_ne, hEij_U⟩ := mem_offDiagSupport_iff.mp hij_S
      have hB_le : upperRightBlock i j ≤ U :=
        hU _ hEij_U i j hij_ne (by simp [val_single])
      simp only [middleUpperRightBlock, hn1, ↓reduceDIte, hev, ↓reduceIte]
      refine sup_le ?_ ?_
      · refine (upperRightBlock_mono ?_ ?_).trans hB_le
        · change (n - 1) / 2 ≤ i.val
          omega
        · change j.val ≤ (n - 1) / 2
          omega
      · refine (upperRightBlock_mono ?_ ?_).trans hB_le
        · change n / 2 ≤ i.val
          omega
        · change j.val ≤ n / 2
          omega
    · have ⟨k, hn_eq⟩ := Nat.not_even_iff_odd.mp hev
      have hk1 : 1 ≤ k := by omega
      let L_rect : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun p ↦ k + 1 ≤ p.1.val ∧ p.2.val ≤ k
      have hL_sub : L_rect ⊆ offDiagPairs n := by
        intro p hp
        simp only [L_rect, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [mem_offDiagPairs_iff]
        intro heq
        have hv := congrArg Fin.val heq
        omega
      have hL_card : L_rect.card = k * (k + 1) := by
        have hbij : L_rect.card = (Finset.univ : Finset (Fin k × Fin (k + 1))).card := by
          symm
          refine Finset.card_bij
            (fun q _ ↦
              (⟨k + 1 + q.1.val, by omega⟩, ⟨q.2.val, by omega⟩))
            (fun q _ ↦ ?_)
            (fun q₁ _ q₂ _ h ↦ ?_)
            (fun p hp ↦ ?_)
          · simp only [L_rect, Finset.mem_filter, Finset.mem_univ, true_and]
            have hq2 := q.2.2
            exact ⟨by omega, by omega⟩
          · have h1 := congrArg (fun x : Fin n × Fin n ↦ x.1.val) h
            have h2 := congrArg (fun x : Fin n × Fin n ↦ x.2.val) h
            dsimp at h1 h2
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
          · simp only [L_rect, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨(⟨p.1.val - (k + 1), by omega⟩, ⟨p.2.val, by omega⟩),
              Finset.mem_univ _, Prod.ext (Fin.ext ?_) (Fin.ext rfl)⟩
            dsimp
            omega
        rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hnot_disj : ¬ Disjoint (offDiagSupport U) L_rect := by
        intro hdisj
        have hunion_sub : offDiagSupport U ∪ L_rect ⊆ offDiagPairs n :=
          Finset.union_subset hS_sub hL_sub
        have hsum_le : (offDiagSupport U).card + L_rect.card ≤ (offDiagPairs n).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hunion_sub
        rw [hL_card, card_offDiagPairs] at hsum_le
        have hfin_nat : Module.finrank ℂ U ≤ 3 * k * k + 3 * k := by
          have hn_sub : n - 1 = 2 * k := by omega
          have hnn : n * (n - 1) = 4 * k * k + 2 * k := by
            rw [hn_sub, hn_eq]
            ring
          nlinarith
        have hfin_real : (Module.finrank ℂ U : ℝ) ≤ 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) := by
          have hc : (Module.finrank ℂ U : ℝ) ≤ ((3 * k * k + 3 * k : ℕ) : ℝ) := by
            exact_mod_cast hfin_nat
          push_cast at hc
          nlinarith
        have hn_real : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hn_eq
        rw [hn_real] at hdim
        nlinarith
      obtain ⟨⟨i, j⟩, hij_S, hij_L⟩ := Finset.not_disjoint_iff.mp hnot_disj
      simp only [L_rect, Finset.mem_filter, Finset.mem_univ, true_and] at hij_L
      obtain ⟨hij_ne, hEij_U⟩ := mem_offDiagSupport_iff.mp hij_S
      have hB_le : upperRightBlock i j ≤ U :=
        hU _ hEij_U i j hij_ne (by simp [val_single])
      simp only [middleUpperRightBlock, hn1, ↓reduceDIte, hev, ↓reduceIte]
      refine (upperRightBlock_mono ?_ ?_).trans hB_le
      · change (n - 1) / 2 ≤ i.val
        omega
      · change j.val ≤ (n - 1) / 2
        omega
  · have hsub : Subsingleton (sl (Fin n) ℂ) := subsingleton_sl_of_not_two_le hn2
    have hU0 : Module.finrank ℂ U = 0 := Module.finrank_zero_of_subsingleton
    rw [hU0] at hdim
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

/-- Borel-reduced form of `[JezernikSpenko, Proposition 5.2]`: every subspace `U ≤ sl_n(ℂ)` with
`dim U > 3 n^2 / 4 + n / 2` satisfies `slConjAddDiam U ≤ 8`. -/
theorem slConjAddDiam_le_eight_of_finrank_gt {n : ℕ}
    {U : Submodule ℂ (sl (Fin n) ℂ)}
    (hdim : (3 : ℝ) * (n : ℝ) ^ 2 / 4 + (n : ℝ) / 2 < (Module.finrank ℂ U : ℝ)) :
    slConjAddDiam U ≤ 8 := by
  refine upperRightBlockClosed_additive_diameter_reduction_slConj (Module.finrank ℂ U) 8 ?_ U rfl
  intro W hW_eq hW_closed
  exact slConjAddDiam_le_eight_of_isUpperRightBlockClosed_of_finrank_gt hW_closed
    (hW_eq.symm ▸ hdim)

end AuxiliaryMiddleBlockBounds

section MainLargeSubspaceBounds

/-- **Proposition 3.2 (`\label{prop:corrected53}`, integer ceiling form)**:
Let `0 < ε < 1 / 3` and `9 / ε ^ 2 < n`. If `U ≤ sl_n(ℂ)` is upper right block closed and
`ε * n ^ 2 < dim U`, then `slConjAddDiam U ≤ 8 * ⌈4 / ε⌉₊` (with `8 * ⌈4 / ε⌉₊ ≤ 32 / ε + 8`). -/
theorem slConjAddDiam_le_eight_mul_ceil_of_isUpperRightBlockClosed {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) (hn : 9 / ε ^ 2 < (n : ℝ))
    {U : Submodule ℂ (sl (Fin n) ℂ)} (hU : IsUpperRightBlockClosed U)
    (hdim : ε * (n : ℝ) ^ 2 < (Module.finrank ℂ U : ℝ)) :
    slConjAddDiam U ≤ (8 * ⌈(4 : ℝ) / ε⌉₊ : ℕ) := by
  let S : Finset (Fin n × Fin n) := offDiagSupport U
  have hS_sub : S ⊆ offDiagPairs n := offDiagSupport_subset_offDiagPairs U
  have hS_card : ε * (n : ℝ) ^ 2 - ((n : ℝ) - 1) < (S.card : ℝ) :=
    card_offDiagSupport_gt_of_isUpperRightBlockClosed hU hdim
  let r : ℕ := ⌈(4 : ℝ) / ε⌉₊
  obtain ⟨hr1, _, σ, hU_sub, hU_card⟩ :=
    exists_biUnion_permMapOffDiagPairs_card_gt_three_quarters hε0 hε3 hn hS_sub hS_card
  let X : Submodule ℂ (sl (Fin n) ℂ) := offDiagUnitSpan S
  have hXU : X ≤ U := offDiagUnitSpan_le_of_subset_offDiagSupport U
  choose g hg using fun j : Fin r ↦ exists_sl_conj_offDiagUnitSpan_eq (σ j) S
  let Ucov : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun j : Fin r ↦ permMapOffDiagPairs (σ j) S
  let W : Submodule ℂ (sl (Fin n) ℂ) := ⨆ j : Fin r, slConjSubspace X (g j)
  have hW_eq : W = offDiagUnitSpan Ucov := by
    dsimp only [W, Ucov]
    rw [offDiagUnitSpan_biUnion]
    apply le_antisymm
    · refine iSup_le fun j ↦ ?_
      rw [hg j]
      exact le_iSup₂ (f := fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) ↦
        offDiagUnitSpan (permMapOffDiagPairs (σ i) S)) j (Finset.mem_univ j)
    · refine iSup₂_le fun j _ ↦ ?_
      rw [← hg j]
      exact le_iSup (fun i : Fin r ↦ slConjSubspace X (g i)) j
  have hW_dim : (3 : ℝ) * (n : ℝ) ^ 2 / 4 + (n : ℝ) / 2 < (Module.finrank ℂ W : ℝ) := by
    rw [hW_eq, finrank_offDiagUnitSpan_eq_card hU_sub]
    exact hU_card
  have hW_diam : slConjAddDiam W ≤ (8 : ℕ) := slConjAddDiam_le_eight_of_finrank_gt hW_dim
  obtain ⟨k, hk1, hk8, h_op, hW_span⟩ := exists_of_groupAddDiam_le_nat hW_diam
  let h (a : Fin k) : Matrix.SpecialLinearGroup (Fin n) ℂ := (h_op a).unop
  let eqv : Fin (k * r) ≃ Fin k × Fin r := finProdFinEquiv.symm
  let prod_gh (idx : Fin (k * r)) : Matrix.SpecialLinearGroup (Fin n) ℂ :=
    g (eqv idx).2 * h (eqv idx).1
  have htop_le : (⊤ : Submodule ℂ (sl (Fin n) ℂ)) ≤
      ⨆ idx : Fin (k * r), slConjSubspace U (prod_gh idx) := by
    rw [← hW_span]
    refine iSup_le fun a ↦ ?_
    have ha_eq : groupTranslate (slConjRep n) W (h_op a) = slConjSubspace W (h a) := by
      simp [slConjSubspace_def, h]
    rw [ha_eq]
    have hW_le_U : W ≤ ⨆ b : Fin r, slConjSubspace U (g b) :=
      iSup_mono fun b ↦ groupTranslate_mono (slConjRep n) hXU (MulOpposite.op (g b))
    refine (groupTranslate_mono (slConjRep n) hW_le_U (MulOpposite.op (h a))).trans ?_
    change (⨆ b : Fin r, slConjSubspace U (g b)).map (slConjRep n (MulOpposite.op (h a))) ≤ _
    rw [Submodule.map_iSup]
    refine iSup_le fun b ↦ ?_
    have hmul_eq :
        (slConjSubspace U (g b)).map (slConjRep n (MulOpposite.op (h a))) =
          slConjSubspace U (g b * h a) := (slConjSubspace_mul U (g b) (h a)).symm
    rw [hmul_eq]
    let idx : Fin (k * r) := eqv.symm (a, b)
    have hidx : prod_gh idx = g b * h a := by
      simp [prod_gh, idx]
    rw [← hidx]
    exact le_iSup (fun m : Fin (k * r) ↦ slConjSubspace U (prod_gh m)) idx
  have hkr1 : 1 ≤ k * r := Nat.mul_pos hk1 hr1
  have hdiam_kr : slConjAddDiam U ≤ (k * r : ℕ) :=
    slConjAddDiam_le_of_iSup_eq_top hkr1 (top_le_iff.mp htop_le)
  exact le_trans hdiam_kr (Nat.cast_le.mpr (Nat.mul_le_mul_right r hk8))

/-- **Proposition 3.2**: Let `0 < ε < 1 / 3` and `9 / ε ^ 2 < n`.
Suppose that `U ≤ sl_n(ℂ)` is upper right block closed and `dim U > ε n^2`. Then `slConjAddDiam U`
is a finite positive integer `m` satisfying `(m : ℝ) ≤ 32 / ε + 8`. -/
theorem exists_slConjAddDiam_le_of_isUpperRightBlockClosed {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) (hn : 9 / ε ^ 2 < (n : ℝ))
    {U : Submodule ℂ (sl (Fin n) ℂ)} (hU : IsUpperRightBlockClosed U)
    (hdim : ε * (n : ℝ) ^ 2 < (Module.finrank ℂ U : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ slConjAddDiam U = m ∧ (m : ℝ) ≤ 32 / ε + 8 := by
  have hle_ceil := slConjAddDiam_le_eight_mul_ceil_of_isUpperRightBlockClosed hε0 hε3 hn hU hdim
  have hne_top : slConjAddDiam U ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_ceil
  obtain ⟨m, hm_raw⟩ := Option.ne_none_iff_exists'.mp hne_top
  have hm_eq : slConjAddDiam U = (m : ℕ∞) := hm_raw
  have hm_pos : 1 ≤ m := by
    have h1 : (1 : ℕ∞) ≤ slConjAddDiam U := groupAddDiam_pos (slConjRep n) U
    rw [hm_eq] at h1
    exact Nat.cast_le.mp h1
  have hm_le_nat : m ≤ 8 * ⌈(4 : ℝ) / ε⌉₊ := by
    rw [hm_eq] at hle_ceil
    exact Nat.cast_le.mp hle_ceil
  have hr_real := (one_le_ceil_four_div_and_eight_mul_le hε0).2
  have hm_real : (m : ℝ) ≤ ((8 * ⌈(4 : ℝ) / ε⌉₊ : ℕ) : ℝ) := by exact_mod_cast hm_le_nat
  exact ⟨m, hm_pos, hm_eq, hm_real.trans hr_real⟩

/-- **Corollary 3.3 (`\label{cor:allsubspaces}`, integer ceiling form)**:
Let `0 < ε < 1 / 3` and `9 / ε ^ 2 < n`. For *every* subspace `U ≤ sl_n(ℂ)` with
`ε * n ^ 2 < dim U`, `slConjAddDiam U ≤ 8 * ⌈4 / ε⌉₊`. -/
theorem slConjAddDiam_le_eight_mul_ceil_of_finrank_gt {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) (hn : 9 / ε ^ 2 < (n : ℝ))
    {U : Submodule ℂ (sl (Fin n) ℂ)}
    (hdim : ε * (n : ℝ) ^ 2 < (Module.finrank ℂ U : ℝ)) :
    slConjAddDiam U ≤ (8 * ⌈(4 : ℝ) / ε⌉₊ : ℕ) := by
  refine upperRightBlockClosed_additive_diameter_reduction_slConj
    (Module.finrank ℂ U) (8 * ⌈(4 : ℝ) / ε⌉₊) ?_ U rfl
  intro W hW_eq hW_closed
  exact slConjAddDiam_le_eight_mul_ceil_of_isUpperRightBlockClosed hε0 hε3 hn hW_closed
    (hW_eq.symm ▸ hdim)

/-- **Corollary 3.3**: Let `0 < ε < 1 / 3` and `9 / ε ^ 2 < n`.
If `U ≤ sl_n(ℂ)` and `dim U > ε n^2`, then `slConjAddDiam U` is a finite positive integer `m`
satisfying `(m : ℝ) ≤ 32 / ε + 8`. -/
theorem exists_slConjAddDiam_le_of_finrank_gt {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) (hn : 9 / ε ^ 2 < (n : ℝ))
    {U : Submodule ℂ (sl (Fin n) ℂ)}
    (hdim : ε * (n : ℝ) ^ 2 < (Module.finrank ℂ U : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ slConjAddDiam U = m ∧ (m : ℝ) ≤ 32 / ε + 8 := by
  have hle_ceil := slConjAddDiam_le_eight_mul_ceil_of_finrank_gt hε0 hε3 hn hdim
  have hne_top : slConjAddDiam U ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_ceil
  obtain ⟨m, hm_raw⟩ := Option.ne_none_iff_exists'.mp hne_top
  have hm_eq : slConjAddDiam U = (m : ℕ∞) := hm_raw
  have hm_pos : 1 ≤ m := by
    have h1 : (1 : ℕ∞) ≤ slConjAddDiam U := groupAddDiam_pos (slConjRep n) U
    rw [hm_eq] at h1
    exact Nat.cast_le.mp h1
  have hm_le_nat : m ≤ 8 * ⌈(4 : ℝ) / ε⌉₊ := by
    rw [hm_eq] at hle_ceil
    exact Nat.cast_le.mp hle_ceil
  have hr_real := (one_le_ceil_four_div_and_eight_mul_le hε0).2
  have hm_real : (m : ℝ) ≤ ((8 * ⌈(4 : ℝ) / ε⌉₊ : ℕ) : ℝ) := by exact_mod_cast hm_le_nat
  exact ⟨m, hm_pos, hm_eq, hm_real.trans hr_real⟩

end MainLargeSubspaceBounds

end Papers.arxiv_2609_06023
