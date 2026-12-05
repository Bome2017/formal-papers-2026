module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "On wall-crossing coordinates
   in Cerf theory", arXiv:2601.07776v1, https://arxiv.org/abs/2601.07776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2601_07776.BraidVariety

/-!
# The Comparison Lemma, Non-Vacuity, and Generic Function-Field Identity

This module lifts the Morse differentials `∂_k` to `GL (Fin n) K`, establishes handleslide
invariance (`Remark 2.3(i)`), Lemma 2.4 (`prop:bruhatnumbers`), the Main Comparison Lemma
(`0_introduction.tex`, eq. (1.1)) together with its `Example 2.1` and unsigned-`W₀` variants,
polynomiality of the signed Bruhat-number product (`Remark 2.5(i)`), unconditional non-vacuity of
the open Bruhat locus over arbitrary fields, and the generic rational-function-field Comparison
Lemma over `ℚ(z₁, …, zₗ)`.

## Main definitions

* `Papers.arxiv_2601_07776.pinningXGL`: `xᵢ(z)` in `GL (Fin n) K`.
* `Papers.arxiv_2601_07776.iteratedDifferentialGL`, `iteratedDifferentialEx21GL`,
  `iteratedDifferentialUnsignedGL`: `GL (Fin n) K` lifts of the Morse differentials after `k`
  crossings.

## Main results

* `Papers.arxiv_2601_07776.bruhatNumber_handleslide_invariant`: left multiplication by `xᵢ(-w)`
  leaves Bruhat numbers invariant (`Remark 2.3(i)`).
* `Papers.arxiv_2601_07776.not_inOpenBruhatCell_finalDifferential_of_inBraidVariety`: for
  `n ≥ 2` and `z ∈ X(w₀β)(K)`, `∂_l(z) ∉ U w₀ T U`.
* `Papers.arxiv_2601_07776.comparisonLemma`: on `∂_{k+1}(z) ∈ U w₀ T U`,
  `A_{k+1}(z) = (-1)^{⌊i*_{k+1}/2⌋ + i*_{k+1}(n-1)} ∏_{j=1}^{i*_{k+1}} β_j(∂_{k+1}(z))`.
* `Papers.arxiv_2601_07776.comparisonLemma_ex21` and `comparisonLemma_unsigned`: variants for
  `Example 2.1` and unsigned `W₀`.
* `Papers.arxiv_2601_07776.prod_bruhatNumber_eq_eval_clusterVarPoly`: agreement of the signed
  Bruhat product with the integer cluster polynomial `clusterVarPoly ℤ β k` (`Remark 2.5(i)`).
* `Papers.arxiv_2601_07776.exists_inOpenBruhatCell_forall_prefix` and
  `comparisonLemma_generic`: non-vacuity over any field `K` and generic identity over
  `ℚ(z₁, …, zₗ)`.

## Source correspondence

* Section 1.2 (`0_introduction.tex`, Comparison Lemma, eq. (1.1), `mainlemma`, `eq:mainidentity`):
  main comparison formula with `sgn_k = (-1)^{⌊i*_k/2⌋ + i*_k(n-1)}`.
* Section 2.3 (`1_Coordinates.tex`, Remark 2.3(i) and Lemma 2.4): handleslide invariance and
  Bruhat-number product formula.
* Section 2.4 (`1_Coordinates.tex`, `ssec:proof_comparisonlemma` & Remark 2.5(i)): proof of the
  Comparison Lemma and polynomiality over `ℤ`.
-/

public section

namespace Papers.arxiv_2601_07776

open Matrix TauCeti

universe u

section ComparisonLemma

variable {K : Type u} [Field K]

/-- The elementary handleslide matrix `xᵢ(z)` as an element of `GL (Fin n) K`. -/
def pinningXGL (n : ℕ) (i : Fin (n - 1)) (z : K) : GL (Fin n) K :=
  (pinningXSL K n i z : GL (Fin n) K)

@[simp]
theorem coe_pinningXGL (n : ℕ) (i : Fin (n - 1)) (z : K) :
    (pinningXGL n i z : Matrix (Fin n) (Fin n) K) = pinningX K n i z := by
  simp [pinningXGL]

/-- Left multiplication by a handleslide matrix `xᵢ(-w) ∈ GLₙ(K)` preserves membership in the open
Bruhat cell `U w₀ T U` and leaves all Bruhat numbers invariant (`1_Coordinates.tex`,
Remark 2.3(i)). -/
theorem bruhatNumber_handleslide_invariant (n : ℕ) (i : Fin (n - 1)) (w : K)
    (g : GL (Fin n) K) (j : Fin n) :
    bruhatNumber (pinningXGL n i (-w) * g) j = bruhatNumber g j := by
  let u : upperUnitriangularGroup (Fin n) K :=
    ⟨pinningXGL n i (-w),
      UpperUnitriangularGroup.mem_iff.mpr
        (by rw [coe_pinningXGL]; exact pinningX_isUpperUnitriangular n i (-w))⟩
  exact bruhatNumber_mul_left_upperUnitriangular u g j

/-- The Morse differential `∂_k = P_{i_k}(z_k) ⋯ P_{i₁}(z₁) P_{w₀}(0)` right after the `k`-th
crossing (`0 ≤ k ≤ β.length`) lifted to `GL (Fin n) K`. -/
def iteratedDifferentialGL {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K) (k : ℕ) :
    GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (iteratedDifferential K β z k)
    (by rw [det_iteratedDifferential]; exact one_ne_zero)

@[simp]
theorem coe_iteratedDifferentialGL {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K)
    (k : ℕ) :
    (iteratedDifferentialGL β z k : Matrix (Fin n) (Fin n) K) = iteratedDifferential K β z k := by
  rfl

/-- Characterization of the open Bruhat locus `∂_k(z) ∈ U w₀ T U`: it holds if and only if every
southwest principal minor `Δ^sw_m(∂_k(z))` (`0 ≤ m ≤ n`) is nonzero. -/
theorem inOpenBruhatCell_iteratedDifferentialGL_iff {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → K) (k : ℕ) :
    InOpenBruhatCell (iteratedDifferentialGL β z k) ↔
      ∀ (m : ℕ) (hm : m ≤ n), swMinor m hm (iteratedDifferential K β z k) ≠ 0 := by
  rw [inOpenBruhatCell_iff_forall_swMinor_ne_zero]
  rfl

/-- On `X(w₀β)` with `n ≥ 2`, the final Morse differential `∂_l` never lies in the open Bruhat
cell `U w₀ T U` (since `Δ^sw_1(∂_l) = (∂_l)_{n-1, 0} = 0`). -/
theorem not_inOpenBruhatCell_finalDifferential_of_inBraidVariety {n : ℕ} (hn : 2 ≤ n)
    {β : PositiveBraidWord n} {z : Fin β.length → K} (hz : InBraidVariety β z) :
    ¬ InOpenBruhatCell (iteratedDifferentialGL β z β.length) := by
  intro hopen
  have hne := (inOpenBruhatCell_iteratedDifferentialGL_iff β z β.length).mp hopen 1 (by omega)
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by
    simp only [Fin.lt_def]
    omega
  have h0 : iteratedDifferential K β z β.length ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = 0 :=
    (inBraidVariety_iff_upperTriangular_finalDifferential β z).mp hz
      ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hlt
  have hse : seIdx (by omega : 1 ≤ n) 0 = ⟨n - 1, by omega⟩ := by
    ext
    simp only [val_seIdx, Fin.val_zero, add_zero]
  have hnw : nwIdx (by omega : 1 ≤ n) 0 = ⟨0, by omega⟩ := by
    ext
    simp only [val_nwIdx, Fin.val_zero]
  apply hne
  rw [swMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply, hse, hnw]
  exact h0

/-- **Lemma 2.4 (`1_Coordinates.tex`, `prop:bruhatnumbers`, eq. (2.8))**: for `∂_k(z) ∈ U w₀ T U`,
`∏_{j=1}^m β_j(∂_k(z)) = (-1)^{m(m-1)/2} Δ^sw_m(∂_k(z))`. -/
theorem prod_bruhatNumber_iteratedDifferentialGL {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → K) (k : ℕ)
    (hopen : InOpenBruhatCell (iteratedDifferentialGL β z k)) (m : ℕ) (hm : m ≤ n) :
    ∏ j : Fin m, bruhatNumber (iteratedDifferentialGL β z k) (nwIdx hm j) =
      (-1 : K) ^ (m * (m - 1) / 2) * swMinor m hm (iteratedDifferential K β z k) :=
  prod_bruhatNumber_eq_swMinor hopen m hm

private theorem nwMinor_congr {n : ℕ} {r₁ r₂ : ℕ} (h : r₁ = r₂) (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    (M : Matrix (Fin n) (Fin n) K) :
    nwMinor r₁ hr₁ M = nwMinor r₂ hr₂ M := by
  subst h
  rfl

private theorem seMinor_differentialMatrix_take_eq_clusterVarEval {n : ℕ}
    (β : PositiveBraidWord n) (z : Fin β.length → K) (k : Fin β.length) :
    seMinor (complementaryIndex (β[k])) (complementaryIndex_le (β[k]))
      (differentialMatrix K (β.take (k.val + 1))
        (takeCoords K z (β.take (k.val + 1)).length
          (List.length_take.le.trans (Nat.min_le_right _ _)))) =
      clusterVarEval K β z k := by
  have hcompl : n - complementaryIndex (β[k]) = (β[k]).val + 1 := by
    have hadd := add_complementaryIndex (β[k])
    omega
  rw [seMinor_differentialMatrix_eq_nwMinor_braidMatrix, clusterVarEval_def]
  exact nwMinor_congr hcompl _ _ _

/-- **Main Comparison Lemma** (`0_introduction.tex`, eq. (1.1), `mainlemma`, `eq:mainidentity`;
`1_Coordinates.tex`, §2.4): for any positive braid word `β` on `n` strands, field `K`, coordinates
`z : Fin β.length → K`, and crossing index `k : Fin β.length`, whenever the Morse differential
`∂_{k+1}(z) = P_{β≤k+1}(z) P_{w₀}(0)` lies in the open Bruhat cell `U w₀ T U`, the `(k + 1)`-st
initial cluster variable `A_{k+1}(z₁, …, z_{k+1})` equals
`(-1)^{⌊i*_{k+1}/2⌋ + i*_{k+1}(n-1)} · ∏_{j=1}^{i*_{k+1}} β_j(∂_{k+1}(z))`. -/
theorem comparisonLemma {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K)
    (k : Fin β.length)
    (hopen : InOpenBruhatCell (iteratedDifferentialGL β z (k.val + 1))) :
    clusterVarEval K β z k =
      (-1 : K) ^ (complementaryIndex (β[k]) / 2 + complementaryIndex (β[k]) * (n - 1)) *
        ∏ j : Fin (complementaryIndex (β[k])),
          bruhatNumber (iteratedDifferentialGL β z (k.val + 1))
            (nwIdx (complementaryIndex_le (β[k])) j) := by
  let m := complementaryIndex (β[k])
  have hm : m ≤ n := complementaryIndex_le (β[k])
  have h1 := prod_bruhatNumber_eq_swMinor hopen m hm
  have h2 : swMinor m hm (iteratedDifferential K β z (k.val + 1)) =
      (-1 : K) ^ (m * (n - 1)) * clusterVarEval K β z k := by
    rw [iteratedDifferential_def, swMinor_mul_longestPinningP,
      seMinor_differentialMatrix_take_eq_clusterVarEval]
  rw [h1, coe_iteratedDifferentialGL, h2, neg_one_pow_choose_two_eq_div_two]
  have hsign :
      (-1 : K) ^ (m / 2 + m * (n - 1)) *
        ((-1 : K) ^ (m / 2) * ((-1 : K) ^ (m * (n - 1)) * clusterVarEval K β z k)) =
      clusterVarEval K β z k := by
    rw [pow_add]
    calc ((-1 : K) ^ (m / 2) * (-1 : K) ^ (m * (n - 1))) *
          ((-1 : K) ^ (m / 2) * ((-1 : K) ^ (m * (n - 1)) * clusterVarEval K β z k))
        = (((-1 : K) ^ (m / 2) * (-1 : K) ^ (m / 2)) *
            ((-1 : K) ^ (m * (n - 1)) * (-1 : K) ^ (m * (n - 1)))) * clusterVarEval K β z k := by
          ring
      _ = clusterVarEval K β z k := by
          rw [← pow_add, ← two_mul, pow_mul, ← pow_add, ← two_mul, pow_mul]
          norm_num
  exact hsign.symm

/-- Symmetric form of the Comparison Lemma matching `1_Coordinates.tex`, §2.4 (`eq:mainidentity`):
`∏_{j=1}^{i*_{k+1}} β_j(∂_{k+1}(z)) = (-1)^{⌊i*_{k+1}/2⌋ + i*_{k+1}(n-1)} · A_{k+1}(z)`. -/
theorem prod_bruhatNumber_eq_sgn_mul_clusterVarEval {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → K) (k : Fin β.length)
    (hopen : InOpenBruhatCell (iteratedDifferentialGL β z (k.val + 1))) :
    ∏ j : Fin (complementaryIndex (β[k])),
        bruhatNumber (iteratedDifferentialGL β z (k.val + 1))
          (nwIdx (complementaryIndex_le (β[k])) j) =
      (-1 : K) ^ (complementaryIndex (β[k]) / 2 + complementaryIndex (β[k]) * (n - 1)) *
        clusterVarEval K β z k := by
  rw [comparisonLemma β z k hopen, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- `GL (Fin n) K` lift of `iteratedDifferentialEx21`. -/
def iteratedDifferentialEx21GL {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K)
    (k : ℕ) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (iteratedDifferentialEx21 K β z k)
    (by rw [det_iteratedDifferentialEx21]; exact one_ne_zero)

@[simp]
theorem coe_iteratedDifferentialEx21GL {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K)
    (k : ℕ) :
    (iteratedDifferentialEx21GL β z k : Matrix (Fin n) (Fin n) K) =
      iteratedDifferentialEx21 K β z k := by
  rfl

/-- `Example 2.1` variant of the Comparison Lemma: when `∂₀ = ∂₀^{Ex2.1}` is used, the factor
`(-1)^{i*_{k+1}(n-1)}` cancels and `A_{k+1}(z) = (-1)^{⌊i*_{k+1}/2⌋} ∏ β_j(∂_{k+1}^{Ex2.1}(z))`.
-/
theorem comparisonLemma_ex21 {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K)
    (k : Fin β.length)
    (hopen : InOpenBruhatCell (iteratedDifferentialEx21GL β z (k.val + 1))) :
    clusterVarEval K β z k =
      (-1 : K) ^ (complementaryIndex (β[k]) / 2) *
        ∏ j : Fin (complementaryIndex (β[k])),
          bruhatNumber (iteratedDifferentialEx21GL β z (k.val + 1))
            (nwIdx (complementaryIndex_le (β[k])) j) := by
  let m := complementaryIndex (β[k])
  have hm : m ≤ n := complementaryIndex_le (β[k])
  have h1 := prod_bruhatNumber_eq_swMinor hopen m hm
  have h2 : swMinor m hm (iteratedDifferentialEx21 K β z (k.val + 1)) =
      clusterVarEval K β z k := by
    rw [iteratedDifferentialEx21_def, swMinor_mul_longestDiffEx21,
      seMinor_differentialMatrix_take_eq_clusterVarEval]
  rw [h1, coe_iteratedDifferentialEx21GL, h2, neg_one_pow_choose_two_eq_div_two, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- `GL (Fin n) K` lift of `iteratedDifferentialUnsigned`. -/
def iteratedDifferentialUnsignedGL {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K)
    (k : ℕ) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (iteratedDifferentialUnsigned K β z k)
    (by
      rw [det_iteratedDifferentialUnsigned]
      exact pow_ne_zero _ (by norm_num))

@[simp]
theorem coe_iteratedDifferentialUnsignedGL {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → K) (k : ℕ) :
    (iteratedDifferentialUnsignedGL β z k : Matrix (Fin n) (Fin n) K) =
      iteratedDifferentialUnsigned K β z k := by
  rfl

/-- Unsigned-`W₀` variant of the Comparison Lemma: when `∂₀` is replaced by the unsigned longest
permutation matrix `W₀ = longestUnsigned K n` (as written literally in `1_Coordinates.tex`,
eq. (2.8)), both sign factors cancel and
`A_{k+1}(z) = ∏_{j=1}^{i*_{k+1}} β_j(P_{β≤k+1}(z) W₀)`. -/
theorem comparisonLemma_unsigned {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K)
    (k : Fin β.length)
    (hopen : InOpenBruhatCell (iteratedDifferentialUnsignedGL β z (k.val + 1))) :
    clusterVarEval K β z k =
      ∏ j : Fin (complementaryIndex (β[k])),
        bruhatNumber (iteratedDifferentialUnsignedGL β z (k.val + 1))
          (nwIdx (complementaryIndex_le (β[k])) j) := by
  let m := complementaryIndex (β[k])
  have hm : m ≤ n := complementaryIndex_le (β[k])
  have h1 := prod_bruhatNumber_eq_swMinor hopen m hm
  have h2 : swMinor m hm (iteratedDifferentialUnsigned K β z (k.val + 1)) =
      (-1 : K) ^ (m * (m - 1) / 2) * clusterVarEval K β z k := by
    rw [iteratedDifferentialUnsigned_def, swMinor_mul_longestUnsigned,
      seMinor_differentialMatrix_take_eq_clusterVarEval]
  rw [h1, coe_iteratedDifferentialUnsignedGL, h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **Polynomiality of the signed Bruhat number product** (`1_Coordinates.tex`, Remark 2.5(i) &
§2.4 step (1)): on the open Bruhat locus `∂_{k+1}(z) ∈ U w₀ T U`, the signed product of rational
Bruhat numbers equals the evaluation of the universal integer-coefficient cluster polynomial
`clusterVarPoly ℤ β k` (which descends to `clusterVarRegular ℤ β k ∈ ℤ[X(w₀β)]`). -/
theorem prod_bruhatNumber_eq_eval_clusterVarPoly {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → K) (k : Fin β.length)
    (hopen : InOpenBruhatCell (iteratedDifferentialGL β z (k.val + 1))) :
    (-1 : K) ^ (complementaryIndex (β[k]) / 2 + complementaryIndex (β[k]) * (n - 1)) *
      ∏ j : Fin (complementaryIndex (β[k])),
        bruhatNumber (iteratedDifferentialGL β z (k.val + 1))
          (nwIdx (complementaryIndex_le (β[k])) j) =
    MvPolynomial.aeval z (clusterVarPoly ℤ β k) := by
  rw [← comparisonLemma β z k hopen, aeval_clusterVarPoly]

/-! ### Non-vacuity of the open Bruhat locus over any field and generic Comparison Lemma -/

private theorem pinningP_mul_apply {n : ℕ} (i : Fin (n - 1)) (w : K)
    (M : Matrix (Fin n) (Fin n) K) (r c : Fin n) :
    (pinningP K n i w * M) r c =
      if r = lowerStrand i then M (upperStrand i) c
      else if r = upperStrand i then -M (lowerStrand i) c + w * M (upperStrand i) c
      else M r c := by
  have hlu := lowerStrand_ne_upperStrand i
  rw [Matrix.mul_apply]
  split_ifs with h1 h2
  · subst h1
    rw [Finset.sum_eq_single (upperStrand i)]
    · simp [pinningP_apply, hlu.symm]
    · intro k _ hk
      by_cases hkl : k = lowerStrand i
      · subst hkl
        simp [pinningP_apply]
      · simp [pinningP_apply, hk, hkl, Ne.symm hkl]
    · simp
  · subst h2
    rw [Finset.sum_eq_add (lowerStrand i) (upperStrand i) hlu]
    · simp [pinningP_apply, hlu.symm]
    · intro k _ hk
      simp [pinningP_apply, hlu.symm, hk.1, hk.2, hk.2.symm]
    · simp
    · simp
  · rw [Finset.sum_eq_single r]
    · simp [pinningP_apply, h1, h2]
    · intro k _ hk
      simp [pinningP_apply, h1, h2, hk.symm]
    · simp

private theorem swMinor_pinningP_mul_lt {n : ℕ} (i : Fin (n - 1)) (w : K)
    (M : Matrix (Fin n) (Fin n) K) (m : ℕ) (hm : m ≤ n) (hlt : m < complementaryIndex i) :
    swMinor m hm (pinningP K n i w * M) = swMinor m hm M := by
  have hsub : (pinningP K n i w * M).submatrix (seIdx hm) (nwIdx hm) =
      M.submatrix (seIdx hm) (nwIdx hm) := by
    ext a b
    have ha : (seIdx hm a).val ≥ n - m := by simp
    have hic : complementaryIndex i = n - (i.val + 1) := rfl
    have hne1 : seIdx hm a ≠ lowerStrand i := by
      simp only [ne_eq, Fin.ext_iff, val_seIdx, val_lowerStrand]; omega
    have hne2 : seIdx hm a ≠ upperStrand i := by
      simp only [ne_eq, Fin.ext_iff, val_seIdx, val_upperStrand]; omega
    rw [submatrix_apply, submatrix_apply, pinningP_mul_apply,
      ite_eq_right (fun h ↦ absurd h hne1), ite_eq_right (fun h ↦ absurd h hne2)]
  rw [swMinor_def, hsub, ← swMinor_def]

private theorem swMinor_pinningP_mul_gt {n : ℕ} (i : Fin (n - 1)) (w : K)
    (M : Matrix (Fin n) (Fin n) K) (m : ℕ) (hm : m ≤ n) (hgt : complementaryIndex i < m) :
    swMinor m hm (pinningP K n i w * M) = swMinor m hm M := by
  have hic : complementaryIndex i = n - (i.val + 1) := rfl
  have hi_lt := i.isLt
  let j₀ : Fin (m - 1) := ⟨i.val - (n - m), by omega⟩
  have hj₀_lower : seIdx hm (lowerStrand j₀) = lowerStrand i := by
    ext; simp [j₀]; omega
  have hj₀_upper : seIdx hm (upperStrand j₀) = upperStrand i := by
    ext; simp [j₀]; omega
  have hsub : (pinningP K n i w * M).submatrix (seIdx hm) (nwIdx hm) =
      pinningP K m j₀ w * M.submatrix (seIdx hm) (nwIdx hm) := by
    ext a b
    rw [submatrix_apply, pinningP_mul_apply, pinningP_mul_apply]
    by_cases ha1 : a = lowerStrand j₀
    · subst ha1
      simp [hj₀_lower, hj₀_upper]
    · have hs1 : seIdx hm a ≠ lowerStrand i := fun h ↦
        ha1 ((strictMono_seIdx hm).injective (h.trans hj₀_lower.symm))
      by_cases ha2 : a = upperStrand j₀
      · subst ha2
        simp [hj₀_lower, hj₀_upper, (lowerStrand_ne_upperStrand i).symm,
          (lowerStrand_ne_upperStrand j₀).symm]
      · have hs2 : seIdx hm a ≠ upperStrand i := fun h ↦
          ha2 ((strictMono_seIdx hm).injective (h.trans hj₀_upper.symm))
        simp [ha1, ha2, hs1, hs2]
  rw [swMinor_def, hsub, det_mul, det_pinningP, one_mul, ← swMinor_def]

private theorem swMinor_pinningP_mul_eq {n : ℕ} (i : Fin (n - 1)) (w : K)
    (M : Matrix (Fin n) (Fin n) K) (hm : complementaryIndex i ≤ n) :
    swMinor (complementaryIndex i) hm (pinningP K n i w * M) =
      (Matrix.updateRow (M.submatrix (seIdx hm) (nwIdx hm))
        ⟨0, one_le_complementaryIndex i⟩
        (fun b ↦ -M (lowerStrand i) (nwIdx hm b))).det +
        w * swMinor (complementaryIndex i) hm M := by
  let m := complementaryIndex i
  have hm0 : 0 < m := one_le_complementaryIndex i
  have : NeZero m := ⟨hm0.ne'⟩
  have hic : m = n - (i.val + 1) := rfl
  have hi_lt := i.isLt
  have hse0 : seIdx hm (0 : Fin m) = upperStrand i := by
    ext; simp [m]; omega
  let A : Matrix (Fin m) (Fin m) K := M.submatrix (seIdx hm) (nwIdx hm)
  let r₀ : Fin m → K := fun b ↦ -M (lowerStrand i) (nwIdx hm b)
  let r₁ : Fin m → K := fun b ↦ M (upperStrand i) (nwIdx hm b)
  have hr₁_eq : r₁ = A 0 := by
    ext b
    simp [r₁, A, hse0]
  have hsub : (pinningP K n i w * M).submatrix (seIdx hm) (nwIdx hm) =
      Matrix.updateRow A 0 (r₀ + w • r₁) := by
    ext a b
    rw [submatrix_apply, pinningP_mul_apply]
    by_cases ha : a = 0
    · subst ha
      have hlu := lowerStrand_ne_upperStrand i
      simp [hse0, hlu.symm, r₀, r₁, mul_comm w]
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ ha (Fin.ext h)
      have hne1 : seIdx hm a ≠ lowerStrand i := by
        simp only [ne_eq, Fin.ext_iff, val_seIdx, val_lowerStrand]; omega
      have hne2 : seIdx hm a ≠ upperStrand i := by
        simp only [ne_eq, Fin.ext_iff, val_seIdx, val_upperStrand]; omega
      simp [ha, hne1, hne2, A]
  have h0_eq : (0 : Fin m) = ⟨0, hm0⟩ := rfl
  rw [swMinor_def, hsub, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hr₁_eq,
    Matrix.updateRow_eq_self, ← swMinor_def, h0_eq]

private theorem swMinor_pinningP_mul_linear_avoid {n : ℕ} (i : Fin (n - 1))
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ (m : ℕ) (hm : m ≤ n), swMinor m hm M ≠ 0) :
    ∃ w : K, ∀ (m : ℕ) (hm : m ≤ n), swMinor m hm (pinningP K n i w * M) ≠ 0 := by
  let m₀ := complementaryIndex i
  have hm₀ : m₀ ≤ n := complementaryIndex_le i
  have hm₀_pos : 0 < m₀ := one_le_complementaryIndex i
  let A : Matrix (Fin m₀) (Fin m₀) K := M.submatrix (seIdx hm₀) (nwIdx hm₀)
  let c₀ : K :=
    (Matrix.updateRow A ⟨0, hm₀_pos⟩ (fun b ↦ -M (lowerStrand i) (nwIdx hm₀ b))).det
  have hw_ex : ∃ w : K, c₀ + w * swMinor m₀ hm₀ M ≠ 0 := by
    by_cases hc : c₀ = 0
    · refine ⟨1, ?_⟩
      rw [hc, zero_add, one_mul]
      exact hM m₀ hm₀
    · refine ⟨0, ?_⟩
      rwa [zero_mul, add_zero]
  obtain ⟨w, hw⟩ := hw_ex
  refine ⟨w, fun m hm ↦ ?_⟩
  rcases lt_trichotomy m m₀ with hlt | heq | hgt
  · rw [swMinor_pinningP_mul_lt i w M m hm hlt]
    exact hM m hm
  · subst heq
    rw [swMinor_pinningP_mul_eq i w M hm]
    exact hw
  · rw [swMinor_pinningP_mul_gt i w M m hm hgt]
    exact hM m hm

private theorem swMinor_longestPinningP_ne_zero {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    swMinor m hm (longestPinningP K n) ≠ 0 := by
  have h1 : longestPinningP K n = (1 : Matrix (Fin n) (Fin n) K) * longestPinningP K n :=
    (Matrix.one_mul _).symm
  rw [h1, swMinor_mul_longestPinningP, seMinor_one, mul_one]
  exact pow_ne_zero _ (by norm_num)

/-- **Unconditional non-vacuity over every field `K`**: for any positive braid word `β` on `n`
strands and any field `K` (including finite fields such as `𝔽₂`), there exists
`z : Fin β.length → K` such that EVERY prefix Morse differential `∂_k(z)` (`0 ≤ k ≤ β.length`)
simultaneously lies in the open Bruhat cell `U w₀ T U`. -/
theorem exists_inOpenBruhatCell_forall_prefix {n : ℕ} (β : PositiveBraidWord n) :
    ∃ z : Fin β.length → K,
      ∀ k : ℕ, k ≤ β.length → InOpenBruhatCell (iteratedDifferentialGL β z k) := by
  suffices h : ∀ (l : ℕ) (hle : l ≤ β.length),
      ∃ z : Fin β.length → K,
        ∀ k : ℕ, k ≤ l → ∀ (m : ℕ) (hm : m ≤ n), swMinor m hm (iteratedDifferential K β z k) ≠ 0 by
    obtain ⟨z, hz⟩ := h β.length le_rfl
    refine ⟨z, fun k hk ↦ ?_⟩
    rw [inOpenBruhatCell_iteratedDifferentialGL_iff]
    exact hz k hk
  intro l hle
  induction l with
  | zero =>
    refine ⟨fun _ ↦ 0, fun k hk m hm ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [iteratedDifferential_zero]
    exact swMinor_longestPinningP_ne_zero m hm
  | succ l' ih =>
    obtain ⟨z', hz'⟩ := ih (Nat.le_of_lt hle)
    have hl' : l' < β.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self l') hle
    obtain ⟨w, hw⟩ := swMinor_pinningP_mul_linear_avoid (β[l'])
      (iteratedDifferential K β z' l') (hz' l' le_rfl)
    let z : Fin β.length → K := fun j ↦ if j.val = l' then w else z' j
    have hprefix : ∀ k ≤ l', iteratedDifferential K β z k = iteratedDifferential K β z' k := by
      intro k hk
      rw [iteratedDifferential_def, iteratedDifferential_def]
      congr 1
      have heq_coords : ∀ (c1 c2 : Fin (β.take k).length → K),
          c1 = c2 → differentialMatrix K (β.take k) c1 = differentialMatrix K (β.take k) c2 := by
        rintro _ _ rfl; rfl
      refine heq_coords _ _ (funext fun j ↦ ?_)
      have hj := j.isLt
      have hlen : (β.take k).length ≤ k := List.length_take_le _ _
      have hjne : j.val ≠ l' := by omega
      simp [takeCoords_apply, z, hjne]
    refine ⟨z, fun k hk m hm ↦ ?_⟩
    by_cases hkl : k ≤ l'
    · rw [hprefix k hkl]
      exact hz' k hkl m hm
    · have hkeq : k = l' + 1 := by omega
      subst hkeq
      rw [iteratedDifferential_succ β z hl', hprefix l' le_rfl]
      have hzw : z ⟨l', hl'⟩ = w := by simp [z]
      rw [hzw]
      exact hw m hm

/-- **Generic Comparison Lemma over the rational function field `ℚ(z₁, …, zₗ)`**
(`1_Coordinates.tex`, Remark 2.5(i)): at the generic coordinate point in
`FractionRing (MvPolynomial (Fin β.length) ℚ)`, every prefix Morse differential `∂_{k+1}` lies in
the open Bruhat cell `U w₀ T U`, and `A_{k+1} = sgn_{k+1} · ∏_{j=1}^{i*_{k+1}} β_j(∂_{k+1})`. -/
theorem comparisonLemma_generic {n : ℕ} (β : PositiveBraidWord n) (k : Fin β.length) :
    let F := FractionRing (MvPolynomial (Fin β.length) ℚ)
    let zGen : Fin β.length → F :=
      fun j ↦ algebraMap (MvPolynomial (Fin β.length) ℚ) F (MvPolynomial.X j)
    InOpenBruhatCell (iteratedDifferentialGL β zGen (k.val + 1)) ∧
    clusterVarEval F β zGen k =
      (-1 : F) ^ (complementaryIndex (β[k]) / 2 + complementaryIndex (β[k]) * (n - 1)) *
        ∏ j : Fin (complementaryIndex (β[k])),
          bruhatNumber (iteratedDifferentialGL β zGen (k.val + 1))
            (nwIdx (complementaryIndex_le (β[k])) j) := by
  intro F zGen
  obtain ⟨z₀, hz₀⟩ := exists_inOpenBruhatCell_forall_prefix (K := ℚ) β
  have hopen : InOpenBruhatCell (iteratedDifferentialGL β zGen (k.val + 1)) := by
    rw [inOpenBruhatCell_iteratedDifferentialGL_iff]
    intro m hm h0
    let Mpoly : Matrix (Fin n) (Fin n) (MvPolynomial (Fin β.length) ℚ) :=
      iteratedDifferential (MvPolynomial (Fin β.length) ℚ) β MvPolynomial.X (k.val + 1)
    let p : MvPolynomial (Fin β.length) ℚ := swMinor m hm Mpoly
    have hp_alg : algebraMap (MvPolynomial (Fin β.length) ℚ) F p =
        swMinor m hm (iteratedDifferential F β zGen (k.val + 1)) := by
      rw [← swMinor_map (algebraMap (MvPolynomial (Fin β.length) ℚ) F), map_iteratedDifferential]
      rfl
    have hp0 : p = 0 := by
      rw [h0] at hp_alg
      exact IsFractionRing.coe_inj.mp (hp_alg.trans (map_zero _).symm)
    have hev : MvPolynomial.eval z₀ p = swMinor m hm (iteratedDifferential ℚ β z₀ (k.val + 1)) := by
      rw [← swMinor_map (MvPolynomial.eval z₀), map_iteratedDifferential]
      congr 2
      ext j
      simp
    have hq0 : swMinor m hm (iteratedDifferential ℚ β z₀ (k.val + 1)) = 0 := by
      rw [← hev, hp0, map_zero]
    exact (inOpenBruhatCell_iteratedDifferentialGL_iff β z₀ (k.val + 1)).mp
      (hz₀ (k.val + 1) (by omega)) m hm hq0
  exact ⟨hopen, comparisonLemma β zGen k hopen⟩

/-- **Coordinate-ring Comparison Lemma** (`0_introduction.tex`, `mainlemma`, `eq:mainidentity`):
for `z ∈ X(w₀β)(K)` (`hz : InBraidVariety β z`), whenever `∂_{k+1}(z) ∈ U w₀ T U`, evaluating
the regular function `clusterVarRegular K β k : BraidVarietyCoordRing K β` at `z` yields
`(-1)^{⌊i*_{k+1}/2⌋ + i*_{k+1}(n-1)} ∏_{j=1}^{i*_{k+1}} β_j(∂_{k+1}(z))`. -/
theorem comparisonLemma_coordRing {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → K)
    (hz : InBraidVariety β z) (k : Fin β.length)
    (hopen : InOpenBruhatCell (iteratedDifferentialGL β z (k.val + 1))) :
    evalHomOfInBraidVariety hz (clusterVarRegular K β k) =
      (-1 : K) ^ (complementaryIndex (β[k]) / 2 + complementaryIndex (β[k]) * (n - 1)) *
        ∏ j : Fin (complementaryIndex (β[k])),
          bruhatNumber (iteratedDifferentialGL β z (k.val + 1))
            (nwIdx (complementaryIndex_le (β[k])) j) := by
  rw [evalHomOfInBraidVariety_clusterVarRegular, comparisonLemma β z k hopen]

/-- Joint non-vacuity witness for `comparisonLemma_coordRing`: on `β = [σ₁, σ₁]` (`n = 2`) at
`z = ![1, 1] : Fin 2 → ℚ` and `k = 0`, both `z ∈ X(w₀β)(ℚ)` and `∂₁(z) ∈ U w₀ T U` hold
simultaneously with `evalHomOfInBraidVariety hz (clusterVarRegular ℚ β k) = 1`. -/
theorem exists_inBraidVariety_and_inOpenBruhatCell_witness :
    let β : PositiveBraidWord 2 := [0, 0]
    let z : Fin 2 → ℚ := ![1, 1]
    let k : Fin β.length := ⟨0, by decide⟩
    ∃ (hz : InBraidVariety β z),
      InOpenBruhatCell (iteratedDifferentialGL β z (k.val + 1)) ∧
        evalHomOfInBraidVariety hz (clusterVarRegular ℚ β k) = 1 := by
  intro β z k
  have hB : braidMatrix ℚ β z = !![0, -1; 1, -1] := by
    have h01 : braidMatrix ℚ β z = pinningB ℚ 2 0 (z 0) * pinningB ℚ 2 0 (z 1) := by
      dsimp [β]
      rw [braidMatrix_cons, braidMatrix_cons, braidMatrix_nil, Matrix.mul_one]
      rfl
    rw [h01]
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      simp [pinningB_apply, Fin.ext_iff, z]
  have hz : InBraidVariety β z := by
    rw [inBraidVariety_def]
    intro r c hcr
    fin_cases r <;> fin_cases c
    · simp at hcr
    · simp at hcr
    · rw [hB, Matrix.mul_apply, Fin.sum_univ_two]
      simp [longestUnsigned_apply]
    · simp at hcr
  have hdiff : iteratedDifferential ℚ β z (k.val + 1) = !![-1, 0; -1, -1] := by
    rw [show k.val + 1 = 0 + 1 from rfl, iteratedDifferential_succ β z (by decide),
      iteratedDifferential_zero]
    ext r c
    rw [pinningP_mul_apply]
    fin_cases r <;> fin_cases c <;>
      simp [β, z, longestPinningP_apply, Fin.ext_iff]
  have hopen : InOpenBruhatCell (iteratedDifferentialGL β z (k.val + 1)) := by
    rw [inOpenBruhatCell_iteratedDifferentialGL_iff]
    intro m hm
    interval_cases m
    · simp
    · rw [hdiff, swMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply]
      change !![(-1 : ℚ), 0; -1, -1] 1 0 ≠ 0
      norm_num
    · rw [swMinor_self, det_iteratedDifferential]
      norm_num
  have hA : evalHomOfInBraidVariety hz (clusterVarRegular ℚ β k) = 1 := by
    rw [evalHomOfInBraidVariety_clusterVarRegular, clusterVarEval_def, nwMinor_def,
      Matrix.det_fin_one, Matrix.submatrix_apply]
    change braidMatrix ℚ ([0] : PositiveBraidWord 2) (takeCoords ℚ z 1 (by decide)) 0 0 = 1
    rw [braidMatrix_cons, braidMatrix_nil, Matrix.mul_one]
    simp [pinningB_apply, Fin.ext_iff, takeCoords_apply, z]
  exact ⟨hz, hopen, hA⟩

end ComparisonLemma

end Papers.arxiv_2601_07776
