module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Kouya, "A Branch-Free General
   Renormalization Scheme for Pair Arithmetic and Its Performance Evaluation", arXiv:2609.35844,
   https://arxiv.org/abs/2609.35844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.CompensatedSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Branch-Free General Renormalization for Pair Arithmetic: Core Definitions

This module formalizes the core definitions, multi-word representations, algorithms, cost formulas,
and structural observations from Sections I, II, and V.B of Tomonori Kouya, *"A Branch-Free General
Renormalization Scheme for Pair Arithmetic and Its Performance Evaluation"* (`arXiv:2609.35844v1`).

All floating-point primitives are stated directly on the canonical shared carriers from
`PaperLib.NumericalAnalysis.FloatingPoint.Binade` and
`PaperLib.NumericalAnalysis.FloatingPoint.CompensatedSum`:
- `FloatingPoint.unitRoundoff p` ($u = 2^{-p}$),
- `FloatingPoint.binadeExponent x` ($e_x = \lfloor \log_2 |x| \rfloor$),
- `FloatingPoint.binadeUlp p x` ($\mathrm{ulp}(x)$),
- `FloatingPoint.IsBinaryFloat p x` (precision-$p$ binary floating-point grid),
- `FloatingPoint.rnBinade p x` (round-to-nearest-even $\mathrm{RN}(x) = \mathrm{fl}(x)$),
- `FloatingPoint.twoSum p a b` (Knuth--M\o ller $\mathrm{TwoSum}$),
- `FloatingPoint.fast2Sum p a b` (Dekker $\mathrm{FastTwoSum}$).

## Main declarations

- `Papers.arxiv_2609_35844.binary32Precision`: IEEE-754 binary32 significand precision $p = 24$.
- `Papers.arxiv_2609_35844.wordSum`: exact sum $\sum_{i=0}^{m-1} v_i$ of an $m$-word expansion.
- `Papers.arxiv_2609_35844.IsBinaryFloatVec`: predicate that the first $m$ words lie on the
  precision-$p$ binary floating-point grid.
- `Papers.arxiv_2609_35844.IsNonOverlapping`: pairwise non-overlap condition
  $|z_{k+1}| \le \tfrac{1}{2}\mathrm{ulp}(z_k)$ for $k = 0, \dots, K-2$ (Equation (1)).
- `Papers.arxiv_2609_35844.exists_nonUnique_isNonOverlapping_binary64`: non-uniqueness of
  non-overlapping $K$-word representations of a given exact sum $S = 1 + 2^{-53}$ (Section V.B).
- `Papers.arxiv_2609_35844.updatePair`, `Papers.arxiv_2609_35844.sweepDown`,
  `Papers.arxiv_2609_35844.sweepUp`: adjacent-pair replacement and bottom-up / top-down sweeps.
- `Papers.arxiv_2609_35844.vecSumSweep`: Stage (0) bottom-up $\mathrm{VecSum}$ sweep of
  Algorithm 1.
- `Papers.arxiv_2609_35844.tailFoldRun`, `Papers.arxiv_2609_35844.tailFoldErr`,
  `Papers.arxiv_2609_35844.tailFold`, `Papers.arxiv_2609_35844.tailFoldUnguarded`: Stage (1)
  tail fold of Algorithm 1 (with and without the $n > K$ guard of Remark 1).
- `Papers.arxiv_2609_35844.fastTwoSumRound`, `Papers.arxiv_2609_35844.fastTwoSumChain`:
  Stage (2) $r$-round bottom-up $\mathrm{FastTwoSum}$ chain of Algorithm 1.
- `Papers.arxiv_2609_35844.renormBFPair`, `Papers.arxiv_2609_35844.renormBFPairUnguarded`:
  Algorithm 1 ($\mathrm{RenormBF\text{-}pair}(v, n, K, r)$) and its unguarded variant.
- `Papers.arxiv_2609_35844.renormBFPairCost`, `Papers.arxiv_2609_35844.recommendedRounds`:
  flop cost formula $C_{\mathrm{RenormBF\text{-}pair}}(n, K, r) = 6(n-1) + (n-K) + 3r(K-1)$
  (Equation (2)) and experimentally selected round count $r(K)$ (Equation (3)).
- `Papers.arxiv_2609_35844.vecSumK`, `Papers.arxiv_2609_35844.renormBFPairDegenerate`,
  `Papers.arxiv_2609_35844.obs_degenerate_to_twoSumChain`: $\mathrm{VecSum}K$ and Observation 1.

## Source correspondence

- Equation (1) (, `renorm_pair_arxiv.tex:126-129`): `IsNonOverlapping`.
- Algorithm 1 (, `renorm_pair_arxiv.tex:201-236`): `vecSumSweep`,
  `tailFold`, `fastTwoSumChain`, `renormBFPair`.
- Equation (2) (, `renorm_pair_arxiv.tex:239-242`): `renormBFPairCost`,
  `renormBFPairCost_eq_stage_sum`.
- Equation (3) (, `renorm_pair_arxiv.tex:248-251`): `recommendedRounds`.
- Observation 1 (, `renorm_pair_arxiv.tex:295-300`): `vecSumK`,
  `renormBFPairDegenerate`, `obs_degenerate_to_twoSumChain`, `obs_degenerate_eq_vecSumK_two`.
- Section V.B non-uniqueness (`renorm_pair_arxiv.tex:720-724`):
  `exists_nonUnique_isNonOverlapping_binary64`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35844

open FloatingPoint

/-! ### Section I: Multi-word representations and the non-overlapping condition -/

/-- Significand precision $p = 24$ of IEEE-754 binary32 (single precision), as defined in
Section I (`renorm_pair_arxiv.tex:122-123`). -/
def binary32Precision : ℕ := 24

theorem binary32Precision_def : binary32Precision = 24 := by rfl

@[simp]
theorem binary32Precision_val : binary32Precision = 24 := by rfl

/-- Exact sum $S = \sum_{i=0}^{m-1} v_i$ of the first $m$ words of a multi-word array $v$. -/
def wordSum (m : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, v i

theorem wordSum_def (m : ℕ) (v : ℕ → ℝ) :
    wordSum m v = ∑ i ∈ Finset.range m, v i := by rfl

@[simp]
theorem wordSum_zero (v : ℕ → ℝ) : wordSum 0 v = 0 := by
  rw [wordSum_def, Finset.range_zero, Finset.sum_empty]

@[simp]
theorem wordSum_one (v : ℕ → ℝ) : wordSum 1 v = v 0 := by
  rw [wordSum_def, Finset.range_one, Finset.sum_singleton]

theorem wordSum_succ (m : ℕ) (v : ℕ → ℝ) :
    wordSum (m + 1) v = wordSum m v + v m := by
  rw [wordSum_def, wordSum_def, Finset.sum_range_succ]

theorem wordSum_two (v : ℕ → ℝ) : wordSum 2 v = v 0 + v 1 := by
  rw [wordSum_succ, wordSum_one]

theorem wordSum_three (v : ℕ → ℝ) : wordSum 3 v = v 0 + v 1 + v 2 := by
  rw [wordSum_succ, wordSum_two]

theorem wordSum_four (v : ℕ → ℝ) : wordSum 4 v = v 0 + v 1 + v 2 + v 3 := by
  rw [wordSum_succ, wordSum_three]

theorem wordSum_congr {m : ℕ} {u v : ℕ → ℝ} (h : ∀ i < m, u i = v i) :
    wordSum m u = wordSum m v := by
  rw [wordSum_def, wordSum_def]
  exact Finset.sum_congr rfl (fun i hi ↦ h i (Finset.mem_range.mp hi))

/-- Predicate that the first $m$ components $v_0, \dots, v_{m-1}$ of $v$ are precision-$p$
binary floating-point numbers (`IsBinaryFloat p (v i)`). -/
def IsBinaryFloatVec (p m : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ i < m, IsBinaryFloat p (v i)

theorem isBinaryFloatVec_def (p m : ℕ) (v : ℕ → ℝ) :
    IsBinaryFloatVec p m v = (∀ i < m, IsBinaryFloat p (v i)) := by rfl

@[simp]
theorem isBinaryFloatVec_iff (p m : ℕ) (v : ℕ → ℝ) :
    IsBinaryFloatVec p m v ↔ ∀ i < m, IsBinaryFloat p (v i) := by rfl

theorem isBinaryFloatVec_zero (p : ℕ) (v : ℕ → ℝ) : IsBinaryFloatVec p 0 v := by
  intro i hi
  omega

theorem IsBinaryFloatVec.mono {p m₁ m₂ : ℕ} {v : ℕ → ℝ}
    (h : IsBinaryFloatVec p m₂ v) (hle : m₁ ≤ m₂) :
    IsBinaryFloatVec p m₁ v :=
  fun i hi ↦ h i (lt_of_lt_of_le hi hle)

/-- Pairwise non-overlapping condition (Equation (1), ,
`renorm_pair_arxiv.tex:126-129`): a $K$-word array $z$ is non-overlapping at precision $p$ if
$|z_{k+1}| \le \tfrac{1}{2}\mathrm{ulp}(z_k)$ for all $k = 0, \dots, K-2$. -/
def IsNonOverlapping (p K : ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ k, k + 1 < K → |z (k + 1)| ≤ binadeUlp p (z k) / 2

theorem isNonOverlapping_def (p K : ℕ) (z : ℕ → ℝ) :
    IsNonOverlapping p K z = (∀ k, k + 1 < K → |z (k + 1)| ≤ binadeUlp p (z k) / 2) := by rfl

@[simp]
theorem isNonOverlapping_iff (p K : ℕ) (z : ℕ → ℝ) :
    IsNonOverlapping p K z ↔ ∀ k, k + 1 < K → |z (k + 1)| ≤ binadeUlp p (z k) / 2 := by rfl

theorem isNonOverlapping_zero (p : ℕ) (z : ℕ → ℝ) : IsNonOverlapping p 0 z := by
  intro k hk
  omega

theorem isNonOverlapping_one (p : ℕ) (z : ℕ → ℝ) : IsNonOverlapping p 1 z := by
  intro k hk
  omega

theorem isNonOverlapping_two_iff (p : ℕ) (z : ℕ → ℝ) :
    IsNonOverlapping p 2 z ↔ |z 1| ≤ binadeUlp p (z 0) / 2 := by
  rw [isNonOverlapping_iff]
  constructor
  · intro h
    exact h 0 (by omega)
  · intro h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact h

theorem isNonOverlapping_three_iff (p : ℕ) (z : ℕ → ℝ) :
    IsNonOverlapping p 3 z ↔
      |z 1| ≤ binadeUlp p (z 0) / 2 ∧ |z 2| ≤ binadeUlp p (z 1) / 2 := by
  rw [isNonOverlapping_iff]
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1

/-- Concrete 2-word representation $z^{(1)} = (1, 2^{-53})$ of $S = 1 + 2^{-53}$ from Section V.B
(`renorm_pair_arxiv.tex:721-723`). -/
noncomputable def nonUniqueRepA : ℕ → ℝ
  | 0 => 1
  | 1 => (2 : ℝ) ^ (-53 : ℤ)
  | _ => 0

/-- Concrete 2-word representation $z^{(2)} = (1 + 2^{-52}, -2^{-53})$ of $S = 1 + 2^{-53}$ from
Section V.B (`renorm_pair_arxiv.tex:721-723`). -/
noncomputable def nonUniqueRepB : ℕ → ℝ
  | 0 => 1 + (2 : ℝ) ^ (-52 : ℤ)
  | 1 => -((2 : ℝ) ^ (-53 : ℤ))
  | _ => 0

@[simp]
theorem nonUniqueRepA_zero : nonUniqueRepA 0 = 1 := by rfl

@[simp]
theorem nonUniqueRepA_one : nonUniqueRepA 1 = (2 : ℝ) ^ (-53 : ℤ) := by rfl

@[simp]
theorem nonUniqueRepB_zero : nonUniqueRepB 0 = 1 + (2 : ℝ) ^ (-52 : ℤ) := by rfl

@[simp]
theorem nonUniqueRepB_one : nonUniqueRepB 1 = -((2 : ℝ) ^ (-53 : ℤ)) := by rfl

/-- **Non-uniqueness of non-overlapping $K$-word representations** (Section V.B,
`renorm_pair_arxiv.tex:720-724`): in IEEE-754 binary64 ($p = 53$, $K = 2$), for the exact sum
$S = 1 + 2^{-53}$, both $(1, 2^{-53})$ and $(1 + 2^{-52}, -2^{-53})$ consist of binary64 floats,
are pairwise non-overlapping (`IsNonOverlapping 53 2`), sum to $S$, and have distinct words. -/
theorem exists_nonUnique_isNonOverlapping_binary64 :
    IsBinaryFloatVec 53 2 nonUniqueRepA ∧
      IsBinaryFloatVec 53 2 nonUniqueRepB ∧
      IsNonOverlapping 53 2 nonUniqueRepA ∧
      IsNonOverlapping 53 2 nonUniqueRepB ∧
      wordSum 2 nonUniqueRepA = 1 + (2 : ℝ) ^ (-53 : ℤ) ∧
      wordSum 2 nonUniqueRepB = 1 + (2 : ℝ) ^ (-53 : ℤ) ∧
      nonUniqueRepA 0 ≠ nonUniqueRepB 0 ∧
      nonUniqueRepA 1 ≠ nonUniqueRepB 1 := by
  have hfltA : IsBinaryFloatVec 53 2 nonUniqueRepA := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa using isBinaryFloat_one (p := 53) (by omega)
    · simpa using isBinaryFloat_zpow_two (p := 53) (by omega) (-53)
  have hfltB : IsBinaryFloatVec 53 2 nonUniqueRepB := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h := isBinaryFloat_one_add_machineEps (p := 53) (by omega)
      rw [machineEps_def] at h
      simpa using h
    · simpa using (isBinaryFloat_zpow_two (p := 53) (by omega) (-53)).neg
  have hnoA : IsNonOverlapping 53 2 nonUniqueRepA := by
    rw [isNonOverlapping_two_iff, nonUniqueRepA_zero, nonUniqueRepA_one, binadeUlp_one,
      machineEps_def]
    norm_num
  have hnoB : IsNonOverlapping 53 2 nonUniqueRepB := by
    rw [isNonOverlapping_two_iff, nonUniqueRepB_zero, nonUniqueRepB_one]
    have hpos : (1 : ℝ) + (2 : ℝ) ^ (-52 : ℤ) ≠ 0 := by norm_num
    have hexp : binadeExponent ((1 : ℝ) + (2 : ℝ) ^ (-52 : ℤ)) = 0 := by
      rw [binadeExponent_eq_iff hpos]
      norm_num
    rw [binadeUlp_of_ne_zero 53 hpos, hexp]
    norm_num
  refine ⟨hfltA, hfltB, hnoA, hnoB, ?_, ?_, by norm_num, by norm_num⟩
  · rw [wordSum_two, nonUniqueRepA_zero, nonUniqueRepA_one]
  · rw [wordSum_two, nonUniqueRepB_zero, nonUniqueRepB_one]
    norm_num

/-! ### Section II: Adjacent-pair updates, sweeps, and Algorithm 1 (`RenormBF-pair`) -/

/-- Replace the adjacent pair $(v_i, v_{i+1})$ in a word array $v : \mathbb{N} \to \mathbb{R}$ by
$(s, e) = f(v_i, v_{i+1})$, leaving all other indices unchanged. -/
def updatePair (f : ℝ → ℝ → ℝ × ℝ) (i : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦
    if j = i then (f (v i) (v (i + 1))).1
    else if j = i + 1 then (f (v i) (v (i + 1))).2
    else v j

theorem updatePair_def (f : ℝ → ℝ → ℝ × ℝ) (i : ℕ) (v : ℕ → ℝ) (j : ℕ) :
    updatePair f i v j =
      if j = i then (f (v i) (v (i + 1))).1
      else if j = i + 1 then (f (v i) (v (i + 1))).2
      else v j := by rfl

@[simp]
theorem updatePair_self (f : ℝ → ℝ → ℝ × ℝ) (i : ℕ) (v : ℕ → ℝ) :
    updatePair f i v i = (f (v i) (v (i + 1))).1 := by
  simp [updatePair_def]

@[simp]
theorem updatePair_succ (f : ℝ → ℝ → ℝ × ℝ) (i : ℕ) (v : ℕ → ℝ) :
    updatePair f i v (i + 1) = (f (v i) (v (i + 1))).2 := by
  simp [updatePair_def]

theorem updatePair_of_ne (f : ℝ → ℝ → ℝ × ℝ) (i : ℕ) (v : ℕ → ℝ) {j : ℕ}
    (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    updatePair f i v j = v j := by
  simp [updatePair_def, h1, h2]

/-- Exact sum transformation under an adjacent-pair update
$(v_i, v_{i+1}) \leftarrow f(v_i, v_{i+1})$ for any prefix length $m$ with $i + 1 < m$. -/
theorem wordSum_updatePair (f : ℝ → ℝ → ℝ × ℝ) {i m : ℕ} (hi : i + 1 < m) (v : ℕ → ℝ) :
    wordSum m (updatePair f i v) =
      wordSum m v + ((f (v i) (v (i + 1))).1 + (f (v i) (v (i + 1))).2 - (v i + v (i + 1))) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · have hm1 : m ≠ i := by omega
      have hm2 : m ≠ i + 1 := by omega
      rw [wordSum_succ, wordSum_succ, ih hlt, updatePair_of_ne f i v hm1 hm2]
      ring
    · rw [wordSum_succ, wordSum_succ, wordSum_succ, wordSum_succ, updatePair_succ, updatePair_self]
      have hcongr : wordSum i (updatePair f i v) = wordSum i v := by
        refine wordSum_congr (fun j hj ↦ ?_)
        exact updatePair_of_ne f i v (by omega) (by omega)
      rw [hcongr]
      ring

/-- If an adjacent gate $f$ preserves the pair sum $s + e = v_i + v_{i+1}$, then `updatePair f i`
leaves `wordSum m` invariant for all $m > i + 1$. -/
theorem wordSum_updatePair_eq_of_add_eq (f : ℝ → ℝ → ℝ × ℝ) {i m : ℕ} (hi : i + 1 < m)
    (v : ℕ → ℝ) (hsum : (f (v i) (v (i + 1))).1 + (f (v i) (v (i + 1))).2 = v i + v (i + 1)) :
    wordSum m (updatePair f i v) = wordSum m v := by
  rw [wordSum_updatePair f hi v, hsum]
  ring

/-- If an adjacent gate $f$ maps precision-$p$ binary floats to precision-$p$ binary floats at index
$i$, then `updatePair f i` preserves `IsBinaryFloatVec p m`. -/
theorem isBinaryFloatVec_updatePair (f : ℝ → ℝ → ℝ × ℝ) {p i m : ℕ} {v : ℕ → ℝ}
    (hv : IsBinaryFloatVec p m v)
    (h1 : IsBinaryFloat p (f (v i) (v (i + 1))).1)
    (h2 : IsBinaryFloat p (f (v i) (v (i + 1))).2) :
    IsBinaryFloatVec p m (updatePair f i v) := by
  intro j hj
  by_cases hj1 : j = i
  · subst hj1
    simpa using h1
  · by_cases hj2 : j = i + 1
    · subst hj2
      simpa using h2
    · rw [updatePair_of_ne f i v hj1 hj2]
      exact hv j hj

/-- Descending (bottom-up) sweep `for i <- m - 1 downto 0 do v <- step i v`. -/
def sweepDown (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, v => v
  | m + 1, v => sweepDown step m (step m v)

@[simp]
theorem sweepDown_zero (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (v : ℕ → ℝ) :
    sweepDown step 0 v = v := by rfl

@[simp]
theorem sweepDown_succ (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (m : ℕ) (v : ℕ → ℝ) :
    sweepDown step (m + 1) v = sweepDown step m (step m v) := by rfl

theorem sweepDown_one (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (v : ℕ → ℝ) :
    sweepDown step 1 v = step 0 v := by rfl

theorem sweepDown_two (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (v : ℕ → ℝ) :
    sweepDown step 2 v = step 0 (step 1 v) := by rfl

/-- Ascending (top-down) sweep `for i <- 0 to m - 1 do v <- step i v`. -/
def sweepUp (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, v => v
  | m + 1, v => step m (sweepUp step m v)

@[simp]
theorem sweepUp_zero (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (v : ℕ → ℝ) :
    sweepUp step 0 v = v := by rfl

@[simp]
theorem sweepUp_succ (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (m : ℕ) (v : ℕ → ℝ) :
    sweepUp step (m + 1) v = step m (sweepUp step m v) := by rfl

theorem sweepUp_one (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (v : ℕ → ℝ) :
    sweepUp step 1 v = step 0 v := by rfl

theorem sweepUp_two (step : ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (v : ℕ → ℝ) :
    sweepUp step 2 v = step 1 (step 0 v) := by rfl

/-- Stage (0) of Algorithm 1 (, `renorm_pair_arxiv.tex:212-216`):
the bottom-up $\mathrm{VecSum}$ sweep
`for i <- n - 2 downto 0 do (v_i, v_{i+1}) <- TwoSum(v_i, v_{i+1})`. -/
noncomputable def vecSumSweep (p n : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  sweepDown (updatePair (twoSum p)) (n - 1) v

theorem vecSumSweep_def (p n : ℕ) (v : ℕ → ℝ) :
    vecSumSweep p n v = sweepDown (updatePair (twoSum p)) (n - 1) v := by rfl

@[simp]
theorem vecSumSweep_zero (p : ℕ) (v : ℕ → ℝ) : vecSumSweep p 0 v = v := by rfl

@[simp]
theorem vecSumSweep_one (p : ℕ) (v : ℕ → ℝ) : vecSumSweep p 1 v = v := by rfl

theorem vecSumSweep_two (p : ℕ) (v : ℕ → ℝ) :
    vecSumSweep p 2 v = updatePair (twoSum p) 0 v := by rfl

theorem vecSumSweep_three (p : ℕ) (v : ℕ → ℝ) :
    vecSumSweep p 3 v = updatePair (twoSum p) 0 (updatePair (twoSum p) 1 v) := by rfl

/-- Running accumulator $t_m$ of Stage (1) (tail fold, `renorm_pair_arxiv.tex:220-225, 349-353`):
$t_0 = w_{n-1}$ and $t_{j+1} = \mathrm{fl}(t_j + w_{n - 2 - j})$ for $j = 0, \dots, n - K - 2$. -/
noncomputable def tailFoldRun (p n : ℕ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w (n - 1)
  | j + 1 => rnBinade p (tailFoldRun p n w j + w (n - 2 - j))

@[simp]
theorem tailFoldRun_zero (p n : ℕ) (w : ℕ → ℝ) :
    tailFoldRun p n w 0 = w (n - 1) := by rfl

@[simp]
theorem tailFoldRun_succ (p n : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    tailFoldRun p n w (j + 1) = rnBinade p (tailFoldRun p n w j + w (n - 2 - j)) := by rfl

/-- Rounding error $\delta_j$ ($1 \le j \le n - K$) of the $j$-th floating-point addition in the
tail fold of Stage (1) (Proposition 1 proof, `renorm_pair_arxiv.tex:349-356`):
- for $1 \le j \le n - 1 - K$, $\delta_j = (t_{j-1} + w_{n - 1 - j}) - t_j$,
- for $j = n - K$ (when $n > K$), $\delta_{n-K} = (w_{K-1} + t_{n - 1 - K}) - u_{K-1}$. -/
noncomputable def tailFoldErr (p n K : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j < n - K then
    (tailFoldRun p n w (j - 1) + w (n - 1 - j)) -
      rnBinade p (tailFoldRun p n w (j - 1) + w (n - 1 - j))
  else if j = n - K ∧ K < n then
    (w (K - 1) + tailFoldRun p n w (n - 1 - K)) -
      rnBinade p (w (K - 1) + tailFoldRun p n w (n - 1 - K))
  else 0

theorem tailFoldErr_def (p n K : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    tailFoldErr p n K w j =
      if j = 0 then 0
      else if j < n - K then
        (tailFoldRun p n w (j - 1) + w (n - 1 - j)) -
          rnBinade p (tailFoldRun p n w (j - 1) + w (n - 1 - j))
      else if j = n - K ∧ K < n then
        (w (K - 1) + tailFoldRun p n w (n - 1 - K)) -
          rnBinade p (w (K - 1) + tailFoldRun p n w (n - 1 - K))
      else 0 := by rfl

@[simp]
theorem tailFoldErr_zero (p n K : ℕ) (w : ℕ → ℝ) :
    tailFoldErr p n K w 0 = 0 := by
  simp [tailFoldErr_def]

theorem tailFoldErr_of_lt (p n K : ℕ) (w : ℕ → ℝ) {j : ℕ} (hj0 : 0 < j) (hj : j < n - K) :
    tailFoldErr p n K w j =
      (tailFoldRun p n w (j - 1) + w (n - 1 - j)) - tailFoldRun p n w j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hsub : n - 1 - (m + 1) = n - 2 - m := by omega
  simp [tailFoldErr_def, hj, hsub]

theorem tailFoldErr_last (p n K : ℕ) (w : ℕ → ℝ) (hKn : K < n) :
    tailFoldErr p n K w (n - K) =
      (w (K - 1) + tailFoldRun p n w (n - 1 - K)) -
        rnBinade p (w (K - 1) + tailFoldRun p n w (n - 1 - K)) := by
  have hne : n - K ≠ 0 := by omega
  simp [tailFoldErr_def, hne, hKn]

/-- Stage (1) of Algorithm 1 (, `renorm_pair_arxiv.tex:218-226`):
if $n > K$, fold the discarded tail $w_{n-1}, \dots, w_K$ into $w_{K-1}$ via
$u_{K-1} = \mathrm{fl}(w_{K-1} + t_{n-1-K})$ while leaving $w_0, \dots, w_{K-2}$ untouched;
if $n \le K$, do nothing. -/
noncomputable def tailFold (p n K : ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  if K < n then
    Function.update w (K - 1) (rnBinade p (w (K - 1) + tailFoldRun p n w (n - 1 - K)))
  else w

theorem tailFold_def (p n K : ℕ) (w : ℕ → ℝ) :
    tailFold p n K w =
      if K < n then
        Function.update w (K - 1) (rnBinade p (w (K - 1) + tailFoldRun p n w (n - 1 - K)))
      else w := by rfl

@[simp]
theorem tailFold_of_le (p : ℕ) {n K : ℕ} (h : n ≤ K) (w : ℕ → ℝ) :
    tailFold p n K w = w := by
  have hnot : ¬ (K < n) := by omega
  simp [tailFold_def, hnot]

theorem tailFold_self (p K : ℕ) (w : ℕ → ℝ) :
    tailFold p K K w = w :=
  tailFold_of_le p le_rfl w

theorem tailFold_of_lt (p : ℕ) {n K : ℕ} (h : K < n) (w : ℕ → ℝ) :
    tailFold p n K w =
      Function.update w (K - 1) (rnBinade p (w (K - 1) + tailFoldRun p n w (n - 1 - K))) := by
  simp [tailFold_def, h]

/-- Unguarded variant of Stage (1) analyzed in Remark 1 (,
`renorm_pair_arxiv.tex:275-285`), where the `if n > K` guard is omitted so that
$t \leftarrow w_{n-1}$, the loop `for i <- n-2 downto K` runs ($0$ times when $n = K$), and
$w_{K-1} \leftarrow \mathrm{fl}(w_{K-1} + t)$ is always executed. -/
noncomputable def tailFoldUnguarded (p n K : ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  Function.update w (K - 1) (rnBinade p (w (K - 1) + tailFoldRun p n w (n - 1 - K)))

theorem tailFoldUnguarded_def (p n K : ℕ) (w : ℕ → ℝ) :
    tailFoldUnguarded p n K w =
      Function.update w (K - 1) (rnBinade p (w (K - 1) + tailFoldRun p n w (n - 1 - K))) := by rfl

/-- One bottom-up round of the $\mathrm{FastTwoSum}$ chain on the $K$ retained words
(`for i <- K - 2 downto 0 do (v_i, v_{i+1}) <- FastTwoSum(v_i, v_{i+1})`,
`renorm_pair_arxiv.tex:230-232`). -/
noncomputable def fastTwoSumRound (p K : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  sweepDown (updatePair (fast2Sum p)) (K - 1) v

theorem fastTwoSumRound_def (p K : ℕ) (v : ℕ → ℝ) :
    fastTwoSumRound p K v = sweepDown (updatePair (fast2Sum p)) (K - 1) v := by rfl

@[simp]
theorem fastTwoSumRound_zero (p : ℕ) (v : ℕ → ℝ) : fastTwoSumRound p 0 v = v := by rfl

@[simp]
theorem fastTwoSumRound_one (p : ℕ) (v : ℕ → ℝ) : fastTwoSumRound p 1 v = v := by rfl

theorem fastTwoSumRound_two (p : ℕ) (v : ℕ → ℝ) :
    fastTwoSumRound p 2 v = updatePair (fast2Sum p) 0 v := by rfl

theorem fastTwoSumRound_three (p : ℕ) (v : ℕ → ℝ) :
    fastTwoSumRound p 3 v = updatePair (fast2Sum p) 0 (updatePair (fast2Sum p) 1 v) := by rfl

/-- Stage (2) of Algorithm 1 (, `renorm_pair_arxiv.tex:228-233`):
$r$ rounds of the bottom-up $\mathrm{FastTwoSum}$ chain over the $K$ retained words. -/
noncomputable def fastTwoSumChain (p K : ℕ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, v => v
  | r + 1, v => fastTwoSumChain p K r (fastTwoSumRound p K v)

@[simp]
theorem fastTwoSumChain_zero (p K : ℕ) (v : ℕ → ℝ) :
    fastTwoSumChain p K 0 v = v := by rfl

@[simp]
theorem fastTwoSumChain_succ (p K r : ℕ) (v : ℕ → ℝ) :
    fastTwoSumChain p K (r + 1) v = fastTwoSumChain p K r (fastTwoSumRound p K v) := by rfl

theorem fastTwoSumChain_one (p K : ℕ) (v : ℕ → ℝ) :
    fastTwoSumChain p K 1 v = fastTwoSumRound p K v := by rfl

theorem fastTwoSumChain_two (p K : ℕ) (v : ℕ → ℝ) :
    fastTwoSumChain p K 2 v = fastTwoSumRound p K (fastTwoSumRound p K v) := by rfl

/-- **Algorithm 1 ($\mathrm{RenormBF\text{-}pair}(v, n, K, r)$)** (,
`renorm_pair_arxiv.tex:201-236`):
- Stage (0): bottom-up $\mathrm{VecSum}$ sweep over $v_0, \dots, v_{n-1}$,
- Stage (1): tail fold of $v_{n-1}, \dots, v_K$ into $v_{K-1}$ (guarded by $n > K$),
- Stage (2): $r$ rounds of the bottom-up $\mathrm{FastTwoSum}$ chain over $v_0, \dots, v_{K-1}$. -/
noncomputable def renormBFPair (p n K r : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fastTwoSumChain p K r (tailFold p n K (vecSumSweep p n v))

theorem renormBFPair_def (p n K r : ℕ) (v : ℕ → ℝ) :
    renormBFPair p n K r v =
      fastTwoSumChain p K r (tailFold p n K (vecSumSweep p n v)) := by rfl

@[simp]
theorem renormBFPair_of_eq (p K r : ℕ) (v : ℕ → ℝ) :
    renormBFPair p K K r v = fastTwoSumChain p K r (vecSumSweep p K v) := by
  rw [renormBFPair_def, tailFold_self]

/-- Unguarded variant of $\mathrm{RenormBF\text{-}pair}$ with the $n > K$ guard removed from
Stage (1), as studied in Remark 1 (, `renorm_pair_arxiv.tex:275-285`). -/
noncomputable def renormBFPairUnguarded (p n K r : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fastTwoSumChain p K r (tailFoldUnguarded p n K (vecSumSweep p n v))

theorem renormBFPairUnguarded_def (p n K r : ℕ) (v : ℕ → ℝ) :
    renormBFPairUnguarded p n K r v =
      fastTwoSumChain p K r (tailFoldUnguarded p n K (vecSumSweep p n v)) := by rfl

/-! ### Section II.B & IV: Flop cost formula (Equation (2)) and round selection (Equation (3)) -/

/-- Flop cost of Stage (0) ($\mathrm{VecSum}$ sweep: $n - 1$ calls to $\mathrm{TwoSum}$ at $6$
flops each): $6(n - 1)$ flops (`renorm_pair_arxiv.tex:213`). -/
def vecSumSweepCost (n : ℕ) : ℕ := 6 * (n - 1)

/-- Flop cost of Stage (1) (tail fold: $n - K$ floating-point additions when $n > K$, and $0$
when $n = K$): $n - K$ flops (`renorm_pair_arxiv.tex:219, 279-281`). -/
def tailFoldCost (n K : ℕ) : ℕ := n - K

/-- Flop cost of Stage (2) ($r$ rounds of $K - 1$ calls to $\mathrm{FastTwoSum}$ at $3$ flops
each): $3 r (K - 1)$ flops (`renorm_pair_arxiv.tex:228`). -/
def fastTwoSumChainCost (K r : ℕ) : ℕ := 3 * r * (K - 1)

/-- Total flop cost $C_{\mathrm{RenormBF\text{-}pair}}(n, K, r) = 6(n-1) + (n-K) + 3r(K-1)$ of
Algorithm 1 (Equation (2), , `renorm_pair_arxiv.tex:239-242`). -/
def renormBFPairCost (n K r : ℕ) : ℕ :=
  6 * (n - 1) + (n - K) + 3 * r * (K - 1)

theorem renormBFPairCost_def (n K r : ℕ) :
    renormBFPairCost n K r = 6 * (n - 1) + (n - K) + 3 * r * (K - 1) := by rfl

/-- Equation (2) decomposes as the sum of the flop counts of Stages (0), (1), and (2). -/
theorem renormBFPairCost_eq_stage_sum (n K r : ℕ) :
    renormBFPairCost n K r =
      vecSumSweepCost n + tailFoldCost n K + fastTwoSumChainCost K r := by rfl

@[simp]
theorem renormBFPairCost_self (K r : ℕ) :
    renormBFPairCost K K r = (6 + 3 * r) * (K - 1) := by
  rw [renormBFPairCost_def, Nat.sub_self, add_zero, ← Nat.add_mul]

/-- Recommended chain round count $r(K)$ (Equation (3), ,
`renorm_pair_arxiv.tex:248-251`): $r = 1$ for $K \le 3$ and $r = 2$ for $K = 4$ (and $K \ge 4$). -/
def recommendedRounds (K : ℕ) : ℕ :=
  if K ≤ 3 then 1 else 2

theorem recommendedRounds_def (K : ℕ) :
    recommendedRounds K = if K ≤ 3 then 1 else 2 := by rfl

@[simp]
theorem recommendedRounds_of_le_three {K : ℕ} (hK : K ≤ 3) :
    recommendedRounds K = 1 := by
  simp [recommendedRounds_def, hK]

@[simp]
theorem recommendedRounds_four : recommendedRounds 4 = 2 := by rfl

/-- Flop cost of the $(K-1)$-stage $\mathrm{VecSum}K$ $\mathrm{TwoSum}$ chain: $6(K-1)$ flops
(`renorm_pair_arxiv.tex:289`). -/
def vecSumKCost (K : ℕ) : ℕ := 6 * (K - 1)

theorem vecSumKCost_def (K : ℕ) : vecSumKCost K = 6 * (K - 1) := by rfl

/-- Verification of all flop counts reported in Table I ($n = K + 1$,
`renorm_pair_arxiv.tex:540-570`) and Table II / Table IV ($n = K$,
`renorm_pair_arxiv.tex:610-648, 818-834`), including the $25\%$ flop reduction at $K = 3$
($18$ flops vs $24$ flops for $\mathrm{VecSum3} \times 2$) and cost equality at $K = 4$
($36$ flops for both $\mathrm{RenormBF\text{-}pair}\ (r = 2)$ and $\mathrm{VecSum4} \times 2$). -/
theorem table_flop_costs :
    -- Table I (n = K + 1): VecSumK
    vecSumKCost 2 = 6 ∧ vecSumKCost 3 = 12 ∧ vecSumKCost 4 = 18 ∧
    -- Table I (n = K + 1): RenormBF-pair with r = 1
    renormBFPairCost 3 2 1 = 16 ∧ renormBFPairCost 4 3 1 = 25 ∧ renormBFPairCost 5 4 1 = 34 ∧
    -- Table I (n = K + 1): RenormBF-pair with r = 2
    renormBFPairCost 3 2 2 = 19 ∧ renormBFPairCost 4 3 2 = 31 ∧ renormBFPairCost 5 4 2 = 43 ∧
    -- Table II & IV (n = K): RenormBF-pair with r = 1 and r = 2
    renormBFPairCost 2 2 1 = 9 ∧ renormBFPairCost 3 3 1 = 18 ∧ renormBFPairCost 4 4 1 = 27 ∧
    renormBFPairCost 3 3 2 = 24 ∧ renormBFPairCost 4 4 2 = 36 ∧
    -- Section IV.D cost comparison: 18 * 4 = 24 * 3 (25% cheaper at K = 3) and 36 = 2 * 18 at K = 4
    4 * renormBFPairCost 3 3 (recommendedRounds 3) = 3 * (2 * vecSumKCost 3) ∧
    renormBFPairCost 4 4 (recommendedRounds 4) = 2 * vecSumKCost 4 := by
  decide

/-! ### Section II.C: Relation to $\mathrm{VecSum}K$ (Observation 1) -/

/-- The top-down $(K-1)$-stage $\mathrm{TwoSum}$ chain $\mathrm{VecSum}K$ of Mukunoki and Ozaki
(`renorm_pair_arxiv.tex:147-149, 289, 295-300`):
for $i = 0, \dots, K - 2$, $(v_i, v_{i+1}) \leftarrow \mathrm{TwoSum}(v_i, v_{i+1})$. -/
noncomputable def vecSumK (p K : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  sweepUp (updatePair (twoSum p)) (K - 1) v

theorem vecSumK_def (p K : ℕ) (v : ℕ → ℝ) :
    vecSumK p K v = sweepUp (updatePair (twoSum p)) (K - 1) v := by rfl

@[simp]
theorem vecSumK_zero (p : ℕ) (v : ℕ → ℝ) : vecSumK p 0 v = v := by rfl

@[simp]
theorem vecSumK_one (p : ℕ) (v : ℕ → ℝ) : vecSumK p 1 v = v := by rfl

theorem vecSumK_two (p : ℕ) (v : ℕ → ℝ) :
    vecSumK p 2 v = updatePair (twoSum p) 0 v := by rfl

theorem vecSumK_three (p : ℕ) (v : ℕ → ℝ) :
    vecSumK p 3 v = updatePair (twoSum p) 1 (updatePair (twoSum p) 0 v) := by rfl

/-- Degenerate specialization of $\mathrm{RenormBF\text{-}pair}$ described in Observation 1
(, `renorm_pair_arxiv.tex:295-300`): set $n = K$ (no tail), drop
Stage (0), and replace $\mathrm{FastTwoSum}$ in Stage (2) ($r = 1$) by a $(K-1)$-stage
$\mathrm{TwoSum}$ chain (`sweep`). -/
noncomputable def renormBFPairDegenerate
    (sweep : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ)) (p K : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  sweep p K (tailFold p K K v)

/-- **Observation 1** (, `renorm_pair_arxiv.tex:295-300`):
degenerating $\mathrm{RenormBF\text{-}pair}$ to $n = K$ (so Stage (1) `tailFold p K K` is the
identity with no tail to fold), dropping Stage (0), and replacing Stage (2) by a $(K-1)$-stage
$\mathrm{TwoSum}$ chain yields that $(K-1)$-stage $\mathrm{TwoSum}$ chain over the $K$ retained
words; in particular, with the top-down $\mathrm{TwoSum}$ chain it equals $\mathrm{VecSum}K$ for
all $K$, and for $K = 2$ the bottom-up and top-down $\mathrm{TwoSum}$ chains coincide. -/
theorem obs_degenerate_to_twoSumChain (p K : ℕ) (v : ℕ → ℝ) :
    renormBFPairDegenerate vecSumK p K v = vecSumK p K v ∧
      renormBFPairDegenerate vecSumSweep p K v = vecSumSweep p K v := by
  simp [renormBFPairDegenerate]

theorem obs_degenerate_eq_vecSumK_two (p : ℕ) (v : ℕ → ℝ) :
    renormBFPairDegenerate vecSumSweep p 2 v = vecSumK p 2 v := by
  rfl

end Papers.arxiv_2609_35844
