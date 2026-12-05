module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import PaperLib.InformationTheory.Coding.CSS
public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.RealKrawtchouk
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.Krawtchouk

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Core Definitions for the Quantum Hamming Bound in Arbitrary Local Dimension

Core mathematical definitions and foundational combinatorial identities for the formalization of
Yu-Xuan Zhang and Jing-Ling Chen, *"The Quantum Hamming Bound in Arbitrary Local Dimension"*
(`arXiv:2606.22538`), built directly on the canonical upstream carriers `Coding.QuditSpace`,
`Coding.IsQuantumErrorDetecting`, `TauCeti.hammingBallVolume`, `TauCeti.hammingBall`, and
`TauCeti.krawtchouk`.

## Main definitions

* `Papers.arxiv_2606_22538.IsExactQuantumSubspaceCode`: an exact $((n, K, d))_q$ quantum
  subspace code `C : Submodule ℂ (Coding.QuditSpace A ι)` of complex dimension `K` satisfying
  exact Knill–Laflamme `d`-error detection (`Coding.IsQuantumErrorDetecting C d`, `1 ≤ d`).
* `Papers.arxiv_2606_22538.lloydSumInt`, `Papers.arxiv_2606_22538.lloydSum`: the $Q$-ary
  Lloyd sum $L_t^{(Q,n)}(s) = \sum_{i=0}^t P_i^{(Q)}(s; n)$.
* `Papers.arxiv_2606_22538.twoBallInterAsym`, `Papers.arxiv_2606_22538.twoBallInter`: the
  exact intersection size $c_t^{(Q)}(n, s)$ of two radius-$t$ Hamming balls in $H(n, Q)$ at
  center separation $s$, proved equal to `(TauCeti.hammingBall x t ∩ TauCeti.hammingBall y t).card`.
* `Papers.arxiv_2606_22538.twoCenterRatio`: the normalized two-center ratio
  $R_{Q; n, t}(s) = V_t^{(Q)}(n)\, c_t^{(Q)}(n, s) / L_t^{(Q, n)}(s)^2$.
* `Papers.arxiv_2606_22538.qutritFilter`: the quadratic filter
  $h_{n, t}(i) = (n - i)(9i + n + 7t - 1)$ used in the qutrit bridge.
* `Papers.arxiv_2606_22538.IsBridgeWindow`, `Papers.arxiv_2606_22538.saddleRHS`,
  `Papers.arxiv_2606_22538.bridgePoly`: the qutrit bridge window
  $\frac{72}{17}t < n < 1 + \frac{373}{84}t$, saddle equation \eqref{eq:saddle}, and
  bridge polynomial $G(x) = (1 + (1 + 7z)x)^{s-1}(1 + 8z^2 x)^{n-1-s}$.
* `Papers.arxiv_2606_22538.BinaryQuantumHammingConjecture`: explicit `Prop` hypothesis for the
  binary endpoint conjecture / preprint `arXiv:2606.15558` cited in Corollary 4 (`cor:arbitrary`).

## Main results

* `lloydSumInt_eq_krawtchouk` and `lloydSum_eq_krawtchouk`: the Lloyd polynomial identity
  $L_t^{(Q, n)}(s) = P_t^{(Q)}(s - 1; n - 1)$ for $1 \le s \le n$.
* `lloydSum_succ_n`, `hammingBallVolume_succ_n`, `twoBallInter_succ_n`: uniform length recursions
  shared by $V_t^{(Q)}(n)$, $L_t^{(Q,n)}(s)$, and $c_t^{(Q)}(n, s)$.
* `card_inter_hammingBall_eq_twoBallInter`: exact combinatorial identification of `twoBallInter`
  with the intersection cardinality of two Hamming balls at distance `s`.
-/

public section

namespace Papers.arxiv_2606_22538

open Finset Polynomial

/-! ### 1. Exact Quantum Subspace Codes -/

section QuantumCodeDefs

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]

/-- An exact $((n, K, d))_q$ quantum subspace code `C` in `Coding.QuditSpace A ι`
($n = \lvert\iota\rvert$, $q = \lvert A\rvert$) is a complex subspace of dimension `K` with
`1 ≤ d` satisfying exact Knill–Laflamme `d`-error detection (`Coding.IsQuantumErrorDetecting C d`,
meaning every linear operator supported on `< d` sites compresses to a scalar multiple of the
identity on `C`). Note that imposing `d`-error detection without requiring failure at `d + 1`
covers both exact-distance-`d` codes and codes of minimum distance at least `d`. -/
@[expose] def IsExactQuantumSubspaceCode
    (C : Submodule ℂ (Coding.QuditSpace A ι)) (K d : ℕ) : Prop :=
  Module.finrank ℂ C = K ∧ 1 ≤ d ∧ Coding.IsQuantumErrorDetecting C d

/-- Unfolding characterization of `IsExactQuantumSubspaceCode`. -/
theorem isExactQuantumSubspaceCode_iff
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ} :
    IsExactQuantumSubspaceCode C K d ↔
      Module.finrank ℂ C = K ∧ 1 ≤ d ∧ Coding.IsQuantumErrorDetecting C d :=
  Iff.rfl

/-- Lowering the distance parameter `1 ≤ d' ≤ d` preserves `IsExactQuantumSubspaceCode`. -/
theorem IsExactQuantumSubspaceCode.mono_dist
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d d' : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hd' : 1 ≤ d') (hle : d' ≤ d) :
    IsExactQuantumSubspaceCode C K d' :=
  ⟨hC.1, hd', hC.2.2.mono hle⟩

/-- The dimension of an exact quantum subspace code never exceeds `q ^ n`. -/
theorem IsExactQuantumSubspaceCode.le_pow
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) :
    K ≤ Fintype.card A ^ Fintype.card ι := by
  have hle : Module.finrank ℂ C ≤ Module.finrank ℂ (Coding.QuditSpace A ι) := Submodule.finrank_le C
  rw [hC.1, finrank_euclideanSpace, Fintype.card_fun] at hle
  exact hle

/-- Every `[[n, k, d]]_q` qudit code `Coding.IsQuditQuantumCode` is an exact quantum subspace code
with `K = q ^ k`. -/
theorem isExactQuantumSubspaceCode_of_isQuditQuantumCode
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {k d : ℕ}
    (hC : Coding.IsQuditQuantumCode C k d) :
    IsExactQuantumSubspaceCode C (Fintype.card A ^ k) d :=
  Coding.isQuditQuantumCode_iff.mp hC

/-- Reindexing an exact quantum subspace code along coordinate and alphabet equivalences preserves
its parameters `((n, K, d))_q`. -/
theorem IsExactQuantumSubspaceCode.map_reindex
    {ι₁ ι₂ A₁ A₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype A₁] [Fintype A₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq A₁] [DecidableEq A₂]
    {C : Submodule ℂ (Coding.QuditSpace A₁ ι₁)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (eι : ι₁ ≃ ι₂) (eA : A₁ ≃ A₂) :
    IsExactQuantumSubspaceCode
      (C.map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (eι.arrowCongr eA)).toLinearEquiv.toLinearMap) K d := by
  set e : Coding.QuditSpace A₁ ι₁ ≃ₗᵢ[ℂ] Coding.QuditSpace A₂ ι₂ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eι.arrowCongr eA)
  rcases hC with ⟨hdim, hd1, hdet⟩
  refine ⟨?_, hd1, ?_⟩
  · rw [LinearEquiv.finrank_map_eq e.toLinearEquiv C, hdim]
  · rw [Coding.isQuantumErrorDetecting_iff] at hdet ⊢
    intro S₂ hS₂ E₂ hE₂
    let S₁ : Finset ι₁ := S₂.map eι.symm.toEmbedding
    let E₁ : Coding.QuditSpace A₁ ι₁ →ₗ[ℂ] Coding.QuditSpace A₁ ι₁ :=
      (e.symm.toLinearEquiv.toLinearMap.comp E₂).comp e.toLinearEquiv.toLinearMap
    have hcard : S₁.card < d := by simpa [S₁] using hS₂
    have he_single : ∀ x : ι₁ → A₁,
        e (EuclideanSpace.single x (1 : ℂ)) =
          EuclideanSpace.single (eι.arrowCongr eA x) (1 : ℂ) := by
      intro x
      ext y
      change (Pi.single x (1 : ℂ) : (ι₁ → A₁) → ℂ) ((eι.arrowCongr eA).symm y) =
        (Pi.single (eι.arrowCongr eA x) (1 : ℂ) : (ι₂ → A₂) → ℂ) y
      by_cases hy : y = eι.arrowCongr eA x
      · subst hy
        rw [Equiv.symm_apply_apply]
        simp
      · have hne : (eι.arrowCongr eA).symm y ≠ x :=
          fun h ↦ hy ((Equiv.symm_apply_eq (eι.arrowCongr eA)).mp h)
        simp only [Pi.single_apply, hy, hne, ↓reduceIte]
    have hinner : ∀ x y : ι₁ → A₁,
        inner ℂ (EuclideanSpace.single y (1 : ℂ)) (E₁ (EuclideanSpace.single x (1 : ℂ))) =
          inner ℂ (EuclideanSpace.single (eι.arrowCongr eA y) (1 : ℂ))
            (E₂ (EuclideanSpace.single (eι.arrowCongr eA x) (1 : ℂ))) := by
      intro x y
      have h1 : E₁ (EuclideanSpace.single x (1 : ℂ)) =
          e.symm (E₂ (e (EuclideanSpace.single x (1 : ℂ)))) := rfl
      rw [h1, ← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply, he_single, he_single]
    have hE₁ : Coding.IsSupportedOnSites S₁ E₁ := by
      rw [Coding.isSupportedOnSites_iff] at hE₂ ⊢
      refine ⟨?_, ?_⟩
      · intro x y ⟨i₁, hi₁, hxy⟩
        rw [hinner]
        refine hE₂.1 _ _ ⟨eι i₁, ?_, ?_⟩
        · intro hm; exact hi₁ (by simpa [S₁] using hm)
        · simp [Equiv.arrowCongr_apply, eA.injective.ne hxy]
      · intro x x' y y' hin hout
        rw [hinner, hinner]
        refine hE₂.2 _ _ _ _ ?_ ?_
        · intro i₂ hi₂
          have hi₁ : eι.symm i₂ ∈ S₁ := Finset.mem_map.mpr ⟨i₂, hi₂, rfl⟩
          have h := hin (eι.symm i₂) hi₁
          simp [Equiv.arrowCongr_apply, h.1, h.2]
        · intro i₂ hi₂
          have hi₁ : eι.symm i₂ ∉ S₁ := fun hm ↦ hi₂ (by simpa [S₁] using hm)
          have h := hout (eι.symm i₂) hi₁
          simp [Equiv.arrowCongr_apply, h.1, h.2]
    obtain ⟨c, hc⟩ := hdet S₁ hcard E₁ hE₁
    refine ⟨c, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hmap : E₂ (e v) = e (E₁ v) := by
      change E₂ (e v) = e (e.symm (E₂ (e v)))
      rw [LinearIsometryEquiv.apply_symm_apply]
    change inner ℂ (e u) (E₂ (e v)) = c * inner ℂ (e u) (e v)
    rw [hmap, e.inner_map_map, e.inner_map_map]
    exact hc u hu v hv

end QuantumCodeDefs

/-! ### 2. Binary Quantum Hamming Bound Conjecture / Preprint Hypothesis (`arXiv:2606.15558`) -/

/-- Explicit statement of the binary (`q = 2`, `Q = 4`) quantum Hamming bound conjecture
(claimed in the unrefereed `arXiv`-only preprint Y.-X. Zhang and J.-L. Chen, *"Degeneracy Cannot
Violate the Quantum Hamming Bound,"* `arXiv:2606.15558 [quant-ph]` (2026)). Stated over canonical
`Fin 2` and `Fin n` carriers; `IsExactQuantumSubspaceCode.map_reindex` transfers it to arbitrary
`Fintype` carriers with `Fintype.card A = 2`. -/
@[expose] def BinaryQuantumHammingConjecture : Prop :=
  ∀ (n K d : ℕ) (C : Submodule ℂ (Coding.QuditSpace (Fin 2) (Fin n))),
    IsExactQuantumSubspaceCode C K d →
    1 < K →
    K * TauCeti.hammingBallVolume 4 n ((d - 1) / 2) ≤ 2 ^ n

/-- Characterization of `BinaryQuantumHammingConjecture`. -/
theorem binaryQuantumHammingConjecture_iff :
    BinaryQuantumHammingConjecture ↔
      ∀ (n K d : ℕ) (C : Submodule ℂ (Coding.QuditSpace (Fin 2) (Fin n))),
        IsExactQuantumSubspaceCode C K d →
        1 < K →
        K * TauCeti.hammingBallVolume 4 n ((d - 1) / 2) ≤ 2 ^ n :=
  Iff.rfl

/-! ### 3. Lloyd Sums and Their Krawtchouk Identities -/

section LloydSum

/-- The integer $Q$-ary Lloyd sum $L_t^{(Q, n)}(s) = \sum_{i=0}^t P_i^{(Q)}(s; n)$
(`eq:kraw-lloyd`). -/
@[expose] def lloydSumInt (Q n t s : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (t + 1), TauCeti.krawtchouk Q n i s

/-- The real $Q$-ary Lloyd sum $L_t^{(Q, n)}(s) = \sum_{i=0}^t P_i^{(Q)}(s; n)$
(`eq:kraw-lloyd`). -/
@[expose] def lloydSum (Q n t s : ℕ) : ℝ :=
  (lloydSumInt Q n t s : ℝ)

/-- Real-cast expansion of `lloydSum` as a sum of `Real.krawtchoukEval`. -/
theorem lloydSum_eq_sum_krawtchoukEval (Q n t s : ℕ) :
    lloydSum Q n t s =
      ∑ i ∈ Finset.range (t + 1), Real.krawtchoukEval (Q : ℝ) n i s := by
  simp only [lloydSum, lloydSumInt, Int.cast_sum, Real.krawtchoukEval_natCast]

/-- Expansion of `lloydSum` as the real sum of integer Krawtchouk evaluations. -/
theorem lloydSum_eq_sum_krawtchouk (Q n t s : ℕ) :
    lloydSum Q n t s = ∑ i ∈ Finset.range (t + 1), (TauCeti.krawtchouk Q n i s : ℝ) := by
  simp only [lloydSum, lloydSumInt, Int.cast_sum]

/-- At `t = 0`, the integer Lloyd sum equals `1`. -/
@[simp]
theorem lloydSumInt_zero_t (Q n s : ℕ) : lloydSumInt Q n 0 s = 1 := by
  simp [lloydSumInt]

/-- At `t = 0`, the real Lloyd sum equals `1`. -/
@[simp]
theorem lloydSum_zero_t (Q n s : ℕ) : lloydSum Q n 0 s = 1 := by
  simp [lloydSum]

/-- At `s = 0`, `TauCeti.krawtchouk Q n i 0 = n.choose i * (Q - 1) ^ i`
(as integers for `1 ≤ Q`). -/
theorem krawtchouk_zero_right {Q : ℕ} (hQ : 1 ≤ Q) (n i : ℕ) :
    TauCeti.krawtchouk Q n i 0 = (TauCeti.hammingSphereVolume Q n i : ℤ) := by
  rw [TauCeti.krawtchouk_def, Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      TauCeti.hammingSphereVolume_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hQ, mul_comm]
  · intro a _ ha
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha)]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0

/-- At `s = 0`, the integer Lloyd sum equals `TauCeti.hammingBallVolume Q n t` for `1 ≤ Q`. -/
theorem lloydSumInt_zero_right {Q : ℕ} (hQ : 1 ≤ Q) (n t : ℕ) :
    lloydSumInt Q n t 0 = (TauCeti.hammingBallVolume Q n t : ℤ) := by
  simp only [lloydSumInt, krawtchouk_zero_right hQ,
    TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume, Nat.cast_sum]

/-- At `s = 0`, the real Lloyd sum equals `TauCeti.hammingBallVolume Q n t` for `1 ≤ Q`. -/
@[simp]
theorem lloydSum_zero_right {Q : ℕ} (hQ : 1 ≤ Q) (n t : ℕ) :
    lloydSum Q n t 0 = (TauCeti.hammingBallVolume Q n t : ℝ) := by
  simp [lloydSum, lloydSumInt_zero_right hQ]

private lemma sum_coeff_one_sub_X_mul (p : Polynomial ℤ) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), ((1 - X) * p).coeff i = p.coeff t := by
  induction t with
  | zero =>
    simp [sub_mul]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, one_mul, coeff_sub, coeff_X_mul]
    ring

/-- **Lloyd polynomial identity**: for `1 ≤ s ≤ n`,
$L_t^{(Q, n)}(s) = P_t^{(Q)}(s - 1; n - 1)$. -/
theorem lloydSumInt_eq_krawtchouk {Q n t s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    lloydSumInt Q n t s = TauCeti.krawtchouk Q (n - 1) t (s - 1) := by
  have hsub : n - 1 - (s - 1) = n - s := by omega
  let p : Polynomial ℤ := (1 + (Q - 1 : Polynomial ℤ) * X) ^ (n - s) * (1 - X) ^ (s - 1)
  have hp : (1 - X) * p = (1 + (Q - 1 : Polynomial ℤ) * X) ^ (n - s) * (1 - X) ^ s := by
    dsimp only [p]
    have hs_eq : (1 - X : Polynomial ℤ) ^ s = (1 - X) * (1 - X) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega]
      rw [pow_succ']
    rw [hs_eq]
    ring
  calc lloydSumInt Q n t s
      = ∑ i ∈ Finset.range (t + 1), ((1 - X) * p).coeff i := by
        rw [lloydSumInt]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hp, TauCeti.coeff_krawtchouk_generating]
    _ = p.coeff t := sum_coeff_one_sub_X_mul p t
    _ = TauCeti.krawtchouk Q (n - 1) t (s - 1) := by
        dsimp only [p]
        rw [← hsub, TauCeti.coeff_krawtchouk_generating]

/-- Real form of the Lloyd polynomial identity $L_t^{(Q, n)}(s) = P_t^{(Q)}(s - 1; n - 1)$. -/
theorem lloydSum_eq_krawtchouk {Q n t s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    lloydSum Q n t s = (TauCeti.krawtchouk Q (n - 1) t (s - 1) : ℝ) := by
  rw [lloydSum, lloydSumInt_eq_krawtchouk hs1 hsn]

/-- Length recursion for integer Krawtchouk evaluations: for `w ≤ m`,
$P_{k+1}^{(Q)}(w; m+1) = P_{k+1}^{(Q)}(w; m) + (Q - 1) P_k^{(Q)}(w; m)$. -/
theorem krawtchouk_succ_length (Q m k w : ℕ) (hw : w ≤ m) :
    TauCeti.krawtchouk Q (m + 1) (k + 1) w =
      TauCeti.krawtchouk Q m (k + 1) w + ((Q : ℤ) - 1) * TauCeti.krawtchouk Q m k w := by
  rw [← TauCeti.coeff_krawtchouk_generating, ← TauCeti.coeff_krawtchouk_generating,
    ← TauCeti.coeff_krawtchouk_generating]
  have hsub : m + 1 - w = (m - w) + 1 := by omega
  rw [hsub, pow_succ, mul_right_comm, mul_add, mul_one, coeff_add]
  congr 1
  have hq : ((Q : Polynomial ℤ) - 1) = C ((Q : ℤ) - 1) := by simp
  rw [hq, show ((1 + C ((Q : ℤ) - 1) * X) ^ (m - w) * (1 - X) ^ w) * (C ((Q : ℤ) - 1) * X) =
    C ((Q : ℤ) - 1) * (X * ((1 + C ((Q : ℤ) - 1) * X) ^ (m - w) * (1 - X) ^ w)) by ring,
    coeff_C_mul, coeff_X_mul]

/-- Separation recursion for integer Krawtchouk evaluations: for `w + 1 ≤ m`,
$P_{k+1}^{(Q)}(w + 1; m) = P_{k+1}^{(Q)}(w; m - 1) - P_k^{(Q)}(w; m - 1)$. -/
theorem krawtchouk_succ_weight (Q m k w : ℕ) (hw : w + 1 ≤ m) :
    TauCeti.krawtchouk Q m (k + 1) (w + 1) =
      TauCeti.krawtchouk Q (m - 1) (k + 1) w - TauCeti.krawtchouk Q (m - 1) k w := by
  rw [← TauCeti.coeff_krawtchouk_generating, ← TauCeti.coeff_krawtchouk_generating,
    ← TauCeti.coeff_krawtchouk_generating]
  have hsub : m - (w + 1) = m - 1 - w := by omega
  rw [hsub, pow_succ, mul_sub, mul_one, mul_sub, coeff_sub]
  congr 1
  rw [← mul_assoc, mul_comm _ X, coeff_X_mul]

/-- Length recursion for `lloydSum` (`1 ≤ s ≤ n`):
$L_{t+1}^{(Q, n+1)}(s) = L_{t+1}^{(Q, n)}(s) + (Q - 1) L_t^{(Q, n)}(s)$. -/
theorem lloydSum_succ_n {Q n t s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    lloydSum Q (n + 1) (t + 1) s =
      lloydSum Q n (t + 1) s + ((Q : ℝ) - 1) * lloydSum Q n t s := by
  rw [lloydSum_eq_krawtchouk hs1 (by omega), lloydSum_eq_krawtchouk hs1 hsn,
    lloydSum_eq_krawtchouk hs1 hsn]
  have hn : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hn, krawtchouk_succ_length Q (n - 1) t (s - 1) (by omega)]
  push_cast
  ring

/-- Separation recursion for `lloydSum` (`1 ≤ s`, `s + 1 ≤ n`):
$L_{t+1}^{(Q, n)}(s + 1) = L_{t+1}^{(Q, n - 1)}(s) - L_t^{(Q, n - 1)}(s)$. -/
theorem lloydSum_succ_s {Q n t s : ℕ} (hs1 : 1 ≤ s) (hsn : s + 1 ≤ n) :
    lloydSum Q n (t + 1) (s + 1) =
      lloydSum Q (n - 1) (t + 1) s - lloydSum Q (n - 1) t s := by
  rw [lloydSum_eq_krawtchouk (by omega) hsn, lloydSum_eq_krawtchouk hs1 (by omega),
    lloydSum_eq_krawtchouk hs1 (by omega)]
  have hs_eq : s + 1 - 1 = (s - 1) + 1 := by omega
  have hn_eq : n - 1 - 1 = (n - 1) - 1 := rfl
  rw [hs_eq, krawtchouk_succ_weight Q (n - 1) t (s - 1) (by omega)]
  push_cast
  ring

/-- Closed form of `lloydSum` at separation `s = 1` (`1 ≤ n`, `1 ≤ Q`):
$L_t^{(Q, n)}(1) = \binom{n - 1}{t} (Q - 1)^t$. -/
theorem lloydSum_one {Q n t : ℕ} (hQ : 1 ≤ Q) (hn : 1 ≤ n) :
    lloydSum Q n t 1 = ((n - 1).choose t : ℝ) * ((Q : ℝ) - 1) ^ t := by
  rw [lloydSum_eq_krawtchouk le_rfl hn, Nat.sub_self, krawtchouk_zero_right hQ,
    TauCeti.hammingSphereVolume_def]
  push_cast [Nat.cast_sub hQ]
  rfl

/-- Closed form of `lloydSum` at separation `s = 2` (`2 ≤ n`, `1 ≤ t`, `1 ≤ Q`):
$L_t^{(Q, n)}(2) = \binom{n - 2}{t} (Q - 1)^t - \binom{n - 2}{t - 1} (Q - 1)^{t - 1}$. -/
theorem lloydSum_two {Q n t : ℕ} (hQ : 1 ≤ Q) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    lloydSum Q n t 2 =
      ((n - 2).choose t : ℝ) * ((Q : ℝ) - 1) ^ t -
        ((n - 2).choose (t - 1) : ℝ) * ((Q : ℝ) - 1) ^ (t - 1) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [lloydSum_succ_s le_rfl hn, lloydSum_one hQ (by omega), lloydSum_one hQ (by omega)]
  simp [show n - 1 - 1 = n - 2 by omega]

end LloydSum

/-! ### 4. Hamming Ball Volumes and Two-Center Ball Intersections -/

section TwoBallInter

/-- Length recursion for `TauCeti.hammingBallVolume`:
$V_{t+1}^{(Q)}(n+1) = V_{t+1}^{(Q)}(n) + (Q - 1) V_t^{(Q)}(n)$. -/
theorem hammingBallVolume_succ_n (Q n t : ℕ) :
    TauCeti.hammingBallVolume Q (n + 1) (t + 1) =
      TauCeti.hammingBallVolume Q n (t + 1) + (Q - 1) * TauCeti.hammingBallVolume Q n t := by
  induction t with
  | zero =>
    simp [TauCeti.hammingBallVolume_def, TauCeti.hammingSphereVolume_def]
    ring
  | succ t ih =>
    rw [TauCeti.hammingBallVolume_succ, ih, TauCeti.hammingBallVolume_succ Q n (t + 1),
      TauCeti.hammingBallVolume_succ Q n t]
    simp only [TauCeti.hammingSphereVolume_def, Nat.choose_succ_succ, add_mul, pow_succ']
    ring

/-- Asymmetric two-center Hamming ball intersection count
$c_{t_1, t_2}^{(Q)}(n, s) = \lvert B(x, t_1) \cap B(y, t_2)\rvert$ in $H(n, Q)$ for centers at
distance `s`. -/
@[expose] def twoBallInterAsym (Q n t₁ t₂ s : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (s + 1),
    ∑ b ∈ Finset.range (s - a + 1),
      if s ≤ t₁ + a ∧ s ≤ t₂ + b then
        s.choose a * (s - a).choose b * (Q - 2) ^ (s - a - b) *
          TauCeti.hammingBallVolume Q (n - s) (min (t₁ + a - s) (t₂ + b - s))
      else 0

/-- Symmetric two-center Hamming ball intersection count
$c_t^{(Q)}(n, s) = \lvert B(x, t) \cap B(y, t)\rvert$ in $H(n, Q)$ for centers at distance `s`. -/
@[expose] def twoBallInter (Q n t s : ℕ) : ℕ :=
  twoBallInterAsym Q n t t s

/-- Explicit double-sum expansion of `twoBallInterAsym`. -/
theorem twoBallInterAsym_eq_sum (Q n t₁ t₂ s : ℕ) :
    twoBallInterAsym Q n t₁ t₂ s =
      ∑ a ∈ Finset.range (s + 1),
        ∑ b ∈ Finset.range (s - a + 1),
          if s ≤ t₁ + a ∧ s ≤ t₂ + b then
            s.choose a * (s - a).choose b * (Q - 2) ^ (s - a - b) *
              TauCeti.hammingBallVolume Q (n - s) (min (t₁ + a - s) (t₂ + b - s))
          else 0 :=
  rfl

/-- Symmetric `twoBallInter` as the equal-radius case of `twoBallInterAsym`. -/
theorem twoBallInter_eq_asym (Q n t s : ℕ) :
    twoBallInter Q n t s = twoBallInterAsym Q n t t s :=
  rfl

/-- Symmetry of `twoBallInterAsym` in `(t₁, t₂)`. -/
theorem twoBallInterAsym_comm (Q n t₁ t₂ s : ℕ) :
    twoBallInterAsym Q n t₁ t₂ s = twoBallInterAsym Q n t₂ t₁ s := by
  unfold twoBallInterAsym
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, ?_, rfl⟩) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hchoose : s.choose p.1 * (s - p.1).choose p.2 = s.choose p.2 * (s - p.2).choose p.1 := by
      have hfac1 : s.choose p.1 * p.1.factorial * (s - p.1).factorial = s.factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      have hfac2 : (s - p.1).choose p.2 * p.2.factorial * (s - p.1 - p.2).factorial =
          (s - p.1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
      have hfac3 : s.choose p.2 * p.2.factorial * (s - p.2).factorial = s.factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      have hfac4 : (s - p.2).choose p.1 * p.1.factorial * (s - p.2 - p.1).factorial =
          (s - p.2).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
      have hsub : s - p.1 - p.2 = s - p.2 - p.1 := by omega
      have hpos : 0 < p.1.factorial * p.2.factorial * (s - p.1 - p.2).factorial := by
        exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      have heq1 : s.choose p.1 * (s - p.1).choose p.2 *
          (p.1.factorial * p.2.factorial * (s - p.1 - p.2).factorial) = s.factorial := by
        calc s.choose p.1 * (s - p.1).choose p.2 *
              (p.1.factorial * p.2.factorial * (s - p.1 - p.2).factorial)
            = s.choose p.1 * p.1.factorial *
              ((s - p.1).choose p.2 * p.2.factorial * (s - p.1 - p.2).factorial) := by ring
          _ = s.choose p.1 * p.1.factorial * (s - p.1).factorial := by rw [hfac2]
          _ = s.factorial := hfac1
      have heq2 : s.choose p.2 * (s - p.2).choose p.1 *
          (p.1.factorial * p.2.factorial * (s - p.1 - p.2).factorial) = s.factorial := by
        calc s.choose p.2 * (s - p.2).choose p.1 *
              (p.1.factorial * p.2.factorial * (s - p.1 - p.2).factorial)
            = s.choose p.2 * p.2.factorial *
              ((s - p.2).choose p.1 * p.1.factorial * (s - p.2 - p.1).factorial) := by
              rw [hsub]; ring
          _ = s.choose p.2 * p.2.factorial * (s - p.2).factorial := by rw [hfac4]
          _ = s.factorial := hfac3
      exact Nat.mul_right_cancel hpos (heq1.trans heq2.symm)
    have hsub : s - p.1 - p.2 = s - p.2 - p.1 := by omega
    by_cases hc : s ≤ t₁ + p.1 ∧ s ≤ t₂ + p.2
    · simp only [hc, and_self, ↓reduceIte, min_comm, hchoose, hsub]
    · have hc' : ¬ (s ≤ t₂ + p.2 ∧ s ≤ t₁ + p.1) := fun h ↦ hc ⟨h.2, h.1⟩
      simp only [hc, hc', ↓reduceIte]

/-- At `s = 0`, `twoBallInter Q n t 0 = TauCeti.hammingBallVolume Q n t`. -/
@[simp]
theorem twoBallInter_zero_right (Q n t : ℕ) :
    twoBallInter Q n t 0 = TauCeti.hammingBallVolume Q n t := by
  simp [twoBallInter, twoBallInterAsym]

/-- When `2 * t < s`, two radius-`t` Hamming balls at separation `s` are disjoint. -/
theorem twoBallInter_eq_zero_of_two_mul_lt {Q n t s : ℕ} (h : 2 * t < s) :
    twoBallInter Q n t s = 0 := by
  unfold twoBallInter twoBallInterAsym
  refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
  rw [Finset.mem_range] at ha hb
  exact ite_eq_right fun hcond ↦ by omega

/-- Length recursion for `twoBallInterAsym` (`s ≤ n`):
$c_{t_1+1, t_2+1}^{(Q)}(n+1, s) =
  c_{t_1+1, t_2+1}^{(Q)}(n, s) + (Q - 1) c_{t_1, t_2}^{(Q)}(n, s)$. -/
theorem twoBallInterAsym_succ_n {Q n t₁ t₂ s : ℕ} (hsn : s ≤ n) :
    twoBallInterAsym Q (n + 1) (t₁ + 1) (t₂ + 1) s =
      twoBallInterAsym Q n (t₁ + 1) (t₂ + 1) s + (Q - 1) * twoBallInterAsym Q n t₁ t₂ s := by
  unfold twoBallInterAsym
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hns : n + 1 - s = (n - s) + 1 := by omega
  by_cases h1 : s ≤ t₁ + 1 + a ∧ s ≤ t₂ + 1 + b
  · by_cases h0 : s ≤ t₁ + a ∧ s ≤ t₂ + b
    · simp only [h1, h0, hns, and_self, ↓reduceIte]
      have hmin : min (t₁ + 1 + a - s) (t₂ + 1 + b - s) =
          min (t₁ + a - s) (t₂ + b - s) + 1 := by omega
      rw [hmin, hammingBallVolume_succ_n]
      ring
    · simp only [h1, h0, and_self, ↓reduceIte, mul_zero, add_zero, hns]
      have hmin : min (t₁ + 1 + a - s) (t₂ + 1 + b - s) = 0 := by omega
      simp [hmin]
  · have h0 : ¬ (s ≤ t₁ + a ∧ s ≤ t₂ + b) := by omega
    simp [h1, h0]

/-- Length recursion for `twoBallInter` (`s ≤ n`):
$c_{t+1}^{(Q)}(n+1, s) = c_{t+1}^{(Q)}(n, s) + (Q - 1) c_t^{(Q)}(n, s)$. -/
theorem twoBallInter_succ_n {Q n t s : ℕ} (hsn : s ≤ n) :
    twoBallInter Q (n + 1) (t + 1) s =
      twoBallInter Q n (t + 1) s + (Q - 1) * twoBallInter Q n t s :=
  twoBallInterAsym_succ_n hsn

/-- Exact formula for `twoBallInter` at separation `s = 1` (`1 ≤ t`, `2 ≤ Q`):
$c_t^{(Q)}(n, 1) = Q \cdot V_{t - 1}^{(Q)}(n - 1)$. -/
theorem twoBallInter_one {Q n t : ℕ} (hQ : 2 ≤ Q) (ht : 1 ≤ t) :
    twoBallInter Q n t 1 = Q * TauCeti.hammingBallVolume Q (n - 1) (t - 1) := by
  unfold twoBallInter twoBallInterAsym
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    Nat.choose_zero_right, Nat.choose_self, one_mul, mul_one, pow_zero, pow_one, min_self,
    Nat.add_zero]
  have h1 : 1 ≤ t := ht
  have h2 : 1 ≤ t + 1 := by omega
  have hmin1 : min (t - 1) (t + 1 - 1) = t - 1 := by omega
  have hmin2 : min (t + 1 - 1) (t - 1) = t - 1 := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hmin1, hmin2]
  have hQeq : (Q - 2) + 1 + 1 = Q := by omega
  calc (Q - 2) * TauCeti.hammingBallVolume Q (n - 1) (t - 1) +
          TauCeti.hammingBallVolume Q (n - 1) (t - 1) +
          TauCeti.hammingBallVolume Q (n - 1) (t - 1)
      = ((Q - 2) + 1 + 1) * TauCeti.hammingBallVolume Q (n - 1) (t - 1) := by ring
    _ = Q * TauCeti.hammingBallVolume Q (n - 1) (t - 1) := by rw [hQeq]

/-- Exact formula for `twoBallInter` at separation `s = 2` (`2 ≤ t`, `2 ≤ Q`):
$c_t^{(Q)}(n, 2) = 2 V_{t-1}^{(Q)}(n - 2) + (Q^2 - 2) V_{t-2}^{(Q)}(n - 2)$. -/
theorem twoBallInter_two {Q n t : ℕ} (hQ : 2 ≤ Q) (ht : 2 ≤ t) :
    twoBallInter Q n t 2 =
      2 * TauCeti.hammingBallVolume Q (n - 2) (t - 1) +
        (Q ^ 2 - 2) * TauCeti.hammingBallVolume Q (n - 2) (t - 2) := by
  unfold twoBallInter twoBallInterAsym
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    show 2 - 1 = 1 by rfl, Nat.choose_zero_right, Nat.choose_self,
    show Nat.choose 2 1 = 2 by decide]
  have ha0 : 2 ≤ t + 0 := by omega
  have ha1 : 2 ≤ t + 1 := by omega
  have ha2 : 2 ≤ t + 2 := by omega
  simp only [ha0, ha1, ha2, and_self, ↓reduceIte,
    show min (t + 0 - 2) (t + 0 - 2) = t - 2 by omega,
    show min (t + 0 - 2) (t + 1 - 2) = t - 2 by omega,
    show min (t + 0 - 2) (t + 2 - 2) = t - 2 by omega,
    show min (t + 1 - 2) (t + 0 - 2) = t - 2 by omega,
    show min (t + 2 - 2) (t + 0 - 2) = t - 2 by omega,
    show min (t + 1 - 2) (t + 1 - 2) = t - 1 by omega]
  have hQ2 : (Q - 2) ^ 2 + 2 * (Q - 2) + 1 + 2 * (Q - 2) + 1 = Q ^ 2 - 2 := by
    zify [hQ, show 2 ≤ Q ^ 2 by nlinarith]
    ring
  calc 1 * 1 * (Q - 2) ^ 2 * TauCeti.hammingBallVolume Q (n - 2) (t - 2) +
          1 * 2 * (Q - 2) ^ 1 * TauCeti.hammingBallVolume Q (n - 2) (t - 2) +
          1 * 1 * (Q - 2) ^ 0 * TauCeti.hammingBallVolume Q (n - 2) (t - 2) +
          (2 * 1 * (Q - 2) ^ 1 * TauCeti.hammingBallVolume Q (n - 2) (t - 2) +
            2 * 1 * (Q - 2) ^ 0 * TauCeti.hammingBallVolume Q (n - 2) (t - 1)) +
          1 * 1 * (Q - 2) ^ 0 * TauCeti.hammingBallVolume Q (n - 2) (t - 2)
      = 2 * TauCeti.hammingBallVolume Q (n - 2) (t - 1) +
          ((Q - 2) ^ 2 + 2 * (Q - 2) + 1 + 2 * (Q - 2) + 1) *
            TauCeti.hammingBallVolume Q (n - 2) (t - 2) := by ring
    _ = 2 * TauCeti.hammingBallVolume Q (n - 2) (t - 1) +
          (Q ^ 2 - 2) * TauCeti.hammingBallVolume Q (n - 2) (t - 2) := by rw [hQ2]

/-- Exact formula for `twoBallInter` at `t = 1`, `s = 2`: $c_1^{(Q)}(n, 2) = 2$. -/
theorem twoBallInter_one_two (Q n : ℕ) : twoBallInter Q n 1 2 = 2 := by
  unfold twoBallInter twoBallInterAsym
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Finset.sum_range_succ]

/-- Exact formula for `twoBallInter` at `s = 2 * t`: $c_t^{(Q)}(n, 2t) = \binom{2t}{t}$. -/
theorem twoBallInter_two_mul (Q n t : ℕ) :
    twoBallInter Q n t (2 * t) = (2 * t).choose t := by
  unfold twoBallInter twoBallInterAsym
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single t]
    · have hsub : 2 * t - t = t := by omega
      simp [hsub, show 2 * t ≤ t + t by omega, show t + t - 2 * t = 0 by omega]
    · intro b hb hbt
      rw [Finset.mem_range] at hb
      exact ite_eq_right fun h ↦ by omega
    · intro ht
      exact absurd (Finset.mem_range.mpr (by omega)) ht
  · intro a ha hat
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range] at ha hb
    exact ite_eq_right fun h ↦ by omega
  · intro ht
    exact absurd (Finset.mem_range.mpr (by omega)) ht

/-- Exact formula for `twoBallInter` at `s = 2 * t - 1` (`1 ≤ t`, `2 ≤ Q`):
$c_t^{(Q)}(n, 2t - 1) = ((Q - 2) t + 2) \binom{2t - 1}{t}$. -/
theorem twoBallInter_two_mul_sub_one {Q n t : ℕ} (ht : 1 ≤ t) :
    twoBallInter Q n t (2 * t - 1) = ((Q - 2) * t + 2) * (2 * t - 1).choose t := by
  unfold twoBallInter twoBallInterAsym
  have hterms : ∀ a ∈ Finset.range (2 * t - 1 + 1), a ≠ t - 1 → a ≠ t →
      (∑ b ∈ Finset.range (2 * t - 1 - a + 1),
        if 2 * t - 1 ≤ t + a ∧ 2 * t - 1 ≤ t + b then
          (2 * t - 1).choose a * (2 * t - 1 - a).choose b * (Q - 2) ^ (2 * t - 1 - a - b) *
            TauCeti.hammingBallVolume Q (n - (2 * t - 1))
              (min (t + a - (2 * t - 1)) (t + b - (2 * t - 1)))
        else 0) = 0 := by
    intro a ha ha1 ha2
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range] at ha hb
    exact ite_eq_right fun h ↦ by omega
  have hsplit : ∑ a ∈ Finset.range (2 * t - 1 + 1),
      (∑ b ∈ Finset.range (2 * t - 1 - a + 1),
        if 2 * t - 1 ≤ t + a ∧ 2 * t - 1 ≤ t + b then
          (2 * t - 1).choose a * (2 * t - 1 - a).choose b * (Q - 2) ^ (2 * t - 1 - a - b) *
            TauCeti.hammingBallVolume Q (n - (2 * t - 1))
              (min (t + a - (2 * t - 1)) (t + b - (2 * t - 1)))
        else 0) =
      (∑ b ∈ Finset.range (2 * t - 1 - (t - 1) + 1),
        if 2 * t - 1 ≤ t + (t - 1) ∧ 2 * t - 1 ≤ t + b then
          (2 * t - 1).choose (t - 1) * (2 * t - 1 - (t - 1)).choose b *
            (Q - 2) ^ (2 * t - 1 - (t - 1) - b) *
            TauCeti.hammingBallVolume Q (n - (2 * t - 1))
              (min (t + (t - 1) - (2 * t - 1)) (t + b - (2 * t - 1)))
        else 0) +
      (∑ b ∈ Finset.range (2 * t - 1 - t + 1),
        if 2 * t - 1 ≤ t + t ∧ 2 * t - 1 ≤ t + b then
          (2 * t - 1).choose t * (2 * t - 1 - t).choose b * (Q - 2) ^ (2 * t - 1 - t - b) *
            TauCeti.hammingBallVolume Q (n - (2 * t - 1))
              (min (t + t - (2 * t - 1)) (t + b - (2 * t - 1)))
        else 0) := by
    rw [← Finset.sum_subset (s₁ := {t - 1, t})
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; omega)
      (fun a ha hnot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hterms a ha hnot.1 hnot.2)]
    rw [Finset.sum_pair (by omega : t - 1 ≠ t)]
  rw [hsplit]
  have hA : (∑ b ∈ Finset.range (2 * t - 1 - (t - 1) + 1),
      if 2 * t - 1 ≤ t + (t - 1) ∧ 2 * t - 1 ≤ t + b then
        (2 * t - 1).choose (t - 1) * (2 * t - 1 - (t - 1)).choose b *
          (Q - 2) ^ (2 * t - 1 - (t - 1) - b) *
          TauCeti.hammingBallVolume Q (n - (2 * t - 1))
            (min (t + (t - 1) - (2 * t - 1)) (t + b - (2 * t - 1)))
      else 0) =
      (2 * t - 1).choose (t - 1) * (t * (Q - 2) + 1) := by
    rw [← Finset.sum_subset (s₁ := {t - 1, t})
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; omega)
      (fun b hb hnot ↦ by
        rw [Finset.mem_range] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact ite_eq_right fun h ↦ by omega)]
    rw [Finset.sum_pair (by omega : t - 1 ≠ t)]
    have h1 : 2 * t - 1 - (t - 1) = t := by omega
    have h2 : t + (t - 1) - (2 * t - 1) = 0 := by omega
    have h3 : t - (t - 1) = 1 := by omega
    have hc1 : t.choose (t - 1) = t := by
      rw [← Nat.choose_symm (by omega : t - 1 ≤ t), h3, Nat.choose_one_right]
    simp only [h1, h2, zero_min, TauCeti.hammingBallVolume_zero_right, mul_one,
      show 2 * t - 1 ≤ t + (t - 1) by omega, show 2 * t - 1 ≤ t + t by omega, and_self,
      ↓reduceIte, h3, pow_one, Nat.sub_self, pow_zero, Nat.choose_self, hc1]
    ring
  have hB : (∑ b ∈ Finset.range (2 * t - 1 - t + 1),
      if 2 * t - 1 ≤ t + t ∧ 2 * t - 1 ≤ t + b then
        (2 * t - 1).choose t * (2 * t - 1 - t).choose b * (Q - 2) ^ (2 * t - 1 - t - b) *
          TauCeti.hammingBallVolume Q (n - (2 * t - 1))
            (min (t + t - (2 * t - 1)) (t + b - (2 * t - 1)))
      else 0) = (2 * t - 1).choose t := by
    rw [Finset.sum_eq_single (t - 1)]
    · have h1 : 2 * t - 1 - t = t - 1 := by omega
      have h2 : t + (t - 1) - (2 * t - 1) = 0 := by omega
      simp [h1, h2, show 2 * t - 1 ≤ t + t by omega, show 2 * t - 1 ≤ t + (t - 1) by omega]
    · intro b hb hne
      rw [Finset.mem_range] at hb
      exact ite_eq_right fun h ↦ by omega
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hsym : (2 * t - 1).choose (t - 1) = (2 * t - 1).choose t := by
    rw [← Nat.choose_symm (by omega : t ≤ 2 * t - 1), show 2 * t - 1 - t = t - 1 by omega]
  rw [hA, hB, hsym]
  ring

/-- Combinatorial characterization of `twoBallInterAsym` as the exact cardinality of
`TauCeti.hammingBall x t₁ ∩ TauCeti.hammingBall y t₂` for any words `x, y : ι → α` at Hamming
distance `s`. -/
theorem card_inter_hammingBall_eq_twoBallInterAsym {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α]
    (x y : ι → α) (t₁ t₂ : ℕ) :
    (TauCeti.hammingBall x t₁ ∩ TauCeti.hammingBall y t₂).card =
      twoBallInterAsym (Fintype.card α) (Fintype.card ι) t₁ t₂ (hammingDist x y) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ x i ≠ y i
  have hScard : S.card = hammingDist x y := rfl
  let Sc : Finset ι := Sᶜ
  have hSccard : Sc.card = Fintype.card ι - hammingDist x y := by
    rw [Finset.card_compl, hScard]
  -- Partition `B(x, t₁) ∩ B(y, t₂)` by `(A, B, C)` where
  -- `A = {i ∈ S | z i = x i}`, `B = {i ∈ S | z i = y i}`, `C = {i ∈ Sᶜ | z i ≠ x i}`
  let I : Finset (ι → α) := TauCeti.hammingBall x t₁ ∩ TauCeti.hammingBall y t₂
  let tag : (ι → α) → Finset ι × Finset ι × Finset ι := fun z ↦
    (S.filter fun i ↦ z i = x i, S.filter fun i ↦ z i = y i, Sc.filter fun i ↦ z i ≠ x i)
  have hdist_x : ∀ z : ι → α,
      hammingDist x z = (S.card - (S.filter fun i ↦ z i = x i).card) +
        (Sc.filter fun i ↦ z i ≠ x i).card := by
    intro z
    have hdisj : Disjoint (S.filter fun i ↦ z i ≠ x i) (Sc.filter fun i ↦ z i ≠ x i) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    have hunion : (Finset.univ.filter fun i ↦ x i ≠ z i) =
        (S.filter fun i ↦ z i ≠ x i) ∪ (Sc.filter fun i ↦ z i ≠ x i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Sc,
        Finset.mem_compl]
      by_cases hi : i ∈ S <;> simp [hi, ne_comm]
    have hSsplit : (S.filter fun i ↦ z i ≠ x i).card + (S.filter fun i ↦ z i = x i).card =
        S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun i ↦ z i = x i)
      simpa only [ne_eq, add_comm] using h
    rw [hammingDist, hunion, Finset.card_union_of_disjoint hdisj]
    omega
  have hdist_y : ∀ z : ι → α,
      hammingDist y z = (S.card - (S.filter fun i ↦ z i = y i).card) +
        (Sc.filter fun i ↦ z i ≠ x i).card := by
    intro z
    have hdisj : Disjoint (S.filter fun i ↦ z i ≠ y i) (Sc.filter fun i ↦ z i ≠ x i) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    have hunion : (Finset.univ.filter fun i ↦ y i ≠ z i) =
        (S.filter fun i ↦ z i ≠ y i) ∪ (Sc.filter fun i ↦ z i ≠ x i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Sc,
        Finset.mem_compl, S]
      by_cases hi : x i ≠ y i
      · simp [hi, ne_comm]
      · push Not at hi
        simp [hi, ne_comm]
    have hSsplit : (S.filter fun i ↦ z i ≠ y i).card + (S.filter fun i ↦ z i = y i).card =
        S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (fun i ↦ z i = y i)
      simpa only [ne_eq, add_comm] using h
    rw [hammingDist, hunion, Finset.card_union_of_disjoint hdisj]
    omega
  -- Sum over (a, b) of cards of fibers with |A| = a, |B| = b
  let idxSet := (Finset.range (S.card + 1)).sigma fun a ↦ Finset.range (S.card - a + 1)
  have hpart_ab : I.card = ∑ p ∈ idxSet,
      (I.filter fun z ↦ (S.filter fun i ↦ z i = x i).card = p.1 ∧
        (S.filter fun i ↦ z i = y i).card = p.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext z
      simp only [Finset.mem_biUnion, idxSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hz
        let A := S.filter fun i ↦ z i = x i
        let B := S.filter fun i ↦ z i = y i
        have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i hA hB ↦ by
          have hiS : x i ≠ y i := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
          exact hiS ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
        have hsum : A.card + B.card ≤ S.card := by
          rw [← Finset.card_union_of_disjoint hAB]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
        have hAle : A.card ≤ S.card := by omega
        refine ⟨⟨A.card, B.card⟩, ?_, hz, rfl, rfl⟩
        exact ⟨by dsimp; omega, by dsimp; omega⟩
      · rintro ⟨_, _, hz, _, _⟩
        exact hz
    · intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
      rw [Finset.mem_filter] at h1 h2
      exact Sigma.ext (h1.2.1.symm.trans h2.2.1) (heq_of_eq (h1.2.2.symm.trans h2.2.2))
  rw [hpart_ab, Finset.sum_sigma, twoBallInterAsym, hScard]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.mem_range] at ha hb
  dsimp only
  by_cases hcond : S.card ≤ t₁ + a ∧ S.card ≤ t₂ + b
  · rw [← hScard]
    simp only [hcond, and_self, ↓reduceIte]
    let cmax := min (t₁ + a - S.card) (t₂ + b - S.card)
    let T := (S.powersetCard a).biUnion fun A ↦
      ((S \ A).powersetCard b).biUnion fun B ↦
        ((Finset.range (cmax + 1)).biUnion fun c ↦ Sc.powersetCard c).map
          ⟨fun C ↦ (A, B, C), fun _ _ h ↦ by simpa using h⟩
    have hfiber : (I.filter fun z ↦ (S.filter fun i ↦ z i = x i).card = a ∧
        (S.filter fun i ↦ z i = y i).card = b) =
        T.biUnion fun t ↦ Fintype.piFinset fun i ↦
          if i ∈ t.1 then {x i}
          else if i ∈ t.2.1 then {y i}
          else if i ∈ S then (Finset.univ.erase (x i)).erase (y i)
          else if i ∈ t.2.2 then Finset.univ.erase (x i)
          else {x i} := by
      ext z
      simp only [Finset.mem_filter, I, Finset.mem_inter, TauCeti.mem_hammingBall,
        Finset.mem_biUnion, T, Finset.mem_map, Finset.mem_powersetCard, Finset.mem_range,
        Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨hx, hy⟩, ha_eq, hb_eq⟩
        let A := S.filter fun i ↦ z i = x i
        let B := S.filter fun i ↦ z i = y i
        let C := Sc.filter fun i ↦ z i ≠ x i
        have hAB : B ⊆ S \ A := fun i hi ↦ by
          rw [Finset.mem_sdiff]
          refine ⟨(Finset.mem_filter.mp hi).1, fun hA ↦ ?_⟩
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hi).2)
        have hC_le : C.card ≤ cmax := by
          have hx' := hdist_x z; have hy' := hdist_y z
          dsimp only [cmax, A, B, C] at *
          omega
        refine ⟨(A, B, C), ⟨A, ⟨Finset.filter_subset _ _, ha_eq⟩, B, ⟨hAB, hb_eq⟩, C,
          ⟨C.card, Nat.lt_succ_of_le hC_le, Finset.filter_subset _ _, rfl⟩, rfl⟩, fun i ↦ ?_⟩
        by_cases hA : i ∈ A
        · simp [hA, (Finset.mem_filter.mp hA).2]
        · by_cases hB : i ∈ B
          · simp [hA, hB, (Finset.mem_filter.mp hB).2]
          · by_cases hiS : i ∈ S
            · have hzx : z i ≠ x i := fun h ↦ hA (Finset.mem_filter.mpr ⟨hiS, h⟩)
              have hzy : z i ≠ y i := fun h ↦ hB (Finset.mem_filter.mpr ⟨hiS, h⟩)
              simp [hA, hB, hiS, hzx, hzy]
            · by_cases hC : i ∈ C
              · simp [hA, hB, hiS, hC, (Finset.mem_filter.mp hC).2]
              · have hzx : z i = x i := by
                  by_contra hne
                  exact hC (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hiS, hne⟩)
                simp [hA, hB, hiS, hC, hzx]
      · rintro ⟨⟨A₀, B₀, C₀⟩, ⟨A, ⟨hAS, hAc⟩, B, ⟨hBS, hBc⟩, C, ⟨c, hc, hCSc, hCc⟩, hEq⟩, hz⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        have hA_eq : (S.filter fun i ↦ z i = x i) = A := by
          ext i
          have hzi := hz i
          by_cases hA : i ∈ A
          · simp only [hA, ↓reduceIte, Finset.mem_singleton] at hzi
            simp [hA, hAS hA, hzi]
          · by_cases hB : i ∈ B
            · simp only [hA, hB, ↓reduceIte, Finset.mem_singleton] at hzi
              have hiS : i ∈ S := (Finset.mem_sdiff.mp (hBS hB)).1
              have hxy : x i ≠ y i := (Finset.mem_filter.mp hiS).2
              simp [hA, hzi, hxy.symm]
            · by_cases hiS : i ∈ S
              · simp only [hA, hB, hiS, ↓reduceIte, Finset.mem_erase] at hzi
                simp [hA, hzi.2.1]
              · simp [hA, hiS]
        have hB_eq : (S.filter fun i ↦ z i = y i) = B := by
          ext i
          have hzi := hz i
          by_cases hA : i ∈ A
          · simp only [hA, ↓reduceIte, Finset.mem_singleton] at hzi
            have hnotB : i ∉ B := fun hB ↦ (Finset.mem_sdiff.mp (hBS hB)).2 hA
            have hxy : x i ≠ y i := (Finset.mem_filter.mp (hAS hA)).2
            simp [hnotB, hzi, hxy]
          · by_cases hB : i ∈ B
            · simp only [hA, hB, ↓reduceIte, Finset.mem_singleton] at hzi
              simp [hB, (Finset.mem_sdiff.mp (hBS hB)).1, hzi]
            · by_cases hiS : i ∈ S
              · simp only [hA, hB, hiS, ↓reduceIte, Finset.mem_erase] at hzi
                simp [hB, hzi.1]
              · simp [hB, hiS]
        have hC_eq : (Sc.filter fun i ↦ z i ≠ x i) = C := by
          ext i
          have hzi := hz i
          by_cases hiS : i ∈ S
          · have hnotC : i ∉ C := fun hC ↦ (Finset.mem_compl.mp (hCSc hC)) hiS
            simp [Sc, hiS, hnotC]
          · have hnotA : i ∉ A := fun hA ↦ hiS (hAS hA)
            have hnotB : i ∉ B := fun hB ↦ hiS (Finset.mem_sdiff.mp (hBS hB)).1
            by_cases hC : i ∈ C
            · simp only [hnotA, hnotB, hiS, hC, ↓reduceIte, Finset.mem_erase] at hzi
              simp [hC, hCSc hC, hzi.1]
            · simp only [hnotA, hnotB, hiS, hC, ↓reduceIte, Finset.mem_singleton] at hzi
              simp [hC, hzi]
        refine ⟨⟨?_, ?_⟩, by rw [hA_eq, hAc], by rw [hB_eq, hBc]⟩
        · rw [hdist_x, hA_eq, hC_eq, hAc, hCc]; omega
        · rw [hdist_y, hB_eq, hC_eq, hBc, hCc]; omega
    rw [hfiber, Finset.card_biUnion]
    · have hbox : ∀ t ∈ T,
          (Fintype.piFinset fun i ↦
            if i ∈ t.1 then {x i}
            else if i ∈ t.2.1 then {y i}
            else if i ∈ S then (Finset.univ.erase (x i)).erase (y i)
            else if i ∈ t.2.2 then Finset.univ.erase (x i)
            else {x i}).card =
          (Fintype.card α - 2) ^ (S.card - a - b) * (Fintype.card α - 1) ^ t.2.2.card := by
        rintro ⟨A₀, B₀, C₀⟩ ht
        simp only [T, Finset.mem_biUnion, Finset.mem_map, Finset.mem_powersetCard,
          Finset.mem_range] at ht
        rcases ht with ⟨A, ⟨hAS, hAc⟩, B, ⟨hBS, hBc⟩, C, ⟨c, hc, hCSc, hCc⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
        rw [Fintype.card_piFinset]
        have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun i hA hB ↦
          (Finset.mem_sdiff.mp (hBS hB)).2 hA
        have hpoint : ∀ i : ι,
            (if i ∈ A then ({x i} : Finset α)
             else if i ∈ B then {y i}
             else if i ∈ S then (Finset.univ.erase (x i)).erase (y i)
             else if i ∈ C then Finset.univ.erase (x i)
             else {x i}).card =
            if i ∈ S \ (A ∪ B) then Fintype.card α - 2
            else if i ∈ C then Fintype.card α - 1
            else 1 := by
          intro i
          by_cases hA : i ∈ A
          · have hnotC : i ∉ C := fun hC ↦ (Finset.mem_compl.mp (hCSc hC)) (hAS hA)
            simp [hA, hnotC]
          · by_cases hB : i ∈ B
            · have hiS : i ∈ S := (Finset.mem_sdiff.mp (hBS hB)).1
              have hnotC : i ∉ C := fun hC ↦ (Finset.mem_compl.mp (hCSc hC)) hiS
              simp [hA, hB, hnotC]
            · by_cases hiS : i ∈ S
              · have hxy : y i ≠ x i := (Finset.mem_filter.mp hiS).2.symm
                have hmem : y i ∈ Finset.univ.erase (x i) :=
                  Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩
                simp [hA, hB, hiS, Finset.card_erase_of_mem hmem,
                  Finset.card_erase_of_mem (Finset.mem_univ (x i))]
                omega
              · by_cases hC : i ∈ C
                · simp [hA, hB, hiS, hC, Finset.card_erase_of_mem (Finset.mem_univ (x i))]
                · simp [hA, hB, hiS, hC]
        simp_rw [hpoint]
        have hdisj_SC : Disjoint (S \ (A ∪ B)) C := Finset.disjoint_left.mpr fun i h1 h2 ↦
          (Finset.mem_compl.mp (hCSc h2)) (Finset.mem_sdiff.mp h1).1
        have hprod1 : (∏ i : ι, if i ∈ S \ (A ∪ B) then Fintype.card α - 2
            else if i ∈ C then Fintype.card α - 1 else 1) =
            (∏ i ∈ S \ (A ∪ B), (Fintype.card α - 2)) *
            (∏ i ∈ C, (Fintype.card α - 1)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S \ (A ∪ B))]
          congr 1
          · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
          · rw [← Finset.prod_filter_mul_prod_filter_not
              (Finset.univ.filter fun i ↦ i ∉ S \ (A ∪ B)) (· ∈ C)]
            have h1 : ((Finset.univ.filter fun i ↦ i ∉ S \ (A ∪ B)).filter (· ∈ C)) = C := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
              exact fun hC hmem ↦ Finset.disjoint_left.mp hdisj_SC hmem hC
            rw [h1]
            have h2 : (∏ i ∈ (Finset.univ.filter fun i ↦ i ∉ S \ (A ∪ B)).filter (· ∉ C),
                if i ∈ S \ (A ∪ B) then Fintype.card α - 2
                else if i ∈ C then Fintype.card α - 1 else 1) = 1 :=
              Finset.prod_eq_one fun i hi ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                simp [hi.1, hi.2]
            rw [h2, mul_one]
            exact Finset.prod_congr rfl fun i hi ↦ by
              have hnot : i ∉ S \ (A ∪ B) := fun h ↦ Finset.disjoint_left.mp hdisj_SC h hi
              simp [hnot, hi]
        rw [hprod1, Finset.prod_const, Finset.prod_const]
        have hAB_sub : A ∪ B ⊆ S := Finset.union_subset hAS fun i hi ↦
          (Finset.mem_sdiff.mp (hBS hi)).1
        have hcard_diff : (S \ (A ∪ B)).card = S.card - a - b := by
          rw [Finset.card_sdiff_of_subset hAB_sub, Finset.card_union_of_disjoint hdisjAB, hAc, hBc]
          omega
        rw [hcard_diff]
      rw [Finset.sum_congr rfl hbox]
      -- Now evaluate `∑ t ∈ T, (|α| - 2) ^ (S.card - a - b) * (|α| - 1) ^ t.2.2.card`
      dsimp only [T]
      rw [Finset.sum_biUnion]
      · have hinner_A : ∀ A ∈ S.powersetCard a,
            (∑ t ∈ ((S \ A).powersetCard b).biUnion (fun B ↦
                ((Finset.range (cmax + 1)).biUnion fun c ↦ Sc.powersetCard c).map
                  ⟨fun C ↦ (A, B, C), fun _ _ h ↦ by simpa using h⟩),
              (Fintype.card α - 2) ^ (S.card - a - b) * (Fintype.card α - 1) ^ t.2.2.card) =
            (S.card - a).choose b * (Fintype.card α - 2) ^ (S.card - a - b) *
              TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι - S.card) cmax := by
          intro A hA
          rw [Finset.sum_biUnion]
          · have hinner_B : ∀ B ∈ (S \ A).powersetCard b,
                (∑ t ∈ (((Finset.range (cmax + 1)).biUnion fun c ↦ Sc.powersetCard c).map
                    ⟨fun C ↦ (A, B, C), fun _ _ h ↦ by simpa using h⟩),
                  (Fintype.card α - 2) ^ (S.card - a - b) * (Fintype.card α - 1) ^ t.2.2.card) =
                (Fintype.card α - 2) ^ (S.card - a - b) *
                  TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι - S.card) cmax := by
              intro B _
              rw [Finset.sum_map, ← Finset.mul_sum]
              congr 1
              rw [Finset.sum_biUnion]
              · rw [TauCeti.hammingBallVolume_def]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                have hconst : ∀ C ∈ Sc.powersetCard c,
                    (Fintype.card α - 1) ^
                      ((⟨fun C ↦ (A, B, C), fun _ _ h ↦ by simpa using h⟩ :
                        Finset ι ↪ Finset ι × Finset ι × Finset ι) C).2.2.card =
                    (Fintype.card α - 1) ^ c := fun C hC ↦
                  congrArg ((Fintype.card α - 1) ^ ·) (Finset.mem_powersetCard.mp hC).2
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
                  hSccard, hScard, smul_eq_mul]
              · intro c₁ _ c₂ _ hne
                exact Finset.disjoint_left.mpr fun C h1 h2 ↦ hne
                  ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
            rw [Finset.sum_congr rfl hinner_B, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1,
              (Finset.mem_powersetCard.mp hA).2, smul_eq_mul, mul_assoc]
          · intro B₁ _ B₂ _ hne
            exact Finset.disjoint_left.mpr fun t h1 h2 ↦ by
              rw [Finset.mem_map] at h1 h2
              rcases h1 with ⟨_, _, rfl⟩
              rcases h2 with ⟨_, _, hEq⟩
              exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
        rw [Finset.sum_congr rfl hinner_A, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
          mul_assoc, mul_assoc]
        ring
      · intro A₁ _ A₂ _ hne
        exact Finset.disjoint_left.mpr fun t h1 h2 ↦ by
          simp only [Finset.mem_biUnion, Finset.mem_map] at h1 h2
          rcases h1 with ⟨_, _, _, _, rfl⟩
          rcases h2 with ⟨_, _, _, _, hEq⟩
          exact hne (Prod.mk.inj hEq).1.symm
    · intro t₁ ht₁ t₂ ht₂ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₁) with ⟨A₁, hA₁m, ht₁⟩
      rcases Finset.mem_biUnion.mp ht₁ with ⟨B₁, hB₁m, ht₁⟩
      rcases Finset.mem_map.mp ht₁ with ⟨C₁, hC₁m, hEq₁⟩
      change (A₁, B₁, C₁) = t₁ at hEq₁; subst hEq₁
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₂) with ⟨A₂, hA₂m, ht₂⟩
      rcases Finset.mem_biUnion.mp ht₂ with ⟨B₂, hB₂m, ht₂⟩
      rcases Finset.mem_map.mp ht₂ with ⟨C₂, hC₂m, hEq₂⟩
      change (A₂, B₂, C₂) = t₂ at hEq₂; subst hEq₂
      have hAS₁ : A₁ ⊆ S := (Finset.mem_powersetCard.mp hA₁m).1
      have hBS₁ : B₁ ⊆ S \ A₁ := (Finset.mem_powersetCard.mp hB₁m).1
      have hCSc₁ : C₁ ⊆ Sc := by
        rcases Finset.mem_biUnion.mp hC₁m with ⟨_, _, h⟩
        exact (Finset.mem_powersetCard.mp h).1
      have hAS₂ : A₂ ⊆ S := (Finset.mem_powersetCard.mp hA₂m).1
      have hBS₂ : B₂ ⊆ S \ A₂ := (Finset.mem_powersetCard.mp hB₂m).1
      have hCSc₂ : C₂ ⊆ Sc := by
        rcases Finset.mem_biUnion.mp hC₂m with ⟨_, _, h⟩
        exact (Finset.mem_powersetCard.mp h).1
      rw [Fintype.mem_piFinset] at hz₁ hz₂
      have hAeq : A₁ = A₂ := by
        ext i
        have h1 := hz₁ i; have h2 := hz₂ i
        by_cases hA₁ : i ∈ A₁ <;> by_cases hA₂ : i ∈ A₂
        · simp [hA₁, hA₂]
        · simp only [hA₁, ↓reduceIte, Finset.mem_singleton] at h1
          have hiS : i ∈ S := hAS₁ hA₁
          have hxy : x i ≠ y i := (Finset.mem_filter.mp hiS).2
          by_cases hB₂ : i ∈ B₂
          · simp only [hA₂, hB₂, ↓reduceIte, Finset.mem_singleton] at h2
            exact absurd (h1.symm.trans h2) hxy
          · simp only [hA₂, hB₂, hiS, ↓reduceIte, Finset.mem_erase] at h2
            exact absurd h1 h2.2.1
        · simp only [hA₂, ↓reduceIte, Finset.mem_singleton] at h2
          have hiS : i ∈ S := hAS₂ hA₂
          have hxy : x i ≠ y i := (Finset.mem_filter.mp hiS).2
          by_cases hB₁ : i ∈ B₁
          · simp only [hA₁, hB₁, ↓reduceIte, Finset.mem_singleton] at h1
            exact absurd (h2.symm.trans h1) hxy
          · simp only [hA₁, hB₁, hiS, ↓reduceIte, Finset.mem_erase] at h1
            exact absurd h2 h1.2.1
        · simp [hA₁, hA₂]
      subst hAeq
      have hBeq : B₁ = B₂ := by
        ext i
        have h1 := hz₁ i; have h2 := hz₂ i
        by_cases hB₁ : i ∈ B₁ <;> by_cases hB₂ : i ∈ B₂
        · simp [hB₁, hB₂]
        · have hiS : i ∈ S := (Finset.mem_sdiff.mp (hBS₁ hB₁)).1
          have hnotA : i ∉ A₁ := (Finset.mem_sdiff.mp (hBS₁ hB₁)).2
          simp only [hnotA, hB₁, ↓reduceIte, Finset.mem_singleton] at h1
          simp only [hnotA, hB₂, hiS, ↓reduceIte, Finset.mem_erase] at h2
          exact absurd h1 h2.1
        · have hiS : i ∈ S := (Finset.mem_sdiff.mp (hBS₂ hB₂)).1
          have hnotA : i ∉ A₁ := (Finset.mem_sdiff.mp (hBS₂ hB₂)).2
          simp only [hnotA, hB₂, ↓reduceIte, Finset.mem_singleton] at h2
          simp only [hnotA, hB₁, hiS, ↓reduceIte, Finset.mem_erase] at h1
          exact absurd h2 h1.1
        · simp [hB₁, hB₂]
      subst hBeq
      have hCeq : C₁ = C₂ := by
        ext i
        have h1 := hz₁ i; have h2 := hz₂ i
        by_cases hC₁ : i ∈ C₁ <;> by_cases hC₂ : i ∈ C₂
        · simp [hC₁, hC₂]
        · have hiSc : i ∉ S := Finset.mem_compl.mp (hCSc₁ hC₁)
          have hnotA : i ∉ A₁ := fun h ↦ hiSc (hAS₁ h)
          have hnotB : i ∉ B₁ := fun h ↦ hiSc (Finset.mem_sdiff.mp (hBS₁ h)).1
          simp only [hnotA, hnotB, hiSc, hC₁, ↓reduceIte, Finset.mem_erase] at h1
          simp only [hnotA, hnotB, hiSc, hC₂, ↓reduceIte, Finset.mem_singleton] at h2
          exact absurd h2 h1.1
        · have hiSc : i ∉ S := Finset.mem_compl.mp (hCSc₂ hC₂)
          have hnotA : i ∉ A₁ := fun h ↦ hiSc (hAS₁ h)
          have hnotB : i ∉ B₁ := fun h ↦ hiSc (Finset.mem_sdiff.mp (hBS₁ h)).1
          simp only [hnotA, hnotB, hiSc, hC₂, ↓reduceIte, Finset.mem_erase] at h2
          simp only [hnotA, hnotB, hiSc, hC₁, ↓reduceIte, Finset.mem_singleton] at h1
          exact absurd h1 h2.1
        · simp [hC₁, hC₂]
      subst hCeq
      rfl
  · rw [← hScard]
    simp only [hcond, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Finset.mem_filter, I, Finset.mem_inter, TauCeti.mem_hammingBall] at hz
    have hx' := hdist_x z; have hy' := hdist_y z
    omega

/-- Combinatorial characterization of `twoBallInter`: for any `x, y : ι → α`,
`(hammingBall x t ∩ hammingBall y t).card = twoBallInter |α| |ι| t (hammingDist x y)`. -/
theorem card_inter_hammingBall_eq_twoBallInter {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α]
    (x y : ι → α) (t : ℕ) :
    (TauCeti.hammingBall x t ∩ TauCeti.hammingBall y t).card =
      twoBallInter (Fintype.card α) (Fintype.card ι) t (hammingDist x y) :=
  card_inter_hammingBall_eq_twoBallInterAsym x y t t

end TwoBallInter

/-! ### 5. Normalized Two-Center Ratio, Qutrit Filter, and Bridge Definitions -/

/-- The normalized two-center ratio
$R_{Q; n, t}(s) = V_t^{(Q)}(n)\, c_t^{(Q)}(n, s) / L_t^{(Q, n)}(s)^2$ (`eq:Rdef`). -/
@[expose] noncomputable def twoCenterRatio (Q n t s : ℕ) : ℝ :=
  (TauCeti.hammingBallVolume Q n t : ℝ) * (twoBallInter Q n t s : ℝ) / (lloydSum Q n t s) ^ 2

/-- Explicit quotient formula for `twoCenterRatio`. -/
theorem twoCenterRatio_eq (Q n t s : ℕ) :
    twoCenterRatio Q n t s =
      (TauCeti.hammingBallVolume Q n t : ℝ) * (twoBallInter Q n t s : ℝ) /
        (lloydSum Q n t s) ^ 2 :=
  rfl

/-- The quadratic filter $h_{n, t}(i) = (n - i)(9i + n + 7t - 1)$ (`eq:filter`) used in the
qutrit bridge window. -/
@[expose] def qutritFilter (n t i : ℕ) : ℝ :=
  ((n : ℝ) - (i : ℝ)) * (9 * (i : ℝ) + (n : ℝ) + 7 * (t : ℝ) - 1)

/-- Explicit factored formula for `qutritFilter`. -/
theorem qutritFilter_eq (n t i : ℕ) :
    qutritFilter n t i =
      ((n : ℝ) - (i : ℝ)) * (9 * (i : ℝ) + (n : ℝ) + 7 * (t : ℝ) - 1) :=
  rfl

/-- Nonnegativity of `qutritFilter n t i` for `1 ≤ t`, `1 ≤ n`, and `i ≤ n`. -/
theorem qutritFilter_nonneg {n t i : ℕ} (ht : 1 ≤ t) (hin : i ≤ n) :
    0 ≤ qutritFilter n t i := by
  unfold qutritFilter
  have h1 : (0 : ℝ) ≤ (n : ℝ) - (i : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hin)
  have h2 : (0 : ℝ) ≤ 9 * (i : ℝ) + (n : ℝ) + 7 * (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) n]
  exact mul_nonneg h1 h2

/-- The qutrit bridge window (`eq:bridge-window`):
$t \ge 1$, $\frac{72}{17} t < n < 1 + \frac{373}{84} t$ (equivalently
`72 * t < 17 * n` and `84 * (n - 1) < 373 * t`). -/
@[expose] def IsBridgeWindow (t n : ℕ) : Prop :=
  1 ≤ t ∧ 72 * t < 17 * n ∧ 84 * (n - 1) < 373 * t

/-- Unfolding characterization of `IsBridgeWindow`. -/
theorem isBridgeWindow_iff {t n : ℕ} :
    IsBridgeWindow t n ↔ 1 ≤ t ∧ 72 * t < 17 * n ∧ 84 * (n - 1) < 373 * t :=
  Iff.rfl

/-- Right-hand side of the qutrit bridge saddle equation (`eq:saddle`):
$s \frac{1 + 7z}{2 + 7z} + (n - 1 - s) \frac{8z^2}{1 + 8z^2}$. -/
@[expose] noncomputable def saddleRHS (n s : ℕ) (z : ℝ) : ℝ :=
  (s : ℝ) * ((1 + 7 * z) / (2 + 7 * z)) +
    ((n - 1 - s : ℕ) : ℝ) * ((8 * z ^ 2) / (1 + 8 * z ^ 2))

/-- Explicit rational formula for `saddleRHS`. -/
theorem saddleRHS_eq (n s : ℕ) (z : ℝ) :
    saddleRHS n s z =
      (s : ℝ) * ((1 + 7 * z) / (2 + 7 * z)) +
        ((n - 1 - s : ℕ) : ℝ) * ((8 * z ^ 2) / (1 + 8 * z ^ 2)) :=
  rfl

/-- The bridge generating polynomial
$G(x) = (1 + (1 + 7z) x)^{s - 1} (1 + 8z^2 x)^{n - 1 - s}$ (`eq:bridge-target`). -/
@[expose] noncomputable def bridgePoly (n s : ℕ) (z : ℝ) : Polynomial ℝ :=
  (1 + Polynomial.C (1 + 7 * z) * Polynomial.X) ^ (s - 1) *
    (1 + Polynomial.C (8 * z ^ 2) * Polynomial.X) ^ (n - 1 - s)

/-- Explicit product formula for `bridgePoly`. -/
theorem bridgePoly_eq (n s : ℕ) (z : ℝ) :
    bridgePoly n s z =
      (1 + Polynomial.C (1 + 7 * z) * Polynomial.X) ^ (s - 1) *
        (1 + Polynomial.C (8 * z ^ 2) * Polynomial.X) ^ (n - 1 - s) :=
  rfl

end Papers.arxiv_2606_22538
