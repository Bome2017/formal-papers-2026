module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17664.GainAndAdaptiveDepth

import Mathlib.Algebra.Order.Chebyshev

/-!
# General-Depth Convergence Theory for Constrained `AAg` on Steady Navier–Stokes

General-depth Picard-difference identities, nonlinear remainder double-sum expansions, dual-norm
remainder bounds, and convergence estimates for unit-sum constrained `AAg(m)` on the steady
Navier–Stokes Oseen–Picard iteration, plus finite-dimensional trajectory existence and extension,
proved under standard Lean axioms.

## Main declarations

- **Picard differences & telescoping**: `aagPicardDiff`, `aagPicardDiff_def`, `aagPicardDiff_apply`,
  `aagConsStep_sub_picard_eq_sum_indicator`, `aagConsStep_sub_picard_eq_add_sub`,
  `one_sub_andersonWeightToDiff_last`, `aagConsStep_sub_picard_zero`, `aagConsStep_sub_picard_fwd`.
- **Remainder & double-sum expansions**: `aagNonlinearRemainder`, `aagNonlinearRemainder_def`,
  `aagNonlinearRemainder_apply`, `nsNonlinearResidual_aagConsStep_eq_add_remainder`,
  `aagNonlinearRemainder_eq_double_sum`, `nsNonlinearResidual_aagConsStep_eq_double_sum`.
- **Dual-norm bounds & convergence**: `dualFormNorm_aagNonlinearRemainder_le_sq_sum_picardDiff`,
  `dualFormNorm_aagNonlinearRemainder_le_sum_picardDiff`, `sum_formNorm_aagPicardDiff_sq_le`,
  `dualFormNorm_aagNonlinearRemainder_le_sum_residual_sq`,
  `dualFormNorm_nsNonlinearResidual_aagConsStep_le_min_effectiveDepth`,
  `dualFormNorm_nsNonlinearResidual_aagConsStep_le_min`,
  `dualFormNorm_nsNonlinearResidual_aagConsStep_le_min_of_le`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_effectiveDepth`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_of_le`,
  `exists_isAAgConsDualTrajectory_ext`, `exists_isAAgConsDualTrajectory_oseenPicardMap`,
  `IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_oseenPicardMap`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`, Section 3.2 & Appendix):
  Lemma 3.2, Eqs. `\eqref{Rexpansion0}`, `\eqref{Rexpansion}`, `\eqref{III1}`,
  `\eqref{gen1}`, Theorem 3.3, and Remark 3.2.

## Formalization Notes

In Lemma 3.2 and its Appendix proof in `arXiv:2605.17664`, the expansion of
`u_{k+1} - \tilde{u}_j` for `j < k - 1` omits the `-` sign before `(1 - \alpha_{k+1} - \dots -
\alpha_j)\tilde{e}_j`. The repaired identity is proved in `aagConsStep_sub_picard_eq_add_sub` and
`aagConsStep_sub_picard_fwd` (see `GeneralDepthCounterexample` for a trajectory counterexample to
the `+` sign). Eq. `\eqref{III1}` and Theorem 3.3 are unaffected, with the uniform weight bound
`∀ j, |α j| ≤ αBar` made explicit.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open TauCeti.PDE

section PicardDifferenceIdentities

/-- Consecutive Picard-iterate difference `q(u_{k-s}) - q(u_{k-(s+1)})` over `Fin (min k m)`. -/
def aagPicardDiff {E : Type*} [AddCommGroup E] (q : E → E) (u : ℕ → E) (m k : ℕ)
    (s : Fin (min k m)) : E :=
  q (u (k - s.1)) - q (u (k - (s.1 + 1)))

/-- Explicit formula unfolding `aagPicardDiff`. -/
theorem aagPicardDiff_def {E : Type*} [AddCommGroup E] (q : E → E) (u : ℕ → E) (m k : ℕ) :
    aagPicardDiff q u m k = fun s : Fin (min k m) ↦ q (u (k - s.1)) - q (u (k - (s.1 + 1))) := by
  rfl

/-- Pointwise evaluation formula for `aagPicardDiff`. -/
@[simp, grind =]
theorem aagPicardDiff_apply {E : Type*} [AddCommGroup E] (q : E → E) (u : ℕ → E) (m k : ℕ)
    (s : Fin (min k m)) :
    aagPicardDiff q u m k s = q (u (k - s.1)) - q (u (k - (s.1 + 1))) := by rfl

private theorem sum_ite_le_sub_succ {E : Type*} [AddCommGroup E] {n : ℕ}
    (v : Fin (n + 1) → E) (a : Fin (n + 1)) :
    (∑ s : Fin n, if a.1 ≤ s.1 then v s.castSucc - v s.succ else 0) = v a - v (Fin.last n) := by
  induction a using Fin.reverseInduction with
  | last => simp [show ∀ s : Fin n, ¬ n ≤ s.1 from fun s ↦ Nat.not_le.mpr s.2]
  | cast j ih =>
    have hsplit (s : Fin n) : (if j.castSucc.1 ≤ s.1 then v s.castSucc - v s.succ else 0) =
        (if s = j then v j.castSucc - v j.succ else 0) +
          if j.succ.1 ≤ s.1 then v s.castSucc - v s.succ else 0 := by
      rcases lt_trichotomy s.1 j.1 with h | h | h
      · simp [Nat.not_le.mpr h, show s ≠ j from fun e ↦ h.ne (congrArg Fin.val e),
          show ¬ j.1 + 1 ≤ s.1 by omega]
      · obtain rfl : s = j := Fin.ext h; simp
      · simp [h.le, show s ≠ j from fun e ↦ h.ne' (congrArg Fin.val e), Nat.succ_le_of_lt h]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ih]; abel

private theorem sub_eq_sum_ite_sub_ite {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin (n + 1) → E) (r i : Fin (n + 1)) :
    v r - v i = ∑ s : Fin n,
      ((if r.1 ≤ s.1 then (1 : ℝ) else 0) - if i.1 ≤ s.1 then 1 else 0) •
        (v s.castSucc - v s.succ) := by
  rw [show v r - v i = (v r - v (Fin.last n)) - (v i - v (Fin.last n)) by abel,
    ← sum_ite_le_sub_succ v r, ← sum_ite_le_sub_succ v i, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by
    by_cases hrs : r.1 ≤ s.1 <;> by_cases his : i.1 ≤ s.1 <;> simp [hrs, his]

/-- Repaired indicator telescoping identity for constrained `AAg`: for any affine weight vector
`α` and index `i : Fin (min k m + 1)`, `aagConsStep q u m k α - q(u_{k-i})` expands as a weighted
sum of consecutive Picard differences with coefficients `andersonWeightToDiff α s - 1_{i ≤ s}`. -/
theorem aagConsStep_sub_picard_eq_sum_indicator {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → E) (u : ℕ → E) (m k : ℕ) {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α)
    (i : Fin (min k m + 1)) :
    aagConsStep q u m k α - q (u (k - i.1)) = ∑ s : Fin (min k m),
      (andersonWeightToDiff α s - if i.1 ≤ s.1 then 1 else 0) • aagPicardDiff q u m k s := by
  let v : Fin (min k m + 1) → E := fun j ↦ q (u (k - j.1))
  have hsum1 : ∑ r : Fin (min k m + 1), α r = 1 := isAffineWeight_iff.mp hα
  have h1 : aagConsStep q u m k α - q (u (k - i.1)) = ∑ r : Fin (min k m + 1), α r • (v r - v i) :=
    by rw [aagConsStep_apply, show q (u (k - i.1)) = (∑ r, α r) • v i by rw [hsum1, one_smul],
         Finset.sum_smul, ← Finset.sum_sub_distrib]
       exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  have h2 : ∑ r : Fin (min k m + 1), α r • (v r - v i) = ∑ r : Fin (min k m + 1),
      ∑ s : Fin (min k m), (α r * ((if r.1 ≤ s.1 then 1 else 0) - if i.1 ≤ s.1 then 1 else 0)) •
        aagPicardDiff q u m k s := Finset.sum_congr rfl fun r _ ↦ by
    rw [sub_eq_sum_ite_sub_ite v r i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]; rfl
  rw [h1, h2, Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  have hIic : ∑ r : Fin (min k m + 1), (if r.1 ≤ s.1 then α r else 0) = andersonWeightToDiff α s :=
    by rw [andersonWeightToDiff_apply, ← Finset.sum_filter]
       exact Finset.sum_congr (by ext r; simp [Finset.mem_Iic, Fin.le_def]) fun _ _ ↦ rfl
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  by_cases his : i.1 ≤ s.1 <;> simp [his, hIic, hsum1]

/-- Two-sum split form of the repaired difference identity, separating positive prefix-sum
coefficients (`s < i`) from negated tail coefficients (`i ≤ s`). -/
theorem aagConsStep_sub_picard_eq_add_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → E) (u : ℕ → E) (m k : ℕ) {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α)
    (i : Fin (min k m + 1)) :
    aagConsStep q u m k α - q (u (k - i.1)) =
      (∑ s ∈ Finset.univ.filter (fun s : Fin (min k m) ↦ s.1 < i.1),
        andersonWeightToDiff α s • aagPicardDiff q u m k s) -
      (∑ s ∈ Finset.univ.filter (fun s : Fin (min k m) ↦ i.1 ≤ s.1),
        (1 - andersonWeightToDiff α s) • aagPicardDiff q u m k s) := by
  rw [aagConsStep_sub_picard_eq_sum_indicator q u m k hα i,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin (min k m) ↦ s.1 < i.1),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun s hs ↦ by simp [not_le.mpr (Finset.mem_filter.mp hs).2])
    (Finset.sum_congr (by ext s; simp [not_lt]) fun s hs ↦ by
      simp [(Finset.mem_filter.mp hs).2, ← neg_smul, neg_sub])

/-- For `0 < n` and unit-sum weights `α : Fin (n + 1) → ℝ`, the trailing tail coefficient
`1 - andersonWeightToDiff α ⟨n - 1, _⟩` equals the oldest weight `α (Fin.last n)`. -/
theorem one_sub_andersonWeightToDiff_last {n : ℕ} (hn : 0 < n) {α : Fin (n + 1) → ℝ}
    (hα : IsAffineWeight α) :
    1 - andersonWeightToDiff α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = α (Fin.last n) := by
  have hIic : Finset.Iic (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).castSucc =
      Finset.univ.erase (Fin.last n) := by
    ext r; simp only [Finset.mem_Iic, Finset.mem_erase, Finset.mem_univ, and_true, Fin.le_def]
    exact ⟨fun h hl ↦ by subst hl; change n ≤ n - 1 at h; omega, fun hne ↦ by
      have := r.2; have : r.1 ≠ n := fun h ↦ hne (Fin.ext h); change r.1 ≤ n - 1; omega⟩
  rw [andersonWeightToDiff_apply, hIic, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    isAffineWeight_iff.mp hα]; ring

/-- Specialization of the repaired difference identity at the latest Picard iterate `i = 0`. -/
theorem aagConsStep_sub_picard_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → E) (u : ℕ → E) (m k : ℕ) {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α) :
    aagConsStep q u m k α - q (u k) =
      -∑ s : Fin (min k m), (1 - andersonWeightToDiff α s) • aagPicardDiff q u m k s := by
  simpa using aagConsStep_sub_picard_eq_add_sub q u m k hα 0

/-- Forward-indexed difference identity for `m < k` and `k - m + 1 ≤ j ≤ k + 1`, with explicit
`-` sign on all terms `s ∈ [k - m + 2, j]`. -/
theorem aagConsStep_sub_picard_fwd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → E) (u : ℕ → E) {m k j : ℕ} (hmk : m < k) (hjlo : k - m + 1 ≤ j) (hjhi : j ≤ k + 1)
    {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α) :
    aagConsStep q u m k α - q (u (j - 1)) =
      (∑ s ∈ Finset.Icc (j + 1) (k + 1),
        (∑ r ∈ Finset.univ.filter (fun r : Fin (min k m + 1) ↦ s ≤ k + 1 - r.1), α r) •
          (q (u (s - 1)) - q (u (s - 2)))) -
      (∑ s ∈ Finset.Icc (k - m + 2) j,
        (1 - ∑ r ∈ Finset.univ.filter (fun r : Fin (min k m + 1) ↦ s ≤ k + 1 - r.1), α r) •
          (q (u (s - 1)) - q (u (s - 2)))) := by
  have hmin : min k m = m := Nat.min_eq_right hmk.le
  let i : Fin (min k m + 1) := ⟨k + 1 - j, by omega⟩
  rw [← show k - i.1 = j - 1 by simp [i]; omega, aagConsStep_sub_picard_eq_add_sub q u m k hα i]
  have hdiff (s : Fin (min k m)) :
      aagPicardDiff q u m k s = q (u ((k + 1 - s.1) - 1)) - q (u ((k + 1 - s.1) - 2)) := by
    have := s.2; rw [aagPicardDiff_apply, show k - s.1 = (k + 1 - s.1) - 1 by omega,
      show k - (s.1 + 1) = (k + 1 - s.1) - 2 by omega]
  have hcoeff (s : Fin (min k m)) : andersonWeightToDiff α s =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (min k m + 1) ↦ k + 1 - s.1 ≤ k + 1 - r.1), α r := by
    rw [andersonWeightToDiff_apply]
    exact Finset.sum_congr (by ext r; have := r.2; have := s.2; simp [Fin.le_def]; omega)
      fun _ _ ↦ rfl
  refine congrArg₂ (· - ·)
    (Finset.sum_bij (fun s _ ↦ k + 1 - s.1)
      (fun s hs ↦ by have := (Finset.mem_filter.mp hs).2; simp only [Finset.mem_Icc, i] at *; omega)
      (fun s₁ _ s₂ _ h ↦ Fin.ext (by have := s₁.2; have := s₂.2; omega))
      (fun s hs ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs; exact ⟨⟨k + 1 - s, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩, by dsimp [i]; omega⟩)
      (fun s _ ↦ by rw [hcoeff s, hdiff s]))
    (Finset.sum_bij (fun s _ ↦ k + 1 - s.1)
      (fun s hs ↦ by have := (Finset.mem_filter.mp hs).2; have := s.2
                     simp only [Finset.mem_Icc, i] at *; omega)
      (fun s₁ _ s₂ _ h ↦ Fin.ext (by have := s₁.2; have := s₂.2; omega))
      (fun s hs ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs; exact ⟨⟨k + 1 - s, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩, by dsimp [i]; omega⟩)
      (fun s _ ↦ by rw [hcoeff s, hdiff s]))

end PicardDifferenceIdentities

section NonlinearRemainderExpansion

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Quadratic convective remainder functional arising when evaluating `nsNonlinearResidual` at
`aagConsStep q u m k α`. -/
def aagNonlinearRemainder (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (q : Vh → Vh) (u : ℕ → Vh)
    (m k : ℕ) (α : Fin (min k m + 1) → ℝ) : Vh →ₗ[ℝ] ℝ :=
  ∑ i : Fin (min k m + 1), α i • bStar (aagConsStep q u m k α - q (u (k - i.1))) (q (u (k - i.1)))

/-- Explicit formula unfolding `aagNonlinearRemainder`. -/
theorem aagNonlinearRemainder_def (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (q : Vh → Vh)
    (u : ℕ → Vh) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) :
    aagNonlinearRemainder bStar q u m k α = ∑ i : Fin (min k m + 1),
      α i • bStar (aagConsStep q u m k α - q (u (k - i.1))) (q (u (k - i.1))) := by rfl

/-- Pointwise evaluation formula for `aagNonlinearRemainder`. -/
@[simp, grind =]
theorem aagNonlinearRemainder_apply (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (q : Vh → Vh)
    (u : ℕ → Vh) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) (χ : Vh) :
    aagNonlinearRemainder bStar q u m k α χ = ∑ i : Fin (min k m + 1),
      α i * bStar (aagConsStep q u m k α - q (u (k - i.1))) (q (u (k - i.1))) χ := by
  rw [aagNonlinearRemainder_def]; simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Decomposition of `nsNonlinearResidual` at a constrained `AAg` iterate:
`g(u_{k+1}) = ∑ α_i g(q(u_{k-i})) + R` whenever `∑ α_i = 1`. -/
theorem nsNonlinearResidual_aagConsStep_eq_add_remainder
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (q : Vh → Vh) (u : ℕ → Vh) (m k : ℕ) {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α) :
    nsNonlinearResidual A bStar ν f (aagConsStep q u m k α) =
      aagConstrainedResidualComb (nsNonlinearResidual A bStar ν f) q u m k α +
        aagNonlinearRemainder bStar q u m k α := by
  ext χ; rw [LinearMap.add_apply, nsNonlinearResidual_apply, aagConstrainedResidualComb_apply,
    LinearMap.sum_apply, aagNonlinearRemainder_apply]
  have hA_exp : A (aagConsStep q u m k α) χ = ∑ i, α i * A (q (u (k - i.1))) χ := by
    rw [aagConsStep_apply, map_sum, LinearMap.sum_apply]; simp [map_smul, smul_eq_mul]
  have hb_exp : bStar (aagConsStep q u m k α) (aagConsStep q u m k α) χ =
      ∑ i, α i * bStar (aagConsStep q u m k α) (q (u (k - i.1))) χ := by
    nth_rw 2 [aagConsStep_apply]; rw [map_sum, LinearMap.sum_apply]; simp [map_smul, smul_eq_mul]
  rw [hA_exp, hb_exp, show f χ = ∑ i : Fin (min k m + 1), α i * f χ by
    rw [← Finset.sum_mul, isAffineWeight_iff.mp hα, one_mul], Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp only [LinearMap.smul_apply, smul_eq_mul, nsNonlinearResidual_apply, map_sub,
    LinearMap.sub_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem sum_weight_indicator_smul_picard {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E → E) (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) (s : Fin (min k m)) :
    ∑ i : Fin (min k m + 1),
      (α i * (andersonWeightToDiff α s - if i.1 ≤ s.1 then 1 else 0)) • q (u (k - i.1)) =
      ∑ i ∈ Finset.Iic s.castSucc, α i • (aagConsStep q u m k α - q (u (k - i.1))) := by
  have h1 : ∑ i ∈ Finset.Iic s.castSucc, α i • (aagConsStep q u m k α - q (u (k - i.1))) =
      andersonWeightToDiff α s • aagConsStep q u m k α -
        ∑ i : Fin (min k m + 1), (if i.1 ≤ s.1 then α i else 0) • q (u (k - i.1)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, andersonWeightToDiff_apply,
      ite_smul, zero_smul, ← Finset.sum_filter]
    congr 1; exact Finset.sum_congr (by ext i; simp [Finset.mem_Iic, Fin.le_def]) fun _ _ ↦ rfl
  rw [h1, aagConsStep_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_smul, ← sub_smul]; congr 1; by_cases his : i.1 ≤ s.1 <;> simp [his] <;> ring

/-- Double-sum Picard-difference expansion of `aagNonlinearRemainder`:
`R = ∑ s, ∑ i ≤ s, α_i b^*(aagPicardDiff s, aagConsStep - q(u_{k-i}))`. -/
theorem aagNonlinearRemainder_eq_double_sum
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (q : Vh → Vh) (u : ℕ → Vh) (m k : ℕ)
    {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α) :
    aagNonlinearRemainder bStar q u m k α = ∑ s : Fin (min k m), ∑ i ∈ Finset.Iic s.castSucc,
      α i • bStar (aagPicardDiff q u m k s) (aagConsStep q u m k α - q (u (k - i.1))) := by
  have h1 : aagNonlinearRemainder bStar q u m k α = ∑ i : Fin (min k m + 1), ∑ s : Fin (min k m),
      (α i * (andersonWeightToDiff α s - if i.1 ≤ s.1 then 1 else 0)) •
        bStar (aagPicardDiff q u m k s) (q (u (k - i.1))) := by
    rw [aagNonlinearRemainder_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aagConsStep_sub_picard_eq_sum_indicator q u m k hα i, map_sum, LinearMap.sum_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_smul]
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show (∑ i : Fin (min k m + 1),
        (α i * (andersonWeightToDiff α s - if i.1 ≤ s.1 then 1 else 0)) •
          bStar (aagPicardDiff q u m k s) (q (u (k - i.1)))) =
      bStar (aagPicardDiff q u m k s) (∑ i : Fin (min k m + 1),
        (α i * (andersonWeightToDiff α s - if i.1 ≤ s.1 then 1 else 0)) • q (u (k - i.1))) by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm,
    sum_weight_indicator_smul_picard q u m k α s, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _

/-- Complete double-sum identity for `nsNonlinearResidual` at a constrained `AAg` iterate. -/
theorem nsNonlinearResidual_aagConsStep_eq_double_sum
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (q : Vh → Vh) (u : ℕ → Vh) (m k : ℕ) {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α) :
    nsNonlinearResidual A bStar ν f (aagConsStep q u m k α) =
      aagConstrainedResidualComb (nsNonlinearResidual A bStar ν f) q u m k α +
        ∑ s : Fin (min k m), ∑ i ∈ Finset.Iic s.castSucc,
          α i • bStar (aagPicardDiff q u m k s) (aagConsStep q u m k α - q (u (k - i.1))) := by
  rw [nsNonlinearResidual_aagConsStep_eq_add_remainder A bStar ν f q u m k hα,
    aagNonlinearRemainder_eq_double_sum bStar q u m k hα]

end NonlinearRemainderExpansion

section RemainderDualNormBounds

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

private theorem formNorm_sum_le {ι : Type*} (S : Finset ι) {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (v : ι → Vh) :
    formNorm A (∑ i ∈ S, v i) ≤ ∑ i ∈ S, formNorm A (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [formNorm_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (formNorm_add_le hA _ _).trans (add_le_add le_rfl ih)

private theorem abs_andersonWeightToDiff_sub_ite_le {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα : IsAffineWeight α) {αBar : ℝ} (hαBar : ∀ j : Fin (n + 1), |α j| ≤ αBar)
    (i : Fin (n + 1)) (s : Fin n) :
    |andersonWeightToDiff α s - if i.1 ≤ s.1 then 1 else 0| ≤ (n : ℝ) * αBar := by
  have hαBar0 : 0 ≤ αBar := (abs_nonneg (α 0)).trans (hαBar 0)
  have hbnd (S : Finset (Fin (n + 1))) (hc : S.card ≤ n) : |∑ r ∈ S, α r| ≤ (n : ℝ) * αBar :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦ hαBar r).trans
      (by simpa [Finset.sum_const, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hαBar0))
  by_cases his : i.1 ≤ s.1
  · have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1)))
      (fun r : Fin (n + 1) ↦ r.1 ≤ s.1) α
    have hle_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ r.1 ≤ s.1), α r =
        ∑ r ∈ Finset.Iic s.castSucc, α r :=
      Finset.sum_congr (by ext r; simp [Finset.mem_Iic, Fin.le_def]) fun _ _ ↦ rfl
    rw [hle_eq, isAffineWeight_iff.mp hα] at hsplit
    have hcard : (Finset.univ.filter (fun r : Fin (n + 1) ↦ ¬ r.1 ≤ s.1)).card ≤ n := by
      have hsub : Finset.univ.filter (fun r : Fin (n + 1) ↦ ¬ r.1 ≤ s.1) ⊆
          Finset.univ.erase (0 : Fin (n + 1)) := fun r hr ↦
        Finset.mem_erase.mpr ⟨fun h0 ↦ by
          subst h0
          exact (Finset.mem_filter.mp hr).2 (Nat.zero_le _), Finset.mem_univ _⟩
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega)
    simp only [his, ite_true, andersonWeightToDiff_apply]
    rw [show (∑ r ∈ Finset.Iic s.castSucc, α r) - 1 =
      -∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) ↦ ¬ r.1 ≤ s.1), α r by linarith, abs_neg]
    exact hbnd _ hcard
  · simp only [his, ite_false, sub_zero, andersonWeightToDiff_apply]
    exact hbnd _ (by rw [Fin.card_Iic]; exact s.2)

private theorem formNorm_aagConsStep_sub_picard_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (q : Vh → Vh) (u : ℕ → Vh) (m k : ℕ)
    {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α) {αBar : ℝ}
    (hαBar : ∀ j : Fin (min k m + 1), |α j| ≤ αBar) (i : Fin (min k m + 1)) :
    formNorm A (aagConsStep q u m k α - q (u (k - i.1))) ≤
      ((min k m : ℕ) : ℝ) * αBar * ∑ t : Fin (min k m), formNorm A (aagPicardDiff q u m k t) := by
  rw [aagConsStep_sub_picard_eq_sum_indicator q u m k hα i]
  refine (formNorm_sum_le Finset.univ hA _).trans ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ (formNorm_smul A _ _).trans_le
    (mul_le_mul_of_nonneg_right (abs_andersonWeightToDiff_sub_ite_le hα hαBar i t)
      (formNorm_nonneg A _))

/-- Sharp quadratic bound on `dualFormNorm A (aagNonlinearRemainder bStar q u m k α)` in terms of
the squared sum of Picard-difference norms. -/
theorem dualFormNorm_aagNonlinearRemainder_le_sq_sum_picardDiff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {M αBar : ℝ} (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {q : Vh → Vh} {u : ℕ → Vh} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAffineWeight α) (hαBar : ∀ j : Fin (min k m + 1), |α j| ≤ αBar) :
    dualFormNorm A (aagNonlinearRemainder bStar q u m k α) ≤
      M * ((min k m : ℕ) : ℝ) ^ 2 * αBar ^ 2 *
        (∑ s : Fin (min k m), formNorm A (aagPicardDiff q u m k s)) ^ 2 := by
  have hαBar0 : 0 ≤ αBar := (abs_nonneg (α 0)).trans (hαBar 0)
  let S : ℝ := ∑ s : Fin (min k m), formNorm A (aagPicardDiff q u m k s)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ formNorm_nonneg A _
  rw [aagNonlinearRemainder_eq_double_sum bStar q u m k hα]
  refine (dualFormNorm_sum_le (A := A) (s := Finset.univ) fun _ _ ↦
    dualFormNorm_bddAbove_sum fun i _ ↦ dualFormNorm_bddAbove_smul (α i) ⟨_, hbBound _ _⟩).trans ?_
  have hterm (s : Fin (min k m)) : dualFormNorm A (∑ i ∈ Finset.Iic s.castSucc,
      α i • bStar (aagPicardDiff q u m k s) (aagConsStep q u m k α - q (u (k - i.1)))) ≤
      M * ((min k m : ℕ) : ℝ) ^ 2 * αBar ^ 2 * S * formNorm A (aagPicardDiff q u m k s) := by
    refine (dualFormNorm_sum_le (A := A) (s := Finset.Iic s.castSucc) fun i _ ↦
      dualFormNorm_bddAbove_smul (α i) ⟨_, hbBound _ _⟩).trans ?_
    have hsum_α : ∑ i ∈ Finset.Iic s.castSucc, |α i| ≤ ((min k m : ℕ) : ℝ) * αBar :=
      (Finset.sum_le_sum fun i _ ↦ hαBar i).trans (by
        simpa [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic] using
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.2) hαBar0)
    refine (Finset.sum_le_sum fun i _ ↦ (dualFormNorm_smul A _ _).trans_le
      (mul_le_mul_of_nonneg_left ((dualFormNorm_bStar_le hM hbBound _ _).trans
        (mul_le_mul_of_nonneg_left (formNorm_aagConsStep_sub_picard_le hA q u m k hα hαBar i)
          (mul_nonneg hM (formNorm_nonneg A _)))) (abs_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    have hnn : 0 ≤ M * formNorm A (aagPicardDiff q u m k s) * (((min k m : ℕ) : ℝ) * αBar * S) :=
      by have := formNorm_nonneg A (aagPicardDiff q u m k s); positivity
    exact (mul_le_mul_of_nonneg_right hsum_α hnn).trans_eq (by ring)
  exact (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq (by rw [← Finset.mul_sum]; ring)

/-- First dual-norm bound on `aagNonlinearRemainder` in terms of all pairwise products of
Picard-difference norms. -/
theorem dualFormNorm_aagNonlinearRemainder_le_sum_picardDiff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {M αBar : ℝ} (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {q : Vh → Vh} {u : ℕ → Vh} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAffineWeight α) (hαBar : ∀ j : Fin (min k m + 1), |α j| ≤ αBar) :
    dualFormNorm A (aagNonlinearRemainder bStar q u m k α) ≤
      4 * M * (min k m + 1 : ℝ) * ((min k m : ℕ) : ℝ) * αBar ^ 2 *
        ∑ s : Fin (min k m), ∑ t : Fin (min k m),
          formNorm A (aagPicardDiff q u m k s) * formNorm A (aagPicardDiff q u m k t) := by
  have hbase := (dualFormNorm_aagNonlinearRemainder_le_sq_sum_picardDiff
    (q := q) (u := u) hA hM hbBound hα hαBar).trans_eq
    (by rw [sq (∑ s : Fin (min k m), _), Finset.sum_mul_sum])
  have hmk : ((min k m : ℕ) : ℝ) ^ 2 ≤ 4 * (min k m + 1 : ℝ) * ((min k m : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((min k m : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmk (sq_nonneg αBar)) hM])
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (formNorm_nonneg A _) (formNorm_nonneg A _)))

section OseenBounds

variable {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
  {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
  (hκ : oseenKappa M ν F < 1)
  (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
  {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ)

include hA hν hM hF hκ hbBound hf

/-- Squared sum of Picard-difference norms bounded by the sum of squared nonlinear residuals over
the active window when `oseenKappa M ν F < 1`. -/
theorem sum_formNorm_aagPicardDiff_sq_le {q : Vh → Vh} {u : ℕ → Vh} {m k : ℕ}
    (hskew : ∀ r ≤ min k m, ∀ w : Vh, bStar (u (k - r)) w w = 0)
    (hstep : ∀ r ≤ min k m, IsOseenPicardStep A bStar ν f (u (k - r)) (q (u (k - r)))) :
    (∑ s : Fin (min k m), formNorm A (aagPicardDiff q u m k s)) ^ 2 ≤
      4 * ((min k m : ℕ) : ℝ) * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) *
        ∑ r ∈ Finset.range (min k m + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - r))) ^ 2 := by
  let κ := oseenKappa M ν F; let C := κ * (ν⁻¹ / (1 - κ))
  let R : ℕ → ℝ := fun r ↦ dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - r))) ^ 2
  have hκ0 : 0 ≤ κ := oseenKappa_nonneg hM hF; have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  have hqBound : ∀ r ≤ min k m, formNorm A (q (u (k - r))) ≤ ν⁻¹ * F := fun r hr ↦
    formNorm_le_of_isOseenPicardStep hA hν hF hf (hskew r hr _) (hstep r hr)
  have hterm_sq (s : Fin (min k m)) :
      formNorm A (aagPicardDiff q u m k s) ^ 2 ≤ 2 * C ^ 2 * (R s.1 + R (s.1 + 1)) := by
    have hle : formNorm A (aagPicardDiff q u m k s) ≤
        C * (dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - s.1))) +
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - (s.1 + 1))))) :=
      (aagPicardDiff_apply q u m k s ▸ formNorm_picardStep_diff_le hA hν hM (hskew s.1 s.2.le)
        hbBound (hqBound (s.1 + 1) s.2) (hstep s.1 s.2.le) (hstep (s.1 + 1) s.2)).trans
        ((mul_le_mul_of_nonneg_left (formNorm_sub_le_of_nsNonlinearResidual hA hν hM hκ hbBound hf
          (hskew s.1 s.2.le) (hskew (s.1 + 1) s.2 _) (hqBound (s.1 + 1) s.2)
          (hstep s.1 s.2.le) (hstep (s.1 + 1) s.2)) hκ0).trans_eq (mul_assoc _ _ _).symm)
    have hsq1 := (pow_le_pow_left₀ (formNorm_nonneg A _) hle 2).trans_eq (mul_pow _ _ 2)
    have hsq2 : (dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - s.1))) +
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - (s.1 + 1))))) ^ 2 ≤
          2 * (R s.1 + R (s.1 + 1)) := by
      dsimp only [R]; nlinarith [sq_nonneg
        (dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - s.1))) -
         dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - (s.1 + 1)))))]
    exact hsq1.trans (by nlinarith [sq_nonneg C])
  have hsum_R : (∑ s : Fin (min k m), R s.1) + ∑ s : Fin (min k m), R (s.1 + 1) ≤
      2 * ∑ r ∈ Finset.range (min k m + 1), R r := by
    rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range (fun r ↦ R (r + 1))]
    linarith [Finset.sum_range_succ R (min k m), Finset.sum_range_succ' R (min k m),
      sq_nonneg (dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - min k m)))),
      sq_nonneg (dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - 0))))]
  have hsum_sq : ∑ s : Fin (min k m), formNorm A (aagPicardDiff q u m k s) ^ 2 ≤
      4 * C ^ 2 * ∑ r ∈ Finset.range (min k m + 1), R r :=
    (Finset.sum_le_sum fun s _ ↦ hterm_sq s).trans (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left hsum_R (by positivity)).trans_eq (by ring))
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (min k m))))
    (f := fun s ↦ formNorm A (aagPicardDiff q u m k s))
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  exact hcs.trans ((mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)).trans_eq
    (by dsimp only [C, κ, R]; field_simp [hν.ne', h1κ.ne']))

/-- Second dual-norm bound on `aagNonlinearRemainder` in terms of the sum of squared nonlinear
residuals over `Finset.range (min k m + 1)`. -/
theorem dualFormNorm_aagNonlinearRemainder_le_sum_residual_sq {αBar : ℝ} {q : Vh → Vh}
    {u : ℕ → Vh} {m k : ℕ} {α : Fin (min k m + 1) → ℝ} (hα : IsAffineWeight α)
    (hαBar : ∀ j : Fin (min k m + 1), |α j| ≤ αBar)
    (hskew : ∀ r ≤ min k m, ∀ w : Vh, bStar (u (k - r)) w w = 0)
    (hstep : ∀ r ≤ min k m, IsOseenPicardStep A bStar ν f (u (k - r)) (q (u (k - r)))) :
    dualFormNorm A (aagNonlinearRemainder bStar q u m k α) ≤
      4 * M * (min k m + 1 : ℝ) * ((min k m : ℕ) : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) * ∑ r ∈ Finset.range (min k m + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - r))) ^ 2 := by
  have hpre := (dualFormNorm_aagNonlinearRemainder_le_sq_sum_picardDiff
    (q := q) (u := u) hA hM hbBound hα hαBar).trans
    (mul_le_mul_of_nonneg_left (sum_formNorm_aagPicardDiff_sq_le hA hν hM hF hκ hbBound hf
      hskew hstep) (by positivity))
  have hsum0 : 0 ≤ ∑ r ∈ Finset.range (min k m + 1),
      dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - r))) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle1 : (1 : ℝ) ≤ (min k m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos (min k m)
  have h0 : 0 ≤ 4 * M * ((min k m : ℕ) : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 := by positivity
  have hcoeff : M * ((min k m : ℕ) : ℝ) ^ 2 * αBar ^ 2 *
        (4 * ((min k m : ℕ) : ℝ) * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2)) ≤
      4 * M * (min k m + 1 : ℝ) * ((min k m : ℕ) : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) := by
    rw [show M * ((min k m : ℕ) : ℝ) ^ 2 * αBar ^ 2 *
      (4 * ((min k m : ℕ) : ℝ) * oseenKappa M ν F ^ 2 / (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2)) =
      (4 * M * ((min k m : ℕ) : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2) /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) by ring]
    exact div_le_div_of_nonneg_right (((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hle1 h0)).trans_eq (by ring)) (by positivity)
  exact hpre.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hsum0)

/-- Master effective-depth convergence estimate for a single constrained `AAg` step on the steady
Navier–Stokes Oseen–Picard iteration, valid for all `m k : ℕ` with `m_k = min k m`. -/
theorem dualFormNorm_nsNonlinearResidual_aagConsStep_le_min_effectiveDepth {αBar : ℝ}
    {q : Vh → Vh} {u : ℕ → Vh} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A (nsNonlinearResidual A bStar ν f) q u m k α)
    (hαBar : ∀ j : Fin (min k m + 1), |α j| ≤ αBar)
    (hskew : ∀ r ≤ min k m, ∀ w : Vh, bStar (u (k - r)) w w = 0)
    (hstep : ∀ r ≤ min k m, IsOseenPicardStep A bStar ν f (u (k - r)) (q (u (k - r)))) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (aagConsStep q u m k α)) ≤
      min (aagTheta A (nsNonlinearResidual A bStar ν f) q u m k α * oseenKappa M ν F)
          (aagGamma A (nsNonlinearResidual A bStar ν f) q u m k α) *
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
      4 * M * (min k m + 1 : ℝ) * ((min k m : ℕ) : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) * ∑ i ∈ Finset.range (min k m + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - i))) ^ 2 := by
  rw [nsNonlinearResidual_aagConsStep_eq_add_remainder A bStar ν f q u m k hα.isAffineWeight]
  have hcomb_bdd : ∃ C : ℝ, ∀ χ : Vh,
      |aagConstrainedResidualComb (nsNonlinearResidual A bStar ν f) q u m k α χ| ≤
        C * formNorm A χ := by
    rw [aagConstrainedResidualComb_def, affineComb_def]
    exact dualFormNorm_bddAbove_sum fun j _ ↦
      dualFormNorm_bddAbove_smul (α j) (nsNonlinearResidual_bddAbove (ν := ν) hA hbBound hf _)
  have hrem_bdd : ∃ C : ℝ, ∀ χ : Vh,
      |aagNonlinearRemainder bStar q u m k α χ| ≤ C * formNorm A χ := by
    rw [aagNonlinearRemainder_def]
    exact dualFormNorm_bddAbove_sum fun i _ ↦ dualFormNorm_bddAbove_smul (α i) ⟨_, hbBound _ _⟩
  have hpic0 := dualFormNorm_nsNonlinearResidual_picardStep_le hA hν hM hbBound hf
    (hskew 0 (Nat.zero_le _) _) (formNorm_le_of_isOseenPicardStep hA hν hF hf
      (hskew 0 (Nat.zero_le _) _) (hstep 0 (Nat.zero_le _))) (hstep 0 (Nat.zero_le _))
  exact (dualFormNorm_add_le hcomb_bdd hrem_bdd).trans (add_le_add
    (hα.dualFormNorm_aagConstrainedResidualComb_le_min hpic0)
    (dualFormNorm_aagNonlinearRemainder_le_sum_residual_sq hA hν hM hF hκ hbBound hf
      hα.isAffineWeight hαBar hskew hstep))

/-- General-depth (`m < k`) single-step convergence bound for constrained `AAg` applied to the
steady Navier–Stokes Oseen–Picard iteration. -/
theorem dualFormNorm_nsNonlinearResidual_aagConsStep_le_min {αBar : ℝ} {q : Vh → Vh} {u : ℕ → Vh}
    {m k : ℕ} (hmk : m < k) {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A (nsNonlinearResidual A bStar ν f) q u m k α)
    (hαBar : ∀ j : Fin (min k m + 1), |α j| ≤ αBar)
    (hskew : ∀ r ≤ min k m, ∀ w : Vh, bStar (u (k - r)) w w = 0)
    (hstep : ∀ r ≤ min k m, IsOseenPicardStep A bStar ν f (u (k - r)) (q (u (k - r)))) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (aagConsStep q u m k α)) ≤
      min (aagTheta A (nsNonlinearResidual A bStar ν f) q u m k α * oseenKappa M ν F)
          (aagGamma A (nsNonlinearResidual A bStar ν f) q u m k α) *
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
      4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) * ∑ i ∈ Finset.range (m + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - i))) ^ 2 := by
  have h := dualFormNorm_nsNonlinearResidual_aagConsStep_le_min_effectiveDepth hA hν hM hF hκ
    hbBound hf hα hαBar hskew hstep
  rwa [Nat.min_eq_right hmk.le] at h

/-- Startup-regime (`k ≤ m`) single-step convergence bound for constrained `AAg`, using effective
depth `min k m = k`. -/
theorem dualFormNorm_nsNonlinearResidual_aagConsStep_le_min_of_le {αBar : ℝ} {q : Vh → Vh}
    {u : ℕ → Vh} {m k : ℕ} (hkm : k ≤ m) {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A (nsNonlinearResidual A bStar ν f) q u m k α)
    (hαBar : ∀ j : Fin (min k m + 1), |α j| ≤ αBar)
    (hskew : ∀ r ≤ min k m, ∀ w : Vh, bStar (u (k - r)) w w = 0)
    (hstep : ∀ r ≤ min k m, IsOseenPicardStep A bStar ν f (u (k - r)) (q (u (k - r)))) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (aagConsStep q u m k α)) ≤
      min (aagTheta A (nsNonlinearResidual A bStar ν f) q u m k α * oseenKappa M ν F)
          (aagGamma A (nsNonlinearResidual A bStar ν f) q u m k α) *
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
      4 * M * (k + 1 : ℝ) * (k : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) * ∑ i ∈ Finset.range (k + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - i))) ^ 2 := by
  have h := dualFormNorm_nsNonlinearResidual_aagConsStep_le_min_effectiveDepth hA hν hM hF hκ
    hbBound hf hα hαBar hskew hstep
  rwa [Nat.min_eq_left hkm] at h

/-- Master effective-depth trajectory convergence estimate for an `IsAAgConsDualTrajectory`
solving the Oseen–Picard step relation at every iterate, valid for all `m k : ℕ` with
`m_k = min k m`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_effectiveDepth {αBar : ℝ}
    {q : Vh → Vh} {u : ℕ → Vh} {m : ℕ} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f) q m u α)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (hq : ∀ v : Vh, IsOseenPicardStep A bStar ν f v (q v))
    {k : ℕ} (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k + 1))) ≤
      min (aagTheta A (nsNonlinearResidual A bStar ν f) q u m k (α k) * oseenKappa M ν F)
          (aagGamma A (nsNonlinearResidual A bStar ν f) q u m k (α k)) *
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
      4 * M * (min k m + 1 : ℝ) * ((min k m : ℕ) : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) * ∑ i ∈ Finset.range (min k m + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - i))) ^ 2 := by
  have hk := (isAAgConsDualTrajectory_iff.mp hu) k; rw [hk.2]
  exact dualFormNorm_nsNonlinearResidual_aagConsStep_le_min_effectiveDepth hA hν hM hF hκ hbBound hf
    hk.1 hαBar (fun _ _ w ↦ hskew _ w) (fun _ _ ↦ hq _)

/-- Full-trajectory convergence estimate (`m < k`) for an `IsAAgConsDualTrajectory` solving the
Oseen–Picard step relation at every iterate. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min {αBar : ℝ} {q : Vh → Vh}
    {u : ℕ → Vh} {m : ℕ} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f) q m u α)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (hq : ∀ v : Vh, IsOseenPicardStep A bStar ν f v (q v))
    {k : ℕ} (hmk : m < k) (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k + 1))) ≤
      min (aagTheta A (nsNonlinearResidual A bStar ν f) q u m k (α k) * oseenKappa M ν F)
          (aagGamma A (nsNonlinearResidual A bStar ν f) q u m k (α k)) *
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
      4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) * ∑ i ∈ Finset.range (m + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - i))) ^ 2 := by
  have hk := (isAAgConsDualTrajectory_iff.mp hu) k; rw [hk.2]
  exact dualFormNorm_nsNonlinearResidual_aagConsStep_le_min hA hν hM hF hκ hbBound hf hmk
    hk.1 hαBar (fun _ _ w ↦ hskew _ w) (fun _ _ ↦ hq _)

/-- Startup-regime trajectory convergence estimate (`k ≤ m`) for an `IsAAgConsDualTrajectory`
solving the Oseen–Picard step relation at every iterate. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_of_le {αBar : ℝ}
    {q : Vh → Vh} {u : ℕ → Vh} {m : ℕ} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f) q m u α)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (hq : ∀ v : Vh, IsOseenPicardStep A bStar ν f v (q v))
    {k : ℕ} (hkm : k ≤ m) (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k + 1))) ≤
      min (aagTheta A (nsNonlinearResidual A bStar ν f) q u m k (α k) * oseenKappa M ν F)
          (aagGamma A (nsNonlinearResidual A bStar ν f) q u m k (α k)) *
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
      4 * M * (k + 1 : ℝ) * (k : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν F ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν F) ^ 2) * ∑ i ∈ Finset.range (k + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - i))) ^ 2 := by
  have hk' := (isAAgConsDualTrajectory_iff.mp hu) k; rw [hk'.2]
  exact dualFormNorm_nsNonlinearResidual_aagConsStep_le_min_of_le hA hν hM hF hκ hbBound hf hkm
    hk'.1 hαBar (fun _ _ w ↦ hskew _ w) (fun _ _ ↦ hq _)

end OseenBounds

section FiniteDimTrajectories

variable [FiniteDimensional ℝ Vh]

private def extendAAgSeq {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    (g : Vh → Vh →ₗ[ℝ] ℝ) (q : Vh → Vh) (m N : ℕ) (u₀ : ℕ → Vh) : ℕ → Vh
  | k => if k ≤ N then u₀ k else
    let n := k - 1
    let prev : ℕ → Vh := fun i ↦ if i ≤ n then extendAAgSeq hA g q m N u₀ i else 0
    aagConsStep q prev m n
      (Classical.choose (exists_isAAgConsDualMinimizer_of_finiteDimensional hA g q prev m n))
  termination_by k => k

/-- Extend any finite valid constrained `AAg(m)` trajectory prefix of length `N` on a
finite-dimensional velocity space `Vh` to a full infinite `IsAAgConsDualTrajectory`. -/
theorem exists_isAAgConsDualTrajectory_ext {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) (g : Vh → Vh →ₗ[ℝ] ℝ) (q : Vh → Vh) (m N : ℕ) (u₀ : ℕ → Vh)
    (α₀ : ∀ k : ℕ, Fin (min k m + 1) → ℝ)
    (hinit : ∀ k < N, IsAAgConsDualMinimizer A g q u₀ m k (α₀ k) ∧
      u₀ (k + 1) = aagConsStep q u₀ m k (α₀ k)) :
    ∃ (u : ℕ → Vh) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ),
      (∀ k ≤ N, u k = u₀ k) ∧ (∀ k < N, α k = α₀ k) ∧ IsAAgConsDualTrajectory A g q m u α := by
  let u := extendAAgSeq hA g q m N u₀
  have hu_le (k : ℕ) (hk : k ≤ N) : u k = u₀ k := by dsimp [u]; rw [extendAAgSeq]; simp [hk]
  let α : ∀ k : ℕ, Fin (min k m + 1) → ℝ := fun k ↦ if k < N then α₀ k else
    Classical.choose (exists_isAAgConsDualMinimizer_of_finiteDimensional hA g q
      (fun i ↦ if i ≤ k then u i else 0) m k)
  refine ⟨u, α, hu_le, fun k hk ↦ by simp [α, hk], (isAAgConsDualTrajectory_iff).mpr fun k ↦ ?_⟩
  by_cases hk : k < N
  · obtain ⟨hmin0, hstep0⟩ := hinit k hk
    have hcomb (α' : Fin (min k m + 1) → ℝ) :
        aagConstrainedResidualComb g q u m k α' = aagConstrainedResidualComb g q u₀ m k α' := by
      simp only [aagConstrainedResidualComb_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_le _ (by omega)]
    have hstep : aagConsStep q u m k (α₀ k) = aagConsStep q u₀ m k (α₀ k) := by
      simp only [aagConsStep_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_le _ (by omega)]
    have hm0 := (isAAgConsDualMinimizer_iff).mp hmin0
    refine ⟨(isAAgConsDualMinimizer_iff).mpr ⟨by simpa [α, hk] using hm0.1, fun α' hα' ↦ ?_⟩, ?_⟩
    · simpa only [α, hk, ↓reduceIte, hcomb] using hm0.2 α' hα'
    · rw [hu_le (k + 1) (by omega), hstep0, ← hstep]; simp [α, hk]
  · have hcomb (α' : Fin (min k m + 1) → ℝ) :
        aagConstrainedResidualComb g q (fun i ↦ if i ≤ k then u i else 0) m k α' =
          aagConstrainedResidualComb g q u m k α' := by
      simp only [aagConstrainedResidualComb_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.sub_le k j.1]
    have hstep : aagConsStep q (fun i ↦ if i ≤ k then u i else 0) m k (α k) =
        aagConsStep q u m k (α k) := by
      simp only [aagConsStep_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.sub_le k j.1]
    have hmin := (isAAgConsDualMinimizer_iff).mp (Classical.choose_spec
      (exists_isAAgConsDualMinimizer_of_finiteDimensional hA g q
        (fun i ↦ if i ≤ k then u i else 0) m k))
    refine ⟨(isAAgConsDualMinimizer_iff).mpr ⟨by simpa [α, hk] using hmin.1, fun α' hα' ↦ ?_⟩, ?_⟩
    · simpa only [α, hk, ↓reduceIte, hcomb] using hmin.2 α' hα'
    · rw [← hstep]; dsimp [u]; conv_lhs => rw [extendAAgSeq]
      have hk1 : ¬ k + 1 ≤ N := by omega
      simp [hk1, α, hk]

/-- Unconditional existence of an infinite constrained `AAg(m)` trajectory in `dualFormNorm A`
starting from any initial velocity `u₀` for the finite-dimensional Oseen–Picard map. -/
theorem exists_isAAgConsDualTrajectory_oseenPicardMap {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) (m : ℕ) (u₀ : Vh) :
    ∃ (u : ℕ → Vh) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ), u 0 = u₀ ∧
      IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f)
        (oseenPicardMap hA hν hskew f) m u α := by
  obtain ⟨u, α, hu, _, htraj⟩ := exists_isAAgConsDualTrajectory_ext hA
    (nsNonlinearResidual A bStar ν f) (oseenPicardMap hA hν hskew f) m 0 (fun _ ↦ u₀)
    (fun _ _ ↦ 0) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
  exact ⟨u, α, hu 0 le_rfl, htraj⟩

/-- Finite-dimensional constrained `AAg(m)` trajectory convergence theorem (`m < k`) directly
specialized to `oseenPicardMap` with forcing norm `F = dualFormNorm A f`. -/
theorem IsAAgConsDualTrajectory.dualFormNorm_nsNonlinearResidual_le_min_oseenPicardMap
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M αBar : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hκ : oseenKappa M ν (dualFormNorm A f) < 1)
    {m : ℕ} {u : ℕ → Vh} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hu : IsAAgConsDualTrajectory A (nsNonlinearResidual A bStar ν f)
      (oseenPicardMap hA hν hskew f) m u α)
    {k : ℕ} (hmk : m < k) (hαBar : ∀ j : Fin (min k m + 1), |α k j| ≤ αBar) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k + 1))) ≤
      min (aagTheta A (nsNonlinearResidual A bStar ν f)
            (oseenPicardMap hA hν hskew f) u m k (α k) * oseenKappa M ν (dualFormNorm A f))
          (aagGamma A (nsNonlinearResidual A bStar ν f)
            (oseenPicardMap hA hν hskew f) u m k (α k)) *
        dualFormNorm A (nsNonlinearResidual A bStar ν f (u k)) +
      4 * M * (m + 1 : ℝ) * (m : ℝ) ^ 3 * αBar ^ 2 * oseenKappa M ν (dualFormNorm A f) ^ 2 /
        (ν ^ 2 * (1 - oseenKappa M ν (dualFormNorm A f)) ^ 2) * ∑ i ∈ Finset.range (m + 1),
          dualFormNorm A (nsNonlinearResidual A bStar ν f (u (k - i))) ^ 2 :=
  hu.dualFormNorm_nsNonlinearResidual_le_min hA hν hM (dualFormNorm_nonneg A f) hκ hbBound
    (abs_apply_le_dualFormNorm_mul_of_finiteDimensional hA f) hskew
    (fun v ↦ oseenPicardMap_spec hA hν hskew f v) hmk hαBar

end FiniteDimTrajectories

end RemainderDualNormBounds

end Papers.arxiv_2605_17664

end
