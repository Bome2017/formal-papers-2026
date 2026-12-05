module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Granha Jeronimo, Qizhao Huang,
   Lenny Liu, "Dimension-Free Polylogarithmic Quantum Shadow Tomography", arXiv:2608.06345,
   https://arxiv.org/abs/2608.06345. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06345.SequentialPGM
import Papers.arxiv_2608_06345.BinomialMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Posterior Localization and High-Confidence Simultaneous Estimation

This module formalizes Section 4 of
*Dimension-Free Polylogarithmic Quantum Shadow Tomography* (`arXiv:2608.06345`):

## Main definitions

* `Papers.arxiv_2608_06345.posteriorDeficit`: the posterior concentration deficit
  `R_s(q; O) = min_{a ∈ [0, 1]} ℙ_q[|Tr(O ρ_X) - a| > s]`
  (Eq. `eq:posterior-concentration-deficit`).
* `Papers.arxiv_2608_06345.highConfU0`, `Papers.arxiv_2608_06345.highConfRounds`,
  `Papers.arxiv_2608_06345.highConfGamma`, `Papers.arxiv_2608_06345.highConfBlockSize`:
  explicit parameter schedule (Eqs. `eq:high-confidence-u-r`, `eq:high-confidence-delta-n`).

## Main results

* `Papers.arxiv_2608_06345.posteriorDeficit_supermartingale`: posterior averaging contracts
  the concentration deficit (Eq. `eq:posterior-deficit-supermartingale`).
* `Papers.arxiv_2608_06345.one_block_localization`: Theorem 4.1 (`thm:one-block-localization`),
  one-block contraction of `R_s` and direct tail bound.
* `Papers.arxiv_2608_06345.finite_prior_high_confidence`: Theorem 4.3
  (`thm:finite-prior-high-confidence`), single-observable high-confidence estimation.
* `Papers.arxiv_2608_06345.simultaneous_finite_prior_concentration`: Corollary 4.4
  (`cor:finite-prior-concentration`), simultaneous finite-prior estimation with
  `T ≤ 192 ε⁻² L⁴ / (log L)³` copies.
-/

public section

namespace Papers.arxiv_2608_06345

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Section 4.1: Posterior Concentration Deficit `R_s(q; O)` -/

section PosteriorDeficit

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- Posterior mass outside the interval `[a - s, a + s]` around `a`. -/
noncomputable def intervalOutsideMass (E : FiniteEnsemble X ι) (O : Matrix ι ι ℂ)
    (s a : ℝ) : ℝ :=
  have := Classical.decPred (fun x : X ↦ s < |expectVal O (E.state x) - a|)
  ∑ x with s < |expectVal O (E.state x) - a|, E.weight x

/-- The posterior concentration deficit `R_s(q; O) = min_{a ∈ [0, 1]} ℙ_q[|Θ - a| > s]`
(Eq. `eq:posterior-concentration-deficit`). -/
noncomputable def posteriorDeficit (E : FiniteEnsemble X ι) (O : Matrix ι ι ℂ) (s : ℝ) : ℝ :=
  sInf ((fun a : ℝ ↦ intervalOutsideMass E O s a) '' Set.Icc (0 : ℝ) 1)

/-- The image `{intervalOutsideMass E O s a | a ∈ [0, 1]}` is finite and nonempty. -/
private theorem finite_nonempty_intervalOutsideMass_image (E : FiniteEnsemble X ι)
    (O : Matrix ι ι ℂ) (s : ℝ) :
    ((fun a : ℝ ↦ intervalOutsideMass E O s a) '' Set.Icc (0 : ℝ) 1).Finite ∧
    ((fun a : ℝ ↦ intervalOutsideMass E O s a) '' Set.Icc (0 : ℝ) 1).Nonempty := by
  classical
  constructor
  · have hsub : (fun a : ℝ ↦ intervalOutsideMass E O s a) '' Set.Icc (0 : ℝ) 1 ⊆
        (fun S : Finset X ↦ ∑ x ∈ S, E.weight x) '' (Set.univ : Set (Finset X)) := by
      rintro v ⟨a, _, rfl⟩
      refine ⟨Finset.univ.filter (fun x : X ↦ s < |expectVal O (E.state x) - a|),
        Set.mem_univ _, ?_⟩
      simp [intervalOutsideMass]
    exact ((Set.toFinite (Set.univ : Set (Finset X))).image _).subset hsub
  · exact ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩

/-- The minimum in `posteriorDeficit E O s` is attained at some center `a ∈ [0, 1]`. -/
theorem posteriorDeficit_exists_min (E : FiniteEnsemble X ι) (O : Matrix ι ι ℂ) (s : ℝ) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, posteriorDeficit E O s = intervalOutsideMass E O s a := by
  obtain ⟨hfin, hne⟩ := finite_nonempty_intervalOutsideMass_image E O s
  let S : Finset ℝ := hfin.toFinset
  have hSne : S.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hne
  have hmin_mem : S.min' hSne ∈
      (fun a : ℝ ↦ intervalOutsideMass E O s a) '' Set.Icc (0 : ℝ) 1 :=
    (Set.Finite.mem_toFinset hfin).mp (Finset.min'_mem S hSne)
  have hcsinf : posteriorDeficit E O s = S.min' hSne := by
    apply le_antisymm
    · exact csInf_le hfin.bddBelow hmin_mem
    · exact le_csInf hne fun v hv ↦ Finset.min'_le S v ((Set.Finite.mem_toFinset hfin).mpr hv)
  rcases hmin_mem with ⟨a, ha, hEq⟩
  exact ⟨a, ha, hcsinf.trans hEq.symm⟩

/-- Upper bound on `posteriorDeficit E O s` from any candidate center `a ∈ [0, 1]`. -/
theorem posteriorDeficit_le (E : FiniteEnsemble X ι) (O : Matrix ι ι ℂ) (s : ℝ)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    posteriorDeficit E O s ≤ intervalOutsideMass E O s a := by
  obtain ⟨hfin, _⟩ := finite_nonempty_intervalOutsideMass_image E O s
  exact csInf_le hfin.bddBelow ⟨a, ha, rfl⟩

/-- `0 ≤ posteriorDeficit E O s`. -/
theorem posteriorDeficit_nonneg (E : FiniteEnsemble X ι) (O : Matrix ι ι ℂ) (s : ℝ) :
    0 ≤ posteriorDeficit E O s := by
  obtain ⟨a, _, ha⟩ := posteriorDeficit_exists_min E O s
  rw [ha, intervalOutsideMass]
  exact Finset.sum_nonneg fun x _ ↦ E.weight_nonneg x

/-- `posteriorDeficit E O s ≤ 1`. -/
theorem posteriorDeficit_le_one (E : FiniteEnsemble X ι) (O : Matrix ι ι ℂ) (s : ℝ) :
    posteriorDeficit E O s ≤ 1 := by
  refine (posteriorDeficit_le E O s ⟨le_rfl, zero_le_one⟩).trans ?_
  rw [intervalOutsideMass, ← E.sum_weight]
  exact Finset.sum_le_univ_sum_of_nonneg E.weight_nonneg

/-- `posteriorDeficit E O s` is antitone in the tolerance `s`. -/
theorem posteriorDeficit_anti (E : FiniteEnsemble X ι) (O : Matrix ι ι ℂ)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    posteriorDeficit E O s₂ ≤ posteriorDeficit E O s₁ := by
  classical
  obtain ⟨a, ha, hmin⟩ := posteriorDeficit_exists_min E O s₁
  refine (posteriorDeficit_le E O s₂ ha).trans ?_
  rw [hmin, intervalOutsideMass, intervalOutsideMass]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ E.weight_nonneg x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  linarith

/-- Posterior averaging inequality (Eq. `eq:posterior-deficit-supermartingale`):
`𝔼_Y R_s(q^Y; O) ≤ R_s(q; O)`. -/
theorem posteriorDeficit_supermartingale [DecidableEq ι] (E : FiniteEnsemble X ι) (n : ℕ)
    (O : Matrix ι ι ℂ) (s : ℝ) :
    ∑ y : X, E.weight y * posteriorDeficit (posteriorUpdate E n y) O s ≤
      posteriorDeficit E O s := by
  classical
  obtain ⟨a, ha, hmin⟩ := posteriorDeficit_exists_min E O s
  have hle :
      ∑ y : X, E.weight y * posteriorDeficit (posteriorUpdate E n y) O s ≤
      ∑ y : X, E.weight y * intervalOutsideMass (posteriorUpdate E n y) O s a :=
    Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (posteriorDeficit_le _ O s ha) (E.weight_nonneg y)
  refine hle.trans_eq ?_
  simp only [intervalOutsideMass, posteriorUpdate_state, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [hmin, intervalOutsideMass]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [posteriorUpdate_weight_mul]
  rw [← Finset.mul_sum, (completedPGM E n).sum_densityProb,
    (isDensityMatrix_tensorPow n (E.isDensityMatrix x)).trace_eq_one, Complex.one_re, mul_one]

end PosteriorDeficit

/-! ### Section 4.2: One-Block Posterior Localization (Theorem 4.1) -/

section OneBlockLocalization

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Signed interval residual `φ(t) = t - Π_{[a - r, a + r]}(t)` outside radius `r` around `a`. -/
private noncomputable def signedResidual (a r t : ℝ) : ℝ :=
  if a + r < t then t - (a + r)
  else if t < a - r then t - (a - r)
  else 0

/-- `signedResidual` is `1`-Lipschitz: `|φ(v) - φ(w)| ≤ |v - w|`. -/
private theorem abs_signedResidual_sub_le {a r : ℝ} (hr : 0 ≤ r) (v w : ℝ) :
    |signedResidual a r v - signedResidual a r w| ≤ |v - w| := by
  unfold signedResidual
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (v - w), neg_abs_le (v - w)]

/-- Recovery inequality (Eq. `eq:residual-recovery`):
`|v - w| ≤ 2 r + |φ(v) - φ(w)|`. -/
private theorem abs_sub_le_two_mul_add_signedResidual {a r : ℝ} (hr : 0 ≤ r) (v w : ℝ) :
    |v - w| ≤ 2 * r + |signedResidual a r v - signedResidual a r w| := by
  have hclamp : ∀ t : ℝ, |t - signedResidual a r t - a| ≤ r := by
    intro t
    unfold signedResidual
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hcl_diff : |(v - signedResidual a r v) - (w - signedResidual a r w)| ≤ 2 * r := by
    have h1 := hclamp v
    have h2 := hclamp w
    have h := abs_sub_le (v - signedResidual a r v) a (w - signedResidual a r w)
    rw [abs_sub_comm a] at h
    linarith
  have hsplit : v - w =
      ((v - signedResidual a r v) - (w - signedResidual a r w)) +
        (signedResidual a r v - signedResidual a r w) := by ring
  rw [hsplit]
  linarith [abs_add_le ((v - signedResidual a r v) - (w - signedResidual a r w))
    (signedResidual a r v - signedResidual a r w)]

/-- For an inlier `|θ - a| ≤ s`, `φ(θ) = 0` and `|φ(t) - φ(θ)| ≤ (|t - θ| - γ/2)_+`. -/
private theorem abs_signedResidual_inlier {a s γ θ : ℝ} (hγ : 0 < γ)
    (hin : |θ - a| ≤ s) (t : ℝ) :
    |signedResidual a (s + γ / 2) t - signedResidual a (s + γ / 2) θ| ≤
      max (|t - θ| - γ / 2) 0 := by
  have hθ0 : signedResidual a (s + γ / 2) θ = 0 := by
    unfold signedResidual
    have hab := abs_le.mp hin
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  rw [hθ0, sub_zero]
  unfold signedResidual
  have hab := abs_le.mp hin
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith)]
    refine le_trans ?_ (le_max_left _ _)
    linarith [le_abs_self (t - θ)]
  · rw [abs_of_neg (by linarith)]
    refine le_trans ?_ (le_max_left _ _)
    linarith [neg_abs_le (t - θ)]
  · rw [abs_zero]
    exact le_max_right _ _

/-- Theorem 4.1 (`thm:one-block-localization`): one-block contraction of the posterior
concentration deficit and direct tail bound for a single `n`-copy conditional PGM block. -/
theorem one_block_localization (E : FiniteEnsemble X ι) {n : ℕ} (hn : 1 ≤ n)
    {O : Matrix ι ι ℂ} (hO : IsObservable O) {s γ : ℝ} (hs : 0 ≤ s) (hγ : 0 < γ) :
    let u := (n : ℝ) * γ ^ 2
    (∑ y : X, E.weight y * posteriorDeficit (posteriorUpdate E n y) O (s + γ) ≤
      min (posteriorDeficit E O s)
        ((2 / u) * posteriorDeficit E O s + (8 / u) * Real.exp (-u / 2))) ∧
    ((have := Classical.decPred (fun xy : X × X ↦
        2 * (s + γ) < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)|)
      ∑ xy : X × X with
        2 * (s + γ) < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)|,
          E.weight xy.1 * (completedPGM E n).densityProb (tensorPow n (E.state xy.1)) xy.2) ≤
      (1 / (2 * u)) * posteriorDeficit E O s + (2 / u) * Real.exp (-u / 2)) := by
  classical
  intro u
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hupos : 0 < u := mul_pos hnpos (sq_pos_of_pos hγ)
  -- Step 1: Fix optimal center `a ∈ [0, 1]` and residual label `φ`
  obtain ⟨a, ha, hmin⟩ := posteriorDeficit_exists_min E O s
  let θ : X → ℝ := fun x ↦ expectVal O (E.state x)
  let φ : ℝ → ℝ := signedResidual a (s + γ / 2)
  have hθ_mem : ∀ x : X, θ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    expectVal_mem_Icc hO (E.isDensityMatrix x)
  -- Step 2: Bound the comparison risk of reporting `φ(K/n)` on `{O, I - O}^{⊗ n}`
  let N := productObservablePOVM n hO
  let zHat : (Fin n → Bool) → ℝ := fun ω ↦ φ ((binomialCount ω : ℝ) / n)
  have hcomp_x : ∀ x : X,
      ∑ ω : Fin n → Bool, N.densityProb (tensorPow n (E.state x)) ω * (φ (θ x) - zHat ω) ^ 2 ≤
        if |θ x - a| ≤ s then (1 / (n : ℝ)) * Real.exp (-u / 2) else 1 / (4 * (n : ℝ)) := by
    intro x
    have hbridge :
        ∑ ω : Fin n → Bool, N.densityProb (tensorPow n (E.state x)) ω * (φ (θ x) - zHat ω) ^ 2 =
        binomialExpect n (θ x) (fun k ↦ (φ (θ x) - φ ((k : ℝ) / n)) ^ 2) := by
      rw [← binomialExpect_eq_sum_pi_coin n (hθ_mem x)]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [productObservablePOVM_densityProb_eq_pi_coin n hO (E.isDensityMatrix x) ω]
    rw [hbridge]
    split_ifs with hin
    · have hpt : ∀ k : ℕ, (φ (θ x) - φ ((k : ℝ) / n)) ^ 2 ≤
          (max (|(k : ℝ) / n - θ x| - γ / 2) 0) ^ 2 := by
        intro k
        have hab := abs_signedResidual_inlier hγ hin ((k : ℝ) / n)
        rw [← sq_abs (φ (θ x) - φ ((k : ℝ) / n)), abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hmono :
          binomialExpect n (θ x) (fun k ↦ (φ (θ x) - φ ((k : ℝ) / n)) ^ 2) ≤
          binomialExpect n (θ x) (fun k ↦ (max (|(k : ℝ) / n - θ x| - γ / 2) 0) ^ 2) :=
        binomialExpect_mono (hθ_mem x) fun k _ ↦ hpt k
      refine hmono.trans ?_
      simpa only [u, neg_mul] using binomial_shifted_tail_sq_le hn (hθ_mem x) hγ
    · have hpt : ∀ k : ℕ, (φ (θ x) - φ ((k : ℝ) / n)) ^ 2 ≤ ((k : ℝ) / n - θ x) ^ 2 := by
        intro k
        have hlip := abs_signedResidual_sub_le (a := a) (show 0 ≤ s + γ / 2 by linarith)
          (θ x) ((k : ℝ) / n)
        rw [← sq_abs (φ (θ x) - φ ((k : ℝ) / n)), ← sq_abs ((k : ℝ) / n - θ x),
          abs_sub_comm ((k : ℝ) / n) (θ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have hmono :
          binomialExpect n (θ x) (fun k ↦ (φ (θ x) - φ ((k : ℝ) / n)) ^ 2) ≤
          binomialExpect n (θ x) (fun k ↦ ((k : ℝ) / n - θ x) ^ 2) :=
        binomialExpect_mono (hθ_mem x) fun k _ ↦ hpt k
      exact hmono.trans (binomial_variance_le hn (hθ_mem x))
  have hcomp_tot :
      ∑ x : X, ∑ ω : Fin n → Bool,
        E.weight x * N.densityProb (tensorPow n (E.state x)) ω * (φ (θ x) - zHat ω) ^ 2 ≤
      (1 - posteriorDeficit E O s) / (n : ℝ) * Real.exp (-u / 2) +
        posteriorDeficit E O s / (4 * (n : ℝ)) := by
    have h1 :
        ∑ x : X, ∑ ω : Fin n → Bool,
          E.weight x * N.densityProb (tensorPow n (E.state x)) ω * (φ (θ x) - zHat ω) ^ 2 ≤
        ∑ x : X, E.weight x *
          (if |θ x - a| ≤ s then (1 / (n : ℝ)) * Real.exp (-u / 2) else 1 / (4 * (n : ℝ))) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hpull :
          ∑ ω : Fin n → Bool,
            E.weight x * N.densityProb (tensorPow n (E.state x)) ω * (φ (θ x) - zHat ω) ^ 2 =
          E.weight x * ∑ ω : Fin n → Bool,
            N.densityProb (tensorPow n (E.state x)) ω * (φ (θ x) - zHat ω) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [hpull]
      exact mul_le_mul_of_nonneg_left (hcomp_x x) (E.weight_nonneg x)
    refine h1.trans_eq ?_
    have hsplit :
        ∑ x : X, E.weight x *
          (if |θ x - a| ≤ s then (1 / (n : ℝ)) * Real.exp (-u / 2) else 1 / (4 * (n : ℝ))) =
        (∑ x with |θ x - a| ≤ s, E.weight x) * ((1 / (n : ℝ)) * Real.exp (-u / 2)) +
        (∑ x with s < |θ x - a|, E.weight x) * (1 / (4 * (n : ℝ))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : |θ x - a| ≤ s
      · have hnot : ¬ s < |θ x - a| := not_lt.mpr hx
        simp [hx, hnot]
      · have hgt : s < |θ x - a| := lt_of_not_ge hx
        simp [hx, hgt]
    rw [hsplit]
    have hout : ∑ x with s < |θ x - a|, E.weight x = posteriorDeficit E O s := by
      rw [hmin, intervalOutsideMass]
    have hin : ∑ x with |θ x - a| ≤ s, E.weight x = 1 - posteriorDeficit E O s := by
      have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset X))
        (p := fun x : X ↦ |θ x - a| ≤ s) E.weight
      rw [E.sum_weight] at htot
      have hfilt : Finset.univ.filter (fun x : X ↦ ¬ |θ x - a| ≤ s) =
          Finset.univ.filter (fun x : X ↦ s < |θ x - a|) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rw [hfilt, hout] at htot
      linarith
    rw [hin, hout]
    ring
  -- Step 3: Apply the factor-two theorem (Theorem 2.4) to `φ ∘ θ`
  have hpgm_risk :
      ∑ x : X, ∑ y : X,
        E.weight x * (completedPGM E n).densityProb (tensorPow n (E.state x)) y *
          (φ (θ x) - φ (θ y)) ^ 2 ≤
      2 * (1 - posteriorDeficit E O s) / (n : ℝ) * Real.exp (-u / 2) +
        posteriorDeficit E O s / (2 * (n : ℝ)) := by
    have hft := factor_two_tensorPow E n (fun x ↦ φ (θ x)) N zHat
    refine hft.trans ?_
    have hmul2 := mul_le_mul_of_nonneg_left hcomp_tot (by norm_num : (0 : ℝ) ≤ 2)
    refine hmul2.trans_eq ?_
    ring
  -- Step 4: Bound `R_{s + γ}(q^y; O)` for each outcome `y` (Eq. `eq:deficit-from-residual-risk`)
  have hdef_y : ∀ y : X,
      posteriorDeficit (posteriorUpdate E n y) O (s + γ) ≤
        (4 / γ ^ 2) * ∑ x : X, (posteriorUpdate E n y).weight x * (φ (θ x) - φ (θ y)) ^ 2 := by
    intro y
    let Ay : Finset X := Finset.univ.filter (fun x : X ↦ |φ (θ x) - φ (θ y)| < γ / 2)
    have hAy_bound : posteriorDeficit (posteriorUpdate E n y) O (s + γ) ≤
        ∑ x ∈ Ayᶜ, (posteriorUpdate E n y).weight x := by
      by_cases hne : Ay.Nonempty
      · let m1 := Ay.inf' hne θ
        let m2 := Ay.sup' hne θ
        obtain ⟨x1, hx1, hm1⟩ := Finset.exists_mem_eq_inf' hne θ
        obtain ⟨x2, hx2, hm2⟩ := Finset.exists_mem_eq_sup' hne θ
        have hmid_mem : (m1 + m2) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
          have h1 := hθ_mem x1
          have h2 := hθ_mem x2
          constructor <;> linarith [hm1, hm2, h1.1, h1.2, h2.1, h2.2]
        have hdiam : m2 - m1 ≤ 2 * (s + γ) := by
          have h1 : |φ (θ x1) - φ (θ y)| < γ / 2 := (Finset.mem_filter.mp hx1).2
          have h2 : |φ (θ x2) - φ (θ y)| < γ / 2 := (Finset.mem_filter.mp hx2).2
          have hφdiff : |φ (θ x2) - φ (θ x1)| < γ := by
            have htri : |φ (θ x2) - φ (θ x1)| ≤
                |φ (θ x2) - φ (θ y)| + |φ (θ x1) - φ (θ y)| := by
              rw [abs_sub_comm (φ (θ x1)) (φ (θ y))]
              simpa [sub_add_sub_cancel] using abs_add_le (φ (θ x2) - φ (θ y)) (φ (θ y) - φ (θ x1))
            linarith
          have hrec := abs_sub_le_two_mul_add_signedResidual (a := a)
            (show 0 ≤ s + γ / 2 by linarith) (θ x2) (θ x1)
          have hle : m2 - m1 ≤ |θ x2 - θ x1| := by
            dsimp only [m1, m2]
            rw [hm2, hm1]
            exact le_abs_self _
          linarith
        refine (posteriorDeficit_le _ O (s + γ) hmid_mem).trans ?_
        rw [intervalOutsideMass]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun x _ _ ↦ (posteriorUpdate E n y).weight_nonneg x)
        intro x hx
        rw [Finset.mem_compl]
        intro hxAy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, posteriorUpdate_state] at hx
        have hlo : m1 ≤ θ x := Finset.inf'_le θ hxAy
        have hhi : θ x ≤ m2 := Finset.le_sup' θ hxAy
        have hab : |θ x - (m1 + m2) / 2| ≤ s + γ := by
          rw [abs_le]
          constructor <;> linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.compl_empty, (posteriorUpdate E n y).sum_weight]
        exact posteriorDeficit_le_one _ O (s + γ)
    refine hAy_bound.trans ?_
    rw [Finset.mul_sum]
    have hsub : ∑ x ∈ Ayᶜ, (posteriorUpdate E n y).weight x ≤
        ∑ x ∈ Ayᶜ, (4 / γ ^ 2) * ((posteriorUpdate E n y).weight x * (φ (θ x) - φ (θ y)) ^ 2) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [Finset.mem_compl, Finset.mem_filter] at hx
      have hge : γ / 2 ≤ |φ (θ x) - φ (θ y)| := not_lt.mp (fun h ↦ hx ⟨Finset.mem_univ x, h⟩)
      have hsq : γ ^ 2 / 4 ≤ (φ (θ x) - φ (θ y)) ^ 2 := by
        rw [← sq_abs (φ (θ x) - φ (θ y))]
        have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ γ / 2) hge 2
        linarith [show (γ / 2) ^ 2 = γ ^ 2 / 4 by ring]
      have h1 : 1 ≤ (4 / γ ^ 2) * (φ (θ x) - φ (θ y)) ^ 2 := by
        have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
        rw [show (4 / γ ^ 2) * (φ (θ x) - φ (θ y)) ^ 2 =
          4 * (φ (θ x) - φ (θ y)) ^ 2 / γ ^ 2 by ring, one_le_div hγ2]
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 ((posteriorUpdate E n y).weight_nonneg x)
      linarith [show (posteriorUpdate E n y).weight x *
        ((4 / γ ^ 2) * (φ (θ x) - φ (θ y)) ^ 2) =
        (4 / γ ^ 2) * ((posteriorUpdate E n y).weight x * (φ (θ x) - φ (θ y)) ^ 2) by ring]
    exact hsub.trans (Finset.sum_le_univ_sum_of_nonneg fun x ↦ by
      exact mul_nonneg (by positivity)
        (mul_nonneg ((posteriorUpdate E n y).weight_nonneg x) (sq_nonneg _)))
  -- Step 5: Assemble both inequalities of Theorem 4.1
  constructor
  · rw [le_min_iff]
    constructor
    · refine (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (posteriorDeficit_anti _ O (show s ≤ s + γ by linarith)) (E.weight_nonneg y)).trans ?_
      exact posteriorDeficit_supermartingale E n O s
    · have havg :
          ∑ y : X, E.weight y * posteriorDeficit (posteriorUpdate E n y) O (s + γ) ≤
          (4 / γ ^ 2) * ∑ x : X, ∑ y : X,
            E.weight x * (completedPGM E n).densityProb (tensorPow n (E.state x)) y *
              (φ (θ x) - φ (θ y)) ^ 2 := by
        have h1 :
            ∑ y : X, E.weight y * posteriorDeficit (posteriorUpdate E n y) O (s + γ) ≤
            ∑ y : X, E.weight y *
              ((4 / γ ^ 2) * ∑ x : X, (posteriorUpdate E n y).weight x * (φ (θ x) - φ (θ y)) ^ 2) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hdef_y y) (E.weight_nonneg y)
        refine h1.trans_eq ?_
        have h2 :
            ∑ y : X, E.weight y *
              ((4 / γ ^ 2) * ∑ x : X, (posteriorUpdate E n y).weight x * (φ (θ x) - φ (θ y)) ^ 2) =
            (4 / γ ^ 2) * ∑ y : X, ∑ x : X,
              E.weight y * (posteriorUpdate E n y).weight x * (φ (θ x) - φ (θ y)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← mul_assoc, mul_comm (E.weight y) (4 / γ ^ 2), mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [h2, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [posteriorUpdate_weight_mul]
      refine havg.trans ?_
      have hmul := mul_le_mul_of_nonneg_left hpgm_risk (by positivity : (0 : ℝ) ≤ 4 / γ ^ 2)
      refine hmul.trans ?_
      have hnnR : 0 ≤ posteriorDeficit E O s := posteriorDeficit_nonneg E O s
      have h1m : 1 - posteriorDeficit E O s ≤ 1 := by linarith
      have halg :
          (4 / γ ^ 2) * (2 * (1 - posteriorDeficit E O s) / (n : ℝ) * Real.exp (-u / 2) +
            posteriorDeficit E O s / (2 * (n : ℝ))) =
          (2 / u) * posteriorDeficit E O s +
            (1 - posteriorDeficit E O s) * ((8 / u) * Real.exp (-u / 2)) := by
        dsimp only [u]
        field_simp [hγ.ne', hnpos.ne']
        ring
      rw [halg]
      have hexp_nn : 0 ≤ (8 / u) * Real.exp (-u / 2) := by positivity
      linarith [mul_le_mul_of_nonneg_right h1m hexp_nn]
  · -- Direct tail bound (Eq. `eq:one-block-direct-tail`)
    have hmarkov :
        (∑ xy : X × X with 2 * (s + γ) < |θ xy.1 - θ xy.2|,
            E.weight xy.1 * (completedPGM E n).densityProb (tensorPow n (E.state xy.1)) xy.2) ≤
        (1 / γ ^ 2) * ∑ x : X, ∑ y : X,
            E.weight x * (completedPGM E n).densityProb (tensorPow n (E.state x)) y *
              (φ (θ x) - φ (θ y)) ^ 2 := by
      rw [← Fintype.sum_prod_type', Finset.mul_sum]
      have h1 :
          (∑ xy : X × X with 2 * (s + γ) < |θ xy.1 - θ xy.2|,
              E.weight xy.1 * (completedPGM E n).densityProb (tensorPow n (E.state xy.1)) xy.2) ≤
          ∑ xy : X × X with 2 * (s + γ) < |θ xy.1 - θ xy.2|,
              (1 / γ ^ 2) * (E.weight xy.1 *
                (completedPGM E n).densityProb (tensorPow n (E.state xy.1)) xy.2 *
                (φ (θ xy.1) - φ (θ xy.2)) ^ 2) := by
        refine Finset.sum_le_sum fun xy hxy ↦ ?_
        have hgt : 2 * (s + γ) < |θ xy.1 - θ xy.2| := (Finset.mem_filter.mp hxy).2
        have hrec := abs_sub_le_two_mul_add_signedResidual (a := a)
          (show 0 ≤ s + γ / 2 by linarith) (θ xy.1) (θ xy.2)
        have hφgt : γ < |φ (θ xy.1) - φ (θ xy.2)| := by linarith
        have hsq : γ ^ 2 ≤ (φ (θ xy.1) - φ (θ xy.2)) ^ 2 := by
          rw [← sq_abs (φ (θ xy.1) - φ (θ xy.2))]
          exact pow_le_pow_left₀ hγ.le hφgt.le 2
        have hge1 : 1 ≤ (1 / γ ^ 2) * (φ (θ xy.1) - φ (θ xy.2)) ^ 2 := by
          rw [one_div_mul_eq_div, one_le_div (sq_pos_of_pos hγ)]
          exact hsq
        have hwt_nn : 0 ≤ E.weight xy.1 *
            (completedPGM E n).densityProb (tensorPow n (E.state xy.1)) xy.2 :=
          mul_nonneg (E.weight_nonneg xy.1) ((completedPGM E n).densityProb_nonneg
            (posSemidef_tensorPow n (E.isDensityMatrix xy.1).posSemidef) xy.2)
        have hmul := mul_le_mul_of_nonneg_left hge1 hwt_nn
        linarith [show E.weight xy.1 *
            (completedPGM E n).densityProb (tensorPow n (E.state xy.1)) xy.2 *
            ((1 / γ ^ 2) * (φ (θ xy.1) - φ (θ xy.2)) ^ 2) =
            (1 / γ ^ 2) * (E.weight xy.1 *
              (completedPGM E n).densityProb (tensorPow n (E.state xy.1)) xy.2 *
              (φ (θ xy.1) - φ (θ xy.2)) ^ 2) by ring]
      refine h1.trans (Finset.sum_le_univ_sum_of_nonneg fun xy ↦ ?_)
      have hwt_nn : 0 ≤ E.weight xy.1 *
          (completedPGM E n).densityProb (tensorPow n (E.state xy.1)) xy.2 :=
        mul_nonneg (E.weight_nonneg xy.1) ((completedPGM E n).densityProb_nonneg
          (posSemidef_tensorPow n (E.isDensityMatrix xy.1).posSemidef) xy.2)
      exact mul_nonneg (by positivity) (mul_nonneg hwt_nn (sq_nonneg _))
    refine hmarkov.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hpgm_risk (by positivity : (0 : ℝ) ≤ 1 / γ ^ 2)
    refine hmul.trans ?_
    have hnnR : 0 ≤ posteriorDeficit E O s := posteriorDeficit_nonneg E O s
    have h1m : 1 - posteriorDeficit E O s ≤ 1 := by linarith
    have halg :
        (1 / γ ^ 2) * (2 * (1 - posteriorDeficit E O s) / (n : ℝ) * Real.exp (-u / 2) +
          posteriorDeficit E O s / (2 * (n : ℝ))) =
        (1 / (2 * u)) * posteriorDeficit E O s +
          (1 - posteriorDeficit E O s) * ((2 / u) * Real.exp (-u / 2)) := by
      dsimp only [u]
      field_simp [hγ.ne', hnpos.ne']
      ring
    rw [halg]
    have hexp_nn : 0 ≤ (2 / u) * Real.exp (-u / 2) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1m hexp_nn]

end OneBlockLocalization

/-! ### Section 4.3: Iteration and Simultaneous Concentration (Theorem 4.3 & Corollary 4.4) -/

section HighConfidence

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Parameter `u₀ = max{8, 2 log(16 / τ)}` (Eq. `eq:high-confidence-u-r`). -/
noncomputable def highConfU0 (τ : ℝ) : ℝ :=
  max 8 (2 * Real.log (16 / τ))

/-- Round count `r = ⌈log(2 / τ) / log(u₀ / 2)⌉` (Eq. `eq:high-confidence-u-r`). -/
noncomputable def highConfRounds (τ : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 / τ) / Real.log (highConfU0 τ / 2))

/-- Per-round radius increment `γ = η / (2 r)` (Eq. `eq:high-confidence-delta-n`). -/
noncomputable def highConfGamma (η τ : ℝ) : ℝ :=
  η / (2 * (highConfRounds τ : ℝ))

/-- Per-round block size `n = ⌈4 u₀ r² / η²⌉` (Eq. `eq:high-confidence-delta-n`). -/
noncomputable def highConfBlockSize (η τ : ℝ) : ℕ :=
  Nat.ceil (4 * highConfU0 τ * (highConfRounds τ : ℝ) ^ 2 / η ^ 2)

/-- For `τ ∈ (0, 1)`, `highConfRounds τ ≥ 1`. -/
theorem one_le_highConfRounds {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    1 ≤ highConfRounds τ := by
  have hu8 : (8 : ℝ) ≤ highConfU0 τ := le_max_left _ _
  have hlog_num : 0 < Real.log (2 / τ) := Real.log_pos (by rw [one_lt_div hτ0]; linarith)
  have hlog_den : 0 < Real.log (highConfU0 τ / 2) := Real.log_pos (by linarith)
  have hpos : 0 < Real.log (2 / τ) / Real.log (highConfU0 τ / 2) := div_pos hlog_num hlog_den
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'

/-- For `η ∈ (0, 1]` and `τ ∈ (0, 1)`, `highConfBlockSize η τ ≥ 1`. -/
theorem one_le_highConfBlockSize {η τ : ℝ} (hη0 : 0 < η) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    1 ≤ highConfBlockSize η τ := by
  have hr : (1 : ℝ) ≤ (highConfRounds τ : ℝ) := by exact_mod_cast one_le_highConfRounds hτ0 hτ1
  have hu8 : (8 : ℝ) ≤ highConfU0 τ := le_max_left _ _
  have hpos : 0 < 4 * highConfU0 τ * (highConfRounds τ : ℝ) ^ 2 / η ^ 2 := by positivity
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'

/-- Iterated localization recurrence (Eqs. `eq:localization-recurrence-solution`,
`eq:iterated-scalar-tail`) for any `r, n ≥ 1` and `γ > 0` with `u = n γ² > 2`. -/
theorem iterated_scalar_tail (E : FiniteEnsemble X ι) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {O : Matrix ι ι ℂ} (hO : IsObservable O) {γ : ℝ} (hγ : 0 < γ)
    (hu2 : 2 < (n : ℝ) * γ ^ 2) :
    let u := (n : ℝ) * γ ^ 2
    let α := (8 / u) * Real.exp (-u / 2)
    let β := 2 / u
    (have := Classical.decPred (fun xy : X × X ↦
        2 * (r : ℝ) * γ < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)|)
      ∑ xy : X × X with
        2 * (r : ℝ) * γ < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)|,
          E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2) ≤
      β ^ r + α / (1 - β) := by
  classical
  intro u α β
  have hupos : 0 < u := by linarith
  have hβpos : 0 < β := div_pos (by norm_num) hupos
  have hβlt1 : β < 1 := by
    rw [show β = 2 / u from rfl, div_lt_one hupos]
    exact hu2
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβlt1
  have hαnn : 0 ≤ α := by positivity
  -- Define `A t = 𝔼[R_{t γ}(q^{H_t}; O)]`
  let A : ℕ → ℝ := fun t ↦
    ∑ h : Fin t → X, seqMargHistProb E n t h * posteriorDeficit (seqPosterior E n t h) O (t * γ)
  have hA_step : ∀ t : ℕ, A (t + 1) ≤ α + β * A t := by
    intro t
    have heq := (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ X)).sum_comp
      (fun h : Fin (t + 1) → X ↦
        seqMargHistProb E n (t + 1) h *
          posteriorDeficit (seqPosterior E n (t + 1) h) O (((t + 1 : ℕ) : ℝ) * γ))
    change ∑ h : Fin (t + 1) → X, _ ≤ _
    rw [← heq]
    change ∑ p : X × (Fin t → X),
        seqMargHistProb E n (t + 1) (Fin.snoc p.2 p.1) *
          posteriorDeficit (seqPosterior E n (t + 1) (Fin.snoc p.2 p.1)) O
            (((t + 1 : ℕ) : ℝ) * γ) ≤ _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ h : Fin t → X,
        ∑ y : X, seqMargHistProb E n (t + 1) (Fin.snoc h y) *
            posteriorDeficit (seqPosterior E n (t + 1) (Fin.snoc h y)) O (((t + 1 : ℕ) : ℝ) * γ) ≤
        seqMargHistProb E n t h *
          (β * posteriorDeficit (seqPosterior E n t h) O ((t : ℝ) * γ) + α) := by
      intro h
      have hrew : ∀ y : X,
          seqMargHistProb E n (t + 1) (Fin.snoc h y) *
            posteriorDeficit (seqPosterior E n (t + 1) (Fin.snoc h y)) O (((t + 1 : ℕ) : ℝ) * γ) =
          seqMargHistProb E n t h * ((seqPosterior E n t h).weight y *
            posteriorDeficit (posteriorUpdate (seqPosterior E n t h) n y) O ((t : ℝ) * γ + γ)) := by
        intro y
        rw [seqMargHistProb_snoc, seqPosterior_snoc, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          mul_assoc]
      simp_rw [hrew, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (seqMargHistProb_nonneg E n t h)
      have hloc := (one_block_localization (seqPosterior E n t h) hn hO
        (show 0 ≤ (t : ℝ) * γ by positivity) hγ).1
      exact hloc.trans (min_le_right _ _)
    refine (Finset.sum_le_sum fun h _ ↦ hinner h).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_seqMargHistProb, one_mul]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  have hA_bound : ∀ t : ℕ, A t ≤ β ^ t + α * (1 - β ^ t) / (1 - β) := by
    intro t
    induction t with
    | zero =>
      simp only [A, pow_zero, sub_self, mul_zero, zero_div, add_zero, Nat.cast_zero, zero_mul]
      have h1 : ∑ h : Fin 0 → X,
          seqMargHistProb E n 0 h * posteriorDeficit (seqPosterior E n 0 h) O 0 ≤
          ∑ h : Fin 0 → X, seqMargHistProb E n 0 h * 1 :=
        Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
          (posteriorDeficit_le_one _ O 0) (seqMargHistProb_nonneg E n 0 h)
      simpa only [mul_one, sum_seqMargHistProb] using h1
    | succ t ih =>
      refine (hA_step t).trans ?_
      have hmul := mul_le_mul_of_nonneg_left ih hβpos.le
      refine (add_le_add_right hmul α).trans_eq ?_
      field_simp [h1mβ.ne']
      ring
  -- Last block: apply direct tail bound conditioned on `H_{r-1}`
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  have hlast_eq :
      (∑ xy : X × X with
          2 * ((k + 1 : ℕ) : ℝ) * γ < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)|,
        E.weight xy.1 * seqFinalProb E n (k + 1) hr xy.1 xy.2) =
      ∑ h : Fin k → X, seqMargHistProb E n k h *
        (∑ xy : X × X with
            2 * ((k : ℝ) * γ + γ) <
              |expectVal O ((seqPosterior E n k h).state xy.1) -
                expectVal O ((seqPosterior E n k h).state xy.2)|,
          (seqPosterior E n k h).weight xy.1 *
            (completedPGM (seqPosterior E n k h) n).densityProb
              (tensorPow n ((seqPosterior E n k h).state xy.1)) xy.2) := by
    have hpred : ∀ xy : X × X,
        2 * ((k + 1 : ℕ) : ℝ) * γ < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)| ↔
        2 * ((k : ℝ) * γ + γ) < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)| := by
      intro xy
      rw [Nat.cast_add, Nat.cast_one]
      ring_nf
    have hfinal : ∀ x y : X,
        seqFinalProb E n (k + 1) hr x y =
        ∑ h : Fin k → X, seqHistProb E n (k + 1) x (Fin.snoc h y) :=
      fun x y ↦ seqFinalProb_succ E n k hr x y
    simp_rw [hfinal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    refine Finset.sum_congr ?_ fun xy _ ↦ ?_
    · ext xy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, seqPosterior_state, hpred]
    · rw [seqHistProb_snoc, ← mul_assoc, seqHistProb_bayes, mul_assoc, seqCondPGM_eq,
        seqPosterior_state]
  rw [hlast_eq]
  have hlast_le :
      ∑ h : Fin k → X, seqMargHistProb E n k h *
        (∑ xy : X × X with
            2 * ((k : ℝ) * γ + γ) <
              |expectVal O ((seqPosterior E n k h).state xy.1) -
                expectVal O ((seqPosterior E n k h).state xy.2)|,
          (seqPosterior E n k h).weight xy.1 *
            (completedPGM (seqPosterior E n k h) n).densityProb
              (tensorPow n ((seqPosterior E n k h).state xy.1)) xy.2) ≤
      ∑ h : Fin k → X, seqMargHistProb E n k h *
        (β * posteriorDeficit (seqPosterior E n k h) O ((k : ℝ) * γ) + α) := by
    refine Finset.sum_le_sum fun h _ ↦
      mul_le_mul_of_nonneg_left ?_ (seqMargHistProb_nonneg E n k h)
    have hdir := (one_block_localization (seqPosterior E n k h) hn hO
      (show 0 ≤ (k : ℝ) * γ by positivity) hγ).2
    refine hdir.trans ?_
    have hRnn := posteriorDeficit_nonneg (seqPosterior E n k h) O ((k : ℝ) * γ)
    have h1 : 1 / (2 * u) ≤ β := by
      dsimp only [β]
      rw [div_le_div_iff₀ (by positivity) hupos]
      linarith
    have h2 : 2 / u ≤ 8 / u := div_le_div_of_nonneg_right (by norm_num) hupos.le
    have h3 := mul_le_mul_of_nonneg_right h1 hRnn
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-u / 2))
    dsimp only [α]
    linarith
  refine hlast_le.trans ?_
  have hrew :
      ∑ h : Fin k → X, seqMargHistProb E n k h *
        (β * posteriorDeficit (seqPosterior E n k h) O ((k : ℝ) * γ) + α) =
      α + β * A k := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_seqMargHistProb, one_mul]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hrew]
  have hAk := hA_bound k
  have hstep : α + β * A k ≤ β ^ (k + 1) + α * (1 - β ^ (k + 1)) / (1 - β) := by
    have hmul := mul_le_mul_of_nonneg_left hAk hβpos.le
    refine (add_le_add_right hmul α).trans_eq ?_
    field_simp [h1mβ.ne']
    ring
  refine hstep.trans ?_
  have h1m : 1 - β ^ (k + 1) ≤ 1 := by linarith [pow_nonneg hβpos.le (k + 1)]
  have hdiv : α * (1 - β ^ (k + 1)) / (1 - β) ≤ α / (1 - β) := by
    refine div_le_div_of_nonneg_right ?_ h1mβ.le
    nlinarith
  linarith

/-- Theorem 4.3 (`thm:finite-prior-high-confidence`): single-observable high-confidence
estimation via the `r`-round sequential posterior PGM. -/
theorem finite_prior_high_confidence (E : FiniteEnsemble X ι)
    {O : Matrix ι ι ℂ} (hO : IsObservable O)
    {η τ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let r := highConfRounds τ
    let n := highConfBlockSize η τ
    (have := Classical.decPred (fun xy : X × X ↦
        η < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)|)
      ∑ xy : X × X with η < |expectVal O (E.state xy.1) - expectVal O (E.state xy.2)|,
        E.weight xy.1 * seqFinalProb E n r (one_le_highConfRounds hτ0 hτ1) xy.1 xy.2) ≤ τ := by
  classical
  intro r n
  have hr : 1 ≤ r := one_le_highConfRounds hτ0 hτ1
  have hn : 1 ≤ n := one_le_highConfBlockSize hη0 hτ0 hτ1
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let u₀ := highConfU0 τ
  let γ := highConfGamma η τ
  have hu0_ge8 : (8 : ℝ) ≤ u₀ := le_max_left _ _
  have hu0_ge_log : 2 * Real.log (16 / τ) ≤ u₀ := le_max_right _ _
  have hγpos : 0 < γ := div_pos hη0 (by positivity)
  have h2rγ : 2 * (r : ℝ) * γ = η := by
    dsimp only [γ, highConfGamma, r]
    have hrne : (highConfRounds τ : ℝ) ≠ 0 := hrpos.ne'
    field_simp [hrne]
  have hu_ge_u0 : u₀ ≤ (n : ℝ) * γ ^ 2 := by
    have hceil : 4 * u₀ * (r : ℝ) ^ 2 / η ^ 2 ≤ (n : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg γ)
    refine le_trans (le_of_eq ?_) hmul
    dsimp only [γ, highConfGamma, r]
    have hrne : (highConfRounds τ : ℝ) ≠ 0 := hrpos.ne'
    field_simp [hrne, hη0.ne']
    norm_num
  have hu2 : 2 < (n : ℝ) * γ ^ 2 := by linarith
  have hiter := iterated_scalar_tail E hn hr hO hγpos hu2
  simp only [h2rγ] at hiter
  refine hiter.trans ?_
  set u := (n : ℝ) * γ ^ 2
  have hupos : 0 < u := by linarith
  have hu0pos : 0 < u₀ := by linarith
  have hβ_le : 2 / u ≤ 2 / u₀ := div_le_div_of_nonneg_left (by norm_num) hu0pos hu_ge_u0
  have hβ_le_quarter : 2 / u ≤ 1 / 4 := hβ_le.trans (by
    rw [div_le_div_iff₀ hu0pos (by norm_num : (0 : ℝ) < 4)]
    linarith)
  -- Bound `β^r ≤ τ / 2`
  have hβr : (2 / u) ^ r ≤ τ / 2 := by
    have h1 : (2 / u) ^ r ≤ (2 / u₀) ^ r := pow_le_pow_left₀ (by positivity) hβ_le r
    have hlog_u0 : 0 < Real.log (u₀ / 2) := Real.log_pos (by linarith)
    have hr_ge : Real.log (2 / τ) / Real.log (u₀ / 2) ≤ (r : ℝ) := Nat.le_ceil _
    have hmul : Real.log (2 / τ) ≤ (r : ℝ) * Real.log (u₀ / 2) :=
      (div_le_iff₀ hlog_u0).mp hr_ge
    have hexp : (2 / u₀) ^ r = Real.exp (-((r : ℝ) * Real.log (u₀ / 2))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      congr 1
      have hinv : 2 / u₀ = (u₀ / 2)⁻¹ := by field_simp [hu0pos.ne']
      rw [hinv, Real.log_inv]
      ring
    refine h1.trans ?_
    rw [hexp]
    have hle_exp : Real.exp (-((r : ℝ) * Real.log (u₀ / 2))) ≤ Real.exp (-Real.log (2 / τ)) :=
      Real.exp_le_exp.mpr (by linarith)
    refine hle_exp.trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  -- Bound `α / (1 - β) ≤ τ / 12`
  have hα_bound : (8 / u * Real.exp (-u / 2)) / (1 - 2 / u) ≤ τ / 12 := by
    have h1 : 8 / u * Real.exp (-u / 2) ≤ 8 / u₀ * Real.exp (-u₀ / 2) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hu0pos hu_ge_u0)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
    have h2 : (3 / 4 : ℝ) ≤ 1 - 2 / u := by linarith
    have h3 : (8 / u * Real.exp (-u / 2)) / (1 - 2 / u) ≤
        (8 / u₀ * Real.exp (-u₀ / 2)) / (3 / 4) :=
      div_le_div₀ (by positivity) h1 (by norm_num) h2
    have h4 : Real.exp (-u₀ / 2) ≤ τ / 16 := by
      have hexp : Real.exp (-u₀ / 2) ≤ Real.exp (-Real.log (16 / τ)) :=
        Real.exp_le_exp.mpr (by linarith)
      refine hexp.trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have h5 : (8 / u₀ * Real.exp (-u₀ / 2)) / (3 / 4) ≤ (8 / 8 * (τ / 16)) / (3 / 4) := by
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu0_ge8) h4
        (Real.exp_nonneg _) (by norm_num)
    refine h3.trans (h5.trans ?_)
    linarith
  have _ := hη1
  linarith

/-- Elementary numeric bound `e^e < 16` (so `e < log 16` and `1 < log(log 16)`). -/
theorem exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < 16 := by
  have he1 : Real.exp 1 < (2.7183 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hstep : Real.exp (Real.exp 1) < Real.exp 2.7183 := Real.exp_lt_exp.mpr he1
  have hle : Real.exp (2.7183 : ℝ) ≤ Real.exp 2.72 := Real.exp_le_exp.mpr (by norm_num)
  have hexp272 : Real.exp (2.72 : ℝ) = Real.exp 1 ^ 2 * (Real.exp (0.09 : ℝ)) ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have h009 : Real.exp (0.09 : ℝ) ≤ (1 - 0.09)⁻¹ := by
    have := Real.add_one_le_exp (-(0.09 : ℝ))
    rw [Real.exp_neg] at this
    have hpos : (0 : ℝ) < 1 - 0.09 := by norm_num
    have hinv := inv_anti₀ hpos (by linarith : 1 - 0.09 ≤ (Real.exp 0.09)⁻¹)
    rwa [inv_inv] at hinv
  have hpow8 : (Real.exp (0.09 : ℝ)) ^ 8 ≤ ((1 - 0.09 : ℝ)⁻¹) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h009 8
  have hsq : Real.exp 1 ^ 2 < (2.7183 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
  have hprod : Real.exp 1 ^ 2 * (Real.exp (0.09 : ℝ)) ^ 8 <
      (2.7183 : ℝ) ^ 2 * ((1 - 0.09 : ℝ)⁻¹) ^ 8 := by
    have h1 := mul_lt_mul_of_pos_right hsq (pow_pos (Real.exp_pos (0.09 : ℝ)) 8)
    have h2 := mul_le_mul_of_nonneg_left hpow8 (by positivity : (0 : ℝ) ≤ (2.7183 : ℝ) ^ 2)
    exact lt_of_lt_of_le h1 h2
  have hnum : (2.7183 : ℝ) ^ 2 * ((1 - 0.09 : ℝ)⁻¹) ^ 8 < 16 := by norm_num
  linarith

/-- Explicit polylogarithmic copy count bound for the parameter schedule of Theorem 4.3
evaluated at `τ = δ / M` (Eq. `eq:finite-prior-polylog-copies`). -/
theorem highConf_copy_bound {M : ℕ} (hM : 1 ≤ M) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := Real.log (16 * (M : ℝ) / δ)
    ((highConfRounds (δ / M) * highConfBlockSize ε (δ / M) : ℕ) : ℝ) ≤
      (192 / ε ^ 2) * L ^ 4 / (Real.log L) ^ 3 := by
  intro L
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hτ0 : 0 < δ / M := div_pos hδ0 hMpos
  have hτ1 : δ / M < 1 := by
    rw [div_lt_one hMpos]
    linarith
  -- Step 1: Elementary lower bounds on `L = log(16 M / δ)`
  have h16_lt : (16 : ℝ) < 16 * (M : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith
  have hL_gt_exp : Real.exp 1 < L := by
    have hlog16 : Real.exp 1 < Real.log 16 := by
      have hlog := Real.log_lt_log (Real.exp_pos _) exp_exp_one_lt_sixteen
      rwa [Real.log_exp] at hlog
    exact hlog16.trans (Real.log_lt_log (by norm_num) h16_lt)
  have hL_gt_27 : (2.7 : ℝ) < L := by linarith [Real.exp_one_gt_d9]
  have hLpos : 0 < L := by linarith
  have hlogL_gt1 : 1 < Real.log L := by
    have h := Real.log_lt_log (Real.exp_pos 1) hL_gt_exp
    rwa [Real.log_exp] at h
  have hlogL_pos : 0 < Real.log L := by linarith
  -- Step 2: Bound `u₀ ≤ 3 L` and `r ≤ 2 L / log L`
  have h16div : 16 / (δ / (M : ℝ)) = 16 * (M : ℝ) / δ := by
    field_simp [hMpos.ne', hδ0.ne']
  have hu0_eq : highConfU0 (δ / M) = max 8 (2 * L) := by
    simp only [highConfU0, h16div, L]
  have hu0_ge_2L : 2 * L ≤ highConfU0 (δ / M) := by
    rw [hu0_eq]; exact le_max_right _ _
  have hu0_le_3L : highConfU0 (δ / M) ≤ 3 * L := by
    rw [hu0_eq]
    exact max_le (by linarith) (by linarith)
  have hlog_u0 : Real.log L ≤ Real.log (highConfU0 (δ / M) / 2) :=
    Real.log_le_log hLpos (by linarith)
  have hnum_lt_L : Real.log (2 / (δ / (M : ℝ))) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    rw [show 2 / (δ / (M : ℝ)) = 2 * (M : ℝ) / δ by field_simp [hMpos.ne', hδ0.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hδ0.le
  have hr_le : (highConfRounds (δ / M) : ℝ) ≤ 2 * (L / Real.log L) := by
    have hceil_lt : (highConfRounds (δ / M) : ℝ) <
        Real.log (2 / (δ / (M : ℝ))) / Real.log (highConfU0 (δ / M) / 2) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by rw [one_le_div hτ0]; linarith))
        (by linarith))
    have hfrac : Real.log (2 / (δ / (M : ℝ))) / Real.log (highConfU0 (δ / M) / 2) ≤
        L / Real.log L := by
      calc Real.log (2 / (δ / (M : ℝ))) / Real.log (highConfU0 (δ / M) / 2)
          ≤ L / Real.log (highConfU0 (δ / M) / 2) :=
            div_le_div_of_nonneg_right hnum_lt_L (by linarith)
        _ ≤ L / Real.log L :=
            div_le_div_of_nonneg_left hLpos.le hlogL_pos hlog_u0
    have h1_le : 1 ≤ L / Real.log L := by
      rw [one_le_div hlogL_pos]
      linarith [Real.log_le_sub_one_of_pos hLpos]
    linarith
  -- Step 3: Combine `r` and `n = ⌈4 u₀ r² / ε²⌉`
  set r := highConfRounds (δ / M)
  set n := highConfBlockSize ε (δ / M)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast one_le_highConfRounds hτ0 hτ1
  have hu0_ge8 : (8 : ℝ) ≤ highConfU0 (δ / M) := le_max_left _ _
  have hn_le : (n : ℝ) ≤ 8 * highConfU0 (δ / M) * (r : ℝ) ^ 2 / ε ^ 2 := by
    have hceil_lt : (n : ℝ) < 4 * highConfU0 (δ / M) * (r : ℝ) ^ 2 / ε ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1_le : 1 ≤ 4 * highConfU0 (δ / M) * (r : ℝ) ^ 2 / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε0)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h2eq : 2 * (4 * highConfU0 (δ / M) * (r : ℝ) ^ 2 / ε ^ 2) =
        8 * highConfU0 (δ / M) * (r : ℝ) ^ 2 / ε ^ 2 := by ring
    linarith
  rw [Nat.cast_mul]
  calc (r : ℝ) * (n : ℝ)
      ≤ (r : ℝ) * (8 * highConfU0 (δ / M) * (r : ℝ) ^ 2 / ε ^ 2) :=
        mul_le_mul_of_nonneg_left hn_le (by positivity)
    _ = 8 * highConfU0 (δ / M) * (r : ℝ) ^ 3 / ε ^ 2 := by ring
    _ ≤ 8 * (3 * L) * (2 * (L / Real.log L)) ^ 3 / ε ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
        refine mul_le_mul (mul_le_mul_of_nonneg_left hu0_le_3L (by norm_num))
          (pow_le_pow_left₀ (by positivity) hr_le 3) (by positivity) (by positivity)
    _ = (192 / ε ^ 2) * L ^ 4 / (Real.log L) ^ 3 := by
        field_simp [hε0.ne', hlogL_pos.ne']
        ring

/-- Corollary 4.4 (`cor:finite-prior-concentration`): simultaneous finite-prior estimation
for `M` observables using `T ≤ 192 ε⁻² L⁴ / (log L)³` copies. -/
theorem simultaneous_finite_prior_concentration (E : FiniteEnsemble X ι)
    {M : ℕ} (hM : 1 ≤ M) (O : Fin M → Matrix ι ι ℂ) (hO : ∀ j, IsObservable (O j))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let r := highConfRounds (δ / M)
    let n := highConfBlockSize ε (δ / M)
    let L := Real.log (16 * (M : ℝ) / δ)
    (have := Classical.decPred (fun xy : X × X ↦
        ∃ j : Fin M, ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|)
      ∑ xy : X × X with
        (∃ j : Fin M, ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|),
        E.weight xy.1 * seqFinalProb E n r
          (one_le_highConfRounds (div_pos hδ0 (Nat.cast_pos.mpr (by omega)))
            ((div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by
              have : (1 : ℝ) ≤ M := by exact_mod_cast hM
              linarith))) xy.1 xy.2) ≤ δ ∧
    ((r * n : ℕ) : ℝ) ≤ (192 / ε ^ 2) * L ^ 4 / (Real.log L) ^ 3 := by
  classical
  intro r n L
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hτ0 : 0 < δ / M := div_pos hδ0 hMpos
  have hτ1 : δ / M < 1 := (div_lt_one hMpos).mpr (by linarith)
  have hr : 1 ≤ r := one_le_highConfRounds hτ0 hτ1
  refine ⟨?_, highConf_copy_bound hM hε0 hε1 hδ0 hδ1⟩
  have hwt_nn : ∀ xy : X × X, 0 ≤ E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2 := fun xy ↦
    mul_nonneg (E.weight_nonneg xy.1) (seqFinalProb_nonneg E n r hr xy.1 xy.2)
  -- Union bound over `j : Fin M`
  have hle_sum :
      (have := Classical.decPred (fun xy : X × X ↦
          ∃ j : Fin M, ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|)
        ∑ xy : X × X with
          (∃ j : Fin M, ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|),
          E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2) ≤
      ∑ j : Fin M,
        ∑ xy : X × X with ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|,
          E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2 := by
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun xy _ ↦ ?_
    by_cases h : ∃ j : Fin M,
        ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|
    · rw [ite_eq_left h]
      obtain ⟨j₀, hj₀⟩ := h
      let g : Fin M → ℝ := fun j ↦
        if ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|
        then E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2 else 0
      calc E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2
          = g j₀ := (ite_eq_left hj₀).symm
        _ ≤ ∑ j : Fin M, g j :=
            Finset.single_le_sum (f := g) (fun j _ ↦ by
              dsimp only [g]; split_ifs <;> [exact hwt_nn xy; exact le_rfl]) (Finset.mem_univ j₀)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hwt_nn xy; exact le_rfl]
  refine hle_sum.trans ?_
  have hterm : ∀ j : Fin M,
      ∑ xy : X × X with ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|,
        E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2 ≤ δ / M := fun j ↦
    finite_prior_high_confidence E (hO j) hε0 hε1 hτ0 hτ1
  calc ∑ j : Fin M,
        ∑ xy : X × X with ε < |expectVal (O j) (E.state xy.1) - expectVal (O j) (E.state xy.2)|,
          E.weight xy.1 * seqFinalProb E n r hr xy.1 xy.2
      ≤ ∑ _j : Fin M, (δ / M) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (M : ℝ) * (δ / M) := by simp
    _ = δ := mul_div_cancel₀ δ hMpos.ne'

end HighConfidence

end Papers.arxiv_2608_06345
