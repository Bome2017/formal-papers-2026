module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_21122.Contrast

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Window Signal Representations and Two-Sided Signal-Strength Laws for LABS

This module formalizes the window representation of continuous piecewise-linear signals and the
two-sided $x^{3/2}$ signal-strength law and detectability regimes of Supplement Section S2.1--S2.3
of Fryzlewicz (2026).

## Main declarations

- `liveKinks`, `signalStrength`, `signalStrengthLowerConst`, `signalStrengthUpperConst`:
  live change-points $V(s,e) = \{j : \tau_j \in B_{s,e}\}$, window signal strength
  $\ell_j(s,e) = |\Delta_j| \|\psi_{\tau_j}\|$, and universal constants $c_\ell = 192^{-1/2}$
  and $C_\ell = 3^{-1/2}$.
- `signal_window_rep`, `inner_signal_contrastVec`, `inner_localHingeVec_eq_projHingeVec`,
  `sum_hinge_mul_contrastVec_eq`, `linContrast_le_sum_signalStrength`,
  `linContrast_le_sum_signalStrength_of_div`, `abs_sum_hinge_contrastVec_diff_le`,
  `linContrast_eq_zero_of_liveKinks_empty`:
  window representation of continuous piecewise-linear signals and contrast bounds.
- `norm_projHingeVec_two_sided`, `signalStrength_two_sided`, `signalStrength_small_regime`,
  `signalStrength_large_regime`, `tendsto_signalStrength_small_regime_bound`:
  two-sided $x^{3/2}$ norm and signal-strength laws and the two detectability regimes.

## Source correspondence

Formalizes Supplement Sections S2.1--S2.3 (`\ref{sup:toolkit}`, Lemma `\ref{lem:rep}`,
Lemma `\ref{lem:lev}`, and Corollary `\ref{cor:gap}`) of Piotr Fryzlewicz,
*"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_21122

section SignalStrength

/-- The set $V(s,e) = \{j : \tau_j \in B_{s,e}\}$ of change-point indices lying strictly in the
interior candidate set $\{s + 2, \ldots, e - 1\}$ of window $(s, e]$. -/
def liveKinks {N : ℕ} (τ : Fin N → ℕ) (s e : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ τ j ∈ plCandidateSet s e)

/-- Definitional unfolding lemma for `liveKinks`. -/
theorem liveKinks_def {N : ℕ} (τ : Fin N → ℕ) (s e : ℕ) :
    liveKinks τ s e = Finset.univ.filter (fun j ↦ τ j ∈ plCandidateSet s e) :=
  rfl

/-- Membership characterization for `liveKinks τ s e`. -/
@[simp, grind =]
theorem mem_liveKinks {N : ℕ} {τ : Fin N → ℕ} {s e : ℕ} {j : Fin N} :
    j ∈ liveKinks τ s e ↔ τ j ∈ plCandidateSet s e := by
  simp [liveKinks]

/-- The signal strength $\ell_j(s,e) = |d_j / n| \, \|\psi_{\tau_j}\|$ of a kink at $\tau$ with
slope jump $d / n$ on window $(s, e]$, and $0$ when $\tau \notin B_{s,e}$. -/
def signalStrength (d : ℝ) (n s e τ : ℕ) : ℝ :=
  if τ ∈ plCandidateSet s e then |d / (n : ℝ)| * ‖projHingeVec (e - s) (τ - s)‖ else 0

/-- Definitional unfolding lemma for `signalStrength`. -/
theorem signalStrength_def (d : ℝ) (n s e τ : ℕ) :
    signalStrength d n s e τ =
      if τ ∈ plCandidateSet s e then |d / (n : ℝ)| * ‖projHingeVec (e - s) (τ - s)‖ else 0 :=
  rfl

/-- Explicit formula for `signalStrength d n s e τ` when $\tau \in B_{s,e}$. -/
theorem signalStrength_of_mem (d : ℝ) (n : ℕ) {s e τ : ℕ} (hτ : τ ∈ plCandidateSet s e) :
    signalStrength d n s e τ = |d / (n : ℝ)| * ‖projHingeVec (e - s) (τ - s)‖ :=
  ite_eq_left hτ

/-- Vanishing of `signalStrength d n s e τ` when $\tau \notin B_{s,e}$. -/
@[simp, grind =]
theorem signalStrength_eq_zero_of_notMem (d : ℝ) (n : ℕ) {s e τ : ℕ}
    (hτ : τ ∉ plCandidateSet s e) : signalStrength d n s e τ = 0 :=
  ite_eq_right hτ

/-- Non-negativity of `signalStrength`. -/
theorem signalStrength_nonneg (d : ℝ) (n s e τ : ℕ) : 0 ≤ signalStrength d n s e τ := by
  rw [signalStrength]
  split_ifs
  · positivity
  · exact le_rfl

/-- Universal lower constant $c_\ell = 192^{-1/2}$ in the $x^{3/2}$ signal-strength law. -/
def signalStrengthLowerConst : ℝ :=
  1 / Real.sqrt 192

/-- Definitional unfolding lemma for `signalStrengthLowerConst`. -/
theorem signalStrengthLowerConst_def : signalStrengthLowerConst = 1 / Real.sqrt 192 :=
  rfl

/-- Strict positivity of `signalStrengthLowerConst`. -/
@[simp]
theorem signalStrengthLowerConst_pos : 0 < signalStrengthLowerConst := by
  rw [signalStrengthLowerConst]
  positivity

/-- Universal upper constant $C_\ell = 3^{-1/2}$ in the $x^{3/2}$ signal-strength law. -/
def signalStrengthUpperConst : ℝ :=
  1 / Real.sqrt 3

/-- Definitional unfolding lemma for `signalStrengthUpperConst`. -/
theorem signalStrengthUpperConst_def : signalStrengthUpperConst = 1 / Real.sqrt 3 :=
  rfl

/-- Strict positivity of `signalStrengthUpperConst`. -/
@[simp]
theorem signalStrengthUpperConst_pos : 0 < signalStrengthUpperConst := by
  rw [signalStrengthUpperConst]
  positivity

end SignalStrength

section Representation

/-- Window representation of a continuous piecewise-linear signal: on
$W_{s,e} = \{s + 1, \ldots, e\}$ with $e \le n$, $f_t$ agrees with an affine function plus the
hinges at live kinks $j \in V(s,e)$. -/
theorem signal_window_rep {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {s e : ℕ} (he : e ≤ n) :
    ∃ a c : ℝ, ∀ t ∈ windowSet s e,
      f t = a + c * (t : ℝ) +
        ∑ j ∈ liveKinks τ s e, (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) t := by
  set L : Finset (Fin N) := Finset.univ.filter (fun j ↦ τ j ≤ s + 1)
  refine ⟨θ₁ 0 - ∑ j ∈ L, (θ₂ j.succ - θ₂ j.castSucc) * (τ j : ℝ),
    θ₂ 0 + ∑ j ∈ L, (θ₂ j.succ - θ₂ j.castSucc), fun t ht ↦ ?_⟩
  rw [mem_windowSet] at ht
  have hrep := hf.eq_affine_add_hinges (by omega : 1 ≤ t) (by omega : t ≤ n)
  rw [hrep]
  have hsplit :
      (∑ j : Fin N, (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) t) =
        (∑ j ∈ liveKinks τ s e, (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) t) +
        (∑ j ∈ Finset.univ \ liveKinks τ s e,
          (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) t) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (liveKinks τ s e)), add_comm]
  have hL_sub : L ⊆ Finset.univ \ liveKinks τ s e := by
    intro j hj
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_liveKinks, mem_plCandidateSet, true_and]
    omega
  have hrest :
      (∑ j ∈ Finset.univ \ liveKinks τ s e,
          (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) t) =
        ∑ j ∈ L, (θ₂ j.succ - θ₂ j.castSucc) * ((t : ℝ) - (τ j : ℝ)) := by
    rw [← Finset.sum_sdiff hL_sub]
    have hzero :
        (∑ j ∈ (Finset.univ \ liveKinks τ s e) \ L,
          (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) t) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, mem_liveKinks, mem_plCandidateSet,
        Finset.mem_filter, true_and, not_and, not_le] at hj
      have hle : t ≤ τ j := by omega
      rw [hinge_eq_zero_of_le hle, mul_zero]
    have hactive :
        (∑ j ∈ L, (θ₂ j.succ - θ₂ j.castSucc) * hinge (τ j) t) =
          ∑ j ∈ L, (θ₂ j.succ - θ₂ j.castSucc) * ((t : ℝ) - (τ j : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hinge_of_le (by omega : τ j ≤ t)]
    rw [hzero, zero_add, hactive]
  have hlin :
      (∑ j ∈ L, (θ₂ j.succ - θ₂ j.castSucc) * ((t : ℝ) - (τ j : ℝ))) =
        (∑ j ∈ L, (θ₂ j.succ - θ₂ j.castSucc)) * (t : ℝ) -
          ∑ j ∈ L, (θ₂ j.succ - θ₂ j.castSucc) * (τ j : ℝ) := by
    have hterm : ∀ j ∈ L,
        (θ₂ j.succ - θ₂ j.castSucc) * ((t : ℝ) - (τ j : ℝ)) =
          (θ₂ j.succ - θ₂ j.castSucc) * (t : ℝ) -
            (θ₂ j.succ - θ₂ j.castSucc) * (τ j : ℝ) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsplit, hrest, hlin]
  ring

/-- Inner product of a continuous piecewise-linear signal with $\phi^b_{(s,e]}$ reduces to the
sum over live kinks $j \in V(s,e)$. -/
theorem inner_signal_contrastVec {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {s e : ℕ} (he : e ≤ n) (b : ℕ) :
    ∑ t ∈ windowSet s e, f t * contrastVec s e b t =
      ∑ j ∈ liveKinks τ s e, (θ₂ j.succ - θ₂ j.castSucc) *
        ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t := by
  obtain ⟨a, c, hrep⟩ := signal_window_rep (s := s) hf he
  calc
    ∑ t ∈ windowSet s e, f t * contrastVec s e b t
      = ∑ t ∈ windowSet s e,
          (a * contrastVec s e b t + c * ((t : ℝ) * contrastVec s e b t) +
            ∑ j ∈ liveKinks τ s e,
              (θ₂ j.succ - θ₂ j.castSucc) * (hinge (τ j) t * contrastVec s e b t)) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [hrep t ht, add_mul, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = a * (∑ t ∈ windowSet s e, contrastVec s e b t) +
          c * (∑ t ∈ windowSet s e, (t : ℝ) * contrastVec s e b t) +
          ∑ j ∈ liveKinks τ s e, (θ₂ j.succ - θ₂ j.castSucc) *
            ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ j ∈ liveKinks τ s e, (θ₂ j.succ - θ₂ j.castSucc) *
          ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t := by
          rw [sum_contrastVec_eq_zero, sum_mul_contrastVec_eq_zero]
          ring

/-- Orthogonality transfer: for any vector $u$ orthogonal to affine vectors on $\mathbb{R}^m$,
$\langle h_k, u \rangle = \langle \psi_k, u \rangle$. -/
theorem inner_localHingeVec_eq_projHingeVec {m k : ℕ} {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ (windowAffineSubspace m)ᗮ) :
    inner ℝ (localHingeVec m k) u = inner ℝ (projHingeVec m k) u := by
  have horth : inner ℝ u (localHingeVec m k - projHingeVec m k) = 0 :=
    Submodule.sub_starProjection_mem_orthogonal (localHingeVec m k) u hu
  rw [real_inner_comm, inner_sub_left, sub_eq_zero] at horth
  exact horth

/-- Exact inner product of a discrete hinge at $\tau \ge s + 2$ with the contrast vector
$\phi^b_{(s,e]}$ for $b \in B_{s,e}$. -/
theorem sum_hinge_mul_contrastVec_eq {s e b : ℕ} (hb : b ∈ plCandidateSet s e)
    {τ : ℕ} (hτ : s + 2 ≤ τ) :
    ∑ t ∈ windowSet s e, hinge τ t * contrastVec s e b t =
      -inner ℝ (projHingeVec (e - s) (τ - s)) (projHingeVec (e - s) (b - s)) /
        ‖projHingeVec (e - s) (b - s)‖ := by
  rw [sum_windowSet_eq_sum_fin]
  have hterm : ∀ i : Fin (e - s),
      hinge τ (s + i.1 + 1) * contrastVec s e b (s + i.1 + 1) =
        -(localHingeVec (e - s) (τ - s) i * projHingeVec (e - s) (b - s) i) /
          ‖projHingeVec (e - s) (b - s)‖ := by
    intro i
    rw [contrastVec_eq_neg_unitProjHingeVec hb i, localHingeVec_apply, hinge_def]
    have hcast : ((s + i.1 + 1 : ℕ) : ℝ) - (τ : ℝ) =
        ((i.1 + 1 : ℕ) : ℝ) - ((τ - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hinner_local :
      (∑ i : Fin (e - s), localHingeVec (e - s) (τ - s) i * projHingeVec (e - s) (b - s) i) =
        inner ℝ (localHingeVec (e - s) (τ - s)) (projHingeVec (e - s) (b - s)) := by
    simp [PiLp.inner_apply, mul_comm]
  have hinner_proj :
      inner ℝ (localHingeVec (e - s) (τ - s)) (projHingeVec (e - s) (b - s)) =
        inner ℝ (projHingeVec (e - s) (τ - s)) (projHingeVec (e - s) (b - s)) :=
    inner_localHingeVec_eq_projHingeVec (Submodule.starProjection_apply_mem _ _)
  rw [hinner_local, hinner_proj, neg_div]

private lemma sum_hinge_mul_contrastVec_eq_zero_of_notMem {s e b : ℕ}
    {τ : ℕ} (hτ : τ ∉ plCandidateSet s e) :
    ∑ t ∈ windowSet s e, hinge τ t * contrastVec s e b t = 0 := by
  rw [mem_plCandidateSet] at hτ
  rcases le_or_gt τ (s + 1) with hle | hgt
  · have hterm : ∀ t ∈ windowSet s e,
        hinge τ t * contrastVec s e b t =
          (t : ℝ) * contrastVec s e b t - (τ : ℝ) * contrastVec s e b t := by
      intro t ht
      rw [mem_windowSet] at ht
      rw [hinge_of_le (by omega : τ ≤ t)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_mul_contrastVec_eq_zero, sum_contrastVec_eq_zero, mul_zero, sub_zero]
  · have hge : e ≤ τ := by omega
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [mem_windowSet] at ht
    rw [hinge_eq_zero_of_le (by omega : t ≤ τ), zero_mul]

private lemma abs_sum_hinge_mul_contrastVec_le {s e b : ℕ}
    (hb : b ∈ plCandidateSet s e) (τ : ℕ) :
    |∑ t ∈ windowSet s e, hinge τ t * contrastVec s e b t| ≤
      if τ ∈ plCandidateSet s e then ‖projHingeVec (e - s) (τ - s)‖ else 0 := by
  by_cases hτ : τ ∈ plCandidateSet s e
  · rw [ite_eq_left hτ]
    have hτ' := hτ
    rw [mem_plCandidateSet] at hτ'
    rw [sum_hinge_mul_contrastVec_eq hb (by omega), abs_div, abs_neg, abs_norm]
    have hcs :
        |inner ℝ (projHingeVec (e - s) (τ - s)) (projHingeVec (e - s) (b - s))| ≤
          ‖projHingeVec (e - s) (τ - s)‖ * ‖projHingeVec (e - s) (b - s)‖ :=
      abs_real_inner_le_norm _ _
    exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) hcs
  · rw [ite_eq_right hτ, sum_hinge_mul_contrastVec_eq_zero_of_notMem hτ, abs_zero]

/-- Upper bound on the piecewise-linear GLR contrast $\mathcal{C}^{\mathrm{lin}}_{s,e}(b)$ by
the sum of kink signal strengths $\sum_j \ell_j(s,e)$. -/
theorem linContrast_le_sum_signalStrength {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {s e : ℕ} (he : e ≤ n) (b : ℕ) :
    linContrast f s e b ≤
      ∑ j : Fin N, |θ₂ j.succ - θ₂ j.castSucc| *
        (if τ j ∈ plCandidateSet s e then ‖projHingeVec (e - s) (τ j - s)‖ else 0) := by
  by_cases hb : b ∈ plCandidateSet s e
  · rw [linContrast_def, inner_signal_contrastVec hf he b]
    calc
      |∑ j ∈ liveKinks τ s e, (θ₂ j.succ - θ₂ j.castSucc) *
          ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t|
        ≤ ∑ j ∈ liveKinks τ s e, |(θ₂ j.succ - θ₂ j.castSucc) *
            ∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ liveKinks τ s e, |θ₂ j.succ - θ₂ j.castSucc| *
            (if τ j ∈ plCandidateSet s e then ‖projHingeVec (e - s) (τ j - s)‖ else 0) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_sum_hinge_mul_contrastVec_le hb (τ j)) (abs_nonneg _)
      _ ≤ ∑ j : Fin N, |θ₂ j.succ - θ₂ j.castSucc| *
            (if τ j ∈ plCandidateSet s e then ‖projHingeVec (e - s) (τ j - s)‖ else 0) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun j ↦ ?_
          split_ifs <;> positivity
  · rw [linContrast_eq_zero_of_notMem f hb]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs <;> positivity

/-- Signal-strength upper bound on $\mathcal{C}^{\mathrm{lin}}_{s,e}(b)$ written in terms of
`signalStrength (d j) n s e (τ j)` when $\theta_{2,j+1} - \theta_{2,j} = d_j / n$. -/
theorem linContrast_le_sum_signalStrength_of_div {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} {d : Fin N → ℝ}
    (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hd : ∀ j : Fin N, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ))
    {s e : ℕ} (he : e ≤ n) (b : ℕ) :
    linContrast f s e b ≤ ∑ j : Fin N, signalStrength (d j) n s e (τ j) := by
  refine (linContrast_le_sum_signalStrength hf he b).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hd j, signalStrength]
  split_ifs <;> ring

/-- Cauchy--Schwarz bound on the contrast-difference inner product against residual kinks
$j \notin U$:
$|\sum_{j \notin U} \Delta_j \langle h_{\tau_j}, \phi^b - \phi^{b'} \rangle| \le
\bigl(\sum_{j \notin U} \mathbf{1}_{\tau_j \in B_{s,e}} |\Delta_j| \|\psi_{\tau_j}\|\bigr)
\|\phi^b - \phi^{b'}\|$. -/
theorem abs_sum_hinge_contrastVec_diff_le {N : ℕ} (τ : Fin N → ℕ) (Δ : Fin N → ℝ)
    (U : Finset (Fin N)) {s e b b' : ℕ}
    (hb : b ∈ plCandidateSet s e) (hb' : b' ∈ plCandidateSet s e) :
    |∑ j ∈ Finset.univ \ U, Δ j *
        (∑ t ∈ windowSet s e, hinge (τ j) t * (contrastVec s e b t - contrastVec s e b' t))| ≤
      (∑ j ∈ Finset.univ \ U,
          if τ j ∈ plCandidateSet s e then |Δ j| * ‖projHingeVec (e - s) (τ j - s)‖ else 0) *
        Real.sqrt (∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) ^ 2) := by
  set normDiff : ℝ :=
    Real.sqrt (∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) ^ 2)
  have hterm : ∀ j : Fin N,
      |Δ j * ∑ t ∈ windowSet s e, hinge (τ j) t * (contrastVec s e b t - contrastVec s e b' t)| ≤
        (if τ j ∈ plCandidateSet s e then |Δ j| * ‖projHingeVec (e - s) (τ j - s)‖ else 0) *
          normDiff := by
    intro j
    rw [abs_mul]
    by_cases hτ : τ j ∈ plCandidateSet s e
    · rw [ite_eq_left hτ]
      have hτ' := hτ
      rw [mem_plCandidateSet] at hτ'
      set u : EuclideanSpace ℝ (Fin (e - s)) :=
        WithLp.toLp 2 (fun i : Fin (e - s) ↦
          contrastVec s e b (s + i.1 + 1) - contrastVec s e b' (s + i.1 + 1))
      have hu_mem : u ∈ (windowAffineSubspace (e - s))ᗮ := by
        have h1 : (-(1 / ‖projHingeVec (e - s) (b - s)‖)) • projHingeVec (e - s) (b - s) ∈
            (windowAffineSubspace (e - s))ᗮ :=
          Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
        have h2 : (-(1 / ‖projHingeVec (e - s) (b' - s)‖)) • projHingeVec (e - s) (b' - s) ∈
            (windowAffineSubspace (e - s))ᗮ :=
          Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
        have hu_eq : u =
            (-(1 / ‖projHingeVec (e - s) (b - s)‖)) • projHingeVec (e - s) (b - s) -
            (-(1 / ‖projHingeVec (e - s) (b' - s)‖)) • projHingeVec (e - s) (b' - s) := by
          ext i
          simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            contrastVec_eq_neg_unitProjHingeVec hb i, contrastVec_eq_neg_unitProjHingeVec hb' i]
          ring
        rw [hu_eq]
        exact Submodule.sub_mem _ h1 h2
      have hnorm_u : ‖u‖ = normDiff := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        rw [sum_windowSet_eq_sum_fin]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [u, Real.norm_eq_abs, sq_abs]
      have hsum_eq :
          (∑ t ∈ windowSet s e, hinge (τ j) t * (contrastVec s e b t - contrastVec s e b' t)) =
            inner ℝ (projHingeVec (e - s) (τ j - s)) u := by
        rw [sum_windowSet_eq_sum_fin]
        have h1 :
            (∑ i : Fin (e - s), hinge (τ j) (s + i.1 + 1) *
                (contrastVec s e b (s + i.1 + 1) - contrastVec s e b' (s + i.1 + 1))) =
              inner ℝ (localHingeVec (e - s) (τ j - s)) u := by
          simp only [PiLp.inner_apply, localHingeVec_apply, hinge_def, u, RCLike.inner_apply,
            conj_trivial]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcast : ((s + i.1 + 1 : ℕ) : ℝ) - (τ j : ℝ) =
              ((i.1 + 1 : ℕ) : ℝ) - ((τ j - s : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [hcast, mul_comm]
        rw [h1, inner_localHingeVec_eq_projHingeVec hu_mem]
      rw [hsum_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← hnorm_u]
      exact abs_real_inner_le_norm _ _
    · rw [ite_eq_right hτ, zero_mul]
      have hsplit :
          (∑ t ∈ windowSet s e, hinge (τ j) t * (contrastVec s e b t - contrastVec s e b' t)) =
            (∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b t) -
            (∑ t ∈ windowSet s e, hinge (τ j) t * contrastVec s e b' t) := by
        have hsub : ∀ t ∈ windowSet s e,
            hinge (τ j) t * (contrastVec s e b t - contrastVec s e b' t) =
              hinge (τ j) t * contrastVec s e b t - hinge (τ j) t * contrastVec s e b' t :=
          fun t _ ↦ by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
      rw [hsplit, sum_hinge_mul_contrastVec_eq_zero_of_notMem hτ,
        sum_hinge_mul_contrastVec_eq_zero_of_notMem hτ, sub_zero, abs_zero, mul_zero]
  calc
    |∑ j ∈ Finset.univ \ U, Δ j *
        (∑ t ∈ windowSet s e, hinge (τ j) t * (contrastVec s e b t - contrastVec s e b' t))|
      ≤ ∑ j ∈ Finset.univ \ U, |Δ j *
          (∑ t ∈ windowSet s e, hinge (τ j) t * (contrastVec s e b t - contrastVec s e b' t))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ \ U,
          (if τ j ∈ plCandidateSet s e then |Δ j| * ‖projHingeVec (e - s) (τ j - s)‖ else 0) *
            normDiff :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j ∈ Finset.univ \ U,
          if τ j ∈ plCandidateSet s e then |Δ j| * ‖projHingeVec (e - s) (τ j - s)‖ else 0) *
            normDiff := by
        rw [← Finset.sum_mul]

/-- If no change-point lies in $B_{s,e}$ ($V(s,e) = \emptyset$), then the noiseless contrast
$\mathcal{C}^{\mathrm{lin}}_{s,e}(b)$ vanishes identically. -/
theorem linContrast_eq_zero_of_liveKinks_empty {f : ℕ → ℝ} {n N : ℕ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    {s e : ℕ} (he : e ≤ n) (hempty : liveKinks τ s e = ∅) (b : ℕ) :
    linContrast f s e b = 0 := by
  by_cases hb : b ∈ plCandidateSet s e
  · rw [linContrast_def, inner_signal_contrastVec hf he b, hempty, Finset.sum_empty, abs_zero]
  · exact linContrast_eq_zero_of_notMem f hb

end Representation

section SignalStrengthLaw

/-- Two-sided $x^{3/2}$ norm bounds for the projected discrete hinge vector
$\psi_k = \Pi^\perp_W[(t - k)_+]$ when $2 \le k \le m - 1$. -/
theorem norm_projHingeVec_two_sided {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) :
    let x : ℕ := min k (m - k + 1)
    signalStrengthLowerConst * (x : ℝ) ^ (3 / 2 : ℝ) ≤ ‖projHingeVec m k‖ ∧
      ‖projHingeVec m k‖ ≤ signalStrengthUpperConst * (x : ℝ) ^ (3 / 2 : ℝ) := by
  intro x
  set a : ℝ := (k : ℝ)
  set b : ℝ := ((m - k + 1 : ℕ) : ℝ)
  set xr : ℝ := min a b
  set yr : ℝ := max a b
  have ha : (2 : ℝ) ≤ a := by
    dsimp [a]
    exact_mod_cast hk2
  have hb : (2 : ℝ) ≤ b := by
    dsimp [b]
    exact_mod_cast (by omega : 2 ≤ m - k + 1)
  have hxr_cast : (x : ℝ) = xr := by
    simp only [x, xr, a, b, Nat.cast_min]
  have hxr2 : 2 ≤ xr := le_min ha hb
  have hyr2 : 2 ≤ yr := le_max_of_le_left ha
  have hab_xy : a * b = xr * yr := (min_mul_max a b).symm
  have hab_add : a + b = xr + yr := (min_add_max a b).symm
  have h1_low : a * b / 4 ≤ (a - 1) * (b - 1) := by nlinarith
  have h1_high : (a - 1) * (b - 1) ≤ a * b := by nlinarith
  have h2_low : a * b ≤ 2 * a * b - a - b + 2 := by nlinarith
  have h2_high : 2 * a * b - a - b + 2 ≤ 2 * a * b := by nlinarith
  have hyr_pos : 0 < yr := by linarith
  have hden_low : yr ^ 3 ≤ (a + b - 2) * (a + b - 1) * (a + b) := by
    rw [hab_add]
    have hd1 : yr ≤ xr + yr - 2 := by linarith
    have hd2 : yr ≤ xr + yr - 1 := by linarith
    have hd3 : yr ≤ xr + yr := by linarith
    have h12 : yr * yr ≤ (xr + yr - 2) * (xr + yr - 1) :=
      mul_le_mul hd1 hd2 hyr_pos.le (by linarith)
    have h12_nn : 0 ≤ (xr + yr - 2) * (xr + yr - 1) := mul_nonneg (by linarith) (by linarith)
    calc
      yr ^ 3 = (yr * yr) * yr := by ring
      _ ≤ ((xr + yr - 2) * (xr + yr - 1)) * (xr + yr) :=
          mul_le_mul h12 hd3 hyr_pos.le h12_nn
  have hden_high : (a + b - 2) * (a + b - 1) * (a + b) ≤ 8 * yr ^ 3 := by
    rw [hab_add]
    have hxy_le : xr ≤ yr := min_le_max
    have hd1 : xr + yr - 2 ≤ 2 * yr := by linarith
    have hd2 : xr + yr - 1 ≤ 2 * yr := by linarith
    have hd3 : xr + yr ≤ 2 * yr := by linarith
    have h12 : (xr + yr - 2) * (xr + yr - 1) ≤ (2 * yr) * (2 * yr) :=
      mul_le_mul hd1 hd2 (by linarith) (by linarith)
    have h2y_nn : 0 ≤ (2 * yr) * (2 * yr) := mul_nonneg (by linarith) (by linarith)
    calc
      (xr + yr - 2) * (xr + yr - 1) * (xr + yr)
        ≤ ((2 * yr) * (2 * yr)) * (2 * yr) :=
          mul_le_mul h12 hd3 (by linarith) h2y_nn
      _ = 8 * yr ^ 3 := by ring
  have hnormSq := normSq_projHingeVec_eq hk2 hkm
  have hnormSq' :
      ‖projHingeVec m k‖ ^ 2 =
        ((a * b) * ((a - 1) * (b - 1)) * (2 * a * b - a - b + 2)) /
          (6 * ((a + b - 2) * (a + b - 1) * (a + b))) := by
    rw [hnormSq]
    dsimp [a, b]
    ring
  have hab_pos : 0 < a * b := mul_pos (by linarith) (by linarith)
  have hyr3_pos : 0 < yr ^ 3 := pow_pos hyr_pos 3
  have hden_pos : 0 < 6 * ((a + b - 2) * (a + b - 1) * (a + b)) := by linarith
  have hnum_mid_nn : 0 ≤ (a * b) * ((a - 1) * (b - 1)) * (2 * a * b - a - b + 2) :=
    mul_nonneg (mul_nonneg hab_pos.le (mul_nonneg (by linarith) (by linarith))) (by linarith)
  have hsq_low : xr ^ 3 / 192 ≤ ‖projHingeVec m k‖ ^ 2 := by
    have hrew : xr ^ 3 / 192 = ((a * b) * (a * b / 4) * (a * b)) / (6 * (8 * yr ^ 3)) := by
      have h1 : (a * b) * (a * b / 4) * (a * b) = (a * b) ^ 3 / 4 := by ring
      rw [h1, hab_xy]
      field_simp
      ring
    have hnum : (a * b) * (a * b / 4) * (a * b) ≤
        (a * b) * ((a - 1) * (b - 1)) * (2 * a * b - a - b + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1_low hab_pos.le) h2_low hab_pos.le
        (mul_nonneg hab_pos.le (by linarith))
    have hden : 6 * ((a + b - 2) * (a + b - 1) * (a + b)) ≤ 6 * (8 * yr ^ 3) :=
      mul_le_mul_of_nonneg_left hden_high (by norm_num)
    rw [hrew, hnormSq']
    exact div_le_div₀ hnum_mid_nn hnum hden_pos hden
  have hsq_high : ‖projHingeVec m k‖ ^ 2 ≤ xr ^ 3 / 3 := by
    have hrew : ((a * b) * (a * b) * (2 * a * b)) / (6 * yr ^ 3) = xr ^ 3 / 3 := by
      have h1 : (a * b) * (a * b) * (2 * a * b) = 2 * (a * b) ^ 3 := by ring
      rw [h1, hab_xy]
      field_simp
      ring
    have hnum : (a * b) * ((a - 1) * (b - 1)) * (2 * a * b - a - b + 2) ≤
        (a * b) * (a * b) * (2 * a * b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1_high hab_pos.le) h2_high
        (le_trans hab_pos.le h2_low) (mul_nonneg hab_pos.le hab_pos.le)
    have hden : 6 * yr ^ 3 ≤ 6 * ((a + b - 2) * (a + b - 1) * (a + b)) :=
      mul_le_mul_of_nonneg_left hden_low (by norm_num)
    have hnum_top_nn : 0 ≤ (a * b) * (a * b) * (2 * a * b) :=
      mul_nonneg (mul_nonneg hab_pos.le hab_pos.le) (by linarith)
    rw [hnormSq', ← hrew]
    exact div_le_div₀ hnum_top_nn hnum (by linarith) hden
  have hsqrt_norm : Real.sqrt (‖projHingeVec m k‖ ^ 2) = ‖projHingeVec m k‖ :=
    Real.sqrt_sq (norm_nonneg _)
  have hx3 : Real.sqrt (xr ^ 3) = xr ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast xr 3, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [hxr_cast]
  constructor
  · have h1 := Real.sqrt_le_sqrt hsq_low
    rw [hsqrt_norm, Real.sqrt_div (by positivity), hx3] at h1
    simpa [signalStrengthLowerConst, one_div, div_eq_mul_inv, mul_comm] using h1
  · have h2 := Real.sqrt_le_sqrt hsq_high
    rw [hsqrt_norm, Real.sqrt_div (by positivity), hx3] at h2
    simpa [signalStrengthUpperConst, one_div, div_eq_mul_inv, mul_comm] using h2

/-- Two-sided $x^{3/2}$ signal-strength bounds for $\ell_j(s,e) = |d_j / n| \, \|\psi_{\tau_j}\|$
across all windows $(s, e]$ and all $\tau$. -/
theorem signalStrength_two_sided (d : ℝ) (n s e τ : ℕ) :
    signalStrengthLowerConst * |d| * (edgeDist s e τ : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) ≤
        signalStrength d n s e τ ∧
      signalStrength d n s e τ ≤
        signalStrengthUpperConst * |d| * (edgeDist s e τ : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) := by
  by_cases hτ : τ ∈ plCandidateSet s e
  · have hτ' := hτ
    rw [mem_plCandidateSet] at hτ'
    rw [signalStrength_of_mem d n hτ, edgeDist_of_mem hτ]
    have h2 := norm_projHingeVec_two_sided (m := e - s) (k := τ - s) (by omega) (by omega)
    have hsub : (e - s) - (τ - s) + 1 = e + 1 - τ := by omega
    rw [hsub] at h2
    rw [abs_div, Nat.abs_cast]
    constructor
    · calc
        signalStrengthLowerConst * |d| * ((min (τ - s) (e + 1 - τ) : ℕ) : ℝ) ^ (3 / 2 : ℝ) /
            (n : ℝ)
          = (|d| / (n : ℝ)) *
              (signalStrengthLowerConst * ((min (τ - s) (e + 1 - τ) : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
              ring
        _ ≤ (|d| / (n : ℝ)) * ‖projHingeVec (e - s) (τ - s)‖ :=
            mul_le_mul_of_nonneg_left h2.1 (by positivity)
    · calc
        (|d| / (n : ℝ)) * ‖projHingeVec (e - s) (τ - s)‖
          ≤ (|d| / (n : ℝ)) *
              (signalStrengthUpperConst * ((min (τ - s) (e + 1 - τ) : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2.2 (by positivity)
        _ = signalStrengthUpperConst * |d| *
              ((min (τ - s) (e + 1 - τ) : ℕ) : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) := by
              ring
  · rw [signalStrength_eq_zero_of_notMem d n hτ, edgeDist_eq_zero_of_notMem hτ]
    simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

/-- Small-distance signal-strength regime: if $x_j(s,e) \le C_\star (n \log n)^{1/2}$, then
$\ell_j(s,e) \le C_\ell \bar d\, C_\star^{3/2} n^{-1/4} (\log n)^{3/4}$. -/
theorem signalStrength_small_regime {d dBar Cstar : ℝ} (hd : |d| ≤ dBar) (hC : 0 ≤ Cstar)
    {n s e τ : ℕ} (hn : 1 ≤ n)
    (hx : (edgeDist s e τ : ℝ) ≤ Cstar * Real.sqrt ((n : ℝ) * Real.log n)) :
    signalStrength d n s e τ ≤
      signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ) *
        (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log n) ^ (3 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hrad_nn : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg hn_pos.le hlog_nn
  have hx_nn : 0 ≤ (edgeDist s e τ : ℝ) := Nat.cast_nonneg _
  have hrpow_le :
      (edgeDist s e τ : ℝ) ^ (3 / 2 : ℝ) ≤
        (Cstar * Real.sqrt ((n : ℝ) * Real.log n)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hx_nn hx (by norm_num)
  have hsqrt_rpow :
      (Real.sqrt ((n : ℝ) * Real.log n)) ^ (3 / 2 : ℝ) =
        (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log n) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrad_nn, Real.mul_rpow hn_pos.le hlog_nn]
    norm_num
  have hrpow_eq :
      (Cstar * Real.sqrt ((n : ℝ) * Real.log n)) ^ (3 / 2 : ℝ) =
        Cstar ^ (3 / 2 : ℝ) * ((n : ℝ) ^ (3 / 4 : ℝ) * (Real.log n) ^ (3 / 4 : ℝ)) := by
    rw [Real.mul_rpow hC (Real.sqrt_nonneg _), hsqrt_rpow]
  have hn_div : (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    norm_num
  have hC_pos : 0 ≤ signalStrengthUpperConst := signalStrengthUpperConst_pos.le
  have hcoeff_nn : 0 ≤ signalStrengthUpperConst * |d| := mul_nonneg hC_pos (abs_nonneg d)
  have hdBar_nn : 0 ≤ signalStrengthUpperConst * dBar :=
    mul_nonneg hC_pos ((abs_nonneg d).trans hd)
  calc
    signalStrength d n s e τ
      ≤ signalStrengthUpperConst * |d| * (edgeDist s e τ : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) :=
          (signalStrength_two_sided d n s e τ).2
    _ ≤ signalStrengthUpperConst * dBar *
          (Cstar * Real.sqrt ((n : ℝ) * Real.log n)) ^ (3 / 2 : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hd hC_pos) hrpow_le (by positivity) hdBar_nn)
            hn_pos.le
    _ = signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ) *
          ((n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ)) * (Real.log n) ^ (3 / 4 : ℝ) := by
          rw [hrpow_eq]
          ring
    _ = signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ) *
          (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log n) ^ (3 / 4 : ℝ) := by
          rw [hn_div]

/-- Asymptotic $o(1)$ decay of the small-regime signal-strength bound as $n \to \infty$. -/
theorem tendsto_signalStrength_small_regime_bound (dBar Cstar : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ) *
        (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log n) ^ (3 / 4 : ℝ))
      Filter.atTop (nhds 0) := by
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 8 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hdom :
      Filter.Tendsto
        (fun n : ℕ ↦ |signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ)| *
          6 ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using hrpow.const_mul
      (|signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ)| * 6 ^ (3 / 4 : ℝ))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlog_le : Real.log n ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hrpow_le : (Real.log n) ^ (3 / 4 : ℝ) ≤ (6 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow hlog_nn hlog_le (by norm_num)
  have h6_eq :
      (6 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ) =
        6 ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le]
    norm_num
  have hprod_eq :
      (n : ℝ) ^ (-1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  rw [mul_assoc _ ((n : ℝ) ^ (-1 / 4 : ℝ)), abs_mul]
  have habs_nn : 0 ≤ (n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log n) ^ (3 / 4 : ℝ) := by positivity
  rw [abs_of_nonneg habs_nn]
  calc
    |signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ)| *
        ((n : ℝ) ^ (-1 / 4 : ℝ) * (Real.log n) ^ (3 / 4 : ℝ))
      ≤ |signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ)| *
          ((n : ℝ) ^ (-1 / 4 : ℝ) * (6 ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ))) := by
          rw [← h6_eq]
          gcongr
    _ = |signalStrengthUpperConst * dBar * Cstar ^ (3 / 2 : ℝ)| *
          6 ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← hprod_eq]
          ring

/-- Large-distance signal-strength regime: if $x_j(s,e) \ge \kappa n$, then
$\ell_j(s,e) \ge c_\ell \underline d\, \kappa^{3/2} n^{1/2}$. -/
theorem signalStrength_large_regime {d dUnder κ : ℝ} (hd : dUnder ≤ |d|) (hκ : 0 ≤ κ)
    {n s e τ : ℕ} (hn : 1 ≤ n) (hx : κ * (n : ℝ) ≤ (edgeDist s e τ : ℝ)) :
    signalStrengthLowerConst * dUnder * κ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
      signalStrength d n s e τ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_le : (κ * (n : ℝ)) ^ (3 / 2 : ℝ) ≤ (edgeDist s e τ : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have hrpow_eq : (κ * (n : ℝ)) ^ (3 / 2 : ℝ) = κ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.mul_rpow hκ hn_pos.le
  have hn_div : (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    norm_num
  rcases le_total 0 dUnder with hdU | hdU
  · have hC_pos : 0 ≤ signalStrengthLowerConst := signalStrengthLowerConst_pos.le
    have hcoeff_nn : 0 ≤ signalStrengthLowerConst * |d| := mul_nonneg hC_pos (abs_nonneg d)
    calc
      signalStrengthLowerConst * dUnder * κ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
        = signalStrengthLowerConst * dUnder * (κ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) /
            (n : ℝ) := by
            rw [← hn_div]
            ring
      _ ≤ signalStrengthLowerConst * |d| * (edgeDist s e τ : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) := by
          rw [← hrpow_eq]
          gcongr
      _ ≤ signalStrength d n s e τ := (signalStrength_two_sided d n s e τ).1
  · have h_lhs :
        signalStrengthLowerConst * dUnder * κ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ 0 := by
      have h1 : signalStrengthLowerConst * dUnder ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos signalStrengthLowerConst_pos.le hdU
      have h2 : 0 ≤ κ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
      calc
        signalStrengthLowerConst * dUnder * κ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
          = (signalStrengthLowerConst * dUnder) * (κ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
              ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
    exact h_lhs.trans (signalStrength_nonneg d n s e τ)

end SignalStrengthLaw

end Papers.arxiv_2608_21122

end

end
