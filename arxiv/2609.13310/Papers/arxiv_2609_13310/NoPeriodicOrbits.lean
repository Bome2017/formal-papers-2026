module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Nolbert
   Morales, Santiago F. Elena, Josep Sardanyes, "Polymerase-mediated quasispecies dynamics:
   bifurcations, complementation, and robustness of τ-tipping", arXiv:2609.13310 (v1),
   https://arxiv.org/abs/2609.13310. Original paper copyright (c) 2026 Edward A. Turner,
   Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2609_13310.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Existence of Periodic Orbits in the Non-Delayed Full Quasispecies Model

Formalizes the Bendixson--Dulac divergence identities, cooperative planar exclusion of nonconstant
periodic orbits, ratio ODE reductions, and Proposition 4 (non-existence of nonconstant periodic
orbits in $\mathcal{D}$, plus the $k_1 \ge 0$ generalization) under standard Lean axioms, from
Edward A. Turner, Francisco Crespo, Nolbert Morales, Santiago F. Elena, and Josep Sardanyés,
*Polymerase-mediated quasispecies dynamics: bifurcations, complementation, and robustness of
$\tau$-tipping* (`arXiv:2609.13310v1`).

## Main declarations

- `Papers.arxiv_2609_13310.planarReducedField`, `Papers.arxiv_2609_13310.dulacWeight`,
  `Papers.arxiv_2609_13310.dulacDivergence_planarReduced`,
  `Papers.arxiv_2609_13310.dulacDivergence_boundarySubsystem`
- `Papers.arxiv_2609_13310.eq_const_of_periodic_planarReduced`
- `Papers.arxiv_2609_13310.no_nonconstant_periodic_fullODESolution_of_k1_nonneg`,
  `Papers.arxiv_2609_13310.prop4_no_nonconstant_periodic_fullODESolution` (and `_of_mem_init`)

## Source correspondence

- Section 3.1.3 (`\label{sec:3.1.3}`, `Turner_et_al_JMB.tex`
  lines 513–618).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_13310

open Filter MeasureTheory Set
open scoped Topology

/-! ### Planar reduced system and Bendixson--Dulac divergence identities -/

/-- Planar reduced vector field $(x, p) \mapsto (x(Ap(1 - Bx) - \varepsilon),
k_0 x(1 - Cp) - \varepsilon p)$ arising along constant-ratio periodic solutions and on the
master-free boundary subsystem. -/
def planarReducedField (A B C k₀ ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (A * z.2 * (1 - B * z.1) - ε), k₀ * z.1 * (1 - C * z.2) - ε * z.2)

theorem planarReducedField_def (A B C k₀ ε : ℝ) (z : ℝ × ℝ) :
    planarReducedField A B C k₀ ε z =
      (z.1 * (A * z.2 * (1 - B * z.1) - ε), k₀ * z.1 * (1 - C * z.2) - ε * z.2) := by rfl

@[simp, grind =]
lemma planarReducedField_fst (A B C k₀ ε : ℝ) (z : ℝ × ℝ) :
    (planarReducedField A B C k₀ ε z).1 = z.1 * (A * z.2 * (1 - B * z.1) - ε) := by rfl

@[simp, grind =]
lemma planarReducedField_snd (A B C k₀ ε : ℝ) (z : ℝ × ℝ) :
    (planarReducedField A B C k₀ ε z).2 = k₀ * z.1 * (1 - C * z.2) - ε * z.2 := by rfl

/-- Dulac multiplier $\mathcal{B}(x, p) = 1 / (x p)$ on the positive quadrant. -/
noncomputable def dulacWeight (z : ℝ × ℝ) : ℝ := 1 / (z.1 * z.2)

theorem dulacWeight_def (z : ℝ × ℝ) : dulacWeight z = 1 / (z.1 * z.2) := by rfl

@[simp, grind =]
lemma dulacWeight_apply (x p : ℝ) : dulacWeight (x, p) = 1 / (x * p) := by rfl

/-- Exact partial derivative with respect to $x$ of $\mathcal{B}(x, p) \dot{x}$ for the planar
reduced vector field. -/
theorem hasDerivAt_dulac_planarReduced_fst (A B C k₀ ε x p : ℝ) (hx : x ≠ 0) (hp : p ≠ 0) :
    HasDerivAt (fun s ↦ dulacWeight (s, p) * (planarReducedField A B C k₀ ε (s, p)).1)
      (-A * B) x := by
  refine ((hasDerivAt_id x).const_mul B |>.const_sub 1 |>.const_mul A |>.sub_const (ε / p)
    |>.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with s hs
  simp only [dulacWeight_apply, planarReducedField_fst, id_eq]; field_simp [hs, hp]

/-- Exact partial derivative with respect to $p$ of $\mathcal{B}(x, p) \dot{p}$ for the planar
reduced vector field. -/
theorem hasDerivAt_dulac_planarReduced_snd (A B C k₀ ε x p : ℝ) (hx : x ≠ 0) (hp : p ≠ 0) :
    HasDerivAt (fun s ↦ dulacWeight (x, s) * (planarReducedField A B C k₀ ε (x, s)).2)
      (-k₀ / p ^ 2) p := by
  have hlin : HasDerivAt (fun s ↦ k₀ * s⁻¹ - k₀ * C - ε / x) (-k₀ / p ^ 2) p := by
    convert ((hasDerivAt_inv hp).const_mul k₀).sub_const (k₀ * C + ε / x) using 1 <;>
      [ext s; skip] <;> ring
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hp] with s hs
  simp only [dulacWeight_apply, planarReducedField_snd]; field_simp [hx, hs]

/-- Exact Bendixson--Dulac divergence identity
$\partial_x (\mathcal{B} \dot{x}) + \partial_p (\mathcal{B} \dot{p}) = -AB - k_0 / p^2$. -/
theorem dulacDivergence_planarReduced (A B C k₀ ε x p : ℝ) (hx : x ≠ 0) (hp : p ≠ 0) :
    deriv (fun s ↦ dulacWeight (s, p) * (planarReducedField A B C k₀ ε (s, p)).1) x +
      deriv (fun s ↦ dulacWeight (x, s) * (planarReducedField A B C k₀ ε (x, s)).2) p =
      -A * B - k₀ / p ^ 2 := by
  rw [(hasDerivAt_dulac_planarReduced_fst A B C k₀ ε x p hx hp).deriv,
    (hasDerivAt_dulac_planarReduced_snd A B C k₀ ε x p hx hp).deriv]; ring

/-- Strict negativity of the Bendixson--Dulac divergence for $A > 0$, $B > 0$, $k_0 \ge 0$. -/
theorem dulacDivergence_planarReduced_lt_zero (A B C k₀ ε x p : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hk₀ : 0 ≤ k₀) (hx : x ≠ 0) (hp : p ≠ 0) :
    deriv (fun s ↦ dulacWeight (s, p) * (planarReducedField A B C k₀ ε (s, p)).1) x +
      deriv (fun s ↦ dulacWeight (x, s) * (planarReducedField A B C k₀ ε (x, s)).2) p < 0 := by
  rw [dulacDivergence_planarReduced A B C k₀ ε x p hx hp]
  linarith [mul_pos hA hB, div_nonneg hk₀ (sq_nonneg p)]

/-- Specialization of the Bendixson--Dulac divergence identity to the $x_0 = p_0 = 0$ boundary
subsystem with $A = (1 - \gamma) r_1$, $B = C = 1$, and $k_0 = k_1$. -/
theorem dulacDivergence_boundarySubsystem (r₁ γ k₁ ε x₁ p₁ : ℝ)
    (hγ : γ < 1) (hr₁ : 0 < r₁) (hk₁ : 0 ≤ k₁) (hx₁ : x₁ ≠ 0) (hp₁ : p₁ ≠ 0) :
    deriv (fun s ↦ dulacWeight (s, p₁) *
        (planarReducedField ((1 - γ) * r₁) 1 1 k₁ ε (s, p₁)).1) x₁ +
      deriv (fun s ↦ dulacWeight (x₁, s) *
        (planarReducedField ((1 - γ) * r₁) 1 1 k₁ ε (x₁, s)).2) p₁ =
        -(1 - γ) * r₁ - k₁ / p₁ ^ 2 ∧
      deriv (fun s ↦ dulacWeight (s, p₁) *
        (planarReducedField ((1 - γ) * r₁) 1 1 k₁ ε (s, p₁)).1) x₁ +
      deriv (fun s ↦ dulacWeight (x₁, s) *
        (planarReducedField ((1 - γ) * r₁) 1 1 k₁ ε (x₁, s)).2) p₁ < 0 := by
  refine ⟨?_, dulacDivergence_planarReduced_lt_zero ((1 - γ) * r₁) 1 1 k₁ ε x₁ p₁
    (mul_pos (sub_pos.mpr hγ) hr₁) one_pos hk₁ hx₁ hp₁⟩
  rw [dulacDivergence_planarReduced ((1 - γ) * r₁) 1 1 k₁ ε x₁ p₁ hx₁ hp₁]; ring

/-! ### Elementary calculus, periodicity, and Kamke comparison helpers -/

private lemma continuous_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t)
    (t₁ t₂ : ℝ) : f t₁ = f t₂ :=
  is_const_of_fderiv_eq_zero (fun t ↦ (hf t).differentiableAt)
    (fun t ↦ by ext; simp [(hf t).hasFDerivAt.fderiv]) t₁ t₂

private lemma exists_add_nsmul_ge {T : ℝ} (hT : 0 < T) (a t : ℝ) : ∃ n : ℕ, a ≤ t + n • T :=
  let ⟨n, hn⟩ := exists_nat_gt ((a - t) / T)
  ⟨n, by have := (div_lt_iff₀ hT).mp hn; simp only [nsmul_eq_mul]; linarith⟩

private lemma integratingFactor_const_of_hasDerivAt_mul (f g : ℝ → ℝ) (hg : Continuous g)
    (hf : ∀ t, HasDerivAt f (g t * f t) t) (t₁ t : ℝ) :
    Real.exp (-∫ s in t₁..t, g s) * f t = f t₁ := by
  let G : ℝ → ℝ := fun u ↦ ∫ s in t₁..u, g s
  have hG (u : ℝ) : HasDerivAt G (g u) u := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable t₁ u) (hg.stronglyMeasurableAtFilter volume (𝓝 u)) hg.continuousAt
  have hc := eq_const_of_hasDerivAt_zero
    (fun u ↦ by convert ((hG u).neg.exp).mul (hf u) using 1; ring) t t₁
  change Real.exp (-G t) * f t = Real.exp (-G t₁) * f t₁ at hc
  rwa [show G t₁ = 0 from intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at hc

private lemma nonneg_of_hasDerivAt_mul {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ t, HasDerivAt f (g t * f t) t) (hf0 : 0 ≤ f 0) (t : ℝ) : 0 ≤ f t :=
  nonneg_of_mul_nonneg_right
    (hf0.trans_eq (integratingFactor_const_of_hasDerivAt_mul f g hg hf 0 t).symm) (Real.exp_pos _)

private lemma pos_of_hasDerivAt_mul {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ t, HasDerivAt f (g t * f t) t) {t₁ : ℝ} (hf₁ : 0 < f t₁) (t : ℝ) : 0 < f t := by
  have hc := integratingFactor_const_of_hasDerivAt_mul f g hg hf t₁ t
  have := Real.exp_pos (-∫ s in t₁..t, g s); nlinarith

private lemma pos_of_nonneg_of_deriv_pos_at_zero {f f' : ℝ → ℝ} (hf0 : ∀ s, 0 ≤ f s)
    (hf : ∀ t, f t = 0 → HasDerivAt f (f' t) t ∧ 0 < f' t) (t : ℝ) : 0 < f t := by
  refine lt_of_le_of_ne (hf0 t) fun heq ↦ ?_
  obtain ⟨hd, hpos⟩ := hf t heq.symm
  linarith [IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun s ↦ by
    linarith [hf0 s, heq]) hd]

private lemma eq_const_of_periodic_hasDerivAt_linear (f g : ℝ → ℝ) {T c a : ℝ}
    (hT : 0 < T) (hf_per : Function.Periodic f T) (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) (hc : c ≠ 0)
    (hf_deriv : ∀ t, HasDerivAt f (c * g t * (f t - a)) t) (t : ℝ) : f t = a := by
  have hmul (u : ℝ) : Real.exp (-∫ s in (0 : ℝ)..u, c * g s) * (f u - a) = f 0 - a :=
    integratingFactor_const_of_hasDerivAt_mul (fun s ↦ f s - a) (fun s ↦ c * g s)
      (continuous_const.mul hg_cont) (fun s ↦ (hf_deriv s).sub_const a) 0 u
  have hT_eq := hmul T; rw [hf_per.eq, intervalIntegral.integral_const_mul] at hT_eq
  have hIT := intervalIntegral.intervalIntegral_pos_of_pos
    (hg_cont.intervalIntegrable 0 T) hg_pos hT
  have hne : Real.exp (-(c * ∫ s in (0 : ℝ)..T, g s)) - 1 ≠ 0 := by
    rw [ne_eq, sub_eq_zero, Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero]
    exact not_or.mpr ⟨hc, hIT.ne'⟩
  have hfa0 : f 0 - a = 0 := (mul_eq_zero.mp (by
    linarith : (Real.exp (-(c * ∫ s in (0 : ℝ)..T, g s)) - 1) * (f 0 - a) = 0)).resolve_left hne
  have ht_eq := hmul t; rw [hfa0] at ht_eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht_eq).resolve_left (Real.exp_pos _).ne')

private lemma eq_zero_of_periodic_hasDerivAt_neg_mul {f : ℝ → ℝ} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hf_per : Function.Periodic f T)
    (hf_deriv : ∀ t, HasDerivAt f (-ε * f t) t) (t : ℝ) : f t = 0 :=
  eq_const_of_periodic_hasDerivAt_linear f (fun _ ↦ 1) hT hf_per continuous_const
    (fun _ ↦ one_pos) (neg_ne_zero.mpr hε.ne') (fun s ↦ by simpa using hf_deriv s) t

private lemma periodic_exists_isMin_global {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    ∃ t₀ : ℝ, ∀ t : ℝ, f t₀ ≤ f t := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hf_cont.continuousOn
  exact ⟨t₀, fun t ↦ by
    rw [← Int.fract_div_mul_self_add_zsmul_eq T t hT.ne', (hf_per.zsmul ⌊t / T⌋) _]
    exact ht₀ (Ico_subset_Icc_self (Int.fract_div_mul_self_mem_Ico T t hT))⟩

private lemma forall_pos_on_Icc_of_deriv_pos_at_zero {n : ℕ} (b : ℝ)
    (φ φ' : Fin n → ℝ → ℝ) (hcont : ∀ i, ContinuousOn (φ i) (Icc 0 b))
    (hderiv : ∀ i, ∀ t ∈ Ioc 0 b, HasDerivAt (φ i) (φ' i t) t) (h0 : ∀ i, 0 < φ i 0)
    (hcross : ∀ i, ∀ t ∈ Ioc 0 b, (∀ j, 0 ≤ φ j t) → φ i t = 0 → 0 < φ' i t) :
    ∀ i, ∀ t ∈ Icc 0 b, 0 < φ i t := by
  by_contra hnot; push Not at hnot; obtain ⟨i₁, t₁, ht₁_mem, ht₁_le⟩ := hnot
  let S : Set ℝ := ⋃ i : Fin n, (Icc 0 b ∩ {t | φ i t ≤ 0})
  have hS_closed : IsClosed S := isClosed_iUnion_of_finite fun i ↦
    (hcont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ by rcases mem_iUnion.mp ht with ⟨_, h, _⟩; exact h.1⟩
  let t₀ := sInf S
  rcases mem_iUnion.mp
      (hS_closed.csInf_mem ⟨t₁, mem_iUnion.mpr ⟨i₁, ht₁_mem, ht₁_le⟩⟩ hS_bdd) with
    ⟨i₀, ht₀_Icc, hi₀_le⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h0eq ↦
    absurd (h0 i₀) (by simpa [t₀, ← h0eq] using hi₀_le : φ i₀ 0 ≤ 0).not_gt
  have h_prev_pos (j : Fin n) (t : ℝ) (ht : t ∈ Ico 0 t₀) : 0 < φ j t := by
    by_contra hle; exact (csInf_le hS_bdd (mem_iUnion.mpr
      ⟨j, ⟨ht.1, ht.2.le.trans ht₀_Icc.2⟩, not_lt.mp hle⟩)).not_gt ht.2
  have h_all_nn (j : Fin n) : 0 ≤ φ j t₀ := ContinuousWithinAt.closure_le
    (by rw [closure_Ico ht₀_pos.ne]; exact right_mem_Icc.mpr ht₀_pos.le) continuousWithinAt_const
    ((hcont j t₀ ht₀_Icc).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_Icc.2)))
    (fun t ht ↦ (h_prev_pos j t ht).le)
  have hi₀_eq : φ i₀ t₀ = 0 := le_antisymm hi₀_le (h_all_nn i₀)
  have hpos_deriv := hcross i₀ t₀ ⟨ht₀_pos, ht₀_Icc.2⟩ h_all_nn hi₀_eq
  have hslope_le : ∀ᶠ t in 𝓝[<] t₀, slope (φ i₀) t₀ t ≤ 0 := by
    filter_upwards [Ico_mem_nhdsLT ht₀_pos] with t ht
    rw [slope_def_field, hi₀_eq, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (h_prev_pos i₀ t ht).le (sub_nonpos.mpr ht.2.le)
  exact hpos_deriv.not_ge (le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
    (hderiv i₀ t₀ ⟨ht₀_pos, ht₀_Icc.2⟩)).mono_left
      (nhdsWithin_mono _ (fun _ ht ↦ ne_of_lt ht))) hslope_le)

private lemma forall_nonneg_on_Icc_of_exp_barrier {n : ℕ} (b L : ℝ) (hb : 0 ≤ b)
    (g g' : Fin n → ℝ → ℝ) (hcont : ∀ i, ContinuousOn (g i) (Icc 0 b))
    (hderiv : ∀ i, ∀ t ∈ Ioc 0 b, HasDerivAt (g i) (g' i t) t) (h0 : ∀ i, 0 ≤ g i 0)
    (hcross : ∀ i, ∀ t ∈ Ioc 0 b, ∀ w > 0, (∀ j, -w ≤ g j t) → g i t = -w →
      0 < g' i t + L * w) : ∀ i, 0 ≤ g i b := by
  have hpert (i : Fin n) (η : ℝ) (hη : 0 < η) : 0 < g i b + η * Real.exp (L * b) := by
    let w : ℝ → ℝ := fun t ↦ η * Real.exp (L * t)
    have hw_d (t : ℝ) : HasDerivAt w (L * w t) t := by
      simpa [w, mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id t).const_mul L).exp).const_mul η
    exact forall_pos_on_Icc_of_deriv_pos_at_zero b (fun j t ↦ g j t + w t)
      (fun j t ↦ g' j t + L * w t)
      (fun j ↦ (hcont j).add (by dsimp only [w]; fun_prop : Continuous w).continuousOn)
      (fun j t ht ↦ (hderiv j t ht).add (hw_d t))
      (fun j ↦ by simp only [w, mul_zero, Real.exp_zero, mul_one]; linarith [h0 j])
      (fun j t ht hall hzero ↦ hcross j t ht (w t) (mul_pos hη (Real.exp_pos _))
        (fun k ↦ by linarith [hall k]) (by linarith)) i b (right_mem_Icc.mpr hb)
  intro i; by_contra hlt; rw [not_le] at hlt; have hexp := Real.exp_pos (L * b)
  have hc := hpert i (-g i b / (2 * Real.exp (L * b)))
    (div_pos (neg_pos.mpr hlt) (mul_pos two_pos hexp))
  have hm : -g i b / (2 * Real.exp (L * b)) * Real.exp (L * b) = -g i b / 2 := by
    field_simp [hexp.ne']
  linarith

private lemma planarReduced_kamke_mono {A B C k₀ ε : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hk₀ : 0 < k₀) (hε : 0 < ε)
    {x₁ p₁ x₂ p₂ : ℝ → ℝ}
    (h1 : ∀ s, 0 < x₁ s ∧ B * x₁ s < 1 ∧ 0 < p₁ s ∧ C * p₁ s < 1)
    (h2 : ∀ s, 0 < x₂ s ∧ B * x₂ s < 1 ∧ 0 < p₂ s ∧ C * p₂ s < 1)
    (hx₁ : ∀ s, HasDerivAt x₁ (x₁ s * (A * p₁ s * (1 - B * x₁ s) - ε)) s)
    (hp₁ : ∀ s, HasDerivAt p₁ (k₀ * x₁ s * (1 - C * p₁ s) - ε * p₁ s) s)
    (hx₂ : ∀ s, HasDerivAt x₂ (x₂ s * (A * p₂ s * (1 - B * x₂ s) - ε)) s)
    (hp₂ : ∀ s, HasDerivAt p₂ (k₀ * x₂ s * (1 - C * p₂ s) - ε * p₂ s) s)
    (hx0 : x₁ 0 ≤ x₂ 0) (hp0 : p₁ 0 ≤ p₂ 0) {s : ℝ} (hs : 0 ≤ s) :
    x₁ s ≤ x₂ s ∧ p₁ s ≤ p₂ s := by
  let L : ℝ := A / C + A / B + k₀ + 1
  have hL₁ : A / C + A / B < L := by dsimp only [L]; linarith
  have hL₂ : k₀ < L := by have := div_pos hA hC; have := div_pos hA hB; dsimp only [L]; linarith
  have hx₁c := continuous_of_hasDerivAt hx₁; have hp₁c := continuous_of_hasDerivAt hp₁
  have hx₂c := continuous_of_hasDerivAt hx₂; have hp₂c := continuous_of_hasDerivAt hp₂
  let g : Fin 2 → ℝ → ℝ | 0 => fun t ↦ x₂ t - x₁ t | 1 => fun t ↦ p₂ t - p₁ t
  let g' : Fin 2 → ℝ → ℝ
    | 0 => fun t ↦ x₂ t * (A * p₂ t * (1 - B * x₂ t) - ε) -
        x₁ t * (A * p₁ t * (1 - B * x₁ t) - ε)
    | 1 => fun t ↦ (k₀ * x₂ t * (1 - C * p₂ t) - ε * p₂ t) -
        (k₀ * x₁ t * (1 - C * p₁ t) - ε * p₁ t)
  have hres := forall_nonneg_on_Icc_of_exp_barrier s L hs g g'
    (fun i ↦ by fin_cases i <;> exact Continuous.continuousOn (by dsimp only [g]; fun_prop))
    (fun i t _ ↦ by fin_cases i <;> [exact (hx₂ t).sub (hx₁ t); exact (hp₂ t).sub (hp₁ t)])
    (fun i ↦ by fin_cases i <;> dsimp only [g] <;> linarith)
    (fun i t _ w hw_pos hall hzero ↦ by
      have ⟨hx₁p, hBx₁, _, _⟩ := h1 t; have ⟨hx₂p, _, hp₂p, hCp₂⟩ := h2 t
      fin_cases i
      · have hu : x₂ t - x₁ t = -w := hzero; have hv : -w ≤ p₂ t - p₁ t := hall 1
        have hident : x₂ t * (A * p₂ t * (1 - B * x₂ t) - ε) -
            x₁ t * (A * p₁ t * (1 - B * x₁ t) - ε) =
            (A * p₂ t * (1 - B * (x₁ t + x₂ t)) - ε) * (x₂ t - x₁ t) +
              A * x₁ t * (1 - B * x₁ t) * (p₂ t - p₁ t) := by ring
        have hα : A * p₂ t * (1 - B * (x₁ t + x₂ t)) - ε < A / C := by
          have := mul_lt_of_lt_one_right (mul_pos hA hp₂p)
            (by linarith [mul_pos hB (add_pos hx₁p hx₂p)] : 1 - B * (x₁ t + x₂ t) < 1)
          linarith [(lt_div_iff₀ hC).mpr (by nlinarith : A * p₂ t * C < A)]
        have hβ₀ : 0 < A * x₁ t * (1 - B * x₁ t) := mul_pos (mul_pos hA hx₁p) (sub_pos.mpr hBx₁)
        have hβ₁ : A * x₁ t * (1 - B * x₁ t) < A / B :=
          (mul_lt_of_lt_one_right (mul_pos hA hx₁p)
            (by linarith [mul_pos hB hx₁p] : 1 - B * x₁ t < 1)).trans
            ((lt_div_iff₀ hB).mpr (by nlinarith))
        have := mul_pos (sub_pos.mpr hL₁) hw_pos; dsimp only [g']; rw [hident, hu]; nlinarith
      · have hv : p₂ t - p₁ t = -w := hzero; have hu : -w ≤ x₂ t - x₁ t := hall 0
        have hident : (k₀ * x₂ t * (1 - C * p₂ t) - ε * p₂ t) -
            (k₀ * x₁ t * (1 - C * p₁ t) - ε * p₁ t) =
            k₀ * (1 - C * p₂ t) * (x₂ t - x₁ t) + (-k₀ * C * x₁ t - ε) * (p₂ t - p₁ t) := by ring
        have hγ₀ : 0 < k₀ * (1 - C * p₂ t) := mul_pos hk₀ (sub_pos.mpr hCp₂)
        have hγ₁ : k₀ * (1 - C * p₂ t) < k₀ := by have := mul_pos hC hp₂p; nlinarith
        have hδ : -k₀ * C * x₁ t - ε < 0 := by linarith [mul_pos (mul_pos hk₀ hC) hx₁p]
        have := mul_pos (sub_pos.mpr hL₂) hw_pos; dsimp only [g']; rw [hident, hv]; nlinarith)
  exact ⟨sub_nonneg.mp (hres 0), sub_nonneg.mp (hres 1)⟩

/-! ### Cooperative planar exclusion of nonconstant periodic orbits -/

/-- Any $T$-periodic solution $(x, p)$ of the planar reduced system remaining strictly inside
$\{(x, p) : x > 0, Bx < 1, p > 0, Cp < 1\}$ is constant. -/
theorem eq_const_of_periodic_planarReduced {A B C k₀ ε T : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hk₀ : 0 < k₀) (hε : 0 < ε) (hT : 0 < T)
    {x p : ℝ → ℝ} (hx_per : Function.Periodic x T) (hp_per : Function.Periodic p T)
    (hdom : ∀ t, 0 < x t ∧ B * x t < 1 ∧ 0 < p t ∧ C * p t < 1)
    (hx_deriv : ∀ t, HasDerivAt x (x t * (A * p t * (1 - B * x t) - ε)) t)
    (hp_deriv : ∀ t, HasDerivAt p (k₀ * x t * (1 - C * p t) - ε * p t) t) :
    ∀ t, x t = x 0 ∧ p t = p 0 := by
  have hx_cont := continuous_of_hasDerivAt hx_deriv
  have hp_cont := continuous_of_hasDerivAt hp_deriv
  obtain ⟨t₀, ht₀_min⟩ := periodic_exists_isMin_global hT hx_cont hx_per
  have hx0_eq : x t₀ * (A * p t₀ * (1 - B * x t₀) - ε) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall ht₀_min) (hx_deriv t₀)
  have hε_eq : A * p t₀ * (1 - B * x t₀) = ε :=
    sub_eq_zero.mp ((mul_eq_zero.mp hx0_eq).resolve_left (hdom t₀).1.ne')
  let p'₀ : ℝ := k₀ * x t₀ * (1 - C * p t₀) - ε * p t₀
  have hsx (a r : ℝ) : HasDerivAt (fun s ↦ x (a + s))
      (x (a + r) * (A * p (a + r) * (1 - B * x (a + r)) - ε)) r := by
    simpa only [Function.comp_def, mul_one] using
      (hx_deriv (a + r)).comp r ((hasDerivAt_id r).const_add a)
  have hsp (a r : ℝ) : HasDerivAt (fun s ↦ p (a + s))
      (k₀ * x (a + r) * (1 - C * p (a + r)) - ε * p (a + r)) r := by
    simpa only [Function.comp_def, mul_one] using
      (hp_deriv (a + r)).comp r ((hasDerivAt_id r).const_add a)
  have htend_p : Tendsto (slope p t₀) (𝓝[>] t₀) (𝓝 p'₀) :=
    (hasDerivAt_iff_tendsto_slope.mp (hp_deriv t₀)).mono_left
      (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt ht))
  rcases lt_trichotomy p'₀ 0 with hp_lt | hp_eq | hp_gt
  · obtain ⟨b, hb_gt, hb_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (htend_p (Iio_mem_nhds hp_lt))
    change t₀ < b at hb_gt; let m : ℝ := (t₀ + b) / 2
    have hm_gt : t₀ < m := by dsimp only [m]; linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope x
      (fun t ↦ x t * (A * p t * (1 - B * x t) - ε)) hm_gt hx_cont.continuousOn
      (fun t _ ↦ hx_deriv t)
    have hcb : c ∈ Ioo t₀ b := ⟨hc_mem.1, by dsimp only [m] at hc_mem; linarith [hc_mem.2]⟩
    have hs : slope p t₀ c < 0 := hb_sub hcb
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hcb.1), zero_mul] at hs
    have ⟨hxcp, hBxc, _, _⟩ := hdom c
    have hBx_le : 1 - B * x c ≤ 1 - B * x t₀ := by have := ht₀_min c; nlinarith
    have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith : p c < p t₀) hA)
      (sub_pos.mpr hBxc)
    have h3 := mul_le_mul_of_nonneg_left hBx_le (mul_pos hA (hdom t₀).2.2.1).le
    have hxc_neg : x c * (A * p c * (1 - B * x c) - ε) < 0 :=
      mul_neg_of_pos_of_neg hxcp (by linarith)
    have hslope_nn : 0 ≤ (x m - x t₀) / (m - t₀) :=
      div_nonneg (sub_nonneg.mpr (ht₀_min m)) (sub_pos.mpr hm_gt).le
    linarith
  · have hcx (r : ℝ) : HasDerivAt (fun _ ↦ x t₀)
        (x t₀ * (A * p t₀ * (1 - B * x t₀) - ε)) r := by
      simpa [hε_eq] using hasDerivAt_const r (x t₀)
    have hcp (r : ℝ) : HasDerivAt (fun _ ↦ p t₀)
        (k₀ * x t₀ * (1 - C * p t₀) - ε * p t₀) r := by
      simpa [p'₀, hp_eq] using hasDerivAt_const r (p t₀)
    have hconst_shift (s : ℝ) (hs : 0 ≤ s) : x (t₀ + s) = x t₀ ∧ p (t₀ + s) = p t₀ :=
      have h1 := planarReduced_kamke_mono hA hB hC hk₀ hε (fun _ ↦ hdom t₀) (fun r ↦ hdom (t₀ + r))
        hcx hcp (hsx t₀) (hsp t₀) (by simp) (by simp) hs
      have h2 := planarReduced_kamke_mono hA hB hC hk₀ hε (fun r ↦ hdom (t₀ + r)) (fun _ ↦ hdom t₀)
        (hsx t₀) (hsp t₀) hcx hcp (by simp) (by simp) hs
      ⟨le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩
    have hconst_all (t : ℝ) : x t = x t₀ ∧ p t = p t₀ := by
      obtain ⟨n, hn⟩ := exists_add_nsmul_ge hT t₀ t
      have ht_eq : t + n • T = t₀ + (t + n • T - t₀) := (add_sub_cancel _ _).symm
      rw [← (hx_per.nsmul n) t, ← (hp_per.nsmul n) t, ht_eq]
      exact hconst_shift _ (sub_nonneg.mpr hn)
    exact fun t ↦ ⟨(hconst_all t).1.trans (hconst_all 0).1.symm,
      (hconst_all t).2.trans (hconst_all 0).2.symm⟩
  · have hev : ∀ᶠ t in 𝓝[>] t₀, 0 < slope p t₀ t := htend_p (Ioi_mem_nhds hp_gt)
    obtain ⟨t₁, ht₁_pos, ht₁_gt⟩ := Filter.Eventually.and hev self_mem_nhdsWithin |>.exists
    change t₀ < t₁ at ht₁_gt; let δ : ℝ := t₁ - t₀
    have hp_δ : p t₀ < p (t₀ + δ) := by
      rw [show t₀ + δ = t₁ by simp only [δ]; ring]
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr ht₁_gt)] at ht₁_pos; linarith
    have hkamke (s : ℝ) (hs : 0 ≤ s) : p (t₀ + s) ≤ p (t₀ + δ + s) :=
      (planarReduced_kamke_mono hA hB hC hk₀ hε (fun r ↦ hdom (t₀ + r)) (fun r ↦ hdom (t₀ + δ + r))
        (hsx t₀) (hsp t₀) (hsx (t₀ + δ)) (hsp (t₀ + δ))
        (by simpa using ht₀_min (t₀ + δ)) (by simpa using hp_δ.le) hs).2
    let v : ℝ → ℝ := fun s ↦ p (t₀ + δ + s) - p (t₀ + s)
    have hint_pos : 0 < ∫ s in (0 : ℝ)..T, v s := intervalIntegral.integral_pos hT
      (by fun_prop : Continuous v).continuousOn (fun s hs ↦ sub_nonneg.mpr (hkamke s hs.1.le))
      ⟨0, left_mem_Icc.mpr hT.le, sub_pos.mpr (by simpa using hp_δ)⟩
    have hi (a : ℝ) : IntervalIntegrable (fun s ↦ p (a + s)) volume 0 T :=
      (hp_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 T
    have hint_zero : ∫ s in (0 : ℝ)..T, v s = 0 := by
      rw [intervalIntegral.integral_sub (hi (t₀ + δ)) (hi t₀),
        intervalIntegral.integral_comp_add_left p (t₀ + δ),
        intervalIntegral.integral_comp_add_left p t₀, add_zero, add_zero,
        hp_per.intervalIntegral_add_eq (t₀ + δ) 0, hp_per.intervalIntegral_add_eq t₀ 0, sub_self]
    exact absurd hint_zero hint_pos.ne'

/-! ### Positive invariance, strict bounds, ratio ODEs, and Proposition 4 -/

private lemma fullODESolution_periodic_univ_of_Ici {r₀ r₁ μ γ k₀ k₁ ε εₚ T : ℝ}
    (hT : 0 < T) {x : ℝ → Fin 4 → ℝ} (hx_per : Function.Periodic x T)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Set.Ici 0)) :
    IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x Set.univ := by
  have hsol := (isFullODESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ x (Set.Ici 0)).mp hx_sol
  rw [isFullODESolution_def]; intro t _ i
  obtain ⟨n, ht_mem⟩ := exists_add_nsmul_ge hT 1 t
  have ht_pos : 0 < t + n • T := by linarith
  have hder := ((hsol (t + n • T) ht_pos.le i).hasDerivAt (Ici_mem_nhds ht_pos)).comp t
    ((hasDerivAt_id t).add_const (n • T))
  have hfun : (fun s ↦ x (s + n • T) i) = (fun s ↦ x s i) :=
    funext fun s ↦ congrFun ((hx_per.nsmul n) s) i
  have hder' : HasDerivAt (fun s ↦ x s i) (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) t := by
    simpa only [Function.comp_def, id_eq, hfun, (hx_per.nsmul n) t, mul_one] using hder
  exact hder'.hasDerivWithinAt

private lemma le_one_of_deriv_neg_at_one {b : ℝ} (f f' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc 0 b)) (hf0 : f 0 ≤ 1)
    (hf_deriv : ∀ t ∈ Ico 0 b, f t = 1 → HasDerivAt f (f' t) t ∧ f' t < 0) :
    ∀ t ∈ Icc 0 b, f t ≤ 1 := by
  intro t₁ ht₁; by_contra hlt; rw [not_le] at hlt
  let S : Set ℝ := Icc 0 t₁ ∩ {t | f t ≤ 1}
  have hS_closed : IsClosed S :=
    (hf_cont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t₁, fun _ h ↦ h.1.2⟩
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, ⟨left_mem_Icc.mpr ht₁.1, hf0⟩⟩ hS_bdd
  have ht₀_lt : t₀ < t₁ :=
    lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ hlt.not_ge (by simpa [t₀, heq] using ht₀_mem.2)
  have h_gt (t : ℝ) (ht : t ∈ Ioc t₀ t₁) : 1 < f t := by
    by_contra hle
    exact (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hle⟩).not_gt ht.1
  have heq1 : f t₀ = 1 := le_antisymm ht₀_mem.2 <| ContinuousWithinAt.closure_le
    (by rw [closure_Ioc ht₀_lt.ne]; exact left_mem_Icc.mpr ht₀_lt.le) continuousWithinAt_const
    ((hf_cont t₀ ⟨ht₀_mem.1.1, ht₀_lt.le.trans ht₁.2⟩).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀_mem.1.1 ht₁.2)))
    (fun t ht ↦ (h_gt t ht).le)
  obtain ⟨hd, hneg⟩ := hf_deriv t₀ ⟨ht₀_mem.1.1, ht₀_lt.trans_le ht₁.2⟩ heq1
  have hslope_ge : ∀ᶠ t in 𝓝[>] t₀, 0 ≤ slope f t₀ t := by
    filter_upwards [Ioc_mem_nhdsGT ht₀_lt] with t ht
    rw [slope_def_field, heq1]
    exact div_nonneg (sub_nonneg.mpr (h_gt t ht).le) (sub_pos.mpr ht.1).le
  exact hneg.not_ge (ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt ht))) hslope_ge)

private lemma mem_fullDomain_of_isFullODESolution_univ {r₀ r₁ μ γ k₀ k₁ ε : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hμ₀ : 0 ≤ μ) (hγ₀ : 0 ≤ γ) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hε : 0 < ε) {x : ℝ → Fin 4 → ℝ} (hx0 : x 0 ∈ fullDomain)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ) {b : ℝ} (hb : 0 ≤ b) :
    x b ∈ fullDomain := by
  have hsol (s : ℝ) (hs : s ∈ Set.univ) (i : Fin 4) :=
    ((isFullODESolution_def r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ).mp hx_sol s hs i).hasDerivAt
      Filter.univ_mem
  have hx0_mem := (mem_fullDomain_iff _).mp hx0
  have hx_cont (i : Fin 4) := continuous_of_hasDerivAt (hsol · trivial i)
  have hX_le : ∀ t ∈ Icc 0 b, x t 0 + x t 1 ≤ 1 := le_one_of_deriv_neg_at_one
    (fun t ↦ x t 0 + x t 1) (fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) 0 +
      fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) 1) (by fun_prop) (by linarith) fun t _ heq ↦
    ⟨(hsol t trivial 0).add (hsol t trivial 1), by
      simp only [fullVectorField_zero, fullVectorField_one]
      rw [show 1 - x t 0 - x t 1 = 0 by linarith]; simp only [mul_zero, zero_sub]; nlinarith⟩
  have hP_le : ∀ t ∈ Icc 0 b, x t 2 + x t 3 ≤ 1 := le_one_of_deriv_neg_at_one
    (fun t ↦ x t 2 + x t 3) (fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) 2 +
      fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) 3) (by fun_prop) (by linarith) fun t _ heq ↦
    ⟨(hsol t trivial 2).add (hsol t trivial 3), by
      simp only [fullVectorField_two, fullVectorField_three]
      rw [show 1 - x t 2 - x t 3 = 0 by linarith]; simp only [mul_zero, zero_sub]; nlinarith⟩
  have hx0_nn : ∀ t, 0 ≤ x t 0 := nonneg_of_hasDerivAt_mul
    (g := fun t ↦ (1 - μ) * γ * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) - ε) (by fun_prop)
    (fun s ↦ by convert hsol s trivial 0 using 1; simp only [fullVectorField_zero]; ring) hx0_mem.1
  obtain ⟨L, hL_pos, hLbnd⟩ : ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 b,
      μ * γ * x t 0 * (1 - x t 0 - x t 1) * (r₀ + r₁) +
        |(1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)| < L ∧
        k₁ * (1 - x t 2 - x t 3) < L := by
    let H : ℝ → ℝ := fun t ↦ μ * γ * x t 0 * (1 - x t 0 - x t 1) * (r₀ + r₁) +
      |(1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)| + |k₁ * (1 - x t 2 - x t 3)|
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.bddAbove_image
      (by dsimp only [H]; fun_prop : Continuous H).continuousOn
    refine ⟨max L₀ 0 + 1, by positivity, fun t ht ↦ ?_⟩
    have hle : H t ≤ max L₀ 0 := (hL₀ ⟨t, ht, rfl⟩).trans (le_max_left L₀ 0)
    have h1 : 0 ≤ μ * γ * x t 0 * (1 - x t 0 - x t 1) * (r₀ + r₁) := by
      have := hx0_nn t; have : 0 ≤ 1 - x t 0 - x t 1 := by linarith [hX_le t ht]
      positivity
    exact ⟨by dsimp only [H] at hle; linarith [abs_nonneg (k₁ * (1 - x t 2 - x t 3))], by
      dsimp only [H] at hle
      linarith [abs_nonneg ((1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)),
        le_abs_self (k₁ * (1 - x t 2 - x t 3))]⟩
  let g : Fin 3 → ℝ → ℝ | 0 => fun t ↦ x t 1 | 1 => fun t ↦ x t 2 | 2 => fun t ↦ x t 3
  let g' : Fin 3 → ℝ → ℝ
    | 0 => fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) 1
    | 1 => fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) 2
    | 2 => fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) 3
  have hpos3 := forall_nonneg_on_Icc_of_exp_barrier b L hb g g'
    (fun i ↦ by fin_cases i <;> exact Continuous.continuousOn (by dsimp only [g]; fun_prop))
    (fun i t _ ↦ by
      fin_cases i
      · exact hsol t trivial 1
      · exact hsol t trivial 2
      · exact hsol t trivial 3)
    (fun i ↦ by fin_cases i <;> dsimp only [g] <;> linarith [hx0_mem.2.1, hx0_mem.2.2])
    (fun i t ht w hw_pos hall hzero ↦ by
      have htIcc := Ioc_subset_Icc_self ht; have hx0t := hx0_nn t
      have h1Xt : 0 ≤ 1 - x t 0 - x t 1 := by linarith [hX_le t htIcc]
      have h1Pt : 0 ≤ 1 - x t 2 - x t 3 := by linarith [hP_le t htIcc]
      fin_cases i
      · have hx1_eq : x t 1 = -w := hzero
        have hR_lb : -((r₀ + r₁) * w) ≤ r₀ * x t 2 + r₁ * x t 3 :=
          by linarith [mul_le_mul_of_nonneg_left (hall 1 : -w ≤ x t 2) hr₀,
            mul_le_mul_of_nonneg_left (hall 2 : -w ≤ x t 3) hr₁]
        have ha : 0 ≤ μ * γ * x t 0 * (1 - x t 0 - x t 1) := by positivity
        have ht1 : -(μ * γ * x t 0 * (1 - x t 0 - x t 1) * (r₀ + r₁) * w) ≤
            μ * γ * x t 0 * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) := by
          convert mul_le_mul_of_nonneg_left hR_lb ha using 1 <;> ring
        have ht2 : -(|(1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)| * w) ≤
            (1 - γ) * (-w) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) := by
          convert mul_le_mul_of_nonpos_left
            (le_abs_self ((1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)))
            (neg_nonpos.mpr hw_pos.le) using 1 <;> ring
        have hL' := mul_lt_mul_of_pos_right (hLbnd t htIcc).1 hw_pos; rw [add_mul] at hL'
        dsimp only [g']; simp only [fullVectorField_one]
        rw [show (μ * γ * x t 0 + (1 - γ) * x t 1) * (r₀ * x t 2 + r₁ * x t 3) *
              (1 - x t 0 - x t 1) - ε * x t 1 =
            μ * γ * x t 0 * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) +
              (1 - γ) * (-w) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) +
              ε * w by rw [hx1_eq]; ring]
        linarith [mul_pos hε hw_pos]
      · have hp0_eq : x t 2 = -w := hzero
        have h0 : 0 ≤ k₀ * x t 0 * (1 - x t 2 - x t 3) := by positivity
        have hLw : 0 < (ε + L) * w := mul_pos (add_pos hε hL_pos) hw_pos
        dsimp only [g']; simp only [fullVectorField_two]; rw [hp0_eq] at h0 ⊢; linarith
      · have hp1_eq : x t 3 = -w := hzero
        have ht1 : -(k₁ * (1 - x t 2 - x t 3) * w) ≤ k₁ * x t 1 * (1 - x t 2 - x t 3) := by
          convert mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hall 0 : -w ≤ x t 1) hk₁) h1Pt using 1; ring
        have hL' := mul_lt_mul_of_pos_right (hLbnd t htIcc).2 hw_pos
        dsimp only [g']; simp only [fullVectorField_three]
        rw [show k₁ * x t 1 * (1 - x t 2 - x t 3) - ε * x t 3 =
          k₁ * x t 1 * (1 - x t 2 - x t 3) + ε * w by rw [hp1_eq]; ring]
        linarith [mul_pos hε hw_pos])
  have hb_mem := right_mem_Icc.mpr hb
  exact (mem_fullDomain_iff _).mpr
    ⟨hx0_nn b, hpos3 0, hpos3 1, hpos3 2, hX_le b hb_mem, hP_le b hb_mem⟩

private lemma fullODESolution_sum_lt_one_of_periodic {r₀ r₁ μ γ k₀ k₁ ε : ℝ}
    (hε : 0 < ε) {x : ℝ → Fin 4 → ℝ} (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ)
    (hx_dom : ∀ t, x t ∈ fullDomain) (t : ℝ) : x t 0 + x t 1 < 1 ∧ x t 2 + x t 3 < 1 := by
  have hsol (s : ℝ) (hs : s ∈ Set.univ) (i : Fin 4) :=
    ((isFullODESolution_def r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ).mp hx_sol s hs i).hasDerivAt
      Filter.univ_mem
  have hX (s : ℝ) : x s 0 + x s 1 ≤ 1 := ((mem_fullDomain_iff _).mp (hx_dom s)).2.2.2.2.1
  have hP (s : ℝ) : x s 2 + x s 3 ≤ 1 := ((mem_fullDomain_iff _).mp (hx_dom s)).2.2.2.2.2
  have hlt (i j : Fin 4) (h : ∀ s, x s i + x s j ≤ 1)
      (hd : x t i + x t j = 1 → fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) i +
        fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε (x t) j < 0) : x t i + x t j < 1 :=
    lt_of_not_ge fun hge ↦ (hd (le_antisymm (h t) hge)).ne (IsLocalMax.hasDerivAt_eq_zero
      (Eventually.of_forall fun s ↦ by dsimp; linarith [h s, le_antisymm (h t) hge])
      ((hsol t trivial i).add (hsol t trivial j)))
  exact ⟨hlt 0 1 hX fun heq ↦ by
      simp only [fullVectorField_zero, fullVectorField_one]
      rw [show 1 - x t 0 - x t 1 = 0 by linarith]; simp only [mul_zero, zero_sub]; nlinarith,
    hlt 2 3 hP fun heq ↦ by
      simp only [fullVectorField_two, fullVectorField_three]
      rw [show 1 - x t 2 - x t 3 = 0 by linarith]; simp only [mul_zero, zero_sub]; nlinarith⟩

private lemma fullODESolution_x0_pos_branch {r₀ r₁ μ γ k₀ k₁ ε T : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 ≤ r₁) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ)
    (hk₀ : 0 < k₀) (hk₁ : 0 ≤ k₁) (hε : 0 < ε) (hT : 0 < T)
    {x : ℝ → Fin 4 → ℝ} (hx_per : Function.Periodic x T)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ)
    (hx_dom : ∀ t, x t ∈ fullDomain) {t₁ : ℝ} (ht₁ : 0 < x t₁ 0) : ∀ t, x t = x 0 := by
  have hsol (s : ℝ) (hs : s ∈ Set.univ) (i : Fin 4) :=
    ((isFullODESolution_def r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ).mp hx_sol s hs i).hasDerivAt
      Filter.univ_mem
  have hx_cont (i : Fin 4) := continuous_of_hasDerivAt (hsol · trivial i)
  have hsum := fullODESolution_sum_lt_one_of_periodic hε hx_sol hx_dom
  let R : ℝ → ℝ := fun t ↦ r₀ * x t 2 + r₁ * x t 3
  let X : ℝ → ℝ := fun t ↦ x t 0 + x t 1; let P : ℝ → ℝ := fun t ↦ x t 2 + x t 3
  have hx0_pos : ∀ t, 0 < x t 0 := pos_of_hasDerivAt_mul
    (g := fun t ↦ (1 - μ) * γ * R t * (1 - X t) - ε) (by dsimp only [R, X]; fun_prop)
    (fun s ↦ by convert hsol s trivial 0 using 1; simp only [fullVectorField_zero]; ring) ht₁
  have hp0_pos : ∀ t, 0 < x t 2 := pos_of_nonneg_of_deriv_pos_at_zero
    (fun s ↦ ((mem_fullDomain_iff _).mp (hx_dom s)).2.2.1) fun s hs ↦ ⟨hsol s trivial 2, by
      simp only [fullVectorField_two, hs, sub_zero, mul_zero]
      exact mul_pos (mul_pos hk₀ (hx0_pos s)) (by linarith [(hsum s).2, hs])⟩
  have hR_pos (t : ℝ) : 0 < R t := by
    have : 0 ≤ x t 3 := ((mem_fullDomain_iff _).mp (hx_dom t)).2.2.2.1
    dsimp only [R]; nlinarith [hp0_pos t]
  let q : ℝ → ℝ := fun t ↦ x t 1 / x t 0; let c : ℝ := 1 - 2 * γ + γ * μ
  have hq_per : Function.Periodic q T :=
    Function.Periodic.div (fun t ↦ congrFun (hx_per t) 1) (fun t ↦ congrFun (hx_per t) 0)
  have hq_deriv (t : ℝ) : HasDerivAt q (R t * (1 - X t) * (γ * μ + c * q t)) t := by
    convert (hsol t trivial 1).div (hsol t trivial 0) (hx0_pos t).ne' using 1
    simp only [fullVectorField_zero, fullVectorField_one, q, R, X, c]
    field_simp [(hx0_pos t).ne']; ring
  have hc_neg : c < 0 := by
    by_contra hc_ge; rw [not_lt] at hc_ge
    obtain ⟨ξ, _, hξ_eq⟩ := exists_hasDerivAt_eq_slope q
      (fun t ↦ R t * (1 - X t) * (γ * μ + c * q t)) hT
      ((hx_cont 1).div (hx_cont 0) (fun t ↦ (hx0_pos t).ne')).continuousOn
      (fun t _ ↦ hq_deriv t)
    have hq_nn : 0 ≤ q ξ := div_nonneg ((mem_fullDomain_iff _).mp (hx_dom ξ)).2.1 (hx0_pos ξ).le
    have hpos : 0 < R ξ * (1 - X ξ) * (γ * μ + c * q ξ) := mul_pos
      (mul_pos (hR_pos ξ) (by linarith [(hsum ξ).1]))
      (add_pos_of_pos_of_nonneg (mul_pos hγ₀ hμ₀) (mul_nonneg hc_ge hq_nn))
    rw [hq_per.eq, sub_self, zero_div] at hξ_eq; linarith
  let qstar : ℝ := -(γ * μ) / c
  have hqstar_pos : 0 < qstar := div_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos hγ₀ hμ₀)) hc_neg
  have hq_const : ∀ t, q t = qstar := eq_const_of_periodic_hasDerivAt_linear q
    (fun t ↦ R t * (1 - X t)) hT hq_per (by dsimp only [R, X]; fun_prop)
    (fun t ↦ mul_pos (hR_pos t) (by linarith [(hsum t).1])) hc_neg.ne fun t ↦ by
      rw [show c * (R t * (1 - X t)) * (q t - qstar) = R t * (1 - X t) * (γ * μ + c * q t) by
        dsimp only [qstar]; field_simp [hc_neg.ne]; ring]
      exact hq_deriv t
  have hx1_eq (t : ℝ) : x t 1 = qstar * x t 0 := by
    have := hq_const t; dsimp only [q] at this; rwa [div_eq_iff (hx0_pos t).ne'] at this
  let z : ℝ → ℝ := fun t ↦ x t 3 / x t 2; let zstar : ℝ := k₁ / k₀ * qstar
  have hz_per : Function.Periodic z T :=
    Function.Periodic.div (fun t ↦ congrFun (hx_per t) 3) (fun t ↦ congrFun (hx_per t) 2)
  have hzstar_nn : 0 ≤ zstar := mul_nonneg (div_nonneg hk₁ hk₀.le) hqstar_pos.le
  have hz_const : ∀ t, z t = zstar := eq_const_of_periodic_hasDerivAt_linear z
    (fun t ↦ x t 0 * (1 - P t) / x t 2) hT hz_per
    (((hx_cont 0).mul (continuous_const.sub (by dsimp only [P]; fun_prop))).div
      (hx_cont 2) (fun t ↦ (hp0_pos t).ne'))
    (fun t ↦ div_pos (mul_pos (hx0_pos t) (by linarith [(hsum t).2])) (hp0_pos t))
    (neg_ne_zero.mpr hk₀.ne') fun t ↦ by
      convert (hsol t trivial 3).div (hsol t trivial 2) (hp0_pos t).ne' using 1
      simp only [fullVectorField_two, fullVectorField_three, z, P, zstar]
      rw [hx1_eq t]; field_simp [(hp0_pos t).ne', hk₀.ne']; ring
  have hx3_eq (t : ℝ) : x t 3 = zstar * x t 2 := by
    have := hz_const t; dsimp only [z] at this; rwa [div_eq_iff (hp0_pos t).ne'] at this
  let A : ℝ := (1 - μ) * γ * (r₀ + r₁ * zstar); let B : ℝ := 1 + qstar; let C : ℝ := 1 + zstar
  have hconst := eq_const_of_periodic_planarReduced (A := A) (B := B) (C := C)
    (mul_pos (mul_pos (sub_pos.mpr hμ₁) hγ₀) (by nlinarith)) (by linarith) (by linarith) hk₀ hε hT
    (fun t ↦ congrFun (hx_per t) 0) (fun t ↦ congrFun (hx_per t) 2)
    (fun t ↦ by have : B * x t 0 = x t 0 + x t 1 := by rw [hx1_eq t]; dsimp only [B]; ring
                have : C * x t 2 = x t 2 + x t 3 := by rw [hx3_eq t]; dsimp only [C]; ring
                exact ⟨hx0_pos t, by linarith [(hsum t).1], hp0_pos t, by linarith [(hsum t).2]⟩)
    (fun t ↦ by convert hsol t trivial 0 using 1; simp only [fullVectorField_zero]
                rw [hx1_eq t, hx3_eq t]; dsimp only [A, B]; ring)
    (fun t ↦ by convert hsol t trivial 2 using 1; simp only [fullVectorField_two]
                rw [hx3_eq t]; dsimp only [C]; ring)
  exact fun t ↦ ext_state4 (hconst t).1 (by rw [hx1_eq t, hx1_eq 0, (hconst t).1])
    (hconst t).2 (by rw [hx3_eq t, hx3_eq 0, (hconst t).2])

/-- Non-existence of nonconstant $T$-periodic solutions in $\mathcal{D}$ for the non-delayed
four-variable model with $k_0 > 0$ and $k_1 \ge 0$ (extending Proposition 4 to $k_1 = 0$ for the
complementation reduction). -/
theorem no_nonconstant_periodic_fullODESolution_of_k1_nonneg {r₀ r₁ μ γ k₀ k₁ ε T : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hk₀ : 0 < k₀) (hk₁ : 0 ≤ k₁) (hε : 0 < ε) (hT : 0 < T) {x : ℝ → Fin 4 → ℝ}
    (hx_per : Function.Periodic x T) (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ)
    (hx_dom : ∀ t, x t ∈ fullDomain) : ∀ t, x t = x 0 := by
  have hsol (s : ℝ) (hs : s ∈ Set.univ) (i : Fin 4) :=
    ((isFullODESolution_def r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ).mp hx_sol s hs i).hasDerivAt
      Filter.univ_mem
  by_cases hpos0 : ∃ t₁, 0 < x t₁ 0
  · obtain ⟨t₁, ht₁⟩ := hpos0
    exact fullODESolution_x0_pos_branch hr₀ hr₁.le hμ₀ hμ₁ hγ₀ hk₀ hk₁ hε hT
      hx_per hx_sol hx_dom ht₁
  · push Not at hpos0
    have hx0_zero (t : ℝ) : x t 0 = 0 :=
      le_antisymm (hpos0 t) ((mem_fullDomain_iff _).mp (hx_dom t)).1
    have hp0_zero : ∀ t, x t 2 = 0 := eq_zero_of_periodic_hasDerivAt_neg_mul hT hε
      (fun t ↦ congrFun (hx_per t) 2) fun t ↦ by
        simpa [fullVectorField_two, hx0_zero t, neg_mul] using hsol t trivial 2
    have hfinish (hx1z : ∀ t, x t 1 = 0) (hp1z : ∀ t, x t 3 = 0) (t : ℝ) : x t = x 0 :=
      ext_state4 (by rw [hx0_zero t, hx0_zero 0]) (by rw [hx1z t, hx1z 0])
        (by rw [hp0_zero t, hp0_zero 0]) (by rw [hp1z t, hp1z 0])
    rcases eq_or_lt_of_le hk₁ with rfl | hk₁_pos
    · have hp1_zero : ∀ t, x t 3 = 0 := eq_zero_of_periodic_hasDerivAt_neg_mul hT hε
        (fun t ↦ congrFun (hx_per t) 3) fun t ↦ by
          simpa [fullVectorField_three, neg_mul] using hsol t trivial 3
      exact hfinish (eq_zero_of_periodic_hasDerivAt_neg_mul hT hε
        (fun t ↦ congrFun (hx_per t) 1) fun t ↦ by
          simpa [fullVectorField_one, hx0_zero t, hp0_zero t, hp1_zero t, neg_mul] using
            hsol t trivial 1) hp1_zero
    · by_cases hpos1 : ∃ t₁, 0 < x t₁ 1
      · obtain ⟨t₁, ht₁⟩ := hpos1
        have hx_cont (i : Fin 4) := continuous_of_hasDerivAt (hsol · trivial i)
        have hsum := fullODESolution_sum_lt_one_of_periodic hε hx_sol hx_dom
        have hx1_pos : ∀ t, 0 < x t 1 := pos_of_hasDerivAt_mul
          (g := fun t ↦ (1 - γ) * r₁ * x t 3 * (1 - x t 1) - ε) (by fun_prop)
          (fun s ↦ by convert hsol s trivial 1 using 1
                      simp only [fullVectorField_one, hx0_zero s, hp0_zero s]; ring) ht₁
        have hp1_pos : ∀ t, 0 < x t 3 := pos_of_nonneg_of_deriv_pos_at_zero
          (fun s ↦ ((mem_fullDomain_iff _).mp (hx_dom s)).2.2.2.1) fun s hs ↦
            ⟨hsol s trivial 3, by simp only [fullVectorField_three, hp0_zero s, hs, sub_zero,
              mul_zero, mul_one]; exact mul_pos hk₁_pos (hx1_pos s)⟩
        have hconst := eq_const_of_periodic_planarReduced (mul_pos (sub_pos.mpr hγ₁) hr₁)
          one_pos one_pos hk₁_pos hε hT
          (fun t ↦ congrFun (hx_per t) 1) (fun t ↦ congrFun (hx_per t) 3)
          (fun t ↦ ⟨hx1_pos t, by linarith [hx0_zero t, (hsum t).1],
            hp1_pos t, by linarith [hp0_zero t, (hsum t).2]⟩)
          (fun t ↦ by convert hsol t trivial 1 using 1
                      simp only [fullVectorField_one, hx0_zero t, hp0_zero t]; ring)
          (fun t ↦ by convert hsol t trivial 3 using 1
                      simp only [fullVectorField_three, hp0_zero t]; ring)
        exact fun t ↦ ext_state4 (by rw [hx0_zero t, hx0_zero 0]) (hconst t).1
          (by rw [hp0_zero t, hp0_zero 0]) (hconst t).2
      · push Not at hpos1
        have hx1_zero (t : ℝ) : x t 1 = 0 :=
          le_antisymm (hpos1 t) ((mem_fullDomain_iff _).mp (hx_dom t)).2.1
        exact hfinish hx1_zero (eq_zero_of_periodic_hasDerivAt_neg_mul hT hε
          (fun t ↦ congrFun (hx_per t) 3) fun t ↦ by
            simpa [fullVectorField_three, hx1_zero t, neg_mul] using hsol t trivial 3)

/-- Variant of `no_nonconstant_periodic_fullODESolution_of_k1_nonneg` assuming only
`IsFullODESolution` on $[0, \infty)$ and initial containment $\mathbf{x}(0) \in \mathcal{D}$. -/
theorem no_nonconstant_periodic_fullODESolution_of_k1_nonneg_of_mem_init {r₀ r₁ μ γ k₀ k₁ ε T : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hk₀ : 0 < k₀) (hk₁ : 0 ≤ k₁) (hε : 0 < ε) (hT : 0 < T) {x : ℝ → Fin 4 → ℝ}
    (hx_per : Function.Periodic x T) (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε ε x (Set.Ici 0))
    (hx0 : x 0 ∈ fullDomain) : ∀ t, x t = x 0 := by
  have hx_univ := fullODESolution_periodic_univ_of_Ici hT hx_per hx_sol
  have hx_dom (t : ℝ) : x t ∈ fullDomain := by
    obtain ⟨n, ht_nonneg⟩ := exists_add_nsmul_ge hT 0 t
    have hmem := mem_fullDomain_of_isFullODESolution_univ hr₀.le hr₁.le hμ₀.le hγ₀.le
      hk₀.le hk₁ hε hx0 hx_univ ht_nonneg
    rwa [(hx_per.nsmul n) t] at hmem
  exact no_nonconstant_periodic_fullODESolution_of_k1_nonneg hr₀ hr₁ hμ₀ hμ₁ hγ₀ hγ₁ hk₀ hk₁
    hε hT hx_per hx_univ hx_dom

/-- **Proposition 4**: assuming $\tau_0 = \tau_1 = 0$,
$\varepsilon_p = \varepsilon$, $0 < \mu, \gamma < 1$, and $r_0, r_1, k_0, k_1, \varepsilon > 0$,
the four-variable full model has no nonconstant $T$-periodic solutions in $\mathcal{D}$. -/
theorem prop4_no_nonconstant_periodic_fullODESolution {r₀ r₁ μ γ k₀ k₁ ε T : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hε : 0 < ε) (hT : 0 < T) {x : ℝ → Fin 4 → ℝ}
    (hx_per : Function.Periodic x T) (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε ε x Set.univ)
    (hx_dom : ∀ t, x t ∈ fullDomain) : ∀ t, x t = x 0 :=
  no_nonconstant_periodic_fullODESolution_of_k1_nonneg
    hr₀ hr₁ hμ₀ hμ₁ hγ₀ hγ₁ hk₀ hk₁.le hε hT hx_per hx_sol hx_dom

/-- Variant of Proposition 4 assuming `IsFullODESolution` on $[0, \infty)$ and initial
containment $\mathbf{x}(0) \in \mathcal{D}$. -/
theorem prop4_no_nonconstant_periodic_fullODESolution_of_mem_init {r₀ r₁ μ γ k₀ k₁ ε T : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hε : 0 < ε) (hT : 0 < T) {x : ℝ → Fin 4 → ℝ}
    (hx_per : Function.Periodic x T) (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε ε x (Set.Ici 0))
    (hx0 : x 0 ∈ fullDomain) : ∀ t, x t = x 0 :=
  no_nonconstant_periodic_fullODESolution_of_k1_nonneg_of_mem_init
    hr₀ hr₁ hμ₀ hμ₁ hγ₀ hγ₁ hk₀ hk₁.le hε hT hx_per hx_sol hx0

end Papers.arxiv_2609_13310

end
