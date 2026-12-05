module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import Papers.arxiv_2607_23431.LinearSemigroup
public import Papers.arxiv_2607_23431.LinearEstimates
public import Papers.arxiv_2607_23431.Multilinear
public import Papers.arxiv_2607_23431.KimKwak
public import Papers.arxiv_2607_23431.MildSolutions
public import Papers.arxiv_2607_23431.NonlinearWellPosedness
public import Papers.arxiv_2607_23431.IOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global Energy Estimates and $\ell \ge 1$ Absorbing Balls

Global energy estimates, large-data local extension and global continuation, exact $H^1$
nonlinear cancellation for all powers $p \ge 2$, and inductive $\ell \ge 1$ global absorbing
bounds for the damped Benjamin–Bona–Mahony equation on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
(Theorem 1.6 and Remark 5.6(4) for $\ell \ge 1$), proved under standard Lean axioms.

## Main declarations

* `hasDerivAt_norm_sq_of_hasDerivAt`, `gronwall_exp_decay_const`, `gronwall_exp_decay_forcing`,
  `bootstrap_inv_region_of_deriv`.
* `exists_genBBMMildSolOn_large_data`, `exists_genBBMMildSol_of_apriori_bound`.
* `inner_bbmNonlin_self_eq_zero`, `inner_bbmNonlin_self_re_eq_zero`, `h1_energy_apriori_bound`,
  `h1_global_existence_and_absorbing`, `hEll_ge_one_global_absorbing`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped NNReal

/-! ### Section 1: Norm-Squared Differentiation and Grönwall / ODE Comparison Helpers -/

section GronwallHelpers

/-- Differentiation of the squared Hilbert-space norm along a real-differentiable curve:
$\frac{d}{dt}\|y(t)\|^2 = 2\,\mathrm{Re}\,\langle y'(t), y(t)\rangle$. -/
theorem hasDerivAt_norm_sq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {y : ℝ → E} {y' : E} {t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ ‖y s‖ ^ 2) (2 * (inner ℂ y' (y t)).re) t := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have h := hy.inner ℝ hy
  have hfun : (fun s ↦ @inner ℝ E _ (y s) (y s)) = fun s ↦ ‖y s‖ ^ 2 := by
    funext s; exact real_inner_self_eq_norm_sq (y s)
  rw [hfun] at h
  refine h.congr_deriv ?_
  have hcomm : @inner ℝ E _ (y t) y' = (inner ℂ y' (y t)).re := real_inner_comm y' (y t)
  have hdef : @inner ℝ E _ y' (y t) = (inner ℂ y' (y t)).re := rfl
  linarith

/-- Differential Grönwall inequality with constant forcing: if $E' + c E \le B$ on $(a, b)$
with $c > 0$, then $E(t) \le e^{-c(t-a)} E(a) + \frac{B}{c}(1 - e^{-c(t-a)})$ on $[a, b]$. -/
theorem gronwall_exp_decay_const {E : ℝ → ℝ} {a b c B : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hcont : ContinuousOn E (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, ∃ E' : ℝ, HasDerivAt E E' t ∧ E' + c * E t ≤ B) :
    ∀ t ∈ Set.Icc a b,
      E t ≤ Real.exp (-c * (t - a)) * E a + (B / c) * (1 - Real.exp (-c * (t - a))) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * (E s - B / c)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hcont.sub continuousOn_const)
  have hg_anti : AntitoneOn g (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨E', hE', _⟩ := hderiv t ht
      exact (((hasDerivAt_id' t).const_mul c).exp.mul
        (hE'.sub_const (B / c))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨E', hE', hle⟩ := hderiv t ht
      have hgt : HasDerivAt g (Real.exp (c * t) * (E' + c * E t - B)) t := by
        have h1 := ((hasDerivAt_id' t).const_mul c).exp.mul (hE'.sub_const (B / c))
        refine h1.congr_deriv ?_
        have hcne : c ≠ 0 := hc.ne'
        field_simp; ring
      rw [hgt.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  intro t ht
  have hle : g t ≤ g a := hg_anti ⟨le_rfl, hab⟩ ht ht.1
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * t)).le
  dsimp only [g] at hmul
  rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, one_mul,
    ← mul_assoc, ← Real.exp_add, show -c * t + c * a = -c * (t - a) by ring] at hmul
  linarith

/-- Nonnegative-forcing corollary of `gronwall_exp_decay_const`:
$E(t) \le e^{-c(t-a)} E(a) + B / c$. -/
theorem gronwall_exp_decay_const_of_nonneg {E : ℝ → ℝ} {a b c B : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hB : 0 ≤ B) (hcont : ContinuousOn E (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, ∃ E' : ℝ, HasDerivAt E E' t ∧ E' + c * E t ≤ B) :
    ∀ t ∈ Set.Icc a b, E t ≤ Real.exp (-c * (t - a)) * E a + B / c := fun t ht ↦ by
  have h := gronwall_exp_decay_const hab hc hcont hderiv t ht
  have hexp : 0 ≤ Real.exp (-c * (t - a)) := (Real.exp_pos _).le
  have hBc : 0 ≤ B / c := div_nonneg hB hc.le
  nlinarith

/-- Differential Grönwall inequality with exponentially decaying plus constant forcing: if
$E' + \omega E \le A e^{-c(t-a)} + B$ on $(a, b)$ ($\omega, c > 0$, $A, B \ge 0$), then with
$c' = \min(c, \omega / 2)$,
$E(t) \le e^{-\omega(t-a)} E(a) + \frac{2A}{\omega} e^{-c'(t-a)} + \frac{B}{\omega}$. -/
theorem gronwall_exp_decay_forcing {E : ℝ → ℝ} {a b ω c A B : ℝ} (hab : a ≤ b) (hω : 0 < ω)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcont : ContinuousOn E (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b,
      ∃ E' : ℝ, HasDerivAt E E' t ∧ E' + ω * E t ≤ A * Real.exp (-c * (t - a)) + B) :
    ∀ t ∈ Set.Icc a b,
      E t ≤ Real.exp (-ω * (t - a)) * E a +
        (2 * A / ω) * Real.exp (-min c (ω / 2) * (t - a)) + B / ω := by
  set c' : ℝ := min c (ω / 2)
  have hc'_le_c : c' ≤ c := min_le_left _ _
  have hgap : ω / 2 ≤ ω - c' := by linarith [min_le_right c (ω / 2)]
  have hgap_pos : 0 < ω - c' := by linarith
  let g : ℝ → ℝ := fun s ↦
    Real.exp (ω * (s - a)) * E s -
      (A / (ω - c')) * Real.exp ((ω - c') * (s - a)) -
      (B / ω) * Real.exp (ω * (s - a))
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    have h1 : ContinuousOn (fun s ↦ Real.exp (ω * (s - a))) (Set.Icc a b) :=
      (Real.continuous_exp.comp ((continuous_id.sub continuous_const).const_mul ω)).continuousOn
    have h2 : ContinuousOn (fun s ↦ Real.exp ((ω - c') * (s - a))) (Set.Icc a b) :=
      (Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).const_mul (ω - c'))).continuousOn
    exact ((h1.mul hcont).sub (h2.const_mul _)).sub (h1.const_mul _)
  have hg_deriv : ∀ t ∈ Set.Ioo a b,
      ∃ g' : ℝ, HasDerivAt g g' t ∧ g' ≤ 0 := fun t ht ↦ by
    obtain ⟨E', hE', hle⟩ := hderiv t ht
    have he1 : HasDerivAt (fun s ↦ Real.exp (ω * (s - a))) (ω * Real.exp (ω * (t - a))) t := by
      simpa only [mul_one, mul_comm] using (((hasDerivAt_id' t).sub_const a).const_mul ω).exp
    have he2 : HasDerivAt (fun s ↦ Real.exp ((ω - c') * (s - a)))
        ((ω - c') * Real.exp ((ω - c') * (t - a))) t := by
      simpa only [one_mul, mul_one, mul_comm] using
        (((hasDerivAt_id' t).sub_const a).const_mul (ω - c')).exp
    have hgt : HasDerivAt g
        (Real.exp (ω * (t - a)) * (E' + ω * E t - A * Real.exp (-c' * (t - a)) - B)) t := by
      have hraw := ((he1.mul hE').sub (he2.const_mul (A / (ω - c')))).sub (he1.const_mul (B / ω))
      refine hraw.congr_deriv ?_
      have hωne : ω ≠ 0 := hω.ne'
      have hgne : ω - c' ≠ 0 := hgap_pos.ne'
      have hexp_split : Real.exp ((ω - c') * (t - a)) =
          Real.exp (ω * (t - a)) * Real.exp (-c' * (t - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]; field_simp; ring
    have hexp_mono : Real.exp (-c * (t - a)) ≤ Real.exp (-c' * (t - a)) :=
      Real.exp_le_exp.2 (by nlinarith [ht.1])
    refine ⟨_, hgt, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_⟩
    nlinarith
  have hg_anti : AntitoneOn g (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht; obtain ⟨_, hgt, _⟩ := hg_deriv t ht
      exact hgt.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht; obtain ⟨_, hgt, hle⟩ := hg_deriv t ht; rwa [hgt.deriv]
  intro t ht
  have hle : g t ≤ g a := hg_anti ⟨le_rfl, hab⟩ ht ht.1
  have hga : g a ≤ E a := by
    dsimp only [g]; rw [sub_self, mul_zero, mul_zero, Real.exp_zero]
    have h1 : 0 ≤ A / (ω - c') := div_nonneg hA hgap_pos.le
    have h2 : 0 ≤ B / ω := div_nonneg hB hω.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left (hle.trans hga) (Real.exp_pos (-ω * (t - a))).le
  dsimp only [g] at hmul
  rw [mul_sub, mul_sub, ← mul_assoc, ← Real.exp_add,
    show -ω * (t - a) + ω * (t - a) = 0 by ring, Real.exp_zero, one_mul,
    mul_left_comm (Real.exp _) (A / (ω - c')), ← Real.exp_add,
    show -ω * (t - a) + (ω - c') * (t - a) = -c' * (t - a) by ring,
    mul_left_comm (Real.exp _) (B / ω), ← Real.exp_add,
    show -ω * (t - a) + ω * (t - a) = 0 by ring, Real.exp_zero, mul_one] at hmul
  have hcoeff : A / (ω - c') ≤ 2 * A / ω := by
    rw [div_le_div_iff₀ hgap_pos hω]; nlinarith
  have hterm := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos (-c' * (t - a))).le
  linarith

/-- Bootstrap / invariant-region argument for differential inequalities: if $E$ is continuous on
$[a, b]$, $\max(E(a), B / c) < R$, and whenever $E(t) \le R$ on $(a, b)$ we have
$E'(t) + c E(t) \le B$ ($c > 0$, $B \ge 0$), then $E(t) < R$ and
$E(t) \le e^{-c(t-a)} E(a) + B / c$ for all $t \in [a, b]$. -/
theorem bootstrap_inv_region_of_deriv {E : ℝ → ℝ} {a b c B R : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hB : 0 ≤ B) (hcont : ContinuousOn E (Set.Icc a b)) (hR : max (E a) (B / c) < R)
    (hderiv : ∀ t ∈ Set.Ioo a b, E t ≤ R → ∃ E' : ℝ, HasDerivAt E E' t ∧ E' + c * E t ≤ B) :
    ∀ t ∈ Set.Icc a b, E t < R ∧ E t ≤ Real.exp (-c * (t - a)) * E a + B / c := by
  have hlt : ∀ t ∈ Set.Icc a b, E t < R := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Set.Icc a b | R ≤ E t}
    have hSne : S.Nonempty := hnot
    have hSclosed : IsClosed S :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSbdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
    set t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hSclosed.csInf_mem hSne hSbdd
    have ha_lt : a < t₁ := by
      rcases lt_or_eq_of_le ht₁_mem.1.1 with h | h
      · exact h
      · exfalso; rw [← h] at ht₁_mem; linarith [ht₁_mem.2, le_max_left (E a) (B / c)]
    have hsub : Set.Icc a t₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht₁_mem.1.2
    have hgr := gronwall_exp_decay_const ht₁_mem.1.1 hc (hcont.mono hsub) (fun t ht ↦ by
      have htR : E t < R := by
        by_contra hge; push Not at hge
        exact not_lt.2 (csInf_le hSbdd ⟨⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩, hge⟩) ht.2
      exact hderiv t ⟨ht.1, ht.2.trans_le ht₁_mem.1.2⟩ htR.le) t₁ ⟨ht₁_mem.1.1, le_rfl⟩
    set θ : ℝ := Real.exp (-c * (t₁ - a))
    have hθ0 : 0 ≤ θ := (Real.exp_pos _).le
    have hθ1 : θ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht₁_mem.1.1])
    have hconv : θ * E a + (B / c) * (1 - θ) ≤ max (E a) (B / c) := by
      have h1 : θ * E a ≤ θ * max (E a) (B / c) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0
      have h2 : (B / c) * (1 - θ) ≤ max (E a) (B / c) * (1 - θ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      linarith
    linarith [ht₁_mem.2, hgr.trans hconv]
  intro t ht
  exact ⟨hlt t ht, gronwall_exp_decay_const_of_nonneg hab hc hB hcont
    (fun s hs ↦ hderiv s hs (hlt s (Set.Ioo_subset_Icc_self hs)).le) t ht⟩

end GronwallHelpers

/-! ### Section 2: Large-Data Local Extension and Global Continuation Engine -/

section LargeDataExtension

private theorem norm_duhamelInt_le_mul_len {β γ ℓ τ t M : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hτt : τ ≤ t)
    {g : ℝ → HPerZero ℓ} (hg_cont : ContinuousOn g (Set.Icc τ t))
    (hg_bd : ∀ s ∈ Set.Icc τ t, ‖g s‖ ≤ M) :
    ‖duhamelInt β γ ℓ τ g t‖ ≤ (t - τ) * M := by
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  have hcont_l : ContinuousOn (fun s ↦ Real.exp (-bbmDecayRate β γ * (t - s)) * ‖g s‖)
      (Set.Icc τ t) :=
    ((Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).const_mul (-bbmDecayRate β γ))).continuousOn).mul
      hg_cont.norm
  calc ‖duhamelInt β γ ℓ τ g t‖
      ≤ ∫ s in τ..t, Real.exp (-bbmDecayRate β γ * (t - s)) * ‖g s‖ :=
        norm_duhamelInt_le_exp_integral hτt hg_cont
    _ ≤ ∫ _s in τ..t, M :=
        intervalIntegral.integral_mono_on hτt (hcont_l.intervalIntegrable_of_Icc hτt)
          intervalIntegrable_const fun s hs ↦ by
            have hexp : Real.exp (-bbmDecayRate β γ * (t - s)) ≤ 1 :=
              Real.exp_le_one_iff.2 (by nlinarith [hs.2])
            calc Real.exp (-bbmDecayRate β γ * (t - s)) * ‖g s‖
                ≤ 1 * M := mul_le_mul hexp (hg_bd s hs) (norm_nonneg _) zero_le_one
              _ = M := one_mul M
    _ = (t - τ) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Large-data local existence and uniqueness for the generalized damped BBM equation on
$[\tau, \tau + \Delta]$ with uniform step $\Delta > 0$ depending only on
$p, \beta, \gamma, \ell, R, M_f$. -/
theorem exists_genBBMMildSolOn_large_data (p : ℕ) (hp : 2 ≤ p) {β γ ℓ R M_f : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hR : 0 ≤ R) (hM : 0 ≤ M_f) :
    ∃ Δ > 0, ∀ (τ : ℝ) (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)),
      ‖ϕ‖ ≤ R → ContinuousOn f (Set.Icc τ (τ + Δ)) →
      (∀ s ∈ Set.Icc τ (τ + Δ), ‖f s‖ ≤ M_f) →
        ∃ u : ℝ → HPerZero ℓ,
          IsGenBBMMildSolOn p hp hℓ β γ τ Δ ϕ f u ∧
          (∀ u', IsGenBBMMildSolOn p hp hℓ β γ τ Δ ϕ f u' →
            ∀ t ∈ Set.Icc τ (τ + Δ), u' t = u t) ∧
          (ϕ.IsReal → (∀ s ∈ Set.Icc τ (τ + Δ), (f s).IsReal) →
            ∀ t ∈ Set.Icc τ (τ + Δ), (u t).IsReal) := by
  set K : ℝ := kimKwakConst p hp hℓ
  have hK : 0 < K := kimKwakConst_pos p hp hℓ
  set Rb : ℝ := R + 1
  have hRb : 0 < Rb := by linarith
  set Δ : ℝ := min (1 / (M_f + K * Rb ^ p + 1)) (1 / (2 * K * Rb ^ (p - 1) + 1))
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  refine ⟨Δ, hΔ, fun τ ϕ f hϕ hf_cont hf_bd ↦ ?_⟩
  let I := Set.Icc τ (τ + Δ)
  let ext (q : C(I, HPerZero ℓ)) (s : ℝ) : HPerZero ℓ :=
    if hs : s ∈ I then q ⟨s, hs⟩ else 0
  have hext_mem (q : C(I, HPerZero ℓ)) {s : ℝ} (hs : s ∈ I) : ext q s = q ⟨s, hs⟩ := by
    dsimp only [ext]; split_ifs; rfl
  have hext_cont (q : C(I, HPerZero ℓ)) : ContinuousOn (ext q) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert q.continuous using 1
    funext ⟨s, hs⟩; exact hext_mem q hs
  let ΦFun (q : C(I, HPerZero ℓ)) (t : ℝ) : HPerZero ℓ :=
    bbmSemigroupOp β γ ℓ (t - τ) ϕ +
      duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (ext q s)) t
  have hg_cont (q : C(I, HPerZero ℓ)) :
      ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (ext q s)) I :=
    (continuousOn_invHelmholtzSubTwo hf_cont).sub (continuousOn_bbmNonlin p hp hℓ (hext_cont q))
  have hΦ_cont (q : C(I, HPerZero ℓ)) : ContinuousOn (ΦFun q) I :=
    (continuousOn_semigroup_sub ϕ).add (duhamelInt_continuousOn hΔ.le (hg_cont q))
  let Φ (q : C(I, HPerZero ℓ)) : C(I, HPerZero ℓ) :=
    ⟨fun t ↦ ΦFun q t.1, continuousOn_iff_continuous_domRestrict.1 (hΦ_cont q)⟩
  set Bset := Metric.closedBall (0 : C(I, HPerZero ℓ)) Rb
  have hmap : MapsTo Φ Bset Bset := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hq ⊢
    refine (ContinuousMap.norm_le _ hRb.le).2 fun t ↦ ?_
    dsimp only [Φ, ContinuousMap.coe_mk, ΦFun]
    have hhom : ‖bbmSemigroupOp β γ ℓ (t.1 - τ) ϕ‖ ≤ R := by
      have h1 := norm_bbmSemigroupOp_apply_le β γ ℓ (sub_nonneg.2 t.2.1) ϕ
      have hexp : Real.exp (-bbmDecayRate β γ * (t.1 - τ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [bbmDecayRate_pos hγ, t.2.1])
      exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hexp).trans hϕ)
    have hduh : ‖duhamelInt β γ ℓ τ
        (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (ext q s)) t.1‖ ≤ 1 := by
      have hg_bd : ∀ s ∈ Set.Icc τ t.1,
          ‖invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (ext q s)‖ ≤ M_f + K * Rb ^ p := by
        intro s hs
        have hsI : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
        have hqs : ‖ext q s‖ ≤ Rb := by
          rw [hext_mem q hsI]; exact (ContinuousMap.norm_coe_le_norm q ⟨s, hsI⟩).trans hq
        have hnl := norm_bbmNonlin_le p hp hℓ (ext q s)
        have hKdiv : K / (p : ℝ) ≤ K := div_le_self hK.le (by exact_mod_cast (by omega : 1 ≤ p))
        have hnl2 : ‖bbmNonlin p hp hℓ (ext q s)‖ ≤ K * Rb ^ p :=
          hnl.trans (mul_le_mul hKdiv (pow_le_pow_left₀ (norm_nonneg _) hqs p)
            (pow_nonneg (norm_nonneg _) p) hK.le)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_invHelmholtzSubTwo]
        exact add_le_add (hf_bd s hsI) hnl2
      have hbd := norm_duhamelInt_le_mul_len hγ t.2.1
        ((hg_cont q).mono (Set.Icc_subset_Icc_right t.2.2)) hg_bd
      have htlen : t.1 - τ ≤ Δ := by linarith [t.2.2]
      have hΔ1 : Δ ≤ 1 / (M_f + K * Rb ^ p + 1) := min_le_left _ _
      calc _ ≤ Δ * (M_f + K * Rb ^ p) :=
            hbd.trans (mul_le_mul_of_nonneg_right htlen (by positivity))
        _ ≤ (1 / (M_f + K * Rb ^ p + 1)) * (M_f + K * Rb ^ p) :=
            mul_le_mul_of_nonneg_right hΔ1 (by positivity)
        _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hcw : ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict Φ Bset Bset) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (Φ x.1) (Φ y.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    have hx : ‖x.1‖ ≤ Rb := by simpa only [Bset, Metric.mem_closedBall, dist_zero_right] using x.2
    have hy : ‖y.1‖ ≤ Rb := by simpa only [Bset, Metric.mem_closedBall, dist_zero_right] using y.2
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
    change ‖ΦFun x.1 t.1 - ΦFun y.1 t.1‖ ≤ 1 / 2 * ‖x.1 - y.1‖
    dsimp only [ΦFun]
    have hsub_eq :
        (bbmSemigroupOp β γ ℓ (t.1 - τ) ϕ + duhamelInt β γ ℓ τ
          (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (ext x.1 s)) t.1) -
        (bbmSemigroupOp β γ ℓ (t.1 - τ) ϕ + duhamelInt β γ ℓ τ
          (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (ext y.1 s)) t.1) =
        duhamelInt β γ ℓ τ
          (fun s ↦ bbmNonlin p hp hℓ (ext y.1 s) - bbmNonlin p hp hℓ (ext x.1 s)) t.1 := by
      rw [add_sub_add_left_eq_sub, ← duhamelInt_sub t.2.1
        ((hg_cont x.1).mono (Set.Icc_subset_Icc_right t.2.2))
        ((hg_cont y.1).mono (Set.Icc_subset_Icc_right t.2.2))]
      exact duhamelInt_congr t.2.1 fun s _ ↦ by abel
    rw [hsub_eq]
    have hdiff_c : ContinuousOn
        (fun s ↦ bbmNonlin p hp hℓ (ext y.1 s) - bbmNonlin p hp hℓ (ext x.1 s))
        (Set.Icc τ t.1) :=
      ((continuousOn_bbmNonlin p hp hℓ (hext_cont y.1)).sub
        (continuousOn_bbmNonlin p hp hℓ (hext_cont x.1))).mono (Set.Icc_subset_Icc_right t.2.2)
    have hdiff_bd : ∀ s ∈ Set.Icc τ t.1,
        ‖bbmNonlin p hp hℓ (ext y.1 s) - bbmNonlin p hp hℓ (ext x.1 s)‖ ≤
          K * Rb ^ (p - 1) * ‖x.1 - y.1‖ := fun s hs ↦ by
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans t.2.2⟩
      have hxs : ‖ext x.1 s‖ ≤ Rb := by
        rw [hext_mem x.1 hsI]; exact (ContinuousMap.norm_coe_le_norm x.1 ⟨s, hsI⟩).trans hx
      have hys : ‖ext y.1 s‖ ≤ Rb := by
        rw [hext_mem y.1 hsI]; exact (ContinuousMap.norm_coe_le_norm y.1 ⟨s, hsI⟩).trans hy
      have hdiff_s : ‖ext y.1 s - ext x.1 s‖ ≤ ‖x.1 - y.1‖ := by
        rw [hext_mem y.1 hsI, hext_mem x.1 hsI, norm_sub_rev]
        exact ContinuousMap.norm_coe_le_norm (x.1 - y.1) ⟨s, hsI⟩
      exact (norm_bbmNonlin_sub_le p hp hℓ _ _).trans <|
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le hys hxs) (p - 1)) hK.le)
          hdiff_s (norm_nonneg _) (by positivity)
    have hbd := norm_duhamelInt_le_mul_len hγ t.2.1 hdiff_c hdiff_bd
    have htlen : t.1 - τ ≤ Δ := by linarith [t.2.2]
    have hΔ2 : Δ ≤ 1 / (2 * K * Rb ^ (p - 1) + 1) := min_le_right _ _
    calc _ ≤ Δ * (K * Rb ^ (p - 1) * ‖x.1 - y.1‖) :=
          hbd.trans (mul_le_mul_of_nonneg_right htlen (by positivity))
      _ = (Δ * (K * Rb ^ (p - 1))) * ‖x.1 - y.1‖ := by ring
      _ ≤ (1 / 2) * ‖x.1 - y.1‖ := mul_le_mul_of_nonneg_right (by
          calc Δ * (K * Rb ^ (p - 1))
              ≤ (1 / (2 * K * Rb ^ (p - 1) + 1)) * (K * Rb ^ (p - 1)) :=
                mul_le_mul_of_nonneg_right hΔ2 (by positivity)
            _ ≤ 1 / 2 := by
                rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith) (norm_nonneg _)
  obtain ⟨q, _, hfix, htend, _⟩ := hcw.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmap (Metric.mem_closedBall_self hRb.le) (edist_ne_top _ _)
  have hsol : IsGenBBMMildSolOn p hp hℓ β γ τ Δ ϕ f (ext q) := by
    rw [isGenBBMMildSolOn_iff]
    refine ⟨hext_cont q, fun t ht ↦ ?_⟩
    have hqt := congrArg (fun z : C(I, HPerZero ℓ) ↦ z ⟨t, ht⟩) hfix.symm
    rw [hext_mem q ht]; exact hqt
  refine ⟨ext q, hsol, fun u' hu' t ht ↦ isGenBBMMildSolOn_unique hΔ.le hf_cont hu' hsol t ht,
    fun hϕ_r hf_r t ht ↦ ?_⟩
  have hind : ∀ n : ℕ, Φ^[n] 0 ∈ Bset ∧ ∀ r : I, (Φ^[n] 0 r).IsReal := fun n ↦ by
    induction n with
    | zero => exact ⟨Metric.mem_closedBall_self hRb.le, fun _ ↦ HPerZero.isReal_zero⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']; refine ⟨hmap ih.1, fun r ↦ ?_⟩
      change (ΦFun (Φ^[n] 0) r.1).IsReal
      dsimp only [ΦFun]
      refine (bbmSemigroupOp_isReal β γ ℓ (r.1 - τ) hϕ_r).add <|
        duhamelInt_isReal r.2.1 ((hg_cont _).mono (Set.Icc_subset_Icc_right r.2.2)) fun s hs ↦ ?_
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans r.2.2⟩
      rw [hext_mem _ hsI]
      exact (invHelmholtzSubTwo_isReal ℓ (hf_r s hsI)).sub
        (bbmNonlin_isReal p hp hℓ (ih.2 ⟨s, hsI⟩))
  have heval : Continuous (fun z : C(I, HPerZero ℓ) ↦ z ⟨t, ht⟩) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      simpa only [ContinuousMap.sub_apply] using
        ContinuousMap.norm_coe_le_norm (z₁ - z₂) ⟨t, ht⟩).continuous
  rw [hext_mem q ht]
  exact (isClosed_isReal ℓ).mem_of_tendsto (heval.continuousAt.tendsto.comp htend)
    (Filter.Eventually.of_forall fun n ↦ (hind n).2 ⟨t, ht⟩)

/-- Global continuation from an a priori $L^\infty$-in-time bound on $[0, T]$: if every local
mild solution on $[0, T]$ (real-valued when $\phi, f$ are real-valued) satisfies
$\|u(s)\| \le R$ on $[0, T]$, then a unique global mild solution exists on $[0, \infty)$
with $\|u(t)\| \le R$ for all $t \ge 0$ (and real-valued if $\phi, f$ are real-valued). -/
theorem exists_genBBMMildSol_of_apriori_bound (p : ℕ) (hp : 2 ≤ p) {β γ ℓ R M_f : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hR : 0 ≤ R) (hM : 0 ≤ M_f) {ϕ : HPerZero ℓ} {f : ℝ → HPerZero (ℓ - 2)}
    (hϕ : ‖ϕ‖ ≤ R) (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_bd : ∀ t ≥ 0, ‖f t‖ ≤ M_f)
    (hbound : ∀ (T : ℝ), 0 ≤ T → ∀ u : ℝ → HPerZero ℓ,
      IsGenBBMMildSolOn p hp hℓ β γ 0 T ϕ f u →
      (ϕ.IsReal → (∀ t ≥ 0, (f t).IsReal) → ∀ t ∈ Set.Icc 0 T, (u t).IsReal) →
      ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ R) :
    ∃ u : ℝ → HPerZero ℓ,
      IsGenBBMMildSol p hp hℓ β γ ϕ f u ∧
      (∀ u', IsGenBBMMildSol p hp hℓ β γ ϕ f u' → ∀ t ≥ 0, u' t = u t) ∧
      (∀ t ≥ 0, ‖u t‖ ≤ R) ∧
      (ϕ.IsReal → (∀ t ≥ 0, (f t).IsReal) → ∀ t ≥ 0, (u t).IsReal) := by
  obtain ⟨Δ, hΔ, hloc⟩ := exists_genBBMMildSolOn_large_data p hp hℓ hγ hR hM
  have hstep : ∀ k : ℕ, ∃ u : ℝ → HPerZero ℓ,
      IsGenBBMMildSolOn p hp hℓ β γ 0 ((k : ℝ) * Δ) ϕ f u ∧
      (ϕ.IsReal → (∀ t ≥ 0, (f t).IsReal) → ∀ t ∈ Set.Icc 0 ((k : ℝ) * Δ), (u t).IsReal) ∧
      (∀ t ∈ Set.Icc 0 ((k : ℝ) * Δ), ‖u t‖ ≤ R) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨fun _ ↦ ϕ, (isGenBBMMildSolOn_iff ..).2 ⟨continuousOn_const, fun t ht ↦ ?_⟩,
        fun hϕr _ _ _ ↦ hϕr, fun _ _ ↦ hϕ⟩
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      subst ht0; simp [duhamelInt_self]
    | succ k ih =>
      obtain ⟨uk, huk_sol, huk_real, huk_bd⟩ := ih
      have huk_parts := (isGenBBMMildSolOn_iff ..).1 huk_sol
      rw [zero_add] at huk_parts
      set τ : ℝ := (k : ℝ) * Δ
      have hτ0 : 0 ≤ τ := by positivity
      have hend : τ + Δ = ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; ring
      have hτ_mem : τ ∈ Set.Icc 0 τ := ⟨hτ0, le_rfl⟩
      have hf_step : ContinuousOn f (Set.Icc τ (τ + Δ)) :=
        hf_cont.mono fun s hs ↦ hτ0.trans hs.1
      obtain ⟨v, hv_sol, _, hv_real⟩ := hloc τ (uk τ) f (huk_bd τ hτ_mem) hf_step
        fun s hs ↦ hf_bd s (hτ0.trans hs.1)
      have hv_parts := (isGenBBMMildSolOn_iff ..).1 hv_sol
      let w : ℝ → HPerZero ℓ := fun t ↦ if t ≤ τ then uk t else v t
      have hw_left : ∀ t ∈ Set.Icc 0 τ, w t = uk t := fun t ht ↦ by
        dsimp only [w]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
      have hw_right : ∀ t ∈ Set.Icc τ (τ + Δ), w t = v t := fun t ht ↦ by
        dsimp only [w]
        rcases lt_or_eq_of_le ht.1 with hlt | rfl
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hlt)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hv_sol.at_left hΔ.le]
      have hw_cont : ContinuousOn w (Set.Icc 0 (τ + Δ)) := by
        have hU : Set.Icc (0 : ℝ) τ ∪ Set.Icc τ (τ + Δ) = Set.Icc 0 (τ + Δ) :=
          Set.Icc_union_Icc_eq_Icc hτ0 (by linarith)
        rw [← hU]
        exact (huk_parts.1.congr fun t ht ↦ hw_left t ht).union_of_isClosed
          (hv_parts.1.congr fun t ht ↦ hw_right t ht) isClosed_Icc isClosed_Icc
      have hw_sol : IsGenBBMMildSolOn p hp hℓ β γ 0 (((k + 1 : ℕ) : ℝ) * Δ) ϕ f w := by
        rw [← hend, isGenBBMMildSolOn_iff]; refine ⟨by rwa [zero_add], fun t ht ↦ ?_⟩
        rw [zero_add] at ht
        rcases le_total t τ with hle | hge
        · rw [hw_left t ⟨ht.1, hle⟩]
          have h1 := huk_parts.2 t ⟨ht.1, hle⟩
          exact h1.trans (congrArg _ (duhamelInt_congr ht.1 fun s hs ↦ by
            rw [hw_left s ⟨hs.1, hs.2.trans hle⟩]))
        · rw [hw_right t ⟨hge, ht.2⟩]
          have h1 := hv_parts.2 t ⟨hge, ht.2⟩
          have h2 := huk_parts.2 τ hτ_mem
          have hcongr1 : duhamelInt β γ ℓ 0
              (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (uk s)) τ =
              duhamelInt β γ ℓ 0
                (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (w s)) τ :=
            duhamelInt_congr hτ0 fun s hs ↦ by rw [hw_left s hs]
          have hcongr2 : duhamelInt β γ ℓ τ
              (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (v s)) t =
              duhamelInt β γ ℓ τ
                (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (w s)) t :=
            duhamelInt_congr hge fun s hs ↦ by rw [hw_right s ⟨hs.1, hs.2.trans ht.2⟩]
          have hf0t : ContinuousOn f (Set.Icc 0 t) :=
            hf_cont.mono fun _ (hs : _ ∈ Set.Icc 0 t) ↦ hs.1
          have hgw : ContinuousOn
              (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (w s)) (Set.Icc 0 t) :=
            (continuousOn_invHelmholtzSubTwo hf0t).sub
              (continuousOn_bbmNonlin p hp hℓ (hw_cont.mono (Set.Icc_subset_Icc_right ht.2)))
          rw [h2, sub_zero, hcongr1, map_add, ← bbmSemigroupOp_add_apply,
            show t - τ + τ = t - 0 by ring, hcongr2, add_assoc,
            ← duhamelInt_split hτ0 hge hgw] at h1
          exact h1
      have hw_real : ϕ.IsReal → (∀ t ≥ 0, (f t).IsReal) →
          ∀ t ∈ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * Δ), (w t).IsReal := fun hϕr hfr t ht ↦ by
        rw [← hend] at ht
        rcases le_total t τ with hle | hge
        · rw [hw_left t ⟨ht.1, hle⟩]; exact huk_real hϕr hfr t ⟨ht.1, hle⟩
        · rw [hw_right t ⟨hge, ht.2⟩]
          exact hv_real (huk_real hϕr hfr τ hτ_mem)
            (fun s hs ↦ hfr s (hτ0.trans hs.1)) t ⟨hge, ht.2⟩
      exact ⟨w, hw_sol, hw_real, hbound _ (by positivity) w hw_sol hw_real⟩
  let piece (k : ℕ) : ℝ → HPerZero ℓ := (hstep k).choose
  have hp_sol (k : ℕ) : IsGenBBMMildSolOn p hp hℓ β γ 0 ((k : ℝ) * Δ) ϕ f (piece k) :=
    (hstep k).choose_spec.1
  have hp_real (k : ℕ) : ϕ.IsReal → (∀ t ≥ 0, (f t).IsReal) →
      ∀ t ∈ Set.Icc 0 ((k : ℝ) * Δ), (piece k t).IsReal := (hstep k).choose_spec.2.1
  have hp_bd (k : ℕ) : ∀ t ∈ Set.Icc 0 ((k : ℝ) * Δ), ‖piece k t‖ ≤ R :=
    (hstep k).choose_spec.2.2
  have hp_agree : ∀ (m n : ℕ), m ≤ n → ∀ t ∈ Set.Icc 0 ((m : ℝ) * Δ), piece m t = piece n t := by
    intro m n hmn t ht
    have hle : (m : ℝ) * Δ ≤ (n : ℝ) * Δ := by gcongr
    have hn_parts := (isGenBBMMildSolOn_iff ..).1 (hp_sol n)
    have hsub : IsGenBBMMildSolOn p hp hℓ β γ 0 ((m : ℝ) * Δ) ϕ f (piece n) :=
      (isGenBBMMildSolOn_iff ..).2
        ⟨hn_parts.1.mono (Set.Icc_subset_Icc_right (by linarith)),
         fun s hs ↦ hn_parts.2 s ⟨hs.1, hs.2.trans (by linarith)⟩⟩
    exact isGenBBMMildSolOn_unique (by positivity)
      (hf_cont.mono fun _ hs ↦ hs.1) (hp_sol m) hsub t (by simpa only [zero_add] using ht)
  let idx (t : ℝ) : ℕ := Nat.floor (t / Δ) + 1
  have hlt_idx (t : ℝ) : t < (idx t : ℝ) * Δ := (div_lt_iff₀ hΔ).1 <| by
    simpa only [idx, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / Δ)
  let u : ℝ → HPerZero ℓ := fun t ↦ piece (idx t) t
  have hu_eq : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc 0 ((k : ℝ) * Δ) → u t = piece k t := fun k t ht ↦ by
    dsimp only [u]
    rcases le_total (idx t) k with hle | hge
    · exact hp_agree (idx t) k hle t ⟨ht.1, (hlt_idx t).le⟩
    · exact (hp_agree k (idx t) hge t ht).symm
  have hu_cont : ContinuousOn u (Set.Ici 0) :=
    continuousOn_Ici_of_Icc_cover fun t _ ↦ ⟨(idx t : ℝ) * Δ, hlt_idx t,
      (((isGenBBMMildSolOn_iff ..).1 (hp_sol (idx t))).1.mono (by rw [zero_add])).congr
        fun s hs ↦ hu_eq (idx t) s hs⟩
  have hu_sol : IsGenBBMMildSol p hp hℓ β γ ϕ f u := by
    rw [isGenBBMMildSol_iff]
    refine ⟨hu_cont, fun t ht ↦ ?_⟩
    set k := idx t
    have htk : t ∈ Set.Icc 0 ((k : ℝ) * Δ) := ⟨ht, (hlt_idx t).le⟩
    have h1 := ((isGenBBMMildSolOn_iff ..).1 (hp_sol k)).2 t (by simpa only [zero_add] using htk)
    rw [sub_zero] at h1
    rw [hu_eq k t htk, h1]
    exact congrArg _ (duhamelInt_congr ht fun s hs ↦ by
      rw [hu_eq k s ⟨hs.1, hs.2.trans htk.2⟩])
  refine ⟨u, hu_sol, fun u' hu' t ht ↦ isGenBBMMildSol_unique hf_cont hu' hu_sol t ht,
    fun t ht ↦ ?_, fun hϕr hfr t ht ↦ ?_⟩
  · rw [hu_eq (idx t) t ⟨ht, (hlt_idx t).le⟩]; exact hp_bd (idx t) t ⟨ht, (hlt_idx t).le⟩
  · rw [hu_eq (idx t) t ⟨ht, (hlt_idx t).le⟩]; exact hp_real (idx t) hϕr hfr t ⟨ht, (hlt_idx t).le⟩

end LargeDataExtension

/-! ### Section 3: Exact $H^1$ Nonlinear Cancellation and $\ell \ge 1$ Global Absorbing Ball -/

section GeOneGlobalAbsorbing

/-- For every $p \ge 2$ and $\ell \ge 1$, the Kim–Kwak threshold $(p - 2)/(2p) \le \ell$ holds. -/
theorem kimKwakExp_le_of_one_le {p : ℕ} (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ := by
  rw [kimKwakExp_eq_half_sub_inv hp]
  have hp0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  linarith

private theorem summable_besselWeight_inv : Summable (fun k : ℤ ↦ (besselWeight k)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ (besselWeight (n : ℤ))⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.2 one_lt_two
    have hsum_add : Summable (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) + ((n : ℝ) ^ 2)⁻¹) :=
      (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [Finset.mem_singleton.not.1 hn]).add h2
    refine hsum_add.of_nonneg_of_le (fun n ↦ inv_nonneg.2 (besselWeight_nonneg _)) fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [besselWeight_apply]
    · simp only [hn, ite_false, zero_add]
      have hn0 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
      refine inv_anti₀ hn0 ?_
      rw [besselWeight_apply, Int.cast_natCast]
      have hmul : (2 * Real.pi * (n : ℝ)) ^ 2 = (4 * Real.pi ^ 2) * (n : ℝ) ^ 2 := by ring
      have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hnat, by simpa only [besselWeight_neg] using hnat⟩

private theorem summable_norm_coeff_one (u : HPer 1) : Summable (fun k : ℤ ↦ ‖u.coeff k‖) := by
  have hu := (hPer_hasSum_norm_sq_bessel u).summable
  simp only [Real.rpow_one] at hu
  refine (summable_besselWeight_inv.add hu).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hbw : 0 < besselWeight k := besselWeight_pos k
  have hsq : 0 ≤ (1 / Real.sqrt (besselWeight k) - Real.sqrt (besselWeight k) * ‖u.coeff k‖) ^ 2 :=
    sq_nonneg _
  have hmul : (1 / Real.sqrt (besselWeight k)) * (Real.sqrt (besselWeight k) * ‖u.coeff k‖) =
      ‖u.coeff k‖ := by
    field_simp [(Real.sqrt_pos.2 hbw).ne']
  have h1 : (1 / Real.sqrt (besselWeight k)) ^ 2 = (besselWeight k)⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hbw.le, one_div]
  have h2 : (Real.sqrt (besselWeight k) * ‖u.coeff k‖) ^ 2 = besselWeight k * ‖u.coeff k‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hbw.le]
  nlinarith

private theorem hPerFinProd_const_eq_hPerPow {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) (p : ℕ) :
    hPerFinProd hℓ (fun _ : Fin p ↦ u) = hPerPow hℓ u p := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hpow_ae : ∀ n : ℕ, (hPerToL2 hℓ0 (hPerPow hℓ u n) : UnitAddCircle → ℂ)
      =ᵐ[AddCircle.haarAddCircle] fun x ↦ (hPerToL2 hℓ0 u : UnitAddCircle → ℂ) x ^ n := by
    intro n
    induction n with
    | zero =>
      have h1 : hPerOne (ℓ := ℓ) = PeriodicSobolev.single (L := bbmScale) (s := ℓ) 0 1 := by
        refine PeriodicSobolev.ext (funext fun k ↦ ?_)
        simp [coeff_hPerOne, PeriodicSobolev.coeff_single, Pi.single_apply]
      rw [hPerPow_zero, h1, hPerToL2_single, one_smul]
      filter_upwards [coeFn_fourierLp (T := 1) (p := 2) 0] with x hx
      rw [hx]; simp
    | succ n ih =>
      rw [hPerPow_succ]
      filter_upwards [hPerToL2_hPerMul_ae hℓ (hPerPow hℓ u n) u, ih] with x hx1 hx2
      rw [hx1, hx2, pow_succ]
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  rw [← fourierCoeff_hPerToL2 hℓ0, ← fourierCoeff_hPerToL2 hℓ0]
  refine congr_fun (fourierCoeff_congr_ae ?_) k
  filter_upwards [hPerToL2_hPerFinProd_ae hℓ (fun _ : Fin p ↦ u), hpow_ae p] with x hx1 hx2
  rw [hx1, hx2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem hPerMulRight_one_left (w : HPer (1 - 1)) :
    hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 - 1)
      (by norm_num : (1 - 1 : ℝ) ≤ 1) hPerOne w = w := by
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  rw [coeff_hPerMulRight, tsum_eq_single (0 : ℤ) (fun m hm ↦ by simp [coeff_hPerOne, hm])]
  simp [coeff_hPerOne]

private theorem hPerMulRight_hPerMul_assoc (u v : HPer 1) (w : HPer (1 - 1)) :
    hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (by norm_num : (1 - 1 : ℝ) ≤ 1) u
        (hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 - 1)
          (by norm_num : (1 - 1 : ℝ) ≤ 1) v w) =
      hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (by norm_num : (1 - 1 : ℝ) ≤ 1) (hPerMul (by norm_num : (1 / 2 : ℝ) < 1) u v) w := by
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  rw [coeff_hPerMulRight, coeff_hPerMulRight]
  simp_rw [coeff_hPerMulRight, coeff_hPerMul]
  have hu := summable_norm_coeff_one u
  have hv := summable_norm_coeff_one v
  have hw_bd (n : ℤ) : ‖w.coeff n‖ ≤ ‖w‖ := by
    have h := HPer.norm_coeff_le w n
    have hpow : besselWeight n ^ (-(1 - 1 : ℝ) / 2) = 1 := by
      rw [show (-(1 - 1 : ℝ) / 2) = 0 by norm_num, Real.rpow_zero]
    rwa [hpow, one_mul] at h
  let F : ℤ × ℤ → ℂ := fun p ↦ u.coeff p.1 * v.coeff p.2 * w.coeff (k - p.1 - p.2)
  have hF_sum : Summable F := by
    refine ((hu.mul_of_nonneg hv (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).mul_right ‖w‖).of_norm_bounded fun p ↦ ?_
    dsimp only [F]; rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hw_bd _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hlhs : (∑' m : ℤ, u.coeff m * ∑' n : ℤ, v.coeff n * w.coeff (k - m - n)) =
      ∑' p : ℤ × ℤ, F p := by
    rw [hF_sum.tsum_prod]
    exact tsum_congr fun m ↦ by simp_rw [F, mul_assoc, tsum_mul_left]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun q ↦ (q.2, q.1 - q.2)
      left_inv := fun p ↦ Prod.ext rfl (by dsimp; ring)
      right_inv := fun q ↦ Prod.ext (by dsimp; ring) rfl }
  have hFe_sum : Summable (fun q : ℤ × ℤ ↦ F (e.symm q)) := e.symm.summable_iff.2 hF_sum
  have hrhs : (∑' r : ℤ, (∑' m : ℤ, u.coeff m * v.coeff (r - m)) * w.coeff (k - r)) =
      ∑' q : ℤ × ℤ, F (e.symm q) := by
    rw [hFe_sum.tsum_prod]
    exact tsum_congr fun r ↦ by
      rw [← tsum_mul_right]
      exact tsum_congr fun m ↦ by
        simp only [F, e, Equiv.coe_fn_symm_mk, show k - m - (r - m) = k - r by ring]
  rw [hlhs, hrhs, e.symm.tsum_eq F]

private theorem deriv_hPerPow (v : HPer 1) (n : ℕ) :
    PeriodicSobolev.deriv (hPerPow (by norm_num : (1 / 2 : ℝ) < 1) v (n + 1)) =
      ((n + 1 : ℕ) : ℂ) • hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (0 : ℝ) ≤ 1 - 1) (by norm_num : (1 - 1 : ℝ) ≤ 1)
        (hPerPow (by norm_num : (1 / 2 : ℝ) < 1) v n) (PeriodicSobolev.deriv v) := by
  induction n with
  | zero =>
    rw [hPerPow_one, hPerPow_zero, hPerMulRight_one_left]
    simp
  | succ n ih =>
    rw [hPerPow_succ, deriv_hPerMul le_rfl, ih, map_smul, hPerMulRight_hPerMul_assoc,
      hPerMul_comm (by norm_num) v (hPerPow _ v n), ← hPerPow_succ]
    have hcoeff : ((1 : ℂ) + ((n + 1 : ℕ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [← hcoeff, add_smul, one_smul]

/-- Exact $H^1$ nonlinear cancellation (complex inner product): for every $p \ge 2$ and every
real-valued $u \in H^1_{\mathrm{per},0}(\mathbb{T})$,
$\langle \frac{1}{p}(I - \Delta)^{-1}\partial_x(u^p), u \rangle_{H^1} = 0$. -/
theorem inner_bbmNonlin_self_eq_zero (p : ℕ) (hp : 2 ≤ p)
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ 1) (u : HPerZero 1) (hu : u.IsReal) :
    inner ℂ (bbmNonlin p hp hℓ u) u = 0 := by
  let g : HPer 1 := hPerPow (by norm_num) u.1 p
  have huReal : PeriodicSobolev.IsRealValued u.1 :=
    (PeriodicSobolev.isRealValued_iff u.1).2 ((HPerZero.isReal_iff u).1 hu)
  have hgR : ∀ k : ℤ, g.coeff (-k) = star (g.coeff k) :=
    (PeriodicSobolev.isRealValued_iff g).1 (hPerPow_isReal (by norm_num) huReal p)
  have hnl_eq : bbmNonlin p hp hℓ u =
      ((p : ℂ)⁻¹) • HPerZero.inclusion (by norm_num : (1 : ℝ) ≤ 1 + 1)
        (invHelmholtzDerivToZero 1 g) := by
    rw [bbmNonlin_def, bbmMultilin_eq_invHelmholtzDeriv_hPerFinProd p hp hℓ (by norm_num),
      hPerFinProd_const_eq_hPerPow]
  rw [hnl_eq, inner_smul_left]
  suffices h0 : inner ℂ (HPerZero.inclusion (by norm_num : (1 : ℝ) ≤ 1 + 1)
      (invHelmholtzDerivToZero 1 g)) u = 0 by
    rw [h0, mul_zero]
  have hinner : inner ℂ (HPerZero.inclusion (by norm_num : (1 : ℝ) ≤ 1 + 1)
      (invHelmholtzDerivToZero 1 g)) u =
      (hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (by norm_num : (1 - 1 : ℝ) ≤ 1) u.1 (PeriodicSobolev.deriv g)).coeff 0 := by
    rw [HPerZero.inner_eq, hPer_inner_eq_tsum, coeff_hPerMulRight]
    have hterm (k : ℤ) :
        (((1 + (2 * Real.pi * (k : ℝ)) ^ 2) ^ (1 : ℝ) : ℝ) : ℂ) *
          inner ℂ ((HPerZero.inclusion (by norm_num : (1 : ℝ) ≤ 1 + 1)
            (invHelmholtzDerivToZero 1 g)).1.coeff k) (u.1.coeff k) =
        u.1.coeff k * (PeriodicSobolev.deriv g).coeff (0 - k) := by
      have hbw0 : (besselWeight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (besselWeight_pos k).ne'
      rw [Real.rpow_one, ← besselWeight_apply, HPerZero.coe_inclusion,
        PeriodicSobolev.coeff_inclusion, coeff_invHelmholtzDerivToZero, RCLike.inner_apply,
        starRingEnd_apply, zero_sub, PeriodicSobolev.coeff_deriv, scaledFreq_bbmScale, hgR k]
      simp only [Int.cast_neg, mul_neg, Complex.ofReal_neg, map_mul, map_div₀, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]
      field_simp [hbw0]
    exact tsum_congr hterm
  rw [hinner]
  have hleib := congrArg (fun f : HPer (1 - 1) ↦ f.coeff 0) (deriv_hPerMul le_rfl g u.1)
  have hpow := congrArg (fun f : HPer (1 - 1) ↦ f.coeff 0) (deriv_hPerPow u.1 p)
  have hderiv0 : (PeriodicSobolev.deriv (hPerPow (by norm_num) u.1 (p + 1))).coeff 0 = 0 := by
    simp [PeriodicSobolev.coeff_deriv]
  rw [hPerPow_succ] at hderiv0
  rw [hderiv0, PeriodicSobolev.coeff_add, Pi.add_apply] at hleib
  rw [hPerPow_succ, hderiv0, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul] at hpow
  have hp1_ne : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero p)
  have hfirst : (hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 - 1)
      (by norm_num : (1 - 1 : ℝ) ≤ 1) g (PeriodicSobolev.deriv u.1)).coeff 0 = 0 :=
    (mul_eq_zero.mp hpow.symm).resolve_left hp1_ne
  rw [hfirst, zero_add] at hleib
  exact hleib.symm

/-- Real-part form of exact $H^1$ nonlinear cancellation: for every $p \ge 2$ and every
real-valued $u \in H^1_{\mathrm{per},0}(\mathbb{T})$,
$\mathrm{Re}\,\langle \frac{1}{p}(I - \Delta)^{-1}\partial_x(u^p), u \rangle_{H^1} = 0$. -/
theorem inner_bbmNonlin_self_re_eq_zero (p : ℕ) (hp : 2 ≤ p)
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ 1) (u : HPerZero 1) (hu : u.IsReal) :
    (inner ℂ (bbmNonlin p hp hℓ u) u).re = 0 := by
  rw [inner_bbmNonlin_self_eq_zero p hp hℓ u hu, Complex.zero_re]

/-- Global a priori $H^1$ energy estimate for all powers $p \ge 2$: any real-valued mild solution
on $[0, T]$ with $\|f(s)\|_{H^{-1}} \le M_f$ satisfies
$\|u(t)\|_{H^1}^2 \le e^{-\omega t}\|\phi\|_{H^1}^2 + M_f^2 / \omega^2$. -/
theorem h1_energy_apriori_bound (p : ℕ) (hp : 2 ≤ p)
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ 1) {β γ T M_f : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 ≤ T)
    {ϕ : HPerZero 1} {f : ℝ → HPerZero (1 - 2)} {u : ℝ → HPerZero 1}
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hf_bd : ∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ M_f)
    (hu : IsGenBBMMildSolOn p hp hℓ β γ 0 T ϕ f u)
    (hu_real : ∀ t ∈ Set.Icc 0 T, (u t).IsReal) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t‖ ^ 2 ≤ Real.exp (-bbmDecayRate β γ * t) * ‖ϕ‖ ^ 2 +
        M_f ^ 2 / bbmDecayRate β γ ^ 2 := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  have hu_parts := (isGenBBMMildSolOn_iff ..).1 hu
  rw [zero_add] at hu_parts
  have hcontE : ContinuousOn (fun s ↦ ‖u s‖ ^ 2) (Set.Icc 0 T) := hu_parts.1.norm.pow 2
  have hgr := gronwall_exp_decay_const_of_nonneg (a := 0) (b := T) (c := ω) (B := M_f ^ 2 / ω)
    hT hω (by positivity) hcontE fun t ht ↦ by
    have hdu := hu.hasDerivAt (by rwa [zero_add]) (by rwa [zero_add])
    have hdE := hasDerivAt_norm_sq_of_hasDerivAt hdu
    refine ⟨_, hdE, ?_⟩
    rw [genBBMMildSolDeriv_apply, inner_sub_left, inner_add_left, Complex.sub_re, Complex.add_re]
    have hlin := bbmLinearOp_dissipative β γ 1 (u t)
    have hnl := inner_bbmNonlin_self_re_eq_zero p hp hℓ (u t)
      (hu_real t (Set.Ioo_subset_Icc_self ht))
    have hforc : (inner ℂ (invHelmholtzSubTwo 1 (f t)) (u t)).re ≤ M_f * ‖u t‖ := by
      calc (inner ℂ (invHelmholtzSubTwo 1 (f t)) (u t)).re
          ≤ ‖inner ℂ (invHelmholtzSubTwo 1 (f t)) (u t)‖ := Complex.re_le_norm _
        _ ≤ ‖invHelmholtzSubTwo 1 (f t)‖ * ‖u t‖ := norm_inner_le_norm _ _
        _ = ‖f t‖ * ‖u t‖ := by rw [norm_invHelmholtzSubTwo]
        _ ≤ M_f * ‖u t‖ := mul_le_mul_of_nonneg_right
            (hf_bd t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _)
    have hyoung : 2 * (M_f * ‖u t‖) ≤ ω * ‖u t‖ ^ 2 + M_f ^ 2 / ω := by
      have hsq : 0 ≤ (ω * ‖u t‖ - M_f) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq hω.le
      have hωne : ω ≠ 0 := hω.ne'
      have heq : (ω * ‖u t‖ - M_f) ^ 2 / ω = ω * ‖u t‖ ^ 2 - 2 * (M_f * ‖u t‖) + M_f ^ 2 / ω := by
        field_simp; ring
      linarith
    linarith
  intro t ht
  have h1 := hgr t ht
  rw [sub_zero, hu.at_left hT, div_div, ← sq] at h1
  exact h1

/-- Large-data global existence, uniqueness, and $H^1$ global absorbing ball for every power
$p \ge 2$, every real-valued initial datum $\phi \in H^1_{\mathrm{per},0}(\mathbb{T})$, and
every bounded continuous real-valued forcing $f : [0, \infty) \to H^{-1}_{\mathrm{per},0}$. -/
theorem h1_global_existence_and_absorbing (p : ℕ) (hp : 2 ≤ p)
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ 1) {β γ M_f : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hM : 0 ≤ M_f)
    (ϕ : HPerZero 1) (hϕ : ϕ.IsReal) (f : ℝ → HPerZero (1 - 2))
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_real : ∀ t ≥ 0, (f t).IsReal)
    (hf_bd : ∀ t ≥ 0, ‖f t‖ ≤ M_f) :
    ∃ u : ℝ → HPerZero 1,
      IsGenBBMMildSol p hp hℓ β γ ϕ f u ∧
      (∀ u', IsGenBBMMildSol p hp hℓ β γ ϕ f u' → ∀ t ≥ 0, u' t = u t) ∧
      (∀ t ≥ 0, (u t).IsReal) ∧
      (∀ t ≥ 0, ‖u t‖ ^ 2 ≤ Real.exp (-bbmDecayRate β γ * t) * ‖ϕ‖ ^ 2 +
        M_f ^ 2 / bbmDecayRate β γ ^ 2) := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  set R : ℝ := ‖ϕ‖ + M_f / ω
  have hR : 0 ≤ R := by positivity
  obtain ⟨u, hu_sol, hu_uniq, _, hu_real_imp⟩ :=
    exists_genBBMMildSol_of_apriori_bound p hp hℓ hγ hR hM
      (by dsimp only [R]; linarith [div_nonneg hM hω.le]) hf_cont hf_bd
      fun T hT uloc huloc hreal t ht ↦ by
        have hE := h1_energy_apriori_bound p hp hℓ hγ hT
          (hf_cont.mono fun _ hs ↦ hs.1) (fun s hs ↦ hf_bd s hs.1) huloc (hreal hϕ hf_real) t ht
        have hexp : Real.exp (-ω * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ?_
        have hsq : R ^ 2 = ‖ϕ‖ ^ 2 + 2 * ‖ϕ‖ * (M_f / ω) + M_f ^ 2 / ω ^ 2 := by
          dsimp only [R]; rw [add_sq, div_pow]
        have hcross : 0 ≤ 2 * ‖ϕ‖ * (M_f / ω) := by positivity
        nlinarith [sq_nonneg ‖ϕ‖]
  have hu_real : ∀ t ≥ 0, (u t).IsReal := hu_real_imp hϕ hf_real
  refine ⟨u, hu_sol, hu_uniq, hu_real, fun t ht ↦ ?_⟩
  have hton := hu_sol.toOn (τ := 0) (T := t + 1) hf_cont le_rfl
  rw [hu_sol.at_zero] at hton
  exact h1_energy_apriori_bound p hp hℓ hγ (by linarith)
    (hf_cont.mono fun _ hs ↦ hs.1) (fun s hs ↦ hf_bd s hs.1) hton
    (fun s hs ↦ hu_real s hs.1) t ⟨ht, by linarith⟩

private theorem inclusion_invHelmholtzSubTwo {s t : ℝ} (hst : s ≤ t) (g : HPerZero (t - 2)) :
    HPerZero.inclusion hst (invHelmholtzSubTwo t g) =
      invHelmholtzSubTwo s (HPerZero.inclusion (by linarith : s - 2 ≤ t - 2) g) :=
  HPerZero.ext fun k ↦ by
    simp only [HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion, coeff_invHelmholtzSubTwo]

private theorem inclusion_duhamelInt {β γ s t τ r : ℝ} (hst : s ≤ t) (hτr : τ ≤ r)
    {g : ℝ → HPerZero t} (hg : ContinuousOn g (Set.Icc τ r)) :
    HPerZero.inclusion hst (duhamelInt β γ t τ g r) =
      duhamelInt β γ s τ (fun x ↦ HPerZero.inclusion hst (g x)) r := by
  have hint : IntervalIntegrable (fun x ↦ bbmSemigroupOp β γ t (r - x) (g x)) volume τ r :=
    ((((continuous_bbmSemigroupOp β γ t).comp
      (continuous_const.sub continuous_id)).continuousOn).clm_apply hg).intervalIntegrable_of_Icc
      hτr
  rw [duhamelInt_def, duhamelInt_def,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (HPerZero.inclusion hst) hint]
  congr 1; funext x
  exact inclusion_bbmSemigroupOp hst β γ (r - x) (g x)

private theorem isGenBBMMildSolOn_inclusion {p : ℕ} {hp : 2 ≤ p} {s ℓ : ℝ}
    (hs : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ s) (hsℓ : s ≤ ℓ) {β γ τ T : ℝ}
    {ϕ : HPerZero ℓ} {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hf : ContinuousOn f (Set.Icc τ (τ + T)))
    (hu : IsGenBBMMildSolOn p hp (hs.trans hsℓ) β γ τ T ϕ f u) :
    IsGenBBMMildSolOn p hp hs β γ τ T (HPerZero.inclusion hsℓ ϕ)
      (fun x ↦ HPerZero.inclusion (by linarith : s - 2 ≤ ℓ - 2) (f x))
      (fun x ↦ HPerZero.inclusion hsℓ (u x)) := by
  have hu_parts := (isGenBBMMildSolOn_iff ..).1 hu
  rw [isGenBBMMildSolOn_iff]
  refine ⟨(HPerZero.inclusion hsℓ).continuous.comp_continuousOn hu_parts.1, fun t ht ↦ ?_⟩
  have hg : ContinuousOn
      (fun x ↦ invHelmholtzSubTwo ℓ (f x) - bbmNonlin p hp (hs.trans hsℓ) (u x))
      (Set.Icc τ t) :=
    ((continuousOn_invHelmholtzSubTwo hf).sub
      (continuousOn_bbmNonlin p hp (hs.trans hsℓ) hu_parts.1)).mono (Set.Icc_subset_Icc_right ht.2)
  rw [hu_parts.2 t ht, map_add, ← inclusion_bbmSemigroupOp hsℓ, inclusion_duhamelInt hsℓ ht.1 hg]
  congr 1
  refine duhamelInt_congr ht.1 fun x _ ↦ ?_
  rw [map_sub, inclusion_invHelmholtzSubTwo hsℓ, bbmNonlin_def, bbmNonlin_def, map_smul]
  congr 2
  simpa only [HPerZero.coe_inclusion] using
    (bbmMultilin_inclusion p hp hs hsℓ (fun _ ↦ (u x).1)).symm

/-- Smoothing-algebra bound on the nonlinearity for $\ell \ge 1$: with $s = \max(1, \ell - 1)$,
$\|\frac{1}{p}(I-\Delta)^{-1}\partial_x(u^p)\|_{H^\ell} \le
\frac{1}{p} C_s^{p-1} \|u\|_{H^s}^p$. -/
theorem norm_bbmNonlin_le_of_ge_one (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (u : HPerZero ℓ) :
    ‖bbmNonlin p hp (kimKwakExp_le_of_one_le hp hℓ) u‖ ≤
      (hPerAlgebraConst (by linarith [le_max_left (1 : ℝ) (ℓ - 1)] : (1 / 2 : ℝ) < max 1 (ℓ - 1)) ^
        (p - 1) / (p : ℝ)) *
        ‖HPerZero.inclusion (max_le hℓ (by linarith : ℓ - 1 ≤ ℓ)) u‖ ^ p := by
  set s : ℝ := max 1 (ℓ - 1)
  have hs1 : 1 ≤ s := le_max_left 1 (ℓ - 1)
  have hs_half : (1 / 2 : ℝ) < s := by linarith
  have hsℓ : s ≤ ℓ := max_le hℓ (by linarith)
  have hℓ1_s : ℓ - 1 ≤ s := le_max_right 1 (ℓ - 1)
  let u_s : HPer s := (HPerZero.inclusion hsℓ u).1
  let g : HPer s := hPerPow hs_half u_s p
  have hcoeff : ∀ k : ℤ,
      (bbmMultilin p hp (kimKwakExp_le_of_one_le hp hℓ) (fun _ ↦ u.1)).1.coeff k =
        (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) * g.coeff k := by
    intro k
    have hinc := congrArg (fun w : HPerZero s ↦ w.1.coeff k)
      (bbmMultilin_inclusion p hp (kimKwakExp_le_of_one_le hp hs1) hsℓ (fun _ ↦ u.1))
    simp only [HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion] at hinc
    rw [← hinc,
      bbmMultilin_eq_invHelmholtzDeriv_hPerFinProd p hp (kimKwakExp_le_of_one_le hp hs1) hs_half,
      hPerFinProd_const_eq_hPerPow]
    simp only [HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion,
      coeff_invHelmholtzDerivToZero, g, u_s]
  have hmult_le : ‖bbmMultilin p hp (kimKwakExp_le_of_one_le hp hℓ) (fun _ ↦ u.1)‖ ≤ ‖g‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [HPerZero.norm_eq]
    refine hasSum_le (fun k ↦ ?_) (hPer_hasSum_norm_sq_bessel _) (hPer_hasSum_norm_sq_bessel g)
    rw [hcoeff k, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (besselWeight_pos k).le, mul_pow,
      div_pow, sq_abs]
    have hbw : 0 < besselWeight k := besselWeight_pos k
    have h1 : besselWeight k ^ ℓ * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ^ 2 *
        ‖g.coeff k‖ ^ 2) =
        besselWeight k ^ (ℓ - 1) * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) *
          ‖g.coeff k‖ ^ 2 := by
      have hpow : besselWeight k ^ ℓ = besselWeight k ^ (ℓ - 1) * besselWeight k := by
        rw [← Real.rpow_add_one hbw.ne', sub_add_cancel]
      rw [hpow]; field_simp [hbw.ne']
    rw [h1]
    have hfrac : (2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ≤ 1 :=
      (div_le_one hbw).2 (by rw [besselWeight_apply]; linarith)
    have hrpow : besselWeight k ^ (ℓ - 1) ≤ besselWeight k ^ s :=
      Real.rpow_le_rpow_of_exponent_le (one_le_besselWeight k) hℓ1_s
    calc _ ≤ besselWeight k ^ (ℓ - 1) * 1 * ‖g.coeff k‖ ^ 2 := by
          gcongr
      _ = besselWeight k ^ (ℓ - 1) * ‖g.coeff k‖ ^ 2 := by rw [mul_one]
      _ ≤ besselWeight k ^ s * ‖g.coeff k‖ ^ 2 := by gcongr
  rw [bbmNonlin_def, norm_smul, norm_inv, Complex.norm_natCast]
  calc (p : ℝ)⁻¹ * ‖bbmMultilin p hp (kimKwakExp_le_of_one_le hp hℓ) (fun _ ↦ u.1)‖
      ≤ (p : ℝ)⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_left hmult_le (by positivity)
    _ ≤ (p : ℝ)⁻¹ * (hPerAlgebraConst hs_half ^ (p - 1) * ‖u_s‖ ^ p) :=
        mul_le_mul_of_nonneg_left (norm_hPerPow_le hs_half u_s p) (by positivity)
    _ = (hPerAlgebraConst hs_half ^ (p - 1) / (p : ℝ)) *
          ‖HPerZero.inclusion hsℓ u‖ ^ p := by
        rw [HPerZero.norm_eq]; ring

private theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (by linarith) hm p
    _ = (2 : ℝ) ^ p * max a b ^ p := mul_pow 2 _ p
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha p]
        · rw [max_eq_left h]; linarith [pow_nonneg hb p]

private theorem hEll_ge_one_global_absorbing_nat (p : ℕ) (hp : 2 ≤ p) {β γ : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∀ n : ℕ, ∀ (ℓ : ℝ) (hℓ1 : 1 ≤ ℓ), ℓ ≤ (n : ℝ) + 1 →
      ∃ K_f > 0, ∀ (M_f : ℝ), 0 ≤ M_f → M_f ≤ 1 →
        ∀ (ϕ : HPerZero ℓ), ϕ.IsReal →
          ∀ (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Ici 0) →
            (∀ t ≥ 0, (f t).IsReal) → (∀ t ≥ 0, ‖f t‖ ≤ M_f) →
              ∃ u : ℝ → HPerZero ℓ,
                IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ1) β γ ϕ f u ∧
                (∀ u', IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ1) β γ ϕ f u' →
                  ∀ t ≥ 0, u' t = u t) ∧
                (∀ t ≥ 0, (u t).IsReal) ∧
                ∃ C_ϕ ≥ 0, ∃ c > 0,
                  ∀ t ≥ 0, ‖u t‖ ^ 2 ≤ C_ϕ * Real.exp (-c * t) + K_f * M_f ^ 2 := by
  set ω := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  intro n
  induction n with
  | zero =>
    intro ℓ hℓ1 hℓ_le
    have hℓ_eq : ℓ = 1 := le_antisymm (by simpa using hℓ_le) hℓ1
    subst hℓ_eq
    refine ⟨1 / ω ^ 2, by positivity, fun M_f hM _ ϕ hϕ f hf_cont hf_real hf_bd ↦ ?_⟩
    obtain ⟨u, hu_sol, hu_uniq, hu_real, hu_est⟩ :=
      h1_global_existence_and_absorbing p hp (kimKwakExp_le_of_one_le hp le_rfl) hγ hM
        ϕ hϕ f hf_cont hf_real hf_bd
    refine ⟨u, hu_sol, hu_uniq, hu_real, ‖ϕ‖ ^ 2, sq_nonneg _, ω, hω, fun t ht ↦ ?_⟩
    have h := hu_est t ht
    linarith [show M_f ^ 2 / ω ^ 2 = (1 / ω ^ 2) * M_f ^ 2 by ring]
  | succ n ih =>
    intro ℓ hℓ1 hℓ_le
    rcases le_or_gt ℓ ((n : ℝ) + 1) with hle | hgt
    · exact ih ℓ hℓ1 hle
    · set s : ℝ := max 1 (ℓ - 1)
      have hs1 : 1 ≤ s := le_max_left 1 (ℓ - 1)
      have hs_le : s ≤ (n : ℝ) + 1 :=
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by push_cast at hℓ_le; linarith)
      have hsℓ : s ≤ ℓ := max_le hℓ1 (by linarith)
      have hs_half : (1 / 2 : ℝ) < s := by linarith
      obtain ⟨K_s, hKs_pos, hIH⟩ := ih s hs1 hs_le
      set C_nl : ℝ := hPerAlgebraConst hs_half ^ (p - 1) / (p : ℝ)
      have hCnl_nn : 0 ≤ C_nl := by
        have := (hPerAlgebraConst_pos hs_half).le; dsimp only [C_nl]; positivity
      set B_ℓ : ℝ := (2 * C_nl ^ 2 / ω) * (2 : ℝ) ^ p * K_s ^ p + 2 / ω
      have hBℓ_pos : 0 < B_ℓ := by dsimp only [B_ℓ]; positivity
      set K_f : ℝ := B_ℓ / ω
      refine ⟨K_f, by dsimp only [K_f]; positivity,
        fun M_f hM hM1 ϕ hϕ f hf_cont hf_real hf_bd ↦ ?_⟩
      let ϕ_s : HPerZero s := HPerZero.inclusion hsℓ ϕ
      let f_s : ℝ → HPerZero (s - 2) :=
        fun x ↦ HPerZero.inclusion (by linarith : s - 2 ≤ ℓ - 2) (f x)
      have hf_s_cont : ContinuousOn f_s (Set.Ici 0) :=
        (HPerZero.inclusion (by linarith : s - 2 ≤ ℓ - 2)).continuous.comp_continuousOn hf_cont
      have hf_s_real : ∀ t ≥ 0, (f_s t).IsReal :=
        fun t ht ↦ HPerZero.inclusion_isReal _ (hf_real t ht)
      have hf_s_bd : ∀ t ≥ 0, ‖f_s t‖ ≤ M_f :=
        fun t ht ↦ (HPerZero.norm_inclusion_le _ (f t)).trans (hf_bd t ht)
      obtain ⟨u_s, hus_sol, _, _, C_s, hCs_nn, c_s, hcs_pos, hus_est⟩ :=
        hIH M_f hM hM1 ϕ_s (HPerZero.inclusion_isReal _ hϕ) f_s hf_s_cont hf_s_real hf_s_bd
      set A_ℓ : ℝ := (2 * C_nl ^ 2 / ω) * (2 : ℝ) ^ p * C_s ^ p
      have hAℓ_nn : 0 ≤ A_ℓ := by dsimp only [A_ℓ]; positivity
      set c_eff : ℝ := min ((p : ℝ) * c_s) (ω / 2)
      have hceff_pos : 0 < c_eff := by
        dsimp only [c_eff]
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
        exact lt_min (mul_pos hp_pos hcs_pos) (by linarith)
      set C_ϕ : ℝ := ‖ϕ‖ ^ 2 + 2 * A_ℓ / ω
      have hCϕ_nn : 0 ≤ C_ϕ := by dsimp only [C_ϕ]; positivity
      have hloc_est : ∀ (T : ℝ), 0 ≤ T → ∀ u : ℝ → HPerZero ℓ,
          IsGenBBMMildSolOn p hp (kimKwakExp_le_of_one_le hp hℓ1) β γ 0 T ϕ f u →
          ∀ t ∈ Set.Icc 0 T,
            ‖u t‖ ^ 2 ≤ C_ϕ * Real.exp (-c_eff * t) + K_f * M_f ^ 2 := by
        intro T hT uloc huloc
        have hu_parts := (isGenBBMMildSolOn_iff ..).1 huloc
        rw [zero_add] at hu_parts
        have hinc_sol := isGenBBMMildSolOn_inclusion (kimKwakExp_le_of_one_le hp hs1) hsℓ
          (hf_cont.mono fun _ (hx : _ ∈ Set.Icc 0 (0 + T)) ↦ by rw [zero_add] at hx; exact hx.1)
          huloc
        have hus_on := hus_sol.toOn (τ := 0) (T := T) hf_s_cont le_rfl
        rw [hus_sol.at_zero] at hus_on
        have hinc_eq : ∀ t ∈ Set.Icc 0 T, HPerZero.inclusion hsℓ (uloc t) = u_s t := fun t ht ↦
          isGenBBMMildSolOn_unique hT (hf_s_cont.mono fun _ hx ↦ hx.1) hinc_sol hus_on t
            (by simpa only [zero_add] using ht)
        have hcontE : ContinuousOn (fun s ↦ ‖uloc s‖ ^ 2) (Set.Icc 0 T) :=
          hu_parts.1.norm.pow 2
        have hgr := gronwall_exp_decay_forcing (a := 0) (b := T) (ω := ω) (c := (p : ℝ) * c_s)
          (A := A_ℓ) (B := B_ℓ * M_f ^ 2) hT hω hAℓ_nn (by positivity) hcontE fun t ht ↦ by
            have hdu := huloc.hasDerivAt (hf_cont.mono fun _ hx ↦ hx.1) (by rwa [zero_add])
            refine ⟨_, hasDerivAt_norm_sq_of_hasDerivAt hdu, ?_⟩
            rw [genBBMMildSolDeriv_apply, inner_sub_left, inner_add_left, Complex.sub_re,
              Complex.add_re]
            have hlin := bbmLinearOp_dissipative β γ ℓ (uloc t)
            have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
            have hforc : (inner ℂ (invHelmholtzSubTwo ℓ (f t)) (uloc t)).re ≤ M_f * ‖uloc t‖ := by
              calc (inner ℂ (invHelmholtzSubTwo ℓ (f t)) (uloc t)).re
                  ≤ ‖inner ℂ (invHelmholtzSubTwo ℓ (f t)) (uloc t)‖ := Complex.re_le_norm _
                _ ≤ ‖invHelmholtzSubTwo ℓ (f t)‖ * ‖uloc t‖ := norm_inner_le_norm _ _
                _ = ‖f t‖ * ‖uloc t‖ := by rw [norm_invHelmholtzSubTwo]
                _ ≤ M_f * ‖uloc t‖ := mul_le_mul_of_nonneg_right
                    (hf_bd t htIcc.1) (norm_nonneg _)
            have hnl_bd : -(inner ℂ (bbmNonlin p hp (kimKwakExp_le_of_one_le hp hℓ1) (uloc t))
                (uloc t)).re ≤ C_nl * ‖u_s t‖ ^ p * ‖uloc t‖ := by
              calc -(inner ℂ (bbmNonlin p hp (kimKwakExp_le_of_one_le hp hℓ1) (uloc t))
                    (uloc t)).re
                  ≤ |((inner ℂ (bbmNonlin p hp (kimKwakExp_le_of_one_le hp hℓ1) (uloc t))
                      (uloc t)).re)| := neg_le_abs _
                _ ≤ ‖inner ℂ (bbmNonlin p hp (kimKwakExp_le_of_one_le hp hℓ1) (uloc t))
                      (uloc t)‖ := Complex.abs_re_le_norm _
                _ ≤ ‖bbmNonlin p hp (kimKwakExp_le_of_one_le hp hℓ1) (uloc t)‖ * ‖uloc t‖ :=
                    norm_inner_le_norm _ _
                _ ≤ (C_nl * ‖HPerZero.inclusion hsℓ (uloc t)‖ ^ p) * ‖uloc t‖ :=
                    mul_le_mul_of_nonneg_right (norm_bbmNonlin_le_of_ge_one p hp hℓ1 (uloc t))
                      (norm_nonneg _)
                _ = C_nl * ‖u_s t‖ ^ p * ‖uloc t‖ := by rw [hinc_eq t htIcc]
            have hy1 : 2 * (M_f * ‖uloc t‖) ≤ (ω / 2) * ‖uloc t‖ ^ 2 + (2 / ω) * M_f ^ 2 := by
              have hsq : 0 ≤ (ω * ‖uloc t‖ - 2 * M_f) ^ 2 / (2 * ω) :=
                div_nonneg (sq_nonneg _) (by positivity)
              have hωne : ω ≠ 0 := hω.ne'
              have heq : (ω * ‖uloc t‖ - 2 * M_f) ^ 2 / (2 * ω) =
                  (ω / 2) * ‖uloc t‖ ^ 2 - 2 * (M_f * ‖uloc t‖) + (2 / ω) * M_f ^ 2 := by
                field_simp; ring
              linarith
            have hy2 : 2 * (C_nl * ‖u_s t‖ ^ p * ‖uloc t‖) ≤
                (ω / 2) * ‖uloc t‖ ^ 2 + (2 * C_nl ^ 2 / ω) * (‖u_s t‖ ^ 2) ^ p := by
              have hsq : 0 ≤ (ω * ‖uloc t‖ - 2 * (C_nl * ‖u_s t‖ ^ p)) ^ 2 / (2 * ω) :=
                div_nonneg (sq_nonneg _) (by positivity)
              have hωne : ω ≠ 0 := hω.ne'
              have hpow_eq : (‖u_s t‖ ^ p) ^ 2 = (‖u_s t‖ ^ 2) ^ p := by
                rw [← pow_mul, ← pow_mul, mul_comm]
              have heq : (ω * ‖uloc t‖ - 2 * (C_nl * ‖u_s t‖ ^ p)) ^ 2 / (2 * ω) =
                  (ω / 2) * ‖uloc t‖ ^ 2 - 2 * (C_nl * ‖u_s t‖ ^ p * ‖uloc t‖) +
                    (2 * C_nl ^ 2 / ω) * (‖u_s t‖ ^ 2) ^ p := by
                rw [← hpow_eq]; field_simp; ring
              linarith
            have hus_pow : (‖u_s t‖ ^ 2) ^ p ≤
                (2 : ℝ) ^ p * (C_s ^ p * Real.exp (-((p : ℝ) * c_s) * (t - 0)) +
                  K_s ^ p * M_f ^ 2) := by
              have h1 := pow_le_pow_left₀ (sq_nonneg _) (hus_est t htIcc.1) p
              have h2 := add_pow_le_two_pow (mul_nonneg hCs_nn (Real.exp_pos (-c_s * t)).le)
                (mul_nonneg hKs_pos.le (sq_nonneg M_f)) p
              have hexp_p : Real.exp (-c_s * t) ^ p = Real.exp (-((p : ℝ) * c_s) * (t - 0)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
              have hM_pow : (M_f ^ 2) ^ p ≤ M_f ^ 2 := by
                rw [← pow_mul]
                have h2p : 2 ≤ 2 * p := by omega
                exact pow_le_pow_of_le_one hM hM1 h2p
              calc (‖u_s t‖ ^ 2) ^ p
                  ≤ (2 : ℝ) ^ p * ((C_s * Real.exp (-c_s * t)) ^ p + (K_s * M_f ^ 2) ^ p) :=
                    h1.trans h2
                _ = (2 : ℝ) ^ p * (C_s ^ p * Real.exp (-((p : ℝ) * c_s) * (t - 0)) +
                      K_s ^ p * (M_f ^ 2) ^ p) := by rw [mul_pow, mul_pow, hexp_p]
                _ ≤ (2 : ℝ) ^ p * (C_s ^ p * Real.exp (-((p : ℝ) * c_s) * (t - 0)) +
                      K_s ^ p * M_f ^ 2) := by gcongr
            have hnl_final : (2 * C_nl ^ 2 / ω) * (‖u_s t‖ ^ 2) ^ p + (2 / ω) * M_f ^ 2 ≤
                A_ℓ * Real.exp (-((p : ℝ) * c_s) * (t - 0)) + B_ℓ * M_f ^ 2 := by
              have hm := mul_le_mul_of_nonneg_left hus_pow (by positivity : 0 ≤ 2 * C_nl ^ 2 / ω)
              dsimp only [A_ℓ, B_ℓ]; linarith
            linarith
        intro t ht
        have h1 := hgr t ht
        rw [sub_zero, huloc.at_left hT] at h1
        have hceff_le_ω : c_eff ≤ ω := (min_le_right _ _).trans (by linarith)
        have hexp_le : Real.exp (-ω * t) ≤ Real.exp (-c_eff * t) :=
          Real.exp_le_exp.2 (by nlinarith [ht.1])
        have hterm1 : Real.exp (-ω * t) * ‖ϕ‖ ^ 2 ≤ Real.exp (-c_eff * t) * ‖ϕ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        have hdiv : B_ℓ * M_f ^ 2 / ω = K_f * M_f ^ 2 := by dsimp only [K_f]; ring
        dsimp only [C_ϕ]; linarith
      set R : ℝ := Real.sqrt (C_ϕ + K_f * M_f ^ 2)
      have hR : 0 ≤ R := Real.sqrt_nonneg _
      have hϕR : ‖ϕ‖ ≤ R := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ?_
        rw [Real.sq_sqrt (by positivity)]; dsimp only [C_ϕ]
        have h1 : 0 ≤ 2 * A_ℓ / ω := div_nonneg (mul_nonneg zero_le_two hAℓ_nn) hω.le
        have h2 : 0 ≤ K_f * M_f ^ 2 := mul_nonneg (div_nonneg hBℓ_pos.le hω.le) (sq_nonneg M_f)
        linarith
      obtain ⟨u, hu_sol, hu_uniq, _, hu_real_imp⟩ :=
        exists_genBBMMildSol_of_apriori_bound p hp (kimKwakExp_le_of_one_le hp hℓ1) hγ hR hM
          hϕR hf_cont hf_bd fun T hT uloc huloc _ t ht ↦ by
            have hE := hloc_est T hT uloc huloc t ht
            have hexp : Real.exp (-c_eff * t) ≤ 1 :=
              Real.exp_le_one_iff.2 (by nlinarith [ht.1])
            refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ?_
            rw [Real.sq_sqrt (by positivity)]
            nlinarith
      refine ⟨u, hu_sol, hu_uniq, hu_real_imp hϕ hf_real, C_ϕ, hCϕ_nn, c_eff, hceff_pos,
        fun t ht ↦ ?_⟩
      have hton := hu_sol.toOn (τ := 0) (T := t + 1) hf_cont le_rfl
      rw [hu_sol.at_zero] at hton
      exact hloc_est (t + 1) (by linarith) u hton t ⟨ht, by linarith⟩

/-- Inductive global existence and global absorbing ball in $H^\ell_{\mathrm{per},0}(\mathbb{T})$
for every $p \ge 2$ and every $\ell \ge 1$: there exists $K_f > 0$ depending only on
$p, \beta, \gamma, \ell$ such that for every $0 \le M_f \le 1$, every real-valued
$\phi \in H^\ell_{\mathrm{per},0}$, and every continuous real-valued $f$ with
$\|f(t)\|_{H^{\ell - 2}} \le M_f$, there exists a unique real-valued global mild solution $u$
satisfying $\|u(t)\|_{H^\ell}^2 \le C_\phi e^{-ct} + K_f M_f^2$ for all $t \ge 0$. -/
theorem hEll_ge_one_global_absorbing (p : ℕ) (hp : 2 ≤ p) {β γ ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ K_f > 0, ∀ (M_f : ℝ), 0 ≤ M_f → M_f ≤ 1 →
      ∀ (ϕ : HPerZero ℓ), ϕ.IsReal →
        ∀ (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Ici 0) →
          (∀ t ≥ 0, (f t).IsReal) → (∀ t ≥ 0, ‖f t‖ ≤ M_f) →
            ∃ u : ℝ → HPerZero ℓ,
              IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ) β γ ϕ f u ∧
              (∀ u', IsGenBBMMildSol p hp (kimKwakExp_le_of_one_le hp hℓ) β γ ϕ f u' →
                ∀ t ≥ 0, u' t = u t) ∧
              (∀ t ≥ 0, (u t).IsReal) ∧
              ∃ C_ϕ ≥ 0, ∃ c > 0,
                ∀ t ≥ 0, ‖u t‖ ^ 2 ≤ C_ϕ * Real.exp (-c * t) + K_f * M_f ^ 2 :=
  hEll_ge_one_global_absorbing_nat p hp hγ (Nat.ceil (ℓ - 1)) ℓ hℓ
    (by linarith [Nat.le_ceil (ℓ - 1)])

end GeOneGlobalAbsorbing

end Papers.arxiv_2607_23431

end
