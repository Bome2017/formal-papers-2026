module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.Fujita

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Papers.arxiv_2604_09949.LocalExistencePicard
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Local Smooth Parabolic Existence for the Viscous Two-Channel System

Establishes local-in-time smooth classical existence for the viscous two-channel Riccati--diffusion
system `(eq:twochannel)` and the scalar Fujita equation `(eq:fujita)` on the whole real line, with
existence time `\delta > 0` depending only on the viscosity `\nu > 0` and an `L^1 \cap L^\infty`
bound on the initial data and their first spatial derivatives, supporting the viscous well-posedness
and continuation arguments of Rishad Shahmurov, *"Vorticity-Response Blowup in Axisymmetric
Models"* (`arXiv:2604.09949`).

## Main declarations

* `Papers.arxiv_2604_09949.rescaleSpace`, `Papers.arxiv_2604_09949.rescaleVel`,
  `Papers.arxiv_2604_09949.isTwoChannelModel_rescale_iff`: exact spatial rescaling reducing
  arbitrary viscosity `\nu > 0` to unit viscosity `\nu = 1`.
* `Papers.arxiv_2604_09949.IsSmoothTwoChannelData`,
  `Papers.arxiv_2604_09949.isSmoothTwoChannelData_of_hasCompactSupport`: smooth integrable
  initial-data class with bounded spatial derivatives of all orders.
* `Papers.arxiv_2604_09949.exists_local_smooth_twoChannel_solution`: local smooth classical
  existence for the viscous two-channel system `(eq:twochannel)` via Picard iteration on
  `TauCeti.heatCauchyPotential` and `TauCeti.heatDuhamelPotential`, with lifespan `\delta(\nu, B_0)`
  depending only on `\nu` and the `W^{1,1} \cap W^{1,\infty}` initial bound `B_0`.
* `Papers.arxiv_2604_09949.exists_local_smooth_fujita_solution`: local smooth classical existence
  for the scalar viscous Fujita equation `(eq:fujita)`.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`).
* Viscous two-channel local parabolic well-posedness and continuation restart (Section 4 and
  Appendix A) -- `rescaleSpace`, `rescaleVel`, `isTwoChannelModel_rescale_iff`,
  `IsSmoothTwoChannelData`, `exists_local_smooth_twoChannel_solution`,
  `exists_local_smooth_fujita_solution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped Interval NNReal ENNReal

section RescalingAndData

/-- Spatial rescaling `f_{\nu}(t, y) = f(t, \sqrt{\nu}\, y)` reducing viscosity `\nu > 0` to
unit viscosity. -/
def rescaleSpace (ν : ℝ) (f : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  f t (Real.sqrt ν * y)

/-- Velocity rescaling `V_{\nu}(t, y) = (\sqrt{\nu})^{-1} V(t, \sqrt{\nu}\, y)` paired with
`rescaleSpace`. -/
def rescaleVel (ν : ℝ) (V : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (Real.sqrt ν)⁻¹ * V t (Real.sqrt ν * y)

/-- Evaluation lemma for `rescaleSpace`. -/
@[simp]
theorem rescaleSpace_apply (ν : ℝ) (f : ℝ → ℝ → ℝ) (t y : ℝ) :
    rescaleSpace ν f t y = f t (Real.sqrt ν * y) := by rfl

/-- Evaluation lemma for `rescaleVel`. -/
@[simp]
theorem rescaleVel_apply (ν : ℝ) (V : ℝ → ℝ → ℝ) (t y : ℝ) :
    rescaleVel ν V t y = (Real.sqrt ν)⁻¹ * V t (Real.sqrt ν * y) := by rfl

private lemma timeDeriv_rescaleSpace (ν : ℝ) (f : ℝ → ℝ → ℝ) (t y : ℝ) :
    timeDeriv (rescaleSpace ν f) t y = timeDeriv f t (Real.sqrt ν * y) := by
  rw [timeDeriv_def, timeDeriv_def]
  rfl

private lemma spaceDeriv_rescaleSpace (ν : ℝ) (f : ℝ → ℝ → ℝ) (t y : ℝ) :
    spaceDeriv (rescaleSpace ν f) t y = Real.sqrt ν * spaceDeriv f t (Real.sqrt ν * y) := by
  rw [spaceDeriv_def, spaceDeriv_def]
  change deriv (fun x ↦ f t (Real.sqrt ν * x)) y = _
  simpa [smul_eq_mul] using deriv_comp_mul_left (Real.sqrt ν) (f t) y

private lemma spaceDeriv2_rescaleSpace {ν : ℝ} (hν : 0 ≤ ν) (f : ℝ → ℝ → ℝ) (t y : ℝ) :
    spaceDeriv2 (rescaleSpace ν f) t y = ν * spaceDeriv2 f t (Real.sqrt ν * y) := by
  have h := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 (Real.sqrt ν) (f t)) y
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    smul_eq_mul, Real.sq_sqrt hν] at h
  rw [spaceDeriv2_def, spaceDeriv2_def]
  exact h

private lemma spaceDeriv_rescaleVel {ν : ℝ} (hν : 0 < ν) (V : ℝ → ℝ → ℝ) (t y : ℝ) :
    spaceDeriv (rescaleVel ν V) t y = spaceDeriv V t (Real.sqrt ν * y) := by
  have hs : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  rw [spaceDeriv_def, spaceDeriv_def]
  change deriv (fun z ↦ (Real.sqrt ν)⁻¹ * V t (Real.sqrt ν * z)) y = _
  rw [deriv_const_mul_field, deriv_comp_mul_left (Real.sqrt ν) (V t) y, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hs, one_mul]

/-- Exact spatial rescaling equivalence: for `\nu > 0`, `(a_+, a_-, V)` satisfies the two-channel
system with viscosity `\nu` on `T` if and only if `(rescaleSpace \nu a_+, rescaleSpace \nu a_-,
rescaleVel \nu V)` satisfies the unit-viscosity two-channel system on `T`. -/
theorem isTwoChannelModel_rescale_iff {ν : ℝ} (hν : 0 < ν) {T : Set ℝ} {aPos aNeg V : ℝ → ℝ → ℝ} :
    IsTwoChannelModel ν T aPos aNeg V ↔
      IsTwoChannelModel 1 T (rescaleSpace ν aPos) (rescaleSpace ν aNeg) (rescaleVel ν V) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hsne : Real.sqrt ν ≠ 0 := hs.ne'
  have hpoint : ∀ t y,
      (timeDeriv (rescaleSpace ν aPos) t y + rescaleVel ν V t y *
          spaceDeriv (rescaleSpace ν aPos) t y =
          rescaleSpace ν aPos t y ^ 2 + 1 * spaceDeriv2 (rescaleSpace ν aPos) t y ∧
        timeDeriv (rescaleSpace ν aNeg) t y + rescaleVel ν V t y *
          spaceDeriv (rescaleSpace ν aNeg) t y =
          rescaleSpace ν aNeg t y ^ 2 + 1 * spaceDeriv2 (rescaleSpace ν aNeg) t y ∧
        spaceDeriv (rescaleVel ν V) t y = rescaleSpace ν aPos t y + rescaleSpace ν aNeg t y) ↔
      (timeDeriv aPos t (Real.sqrt ν * y) + V t (Real.sqrt ν * y) *
          spaceDeriv aPos t (Real.sqrt ν * y) =
          aPos t (Real.sqrt ν * y) ^ 2 + ν * spaceDeriv2 aPos t (Real.sqrt ν * y) ∧
        timeDeriv aNeg t (Real.sqrt ν * y) + V t (Real.sqrt ν * y) *
          spaceDeriv aNeg t (Real.sqrt ν * y) =
          aNeg t (Real.sqrt ν * y) ^ 2 + ν * spaceDeriv2 aNeg t (Real.sqrt ν * y) ∧
        spaceDeriv V t (Real.sqrt ν * y) =
          aPos t (Real.sqrt ν * y) + aNeg t (Real.sqrt ν * y)) := by
    intro t y
    rw [timeDeriv_rescaleSpace, timeDeriv_rescaleSpace, spaceDeriv_rescaleSpace,
      spaceDeriv_rescaleSpace, spaceDeriv2_rescaleSpace hν.le, spaceDeriv2_rescaleSpace hν.le,
      spaceDeriv_rescaleVel hν, rescaleSpace_apply, rescaleSpace_apply, rescaleVel_apply]
    have hmul : ∀ u v : ℝ, (Real.sqrt ν)⁻¹ * u * (Real.sqrt ν * v) = u * v :=
      fun u v ↦ by field_simp [hsne]
    simp only [hmul, one_mul]
  rw [isTwoChannelModel_iff, isTwoChannelModel_iff]
  refine ⟨fun ⟨hEq, hV0⟩ ↦ ⟨fun t ht y ↦ (hpoint t y).mpr (hEq t ht (Real.sqrt ν * y)),
      fun t ht ↦ by simp [rescaleVel_apply, hV0 t ht]⟩,
    fun ⟨hEq, hV0⟩ ↦ ⟨fun t ht x ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have hy := (hpoint t ((Real.sqrt ν)⁻¹ * x)).mp (hEq t ht ((Real.sqrt ν)⁻¹ * x))
    rwa [mul_inv_cancel_left₀ hsne] at hy
  · have h0 := hV0 t ht
    rw [rescaleVel_apply, mul_zero, mul_eq_zero] at h0
    exact h0.resolve_left (inv_ne_zero hsne)

/-- Smooth integrable initial data for the two-channel viscous system: both profiles are `C^\infty`,
both profiles and their first derivatives are integrable on `\mathbb{R}`, and every spatial
derivative of every order is uniformly bounded on `\mathbb{R}`. -/
def IsSmoothTwoChannelData (aPos₀ aNeg₀ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) aPos₀ ∧ ContDiff ℝ (⊤ : ℕ∞) aNeg₀ ∧
  Integrable aPos₀ ∧ Integrable aNeg₀ ∧
  Integrable (deriv aPos₀) ∧ Integrable (deriv aNeg₀) ∧
  ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ,
    |iteratedDeriv n aPos₀ x| ≤ C ∧ |iteratedDeriv n aNeg₀ x| ≤ C

/-- Unfolding equivalence for `IsSmoothTwoChannelData`. -/
@[simp]
theorem isSmoothTwoChannelData_iff (aPos₀ aNeg₀ : ℝ → ℝ) :
    IsSmoothTwoChannelData aPos₀ aNeg₀ ↔
      ContDiff ℝ (⊤ : ℕ∞) aPos₀ ∧ ContDiff ℝ (⊤ : ℕ∞) aNeg₀ ∧
      Integrable aPos₀ ∧ Integrable aNeg₀ ∧
      Integrable (deriv aPos₀) ∧ Integrable (deriv aNeg₀) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ,
        |iteratedDeriv n aPos₀ x| ≤ C ∧ |iteratedDeriv n aNeg₀ x| ≤ C := by rfl

/-- Any pair of smooth compactly supported profiles satisfies `IsSmoothTwoChannelData`. -/
theorem isSmoothTwoChannelData_of_hasCompactSupport {aPos₀ aNeg₀ : ℝ → ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) aPos₀) (hn : ContDiff ℝ (⊤ : ℕ∞) aNeg₀)
    (hp_supp : HasCompactSupport aPos₀) (hn_supp : HasCompactSupport aNeg₀) :
    IsSmoothTwoChannelData aPos₀ aNeg₀ := by
  have hp1 : ContDiff ℝ 1 aPos₀ := hp.of_le (by simp)
  have hn1 : ContDiff ℝ 1 aNeg₀ := hn.of_le (by simp)
  refine ⟨hp, hn, hp.continuous.integrable_of_hasCompactSupport hp_supp,
    hn.continuous.integrable_of_hasCompactSupport hn_supp,
    (hp1.continuous_deriv le_rfl).integrable_of_hasCompactSupport hp_supp.deriv,
    (hn1.continuous_deriv le_rfl).integrable_of_hasCompactSupport hn_supp.deriv, fun k ↦ ?_⟩
  have hsupp : ∀ {g : ℝ → ℝ}, HasCompactSupport g → ∀ m, HasCompactSupport (iteratedDeriv m g) := by
    intro g hg m; induction m with
    | zero => simpa [iteratedDeriv_zero] using hg
    | succ m ih => simpa [iteratedDeriv_succ] using ih.deriv
  obtain ⟨Cp, hCp⟩ := (hp.continuous_iteratedDeriv k (by simp)).bounded_above_of_compact_support
    (hsupp hp_supp k)
  obtain ⟨Cn, hCn⟩ := (hn.continuous_iteratedDeriv k (by simp)).bounded_above_of_compact_support
    (hsupp hn_supp k)
  refine ⟨max Cp Cn, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ hCp x).trans (le_max_left _ _)
  · exact (Real.norm_eq_abs _ ▸ hCn x).trans (le_max_right _ _)

end RescalingAndData

section LocalExistenceHelpers

private lemma velOf_sub_velOf_le {a₁ b₁ a₀ b₀ : ℝ → ℝ → ℝ} {t : ℝ}
    (hc1 : Continuous (a₁ t) ∧ Continuous (b₁ t)) (hc0 : Continuous (a₀ t) ∧ Continuous (b₀ t))
    (hiP : Integrable (fun z ↦ a₁ t z - a₀ t z)) (hiN : Integrable (fun z ↦ b₁ t z - b₀ t z))
    (y : ℝ) :
    |velOf a₁ b₁ t y - velOf a₀ b₀ t y| ≤
      (∫ z, |a₁ t z - a₀ t z|) + ∫ z, |b₁ t z - b₀ t z| := by
  have hi1 : IntervalIntegrable (fun z ↦ a₁ t z + b₁ t z) volume 0 y :=
    (hc1.1.add hc1.2).intervalIntegrable 0 y
  have hi0 : IntervalIntegrable (fun z ↦ a₀ t z + b₀ t z) volume 0 y :=
    (hc0.1.add hc0.2).intervalIntegrable 0 y
  rw [velOf_apply, velOf_apply, ← intervalIntegral.integral_sub hi1 hi0,
    intervalIntegral.integral_congr (g := fun z ↦ (a₁ t z - a₀ t z) + (b₁ t z - b₀ t z))
      fun z _ ↦ by ring]
  calc |∫ z in (0 : ℝ)..y, ((a₁ t z - a₀ t z) + (b₁ t z - b₀ t z))|
      ≤ ∫ z, |(a₁ t z - a₀ t z) + (b₁ t z - b₀ t z)| :=
        abs_intervalIntegral_zero_le_integral_abs (hiP.add hiN) y
    _ ≤ ∫ z, (|a₁ t z - a₀ t z| + |b₁ t z - b₀ t z|) :=
        integral_mono (hiP.add hiN).abs (hiP.abs.add hiN.abs) fun z ↦ abs_add_le _ _
    _ = (∫ z, |a₁ t z - a₀ t z|) + ∫ z, |b₁ t z - b₀ t z| := integral_add hiP.abs hiN.abs

private lemma contDiff_infty_of_iteratedDeriv {f : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu0 : f = u 0) (hu_cont : ∀ k, Continuous (u k))
    (hderiv : ∀ k x, HasDerivAt (u k) (u (k + 1) x) x) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [hu0, contDiff_infty]; intro N
  have hall : ∀ n k : ℕ, ContDiff ℝ n (u k) := by
    intro n; induction n with
    | zero => intro k; rw [Nat.cast_zero, contDiff_zero]; exact hu_cont k
    | succ n ih =>
      intro k; rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hderiv k x).differentiableAt, fun h ↦ by simp at h, ?_⟩
      rw [show deriv (u k) = u (k + 1) from funext fun x ↦ (hderiv k x).deriv]
      exact ih (k + 1)
  exact hall N 0

private lemma iteratedDeriv_limit_of_tendstoUniformlyOn {δ : ℝ} {a_u : ℕ → ℝ → ℝ → ℝ}
    {u_k : ℕ → ℝ × ℝ → ℝ} (ha_sm : ∀ n, IsStripSmooth δ (a_u n))
    (hu_k : ∀ k, TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ iteratedDeriv k (a_u n p.1) p.2)
      (u_k k) atTop (Icc 0 δ ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 δ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ u_k 0 (t, x)) ∧
      ∀ k : ℕ, iteratedDeriv k (fun x ↦ u_k 0 (t, x)) = fun x ↦ u_k k (t, x) := by
  have hslice : ∀ j, TendstoLocallyUniformlyOn (fun n x ↦ iteratedDeriv j (a_u n t) x)
      (fun x ↦ u_k j (t, x)) atTop univ := fun j ↦ by
    refine (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_).tendstoLocallyUniformlyOn
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu_k j) ε hε] with n hn x _
    exact hn (t, x) ⟨ht, mem_univ x⟩
  have hderiv : ∀ k x, HasDerivAt (fun y ↦ u_k k (t, y)) (u_k (k + 1) (t, x)) x := fun k x ↦
    hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (hslice (k + 1))
      (Eventually.of_forall fun n y _ ↦ by
        have hcd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (a_u n t) :=
          (((isStripSmooth_iff δ _).mp (ha_sm n)).1 t ht).of_le (by simp)
        exact ((hcd.differentiable_iteratedDeriv k (by norm_cast; omega)) y).hasDerivAt.congr_deriv
          (congrFun (iteratedDeriv_succ (f := a_u n t)) y).symm)
      (fun y _ ↦ (hu_k k).tendsto_at ⟨ht, mem_univ y⟩) (mem_univ x)
  refine ⟨contDiff_infty_of_iteratedDeriv rfl (fun k ↦ continuous_iff_continuousAt.mpr fun x ↦
      (hderiv k x).continuousAt) hderiv, fun k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => funext x; rw [iteratedDeriv_succ, ih, (hderiv k x).deriv]

private lemma duhamel_limit_on_strip {δ : ℝ} (hδ : 0 ≤ δ) {a_u : ℝ → ℝ → ℝ}
    {aₙ : ℕ → ℝ → ℝ → ℝ} {f_u : ℝ → ℝ → ℝ} {fₙ : ℕ → ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (ha_lim : ∀ t ∈ Icc 0 δ, ∀ x, Tendsto (fun n ↦ aₙ n t x) atTop (𝓝 (a_u t x)))
    (ha_rec : ∀ n, ∀ t ∈ Icc 0 δ, ∀ x, aₙ (n + 1) t x =
      TauCeti.heatCauchyPotential g₀ t x + TauCeti.heatDuhamelPotential (fₙ n) t x)
    (hf_c : Continuous (Function.uncurry f_u)) (hf_b : ∃ M, ∀ s y, |f_u s y| ≤ M)
    (hfn : ∀ n, Continuous (Function.uncurry (fₙ n)) ∧ ∃ M, ∀ s y, |fₙ n s y| ≤ M)
    (hε : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n s y, |f_u s y - fₙ n s y| ≤ ε n)
    {t : ℝ} (ht : t ∈ Icc 0 δ) (x : ℝ) :
    a_u t x = TauCeti.heatCauchyPotential g₀ t x + TauCeti.heatDuhamelPotential f_u t x := by
  obtain ⟨M, hf_b⟩ := hf_b; obtain ⟨ε, hε0, hε⟩ := hε
  have hd_lim : Tendsto (fun n ↦ TauCeti.heatDuhamelPotential (fₙ n) t x) atTop
      (𝓝 (TauCeti.heatDuhamelPotential f_u t x)) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε0 (η / (δ + 1)) (div_pos hη (by linarith))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm,
      heatDuhamelPotential_sub hf_c hf_b (hfn n).1 (hfn n).2.choose_spec ht.1 x]
    have hb := TauCeti.norm_heatDuhamelPotential_le (E := ℝ)
      (f := fun s y ↦ f_u s y - fₙ n s y) (M := ε n) ht.1
      (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hε n s y) x
    rw [Real.norm_eq_abs] at hb
    have hεn : |ε n| < η / (δ + 1) := by simpa [Real.dist_eq] using hN n hn
    have h1 : ε n * t ≤ |ε n| * δ :=
      (le_abs_self _).trans ((by rw [abs_mul, abs_of_nonneg ht.1] : |ε n * t| = |ε n| * t).le.trans
        (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
    have h2 : |ε n| * δ ≤ (η / (δ + 1)) * δ := mul_le_mul_of_nonneg_right hεn.le hδ
    have h3 : (η / (δ + 1)) * (δ + 1) = η := by field_simp
    nlinarith
  have hrhs : Tendsto (fun n ↦ TauCeti.heatCauchyPotential g₀ t x +
      TauCeti.heatDuhamelPotential (fₙ n) t x) atTop
      (𝓝 (TauCeti.heatCauchyPotential g₀ t x + TauCeti.heatDuhamelPotential f_u t x)) :=
    tendsto_const_nhds.add hd_lim
  simp_rw [← ha_rec _ t ht x] at hrhs
  exact tendsto_nhds_unique ((ha_lim t ht x).comp (tendsto_add_atTop_nat 1)) hrhs

private lemma hasDerivAt_of_duhamel_strip {δ : ℝ} {g₀ : ℝ → ℝ} {a_u f_u : ℝ → ℝ → ℝ}
    (hg₀_cd : ContDiff ℝ (⊤ : ℕ∞) g₀) (hg₀_bdd : ∀ j, ∃ C, ∀ x, |iteratedDeriv j g₀ x| ≤ C)
    (hf_cd : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (f_u s))
    (hf_cont : ∀ k, Continuous (Function.uncurry fun s y ↦ iteratedDeriv k (f_u s) y))
    (hf_bdd : ∀ k, ∃ M, ∀ s y, |iteratedDeriv k (f_u s) y| ≤ M)
    (ha_eq : ∀ t ∈ Icc 0 δ, ∀ x, a_u t x =
      TauCeti.heatCauchyPotential g₀ t x + TauCeti.heatDuhamelPotential f_u t x)
    {t : ℝ} (ht : t ∈ Ioo 0 δ) (x : ℝ) :
    HasDerivAt (fun s ↦ a_u s x) (spaceDeriv2 a_u t x + f_u t x) t := by
  obtain ⟨M0, hM0⟩ := hg₀_bdd 0; obtain ⟨M1, hM1⟩ := hg₀_bdd 1; obtain ⟨M2, hM2⟩ := hg₀_bdd 2
  obtain ⟨Mf, hMf⟩ := hf_bdd 0; obtain ⟨Lf, hLf⟩ := hf_bdd 1
  have hd := hasDerivAt_heatCauchy_add_duhamel (hg_cd := hg₀_cd.of_le (by simp))
    (fun y ↦ by simpa [iteratedDeriv_zero] using hM0 y)
    (fun y ↦ by simpa [iteratedDeriv_one] using hM1 y) hM2
    (by simpa [iteratedDeriv_zero] using hf_cont 0)
    (fun s y ↦ by simpa [iteratedDeriv_zero] using hMf s y)
    (fun s ↦ (hf_cd s).differentiable (by simp))
    (fun s y ↦ by simpa [iteratedDeriv_one] using hLf s y) ht x
  have hev : (fun s ↦ TauCeti.heatCauchyPotential g₀ s x +
      TauCeti.heatDuhamelPotential f_u s x) =ᶠ[𝓝 t] fun s ↦ a_u s x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (ha_eq s (Ioo_subset_Icc_self hs) x).symm
  have hsp : spaceDeriv2 (fun s y ↦ TauCeti.heatCauchyPotential g₀ s y +
      TauCeti.heatDuhamelPotential f_u s y) t x = spaceDeriv2 a_u t x := by
    rw [spaceDeriv2_def, spaceDeriv2_def, show (fun y ↦ TauCeti.heatCauchyPotential g₀ t y +
      TauCeti.heatDuhamelPotential f_u t y) = a_u t from funext fun y ↦ (ha_eq t
      (Ioo_subset_Icc_self ht) y).symm]
  rw [hsp] at hd
  exact hd.congr_of_eventuallyEq hev.symm

private lemma contDiff_iteratedDeriv_of_infty {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (k m : ℕ) : ContDiff ℝ m (iteratedDeriv k g) := by
  induction k generalizing m with
  | zero => simpa [iteratedDeriv_zero] using hg.of_le (by simp)
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_succ_iff_deriv.mp (ih (m + 1))).2.2

private lemma iteratedDeriv_two_iteratedDeriv (k : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv 2 (iteratedDeriv k g) = iteratedDeriv (k + 2) g := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, ← iteratedDeriv_succ, ← iteratedDeriv_succ]

private lemma contDiffOn_duhamel_succ_step {δ : ℝ} {g₀ : ℝ → ℝ} {a_u f_u : ℝ → ℝ → ℝ}
    (N : ℕ) (ha_sm : IsStripSmooth δ a_u)
    (hg₀_cd : ContDiff ℝ (⊤ : ℕ∞) g₀) (hg₀_bdd : ∀ j, ∃ C, ∀ x, |iteratedDeriv j g₀ x| ≤ C)
    (hf_cd : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (f_u s))
    (hf_cont : ∀ k, Continuous (Function.uncurry fun s y ↦ iteratedDeriv k (f_u s) y))
    (hf_bdd : ∀ k, ∃ M, ∀ s y, |iteratedDeriv k (f_u s) y| ≤ M)
    (ha_du : ∀ t ∈ Icc 0 δ, ∀ k : ℕ, iteratedDeriv k (a_u t) = fun x ↦
      TauCeti.heatCauchyPotential (iteratedDeriv k g₀) t x +
        TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (f_u s)) t x)
    (ha_N : ∀ k : ℕ, ContDiffOn ℝ N
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (a_u p.1) p.2) (Ioo 0 δ ×ˢ univ))
    (hf_N : ∀ k : ℕ, ContDiffOn ℝ N
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (f_u p.1) p.2) (Ioo 0 δ ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ (N + 1 : ℕ)
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (a_u p.1) p.2) (Ioo 0 δ ×ˢ univ) := by
  have hFx : ∀ p ∈ Ioo 0 δ ×ˢ (univ : Set ℝ), HasDerivAt (fun y ↦ iteratedDeriv k (a_u p.1) y)
      (iteratedDeriv (k + 1) (a_u p.1) p.2) p.2 := fun p hp ↦ by
    have hcd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (a_u p.1) :=
      (((isStripSmooth_iff δ a_u).mp ha_sm).1 p.1 (Ioo_subset_Icc_self hp.1)).of_le (by simp)
    exact ((hcd.differentiable_iteratedDeriv k (by norm_cast; omega)) p.2).hasDerivAt.congr_deriv
      (congrFun (iteratedDeriv_succ (f := a_u p.1)) p.2).symm
  have hFt : ∀ p ∈ Ioo 0 δ ×ˢ (univ : Set ℝ), HasDerivAt (fun s ↦ iteratedDeriv k (a_u s) p.2)
      (iteratedDeriv (k + 2) (a_u p.1) p.2 + iteratedDeriv k (f_u p.1) p.2) p.1 := fun p hp ↦ by
    have hd := hasDerivAt_heatCauchy_add_duhamel (contDiff_iteratedDeriv_of_infty hg₀_cd k 2)
      (hg₀_bdd k).choose_spec
      (fun y ↦ by rw [← iteratedDeriv_succ]; exact (hg₀_bdd (k + 1)).choose_spec y)
      (fun y ↦ by rw [iteratedDeriv_two_iteratedDeriv]; exact (hg₀_bdd (k + 2)).choose_spec y)
      (hf_cont k) (hf_bdd k).choose_spec
      (fun s ↦ ((hf_cd s).of_le (m := ((k + 1 : ℕ) : ℕ∞)) (by simp)).differentiable_iteratedDeriv
        k (by norm_cast; omega))
      (fun s y ↦ by change |deriv (iteratedDeriv k (f_u s)) y| ≤ _
                    rw [← iteratedDeriv_succ]; exact (hf_bdd (k + 1)).choose_spec s y) hp.1 p.2
    have hev : (fun s ↦ TauCeti.heatCauchyPotential (iteratedDeriv k g₀) s p.2 +
        TauCeti.heatDuhamelPotential (fun r ↦ iteratedDeriv k (f_u r)) s p.2) =ᶠ[𝓝 p.1]
        fun s ↦ iteratedDeriv k (a_u s) p.2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.1] with s hs
      exact (congrFun (ha_du s (Ioo_subset_Icc_self hs) k) p.2).symm
    have hsp : spaceDeriv2 (fun s y ↦ TauCeti.heatCauchyPotential (iteratedDeriv k g₀) s y +
        TauCeti.heatDuhamelPotential (fun r ↦ iteratedDeriv k (f_u r)) s y) p.1 p.2 =
        iteratedDeriv (k + 2) (a_u p.1) p.2 := by
      rw [spaceDeriv2_def, ← iteratedDeriv_one, ← iteratedDeriv_succ',
        (ha_du p.1 (Ioo_subset_Icc_self hp.1) k).symm, iteratedDeriv_two_iteratedDeriv]
    rw [hsp] at hd
    exact hd.congr_of_eventuallyEq hev.symm
  exact contDiffOn_succ_of_partials (isOpen_Ioo.prod isOpen_univ) hFt hFx
    ((ha_N (k + 2)).add (hf_N k)) (ha_N (k + 1))

private lemma duhamel_limit_of_isStripSmooth {δ : ℝ} (hδ : 0 ≤ δ) {a_u : ℝ → ℝ → ℝ}
    {aₙ : ℕ → ℝ → ℝ → ℝ} {f_u : ℝ → ℝ → ℝ} {fₙ : ℕ → ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (ha_lim : ∀ t ∈ Icc 0 δ, ∀ x, Tendsto (fun n ↦ aₙ n t x) atTop (𝓝 (a_u t x)))
    (ha_rec : ∀ n, ∀ t ∈ Icc 0 δ, ∀ x, aₙ (n + 1) t x =
      TauCeti.heatCauchyPotential g₀ t x + TauCeti.heatDuhamelPotential (clampTime hδ (fₙ n)) t x)
    (hf_sm : IsStripSmooth δ f_u) (hfn_sm : ∀ n, IsStripSmooth δ (fₙ n))
    (hε : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n s y,
      |clampTime hδ f_u s y - clampTime hδ (fₙ n) s y| ≤ ε n)
    {t : ℝ} (ht : t ∈ Icc 0 δ) (x : ℝ) :
    a_u t x = TauCeti.heatCauchyPotential g₀ t x +
      TauCeti.heatDuhamelPotential (clampTime hδ f_u) t x := by
  have hfp := clampTime_isStripSmooth_props hδ hf_sm
  exact duhamel_limit_on_strip (fₙ := fun n ↦ clampTime hδ (fₙ n)) hδ ha_lim ha_rec
    (by simpa [iteratedDeriv_zero] using hfp.2.1 0)
    (by simpa [iteratedDeriv_zero] using hfp.2.2 0)
    (fun n ↦ let h := clampTime_isStripSmooth_props hδ (hfn_sm n)
      ⟨by simpa [iteratedDeriv_zero] using h.2.1 0,
       by simpa [iteratedDeriv_zero] using h.2.2 0⟩) hε ht x

private lemma scale_profile_W11_W1inf {s B₀ : ℝ} (hs : 0 < s) {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_int : Integrable g) (hdg_int : Integrable (deriv g))
    (hg_Ck : ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv k g x| ≤ C)
    (hg_inf : ∀ x, |g x| ≤ B₀) (hg_L1 : (∫ x, |g x|) ≤ B₀)
    (hdg_inf : ∀ x, |deriv g x| ≤ B₀) (hdg_L1 : (∫ x, |deriv g x|) ≤ B₀) :
    let B₁ : ℝ := max B₀ (max (s⁻¹ * B₀) (s * B₀))
    let b : ℝ → ℝ := fun y ↦ g (s * y)
    ContDiff ℝ (⊤ : ℕ∞) b ∧ Integrable b ∧ Integrable (deriv b) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ y : ℝ, |iteratedDeriv k b y| ≤ C) ∧
      (∀ y, |b y| ≤ B₁) ∧ (∫ y, |b y|) ≤ B₁ ∧
      (∀ y, |deriv b y| ≤ B₁) ∧ (∫ y, |deriv b y|) ≤ B₁ := by
  intro B₁ b
  have hs_ne : s ≠ 0 := hs.ne'
  have hb_deriv : deriv b = fun y ↦ s * deriv g (s * y) := funext fun y ↦ by
    simpa [b, smul_eq_mul] using deriv_comp_mul_left s g y
  refine ⟨hg_cd.comp (contDiff_const.mul contDiff_id), hg_int.comp_mul_left' hs_ne,
    by rw [hb_deriv]; exact (hdg_int.comp_mul_left' hs_ne).const_mul s, fun k ↦ ?_,
    fun y ↦ (hg_inf (s * y)).trans (le_max_left _ _), ?_, fun y ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hg_Ck k
    refine ⟨|s| ^ k * max C 0, fun y ↦ ?_⟩
    have h1 : iteratedDeriv k b y = s ^ k * iteratedDeriv k g (s * y) := by
      simpa [b, smul_eq_mul] using congrFun (TauCeti.iteratedDeriv_comp_mul_left k s g) y
    rw [h1, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ((hC (s * y)).trans (le_max_left _ _)) (by positivity)
  · dsimp only [b]
    rw [Measure.integral_comp_mul_left (fun z ↦ |g z|) s, smul_eq_mul, abs_inv, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left hg_L1 (inv_nonneg.mpr hs.le)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [hb_deriv, abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hdg_inf (s * y)) hs.le).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · rw [hb_deriv]
    simp_rw [abs_mul, abs_of_pos hs]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun z ↦ |deriv g z|) s,
      smul_eq_mul, abs_inv, abs_of_pos hs, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
    exact hdg_L1.trans (le_max_left _ _)

/-- Parameterized unit-viscosity (`ν = 1`, `|β| ≤ 1`) local smooth existence theorem, covering both
the viscous two-channel system (`β = 1`) and the scalar Fujita equation (`β = 0`). -/
private theorem exists_local_smooth_unit_solution {B₀ β : ℝ} (hB₀ : 0 < B₀) (hβ : |β| ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {aPos₀ aNeg₀ : ℝ → ℝ},
        IsSmoothTwoChannelData aPos₀ aNeg₀ →
        (∀ x, |aPos₀ x| ≤ B₀ ∧ |aNeg₀ x| ≤ B₀) →
        (∫ x, |aPos₀ x|) ≤ B₀ →
        (∫ x, |aNeg₀ x|) ≤ B₀ →
        (∀ x, |deriv aPos₀ x| ≤ B₀ ∧ |deriv aNeg₀ x| ≤ B₀) →
        (∫ x, |deriv aPos₀ x|) ≤ B₀ →
        (∫ x, |deriv aNeg₀ x|) ≤ B₀ →
        ∃ aPos aNeg V : ℝ → ℝ → ℝ,
          (∀ t ∈ Ioo 0 δ, ∀ x,
            timeDeriv aPos t x + β * V t x * spaceDeriv aPos t x =
              aPos t x ^ 2 + spaceDeriv2 aPos t x ∧
            timeDeriv aNeg t x + β * V t x * spaceDeriv aNeg t x =
              aNeg t x ^ 2 + spaceDeriv2 aNeg t x ∧
            spaceDeriv V t x = aPos t x + aNeg t x) ∧
          (∀ t ∈ Ioo 0 δ, V t 0 = 0) ∧
          aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀ ∧
          ContinuousOn (Function.uncurry aPos) (Icc 0 δ ×ˢ univ) ∧
          ContinuousOn (Function.uncurry aNeg) (Icc 0 δ ×ˢ univ) ∧
          ContinuousOn (Function.uncurry V) (Icc 0 δ ×ˢ univ) ∧
          ContinuousOn (Function.uncurry (spaceDeriv aPos)) (Icc 0 δ ×ˢ univ) ∧
          ContinuousOn (Function.uncurry (spaceDeriv aNeg)) (Icc 0 δ ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (Ioo 0 δ ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (Ioo 0 δ ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (Ioo 0 δ ×ˢ univ) ∧
          (∀ t ∈ Icc 0 δ, Integrable (aPos t) ∧ Integrable (aNeg t) ∧
            Integrable (spaceDeriv aPos t) ∧ Integrable (spaceDeriv aNeg t)) ∧
          (∃ M₁ : ℝ, ∀ t ∈ Icc 0 δ,
            (∫ x, |aPos t x|) ≤ M₁ ∧ (∫ x, |aNeg t x|) ≤ M₁ ∧
            (∫ x, |spaceDeriv aPos t x|) ≤ M₁ ∧ (∫ x, |spaceDeriv aNeg t x|) ≤ M₁) ∧
          (∀ k : ℕ, ∃ Mk : ℝ, ∀ t ∈ Icc 0 δ, ∀ x : ℝ,
            |iteratedDeriv k (aPos t) x| ≤ Mk ∧ |iteratedDeriv k (aNeg t) x| ≤ Mk) ∧
          (∃ Mt : ℝ, ∀ t ∈ Ioo 0 δ, ∀ x : ℝ,
            |timeDeriv aPos t x| ≤ Mt ∧ |timeDeriv aNeg t x| ≤ Mt) ∧
          (∀ t ∈ Icc 0 δ, ∀ x : ℝ, V t x = ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y)) := by
  obtain ⟨δ, R, hδ_pos, hR_pos, hPicard⟩ := exists_picard_iterates_convergent hB₀ hβ
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  refine ⟨δ, hδ_pos, ?_⟩
  intro aPos₀ aNeg₀ hData ha0_inf hp0_L1 hn0_L1 hd0_inf hdp0_L1 hdn0_L1
  rcases (isSmoothTwoChannelData_iff _ _).mp hData with
    ⟨hp0_cd, hn0_cd, hp0_int, hn0_int, hdp0_int, hdn0_int, h0_bdd⟩
  obtain ⟨aP, aN, hStepA_ball, ha0_seq, ha_iter_eq, ha_L1_contr, hStepB⟩ :=
    hPicard hp0_cd hn0_cd hp0_int hn0_int hdp0_int hdn0_int h0_bdd
      ha0_inf hp0_L1 hn0_L1 hd0_inf hdp0_L1 hdn0_L1
  choose Mk Dk hMk0 hDk0 hDkS hMk_bdd hDk_diff using hStepB
  have h0p_bdd : ∀ j, ∃ C, ∀ x, |iteratedDeriv j aPos₀ x| ≤ C :=
    fun j ↦ ⟨(h0_bdd j).choose, fun x ↦ ((h0_bdd j).choose_spec x).1⟩
  have h0n_bdd : ∀ j, ∃ C, ∀ x, |iteratedDeriv j aNeg₀ x| ≤ C :=
    fun j ↦ ⟨(h0_bdd j).choose, fun x ↦ ((h0_bdd j).choose_spec x).2⟩
  have hlim_ex : ∀ k : ℕ, ∃ (uP uN : ℝ × ℝ → ℝ),
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ iteratedDeriv k (aP n p.1) p.2)
        uP atTop (Icc 0 δ ×ˢ univ) ∧
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ iteratedDeriv k (aN n p.1) p.2)
        uN atTop (Icc 0 δ ×ˢ univ) := fun k ↦ by
    obtain ⟨uP, huP, _⟩ := exists_tendstoUniformlyOn_of_summable_diff
      (f := fun n (p : ℝ × ℝ) ↦ iteratedDeriv k (aP n p.1) p.2)
      (s := (Icc 0 δ ×ˢ univ : Set (ℝ × ℝ))) (hDkS k) (fun n p hp ↦ (hDk_diff k n p.1 hp.1 p.2).1)
    obtain ⟨uN, huN, _⟩ := exists_tendstoUniformlyOn_of_summable_diff
      (f := fun n (p : ℝ × ℝ) ↦ iteratedDeriv k (aN n p.1) p.2)
      (s := (Icc 0 δ ×ˢ univ : Set (ℝ × ℝ))) (hDkS k) (fun n p hp ↦ (hDk_diff k n p.1 hp.1 p.2).2)
    exact ⟨uP, uN, huP, huN⟩
  choose uP uN huP huN using hlim_ex
  let aPos : ℝ → ℝ → ℝ := fun t x ↦ uP 0 (t, x)
  let aNeg : ℝ → ℝ → ℝ := fun t x ↦ uN 0 (t, x)
  let V : ℝ → ℝ → ℝ := velOf aPos aNeg
  have hu_cont : ∀ k, ContinuousOn (uP k) (Icc 0 δ ×ˢ univ) ∧
      ContinuousOn (uN k) (Icc 0 δ ×ˢ univ) := fun k ↦
    ⟨(huP k).continuousOn ((Eventually.of_forall fun n ↦
        ((isStripSmooth_iff δ (aP n)).mp (hStepA_ball n).1).2.1 k).frequently),
     (huN k).continuousOn ((Eventually.of_forall fun n ↦
        ((isStripSmooth_iff δ (aN n)).mp (hStepA_ball n).2.1).2.1 k).frequently)⟩
  have hu_bdd : ∀ k, ∀ t ∈ Icc 0 δ, ∀ x, |uP k (t, x)| ≤ Mk k ∧ |uN k (t, x)| ≤ Mk k :=
    fun k t ht x ↦
      ⟨le_of_tendsto ((huP k).tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩).abs
          (Eventually.of_forall fun n ↦ (hMk_bdd k n t ht x).1),
        le_of_tendsto ((huN k).tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩).abs
          (Eventually.of_forall fun n ↦ (hMk_bdd k n t ht x).2)⟩
  have hlim_P := fun t (ht : t ∈ Icc 0 δ) ↦
    iteratedDeriv_limit_of_tendstoUniformlyOn (fun n ↦ (hStepA_ball n).1) huP ht
  have hlim_N := fun t (ht : t ∈ Icc 0 δ) ↦
    iteratedDeriv_limit_of_tendstoUniformlyOn (fun n ↦ (hStepA_ball n).2.1) huN ht
  have ha_cd_slice : ∀ t ∈ Icc 0 δ, ContDiff ℝ (⊤ : ℕ∞) (aPos t) ∧ ContDiff ℝ (⊤ : ℕ∞) (aNeg t) :=
    fun t ht ↦ ⟨(hlim_P t ht).1, (hlim_N t ht).1⟩
  have hiter_eq : ∀ k, ∀ t ∈ Icc 0 δ, iteratedDeriv k (aPos t) = (fun x ↦ uP k (t, x)) ∧
      iteratedDeriv k (aNeg t) = (fun x ↦ uN k (t, x)) :=
    fun k t ht ↦ ⟨(hlim_P t ht).2 k, (hlim_N t ht).2 k⟩
  have ha0_eq : aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀ := by
    have h0_pt : ∀ {u₀ : ℝ × ℝ → ℝ} {aₙ : ℕ → ℝ → ℝ → ℝ} {g₀ : ℝ → ℝ},
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ iteratedDeriv 0 (aₙ n p.1) p.2)
          u₀ atTop (Icc 0 δ ×ˢ univ) →
        (∀ x, aₙ 0 0 x = g₀ x) → (∀ n x, aₙ (n + 1) 0 x = g₀ x) →
        (fun x ↦ u₀ (0, x)) = g₀ := fun {u₀ aₙ g₀} hu ha0 haS ↦ funext fun x ↦ by
      have hpt := hu.tendsto_at (x := (0, x)) ⟨⟨le_rfl, hδ_nonneg⟩, mem_univ x⟩
      have hc : (fun n ↦ iteratedDeriv 0 (aₙ n 0) x) = fun _ ↦ g₀ x := funext fun n ↦ by
        rw [iteratedDeriv_zero]; cases n with | zero => exact ha0 x | succ n => exact haS n x
      rw [hc] at hpt; exact tendsto_nhds_unique hpt tendsto_const_nhds
    exact ⟨h0_pt (huP 0) (fun x ↦ (ha0_seq x).1) (fun n x ↦ by
        simpa [TauCeti.heatCauchyPotential_zero, TauCeti.heatDuhamelPotential_zero] using
          congrFun ((ha_iter_eq n 0 ⟨le_rfl, hδ_nonneg⟩ 0).1) x),
      h0_pt (huN 0) (fun x ↦ (ha0_seq x).2) (fun n x ↦ by
        simpa [TauCeti.heatCauchyPotential_zero, TauCeti.heatDuhamelPotential_zero] using
          congrFun ((ha_iter_eq n 0 ⟨le_rfl, hδ_nonneg⟩ 0).2) x)⟩
  have hstrip_aPos : IsStripSmooth δ aPos := (isStripSmooth_iff δ aPos).mpr
    ⟨fun t ht ↦ (ha_cd_slice t ht).1,
      fun k ↦ (hu_cont k).1.congr fun q hq ↦ congrFun (hiter_eq k q.1 hq.1).1 q.2,
      fun k ↦ ⟨Mk k, fun t ht x ↦ by
        rw [congrFun (hiter_eq k t ht).1 x]; exact (hu_bdd k t ht x).1⟩⟩
  have hstrip_aNeg : IsStripSmooth δ aNeg := (isStripSmooth_iff δ aNeg).mpr
    ⟨fun t ht ↦ (ha_cd_slice t ht).2,
      fun k ↦ (hu_cont k).2.congr fun q hq ↦ congrFun (hiter_eq k q.1 hq.1).2 q.2,
      fun k ↦ ⟨Mk k, fun t ht x ↦ by
        rw [congrFun (hiter_eq k t ht).2 x]; exact (hu_bdd k t ht x).2⟩⟩
  have ha_L1 : ∀ t ∈ Icc 0 δ, Integrable (aPos t) ∧ (∫ x, |aPos t x|) ≤ R ∧
      Integrable (aNeg t) ∧ (∫ x, |aNeg t x|) ≤ R ∧
      Integrable (spaceDeriv aPos t) ∧ (∫ x, |spaceDeriv aPos t x|) ≤ R ∧
      Integrable (spaceDeriv aNeg t) ∧ (∫ x, |spaceDeriv aNeg t x|) ≤ R := fun t ht ↦ by
    have hball_n := fun n ↦ (inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 t ht
    have hlim_k : ∀ {k : ℕ} {g : ℝ → ℝ} {aₙ : ℕ → ℝ → ℝ → ℝ} {uₖ : ℝ × ℝ → ℝ},
        Continuous g → (∀ n, Integrable (iteratedDeriv k (aₙ n t))) →
        (∀ n, (∫ x, |iteratedDeriv k (aₙ n t) x|) ≤ R) →
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ iteratedDeriv k (aₙ n p.1) p.2)
          uₖ atTop (Icc 0 δ ×ˢ univ) →
        g = (fun x ↦ uₖ (t, x)) → Integrable g ∧ (∫ x, |g x|) ≤ R :=
      fun hg h_int h_le hu heq ↦
        integrable_and_integral_abs_le_of_tendsto hR_pos.le hg.aestronglyMeasurable
          h_int h_le fun x ↦ by rw [heq]; exact hu.tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩
    obtain ⟨ip, lp⟩ := hlim_k (ha_cd_slice t ht).1.continuous
      (fun n ↦ by simpa [iteratedDeriv_zero] using (hball_n n).2.1.1)
      (fun n ↦ by simpa [iteratedDeriv_zero] using (hball_n n).2.1.2)
      (huP 0) (by simpa [iteratedDeriv_zero] using (hiter_eq 0 t ht).1)
    obtain ⟨in_, ln⟩ := hlim_k (ha_cd_slice t ht).2.continuous
      (fun n ↦ by simpa [iteratedDeriv_zero] using (hball_n n).2.2.1.1)
      (fun n ↦ by simpa [iteratedDeriv_zero] using (hball_n n).2.2.1.2)
      (huN 0) (by simpa [iteratedDeriv_zero] using (hiter_eq 0 t ht).2)
    obtain ⟨idp, ldp⟩ := hlim_k
      (((ha_cd_slice t ht).1.of_le (m := 1) (by simp)).continuous_deriv le_rfl)
      (fun n ↦ by simpa [iteratedDeriv_one] using (hball_n n).2.2.2.2.1.1)
      (fun n ↦ by simpa [iteratedDeriv_one] using (hball_n n).2.2.2.2.1.2)
      (huP 1) (by rw [← iteratedDeriv_one]; exact (hiter_eq 1 t ht).1)
    obtain ⟨idn, ldn⟩ := hlim_k
      (((ha_cd_slice t ht).2.of_le (m := 1) (by simp)).continuous_deriv le_rfl)
      (fun n ↦ by simpa [iteratedDeriv_one] using (hball_n n).2.2.2.2.2.1)
      (fun n ↦ by simpa [iteratedDeriv_one] using (hball_n n).2.2.2.2.2.2)
      (huN 1) (by rw [← iteratedDeriv_one]; exact (hiter_eq 1 t ht).2)
    rw [show spaceDeriv aPos t = deriv (aPos t) from funext fun x ↦ spaceDeriv_def aPos t x,
      show spaceDeriv aNeg t = deriv (aNeg t) from funext fun x ↦ spaceDeriv_def aNeg t x]
    exact ⟨ip, lp, in_, ln, idp, ldp, idn, ldn⟩
  have ha_L1_tail : ∀ n, ∀ t ∈ Icc 0 δ,
      (∫ x, |aPos t x - aP n t x|) ≤ 2 * (1 / 2 : ℝ) ^ n * (2 * R) ∧
      (∫ x, |aNeg t x - aN n t x|) ≤ 2 * (1 / 2 : ℝ) ^ n * (2 * R) := fun n t ht ↦ by
    have hball_n := fun m ↦ (inStripBall_iff δ R (aP m) (aN m)).mp (hStepA_ball m).2.2 t ht
    refine ⟨integral_abs_sub_le_of_geom_L1 (by positivity)
        (ha_cd_slice t ht).1.continuous.aestronglyMeasurable
        (fun m ↦ (hball_n m).2.1.1) (fun m ↦ (ha_L1_contr m t ht).1)
        (fun x ↦ by simpa [iteratedDeriv_zero] using
          (huP 0).tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩) n,
      integral_abs_sub_le_of_geom_L1 (by positivity)
        (ha_cd_slice t ht).2.continuous.aestronglyMeasurable
        (fun m ↦ (hball_n m).2.2.1.1) (fun m ↦ (ha_L1_contr m t ht).2)
        (fun x ↦ by simpa [iteratedDeriv_zero] using
          (huN 0).tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩) n⟩
  have hV_sm := isStripSmooth_velOf hδ_nonneg hstrip_aPos hstrip_aNeg
    (fun t ht ↦ ⟨(ha_L1 t ht).1, (ha_L1 t ht).2.1, (ha_L1 t ht).2.2.1, (ha_L1 t ht).2.2.2.1⟩)
  have hV_diff_lim : ∀ n, ∀ t ∈ Icc 0 δ, ∀ y,
      |V t y - velOf (aP n) (aN n) t y| ≤ 4 * (1 / 2 : ℝ) ^ n * (2 * R) := fun n t ht y ↦ by
    have h0 := ha_L1 t ht
    have hbn := (inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 t ht
    have hle := velOf_sub_velOf_le
      ⟨(ha_cd_slice t ht).1.continuous, (ha_cd_slice t ht).2.continuous⟩
      ⟨(((isStripSmooth_iff δ _).mp (hStepA_ball n).1).1 t ht).continuous,
        (((isStripSmooth_iff δ _).mp (hStepA_ball n).2.1).1 t ht).continuous⟩
      (h0.1.sub hbn.2.1.1) (h0.2.2.1.sub hbn.2.2.1.1) y
    linarith [(ha_L1_tail n t ht).1, (ha_L1_tail n t ht).2]
  have hstrip_fP := isStripSmooth_picardForcing hδ_nonneg β hstrip_aPos hstrip_aNeg hstrip_aPos
    (fun t ht ↦ ⟨(ha_L1 t ht).1, (ha_L1 t ht).2.1, (ha_L1 t ht).2.2.1, (ha_L1 t ht).2.2.2.1⟩)
  have hstrip_fN := isStripSmooth_picardForcing hδ_nonneg β hstrip_aPos hstrip_aNeg hstrip_aNeg
    (fun t ht ↦ ⟨(ha_L1 t ht).1, (ha_L1 t ht).2.1, (ha_L1 t ht).2.2.1, (ha_L1 t ht).2.2.2.1⟩)
  let fP := clampTime hδ_nonneg (picardForcing β aPos V)
  let fN := clampTime hδ_nonneg (picardForcing β aNeg V)
  have hfP_props := clampTime_isStripSmooth_props hδ_nonneg hstrip_fP
  have hfN_props := clampTime_isStripSmooth_props hδ_nonneg hstrip_fN
  have ha0_duhamel : ∀ t ∈ Icc 0 δ, ∀ x : ℝ,
      aPos t x = TauCeti.heatCauchyPotential aPos₀ t x + TauCeti.heatDuhamelPotential fP t x ∧
      aNeg t x = TauCeti.heatCauchyPotential aNeg₀ t x + TauCeti.heatDuhamelPotential fN t x := by
    have hdiff_tail : ∀ k : ℕ, ∀ n, ∀ t ∈ Icc 0 δ, ∀ y,
        |iteratedDeriv k (aPos t) y - iteratedDeriv k (aP n t) y| ≤ ∑' j, Dk k (n + j) ∧
        |iteratedDeriv k (aNeg t) y - iteratedDeriv k (aN n t) y| ≤ ∑' j, Dk k (n + j) := by
      intro k n t ht y
      obtain ⟨gP, hgP, hbP⟩ := exists_tendstoUniformlyOn_of_summable_diff
        (f := fun m (p : ℝ × ℝ) ↦ iteratedDeriv k (aP m p.1) p.2)
        (s := (Icc 0 δ ×ˢ univ : Set (ℝ × ℝ))) (hDkS k) (fun m p hp ↦ (hDk_diff k m p.1 hp.1 p.2).1)
      obtain ⟨gN, hgN, hbN⟩ := exists_tendstoUniformlyOn_of_summable_diff
        (f := fun m (p : ℝ × ℝ) ↦ iteratedDeriv k (aN m p.1) p.2)
        (s := (Icc 0 δ ×ˢ univ : Set (ℝ × ℝ))) (hDkS k) (fun m p hp ↦ (hDk_diff k m p.1 hp.1 p.2).2)
      rw [congrFun (hiter_eq k t ht).1 y, congrFun (hiter_eq k t ht).2 y,
        tendsto_nhds_unique ((huP k).tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩)
          (hgP.tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩),
        tendsto_nhds_unique ((huN k).tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩)
          (hgN.tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩)]
      exact ⟨hbP n (t, y) ⟨ht, mem_univ y⟩, hbN n (t, y) ⟨ht, mem_univ y⟩⟩
    have hf_diff_lim : ∀ {a_u : ℝ → ℝ → ℝ} {aₙ : ℕ → ℝ → ℝ → ℝ},
        (∀ t ∈ Icc 0 δ, ∀ y, |a_u t y| ≤ R) → (∀ n, ∀ t ∈ Icc 0 δ, ∀ y, |aₙ n t y| ≤ R) →
        (∀ t ∈ Icc 0 δ, ∀ y, |deriv (a_u t) y| ≤ R) →
        (∀ n, ∀ t ∈ Icc 0 δ, ∀ y, |a_u t y - aₙ n t y| ≤ ∑' j, Dk 0 (n + j)) →
        (∀ n, ∀ t ∈ Icc 0 δ, ∀ y, |deriv (a_u t) y - deriv (aₙ n t) y| ≤ ∑' j, Dk 1 (n + j)) →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ n s y, |clampTime hδ_nonneg (picardForcing β a_u V) s y -
            clampTime hδ_nonneg (picardForcing β (aₙ n) (velOf (aP n) (aN n))) s y| ≤ ε n := by
      intro a_u aₙ ha_inf han_inf hd_inf hdiff0 hdiff1
      let ε : ℕ → ℝ := fun n ↦ 2 * R * (∑' j, Dk 0 (n + j)) +
        4 * R * (1 / 2 : ℝ) ^ n * (2 * R) + 2 * R * (∑' j, Dk 1 (n + j))
      refine ⟨ε, ?_, fun n s y ↦ ?_⟩
      · have htail : ∀ k : ℕ, Tendsto (fun n ↦ ∑' j, Dk k (n + j)) atTop (𝓝 0) := fun k ↦ by
          have hsub : ∀ n, ∑' j, Dk k (n + j) = (∑' j, Dk k j) - ∑ j ∈ Finset.range n, Dk k j :=
            fun n ↦ by
              have hs := (hDkS k).sum_add_tsum_nat_add n
              have hc : (∑' j, Dk k (j + n)) = ∑' j, Dk k (n + j) := by
                congr 1; funext j; rw [Nat.add_comm]
              linarith
          simp_rw [hsub]; simpa [sub_self] using
            (tendsto_const_nhds (x := ∑' j, Dk k j)).sub (hDkS k).hasSum.tendsto_sum_nat
        have hgeom := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * R)).mul_const (2 * R)
        simpa [ε] using (((htail 0).const_mul (2 * R)).add hgeom).add ((htail 1).const_mul (2 * R))
      · set τ : ℝ := (Set.projIcc 0 δ hδ_nonneg s : ℝ)
        have hτ : τ ∈ Icc 0 δ := (Set.projIcc 0 δ hδ_nonneg s).2
        rw [clampTime_apply, clampTime_apply, picardForcing_apply, picardForcing_apply,
          show (a_u τ y ^ 2 - β * V τ y * deriv (a_u τ) y) -
              (aₙ n τ y ^ 2 - β * velOf (aP n) (aN n) τ y * deriv (aₙ n τ) y) =
              (a_u τ y + aₙ n τ y) * (a_u τ y - aₙ n τ y) -
                β * (V τ y - velOf (aP n) (aN n) τ y) * deriv (a_u τ) y -
                β * velOf (aP n) (aN n) τ y * (deriv (a_u τ) y - deriv (aₙ n τ) y) by ring]
        have h1 : |(a_u τ y + aₙ n τ y) * (a_u τ y - aₙ n τ y)| ≤ 2 * R * ∑' j, Dk 0 (n + j) := by
          rw [abs_mul]; refine mul_le_mul ?_ (hdiff0 n τ hτ y) (abs_nonneg _) (by positivity)
          linarith [abs_add_le (a_u τ y) (aₙ n τ y), ha_inf τ hτ y, han_inf n τ hτ y]
        have h2 : |β * (V τ y - velOf (aP n) (aN n) τ y) * deriv (a_u τ) y| ≤
            4 * R * (1 / 2 : ℝ) ^ n * (2 * R) := by
          rw [abs_mul, abs_mul]
          have hβV : |β| * |V τ y - velOf (aP n) (aN n) τ y| ≤ 4 * (1 / 2 : ℝ) ^ n * (2 * R) :=
            (mul_le_mul hβ (hV_diff_lim n τ hτ y) (abs_nonneg _) zero_le_one).trans (one_mul _).le
          exact (mul_le_mul hβV (hd_inf τ hτ y) (abs_nonneg _) (by positivity)).trans
            (by ring_nf; rfl)
        have h3 : |β * velOf (aP n) (aN n) τ y * (deriv (a_u τ) y - deriv (aₙ n τ) y)| ≤
            2 * R * ∑' j, Dk 1 (n + j) := by
          rw [abs_mul, abs_mul]
          have hbn := (inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 τ hτ
          have hVn : |velOf (aP n) (aN n) τ y| ≤ 2 * R := by
            have hle := velOf_sub_velOf_le (a₀ := 0) (b₀ := 0)
              ⟨(((isStripSmooth_iff δ _).mp (hStepA_ball n).1).1 τ hτ).continuous,
                (((isStripSmooth_iff δ _).mp (hStepA_ball n).2.1).1 τ hτ).continuous⟩
              ⟨continuous_zero, continuous_zero⟩
              (by simpa using hbn.2.1.1) (by simpa using hbn.2.2.1.1) y
            have hv0 : velOf (0 : ℝ → ℝ → ℝ) 0 τ y = 0 := by simp [velOf_apply]
            simp only [hv0, sub_zero, Pi.zero_apply] at hle; linarith [hbn.2.1.2, hbn.2.2.1.2]
          exact mul_le_mul ((mul_le_mul hβ hVn (abs_nonneg _) zero_le_one).trans (one_mul _).le)
            (hdiff1 n τ hτ y) (abs_nonneg _) (by positivity)
        have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
        linarith
    have hf_sm_n : ∀ {aₙ : ℕ → ℝ → ℝ → ℝ}, (∀ n, IsStripSmooth δ (aₙ n)) →
        ∀ n, IsStripSmooth δ (picardForcing β (aₙ n) (velOf (aP n) (aN n))) := fun haₙ n ↦
      isStripSmooth_picardForcing hδ_nonneg β (hStepA_ball n).1 (hStepA_ball n).2.1 (haₙ n)
        fun t ht ↦ let hb := (inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 t ht
        ⟨hb.2.1.1, hb.2.1.2, hb.2.2.1.1, hb.2.2.1.2⟩
    have ha_inf : ∀ t ∈ Icc 0 δ, ∀ y, |aPos t y| ≤ R ∧ |aNeg t y| ≤ R := fun t ht y ↦
      ⟨le_of_tendsto (by simpa [iteratedDeriv_zero] using
        ((huP 0).tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩).abs) (Eventually.of_forall fun n ↦
          (((inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 t ht).1 y).1),
       le_of_tendsto (by simpa [iteratedDeriv_zero] using
        ((huN 0).tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩).abs) (Eventually.of_forall fun n ↦
          (((inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 t ht).1 y).2)⟩
    have hd_inf : ∀ t ∈ Icc 0 δ, ∀ y, |deriv (aPos t) y| ≤ R ∧ |deriv (aNeg t) y| ≤ R :=
      fun t ht y ↦
        ⟨le_of_tendsto (by simpa [← congrFun (hiter_eq 1 t ht).1 y, iteratedDeriv_one] using
            ((huP 1).tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩).abs)
          (Eventually.of_forall fun n ↦
            (((inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 t ht).2.2.2.1 y).1),
         le_of_tendsto (by simpa [← congrFun (hiter_eq 1 t ht).2 y, iteratedDeriv_one] using
            ((huN 1).tendsto_at (x := (t, y)) ⟨ht, mem_univ y⟩).abs)
          (Eventually.of_forall fun n ↦
            (((inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 t ht).2.2.2.1 y).2)⟩
    refine fun t ht x ↦ ⟨duhamel_limit_of_isStripSmooth hδ_nonneg
        (fun s hs y ↦ by simpa [iteratedDeriv_zero] using
          (huP 0).tendsto_at (x := (s, y)) ⟨hs, mem_univ y⟩)
        (fun n s hs y ↦ by simpa [iteratedDeriv_zero] using congrFun ((ha_iter_eq n s hs 0).1) y)
        hstrip_fP (hf_sm_n fun n ↦ (hStepA_ball n).1)
        (hf_diff_lim (fun s hs y ↦ (ha_inf s hs y).1) (fun n s hs y ↦
            (((inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 s hs).1 y).1)
          (fun s hs y ↦ (hd_inf s hs y).1)
          (fun n s hs y ↦ by simpa [iteratedDeriv_zero] using (hdiff_tail 0 n s hs y).1)
          (fun n s hs y ↦ by simpa [iteratedDeriv_one] using (hdiff_tail 1 n s hs y).1)) ht x,
      duhamel_limit_of_isStripSmooth hδ_nonneg
        (fun s hs y ↦ by simpa [iteratedDeriv_zero] using
          (huN 0).tendsto_at (x := (s, y)) ⟨hs, mem_univ y⟩)
        (fun n s hs y ↦ by simpa [iteratedDeriv_zero] using congrFun ((ha_iter_eq n s hs 0).2) y)
        hstrip_fN (hf_sm_n fun n ↦ (hStepA_ball n).2.1)
        (hf_diff_lim (fun s hs y ↦ (ha_inf s hs y).2) (fun n s hs y ↦
            (((inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2 s hs).1 y).2)
          (fun s hs y ↦ (hd_inf s hs y).2)
          (fun n s hs y ↦ by simpa [iteratedDeriv_zero] using (hdiff_tail 0 n s hs y).2)
          (fun n s hs y ↦ by simpa [iteratedDeriv_one] using (hdiff_tail 1 n s hs y).2)) ht x⟩
  have ha_duhamel_k : ∀ t ∈ Icc 0 δ, ∀ k : ℕ,
      iteratedDeriv k (aPos t) = (fun x ↦
        TauCeti.heatCauchyPotential (iteratedDeriv k aPos₀) t x +
          TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (fP s)) t x) ∧
      iteratedDeriv k (aNeg t) = (fun x ↦
        TauCeti.heatCauchyPotential (iteratedDeriv k aNeg₀) t x +
          TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (fN s)) t x) := fun t ht k ↦ by
    have hP := (isStripSmooth_heatCauchy_add_duhamel hδ_nonneg hp0_cd h0p_bdd hstrip_fP).2 t ht k
    have hN := (isStripSmooth_heatCauchy_add_duhamel hδ_nonneg hn0_cd h0n_bdd hstrip_fN).2 t ht k
    rw [show aPos t = _ from funext fun y ↦ (ha0_duhamel t ht y).1,
      show aNeg t = _ from funext fun y ↦ (ha0_duhamel t ht y).2]
    exact ⟨hP, hN⟩
  have hPDE_t : ∀ t ∈ Ioo 0 δ, ∀ x,
      HasDerivAt (fun s ↦ aPos s x) (spaceDeriv2 aPos t x + picardForcing β aPos V t x) t ∧
      HasDerivAt (fun s ↦ aNeg s x) (spaceDeriv2 aNeg t x + picardForcing β aNeg V t x) t :=
    fun t ht x ↦ by
      have h1 := hasDerivAt_of_duhamel_strip hp0_cd h0p_bdd hfP_props.1 hfP_props.2.1
        hfP_props.2.2 (fun s hs y ↦ (ha0_duhamel s hs y).1) ht x
      have h2 := hasDerivAt_of_duhamel_strip hn0_cd h0n_bdd hfN_props.1 hfN_props.2.1
        hfN_props.2.2 (fun s hs y ↦ (ha0_duhamel s hs y).2) ht x
      rw [clampTime_eq_of_mem hδ_nonneg _ (Ioo_subset_Icc_self ht) x] at h1 h2
      exact ⟨h1, h2⟩
  have hPDE : ∀ t ∈ Ioo 0 δ, ∀ x,
      (timeDeriv aPos t x + β * V t x * spaceDeriv aPos t x = aPos t x ^ 2 + spaceDeriv2 aPos t x) ∧
      (timeDeriv aNeg t x + β * V t x * spaceDeriv aNeg t x = aNeg t x ^ 2 + spaceDeriv2 aNeg t x) ∧
      spaceDeriv V t x = aPos t x + aNeg t x := fun t ht x ↦ by
    have ht_mem := Ioo_subset_Icc_self ht
    have htp := (hPDE_t t ht x).1.deriv; have htn := (hPDE_t t ht x).2.deriv
    rw [← timeDeriv_def, picardForcing_apply] at htp htn
    have hV_deriv := (hasDerivAt_velOf (ha_cd_slice t ht_mem).1.continuous
      (ha_cd_slice t ht_mem).2.continuous x).deriv
    rw [← spaceDeriv_def] at hV_deriv
    exact ⟨by rw [htp, spaceDeriv_def]; ring, by rw [htn, spaceDeriv_def]; ring, hV_deriv⟩
  have hMt : ∃ Mt : ℝ, ∀ t ∈ Ioo 0 δ, ∀ x,
      |timeDeriv aPos t x| ≤ Mt ∧ |timeDeriv aNeg t x| ≤ Mt := by
    obtain ⟨MfP, hMfP⟩ := hfP_props.2.2 0; obtain ⟨MfN, hMfN⟩ := hfN_props.2.2 0
    refine ⟨Mk 2 + max MfP MfN, fun t ht x ↦ ?_⟩
    have ht_mem := Ioo_subset_Icc_self ht
    have htp := (hPDE_t t ht x).1.deriv; have htn := (hPDE_t t ht x).2.deriv
    rw [← timeDeriv_def] at htp htn
    have hspP : |spaceDeriv2 aPos t x| ≤ Mk 2 := by
      rw [spaceDeriv2_def, ← iteratedDeriv_one, ← iteratedDeriv_succ',
        congrFun (hiter_eq 2 t ht_mem).1 x]; exact (hu_bdd 2 t ht_mem x).1
    have hspN : |spaceDeriv2 aNeg t x| ≤ Mk 2 := by
      rw [spaceDeriv2_def, ← iteratedDeriv_one, ← iteratedDeriv_succ',
        congrFun (hiter_eq 2 t ht_mem).2 x]; exact (hu_bdd 2 t ht_mem x).2
    have hfp : |picardForcing β aPos V t x| ≤ MfP := by
      rw [← clampTime_eq_of_mem hδ_nonneg (picardForcing β aPos V) ht_mem x]
      simpa [iteratedDeriv_zero] using hMfP t x
    have hfn : |picardForcing β aNeg V t x| ≤ MfN := by
      rw [← clampTime_eq_of_mem hδ_nonneg (picardForcing β aNeg V) ht_mem x]
      simpa [iteratedDeriv_zero] using hMfN t x
    refine ⟨?_, ?_⟩
    · rw [htp]; exact (abs_add_le _ _).trans (add_le_add hspP (hfp.trans (le_max_left _ _)))
    · rw [htn]; exact (abs_add_le _ _).trans (add_le_add hspN (hfn.trans (le_max_right _ _)))
  have hstripP := (isStripSmooth_iff δ aPos).mp hstrip_aPos
  have hstripN := (isStripSmooth_iff δ aNeg).mp hstrip_aNeg
  have ha_joint_cd : ∀ N : ℕ, ∀ k : ℕ,
      ContDiffOn ℝ N (fun p : ℝ × ℝ ↦ iteratedDeriv k (aPos p.1) p.2) (Ioo 0 δ ×ˢ univ) ∧
      ContDiffOn ℝ N (fun p : ℝ × ℝ ↦ iteratedDeriv k (aNeg p.1) p.2) (Ioo 0 δ ×ˢ univ) := by
    intro N; induction N with
    | zero =>
      intro k; rw [Nat.cast_zero]
      exact ⟨contDiffOn_zero.mpr ((hstripP.2.1 k).mono (prod_mono Ioo_subset_Icc_self Subset.rfl)),
        contDiffOn_zero.mpr ((hstripN.2.1 k).mono (prod_mono Ioo_subset_Icc_self Subset.rfl))⟩
    | succ N ih =>
      have hV0_cd : ContDiffOn ℝ N (fun p : ℝ × ℝ ↦ V p.1 p.2) (Ioo 0 δ ×ˢ univ) :=
        (contDiffOn_intervalIntegral_zero (g := fun t x ↦ aPos t x + aNeg t x) isOpen_Ioo
          (by simpa [Function.uncurry_def, iteratedDeriv_zero] using ((ih 0).1.add (ih 0).2))).congr
          fun p _ ↦ by simp [V, velOf_apply]
      have hf_cd : ∀ a_u : ℝ → ℝ → ℝ,
          (∀ j, ContDiffOn ℝ N (fun p : ℝ × ℝ ↦ iteratedDeriv j (a_u p.1) p.2) (Ioo 0 δ ×ˢ univ)) →
          (∀ t ∈ Icc 0 δ, ContDiff ℝ (⊤ : ℕ∞) (a_u t)) → ∀ j : ℕ, ContDiffOn ℝ N (fun p : ℝ × ℝ ↦
            iteratedDeriv j (clampTime hδ_nonneg (picardForcing β a_u V) p.1) p.2)
            (Ioo 0 δ ×ˢ univ) := fun a_u ha_N ha_sm j ↦ by
        have hbase : ContDiffOn ℝ N (fun p : ℝ × ℝ ↦
            -(β * V p.1 p.2 * iteratedDeriv (j + 1) (a_u p.1) p.2) +
              lowerForcing β j aPos aNeg a_u p.1 p.2) (Ioo 0 δ ×ˢ univ) := by
          simp only [lowerForcing_def]
          exact (((contDiffOn_const.mul hV0_cd).mul (ha_N (j + 1))).neg).add
            ((ContDiffOn.sum fun i _ ↦ (contDiffOn_const.mul (ha_N i)).mul (ha_N (j - i))).sub
              (contDiffOn_const.mul (ContDiffOn.sum fun m _ ↦
                (contDiffOn_const.mul ((ih m).1.add (ih m).2)).mul (ha_N (j - m)))))
        refine hbase.congr fun p hp ↦ ?_
        have hp_mem := Ioo_subset_Icc_self hp.1
        rw [show clampTime hδ_nonneg (picardForcing β a_u V) p.1 = picardForcing β a_u V p.1 from
          funext fun y ↦ clampTime_eq_of_mem hδ_nonneg _ hp_mem y]
        exact iteratedDeriv_picardForcing_eq (hstripP.1 p.1 hp_mem)
          (hstripN.1 p.1 hp_mem) (ha_sm p.1 hp_mem) j p.2
      intro k
      exact ⟨contDiffOn_duhamel_succ_step N hstrip_aPos hp0_cd h0p_bdd hfP_props.1 hfP_props.2.1
          hfP_props.2.2 (fun t ht m ↦ (ha_duhamel_k t ht m).1) (fun j ↦ (ih j).1)
          (hf_cd aPos (fun j ↦ (ih j).1) hstripP.1) k,
        contDiffOn_duhamel_succ_step N hstrip_aNeg hn0_cd h0n_bdd hfN_props.1 hfN_props.2.1
          hfN_props.2.2 (fun t ht m ↦ (ha_duhamel_k t ht m).2) (fun j ↦ (ih j).2)
          (hf_cd aNeg (fun j ↦ (ih j).2) hstripN.1) k⟩
  have hcd_aPos : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (Ioo 0 δ ×ˢ univ) := by
    rw [contDiffOn_infty]; intro N
    simpa [Function.uncurry_def, iteratedDeriv_zero] using (ha_joint_cd N 0).1
  have hcd_aNeg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (Ioo 0 δ ×ˢ univ) := by
    rw [contDiffOn_infty]; intro N
    simpa [Function.uncurry_def, iteratedDeriv_zero] using (ha_joint_cd N 0).2
  have hcd_V : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (Ioo 0 δ ×ˢ univ) :=
    (contDiffOn_intervalIntegral_zero (g := fun t x ↦ aPos t x + aNeg t x) isOpen_Ioo
      (by simpa [Function.uncurry_def] using hcd_aPos.add hcd_aNeg)).congr
      fun p _ ↦ by rw [Function.uncurry_apply_pair]; exact velOf_apply aPos aNeg p.1 p.2
  refine ⟨aPos, aNeg, V, hPDE, fun t _ ↦ by simp [V], ha0_eq.1, ha0_eq.2,
    by simpa [Function.uncurry_def, iteratedDeriv_zero] using hstripP.2.1 0,
    by simpa [Function.uncurry_def, iteratedDeriv_zero] using hstripN.2.1 0,
    (((isStripSmooth_iff δ V).mp hV_sm).2.1 0).congr (fun q _ ↦ by
      simp [Function.uncurry_def, iteratedDeriv_zero]),
    (hstripP.2.1 1).congr (fun q _ ↦ by
      simp [Function.uncurry_def, iteratedDeriv_one, spaceDeriv_def]),
    (hstripN.2.1 1).congr (fun q _ ↦ by
      simp [Function.uncurry_def, iteratedDeriv_one, spaceDeriv_def]),
    hcd_aPos, hcd_aNeg, hcd_V,
    fun t ht ↦ ⟨(ha_L1 t ht).1, (ha_L1 t ht).2.2.1, (ha_L1 t ht).2.2.2.2.1,
      (ha_L1 t ht).2.2.2.2.2.2.1⟩,
    ⟨R, fun t ht ↦ ⟨(ha_L1 t ht).2.1, (ha_L1 t ht).2.2.2.1, (ha_L1 t ht).2.2.2.2.2.1,
      (ha_L1 t ht).2.2.2.2.2.2.2⟩⟩,
    fun k ↦ ⟨Mk k, fun t ht x ↦ by
      rw [congrFun (hiter_eq k t ht).1 x, congrFun (hiter_eq k t ht).2 x]; exact hu_bdd k t ht x⟩,
    hMt, fun t _ x ↦ velOf_apply aPos aNeg t x⟩

private lemma unscaleSpace_props {δ s : ℝ} (hs : 0 < s) {b : ℝ → ℝ → ℝ}
    (hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 δ ×ˢ univ))
    (hbd_cont : ContinuousOn (Function.uncurry (spaceDeriv b)) (Icc 0 δ ×ˢ univ))
    (hb_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry b) (Ioo 0 δ ×ˢ univ))
    (hb_int : ∀ t ∈ Icc 0 δ, Integrable (b t) ∧ Integrable (spaceDeriv b t))
    {M₁ : ℝ} (hb_L1 : ∀ t ∈ Icc 0 δ, (∫ x, |b t x|) ≤ M₁ ∧ (∫ x, |spaceDeriv b t x|) ≤ M₁)
    (hb_Ck : ∀ k : ℕ, ∃ Mk : ℝ, ∀ t ∈ Icc 0 δ, ∀ x : ℝ, |iteratedDeriv k (b t) x| ≤ Mk) :
    let a : ℝ → ℝ → ℝ := fun t x ↦ b t (s⁻¹ * x)
    ContinuousOn (Function.uncurry a) (Icc 0 δ ×ˢ univ) ∧
      ContinuousOn (Function.uncurry (spaceDeriv a)) (Icc 0 δ ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry a) (Ioo 0 δ ×ˢ univ) ∧
      (∀ t ∈ Icc 0 δ, Integrable (a t) ∧ Integrable (spaceDeriv a t)) ∧
      (∀ t ∈ Icc 0 δ, (∫ x, |a t x|) ≤ s * M₁ ∧ (∫ x, |spaceDeriv a t x|) ≤ M₁) ∧
      (∀ k : ℕ, ∃ Mk : ℝ, ∀ t ∈ Icc 0 δ, ∀ x : ℝ, |iteratedDeriv k (a t) x| ≤ Mk) := by
  intro a
  have hs_ne : s ≠ 0 := hs.ne'
  have hmap_c : Continuous (fun p : ℝ × ℝ ↦ (p.1, s⁻¹ * p.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hmap_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (p.1, s⁻¹ * p.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hsp : ∀ t x, spaceDeriv a t x = s⁻¹ * spaceDeriv b t (s⁻¹ * x) := fun t x ↦ by
    rw [spaceDeriv_def, spaceDeriv_def]
    simpa [a, smul_eq_mul] using deriv_comp_mul_left s⁻¹ (b t) x
  refine ⟨hb_cont.comp hmap_c.continuousOn (fun p hp ↦ ⟨hp.1, mem_univ _⟩),
    (continuousOn_const.mul (hbd_cont.comp (s := Icc 0 δ ×ˢ univ) hmap_c.continuousOn
      (fun p hp ↦ ⟨hp.1, mem_univ _⟩))).congr (fun p _ ↦ hsp p.1 p.2),
    hb_cd.comp hmap_cd.contDiffOn (fun p hp ↦ ⟨hp.1, mem_univ _⟩),
    fun t ht ↦ ⟨(hb_int t ht).1.comp_mul_left' (inv_ne_zero hs_ne), by
      rw [funext (hsp t)]
      exact ((hb_int t ht).2.comp_mul_left' (inv_ne_zero hs_ne)).const_mul s⁻¹⟩,
    fun t ht ↦ ⟨?_, ?_⟩, fun k ↦ ?_⟩
  · dsimp only [a]
    rw [Measure.integral_comp_mul_left (fun z ↦ |b t z|) s⁻¹, smul_eq_mul, inv_inv, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hb_L1 t ht).1 hs.le
  · simp_rw [hsp t, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun z ↦ |spaceDeriv b t z|) s⁻¹,
      smul_eq_mul, inv_inv, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
    exact (hb_L1 t ht).2
  · obtain ⟨Mk, hMk⟩ := hb_Ck k
    refine ⟨|s⁻¹| ^ k * max Mk 0, fun t ht x ↦ ?_⟩
    have h1 : iteratedDeriv k (a t) x = s⁻¹ ^ k * iteratedDeriv k (b t) (s⁻¹ * x) := by
      simpa [a, smul_eq_mul] using congrFun (TauCeti.iteratedDeriv_comp_mul_left k s⁻¹ (b t)) x
    rw [h1, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ((hMk t ht (s⁻¹ * x)).trans (le_max_left _ _)) (by positivity)

end LocalExistenceHelpers

section LocalExistence

/-- **Local smooth existence for the viscous two-channel system `(eq:twochannel)`**:
for any viscosity `\nu > 0` and any initial `W^{1,1} \cap W^{1,\infty}` bound `B_0 > 0`, there
exists a lifespan `\delta = \delta(\nu, B_0) > 0` such that for any smooth initial profiles
`(a_{+,0}, a_{-,0})` bounded by `B_0` in `W^{1,1} \cap W^{1,\infty}` with bounded spatial
derivatives of all orders, there exists a classical smooth solution `(a_+, a_-, V)` on `[0, \delta]`
with `a_\pm(0, \cdot) = a_{\pm,0}`, joint `C^\infty` regularity on `(0, \delta) \times \mathbb{R}`,
continuous spatial derivatives on `[0, \delta] \times \mathbb{R}`, uniform
`W^{1,1} \cap W^{1,\infty}` and `C^k` bounds on `[0, \delta]`, and
`V(t, x) = \int_0^x (a_+(t, y) + a_-(t, y))\,dy`. -/
theorem exists_local_smooth_twoChannel_solution {ν B₀ : ℝ} (hν : 0 < ν) (hB₀ : 0 < B₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {aPos₀ aNeg₀ : ℝ → ℝ},
        IsSmoothTwoChannelData aPos₀ aNeg₀ →
        (∀ x, |aPos₀ x| ≤ B₀ ∧ |aNeg₀ x| ≤ B₀) →
        (∫ x, |aPos₀ x|) ≤ B₀ →
        (∫ x, |aNeg₀ x|) ≤ B₀ →
        (∀ x, |deriv aPos₀ x| ≤ B₀ ∧ |deriv aNeg₀ x| ≤ B₀) →
        (∫ x, |deriv aPos₀ x|) ≤ B₀ →
        (∫ x, |deriv aNeg₀ x|) ≤ B₀ →
        ∃ aPos aNeg V : ℝ → ℝ → ℝ,
          IsTwoChannelModel ν (Ioo 0 δ) aPos aNeg V ∧
          aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀ ∧
          ContinuousOn (Function.uncurry aPos) (Icc 0 δ ×ˢ univ) ∧
          ContinuousOn (Function.uncurry aNeg) (Icc 0 δ ×ˢ univ) ∧
          ContinuousOn (Function.uncurry V) (Icc 0 δ ×ˢ univ) ∧
          ContinuousOn (Function.uncurry (spaceDeriv aPos)) (Icc 0 δ ×ˢ univ) ∧
          ContinuousOn (Function.uncurry (spaceDeriv aNeg)) (Icc 0 δ ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (Ioo 0 δ ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (Ioo 0 δ ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (Ioo 0 δ ×ˢ univ) ∧
          (∀ t ∈ Icc 0 δ, Integrable (aPos t) ∧ Integrable (aNeg t) ∧
            Integrable (spaceDeriv aPos t) ∧ Integrable (spaceDeriv aNeg t)) ∧
          (∃ M₁ : ℝ, ∀ t ∈ Icc 0 δ,
            (∫ x, |aPos t x|) ≤ M₁ ∧ (∫ x, |aNeg t x|) ≤ M₁ ∧
            (∫ x, |spaceDeriv aPos t x|) ≤ M₁ ∧ (∫ x, |spaceDeriv aNeg t x|) ≤ M₁) ∧
          (∀ k : ℕ, ∃ Mk : ℝ, ∀ t ∈ Icc 0 δ, ∀ x : ℝ,
            |iteratedDeriv k (aPos t) x| ≤ Mk ∧ |iteratedDeriv k (aNeg t) x| ≤ Mk) ∧
          (∃ Mt : ℝ, ∀ t ∈ Ioo 0 δ, ∀ x : ℝ,
            |timeDeriv aPos t x| ≤ Mt ∧ |timeDeriv aNeg t x| ≤ Mt) ∧
          (∀ t ∈ Icc 0 δ, ∀ x : ℝ, V t x = ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y)) := by
  let s : ℝ := Real.sqrt ν
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hν
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let B₁ : ℝ := max B₀ (max (s⁻¹ * B₀) (s * B₀))
  obtain ⟨δ, hδ_pos, hUnit⟩ := exists_local_smooth_unit_solution
    (lt_of_lt_of_le hB₀ (le_max_left _ _)) (β := 1) (by norm_num)
  refine ⟨δ, hδ_pos, ?_⟩
  intro aPos₀ aNeg₀ hData ha0_inf hp0_L1 hn0_L1 hd0_inf hdp0_L1 hdn0_L1
  rcases (isSmoothTwoChannelData_iff _ _).mp hData with
    ⟨hp0_cd, hn0_cd, hp0_int, hn0_int, hdp0_int, hdn0_int, h0_bdd⟩
  have hP := scale_profile_W11_W1inf hs_pos hp0_cd hp0_int hdp0_int
    (fun k ↦ ⟨(h0_bdd k).choose, fun x ↦ ((h0_bdd k).choose_spec x).1⟩)
    (fun x ↦ (ha0_inf x).1) hp0_L1 (fun x ↦ (hd0_inf x).1) hdp0_L1
  have hN := scale_profile_W11_W1inf hs_pos hn0_cd hn0_int hdn0_int
    (fun k ↦ ⟨(h0_bdd k).choose, fun x ↦ ((h0_bdd k).choose_spec x).2⟩)
    (fun x ↦ (ha0_inf x).2) hn0_L1 (fun x ↦ (hd0_inf x).2) hdn0_L1
  have hbData : IsSmoothTwoChannelData (fun y ↦ aPos₀ (s * y)) (fun y ↦ aNeg₀ (s * y)) := by
    rw [isSmoothTwoChannelData_iff]
    exact ⟨hP.1, hN.1, hP.2.1, hN.2.1, hP.2.2.1, hN.2.2.1, fun k ↦
      ⟨max (hP.2.2.2.1 k).choose (hN.2.2.2.1 k).choose, fun y ↦
        ⟨((hP.2.2.2.1 k).choose_spec y).trans (le_max_left _ _),
          ((hN.2.2.2.1 k).choose_spec y).trans (le_max_right _ _)⟩⟩⟩
  obtain ⟨bPos, bNeg, W, hb_pde, hb_W0, hbP0, hbN0, hbP_cont, hbN_cont, hbW_cont,
    hbdP_cont, hbdN_cont, hbP_cd, hbN_cd, hbW_cd, hb_int, ⟨M₁, hb_L1⟩, hb_Ck, ⟨Mt, hb_Mt⟩, hb_V⟩ :=
    hUnit hbData (fun y ↦ ⟨hP.2.2.2.2.1 y, hN.2.2.2.2.1 y⟩) hP.2.2.2.2.2.1 hN.2.2.2.2.2.1
      (fun y ↦ ⟨hP.2.2.2.2.2.2.1 y, hN.2.2.2.2.2.2.1 y⟩) hP.2.2.2.2.2.2.2 hN.2.2.2.2.2.2.2
  have huP := unscaleSpace_props hs_pos hbP_cont hbdP_cont hbP_cd
    (fun t ht ↦ ⟨(hb_int t ht).1, (hb_int t ht).2.2.1⟩)
    (fun t ht ↦ ⟨(hb_L1 t ht).1, (hb_L1 t ht).2.2.1⟩)
    (fun k ↦ ⟨(hb_Ck k).choose, fun t ht x ↦ ((hb_Ck k).choose_spec t ht x).1⟩)
  have huN := unscaleSpace_props hs_pos hbN_cont hbdN_cont hbN_cd
    (fun t ht ↦ ⟨(hb_int t ht).2.1, (hb_int t ht).2.2.2⟩)
    (fun t ht ↦ ⟨(hb_L1 t ht).2.1, (hb_L1 t ht).2.2.2⟩)
    (fun k ↦ ⟨(hb_Ck k).choose, fun t ht x ↦ ((hb_Ck k).choose_spec t ht x).2⟩)
  let aPos : ℝ → ℝ → ℝ := fun t x ↦ bPos t (s⁻¹ * x)
  let aNeg : ℝ → ℝ → ℝ := fun t x ↦ bNeg t (s⁻¹ * x)
  let V : ℝ → ℝ → ℝ := fun t x ↦ s * W t (s⁻¹ * x)
  have hsol : IsTwoChannelModel ν (Ioo 0 δ) aPos aNeg V := by
    rw [isTwoChannelModel_rescale_iff hν,
      show rescaleSpace ν aPos = bPos from funext fun t ↦ funext fun y ↦ by
        simp [rescaleSpace_apply, aPos, s, inv_mul_cancel_left₀ hs_ne],
      show rescaleSpace ν aNeg = bNeg from funext fun t ↦ funext fun y ↦ by
        simp [rescaleSpace_apply, aNeg, s, inv_mul_cancel_left₀ hs_ne],
      show rescaleVel ν V = W from funext fun t ↦ funext fun y ↦ by
        simp [rescaleVel_apply, V, s, inv_mul_cancel_left₀ hs_ne],
      isTwoChannelModel_iff]
    exact ⟨fun t ht x ↦ by simpa only [one_mul] using hb_pde t ht x, hb_W0⟩
  have hmap_c : Continuous (fun p : ℝ × ℝ ↦ (p.1, s⁻¹ * p.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hmap_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (p.1, s⁻¹ * p.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  refine ⟨aPos, aNeg, V, hsol,
    funext fun x ↦ by simp [aPos, hbP0, mul_inv_cancel_left₀ hs_ne],
    funext fun x ↦ by simp [aNeg, hbN0, mul_inv_cancel_left₀ hs_ne],
    huP.1, huN.1,
    continuousOn_const.mul (hbW_cont.comp hmap_c.continuousOn (fun p hp ↦ ⟨hp.1, mem_univ _⟩)),
    huP.2.1, huN.2.1, huP.2.2.1, huN.2.2.1,
    contDiffOn_const.mul (hbW_cd.comp hmap_cd.contDiffOn (fun p hp ↦ ⟨hp.1, mem_univ _⟩)),
    fun t ht ↦ ⟨(huP.2.2.2.1 t ht).1, (huN.2.2.2.1 t ht).1,
      (huP.2.2.2.1 t ht).2, (huN.2.2.2.1 t ht).2⟩,
    ⟨max (s * M₁) M₁, fun t ht ↦ ⟨(huP.2.2.2.2.1 t ht).1.trans (le_max_left _ _),
      (huN.2.2.2.2.1 t ht).1.trans (le_max_left _ _),
      (huP.2.2.2.2.1 t ht).2.trans (le_max_right _ _),
      (huN.2.2.2.2.1 t ht).2.trans (le_max_right _ _)⟩⟩,
    fun k ↦ ⟨max (huP.2.2.2.2.2 k).choose (huN.2.2.2.2.2 k).choose, fun t ht x ↦
      ⟨((huP.2.2.2.2.2 k).choose_spec t ht x).trans (le_max_left _ _),
       ((huN.2.2.2.2.2 k).choose_spec t ht x).trans (le_max_right _ _)⟩⟩,
    ⟨Mt, fun t ht x ↦ by
      rw [timeDeriv_def, timeDeriv_def]; simpa only [timeDeriv_def] using hb_Mt t ht (s⁻¹ * x)⟩,
    fun t ht x ↦ ?_⟩
  dsimp only [V, aPos, aNeg]; rw [hb_V t ht (s⁻¹ * x)]
  have hsc := intervalIntegral.smul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := x) (fun y ↦ bPos t y + bNeg t y) s⁻¹
  rw [mul_zero, smul_eq_mul] at hsc
  rw [← hsc, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]

/-- **Local smooth existence for the scalar viscous Fujita equation `(eq:fujita)`**:
for any viscosity `\nu > 0` and any `W^{1,1} \cap W^{1,\infty}` initial bound `B_0 > 0`, there
exists `\delta > 0` such that for any smooth integrable initial profile `g_0` with bounded spatial
derivatives of all orders and `\|g_0\|_{W^{1,1} \cap W^{1,\infty}} \le B_0`, there exists a bounded
classical solution `g` of `g_t = \nu g_{xx} + g^2` on `(0, \delta) \times \mathbb{R}`, continuous
on `[0, \delta] \times \mathbb{R}`, with `g(0, \cdot) = g_0`. -/
theorem exists_local_smooth_fujita_solution {ν B₀ : ℝ} (hν : 0 < ν) (hB₀ : 0 < B₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {g₀ : ℝ → ℝ},
        ContDiff ℝ (⊤ : ℕ∞) g₀ →
        Integrable g₀ →
        Integrable (deriv g₀) →
        (∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv k g₀ x| ≤ C) →
        (∀ x, |g₀ x| ≤ B₀) →
        (∫ x, |g₀ x|) ≤ B₀ →
        (∀ x, |deriv g₀ x| ≤ B₀) →
        (∫ x, |deriv g₀ x|) ≤ B₀ →
        ∃ g : ℝ → ℝ → ℝ,
          IsFujitaSolution ν (Ioo 0 δ) g ∧
          g 0 = g₀ ∧
          ContinuousOn (Function.uncurry g) (Icc 0 δ ×ˢ univ) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Ioo 0 δ ×ˢ univ) ∧
          (∃ M : ℝ, ∀ t ∈ Icc 0 δ, ∀ x : ℝ, |g t x| ≤ M) ∧
          (∀ t ∈ Icc 0 δ, Integrable (g t)) := by
  let s : ℝ := Real.sqrt ν
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hν
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let B₁ : ℝ := max B₀ (max (s⁻¹ * B₀) (s * B₀))
  have hB₁ : 0 < B₁ := lt_of_lt_of_le hB₀ (le_max_left _ _)
  obtain ⟨δ, hδ_pos, hUnit⟩ := exists_local_smooth_unit_solution hB₁ (β := 0) (by norm_num)
  refine ⟨δ, hδ_pos, ?_⟩
  intro g₀ hg₀_cd hg₀_int hdg₀_int hg₀_Ck hg₀_inf hg₀_L1 hdg₀_inf hdg₀_L1
  have hP := scale_profile_W11_W1inf hs_pos hg₀_cd hg₀_int hdg₀_int hg₀_Ck
    hg₀_inf hg₀_L1 hdg₀_inf hdg₀_L1
  have hbData : IsSmoothTwoChannelData (fun y ↦ g₀ (s * y)) 0 := by
    rw [isSmoothTwoChannelData_iff]
    exact ⟨hP.1, contDiff_const, hP.2.1, integrable_zero _ _ _, hP.2.2.1, by simp, fun k ↦
      ⟨max ((hP.2.2.2.1 k).choose) 0, fun y ↦
        ⟨((hP.2.2.2.1 k).choose_spec y).trans (le_max_left _ _), by
          simp only [iteratedDeriv_const_zero, abs_zero]; positivity⟩⟩⟩
  obtain ⟨b, _, _, hb_pde, _, hb0, _, hb_cont, _, _, hbd_cont, _, hb_cd, _, _, hb_int,
    ⟨M₁, hb_L1⟩, hb_Ck, _, _⟩ :=
    hUnit hbData (fun y ↦ ⟨hP.2.2.2.2.1 y, by simp [hB₁.le]⟩) hP.2.2.2.2.2.1
      (by simp [hB₁.le]) (fun y ↦ ⟨hP.2.2.2.2.2.2.1 y, by simp [hB₁.le]⟩)
      hP.2.2.2.2.2.2.2 (by simp [hB₁.le])
  have hu := unscaleSpace_props hs_pos hb_cont hbd_cont hb_cd
    (fun t ht ↦ ⟨(hb_int t ht).1, (hb_int t ht).2.2.1⟩)
    (fun t ht ↦ ⟨(hb_L1 t ht).1, (hb_L1 t ht).2.2.1⟩)
    (fun k ↦ ⟨(hb_Ck k).choose, fun t ht x ↦ ((hb_Ck k).choose_spec t ht x).1⟩)
  let g : ℝ → ℝ → ℝ := fun t x ↦ b t (s⁻¹ * x)
  have hsol : IsFujitaSolution ν (Ioo 0 δ) g := by
    rw [isFujitaSolution_iff]; intro t ht x
    have h := (hb_pde t ht (s⁻¹ * x)).1
    simp only [zero_mul, add_zero] at h
    have hsp2 : spaceDeriv2 g t x = ν⁻¹ * spaceDeriv2 b t (s⁻¹ * x) := by
      have h2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 s⁻¹ (b t)) x
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        smul_eq_mul, inv_pow, Real.sq_sqrt hν.le] at h2
      rw [spaceDeriv2_def, spaceDeriv2_def]; exact h2
    rw [timeDeriv_def, hsp2]
    change deriv (fun r ↦ b r (s⁻¹ * x)) t = ν * (ν⁻¹ * spaceDeriv2 b t (s⁻¹ * x)) +
      b t (s⁻¹ * x) ^ 2
    rw [← timeDeriv_def, h, ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul, add_comm]
  obtain ⟨M0, hM0⟩ := hu.2.2.2.2.2 0
  refine ⟨g, hsol, funext fun x ↦ by simp [g, hb0, mul_inv_cancel_left₀ hs_ne],
    hu.1, hu.2.2.1, ⟨M0, fun t ht x ↦ by simpa [iteratedDeriv_zero] using hM0 t ht x⟩,
    fun t ht ↦ (hu.2.2.2.1 t ht).1⟩

end LocalExistence

end Papers.arxiv_2604_09949

end
end
