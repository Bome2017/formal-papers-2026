module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26765.CoarseMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Second-Moment Expansion

This module formalizes Appendix D (`appendix/D_local_second_moment.tex`) of `arXiv:2608.26765v1`
unconditionally under standard Lean axioms. Unrolling $h \le H$ local SCAFFOLD steps into the
exact linear control-plus-noise term $D_{c,h}$ and nonlinear gradient remainder $R_{c,h}$, it
derives the exact linear second-moment identity, bounds all remainder and Cauchy--Schwarz cross
terms at the bivariate scale $r_{\gamma,N} = \frac{\gamma^2}{N} + \gamma^3$, and establishes the
uniform local second-moment expansion $\bar U_h = \gamma^2 \sigma^2 (h + h^2 / H) +
O_H(r_{\gamma,N})$.

## Main declarations

* `localLinDiff`, `localGradRem`, `localIter_eq_add_localLinDiff_add_localGradRem`: unrolled
  local-step linear displacement $D_{c,h}$ and gradient remainder $R_{c,h}$ for $h \le H$.
* `avg_integral_fst_mul_localLinDiff_eq_zero`: exact vanishing of the client-averaged
  $x D_{c,h}$ cross term via zero-sum controls and independent mean-zero fresh noise.
* `avg_integral_sq_localLinDiff_eq`: exact client-averaged second moment
  $\frac{1}{N} \sum_{c=1}^N \mathbb{E}[D_{c,h}^2] = \gamma^2 (h^2 Q_{\gamma,N,H} + h \sigma^2)$.
* `avg_integral_sq_localGradRem_le`: uniform gradient-remainder second-moment bound
  $\frac{1}{N} \sum_{c=1}^N \mathbb{E}[R_{c,h}^2] \le C_H \gamma^2 s_{\gamma,N}$.
* `abs_avg_integral_fst_mul_localGradRem_le`,
  `abs_avg_integral_localLinDiff_mul_localGradRem_le`: $O_H(r_{\gamma,N})$ bounds on the
  remaining $x R_{c,h}$ and $D_{c,h} R_{c,h}$ cross terms.
* `localSecondMomentDiff_eq_square_expansion`, `localSecondMomentDiff_sub_QH_le`,
  `localSecondMomentDiff_expansion`: exact square decomposition,
  control-moment expansion, and final uniform local second-moment expansion.

## Source correspondence

* `appendix/D_local_second_moment.tex`: Lemma `\label{lem:G3}` and Equations
  `\label{eq:G3-QH}`--`\label{eq:R2-G3}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section Helpers

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_fin_ite_lt {H h : ℕ} (hh : h ≤ H) (φ : Fin H → ℝ) :
    (∑ j : Fin H, if j.1 < h then φ j else 0) =
      ∑ j : Fin h, φ ⟨j.1, j.2.trans_le hh⟩ := by
  classical
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (j : Fin h) _ ↦ (⟨j.1, j.2.trans_le hh⟩ : Fin H))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner : ∀ i : ι, (∑ j ∈ s, (a i - a j) ^ 2) =
      (s.card : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, (a j) ^ 2 := fun i ↦ by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp_rw [hinner] at hnonneg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, ← sq] at hnonneg
  linarith

private lemma two_mul_le_eps_mul_sq {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    2 * (a * b) ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have hid : (ε * a - b) ^ 2 / ε = ε * a ^ 2 + ε⁻¹ * b ^ 2 - 2 * (a * b) := by
    field_simp [hε.ne']; ring
  linarith

private lemma abs_mul_le_half_eps_sq {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |a * b| ≤ (1 / 2 : ℝ) * (ε * a ^ 2 + ε⁻¹ * b ^ 2) := by
  have h := two_mul_le_eps_mul_sq hε |a| |b|
  rw [← abs_mul, sq_abs, sq_abs] at h
  linarith

private lemma abs_avg_integral_mul_le_eps {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N : ℕ} (hN : 0 < N) {f g : Fin N → α → ℝ}
    (hf : ∀ c : Fin N, Integrable (fun x ↦ (f c x) ^ 2) μ)
    (hg : ∀ c : Fin N, Integrable (fun x ↦ (g c x) ^ 2) μ)
    (hfg : ∀ c : Fin N, Integrable (fun x ↦ f c x * g c x) μ)
    {ε : ℝ} (hε : 0 < ε) :
    |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ x, f c x * g c x ∂μ| ≤
      (1 / 2 : ℝ) * (ε * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ x, (f c x) ^ 2 ∂μ) +
        ε⁻¹ * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ x, (g c x) ^ 2 ∂μ)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc : ∀ c : Fin N, |∫ x, f c x * g c x ∂μ| ≤
      (1 / 2 : ℝ) * (ε * (∫ x, (f c x) ^ 2 ∂μ) + ε⁻¹ * (∫ x, (g c x) ^ 2 ∂μ)) := fun c ↦ by
    have hnorm : |∫ x, f c x * g c x ∂μ| ≤ ∫ x, |f c x * g c x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f c x * g c x)
    have hadd : Integrable
        (fun x ↦ (1 / 2 : ℝ) * (ε * (f c x) ^ 2 + ε⁻¹ * (g c x) ^ 2)) μ :=
      (((hf c).const_mul ε).add ((hg c).const_mul ε⁻¹)).const_mul (1 / 2 : ℝ)
    refine hnorm.trans ((integral_mono (hfg c).abs hadd
      fun x ↦ abs_mul_le_half_eps_sq hε (f c x) (g c x)).trans_eq ?_)
    rw [integral_const_mul, integral_add ((hf c).const_mul ε) ((hg c).const_mul ε⁻¹),
      integral_const_mul, integral_const_mul]
  calc |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ x, f c x * g c x ∂μ|
      = (N : ℝ)⁻¹ * |∑ c : Fin N, ∫ x, f c x * g c x ∂μ| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN0)]
    _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, |∫ x, f c x * g c x ∂μ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN0.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, ((1 / 2 : ℝ) * (ε * (∫ x, (f c x) ^ 2 ∂μ) +
          ε⁻¹ * (∫ x, (g c x) ^ 2 ∂μ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc c) (inv_nonneg.mpr hN0.le)
    _ = _ := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end Helpers

section UnrolledDecomposition

/-- Unrolled linear control-plus-noise displacement
$D_{c,h} := -\gamma \left(h \xi_c + \sum_{j=1}^h \varepsilon_{c,j}\right)$
for $h \le H$. -/
def localLinDiff {N H : ℕ} (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H)
    (c : Fin N) (h : ℕ) : ℝ :=
  -γ * ((h : ℝ) * z.2.1 c + ∑ j : Fin H, if j.1 < h then ω (c, j) else 0)

/-- Unfolding equation for `localLinDiff`. -/
theorem localLinDiff_def {N H : ℕ} (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H)
    (c : Fin N) (h : ℕ) :
    localLinDiff γ z ω c h =
      -γ * ((h : ℝ) * z.2.1 c + ∑ j : Fin H, if j.1 < h then ω (c, j) else 0) := by
  rfl

/-- At round start ($h = 0$), `localLinDiff` vanishes. -/
@[simp]
theorem localLinDiff_zero {N H : ℕ} (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H)
    (c : Fin N) :
    localLinDiff γ z ω c 0 = 0 := by
  simp [localLinDiff]

/-- For $h \le H$, `localLinDiff` sums over `Fin h`. -/
theorem localLinDiff_of_le {N H : ℕ} (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H)
    (c : Fin N) {h : ℕ} (hh : h ≤ H) :
    localLinDiff γ z ω c h =
      -γ * ((h : ℝ) * z.2.1 c + ∑ j : Fin h, ω (c, ⟨j.1, j.2.trans_le hh⟩)) := by
  rw [localLinDiff_def, sum_fin_ite_lt hh]

/-- Unrolled local gradient remainder
$R_{c,h} := -\gamma \sum_{\ell=0}^{h-1} f'(\theta_{c,\ell})$
for $h \le H$. -/
def localGradRem (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) (c : Fin N) (h : ℕ) : ℝ :=
  -γ * ∑ l : Fin H, if l.1 < h then deriv obj.f (localIter obj γ z ω c l.1) else 0

/-- Unfolding equation for `localGradRem`. -/
theorem localGradRem_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) (c : Fin N) (h : ℕ) :
    localGradRem obj γ z ω c h =
      -γ * ∑ l : Fin H, if l.1 < h then deriv obj.f (localIter obj γ z ω c l.1) else 0 := by
  rfl

/-- At round start ($h = 0$), `localGradRem` vanishes. -/
@[simp]
theorem localGradRem_zero (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) (c : Fin N) :
    localGradRem obj γ z ω c 0 = 0 := by
  simp [localGradRem]

/-- For $h \le H$, `localGradRem` sums over `Fin h`. -/
theorem localGradRem_of_le (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) (c : Fin N) {h : ℕ} (hh : h ≤ H) :
    localGradRem obj γ z ω c h =
      -γ * ∑ l : Fin h, deriv obj.f (localIter obj γ z ω c l.1) := by
  rw [localGradRem_def, sum_fin_ite_lt hh]

/-- Exact unrolled decomposition $\theta_{c,h} = x + D_{c,h} + R_{c,h}$ for $h \le H$. -/
theorem localIter_eq_add_localLinDiff_add_localGradRem (obj : SmoothObjective) {N H : ℕ}
    (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) {h : ℕ} (hh : h ≤ H) :
    localIter obj γ z ω c h =
      z.1 + localLinDiff γ z ω c h + localGradRem obj γ z ω c h := by
  have hsub := localIter_sub_fst_of_le obj γ z ω c hh
  rw [localLinDiff_of_le γ z ω c hh, localGradRem_of_le obj γ z ω c hh]
  linarith

/-- Joint continuity of $(z, \omega) \mapsto D_{c,h}(z, \omega)$. -/
theorem continuous_localLinDiff {N H : ℕ} (γ : ℝ) (c : Fin N) (h : ℕ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ localLinDiff γ p.1 p.2 c h) := by
  simp_rw [localLinDiff_def]
  refine continuous_const.mul ((continuous_const.mul
    ((continuous_controlCoord c).comp continuous_fst)).add
    (continuous_sum_finset Finset.univ fun j _ ↦ ?_))
  by_cases hj : j.1 < h
  · simp only [hj, ↓reduceIte]
    exact (continuous_apply (c, j)).comp continuous_snd
  · simp only [hj, ↓reduceIte]
    exact continuous_const

/-- Joint continuity of $(z, \omega) \mapsto R_{c,h}(z, \omega)$. -/
theorem continuous_localGradRem (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (c : Fin N) (h : ℕ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
      localGradRem obj γ p.1 p.2 c h) := by
  simp_rw [localGradRem_def]
  refine continuous_const.mul (continuous_sum_finset Finset.univ fun l _ ↦ ?_)
  by_cases hl : l.1 < h
  · simp only [hl, ↓reduceIte]
    exact obj.continuous_deriv.comp (continuous_localIter obj γ c l.1)
  · simp only [hl, ↓reduceIte]
    exact continuous_const

end UnrolledDecomposition

section LinearTermMoments

/-- Exact vanishing of the client-averaged linear cross term
$\frac{1}{N} \sum_{c=1}^N \mathbb{E}[x D_{c,h}] = 0$: the control part vanishes pathwise by
$\sum_c \xi_c = 0$ and the fresh-noise part vanishes by independence of round-start $x$ from
mean-zero round noise. -/
theorem avg_integral_fst_mul_localLinDiff_eq_zero (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) (h : ℕ) :
    (N : ℝ)⁻¹ * ∑ c : Fin N,
      ∫ p, p.1.1 * localLinDiff γ p.1 p.2 c h ∂(stationaryRoundLaw obj noise N H γ) = 0 := by
  classical
  let ν := stationaryRoundLaw obj noise N H γ
  let S : Fin N → NoiseArray N H → ℝ := fun c ω ↦
    -γ * ∑ j : Fin H, if j.1 < h then ω (c, j) else 0
  have hS_cont : ∀ c : Fin N, Continuous (S c) := fun c ↦ by
    refine continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦ ?_)
    by_cases hj : j.1 < h
    · simp only [hj, ↓reduceIte]; exact continuous_apply (c, j)
    · simp only [hj, ↓reduceIte]; exact continuous_const
  have hS_zero : ∀ c : Fin N,
      ∫ ω : NoiseArray N H, S c ω ∂(noiseProductLaw N H noise) = 0 := fun c ↦ by
    let α : Fin N × Fin H → ℝ := fun i ↦ if i.1 = c ∧ i.2.1 < h then -γ else 0
    have hS_lin : S c = fun ω ↦ ∑ i : Fin N × Fin H, α i * ω i := by
      ext ω
      dsimp only [S]
      rw [Fintype.sum_prod_type]
      have hrow : ∀ c' : Fin N, (∑ j : Fin H, α (c', j) * ω (c', j)) =
          if c' = c then ∑ j : Fin H, (if j.1 < h then -γ * ω (c, j) else 0) else 0 := by
        intro c'
        by_cases hcc : c' = c
        · subst hcc
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.1 < h <;> simp [α, hj]
        · simp only [hcc, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [α, hcc]
      simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < h <;> simp [hj]
    rw [hS_lin]
    exact integral_linear_noiseProductLaw noise α
  have hnoise_zero : ∀ c : Fin N, ∫ p, p.1.1 * S c p.2 ∂ν = 0 := fun c ↦ by
    have hcont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1 * S c p.2) :=
      (continuous_fst.comp continuous_fst).mul ((hS_cont c).comp continuous_snd)
    rw [integral_stationaryRoundLaw_fubini obj noise hcont]
    simp_rw [integral_const_mul, hS_zero c, mul_zero, integral_zero]
  have hctrl : ∀ c : Fin N, ∫ p, p.1.1 * localLinDiff γ p.1 p.2 c h ∂ν =
      ∫ p, (-γ * (h : ℝ)) * (p.1.1 * p.1.2.1 c) ∂ν := fun c ↦ by
    have hid : (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1 * localLinDiff γ p.1 p.2 c h) =
        fun p ↦ (-γ * (h : ℝ)) * (p.1.1 * p.1.2.1 c) + p.1.1 * S c p.2 := by
      ext p; dsimp only [S]; rw [localLinDiff_def]; ring
    have h1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (-γ * (h : ℝ)) * (p.1.1 * p.1.2.1 c)) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        (continuous_const.mul ((continuous_fst.comp continuous_fst).mul
          ((continuous_controlCoord c).comp continuous_fst)))
    have h2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1 * S c p.2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_fst.comp continuous_fst).mul ((hS_cont c).comp continuous_snd))
    rw [hid, integral_add h1 h2, hnoise_zero c, add_zero]
  change (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, p.1.1 * localLinDiff γ p.1 p.2 c h ∂ν = 0
  simp_rw [hctrl]
  have hint : ∀ c ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (-γ * (h : ℝ)) * (p.1.1 * p.1.2.1 c)) ν := fun c _ ↦
    integrable_stationaryRoundLaw_of_continuous obj noise
      (continuous_const.mul ((continuous_fst.comp continuous_fst).mul
        ((continuous_controlCoord c).comp continuous_fst)))
  rw [← integral_finsetSum Finset.univ hint]
  have hsum_zero : (fun p : ZeroSumState N × NoiseArray N H ↦
      ∑ c : Fin N, (-γ * (h : ℝ)) * (p.1.1 * p.1.2.1 c)) = fun _ ↦ 0 := by
    ext p
    have hmul : ∑ c : Fin N, (-γ * (h : ℝ)) * (p.1.1 * p.1.2.1 c) =
        (-γ * (h : ℝ) * p.1.1) * ∑ c : Fin N, p.1.2.1 c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hmul, sum_zeroSumSubspace p.1.2, mul_zero]
  rw [hsum_zero, integral_zero, mul_zero]

/-- Exact client-averaged second moment of the unrolled linear displacement: for $0 < N$ and $h
\le H$,
$\frac{1}{N} \sum_{c=1}^N \mathbb{E}[D_{c,h}^2] = \gamma^2 (h^2 Q_{\gamma,N,H} + h \sigma^2)$. -/
theorem avg_integral_sq_localLinDiff_eq (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) (γ : ℝ) {h : ℕ} (hh : h ≤ H) :
    (N : ℝ)⁻¹ * ∑ c : Fin N,
      ∫ p, (localLinDiff γ p.1 p.2 c h) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) =
      γ ^ 2 * ((h : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ +
        (h : ℝ) * noise.σ ^ 2) := by
  classical
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ν := stationaryRoundLaw obj noise N H γ
  let π := stationaryLaw obj noise N H γ
  let S : Fin N → NoiseArray N H → ℝ := fun c ω ↦
    ∑ j : Fin H, if j.1 < h then ω (c, j) else 0
  have hS_cont : ∀ c : Fin N, Continuous (S c) := fun c ↦ by
    refine continuous_sum_finset Finset.univ fun j _ ↦ ?_
    by_cases hj : j.1 < h
    · simp only [hj, ↓reduceIte]; exact continuous_apply (c, j)
    · simp only [hj, ↓reduceIte]; exact continuous_const
  have hc_eq : ∀ c : Fin N, ∫ p, (localLinDiff γ p.1 p.2 c h) ^ 2 ∂ν =
      γ ^ 2 * ((h : ℝ) ^ 2 * ∫ z, (z.2.1 c) ^ 2 ∂π + (h : ℝ) * noise.σ ^ 2) := fun c ↦ by
    let α : Fin N × Fin H → ℝ := fun i ↦ if i.1 = c ∧ i.2.1 < h then 1 else 0
    have hS_lin : S c = fun ω ↦ ∑ i : Fin N × Fin H, α i * ω i := by
      ext ω
      dsimp only [S]
      rw [Fintype.sum_prod_type]
      have hrow : ∀ c' : Fin N, (∑ j : Fin H, α (c', j) * ω (c', j)) =
          if c' = c then ∑ j : Fin H, (if j.1 < h then ω (c, j) else 0) else 0 := by
        intro c'
        by_cases hcc : c' = c
        · subst hcc
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.1 < h <;> simp [α, hj]
        · simp only [hcc, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [α, hcc]
      simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hS_var : ∫ ω : NoiseArray N H, (S c ω) ^ 2 ∂(noiseProductLaw N H noise) =
        (h : ℝ) * noise.σ ^ 2 := by
      rw [hS_lin, integral_sq_linear_noiseProductLaw noise α]
      have hsum_α : ∑ i : Fin N × Fin H, (α i) ^ 2 = (h : ℝ) := by
        rw [Fintype.sum_prod_type]
        have hrow : ∀ c' : Fin N, (∑ j : Fin H, (α (c', j)) ^ 2) =
            if c' = c then ∑ j : Fin H, (if j.1 < h then (1 : ℝ) else 0) else 0 := by
          intro c'
          by_cases hcc : c' = c
          · subst hcc
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j.1 < h <;> simp [α, hj]
          · simp only [hcc, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ ↦ by simp [α, hcc]
        simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [sum_fin_ite_lt hh (fun _ : Fin H ↦ (1 : ℝ)), Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one]
      rw [hsum_α, mul_comm]
    have hcross : ∫ p, (2 * (h : ℝ) * p.1.2.1 c) * S c p.2 ∂ν = 0 := by
      have hcont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
          (2 * (h : ℝ) * p.1.2.1 c) * S c p.2) :=
        (continuous_const.mul ((continuous_controlCoord c).comp continuous_fst)).mul
          ((hS_cont c).comp continuous_snd)
      rw [integral_stationaryRoundLaw_fubini obj noise hcont]
      have hinner : ∀ z : ZeroSumState N,
          ∫ ω : NoiseArray N H, (2 * (h : ℝ) * z.2.1 c) * S c ω
            ∂(noiseProductLaw N H noise) = 0 :=
        fun z ↦ by
        rw [integral_const_mul, hS_lin, integral_linear_noiseProductLaw noise α, mul_zero]
      simp_rw [hinner, integral_zero]
    have hid : (fun p : ZeroSumState N × NoiseArray N H ↦ (localLinDiff γ p.1 p.2 c h) ^ 2) =
        fun p ↦ γ ^ 2 * ((h : ℝ) ^ 2 * (p.1.2.1 c) ^ 2 +
          (2 * (h : ℝ) * p.1.2.1 c) * S c p.2 + (S c p.2) ^ 2) := by
      ext p; dsimp only [S]; rw [localLinDiff_def]; ring
    have h1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (h : ℝ) ^ 2 * (p.1.2.1 c) ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        (continuous_const.mul (((continuous_controlCoord c).comp continuous_fst).pow 2))
    have h2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (2 * (h : ℝ) * p.1.2.1 c) * S c p.2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_const.mul ((continuous_controlCoord c).comp continuous_fst)).mul
          ((hS_cont c).comp continuous_snd))
    have h3 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ (S c p.2) ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        (((hS_cont c).comp continuous_snd).pow 2)
    have h12 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (h : ℝ) ^ 2 * (p.1.2.1 c) ^ 2 + (2 * (h : ℝ) * p.1.2.1 c) * S c p.2) ν := h1.add h2
    rw [hid, integral_const_mul, integral_add h12 h3, integral_add h1 h2, hcross,
      add_zero, integral_const_mul,
      integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ (z.2.1 c) ^ 2)
        ((continuous_controlCoord c).pow 2),
      integral_stationaryRoundLaw_snd obj noise (g := fun ω ↦ (S c ω) ^ 2) ((hS_cont c).pow 2),
      hS_var]
  change (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localLinDiff γ p.1 p.2 c h) ^ 2 ∂ν = _
  simp_rw [hc_eq, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  dsimp only [π]
  rw [stationaryControlMoment2_def]
  field_simp [hN0.ne']

end LinearTermMoments

section RemainderAndCrossBounds

/-- Uniform gradient-remainder second-moment bound: for $2 \le H$,
$2 \le N$, $0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$, and $h \le H$,
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}[R_{c,h}^2] \le C_H \gamma^2 s_{\gamma,N}$. -/
theorem avg_integral_sq_localGradRem_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2
            ∂(stationaryRoundLaw obj noise N H γ) ≤
          C * (γ ^ 2 * smallScale γ N) := by
  obtain ⟨C_S, hCS0, hCS⟩ := local_second_moment_le_smallScale obj noise hH
  have hL : 0 < obj.L := obj.L_pos
  let C : ℝ := (H : ℝ) ^ 2 * obj.L ^ 2 * C_S
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ν := stationaryRoundLaw obj noise N H γ
  have hpt : ∀ (c : Fin N) (p : ZeroSumState N × NoiseArray N H),
      (localGradRem obj γ p.1 p.2 c h) ^ 2 ≤
        γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ∑ l : Fin h, (localIter obj γ p.1 p.2 c l.1) ^ 2 := by
    intro c p
    rw [localGradRem_of_le obj γ p.1 p.2 c hh, mul_pow, neg_sq]
    have hcs := sq_sum_le_card_mul_sum_sq Finset.univ
      (fun l : Fin h ↦ deriv obj.f (localIter obj γ p.1 p.2 c l.1))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hder : ∑ l : Fin h, (deriv obj.f (localIter obj γ p.1 p.2 c l.1)) ^ 2 ≤
        obj.L ^ 2 * ∑ l : Fin h, (localIter obj γ p.1 p.2 c l.1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      calc (deriv obj.f (localIter obj γ p.1 p.2 c l.1)) ^ 2
          = |deriv obj.f (localIter obj γ p.1 p.2 c l.1)| ^ 2 := (sq_abs _).symm
        _ ≤ (obj.L * |localIter obj γ p.1 p.2 c l.1|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (obj.abs_deriv_le _) 2
        _ = obj.L ^ 2 * (localIter obj γ p.1 p.2 c l.1) ^ 2 := by rw [mul_pow, sq_abs]
    have hhH : (h : ℝ) ≤ H := Nat.cast_le.mpr hh
    have hsum_nn : 0 ≤ ∑ l : Fin h, (localIter obj γ p.1 p.2 c l.1) ^ 2 :=
      Finset.sum_nonneg fun l _ ↦ sq_nonneg _
    calc γ ^ 2 * (∑ l : Fin h, deriv obj.f (localIter obj γ p.1 p.2 c l.1)) ^ 2
        ≤ γ ^ 2 * ((h : ℝ) * (obj.L ^ 2 * ∑ l : Fin h, (localIter obj γ p.1 p.2 c l.1) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hder (Nat.cast_nonneg h))) (sq_nonneg γ)
      _ ≤ γ ^ 2 * ((H : ℝ) * (obj.L ^ 2 * ∑ l : Fin h, (localIter obj γ p.1 p.2 c l.1) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hhH (mul_nonneg (sq_nonneg obj.L) hsum_nn)) (sq_nonneg γ)
      _ = γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ∑ l : Fin h, (localIter obj γ p.1 p.2 c l.1) ^ 2 := by
          ring
  have hc_le : ∀ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν ≤
      γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ∑ l : Fin h, ∫ p, (localIter obj γ p.1 p.2 c l.1) ^ 2 ∂ν :=
    fun c ↦ by
    have hint_L : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (localGradRem obj γ p.1 p.2 c h) ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_localGradRem obj γ c h).pow 2)
    have hint_R : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ∑ l : Fin h, (localIter obj γ p.1 p.2 c l.1) ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (continuous_const.mul
        (continuous_sum_finset Finset.univ fun l _ ↦ (continuous_localIter obj γ c l.1).pow 2))
    refine (integral_mono hint_L hint_R (hpt c)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦
      integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_localIter obj γ c l.1).pow 2)]
  calc (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν
      ≤ γ ^ 2 * (H : ℝ) * obj.L ^ 2 *
          ∑ l : Fin h, ((N : ℝ)⁻¹ *
            ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c l.1) ^ 2 ∂ν) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
          (inv_nonneg.mpr hN0.le)).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ∑ _l : Fin h, (C_S * smallScale γ N) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ ↦ hCS hN hγ0 hγ (l.2.le.trans hh)) (by positivity)
    _ = γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ((h : ℝ) * (C_S * smallScale γ N)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ((H : ℝ) * (C_S * smallScale γ N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
          (mul_nonneg hCS0 (smallScale_nonneg hγ0.le N))) (by positivity)
    _ = C * (γ ^ 2 * smallScale γ N) := by dsimp only [C]; ring

/-- Uniform remainder-scale bound on the client-averaged $x R_{c,h}$ cross term:
$\left|\frac{1}{N} \sum_{c=1}^N \mathbb{E}[x R_{c,h}]\right| \le C_H r_{\gamma,N}$. -/
theorem abs_avg_integral_fst_mul_localGradRem_le (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        |(N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, p.1.1 * localGradRem obj γ p.1 p.2 c h
            ∂(stationaryRoundLaw obj noise N H γ)| ≤ C * remScale γ N := by
  obtain ⟨C_M, hCM0, hCM⟩ := stationaryMoment_two_le_smallScale obj noise hH
  obtain ⟨C_R, hCR0, hCR⟩ := avg_integral_sq_localGradRem_le obj noise hH
  refine ⟨(1 / 2 : ℝ) * (C_M + C_R), by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let ν := stationaryRoundLaw obj noise N H γ
  have hcs := abs_avg_integral_mul_le_eps hN_pos (μ := ν)
    (f := fun _ p ↦ p.1.1) (g := fun c p ↦ localGradRem obj γ p.1 p.2 c h)
    (fun _ ↦ integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_fst.comp continuous_fst).pow 2))
    (fun c ↦ integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_localGradRem obj γ c h).pow 2))
    (fun c ↦ integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_fst.comp continuous_fst).mul (continuous_localGradRem obj γ c h)))
    hγ0
  have hfst_avg : (N : ℝ)⁻¹ * ∑ _c : Fin N, ∫ p, p.1.1 ^ 2 ∂ν =
      stationaryMoment obj noise N H γ 2 := by
    rw [integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 2)
      (continuous_fst.pow 2), ← stationaryMoment_def, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hN0.ne']
  have h1 : γ * ((N : ℝ)⁻¹ * ∑ _c : Fin N, ∫ p, p.1.1 ^ 2 ∂ν) ≤ C_M * remScale γ N := by
    rw [hfst_avg, remScale_eq_mul_smallScale]
    exact (mul_le_mul_of_nonneg_left (hCM hN hγ0 hγ) hγ0.le).trans_eq (by ring)
  have h2 : γ⁻¹ * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν) ≤
      C_R * remScale γ N := by
    refine (mul_le_mul_of_nonneg_left (hCR hN hγ0 hγ hh) (inv_pos.mpr hγ0).le).trans_eq ?_
    rw [remScale_eq_mul_smallScale]
    field_simp [hγ0.ne']
  exact hcs.trans (by linarith)

/-- Uniform remainder-scale bound on the client-averaged $D_{c,h} R_{c,h}$ cross term:
$\left|\frac{1}{N} \sum_{c=1}^N \mathbb{E}[D_{c,h} R_{c,h}]\right| \le C_H r_{\gamma,N}$. -/
theorem abs_avg_integral_localLinDiff_mul_localGradRem_le (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        |(N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, localLinDiff γ p.1 p.2 c h * localGradRem obj γ p.1 p.2 c h
            ∂(stationaryRoundLaw obj noise N H γ)| ≤ C * remScale γ N := by
  obtain ⟨Q₂, hQ₂0, hQ₂⟩ := control_second_moment_le obj noise hH
  obtain ⟨C_R, hCR0, hCR⟩ := avg_integral_sq_localGradRem_le obj noise hH
  let C_D : ℝ := (H : ℝ) ^ 2 * Q₂ + (H : ℝ) * noise.σ ^ 2
  have hCD0 : 0 ≤ C_D := by dsimp only [C_D]; positivity
  refine ⟨C_D + C_R, by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN_pos : 0 < N := by omega
  let ν := stationaryRoundLaw obj noise N H γ
  set s : ℝ := smallScale γ N
  have hs_pos : 0 < s := lt_of_lt_of_le (sq_pos_of_pos hγ0) (gamma_sq_le_smallScale γ N hγ0.le)
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hcs := abs_avg_integral_mul_le_eps hN_pos (μ := ν)
    (f := fun c p ↦ localLinDiff γ p.1 p.2 c h) (g := fun c p ↦ localGradRem obj γ p.1 p.2 c h)
    (fun c ↦ integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_localLinDiff γ c h).pow 2))
    (fun c ↦ integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_localGradRem obj γ c h).pow 2))
    (fun c ↦ integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_localLinDiff γ c h).mul (continuous_localGradRem obj γ c h)))
    hsqrt_pos
  have hD_le : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localLinDiff γ p.1 p.2 c h) ^ 2 ∂ν ≤
      C_D * γ ^ 2 := by
    rw [avg_integral_sq_localLinDiff_eq obj noise hN_pos γ hh]
    have hQ2_nn : 0 ≤ stationaryControlMoment2 obj noise N H γ := by
      rw [← stationaryControlMoment_two_eq]
      exact stationaryControlMoment_nonneg obj noise N H γ 2
    have hQ2_le : stationaryControlMoment2 obj noise N H γ ≤ Q₂ := by
      rw [← stationaryControlMoment_two_eq]; exact hQ₂ hN hγ0 hγ
    have hhH : (h : ℝ) ≤ H := Nat.cast_le.mpr hh
    have hh_sq : (h : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg h) hhH 2
    have hinner : (h : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ + (h : ℝ) * noise.σ ^ 2 ≤
        C_D := by
      dsimp only [C_D]
      nlinarith [mul_le_mul_of_nonneg_right hhH (sq_nonneg noise.σ)]
    exact (mul_le_mul_of_nonneg_left hinner (sq_nonneg γ)).trans_eq (by ring)
  have h1 : Real.sqrt s * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localLinDiff γ p.1 p.2 c h) ^ 2 ∂ν) ≤
      C_D * (γ ^ 2 * Real.sqrt s) :=
    (mul_le_mul_of_nonneg_left hD_le hsqrt_pos.le).trans_eq (by ring)
  have h2 : (Real.sqrt s)⁻¹ *
        ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν) ≤
      C_R * (γ ^ 2 * Real.sqrt s) := by
    refine (mul_le_mul_of_nonneg_left (hCR hN hγ0 hγ hh) (inv_pos.mpr hsqrt_pos).le).trans_eq ?_
    have hsq_s : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
    calc (Real.sqrt s)⁻¹ * (C_R * (γ ^ 2 * s))
        = C_R * (γ ^ 2 * ((Real.sqrt s)⁻¹ * (Real.sqrt s * Real.sqrt s))) := by
          rw [hsq_s]; ring
      _ = C_R * (γ ^ 2 * Real.sqrt s) := by
          rw [← mul_assoc (Real.sqrt s)⁻¹, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hscale := gamma_sq_sqrt_smallScale_le hγ0.le (by omega : 1 ≤ N)
  have h3 : (1 / 2 : ℝ) * ((C_D + C_R) * (γ ^ 2 * Real.sqrt s)) ≤ (C_D + C_R) * remScale γ N := by
    have hmul := mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ (1 / 2 : ℝ) * (C_D + C_R) by positivity)
    linarith
  exact hcs.trans (by linarith)

end RemainderAndCrossBounds

section LocalSecondMomentExpansion

/-- Exact square expansion of $\bar U_h$ for $h \le H$. -/
theorem localSecondMomentDiff_eq_square_expansion (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) {h : ℕ} (hh : h ≤ H) :
    localSecondMomentDiff obj noise N H γ h =
      2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, p.1.1 * localLinDiff γ p.1 p.2 c h
        ∂(stationaryRoundLaw obj noise N H γ)) +
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localLinDiff γ p.1 p.2 c h) ^ 2
        ∂(stationaryRoundLaw obj noise N H γ) +
      2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, p.1.1 * localGradRem obj γ p.1 p.2 c h
        ∂(stationaryRoundLaw obj noise N H γ)) +
      2 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, localLinDiff γ p.1 p.2 c h * localGradRem obj γ p.1 p.2 c h
          ∂(stationaryRoundLaw obj noise N H γ)) +
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2
        ∂(stationaryRoundLaw obj noise N H γ) := by
  let ν := stationaryRoundLaw obj noise N H γ
  have hM₂ : stationaryMoment obj noise N H γ 2 = ∫ p, p.1.1 ^ 2 ∂ν := by
    rw [stationaryMoment_def]
    exact (integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 2)
      (continuous_fst.pow 2)).symm
  have hc_eq : ∀ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν -
        stationaryMoment obj noise N H γ 2 =
      2 * ∫ p, p.1.1 * localLinDiff γ p.1 p.2 c h ∂ν +
      ∫ p, (localLinDiff γ p.1 p.2 c h) ^ 2 ∂ν +
      2 * ∫ p, p.1.1 * localGradRem obj γ p.1 p.2 c h ∂ν +
      2 * ∫ p, localLinDiff γ p.1 p.2 c h * localGradRem obj γ p.1 p.2 c h ∂ν +
      ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν := fun c ↦ by
    let f₁ : ZeroSumState N × NoiseArray N H → ℝ :=
      fun p ↦ 2 * (p.1.1 * localLinDiff γ p.1 p.2 c h)
    let f₂ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ (localLinDiff γ p.1 p.2 c h) ^ 2
    let f₃ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦
      2 * (p.1.1 * localGradRem obj γ p.1 p.2 c h)
    let f₄ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦
      2 * (localLinDiff γ p.1 p.2 c h * localGradRem obj γ p.1 p.2 c h)
    let f₅ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ (localGradRem obj γ p.1 p.2 c h) ^ 2
    have hiθ : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (localIter obj γ p.1 p.2 c h) ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_localIter obj γ c h).pow 2)
    have hix : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1 ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_fst.comp continuous_fst).pow 2)
    have hi₁ : Integrable f₁ ν := integrable_stationaryRoundLaw_of_continuous obj noise
      (continuous_const.mul ((continuous_fst.comp continuous_fst).mul
        (continuous_localLinDiff γ c h)))
    have hi₂ : Integrable f₂ ν := integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_localLinDiff γ c h).pow 2)
    have hi₃ : Integrable f₃ ν := integrable_stationaryRoundLaw_of_continuous obj noise
      (continuous_const.mul ((continuous_fst.comp continuous_fst).mul
        (continuous_localGradRem obj γ c h)))
    have hi₄ : Integrable f₄ ν := integrable_stationaryRoundLaw_of_continuous obj noise
      (continuous_const.mul ((continuous_localLinDiff γ c h).mul
        (continuous_localGradRem obj γ c h)))
    have hi₅ : Integrable f₅ ν := integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_localGradRem obj γ c h).pow 2)
    have hid : (fun p : ZeroSumState N × NoiseArray N H ↦
          (localIter obj γ p.1 p.2 c h) ^ 2 - p.1.1 ^ 2) =
        fun p ↦ f₁ p + f₂ p + f₃ p + f₄ p + f₅ p := by
      ext p
      dsimp only [f₁, f₂, f₃, f₄, f₅]
      rw [localIter_eq_add_localLinDiff_add_localGradRem obj γ p.1 p.2 c hh]
      ring
    have hi₁₂ : Integrable (fun p ↦ f₁ p + f₂ p) ν := hi₁.add hi₂
    have hi₁₂₃ : Integrable (fun p ↦ f₁ p + f₂ p + f₃ p) ν := hi₁₂.add hi₃
    have hi₁₂₃₄ : Integrable (fun p ↦ f₁ p + f₂ p + f₃ p + f₄ p) ν := hi₁₂₃.add hi₄
    rw [hM₂, ← integral_sub hiθ hix, hid,
      integral_add hi₁₂₃₄ hi₅,
      integral_add hi₁₂₃ hi₄,
      integral_add hi₁₂ hi₃,
      integral_add hi₁ hi₂]
    dsimp only [f₁, f₂, f₃, f₄, f₅]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [localSecondMomentDiff_def]
  change (N : ℝ)⁻¹ * ∑ c : Fin N,
      (∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν - stationaryMoment obj noise N H γ 2) = _
  simp_rw [hc_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Local second-moment expansion in terms of $Q_{\gamma,N,H}$ (Lemma `\label{lem:G3}`, Equation
`\label{eq:G3-QH}`): there exists $C_H \ge 0$ independent of $N$ and $\gamma$ such that
$|\bar U_h - \gamma^2 (h^2 Q_{\gamma,N,H} + h \sigma^2)| \le C_H r_{\gamma,N}$
for $2 \le N$, $0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$, and $h \le H$. -/
theorem localSecondMomentDiff_sub_QH_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        |localSecondMomentDiff obj noise N H γ h -
            γ ^ 2 * ((h : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ +
              (h : ℝ) * noise.σ ^ 2)| ≤
          C * remScale γ N := by
  obtain ⟨C_xR, hCxR0, hCxR⟩ := abs_avg_integral_fst_mul_localGradRem_le obj noise hH
  obtain ⟨C_DR, hCDR0, hCDR⟩ := abs_avg_integral_localLinDiff_mul_localGradRem_le obj noise hH
  obtain ⟨C_R, hCR0, hCR⟩ := avg_integral_sq_localGradRem_le obj noise hH
  refine ⟨2 * C_xR + 2 * C_DR + C_R, by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN_pos : 0 < N := by omega
  let ν := stationaryRoundLaw obj noise N H γ
  have hsq := localSecondMomentDiff_eq_square_expansion obj noise N H γ hh
  rw [avg_integral_fst_mul_localLinDiff_eq_zero, mul_zero, zero_add,
    avg_integral_sq_localLinDiff_eq obj noise hN_pos γ hh] at hsq
  have hdiff : localSecondMomentDiff obj noise N H γ h -
        γ ^ 2 * ((h : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ + (h : ℝ) * noise.σ ^ 2) =
      2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, p.1.1 * localGradRem obj γ p.1 p.2 c h ∂ν) +
      2 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, localLinDiff γ p.1 p.2 c h * localGradRem obj γ p.1 p.2 c h ∂ν) +
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν := by
    linarith
  have hR_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun c _ ↦ integral_nonneg fun p ↦ sq_nonneg _)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hγ_sq_le : γ ^ 2 * smallScale γ N ≤ remScale γ N := by
    rw [remScale_eq_mul_smallScale]
    have h21 : γ ^ 2 ≤ γ := by nlinarith
    exact mul_le_mul_of_nonneg_right h21 (smallScale_nonneg hγ0.le N)
  have hR_le : |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν| ≤
      C_R * remScale γ N := by
    rw [abs_of_nonneg hR_nn]
    exact (hCR hN hγ0 hγ hh).trans (mul_le_mul_of_nonneg_left hγ_sq_le hCR0)
  have h1 := hCxR hN hγ0 hγ hh
  have h2 := hCDR hN hγ0 hγ hh
  rw [hdiff]
  calc |2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, p.1.1 * localGradRem obj γ p.1 p.2 c h ∂ν) +
          2 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, localLinDiff γ p.1 p.2 c h * localGradRem obj γ p.1 p.2 c h ∂ν) +
          (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν|
      ≤ |2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, p.1.1 * localGradRem obj γ p.1 p.2 c h ∂ν) +
            2 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
              ∫ p, localLinDiff γ p.1 p.2 c h * localGradRem obj γ p.1 p.2 c h ∂ν)| +
          |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν| :=
          abs_add_le _ _
    _ ≤ 2 * |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, p.1.1 * localGradRem obj γ p.1 p.2 c h ∂ν| +
          2 * |(N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, localLinDiff γ p.1 p.2 c h * localGradRem obj γ p.1 p.2 c h ∂ν| +
          |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localGradRem obj γ p.1 p.2 c h) ^ 2 ∂ν| := by
          gcongr
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul 2, abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 * C_xR + 2 * C_DR + C_R) * remScale γ N := by linarith

/-- Uniform local second-moment expansion (Lemma `\label{lem:G3}`,
Equation `\label{eq:G3-final}` / `\label{eq:U-main}`): there exists $C_H \ge 0$ independent of
$N$ and $\gamma$ such that $|\bar U_h - \gamma^2 \sigma^2 (h + h^2 / H)| \le C_H r_{\gamma,N}$
for $2 \le N$, $0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$, and $h \le H$. -/
theorem localSecondMomentDiff_expansion (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        |localSecondMomentDiff obj noise N H γ h -
            γ ^ 2 * noise.σ ^ 2 * ((h : ℝ) + (h : ℝ) ^ 2 / (H : ℝ))| ≤
          C * remScale γ N := by
  obtain ⟨C₁, hC₁0, hU⟩ := localSecondMomentDiff_sub_QH_le obj noise hH
  obtain ⟨C_Q, hCQ0, hCQ⟩ := control_second_moment_expansion obj noise hH
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  refine ⟨C₁ + (H : ℝ) ^ 2 * C_Q + (H : ℝ) * noise.σ ^ 2, by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hQ_sub : |stationaryControlMoment2 obj noise N H γ - noise.σ ^ 2 / (H : ℝ)| ≤
      C_Q * γ + noise.σ ^ 2 / (H : ℝ) * (1 / (N : ℝ)) := by
    have hid : stationaryControlMoment2 obj noise N H γ - noise.σ ^ 2 / (H : ℝ) =
        (stationaryControlMoment2 obj noise N H γ -
          noise.σ ^ 2 / (H : ℝ) * (1 - 1 / (N : ℝ))) -
        noise.σ ^ 2 / (H : ℝ) * (1 / (N : ℝ)) := by ring
    rw [hid]
    refine (abs_sub _ _).trans (add_le_add (hCQ hN hγ0 hγ) ?_)
    rw [abs_of_nonneg (by positivity)]
  have hh_sq : (h : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg h) (Nat.cast_le.mpr hh) 2
  have hQH_err : |γ ^ 2 * ((h : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ +
          (h : ℝ) * noise.σ ^ 2) -
        γ ^ 2 * noise.σ ^ 2 * ((h : ℝ) + (h : ℝ) ^ 2 / (H : ℝ))| ≤
      ((H : ℝ) ^ 2 * C_Q + (H : ℝ) * noise.σ ^ 2) * remScale γ N := by
    have hid : γ ^ 2 * ((h : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ +
          (h : ℝ) * noise.σ ^ 2) -
          γ ^ 2 * noise.σ ^ 2 * ((h : ℝ) + (h : ℝ) ^ 2 / (H : ℝ)) =
        γ ^ 2 * (h : ℝ) ^ 2 *
          (stationaryControlMoment2 obj noise N H γ - noise.σ ^ 2 / (H : ℝ)) := by
      ring
    rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hh_sq (sq_nonneg γ)) hQ_sub
      (abs_nonneg _) (by positivity)
    have hrem1 : γ ^ 3 ≤ remScale γ N := by
      rw [remScale_def]; linarith [show 0 ≤ γ ^ 2 / (N : ℝ) by positivity]
    have hrem2 : γ ^ 2 / (N : ℝ) ≤ remScale γ N := by
      rw [remScale_def]; linarith [pow_nonneg hγ0.le 3]
    have hexp : γ ^ 2 * (H : ℝ) ^ 2 * (C_Q * γ + noise.σ ^ 2 / (H : ℝ) * (1 / (N : ℝ))) =
        (H : ℝ) ^ 2 * C_Q * γ ^ 3 + (H : ℝ) * noise.σ ^ 2 * (γ ^ 2 / (N : ℝ)) := by
      field_simp [hH0.ne', hN0.ne']
    rw [hexp] at hmul
    refine hmul.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hrem1 (show 0 ≤ (H : ℝ) ^ 2 * C_Q by positivity),
      mul_le_mul_of_nonneg_left hrem2 (show 0 ≤ (H : ℝ) * noise.σ ^ 2 by positivity)]
  have h1 := hU hN hγ0 hγ hh
  calc |localSecondMomentDiff obj noise N H γ h -
          γ ^ 2 * noise.σ ^ 2 * ((h : ℝ) + (h : ℝ) ^ 2 / (H : ℝ))|
      ≤ |localSecondMomentDiff obj noise N H γ h -
            γ ^ 2 * ((h : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ +
              (h : ℝ) * noise.σ ^ 2)| +
          |γ ^ 2 * ((h : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ +
              (h : ℝ) * noise.σ ^ 2) -
            γ ^ 2 * noise.σ ^ 2 * ((h : ℝ) + (h : ℝ) ^ 2 / (H : ℝ))| := abs_sub_le _ _ _
    _ ≤ C₁ * remScale γ N + ((H : ℝ) ^ 2 * C_Q + (H : ℝ) * noise.σ ^ 2) * remScale γ N :=
        add_le_add h1 hQH_err
    _ = _ := by ring

end LocalSecondMomentExpansion

end Papers.arxiv_2608_26765
