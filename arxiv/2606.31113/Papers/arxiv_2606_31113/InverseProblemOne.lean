module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Masahiro Yamamoto,
   "Uniqueness for an inverse problem of determining order and temporal factor of the source for
   time-fractional evolution equations", arXiv:2606.31113v1, https://arxiv.org/abs/2606.31113v1,
   DOI: https://doi.org/10.1088/1361-6420/aec043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31113.AdmissibleClasses
public import Papers.arxiv_2606_31113.SpectralRemainder

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

/-!
# Inverse Problem 1: Same-Interval Order Identification and Temporal Source Uniqueness

Formalizes Inverse Problem 1 (`\ref{thm1}` Parts 1 and 2 from
`main.tex`, `arXiv:2606.31113`) for determining both the
fractional order $\alpha \in (0, 1) \cup (1, 2)$ and the temporal source factor $p \in \mathcal{P}$
in $\partial_t^\alpha u(t) = -A u(t) + p(t) f$ from the scalar-product observation
$t \mapsto \langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}}$ on $(0, T)$ with
$\psi \in \mathcal{D}(A)$ and $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$.

## Main declarations

- `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_sub_isLittleO_of_isInClassP`: small-time
  asymptotic expansion $\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} = t^{\alpha + m} p_1 +
  o(t^{\alpha + m})$ as $t \to 0^+$ ($p_1 \ne 0$) for $p \in \mathcal{P}$.
- `Papers.«arxiv-2606.31113».eq_of_isInClassP_inner_fractionalEvolutionSol_eq`: same-interval order
  uniqueness ($\alpha = \beta$) across two Hilbert spaces $X, Y$ over $\mathbb{k}$.
- `Papers.«arxiv-2606.31113».ae_eq_of_memLp_inner_fractionalEvolutionSol_eq`,
  `Papers.«arxiv-2606.31113».eqOn_of_continuousOn_inner_fractionalEvolutionSol_eq`: fixed-order
  temporal source uniqueness via $\partial_t^\alpha$ differentiation and fractional Gronwall.
- `Papers.«arxiv-2606.31113».uniq_of_isInClassP_inner_fractionalEvolutionSol_eq`,
  `Papers.«arxiv-2606.31113».uniq_on_Ioo_of_isInClassP_inner_fractionalEvolutionSol_eq`: joint
  uniqueness of $\alpha = \beta$ and $p = q$ on $[0, T]$ and $(0, T)$ for $p, q \in \mathcal{P}$.
- `Papers.«arxiv-2606.31113».thm1_part2_false_without_same_interval`: closed-form single-mode
  counterexample on `LinearPMap.harmonicMulOp` showing Part 2 fails without the same-interval
  hypothesis.
- `Papers.«arxiv-2606.31113».harmonicMulOp_isInClassP_thm1_witness`: joint intended-domain
  non-vacuity witness on `LinearPMap.harmonicMulOp` covering both $(0, 1)$ and $(1, 2)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31113`, lines 216–265 and
Section `\ref{sec3}`, lines 753–860):
- Lines 753–781:
  `Papers.«arxiv-2606.31113».inner_fractionalEvolutionSol_sub_isLittleO_of_isInClassP`.
- `\ref{thm1}` Part 1 (lines 249–258, 782–826):
  `Papers.«arxiv-2606.31113».eq_of_isInClassP_inner_fractionalEvolutionSol_eq`.
- `\ref{thm1}` Part 2 (lines 260–265, 835–860):
  `Papers.«arxiv-2606.31113».ae_eq_of_memLp_inner_fractionalEvolutionSol_eq`,
  `Papers.«arxiv-2606.31113».eqOn_of_continuousOn_inner_fractionalEvolutionSol_eq`,
  `Papers.«arxiv-2606.31113».uniq_of_isInClassP_inner_fractionalEvolutionSol_eq`,
  `Papers.«arxiv-2606.31113».uniq_on_Ioo_of_isInClassP_inner_fractionalEvolutionSol_eq`.

## Formalization notes

- In `main.tex` (lines 260–265), the second paragraph of Theorem
  `\ref{thm1}` omits repeating the first paragraph's hypothesis that $\alpha$ and $\beta$ both lie
  either in $(0, 1)$ or in $(1, 2)$, even though its proof on line 835 explicitly uses
  "$\alpha = \beta$ (as proved above)". Without the same-interval hypothesis, both conclusions fail
  on $X = \ell^2(\mathbb{N}, \mathbb{R})$ with $A = \mathrm{harmonicMulOp}$, $T = 1$,
  $f = \psi = e_0$, $\alpha = 1 / 2 \in (0, 1)$, $\beta = 3 / 2 \in (1, 2)$, $p(t) = t \in
  \mathcal{P}$, and $q(t) = E_{1/2, 1}(-t^{1/2}) + t^{3/2} E_{1/2, 5/2}(-t^{1/2}) \in \mathcal{P}$
  (`Papers.«arxiv-2606.31113».thm1_part2_false_without_same_interval`). Carrying forward the
  same-interval hypothesis gives
  `Papers.«arxiv-2606.31113».uniq_of_isInClassP_inner_fractionalEvolutionSol_eq`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2606_31113

/-! ### 1. Small-Time First-Order Asymptotics on Class $\mathcal{P}$ -/

section SmallTimeAsymptotics

private lemma rpow_isLittleO_rpow_nhdsGT_zero {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ t ^ b) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ a := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact fun h ↦ absurd h (Real.rpow_pos_of_pos ht _).ne'
  · have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ (b - a)) (Ioi 0) 0 :=
      (Real.continuous_rpow_const (sub_pos.mpr hab).le).continuousWithinAt
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hab).ne'] using hcont.tendsto
    exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; rw [← Real.rpow_sub ht])

/-- Small-time first-order asymptotic expansion of the scalar-product observation
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}}$ for $p \in \mathcal{P}$, $\psi \in
\mathcal{D}(A)$, and $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$: there exist $m \in \mathbb{N}$
and $p_1 \ne 0$ such that
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} - t^{\alpha + m} p_1 = o(t^{\alpha + m})$
as $t \to 0^+$. -/
theorem inner_fractionalEvolutionSol_sub_isLittleO_of_isInClassP
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} (hp : IsInClassP T p) :
    ∃ (m : ℕ) (p₁ : 𝕜), p₁ ≠ 0 ∧
      (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 -
        (t ^ (α + (m : ℝ)) : ℝ) • p₁) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ (α + (m : ℝ)) := by
  have hp_cont : ContinuousOn p (Icc 0 T) := (isInClassP_iff.mp hp).1
  obtain ⟨C', m, ε, p₀, hC', hε, hp₀, hbd⟩ := norm_sub_le_mul_rpow_of_isInClassP hT hp
  let c : ℝ := Real.Gamma ((m : ℝ) + 1) / Real.Gamma (α + (m : ℝ) + 1)
  have hc_ne : c ≠ 0 := div_ne_zero
    (Real.Gamma_pos_of_pos (by positivity)).ne' (Real.Gamma_pos_of_pos (by positivity)).ne'
  let p₁ : 𝕜 := c • (⟪(ψ : X), f⟫_𝕜 * p₀)
  have hp₁_ne : p₁ ≠ 0 := by
    dsimp only [p₁]; rw [RCLike.real_smul_eq_coe_mul]
    exact mul_ne_zero (RCLike.ofReal_ne_zero.mpr hc_ne) (mul_ne_zero hfψ hp₀)
  refine ⟨m, p₁, hp₁_ne, ?_⟩
  let q : ℝ → 𝕜 := fun s ↦ p₀ * (s : 𝕜) ^ m
  have hq_cont : ContinuousOn q (Icc 0 T) :=
    continuousOn_const.mul (RCLike.continuous_ofReal.continuousOn.pow m)
  have hrl_O : (fun t ↦ riemannLiouvilleIntegral α 0 p t - (c * t ^ (α + (m : ℝ)) : ℝ) • p₀)
      =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (α + (m : ℝ) + ε) := by
    refine IsBigO.of_bound (C' / Real.Gamma (α + 1)) ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
    have hp_int := ContinuousOn.riemannLiouvilleIntegrable hα (hp_cont.mono hsub_icc)
    have hq_int := ContinuousOn.riemannLiouvilleIntegrable hα (hq_cont.mono hsub_icc)
    have hq_eq : riemannLiouvilleIntegral α 0 q t = (c * t ^ (α + (m : ℝ)) : ℝ) • p₀ := by
      have h1 : riemannLiouvilleIntegral α 0 q t =
          riemannLiouvilleIntegral α 0 (fun s ↦ ((s - 0) ^ (m : ℝ)) • p₀) t :=
        riemannLiouvilleIntegral_congr fun s _ ↦ by
          simp only [q, sub_zero, Real.rpow_natCast, RCLike.real_smul_eq_coe_mul,
            RCLike.ofReal_pow, mul_comm]
      have h2 : riemannLiouvilleIntegral α 0 (fun s ↦ ((s - 0) ^ (m : ℝ)) • p₀) t =
          (riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ (s - 0) ^ (m : ℝ)) t) • p₀ := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul_const]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_smul, smul_eq_mul]
      rw [h1, h2, riemannLiouvilleIntegral_sub_rpow hα
        (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)) ht.1, sub_zero]
    rw [← hq_eq, ← riemannLiouvilleIntegral_sub hp_int hq_int]
    have hmε_nn : 0 ≤ (m : ℝ) + ε := add_nonneg (Nat.cast_nonneg m) hε.le
    have hrl_le := norm_riemannLiouvilleIntegral_le (f := p - q) hα ht.1.le fun s hs ↦
      (hbd s ⟨hs.1.le, (hs.2.trans ht.2).le⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hs.2.le hmε_nn) hC'.le)
    rw [sub_zero] at hrl_le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc ‖riemannLiouvilleIntegral α 0 (p - q) t‖
        ≤ C' * t ^ ((m : ℝ) + ε) * t ^ α / Real.Gamma (α + 1) := hrl_le
      _ = C' / Real.Gamma (α + 1) * (t ^ α * t ^ ((m : ℝ) + ε)) := by ring
      _ = C' / Real.Gamma (α + 1) * t ^ (α + (m : ℝ) + ε) := by
          rw [← Real.rpow_add ht.1, add_assoc]
  have hrl_o := hrl_O.trans_isLittleO
    (rpow_isLittleO_rpow_nhdsGT_zero (a := α + (m : ℝ)) (by linarith))
  have hmain_o : (fun t ↦ ⟪(ψ : X), f⟫_𝕜 *
      (riemannLiouvilleIntegral α 0 p t - (c * t ^ (α + (m : ℝ)) : ℝ) • p₀))
      =o[𝓝[>] 0] fun t : ℝ ↦ t ^ (α + (m : ℝ)) :=
    (IsBigO.of_bound ‖⟪(ψ : X), f⟫_𝕜‖
      (Eventually.of_forall fun _ ↦ by rw [norm_mul])).trans_isLittleO hrl_o
  obtain ⟨C_rem, _, hrem_le⟩ := norm_remOrderOne_le (𝕜 := 𝕜) (X := X) hα hα2
  let M' : ℝ := ‖p₀‖ + C' * T ^ ε
  have hM'_nn : 0 ≤ M' := add_nonneg (norm_nonneg _) (mul_nonneg hC'.le (Real.rpow_nonneg hT.le _))
  have hrem_O : remOrderOne A hA hpos hinv α p f (ψ : X) =O[𝓝[>] 0]
      fun t : ℝ ↦ t ^ (2 * α + (m : ℝ)) := by
    refine IsBigO.of_bound (C_rem * M' * ‖f‖ * ‖A ψ‖) ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hp_on_t : ∀ s ∈ Ioo 0 t, ‖p s‖ ≤ M' * t ^ (m : ℝ) := fun s hs ↦ by
      have htri : ‖p s‖ ≤ ‖p₀ * (s : 𝕜) ^ m‖ + ‖p s - p₀ * (s : 𝕜) ^ m‖ := by
        simpa only [add_sub_cancel] using norm_add_le (p₀ * (s : 𝕜) ^ m) (p s - p₀ * (s : 𝕜) ^ m)
      have hsm : s ^ (m : ℝ) ≤ t ^ (m : ℝ) :=
        Real.rpow_le_rpow hs.1.le hs.2.le (Nat.cast_nonneg m)
      have h1 : ‖p₀ * (s : 𝕜) ^ m‖ ≤ ‖p₀‖ * t ^ (m : ℝ) := by
        rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos hs.1, ← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left hsm (norm_nonneg _)
      have hsε : s ^ ε ≤ T ^ ε := Real.rpow_le_rpow hs.1.le (hs.2.trans ht.2).le hε.le
      have h2 : ‖p s - p₀ * (s : 𝕜) ^ m‖ ≤ C' * T ^ ε * t ^ (m : ℝ) := calc
        ‖p s - p₀ * (s : 𝕜) ^ m‖ ≤ C' * s ^ ((m : ℝ) + ε) :=
            hbd s ⟨hs.1.le, (hs.2.trans ht.2).le⟩
        _ = C' * (s ^ (m : ℝ) * s ^ ε) := by rw [Real.rpow_add hs.1]
        _ ≤ C' * (t ^ (m : ℝ) * T ^ ε) := mul_le_mul_of_nonneg_left
            (mul_le_mul hsm hsε (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg ht.1.le _)) hC'.le
        _ = C' * T ^ ε * t ^ (m : ℝ) := by ring
      calc ‖p s‖ ≤ ‖p₀‖ * t ^ (m : ℝ) + C' * T ^ ε * t ^ (m : ℝ) := htri.trans (add_le_add h1 h2)
        _ = M' * t ^ (m : ℝ) := by dsimp only [M']; ring
    have hbound := hrem_le A hA hpos hinv t p f ψ
      (mul_nonneg hM'_nn (Real.rpow_nonneg ht.1.le _)) hp_on_t t ⟨ht.1.le, le_rfl⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc ‖remOrderOne A hA hpos hinv α p f (ψ : X) t‖
        ≤ C_rem * t ^ (2 * α) * (M' * t ^ (m : ℝ)) * ‖f‖ * ‖A ψ‖ := hbound
      _ = C_rem * M' * ‖f‖ * ‖A ψ‖ * (t ^ (2 * α) * t ^ (m : ℝ)) := by ring
      _ = C_rem * M' * ‖f‖ * ‖A ψ‖ * t ^ (2 * α + (m : ℝ)) := by rw [← Real.rpow_add ht.1]
  have hrem_o := hrem_O.trans_isLittleO
    (rpow_isLittleO_rpow_nhdsGT_zero (a := α + (m : ℝ)) (by linarith))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have hp_meas : AEStronglyMeasurable p (volume.restrict (Ioo 0 T)) :=
    (hp_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  refine (hmain_o.add hrem_o).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  rw [inner_fractionalEvolutionSol_eq_add_remOrderOne A hA hpos hinv hα hα2 f (ψ : X)
    hp_meas (fun s hs ↦ hM s (Ioo_subset_Icc_self hs)) (Ioo_subset_Icc_self ht)]
  dsimp only [p₁]; simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]; ring

end SmallTimeAsymptotics

/-! ### 2. Same-Interval Fractional Order Uniqueness Across Two Hilbert Spaces -/

section OrderUniqueness

/-- **Same-interval fractional order uniqueness**: across two Hilbert spaces $X, Y$ over
$\mathbb{k}$ with positive-definite self-adjoint operators $A, B$ having compact inverses, if
$p, q \in \mathcal{P}$ on $[0, T]$ ($T > 0$), $\psi \in \mathcal{D}(A)$, $\psi' \in
\mathcal{D}(B)$, $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$,
$\langle \psi', f' \rangle_{\mathbb{k}} \ne 0$, the fractional orders $\alpha, \beta$ both belong
to $(0, 1)$ or both belong to $(1, 2)$, and
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} =
\langle \psi', u_{q, \beta}(t) \rangle_{\mathbb{k}}$ for all $t \in (0, T)$, then
$\alpha = \beta$. -/
theorem eq_of_isInClassP_inner_fractionalEvolutionSol_eq
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse)
    (B : Y →ₗ.[𝕜] Y) (hB : IsSelfAdjoint B) (hposB : B.IsPositiveDefinite)
    (hinvB : B.HasCompactInverse)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    (f' : Y) (ψ' : B.domain) (hf'ψ' : ⟪(ψ' : Y), f'⟫_𝕜 ≠ 0)
    {α β T : ℝ} (hαβ : (α ∈ Ioo 0 1 ∧ β ∈ Ioo 0 1) ∨ (α ∈ Ioo 1 2 ∧ β ∈ Ioo 1 2))
    (hT : 0 < T) {p q : ℝ → 𝕜} (hp : IsInClassP T p) (hq : IsInClassP T q)
    (heq : ∀ t ∈ Ioo 0 T,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
        ⟪(ψ' : Y), fractionalEvolutionSol B hB hposB hinvB β f' q t⟫_𝕜) :
    α = β := by
  have hbounds : 0 < α ∧ α < 2 ∧ 0 < β ∧ β < 2 ∧ -1 < α - β ∧ α - β < 1 := by
    rcases hαβ with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rcases hbounds with ⟨hα0, hα2, hβ0, hβ2, hgt, hlt⟩
  obtain ⟨m, p₁, hp₁, ho₁⟩ :=
    inner_fractionalEvolutionSol_sub_isLittleO_of_isInClassP A hA hpos hinv hα0 hα2 hT f ψ hfψ hp
  obtain ⟨n, q₁, hq₁, ho₂⟩ :=
    inner_fractionalEvolutionSol_sub_isLittleO_of_isInClassP B hB hposB hinvB hβ0 hβ2 hT
      f' ψ' hf'ψ' hq
  have hev : (fun t ↦ (t ^ (α + (m : ℝ)) : ℝ) • p₁ +
      (⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 -
        (t ^ (α + (m : ℝ)) : ℝ) • p₁)) =ᶠ[𝓝[>] 0]
      fun t ↦ (t ^ (β + (n : ℝ)) : ℝ) • q₁ +
        (⟪(ψ' : Y), fractionalEvolutionSol B hB hposB hinvB β f' q t⟫_𝕜 -
          (t ^ (β + (n : ℝ)) : ℝ) • q₁) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    rw [add_sub_cancel, add_sub_cancel, heq t ht]
  obtain ⟨hγ, _⟩ := eq_of_rpow_smul_add_isLittleO_eq hp₁ hq₁ hev ho₁ ho₂
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · linarith [show (m : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast Nat.succ_le_of_lt hmn]
  · linarith
  · linarith [show (n : ℝ) + 1 ≤ (m : ℝ) by exact_mod_cast Nat.succ_le_of_lt hnm]

end OrderUniqueness

/-! ### 3. Fixed-Order Temporal Source Uniqueness and Full Uniqueness on Class $\mathcal{P}$ -/

section SourceUniqueness

private lemma continuousOn_memLp_two_Ioo {𝕜 : Type*} [NormedAddCommGroup 𝕜] {T : ℝ}
    {p : ℝ → 𝕜} (hp : ContinuousOn p (Icc 0 T)) :
    MemLp p 2 (volume.restrict (Ioo 0 T)) := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  exact MemLp.of_bound ((hp.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hM t (Ioo_subset_Icc_self ht))

/-- Fixed-order $L^2$ temporal source uniqueness: for $0 < \alpha < 2$, $0 < T$, $\psi \in
\mathcal{D}(A)$ with $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, and $p, q \in L^2(0, T;
\mathbb{k})$, if $\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} =
\langle \psi, u_{q, \alpha}(t) \rangle_{\mathbb{k}}$ a.e. on $(0, T)$, then $p = q$ a.e. on
$(0, T)$. -/
theorem ae_eq_of_memLp_inner_fractionalEvolutionSol_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {p q : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T)))
    (hq : MemLp q 2 (volume.restrict (Ioo 0 T)))
    (heq : (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜)
      =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f q t⟫_𝕜) :
    p =ᵐ[volume.restrict (Ioo 0 T)] q := by
  let μ := volume.restrict (Ioo 0 T)
  let r : ℝ → 𝕜 := p - q
  have hr : MemLp r 2 μ := hp.sub hq
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hr_int : IntegrableOn r (Ioo 0 T) := hr.integrable one_le_two
  let K := fractionalEvolutionKernel A hA hpos hinv α
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  have hconv_ae : ∀ {g : ℝ → 𝕜}, MemLp g 2 μ →
      ∀ᵐ t ∂μ, ∀ n : ℕ, IntegrableOn (fun s ↦ K n (t - s) • g s) (Ioo 0 t) := fun hg ↦
    ae_all_iff.mpr fun n ↦ ae_integrableOn_causalConv_of_integrableOn
      (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) T) (hg.integrable one_le_two)
  have h_obs_zero : (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f r t⟫_𝕜)
      =ᵐ[μ] 0 := by
    filter_upwards [ae_hasSum_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f hp,
      ae_hasSum_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f hq,
      ae_hasSum_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le f hr,
      hconv_ae hp, hconv_ae hq, heq] with t htp htq htr hcp hcq ht_eq
    have hsub_sum : HasSum (fun n : ℕ ↦ causalConv (K n) r t • P n f)
        (fractionalEvolutionSol A hA hpos hinv α f p t -
          fractionalEvolutionSol A hA hpos hinv α f q t) :=
      (htp.sub htq).congr_fun fun n ↦ by
        rw [← sub_smul, ← causalConv_sub_right (hcp n) (hcq n)]
    rw [htr.unique hsub_sum, inner_sub_right, ht_eq, sub_self, Pi.zero_apply]
  have hrl_self := rlDeriv_self_inner_fractionalEvolutionSol_ae A hA hpos hinv hα hα2 hT.le f ψ hr
  have hrl_zero := (rlDeriv_congr_ae hα h_obs_zero).trans (rlDeriv_zero_ae hα)
  let a : ℕ → 𝕜 := fun n ↦ ⟪(ψ : X), (lam n : 𝕜) • P n f⟫_𝕜
  have hvolt_ae : ∀ᵐ t ∂μ, ⟪(ψ : X), f⟫_𝕜 * r t = ∑' n : ℕ, causalConv (K n) r t * a n := by
    filter_upwards [hrl_self, hrl_zero] with t ht1 ht2; exact sub_eq_zero.mp (ht1.symm.trans ht2)
  obtain ⟨C₀, hC₀, hml_bd, _⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  have hdom_ae : ∀ᵐ t ∂μ, IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * ‖r s‖) (Ioo 0 t) :=
    ae_integrableOn_causalConv_of_integrableOn
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))) hr_int.norm
  let φ' : ℝ → ℝ := (Ioo 0 T).indicator fun s ↦ ‖r s‖
  have hφ'_loc : LocallyIntegrableOn φ' (Ico 0 T) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hr_int.norm).locallyIntegrable
      |>.locallyIntegrableOn _
  have hφ'_nn : 0 ≤ᵐ[volume.restrict (Ico 0 T)] φ' :=
    Eventually.of_forall fun t ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) t
  let c₀ : ℝ := ‖⟪(ψ : X), f⟫_𝕜‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr hfψ
  let w : ℝ := c₀⁻¹ * (C₀ * ‖f‖ * ‖A ψ‖)
  have hw_nn : 0 ≤ w := by positivity
  have ha_sum := LinearPMap.summable_norm_inner_smul_compactInverseEigProj A hA hpos hinv ψ f
  have ha_le := LinearPMap.tsum_norm_inner_smul_compactInverseEigProj_le A hA hpos hinv ψ f
  have hstep : ∀ᵐ t ∂volume.restrict (Ico 0 T),
      φ' t ≤ (0 : ℝ) + w * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * φ' s := by
    rw [← restrict_Ioo_eq_restrict_Ico]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hvolt_ae, hdom_ae] with t ht hv hdom
    rw [zero_add]
    let I_t : ℝ := ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖r s‖
    have hI_nn : 0 ≤ I_t := setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (norm_nonneg _)
    have hterm_le : ∀ n : ℕ, ‖causalConv (K n) r t * a n‖ ≤ (C₀ * I_t) * ‖a n‖ := fun n ↦ by
      have hc_le : ‖causalConv (K n) r t‖ ≤ C₀ * I_t := by
        rw [causalConv_def]
        refine (norm_integral_le_of_norm_le (hdom.const_mul C₀) ?_).trans_eq
          (integral_const_mul C₀ _)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_smul, Real.norm_eq_abs]
        have hts : 0 ≤ (t - s) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
        have hml := hml_bd (lam n * (t - s) ^ α)
          (mul_nonneg (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
        rw [show -(lam n * (t - s) ^ α) = -lam n * (t - s) ^ α by ring] at hml
        have hk_le : |K n (t - s)| ≤ C₀ * (t - s) ^ (α - 1) := by
          dsimp only [K]
          rw [fractionalEvolutionKernel_def, abs_mul, abs_of_nonneg hts, mul_comm C₀]
          exact mul_le_mul_of_nonneg_left hml hts
        exact (mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
    have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha_sum.mul_left _)
    have htsum_le : ‖∑' n : ℕ, causalConv (K n) r t * a n‖ ≤ (C₀ * ‖f‖ * ‖A ψ‖) * I_t := calc
      ‖∑' n : ℕ, causalConv (K n) r t * a n‖
        ≤ ∑' n : ℕ, ‖causalConv (K n) r t * a n‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (C₀ * I_t) * ‖a n‖ := hsum_norm.tsum_le_tsum hterm_le (ha_sum.mul_left _)
      _ = (C₀ * I_t) * ∑' n : ℕ, ‖a n‖ := tsum_mul_left
      _ ≤ (C₀ * I_t) * (‖f‖ * ‖A ψ‖) :=
        mul_le_mul_of_nonneg_left ha_le (mul_nonneg hC₀.le hI_nn)
      _ = (C₀ * ‖f‖ * ‖A ψ‖) * I_t := by ring
    have hc_norm : c₀ * ‖r t‖ ≤ (C₀ * ‖f‖ * ‖A ψ‖) * I_t := by
      have h1 : c₀ * ‖r t‖ = ‖⟪(ψ : X), f⟫_𝕜 * r t‖ := (norm_mul _ _).symm
      rw [h1, hv]; exact htsum_le
    have hr_le : ‖r t‖ ≤ w * I_t := by
      have hdiv := mul_le_mul_of_nonneg_left hc_norm (inv_nonneg.mpr hc₀_pos.le)
      rwa [inv_mul_cancel_left₀ hc₀_pos.ne', ← mul_assoc] at hdiv
    have hint_eq : I_t = ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * φ' s := by
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [φ']; rw [indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans ht.2⟩]
    dsimp only [φ']; rw [indicator_of_mem ht, ← hint_eq]; exact hr_le
  have hgron := ae_fractional_gronwall_Ico hα
    ((locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn (Ico 0 T))
    hφ'_loc (Eventually.of_forall fun _ ↦ le_rfl) hφ'_nn (fun _ _ ↦ hw_nn)
    (fun _ _ _ _ _ ↦ le_rfl) hstep
  rw [← restrict_Ioo_eq_restrict_Ico] at hgron
  filter_upwards [hgron, ae_restrict_mem measurableSet_Ioo] with t ht htmem
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero, φ',
    indicator_of_mem htmem] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)

/-- Fixed-order continuous temporal source uniqueness: for $0 < \alpha < 2$, $0 < T$,
$\psi \in \mathcal{D}(A)$ with $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, and
$p, q \in C([0, T]; \mathbb{k})$, if $\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} =
\langle \psi, u_{q, \alpha}(t) \rangle_{\mathbb{k}}$ for all $t \in (0, T)$, then $p(t) = q(t)$
for all $t \in [0, T]$. -/
theorem eqOn_of_continuousOn_inner_fractionalEvolutionSol_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {p q : ℝ → 𝕜} (hp : ContinuousOn p (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (heq : ∀ t ∈ Ioo 0 T,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
        ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f q t⟫_𝕜) :
    EqOn p q (Icc 0 T) := by
  have hae := ae_eq_of_memLp_inner_fractionalEvolutionSol_eq A hA hpos hinv hα hα2 hT f ψ hfψ
    (continuousOn_memLp_two_Ioo hp) (continuousOn_memLp_two_Ioo hq)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact heq t ht)
  have hae_icc : p =ᵐ[volume.restrict (Icc 0 T)] q := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae_icc hp hq

/-- **Joint Same-Interval Order and Temporal Source Uniqueness on $[0, T]$**.
For a positive-definite self-adjoint operator $A$ with compact inverse, $T > 0$,
$\psi \in \mathcal{D}(A)$ with $\langle \psi, f \rangle_{\mathbb{k}} \ne 0$, $p, q \in
\mathcal{P}$, and $\alpha, \beta$ both in $(0, 1)$ or both in $(1, 2)$, equality of the
observations $\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} =
\langle \psi, u_{q, \beta}(t) \rangle_{\mathbb{k}}$ on $(0, T)$ implies $\alpha = \beta$ and
$p(t) = q(t)$ for all $t \in [0, T]$. -/
theorem uniq_of_isInClassP_inner_fractionalEvolutionSol_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {α β T : ℝ} (hαβ : (α ∈ Ioo 0 1 ∧ β ∈ Ioo 0 1) ∨ (α ∈ Ioo 1 2 ∧ β ∈ Ioo 1 2))
    (hT : 0 < T) {p q : ℝ → 𝕜} (hp : IsInClassP T p) (hq : IsInClassP T q)
    (heq : ∀ t ∈ Ioo 0 T,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
        ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β f q t⟫_𝕜) :
    α = β ∧ ∀ t ∈ Icc 0 T, p t = q t := by
  have hα_eq : α = β := eq_of_isInClassP_inner_fractionalEvolutionSol_eq
    A hA hpos hinv A hA hpos hinv f ψ hfψ f ψ hfψ hαβ hT hp hq heq
  subst hα_eq
  have hbounds : 0 < α ∧ α < 2 := by
    rcases hαβ with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> exact ⟨by linarith, by linarith⟩
  exact ⟨rfl, fun t ht ↦ eqOn_of_continuousOn_inner_fractionalEvolutionSol_eq A hA hpos hinv
    hbounds.1 hbounds.2 hT f ψ hfψ (isInClassP_iff.mp hp).1 (isInClassP_iff.mp hq).1 heq ht⟩

/-- Open-interval specialization of `uniq_of_isInClassP_inner_fractionalEvolutionSol_eq`
concluding $\alpha = \beta$ and $p(t) = q(t)$ for all $t \in (0, T)$. -/
theorem uniq_on_Ioo_of_isInClassP_inner_fractionalEvolutionSol_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) (f : X) (ψ : A.domain) (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0)
    {α β T : ℝ} (hαβ : (α ∈ Ioo 0 1 ∧ β ∈ Ioo 0 1) ∨ (α ∈ Ioo 1 2 ∧ β ∈ Ioo 1 2))
    (hT : 0 < T) {p q : ℝ → 𝕜} (hp : IsInClassP T p) (hq : IsInClassP T q)
    (heq : ∀ t ∈ Ioo 0 T,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
        ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β f q t⟫_𝕜) :
    α = β ∧ ∀ t ∈ Ioo 0 T, p t = q t := by
  obtain ⟨hα_eq, hpq⟩ := uniq_of_isInClassP_inner_fractionalEvolutionSol_eq
    A hA hpos hinv f ψ hfψ hαβ hT hp hq heq
  exact ⟨hα_eq, fun t ht ↦ hpq t (Ioo_subset_Icc_self ht)⟩

end SourceUniqueness

/-! ### 4. Single-Mode Counterexample Without the Same-Interval Hypothesis -/

section CrossIntervalCounterexample

private lemma harmonicMulOp_e0_mem_and_apply :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let A := LinearPMap.harmonicMulOp
    let e₀ : X := lp.single 2 0 (1 : ℝ)
    ∃ he₀ : e₀ ∈ A.domain,
      A ⟨e₀, he₀⟩ = (1 : ℝ) • e₀ ∧ ⟪e₀, e₀⟫_ℝ = 1 ∧ e₀ ≠ 0 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_dom : e₀ ∈ LinearPMap.harmonicMulOp.domain := by
    rw [LinearPMap.harmonicMulOp_domain, LinearPMap.mem_harmonicMulDomain_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [lp.single_apply, Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hk), mul_zero,
      zero_pow two_ne_zero]
  have hAe₀ : LinearPMap.harmonicMulOp ⟨e₀, he₀_dom⟩ = (1 : ℝ) • e₀ := by
    ext k; rw [LinearPMap.harmonicMulOp_apply, one_smul]
    by_cases hk : k = 0 <;> simp [e₀, hk, lp.single_apply]
  have hinner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, lp.norm_single (by norm_num), norm_one, one_pow]
  have hne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := hinner; rw [h0, inner_zero_left] at h1; exact zero_ne_one h1
  exact ⟨he₀_dom, hAe₀, hinner, hne⟩

/-- Closed-form single-mode counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ with the unbounded
operator `LinearPMap.harmonicMulOp`: for $T = 1$, $f = \psi = e_0 \in \mathcal{D}(A)$ with
$\langle \psi, e_0 \rangle_{\mathbb{R}} = 1 \ne 0$, $\alpha = 1 / 2 \in (0, 1)$, and
$\beta = 3 / 2 \in (1, 2)$, there exist $p, q \in \mathcal{P}$ such that
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{R}} =
\langle \psi, u_{q, \beta}(t) \rangle_{\mathbb{R}}$ for all $t \in (0, 1)$, yet
$\alpha \ne \beta$ and $p(t) \ne q(t)$ for some $t \in (0, 1)$. -/
theorem thm1_part2_false_without_same_interval :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let A := LinearPMap.harmonicMulOp
    let hA := LinearPMap.isSelfAdjoint_harmonicMulOp
    let hpos := LinearPMap.isPositiveDefinite_harmonicMulOp
    let hinv := LinearPMap.hasCompactInverse_harmonicMulOp
    let T : ℝ := 1
    let α : ℝ := 1 / 2
    let β : ℝ := 3 / 2
    let e₀ : X := lp.single 2 0 (1 : ℝ)
    IsSelfAdjoint A ∧ A.IsPositiveDefinite ∧ A.HasCompactInverse ∧ A.domain ≠ ⊤ ∧
      0 < T ∧ α ∈ Ioo 0 1 ∧ β ∈ Ioo 1 2 ∧
      ∃ (he₀ : e₀ ∈ A.domain) (p q : ℝ → ℝ),
        let ψ : A.domain := ⟨e₀, he₀⟩
        ⟪(ψ : X), e₀⟫_ℝ ≠ 0 ∧ IsInClassP T p ∧ IsInClassP T q ∧
        (∀ t ∈ Ioo 0 T,
          ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α e₀ p t⟫_ℝ =
            ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β e₀ q t⟫_ℝ) ∧
        α ≠ β ∧ ∃ t ∈ Ioo 0 T, p t ≠ q t := by
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  let A := LinearPMap.harmonicMulOp
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_harmonicMulOp
  have hpos : A.IsPositiveDefinite := LinearPMap.isPositiveDefinite_harmonicMulOp
  have hinv : A.HasCompactInverse := LinearPMap.hasCompactInverse_harmonicMulOp
  obtain ⟨he₀_dom, hAe₀, he₀_inner, he₀_ne⟩ := harmonicMulOp_e0_mem_and_apply
  let e₀ : X := lp.single 2 0 (1 : ℝ)
  let ψ : A.domain := ⟨e₀, he₀_dom⟩
  obtain ⟨n₀, hn₀⟩ := LinearPMap.compactInverseEigvalSet_subset_range A hA hpos hinv
    ((LinearPMap.mem_compactInverseEigvalSet_iff A 1).mpr ⟨ψ, he₀_ne, hAe₀⟩)
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  have hPn₀ : P n₀ e₀ = e₀ :=
    (LinearPMap.compactInverseEigProj_apply_eq_self_iff A hA hpos hinv n₀ e₀).mpr
      ⟨he₀_dom, by rw [hn₀]; exact hAe₀⟩
  have hPn_ne : ∀ n ≠ n₀, P n e₀ = 0 := fun n hn ↦ by
    rw [← hPn₀]; exact LinearPMap.compactInverseEigProj_apply_of_ne A hA hpos hinv hn e₀
  let p : ℝ → ℝ := fun t ↦ t
  let g : ℝ → ℝ := fun t ↦
    t ^ (3 / 2 : ℝ) * Real.mittagLeffler (1 / 2) (5 / 2) (-(t ^ (1 / 2 : ℝ)))
  let h : ℝ → ℝ := fun t ↦ Real.mittagLeffler (1 / 2) 1 (-(t ^ (1 / 2 : ℝ)))
  let q : ℝ → ℝ := fun t ↦ h t + g t
  have hrpow_half_cont : Continuous (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have hg_cont : Continuous g :=
    (Real.continuous_rpow_const (by norm_num)).mul
      ((Real.contDiff_mittagLeffler (by norm_num) (5 / 2)).continuous.comp hrpow_half_cont.neg)
  have hh_cont : Continuous h :=
    (Real.contDiff_mittagLeffler (by norm_num) 1).continuous.comp hrpow_half_cont.neg
  have hq_cont : Continuous q := hh_cont.add hg_cont
  have hp_classP : IsInClassP (1 : ℝ) p := (isInClassPTilde_coe (𝕜 := ℝ) 1).isInClassP
  have hq_classP : IsInClassP (1 : ℝ) q := by
    let φ : ℝ → ℝ := fun t ↦
      -Real.mittagLeffler (1 / 2) (3 / 2) (-(t ^ (1 / 2 : ℝ))) +
        t * Real.mittagLeffler (1 / 2) (5 / 2) (-(t ^ (1 / 2 : ℝ)))
    have hφ_cont : Continuous φ :=
      ((Real.contDiff_mittagLeffler (by norm_num) (3 / 2)).continuous.comp
        hrpow_half_cont.neg).neg.add
        (continuous_id.mul ((Real.contDiff_mittagLeffler (by norm_num) (5 / 2)).continuous.comp
          hrpow_half_cont.neg))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hφ_cont.continuousOn
    rw [isInClassP_iff]
    refine ⟨hq_cont.continuousOn, max B 1, 0, 1 / 2, 1 / 2, 1,
      lt_of_lt_of_le zero_lt_one (le_max_right B 1), by norm_num, by norm_num, by norm_num,
      one_ne_zero, fun t ht ↦ ?_⟩
    have hh_sub : h t - 1 =
        -(t ^ (1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) (3 / 2) (-(t ^ (1 / 2 : ℝ))) := by
      have hrec := Real.mittagLeffler_sub_inv_Gamma (by norm_num : (0 : ℝ) < 1 / 2) 1
        (-(t ^ (1 / 2 : ℝ)))
      rwa [Real.Gamma_one, inv_one, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hrec
    have ht_split : t ^ (3 / 2 : ℝ) = t ^ (1 / 2 : ℝ) * t := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [Real.zero_rpow]
      · rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add ht_pos, Real.rpow_one]
    simp only [RCLike.ofReal_real_eq_id, id_eq, pow_zero, mul_one]
    have hq_sub : q t - 1 = t ^ (1 / 2 : ℝ) * φ t := by
      dsimp only [q, g, φ]; rw [ht_split]; linear_combination hh_sub
    rw [hq_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1 _),
      mul_comm (t ^ (1 / 2 : ℝ))]
    have hφ_le : |φ t| ≤ max B 1 := by
      rw [← Real.norm_eq_abs]; exact (hB t ht).trans (le_max_left B 1)
    exact mul_le_mul_of_nonneg_right hφ_le (Real.rpow_nonneg ht.1 _)
  have hobs_p : ∀ t ∈ Ioo (0 : ℝ) 1,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv (1 / 2) e₀ p t⟫_ℝ = g t := fun t ht ↦ by
    have hsol_single : fractionalEvolutionSol A hA hpos hinv (1 / 2) e₀ p t =
        causalConv (fractionalEvolutionKernel A hA hpos hinv (1 / 2) n₀) p t • e₀ := by
      rw [fractionalEvolutionSol_def, tsum_eq_single n₀]
      · rw [hPn₀]
      · intro n hn; rw [hPn_ne n hn, smul_zero]
    rw [hsol_single, real_inner_smul_right, show (ψ : X) = e₀ from rfl, he₀_inner, mul_one,
      causalConv_comm_real]
    let k₁ : ℝ → ℝ := fun u ↦
      u ^ (1 / 2 - 1 : ℝ) * Real.mittagLeffler (1 / 2) (1 / 2) ((-1 : ℝ) * u ^ (1 / 2 : ℝ))
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    have hconv_eq : causalConv p (fractionalEvolutionKernel A hA hpos hinv (1 / 2) n₀) t =
        causalConv (fun u : ℝ ↦ u ^ ((2 : ℝ) - 1) / Real.Gamma 2) k₁ t :=
      causalConv_congr
        (fun u _ ↦ by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hG2, div_one])
        (fun _ _ ↦ by simp only [fractionalEvolutionKernel_def, hn₀, k₁])
    rw [hconv_eq, causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
    have hrl := Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (-1) ht.1
    dsimp only [k₁, g]; rw [hrl]
    congr 1; · norm_num
    · congr 1 <;> ring
  have hobs_q : ∀ t ∈ Ioo (0 : ℝ) 1,
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv (3 / 2) e₀ q t⟫_ℝ = g t := by
    let u₂ : ℝ → X := fun t ↦ g t • e₀
    let v : ℝ → X := fun t ↦ h t • e₀
    have hv_cont : Continuous v := hh_cont.smul continuous_const
    have hu₂_cont : Continuous u₂ := hg_cont.smul continuous_const
    have hv_lp2 := continuousOn_memLp_two_Ioo (T := 1) hv_cont.continuousOn
    have hu₂_lp2 := continuousOn_memLp_two_Ioo (T := 1) hu₂_cont.continuousOn
    have hq_lp2 := continuousOn_memLp_two_Ioo (T := 1) hq_cont.continuousOn
    have hu₂_rl : u₂ =ᵐ[volume.restrict (Ioo 0 1)] riemannLiouvilleIntegral (3 / 2) 0 v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
      have hh_int : RiemannLiouvilleIntegrable (3 / 2) 0 h t :=
        ContinuousOn.riemannLiouvilleIntegrable (by norm_num) hh_cont.continuousOn
      have hcomm : riemannLiouvilleIntegral (3 / 2) 0 v t =
          (riemannLiouvilleIntegral (3 / 2) 0 h t) • e₀ := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
        change (∫ s in Ioo 0 t, ((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) • L (h s)) =
          L (∫ s in Ioo 0 t, ((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) • h s)
        have h1 : (fun s ↦ ((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) • L (h s)) =
            fun s ↦ L (((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) • h s) :=
          funext fun s ↦ (L.map_smul _ _).symm
        rw [h1]; exact L.integral_comp_comm hh_int
      have hcongr : riemannLiouvilleIntegral (3 / 2) 0 h t =
          riemannLiouvilleIntegral (3 / 2) 0
            (fun s ↦ s ^ ((1 : ℝ) - 1) *
              Real.mittagLeffler (1 / 2) 1 ((-1 : ℝ) * s ^ (1 / 2 : ℝ))) t :=
        riemannLiouvilleIntegral_congr fun s _ ↦ by
          simp only [h, sub_self, Real.rpow_zero, one_mul, neg_one_mul]
      have hrl := Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3 / 2)
        (by norm_num : (0 : ℝ) < 1) (-1) ht.1
      rw [hcomm, hcongr, hrl]; dsimp only [u₂, g]
      congr 1; congr 1
      · norm_num
      · congr 1 <;> ring
    have hu₂_sob : MemRLSobolev (3 / 2) 1 u₂ := ⟨v, hv_lp2, hu₂_rl⟩
    have hu₂_deriv : rlDeriv (3 / 2) 1 u₂ =ᵐ[volume.restrict (Ioo 0 1)] v :=
      (rlDeriv_eq_iff_ae (by norm_num) hu₂_sob hv_lp2).mpr hu₂_rl
    have hu₂_sol : IsFractionalEvolutionSol A (3 / 2) 1 e₀ q u₂ := by
      rw [isFractionalEvolutionSol_iff_of_normedSpace]
      refine ⟨hu₂_sob, u₂, hu₂_lp2, Eventually.of_forall fun t ↦
        ⟨A.domain.smul_mem (g t) he₀_dom, ?_⟩, ?_⟩
      · have hsub : (⟨u₂ t, A.domain.smul_mem (g t) he₀_dom⟩ : A.domain) = g t • ψ := rfl
        rw [hsub, A.map_smul, hAe₀, one_smul]
      · filter_upwards [hu₂_deriv] with t ht
        rw [ht]; dsimp only [u₂, v, q]; rw [add_smul]; abel
    have hsol_q := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) zero_le_one e₀ hq_lp2
    have hae_icc : u₂ =ᵐ[volume.restrict (Icc 0 1)]
        fractionalEvolutionSol A hA hpos hinv (3 / 2) e₀ q := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact eq_ae_of_isFractionalEvolutionSol hA hpos hinv (by norm_num) hu₂_sol hsol_q
    have hcont_q_sol := continuousOn_fractionalEvolutionSol A hA hpos hinv
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) zero_le_one e₀
      hq_cont.continuousOn
    have heq_u := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae_icc
      hu₂_cont.continuousOn hcont_q_sol
    intro t ht
    rw [← heq_u (Ioo_subset_Icc_self ht)]
    dsimp only [u₂]
    rw [real_inner_smul_right, show (ψ : X) = e₀ from rfl, he₀_inner, mul_one]
  have hpq_ne : ∃ t ∈ Ioo (0 : ℝ) 1, p t ≠ q t := by
    by_contra! hall
    have hae : p =ᵐ[volume.restrict (Icc 0 1)] q := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hall t ht
    have heq0 := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae
      continuous_id.continuousOn hq_cont.continuousOn ⟨le_rfl, zero_le_one⟩
    have hp0 : p 0 = 0 := rfl
    have hq0 : q 0 = 1 := by
      simp [q, h, g, Real.zero_rpow, Real.mittagLeffler_zero, Real.Gamma_one]
    linarith
  refine ⟨hA, hpos, hinv, LinearPMap.harmonicMulOp_domain_ne_top, zero_lt_one,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, he₀_dom, p, q, ?_,
    hp_classP, hq_classP, fun t ht ↦ (hobs_p t ht).trans (hobs_q t ht).symm,
    by norm_num, hpq_ne⟩
  rw [show (ψ : X) = e₀ from rfl, he₀_inner]; exact one_ne_zero

end CrossIntervalCounterexample

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness on `LinearPMap.harmonicMulOp` -/

section Witness

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$ with the genuinely unbounded operator `LinearPMap.harmonicMulOp`,
$T = 1$, $f = \psi = e_0 \in \mathcal{D}(A)$, and $p(t) = 1 + t^2 \in \mathcal{P}$, verifying
simultaneous satisfiability and nontrivial observations across both admissible order regimes
$\alpha_1 = 1 / 2 \in (0, 1)$ and $\alpha_2 = 3 / 2 \in (1, 2)$. -/
theorem harmonicMulOp_isInClassP_thm1_witness :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let A := LinearPMap.harmonicMulOp
    let hA := LinearPMap.isSelfAdjoint_harmonicMulOp
    let hpos := LinearPMap.isPositiveDefinite_harmonicMulOp
    let hinv := LinearPMap.hasCompactInverse_harmonicMulOp
    let T : ℝ := 1
    let α₁ : ℝ := 1 / 2
    let α₂ : ℝ := 3 / 2
    let e₀ : X := lp.single 2 0 (1 : ℝ)
    let p : ℝ → ℝ := fun t ↦ 1 + t ^ 2
    IsSelfAdjoint A ∧ A.IsPositiveDefinite ∧ A.HasCompactInverse ∧ A.domain ≠ ⊤ ∧
      0 < T ∧ α₁ ∈ Ioo 0 1 ∧ α₂ ∈ Ioo 1 2 ∧ IsInClassP T p ∧
      ∃ he₀ : e₀ ∈ A.domain,
        let ψ : A.domain := ⟨e₀, he₀⟩
        ⟪(ψ : X), e₀⟫_ℝ ≠ 0 ∧
        (∃ t ∈ Ioo 0 T,
          ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α₁ e₀ p t⟫_ℝ ≠ 0) ∧
        (∃ t ∈ Ioo 0 T,
          ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α₂ e₀ p t⟫_ℝ ≠ 0) ∧
        (∀ (β : ℝ) (q : ℝ → ℝ), β ∈ Ioo 0 1 → IsInClassP T q →
          (∀ t ∈ Ioo 0 T,
            ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α₁ e₀ p t⟫_ℝ =
              ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β e₀ q t⟫_ℝ) →
          α₁ = β ∧ ∀ t ∈ Icc 0 T, p t = q t) ∧
        (∀ (β : ℝ) (q : ℝ → ℝ), β ∈ Ioo 1 2 → IsInClassP T q →
          (∀ t ∈ Ioo 0 T,
            ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α₂ e₀ p t⟫_ℝ =
              ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β e₀ q t⟫_ℝ) →
          α₂ = β ∧ ∀ t ∈ Icc 0 T, p t = q t) := by
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  let A := LinearPMap.harmonicMulOp
  have hA : IsSelfAdjoint A := LinearPMap.isSelfAdjoint_harmonicMulOp
  have hpos : A.IsPositiveDefinite := LinearPMap.isPositiveDefinite_harmonicMulOp
  have hinv : A.HasCompactInverse := LinearPMap.hasCompactInverse_harmonicMulOp
  obtain ⟨he₀_dom, _, he₀_inner, _⟩ := harmonicMulOp_e0_mem_and_apply
  let e₀ : X := lp.single 2 0 (1 : ℝ)
  let ψ : A.domain := ⟨e₀, he₀_dom⟩
  have hfψ : ⟪(ψ : X), e₀⟫_ℝ ≠ 0 := by
    rw [show (ψ : X) = e₀ from rfl, he₀_inner]; exact one_ne_zero
  let p : ℝ → ℝ := fun t ↦ 1 + t ^ 2
  have hp : IsInClassP (1 : ℝ) p := (isInClassPTilde_one_add_sq (𝕜 := ℝ) 1).isInClassP
  have hnontriv : ∀ {α : ℝ}, 0 < α → α < 2 →
      ∃ t ∈ Ioo (0 : ℝ) 1,
        ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α e₀ p t⟫_ℝ ≠ 0 := by
    intro α hα hα2
    by_contra! hall
    have hzero_sol : ∀ t ∈ Ioo (0 : ℝ) 1,
        ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α e₀ p t⟫_ℝ =
          ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α e₀ (0 : ℝ → ℝ) t⟫_ℝ := fun t ht ↦ by
      rw [hall t ht, fractionalEvolutionSol_def]; simp [causalConv_zero_right]
    have hp0_eq := eqOn_of_continuousOn_inner_fractionalEvolutionSol_eq A hA hpos hinv
      hα hα2 zero_lt_one e₀ ψ hfψ (isInClassP_iff.mp hp).1 continuousOn_const hzero_sol
      ⟨le_rfl, zero_le_one⟩
    change (1 : ℝ) + 0 ^ 2 = 0 at hp0_eq
    norm_num at hp0_eq
  refine ⟨hA, hpos, hinv, LinearPMap.harmonicMulOp_domain_ne_top, zero_lt_one,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hp, he₀_dom, hfψ,
    hnontriv (by norm_num) (by norm_num), hnontriv (by norm_num) (by norm_num),
    fun β q hβ hq heq ↦ uniq_of_isInClassP_inner_fractionalEvolutionSol_eq
      A hA hpos hinv e₀ ψ hfψ (Or.inl ⟨⟨by norm_num, by norm_num⟩, hβ⟩) zero_lt_one hp hq heq,
    fun β q hβ hq heq ↦ uniq_of_isInClassP_inner_fractionalEvolutionSol_eq
      A hA hpos hinv e₀ ψ hfψ (Or.inr ⟨⟨by norm_num, by norm_num⟩, hβ⟩) zero_lt_one hp hq heq⟩

end Witness

end Papers.arxiv_2606_31113
