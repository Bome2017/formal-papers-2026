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

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Papers.arxiv_2606_31113.InverseProblemTwo

/-!
# Cross-Interval Fractional Order Identification and Necessity of Second-Order Pairing

Formalizes cross-interval fractional order identification for the narrower admissible source class
$\widetilde{\mathcal{P}}$ across arbitrary Hilbert spaces and positive-definite self-adjoint
operators with compact inverses for $0 < \alpha, \beta < 2$, same-operator source recovery, a
four-mode counterexample on `LinearPMap.harmonicMulOp` proving necessity of
$\langle A\psi, f \rangle_{\mathbb{k}} \neq 0$, and an intended-domain non-vacuity witness.

## Main declarations

- `inner_fractionalEvolutionSol_sub_two_term_isLittleO_of_isInClassPTilde`: two-term small-time
  expansion $\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} = t^{\alpha + m} p_1 +
  t^{2\alpha + m} p_2 + o(t^{2\alpha + m})$ with $p_1, p_2 \neq 0$.
- `eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq`,
  `eq_of_isInClassPTilde_mem_Ioo_union_inner_fractionalEvolutionSol_eq`,
  `uniq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq`: repaired cross-interval order
  identification across $X, Y$ for $0 < \alpha, \beta < 2$, specialization to $(0, 1) \cup (1, 2)$,
  and same-operator temporal source recovery ($p = q$ on $[0, T]$).
- `thm11_false_without_inner_apply_ne_zero`, `harmonicMulOp_isInClassPTilde_thm11_witness`:
  four-mode counterexample when $\langle A\psi, f \rangle_{\mathbb{R}} = 0$ and joint witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31113`, lines 287--303 and
Section `\ref{sec3}`, lines 862--913):
- Lines 863--896: `inner_fractionalEvolutionSol_sub_two_term_isLittleO_of_isInClassPTilde`.
- `\ref{thm11}` (lines 287--297, 898--913, repaired with $\langle A\psi, f \rangle_{\mathbb{k}},
  \langle B\psi', f' \rangle_{\mathbb{k}} \neq 0$ for $0 < \alpha, \beta < 2$ across $X, Y$):
  `eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq`,
  `eq_of_isInClassPTilde_mem_Ioo_union_inner_fractionalEvolutionSol_eq`,
  `uniq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq`.

## Formalization notes

- Theorem `\ref{thm11}` (`main.tex`, lines 287--297) omits
  $(f, A\psi)_X \neq 0$ and $(\widetilde{f}, \widetilde{A}\widetilde{\psi})_X \neq 0$, used
  implicitly on line 898 ($p_2, q_2 \neq 0$ in Lemma `\ref{gamma1,2,3,4}`). Without them,
  uniqueness fails even for $\widetilde{A} = A = \mathrm{LinearPMap.harmonicMulOp}$ on
  $\ell^2(\mathbb{N}, \mathbb{R})$ with $\alpha = 1/2 \in (0, 1)$ and $\beta = 3/2 \in (1, 2)$
  (`thm11_false_without_inner_apply_ne_zero`). Adding $\langle A\psi, f \rangle_{\mathbb{k}} \neq
  0$ and $\langle B\psi', f' \rangle_{\mathbb{k}} \neq 0$ restores uniqueness for all
  $0 < \alpha, \beta < 2$ (`eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq`).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2606_31113

/-! ### 1. Two-Term Small-Time Asymptotics for $p \in \widetilde{\mathcal{P}}$ -/

section TwoTermAsymptotics

private lemma rpow_isLittleO_rpow_nhdsGT {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ t ^ b) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ a := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact fun h ↦ absurd h (Real.rpow_pos_of_pos ht _).ne'
  · have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ (b - a)) (Ioi 0) 0 :=
      (Real.continuous_rpow_const (sub_pos.mpr hab).le).continuousWithinAt
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hab).ne'] using hcont.tendsto
    exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
                          rw [← Real.rpow_sub ht])

private lemma riemannLiouvilleIntegral_sub_monomial_isBigO {𝕜 : Type*} [RCLike 𝕜]
    {T β C a : ℝ} {m : ℕ} {p : ℝ → 𝕜} {p₀ : 𝕜} (hT : 0 < T) (hβ : 0 < β) (ha : 0 < a)
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hbd : ∀ s ∈ Icc 0 T, ‖p s - p₀ * (s : 𝕜) ^ m‖ ≤ C * s ^ a) :
    (fun t ↦ riemannLiouvilleIntegral β 0 p t -
      (Real.Gamma ((m : ℝ) + 1) / Real.Gamma (β + (m : ℝ) + 1) * t ^ (β + (m : ℝ)) : ℝ) • p₀)
      =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (β + a) := by
  let q : ℝ → 𝕜 := fun s ↦ p₀ * (s : 𝕜) ^ m
  have hq_cont : ContinuousOn q (Icc 0 T) :=
    continuousOn_const.mul (RCLike.continuous_ofReal.continuousOn.pow m)
  refine IsBigO.of_bound (|C| / Real.Gamma (β + 1)) ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have hp_int := ContinuousOn.riemannLiouvilleIntegrable hβ
    (hp_cont.mono (Icc_subset_Icc_right ht.2.le))
  have hq_int := ContinuousOn.riemannLiouvilleIntegrable hβ
    (hq_cont.mono (Icc_subset_Icc_right ht.2.le))
  have hq_eq : riemannLiouvilleIntegral β 0 q t =
      (Real.Gamma ((m : ℝ) + 1) / Real.Gamma (β + (m : ℝ) + 1) * t ^ (β + (m : ℝ)) : ℝ) • p₀ := by
    have h1 : riemannLiouvilleIntegral β 0 q t =
        riemannLiouvilleIntegral β 0 (fun s ↦ ((s - 0) ^ (m : ℝ)) • p₀) t :=
      riemannLiouvilleIntegral_congr fun _ _ ↦ by
        simp [q, Real.rpow_natCast, RCLike.real_smul_eq_coe_mul, mul_comm]
    have h2 : riemannLiouvilleIntegral β 0 (fun s ↦ ((s - 0) ^ (m : ℝ)) • p₀) t =
        (riemannLiouvilleIntegral β 0 (fun s : ℝ ↦ (s - 0) ^ (m : ℝ)) t) • p₀ := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul_const]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_smul, smul_eq_mul]
    rw [h1, h2, riemannLiouvilleIntegral_sub_rpow hβ
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)) ht.1, sub_zero]
  rw [← hq_eq, ← riemannLiouvilleIntegral_sub hp_int hq_int]
  have hdiff_bd : ∀ s ∈ Ioo 0 t, ‖(p - q) s‖ ≤ |C| * t ^ a := fun s hs ↦
    (hbd s ⟨hs.1.le, (hs.2.trans ht.2).le⟩).trans (mul_le_mul (le_abs_self C)
      (Real.rpow_le_rpow hs.1.le hs.2.le ha.le) (Real.rpow_nonneg hs.1.le a) (abs_nonneg C))
  have hrl := norm_riemannLiouvilleIntegral_le hβ ht.1.le hdiff_bd
  rw [sub_zero] at hrl; rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  have ht_pow : t ^ a * t ^ β = t ^ (β + a) := by rw [← Real.rpow_add ht.1, add_comm]
  exact hrl.trans_eq (by rw [← ht_pow]; ring)

/-- Two-term small-time asymptotic expansion of
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}}$ for $p \in \widetilde{\mathcal{P}}$,
$\psi \in \mathcal{D}(A^2)$, $\langle \psi, f \rangle_{\mathbb{k}} \neq 0$, and
$\langle A\psi, f \rangle_{\mathbb{k}} \neq 0$ ($0 < \alpha < 2$, $0 < T$): there exist
$m \in \mathbb{N}$ and nonzero scalars $p_1, p_2 \in \mathbb{k}$ with
$\langle \psi, u_{p, \alpha}(t) \rangle_{\mathbb{k}} = t^{\alpha + m} p_1 +
t^{2\alpha + m} p_2 + o(t^{2\alpha + m})$ as $t \to 0^+$. -/
theorem inner_fractionalEvolutionSol_sub_two_term_isLittleO_of_isInClassPTilde
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hψ₂ : A ψ ∈ A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) (hAfψ : ⟪A ψ, f⟫_𝕜 ≠ 0) {p : ℝ → 𝕜} (hp : IsInClassPTilde T p) :
    ∃ (m : ℕ) (p₁ p₂ : 𝕜), p₁ ≠ 0 ∧ p₂ ≠ 0 ∧
      (fun t ↦ ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 -
        ((t ^ (α + (m : ℝ)) : ℝ) • p₁ + (t ^ (2 * α + (m : ℝ)) : ℝ) • p₂))
        =o[𝓝[>] 0] fun t : ℝ ↦ t ^ (2 * α + (m : ℝ)) := by
  rcases isInClassPTilde_iff.mp hp with ⟨hp_cont, C, m, a, p₀, hC, ha, hma, hp₀, hbd⟩
  let c₁ : ℝ := Real.Gamma ((m : ℝ) + 1) / Real.Gamma (α + (m : ℝ) + 1)
  let c₂ : ℝ := Real.Gamma ((m : ℝ) + 1) / Real.Gamma (2 * α + (m : ℝ) + 1)
  have hJ₁ := (riemannLiouvilleIntegral_sub_monomial_isBigO hT hα ha hp_cont hbd).trans_isLittleO
    (rpow_isLittleO_rpow_nhdsGT (by linarith : 2 * α + (m : ℝ) < α + a))
  have hJ₂ := (riemannLiouvilleIntegral_sub_monomial_isBigO hT (by positivity : 0 < 2 * α) ha
    hp_cont hbd).trans_isLittleO
    (rpow_isLittleO_rpow_nhdsGT (by linarith : 2 * α + (m : ℝ) < 2 * α + a))
  let p₁ : 𝕜 := c₁ • (⟪(ψ : X), f⟫_𝕜 * p₀)
  let p₂ : 𝕜 := -(c₂ • (⟪A ψ, f⟫_𝕜 * p₀))
  have hp₁_ne : p₁ ≠ 0 := smul_ne_zero (div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by positivity))).ne' (mul_ne_zero hfψ hp₀)
  have hp₂_ne : p₂ ≠ 0 := neg_ne_zero.mpr (smul_ne_zero
    (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))).ne' (mul_ne_zero hAfψ hp₀))
  let M₁ : ℝ := ‖p₀‖ + C * T ^ (a - (m : ℝ))
  have hM₁_nn : 0 ≤ M₁ := add_nonneg (norm_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))
  have hp_ioo_bd : ∀ {t : ℝ}, t ∈ Ioo 0 T → ∀ s ∈ Ioo 0 t, ‖p s‖ ≤ M₁ * t ^ m := by
    intro t ht s hs
    have hsnn : 0 ≤ s := hs.1.le
    have htri : ‖p s‖ ≤ ‖p₀ * (s : 𝕜) ^ m‖ + ‖p s - p₀ * (s : 𝕜) ^ m‖ := by
      simpa only [add_sub_cancel] using norm_add_le (p₀ * (s : 𝕜) ^ m) (p s - p₀ * (s : 𝕜) ^ m)
    have hq_norm : ‖p₀ * (s : 𝕜) ^ m‖ = ‖p₀‖ * s ^ m := by
      rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos hs.1]
    have hsplit : s ^ a = s ^ m * s ^ (a - (m : ℝ)) := by
      rw [← Real.rpow_natCast s m, ← Real.rpow_add hs.1]; congr 1; ring
    have hsT := Real.rpow_le_rpow hsnn (hs.2.trans ht.2).le (by linarith : 0 ≤ a - (m : ℝ))
    have hsm : ‖p s‖ ≤ M₁ * s ^ m := calc
      ‖p s‖ ≤ ‖p₀‖ * s ^ m + C * s ^ a := by
        linarith [htri, hq_norm, hbd s ⟨hsnn, (hs.2.trans ht.2).le⟩]
      _ = ‖p₀‖ * s ^ m + C * (s ^ m * s ^ (a - (m : ℝ))) := by rw [hsplit]
      _ ≤ ‖p₀‖ * s ^ m + C * (s ^ m * T ^ (a - (m : ℝ))) := by gcongr
      _ = M₁ * s ^ m := by dsimp only [M₁]; ring
    exact hsm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsnn hs.2.le m) hM₁_nn)
  obtain ⟨C_S, _, hrem_bd⟩ := norm_remOrderTwo_le (𝕜 := 𝕜) (X := X) hα hα2
  have hrem_o : remOrderTwo A hA hpos hinv α p f (ψ : X)
      =o[𝓝[>] 0] fun t : ℝ ↦ t ^ (2 * α + (m : ℝ)) := by
    refine (IsBigO.of_bound (|C_S * M₁ * ‖f‖ * ‖A ⟨A ψ, hψ₂⟩‖|) ?_).trans_isLittleO
      (rpow_isLittleO_rpow_nhdsGT (by linarith : 2 * α + (m : ℝ) < 3 * α + (m : ℝ)))
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have hS := hrem_bd A hA hpos hinv t p f ψ hψ₂
      (mul_nonneg hM₁_nn (pow_nonneg ht.1.le m)) (hp_ioo_bd ht) t ⟨ht.1.le, le_rfl⟩
    have ht_pow : t ^ (3 * α) * (t ^ m : ℝ) = t ^ (3 * α + (m : ℝ)) := by
      rw [← Real.rpow_natCast t m, ← Real.rpow_add ht.1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact (hS.trans_eq (by rw [← ht_pow]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht.1.le _))
  refine ⟨m, p₁, p₂, hp₁_ne, hp₂_ne,
    (((hJ₁.const_mul_left ⟪(ψ : X), f⟫_𝕜).sub (hJ₂.const_mul_left ⟪A ψ, f⟫_𝕜)).add hrem_o).congr'
      ?_ EventuallyEq.rfl⟩
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have hp_meas : AEStronglyMeasurable p (volume.restrict (Ioo 0 t)) :=
    ((hp_cont.mono (Icc_subset_Icc_right ht.2.le)).aestronglyMeasurable
      measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  rw [inner_fractionalEvolutionSol_eq_add_remOrderTwo A hA hpos hinv hα hα2
    f ψ hψ₂ hp_meas (hp_ioo_bd ht) ⟨ht.1.le, le_rfl⟩]
  dsimp only [p₁, p₂, c₁, c₂]; simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]; ring

end TwoTermAsymptotics

/-! ### 2. Repaired Cross-Interval Order Identification and Source Recovery -/

section CrossIntervalUniqueness

/-- **Repaired Cross-Interval Fractional Order Identification**: for Hilbert spaces $X, Y$ over
$\mathbb{k}$, positive-definite self-adjoint operators $A, B$ with compact inverses,
$0 < \alpha, \beta < 2$, $T > 0$, $f \in X$, $\psi \in \mathcal{D}(A^2)$ with
$\langle \psi, f \rangle_{\mathbb{k}}, \langle A\psi, f \rangle_{\mathbb{k}} \neq 0$, $f' \in Y$,
$\psi' \in \mathcal{D}(B^2)$ with $\langle \psi', f' \rangle_{\mathbb{k}},
\langle B\psi', f' \rangle_{\mathbb{k}} \neq 0$, and $p, q \in \widetilde{\mathcal{P}}$, matching
scalar-product observations on $(0, T)$ imply $\alpha = \beta$. -/
theorem eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) (B : Y →ₗ.[𝕜] Y) (hB : IsSelfAdjoint B)
    (hposB : B.IsPositiveDefinite) (hinvB : B.HasCompactInverse)
    {α β T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (hβ2 : β < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hψ₂ : A ψ ∈ A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) (hAfψ : ⟪A ψ, f⟫_𝕜 ≠ 0)
    (f' : Y) (ψ' : B.domain) (hψ'₂ : B ψ' ∈ B.domain)
    (hf'ψ' : ⟪(ψ' : Y), f'⟫_𝕜 ≠ 0) (hBf'ψ' : ⟪B ψ', f'⟫_𝕜 ≠ 0)
    {p q : ℝ → 𝕜} (hp : IsInClassPTilde T p) (hq : IsInClassPTilde T q)
    (heq : ∀ t ∈ Ioo 0 T, ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ' : Y), fractionalEvolutionSol B hB hposB hinvB β f' q t⟫_𝕜) : α = β := by
  obtain ⟨m, p₁, p₂, hp₁, hp₂, hrem₁⟩ :=
    inner_fractionalEvolutionSol_sub_two_term_isLittleO_of_isInClassPTilde
      A hA hpos hinv hα hα2 hT f ψ hψ₂ hfψ hAfψ hp
  obtain ⟨n, q₁, q₂, hq₁, hq₂, hrem₂⟩ :=
    inner_fractionalEvolutionSol_sub_two_term_isLittleO_of_isInClassPTilde
      B hB hposB hinvB hβ hβ2 hT f' ψ' hψ'₂ hf'ψ' hBf'ψ' hq
  have h_ev : (fun t : ℝ ↦ (t ^ (α + (m : ℝ)) : ℝ) • p₁ + (t ^ (2 * α + (m : ℝ)) : ℝ) • p₂ +
        (⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 -
          ((t ^ (α + (m : ℝ)) : ℝ) • p₁ + (t ^ (2 * α + (m : ℝ)) : ℝ) • p₂))) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ (t ^ (β + (n : ℝ)) : ℝ) • q₁ + (t ^ (2 * β + (n : ℝ)) : ℝ) • q₂ +
        (⟪(ψ' : Y), fractionalEvolutionSol B hB hposB hinvB β f' q t⟫_𝕜 -
          ((t ^ (β + (n : ℝ)) : ℝ) • q₁ + (t ^ (2 * β + (n : ℝ)) : ℝ) • q₂)) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    rw [add_sub_cancel, add_sub_cancel, heq t ht]
  obtain ⟨hγ, hδ, _, _⟩ := eq_of_two_rpow_smul_add_isLittleO_eq
    (by linarith : α + (m : ℝ) < 2 * α + (m : ℝ)) (by linarith : β + (n : ℝ) < 2 * β + (n : ℝ))
    hp₁ hq₁ hp₂ hq₂ h_ev hrem₁ hrem₂
  linarith

/-- Cross-interval specialization of `eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq` to
$\alpha, \beta \in (0, 1) \cup (1, 2)$. -/
theorem eq_of_isInClassPTilde_mem_Ioo_union_inner_fractionalEvolutionSol_eq
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) (B : Y →ₗ.[𝕜] Y) (hB : IsSelfAdjoint B)
    (hposB : B.IsPositiveDefinite) (hinvB : B.HasCompactInverse)
    {α β T : ℝ} (hα : α ∈ Ioo 0 1 ∪ Ioo 1 2) (hβ : β ∈ Ioo 0 1 ∪ Ioo 1 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hψ₂ : A ψ ∈ A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) (hAfψ : ⟪A ψ, f⟫_𝕜 ≠ 0)
    (f' : Y) (ψ' : B.domain) (hψ'₂ : B ψ' ∈ B.domain)
    (hf'ψ' : ⟪(ψ' : Y), f'⟫_𝕜 ≠ 0) (hBf'ψ' : ⟪B ψ', f'⟫_𝕜 ≠ 0)
    {p q : ℝ → 𝕜} (hp : IsInClassPTilde T p) (hq : IsInClassPTilde T q)
    (heq : ∀ t ∈ Ioo 0 T, ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ' : Y), fractionalEvolutionSol B hB hposB hinvB β f' q t⟫_𝕜) : α = β :=
  eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq A hA hpos hinv B hB hposB hinvB
    (by rcases hα with h | h <;> linarith [h.1]) (by rcases hα with h | h <;> linarith [h.2])
    (by rcases hβ with h | h <;> linarith [h.1]) (by rcases hβ with h | h <;> linarith [h.2])
    hT f ψ hψ₂ hfψ hAfψ f' ψ' hψ'₂ hf'ψ' hBf'ψ' hp hq heq

private lemma continuousOn_memLp_two {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {p : ℝ → E} (hp : ContinuousOn p (Icc 0 T)) : MemLp p 2 (volume.restrict (Ioo 0 T)) := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  exact MemLp.of_bound ((hp.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hM t (Ioo_subset_Icc_self ht))

/-- **Same-Operator Cross-Interval Order and Source Uniqueness**: when the two systems share $A$,
$f$, and $\psi \in \mathcal{D}(A^2)$ with $\langle \psi, f \rangle_{\mathbb{k}},
\langle A\psi, f \rangle_{\mathbb{k}} \neq 0$ and $p, q \in \widetilde{\mathcal{P}}$, matching
observations on $(0, T)$ across any $0 < \alpha, \beta < 2$ imply $\alpha = \beta$ and $p = q$ on
$[0, T]$. -/
theorem uniq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse)
    {α β T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) (hβ2 : β < 2) (hT : 0 < T)
    (f : X) (ψ : A.domain) (hψ₂ : A ψ ∈ A.domain)
    (hfψ : ⟪(ψ : X), f⟫_𝕜 ≠ 0) (hAfψ : ⟪A ψ, f⟫_𝕜 ≠ 0)
    {p q : ℝ → 𝕜} (hp : IsInClassPTilde T p) (hq : IsInClassPTilde T q)
    (heq : ∀ t ∈ Ioo 0 T, ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_𝕜 =
      ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv β f q t⟫_𝕜) :
    α = β ∧ ∀ t ∈ Icc 0 T, p t = q t := by
  have hαβ : α = β := eq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq A hA hpos hinv
    A hA hpos hinv hα hα2 hβ hβ2 hT f ψ hψ₂ hfψ hAfψ f ψ hψ₂ hfψ hAfψ hp hq heq
  subst hαβ; refine ⟨rfl, ?_⟩
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hp_cont : ContinuousOn p (Icc 0 T) := (isInClassPTilde_iff.mp hp).1
  have hq_cont : ContinuousOn q (Icc 0 T) := (isInClassPTilde_iff.mp hq).1
  have hu_p := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le
    f (continuousOn_memLp_two hp_cont)
  have hu_q := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2 hT.le
    f (continuousOn_memLp_two hq_cont)
  have hu_sub : IsFractionalEvolutionSol A α T f (p - q)
      (fractionalEvolutionSol A hA hpos hinv α f p -
        fractionalEvolutionSol A hA hpos hinv α f q) := by
    rw [isFractionalEvolutionSol_def] at hu_p hu_q ⊢
    rcases hu_p with ⟨hp_sob, w₁, hw₁_mem, hw₁_dom, hw₁_eq⟩
    rcases hu_q with ⟨hq_sob, w₂, hw₂_mem, hw₂_dom, hw₂_eq⟩
    refine ⟨hp_sob.sub hα hq_sob, w₁ - w₂, hw₁_mem.sub hw₂_mem, ?_, ?_⟩
    · filter_upwards [hw₁_dom, hw₂_dom] with t ⟨ht₁, hA₁⟩ ⟨ht₂, hA₂⟩
      refine ⟨A.domain.sub_mem ht₁ ht₂, ?_⟩
      change A (⟨_, ht₁⟩ - ⟨_, ht₂⟩) = w₁ t - w₂ t; rw [A.map_sub, hA₁, hA₂]
    · filter_upwards [rlDeriv_sub_ae hα hp_sob hq_sob, hw₁_eq, hw₂_eq] with t ht₁ ht₂ ht₃
      simp only [Pi.sub_apply] at ht₁ ht₂ ht₃ ⊢; rw [ht₁, ht₂, ht₃, sub_smul]; abel
  have hu_zero : IsFractionalEvolutionSol A α T f (0 : ℝ → 𝕜) (0 : ℝ → X) := by
    rw [isFractionalEvolutionSol_def]
    refine ⟨MemRLSobolev.zero α T, 0, MemLp.zero,
      Eventually.of_forall fun _ ↦ ⟨A.domain.zero_mem, A.map_zero⟩, ?_⟩
    filter_upwards [rlDeriv_zero_ae (E := X) hα (T := T)] with t ht; simp [ht]
  obtain ⟨_, _, hpt⟩ := inverseProblemTwo_pointwise_exists_unique_stability hα hα2 hT
    A hA hpos hinv f ψ hfψ
  obtain ⟨_, huniq, _⟩ := hpt 0 0 continuousOn_const
    (fun _ _ ↦ by simp [riemannLiouvilleIntegral_def])
  have hdiff_eq : EqOn (p - q) 0 (Icc 0 T) :=
    (huniq _ 0 (p - q) 0 (hp_cont.sub hq_cont) hu_sub
      (fun t ht ↦ by simp [Pi.sub_apply, inner_sub_right, heq t ht])
      continuousOn_const hu_zero (fun _ _ ↦ inner_zero_right _)).1
  exact fun t ht ↦ sub_eq_zero.mp (hdiff_eq ht)

end CrossIntervalUniqueness

/-! ### 3. Four-Mode Counterexample Without $\langle A\psi, f \rangle \neq 0$ and Non-Vacuity -/

section CounterexampleAndWitness

private noncomputable def counterexampleWeight : Fin 4 → ℝ := ![23 / 6, -11 / 2, 7 / 2, -5 / 6]
private noncomputable def counterexampleLam (j : Fin 4) : ℝ := (j.val : ℝ) + 1
private noncomputable def harmonicBasis (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 k (1 : ℝ)

private lemma harmonicBasis_mem_domain (k : ℕ) :
    harmonicBasis k ∈ LinearPMap.harmonicMulOp.domain := by
  rw [LinearPMap.harmonicMulOp_domain, LinearPMap.mem_harmonicMulDomain_iff]
  refine summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_
  dsimp only [harmonicBasis]
  rw [lp.single_apply, Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hn), mul_zero,
    zero_pow two_ne_zero]

private lemma harmonicMulOp_harmonicBasis (k : ℕ) :
    LinearPMap.harmonicMulOp ⟨harmonicBasis k, harmonicBasis_mem_domain k⟩ =
      ((k : ℝ) + 1) • harmonicBasis k := by
  ext n; rw [LinearPMap.harmonicMulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  dsimp only [harmonicBasis]; rw [lp.single_apply]
  rcases eq_or_ne n k with rfl | hnk <;> simp [*, Pi.single_eq_of_ne]

private lemma inner_harmonicBasis (j k : ℕ) :
    ⟪harmonicBasis j, harmonicBasis k⟫_ℝ = if j = k then 1 else 0 := by
  dsimp only [harmonicBasis]; rw [lp.inner_single_left, lp.single_apply]
  rcases eq_or_ne j k with rfl | hjk <;> simp [*, Pi.single_eq_of_ne]

private lemma harmonicMulOp_basis_zero :
    LinearPMap.harmonicMulOp ⟨harmonicBasis 0, harmonicBasis_mem_domain 0⟩ = harmonicBasis 0 ∧
      ⟪harmonicBasis 0, harmonicBasis 0⟫_ℝ = 1 :=
  ⟨by rw [harmonicMulOp_harmonicBasis 0, Nat.cast_zero, zero_add, one_smul],
    by rw [inner_harmonicBasis]; simp⟩

private lemma inner_fin_sum_harmonicBasis {N : ℕ} (a b : Fin N → ℝ) :
    ⟪∑ i : Fin N, a i • harmonicBasis i.val, ∑ j : Fin N, b j • harmonicBasis j.val⟫_ℝ =
      ∑ i : Fin N, a i * b i := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
  simp_rw [inner_smul_right, inner_harmonicBasis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Fin.val_ne_of_ne hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma fractionalEvolutionSol_harmonicMulOp_eq_fin_sum {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {N : ℕ} (src : Fin N → ℝ)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1))
    {c : Fin N → ℝ → ℝ} (hc_cont : ∀ j : Fin N, ContinuousOn (c j) (Icc 0 1))
    (hc_rl : ∀ j : Fin N, ∀ t ∈ Ioo 0 1, c j t =
      riemannLiouvilleIntegral α 0 (fun s ↦ -(((j.val : ℝ) + 1) * c j s) + p s * src j) t) :
    ∀ t ∈ Icc 0 1, fractionalEvolutionSol LinearPMap.harmonicMulOp
      LinearPMap.isSelfAdjoint_harmonicMulOp LinearPMap.isPositiveDefinite_harmonicMulOp
      LinearPMap.hasCompactInverse_harmonicMulOp α
      (∑ j : Fin N, src j • harmonicBasis j.val) p t =
      ∑ j : Fin N, c j t • harmonicBasis j.val := by
  let A := LinearPMap.harmonicMulOp
  let hA := LinearPMap.isSelfAdjoint_harmonicMulOp
  let hpos := LinearPMap.isPositiveDefinite_harmonicMulOp
  let hinv := LinearPMap.hasCompactInverse_harmonicMulOp
  let f : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ j : Fin N, src j • harmonicBasis j.val
  let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ ∑ j : Fin N, c j t • harmonicBasis j.val
  let w : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun t ↦ ∑ j : Fin N, (((j.val : ℝ) + 1) * c j t) • harmonicBasis j.val
  let d : Fin N → ℝ → ℝ := fun j s ↦ -(((j.val : ℝ) + 1) * c j s) + p s * src j
  let v : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun s ↦ -w s + p s • f
  have hd_cont : ∀ j : Fin N, ContinuousOn (d j) (Icc 0 1) := fun j ↦
    ((continuousOn_const.mul (hc_cont j)).neg).add (hp.mul continuousOn_const)
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ (hc_cont j).smul continuousOn_const
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_const.mul (hc_cont j)).smul continuousOn_const
  have hv_mem : MemLp v 2 (volume.restrict (Ioo 0 1)) :=
    continuousOn_memLp_two (hw_cont.neg.add (hp.smul continuousOn_const))
  have hv_sum : ∀ s : ℝ, v s = ∑ j : Fin N, d j s • harmonicBasis j.val := fun s ↦ by
    dsimp only [v, w, f, d]
    rw [← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_smul, neg_smul, smul_smul]
  have hu_ae : u =ᵐ[volume.restrict (Ioo 0 1)] riemannLiouvilleIntegral α 0 v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [riemannLiouvilleIntegral_def]
    have hfun : (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • v s) = fun s ↦ ∑ j : Fin N,
        (((t - s) ^ (α - 1) / Real.Gamma α) • d j s) • harmonicBasis j.val := funext fun s ↦ by
      rw [hv_sum s, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (smul_assoc _ _ _).symm
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntegrableOn (fun s ↦
        (((t - s) ^ (α - 1) / Real.Gamma α) • d j s) • harmonicBasis j.val) (Ioo 0 t) :=
      fun j _ ↦ ((ContinuousOn.riemannLiouvilleIntegrable hα
        ((hd_cont j).mono (Icc_subset_Icc_right ht.2.le))).smul_const _)
    rw [hfun, integral_finsetSum Finset.univ hint]; dsimp only [u]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_smul_const, ← riemannLiouvilleIntegral_def, ← hc_rl j t ht]
  have hu_sob : MemRLSobolev α 1 u := ⟨v, hv_mem, hu_ae⟩
  have hu_sol : IsFractionalEvolutionSol A α 1 f p u := by
    rw [isFractionalEvolutionSol_iff_of_normedSpace]
    refine ⟨hu_sob, w, continuousOn_memLp_two hw_cont, Eventually.of_forall fun t ↦ ?_,
      (rlDeriv_eq_iff_ae hα hu_sob hv_mem).mpr hu_ae⟩
    have ht_dom : u t ∈ A.domain :=
      A.domain.sum_mem fun j _ ↦ A.domain.smul_mem (c j t) (harmonicBasis_mem_domain j.val)
    refine ⟨ht_dom, ?_⟩
    have hsub_eq : (⟨u t, ht_dom⟩ : A.domain) =
        ∑ j : Fin N, (c j t) • ⟨harmonicBasis j.val, harmonicBasis_mem_domain j.val⟩ :=
      Subtype.ext (map_sum A.domain.subtype
        (fun j : Fin N ↦ (c j t) • ⟨harmonicBasis j.val, harmonicBasis_mem_domain j.val⟩)
        Finset.univ).symm
    rw [hsub_eq]; change A.toFun (∑ j : Fin N, _) = w t; rw [map_sum]; dsimp only [w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul]; change (c j t) • LinearPMap.harmonicMulOp ⟨harmonicBasis j.val, _⟩ = _
    rw [harmonicMulOp_harmonicBasis, smul_smul, mul_comm]
  have hsol_true := isFractionalEvolutionSol_fractionalEvolutionSol A hA hpos hinv hα hα2
    zero_le_one f (continuousOn_memLp_two hp)
  have hae_icc : fractionalEvolutionSol A hA hpos hinv α f p =ᵐ[volume.restrict (Icc 0 1)] u := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact eq_ae_of_isFractionalEvolutionSol hA hpos hinv hα hsol_true hu_sol
  exact fun t ht ↦ Measure.eqOn_Icc_of_ae_eq volume one_ne_zero.symm hae_icc
    (continuousOn_fractionalEvolutionSol A hA hpos hinv hα hα2 zero_le_one f hp) hu_cont ht

private noncomputable def counterexampleModePhi (j : Fin 4) (t : ℝ) : ℝ :=
  t ^ (3 / 2 : ℝ) * Real.mittagLeffler (1 / 2) (5 / 2) (-counterexampleLam j * t ^ (1 / 2 : ℝ))
private noncomputable def counterexampleModeEta (j : Fin 4) (t : ℝ) : ℝ :=
  Real.mittagLeffler (1 / 2) 1 (-counterexampleLam j * t ^ (1 / 2 : ℝ))
private noncomputable def counterexampleObsG (t : ℝ) : ℝ :=
  ∑ j : Fin 4, counterexampleWeight j * counterexampleModePhi j t
private noncomputable def counterexampleAuxH (t : ℝ) : ℝ :=
  ∑ j : Fin 4, counterexampleWeight j * counterexampleModeEta j t
private noncomputable def counterexampleSourceQ (t : ℝ) : ℝ :=
  counterexampleAuxH t + counterexampleObsG t

private lemma continuousOn_counterexampleModePhi (j : Fin 4) :
    ContinuousOn (counterexampleModePhi j) (Icc 0 1) :=
  (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul
    ((Real.contDiff_mittagLeffler (by norm_num) (5 / 2)).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))))

private lemma continuousOn_counterexampleModeEta (j : Fin 4) :
    ContinuousOn (counterexampleModeEta j) (Icc 0 1) :=
  (Real.contDiff_mittagLeffler (by norm_num) 1).continuous.comp_continuousOn
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)))

private lemma counterexampleSourceQ_sub_one_eq {t : ℝ} (ht : 0 ≤ t) :
    counterexampleSourceQ t - 1 = t ^ 2 * ∑ j : Fin 4, counterexampleWeight j *
      (counterexampleLam j ^ 4 - counterexampleLam j) *
      Real.mittagLeffler (1 / 2) 3 (-counterexampleLam j * t ^ (1 / 2 : ℝ)) := by
  let s : ℝ := t ^ (1 / 2 : ℝ)
  have hs_pow : t ^ (3 / 2 : ℝ) = s ^ 3 ∧ s ^ 4 = t ^ 2 := by
    dsimp only [s]; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.zero_rpow]
    · refine ⟨by rw [← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ht_pos.le]; norm_num,
        by rw [← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_two]; norm_num⟩
  have hstep : ∀ β z : ℝ, Real.mittagLeffler (1 / 2) β z =
      (Real.Gamma β)⁻¹ + z * Real.mittagLeffler (1 / 2) (1 / 2 + β) z := fun β z ↦ by
    linarith [Real.mul_mittagLeffler_add_left (by norm_num : (0 : ℝ) < 1 / 2) β z]
  have hmode : ∀ j : Fin 4, counterexampleModeEta j t + counterexampleModePhi j t =
      1 - counterexampleLam j * s * (Real.Gamma (3 / 2))⁻¹ +
        counterexampleLam j ^ 2 * s ^ 2 * (Real.Gamma 2)⁻¹ +
        (1 - counterexampleLam j ^ 3) * s ^ 3 * (Real.Gamma (5 / 2))⁻¹ +
        (counterexampleLam j ^ 4 - counterexampleLam j) * s ^ 4 *
          Real.mittagLeffler (1 / 2) 3 (-counterexampleLam j * s) := fun j ↦ by
    let z : ℝ := -counterexampleLam j * s
    have h1 := hstep 1 z
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one, inv_one] at h1
    have h2 := hstep (3 / 2) z; rw [show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num] at h2
    have h3 := hstep 2 z; rw [show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num] at h3
    have h4 := hstep (5 / 2) z; rw [show (1 / 2 : ℝ) + 5 / 2 = 3 by norm_num] at h4
    change Real.mittagLeffler (1 / 2) 1 z +
      t ^ (3 / 2 : ℝ) * Real.mittagLeffler (1 / 2) (5 / 2) z = _
    rw [h1, h2, h3, hs_pow.1, h4]; dsimp only [z]; ring
  dsimp only [counterexampleSourceQ, counterexampleAuxH, counterexampleObsG]
  rw [← Finset.sum_add_distrib, ← hs_pow.2]; simp_rw [← mul_add, hmode]
  change ∑ j : Fin 4, _ - 1 = s ^ 4 * ∑ j : Fin 4, _ * Real.mittagLeffler (1 / 2) 3
    (-counterexampleLam j * s)
  norm_num [Fin.sum_univ_four, counterexampleWeight, counterexampleLam]; ring

private lemma isInClassPTilde_counterexampleSourceQ :
    IsInClassPTilde 1 counterexampleSourceQ := by
  have hH_cont : ContinuousOn counterexampleAuxH (Icc 0 1) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul (continuousOn_counterexampleModeEta j)
  have hG_cont : ContinuousOn counterexampleObsG (Icc 0 1) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul (continuousOn_counterexampleModePhi j)
  let R : ℝ → ℝ := fun t ↦ ∑ j : Fin 4, counterexampleWeight j *
    (counterexampleLam j ^ 4 - counterexampleLam j) *
    Real.mittagLeffler (1 / 2) 3 (-counterexampleLam j * t ^ (1 / 2 : ℝ))
  have hR_cont : ContinuousOn R (Icc 0 1) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul
      ((Real.contDiff_mittagLeffler (by norm_num) 3).continuous.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hR_cont
  rw [isInClassPTilde_iff]
  refine ⟨hH_cont.add hG_cont, max B 1, 0, 2, 1,
    lt_of_lt_of_le zero_lt_one (le_max_right B 1), zero_lt_two, by norm_num, one_ne_zero,
    fun t ht ↦ ?_⟩
  simp only [pow_zero, mul_one, RCLike.ofReal_real_eq_id, id_eq]
  rw [counterexampleSourceQ_sub_one_eq ht.1, norm_mul, Real.norm_of_nonneg (sq_nonneg t),
    ← Real.rpow_two, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB t ht).trans (le_max_left B 1)) (Real.rpow_nonneg ht.1 _)

private lemma riemannLiouvilleIntegral_const_mul_pt (γ c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleIntegral γ 0 (fun s ↦ c * g s) t = c * riemannLiouvilleIntegral γ 0 g t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp only [smul_eq_mul]; ring

private lemma counterexampleModePhi_eq_rl (j : Fin 4) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    counterexampleModePhi j t = riemannLiouvilleIntegral (1 / 2) 0
      (fun s ↦ -(counterexampleLam j * counterexampleModePhi j s) + s) t := by
  have hphi_cont := continuousOn_counterexampleModePhi j
  have h1_int : RiemannLiouvilleIntegrable (1 / 2) 0
      (fun s ↦ -counterexampleLam j * counterexampleModePhi j s) t :=
    ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
      ((continuousOn_const.mul hphi_cont).mono (Icc_subset_Icc_right ht.2.le))
  have h2_int := ContinuousOn.riemannLiouvilleIntegrable (by norm_num : (0 : ℝ) < 1 / 2)
    (continuousOn_id (s := Icc 0 t))
  have hv_eq : (fun s ↦ -(counterexampleLam j * counterexampleModePhi j s) + s) =
      (fun s ↦ -counterexampleLam j * counterexampleModePhi j s) + id := funext fun _ ↦ by simp
  have hml := Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 5 / 2) (-counterexampleLam j) ht.1
  rw [show (1 / 2 : ℝ) + 5 / 2 - 1 = 2 by norm_num,
    show (1 / 2 : ℝ) + 5 / 2 = 3 by norm_num, Real.rpow_two] at hml
  have hphi_rl : riemannLiouvilleIntegral (1 / 2) 0 (counterexampleModePhi j) t =
      t ^ 2 * Real.mittagLeffler (1 / 2) 3 (-counterexampleLam j * t ^ (1 / 2 : ℝ)) := by
    rw [← hml]; exact riemannLiouvilleIntegral_congr fun _ _ ↦ by
      dsimp only [counterexampleModePhi]; congr 2; norm_num
  have hid_rl : riemannLiouvilleIntegral (1 / 2) 0 (id : ℝ → ℝ) t =
      t ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2) := by
    have hsub := riemannLiouvilleIntegral_sub_rpow (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 1) ht.1
    have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [riemannLiouvilleIntegral_congr (g := fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) (fun _ _ ↦ by simp),
      hsub, sub_zero, hG2, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]; ring
  have hrec := Real.mul_mittagLeffler_add_left (by norm_num : (0 : ℝ) < 1 / 2)
    (5 / 2) (-counterexampleLam j * t ^ (1 / 2 : ℝ))
  rw [show (1 / 2 : ℝ) + 5 / 2 = 3 by norm_num] at hrec
  have ht_split : t ^ 2 = t ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht.1, ← Real.rpow_two]; norm_num
  rw [hv_eq, riemannLiouvilleIntegral_add h1_int h2_int, riemannLiouvilleIntegral_const_mul_pt,
    hphi_rl, hid_rl, ht_split]
  have hphi_rec : counterexampleModePhi j t =
      t ^ (3 / 2 : ℝ) * ((-counterexampleLam j * t ^ (1 / 2 : ℝ)) *
        Real.mittagLeffler (1 / 2) 3 (-counterexampleLam j * t ^ (1 / 2 : ℝ)) +
        (Real.Gamma (5 / 2))⁻¹) := by dsimp only [counterexampleModePhi]; congr 1; linarith [hrec]
  rw [hphi_rec]; ring

private lemma counterexampleObsG_eq_rl {t : ℝ} (ht : t ∈ Ioo 0 1) :
    counterexampleObsG t = riemannLiouvilleIntegral (3 / 2) 0 counterexampleAuxH t := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin 4)), IntegrableOn (fun s ↦
      ((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) •
        (counterexampleWeight j * counterexampleModeEta j s)) (Ioo 0 t) := fun j _ ↦
    ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
      ((continuousOn_const.mul (continuousOn_counterexampleModeEta j)).mono
        (Icc_subset_Icc_right ht.2.le))
  have hrl_sum : riemannLiouvilleIntegral (3 / 2) 0 counterexampleAuxH t =
      ∑ j : Fin 4, counterexampleWeight j *
        riemannLiouvilleIntegral (3 / 2) 0 (counterexampleModeEta j) t := by
    rw [riemannLiouvilleIntegral_def]
    have hfun : (fun s ↦ ((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) •
        counterexampleAuxH s) = fun s ↦ ∑ j : Fin 4,
          ((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) •
            (counterexampleWeight j * counterexampleModeEta j s) :=
      funext fun _ ↦ by simp [counterexampleAuxH, Finset.mul_sum]
    rw [hfun, integral_finsetSum Finset.univ hint]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_const_mul_pt]
  rw [hrl_sum]; dsimp only [counterexampleObsG]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hml := Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3 / 2)
    zero_lt_one (-counterexampleLam j) ht.1
  rw [show (3 / 2 : ℝ) + 1 - 1 = 3 / 2 by norm_num,
    show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hml
  have hcongr : riemannLiouvilleIntegral (3 / 2) 0 (counterexampleModeEta j) t =
      riemannLiouvilleIntegral (3 / 2) 0 (fun s ↦ s ^ (1 - 1 : ℝ) *
        Real.mittagLeffler (1 / 2) 1 (-counterexampleLam j * s ^ (1 / 2 : ℝ))) t :=
    riemannLiouvilleIntegral_congr fun _ _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]; rfl
  rw [hcongr, hml]; rfl

/-- **Counterexample to Cross-Interval Order Uniqueness Without
$\langle A\psi, f \rangle \neq 0$**: on $X = \ell^2(\mathbb{N}, \mathbb{R})$ with
$A = \mathrm{LinearPMap.harmonicMulOp}$, $\alpha = 1 / 2 \in (0, 1)$, $\beta = 3 / 2 \in (1, 2)$,
and $T = 1$, there exist $f, f' \in X$, $\psi, \psi' \in \mathcal{D}(A^2)$, and
$p, q \in \widetilde{\mathcal{P}}$ with $\langle \psi, f \rangle_{\mathbb{R}} \neq 0$,
$\langle \psi', f' \rangle_{\mathbb{R}} \neq 0$, $\langle A\psi, f \rangle_{\mathbb{R}} = 0$,
$\langle A\psi', f' \rangle_{\mathbb{R}} \neq 0$, and matching scalar-product observations on
$(0, 1)$, yet $\alpha \neq \beta$. -/
theorem thm11_false_without_inner_apply_ne_zero :
    let X := lp (fun _ : ℕ ↦ ℝ) 2; let A := LinearPMap.harmonicMulOp
    let hA := LinearPMap.isSelfAdjoint_harmonicMulOp
    let hpos := LinearPMap.isPositiveDefinite_harmonicMulOp
    let hinv := LinearPMap.hasCompactInverse_harmonicMulOp
    let α : ℝ := 1 / 2; let β : ℝ := 3 / 2; let T : ℝ := 1
    α ∈ Ioo 0 1 ∧ β ∈ Ioo 1 2 ∧ 0 < T ∧ A.domain ≠ ⊤ ∧
      ∃ (f f' : X) (ψ ψ' : A.domain) (p q : ℝ → ℝ),
        A ψ ∈ A.domain ∧ A ψ' ∈ A.domain ∧ ⟪(ψ : X), f⟫_ℝ ≠ 0 ∧ ⟪(ψ' : X), f'⟫_ℝ ≠ 0 ∧
        ⟪A ψ, f⟫_ℝ = 0 ∧ ⟪A ψ', f'⟫_ℝ ≠ 0 ∧ IsInClassPTilde T p ∧ IsInClassPTilde T q ∧
        (∀ t ∈ Ioo 0 T, ⟪(ψ : X), fractionalEvolutionSol A hA hpos hinv α f p t⟫_ℝ =
          ⟪(ψ' : X), fractionalEvolutionSol A hA hpos hinv β f' q t⟫_ℝ) ∧ α ≠ β := by
  intro X A hA hpos hinv α β T
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, zero_lt_one,
    LinearPMap.harmonicMulOp_domain_ne_top, ?_⟩
  let f : X := ∑ j : Fin 4, counterexampleWeight j • harmonicBasis j.val
  let ψ : A.domain := ⟨∑ j : Fin 4, (1 : ℝ) • harmonicBasis j.val,
    A.domain.sum_mem fun j _ ↦ A.domain.smul_mem 1 (harmonicBasis_mem_domain j.val)⟩
  have hAψ_eq : A ψ = ∑ j : Fin 4, counterexampleLam j • harmonicBasis j.val := by
    have hsub : ψ = ∑ j : Fin 4, (1 : ℝ) • ⟨harmonicBasis j.val, harmonicBasis_mem_domain j.val⟩ :=
      Subtype.ext (map_sum A.domain.subtype
        (fun j : Fin 4 ↦ (1 : ℝ) • ⟨harmonicBasis j.val, harmonicBasis_mem_domain j.val⟩)
        Finset.univ).symm
    rw [hsub]; change A.toFun (∑ j : Fin 4, _) = _; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_smul]; exact harmonicMulOp_harmonicBasis j.val
  have hψ₂ : A ψ ∈ A.domain := hAψ_eq ▸ A.domain.sum_mem fun j _ ↦
    A.domain.smul_mem (counterexampleLam j) (harmonicBasis_mem_domain j.val)
  let f' : X := harmonicBasis 0
  let ψ' : A.domain := ⟨harmonicBasis 0, harmonicBasis_mem_domain 0⟩
  obtain ⟨hAψ'_eq, he₀_inner⟩ := harmonicMulOp_basis_zero
  have hψ'₂ : A ψ' ∈ A.domain := hAψ'_eq.symm ▸ harmonicBasis_mem_domain 0
  have hfψ : ⟪(ψ : X), f⟫_ℝ = 1 := by
    change ⟪∑ i : Fin 4, (1 : ℝ) • harmonicBasis i.val, _⟫_ℝ = 1
    rw [inner_fin_sum_harmonicBasis, Fin.sum_univ_four]; norm_num [counterexampleWeight]
  have hAfψ : ⟪A ψ, f⟫_ℝ = 0 := by
    rw [hAψ_eq, inner_fin_sum_harmonicBasis, Fin.sum_univ_four]
    norm_num [counterexampleWeight, counterexampleLam]
  have hp_tilde : IsInClassPTilde 1 (id : ℝ → ℝ) := isInClassPTilde_coe (𝕜 := ℝ) 1
  have hq_tilde : IsInClassPTilde 1 counterexampleSourceQ := isInClassPTilde_counterexampleSourceQ
  have hsol₁ : ∀ t ∈ Icc (0 : ℝ) 1, fractionalEvolutionSol A hA hpos hinv (1 / 2) f id t =
      ∑ j : Fin 4, (counterexampleWeight j * counterexampleModePhi j t) • harmonicBasis j.val := by
    refine fractionalEvolutionSol_harmonicMulOp_eq_fin_sum (by norm_num) (by norm_num)
      counterexampleWeight continuousOn_id
      (fun j ↦ continuousOn_const.mul (continuousOn_counterexampleModePhi j)) fun j t ht ↦ ?_
    rw [counterexampleModePhi_eq_rl j ht, ← riemannLiouvilleIntegral_const_mul_pt]
    exact riemannLiouvilleIntegral_congr fun _ _ ↦ by dsimp only [counterexampleLam, id]; ring
  have hsol₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      fractionalEvolutionSol A hA hpos hinv (3 / 2) f' counterexampleSourceQ t =
        counterexampleObsG t • harmonicBasis 0 := by
    have h1 := fractionalEvolutionSol_harmonicMulOp_eq_fin_sum
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
      (fun _ : Fin 1 ↦ (1 : ℝ)) (isInClassPTilde_iff.mp hq_tilde).1
      (c := fun _ ↦ counterexampleObsG) (fun _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul (continuousOn_counterexampleModePhi j))
      (fun i t ht ↦ by
        rw [counterexampleObsG_eq_rl ht]
        refine riemannLiouvilleIntegral_congr fun _ _ ↦ ?_
        rw [Fin.eq_zero i]; simp only [Fin.val_zero, Nat.cast_zero, zero_add]
        dsimp only [counterexampleSourceQ]; ring)
    exact fun t ht ↦ by simpa [f', one_smul] using h1 t ht
  refine ⟨f, f', ψ, ψ', id, counterexampleSourceQ, hψ₂, hψ'₂,
    by rw [hfψ]; exact one_ne_zero, by change ⟪harmonicBasis 0, _⟫_ℝ ≠ 0; linarith [he₀_inner],
    hAfψ, by change ⟪A ψ', harmonicBasis 0⟫_ℝ ≠ 0; rw [hAψ'_eq]; linarith [he₀_inner],
    hp_tilde, hq_tilde, fun t ht ↦ ?_, by norm_num⟩
  rw [hsol₁ t (Ioo_subset_Icc_self ht), hsol₂ t (Ioo_subset_Icc_self ht)]
  have hleft : ⟪(ψ : X), ∑ j : Fin 4,
      (counterexampleWeight j * counterexampleModePhi j t) • harmonicBasis j.val⟫_ℝ =
      counterexampleObsG t := by
    change ⟪∑ i : Fin 4, (1 : ℝ) • harmonicBasis i.val, _⟫_ℝ = _
    rw [inner_fin_sum_harmonicBasis]; simp [counterexampleObsG]
  have hright : ⟪(ψ' : X), counterexampleObsG t • harmonicBasis 0⟫_ℝ = counterexampleObsG t := by
    change ⟪harmonicBasis 0, counterexampleObsG t • harmonicBasis 0⟫_ℝ = counterexampleObsG t
    rw [inner_smul_right, he₀_inner, mul_one]
  rw [hleft, hright]

/-- Joint intended-domain non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$ for
`LinearPMap.harmonicMulOp`: with $\alpha = 1 / 2$, $T = 1$, $f = \psi = e_0 \in
\mathcal{D}(A^2)$, and $p(t) = 1 + t^2 \in \widetilde{\mathcal{P}}$, all hypotheses of the
cross-interval order and source uniqueness theorems hold simultaneously on an unbounded operator
($A.\mathrm{domain} \neq \top$). -/
theorem harmonicMulOp_isInClassPTilde_thm11_witness :
    let X := lp (fun _ : ℕ ↦ ℝ) 2; let A := LinearPMap.harmonicMulOp
    let hA := LinearPMap.isSelfAdjoint_harmonicMulOp
    let hpos := LinearPMap.isPositiveDefinite_harmonicMulOp
    let hinv := LinearPMap.hasCompactInverse_harmonicMulOp
    let α : ℝ := 1 / 2; let T : ℝ := 1
    let e₀ : X := lp.single 2 0 (1 : ℝ); let p : ℝ → ℝ := fun t ↦ 1 + t ^ 2
    0 < α ∧ α < 2 ∧ 0 < T ∧
      IsSelfAdjoint A ∧ A.IsPositiveDefinite ∧ A.HasCompactInverse ∧ A.domain ≠ ⊤ ∧
      ∃ (he₀ : e₀ ∈ A.domain), A ⟨e₀, he₀⟩ ∈ A.domain ∧
        ⟪(⟨e₀, he₀⟩ : A.domain).1, e₀⟫_ℝ ≠ 0 ∧ ⟪A ⟨e₀, he₀⟩, e₀⟫_ℝ ≠ 0 ∧ IsInClassPTilde T p ∧
        (∃ (m : ℕ) (p₁ p₂ : ℝ), p₁ ≠ 0 ∧ p₂ ≠ 0 ∧
          (fun t ↦ ⟪e₀, fractionalEvolutionSol A hA hpos hinv α e₀ p t⟫_ℝ -
            ((t ^ (α + (m : ℝ)) : ℝ) • p₁ + (t ^ (2 * α + (m : ℝ)) : ℝ) • p₂))
            =o[𝓝[>] 0] fun t : ℝ ↦ t ^ (2 * α + (m : ℝ))) ∧
        (∀ {β : ℝ} {q : ℝ → ℝ}, 0 < β → β < 2 → IsInClassPTilde T q →
          (∀ t ∈ Ioo 0 T, ⟪e₀, fractionalEvolutionSol A hA hpos hinv α e₀ p t⟫_ℝ =
            ⟪e₀, fractionalEvolutionSol A hA hpos hinv β e₀ q t⟫_ℝ) →
          α = β ∧ ∀ t ∈ Icc 0 T, p t = q t) := by
  intro X A hA hpos hinv α T e₀ p
  have hα : 0 < α := by norm_num
  have hα2 : α < 2 := by norm_num
  have he₀ : e₀ ∈ A.domain := harmonicBasis_mem_domain 0
  let ψ : A.domain := ⟨e₀, he₀⟩
  obtain ⟨hAψ, he₀_inner⟩ := harmonicMulOp_basis_zero
  have hAψ' : A ψ = harmonicBasis 0 := hAψ
  have hψ₂ : A ψ ∈ A.domain := hAψ'.symm ▸ harmonicBasis_mem_domain 0
  have hfψ : ⟪(ψ : X), e₀⟫_ℝ ≠ 0 := by
    change ⟪harmonicBasis 0, harmonicBasis 0⟫_ℝ ≠ 0; linarith [he₀_inner]
  have hAfψ : ⟪A ψ, e₀⟫_ℝ ≠ 0 := by
    change ⟪A ψ, harmonicBasis 0⟫_ℝ ≠ 0; rw [hAψ']; linarith [he₀_inner]
  have hp : IsInClassPTilde T p := isInClassPTilde_one_add_sq (𝕜 := ℝ) 1
  exact ⟨hα, hα2, zero_lt_one, hA, hpos, hinv, LinearPMap.harmonicMulOp_domain_ne_top,
    he₀, hψ₂, hfψ, hAfψ, hp,
    inner_fractionalEvolutionSol_sub_two_term_isLittleO_of_isInClassPTilde
      A hA hpos hinv hα hα2 zero_lt_one e₀ ψ hψ₂ hfψ hAfψ hp,
    fun hβ hβ2 hq heq ↦ uniq_of_isInClassPTilde_inner_fractionalEvolutionSol_eq
      A hA hpos hinv hα hα2 hβ hβ2 zero_lt_one e₀ ψ hψ₂ hfψ hAfψ hp hq heq⟩

end CounterexampleAndWitness

end Papers.arxiv_2606_31113
