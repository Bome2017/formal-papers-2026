module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2609_29605.Elementary
public import Papers.arxiv_2609_29605.Prelim
public import Papers.arxiv_2609_29605.Rule

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Master Error Estimate, Optimal Truncation, and Domain $\mathcal{D}$ (`arXiv:2609.29605v1`)

Formalization of Sections 5 and 6 (and re-export of Section 4 via `Rule`) of Puyu Zeng,
*"A summation rule for the four-coupling beta function of four-dimensional nonplanar Euclidean
scalar $\varphi^{4}$ theory under factorial coefficient bounds, and a domain on which the summed
beta function is well defined"* (`arXiv:2609.29605v1`), under standard Lean axioms:

- **The master error estimate (Section 5)**:
  - Unconditional tail bound `tail_error_bound` and head-free bound `master_error_bound_head_free`.
  - Two-term master error estimate `master_error_bound` and unbranched/all-$\mathbf{c}$ variants.
  - Binomial estimate `choose_add_four_le_mul_two_pow`, Gevrey-1 remainder bounds
    `gevrey_remainder_bound` and `gevrey_remainder_bound_ite`, all-order asymptotics
    `summationRule_isBigO_pow_succ` and `summationRule_isLittleO_pow`, and one-loop remainder
    estimates `one_loop_remainder_bound`, `one_loop_remainder_bound_all`, and
    `one_loop_remainder_isBigO`.
- **Optimal truncation and the domain $\mathcal{D}$ (Section 6)**:
  - Dynamic truncation order `optimalOrder` ($N^*(\mathbf{c}) = \lfloor T(\mathbf{c}) \rfloor + 1$)
    and exponentially small remainder bounds `optimal_truncation_bound` and
    `optimal_truncation_bound_exp`.
  - Open bounded star-shaped domain `domain` ($\mathcal{D} = \{C \nu_k(\mathbf{c}) < \vartheta\}$),
    norm inclusions `l1Ball_subset_domain` and `domain_subset_ball`, closure characterization
    `closure_domain_eq`, and domain remainder estimates.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2609_29605

/-! ### Section 5: The Master Error Estimate -/

section MasterEstimate

private lemma tsum_Icc_add_tsum_gt (f : ℕ → ℝ)
    (hf : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ f p.1)) {N : ℕ} (hN : 1 ≤ N) :
    (∑' p : {p : ℕ // 2 ≤ p}, f p.1) =
      (∑ p ∈ Finset.Icc 2 N, f p) + ∑' p : {p : ℕ // N < p}, f p.1 := by
  let e2 : ℕ ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun q ↦ ⟨q + 2, by omega⟩, invFun := fun p ↦ p.1 - 2
      left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  let eN : ℕ ≃ {p : ℕ // N < p} :=
    { toFun := fun q ↦ ⟨N + 1 + q, by omega⟩, invFun := fun p ↦ p.1 - (N + 1)
      left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  have hf_nat : Summable (fun q : ℕ ↦ f (q + 2)) :=
    (e2.summable_iff (f := fun p : {p : ℕ // 2 ≤ p} ↦ f p.1)).mpr hf
  have he2_eq : (∑' p : {p : ℕ // 2 ≤ p}, f p.1) = ∑' q : ℕ, f (q + 2) :=
    (Equiv.tsum_eq e2 fun p : {p : ℕ // 2 ≤ p} ↦ f p.1).symm
  have heN_eq : (∑' p : {p : ℕ // N < p}, f p.1) = ∑' q : ℕ, f (N + 1 + q) :=
    (Equiv.tsum_eq eN fun p : {p : ℕ // N < p} ↦ f p.1).symm
  rw [he2_eq, heN_eq, ← hf_nat.sum_add_tsum_nat_add (N - 1)]
  congr 1
  · refine Finset.sum_bij (fun q _ ↦ q + 2)
      (fun q hq ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun p hp ↦ ⟨p - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hp; omega),
        by have := Finset.mem_Icc.mp hp; omega⟩)
      (fun _ _ ↦ rfl)
  · refine tsum_congr fun q ↦ ?_
    rw [show q + (N - 1) + 2 = N + 1 + q by omega]

/-- Unconditional tail bound for all $N \ge 1$ and $\mathbf{c} \neq 0$:
$\left|\sum_{p > N} P(p, T(\mathbf{c})) b_p(\mathbf{c})\right| \le
\frac{\Lambda(\vartheta)}{C} \binom{N+4}{3} N! \, (C \|\mathbf{c}\|_\infty)^{N+1}$. -/
theorem tail_error_bound {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    |∑' p : {p : ℕ // N < p},
        TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * homogPartReal β p.1 c| ≤
      (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖c‖) ^ (N + 1) := by
  set T : ℝ := cutHeight C k θ c
  have hT : 0 < T := cutHeight_pos hC hk hθ₀ hc
  let e : {p : ℕ // 2 ≤ p ∧ N < p} ≃ {p : ℕ // N < p} :=
    { toFun := fun p ↦ ⟨p.1, p.2.2⟩, invFun := fun p ↦ ⟨p.1, ⟨by have := p.2; omega, p.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have hhas : HasSum (fun p : {p : ℕ // N < p} ↦
      TauCeti.regularizedGamma (p.1 : ℝ) T * homogPartReal β p.1 c)
      (∫ τ in (0 : ℝ)..T, ∑' p : {p : ℕ // 2 ≤ p ∧ N < p},
        Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)) :=
    (e.hasSum_iff).mp ((hasSum_integral_borelTerm_of_pred hC hk hθ₀ hθ₁ hβ c (· > N)).congr_fun
      fun _ ↦ rfl)
  rw [hhas.tsum_eq]
  let F : {p : ℕ // 2 ≤ p ∧ N < p} → ℝ → ℝ := fun p τ ↦
    Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)
  let G : ℝ → ℝ := fun τ ↦ ∑' p : {p : ℕ // 2 ≤ p ∧ N < p}, F p τ
  let M : ℝ := lambdaMajorant θ * (Nat.choose (N + 4) 3 : ℝ) * C ^ N * ‖c‖ ^ (N + 1)
  have hM_nn : 0 ≤ M := by have := lambdaMajorant_nonneg hθ₀.le hθ₁; positivity
  let bound : {p : ℕ // 2 ≤ p ∧ N < p} → ℝ := fun p ↦
    ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1))
  let ι : {p : ℕ // 2 ≤ p ∧ N < p} → {p : ℕ // N < p} := fun p ↦ ⟨p.1, p.2.2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hbase_bound : Summable (fun p : {p : ℕ // N < p} ↦
      ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1))) :=
    (summable_choose_add_three_mul_pow_gt N hθ₀.le hθ₁).mul_left ‖c‖
  have hbound_sum : Summable bound := (hbase_bound.comp_injective hι).congr fun _ ↦ rfl
  have hF_le : ∀ p, ∀ τ ∈ Set.Icc 0 T, ‖F p τ‖ ≤ bound p :=
    fun p τ hτ ↦ (Real.norm_eq_abs _).trans_le (abs_borelTermReal_le hC hk hθ₀ hβ c p.2.1 hτ)
  have hG_bound : ∀ τ ∈ Set.Icc 0 T, |G τ| ≤ M * (Real.exp (-τ) * τ ^ N) := by
    intro τ hτ
    set w : ℝ := C * ‖c‖ * τ
    have hw_nn : 0 ≤ w := by positivity [hτ.1]
    have hw_le : w ≤ θ := mul_norm_mul_le_theta_of_mem_Icc hC hk hθ₀.le c hτ
    have hfac_pos : ∀ p : {p : ℕ // 2 ≤ p ∧ N < p}, (0 : ℝ) < ((p.1 - 1).factorial : ℝ) :=
      fun p ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hterm_le : ∀ p : {p : ℕ // 2 ≤ p ∧ N < p},
        |F p τ| ≤ Real.exp (-τ) * ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) := by
      intro p
      have hp2 := p.2.1
      have hpow : ‖c‖ ^ p.1 = ‖c‖ * ‖c‖ ^ (p.1 - 1) := by
        conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega, pow_succ']
      have h1 : Real.exp (-τ) * τ ^ (p.1 - 1) * |homogPartReal β p.1 c| ≤
          Real.exp (-τ) * τ ^ (p.1 - 1) * (((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) *
            (Nat.choose (p.1 + 3) 3 : ℝ) * ‖c‖ ^ p.1) :=
        mul_le_mul_of_nonneg_left (abs_homogPartReal_le hβ hp2 c) (by positivity [hτ.1])
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-τ)),
        abs_of_nonneg (pow_nonneg hτ.1 _), abs_of_pos (hfac_pos p)]
      calc
        Real.exp (-τ) * τ ^ (p.1 - 1) * |homogPartReal β p.1 c| / ((p.1 - 1).factorial : ℝ)
            ≤ (Real.exp (-τ) * τ ^ (p.1 - 1) * (((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) *
                (Nat.choose (p.1 + 3) 3 : ℝ) * ‖c‖ ^ p.1)) / ((p.1 - 1).factorial : ℝ) :=
              div_le_div_of_nonneg_right h1 (hfac_pos p).le
        _ = Real.exp (-τ) * ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) := by
              have hne : ((p.1 - 1).factorial : ℝ) ≠ 0 := (hfac_pos p).ne'
              change (Real.exp (-τ) * τ ^ (p.1 - 1) *
                  (((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) *
                    (Nat.choose (p.1 + 3) 3 : ℝ) * ‖c‖ ^ p.1)) / ((p.1 - 1).factorial : ℝ) =
                Real.exp (-τ) * ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * (C * ‖c‖ * τ) ^ (p.1 - 1))
              rw [hpow, mul_pow, mul_pow]
              field_simp [hne]
    have hmaj_base : Summable (fun p : {p : ℕ // N < p} ↦
        Real.exp (-τ) * ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1))) :=
      (summable_choose_add_three_mul_pow_gt N hw_nn (hw_le.trans_lt hθ₁)).mul_left
        (Real.exp (-τ) * ‖c‖)
    have hmaj_sum : Summable (fun p : {p : ℕ // 2 ≤ p ∧ N < p} ↦
        Real.exp (-τ) * ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1))) :=
      (hmaj_base.comp_injective hι).congr fun _ ↦ rfl
    have hG_abs : Summable (fun p : {p : ℕ // 2 ≤ p ∧ N < p} ↦ |F p τ|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hmaj_sum
    have hsum_gt : (∑' p : {p : ℕ // 2 ≤ p ∧ N < p},
        (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) ≤
        (Nat.choose (N + 4) 3 : ℝ) * lambdaMajorant θ * w ^ N := by
      rw [show (fun p : {p : ℕ // 2 ≤ p ∧ N < p} ↦
          (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) =
          fun p ↦ (Nat.choose ((e p).1 + 3) 3 : ℝ) * w ^ ((e p).1 - 1) from rfl,
        e.tsum_eq fun p : {p : ℕ // N < p} ↦ (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)]
      exact sum_choose_add_three_mul_pow_le N hw_nn hw_le hθ₁
    have hnorm_G : |G τ| ≤ ∑' p : {p : ℕ // 2 ≤ p ∧ N < p}, |F p τ| := by
      have h1 : ‖∑' p : {p : ℕ // 2 ≤ p ∧ N < p}, F p τ‖ ≤
          ∑' p : {p : ℕ // 2 ≤ p ∧ N < p}, ‖F p τ‖ :=
        norm_tsum_le_tsum_norm (hG_abs.congr fun p ↦ (Real.norm_eq_abs (F p τ)).symm)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans_eq (tsum_congr fun p ↦ Real.norm_eq_abs (F p τ))
    calc
      |G τ| ≤ ∑' p : {p : ℕ // 2 ≤ p ∧ N < p}, |F p τ| := hnorm_G
      _ ≤ ∑' p : {p : ℕ // 2 ≤ p ∧ N < p},
          Real.exp (-τ) * ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1)) :=
          hG_abs.tsum_le_tsum hterm_le hmaj_sum
      _ = Real.exp (-τ) * ‖c‖ * ∑' p : {p : ℕ // 2 ≤ p ∧ N < p},
          (Nat.choose (p.1 + 3) 3 : ℝ) * w ^ (p.1 - 1) := tsum_mul_left
      _ ≤ Real.exp (-τ) * ‖c‖ * ((Nat.choose (N + 4) 3 : ℝ) * lambdaMajorant θ * w ^ N) :=
          mul_le_mul_of_nonneg_left hsum_gt (by positivity)
      _ = M * (Real.exp (-τ) * τ ^ N) := by
          change Real.exp (-τ) * ‖c‖ *
              ((Nat.choose (N + 4) 3 : ℝ) * lambdaMajorant θ * (C * ‖c‖ * τ) ^ N) =
            (lambdaMajorant θ * (Nat.choose (N + 4) 3 : ℝ) * C ^ N * ‖c‖ ^ (N + 1)) *
              (Real.exp (-τ) * τ ^ N)
          rw [mul_pow, mul_pow, pow_succ]; ring
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_tsum
        (fun p ↦ ((((Real.continuous_exp.comp continuous_neg).mul
          (continuous_pow (p.1 - 1))).mul_const _).div_const _).comp continuous_subtype_val)
        hbound_sum (fun p x ↦ hF_le p x.1 x.2))
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 T :=
    hG_cont.intervalIntegrable_of_Icc hT.le
  have hint_exp : (∫ τ in (0 : ℝ)..T, Real.exp (-τ) * τ ^ N) ≤ (N.factorial : ℝ) := by
    have hP : TauCeti.regularizedGamma ((N + 1 : ℕ) : ℝ) T ≤ 1 :=
      TauCeti.regularizedGamma_le_one ((N + 1 : ℕ) : ℝ) T
    rw [regularizedGamma_nat_eq_integral (by omega : 1 ≤ N + 1) hT.le, Nat.add_sub_cancel] at hP
    exact (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp hP
  have hnorm_int : |∫ τ in (0 : ℝ)..T, G τ| ≤ ∫ τ in (0 : ℝ)..T, |G τ| := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm hT.le
      (f := G) (μ := MeasureTheory.volume)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans_eq (intervalIntegral.integral_congr fun τ _ ↦ Real.norm_eq_abs (G τ))
  calc
    |∫ τ in (0 : ℝ)..T, G τ|
        ≤ ∫ τ in (0 : ℝ)..T, |G τ| := hnorm_int
    _ ≤ ∫ τ in (0 : ℝ)..T, M * (Real.exp (-τ) * τ ^ N) :=
          intervalIntegral.integral_mono_on hT.le hG_int.norm
            ((continuous_const.mul ((Real.continuous_exp.comp continuous_neg).mul
              (continuous_pow N))).intervalIntegrable 0 T) hG_bound
    _ = M * ∫ τ in (0 : ℝ)..T, Real.exp (-τ) * τ ^ N :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ M * (N.factorial : ℝ) := mul_le_mul_of_nonneg_left hint_exp hM_nn
    _ = (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
          (C * ‖c‖) ^ (N + 1) := by
          change (lambdaMajorant θ * (Nat.choose (N + 4) 3 : ℝ) * C ^ N * ‖c‖ ^ (N + 1)) *
              (N.factorial : ℝ) =
            (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
              (C * ‖c‖) ^ (N + 1)
          rw [mul_pow, pow_succ, pow_succ]; field_simp [hC.ne']

/-- Head-free master error bound ($N = 1$) for $\mathbf{c} \neq 0$. -/
theorem master_error_bound_head_free {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 1, homogPartReal β p c| ≤
      (lambdaMajorant θ / C) * (Nat.choose 5 3 : ℝ) * ((1 : ℕ).factorial : ℝ) *
        (C * ‖c‖) ^ 2 := by
  rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.sum_empty, sub_zero,
    summationRule_eq_tsum hC hk hθ₀ hθ₁ hβ c]
  let e : {p : ℕ // 1 < p} ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun p ↦ ⟨p.1, by omega⟩, invFun := fun p ↦ ⟨p.1, by omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← e.tsum_eq fun p : {p : ℕ // 2 ≤ p} ↦
    TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * homogPartReal β p.1 c]
  simpa [e] using tail_error_bound hC hk hθ₀ hθ₁ hβ hc le_rfl

private lemma head_error_bound {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {N : ℕ} (hNT : (N : ℝ) ≤ cutHeight C k θ c + 1) :
    |∑ p ∈ Finset.Icc 2 N,
        Real.regularizedUpperGamma (p : ℝ) (cutHeight C k θ c) * homogPartReal β p c| ≤
      (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) := by
  set T : ℝ := cutHeight C k θ c
  have hT : 0 < T := cutHeight_pos hC hk hθ₀ hc
  have hterm : ∀ p ∈ Finset.Icc 2 N,
      |Real.regularizedUpperGamma (p : ℝ) T * homogPartReal β p c| ≤
      ‖c‖ * Real.exp (-T) * ((p : ℝ) * (Nat.choose (p + 3) 3 : ℝ) * θ ^ (p - 1)) := by
    intro p hp
    rcases Finset.mem_Icc.mp hp with ⟨hp2, hpN⟩
    have hTp : (p : ℝ) - 1 ≤ T := by have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hpN; linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hQ_pos : 0 < Real.regularizedUpperGamma (p : ℝ) T :=
      Real.regularizedUpperGamma_pos hp_pos T
    have hQ_le := regularizedUpperGamma_nat_le (by omega : 1 ≤ p) hTp hT
    have hb_le := abs_homogPartReal_le hβ hp2 c
    have hfac_ne : ((p - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : ‖c‖ ^ p = ‖c‖ * ‖c‖ ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hxT_nn : 0 ≤ C * ‖c‖ * T := by positivity
    have hxT_le : C * ‖c‖ * T ≤ θ := mul_norm_mul_cutHeight_le hC hk hθ₀.le c
    rw [abs_mul, abs_of_pos hQ_pos]
    calc
      Real.regularizedUpperGamma (p : ℝ) T * |homogPartReal β p c|
          ≤ ((p : ℝ) * T ^ (p - 1) * Real.exp (-T) / ((p - 1).factorial : ℝ)) *
              (((p - 1).factorial : ℝ) * C ^ (p - 1) *
                (Nat.choose (p + 3) 3 : ℝ) * ‖c‖ ^ p) :=
            mul_le_mul hQ_le hb_le (abs_nonneg _) (hQ_pos.le.trans hQ_le)
      _ = ‖c‖ * Real.exp (-T) *
            ((p : ℝ) * (Nat.choose (p + 3) 3 : ℝ) * (C * ‖c‖ * T) ^ (p - 1)) := by
            rw [hpow, mul_pow, mul_pow]; field_simp [hfac_ne]
      _ ≤ ‖c‖ * Real.exp (-T) *
            ((p : ℝ) * (Nat.choose (p + 3) 3 : ℝ) * θ ^ (p - 1)) := by gcongr
  have hg_sum := hasSum_gMajorant hθ₀.le hθ₁
  let s : Finset {p : ℕ // 2 ≤ p} :=
    (Finset.Icc 2 N).attach.map
      ⟨fun p ↦ ⟨p.1, (Finset.mem_Icc.mp p.2).1⟩,
       fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hfin_le : (∑ p ∈ Finset.Icc 2 N,
      (p : ℝ) * (Nat.choose (p + 3) 3 : ℝ) * θ ^ (p - 1)) ≤ gMajorant θ := by
    have hbij : (∑ p ∈ Finset.Icc 2 N,
        (p : ℝ) * (Nat.choose (p + 3) 3 : ℝ) * θ ^ (p - 1)) =
        ∑ p ∈ s, (p.1 : ℝ) * (Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1) :=
      Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_Icc.mp hp).1⟩)
        (fun p hp ↦ Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun p hp ↦ by obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_map.mp hp; exact ⟨q, hq, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    exact (hg_sum.summable.sum_le_tsum s fun _ _ ↦ by positivity).trans_eq hg_sum.tsum_eq
  calc
    |∑ p ∈ Finset.Icc 2 N, Real.regularizedUpperGamma (p : ℝ) T * homogPartReal β p c|
        ≤ ∑ p ∈ Finset.Icc 2 N,
            |Real.regularizedUpperGamma (p : ℝ) T * homogPartReal β p c| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.Icc 2 N, ‖c‖ * Real.exp (-T) *
          ((p : ℝ) * (Nat.choose (p + 3) 3 : ℝ) * θ ^ (p - 1)) := Finset.sum_le_sum hterm
    _ = ‖c‖ * Real.exp (-T) * ∑ p ∈ Finset.Icc 2 N,
          (p : ℝ) * (Nat.choose (p + 3) 3 : ℝ) * θ ^ (p - 1) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ ‖c‖ * Real.exp (-T) * gMajorant θ := mul_le_mul_of_nonneg_left hfin_le (by positivity)
    _ = (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-T) := by field_simp [hC.ne']

/-- Theorem `thm:master` (Theorem 1.2(ii)): two-term master error estimate
$\left|\mathcal{S} B(\mathbf{c}) - \sum_{p = 2}^{N} b_p(\mathbf{c})\right| \le
\frac{\Lambda(\vartheta)}{C} \binom{N+4}{3} N! \, x^{N+1} +
\frac{G(\vartheta)}{C} x e^{-T}$ for $1 \le N \le T(\mathbf{c}) + 1$ (with the head term
vanishing at $N = 1$). -/
theorem master_error_bound {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ cutHeight C k θ c + 1) :
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
      (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖c‖) ^ (N + 1) +
      (if N = 1 then 0 else
        (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c)) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp only [↓reduceIte, add_zero]
    exact master_error_bound_head_free hC hk hθ₀ hθ₁ hβ hc
  · simp only [show N ≠ 1 by omega, ↓reduceIte]
    set T : ℝ := cutHeight C k θ c
    rw [summationRule_eq_tsum hC hk hθ₀ hθ₁ hβ c,
      tsum_Icc_add_tsum_gt (fun p ↦ TauCeti.regularizedGamma (p : ℝ) T * homogPartReal β p c)
        (summable_regularizedGamma_mul_homogPartReal hC hk hθ₀ hθ₁ hβ c) hN]
    have hdecomp : ((∑ p ∈ Finset.Icc 2 N,
          TauCeti.regularizedGamma (p : ℝ) T * homogPartReal β p c) +
        ∑' p : {p : ℕ // N < p},
          TauCeti.regularizedGamma (p.1 : ℝ) T * homogPartReal β p.1 c) -
        ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c =
        (∑' p : {p : ℕ // N < p},
          TauCeti.regularizedGamma (p.1 : ℝ) T * homogPartReal β p.1 c) -
        ∑ p ∈ Finset.Icc 2 N,
          Real.regularizedUpperGamma (p : ℝ) T * homogPartReal β p c := by
      have hsum_eq : ∑ p ∈ Finset.Icc 2 N,
          (TauCeti.regularizedGamma (p : ℝ) T * homogPartReal β p c - homogPartReal β p c) =
          -∑ p ∈ Finset.Icc 2 N,
            Real.regularizedUpperGamma (p : ℝ) T * homogPartReal β p c := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by have := (Finset.mem_Icc.mp hp).1; positivity
        rw [Real.regularizedUpperGamma_eq_one_sub hp_pos T]
        ring
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib, hsum_eq]
      ring
    rw [hdecomp]
    exact (abs_sub _ _).trans
      (add_le_add (tail_error_bound hC hk hθ₀ hθ₁ hβ hc hN)
        (head_error_bound hC hk hθ₀ hθ₁ hβ hc hNT))

/-- Unbranched two-term master error estimate without `if N = 1`. -/
theorem master_error_bound_unbranched {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ cutHeight C k θ c + 1) :
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
      (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖c‖) ^ (N + 1) +
      (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) := by
  refine (master_error_bound hC hk hθ₀ hθ₁ hβ hc hN hNT).trans ?_
  split_ifs
  · have := gMajorant_nonneg hθ₀.le hθ₁
    linarith [show 0 ≤ (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) by positivity]
  · exact le_rfl

/-- All-$\mathbf{c}$ variant of `master_error_bound` (including $\mathbf{c} = 0$ when $N = 1$). -/
theorem master_error_bound_all {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) {N : ℕ} (hN : 1 ≤ N) (hNT : (N : ℝ) ≤ cutHeight C k θ c + 1) :
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
      (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖c‖) ^ (N + 1) +
      (if N = 1 then 0 else
        (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c)) := by
  by_cases hc : c = 0
  · subst hc
    rw [cutHeight_zero C hk θ, zero_add] at hNT
    have hN1 : N = 1 := by
      have hle : N ≤ 1 := Nat.cast_le.mp (by simpa using hNT : (N : ℝ) ≤ (1 : ℕ))
      omega
    subst hN1; simp
  · exact master_error_bound hC hk hθ₀ hθ₁ hβ hc hN hNT

/-- All-$\mathbf{c}$ unbranched variant of `master_error_bound`. -/
theorem master_error_bound_unbranched_all {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) {N : ℕ} (hN : 1 ≤ N) (hNT : (N : ℝ) ≤ cutHeight C k θ c + 1) :
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
      (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖c‖) ^ (N + 1) +
      (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) := by
  refine (master_error_bound_all hC hk hθ₀ hθ₁ hβ c hN hNT).trans ?_
  split_ifs
  · have := gMajorant_nonneg hθ₀.le hθ₁
    linarith [show 0 ≤ (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) by positivity]
  · exact le_rfl

/-- Binomial upper bound $\binom{N + 4}{3} \le 11 \cdot 2^N$ for all $N \in \mathbb{N}$. -/
theorem choose_add_four_le_mul_two_pow (N : ℕ) : Nat.choose (N + 4) 3 ≤ 11 * 2 ^ N := by
  have hcube : ∀ n : ℕ, (n + 4) ^ 3 ≤ 66 * 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have hstep : (n + 5) ^ 3 ≤ 2 * (n + 4) ^ 3 := by
        have hdiff : 2 * (n + 4) ^ 3 = (n + 5) ^ 3 + (n ^ 3 + 9 * n ^ 2 + 21 * n + 3) := by ring
        omega
      calc
        (n + 1 + 4) ^ 3 = (n + 5) ^ 3 := by ring_nf
        _ ≤ 2 * (n + 4) ^ 3 := hstep
        _ ≤ 2 * (66 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
        _ = 66 * 2 ^ (n + 1) := by ring
  have hdesc : 6 * Nat.choose (N + 4) 3 = (N + 4) * (N + 3) * (N + 2) := by
    have h1 : 6 * Nat.choose (N + 4) 3 = Nat.descFactorial (N + 4) 3 := by
      simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose (N + 4) 3).symm
    have h2 : Nat.descFactorial (N + 4) 3 = (N + 4) * (N + 3) * (N + 2) := by
      simp [Nat.descFactorial_succ, mul_assoc]; ring
    exact h1.trans h2
  have hmul : 6 * Nat.choose (N + 4) 3 ≤ 6 * (11 * 2 ^ N) := by
    calc
      6 * Nat.choose (N + 4) 3 = (N + 4) * (N + 3) * (N + 2) := hdesc
      _ ≤ (N + 4) * (N + 4) * (N + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = (N + 4) ^ 3 := by ring
      _ ≤ 66 * 2 ^ N := hcube N
      _ = 6 * (11 * 2 ^ N) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private lemma gevrey_tail_le {C θ : ℝ} (hC : 0 < C) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (c : Fin 4 → ℝ) (N : ℕ) :
    (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖c‖) ^ (N + 1) ≤
      11 * lambdaMajorant θ * (N.factorial : ℝ) * (2 * C * ‖c‖) ^ N * ‖c‖ := by
  have hch : (Nat.choose (N + 4) 3 : ℝ) ≤ 11 * (2 : ℝ) ^ N := by
    exact_mod_cast choose_add_four_le_mul_two_pow N
  have hlam : 0 ≤ lambdaMajorant θ := lambdaMajorant_nonneg hθ₀.le hθ₁
  calc
    (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖c‖) ^ (N + 1)
        ≤ (lambdaMajorant θ / C) * (11 * (2 : ℝ) ^ N) * (N.factorial : ℝ) *
            (C * ‖c‖) ^ (N + 1) := by gcongr
    _ = 11 * lambdaMajorant θ * (N.factorial : ℝ) * (2 * C * ‖c‖) ^ N * ‖c‖ := by
        rw [pow_succ, mul_pow, mul_pow]; field_simp [hC.ne']; ring

/-- Corollary `cor:gevrey(a)`: uniform Gevrey-1 remainder bound
$\left|\mathcal{S} B(\mathbf{c}) - \sum_{p = 2}^{N} b_p(\mathbf{c})\right| \le
11 \Lambda(\vartheta) N! \, (2 C \|\mathbf{c}\|_\infty)^N \|\mathbf{c}\|_\infty +
\frac{G(\vartheta)}{C} x e^{-T}$ for $1 \le N \le T(\mathbf{c}) + 1$. -/
theorem gevrey_remainder_bound {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ cutHeight C k θ c + 1) :
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
      11 * lambdaMajorant θ * (N.factorial : ℝ) * (2 * C * ‖c‖) ^ N * ‖c‖ +
        (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) := by
  linarith [master_error_bound_unbranched hC hk hθ₀ hθ₁ hβ hc hN hNT,
    gevrey_tail_le hC hθ₀ hθ₁ c N]

/-- Branched Gevrey-1 remainder bound (with head term omitted at $N = 1$). -/
theorem gevrey_remainder_bound_ite {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ cutHeight C k θ c + 1) :
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
      11 * lambdaMajorant θ * (N.factorial : ℝ) * (2 * C * ‖c‖) ^ N * ‖c‖ +
        (if N = 1 then 0 else
          (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c)) := by
  linarith [master_error_bound hC hk hθ₀ hθ₁ hβ hc hN hNT,
    gevrey_tail_le hC hθ₀ hθ₁ c N]

/-- Exponential decay comparison
$e^{-T(\mathbf{c})} \le e^{-\vartheta_k / (C \|\mathbf{c}\|_\infty)}$ for $\mathbf{c} \neq 0$. -/
theorem exp_neg_cutHeight_le_exp_neg_thetaK_div {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 < θ) {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    Real.exp (-cutHeight C k θ c) ≤
      Real.exp (-(θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) / (C * ‖c‖)) := by
  rw [neg_div]
  exact Real.exp_le_exp.mpr (neg_le_neg (cutHeight_ge_thetaK_div hC hk hθ hc))

/-- Exponential decay comparison
$e^{-T(\mathbf{c})} \le e^{-\eta / (C \|\mathbf{c}\|_\infty)}$ for $\eta \le \vartheta_k$
and $\mathbf{c} \neq 0$. -/
theorem exp_neg_cutHeight_le_exp_neg_div {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ η : ℝ} (hθ : 0 < θ) (hη : η ≤ θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
    {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    Real.exp (-cutHeight C k θ c) ≤ Real.exp (-η / (C * ‖c‖)) := by
  refine (exp_neg_cutHeight_le_exp_neg_thetaK_div hC hk hθ hc).trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (neg_le_neg hη) (mul_pos hC (norm_pos_iff.mpr hc)).le

/-- Explicit remainder bound with $e^{-T(\mathbf{c})}$ replaced by
$e^{-\eta / (C \|\mathbf{c}\|_\infty)}$ for any $\eta \le \vartheta_k$. -/
theorem summationRule_sub_sum_le_exp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {η : ℝ} (hη : η ≤ θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ cutHeight C k θ c + 1) :
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
      (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
        (C * ‖c‖) ^ (N + 1) +
      (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-η / (C * ‖c‖)) := by
  have hg : 0 ≤ (gMajorant θ / C) * (C * ‖c‖) := by
    have := gMajorant_nonneg hθ₀.le hθ₁; positivity
  linarith [master_error_bound_unbranched hC hk hθ₀ hθ₁ hβ hc hN hNT,
    mul_le_mul_of_nonneg_left (exp_neg_cutHeight_le_exp_neg_div hC hk hθ₀ hη hc) hg]

/-- Corollary `cor:gevrey(b)` (big-$O$ form): for every $N \ge 1$,
$\mathcal{S} B(\mathbf{c}) - \sum_{p = 2}^{N} b_p(\mathbf{c}) = O(\|\mathbf{c}\|_\infty^{N+1})$
as $\mathbf{c} \to 0$. -/
theorem summationRule_isBigO_pow_succ {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {N : ℕ} (hN : 1 ≤ N) :
    (fun c : Fin 4 → ℝ ↦
        summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c) =O[𝓝 0]
      (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ (N + 1)) := by
  let θk : ℝ := θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))
  have hθk : 0 < θk := mul_pos hθ₀ (Real.rpow_pos_of_pos (by norm_num) _)
  let M : ℝ :=
    (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) * C ^ (N + 1) +
      gMajorant θ * (N.factorial : ℝ) * (C / θk) ^ N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 4 → ℝ) (by positivity : 0 < θk / (C * (N : ℝ)))]
    with c hc_ball
  rw [mem_ball_zero_iff] at hc_ball
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg c) _), Real.norm_eq_abs]
  by_cases hc0 : c = 0
  · subst hc0
    have hsum0 : ∑ p ∈ Finset.Icc 2 N, homogPartReal β p 0 = 0 :=
      Finset.sum_eq_zero fun p hp ↦
        homogPartReal_zero_of_pos β (by have := (Finset.mem_Icc.mp hp).1; omega)
    rw [hsum0]; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hNT : (N : ℝ) ≤ cutHeight C k θ c + 1 := by
      have h1 : C * ‖c‖ * (N : ℝ) ≤ θk :=
        ((mul_le_mul_of_nonneg_left hc_ball.le (by positivity : 0 ≤ C * (N : ℝ))).trans_eq
          (mul_div_cancel₀ θk (by positivity))).trans_eq' (by ring)
      have h2 : (N : ℝ) ≤ θk / (C * ‖c‖) := (le_div_iff₀' (mul_pos hC hc_pos)).mpr h1
      linarith [show θk / (C * ‖c‖) ≤ cutHeight C k θ c from cutHeight_ge_thetaK_div hC hk hθ₀ hc0]
    let y : ℝ := C * ‖c‖ / θk
    have hy : 0 < y := by positivity
    have hexp_y : Real.exp (-cutHeight C k θ c) ≤ (N.factorial : ℝ) * y ^ N := by
      have h1 : Real.exp (-cutHeight C k θ c) ≤ Real.exp (-1 / y) := by
        have heq : -1 / y = -θk / (C * ‖c‖) := by
          dsimp [y]; field_simp [hθk.ne', hC.ne', hc_pos.ne']
        rw [heq]
        exact exp_neg_cutHeight_le_exp_neg_thetaK_div hC hk hθ₀ hc0
      exact h1.trans (exp_neg_inv_le_factorial_mul_pow hy hN)
    have hlam : 0 ≤ lambdaMajorant θ := lambdaMajorant_nonneg hθ₀.le hθ₁
    have hg : 0 ≤ gMajorant θ := gMajorant_nonneg hθ₀.le hθ₁
    have hterm2 : (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) ≤
        (gMajorant θ / C) * (C * ‖c‖) * ((N.factorial : ℝ) * y ^ N) :=
      mul_le_mul_of_nonneg_left hexp_y (by positivity)
    calc
      |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c|
          ≤ (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
              (C * ‖c‖) ^ (N + 1) +
            (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) :=
            master_error_bound_unbranched hC hk hθ₀ hθ₁ hβ hc0 hN hNT
      _ ≤ (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
              (C * ‖c‖) ^ (N + 1) +
            (gMajorant θ / C) * (C * ‖c‖) * ((N.factorial : ℝ) * y ^ N) :=
            add_le_add le_rfl hterm2
      _ = M * ‖c‖ ^ (N + 1) := by
            simp only [M, y, mul_pow, div_pow, pow_succ]; field_simp [hC.ne', hθk.ne']

/-- Corollary `cor:gevrey(b)` (little-$o$ form): for every $N \in \mathbb{N}$ (including $N = 0$),
$\mathcal{S} B(\mathbf{c}) - \sum_{p = 2}^{N} b_p(\mathbf{c}) = o(\|\mathbf{c}\|_\infty^N)$ as
$\mathbf{c} \to 0$. -/
theorem summationRule_isLittleO_pow {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (N : ℕ) :
    (fun c : Fin 4 → ℝ ↦
        summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c) =o[𝓝 0]
      (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ N) := by
  have h1 : (fun c : Fin 4 → ℝ ↦ ‖c‖) =o[𝓝 0] (fun _ : Fin 4 → ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp continuous_norm.continuousAt.tendsto) ε hε] with c hc
    simpa [Real.dist_eq] using hc.le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hbig : (fun c : Fin 4 → ℝ ↦
        summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 0, homogPartReal β p c) =O[𝓝 0]
        (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨10 * lambdaMajorant θ * C, Filter.Eventually.of_forall fun c ↦ ?_⟩
      rw [Finset.Icc_eq_empty_of_lt (by decide : 0 < 2), Finset.sum_empty, sub_zero,
        Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖c‖)]
      exact abs_summationRule_le hC hk hθ₀ hθ₁ hβ c
    exact hbig.trans_isLittleO (by simpa [sq] using h1.mul h1)
  · exact (summationRule_isBigO_pow_succ hC hk hθ₀ hθ₁ hβ hN).trans_isLittleO
      (by simpa [pow_succ] using
        (Asymptotics.isBigO_refl (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ N) (𝓝 0)).mul_isLittleO h1)

/-- Corollary `cor:gevrey(c)`: one-loop remainder bound
$|\mathcal{S} B(\mathbf{c}) - b_2(\mathbf{c})| \le 40 \Lambda(\vartheta) C^2 \|\mathbf{c}\|_\infty^3
+ \frac{G(\vartheta)}{C} x e^{-T}$ for $\mathbf{c} \neq 0$ with $T(\mathbf{c}) \ge 1$. -/
theorem one_loop_remainder_bound {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) (hT : 1 ≤ cutHeight C k θ c) :
    |summationRule C k θ β c - homogPartReal β 2 c| ≤
      40 * lambdaMajorant θ * C ^ 2 * ‖c‖ ^ 3 +
        (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) := by
  have hm := master_error_bound_unbranched hC hk hθ₀ hθ₁ hβ hc (by decide : 1 ≤ 2)
    (by norm_num; linarith)
  rw [Finset.Icc_self, Finset.sum_singleton] at hm
  have hconst : (lambdaMajorant θ / C) * (Nat.choose (2 + 4) 3 : ℝ) *
      ((2 : ℕ).factorial : ℝ) * (C * ‖c‖) ^ (2 + 1) =
      40 * lambdaMajorant θ * C ^ 2 * ‖c‖ ^ 3 := by
    norm_num [show Nat.choose 6 3 = 20 by decide, Nat.factorial]
    field_simp [hC.ne']; ring
  rwa [hconst] at hm

/-- All-$\mathbf{c}$ one-loop remainder bound whenever $T(\mathbf{c}) \ge 1$ (or at
$\mathbf{c} = 0$). -/
theorem one_loop_remainder_bound_all {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) (hT : c = 0 ∨ 1 ≤ cutHeight C k θ c) :
    |summationRule C k θ β c - homogPartReal β 2 c| ≤
      40 * lambdaMajorant θ * C ^ 2 * ‖c‖ ^ 3 +
        (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) := by
  rcases hT with rfl | hT1
  · simp
  · by_cases hc : c = 0
    · subst hc; simp
    · exact one_loop_remainder_bound hC hk hθ₀ hθ₁ hβ hc hT1

/-- Corollary `cor:gevrey(c)` (asymptotic form):
$\mathcal{S} B(\mathbf{c}) - b_2(\mathbf{c}) = O(\|\mathbf{c}\|_\infty^3)$ as $\mathbf{c} \to 0$. -/
theorem one_loop_remainder_isBigO {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    (fun c : Fin 4 → ℝ ↦ summationRule C k θ β c - homogPartReal β 2 c) =O[𝓝 0]
      (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ 3) := by
  simpa [Finset.Icc_self] using summationRule_isBigO_pow_succ hC hk hθ₀ hθ₁ hβ (by decide : 1 ≤ 2)

end MasterEstimate

/-! ### Section 6: Optimal Truncation and the Domain $\mathcal{D}$ -/

section OptimalAndDomain

/-- Optimal truncation order $N^*(\mathbf{c}) = \lfloor T(\mathbf{c}) \rfloor + 1$. -/
noncomputable def optimalOrder (C : ℝ) (k : ℕ) (θ : ℝ) (c : Fin 4 → ℝ) : ℕ :=
  Nat.floor (cutHeight C k θ c) + 1

/-- Definitional unfolding of `optimalOrder`. -/
theorem optimalOrder_def (C : ℝ) (k : ℕ) (θ : ℝ) (c : Fin 4 → ℝ) :
    optimalOrder C k θ c = Nat.floor (cutHeight C k θ c) + 1 := rfl

/-- Evaluation of `optimalOrder` at the origin $0 \in \mathbb{R}^4$ for $k \ge 1$. -/
@[simp, grind =]
theorem optimalOrder_zero (C : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    optimalOrder C k θ 0 = 1 := by simp [optimalOrder_def, hk]

/-- Lower bound $T(\mathbf{c}) \ge 1$ when $0 < C \|\mathbf{c}\|_\infty \le
\min\{\vartheta_k, 1 - \vartheta\}$. -/
theorem one_le_cutHeight_of_le {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 < θ) {c : Fin 4 → ℝ} (hx0 : 0 < C * ‖c‖)
    (hx : C * ‖c‖ ≤ min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) (1 - θ)) :
    1 ≤ cutHeight C k θ c := by
  have hc : c ≠ 0 := fun h ↦ by simp [h] at hx0
  exact ((one_le_div hx0).mpr (hx.trans (min_le_left _ _))).trans
    (cutHeight_ge_thetaK_div hC hk hθ hc)

/-- Lower bound $2 \le N^*(\mathbf{c})$ when $0 < C \|\mathbf{c}\|_\infty \le
\min\{\vartheta_k, 1 - \vartheta\}$. -/
theorem two_le_optimalOrder {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 < θ) {c : Fin 4 → ℝ} (hx0 : 0 < C * ‖c‖)
    (hx : C * ‖c‖ ≤ min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) (1 - θ)) :
    2 ≤ optimalOrder C k θ c := by
  rw [optimalOrder_def]
  have h1 : 1 ≤ Nat.floor (cutHeight C k θ c) :=
    Nat.floor_pos.mpr (one_le_cutHeight_of_le hC hk hθ hx0 hx)
  omega

/-- Upper bound $(N^*(\mathbf{c}) : \mathbb{R}) \le T(\mathbf{c}) + 1$ for $C \ge 0$,
$\vartheta \ge 0$. -/
theorem optimalOrder_le_cutHeight_add_one {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) (c : Fin 4 → ℝ) :
    (optimalOrder C k θ c : ℝ) ≤ cutHeight C k θ c + 1 := by
  rw [optimalOrder_def, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (cutHeight_nonneg hC k hθ c)]

/-- Strict lower bound $T(\mathbf{c}) < N^*(\mathbf{c})$. -/
theorem cutHeight_lt_optimalOrder (C : ℝ) (k : ℕ) (θ : ℝ) (c : Fin 4 → ℝ) :
    cutHeight C k θ c < (optimalOrder C k θ c : ℝ) := by
  rw [optimalOrder_def, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one (cutHeight C k θ c)

private lemma thirty_six_mul_sqrt_two_mul_exp_one_le :
    (36 : ℝ) * Real.sqrt 2 * Real.exp 1 ≤ 139 := by
  have hs2 : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.sqrt_nonneg 2]

/-- Theorem `thm:optimal` (Theorem 1.2(iii), primary exponential bound): for
$0 < x := C \|\mathbf{c}\|_\infty \le \min\{\vartheta_k, 1 - \vartheta\}$,
$\left|\mathcal{S} B(\mathbf{c}) - \sum_{p = 2}^{N^*(\mathbf{c})} b_p(\mathbf{c})\right| \le
\frac{G(\vartheta) + 139 \Lambda(\vartheta) x^{-5/2}}{C} e^{-\vartheta_k / x}$. -/
theorem optimal_truncation_bound {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hx0 : 0 < C * ‖c‖)
    (hx : C * ‖c‖ ≤ min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) (1 - θ)) :
    |summationRule C k θ β c -
        ∑ p ∈ Finset.Icc 2 (optimalOrder C k θ c), homogPartReal β p c| ≤
      ((gMajorant θ + 139 * lambdaMajorant θ * (C * ‖c‖) ^ (-(5 : ℝ) / 2)) / C) *
        Real.exp (-(θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) / (C * ‖c‖)) := by
  set x : ℝ := C * ‖c‖
  set θk : ℝ := θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))
  set T : ℝ := cutHeight C k θ c
  set N : ℕ := optimalOrder C k θ c
  have hc : c ≠ 0 := fun h ↦ by simp [x, h] at hx0
  have hx_θk : x ≤ θk := hx.trans (min_le_left _ _)
  have hx_1θ : x ≤ 1 - θ := hx.trans (min_le_right _ _)
  have hx_le1 : x ≤ 1 := by linarith
  have hθk_le_θ : θk ≤ θ := by
    have hexp_np : -(1 : ℝ) / (2 * (k : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    simpa [θk] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_np) hθ₀.le
  have hT_ge : θk / x ≤ T := cutHeight_ge_thetaK_div hC hk hθ₀ hc
  have hN1 : 1 ≤ N := by have := two_le_optimalOrder hC hk hθ₀ hx0 hx; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNT : (N : ℝ) ≤ T + 1 := optimalOrder_le_cutHeight_add_one hC.le k hθ₀.le c
  have hTN : T < (N : ℝ) := cutHeight_lt_optimalOrder C k θ c
  have hm := master_error_bound_unbranched hC hk hθ₀ hθ₁ hβ hc hN1 hNT
  have hexp_T : Real.exp (-T) ≤ Real.exp (-θk / x) :=
    exp_neg_cutHeight_le_exp_neg_thetaK_div hC hk hθ₀ hc
  have hg : 0 ≤ gMajorant θ := gMajorant_nonneg hθ₀.le hθ₁
  have hlam : 0 ≤ lambdaMajorant θ := lambdaMajorant_nonneg hθ₀.le hθ₁
  have hhead : (gMajorant θ / C) * x * Real.exp (-T) ≤
      (gMajorant θ / C) * Real.exp (-θk / x) := by
    calc
      (gMajorant θ / C) * x * Real.exp (-T)
          ≤ (gMajorant θ / C) * 1 * Real.exp (-θk / x) := by gcongr
      _ = (gMajorant θ / C) * Real.exp (-θk / x) := by ring
  have hxT : x * T ≤ θ := mul_norm_mul_cutHeight_le hC hk hθ₀.le c
  have hNx_le1 : (N : ℝ) * x ≤ 1 := by
    calc
      (N : ℝ) * x ≤ (T + 1) * x := mul_le_mul_of_nonneg_right hNT hx0.le
      _ = x * T + x := by ring
      _ ≤ θ + (1 - θ) := add_le_add hxT hx_1θ
      _ = 1 := by ring
  have hexp_N : Real.exp (-(N : ℝ)) ≤ Real.exp (-θk / x) := by
    rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg (hT_ge.trans hTN.le))
  have hN_le_2x : (N : ℝ) ≤ 2 / x := by
    have hT_le : T ≤ θ / x := (le_div_iff₀' hx0).mpr hxT
    calc
      (N : ℝ) ≤ T + 1 := hNT
      _ ≤ θ / x + 1 := by linarith
      _ ≤ 1 / x + 1 / x := add_le_add
          (div_le_div_of_nonneg_right hθ₁.le hx0.le)
          ((one_le_div hx0).mpr hx_le1)
      _ = 2 / x := by ring
  have hsqrt_N : Real.sqrt N ≤ Real.sqrt 2 * x ^ (-(1 : ℝ) / 2) := by
    calc
      Real.sqrt N ≤ Real.sqrt (2 / x) := Real.sqrt_le_sqrt hN_le_2x
      _ = Real.sqrt 2 * (Real.sqrt x)⁻¹ := by
          rw [div_eq_mul_inv, Real.sqrt_mul zero_le_two, Real.sqrt_inv]
      _ = Real.sqrt 2 * x ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow x, neg_div, Real.rpow_neg hx0.le]
  have hfac_pow : (N.factorial : ℝ) * x ^ N ≤
      Real.exp 1 * (Real.sqrt 2 * x ^ (-(1 : ℝ) / 2)) * Real.exp (-θk / x) := by
    have hrpow_N : (N : ℝ) ^ ((N : ℝ) + 1 / 2) = (N : ℝ) ^ N * Real.sqrt N := by
      rw [Real.rpow_add hN_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hpow_le : ((N : ℝ) * x) ^ N ≤ 1 := pow_le_one₀ (by positivity) hNx_le1
    calc
      (N.factorial : ℝ) * x ^ N
          ≤ (Real.exp 1 * ((N : ℝ) ^ N * Real.sqrt N) * Real.exp (-(N : ℝ))) * x ^ N := by
            rw [← hrpow_N]
            exact mul_le_mul_of_nonneg_right (stirling_upper hN1) (pow_nonneg hx0.le N)
      _ = Real.exp 1 * Real.sqrt N * ((N : ℝ) * x) ^ N * Real.exp (-(N : ℝ)) := by
            rw [mul_pow]; ring
      _ ≤ Real.exp 1 * (Real.sqrt 2 * x ^ (-(1 : ℝ) / 2)) * 1 * Real.exp (-θk / x) := by gcongr
      _ = Real.exp 1 * (Real.sqrt 2 * x ^ (-(1 : ℝ) / 2)) * Real.exp (-θk / x) := by ring
  have hz3 : x ^ (-3 : ℤ) = x ^ (-3 : ℝ) := by
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_neg hx0.le]
    norm_num
  have hch_le : (Nat.choose (N + 4) 3 : ℝ) ≤ 36 * x ^ (-3 : ℤ) := by
    have hdesc : (6 : ℝ) * (Nat.choose (N + 4) 3 : ℝ) =
        ((N : ℝ) + 4) * ((N : ℝ) + 3) * ((N : ℝ) + 2) := by
      have h1 : 6 * Nat.choose (N + 4) 3 = Nat.descFactorial (N + 4) 3 := by
        simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose (N + 4) 3).symm
      have h2 : Nat.descFactorial (N + 4) 3 = (N + 4) * (N + 3) * (N + 2) := by
        simp [Nat.descFactorial_succ, mul_assoc]; ring
      exact_mod_cast (h1.trans h2)
    have h1x : 1 ≤ 1 / x := (one_le_div hx0).mpr hx_le1
    have hN4 : (N : ℝ) + 4 ≤ 6 / x := by
      calc
        (N : ℝ) + 4 ≤ 2 / x + 4 := by linarith
        _ = 2 * (1 / x) + 4 * 1 := by ring
        _ ≤ 2 * (1 / x) + 4 * (1 / x) := by gcongr
        _ = 6 / x := by ring
    have hpow3 : (6 / x) ^ 3 = 216 * x ^ (-3 : ℤ) := by
      rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
      norm_num
    have hcube : ((N : ℝ) + 4) ^ 3 ≤ 216 * x ^ (-3 : ℤ) :=
      (pow_le_pow_left₀ (by positivity) hN4 3).trans_eq hpow3
    nlinarith [show ((N : ℝ) + 4) * ((N : ℝ) + 3) * ((N : ℝ) + 2) ≤ ((N : ℝ) + 4) ^ 3 by nlinarith]
  have hrpow_52 : x ^ (-3 : ℤ) * x ^ (-(1 : ℝ) / 2) * x = x ^ (-(5 : ℝ) / 2) := by
    rw [hz3]
    conv_lhs => enter [2]; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have htail : (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
      x ^ (N + 1) ≤
      (139 * lambdaMajorant θ * x ^ (-(5 : ℝ) / 2) / C) * Real.exp (-θk / x) := by
    calc
      (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) * x ^ (N + 1)
          = (lambdaMajorant θ / C) *
              ((Nat.choose (N + 4) 3 : ℝ) * ((N.factorial : ℝ) * x ^ N) * x) := by
            rw [pow_succ]; ring
      _ ≤ (lambdaMajorant θ / C) *
            ((36 * x ^ (-3 : ℤ)) *
              (Real.exp 1 * (Real.sqrt 2 * x ^ (-(1 : ℝ) / 2)) * Real.exp (-θk / x)) * x) := by
            gcongr
      _ = (lambdaMajorant θ / C) * (36 * Real.sqrt 2 * Real.exp 1) *
            (x ^ (-3 : ℤ) * x ^ (-(1 : ℝ) / 2) * x) * Real.exp (-θk / x) := by ring
      _ ≤ (lambdaMajorant θ / C) * 139 * x ^ (-(5 : ℝ) / 2) * Real.exp (-θk / x) := by
            rw [hrpow_52]; gcongr; exact thirty_six_mul_sqrt_two_mul_exp_one_le
      _ = (139 * lambdaMajorant θ * x ^ (-(5 : ℝ) / 2) / C) * Real.exp (-θk / x) := by ring
  calc
    |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c|
        ≤ (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
            x ^ (N + 1) + (gMajorant θ / C) * x * Real.exp (-T) := hm
    _ ≤ (139 * lambdaMajorant θ * x ^ (-(5 : ℝ) / 2) / C) * Real.exp (-θk / x) +
          (gMajorant θ / C) * Real.exp (-θk / x) := add_le_add htail hhead
    _ = ((gMajorant θ + 139 * lambdaMajorant θ * x ^ (-(5 : ℝ) / 2)) / C) *
          Real.exp (-θk / x) := by ring

private lemma rpow_mul_exp_neg_le {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    u ^ a * Real.exp (-b * u) ≤ (a / (Real.exp 1 * b)) ^ a := by
  have hlog : Real.log (b * u / a) ≤ b * u / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hmul : a * Real.log (b * u / a) ≤ b * u - a := by
    have h1 := mul_le_mul_of_nonneg_left hlog ha.le
    have h2 : a * (b * u / a - 1) = b * u - a := by field_simp [ha.ne']
    linarith
  have hbase_pos : 0 < a / (Real.exp 1 * b) := by positivity
  have hexp_ineq : a * Real.log u - b * u ≤ a * Real.log (a / (Real.exp 1 * b)) := by
    have hlog1 : Real.log (b * u / a) = Real.log b + Real.log u - Real.log a := by
      rw [Real.log_div (mul_pos hb hu).ne' ha.ne', Real.log_mul hb.ne' hu.ne']
    have hlog2 : Real.log (a / (Real.exp 1 * b)) = Real.log a - 1 - Real.log b := by
      rw [Real.log_div ha.ne' (mul_pos (Real.exp_pos 1) hb).ne',
        Real.log_mul (Real.exp_pos 1).ne' hb.ne', Real.log_exp]; ring
    rw [hlog1] at hmul; rw [hlog2]; linarith
  have hexp := Real.exp_le_exp.mpr hexp_ineq
  have hlhs : Real.exp (a * Real.log u - b * u) = u ^ a * Real.exp (-b * u) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm a (Real.log u), ← Real.rpow_def_of_pos hu, neg_mul]
  have hrhs : Real.exp (a * Real.log (a / (Real.exp 1 * b))) = (a / (Real.exp 1 * b)) ^ a := by
    rw [mul_comm a, ← Real.rpow_def_of_pos hbase_pos]
  rwa [hlhs, hrhs] at hexp

/-- Theorem `thm:optimal` (Theorem 1.2(iii), sub-optimal exponential rate $\eta < \vartheta_k$):
for every $\eta < \vartheta_k$,
$\left|\mathcal{S} B(\mathbf{c}) - \sum_{p = 2}^{N^*(\mathbf{c})} b_p(\mathbf{c})\right| \le
\frac{K}{C} e^{-\eta / x}$ with
$K = G(\vartheta) + 139 \Lambda(\vartheta)
\left(\frac{5}{2 e (\vartheta_k - \eta)}\right)^{5/2}$. -/
theorem optimal_truncation_bound_exp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {η : ℝ} (hη : η < θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
    {c : Fin 4 → ℝ} (hx0 : 0 < C * ‖c‖)
    (hx : C * ‖c‖ ≤ min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) (1 - θ)) :
    |summationRule C k θ β c -
        ∑ p ∈ Finset.Icc 2 (optimalOrder C k θ c), homogPartReal β p c| ≤
      ((gMajorant θ + 139 * lambdaMajorant θ *
          (5 / (2 * Real.exp 1 * (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) - η))) ^
            ((5 : ℝ) / 2)) / C) *
        Real.exp (-η / (C * ‖c‖)) := by
  set x : ℝ := C * ‖c‖
  set θk : ℝ := θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))
  have hopt := optimal_truncation_bound hC hk hθ₀ hθ₁ hβ hx0 hx
  have hexp_split : Real.exp (-θk / x) = Real.exp (-(θk - η) / x) * Real.exp (-η / x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp (-θk / x) ≤ Real.exp (-η / x) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hη.le) hx0.le)
  have hrpow_le : x ^ (-(5 : ℝ) / 2) * Real.exp (-(θk - η) / x) ≤
      (5 / (2 * Real.exp 1 * (θk - η))) ^ ((5 : ℝ) / 2) := by
    have hsup := rpow_mul_exp_neg_le (a := (5 : ℝ) / 2) (b := θk - η) (u := x⁻¹)
      (by norm_num) (sub_pos.mpr hη) (inv_pos.mpr hx0)
    have hu : (x⁻¹) ^ ((5 : ℝ) / 2) = x ^ (-(5 : ℝ) / 2) := by
      rw [Real.inv_rpow hx0.le, neg_div, Real.rpow_neg hx0.le]
    have hbase : ((5 : ℝ) / 2) / (Real.exp 1 * (θk - η)) = 5 / (2 * Real.exp 1 * (θk - η)) := by
      rw [div_div]; ring
    rwa [hu, show -(θk - η) * x⁻¹ = -(θk - η) / x by ring, hbase] at hsup
  have hg : 0 ≤ gMajorant θ := gMajorant_nonneg hθ₀.le hθ₁
  have hlam : 0 ≤ lambdaMajorant θ := lambdaMajorant_nonneg hθ₀.le hθ₁
  calc
    |summationRule C k θ β c -
        ∑ p ∈ Finset.Icc 2 (optimalOrder C k θ c), homogPartReal β p c|
        ≤ ((gMajorant θ + 139 * lambdaMajorant θ * x ^ (-(5 : ℝ) / 2)) / C) *
            Real.exp (-θk / x) := hopt
    _ = (gMajorant θ / C) * Real.exp (-θk / x) +
          (139 * lambdaMajorant θ / C) *
            (x ^ (-(5 : ℝ) / 2) * Real.exp (-(θk - η) / x)) * Real.exp (-η / x) := by
          rw [hexp_split]; ring
    _ ≤ (gMajorant θ / C) * Real.exp (-η / x) +
          (139 * lambdaMajorant θ / C) *
            (5 / (2 * Real.exp 1 * (θk - η))) ^ ((5 : ℝ) / 2) * Real.exp (-η / x) := by gcongr
    _ = ((gMajorant θ + 139 * lambdaMajorant θ *
            (5 / (2 * Real.exp 1 * (θk - η))) ^ ((5 : ℝ) / 2)) / C) *
          Real.exp (-η / x) := by ring

/-- `AdmissibleParams` wrapper for `optimal_truncation_bound`. -/
theorem optimal_truncation_bound_admissible {C : ℝ} (hC : 0 < C) (p : AdmissibleParams)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c : Fin 4 → ℝ}
    (hx0 : 0 < C * ‖c‖) (hx : C * ‖c‖ ≤ min p.thetaK (1 - p.θ)) :
    |summationRule C p.k p.θ β c -
        ∑ q ∈ Finset.Icc 2 (optimalOrder C p.k p.θ c), homogPartReal β q c| ≤
      ((gMajorant p.θ + 139 * lambdaMajorant p.θ * (C * ‖c‖) ^ (-(5 : ℝ) / 2)) / C) *
        Real.exp (-p.thetaK / (C * ‖c‖)) := by
  rw [AdmissibleParams.thetaK_def] at hx ⊢
  exact optimal_truncation_bound hC p.hk p.hθ₀ p.hθ₁ hβ hx0 hx

/-- `AdmissibleParams` wrapper for `optimal_truncation_bound_exp`. -/
theorem optimal_truncation_bound_exp_admissible {C : ℝ} (hC : 0 < C) (p : AdmissibleParams)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {η : ℝ} (hη : η < p.thetaK)
    {c : Fin 4 → ℝ} (hx0 : 0 < C * ‖c‖) (hx : C * ‖c‖ ≤ min p.thetaK (1 - p.θ)) :
    |summationRule C p.k p.θ β c -
        ∑ q ∈ Finset.Icc 2 (optimalOrder C p.k p.θ c), homogPartReal β q c| ≤
      ((gMajorant p.θ + 139 * lambdaMajorant p.θ *
          (5 / (2 * Real.exp 1 * (p.thetaK - η))) ^ ((5 : ℝ) / 2)) / C) *
        Real.exp (-η / (C * ‖c‖)) := by
  rw [AdmissibleParams.thetaK_def] at hη hx ⊢
  exact optimal_truncation_bound_exp hC p.hk p.hθ₀ p.hθ₁ hβ hη hx0 hx

/-- The domain $\mathcal{D} := \{\mathbf{c} \in \mathbb{R}^4 : C \, \nu_k(\mathbf{c}) < \vartheta\}$
on which the summed beta function faithfully resolves the perturbative series. -/
noncomputable def domain (C : ℝ) (k : ℕ) (θ : ℝ) : Set (Fin 4 → ℝ) :=
  {c : Fin 4 → ℝ | C * gauge k c < θ}

/-- Definitional unfolding of `domain`. -/
theorem domain_def (C : ℝ) (k : ℕ) (θ : ℝ) :
    domain C k θ = {c : Fin 4 → ℝ | C * gauge k c < θ} := rfl

/-- Membership characterization
$\mathbf{c} \in \mathcal{D} \iff C \nu_k(\mathbf{c}) < \vartheta$. -/
@[simp, grind =]
theorem mem_domain_iff {C : ℝ} {k : ℕ} {θ : ℝ} {c : Fin 4 → ℝ} :
    c ∈ domain C k θ ↔ C * gauge k c < θ := Iff.rfl

/-- The origin belongs to `domain C k θ` for $k \ge 1$ and $\vartheta > 0$. -/
theorem zero_mem_domain (C : ℝ) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    (0 : Fin 4 → ℝ) ∈ domain C k θ := by
  simpa [mem_domain_iff, hk] using hθ

/-- Nonemptiness of `domain C k θ` for $k \ge 1$ and $\vartheta > 0$. -/
theorem domain_nonempty (C : ℝ) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    (domain C k θ).Nonempty := ⟨0, zero_mem_domain C hk hθ⟩

/-- Openness of `domain C k θ` in $\mathbb{R}^4$ for $k \ge 1$. -/
theorem isOpen_domain (C : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) : IsOpen (domain C k θ) := by
  rw [domain_def]; exact isOpen_lt (continuous_const.mul (continuous_gauge hk)) continuous_const

/-- `domain C k θ` is a neighborhood of $0 \in \mathbb{R}^4$ for $k \ge 1$ and $\vartheta > 0$. -/
theorem domain_mem_nhds_zero (C : ℝ) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    domain C k θ ∈ 𝓝 (0 : Fin 4 → ℝ) :=
  (isOpen_domain C hk θ).mem_nhds (zero_mem_domain C hk hθ)

/-- Boundedness of `domain C k θ` for $C > 0$ and $k \ge 1$. -/
theorem isBounded_domain {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    Bornology.IsBounded (domain C k θ) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := max (θ / C) 0)).subset
    fun c hc ↦ ?_
  rw [mem_domain_iff] at hc
  rw [mem_closedBall_zero_iff]
  exact ((le_div_iff₀' hC).mpr ((mul_le_mul_of_nonneg_left (norm_le_gauge hk c) hC.le).trans
    hc.le)).trans (le_max_left _ _)

/-- Star-convexity of `domain C k θ` around $0 \in \mathbb{R}^4$ for $C \ge 0$, $k \ge 1$, and
$\vartheta > 0$. -/
theorem starConvex_domain {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (_hθ : 0 < θ) :
    StarConvex ℝ (0 : Fin 4 → ℝ) (domain C k θ) := by
  intro y hy a b ha hb hab
  rw [mem_domain_iff] at hy ⊢
  rw [smul_zero, zero_add, gauge_pos_smul hk hb y]
  have hb1 : b ≤ 1 := by linarith
  have hprod : 0 ≤ C * gauge k y := mul_nonneg hC (gauge_nonneg k y)
  calc
    C * (b * gauge k y) = b * (C * gauge k y) := by ring
    _ ≤ 1 * (C * gauge k y) := mul_le_mul_of_nonneg_right hb1 hprod
    _ = C * gauge k y := one_mul _
    _ < θ := hy

/-- Inclusion of the open $\ell^1$-ball $\{\|\mathbf{c}\|_1 < \vartheta / C\}$ into
`domain C k θ`. -/
theorem l1Ball_subset_domain {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    {c : Fin 4 → ℝ | l1Norm c < θ / C} ⊆ domain C k θ := by
  intro c hc
  rw [Set.mem_ofPred_eq, lt_div_iff₀' hC] at hc
  rw [mem_domain_iff]
  exact (mul_le_mul_of_nonneg_left (gauge_le_l1Norm hk c) hC.le).trans_lt hc

/-- Inclusion of `domain C k θ` into the open $\ell^\infty$-ball
$\{\|\mathbf{c}\|_\infty < \vartheta / C\}$. -/
theorem domain_subset_ball {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    domain C k θ ⊆ {c : Fin 4 → ℝ | ‖c‖ < θ / C} := by
  intro c hc
  rw [mem_domain_iff] at hc
  rw [Set.mem_ofPred_eq, lt_div_iff₀' hC]
  exact (mul_le_mul_of_nonneg_left (norm_le_gauge hk c) hC.le).trans_lt hc

/-- Characterization of the punctured domain $\mathcal{D} \setminus \{0\} =
\{\mathbf{c} \neq 0 : T(\mathbf{c}) > 1\}$. -/
theorem domain_sdiff_zero_eq {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (_ : 0 < θ) :
    domain C k θ \ {0} = {c : Fin 4 → ℝ | c ≠ 0 ∧ 1 < cutHeight C k θ c} := by
  ext c
  simp only [Set.mem_sdiff, mem_domain_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    cutHeight_def]
  rw [and_comm]
  exact and_congr_right fun hc ↦ (one_lt_div (mul_pos hC (gauge_pos hk hc))).symm

/-- Characterization of the closure $\overline{\mathcal{D}} =
\{\mathbf{c} \in \mathbb{R}^4 : C \nu_k(\mathbf{c}) \le \vartheta\}$. -/
theorem closure_domain_eq {C : ℝ} (_hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    closure (domain C k θ) = {c : Fin 4 → ℝ | C * gauge k c ≤ θ} := by
  apply subset_antisymm
  · refine closure_minimal (fun c hc ↦ le_of_lt (mem_domain_iff.mp hc)) ?_
    exact isClosed_le (continuous_const.mul (continuous_gauge hk)) continuous_const
  · intro c hc
    rw [Set.mem_ofPred_eq] at hc
    let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hs_pos : ∀ n, 0 < s n := fun n ↦ by
      dsimp [s]; have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hs_lt1 : ∀ n, s n < 1 := fun n ↦ by
      dsimp [s]; have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hmem : ∀ n : ℕ, s n • c ∈ domain C k θ := fun n ↦ by
      rw [mem_domain_iff, gauge_pos_smul hk (hs_pos n).le c]
      calc
        C * (s n * gauge k c) = s n * (C * gauge k c) := by ring
        _ ≤ s n * θ := mul_le_mul_of_nonneg_left hc (hs_pos n).le
        _ < 1 * θ := mul_lt_mul_of_pos_right (hs_lt1 n) hθ
        _ = θ := one_mul θ
    have hs_lim : Filter.Tendsto s Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [s] using tendsto_const_nhds.sub hdiv
    exact mem_closure_of_tendsto (by simpa using hs_lim.smul_const c)
      (Filter.Eventually.of_forall hmem)

/-- On $\overline{\mathcal{D}} \setminus \{0\}$, $T(\mathbf{c}) \ge 1$. -/
theorem one_le_cutHeight_of_mem_closure_domain {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 < θ) {c : Fin 4 → ℝ} (hc_cl : c ∈ closure (domain C k θ))
    (hc : c ≠ 0) : 1 ≤ cutHeight C k θ c := by
  rw [closure_domain_eq hC hk hθ, Set.mem_ofPred_eq] at hc_cl
  rw [cutHeight_def]
  exact (one_le_div (mul_pos hC (gauge_pos hk hc))).mpr hc_cl

/-- On $\mathcal{D} \setminus \{0\}$, $T(\mathbf{c}) > 1$. -/
theorem one_lt_cutHeight_of_mem_domain {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 < θ) {c : Fin 4 → ℝ} (hc_dom : c ∈ domain C k θ) (hc : c ≠ 0) :
    1 < cutHeight C k θ c := by
  have hmem : c ∈ domain C k θ \ {0} := ⟨hc_dom, hc⟩
  rw [domain_sdiff_zero_eq hC hk hθ] at hmem
  exact hmem.2

/-- Proposition `prop:domain`: one-loop remainder estimate throughout $\mathcal{D}$ (and
$\overline{\mathcal{D}}$):
$|\mathcal{S} B(\mathbf{c}) - b_2(\mathbf{c})| \le 40 \Lambda(\vartheta) C^2 \|\mathbf{c}\|_\infty^3
+ \frac{G(\vartheta)}{C} (C \|\mathbf{c}\|_\infty) e^{-T(\mathbf{c})}$. -/
theorem one_loop_remainder_on_domain {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc_dom : c ∈ domain C k θ) :
    |summationRule C k θ β c - homogPartReal β 2 c| ≤
      40 * lambdaMajorant θ * C ^ 2 * ‖c‖ ^ 3 +
        (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c) := by
  refine one_loop_remainder_bound_all hC hk hθ₀ hθ₁ hβ c ?_
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  · exact Or.inr (one_lt_cutHeight_of_mem_domain hC hk hθ₀ hc_dom hc0).le

/-- Proposition `prop:domain`: optimal truncation estimate on
$\mathcal{D} \cap \{0 < C \|\mathbf{c}\|_\infty \le \min\{\vartheta_k, 1 - \vartheta\}\}$. -/
theorem optimal_truncation_on_domain {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (_ : c ∈ domain C k θ) (hc0 : c ≠ 0)
    (hx : C * ‖c‖ ≤ min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) (1 - θ)) :
    |summationRule C k θ β c -
        ∑ p ∈ Finset.Icc 2 (optimalOrder C k θ c), homogPartReal β p c| ≤
      ((gMajorant θ + 139 * lambdaMajorant θ * (C * ‖c‖) ^ (-(5 : ℝ) / 2)) / C) *
        Real.exp (-(θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) / (C * ‖c‖)) :=
  optimal_truncation_bound hC hk hθ₀ hθ₁ hβ (mul_pos hC (norm_pos_iff.mpr hc0)) hx

/-- Sub-optimal exponential optimal-truncation estimate on $\mathcal{D}$. -/
theorem optimal_truncation_on_domain_exp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {η : ℝ} (hη : η < θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
    {c : Fin 4 → ℝ} (_ : c ∈ domain C k θ) (hc0 : c ≠ 0)
    (hx : C * ‖c‖ ≤ min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) (1 - θ)) :
    |summationRule C k θ β c -
        ∑ p ∈ Finset.Icc 2 (optimalOrder C k θ c), homogPartReal β p c| ≤
      ((gMajorant θ + 139 * lambdaMajorant θ *
          (5 / (2 * Real.exp 1 * (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) - η))) ^
            ((5 : ℝ) / 2)) / C) *
        Real.exp (-η / (C * ‖c‖)) :=
  optimal_truncation_bound_exp hC hk hθ₀ hθ₁ hβ hη (mul_pos hC (norm_pos_iff.mpr hc0)) hx

end OptimalAndDomain

end Papers.arxiv_2609_29605
