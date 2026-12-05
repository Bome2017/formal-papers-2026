module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.ProfileEdgeworth.Expansion
public import Papers.arxiv_2607_05366.Concentration

import Mathlib.Analysis.PSeries

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# KMS Saddle-Point Hypotheses and Edgeworth Expansion of the Depth Profile

This module formalizes the Edgeworth expansion core of Section 3.4 ("Proof of the main result")
of Emmanuel Kammerer (`arXiv:2607.05366v1`), proved under standard Lean axioms:

1. **Weighted profile and scaled Laplace transforms**: definitions of the weighted lattice profile
   $\widetilde{\mathbb{L}}_n(k) = \mathbb{L}_n(k) e^{-S_k}$ (`weightedLevelProfile`), the
   $\mathrm{h}_n$-rescaled Laplace transform $W_n(z) = e^{-e^z \mathrm{h}_n} \mathcal{L}_n(z)$
   (`profileScaledSeq`), and the random analytic limit $W_\infty(z) = e^{c(z)} M_\infty(z)$
   (`profileScaledLimit`).
2. **Repaired Theorem 3.13 (label `th edgeworth expansion`)**: for all $\beta_- < \beta_+ < 1$,
   verification of the Kabluchko--Marynych--Sulzbach conditions (A1)--(A4) on a horizontal strip
   $(\beta_-, \beta_+) \times (-i\eta, i\eta)$ on the event that $M_\infty$ has no zeros on
   $(\beta_-, \beta_+)$.
3. **Equation (3.17) (label `eq edgeworth expansion`)**: arbitrary-order uniform lattice
   Edgeworth expansion for $\widetilde{\mathbb{L}}_n(k)$ over $k \in \mathbb{Z}$ and compact
   $K \subset (\beta_-, \beta_+)$ for all $\beta_- < \beta_+ \le 1$, including a simultaneous
   almost-sure formulation valid across all intervals and compact subsets at once.
4. **Equations (3.18) & (3.19)** (labels `eq limite locale profil`,
   `eq limite profil h n`):
   uniform local Gaussian profile expansion around $\mathrm{h}_n$ and uniform logarithmic
   large-deviation profile asymptotic at $\lfloor e^z \mathrm{h}_n \rfloor$ on compact subsets
   $K \subset (-\infty, 1)$ disjoint from the zero set of $W_\infty$.

## Main declarations

* `Papers.arxiv_2607_05366.weightedLevelProfile`,
  `Papers.arxiv_2607_05366.profileScaledSeq`,
  `Papers.arxiv_2607_05366.profileScaledLimit`.
* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.theorem_edgeworth_hypotheses`:
  repaired Theorem 3.13.
* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_universal_edgeworth_expansion`,
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_edgeworth_expansion_profile`,
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_edgeworth_expansion_profile_iSup`:
  Equation (3.17).
* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_local_limit_profile`:
  Equation (3.18).
* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_universal_large_deviation_profile`,
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_large_deviation_profile`:
  Equation (3.19).

## Source correspondence

* Section 3.4, Theorem 3.13 (`depth_weighted_trees.tex`, label `th edgeworth expansion`,
  lines 870–893): `theorem_edgeworth_hypotheses`.
* Section 3.4, Eq. (3.17) (`depth_weighted_trees.tex`, label `eq edgeworth expansion`,
  lines 894–903): `ae_edgeworth_expansion_profile`, `ae_edgeworth_expansion_profile_iSup`.
* Section 3.4, Eqs. (3.18)–(3.19) (`depth_weighted_trees.tex`,
  labels `eq limite locale profil`, `eq limite profil h n`, lines 904–913):
  `ae_local_limit_profile`, `ae_large_deviation_profile`.

## Formalization notes

* **Theorem 3.13 (`depth_weighted_trees.tex:871`)**: the source quantifies over
  $\beta_- < \beta_+ \le 1$, but at $\beta_+ = 1$ no positive strip half-height $\eta > 0$ exists
  on which $W_n(z)$ converges on $(\beta_-, 1) \times (-\eta, \eta)$ (for uniform random recursive
  trees $f \equiv 1$, $M_\infty > 0$ on $(-\infty, 1)$ a.s., yet $W_n(\beta + i u)$ diverges a.s.
  at record-depth steps whenever $\beta < 1$ is close to $1$ and $u \in (0, \eta)$). Repaired to
  $\beta_- < \beta_+ < 1$ in `theorem_edgeworth_hypotheses`; Equation (3.17) continues to hold for
  all $\beta_- < \beta_+ \le 1$ because any compact $K \subset (\beta_-, 1)$ is bounded strictly
  below $1$. See `README.md#formalization-notes` Item 3 and `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Weighted lattice profile and rescaled Laplace transforms -/

/-- Weighted depth profile $\widetilde{\mathbb{L}}_n(k) = \mathbb{L}_n(k) e^{-S_k}$ extended by `0`
to negative integers `k < 0`. -/
noncomputable def weightedLevelProfile {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (T.levelCount k.toNat : ℝ) * Real.exp (-logWeightSum f k.toNat) else 0

theorem weightedLevelProfile_def {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ) (k : ℤ) :
    weightedLevelProfile T f k =
      if 0 ≤ k then (T.levelCount k.toNat : ℝ) * Real.exp (-logWeightSum f k.toNat) else 0 := by
  rfl

@[simp]
theorem weightedLevelProfile_of_neg {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ) {k : ℤ}
    (hk : k < 0) : weightedLevelProfile T f k = 0 := by
  rw [weightedLevelProfile_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hk h).elim]

@[simp]
theorem weightedLevelProfile_natCast {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ) (k : ℕ) :
    weightedLevelProfile T f (k : ℤ) = (T.levelCount k : ℝ) * Real.exp (-logWeightSum f k) := by
  rw [weightedLevelProfile_def, ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg k)).elim,
    Int.toNat_natCast]

theorem weightedLevelProfile_nonneg {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ) (k : ℤ) :
    0 ≤ weightedLevelProfile T f k := by
  rw [weightedLevelProfile_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Summability of $k \mapsto |\widetilde{\mathbb{L}}_n(k)| e^{\beta k}$ for every $\beta \in
\mathbb{R}$ (Assumption A1). -/
theorem summable_abs_weightedLevelProfile_mul_exp {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ)
    (β : ℝ) :
    Summable fun k : ℤ ↦ |weightedLevelProfile T f k| * Real.exp (β * (k : ℝ)) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) (n : ℤ)) fun k hk ↦ ?_
  rcases lt_or_ge k 0 with hneg | hnn
  · rw [weightedLevelProfile_of_neg T f hneg, abs_zero, zero_mul]
  · have hgt : (n : ℤ) < k := lt_of_not_ge fun hle ↦ hk (Finset.mem_Icc.mpr ⟨hnn, hle⟩)
    have hnat_gt : T.treeDepth < k.toNat := T.treeDepth_le.trans_lt (by omega)
    rw [weightedLevelProfile_def, ite_eq_left_iff.mpr fun h ↦ (h hnn).elim,
      T.levelCount_eq_zero_of_treeDepth_lt hnat_gt, Nat.cast_zero, zero_mul, abs_zero, zero_mul]

/-- The bilateral Laplace transform of `weightedLevelProfile T f` equals `T.profileLaplace f`. -/
theorem bilateralLatticeLaplace_weightedLevelProfile {n : ℕ} (T : RecursiveTree n) (f : ℕ → ℝ)
    (z : ℂ) :
    bilateralLatticeLaplace (weightedLevelProfile T f) z = T.profileLaplace f z := by
  rw [bilateralLatticeLaplace_def, T.profileLaplace_eq_tsum_levelCount f z]
  have htsum : (∑' k : ℤ, (weightedLevelProfile T f k : ℂ) * Complex.exp (z * (k : ℂ))) =
      ∑' m : ℕ, (weightedLevelProfile T f (m : ℤ) : ℂ) * Complex.exp (z * ((m : ℤ) : ℂ)) := by
    refine (Nat.cast_injective.tsum_eq fun k hk ↦ ?_).symm
    rcases lt_or_ge k 0 with hneg | hnn
    · exact absurd (by simp [weightedLevelProfile_of_neg T f hneg]) hk
    · exact ⟨k.toNat, Int.toNat_of_nonneg hnn⟩
  rw [htsum]
  refine tsum_congr fun m ↦ ?_
  rw [weightedLevelProfile_natCast, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_exp, Complex.ofReal_neg, mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Rescaled profile Laplace sequence $W_n(z) = e^{-e^z \mathrm{h}_n} \mathcal{L}_n(z)$ from
Theorem 3.13. -/
noncomputable def profileScaledSeq (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.exp z * (invWeightSum f c T n ω : ℂ)) * (T n ω).profileLaplace f z

theorem profileScaledSeq_def (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (z : ℂ) :
    profileScaledSeq f c T n ω z =
      Complex.exp (-Complex.exp z * (invWeightSum f c T n ω : ℂ)) *
        (T n ω).profileLaplace f z := by
  rfl

/-- Random analytic limit $W_\infty(z) = e^{c(z)} M_\infty(z)$ from Theorem 3.13. -/
noncomputable def profileScaledLimit (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) : ℂ :=
  Complex.exp (limitLogConst f c T ω z) * profileMartingaleLimit f c T ω z

theorem profileScaledLimit_def (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) :
    profileScaledLimit f c T ω z =
      Complex.exp (limitLogConst f c T ω z) * profileMartingaleLimit f c T ω z := by
  rfl

/-- Since $e^{c(z)} \neq 0$, $W_\infty(z) = 0$ if and only if $M_\infty(z) = 0$. -/
@[simp]
theorem profileScaledLimit_eq_zero_iff (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) :
    profileScaledLimit f c T ω z = 0 ↔ profileMartingaleLimit f c T ω z = 0 := by
  rw [profileScaledLimit_def, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (Complex.exp_ne_zero _), fun h ↦ Or.inr h⟩

theorem profileScaledLimit_ne_zero_iff (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) :
    profileScaledLimit f c T ω z ≠ 0 ↔ profileMartingaleLimit f c T ω z ≠ 0 :=
  not_congr (profileScaledLimit_eq_zero_iff f c T ω z)

/-- Holomorphicity of $W_\infty$ on `martingaleDomain` whenever $M_\infty$ is holomorphic on
`martingaleDomain`. -/
theorem differentiableOn_profileScaledLimit {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω)
    (hM : DifferentiableOn ℂ (profileMartingaleLimit f c T ω) martingaleDomain) :
    DifferentiableOn ℂ (profileScaledLimit f c T ω) martingaleDomain := by
  have heq : profileScaledLimit f c T ω =
      fun z ↦ Complex.exp (limitLogConst f c T ω z) * profileMartingaleLimit f c T ω z :=
    funext (profileScaledLimit_def f c T ω)
  rw [heq]
  exact (Complex.differentiable_exp.comp_differentiableOn
    ((differentiableOn_limitLogConst hf T ω).mono
      (martingaleDomain_subset_halfPlaneE.trans halfPlaneE_subset_halfPlaneEPrime))).mul hM

/-- Real-axis properties of $W_\infty(x)$ for $x < 2$: $\mathrm{Im}(W_\infty(x)) = 0$,
$\mathrm{Re}(W_\infty(x)) = e^{\mathrm{Re}(c(x))} \mathrm{Re}(M_\infty(x)) \ge 0$, and
$W_\infty(x) \neq 0 \iff 0 < \mathrm{Re}(W_\infty(x))$. -/
theorem profileScaledLimit_ofReal_properties {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {x : ℝ} (hx : x < 2) :
    (profileScaledLimit f c T ω (x : ℂ)).im = 0 ∧
      (profileScaledLimit f c T ω (x : ℂ)).re =
        Real.exp (limitLogConst f c T ω (x : ℂ)).re *
          (profileMartingaleLimit f c T ω (x : ℂ)).re ∧
      0 ≤ (profileScaledLimit f c T ω (x : ℂ)).re ∧
      (profileScaledLimit f c T ω (x : ℂ) ≠ 0 ↔
        0 < (profileScaledLimit f c T ω (x : ℂ)).re) := by
  obtain ⟨hM_im, hM_nn⟩ := profileMartingaleLimit_ofReal_im_and_re_nonneg hf.pos c T ω x
  have hc_im := limitLogConst_ofReal_im hf T ω hx
  have hc_eq : limitLogConst f c T ω (x : ℂ) = ((limitLogConst f c T ω (x : ℂ)).re : ℂ) :=
    Complex.ext (by simp) (by simp [hc_im])
  have hM_eq : profileMartingaleLimit f c T ω (x : ℂ) =
      ((profileMartingaleLimit f c T ω (x : ℂ)).re : ℂ) :=
    Complex.ext (by simp) (by simp [hM_im])
  have hW_eq : profileScaledLimit f c T ω (x : ℂ) =
      ((Real.exp (limitLogConst f c T ω (x : ℂ)).re *
        (profileMartingaleLimit f c T ω (x : ℂ)).re : ℝ) : ℂ) := by
    conv_lhs =>
      rw [profileScaledLimit_def, hc_eq, ← Complex.ofReal_exp, hM_eq, ← Complex.ofReal_mul]
  have hre : (profileScaledLimit f c T ω (x : ℂ)).re =
      Real.exp (limitLogConst f c T ω (x : ℂ)).re *
        (profileMartingaleLimit f c T ω (x : ℂ)).re := by
    rw [hW_eq, Complex.ofReal_re]
  have him : (profileScaledLimit f c T ω (x : ℂ)).im = 0 := by
    rw [hW_eq, Complex.ofReal_im]
  have hnn : 0 ≤ (profileScaledLimit f c T ω (x : ℂ)).re := by
    rw [hre]; exact mul_nonneg (Real.exp_pos _).le hM_nn
  refine ⟨him, hre, hnn, ⟨fun hne ↦ lt_of_le_of_ne hnn fun h0 ↦ hne ?_, fun hpos h0 ↦ ?_⟩⟩
  · rw [hW_eq, ← hre, ← h0, Complex.ofReal_zero]
  · rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-! ### Quantitative $O(1 / n)$ normalizer remainder and asymptotic helpers -/

private lemma tsum_inv_add_one_sq_shift_le {n : ℕ} (hn : 1 ≤ n) :
    (∑' m : ℕ, (1 : ℝ) / (((m + n : ℕ) : ℝ) + 1) ^ 2) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum_base : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact h.congr fun k ↦ by push_cast; rfl
  have hsum : Summable (fun m : ℕ ↦ (1 : ℝ) / (((m + n : ℕ) : ℝ) + 1) ^ 2) :=
    hsum_base.comp_injective (add_left_injective n)
  refine hsum.tsum_le_of_sum_le fun F ↦ ?_
  let N : ℕ := F.sup id + 1
  have hF_sub : F ⊆ Finset.range N := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ by positivity).trans ?_
  have htele : ∀ K : ℕ,
      (∑ m ∈ Finset.range K, (1 : ℝ) / (((m + n : ℕ) : ℝ) + 1) ^ 2) ≤
        1 / (n : ℝ) - 1 / ((K + n : ℕ) : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk_pos : (0 : ℝ) < ((k + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_eq : ((k + 1 + n : ℕ) : ℝ) = ((k + n : ℕ) : ℝ) + 1 := by push_cast; ring
      have hterm : (1 : ℝ) / (((k + n : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((k + n : ℕ) : ℝ) - 1 / (((k + n : ℕ) : ℝ) + 1) := by
        have hdiff : 1 / ((k + n : ℕ) : ℝ) - 1 / (((k + n : ℕ) : ℝ) + 1) =
            1 / (((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) := by
          field_simp [hk_pos.ne', (by positivity : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1).ne']
          ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      rw [hk1_eq]
      linarith
  exact (htele N).trans (sub_le_self _ (by positivity))

private lemma norm_cexp_sub_one_le_exp_mul (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ * ‖w‖ := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * w))
        (w * Complex.exp ((θ : ℂ) * w)) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const w
    simpa [mul_comm] using hlin.cexp
  have hcont : Continuous (fun θ : ℝ ↦ w * Complex.exp ((θ : ℂ) * w)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖w * Complex.exp ((θ : ℂ) * w)‖ ≤ Real.exp ‖w‖ * ‖w‖ := fun θ hθ ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hθ
    rw [norm_mul, Complex.norm_exp, mul_comm ‖w‖]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg w)
    calc ((θ : ℂ) * w).re = θ * w.re := by simp
      _ ≤ θ * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm w) hθ.1.le
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

/-- Quantitative $O(1 / n)$ remainder representation
$C_n(z) = \exp(e^z \mathrm{h}_n + c(z) + r_n(z))$ with $\|r_n(z)\| \le M / n$ for all
$n \ge n_0$ and $z \in \mathcal{E}'$. -/
theorem normProd_eq_cexp_limitLogConst_inv_le {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) :
    ∃ M ≥ (0 : ℝ), ∀ {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) {n : ℕ},
      baseStep c ≤ n → ∀ {z : ℂ}, z ∈ halfPlaneEPrime →
        ∃ r : ℂ, ‖r‖ ≤ M / (n : ℝ) ∧
          normProd f c T n ω z =
            Complex.exp (Complex.exp z * (invWeightSum f c T n ω : ℂ) +
              limitLogConst f c T ω z + r) := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  let M : ℝ := ((Real.exp 2 + c) / (2 * c ^ 3)) * (Real.exp 2) ^ 2
  refine ⟨M, by dsimp only [M]; positivity, fun {Ω} T ω {n} hn {z} hz ↦ ?_⟩
  have hn1 : 1 ≤ n := by linarith [hf.eight_le_baseStep]
  let g : ℕ → ℂ := fun k ↦
    if baseStep c ≤ k then
      Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
        Complex.exp z / ((T k ω).totalWeight f : ℂ)
    else 0
  have hg_sum : Summable g := summable_limitLogConst_term hf T ω hz
  have hg_bd : ∀ k : ℕ, ‖g k‖ ≤ M * (1 / ((k : ℝ) + 1) ^ 2) := fun k ↦ by
    dsimp only [g]
    split_ifs with hk
    · set w : ℂ := Complex.exp z / ((T k ω).totalWeight f : ℂ)
      have hfloor : Real.exp 2 / c < (baseStep c : ℝ) := by
        rw [baseStep_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      have hmul : Real.exp 2 < c * (baseStep c : ℝ) := by
        have := mul_lt_mul_of_pos_left hfloor hc; rwa [mul_div_cancel₀ _ hc.ne'] at this
      have hZ_strong : Real.exp 2 + c < (T k ω).totalWeight f := by
        have hle : (baseStep c : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        exact (by nlinarith : Real.exp 2 + c < c * ((k : ℝ) + 1)).trans_le
          (hf.totalWeight_bounds (T k ω)).1
      have hZ_pos : 0 < (T k ω).totalWeight f := (T k ω).totalWeight_pos hf.pos
      have hw_norm_eq : ‖w‖ = Real.exp z.re / (T k ω).totalWeight f := by
        rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hZ_pos.le]
      have hw_lt_rho : ‖w‖ < Real.exp 2 / (Real.exp 2 + c) := by
        rw [hw_norm_eq]
        exact (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (mem_halfPlaneEPrime.mp hz))
          hZ_pos).trans (div_lt_div_of_pos_left (Real.exp_pos 2) (by positivity) hZ_strong)
      have hw_lt1 : ‖w‖ < 1 :=
        hw_lt_rho.trans ((div_lt_one (by positivity)).mpr (by linarith))
      have hinv_le : (1 - ‖w‖)⁻¹ ≤ (Real.exp 2 + c) / c := by
        have hsub : c / (Real.exp 2 + c) ≤ 1 - ‖w‖ := by
          have : 1 - Real.exp 2 / (Real.exp 2 + c) = c / (Real.exp 2 + c) := by
            field_simp [(show (0 : ℝ) < Real.exp 2 + c by positivity).ne']; ring
          linarith
        exact (inv_anti₀ (by positivity) hsub).trans_eq (inv_div c (Real.exp 2 + c))
      have hw_ub : ‖w‖ ≤ Real.exp 2 / (c * ((k : ℝ) + 1)) := by
        rw [hw_norm_eq]
        exact div_le_div₀ (Real.exp_pos 2).le
          (Real.exp_le_exp.mpr (mem_halfPlaneEPrime.mp hz).le)
          (by positivity) (hf.totalWeight_bounds (T k ω)).1
      have hsq : ‖w‖ ^ 2 ≤ (Real.exp 2) ^ 2 / (c ^ 2 * ((k : ℝ) + 1) ^ 2) := by
        simpa [div_pow, mul_pow] using pow_le_pow_left₀ (norm_nonneg w) hw_ub 2
      refine (Complex.norm_log_one_add_sub_self_le hw_lt1).trans ?_
      calc ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2
          ≤ ((Real.exp 2) ^ 2 / (c ^ 2 * ((k : ℝ) + 1) ^ 2)) *
              ((Real.exp 2 + c) / c) / 2 := by gcongr
        _ = M * (1 / ((k : ℝ) + 1) ^ 2) := by dsimp only [M]; field_simp [hc.ne']
    · rw [norm_zero]; dsimp only [M]; positivity
  let r : ℂ := -∑' m : ℕ, g (m + n)
  have hsum_maj : Summable (fun m : ℕ ↦ M * (1 / (((m + n : ℕ) : ℝ) + 1) ^ 2)) := by
    have hbase : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      exact h.congr fun k ↦ by push_cast; rfl
    exact (hbase.comp_injective (add_left_injective n)).mul_left M
  have hr_norm : ‖r‖ ≤ M / (n : ℝ) := by
    rw [norm_neg]
    calc ‖∑' m : ℕ, g (m + n)‖
        ≤ ∑' m : ℕ, ‖g (m + n)‖ :=
          norm_tsum_le_tsum_norm (hg_sum.comp_injective (add_left_injective n)).norm
      _ ≤ ∑' m : ℕ, M * (1 / (((m + n : ℕ) : ℝ) + 1) ^ 2) :=
          Summable.tsum_le_tsum (fun m ↦ hg_bd (m + n))
            (hg_sum.comp_injective (add_left_injective n)).norm hsum_maj
      _ = M * ∑' m : ℕ, (1 : ℝ) / (((m + n : ℕ) : ℝ) + 1) ^ 2 := tsum_mul_left
      _ ≤ M * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_add_one_sq_shift_le hn1)
            (by dsimp only [M]; positivity)
      _ = M / (n : ℝ) := mul_one_div M (n : ℝ)
  refine ⟨r, hr_norm, ?_⟩
  have hprod_exp : normProd f c T n ω z =
      Complex.exp (∑ k ∈ Finset.Ico (baseStep c) n,
        Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ))) := by
    rw [normProd_def, Complex.exp_sum]
    exact Finset.prod_congr rfl fun k hk ↦ (Complex.exp_log
      (one_add_cexp_div_totalWeight_ne_zero hf hz (Finset.mem_Ico.mp hk).1 (T k ω))).symm
  have hrange_eq_Ico : ∑ k ∈ Finset.range n, g k =
      ∑ k ∈ Finset.Ico (baseStep c) n,
        (Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
          Complex.exp z / ((T k ω).totalWeight f : ℂ)) := by
    rw [← Finset.sum_range_add_sum_Ico g hn]
    have hzero : ∑ k ∈ Finset.range (baseStep c), g k = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr (Finset.mem_range.mp hk) hle).elim
    have htail : ∑ k ∈ Finset.Ico (baseStep c) n, g k =
        ∑ k ∈ Finset.Ico (baseStep c) n,
          (Complex.log (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) -
            Complex.exp z / ((T k ω).totalWeight f : ℂ)) :=
      Finset.sum_congr rfl fun k hk ↦
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_Ico.mp hk).1).elim
    rw [hzero, zero_add, htail]
  have hsplit : limitLogConst f c T ω z + r = ∑ k ∈ Finset.range n, g k := by
    rw [limitLogConst_def]
    change (∑' k : ℕ, g k) + -(∑' m : ℕ, g (m + n)) = ∑ k ∈ Finset.range n, g k
    rw [← hg_sum.sum_add_tsum_nat_add n]; ring
  have hinv_eq : Complex.exp z * (invWeightSum f c T n ω : ℂ) =
      ∑ k ∈ Finset.Ico (baseStep c) n,
        Complex.exp z / ((T k ω).totalWeight f : ℂ) := by
    rw [invWeightSum_def, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div]
  rw [hprod_exp]
  congr 1
  rw [add_assoc, hsplit, hrange_eq_Ico, hinv_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (add_sub_cancel _ _).symm

private lemma tendsto_rpow_invWeightSum_mul_neg_rpow {h : ℕ → ℝ}
    (hh_nn : ∀ n, 0 ≤ h n)
    (hh_lim : Filter.Tendsto (fun n : ℕ ↦ h n / Real.log (n : ℝ)) Filter.atTop (nhds 1))
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ (h n) ^ r * (n : ℝ) ^ (-ε)) Filter.atTop (nhds 0) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have ht : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-ε)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
    simpa using ht
  · let δ : ℝ := ε / (2 * r)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have ht_dom : Filter.Tendsto
        (fun n : ℕ ↦ (2 / δ) ^ r * (n : ℝ) ^ (-(ε / 2))) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (half_pos hε)).comp
        tendsto_natCast_atTop_atTop).const_mul ((2 / δ) ^ r)
    refine squeeze_zero_norm' ?_ ht_dom
    filter_upwards [(tendsto_order.mp hh_lim).2 2 (by norm_num),
      Filter.eventually_ge_atTop 3] with n hn_lt hn3
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hh_ub : h n ≤ 2 * Real.log (n : ℝ) := ((div_lt_iff₀ hlog_pos).mp hn_lt).le
    have hlog_le : Real.log (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := by
      have hy_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
      have hly : Real.log ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ := by
        have h := Real.add_one_le_exp (Real.log ((n : ℝ) ^ δ))
        rw [Real.exp_log hy_pos] at h; linarith
      rw [Real.log_rpow hn_pos] at hly
      exact ((le_div_iff₀' hδ_pos).mpr hly).trans_eq (by ring)
    have hhr_le : (h n) ^ r ≤ (2 / δ) ^ r * (n : ℝ) ^ (ε / 2) := by
      have h1 : h n ≤ (2 / δ) * (n : ℝ) ^ δ :=
        hh_ub.trans ((mul_le_mul_of_nonneg_left hlog_le zero_le_two).trans_eq (by ring))
      refine (Real.rpow_le_rpow (hh_nn n) h1 hr_pos.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le]
      congr 2; dsimp only [δ]; field_simp [hr_pos.ne']
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hh_nn n) r)
      (Real.rpow_nonneg hn_pos.le (-ε)))]
    calc (h n) ^ r * (n : ℝ) ^ (-ε)
        ≤ ((2 / δ) ^ r * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right hhr_le (by positivity)
      _ = (2 / δ) ^ r * (n : ℝ) ^ (-(ε / 2)) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]
          congr 2; ring

private lemma profileScaledSeq_sub_limit_rate_of_martingale_rate
    {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω)
    (hdiff : DifferentiableOn ℂ (profileMartingaleLimit f c T ω) martingaleDomain)
    {K : Set ℂ} (hK : IsCompact K) (hK_dom : K ⊆ martingaleDomain)
    {ε_M C_M : ℝ} (_hεM : 0 < ε_M) (hCM_nn : 0 ≤ C_M)
    (hCM : ∀ n ≥ baseStep c, ∀ z ∈ K,
      (n : ℝ) ^ ε_M * ‖profileMartingale f c T n ω z -
        profileMartingaleLimit f c T ω z‖ ≤ C_M) :
    ∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ z ∈ K,
      ‖profileScaledSeq f c T n ω z - profileScaledLimit f c T ω z‖ ≤
        C * (n : ℝ) ^ (-min ε_M 1) := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, le_rfl, fun _ _ z hz ↦ (Set.notMem_empty z hz).elim⟩
  obtain ⟨B_c, hBc_nn, hBc⟩ := norm_limitLogConst_le hf
  obtain ⟨M_r, hMr_nn, hMr⟩ := normProd_eq_cexp_limitLogConst_inv_le hf
  obtain ⟨B_M_raw, hBM_raw⟩ := hK.exists_bound_of_continuousOn (hdiff.continuousOn.mono hK_dom)
  let B_M : ℝ := max B_M_raw 0
  have hBM_nn : 0 ≤ B_M := le_max_right _ _
  let ε : ℝ := min ε_M 1
  let C_out : ℝ := Real.exp B_c * (Real.exp M_r * C_M + Real.exp M_r * M_r * B_M)
  refine ⟨C_out, by dsimp only [C_out]; positivity, fun n hn z hzK ↦ ?_⟩
  have hzE' : z ∈ halfPlaneEPrime :=
    halfPlaneE_subset_halfPlaneEPrime (martingaleDomain_subset_halfPlaneE (hK_dom hzK))
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (lt_of_lt_of_le (by omega) (hf.eight_le_baseStep.trans hn)).le
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  obtain ⟨r, hr_norm, hC_eq⟩ := hMr T ω hn hzE'
  have hr_le_M : ‖r‖ ≤ M_r := hr_norm.trans (div_le_self hMr_nn hn1)
  have hW_eq : profileScaledSeq f c T n ω z =
      Complex.exp (limitLogConst f c T ω z) * Complex.exp r *
        profileMartingale f c T n ω z := by
    rw [profileScaledSeq_def, profileLaplace_eq_normProd_mul_profileMartingale hf T n ω hzE',
      hC_eq, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  have hdiff_eq : profileScaledSeq f c T n ω z - profileScaledLimit f c T ω z =
      Complex.exp (limitLogConst f c T ω z) *
        (Complex.exp r *
            (profileMartingale f c T n ω z - profileMartingaleLimit f c T ω z) +
          (Complex.exp r - 1) * profileMartingaleLimit f c T ω z) := by
    rw [hW_eq, profileScaledLimit_def]; ring
  have hc_norm : ‖Complex.exp (limitLogConst f c T ω z)‖ ≤ Real.exp B_c := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hBc T ω hzE'))
  have hr_exp_norm : ‖Complex.exp r‖ ≤ Real.exp M_r := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm r).trans hr_le_M)
  have hr_sub_norm : ‖Complex.exp r - 1‖ ≤ Real.exp M_r * M_r * (n : ℝ) ^ (-ε) := by
    have h1 := norm_cexp_sub_one_le_exp_mul r
    have h2 : Real.exp ‖r‖ * ‖r‖ ≤ Real.exp M_r * (M_r / (n : ℝ)) :=
      mul_le_mul (Real.exp_le_exp.mpr hr_le_M) hr_norm (norm_nonneg r) (Real.exp_pos _).le
    have h3 : M_r / (n : ℝ) = M_r * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have h4 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right ε_M 1))
    calc ‖Complex.exp r - 1‖
        ≤ Real.exp M_r * (M_r * (n : ℝ) ^ (-1 : ℝ)) := h1.trans (h2.trans_eq (by rw [h3]))
      _ = Real.exp M_r * M_r * (n : ℝ) ^ (-1 : ℝ) := by ring
      _ ≤ Real.exp M_r * M_r * (n : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hM_diff : ‖profileMartingale f c T n ω z - profileMartingaleLimit f c T ω z‖ ≤
      C_M * (n : ℝ) ^ (-ε) := by
    have h1 : ‖profileMartingale f c T n ω z - profileMartingaleLimit f c T ω z‖ ≤
        C_M * (n : ℝ) ^ (-ε_M) := by
      rw [Real.rpow_neg hn_pos.le]
      exact (le_mul_inv_iff₀' (Real.rpow_pos_of_pos hn_pos ε_M)).mpr (hCM n hn z hzK)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left ε_M 1))) hCM_nn)
  have hM_lim_bd : ‖profileMartingaleLimit f c T ω z‖ ≤ B_M :=
    (hBM_raw z hzK).trans (le_max_left _ _)
  have hsum_bd : ‖Complex.exp r *
        (profileMartingale f c T n ω z - profileMartingaleLimit f c T ω z) +
      (Complex.exp r - 1) * profileMartingaleLimit f c T ω z‖ ≤
      (Real.exp M_r * C_M + Real.exp M_r * M_r * B_M) * (n : ℝ) ^ (-ε) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add
      ((mul_le_mul hr_exp_norm hM_diff (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_assoc _ _ _).symm)
      ((mul_le_mul hr_sub_norm hM_lim_bd (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [hdiff_eq, norm_mul]
  exact (mul_le_mul hc_norm hsum_bd (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    (by dsimp only [C_out, ε]; ring)

/-! ### Repaired Theorem 3.13, Eq. (3.22), Eq. (3.23), and Eq. (3.24) -/

namespace IsDepthWeightedTreeProcess

section EdgeworthExpansion

variable {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : (k : ℕ) → Ω → RecursiveTree k}

/-- **Repaired Theorem 3.13 (label `th edgeworth expansion`)** for $\beta_- < \beta_+ < 1$:
there exists $\eta > 0$ such that on the event that $M_\infty$ does not vanish on
$(\beta_-, \beta_+)$, all four Kabluchko--Marynych--Sulzbach conditions (A1)--(A4) hold almost
surely on `complexStrip β₁ β₂ η`. -/
theorem theorem_edgeworth_hypotheses (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {β₁ β₂ : ℝ} (_hβ₁₂ : β₁ < β₂) (hβ₂ : β₂ < 1) :
    ∃ η > (0 : ℝ),
      (∀ (ω : Ω), ∀ β ∈ Set.Ioo β₁ β₂, ∀ n : ℕ,
        Summable fun k : ℤ ↦ |weightedLevelProfile (T n ω) f k| * Real.exp (β * (k : ℝ))) ∧
      (∀ᵐ ω ∂P,
        (∀ x ∈ Set.Ioo β₁ β₂, profileMartingaleLimit f c T ω (x : ℂ) ≠ 0) →
          DifferentiableOn ℂ (profileScaledLimit f c T ω) (complexStrip β₁ β₂ η) ∧
          (∀ x ∈ Set.Ioo β₁ β₂, profileScaledLimit f c T ω (x : ℂ) ≠ 0) ∧
          (∀ K ⊆ complexStrip β₁ β₂ η, IsCompact K →
            TendstoUniformlyOn (fun n z ↦ profileScaledSeq f c T n ω z)
              (profileScaledLimit f c T ω) Filter.atTop K)) ∧
      (∀ K ⊆ complexStrip β₁ β₂ η, IsCompact K →
        ∃ ε > (0 : ℝ), ∀ᵐ ω ∂P,
          (∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ z ∈ K,
            ‖profileScaledSeq f c T n ω z - profileScaledLimit f c T ω z‖ ≤
              C * (n : ℝ) ^ (-ε)) ∧
          (∀ r : ℝ, 0 ≤ r → ∀ δ > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ z ∈ K,
            (invWeightSum f c T n ω) ^ r *
              ‖profileScaledSeq f c T n ω z - profileScaledLimit f c T ω z‖ ≤ δ)) ∧
      (∀ K ⊆ Set.Ioo β₁ β₂, IsCompact K → ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi,
        ∃ ε > (0 : ℝ), ∀ᵐ ω ∂P,
          (∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ β ∈ K,
            Real.exp (-Real.exp β * invWeightSum f c T n ω) *
              (∫ u in a..Real.pi,
                ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤
              C * (n : ℝ) ^ (-ε)) ∧
          (∀ r : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ β ∈ K,
            (invWeightSum f c T n ω) ^ (r : ℝ) *
              (Real.exp (-Real.exp β * invWeightSum f c T n ω) *
                ∫ u in a..Real.pi,
                  ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤ δ)) := by
  obtain ⟨β₀, hβ₀_pos, hprop⟩ := hT.proposition_cv_unif_martingale hf h_erg
  let β_s : ℝ := min (min (β₀ / 2) (1 / 4)) ((1 - β₂) / 4)
  have hβs_pos : 0 < β_s :=
    lt_min (lt_min (half_pos hβ₀_pos) (by norm_num)) (by linarith)
  have hβs_lt_β0 : β_s < β₀ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hβ₀_pos))
  have hβs_lt_half : β_s < 1 / 2 :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  let η : ℝ := β_s / 2
  have hη_pos : 0 < η := half_pos hβs_pos
  have hstrip_sub : complexStrip β₁ β₂ η ⊆ stripE β_s := fun z hz ↦ by
    obtain ⟨_, hz2, hzim⟩ := mem_complexStrip.mp hz
    have hle : β_s ≤ (1 - β₂) / 4 := min_le_right _ _
    exact mem_stripE.mpr ⟨by linarith, hzim⟩
  have hstrip_dom : complexStrip β₁ β₂ η ⊆ martingaleDomain :=
    hstrip_sub.trans (stripE_subset_martingaleDomain ⟨hβs_pos, hβs_lt_half⟩)
  refine ⟨η, hη_pos, fun ω β _ n ↦ summable_abs_weightedLevelProfile_mul_exp (T n ω) f β,
    ?_, ?_, ?_⟩
  · -- (A2): Holomorphicity, nonvanishing on `(β₁, β₂)`, and locally uniform convergence
    have hrect_ex : ∀ m : ℕ,
        let b_l : ℝ := -(m : ℝ)
        let b_r : ℝ := 1 - 2 * β_s - 1 / ((m : ℝ) + 1)
        let d_i : ℝ := η * ((m : ℝ) / ((m : ℝ) + 1))
        IsCompact (Set.Icc b_l b_r ×ℂ Set.Icc (-d_i) d_i) ∧
          (Set.Icc b_l b_r ×ℂ Set.Icc (-d_i) d_i) ⊆ stripE β_s := fun m ↦ by
      refine ⟨isCompact_Icc.reProdIm isCompact_Icc, fun z hz ↦ ?_⟩
      obtain ⟨hz1, hz2⟩ := Complex.mem_reProdIm.mp hz
      have hpos1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hdiv_lt1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have him_lt : |z.im| < η :=
        (abs_le.mpr hz2).trans_lt (mul_lt_of_lt_one_right hη_pos hdiv_lt1)
      exact mem_stripE.mpr ⟨by linarith [hz1.2], him_lt⟩
    have hae_m : ∀ m : ℕ, ∃ ε_m > (0 : ℝ), ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ),
        ∀ n ≥ baseStep c, ∀ z ∈ (Set.Icc (-(m : ℝ)) (1 - 2 * β_s - 1 / ((m : ℝ) + 1)) ×ℂ
          Set.Icc (-(η * ((m : ℝ) / ((m : ℝ) + 1)))) (η * ((m : ℝ) / ((m : ℝ) + 1)))),
          (n : ℝ) ^ ε_m * ‖profileMartingale f c T n ω z -
            profileMartingaleLimit f c T ω z‖ ≤ C := fun m ↦ by
      obtain ⟨ε_m, hε_m, hae_r, _⟩ :=
        ((hprop β_s ⟨hβs_pos, hβs_lt_β0⟩).2.2 _ (hrect_ex m).2 (hrect_ex m).1).2.1
      exact ⟨ε_m, hε_m, hae_r⟩
    choose ε_m hε_m hae_m_ev using hae_m
    filter_upwards [hT.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain hf h_erg,
      ae_all_iff.mpr hae_m_ev] with ω ⟨hdiff_M, _⟩ hm_all hno_zero
    refine ⟨(differentiableOn_profileScaledLimit hf T ω hdiff_M).mono hstrip_dom,
      fun x hx ↦ (profileScaledLimit_ne_zero_iff f c T ω (x : ℂ)).mpr (hno_zero x hx),
      fun K hK_sub hK ↦ ?_⟩
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [Metric.tendstoUniformlyOn_iff]
      intro _ _
      filter_upwards with _ z hz
      exact (Set.notMem_empty z hz).elim
    have hK_s : K ⊆ stripE β_s := hK_sub.trans hstrip_sub
    obtain ⟨z_min, hz_min, hmin_re⟩ :=
      hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
    obtain ⟨z_max, hz_max, hmax_re⟩ :=
      hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
    obtain ⟨z_im, hz_im, hmax_im⟩ :=
      hK.exists_isMaxOn hKne (continuous_abs.comp Complex.continuous_im).continuousOn
    have hre_lt : z_max.re < 1 - 2 * β_s := (mem_stripE.mp (hK_s hz_max)).1
    have him_lt : |z_im.im| < η := (mem_stripE.mp (hK_s hz_im)).2
    have hex_m : ∃ m : ℕ, -(m : ℝ) ≤ z_min.re ∧
        z_max.re ≤ 1 - 2 * β_s - 1 / ((m : ℝ) + 1) ∧
        |z_im.im| ≤ η * ((m : ℝ) / ((m : ℝ) + 1)) := by
      have ht_neg : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      have ht_inv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht_im : Filter.Tendsto (fun m : ℕ ↦ η * (1 - 1 / ((m : ℝ) + 1)))
          Filter.atTop (nhds (η * (1 - 0))) :=
        (tendsto_const_nhds.sub ht_inv).const_mul η
      rw [sub_zero, mul_one] at ht_im
      obtain ⟨m, hm1, hm2, hm3⟩ := ((ht_neg.eventually_ge_atTop (-z_min.re)).and
        (((tendsto_order.mp ht_inv).2 (1 - 2 * β_s - z_max.re) (by linarith)).and
          ((tendsto_order.mp ht_im).1 |z_im.im| him_lt))).exists
      refine ⟨m, by linarith, by linarith, hm3.le.trans_eq ?_⟩
      congr 1; field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring
    obtain ⟨m, hm1, hm2, hm3⟩ := hex_m
    let R_m : Set ℂ := Set.Icc (-(m : ℝ)) (1 - 2 * β_s - 1 / ((m : ℝ) + 1)) ×ℂ
      Set.Icc (-(η * ((m : ℝ) / ((m : ℝ) + 1)))) (η * ((m : ℝ) / ((m : ℝ) + 1)))
    have hK_Rm : K ⊆ R_m := fun z hz ↦ Complex.mem_reProdIm.mpr
      ⟨⟨hm1.trans (hmin_re hz), (hmax_re hz).trans hm2⟩,
        abs_le.mp ((hmax_im hz).trans hm3)⟩
    obtain ⟨C_M, hCM_nn, hCM⟩ := hm_all m
    obtain ⟨C_W, hCW_nn, hCW⟩ := profileScaledSeq_sub_limit_rate_of_martingale_rate hf T ω
      hdiff_M (hrect_ex m).1 ((hrect_ex m).2.trans
        (stripE_subset_martingaleDomain ⟨hβs_pos, hβs_lt_half⟩))
      (hε_m m) hCM_nn hCM
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ C_W * (n : ℝ) ^ (-min (ε_m m) 1))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (lt_min (hε_m m) zero_lt_one)).comp
        tendsto_natCast_atTop_atTop).const_mul C_W
    filter_upwards [Filter.eventually_ge_atTop (baseStep c),
      (tendsto_order.mp ht0).2 δ hδ] with n hn hlt z hz
    rw [dist_eq_norm_sub']
    exact (hCW n hn z (hK_Rm hz)).trans_lt hlt
  · -- (A3): Quantitative $O(n^{-\varepsilon})$ and $o(\mathrm{h}_n^{-r})$ rate on compact `K`
    intro K hK_sub hK
    have hK_s : K ⊆ stripE β_s := hK_sub.trans hstrip_sub
    obtain ⟨ε_M, hε_M_pos, hae_M, _⟩ := ((hprop β_s ⟨hβs_pos, hβs_lt_β0⟩).2.2 K hK_s hK).2.1
    let ε : ℝ := min ε_M 1
    have hε_pos : 0 < ε := lt_min hε_M_pos zero_lt_one
    refine ⟨ε, hε_pos, ?_⟩
    filter_upwards [hT.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain hf h_erg,
      hae_M, hT.ae_tendsto_invWeightSum_div_log hf h_erg] with
      ω ⟨hdiff_M, _⟩ ⟨C_M, hCM_nn, hCM⟩ hh_lim
    obtain ⟨C_W, hCW_nn, hCW⟩ := profileScaledSeq_sub_limit_rate_of_martingale_rate hf T ω
      hdiff_M hK (hK_sub.trans hstrip_dom) hε_M_pos hCM_nn hCM
    refine ⟨⟨C_W, hCW_nn, hCW⟩, fun r hr δ hδ ↦ ?_⟩
    have ht0 := (tendsto_rpow_invWeightSum_mul_neg_rpow
      (fun n ↦ invWeightSum_nonneg hf.pos c T n ω) hh_lim hr hε_pos).const_mul C_W
    rw [mul_zero] at ht0
    filter_upwards [Filter.eventually_ge_atTop (baseStep c),
      (tendsto_order.mp ht0).2 δ hδ] with n hn hlt z hzK
    calc (invWeightSum f c T n ω) ^ r *
            ‖profileScaledSeq f c T n ω z - profileScaledLimit f c T ω z‖
        ≤ (invWeightSum f c T n ω) ^ r * (C_W * (n : ℝ) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left
            (hCW n hn z hzK) (Real.rpow_nonneg (invWeightSum_nonneg hf.pos c T n ω) r)
      _ = C_W * ((invWeightSum f c T n ω) ^ r * (n : ℝ) ^ (-ε)) := by ring
      _ ≤ δ := hlt.le
  · -- (A4): Off-axis integral tail decay $O(n^{-\varepsilon})$ and $o(\mathrm{h}_n^{-r})$
    intro K hK_sub hK a ha
    have hK_lt1 : K ⊆ Set.Iio 1 := fun x hx ↦ Set.mem_Iio.mpr ((hK_sub hx).2.trans hβ₂)
    obtain ⟨ε, hε_pos, hae_tail⟩ :=
      hT.ae_profileLaplace_tail_integral_bigO hf h_erg hK hK_lt1 ha
    refine ⟨ε, hε_pos, ?_⟩
    filter_upwards [hae_tail, hT.ae_tendsto_invWeightSum_div_log hf h_erg] with
      ω ⟨C, hC_nn, hC⟩ hh_lim
    refine ⟨⟨C, hC_nn, hC⟩, fun r δ hδ ↦ ?_⟩
    have ht0 := (tendsto_rpow_invWeightSum_mul_neg_rpow
      (fun n ↦ invWeightSum_nonneg hf.pos c T n ω) hh_lim (Nat.cast_nonneg r) hε_pos).const_mul C
    rw [mul_zero] at ht0
    filter_upwards [Filter.eventually_ge_atTop (baseStep c),
      (tendsto_order.mp ht0).2 δ hδ] with n hn hlt β hβ
    calc (invWeightSum f c T n ω) ^ (r : ℝ) *
            (Real.exp (-Real.exp β * invWeightSum f c T n ω) *
              ∫ u in a..Real.pi,
                ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖)
        ≤ (invWeightSum f c T n ω) ^ (r : ℝ) * (C * (n : ℝ) ^ (-ε)) :=
          mul_le_mul_of_nonneg_left (hC n hn β hβ)
            (Real.rpow_nonneg (invWeightSum_nonneg hf.pos c T n ω) _)
      _ = C * ((invWeightSum f c T n ω) ^ (r : ℝ) * (n : ℝ) ^ (-ε)) := by ring
      _ ≤ δ := hlt.le

/-- **Universal Equation (3.17)** (label `eq edgeworth expansion`, simultaneously across all
orders $r \in \mathbb{N}$, all intervals $\beta_- < \beta_+ \le 1$, and all compact subsets
$K \subset (\beta_-, \beta_+)$): there is a single full-measure event on which the KMS Edgeworth
expansion holds for every choice of $(r, \beta_-, \beta_+, K)$ whenever $M_\infty$ has no zeros on
$(\beta_-, \beta_+)$. -/
theorem ae_universal_edgeworth_expansion (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, ∀ (r : ℕ) {β₁ β₂ : ℝ}, β₁ < β₂ → β₂ ≤ 1 →
      (∀ x ∈ Set.Ioo β₁ β₂, profileMartingaleLimit f c T ω (x : ℂ) ≠ 0) →
      ∀ {K : Set ℝ}, IsCompact K → K ⊆ Set.Ioo β₁ β₂ →
        (∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ (k : ℤ), ∀ β ∈ K,
          (invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
            |Real.exp (β * (k : ℝ) - invWeightSum f c T n ω * Real.exp β) *
                weightedLevelProfile (T n ω) f k -
              kmsEdgeworthTerm Complex.exp (profileScaledLimit f c T ω)
                (invWeightSum f c T n ω) β r k| ≤ ε) ∧
        Filter.Tendsto
          (fun n ↦ (invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
            ⨆ (k : ℤ) (β : K),
              |Real.exp ((β : ℝ) * (k : ℝ) - invWeightSum f c T n ω * Real.exp (β : ℝ)) *
                  weightedLevelProfile (T n ω) f k -
                kmsEdgeworthTerm Complex.exp (profileScaledLimit f c T ω)
                  (invWeightSum f c T n ω) (β : ℝ) r k|)
          Filter.atTop (nhds 0) := by
  obtain ⟨β₀, hβ₀_pos, hprop⟩ := hT.proposition_cv_unif_martingale hf h_erg
  let Q_idx := {q : ℚ // (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < min β₀ (1 / 2)}
  let rectQM : Q_idx → ℕ → Set ℂ := fun q m ↦
    Set.Icc (-(m : ℝ)) (1 - 2 * (q : ℝ) - 1 / ((m : ℝ) + 1)) ×ℂ
      Set.Icc (-(((q : ℝ) / 2) * ((m : ℝ) / ((m : ℝ) + 1))))
        (((q : ℝ) / 2) * ((m : ℝ) / ((m : ℝ) + 1)))
  have hrectQM : ∀ (q : Q_idx) (m : ℕ),
      IsCompact (rectQM q m) ∧ rectQM q m ⊆ stripE (q : ℝ) := fun q m ↦ by
    refine ⟨isCompact_Icc.reProdIm isCompact_Icc, fun z hz ↦ ?_⟩
    obtain ⟨hz1, hz2⟩ := Complex.mem_reProdIm.mp hz
    have hpos1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hdiv_lt1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have him_lt : |z.im| < (q : ℝ) / 2 :=
      (abs_le.mpr hz2).trans_lt (mul_lt_of_lt_one_right (half_pos q.2.1) hdiv_lt1)
    exact mem_stripE.mpr ⟨by linarith [hz1.2], him_lt⟩
  have hae_qm : ∀ p : Q_idx × ℕ, ∃ ε_p > (0 : ℝ), ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ),
      ∀ n ≥ baseStep c, ∀ z ∈ rectQM p.1 p.2,
        (n : ℝ) ^ ε_p * ‖profileMartingale f c T n ω z -
          profileMartingaleLimit f c T ω z‖ ≤ C := fun p ↦ by
    have hq_mem : (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) β₀ :=
      ⟨p.1.2.1, p.1.2.2.trans_le (min_le_left _ _)⟩
    obtain ⟨ε_p, hε_p, hae_r, _⟩ :=
      ((hprop (p.1 : ℝ) hq_mem).2.2 _ (hrectQM p.1 p.2).2 (hrectQM p.1 p.2).1).2.1
    exact ⟨ε_p, hε_p, hae_r⟩
  choose ε_qm hε_qm hae_qm_ev using hae_qm
  let segM : ℕ → Set ℝ := fun m ↦ Set.Icc (-(m : ℝ)) (1 - 1 / ((m : ℝ) + 1))
  let aJ : ℕ → ℝ := fun j ↦ Real.pi / ((j : ℝ) + 2)
  have hsegM : ∀ m : ℕ, IsCompact (segM m) ∧ segM m ⊆ Set.Iio 1 := fun m ↦
    ⟨isCompact_Icc, fun x hx ↦ Set.mem_Iio.mpr (by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith [hx.2])⟩
  have haJ : ∀ j : ℕ, aJ j ∈ Set.Ioo (0 : ℝ) Real.pi := fun j ↦ by
    dsimp only [aJ]
    exact ⟨by positivity, (div_lt_self Real.pi_pos (by linarith : (1 : ℝ) < (j : ℝ) + 2))⟩
  have hae_mj : ∀ p : ℕ × ℕ, ∃ ε_t > (0 : ℝ), ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ),
      ∀ n ≥ baseStep c, ∀ β ∈ segM p.1,
        Real.exp (-Real.exp β * invWeightSum f c T n ω) *
          (∫ u in (aJ p.2)..Real.pi,
            ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤
          C * (n : ℝ) ^ (-ε_t) := fun p ↦
    hT.ae_profileLaplace_tail_integral_bigO hf h_erg (hsegM p.1).1 (hsegM p.1).2 (haJ p.2)
  choose ε_mj hε_mj hae_mj_ev using hae_mj
  filter_upwards [hT.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain hf h_erg,
    hT.ae_tendsto_invWeightSum_div_log hf h_erg,
    ae_all_iff.mpr hae_qm_ev, ae_all_iff.mpr hae_mj_ev] with
    ω ⟨hdiff_M, _⟩ hh_lim hqm_all hmj_all
  have hw_atTop : Filter.Tendsto (fun n ↦ invWeightSum f c T n ω) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have ht_log : Filter.Tendsto (fun n : ℕ ↦ (1 / 2) * Real.log (n : ℝ))
        Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    filter_upwards [(tendsto_order.mp hh_lim).1 (1 / 2) (by norm_num),
      ht_log.eventually_ge_atTop B, Filter.eventually_ge_atTop 2] with n hgt hge hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact hge.trans ((lt_div_iff₀ hlog_pos).mp hgt).le
  intro r β₁ β₂ hβ₁₂ hβ₂ hno_zero K hK hK_sub
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨fun ε _ ↦ Filter.Eventually.of_forall fun _ _ _ hβ ↦ (Set.notMem_empty _ hβ).elim, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw_atTop.eventually_gt_atTop 0] with n _
    have hEmpty : IsEmpty (∅ : Set ℝ) := Set.isEmpty_coe_sort.mpr rfl
    simp
  have hsup_mem : sSup K ∈ Set.Ioo β₁ β₂ := hK_sub (hK.sSup_mem hKne)
  let β₂' : ℝ := (sSup K + β₂) / 2
  have hβ₁₂' : β₁ < β₂' := by dsimp only [β₂']; linarith [hsup_mem.1, hsup_mem.2]
  have hβ₂'_lt_β2 : β₂' < β₂ := by dsimp only [β₂']; linarith [hsup_mem.2]
  have hβ₂'_lt1 : β₂' < 1 := hβ₂'_lt_β2.trans_le hβ₂
  have hK_sub' : K ⊆ Set.Ioo β₁ β₂' := fun x hx ↦
    ⟨(hK_sub hx).1, (le_csSup hK.bddAbove hx).trans_lt (by dsimp only [β₂']; linarith [hsup_mem.2])⟩
  have hW_ne' : ∀ x ∈ Set.Ioo β₁ β₂', profileScaledLimit f c T ω (x : ℂ) ≠ 0 := fun x hx ↦
    (profileScaledLimit_ne_zero_iff f c T ω (x : ℂ)).mpr
      (hno_zero x ⟨hx.1, hx.2.trans hβ₂'_lt_β2⟩)
  have hhi_pos : 0 < min (min β₀ (1 / 2)) ((1 - β₂') / 4) :=
    lt_min (lt_min hβ₀_pos (by norm_num)) (by linarith)
  obtain ⟨q_val, hq_pos, hq_lt⟩ := exists_rat_btwn hhi_pos
  let q : Q_idx := ⟨q_val, hq_pos, hq_lt.trans_le (min_le_left _ _)⟩
  let η : ℝ := (q : ℝ) / 2
  have hη_pos : 0 < η := half_pos q.2.1
  have hstrip_sub : complexStrip β₁ β₂' η ⊆ stripE (q : ℝ) := fun z hz ↦ by
    obtain ⟨_, hz2, hzim⟩ := mem_complexStrip.mp hz
    have hq_le : (q : ℝ) ≤ (1 - β₂') / 4 := hq_lt.le.trans (min_le_right _ _)
    exact mem_stripE.mpr ⟨by linarith, hzim⟩
  have hA1 : ∀ᶠ n in Filter.atTop, ∀ β ∈ Set.Ioo β₁ β₂',
      Summable fun k : ℤ ↦ |weightedLevelProfile (T n ω) f k| * Real.exp (β * (k : ℝ)) :=
    Filter.Eventually.of_forall fun n β _ ↦
      summable_abs_weightedLevelProfile_mul_exp (T n ω) f β
  have hA23 : ∀ L ⊆ complexStrip β₁ β₂' η, IsCompact L → ∀ δ > 0, ∀ᶠ n in Filter.atTop,
      ∀ z ∈ L, (invWeightSum f c T n ω) ^ ((r : ℝ) / 2) *
        ‖Complex.exp (-(invWeightSum f c T n ω : ℂ) * Complex.exp z) *
            bilateralLatticeLaplace (weightedLevelProfile (T n ω) f) z -
          profileScaledLimit f c T ω z‖ ≤ δ := by
    intro L hL_sub hL δ hδ
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · exact Filter.Eventually.of_forall fun _ z hz ↦ (Set.notMem_empty z hz).elim
    have hL_s : L ⊆ stripE (q : ℝ) := hL_sub.trans hstrip_sub
    obtain ⟨z_min, _, hmin_re⟩ := hL.exists_isMinOn hLne Complex.continuous_re.continuousOn
    obtain ⟨z_max, hz_max, hmax_re⟩ := hL.exists_isMaxOn hLne Complex.continuous_re.continuousOn
    obtain ⟨z_im, hz_im, hmax_im⟩ :=
      hL.exists_isMaxOn hLne (continuous_abs.comp Complex.continuous_im).continuousOn
    have hre_lt : z_max.re < 1 - 2 * (q : ℝ) := (mem_stripE.mp (hL_s hz_max)).1
    have him_lt : |z_im.im| < η := (mem_stripE.mp (hL_s hz_im)).2
    have ht_inv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht_im : Filter.Tendsto (fun m : ℕ ↦ η * (1 - 1 / ((m : ℝ) + 1)))
        Filter.atTop (nhds (η * (1 - 0))) :=
      (tendsto_const_nhds.sub ht_inv).const_mul η
    rw [sub_zero, mul_one] at ht_im
    obtain ⟨m, hm1, hm2, hm3⟩ :=
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (-z_min.re)).and
        (((tendsto_order.mp ht_inv).2 (1 - 2 * (q : ℝ) - z_max.re) (by linarith)).and
          ((tendsto_order.mp ht_im).1 |z_im.im| him_lt))).exists
    have hL_Rm : L ⊆ rectQM q m := fun z hz ↦ Complex.mem_reProdIm.mpr
      ⟨⟨(by linarith : -(m : ℝ) ≤ z_min.re).trans (hmin_re hz),
          (hmax_re hz).trans (by linarith)⟩,
        abs_le.mp ((hmax_im hz).trans (hm3.le.trans_eq (by
          dsimp only [η]; congr 1
          field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']; ring)))⟩
    obtain ⟨C_M, hCM_nn, hCM⟩ := hqm_all (q, m)
    obtain ⟨C_W, _, hCW⟩ := profileScaledSeq_sub_limit_rate_of_martingale_rate hf T ω
      hdiff_M (hrectQM q m).1 ((hrectQM q m).2.trans
        (stripE_subset_martingaleDomain ⟨q.2.1, q.2.2.trans_le (min_le_right _ _)⟩))
      (hε_qm (q, m)) hCM_nn hCM
    let ε_r : ℝ := min (ε_qm (q, m)) 1
    have hεr_pos : 0 < ε_r := lt_min (hε_qm (q, m)) zero_lt_one
    have ht0 := (tendsto_rpow_invWeightSum_mul_neg_rpow
      (fun n ↦ invWeightSum_nonneg hf.pos c T n ω) hh_lim (by positivity : 0 ≤ (r : ℝ) / 2)
      hεr_pos).const_mul C_W
    rw [mul_zero] at ht0
    filter_upwards [Filter.eventually_ge_atTop (baseStep c),
      (tendsto_order.mp ht0).2 δ hδ] with n hn hlt z hzL
    rw [bilateralLatticeLaplace_weightedLevelProfile,
      show -(invWeightSum f c T n ω : ℂ) * Complex.exp z =
        -Complex.exp z * (invWeightSum f c T n ω : ℂ) by ring,
      ← profileScaledSeq_def]
    calc (invWeightSum f c T n ω) ^ ((r : ℝ) / 2) *
            ‖profileScaledSeq f c T n ω z - profileScaledLimit f c T ω z‖
        ≤ (invWeightSum f c T n ω) ^ ((r : ℝ) / 2) * (C_W * (n : ℝ) ^ (-ε_r)) :=
          mul_le_mul_of_nonneg_left (hCW n hn z (hL_Rm hzL))
            (Real.rpow_nonneg (invWeightSum_nonneg hf.pos c T n ω) _)
      _ = C_W * ((invWeightSum f c T n ω) ^ ((r : ℝ) / 2) * (n : ℝ) ^ (-ε_r)) := by ring
      _ ≤ δ := hlt.le
  have hA4 : ∀ K' ⊆ Set.Ioo β₁ β₂', IsCompact K' → ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ δ > 0,
      ∀ᶠ n in Filter.atTop, ∀ β ∈ K', (invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
        (Real.exp (-invWeightSum f c T n ω * Real.exp β) *
          ∫ u in a..Real.pi,
            ‖bilateralLatticeLaplace (weightedLevelProfile (T n ω) f)
              ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤ δ := by
    intro K' hK'_sub hK' a ha δ hδ
    rcases K'.eq_empty_or_nonempty with rfl | hK'ne
    · exact Filter.Eventually.of_forall fun _ β hβ ↦ (Set.notMem_empty β hβ).elim
    obtain ⟨b_min, _, hb_min⟩ := hK'.exists_isMinOn hK'ne continuousOn_id
    obtain ⟨b_max, hb_max_mem, hb_max⟩ := hK'.exists_isMaxOn hK'ne continuousOn_id
    have hb_max_lt1 : b_max < 1 := (hK'_sub hb_max_mem).2.trans hβ₂'_lt1
    have ht_inv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨m, hm1, hm2⟩ :=
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (-b_min)).and
        ((tendsto_order.mp ht_inv).2 (1 - b_max) (by linarith))).exists
    have hK'_seg : K' ⊆ segM m := fun β hβ ↦ by
      have hβ_min : b_min ≤ β := hb_min hβ
      have hβ_max : β ≤ b_max := hb_max hβ
      exact ⟨by linarith, by linarith⟩
    have ht_aJ : Filter.Tendsto aJ Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j : ℕ ↦ Real.pi * (1 / (((j + 1 : ℕ) : ℝ) + 1)))
          Filter.atTop (nhds (Real.pi * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
      rw [mul_zero] at h1
      exact h1.congr fun j ↦ by dsimp only [aJ]; push_cast; ring
    obtain ⟨j, hj_lt⟩ := ((tendsto_order.mp ht_aJ).2 a ha.1).exists
    obtain ⟨C_t, _, hCt⟩ := hmj_all (m, j)
    have ht0 := (tendsto_rpow_invWeightSum_mul_neg_rpow
      (fun n ↦ invWeightSum_nonneg hf.pos c T n ω) hh_lim
      (by positivity : 0 ≤ ((r : ℝ) + 1) / 2) (hε_mj (m, j))).const_mul C_t
    rw [mul_zero] at ht0
    filter_upwards [Filter.eventually_ge_atTop (baseStep c),
      (tendsto_order.mp ht0).2 δ hδ] with n hn hlt β hβ
    simp_rw [bilateralLatticeLaplace_weightedLevelProfile]
    have hcont : Continuous (fun u : ℝ ↦
        ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) :=
      (((T n ω).differentiable_profileLaplace f).continuous.comp
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).norm
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (aJ j) a)
      (hcont.intervalIntegrable (μ := volume) a Real.pi)
    have hnn_part : 0 ≤ ∫ u in (aJ j)..a,
        ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖ :=
      intervalIntegral.integral_nonneg hj_lt.le fun _ _ ↦ norm_nonneg _
    have hint_le : (∫ u in a..Real.pi,
          ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤
        ∫ u in (aJ j)..Real.pi,
          ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖ := by linarith
    have hexp_comm : -invWeightSum f c T n ω * Real.exp β =
        -Real.exp β * invWeightSum f c T n ω := by ring
    rw [hexp_comm]
    calc (invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
            (Real.exp (-Real.exp β * invWeightSum f c T n ω) *
              ∫ u in a..Real.pi,
                ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖)
        ≤ (invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
            (Real.exp (-Real.exp β * invWeightSum f c T n ω) *
              ∫ u in (aJ j)..Real.pi,
                ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le)
            (Real.rpow_nonneg (invWeightSum_nonneg hf.pos c T n ω) _)
      _ ≤ (invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
            (C_t * (n : ℝ) ^ (-ε_mj (m, j))) :=
          mul_le_mul_of_nonneg_left (hCt n hn β (hK'_seg hβ))
            (Real.rpow_nonneg (invWeightSum_nonneg hf.pos c T n ω) _)
      _ = C_t * ((invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
            (n : ℝ) ^ (-ε_mj (m, j))) := by ring
      _ ≤ δ := hlt.le
  exact ⟨kms_exp_lattice_edgeworth_expansion r hη_pos hw_atTop hA1 hW_ne' hA23 hA4 hK hK_sub',
    kms_exp_lattice_edgeworth_expansion_iSup r hη_pos hw_atTop hA1 hW_ne' hA23 hA4 hK hK_sub'⟩

/-- **Equation (3.17) (label `eq edgeworth expansion`)**, pointwise-uniform form for fixed
$(r, \beta_-, \beta_+, K)$ with $\beta_- < \beta_+ \le 1$. -/
theorem ae_edgeworth_expansion_profile (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    (r : ℕ) {β₁ β₂ : ℝ} (hβ₁₂ : β₁ < β₂) (hβ₂ : β₂ ≤ 1)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo β₁ β₂) :
    ∀ᵐ ω ∂P, (∀ x ∈ Set.Ioo β₁ β₂, profileMartingaleLimit f c T ω (x : ℂ) ≠ 0) →
      ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ (k : ℤ), ∀ β ∈ K,
        (invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
          |Real.exp (β * (k : ℝ) - invWeightSum f c T n ω * Real.exp β) *
              weightedLevelProfile (T n ω) f k -
            kmsEdgeworthTerm Complex.exp (profileScaledLimit f c T ω)
              (invWeightSum f c T n ω) β r k| ≤ ε := by
  filter_upwards [hT.ae_universal_edgeworth_expansion hf h_erg] with ω hω hno_zero
  exact (hω r hβ₁₂ hβ₂ hno_zero hK hK_sub).1

/-- **Equation (3.17) (label `eq edgeworth expansion`)**, `⨆`-supremum convergence form for
fixed $(r, \beta_-, \beta_+, K)$ with $\beta_- < \beta_+ \le 1$. -/
theorem ae_edgeworth_expansion_profile_iSup (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    (r : ℕ) {β₁ β₂ : ℝ} (hβ₁₂ : β₁ < β₂) (hβ₂ : β₂ ≤ 1)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Ioo β₁ β₂) :
    ∀ᵐ ω ∂P, (∀ x ∈ Set.Ioo β₁ β₂, profileMartingaleLimit f c T ω (x : ℂ) ≠ 0) →
      Filter.Tendsto
        (fun n ↦ (invWeightSum f c T n ω) ^ (((r : ℝ) + 1) / 2) *
          ⨆ (k : ℤ) (β : K),
            |Real.exp ((β : ℝ) * (k : ℝ) - invWeightSum f c T n ω * Real.exp (β : ℝ)) *
                weightedLevelProfile (T n ω) f k -
              kmsEdgeworthTerm Complex.exp (profileScaledLimit f c T ω)
                (invWeightSum f c T n ω) (β : ℝ) r k|)
        Filter.atTop (nhds 0) := by
  filter_upwards [hT.ae_universal_edgeworth_expansion hf h_erg] with ω hω hno_zero
  exact (hω r hβ₁₂ hβ₂ hno_zero hK hK_sub).2

private lemma kmsEdgeworthTerm_cexp_zero_eq {W_inf : ℂ → ℂ} {w β : ℝ}
    (hW : W_inf (β : ℂ) ≠ 0) (k : ℤ) :
    kmsEdgeworthTerm Complex.exp W_inf w β 0 k =
      (W_inf (β : ℂ)).re *
        Real.exp (-(((k : ℝ) - w * Real.exp β) / (Real.exp (β / 2) * Real.sqrt w)) ^ 2 / 2) /
          (Real.exp (β / 2) * Real.sqrt (2 * Real.pi * w)) := by
  have h2 : Real.sqrt (iteratedDeriv 2 Complex.exp (β : ℂ)).re = Real.exp (β / 2) := by
    have hd2 : iteratedDeriv 2 Complex.exp = Complex.exp := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        Complex.deriv_exp, Complex.deriv_exp]
    have hsq : Real.exp β = (Real.exp (β / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hd2, ← Complex.ofReal_exp, Complex.ofReal_re, hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [kmsEdgeworthTerm_def]
  dsimp only
  rw [zero_add, Finset.range_one, Finset.sum_singleton,
    kmsEdgeworthPoly_zero _ _ hW, Polynomial.eval_one, Nat.cast_zero, zero_div,
    Real.rpow_zero, div_one, mul_one, kmsScaledCoord_cexp, h2]

/-- **Equation (3.18) (label `eq limite locale profil`)**: uniform local Gaussian profile
expansion around $\mathrm{h}_n$ across all $k \in \mathbb{N}$:
$$\mathbb{L}_n(k) = \frac{W_\infty(0) e^{\mathrm{h}_n}}{\sqrt{2\pi \mathrm{h}_n}}
  \exp\left(S_k - \frac{1}{2}\left(\frac{k - \mathrm{h}_n}{\sqrt{\mathrm{h}_n}}\right)^2\right)
  + e^{S_k} o\left(\frac{e^{\mathrm{h}_n}}{\sqrt{\mathrm{h}_n}}\right).$$ -/
theorem ae_local_limit_profile (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, 0 < (profileScaledLimit f c T ω 0).re ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ k : ℕ,
        |((T n ω).levelCount k : ℝ) -
            ((profileScaledLimit f c T ω 0).re * Real.exp (invWeightSum f c T n ω) /
                Real.sqrt (2 * Real.pi * invWeightSum f c T n ω)) *
              Real.exp (logWeightSum f k -
                (((k : ℝ) - invWeightSum f c T n ω) /
                  Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2)| ≤
          ε * Real.exp (logWeightSum f k) *
            (Real.exp (invWeightSum f c T n ω) / Real.sqrt (invWeightSum f c T n ω)) := by
  filter_upwards [hT.ae_universal_edgeworth_expansion hf h_erg,
    hT.ae_pos_profileMartingaleLimit_zero hf h_erg,
    hT.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain hf h_erg,
    hT.ae_tendsto_invWeightSum_div_log hf h_erg] with
    ω huniv hM0_pos ⟨hdiff_M, _⟩ hh_lim
  have hM0_ne : profileMartingaleLimit f c T ω 0 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hM0_pos; exact lt_irrefl 0 hM0_pos
  have hW0_ne : profileScaledLimit f c T ω 0 ≠ 0 :=
    (profileScaledLimit_ne_zero_iff f c T ω 0).mpr hM0_ne
  have hW0_pos : 0 < (profileScaledLimit f c T ω 0).re := by
    have h := (profileScaledLimit_ofReal_properties hf T ω (by norm_num : (0 : ℝ) < 2)).2.2.2
    rw [Complex.ofReal_zero] at h
    exact h.mp hW0_ne
  refine ⟨hW0_pos, fun ε hε ↦ ?_⟩
  have hcont_at : ContinuousAt (fun x : ℝ ↦ profileMartingaleLimit f c T ω (x : ℂ)) 0 := by
    have hd : DifferentiableAt ℂ (profileMartingaleLimit f c T ω) ((0 : ℝ) : ℂ) :=
      hdiff_M.differentiableAt (isOpen_martingaleDomain.mem_nhds
        (ofReal_mem_martingaleDomain (by norm_num : (0 : ℝ) < 1)))
    exact hd.continuousAt.comp (Complex.continuous_ofReal.continuousAt (x := 0))
  obtain ⟨r₀, hr₀_pos, hr₀_ne⟩ := Metric.eventually_nhds_iff.mp
    (hcont_at.eventually_ne (by simpa using hM0_ne))
  let δ₀ : ℝ := min (r₀ / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₀_pos) (by norm_num)
  have hno_zero : ∀ x ∈ Set.Ioo (-δ₀) δ₀, profileMartingaleLimit f c T ω (x : ℂ) ≠ 0 :=
    fun x hx ↦ hr₀_ne (y := x) (by
      rw [Real.dist_eq, sub_zero]
      have h1 : |x| < δ₀ := abs_lt.mpr hx
      have h2 : δ₀ < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
      exact h1.trans h2)
  have hexp0 := (huniv 0 (by linarith) (by linarith [min_le_right (r₀ / 2) (1 / 2)]) hno_zero
    isCompact_singleton (Set.singleton_subset_iff.mpr ⟨by linarith, hδ₀_pos⟩)).1 ε hε
  filter_upwards [hexp0, (tendsto_order.mp hh_lim).1 (1 / 2) (by norm_num),
    Filter.eventually_ge_atTop 3] with n hn hn_gt hn3 k
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hhn_pos : 0 < invWeightSum f c T n ω :=
    (by positivity : 0 < (1 / 2) * Real.log (n : ℝ)).trans ((lt_div_iff₀ hlog_pos).mp hn_gt)
  have hsqrt_pos : 0 < Real.sqrt (invWeightSum f c T n ω) := Real.sqrt_pos.mpr hhn_pos
  have hk_bd := hn (k : ℤ) 0 (Set.mem_singleton 0)
  rw [Nat.cast_zero, zero_add, ← Real.sqrt_eq_rpow,
    kmsEdgeworthTerm_cexp_zero_eq (by simpa using hW0_ne),
    weightedLevelProfile_natCast, Int.cast_natCast] at hk_bd
  simp only [zero_mul, Real.exp_zero, mul_one, zero_sub, zero_div, one_mul,
    Complex.ofReal_zero] at hk_bd
  let scale : ℝ := Real.exp (logWeightSum f k) *
    (Real.exp (invWeightSum f c T n ω) / Real.sqrt (invWeightSum f c T n ω))
  have hscale_pos : 0 < scale := by dsimp only [scale]; positivity
  have hmul := mul_le_mul_of_nonneg_right hk_bd hscale_pos.le
  have hrew : Real.sqrt (invWeightSum f c T n ω) *
      |Real.exp (-invWeightSum f c T n ω) *
          (((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) -
        (profileScaledLimit f c T ω 0).re *
          Real.exp (-(((k : ℝ) - invWeightSum f c T n ω) /
            Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2) /
          Real.sqrt (2 * Real.pi * invWeightSum f c T n ω)| * scale =
      |((T n ω).levelCount k : ℝ) -
        ((profileScaledLimit f c T ω 0).re * Real.exp (invWeightSum f c T n ω) /
            Real.sqrt (2 * Real.pi * invWeightSum f c T n ω)) *
          Real.exp (logWeightSum f k -
            (((k : ℝ) - invWeightSum f c T n ω) /
              Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2)| := by
    have hpos_prod : 0 < Real.sqrt (invWeightSum f c T n ω) * scale := by positivity
    calc _ = (Real.sqrt (invWeightSum f c T n ω) * scale) *
          |Real.exp (-invWeightSum f c T n ω) *
              (((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) -
            (profileScaledLimit f c T ω 0).re *
              Real.exp (-(((k : ℝ) - invWeightSum f c T n ω) /
                Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2) /
              Real.sqrt (2 * Real.pi * invWeightSum f c T n ω)| := by ring
      _ = |(Real.sqrt (invWeightSum f c T n ω) * scale) *
            (Real.exp (-invWeightSum f c T n ω) *
                (((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k)) -
              (profileScaledLimit f c T ω 0).re *
                Real.exp (-(((k : ℝ) - invWeightSum f c T n ω) /
                  Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2) /
                Real.sqrt (2 * Real.pi * invWeightSum f c T n ω))| := by
          rw [abs_mul, abs_of_pos hpos_prod]
      _ = _ := by
          congr 1
          have hsqrt_cancel : Real.sqrt (invWeightSum f c T n ω) * scale =
              Real.exp (logWeightSum f k) * Real.exp (invWeightSum f c T n ω) := by
            dsimp only [scale]; field_simp [hsqrt_pos.ne']
          rw [hsqrt_cancel, mul_sub]
          have ht1 : Real.exp (logWeightSum f k) * Real.exp (invWeightSum f c T n ω) *
              (Real.exp (-invWeightSum f c T n ω) *
                (((T n ω).levelCount k : ℝ) * Real.exp (-logWeightSum f k))) =
              ((T n ω).levelCount k : ℝ) := by
            calc _ = ((T n ω).levelCount k : ℝ) *
                  (Real.exp (logWeightSum f k) * Real.exp (-logWeightSum f k)) *
                  (Real.exp (invWeightSum f c T n ω) * Real.exp (-invWeightSum f c T n ω)) := by
                  ring
              _ = ((T n ω).levelCount k : ℝ) := by
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero,
                    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_one]
          have ht2 : Real.exp (logWeightSum f k) * Real.exp (invWeightSum f c T n ω) *
              ((profileScaledLimit f c T ω 0).re *
                Real.exp (-(((k : ℝ) - invWeightSum f c T n ω) /
                  Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2) /
                Real.sqrt (2 * Real.pi * invWeightSum f c T n ω)) =
              ((profileScaledLimit f c T ω 0).re * Real.exp (invWeightSum f c T n ω) /
                  Real.sqrt (2 * Real.pi * invWeightSum f c T n ω)) *
                Real.exp (logWeightSum f k -
                  (((k : ℝ) - invWeightSum f c T n ω) /
                    Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2) := by
            have hexp_split : Real.exp (logWeightSum f k -
                (((k : ℝ) - invWeightSum f c T n ω) /
                  Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2) =
                Real.exp (logWeightSum f k) *
                  Real.exp (-(((k : ℝ) - invWeightSum f c T n ω) /
                    Real.sqrt (invWeightSum f c T n ω)) ^ 2 / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp_split]
            ring
          rw [ht1, ht2]
  rw [hrew] at hmul
  exact hmul.trans_eq (by dsimp only [scale]; ring)

/-- **Universal Equation (3.19) (label `eq limite profil h n`)** simultaneously across all
compact subsets $K \subset (-\infty, 1)$ disjoint from the zero set of $W_\infty$: almost surely,
for every such $K$, uniformly over $z \in K$ for all sufficiently large $n$,
$$\mathbb{L}_n(\lfloor e^z \mathrm{h}_n \rfloor) =
  \exp\left(S_{\lfloor e^z \mathrm{h}_n \rfloor} + (1 - z) e^z \mathrm{h}_n -
    \frac{1}{2} \log \mathrm{h}_n + O(1)\right).$$ -/
theorem ae_universal_large_deviation_profile (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, ∀ {K : Set ℝ}, IsCompact K → K ⊆ Set.Iio 1 →
      (∀ z ∈ K, profileScaledLimit f c T ω (z : ℂ) ≠ 0) →
      ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
        1 ≤ (T n ω).levelCount ⌊Real.exp z * invWeightSum f c T n ω⌋₊ ∧
        ∃ R : ℝ, |R| ≤ C ∧
          ((T n ω).levelCount ⌊Real.exp z * invWeightSum f c T n ω⌋₊ : ℝ) =
            Real.exp (logWeightSum f ⌊Real.exp z * invWeightSum f c T n ω⌋₊ +
              (1 - z) * Real.exp z * invWeightSum f c T n ω -
              (1 / 2) * Real.log (invWeightSum f c T n ω) + R) := by
  filter_upwards [hT.ae_universal_edgeworth_expansion hf h_erg,
    hT.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain hf h_erg,
    hT.ae_tendsto_invWeightSum_div_log hf h_erg] with ω huniv ⟨hdiff_M, _⟩ hh_lim
  intro K hK hK_sub hW_ne
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, 0, fun _ _ z hz ↦ (Set.notMem_empty z hz).elim⟩
  have hdiff_W : DifferentiableOn ℂ (profileScaledLimit f c T ω) martingaleDomain :=
    differentiableOn_profileScaledLimit hf T ω hdiff_M
  have hnhd : ∀ z : K, ∃ r > (0 : ℝ), z.1 + r < 1 ∧
      ∀ x ∈ Set.Ioo (z.1 - r) (z.1 + r),
        profileMartingaleLimit f c T ω (x : ℂ) ≠ 0 := fun z ↦ by
    have hz_lt1 : z.1 < 1 := Set.mem_Iio.mp (hK_sub z.2)
    have hM_ne : profileMartingaleLimit f c T ω (z.1 : ℂ) ≠ 0 :=
      (profileScaledLimit_ne_zero_iff f c T ω (z.1 : ℂ)).mp (hW_ne z.1 z.2)
    have hcont : ContinuousAt (fun x : ℝ ↦ profileMartingaleLimit f c T ω (x : ℂ)) z.1 :=
      (hdiff_M.differentiableAt (isOpen_martingaleDomain.mem_nhds
        (ofReal_mem_martingaleDomain hz_lt1))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    obtain ⟨r₀, hr₀_pos, hr₀_ne⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hM_ne)
    let r : ℝ := min (r₀ / 2) ((1 - z.1) / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (by linarith)
    refine ⟨r, hr_pos, by dsimp only [r]; linarith [min_le_right (r₀ / 2) ((1 - z.1) / 2)],
      fun x hx ↦ hr₀_ne (y := x) ?_⟩
    rw [Real.dist_eq]
    have h1 : |x - z.1| < r := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
    exact h1.trans h2
  choose r_z hr_pos hr_lt1 hr_ne using hnhd
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover
    (fun z : K ↦ Set.Ioo (z.1 - r_z z / 2) (z.1 + r_z z / 2))
    (fun _ ↦ isOpen_Ioo)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩,
      ⟨by linarith [hr_pos ⟨z, hz⟩], by linarith [hr_pos ⟨z, hz⟩]⟩⟩)
  obtain ⟨z_min, _, hz_min⟩ := hK.exists_isMinOn hKne continuousOn_id
  obtain ⟨z_max, _, hz_max⟩ := hK.exists_isMaxOn hKne continuousOn_id
  let lead_fn : ℝ → ℝ := fun z ↦
    (profileScaledLimit f c T ω (z : ℂ)).re /
      (Real.exp (z / 2) * Real.sqrt (2 * Real.pi))
  have hlead_cont : ContinuousOn lead_fn K := by
    refine ContinuousOn.div ?_ ?_ (fun z _ ↦ by positivity)
    · exact Complex.continuous_re.comp_continuousOn
        (hdiff_W.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun z hz ↦ ofReal_mem_martingaleDomain (Set.mem_Iio.mp (hK_sub hz)))
    · exact (Real.continuous_exp.comp (continuous_id.div_const 2)).mul continuous_const
        |>.continuousOn
  have hlead_pos : ∀ z ∈ K, 0 < lead_fn z := fun z hz ↦ by
    have hW_pos := (profileScaledLimit_ofReal_properties hf T ω
      ((Set.mem_Iio.mp (hK_sub hz)).trans one_lt_two)).2.2.2.mp (hW_ne z hz)
    dsimp only [lead_fn]; positivity
  obtain ⟨z_lo, hz_lo_K, hlead_min⟩ := hK.exists_isMinOn hKne hlead_cont
  obtain ⟨z_hi, hz_hi_K, hlead_max⟩ := hK.exists_isMaxOn hKne hlead_cont
  let m_lead : ℝ := lead_fn z_lo * Real.exp (-(1 / (2 * Real.exp z_min)))
  have hm_lead_pos : 0 < m_lead := by
    have := hlead_pos z_lo hz_lo_K
    dsimp only [m_lead]; positivity
  let M_lead : ℝ := lead_fn z_hi
  have hM_lead_pos : 0 < M_lead := hlead_pos z_hi hz_hi_K
  have hev_F : ∀ᶠ n in Filter.atTop, ∀ x ∈ F, ∀ (k : ℤ),
      ∀ z ∈ Set.Icc (x.1 - r_z x / 2) (x.1 + r_z x / 2),
        Real.sqrt (invWeightSum f c T n ω) *
          |Real.exp (z * (k : ℝ) - invWeightSum f c T n ω * Real.exp z) *
              weightedLevelProfile (T n ω) f k -
            kmsEdgeworthTerm Complex.exp (profileScaledLimit f c T ω)
              (invWeightSum f c T n ω) z 0 k| ≤ m_lead / 2 := by
    refine (Filter.eventually_all_finset F).mpr fun x _ ↦ ?_
    have hsub_Icc : Set.Icc (x.1 - r_z x / 2) (x.1 + r_z x / 2) ⊆
        Set.Ioo (x.1 - r_z x) (x.1 + r_z x) := fun y hy ↦
      ⟨by linarith [hy.1, hr_pos x], by linarith [hy.2, hr_pos x]⟩
    have hev := (huniv 0 (by linarith [hr_pos x]) (hr_lt1 x).le (hr_ne x)
      isCompact_Icc hsub_Icc).1 (m_lead / 2) (half_pos hm_lead_pos)
    filter_upwards [hev] with n hn k z hz
    rw [Nat.cast_zero, zero_add, ← Real.sqrt_eq_rpow] at hn
    exact hn k z hz
  have ht_h : Filter.Tendsto (fun n ↦ invWeightSum f c T n ω) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have ht_log : Filter.Tendsto (fun n : ℕ ↦ (1 / 2) * Real.log (n : ℝ))
        Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    filter_upwards [(tendsto_order.mp hh_lim).1 (1 / 2) (by norm_num),
      ht_log.eventually_ge_atTop B, Filter.eventually_ge_atTop 2] with n hgt hge hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact hge.trans ((lt_div_iff₀ hlog_pos).mp hgt).le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_F.and (ht_h.eventually_ge_atTop 1))
  let z_abs_max : ℝ := max |z_min| |z_max|
  let C_bound : ℝ := max |Real.log (m_lead / 2)| |Real.log (M_lead + m_lead / 2)| + z_abs_max
  have hC_nn : 0 ≤ C_bound := by dsimp only [C_bound, z_abs_max]; positivity
  refine ⟨C_bound, hC_nn, N, fun n hn z hzK ↦ ?_⟩
  obtain ⟨hF_n, hh_ge1⟩ := hN n hn
  have hh_pos : 0 < invWeightSum f c T n ω := zero_lt_one.trans_le hh_ge1
  have hsqrt_pos : 0 < Real.sqrt (invWeightSum f c T n ω) := Real.sqrt_pos.mpr hh_pos
  obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hF_cov hzK)
  let k_n : ℕ := ⌊Real.exp z * invWeightSum f c T n ω⌋₊
  have hbd_z := hF_n x hxF (k_n : ℤ) z ⟨hzx.1.le, hzx.2.le⟩
  rw [weightedLevelProfile_natCast, Int.cast_natCast,
    kmsEdgeworthTerm_cexp_zero_eq (hW_ne z hzK)] at hbd_z
  let x_coord : ℝ :=
    ((k_n : ℝ) - invWeightSum f c T n ω * Real.exp z) /
      (Real.exp (z / 2) * Real.sqrt (invWeightSum f c T n ω))
  have hk_le : (k_n : ℝ) ≤ Real.exp z * invWeightSum f c T n ω :=
    Nat.floor_le (by positivity)
  have hk_gt : Real.exp z * invWeightSum f c T n ω - 1 < (k_n : ℝ) :=
    Nat.sub_one_lt_floor _
  have hx_sq_ub : x_coord ^ 2 / 2 ≤ 1 / (2 * Real.exp z_min) := by
    have hnum_abs : |(k_n : ℝ) - invWeightSum f c T n ω * Real.exp z| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hden_pos : 0 < Real.exp (z / 2) * Real.sqrt (invWeightSum f c T n ω) := by positivity
    have hden_sq : Real.exp z_min ≤
        (Real.exp (z / 2) * Real.sqrt (invWeightSum f c T n ω)) ^ 2 := by
      rw [mul_pow, sq (Real.exp (z / 2)), ← Real.exp_add, add_halves,
        Real.sq_sqrt hh_pos.le]
      calc Real.exp z_min ≤ Real.exp z * 1 := by
            rw [mul_one]; exact Real.exp_le_exp.mpr (hz_min hzK)
        _ ≤ Real.exp z * invWeightSum f c T n ω :=
            mul_le_mul_of_nonneg_left hh_ge1 (Real.exp_pos z).le
    have hquot_sq : x_coord ^ 2 ≤ 1 / Real.exp z_min := by
      dsimp only [x_coord]
      rw [div_pow, ← sq_abs ((k_n : ℝ) - _)]
      exact (div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hnum_abs) (sq_nonneg _)).trans
        (one_div_le_one_div_of_le (Real.exp_pos z_min) hden_sq)
    linarith [show (1 / Real.exp z_min) / 2 = 1 / (2 * Real.exp z_min) by ring]
  let T_approx : ℝ :=
    lead_fn z * Real.exp (-x_coord ^ 2 / 2)
  have hT_rewrite : Real.sqrt (invWeightSum f c T n ω) *
      ((profileScaledLimit f c T ω (z : ℂ)).re * Real.exp (-x_coord ^ 2 / 2) /
        (Real.exp (z / 2) * Real.sqrt (2 * Real.pi * invWeightSum f c T n ω))) = T_approx := by
    dsimp only [T_approx, lead_fn]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    field_simp [hsqrt_pos.ne', (Real.exp_pos (z / 2)).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
  let Y : ℝ := Real.sqrt (invWeightSum f c T n ω) *
    (Real.exp (z * (k_n : ℝ) - invWeightSum f c T n ω * Real.exp z) *
      (((T n ω).levelCount k_n : ℝ) * Real.exp (-logWeightSum f k_n)))
  have hYT_abs : |Y - T_approx| ≤ m_lead / 2 := by
    have hid : Real.sqrt (invWeightSum f c T n ω) *
        |Real.exp (z * (k_n : ℝ) - invWeightSum f c T n ω * Real.exp z) *
            (((T n ω).levelCount k_n : ℝ) * Real.exp (-logWeightSum f k_n)) -
          (profileScaledLimit f c T ω (z : ℂ)).re * Real.exp (-x_coord ^ 2 / 2) /
            (Real.exp (z / 2) * Real.sqrt (2 * Real.pi * invWeightSum f c T n ω))| =
        |Y - T_approx| := by
      rw [← abs_of_pos hsqrt_pos, ← abs_mul, mul_sub, hT_rewrite]
    rwa [← hid]
  have hT_lb : m_lead ≤ T_approx := by
    dsimp only [m_lead, T_approx]
    exact mul_le_mul (hlead_min hzK) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (hlead_pos z hzK).le
  have hT_ub : T_approx ≤ M_lead := by
    dsimp only [M_lead, T_approx]
    calc lead_fn z * Real.exp (-x_coord ^ 2 / 2)
        ≤ lead_fn z * 1 :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x_coord]))
            (hlead_pos z hzK).le
      _ ≤ lead_fn z_hi := by rw [mul_one]; exact hlead_max hzK
  have hY_lb : m_lead / 2 ≤ Y := by linarith [(abs_le.mp hYT_abs).1]
  have hY_ub : Y ≤ M_lead + m_lead / 2 := by linarith [(abs_le.mp hYT_abs).2]
  have hY_pos : 0 < Y := (half_pos hm_lead_pos).trans_le hY_lb
  have hcnt_pos_real : 0 < ((T n ω).levelCount k_n : ℝ) := by
    by_contra hnp; push Not at hnp
    have h0 : ((T n ω).levelCount k_n : ℝ) = 0 :=
      le_antisymm hnp (Nat.cast_nonneg _)
    have hY0 : Y = 0 := by dsimp only [Y]; rw [h0]; ring
    linarith
  have hcnt_ge1 : 1 ≤ (T n ω).levelCount k_n := by
    have : (0 : ℕ) < (T n ω).levelCount k_n := by exact_mod_cast hcnt_pos_real
    omega
  refine ⟨hcnt_ge1, ?_⟩
  let R : ℝ := Real.log Y - z * ((k_n : ℝ) - Real.exp z * invWeightSum f c T n ω)
  have hlog_Y_abs : |Real.log Y| ≤
      max |Real.log (m_lead / 2)| |Real.log (M_lead + m_lead / 2)| := by
    have h1 : Real.log (m_lead / 2) ≤ Real.log Y := Real.log_le_log (half_pos hm_lead_pos) hY_lb
    have h2 : Real.log Y ≤ Real.log (M_lead + m_lead / 2) := Real.log_le_log hY_pos hY_ub
    let A_l : ℝ := |Real.log (m_lead / 2)|
    let B_l : ℝ := |Real.log (M_lead + m_lead / 2)|
    have hm1 : A_l ≤ max A_l B_l := le_max_left _ _
    have hm2 : B_l ≤ max A_l B_l := le_max_right _ _
    have ha1 : -A_l ≤ Real.log (m_lead / 2) := neg_abs_le _
    have ha2 : Real.log (M_lead + m_lead / 2) ≤ B_l := le_abs_self _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz_shift_abs : |z * ((k_n : ℝ) - Real.exp z * invWeightSum f c T n ω)| ≤ z_abs_max := by
    rw [abs_mul]
    have hdiff1 : |(k_n : ℝ) - Real.exp z * invWeightSum f c T n ω| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hz_abs : |z| ≤ z_abs_max := by
      have hz1 : z_min ≤ z := hz_min hzK
      have hz2 : z ≤ z_max := hz_max hzK
      have hm1 : |z_min| ≤ z_abs_max := le_max_left _ _
      have hm2 : |z_max| ≤ z_abs_max := le_max_right _ _
      have ha1 : -|z_min| ≤ z_min := neg_abs_le z_min
      have ha2 : z_max ≤ |z_max| := le_abs_self z_max
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_of_le_one_right (abs_nonneg z) hdiff1).trans hz_abs
  have hR_abs : |R| ≤ C_bound := by
    dsimp only [R, C_bound]
    exact (abs_sub _ _).trans (add_le_add hlog_Y_abs hz_shift_abs)
  refine ⟨R, hR_abs, ?_⟩
  have hlog_Y_eq : Real.log Y =
      (1 / 2) * Real.log (invWeightSum f c T n ω) +
        (z * (k_n : ℝ) - invWeightSum f c T n ω * Real.exp z) +
        Real.log ((T n ω).levelCount k_n : ℝ) - logWeightSum f k_n := by
    dsimp only [Y]
    rw [Real.log_mul hsqrt_pos.ne' (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_mul hcnt_pos_real.ne' (Real.exp_pos _).ne',
      Real.log_sqrt hh_pos.le, Real.log_exp, Real.log_exp]
    ring
  have hlog_cnt : Real.log ((T n ω).levelCount k_n : ℝ) =
      logWeightSum f k_n + (1 - z) * Real.exp z * invWeightSum f c T n ω -
        (1 / 2) * Real.log (invWeightSum f c T n ω) + R := by
    dsimp only [R]
    linarith
  rw [← Real.exp_log hcnt_pos_real, hlog_cnt]

/-- **Equation (3.19) (label `eq limite profil h n`)** for a fixed compact subset
$K \subset (-\infty, 1)$. -/
theorem ae_large_deviation_profile (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Iio 1) :
    ∀ᵐ ω ∂P, (∀ z ∈ K, profileScaledLimit f c T ω (z : ℂ) ≠ 0) →
      ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
        1 ≤ (T n ω).levelCount ⌊Real.exp z * invWeightSum f c T n ω⌋₊ ∧
        ∃ R : ℝ, |R| ≤ C ∧
          ((T n ω).levelCount ⌊Real.exp z * invWeightSum f c T n ω⌋₊ : ℝ) =
            Real.exp (logWeightSum f ⌊Real.exp z * invWeightSum f c T n ω⌋₊ +
              (1 - z) * Real.exp z * invWeightSum f c T n ω -
              (1 / 2) * Real.log (invWeightSum f c T n ω) + R) := by
  filter_upwards [hT.ae_universal_large_deviation_profile hf h_erg] with ω hω hW_ne
  exact hω hK hK_sub hW_ne

end EdgeworthExpansion

end IsDepthWeightedTreeProcess

end Papers.arxiv_2607_05366
