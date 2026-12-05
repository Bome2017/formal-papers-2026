module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A Capacitary
   Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs",
   arXiv:2606.19650 (v1), https://arxiv.org/abs/2606.19650. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.NormalizedLaplacian
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_19650.CutoffCalculus

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Capacitary Nonexistence Theorem for Semilinear Elliptic Inequalities with Potentials

This module formalizes the potential-absorption identities for the ground-state $H$-Laplacian,
the main capacitary nonexistence theorem with potential (proved via ground-state
$H$-transformation, power-cutoff convexity, discrete integration by parts, Hölder's inequality,
uniform energy boundedness, Fatou/pointwise limit summability, and tail decay along escaping
sets), its `Finset`-indexed asymptotic $O(\cdot)$ specialization, and the Gu–Huang–Sun uniform
transition-bound predicate from Mohamed Jleli and Bessem Samet, *A Capacitary Approach to
Semilinear Elliptic Inequalities with Potentials on Weighted Graphs* (`arXiv:2606.19650v1`).
All results are proved under standard Lean axioms.

## Main declarations

- **Ground-state potential-absorption identities**:
  `Papers.arxiv_2606_19650.muHLaplacian_div_of_potential`,
  `Papers.arxiv_2606_19650.muLaplacian_mul_add_potential`.
- **Capacitary calculus and main nonexistence theorem**:
  `Papers.arxiv_2606_19650.muHLaplacian_div_add_le_zero`,
  `Papers.arxiv_2606_19650.neg_muHLaplacian_rpow_le`,
  `Papers.arxiv_2606_19650.eq_zero_of_semilinear_ineq_of_capacitary`,
  `Papers.arxiv_2606_19650.eventually_vertexSetMeasure_le_iff_isBigO_finset`,
  `Papers.arxiv_2606_19650.eq_zero_of_semilinear_ineq_of_capacitary_finset`.
- **Gu–Huang–Sun uniform transition-probability predicate**:
  `Papers.arxiv_2606_19650.HasGuHuangSunCondition`,
  `Papers.arxiv_2606_19650.hasGuHuangSunCondition_def`,
  `Papers.arxiv_2606_19650.hasGuHuangSunCondition_iff`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2606.19650v1`):
- Section 1: Gu–Huang–Sun uniform lower transition-probability condition (`\eqref{p0-cd}`).
- Section 3: structural assumptions `(A1)`–`(A3)`, potential-absorption remark ($\Delta u + w u
  = H \Delta_H z$), and main
  capacitary nonexistence theorem.
- Section 4: proof of `\ref{T3.1}` via the $H$-transformed inequality, strong positivity,
  integration by
  parts, power-cutoff convexity for $-\Delta_H(\varphi_R^s)$, Hölder's inequality, uniform bound
  and global
  summability, and tail decay along escaping
  sets.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2606_19650

open WeightedGraph

/-! ### Ground-State Potential-Absorption Identities -/

section PotentialAbsorption

variable {V : Type*}

/-- Pointwise $H$-transform identity for a positive solution $H > 0$ of $\Delta H + w H = 0$:
$\Delta_H(u / H)(x) = \frac{\Delta u(x) + w(x) u(x)}{H(x)}$. -/
theorem muHLaplacian_div_of_potential {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) {μ H w : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x)
    (hw : ∀ x, muLaplacian ω μ H x + w x * H x = 0) (u : V → ℝ) (x : V) :
    muHLaplacian ω μ H (fun y ↦ u y / H y) x =
      (muLaplacian ω μ u x + w x * u x) / H x := by
  rw [muHLaplacian_div hω hfin hμ hH u x,
    show muLaplacian ω μ H x = -(w x * H x) by linarith [hw x]]
  have hHx : H x ≠ 0 := (hH x).ne'
  field_simp [hHx]
  ring

/-- Conjugated Schrödinger identity for a positive solution $H > 0$ of $\Delta H + w H = 0$:
$\Delta(H z)(x) + w(x) H(x) z(x) = H(x) \Delta_H z(x)$. -/
theorem muLaplacian_mul_add_potential {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hfin : IsLocallyFiniteWeight ω) {μ H w : V → ℝ}
    (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x)
    (hw : ∀ x, muLaplacian ω μ H x + w x * H x = 0) (z : V → ℝ) (x : V) :
    muLaplacian ω μ (fun y ↦ H y * z y) x + w x * (H x * z x) =
      H x * muHLaplacian ω μ H z x := by
  have hdiv := muHLaplacian_div_of_potential hω hfin hμ hH hw (fun y ↦ H y * z y) x
  rw [show (fun y ↦ H y * z y / H y) = z from
    funext fun y ↦ mul_div_cancel_left₀ (z y) (hH y).ne'] at hdiv
  rw [hdiv, mul_div_cancel₀ _ (hH x).ne']

end PotentialAbsorption

/-! ### Capacitary Calculus and Main Nonexistence Theorem -/

section CapacitaryNonexistence

variable {V : Type*}

private lemma rpow_sub_rpow_le_mul_sub {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 < s) :
    a ^ s - b ^ s ≤ s * a ^ (s - 1) * (a - b) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow hs0.ne', Real.zero_rpow hs1.ne']; linarith [Real.rpow_nonneg hb s]
  · let q : ℝ := Real.conjExponent s
    have hyoung := Real.young_inequality_of_nonneg hb (Real.rpow_nonneg ha (s - 1))
      (Real.HolderConjugate.conjExponent hs)
    have hq_eq : q = s / (s - 1) :=
      (Real.holderConjugate_iff_eq_conjExponent hs).mp (Real.HolderConjugate.conjExponent hs)
    have haq : (a ^ (s - 1)) ^ q = a ^ s := by
      rw [← Real.rpow_mul ha, hq_eq, mul_div_cancel₀ _ hs1.ne']
    have hdiv_q : a ^ s / q = ((s - 1) / s) * a ^ s := by
      rw [hq_eq]; field_simp [hs0.ne', hs1.ne']
    rw [haq, hdiv_q] at hyoung
    have hmul := mul_le_mul_of_nonneg_left hyoung hs0.le
    have hrhs : s * (b ^ s / s + (s - 1) / s * a ^ s) = b ^ s + (s - 1) * a ^ s := by
      field_simp [hs0.ne']
    have has_eq : a ^ (s - 1) * a = a ^ s := by
      rw [Real.rpow_sub_one ha_pos.ne', div_mul_cancel₀ _ ha_pos.ne']
    have hlhs : s * a ^ (s - 1) * (a - b) = s * a ^ s - s * (b * a ^ (s - 1)) := by
      rw [show s * a ^ (s - 1) * (a - b) = s * (a ^ (s - 1) * a) - s * (b * a ^ (s - 1)) by ring,
        has_eq]
    linarith

/-- **Transformed semilinear inequality under the ground-state $H$-transform**: if $H > 0$ solves
$\Delta H + w H = 0$ and $u \ge 0$ satisfies $\Delta u + w u + v u^\sigma \le 0$, then the
quotient $z = u / H$ satisfies $\Delta_H z + v H^{\sigma - 1} z^\sigma \le 0$ on $V$. -/
theorem muHLaplacian_div_add_le_zero {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    {μ H w v u : V → ℝ} {σ : ℝ}
    (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x)
    (hA1 : ∀ x, muLaplacian ω μ H x + w x * H x = 0)
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_sol : ∀ x, muLaplacian ω μ u x + w x * u x + v x * (u x) ^ σ ≤ 0) (x : V) :
    muHLaplacian ω μ H (fun y ↦ u y / H y) x +
      v x * (H x) ^ (σ - 1) * (u x / H x) ^ σ ≤ 0 := by
  have hHx : H x ≠ 0 := (hH x).ne'
  have hHσ : (H x) ^ σ ≠ 0 := (Real.rpow_pos_of_pos (hH x) σ).ne'
  rw [muHLaplacian_div_of_potential hω hfin hμ hH hA1 u x]
  have hpow : v x * (H x) ^ (σ - 1) * (u x / H x) ^ σ = v x * (u x) ^ σ / H x := by
    rw [Real.rpow_sub_one hHx σ, Real.div_rpow (hu_nonneg x) (hH x).le σ]
    field_simp [hHx, hHσ]
  rw [hpow, ← add_div]
  exact div_nonpos_of_nonpos_of_nonneg (hu_sol x) (hH x).le

/-- **Power-cutoff convexity estimate for the $H$-Laplacian**: for every exponent $s > 1$ and
every nonnegative function $\varphi : V \to [0, \infty)$,
$-\Delta_H(\varphi^s)(x) \le s \, \varphi(x)^{s - 1} (-\Delta_H \varphi(x))^+$. -/
theorem neg_muHLaplacian_rpow_le {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    {μ H : V → ℝ} (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x)
    {s : ℝ} (hs : 1 < s) {φ : V → ℝ} (hφ : ∀ x, 0 ≤ φ x) (x : V) :
    -muHLaplacian ω μ H (fun y ↦ (φ y) ^ s) x ≤
      s * (φ x) ^ (s - 1) * posPart (-muHLaplacian ω μ H φ x) := by
  have hden_pos : 0 < (H x) ^ 2 * μ x := mul_pos (sq_pos_of_pos (hH x)) (hμ x)
  have hsum_le : ∑ y ∈ (hfin.finite x).toFinset, ω x y * H x * H y * ((φ x) ^ s - (φ y) ^ s) ≤
      s * (φ x) ^ (s - 1) *
        ∑ y ∈ (hfin.finite x).toFinset, ω x y * H x * H y * (φ x - φ y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (rpow_sub_rpow_le_mul_sub (hφ x) (hφ y) hs)
      (mul_nonneg (mul_nonneg (hω.nonneg x y) (hH x).le) (hH y).le)).trans_eq (by ring)
  have h1 : -muHLaplacian ω μ H (fun y ↦ (φ y) ^ s) x =
      (1 / ((H x) ^ 2 * μ x)) *
        ∑ y ∈ (hfin.finite x).toFinset, ω x y * H x * H y * ((φ x) ^ s - (φ y) ^ s) := by
    rw [muHLaplacian_eq_sum_toFinset hfin, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : -muHLaplacian ω μ H φ x =
      (1 / ((H x) ^ 2 * μ x)) *
        ∑ y ∈ (hfin.finite x).toFinset, ω x y * H x * H y * (φ x - φ y) := by
    rw [muHLaplacian_eq_sum_toFinset hfin, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstep1 : -muHLaplacian ω μ H (fun y ↦ (φ y) ^ s) x ≤
      s * (φ x) ^ (s - 1) * (-muHLaplacian ω μ H φ x) := by
    rw [h1, h2]
    exact (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hden_pos.le)).trans_eq (by ring)
  exact hstep1.trans (mul_le_mul_of_nonneg_left (le_posPart _)
    (mul_nonneg (zero_lt_one.trans hs).le (Real.rpow_nonneg (hφ x) _)))

private lemma holder_integrand_split {μx Hx vx zx φx σ s : ℝ}
    (hμ : 0 < μx) (hH : 0 < Hx) (hv : 0 < vx) (hz : 0 ≤ zx) (hφ : 0 ≤ φx) (hσ : 1 < σ) :
    (Hx ^ 2 * μx) * zx * φx ^ (s / σ) =
      ((Hx ^ 2 * μx) * (vx * Hx ^ (σ - 1)) * zx ^ σ * φx ^ s) ^ (1 / σ) *
        (μx * Hx * vx ^ (-(1 : ℝ) / (σ - 1))) ^ (1 / Real.conjExponent σ) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  let lhs : ℝ := (Hx ^ 2 * μx) * zx * φx ^ (s / σ)
  let A : ℝ := (Hx ^ 2 * μx) * (vx * Hx ^ (σ - 1)) * zx ^ σ * φx ^ s
  let B : ℝ := μx * Hx * vx ^ (-(1 : ℝ) / (σ - 1))
  let rhs : ℝ := A ^ (1 / σ) * B ^ (1 / Real.conjExponent σ)
  have hlhs_nn : 0 ≤ lhs :=
    mul_nonneg (mul_nonneg (mul_pos (sq_pos_of_pos hH) hμ).le hz) (Real.rpow_nonneg hφ _)
  have hA_nn : 0 ≤ A :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_pos (sq_pos_of_pos hH) hμ).le
      (mul_pos hv (Real.rpow_pos_of_pos hH _)).le) (Real.rpow_nonneg hz _))
      (Real.rpow_nonneg hφ _)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_pos hμ hH).le (Real.rpow_nonneg hv.le _)
  have hrhs_nn : 0 ≤ rhs := mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _)
  have hpow_eq : lhs ^ σ = rhs ^ σ := by
    have hq_exp : 1 / Real.conjExponent σ * σ = σ - 1 := by
      rw [(Real.holderConjugate_iff_eq_conjExponent hσ).mp (Real.HolderConjugate.conjExponent hσ)]
      field_simp [hσ0.ne', hσ1.ne']
    have hrhs_pow : rhs ^ σ = A * B ^ (σ - 1) := by
      dsimp [rhs]
      rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
        ← Real.rpow_mul hA_nn, one_div_mul_cancel hσ0.ne', Real.rpow_one,
        ← Real.rpow_mul hB_nn, hq_exp]
    have hB_pow : B ^ (σ - 1) = μx ^ (σ - 1) * Hx ^ (σ - 1) * vx⁻¹ := by
      dsimp [B]
      rw [Real.mul_rpow (mul_pos hμ hH).le (Real.rpow_nonneg hv.le _),
        Real.mul_rpow hμ.le hH.le, ← Real.rpow_mul hv.le,
        div_mul_cancel₀ _ hσ1.ne', Real.rpow_neg_one]
    have hH_comb : Hx ^ 2 * Hx ^ (σ - 1) * Hx ^ (σ - 1) = (Hx ^ 2) ^ σ := by
      rw [show (Hx ^ 2 : ℝ) = Hx ^ (2 : ℝ) from (Real.rpow_natCast Hx 2).symm,
        ← Real.rpow_add hH, ← Real.rpow_add hH, ← Real.rpow_mul hH.le]
      congr 1; ring
    have hμ_comb : μx * μx ^ (σ - 1) = μx ^ σ := by
      rw [show μx * μx ^ (σ - 1) = μx ^ (1 : ℝ) * μx ^ (σ - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hμ, add_sub_cancel]
    have hlhs_pow : lhs ^ σ = (Hx ^ 2) ^ σ * μx ^ σ * zx ^ σ * φx ^ s := by
      dsimp [lhs]
      rw [Real.mul_rpow (mul_nonneg (mul_pos (sq_pos_of_pos hH) hμ).le hz)
        (Real.rpow_nonneg hφ _), Real.mul_rpow (mul_pos (sq_pos_of_pos hH) hμ).le hz,
        Real.mul_rpow (sq_pos_of_pos hH).le hμ.le, ← Real.rpow_mul hφ, div_mul_cancel₀ _ hσ0.ne']
    rw [hrhs_pow, hlhs_pow]; dsimp [A]; rw [hB_pow]
    exact ((by rw [hH_comb, hμ_comb, mul_inv_cancel₀ hv.ne', mul_one] :
      (Hx ^ 2) ^ σ * μx ^ σ * zx ^ σ * φx ^ s =
        (Hx ^ 2 * Hx ^ (σ - 1) * Hx ^ (σ - 1)) * (μx * μx ^ (σ - 1)) *
          (vx * vx⁻¹) * zx ^ σ * φx ^ s)).trans (by ring)
  change lhs = rhs
  rw [show lhs = (lhs ^ σ) ^ (1 / σ) by
      rw [← Real.rpow_mul hlhs_nn, mul_one_div_cancel hσ0.ne', Real.rpow_one],
    hpow_eq, ← Real.rpow_mul hrhs_nn, mul_one_div_cancel hσ0.ne', Real.rpow_one]

private lemma le_rpow_of_le_mul_rpow_one_div {I C σ : ℝ}
    (hI : 0 ≤ I) (hC : 0 ≤ C) (hσ : 1 < σ) (hle : I ≤ C * I ^ (1 / σ)) :
    I ≤ C ^ (σ / (σ - 1)) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  rcases eq_or_lt_of_le hI with rfl | hI_pos
  · exact Real.rpow_nonneg hC _
  · have hI_rpow_pos : 0 < I ^ (1 / σ) := Real.rpow_pos_of_pos hI_pos _
    have h1 : I ^ ((σ - 1) / σ) * I ^ (1 / σ) = I := by
      rw [← Real.rpow_add hI_pos,
        show (σ - 1) / σ + 1 / σ = 1 by field_simp [hσ0.ne']; ring, Real.rpow_one]
    have hdiv : I ^ ((σ - 1) / σ) ≤ C := le_of_mul_le_mul_right (h1.trans_le hle) hI_rpow_pos
    rw [show I = (I ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)) by
      rw [← Real.rpow_mul hI_pos.le,
        show (σ - 1) / σ * (σ / (σ - 1)) = 1 by field_simp [hσ0.ne', hσ1.ne'], Real.rpow_one]]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hI_pos.le _) hdiv (div_pos hσ0 hσ1).le

private lemma tendsto_finset_sum_atTop {ι : Type*} (F : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ F, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun R ↦ ∑ i ∈ F, f i R) Filter.atTop (nhds (∑ i ∈ F, l i)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma exists_finset_disjoint_sum_lt {W : V → ℝ} (hW : Summable W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset V, ∀ G : Finset V, Disjoint G K → ∑ x ∈ G, W x < δ := by
  classical
  have hHasSum : Filter.Tendsto (fun s : Finset V ↦ ∑ x ∈ s, W x) Filter.atTop
      (nhds (∑' x, W x)) := hW.hasSum
  rw [Metric.tendsto_atTop] at hHasSum
  obtain ⟨K, hK⟩ := hHasSum (δ / 2) (half_pos hδ)
  refine ⟨K, fun G hGK ↦ ?_⟩
  have h1 := hK (G ∪ K) Finset.subset_union_right
  have h2 := hK K Finset.Subset.rfl
  rw [Real.dist_eq, Finset.sum_union hGK] at h1
  rw [Real.dist_eq] at h2
  linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]

private lemma tsum_power_cutoff_le_finset_sum {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    {μ H vH z φR : V → ℝ} {σ s C R γ : ℝ} {ER : Set V} [DecidablePred (· ∈ ER)]
    (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x) (hs1 : 1 < s)
    (hz_nn : ∀ x, 0 ≤ z x)
    (hz_ineq : ∀ x, muHLaplacian ω μ H z x + vH x * (z x) ^ σ ≤ 0)
    (hφ_supp : (Function.support φR).Finite)
    (hφ_nn : ∀ x, 0 ≤ φR x)
    (hA2 : ∀ x, posPart (-muHLaplacian ω μ H φR x) ≤ (C / R ^ γ) * ER.indicator 1 x) :
    (∑' x, gstMeasure μ H x * vH x * (z x) ^ σ * (φR x) ^ s) ≤
      (s * C / R ^ γ) * ∑ x ∈ hφ_supp.toFinset.filter (· ∈ ER),
        gstMeasure μ H x * z x * (φR x) ^ (s - 1) := by
  let μH := gstMeasure μ H
  let ωH := gstWeight ω H
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hμH_pos : ∀ x, 0 < μH x := gstMeasure_pos hμ hH
  have hωH : IsGraphWeight ωH :=
    isGraphWeight_gstWeight_of_locallyFinite hω hfin fun x ↦ (hH x).le
  have hfinH : IsLocallyFiniteWeight ωH := isLocallyFiniteWeight_gstWeight hfin H
  have hψ_supp : (Function.support (fun x ↦ (φR x) ^ s)).Finite := hφ_supp.subset fun x hx ↦ by
    rw [Function.mem_support] at hx ⊢; exact fun h0 ↦ hx (by rw [h0, Real.zero_rpow hs0.ne'])
  have hibp := tsum_muLaplacian_mul_eq_tsum_mul_muLaplacian hωH hfinH hμH_pos
    (f := z) (g := fun x ↦ (φR x) ^ s) (Or.inr hψ_supp)
  have hsum_lhs : Summable (fun x ↦ μH x * vH x * (z x) ^ σ * (φR x) ^ s) :=
    summable_of_ne_finset_zero (s := hφ_supp.toFinset) fun x hx ↦ by
      have h0 : φR x = 0 := by by_contra hne; exact hx (hφ_supp.mem_toFinset.mpr hne)
      rw [h0, Real.zero_rpow hs0.ne', mul_zero]
  have hstep_ibp : (∑' x, μH x * vH x * (z x) ^ σ * (φR x) ^ s) ≤
      ∑' x, z x * (-muHLaplacian ω μ H (fun y ↦ (φR y) ^ s) x) * μH x := by
    refine (hsum_lhs.tsum_le_tsum (fun x ↦ ?_)
      (summable_muLaplacian_mul hωH hfinH μH (f := z) (Or.inr hψ_supp)).neg).trans_eq ?_
    · have hmul := mul_le_mul_of_nonneg_right (hz_ineq x)
        (mul_nonneg (hμH_pos x).le (Real.rpow_nonneg (hφ_nn x) s))
      rw [muHLaplacian_def] at hmul; dsimp [μH, ωH] at hmul ⊢; linarith
    · rw [tsum_neg]
      change -(∑' x, muLaplacian ωH μH z x * (φR x) ^ s * μH x) =
        ∑' x, z x * (-muLaplacian ωH μH (fun y ↦ (φR y) ^ s) x) * μH x
      rw [hibp, ← tsum_neg]; exact tsum_congr fun _ ↦ by ring
  let T : Finset V := hφ_supp.toFinset.filter (· ∈ ER)
  have hvanish : ∀ x ∉ T,
      (s * C / R ^ γ) * (μH x * z x * (φR x) ^ (s - 1) * ER.indicator 1 x) = 0 := by
    intro x hx
    by_cases hxE : x ∈ ER
    · have hxS : x ∉ hφ_supp.toFinset := fun hm ↦ hx (Finset.mem_filter.mpr ⟨hm, hxE⟩)
      have h0 : φR x = 0 := by by_contra hne; exact hxS (hφ_supp.mem_toFinset.mpr hne)
      rw [h0, Real.zero_rpow (sub_pos.mpr hs1).ne']; ring
    · rw [Set.indicator_of_notMem hxE]; ring
  have hstep_dom : (∑' x, z x * (-muHLaplacian ω μ H (fun y ↦ (φR y) ^ s) x) * μH x) ≤
      ∑' x, (s * C / R ^ γ) * (μH x * z x * (φR x) ^ (s - 1) * ER.indicator 1 x) := by
    have hsum_lap : Summable (fun x ↦
        z x * (-muHLaplacian ω μ H (fun y ↦ (φR y) ^ s) x) * μH x) :=
      ((summable_mul_muLaplacian hωH hfinH μH (f := z)
        (g := fun y ↦ (φR y) ^ s) (Or.inr hψ_supp)).neg).congr fun x ↦ by
          rw [muHLaplacian_def]; ring
    refine hsum_lap.tsum_le_tsum (fun x ↦ ?_) (summable_of_ne_finset_zero hvanish)
    have hcomb := (neg_muHLaplacian_rpow_le hω hfin hμ hH hs1 hφ_nn x).trans
      (mul_le_mul_of_nonneg_left (hA2 x) (mul_nonneg hs0.le (Real.rpow_nonneg (hφ_nn x) _)))
    exact ((by ring : z x * (-muHLaplacian ω μ H (fun y ↦ (φR y) ^ s) x) * μH x =
      (μH x * z x) * (-muHLaplacian ω μ H (fun y ↦ (φR y) ^ s) x)).trans_le
      (mul_le_mul_of_nonneg_left hcomb (mul_nonneg (hμH_pos x).le (hz_nn x)))).trans_eq (by ring)
  have htsum_T : (∑' x, (s * C / R ^ γ) *
        (μH x * z x * (φR x) ^ (s - 1) * ER.indicator 1 x)) =
      (s * C / R ^ γ) * ∑ x ∈ T, μH x * z x * (φR x) ^ (s - 1) := by
    rw [tsum_eq_sum hvanish, ← Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Set.indicator_of_mem (Finset.mem_filter.mp hx).2, Pi.one_apply, mul_one]
  exact (hstep_ibp.trans hstep_dom).trans_eq htsum_T

private lemma finset_sum_cutoff_holder_le {μ H v z φR : V → ℝ} {σ C₁ R γ : ℝ} {ER : Set V}
    (T : Finset V) (hT_sub : (T : Set V) ⊆ ER)
    (hμ : ∀ x, 0 < μ x) (hH : ∀ x, 0 < H x) (hv : ∀ x, 0 < v x)
    (hz_pos : ∀ x, 0 < z x) (hφ_mem : ∀ x, φR x ∈ Set.Icc (0 : ℝ) 1)
    (hσ : 1 < σ) (hγ : 0 < γ) (hC₁_pos : 0 < C₁) (hR_pos : 0 < R) (hR_one : 1 ≤ R)
    (hCap_R : vertexSetMeasure (fun x ↦ μ x * H x * (v x) ^ (-(1 : ℝ) / (σ - 1))) ER ≤
      ENNReal.ofReal (C₁ * R ^ (γ * σ / (σ - 1)))) :
    let s := σ / (σ - 1) + 1
    ∑ x ∈ T, gstMeasure μ H x * z x * (φR x) ^ (s - 1) ≤
      (∑ x ∈ T, gstMeasure μ H x * (v x * (H x) ^ (σ - 1)) * (z x) ^ σ * (φR x) ^ s) ^ (1 / σ) *
        (C₁ ^ ((σ - 1) / σ) * R ^ γ) := by
  intro s
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hs1 : 1 < s := by dsimp [s]; linarith [div_pos hσ0 hσ1]
  have hs0 : 0 < s := zero_lt_one.trans hs1
  let W : V → ℝ := fun x ↦ gstMeasure μ H x * (v x * (H x) ^ (σ - 1)) * (z x) ^ σ
  have hW_pos : ∀ x, 0 < W x := fun x ↦ mul_pos (mul_pos (gstMeasure_pos hμ hH x)
    (mul_pos (hv x) (Real.rpow_pos_of_pos (hH x) _))) (Real.rpow_pos_of_pos (hz_pos x) σ)
  let B : V → ℝ := fun x ↦ μ x * H x * (v x) ^ (-(1 : ℝ) / (σ - 1))
  have hB_nn : ∀ x, 0 ≤ B x := fun x ↦
    mul_nonneg (mul_pos (hμ x) (hH x)).le (Real.rpow_nonneg (hv x).le _)
  let q : ℝ := Real.conjExponent σ
  have hpq : σ.HolderConjugate q := Real.HolderConjugate.conjExponent hσ
  let f : V → ℝ := fun x ↦ (W x * (φR x) ^ s) ^ (1 / σ)
  let g : V → ℝ := fun x ↦ (B x) ^ (1 / q)
  have hle_fg : ∑ x ∈ T, gstMeasure μ H x * z x * (φR x) ^ (s - 1) ≤ ∑ x ∈ T, f x * g x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hmem := hφ_mem x
    have hφ_pow : (φR x) ^ (s - 1) ≤ (φR x) ^ (s / σ) := by
      have hexp : s / σ ≤ s - 1 := by
        have : s - 1 - s / σ = (σ - 1) / σ := by dsimp [s]; field_simp [hσ0.ne', hσ1.ne']; ring
        linarith [div_pos hσ1 hσ0]
      rcases eq_or_lt_of_le hmem.1 with h0 | hpos
      · rw [← h0, Real.zero_rpow (sub_pos.mpr hs1).ne', Real.zero_rpow (div_pos hs0 hσ0).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hmem.2 hexp
    have hsplit := holder_integrand_split (hμ x) (hH x) (hv x) (hz_pos x).le hmem.1 hσ (s := s)
    rw [← gstMeasure_def] at hsplit
    exact (mul_le_mul_of_nonneg_left hφ_pow
      (mul_nonneg (gstMeasure_pos hμ hH x).le (hz_pos x).le)).trans_eq hsplit
  have hlp := Real.inner_le_Lp_mul_Lq_of_nonneg T hpq (f := f) (g := g)
    (fun x _ ↦ Real.rpow_nonneg (mul_nonneg (hW_pos x).le (Real.rpow_nonneg (hφ_mem x).1 s)) _)
    (fun x _ ↦ Real.rpow_nonneg (hB_nn x) _)
  have hfp : ∀ x ∈ T, f x ^ σ = W x * (φR x) ^ s := fun x _ ↦ by
    dsimp [f]
    rw [← Real.rpow_mul (mul_nonneg (hW_pos x).le (Real.rpow_nonneg (hφ_mem x).1 s)),
      one_div_mul_cancel hσ0.ne', Real.rpow_one]
  have hgq : ∀ x ∈ T, g x ^ q = B x := fun x _ ↦ by
    dsimp [g]; rw [← Real.rpow_mul (hB_nn x), one_div_mul_cancel hpq.symm.pos.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl hfp, Finset.sum_congr rfl hgq] at hlp
  have hB_pow_le : (∑ x ∈ T, B x) ^ (1 / q) ≤ C₁ ^ ((σ - 1) / σ) * R ^ γ := by
    have hmeas : ENNReal.ofReal (∑ x ∈ T, B x) ≤ ENNReal.ofReal (C₁ * R ^ (γ * σ / (σ - 1))) := by
      rw [← vertexSetMeasure_coe_finset hB_nn T]
      exact (vertexSetMeasure_mono hT_sub).trans hCap_R
    have hexp_pos : 0 < γ * σ / (σ - 1) := div_pos (mul_pos hγ hσ0) hσ1
    have hrhs_nn : 0 ≤ C₁ * R ^ (γ * σ / (σ - 1)) :=
      (mul_pos hC₁_pos (lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hR_one hexp_pos.le))).le
    have hB_le := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hmeas
    have hq_inv : 1 / q = (σ - 1) / σ := by
      rw [(Real.holderConjugate_iff_eq_conjExponent hσ).mp hpq]; field_simp [hσ0.ne', hσ1.ne']
    rw [hq_inv]
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ hB_nn x) hB_le
      (div_pos hσ1 hσ0).le).trans_eq ?_
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le,
      show γ * σ / (σ - 1) * ((σ - 1) / σ) = γ by field_simp [hσ0.ne', hσ1.ne']]
  exact (hle_fg.trans hlp).trans (mul_le_mul_of_nonneg_left hB_pow_le
    (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hW_pos x).le (Real.rpow_nonneg (hφ_mem x).1 s)) _))

/-- **Main capacitary nonexistence theorem with potential**: let $(V, \omega, \mu)$ be a
connected, locally finite weighted graph with $\mu > 0$, let $v > 0$ and $\sigma > 1$, and assume:
- there exists $H : V \to (0, \infty)$ solving $\Delta H + w H = 0$ on $V$;
- there exist $\gamma > 0$, $R_0 > 0$, $C > 0$, finitely supported cutoffs
  $\varphi_R : V \to [0, 1]$ ($R \ge R_0$) converging pointwise to $1$ as $R \to \infty$, and sets
  $E_R \subseteq V$ with $(-\Delta_H \varphi_R)^+(x) \le (C / R^\gamma) \mathbf{1}_{E_R}(x)$;
- for every finite subset $K \subseteq V$, $E_R \cap K = \emptyset$ for all sufficiently large
  $R$;
- the capacitary measure of $E_R$ with weight $\mu H v^{-1 / (\sigma - 1)}$ grows at most like
  $O(R^{\gamma \sigma / (\sigma - 1)})$ as $R \to \infty$.

Then every nonnegative solution $u \ge 0$ of $\Delta u + w u + v u^\sigma \le 0$ is identically
zero on $V$. -/
theorem eq_zero_of_semilinear_ineq_of_capacitary {ω : V → V → ℝ} {μ : V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    (hconn : (supportGraph ω hω).Connected) (hμ : ∀ x, 0 < μ x)
    {w v : V → ℝ} {σ : ℝ} (hv : ∀ x, 0 < v x) (hσ : 1 < σ)
    {H : V → ℝ} (hH : ∀ x, 0 < H x) (hA1 : ∀ x, muLaplacian ω μ H x + w x * H x = 0)
    {γ R₀ C : ℝ} {φ : ℝ → V → ℝ} {E : ℝ → Set V} (hγ : 0 < γ) (hR₀ : 0 < R₀) (hC : 0 < C)
    (hφ_supp : ∀ R ≥ R₀, (Function.support (φ R)).Finite)
    (hφ_mem : ∀ R ≥ R₀, ∀ x, φ R x ∈ Set.Icc (0 : ℝ) 1)
    (hφ_lim : ∀ x, Filter.Tendsto (fun R ↦ φ R x) Filter.atTop (nhds 1))
    (hA2 : ∀ R ≥ R₀, ∀ x, posPart (-muHLaplacian ω μ H (φ R) x) ≤
      (C / R ^ γ) * (E R).indicator 1 x)
    (hA3 : ∀ K : Set V, K.Finite → ∃ R_K > 0, ∀ R ≥ R_K, E R ∩ K = ∅)
    (hCap : ∃ C₁ > 0, ∀ᶠ R in Filter.atTop,
      vertexSetMeasure (fun x ↦ μ x * H x * (v x) ^ (-(1 : ℝ) / (σ - 1))) (E R) ≤
        ENNReal.ofReal (C₁ * R ^ (γ * σ / (σ - 1))))
    {u : V → ℝ} (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_sol : ∀ x, muLaplacian ω μ u x + w x * u x + v x * (u x) ^ σ ≤ 0) :
    ∀ x, u x = 0 := by
  classical
  let z : V → ℝ := fun x ↦ u x / H x
  let vH : V → ℝ := fun x ↦ v x * (H x) ^ (σ - 1)
  have hz_nn : ∀ x, 0 ≤ z x := fun x ↦ div_nonneg (hu_nonneg x) (hH x).le
  have hvH_pos : ∀ x, 0 < vH x := fun x ↦ mul_pos (hv x) (Real.rpow_pos_of_pos (hH x) _)
  have hz_ineq : ∀ x, muHLaplacian ω μ H z x + vH x * (z x) ^ σ ≤ 0 :=
    muHLaplacian_div_add_le_zero hω hfin hμ hH hA1 hu_nonneg hu_sol
  have hΔz_le : ∀ x, muHLaplacian ω μ H z x ≤ 0 := fun x ↦
    by linarith [hz_ineq x, mul_nonneg (hvH_pos x).le (Real.rpow_nonneg (hz_nn x) σ)]
  rcases eq_zero_or_forall_pos_of_muHLaplacian_nonpos hω hfin hconn hμ hH hz_nn hΔz_le
    with hz_zero | hz_pos
  · exact fun x ↦ (div_eq_zero_iff.mp (hz_zero x)).resolve_right (hH x).ne'
  · exfalso
    have hσ0 : 0 < σ := zero_lt_one.trans hσ
    have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
    let s : ℝ := σ / (σ - 1) + 1
    have hs1 : 1 < s := by dsimp [s]; linarith [div_pos hσ0 hσ1]
    have hs0 : 0 < s := zero_lt_one.trans hs1
    let W : V → ℝ := fun x ↦ gstMeasure μ H x * vH x * (z x) ^ σ
    have hW_pos : ∀ x, 0 < W x := fun x ↦
      mul_pos (mul_pos (gstMeasure_pos hμ hH x) (hvH_pos x)) (Real.rpow_pos_of_pos (hz_pos x) σ)
    let I : ℝ → ℝ := fun R ↦ ∑' x, W x * (φ R x) ^ s
    have hsum_R : ∀ R ≥ R₀, Summable (fun x ↦ W x * (φ R x) ^ s) := fun R hR ↦
      summable_of_ne_finset_zero (s := (hφ_supp R hR).toFinset) fun x hx ↦ by
        have h0 : φ R x = 0 := by by_contra hne; exact hx ((hφ_supp R hR).mem_toFinset.mpr hne)
        rw [h0, Real.zero_rpow hs0.ne', mul_zero]
    have hI_sum : ∀ R (hR : R ≥ R₀),
        I R = ∑ x ∈ (hφ_supp R hR).toFinset, W x * (φ R x) ^ s := fun R hR ↦
      tsum_eq_sum fun x hx ↦ by
        have h0 : φ R x = 0 := by by_contra hne; exact hx ((hφ_supp R hR).mem_toFinset.mpr hne)
        rw [h0, Real.zero_rpow hs0.ne', mul_zero]
    obtain ⟨C₁, hC₁_pos, hCap_ev⟩ := hCap
    obtain ⟨R_cap, hR_cap⟩ := Filter.eventually_atTop.mp hCap_ev
    let R₁ : ℝ := max (max R₀ R_cap) 1
    let C₂ : ℝ := s * C * C₁ ^ ((σ - 1) / σ)
    have hC₂_pos : 0 < C₂ := mul_pos (mul_pos hs0 hC) (Real.rpow_pos_of_pos hC₁_pos _)
    have hIR5 : ∀ R (hR : R ≥ R₁),
        have hR0 : R ≥ R₀ := le_trans (le_trans (le_max_left R₀ R_cap) (le_max_left _ 1)) hR
        I R ≤ C₂ *
          (∑ x ∈ ((hφ_supp R hR0).toFinset).filter (· ∈ E R), W x * (φ R x) ^ s) ^ (1 / σ) := by
      intro R hR hR0
      have hR_pos : 0 < R := lt_of_lt_of_le hR₀ hR0
      have hRγ_pos : 0 < R ^ γ := Real.rpow_pos_of_pos hR_pos γ
      let T : Finset V := ((hφ_supp R hR0).toFinset).filter (· ∈ E R)
      have hIR3 := tsum_power_cutoff_le_finset_sum hω hfin hμ hH hs1 hz_nn hz_ineq
        (hφ_supp R hR0) (fun x ↦ (hφ_mem R hR0 x).1) (hA2 R hR0)
      have hhold := finset_sum_cutoff_holder_le T
        (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
        hμ hH hv hz_pos (hφ_mem R hR0) hσ hγ hC₁_pos hR_pos (le_trans (le_max_right _ 1) hR)
        (hR_cap R (le_trans (le_trans (le_max_right R₀ R_cap) (le_max_left _ 1)) hR))
      calc I R ≤ (s * C / R ^ γ) * ∑ x ∈ T, gstMeasure μ H x * z x * (φ R x) ^ (s - 1) := hIR3
        _ ≤ (s * C / R ^ γ) *
            ((∑ x ∈ T, W x * (φ R x) ^ s) ^ (1 / σ) * (C₁ ^ ((σ - 1) / σ) * R ^ γ)) :=
            mul_le_mul_of_nonneg_left hhold (div_pos (mul_pos hs0 hC) hRγ_pos).le
        _ = C₂ * (∑ x ∈ T, W x * (φ R x) ^ s) ^ (1 / σ) := by
            dsimp [C₂]; field_simp [hRγ_pos.ne']
    let C₃ : ℝ := C₂ ^ (σ / (σ - 1))
    have hI_bdd : ∀ R ≥ R₁, I R ≤ C₃ := fun R hR ↦ by
      have hR0 : R ≥ R₀ := le_trans (le_trans (le_max_left R₀ R_cap) (le_max_left _ 1)) hR
      have hterm_nn : ∀ x, 0 ≤ W x * (φ R x) ^ s := fun x ↦
        mul_nonneg (hW_pos x).le (Real.rpow_nonneg (hφ_mem R hR0 x).1 s)
      have hI_nn : 0 ≤ I R := by rw [hI_sum R hR0]; exact Finset.sum_nonneg fun x _ ↦ hterm_nn x
      have hsub_sum : ∑ x ∈ ((hφ_supp R hR0).toFinset).filter (· ∈ E R), W x * (φ R x) ^ s ≤
          I R := by
        rw [hI_sum R hR0]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
          hterm_nn x
      exact le_rpow_of_le_mul_rpow_one_div hI_nn hC₂_pos.le hσ
        ((hIR5 R hR).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ hterm_nn x)
            hsub_sum (one_div_pos.mpr hσ0).le) hC₂_pos.le))
    have hφs_lim : ∀ x, Filter.Tendsto (fun R ↦ (φ R x) ^ s) Filter.atTop (nhds 1) := fun x ↦ by
      have hcont := (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at hcont; exact hcont.comp (hφ_lim x)
    have hW_summable : Summable W := by
      refine summable_of_sum_le (fun x ↦ (hW_pos x).le) (c := C₃) fun F ↦ ?_
      refine le_of_tendsto (by simpa [mul_one] using
        tendsto_finset_sum_atTop F fun x _ ↦ (hφs_lim x).const_mul (W x)) ?_
      filter_upwards [Filter.eventually_ge_atTop R₁] with R hR
      have hR0 : R ≥ R₀ := le_trans (le_trans (le_max_left R₀ R_cap) (le_max_left _ 1)) hR
      exact ((hsum_R R hR0).sum_le_tsum F fun x _ ↦
        mul_nonneg (hW_pos x).le (Real.rpow_nonneg (hφ_mem R hR0 x).1 s)).trans (hI_bdd R hR)
    obtain ⟨x₀⟩ := hconn.nonempty
    let ε : ℝ := W x₀ / 2
    have hε_pos : 0 < ε := half_pos (hW_pos x₀)
    let δ : ℝ := (ε / C₂) ^ σ
    obtain ⟨K, hK_tail⟩ := exists_finset_disjoint_sum_lt hW_summable
      (Real.rpow_pos_of_pos (div_pos hε_pos hC₂_pos) σ)
    obtain ⟨R_K, _, hRK_disj⟩ := hA3 (K : Set V) K.finite_toSet
    have hx₀_ev : ∀ᶠ R in Filter.atTop, W x₀ * (φ R x₀) ^ s ≤ ε := by
      filter_upwards [Filter.eventually_ge_atTop (max R₁ R_K)] with R hR
      have hR1 : R ≥ R₁ := le_trans (le_max_left R₁ R_K) hR
      have hRK : R ≥ R_K := le_trans (le_max_right R₁ R_K) hR
      have hR0 : R ≥ R₀ := le_trans (le_trans (le_max_left R₀ R_cap) (le_max_left _ 1)) hR1
      let T : Finset V := ((hφ_supp R hR0).toFinset).filter (· ∈ E R)
      have hdisj : Disjoint T K := Finset.disjoint_left.mpr fun x hxT hxK ↦ by
        have hx_i : x ∈ E R ∩ (K : Set V) :=
          ⟨(Finset.mem_filter.mp hxT).2, Finset.mem_coe.mpr hxK⟩
        rw [hRK_disj R hRK] at hx_i; exact hx_i
      have hT_le : ∑ x ∈ T, W x * (φ R x) ^ s ≤ δ :=
        (Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (hW_pos x).le
          (Real.rpow_le_one (hφ_mem R hR0 x).1 (hφ_mem R hR0 x).2 hs0.le)).trans
          (hK_tail T hdisj).le
      have hsingle : W x₀ * (φ R x₀) ^ s ≤ I R := by
        simpa using (hsum_R R hR0).sum_le_tsum ({x₀} : Finset V) fun x _ ↦
          mul_nonneg (hW_pos x).le (Real.rpow_nonneg (hφ_mem R hR0 x).1 s)
      have hδ_rpow : δ ^ (1 / σ) = ε / C₂ := by
        dsimp [δ]
        rw [← Real.rpow_mul (div_pos hε_pos hC₂_pos).le,
          mul_one_div_cancel hσ0.ne', Real.rpow_one]
      exact hsingle.trans (((hIR5 R hR1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦
          mul_nonneg (hW_pos x).le (Real.rpow_nonneg (hφ_mem R hR0 x).1 s))
          hT_le (one_div_pos.mpr hσ0).le) hC₂_pos.le)).trans_eq
        (by rw [hδ_rpow, mul_div_cancel₀ _ hC₂_pos.ne']))
    have hle_half : W x₀ ≤ ε :=
      le_of_tendsto (by simpa [mul_one] using (hφs_lim x₀).const_mul (W x₀)) hx₀_ev
    dsimp [ε] at hle_half; linarith [hW_pos x₀]

/-- For a family of finite subsets $E_R$ (`Finset V`) and nonnegative weights $\mu, H, v \ge 0$,
the `ENNReal`-valued `vertexSetMeasure` capacitary growth condition is equivalent to the
asymptotic big-$O$ bound
$\sum_{x \in E_R} \mu(x) H(x) v(x)^{-1 / (\sigma - 1)} = O(R^{\gamma \sigma / (\sigma - 1)})$
as $R \to \infty$. -/
theorem eventually_vertexSetMeasure_le_iff_isBigO_finset
    {μ H v : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hH : ∀ x, 0 ≤ H x) (hv : ∀ x, 0 ≤ v x)
    (γ σ : ℝ) (E : ℝ → Finset V) :
    (∃ C₁ > 0, ∀ᶠ R in Filter.atTop,
      vertexSetMeasure (fun x ↦ μ x * H x * (v x) ^ (-(1 : ℝ) / (σ - 1))) (E R : Set V) ≤
        ENNReal.ofReal (C₁ * R ^ (γ * σ / (σ - 1)))) ↔
      (fun R ↦ ∑ x ∈ E R, μ x * H x * (v x) ^ (-(1 : ℝ) / (σ - 1))) =O[Filter.atTop]
        (fun R ↦ R ^ (γ * σ / (σ - 1))) := by
  let ρ : V → ℝ := fun x ↦ μ x * H x * (v x) ^ (-(1 : ℝ) / (σ - 1))
  have hρ : ∀ x, 0 ≤ ρ x := fun x ↦
    mul_nonneg (mul_nonneg (hμ x) (hH x)) (Real.rpow_nonneg (hv x) _)
  let p : ℝ := γ * σ / (σ - 1)
  constructor
  · rintro ⟨C₁, hC₁_pos, hev⟩
    refine Asymptotics.IsBigO.of_bound C₁ ?_
    filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with R hR hR1
    have hrpow_pos : 0 < R ^ p := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR1) p
    rw [vertexSetMeasure_coe_finset hρ (E R)] at hR
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ ↦ hρ x), Real.norm_of_nonneg hrpow_pos.le]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hC₁_pos hrpow_pos).le).mp hR
  · intro hO
    obtain ⟨C₁, hC₁_pos, hev⟩ := Asymptotics.isBigO_iff'.mp hO
    refine ⟨C₁, hC₁_pos, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with R hR hR1
    have hrpow_pos : 0 < R ^ p := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR1) p
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ ↦ hρ x),
      Real.norm_of_nonneg hrpow_pos.le] at hR
    rw [vertexSetMeasure_coe_finset hρ (E R)]
    exact ENNReal.ofReal_le_ofReal hR

/-- **`Finset`-indexed specialization of the capacitary nonexistence theorem**: when the
capacitary sets $E_R$ are given directly as finite sets (`Finset V`) and the weighted sum
$\sum_{x \in E_R} \mu(x) H(x) v(x)^{-1 / (\sigma - 1)}$ is $O(R^{\gamma \sigma / (\sigma - 1)})$
as $R \to \infty$, every nonnegative solution $u \ge 0$ of $\Delta u + w u + v u^\sigma \le 0$ is
identically zero on $V$. -/
theorem eq_zero_of_semilinear_ineq_of_capacitary_finset {ω : V → V → ℝ} {μ : V → ℝ}
    (hω : IsGraphWeight ω) (hfin : IsLocallyFiniteWeight ω)
    (hconn : (supportGraph ω hω).Connected) (hμ : ∀ x, 0 < μ x)
    {w v : V → ℝ} {σ : ℝ} (hv : ∀ x, 0 < v x) (hσ : 1 < σ)
    {H : V → ℝ} (hH : ∀ x, 0 < H x) (hA1 : ∀ x, muLaplacian ω μ H x + w x * H x = 0)
    {γ R₀ C : ℝ} {φ : ℝ → V → ℝ} {E : ℝ → Finset V} (hγ : 0 < γ) (hR₀ : 0 < R₀) (hC : 0 < C)
    (hφ_supp : ∀ R ≥ R₀, (Function.support (φ R)).Finite)
    (hφ_mem : ∀ R ≥ R₀, ∀ x, φ R x ∈ Set.Icc (0 : ℝ) 1)
    (hφ_lim : ∀ x, Filter.Tendsto (fun R ↦ φ R x) Filter.atTop (nhds 1))
    (hA2 : ∀ R ≥ R₀, ∀ x, posPart (-muHLaplacian ω μ H (φ R) x) ≤
      (C / R ^ γ) * (E R : Set V).indicator 1 x)
    (hA3 : ∀ K : Finset V, ∃ R_K > 0, ∀ R ≥ R_K, Disjoint (E R) K)
    (hCap : (fun R ↦ ∑ x ∈ E R, μ x * H x * (v x) ^ (-(1 : ℝ) / (σ - 1))) =O[Filter.atTop]
      (fun R ↦ R ^ (γ * σ / (σ - 1))))
    {u : V → ℝ} (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_sol : ∀ x, muLaplacian ω μ u x + w x * u x + v x * (u x) ^ σ ≤ 0) :
    ∀ x, u x = 0 := by
  refine eq_zero_of_semilinear_ineq_of_capacitary hω hfin hconn hμ hv hσ hH hA1 hγ hR₀ hC
    hφ_supp hφ_mem hφ_lim hA2 (fun K hK ↦ ?_)
    ((eventually_vertexSetMeasure_le_iff_isBigO_finset
      (fun x ↦ (hμ x).le) (fun x ↦ (hH x).le) (fun x ↦ (hv x).le) γ σ E).mpr hCap)
    hu_nonneg hu_sol
  obtain ⟨R_K, hRK_pos, hdisj⟩ := hA3 hK.toFinset
  refine ⟨R_K, hRK_pos, fun R hR ↦ ?_⟩
  simpa [Set.Finite.coe_toFinset, Set.disjoint_iff_inter_eq_empty] using
    Finset.disjoint_coe.mpr (hdisj R hR)

end CapacitaryNonexistence

/-! ### Gu–Huang–Sun Uniform Lower Transition-Probability Condition -/

section GuHuangSunCondition

variable {V : Type*}

/-- The Gu–Huang–Sun uniform lower transition-probability condition: there exists $p_0 > 1$ such
that $\omega_{xy} / \mu(x) \ge 1 / p_0$ for all adjacent vertices $x \sim y$ in the support graph
of $\omega$. -/
def HasGuHuangSunCondition (ω : V → V → ℝ) (hω : IsGraphWeight ω) (μ : V → ℝ) : Prop :=
  ∃ p₀ > 1, ∀ x y, (supportGraph ω hω).Adj x y → 1 / p₀ ≤ ω x y / μ x

lemma hasGuHuangSunCondition_def (ω : V → V → ℝ) (hω : IsGraphWeight ω) (μ : V → ℝ) :
    HasGuHuangSunCondition ω hω μ =
      (∃ p₀ > 1, ∀ x y, (supportGraph ω hω).Adj x y → 1 / p₀ ≤ ω x y / μ x) := rfl

@[simp, grind =] lemma hasGuHuangSunCondition_iff (ω : V → V → ℝ) (hω : IsGraphWeight ω)
    (μ : V → ℝ) :
    HasGuHuangSunCondition ω hω μ ↔
      ∃ p₀ > 1, ∀ x y, (supportGraph ω hω).Adj x y → 1 / p₀ ≤ ω x y / μ x := Iff.rfl

end GuHuangSunCondition

end Papers.arxiv_2606_19650
