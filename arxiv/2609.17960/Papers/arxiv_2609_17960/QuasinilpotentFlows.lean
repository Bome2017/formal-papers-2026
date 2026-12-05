module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett, Brendan K Beare, "The natural
   components of an autoregressive time series on Banach space", arXiv:2609.17960,
   https://arxiv.org/abs/2609.17960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17960.SingularFlowRepresentation

/-!
# Quasinilpotent Flows and Full-Spectrum Natural-Component Synthesis

Quasinilpotent forward and backward flows with algebraic-core upstream extensions at
$\zeta = \infty$ and $\zeta = 0$, together with the full spectral-component flow synthesis for an
$\mathrm{AR}(1)$ time series on a complex Banach space (Section 4, Theorem 1 `(iv)–(v)`, and Section
1.2 of Howlett and Beare, `arXiv:2609.17960`).

## Main declarations

* Quasinilpotent forward flow at $\zeta = \infty$ (`mr:thm1` `(iv)`):
  `Papers.arxiv_2609_17960.particularFlowInfty`,
  `Papers.arxiv_2609_17960.twoSidedFlowInfty`,
  `Papers.arxiv_2609_17960.isSubexponentialSeries_particularFlowInfty`, and
  `Papers.arxiv_2609_17960.flowRepresentation_infty`.
* Quasinilpotent backward flow at $\zeta = 0$ (`mr:thm1` `(v)`):
  `Papers.arxiv_2609_17960.particularFlowZero`,
  `Papers.arxiv_2609_17960.twoSidedFlowZero`,
  `Papers.arxiv_2609_17960.isSubexponentialSeries_particularFlowZero`, and
  `Papers.arxiv_2609_17960.flowRepresentation_zero`.
* Full-spectrum natural-component flow synthesis (`mr:thm1` + `mb:prpsn1`):
  `Papers.arxiv_2609_17960.natural_component_flow_decomposition`.

## Source correspondence

* Section 4, Theorem 1 (`mr:thm1` `(iv)–(v)`): `flowRepresentation_infty` and
  `flowRepresentation_zero`.
* Sections 1.2, 2, and 4 (`ss:cont`, `mb:prpsn1`, `mr:thm1`):
  `natural_component_flow_decomposition`.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_2609_17960

/-! ### 1. Private operator, recursion, and growth helpers -/

section Helpers

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma IsSubexponentialSeries.congr_eq {E : Type*} [NormedAddCommGroup E]
    {x y : ℤ → E} (hx : IsSubexponentialSeries x) (h : ∀ t : ℤ, y t = x t) :
    IsSubexponentialSeries y := fun r hr =>
  (hx r hr).congr fun t => by rw [h t]

private lemma projX_comp_laurentCoeff_neg {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (k : ℕ) :
    (projX A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ))) =
      laurentCoeff A₀ A₁ ζ (-((k + 1 : ℕ) : ℤ)) := by
  have h := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-((k + 1 : ℕ) : ℤ))
  rwa [ite_eq_left (by omega)] at h

private lemma projXInfty_comp_inftyLaurentCoeff {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) (l : ℕ) :
    (projXInfty A₀ A₁).comp (inftyLaurentCoeff A₀ A₁ l) = inftyLaurentCoeff A₀ A₁ l := by
  have h := laurentCoeff_neg_one_mul_A₁_mul_laurentCoeff hr hsub (-(l : ℤ) - 1)
  rw [ite_eq_left (by omega)] at h
  exact h

private lemma mem_range_projX_iff {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {x : X} :
    x ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap ↔ projX A₀ A₁ ζ x = x := by
  refine ⟨?_, fun hx => ⟨x, hx⟩⟩
  rintro ⟨u, rfl⟩
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projX_mul_self hr hsub) u

private lemma mem_range_projXInfty_iff {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) {x : X} :
    x ∈ LinearMap.range (projXInfty A₀ A₁).toLinearMap ↔ projXInfty A₀ A₁ x = x := by
  refine ⟨?_, fun hx => ⟨x, hx⟩⟩
  rintro ⟨u, rfl⟩
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projXInfty_mul_self hr hsub) u

omit [CompleteSpace X] in
private lemma alt_fwd_recursion_iterate {G : X →L[ℂ] X} {y b : ℤ → X}
    (hrec : ∀ s : ℤ, y s = b s - G (y (s - 1))) (t : ℤ) (n : ℕ) :
    y t = ∑ l ∈ Finset.range n, ((-1 : ℂ) ^ l) • ((G ^ l) (b (t - l))) +
      ((-1 : ℂ) ^ n) • ((G ^ n) (y (t - n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hrec (t - n), map_sub, smul_sub, sub_eq_add_neg, ← add_assoc, Finset.sum_range_succ]
    congr 1
    rw [show t - (n : ℤ) - 1 = t - ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      pow_succ (-1 : ℂ), mul_neg_one, neg_smul, pow_succ, mul_apply_eq_comp]

omit [CompleteSpace X] in
private lemma alt_bwd_recursion_iterate {G : X →L[ℂ] X} {y b : ℤ → X}
    (hrec : ∀ s : ℤ, y s = b (s + 1) - G (y (s + 1))) (t : ℤ) (n : ℕ) :
    y t = ∑ k ∈ Finset.range n, ((-1 : ℂ) ^ k) • ((G ^ k) (b (t + (k + 1)))) +
      ((-1 : ℂ) ^ n) • ((G ^ n) (y (t + n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hrec (t + n), map_sub, smul_sub, sub_eq_add_neg, ← add_assoc, Finset.sum_range_succ]
    have hidx : t + (n : ℤ) + 1 = t + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, pow_succ (-1 : ℂ), mul_neg_one, neg_smul, pow_succ, mul_apply_eq_comp]
    rfl

omit [CompleteSpace X] in
private lemma exists_norm_quasinilpotent_pow_le {G : X →L[ℂ] X} (hG : IsQuasinilpotent G)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖G ^ n‖ ≤ C * ρ ^ n :=
  norm_pow_le_mul_pow_of_gelfandRadius_lt G (r := ρ)
    (by rw [isQuasinilpotent_iff.mp hG]; exact hρ)

private lemma isSubexponentialSeries_of_bdd_norm_mul_pow {E : Type*} [NormedAddCommGroup E]
    {x : ℤ → E}
    (hbdd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ, ∀ t : ℤ, ‖x t‖ * r ^ t.natAbs ≤ B) :
    IsSubexponentialSeries x := by
  intro r hr
  let r₀ : ℝ := (r + 1) / 2
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [r₀]; linarith [hr.1], by dsimp [r₀]; linarith [hr.2]⟩
  have hr₀_pos : 0 < r₀ := hr₀_mem.1
  obtain ⟨B, hB⟩ := hbdd r₀ hr₀_mem
  let q : ℝ := r / r₀
  have hq0 : 0 ≤ q := div_nonneg hr.1.le hr₀_pos.le
  have hq1 : q < 1 := (div_lt_one hr₀_pos).mpr (by dsimp [r₀]; linarith [hr.2])
  have hdom : Summable (fun t : ℤ => max B 0 * q ^ t.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simpa only [Int.natAbs_natCast] using
        (summable_geometric_of_lt_one hq0 hq1).mul_left (max B 0)
    · rw [← summable_nat_add_iff 1]
      refine (((summable_geometric_of_lt_one hq0 hq1).mul_left (max B 0)).mul_right q).congr
        fun n => ?_
      have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
      rw [habs, pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) hdom
  have hr_eq : r ^ t.natAbs = r₀ ^ t.natAbs * q ^ t.natAbs := by
    rw [← mul_pow]; congr 1; dsimp [q]; field_simp [hr₀_pos.ne']
  rw [hr_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hB t).trans (le_max_left B 0)) (pow_nonneg hq0 _)

private lemma isSubexponentialSeries_tsum_pow_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℤ → ℕ → E} {g : ℤ → F} {C₀ β : ℝ} (hC₀ : 0 ≤ C₀) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hg : IsSubexponentialSeries g)
    (hle : ∀ (t : ℤ) (l : ℕ), ‖f t l‖ ≤ C₀ * β ^ l * ‖g (t - l)‖) :
    IsSubexponentialSeries (fun t : ℤ => ∑' l : ℕ, f t l) := by
  refine isSubexponentialSeries_of_bdd_norm_mul_pow fun ρ hρ => ?_
  let r : ℝ := max ρ ((β + 1) / 2)
  have hr_gt_β : β < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hρ.1.trans_le (le_max_left _ _), max_lt hρ.2 (by linarith)⟩
  let q : ℝ := β / r
  have hq0 : 0 ≤ q := div_nonneg hβ0 hr_mem.1.le
  have hq1 : q < 1 := (div_lt_one hr_mem.1).mpr hr_gt_β
  let M : ℝ := ∑' s : ℤ, ‖g s‖ * r ^ s.natAbs
  refine ⟨C₀ * M * ∑' l : ℕ, q ^ l, fun t => ?_⟩
  have hdom : Summable (fun l : ℕ => C₀ * M * q ^ l) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (C₀ * M)
  have hterm : ∀ l : ℕ, ‖f t l‖ * r ^ t.natAbs ≤ C₀ * M * q ^ l := fun l => by
    have habs : (t - (l : ℤ)).natAbs ≤ t.natAbs + l := by
      have h := Int.natAbs_sub_le t (l : ℤ); omega
    have hpow : r ^ t.natAbs * r ^ l ≤ r ^ (t - (l : ℤ)).natAbs := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hr_mem.1.le hr_mem.2.le habs
    have hg_le : ‖g (t - l)‖ * r ^ (t - (l : ℤ)).natAbs ≤ M :=
      (hg r hr_mem).le_tsum (t - (l : ℤ)) (fun _ _ => by positivity)
    have hβ_eq : β ^ l = q ^ l * r ^ l := by
      rw [← mul_pow]; congr 1; dsimp [q]; field_simp [hr_mem.1.ne']
    calc ‖f t l‖ * r ^ t.natAbs
        ≤ (C₀ * β ^ l * ‖g (t - l)‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (hle t l) (pow_nonneg hr_mem.1.le _)
      _ = C₀ * q ^ l * (‖g (t - l)‖ * (r ^ t.natAbs * r ^ l)) := by rw [hβ_eq]; ring
      _ ≤ C₀ * q ^ l * (‖g (t - l)‖ * r ^ (t - (l : ℤ)).natAbs) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (by positivity)
      _ ≤ C₀ * M * q ^ l := by nlinarith [mul_nonneg hC₀ (pow_nonneg hq0 l)]
  have hnorm_sum : Summable (fun l : ℕ => ‖f t l‖) :=
    ((Summable.of_nonneg_of_le (fun _ => by positivity) hterm hdom).mul_right
      (r ^ t.natAbs)⁻¹).congr fun l => mul_inv_cancel_right₀ (pow_ne_zero _ hr_mem.1.ne') _
  have hbd_r : ‖∑' l : ℕ, f t l‖ * r ^ t.natAbs ≤ C₀ * M * ∑' l : ℕ, q ^ l := by
    calc ‖∑' l : ℕ, f t l‖ * r ^ t.natAbs
        ≤ (∑' l : ℕ, ‖f t l‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnorm_sum) (pow_nonneg hr_mem.1.le _)
      _ = ∑' l : ℕ, ‖f t l‖ * r ^ t.natAbs :=
          (tsum_mul_right (f := fun l : ℕ => (‖f t l‖ : ℝ)) (a := r ^ t.natAbs)).symm
      _ ≤ ∑' l : ℕ, C₀ * M * q ^ l := (hnorm_sum.mul_right _).tsum_le_tsum hterm hdom
      _ = C₀ * M * ∑' l : ℕ, q ^ l := tsum_mul_left
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1.le (le_max_left _ _) _)
    (norm_nonneg _)).trans hbd_r

private lemma isSubexponentialSeries_tsum_pow_add {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℤ → ℕ → E} {g : ℤ → F} {C₀ α : ℝ} (hC₀ : 0 ≤ C₀) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hg : IsSubexponentialSeries g)
    (hle : ∀ (t : ℤ) (m : ℕ), ‖f t m‖ ≤ C₀ * α ^ m * ‖g (t + (m + 1))‖) :
    IsSubexponentialSeries (fun t : ℤ => ∑' m : ℕ, f t m) := by
  refine isSubexponentialSeries_of_bdd_norm_mul_pow fun ρ hρ => ?_
  let r : ℝ := max ρ ((α + 1) / 2)
  have hr_gt_α : α < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hρ.1.trans_le (le_max_left _ _), max_lt hρ.2 (by linarith)⟩
  let q : ℝ := α / r
  have hq0 : 0 ≤ q := div_nonneg hα0 hr_mem.1.le
  have hq1 : q < 1 := (div_lt_one hr_mem.1).mpr hr_gt_α
  let M : ℝ := ∑' s : ℤ, ‖g s‖ * r ^ s.natAbs
  refine ⟨C₀ * M * r⁻¹ * ∑' m : ℕ, q ^ m, fun t => ?_⟩
  have hdom : Summable (fun m : ℕ => C₀ * M * r⁻¹ * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (C₀ * M * r⁻¹)
  have hterm : ∀ m : ℕ, ‖f t m‖ * r ^ t.natAbs ≤ C₀ * M * r⁻¹ * q ^ m := fun m => by
    have habs : (t + ((m : ℤ) + 1)).natAbs ≤ t.natAbs + (m + 1) := by omega
    have hpow : r ^ t.natAbs * (r ^ m * r) ≤ r ^ (t + ((m : ℤ) + 1)).natAbs := by
      rw [← pow_succ, ← pow_add]; exact pow_le_pow_of_le_one hr_mem.1.le hr_mem.2.le habs
    have hg_le : ‖g (t + (m + 1))‖ * r ^ (t + ((m : ℤ) + 1)).natAbs ≤ M :=
      (hg r hr_mem).le_tsum (t + ((m : ℤ) + 1)) (fun _ _ => by positivity)
    have hα_eq : α ^ m = r⁻¹ * q ^ m * (r ^ m * r) := by
      have h1 : α ^ m = q ^ m * r ^ m := by
        rw [← mul_pow]; congr 1; dsimp [q]; field_simp [hr_mem.1.ne']
      rw [h1]; field_simp [hr_mem.1.ne']
    calc ‖f t m‖ * r ^ t.natAbs
        ≤ (C₀ * α ^ m * ‖g (t + (m + 1))‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (hle t m) (pow_nonneg hr_mem.1.le _)
      _ = C₀ * r⁻¹ * q ^ m * (‖g (t + (m + 1))‖ * (r ^ t.natAbs * (r ^ m * r))) := by
          rw [hα_eq]; ring
      _ ≤ C₀ * r⁻¹ * q ^ m * (‖g (t + (m + 1))‖ * r ^ (t + ((m : ℤ) + 1)).natAbs) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (by positivity)
      _ ≤ C₀ * M * r⁻¹ * q ^ m := by
          have hnonneg : 0 ≤ C₀ * r⁻¹ * q ^ m := by positivity
          calc C₀ * r⁻¹ * q ^ m * (‖g (t + (m + 1))‖ * r ^ (t + ((m : ℤ) + 1)).natAbs)
              ≤ C₀ * r⁻¹ * q ^ m * M := mul_le_mul_of_nonneg_left hg_le hnonneg
            _ = C₀ * M * r⁻¹ * q ^ m := by ring
  have hnorm_sum : Summable (fun m : ℕ => ‖f t m‖) :=
    ((Summable.of_nonneg_of_le (fun _ => by positivity) hterm hdom).mul_right
      (r ^ t.natAbs)⁻¹).congr fun m => mul_inv_cancel_right₀ (pow_ne_zero _ hr_mem.1.ne') _
  have hbd_r : ‖∑' m : ℕ, f t m‖ * r ^ t.natAbs ≤ C₀ * M * r⁻¹ * ∑' m : ℕ, q ^ m := by
    calc ‖∑' m : ℕ, f t m‖ * r ^ t.natAbs
        ≤ (∑' m : ℕ, ‖f t m‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnorm_sum) (pow_nonneg hr_mem.1.le _)
      _ = ∑' m : ℕ, ‖f t m‖ * r ^ t.natAbs :=
          (tsum_mul_right (f := fun m : ℕ => (‖f t m‖ : ℝ)) (a := r ^ t.natAbs)).symm
      _ ≤ ∑' m : ℕ, C₀ * M * r⁻¹ * q ^ m := (hnorm_sum.mul_right _).tsum_le_tsum hterm hdom
      _ = C₀ * M * r⁻¹ * ∑' m : ℕ, q ^ m := tsum_mul_left
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1.le (le_max_left _ _) _)
    (norm_nonneg _)).trans hbd_r

end Helpers

/-! ### 2. Theorem 1 (`mr:thm1`), Part `(iv)`: Quasinilpotent forward flow at `ζ = ∞` -/

section FlowInfty

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Particular cumulation series (`mr:e4`) at $\zeta = \infty$:
$\mathbf{x}_{p, \infty, t} = \sum_{\ell = 0}^\infty R_{\infty, \ell}
\boldsymbol{\varepsilon}_{\infty, t - \ell}$. -/
noncomputable def particularFlowInfty (A₀ A₁ : X →L[ℂ] Y) (ε : ℤ → Y) (t : ℤ) : X :=
  ∑' l : ℕ, inftyLaurentCoeff A₀ A₁ l (projYInfty A₀ A₁ (ε (t - l)))

/-- Two-sided flow at $\zeta = \infty$ built from `particularFlowInfty`, the forward
propagator $G_\infty$ for $t \ge t_0$, and a compatible backward $G_\infty$-orbit $u$ for
$t < t_0$. -/
noncomputable def twoSidedFlowInfty (A₀ A₁ : X →L[ℂ] Y) (ε : ℤ → Y) (t₀ : ℤ)
    (c : X) (u : ℕ → X) (t : ℤ) : X :=
  if t₀ ≤ t then
    particularFlowInfty A₀ A₁ ε t +
      ((-1 : ℂ) ^ (t - t₀)) • ((propagatorInfty A₀ A₁ ^ (t - t₀).toNat) c)
  else
    particularFlowInfty A₀ A₁ ε t + ((-1 : ℂ) ^ (t - t₀)) • u (t₀ - t).toNat

private lemma summable_particularFlowInfty {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    Summable (fun l : ℕ => inftyLaurentCoeff A₀ A₁ l (projYInfty A₀ A₁ (ε (t - l)))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_quasinilpotent_pow_le
    (isQuasinilpotent_propagatorInfty hr hsub) (by norm_num : (0 : ℝ) < 1 / 2)
  have hε_sub : Summable (fun l : ℕ => ‖projYInfty A₀ A₁ (ε (t - l))‖ * (1 / 2 : ℝ) ^ l) :=
    (hε.map_clm (projYInfty A₀ A₁)).summable_norm_mul_pow_sub t ⟨by norm_num, by norm_num⟩
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_)
    (hε_sub.mul_left (C * ‖inftyLaurentCoeff A₀ A₁ 0‖))).of_norm
  have hcoeff := DFunLike.congr_fun (laurentCoeff_infty_eq_pow hr hsub l)
    (projYInfty A₀ A₁ (ε (t - l)))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hcoeff
  rw [hcoeff, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖(propagatorInfty A₀ A₁ ^ l) (inftyLaurentCoeff A₀ A₁ 0 (projYInfty A₀ A₁ (ε (t - l))))‖
      ≤ (C * (1 / 2 : ℝ) ^ l) *
          (‖inftyLaurentCoeff A₀ A₁ 0‖ * ‖projYInfty A₀ A₁ (ε (t - l))‖) :=
        ((propagatorInfty A₀ A₁ ^ l).le_opNorm_of_le
          ((inftyLaurentCoeff A₀ A₁ 0).le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right (hC l) (by positivity))
    _ = (C * ‖inftyLaurentCoeff A₀ A₁ 0‖) *
          (‖projYInfty A₀ A₁ (ε (t - l))‖ * (1 / 2 : ℝ) ^ l) := by ring

/-- Subexponentiality of the particular cumulation series `particularFlowInfty` at $\zeta = \infty$.
-/
theorem isSubexponentialSeries_particularFlowInfty {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) :
    IsSubexponentialSeries (particularFlowInfty A₀ A₁ ε) := by
  obtain ⟨C, _, hC⟩ := exists_norm_quasinilpotent_pow_le
    (isQuasinilpotent_propagatorInfty hr hsub) (by norm_num : (0 : ℝ) < 1 / 2)
  refine isSubexponentialSeries_tsum_pow_sub
    (f := fun (t : ℤ) (l : ℕ) => inftyLaurentCoeff A₀ A₁ l (projYInfty A₀ A₁ (ε (t - l))))
    (C₀ := C * ‖inftyLaurentCoeff A₀ A₁ 0‖) (β := 1 / 2)
    (by positivity) (by norm_num) (by norm_num)
    (hε.map_clm (projYInfty A₀ A₁))
    fun t l => ?_
  have hcoeff := DFunLike.congr_fun (laurentCoeff_infty_eq_pow hr hsub l)
    (projYInfty A₀ A₁ (ε (t - l)))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hcoeff
  rw [hcoeff, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖(propagatorInfty A₀ A₁ ^ l) (inftyLaurentCoeff A₀ A₁ 0 (projYInfty A₀ A₁ (ε (t - l))))‖
      ≤ (C * (1 / 2 : ℝ) ^ l) *
          (‖inftyLaurentCoeff A₀ A₁ 0‖ * ‖projYInfty A₀ A₁ (ε (t - l))‖) :=
        ((propagatorInfty A₀ A₁ ^ l).le_opNorm_of_le
          ((inftyLaurentCoeff A₀ A₁ 0).le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right (hC l) (by positivity))
    _ = (C * ‖inftyLaurentCoeff A₀ A₁ 0‖) * (1 / 2 : ℝ) ^ l *
          ‖projYInfty A₀ A₁ (ε (t - l))‖ := by ring

private lemma particularFlowInfty_mem_range {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    particularFlowInfty A₀ A₁ ε t ∈ LinearMap.range (projXInfty A₀ A₁).toLinearMap := by
  rw [mem_range_projXInfty_iff hr hsub, particularFlowInfty]
  have hsum := summable_particularFlowInfty hr hsub hε t
  rw [(projXInfty A₀ A₁).map_tsum hsum]
  refine tsum_congr fun l => ?_
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun
    (projXInfty_comp_inftyLaurentCoeff hr hsub l) (projYInfty A₀ A₁ (ε (t - l)))

private lemma isAR1Solution_particularFlowInfty [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) :
    IsAR1Solution A₀ A₁ (particularFlowInfty A₀ A₁ ε) (fun s => projYInfty A₀ A₁ (ε s)) := by
  rw [isAR1Solution_iff_projected_recursion_infty hr hsub
    (particularFlowInfty_mem_range hr hsub hε)]
  intro t
  have hsum_tm1 := summable_particularFlowInfty hr hsub hε (t - 1)
  have hsum_t := summable_particularFlowInfty hr hsub hε t
  have hsum_shift : Summable (fun l : ℕ =>
      inftyLaurentCoeff A₀ A₁ ((l + 1 : ℕ) : ℤ) (projYInfty A₀ A₁ (ε (t - ((l + 1 : ℕ) : ℤ))))) :=
    (summable_nat_add_iff 1).mpr hsum_t
  have hsum_G : Summable (fun l : ℕ =>
      propagatorInfty A₀ A₁ (inftyLaurentCoeff A₀ A₁ l (projYInfty A₀ A₁ (ε (t - 1 - l))))) :=
    hsum_tm1.map (propagatorInfty A₀ A₁) (propagatorInfty A₀ A₁).continuous
  rw [particularFlowInfty, particularFlowInfty, hsum_t.tsum_eq_zero_add,
    (propagatorInfty A₀ A₁).map_tsum hsum_tm1]
  simp only [Nat.cast_zero, sub_zero]
  rw [sub_eq_add_neg]
  congr 1
  rw [eq_neg_iff_add_eq_zero, ← hsum_shift.tsum_add hsum_G]
  convert tsum_zero with l
  have hsub_idx : t - 1 - (l : ℤ) = t - ((l + 1 : ℕ) : ℤ) := by push_cast; ring
  have hpow0 := DFunLike.congr_fun (laurentCoeff_infty_eq_pow hr hsub l)
    (projYInfty A₀ A₁ (ε (t - ((l + 1 : ℕ) : ℤ))))
  have hpow1 := DFunLike.congr_fun (laurentCoeff_infty_eq_pow hr hsub (l + 1))
    (projYInfty A₀ A₁ (ε (t - ((l + 1 : ℕ) : ℤ))))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hpow0 hpow1
  simp only [hsub_idx, hpow0, hpow1, pow_succ', mul_apply_eq_comp, neg_one_mul, neg_smul,
    map_smul]
  exact neg_add_cancel _

/-- Theorem 1 (`mr:thm1`, part `(iv)`): forward flow representation and algebraic-core upstream
branch at $\zeta = \infty$. -/
theorem flowRepresentation_infty [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t₀ : ℤ) :
    let Xinf := LinearMap.range (projXInfty A₀ A₁).toLinearMap
    let εinf := fun s => projYInfty A₀ A₁ (ε s)
    let Ginf_res : Xinf →L[ℂ] Xinf := (propagatorInfty A₀ A₁).restrict
      (fun _ hx => mapsTo_propagatorInfty_range_projXInfty hr hsub hx)
    (∀ xinf : ℤ → X, (∀ t : ℤ, xinf t ∈ Xinf) → IsAR1Solution A₀ A₁ xinf εinf →
      let c := xinf t₀ - particularFlowInfty A₀ A₁ ε t₀
      ∃ hc : c ∈ Xinf,
        Tendsto (fun k : ℕ =>
          ((-1 : ℂ) ^ ((k : ℤ) + t₀)) •
            ((propagatorInfty A₀ A₁ ^ ((k : ℤ) + t₀).toNat) (xinf (-(k : ℤ)))))
          atTop (𝓝 c) ∧
        (⟨c, hc⟩ : Xinf) ∈ Ginf_res.algebraicCore ∧
        ∀ t : ℤ, t₀ ≤ t →
          xinf t = particularFlowInfty A₀ A₁ ε t +
            ((-1 : ℂ) ^ (t - t₀)) • ((propagatorInfty A₀ A₁ ^ (t - t₀).toNat) c)) ∧
    (∀ (c : Xinf) (u : ℕ → Xinf),
      u 0 = c → (∀ p : ℕ, Ginf_res (u (p + 1)) = u p) →
      let xinf := twoSidedFlowInfty A₀ A₁ ε t₀ c (fun p => (u p : X))
      (∀ t : ℤ, xinf t ∈ Xinf) ∧ IsAR1Solution A₀ A₁ xinf εinf) ∧
    (∀ (hInj : Set.InjOn Ginf_res Ginf_res.algebraicCore)
      (xinf : ℤ → X), (∀ t : ℤ, xinf t ∈ Xinf) → IsAR1Solution A₀ A₁ xinf εinf →
        let c := xinf t₀ - particularFlowInfty A₀ A₁ ε t₀
        ∃ hc : c ∈ Xinf, ∃ hc_core : (⟨c, hc⟩ : Xinf) ∈ Ginf_res.algebraicCore,
          (∀ t : ℤ, xinf t = twoSidedFlowInfty A₀ A₁ ε t₀ c
            (fun p => ((Ginf_res.algebraicCorePreimageIter hInj p
              ⟨⟨c, hc⟩, hc_core⟩ : Xinf) : X)) t) ∧
          (IsSubexponentialSeries xinf ↔ c = 0)) := by
  intro Xinf εinf Ginf_res
  have hw_rec_of : ∀ {xinf : ℤ → X}, (∀ t : ℤ, xinf t ∈ Xinf) →
      IsAR1Solution A₀ A₁ xinf εinf → ∀ s : ℤ,
      (xinf s - particularFlowInfty A₀ A₁ ε s) =
        -propagatorInfty A₀ A₁ (xinf (s - 1) - particularFlowInfty A₀ A₁ ε (s - 1)) := by
    intro xinf hxinf hsol s
    have hrec := (isAR1Solution_iff_projected_recursion_infty hr hsub hxinf ε).mp hsol
    have hp_rec := (isAR1Solution_iff_projected_recursion_infty hr hsub
      (particularFlowInfty_mem_range hr hsub hε) ε).mp
      (isAR1Solution_particularFlowInfty hr hsub hε)
    rw [hrec s, hp_rec s, map_sub]; abel
  refine ⟨?_, ?_, ?_⟩
  · intro xinf hxinf hsol c
    have hc_mem : c ∈ Xinf := Xinf.sub_mem (hxinf t₀) (particularFlowInfty_mem_range hr hsub hε t₀)
    have hrec := (isAR1Solution_iff_projected_recursion_infty hr hsub hxinf ε).mp hsol
    have hlim_gen : ∀ t : ℤ, t₀ ≤ t →
        Tendsto (fun k : ℕ =>
          ((-1 : ℂ) ^ (t - t₀)) • ((propagatorInfty A₀ A₁ ^ (t - t₀).toNat)
            (((-1 : ℂ) ^ ((k : ℤ) + t₀)) •
              ((propagatorInfty A₀ A₁ ^ ((k : ℤ) + t₀).toNat) (xinf (-(k : ℤ)))))))
          atTop (𝓝 (xinf t - particularFlowInfty A₀ A₁ ε t)) := by
      intro t ht
      have hsum_t := summable_particularFlowInfty hr hsub hε t
      have hnat_lim : Tendsto (fun k : ℕ => (t + (k : ℤ)).toNat) atTop atTop :=
        Filter.tendsto_atTop.mpr fun N =>
          Filter.eventually_atTop.mpr ⟨N + t.natAbs, fun k hk => by omega⟩
      refine (tendsto_const_nhds (x := xinf t).sub
        (hsum_t.hasSum.tendsto_sum_nat.comp hnat_lim)).congr' ?_
      filter_upwards [eventually_ge_atTop (t.natAbs + t₀.natAbs)] with k hk
      have hit := alt_fwd_recursion_iterate hrec t (t + (k : ℤ)).toNat
      have hidx : t - (((t + (k : ℤ)).toNat : ℤ)) = -(k : ℤ) := by omega
      have hsum_eq : ∑ l ∈ Finset.range (t + (k : ℤ)).toNat,
          ((-1 : ℂ) ^ l) •
            ((propagatorInfty A₀ A₁ ^ l) (inftyLaurentCoeff A₀ A₁ 0 (εinf (t - l)))) =
          ∑ l ∈ Finset.range (t + (k : ℤ)).toNat, inftyLaurentCoeff A₀ A₁ l (εinf (t - l)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hcoeff := DFunLike.congr_fun (laurentCoeff_infty_eq_pow hr hsub l) (εinf (t - l))
        have hGinf : (inftyLaurentCoeff A₀ A₁ 0).comp A₁ = propagatorInfty A₀ A₁ := rfl
        rw [hGinf] at hcoeff
        simp only [smul_apply, ContinuousLinearMap.comp_apply] at hcoeff
        exact hcoeff.symm
      have hnat_add : (t + (k : ℤ)).toNat = (t - t₀).toNat + ((k : ℤ) + t₀).toNat := by omega
      have hzpow : ((-1 : ℂ) ^ (t + (k : ℤ)).toNat) =
          (-1 : ℂ) ^ (t - t₀) * (-1 : ℂ) ^ ((k : ℤ) + t₀) := by
        rw [← zpow_natCast, show ((t + (k : ℤ)).toNat : ℤ) = (t - t₀) + ((k : ℤ) + t₀) by omega,
          zpow_add₀ (by norm_num)]
      have hterm_eq : ((-1 : ℂ) ^ (t + (k : ℤ)).toNat) •
          ((propagatorInfty A₀ A₁ ^ (t + (k : ℤ)).toNat) (xinf (-(k : ℤ)))) =
          ((-1 : ℂ) ^ (t - t₀)) • ((propagatorInfty A₀ A₁ ^ (t - t₀).toNat)
            (((-1 : ℂ) ^ ((k : ℤ) + t₀)) •
              ((propagatorInfty A₀ A₁ ^ ((k : ℤ) + t₀).toNat) (xinf (-(k : ℤ)))))) := by
        rw [hzpow, hnat_add, pow_add, mul_apply_eq_comp, map_smul, smul_smul]
      rw [hidx, hsum_eq, hterm_eq] at hit; dsimp only [Function.comp_apply]; rw [hit]; abel
    have hlim_t₀ : Tendsto (fun k : ℕ =>
        ((-1 : ℂ) ^ ((k : ℤ) + t₀)) •
          ((propagatorInfty A₀ A₁ ^ ((k : ℤ) + t₀).toNat) (xinf (-(k : ℤ)))))
        atTop (𝓝 c) := by
      simpa [c] using hlim_gen t₀ le_rfl
    have hw_rec := hw_rec_of hxinf hsol
    let v : ℕ → Xinf := fun p =>
      ⟨((-1 : ℂ) ^ (-(p : ℤ))) • (xinf (t₀ - p) - particularFlowInfty A₀ A₁ ε (t₀ - p)),
        Xinf.smul_mem _ (Xinf.sub_mem (hxinf _) (particularFlowInfty_mem_range hr hsub hε _))⟩
    have hv_core : (⟨c, hc_mem⟩ : Xinf) ∈ Ginf_res.algebraicCore := by
      refine ⟨v, Subtype.ext (by simp [v, c]), fun p => Subtype.ext ?_⟩
      change propagatorInfty A₀ A₁
        (((-1 : ℂ) ^ (-((p + 1 : ℕ) : ℤ))) •
          (xinf (t₀ - ((p + 1 : ℕ) : ℤ)) -
            particularFlowInfty A₀ A₁ ε (t₀ - ((p + 1 : ℕ) : ℤ)))) =
        ((-1 : ℂ) ^ (-(p : ℤ))) • (xinf (t₀ - p) - particularFlowInfty A₀ A₁ ε (t₀ - p))
      rw [show t₀ - ((p + 1 : ℕ) : ℤ) = t₀ - (p : ℤ) - 1 by push_cast; ring, map_smul,
        show -((p + 1 : ℕ) : ℤ) = -1 + -(p : ℤ) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_neg_one, show (-1 : ℂ)⁻¹ = -1 by norm_num,
        mul_smul, neg_one_smul, ← smul_neg, ← hw_rec]
    refine ⟨hc_mem, hlim_t₀, hv_core, fun t ht => ?_⟩
    let T : X →L[ℂ] X := ((-1 : ℂ) ^ (t - t₀)) • (propagatorInfty A₀ A₁ ^ (t - t₀).toNat)
    have heq := tendsto_nhds_unique (hlim_gen t ht) (T.continuous.continuousAt.tendsto.comp hlim_t₀)
    dsimp [T] at heq; rw [smul_apply] at heq; rw [← heq]; abel
  · intro c u hu0 hu xinf
    have hxinf_mem : ∀ t : ℤ, xinf t ∈ Xinf := by
      intro t; dsimp [xinf, twoSidedFlowInfty]; split_ifs
      · refine Xinf.add_mem (particularFlowInfty_mem_range hr hsub hε t) (Xinf.smul_mem _ ?_)
        induction (t - t₀).toNat with
        | zero => simp [c.2]
        | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp]
            exact mapsTo_propagatorInfty_range_projXInfty hr hsub ih
      · exact Xinf.add_mem (particularFlowInfty_mem_range hr hsub hε t)
          (Xinf.smul_mem _ (u (t₀ - t).toNat).2)
    have hxinf_sol : IsAR1Solution A₀ A₁ xinf εinf := by
      rw [isAR1Solution_iff_projected_recursion_infty hr hsub hxinf_mem ε]
      have hp_rec := (isAR1Solution_iff_projected_recursion_infty hr hsub
        (particularFlowInfty_mem_range hr hsub hε) ε).mp
        (isAR1Solution_particularFlowInfty hr hsub hε)
      intro t
      have hw_step : (xinf t - particularFlowInfty A₀ A₁ ε t) =
          -propagatorInfty A₀ A₁ (xinf (t - 1) - particularFlowInfty A₀ A₁ ε (t - 1)) := by
        dsimp [xinf, twoSidedFlowInfty]
        by_cases ht : t₀ ≤ t
        · rw [ite_eq_left ht, add_sub_cancel_left]
          by_cases htm1 : t₀ ≤ t - 1
          · rw [ite_eq_left htm1, add_sub_cancel_left,
              show (t - t₀).toNat = (t - 1 - t₀).toNat + 1 by omega,
              show t - t₀ = 1 + (t - 1 - t₀) by ring, pow_succ', mul_apply_eq_comp,
              zpow_add₀ (by norm_num), zpow_one, mul_smul,
              neg_one_smul, map_smul]
          · have heq : t = t₀ := by omega
            rw [heq, ite_eq_right (by omega : ¬ t₀ ≤ t₀ - 1), add_sub_cancel_left,
              show (t₀ - (t₀ - 1)).toNat = 1 by omega, show t₀ - t₀ = (0 : ℤ) by ring,
              zpow_zero, one_smul, show (0 : ℤ).toNat = 0 from rfl, pow_zero,
              one_apply_eq_self, show t₀ - 1 - t₀ = (-1 : ℤ) by ring, zpow_neg_one,
              show (-1 : ℂ)⁻¹ = -1 by norm_num, neg_one_smul, map_neg, neg_neg]
            exact congrArg Subtype.val (hu0.symm.trans (hu 0).symm)
        · rw [not_le] at ht
          rw [ite_eq_right (not_le.mpr ht), ite_eq_right (by omega : ¬ t₀ ≤ t - 1),
            add_sub_cancel_left, add_sub_cancel_left,
            show (t₀ - (t - 1)).toNat = (t₀ - t).toNat + 1 by omega,
            show t - 1 - t₀ = -1 + (t - t₀) by ring, zpow_add₀ (by norm_num), zpow_neg_one,
            show (-1 : ℂ)⁻¹ = -1 by norm_num, mul_smul, neg_one_smul, map_neg, map_smul, neg_neg]
          congr 1; exact (congrArg Subtype.val (hu (t₀ - t).toNat)).symm
      calc xinf t
          = particularFlowInfty A₀ A₁ ε t + (xinf t - particularFlowInfty A₀ A₁ ε t) := by abel
        _ = particularFlowInfty A₀ A₁ ε t +
              -propagatorInfty A₀ A₁ (xinf (t - 1) - particularFlowInfty A₀ A₁ ε (t - 1)) := by
            rw [hw_step]
        _ = _ := by rw [hp_rec t, map_sub]; abel
    exact ⟨hxinf_mem, hxinf_sol⟩
  · intro hInj xinf hxinf hsol c
    have hw_rec := hw_rec_of hxinf hsol
    let v : ℕ → Xinf := fun p =>
      ⟨((-1 : ℂ) ^ (-(p : ℤ))) • (xinf (t₀ - p) - particularFlowInfty A₀ A₁ ε (t₀ - p)),
        Xinf.smul_mem _ (Xinf.sub_mem (hxinf _) (particularFlowInfty_mem_range hr hsub hε _))⟩
    have hc_mem : c ∈ Xinf := Xinf.sub_mem (hxinf t₀) (particularFlowInfty_mem_range hr hsub hε t₀)
    have hv_step : ∀ p : ℕ, Ginf_res (v (p + 1)) = v p := by
      intro p; apply Subtype.ext
      change propagatorInfty A₀ A₁
        (((-1 : ℂ) ^ (-((p + 1 : ℕ) : ℤ))) •
          (xinf (t₀ - ((p + 1 : ℕ) : ℤ)) -
            particularFlowInfty A₀ A₁ ε (t₀ - ((p + 1 : ℕ) : ℤ)))) =
        ((-1 : ℂ) ^ (-(p : ℤ))) • (xinf (t₀ - p) - particularFlowInfty A₀ A₁ ε (t₀ - p))
      rw [show t₀ - ((p + 1 : ℕ) : ℤ) = t₀ - (p : ℤ) - 1 by push_cast; ring, map_smul,
        show -((p + 1 : ℕ) : ℤ) = -1 + -(p : ℤ) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_neg_one, show (-1 : ℂ)⁻¹ = -1 by norm_num,
        mul_smul, neg_one_smul, ← smul_neg, ← hw_rec]
    have hv_core : (⟨c, hc_mem⟩ : Xinf) ∈ Ginf_res.algebraicCore :=
      ⟨v, Subtype.ext (by simp [v, c]), hv_step⟩
    let u_iter := fun p : ℕ => Ginf_res.algebraicCorePreimageIter hInj p ⟨⟨c, hc_mem⟩, hv_core⟩
    have hv_eq : ∀ p : ℕ, v p = (u_iter p : Xinf) := fun p =>
      Ginf_res.eq_algebraicCorePreimageIter_of_orbit hInj (Subtype.ext (by simp [v, c])) hv_step p
    have hrep : ∀ t : ℤ,
        xinf t = twoSidedFlowInfty A₀ A₁ ε t₀ c (fun p => ((u_iter p : Xinf) : X)) t := by
      intro t; dsimp [twoSidedFlowInfty]
      by_cases ht : t₀ ≤ t
      · rw [ite_eq_left ht]
        have hw_rec' : ∀ s : ℤ, (xinf s - particularFlowInfty A₀ A₁ ε s) =
            0 - propagatorInfty A₀ A₁ (xinf (s - 1) - particularFlowInfty A₀ A₁ ε (s - 1)) :=
          fun s => by rw [hw_rec s, zero_sub]
        have hit := alt_fwd_recursion_iterate hw_rec' t (t - t₀).toNat
        rw [show t - ((t - t₀).toNat : ℤ) = t₀ by omega, ← zpow_natCast,
          show ((t - t₀).toNat : ℤ) = t - t₀ by omega] at hit
        calc xinf t
            = particularFlowInfty A₀ A₁ ε t + (xinf t - particularFlowInfty A₀ A₁ ε t) := by abel
          _ = _ := by rw [hit]; simp [c, map_sub]
      · rw [not_le] at ht; rw [ite_eq_right (not_le.mpr ht)]
        have hv_val := congrArg Subtype.val (hv_eq (t₀ - t).toNat)
        dsimp [v] at hv_val
        rw [show t₀ - ((t₀ - t).toNat : ℤ) = t by omega,
          show -((t₀ - t).toNat : ℤ) = t - t₀ by omega] at hv_val
        have hsmul := congrArg (fun z : X => ((-1 : ℂ) ^ (t - t₀)) • z) hv_val
        rw [smul_smul, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two,
          show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow, one_smul] at hsmul
        calc xinf t
            = particularFlowInfty A₀ A₁ ε t + (xinf t - particularFlowInfty A₀ A₁ ε t) := by abel
          _ = _ := by rw [hsmul]
    refine ⟨hc_mem, hv_core, hrep, ⟨fun hsub_x => ?_, fun hc0 => ?_⟩⟩
    · have hsub_w := hsub_x.sub (isSubexponentialSeries_particularFlowInfty hr hsub hε)
      by_contra hc_ne
      have hnot :=
        (isQuasinilpotent_propagatorInfty hr hsub).not_summable_norm_mul_pow_of_orbit_ne_zero
          (u := fun p : ℕ => (v p : X)) (by simpa [v] using hc_ne)
          (fun p => congrArg Subtype.val (hv_step p)) (r := 1 / 2) ⟨by norm_num, by norm_num⟩
      refine hnot ((hsub_w.summable_norm_mul_pow_sub t₀ (ρ := 1 / 2)
        ⟨by norm_num, by norm_num⟩).congr fun p => ?_)
      dsimp [v]; rw [norm_smul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    · have hu0 : ∀ p : ℕ, ((u_iter p : Xinf) : X) = 0 := fun p =>
        congrArg Subtype.val (Ginf_res.eq_algebraicCorePreimageIter_of_orbit hInj
          (u := fun _ => (0 : Xinf)) (Subtype.ext hc0.symm) (fun _ => map_zero Ginf_res) p).symm
      exact (isSubexponentialSeries_particularFlowInfty hr hsub hε).congr_eq fun t => by
        rw [hrep t]; dsimp [twoSidedFlowInfty]; split_ifs <;> simp [hc0, hu0]

end FlowInfty

/-! ### 3. Theorem 1 (`mr:thm1`), Part `(v)`: Quasinilpotent backward flow at `ζ = 0` -/

section FlowZero

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Particular cumulation series (`mr:e5`) at $\zeta = 0$:
$\mathbf{x}_{p, 0, t} = \sum_{k = 1}^\infty R_{0, -k} \boldsymbol{\varepsilon}_{0, t + k}$. -/
noncomputable def particularFlowZero (A₀ A₁ : X →L[ℂ] Y) (ε : ℤ → Y) (t : ℤ) : X :=
  ∑' k : ℕ, laurentCoeff A₀ A₁ 0 (-((k + 1 : ℕ) : ℤ)) (projY A₀ A₁ 0 (ε (t + (k + 1))))

/-- Two-sided flow at $\zeta = 0$ built from `particularFlowZero`, the backward propagator
$G_0$ for $t \le t_0$, and a compatible backward $G_0$-orbit $u$ for $t > t_0$. -/
noncomputable def twoSidedFlowZero (A₀ A₁ : X →L[ℂ] Y) (ε : ℤ → Y) (t₀ : ℤ)
    (c : X) (u : ℕ → X) (t : ℤ) : X :=
  if t ≤ t₀ then
    particularFlowZero A₀ A₁ ε t +
      ((-1 : ℂ) ^ (t₀ - t)) • ((propagatorZero A₀ A₁ ^ (t₀ - t).toNat) c)
  else
    particularFlowZero A₀ A₁ ε t + ((-1 : ℂ) ^ (t - t₀)) • u (t - t₀).toNat

private lemma laurentCoeff_zero_neg_eq_pow {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ) (k : ℕ) :
    laurentCoeff A₀ A₁ 0 (-((k + 1 : ℕ) : ℤ)) =
      (-1 : ℂ) ^ k • ((propagatorZero A₀ A₁ ^ k).comp (laurentCoeff A₀ A₁ 0 (-1))) := by
  have h := laurentCoeff_neg_eq_pow hr hsub k
  have hG0 : (laurentCoeff A₀ A₁ 0 (-1)).comp (shiftedPencil A₀ A₁ 0) = propagatorZero A₀ A₁ := by
    rw [propagatorZero_def, shiftedPencil_def]
    simp only [zero_smul, add_zero]
  rwa [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, hG0] at h

private lemma summable_particularFlowZero {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    Summable (fun k : ℕ =>
      laurentCoeff A₀ A₁ 0 (-((k + 1 : ℕ) : ℤ)) (projY A₀ A₁ 0 (ε (t + (k + 1))))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_quasinilpotent_pow_le
    (isQuasinilpotent_propagatorZero hr hsub) (by norm_num : (0 : ℝ) < 1 / 2)
  have hε_sub : Summable (fun k : ℕ => ‖projY A₀ A₁ 0 (ε (t + 1 + k))‖ * (1 / 2 : ℝ) ^ k) :=
    (hε.map_clm (projY A₀ A₁ 0)).summable_norm_mul_pow_add (t + 1) ⟨by norm_num, by norm_num⟩
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (hε_sub.mul_left (C * ‖laurentCoeff A₀ A₁ 0 (-1)‖))).of_norm
  have hcoeff := DFunLike.congr_fun (laurentCoeff_zero_neg_eq_pow hr hsub k)
    (projY A₀ A₁ 0 (ε (t + (k + 1))))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hcoeff
  rw [hcoeff, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show t + ((k : ℤ) + 1) = t + 1 + (k : ℤ) by ring]
  calc ‖(propagatorZero A₀ A₁ ^ k) (laurentCoeff A₀ A₁ 0 (-1) (projY A₀ A₁ 0 (ε (t + 1 + k))))‖
      ≤ (C * (1 / 2 : ℝ) ^ k) *
          (‖laurentCoeff A₀ A₁ 0 (-1)‖ * ‖projY A₀ A₁ 0 (ε (t + 1 + k))‖) :=
        ((propagatorZero A₀ A₁ ^ k).le_opNorm_of_le
          ((laurentCoeff A₀ A₁ 0 (-1)).le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right (hC k) (by positivity))
    _ = (C * ‖laurentCoeff A₀ A₁ 0 (-1)‖) *
          (‖projY A₀ A₁ 0 (ε (t + 1 + k))‖ * (1 / 2 : ℝ) ^ k) := by ring

/-- Subexponentiality of the particular cumulation series `particularFlowZero` at $\zeta = 0$. -/
theorem isSubexponentialSeries_particularFlowZero {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) :
    IsSubexponentialSeries (particularFlowZero A₀ A₁ ε) := by
  obtain ⟨C, _, hC⟩ := exists_norm_quasinilpotent_pow_le
    (isQuasinilpotent_propagatorZero hr hsub) (by norm_num : (0 : ℝ) < 1 / 2)
  refine isSubexponentialSeries_tsum_pow_add
    (f := fun (t : ℤ) (k : ℕ) =>
      laurentCoeff A₀ A₁ 0 (-((k + 1 : ℕ) : ℤ)) (projY A₀ A₁ 0 (ε (t + (k + 1)))))
    (C₀ := C * ‖laurentCoeff A₀ A₁ 0 (-1)‖) (α := 1 / 2)
    (by positivity) (by norm_num) (by norm_num)
    (hε.map_clm (projY A₀ A₁ 0))
    fun t k => ?_
  have hcoeff := DFunLike.congr_fun (laurentCoeff_zero_neg_eq_pow hr hsub k)
    (projY A₀ A₁ 0 (ε (t + (k + 1))))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hcoeff
  rw [hcoeff, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖(propagatorZero A₀ A₁ ^ k)
          (laurentCoeff A₀ A₁ 0 (-1) (projY A₀ A₁ 0 (ε (t + (k + 1)))))‖
      ≤ (C * (1 / 2 : ℝ) ^ k) *
          (‖laurentCoeff A₀ A₁ 0 (-1)‖ * ‖projY A₀ A₁ 0 (ε (t + (k + 1)))‖) :=
        ((propagatorZero A₀ A₁ ^ k).le_opNorm_of_le
          ((laurentCoeff A₀ A₁ 0 (-1)).le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right (hC k) (by positivity))
    _ = (C * ‖laurentCoeff A₀ A₁ 0 (-1)‖) * (1 / 2 : ℝ) ^ k *
          ‖projY A₀ A₁ 0 (ε (t + (k + 1)))‖ := by ring

private lemma particularFlowZero_mem_range {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    particularFlowZero A₀ A₁ ε t ∈ LinearMap.range (projX A₀ A₁ 0).toLinearMap := by
  rw [mem_range_projX_iff hr hsub, particularFlowZero]
  have hsum := summable_particularFlowZero hr hsub hε t
  rw [(projX A₀ A₁ 0).map_tsum hsum]
  refine tsum_congr fun k => ?_
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun
    (projX_comp_laurentCoeff_neg hr hsub k) (projY A₀ A₁ 0 (ε (t + (k + 1))))

private lemma isAR1Solution_particularFlowZero [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) :
    IsAR1Solution A₀ A₁ (particularFlowZero A₀ A₁ ε) (fun s => projY A₀ A₁ 0 (ε s)) := by
  rw [isAR1Solution_iff_projected_recursion_zero hr hsub
    (particularFlowZero_mem_range hr hsub hε)]
  intro t
  have hsum_tp1 := summable_particularFlowZero hr hsub hε (t + 1)
  have hsum_t := summable_particularFlowZero hr hsub hε t
  rw [particularFlowZero, particularFlowZero, hsum_t.tsum_eq_zero_add,
    (propagatorZero A₀ A₁).map_tsum hsum_tp1, sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun k => ?_
  have hidx : t + 1 + ((k : ℤ) + 1) = t + ((k + 1 : ℕ) + 1) := by push_cast; ring
  have hpow0 := DFunLike.congr_fun (laurentCoeff_zero_neg_eq_pow hr hsub k)
    (projY A₀ A₁ 0 (ε (t + ((k + 1 : ℕ) + 1))))
  have hpow1 := DFunLike.congr_fun (laurentCoeff_zero_neg_eq_pow hr hsub (k + 1))
    (projY A₀ A₁ 0 (ε (t + ((k + 1 : ℕ) + 1))))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hpow0 hpow1
  simp only [hidx, hpow0, hpow1, pow_succ', mul_apply_eq_comp, neg_one_mul, neg_smul,
    map_smul]

/-- Theorem 1 (`mr:thm1`, part `(v)`): backward flow representation and algebraic-core upstream
branch at $\zeta = 0$. -/
theorem flowRepresentation_zero [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    {ε : ℤ → Y} (hε : IsSubexponentialSeries ε) (t₀ : ℤ) :
    let X0 := LinearMap.range (projX A₀ A₁ 0).toLinearMap
    let ε0 := fun s => projY A₀ A₁ 0 (ε s)
    let G0_res : X0 →L[ℂ] X0 := (propagatorZero A₀ A₁).restrict
      (fun _ hx => mapsTo_propagatorZero_range_projX hr hsub hx)
    (∀ x0 : ℤ → X, (∀ t : ℤ, x0 t ∈ X0) → IsAR1Solution A₀ A₁ x0 ε0 →
      let c := x0 t₀ - particularFlowZero A₀ A₁ ε t₀
      ∃ hc : c ∈ X0,
        Tendsto (fun k : ℕ =>
          ((-1 : ℂ) ^ ((k : ℤ) - t₀)) •
            ((propagatorZero A₀ A₁ ^ ((k : ℤ) - t₀).toNat) (x0 k)))
          atTop (𝓝 c) ∧
        (⟨c, hc⟩ : X0) ∈ G0_res.algebraicCore ∧
        ∀ t : ℤ, t ≤ t₀ →
          x0 t = particularFlowZero A₀ A₁ ε t +
            ((-1 : ℂ) ^ (t₀ - t)) • ((propagatorZero A₀ A₁ ^ (t₀ - t).toNat) c)) ∧
    (∀ (c : X0) (u : ℕ → X0),
      u 0 = c → (∀ p : ℕ, G0_res (u (p + 1)) = u p) →
      let x0 := twoSidedFlowZero A₀ A₁ ε t₀ c (fun p => (u p : X))
      (∀ t : ℤ, x0 t ∈ X0) ∧ IsAR1Solution A₀ A₁ x0 ε0) ∧
    (∀ (hInj : Set.InjOn G0_res G0_res.algebraicCore)
      (x0 : ℤ → X), (∀ t : ℤ, x0 t ∈ X0) → IsAR1Solution A₀ A₁ x0 ε0 →
        let c := x0 t₀ - particularFlowZero A₀ A₁ ε t₀
        ∃ hc : c ∈ X0, ∃ hc_core : (⟨c, hc⟩ : X0) ∈ G0_res.algebraicCore,
          (∀ t : ℤ, x0 t = twoSidedFlowZero A₀ A₁ ε t₀ c
            (fun p => ((G0_res.algebraicCorePreimageIter hInj p
              ⟨⟨c, hc⟩, hc_core⟩ : X0) : X)) t) ∧
          (IsSubexponentialSeries x0 ↔ c = 0)) := by
  intro X0 ε0 G0_res
  have hw_rec_of : ∀ {x0 : ℤ → X}, (∀ t : ℤ, x0 t ∈ X0) →
      IsAR1Solution A₀ A₁ x0 ε0 → ∀ s : ℤ,
      (x0 s - particularFlowZero A₀ A₁ ε s) =
        -propagatorZero A₀ A₁ (x0 (s + 1) - particularFlowZero A₀ A₁ ε (s + 1)) := by
    intro x0 hx0 hsol s
    have hrec := (isAR1Solution_iff_projected_recursion_zero hr hsub hx0 ε).mp hsol
    have hp_rec := (isAR1Solution_iff_projected_recursion_zero hr hsub
      (particularFlowZero_mem_range hr hsub hε) ε).mp
      (isAR1Solution_particularFlowZero hr hsub hε)
    rw [hrec s, hp_rec s, map_sub]; abel
  refine ⟨?_, ?_, ?_⟩
  · intro x0 hx0 hsol c
    have hc_mem : c ∈ X0 := X0.sub_mem (hx0 t₀) (particularFlowZero_mem_range hr hsub hε t₀)
    have hrec := (isAR1Solution_iff_projected_recursion_zero hr hsub hx0 ε).mp hsol
    have hlim_gen : ∀ t : ℤ, t ≤ t₀ →
        Tendsto (fun k : ℕ =>
          ((-1 : ℂ) ^ (t₀ - t)) • ((propagatorZero A₀ A₁ ^ (t₀ - t).toNat)
            (((-1 : ℂ) ^ ((k : ℤ) - t₀)) •
              ((propagatorZero A₀ A₁ ^ ((k : ℤ) - t₀).toNat) (x0 k)))))
          atTop (𝓝 (x0 t - particularFlowZero A₀ A₁ ε t)) := by
      intro t ht
      have hsum_t := summable_particularFlowZero hr hsub hε t
      have hnat_lim : Tendsto (fun k : ℕ => ((k : ℤ) - t).toNat) atTop atTop :=
        Filter.tendsto_atTop.mpr fun N =>
          Filter.eventually_atTop.mpr ⟨N + t.natAbs, fun k hk => by omega⟩
      refine (tendsto_const_nhds (x := x0 t).sub
        (hsum_t.hasSum.tendsto_sum_nat.comp hnat_lim)).congr' ?_
      filter_upwards [eventually_ge_atTop (t.natAbs + t₀.natAbs)] with k hk
      have hit := alt_bwd_recursion_iterate
        (b := fun s => laurentCoeff A₀ A₁ 0 (-1) (projY A₀ A₁ 0 (ε s))) hrec t ((k : ℤ) - t).toNat
      have hidx : t + (((k : ℤ) - t).toNat : ℤ) = (k : ℤ) := by omega
      have hsum_eq : ∑ m ∈ Finset.range ((k : ℤ) - t).toNat,
          ((-1 : ℂ) ^ m) • ((propagatorZero A₀ A₁ ^ m)
            (laurentCoeff A₀ A₁ 0 (-1) (ε0 (t + (m + 1))))) =
          ∑ m ∈ Finset.range ((k : ℤ) - t).toNat,
            laurentCoeff A₀ A₁ 0 (-((m + 1 : ℕ) : ℤ)) (ε0 (t + (m + 1))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcoeff := DFunLike.congr_fun (laurentCoeff_zero_neg_eq_pow hr hsub m)
          (ε0 (t + (m + 1)))
        simpa only [smul_apply, ContinuousLinearMap.comp_apply] using hcoeff.symm
      have hnat_add : ((k : ℤ) - t).toNat = (t₀ - t).toNat + ((k : ℤ) - t₀).toNat := by omega
      have hzpow : ((-1 : ℂ) ^ ((k : ℤ) - t).toNat) =
          (-1 : ℂ) ^ (t₀ - t) * (-1 : ℂ) ^ ((k : ℤ) - t₀) := by
        rw [← zpow_natCast, show (((k : ℤ) - t).toNat : ℤ) = (t₀ - t) + ((k : ℤ) - t₀) by omega,
          zpow_add₀ (by norm_num)]
      have hterm_eq : ((-1 : ℂ) ^ ((k : ℤ) - t).toNat) •
          ((propagatorZero A₀ A₁ ^ ((k : ℤ) - t).toNat) (x0 k)) =
          ((-1 : ℂ) ^ (t₀ - t)) • ((propagatorZero A₀ A₁ ^ (t₀ - t).toNat)
            (((-1 : ℂ) ^ ((k : ℤ) - t₀)) •
              ((propagatorZero A₀ A₁ ^ ((k : ℤ) - t₀).toNat) (x0 k)))) := by
        rw [hzpow, hnat_add, pow_add, mul_apply_eq_comp, map_smul, smul_smul]
      rw [hidx, hsum_eq, hterm_eq] at hit; dsimp only [Function.comp_apply]; rw [hit]; abel
    have hlim_t₀ : Tendsto (fun k : ℕ =>
        ((-1 : ℂ) ^ ((k : ℤ) - t₀)) •
          ((propagatorZero A₀ A₁ ^ ((k : ℤ) - t₀).toNat) (x0 k)))
        atTop (𝓝 c) := by
      simpa [c] using hlim_gen t₀ le_rfl
    have hw_rec := hw_rec_of hx0 hsol
    let v : ℕ → X0 := fun p =>
      ⟨((-1 : ℂ) ^ (p : ℤ)) • (x0 (t₀ + p) - particularFlowZero A₀ A₁ ε (t₀ + p)),
        X0.smul_mem _ (X0.sub_mem (hx0 _) (particularFlowZero_mem_range hr hsub hε _))⟩
    have hv_core : (⟨c, hc_mem⟩ : X0) ∈ G0_res.algebraicCore := by
      refine ⟨v, Subtype.ext (by simp [v, c]), fun p => Subtype.ext ?_⟩
      change propagatorZero A₀ A₁
        (((-1 : ℂ) ^ ((p + 1 : ℕ) : ℤ)) •
          (x0 (t₀ + ((p + 1 : ℕ) : ℤ)) -
            particularFlowZero A₀ A₁ ε (t₀ + ((p + 1 : ℕ) : ℤ)))) =
        ((-1 : ℂ) ^ (p : ℤ)) • (x0 (t₀ + p) - particularFlowZero A₀ A₁ ε (t₀ + p))
      rw [show t₀ + ((p + 1 : ℕ) : ℤ) = t₀ + (p : ℤ) + 1 by push_cast; ring, map_smul,
        show ((p + 1 : ℕ) : ℤ) = 1 + (p : ℤ) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_one, mul_smul, neg_one_smul, ← smul_neg, ← hw_rec]
    refine ⟨hc_mem, hlim_t₀, hv_core, fun t ht => ?_⟩
    let T : X →L[ℂ] X := ((-1 : ℂ) ^ (t₀ - t)) • (propagatorZero A₀ A₁ ^ (t₀ - t).toNat)
    have heq := tendsto_nhds_unique (hlim_gen t ht) (T.continuous.continuousAt.tendsto.comp hlim_t₀)
    dsimp [T] at heq; rw [smul_apply] at heq; rw [← heq]; abel
  · intro c u hu0 hu x0
    have hx0_mem : ∀ t : ℤ, x0 t ∈ X0 := by
      intro t; dsimp [x0, twoSidedFlowZero]; split_ifs
      · refine X0.add_mem (particularFlowZero_mem_range hr hsub hε t) (X0.smul_mem _ ?_)
        induction (t₀ - t).toNat with
        | zero => simp [c.2]
        | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp]
            exact mapsTo_propagatorZero_range_projX hr hsub ih
      · exact X0.add_mem (particularFlowZero_mem_range hr hsub hε t)
          (X0.smul_mem _ (u (t - t₀).toNat).2)
    have hx0_sol : IsAR1Solution A₀ A₁ x0 ε0 := by
      rw [isAR1Solution_iff_projected_recursion_zero hr hsub hx0_mem ε]
      have hp_rec := (isAR1Solution_iff_projected_recursion_zero hr hsub
        (particularFlowZero_mem_range hr hsub hε) ε).mp
        (isAR1Solution_particularFlowZero hr hsub hε)
      intro t
      have hw_step : (x0 t - particularFlowZero A₀ A₁ ε t) =
          -propagatorZero A₀ A₁ (x0 (t + 1) - particularFlowZero A₀ A₁ ε (t + 1)) := by
        dsimp [x0, twoSidedFlowZero]
        by_cases ht : t ≤ t₀
        · rw [ite_eq_left ht, add_sub_cancel_left]
          by_cases htp1 : t + 1 ≤ t₀
          · rw [ite_eq_left htp1, add_sub_cancel_left,
              show (t₀ - t).toNat = (t₀ - (t + 1)).toNat + 1 by omega,
              show t₀ - t = 1 + (t₀ - (t + 1)) by ring, pow_succ', mul_apply_eq_comp,
              zpow_add₀ (by norm_num), zpow_one, mul_smul,
              neg_one_smul, map_smul]
          · have heq : t = t₀ := by omega
            rw [heq, ite_eq_right (by omega : ¬ t₀ + 1 ≤ t₀), add_sub_cancel_left,
              show (t₀ + 1 - t₀).toNat = 1 by omega, show t₀ - t₀ = (0 : ℤ) by ring,
              zpow_zero, one_smul, show (0 : ℤ).toNat = 0 from rfl, pow_zero,
              one_apply_eq_self, show t₀ + 1 - t₀ = (1 : ℤ) by ring, zpow_one,
              neg_one_smul, map_neg, neg_neg]
            exact congrArg Subtype.val (hu0.symm.trans (hu 0).symm)
        · rw [not_le] at ht
          rw [ite_eq_right (not_le.mpr ht), ite_eq_right (by omega : ¬ t + 1 ≤ t₀),
            add_sub_cancel_left, add_sub_cancel_left,
            show (t + 1 - t₀).toNat = (t - t₀).toNat + 1 by omega,
            show t + 1 - t₀ = 1 + (t - t₀) by ring, zpow_add₀ (by norm_num), zpow_one,
            mul_smul, neg_one_smul, map_neg, map_smul, neg_neg]
          congr 1; exact (congrArg Subtype.val (hu (t - t₀).toNat)).symm
      calc x0 t
          = particularFlowZero A₀ A₁ ε t + (x0 t - particularFlowZero A₀ A₁ ε t) := by abel
        _ = particularFlowZero A₀ A₁ ε t +
              -propagatorZero A₀ A₁ (x0 (t + 1) - particularFlowZero A₀ A₁ ε (t + 1)) := by
            rw [hw_step]
        _ = _ := by rw [hp_rec t, map_sub]; abel
    exact ⟨hx0_mem, hx0_sol⟩
  · intro hInj x0 hx0 hsol c
    have hw_rec := hw_rec_of hx0 hsol
    let v : ℕ → X0 := fun p =>
      ⟨((-1 : ℂ) ^ (p : ℤ)) • (x0 (t₀ + p) - particularFlowZero A₀ A₁ ε (t₀ + p)),
        X0.smul_mem _ (X0.sub_mem (hx0 _) (particularFlowZero_mem_range hr hsub hε _))⟩
    have hc_mem : c ∈ X0 := X0.sub_mem (hx0 t₀) (particularFlowZero_mem_range hr hsub hε t₀)
    have hv_step : ∀ p : ℕ, G0_res (v (p + 1)) = v p := by
      intro p; apply Subtype.ext
      change propagatorZero A₀ A₁
        (((-1 : ℂ) ^ ((p + 1 : ℕ) : ℤ)) •
          (x0 (t₀ + ((p + 1 : ℕ) : ℤ)) -
            particularFlowZero A₀ A₁ ε (t₀ + ((p + 1 : ℕ) : ℤ)))) =
        ((-1 : ℂ) ^ (p : ℤ)) • (x0 (t₀ + p) - particularFlowZero A₀ A₁ ε (t₀ + p))
      rw [show t₀ + ((p + 1 : ℕ) : ℤ) = t₀ + (p : ℤ) + 1 by push_cast; ring, map_smul,
        show ((p + 1 : ℕ) : ℤ) = 1 + (p : ℤ) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_one, mul_smul, neg_one_smul, ← smul_neg, ← hw_rec]
    have hv_core : (⟨c, hc_mem⟩ : X0) ∈ G0_res.algebraicCore :=
      ⟨v, Subtype.ext (by simp [v, c]), hv_step⟩
    let u_iter := fun p : ℕ => G0_res.algebraicCorePreimageIter hInj p ⟨⟨c, hc_mem⟩, hv_core⟩
    have hv_eq : ∀ p : ℕ, v p = (u_iter p : X0) := fun p =>
      G0_res.eq_algebraicCorePreimageIter_of_orbit hInj (Subtype.ext (by simp [v, c])) hv_step p
    have hrep : ∀ t : ℤ,
        x0 t = twoSidedFlowZero A₀ A₁ ε t₀ c (fun p => ((u_iter p : X0) : X)) t := by
      intro t; dsimp [twoSidedFlowZero]
      by_cases ht : t ≤ t₀
      · rw [ite_eq_left ht]
        have hw_rec' : ∀ s : ℤ, (x0 s - particularFlowZero A₀ A₁ ε s) =
            0 - propagatorZero A₀ A₁ (x0 (s + 1) - particularFlowZero A₀ A₁ ε (s + 1)) :=
          fun s => by rw [hw_rec s, zero_sub]
        have hit := alt_bwd_recursion_iterate (b := fun _ => (0 : X)) hw_rec' t (t₀ - t).toNat
        rw [show t + ((t₀ - t).toNat : ℤ) = t₀ by omega, ← zpow_natCast,
          show ((t₀ - t).toNat : ℤ) = t₀ - t by omega] at hit
        calc x0 t
            = particularFlowZero A₀ A₁ ε t + (x0 t - particularFlowZero A₀ A₁ ε t) := by abel
          _ = _ := by rw [hit]; simp [c, map_sub]
      · rw [not_le] at ht; rw [ite_eq_right (not_le.mpr ht)]
        have hv_val := congrArg Subtype.val (hv_eq (t - t₀).toNat)
        dsimp [v] at hv_val
        rw [show t₀ + ((t - t₀).toNat : ℤ) = t by omega,
          show ((t - t₀).toNat : ℤ) = t - t₀ by omega] at hv_val
        have hsmul := congrArg (fun z : X => ((-1 : ℂ) ^ (t - t₀)) • z) hv_val
        rw [smul_smul, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two,
          show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow, one_smul] at hsmul
        calc x0 t
            = particularFlowZero A₀ A₁ ε t + (x0 t - particularFlowZero A₀ A₁ ε t) := by abel
          _ = _ := by rw [hsmul]
    refine ⟨hc_mem, hv_core, hrep, ⟨fun hsub_x => ?_, fun hc0 => ?_⟩⟩
    · have hsub_w := hsub_x.sub (isSubexponentialSeries_particularFlowZero hr hsub hε)
      by_contra hc_ne
      have hnot :=
        (isQuasinilpotent_propagatorZero hr hsub).not_summable_norm_mul_pow_of_orbit_ne_zero
          (u := fun p : ℕ => (v p : X)) (by simpa [v] using hc_ne)
          (fun p => congrArg Subtype.val (hv_step p)) (r := 1 / 2) ⟨by norm_num, by norm_num⟩
      refine hnot ((hsub_w.summable_norm_mul_pow_add t₀ (ρ := 1 / 2)
        ⟨by norm_num, by norm_num⟩).congr fun p => ?_)
      dsimp [v]; rw [norm_smul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    · have hu0 : ∀ p : ℕ, ((u_iter p : X0) : X) = 0 := fun p =>
        congrArg Subtype.val (G0_res.eq_algebraicCorePreimageIter_of_orbit hInj
          (u := fun _ => (0 : X0)) (Subtype.ext hc0.symm) (fun _ => map_zero G0_res) p).symm
      exact (isSubexponentialSeries_particularFlowZero hr hsub hε).congr_eq fun t => by
        rw [hrep t]; dsimp [twoSidedFlowZero]; split_ifs <;> simp [hc0, hu0]

end FlowZero

/-! ### 4. Full-Spectrum Natural-Component Flow Synthesis -/

section Synthesis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Full-spectrum natural-component flow synthesis combining `spectralProductEquivX`,
`isAR1Solution_iff_components`, and Theorem 1 (`mr:thm1` `(i)–(v)`): for any $\mathrm{AR}(1)$
time series $\mathbf{x}$ with isolated finite spectrum and subexponential innovations
$\boldsymbol{\varepsilon}$, $\mathbf{x}_t = \sum_{\zeta \in \sigma(A)} \mathbf{x}_{\zeta, t}$
reconstructs $\mathbf{x}$ from its independent spectral components
$\mathbf{x}_{\zeta, t} = P_\zeta \mathbf{x}_t$, each solving the projected $\mathrm{AR}(1)$
equation on $X_\zeta$ and governed by the forward ($|\zeta| > 1$), backward ($0 < |\zeta| < 1$),
outward ($|\zeta| = 1$), or quasinilpotent ($\zeta \in \{0, \infty\}$) flow law. -/
theorem natural_component_flow_decomposition {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁)
    {x : ℤ → X} {ε : ℤ → Y} (hsol : IsAR1Solution A₀ A₁ x ε)
    (hε : IsSubexponentialSeries ε) (t₀ : ℤ) :
    (∀ t : ℤ,
      ∑ ζ : hspec.finset,
        (spectralProductEquivX hspec (x t) ζ : X) = x t) ∧
    (∀ ζ ∈ extendedSpectrum A₀ A₁,
      IsAR1Solution A₀ A₁ (fun t => specProjX A₀ A₁ ζ (x t))
        (fun t => specProjY A₀ A₁ ζ (ε t))) ∧
    (∀ ζ : ℂ, (ζ : OnePoint ℂ) ∈ extendedSpectrum A₀ A₁ →
      1 < ‖ζ‖ →
        ∃! c : X, c ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap ∧
          Tendsto (fun k : ℕ =>
            clmZpow (propagatorFinite A₀ A₁ ζ) (-(k : ℤ) - t₀) (projX A₀ A₁ ζ (x (-(k : ℤ)))))
            atTop (𝓝 c) ∧
          ∀ t : ℤ, projX A₀ A₁ ζ (x t) = particularFlowGtOne A₀ A₁ ζ ε t +
            clmZpow (propagatorFinite A₀ A₁ ζ) (-(t - t₀)) c) ∧
    (∀ ζ : ℂ, (ζ : OnePoint ℂ) ∈ extendedSpectrum A₀ A₁ →
      0 < ‖ζ‖ → ‖ζ‖ < 1 →
        ∃! c : X, c ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap ∧
          Tendsto (fun k : ℕ =>
            clmZpow (propagatorFinite A₀ A₁ ζ) ((k : ℤ) - t₀) (projX A₀ A₁ ζ (x k)))
            atTop (𝓝 c) ∧
          ∀ t : ℤ, projX A₀ A₁ ζ (x t) = particularFlowLtOne A₀ A₁ ζ ε t +
            clmZpow (propagatorFinite A₀ A₁ ζ) (-(t - t₀)) c) ∧
    (∀ ζ : ℂ, (ζ : OnePoint ℂ) ∈ extendedSpectrum A₀ A₁ →
      ‖ζ‖ = 1 →
        ∀ t : ℤ, projX A₀ A₁ ζ (x t) =
          outwardFlowUnit A₀ A₁ ζ ε t₀ (projX A₀ A₁ ζ (x t₀)) t) ∧
    ((OnePoint.infty : OnePoint ℂ) ∈ extendedSpectrum A₀ A₁ →
      let c := projXInfty A₀ A₁ (x t₀) - particularFlowInfty A₀ A₁ ε t₀
      c ∈ LinearMap.range (projXInfty A₀ A₁).toLinearMap ∧
        Tendsto (fun k : ℕ =>
          ((-1 : ℂ) ^ ((k : ℤ) + t₀)) •
            ((propagatorInfty A₀ A₁ ^ ((k : ℤ) + t₀).toNat)
              (projXInfty A₀ A₁ (x (-(k : ℤ))))))
          atTop (𝓝 c) ∧
        ∀ t : ℤ, t₀ ≤ t →
          projXInfty A₀ A₁ (x t) = particularFlowInfty A₀ A₁ ε t +
            ((-1 : ℂ) ^ (t - t₀)) • ((propagatorInfty A₀ A₁ ^ (t - t₀).toNat) c)) ∧
    (((0 : ℂ) : OnePoint ℂ) ∈ extendedSpectrum A₀ A₁ →
      let c := projX A₀ A₁ 0 (x t₀) - particularFlowZero A₀ A₁ ε t₀
      c ∈ LinearMap.range (projX A₀ A₁ 0).toLinearMap ∧
        Tendsto (fun k : ℕ =>
          ((-1 : ℂ) ^ ((k : ℤ) - t₀)) •
            ((propagatorZero A₀ A₁ ^ ((k : ℤ) - t₀).toNat) (projX A₀ A₁ 0 (x k))))
          atTop (𝓝 c) ∧
        ∀ t : ℤ, t ≤ t₀ →
          projX A₀ A₁ 0 (x t) = particularFlowZero A₀ A₁ ε t +
            ((-1 : ℂ) ^ (t₀ - t)) • ((propagatorZero A₀ A₁ ^ (t₀ - t).toNat) c)) := by
  have hcomp := (isAR1Solution_iff_components hspec x ε).mp hsol
  refine ⟨fun t => (spectralProductEquivX hspec).symm_apply_apply (x t),
    hcomp, ?_, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ hgt
    obtain ⟨r, hr, hsub⟩ := hspec.exists_punctured_ball_subset_compl ζ
    have hcomp_ζ : IsAR1Solution A₀ A₁ (fun t => projX A₀ A₁ ζ (x t))
        (fun t => projY A₀ A₁ ζ (ε t)) := hcomp (ζ : OnePoint ℂ) hζ
    exact (flowRepresentation_gt_one hr hsub hgt hε t₀).2.1
      (fun t => projX A₀ A₁ ζ (x t)) (fun t => ⟨x t, rfl⟩) hcomp_ζ
  · intro ζ hζ hpos hlt
    obtain ⟨r, hr, hsub⟩ := hspec.exists_punctured_ball_subset_compl ζ
    have hcomp_ζ : IsAR1Solution A₀ A₁ (fun t => projX A₀ A₁ ζ (x t))
        (fun t => projY A₀ A₁ ζ (ε t)) := hcomp (ζ : OnePoint ℂ) hζ
    exact (flowRepresentation_lt_one hr hsub hpos hlt hε t₀).2.1
      (fun t => projX A₀ A₁ ζ (x t)) (fun t => ⟨x t, rfl⟩) hcomp_ζ
  · intro ζ hζ hunit
    obtain ⟨r, hr, hsub⟩ := hspec.exists_punctured_ball_subset_compl ζ
    have hcomp_ζ : IsAR1Solution A₀ A₁ (fun t => projX A₀ A₁ ζ (x t))
        (fun t => projY A₀ A₁ ζ (ε t)) := hcomp (ζ : OnePoint ℂ) hζ
    exact (flowRepresentation_unit hr hsub hunit hε t₀).2
      (fun t => projX A₀ A₁ ζ (x t)) (fun t => ⟨x t, rfl⟩) hcomp_ζ
  · intro hinf
    obtain ⟨R, hR, hgt⟩ := hspec.exists_norm_gt_subset_compl
    have hsub : Metric.ball (0 : ℂ) R⁻¹ \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ := by
      rintro w ⟨hw, hw0⟩ hmem
      rw [mem_ball_zero_iff] at hw
      have hw' : w ≠ 0 := hw0
      rw [← inv_mem_finiteSpectrum_iff hw'] at hmem
      refine hgt w⁻¹ ?_ hmem
      rw [norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hw') hR).mp hw
    have hcomp_inf : IsAR1Solution A₀ A₁ (fun t => projXInfty A₀ A₁ (x t))
        (fun t => projYInfty A₀ A₁ (ε t)) := hcomp OnePoint.infty hinf
    obtain ⟨hc, hlim, _, hrep⟩ := (flowRepresentation_infty (inv_pos.mpr hR) hsub hε t₀).1
      (fun t => projXInfty A₀ A₁ (x t)) (fun t => ⟨x t, rfl⟩) hcomp_inf
    exact ⟨hc, hlim, hrep⟩
  · intro hzero
    obtain ⟨r, hr, hsub⟩ := hspec.exists_punctured_ball_subset_compl 0
    have hcomp_0 : IsAR1Solution A₀ A₁ (fun t => projX A₀ A₁ 0 (x t))
        (fun t => projY A₀ A₁ 0 (ε t)) := hcomp ((0 : ℂ) : OnePoint ℂ) hzero
    obtain ⟨hc, hlim, _, hrep⟩ := (flowRepresentation_zero hr hsub hε t₀).1
      (fun t => projX A₀ A₁ 0 (x t)) (fun t => ⟨x t, rfl⟩) hcomp_0
    exact ⟨hc, hlim, hrep⟩

end Synthesis

end Papers.arxiv_2609_17960
