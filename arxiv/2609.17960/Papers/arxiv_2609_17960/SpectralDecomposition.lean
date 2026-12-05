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

public import Papers.arxiv_2609_17960.ResolventRepresentation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Subexponential Time Series and Spectral Product Decomposition

Foundations for first-order autoregressive time series on complex Banach spaces: the
$\mathrm{AR}(1)$ equation of motion, subexponential growth characterizations, almost-sure
subexponentiality for random innovation series, unified spectral projections over
$\mathbb{C}_\infty$, closed spectral subspaces, topological direct-product equivalences, and
decoupling of $\mathrm{AR}(1)$ systems into independent spectral components (Sections 1 and 2 of
Howlett and Beare, `arXiv:2609.17960`).

## Main declarations

* `Papers.arxiv_2609_17960.IsAR1Solution`: the first-order autoregressive equation of motion
  $A_0 \mathbf{x}_t + A_1 \mathbf{x}_{t-1} = \boldsymbol{\varepsilon}_t$ for all $t \in \mathbb{Z}$.
* `Papers.arxiv_2609_17960.IsSubexponential`,
  `Papers.arxiv_2609_17960.isSubexponential_iff_forall_exp_bound`, and
  `Papers.arxiv_2609_17960.isSubexponential_iff_limsup_le_one`: subexponential growth of a
  bi-infinite Banach-space time series and its exponential-bound and root-limsup characterizations.
* `Papers.arxiv_2609_17960.ae_isSubexponential_of_tsum_lintegral_lt_top` and
  `Papers.arxiv_2609_17960.ae_isSubexponential_of_summable_integral`: almost-sure
  subexponentiality of a random innovation process under weighted moment summability.
* `Papers.arxiv_2609_17960.specProjX`, `Papers.arxiv_2609_17960.specProjY`,
  `Papers.arxiv_2609_17960.spectralSubspaceX`, `Papers.arxiv_2609_17960.spectralSubspaceY`,
  `Papers.arxiv_2609_17960.spectralProductEquivX`, and
  `Papers.arxiv_2609_17960.spectralProductEquivY`: unified extended-spectrum projections, closed
  spectral subspaces, and Banach space product equivalences
  $X \simeq_L \prod_{\zeta \in \sigma(A)} X_\zeta$ and
  $Y \simeq_L \prod_{\zeta \in \sigma(A)} Y_\zeta$.
* `Papers.arxiv_2609_17960.isAR1Solution_iff_components` and
  `Papers.arxiv_2609_17960.isSubexponential_iff_components`: canonical decoupling of
  $\mathrm{AR}(1)$ solutions and subexponentiality across the extended spectrum.

## Source correspondence

* Section 1 (`in:e1`, `in:e2`, `in:e3`, `ss:ass`): `IsAR1Solution`, `IsSubexponential`,
  `isSubexponential_iff_forall_exp_bound`, `isSubexponential_iff_limsup_le_one`,
  `ae_isSubexponential_of_tsum_lintegral_lt_top`, `isAR1Solution_iff_components`, and
  `isSubexponential_iff_components`.
* Section 2 (`mb:prpsn1`): `specProjX`, `specProjY`, `spectralSubspaceX`, `spectralSubspaceY`,
  `isClosed_spectralSubspaceX`, `isClosed_spectralSubspaceY`, `spectralProductEquivX`, and
  `spectralProductEquivY`.
-/

@[expose] public section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_2609_17960

section AR1Equation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- First-order autoregressive equation of motion
$A_0 \mathbf{x}_t + A_1 \mathbf{x}_{t-1} = \boldsymbol{\varepsilon}_t$ for all $t \in \mathbb{Z}$.
-/
def IsAR1Solution (A₀ A₁ : X →L[ℂ] Y) (x : ℤ → X) (ε : ℤ → Y) : Prop :=
  ∀ t : ℤ, A₀ (x t) + A₁ (x (t - 1)) = ε t

theorem isAR1Solution_def (A₀ A₁ : X →L[ℂ] Y) (x : ℤ → X) (ε : ℤ → Y) :
    IsAR1Solution A₀ A₁ x ε ↔ ∀ t : ℤ, A₀ (x t) + A₁ (x (t - 1)) = ε t :=
  Iff.rfl

/-- The zero time series solves the homogeneous $\mathrm{AR}(1)$ equation. -/
theorem isAR1Solution_zero (A₀ A₁ : X →L[ℂ] Y) : IsAR1Solution A₀ A₁ 0 0 := fun t => by
  simp

/-- Superposition of $\mathrm{AR}(1)$ solutions under addition. -/
theorem IsAR1Solution.add {A₀ A₁ : X →L[ℂ] Y} {x₁ x₂ : ℤ → X} {ε₁ ε₂ : ℤ → Y}
    (h₁ : IsAR1Solution A₀ A₁ x₁ ε₁) (h₂ : IsAR1Solution A₀ A₁ x₂ ε₂) :
    IsAR1Solution A₀ A₁ (x₁ + x₂) (ε₁ + ε₂) := fun t => by
  simp only [Pi.add_apply, map_add]
  calc
    A₀ (x₁ t) + A₀ (x₂ t) + (A₁ (x₁ (t - 1)) + A₁ (x₂ (t - 1)))
        = (A₀ (x₁ t) + A₁ (x₁ (t - 1))) + (A₀ (x₂ t) + A₁ (x₂ (t - 1))) := by abel
    _ = ε₁ t + ε₂ t := by rw [h₁ t, h₂ t]

/-- Difference of two $\mathrm{AR}(1)$ solutions. -/
theorem IsAR1Solution.sub {A₀ A₁ : X →L[ℂ] Y} {x₁ x₂ : ℤ → X} {ε₁ ε₂ : ℤ → Y}
    (h₁ : IsAR1Solution A₀ A₁ x₁ ε₁) (h₂ : IsAR1Solution A₀ A₁ x₂ ε₂) :
    IsAR1Solution A₀ A₁ (x₁ - x₂) (ε₁ - ε₂) := fun t => by
  simp only [Pi.sub_apply, map_sub]
  calc
    A₀ (x₁ t) - A₀ (x₂ t) + (A₁ (x₁ (t - 1)) - A₁ (x₂ (t - 1)))
        = (A₀ (x₁ t) + A₁ (x₁ (t - 1))) - (A₀ (x₂ t) + A₁ (x₂ (t - 1))) := by abel
    _ = ε₁ t - ε₂ t := by rw [h₁ t, h₂ t]

/-- Complex scalar homogeneity of $\mathrm{AR}(1)$ solutions. -/
theorem IsAR1Solution.smul {A₀ A₁ : X →L[ℂ] Y} (c : ℂ) {x : ℤ → X} {ε : ℤ → Y}
    (h : IsAR1Solution A₀ A₁ x ε) :
    IsAR1Solution A₀ A₁ (c • x) (c • ε) := fun t => by
  simp only [Pi.smul_apply, map_smul, ← smul_add, h t]

end AR1Equation

section SubexponentialSeries

variable {E : Type*} [NormedAddCommGroup E]

/-- A bi-infinite time series $\mathbf{x} : \mathbb{Z} \to E$ is subexponential if
$\sum_{t \in \mathbb{Z}} \|\mathbf{x}_t\| r^{|t|} < \infty$ for all $r \in (0, 1)$. -/
def IsSubexponential (x : ℤ → E) : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun t : ℤ => ‖x t‖ * r ^ t.natAbs)

theorem isSubexponential_def (x : ℤ → E) :
    IsSubexponential x ↔ ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun t : ℤ => ‖x t‖ * r ^ t.natAbs) :=
  Iff.rfl

private lemma summable_int_natAbs {f : ℕ → ℝ} (hf_nonneg : ∀ n : ℕ, 0 ≤ f n) (hf : Summable f) :
    Summable (fun t : ℤ => f t.natAbs) := by
  classical
  refine summable_of_sum_le (c := ∑' m : ℕ, 2 * f m) (fun t => hf_nonneg t.natAbs) fun s => ?_
  have hfib : ∑ t ∈ s, f t.natAbs =
      ∑ m ∈ s.image Int.natAbs, ∑ t ∈ s with t.natAbs = m, f t.natAbs := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
  rw [hfib]
  calc
    ∑ m ∈ s.image Int.natAbs, ∑ t ∈ s with t.natAbs = m, f t.natAbs
        ≤ ∑ m ∈ s.image Int.natAbs, 2 * f m := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hsub : (s.filter fun t : ℤ => t.natAbs = m) ⊆ {(m : ℤ), -(m : ℤ)} := by
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
            obtain ⟨_, htm⟩ := ht
            omega
          have hcard : (s.filter fun t : ℤ => t.natAbs = m).card ≤ 2 :=
            (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
          have hconst : ∑ t ∈ s with t.natAbs = m, f t.natAbs =
              ((s.filter fun t : ℤ => t.natAbs = m).card : ℝ) * f m := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Finset.mem_filter] at ht
            rw [ht.2]
          rw [hconst]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf_nonneg m)
    _ ≤ ∑' m : ℕ, 2 * f m :=
          (hf.mul_left 2).sum_le_tsum (s.image Int.natAbs) fun m _ =>
            mul_nonneg zero_le_two (hf_nonneg m)

private lemma summable_int_of_cofinite {f g : ℤ → ℝ} (hg : Summable g)
    (h_ev : ∀ᶠ t : ℤ in Filter.cofinite, f t = g t) :
    Summable f :=
  hg.congr_cofinite (h_ev.mono fun _ h => h.symm)

private lemma exists_nat_bound_of_finite {S : Set ℤ} (hS : S.Finite) :
    ∃ T : ℕ, ∀ t ∈ S, t.natAbs ≤ T := by
  refine ⟨hS.toFinset.sup Int.natAbs, fun t ht => ?_⟩
  exact Finset.le_sup (f := Int.natAbs) (hS.mem_toFinset.mpr ht)

/-- Equivalent exponential-growth characterization of subexponentiality: for every $\delta > 0$,
$\|\mathbf{x}_t\| < e^{\delta |t|}$ for all sufficiently large $|t|$. -/
theorem isSubexponential_iff_forall_exp_bound (x : ℤ → E) :
    IsSubexponential x ↔
      ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ t : ℤ, T < t.natAbs → ‖x t‖ < Real.exp (δ * (t.natAbs : ℝ)) := by
  constructor
  · intro hx δ hδ
    let r : ℝ := Real.exp (-δ)
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨Real.exp_pos (-δ), ?_⟩
      simpa [r] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
    have hlim := (hx r hr_mem).tendsto_cofinite_zero
    have hev : ∀ᶠ t : ℤ in Filter.cofinite, ‖x t‖ * r ^ t.natAbs < 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hlim 1 zero_lt_one] with t ht
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr_mem.1.le _))] at ht
      exact ht
    have hfin : {t : ℤ | ¬ (‖x t‖ * r ^ t.natAbs < 1)}.Finite := Filter.eventually_cofinite.mp hev
    obtain ⟨T, hT⟩ := exists_nat_bound_of_finite hfin
    refine ⟨T, fun t ht => ?_⟩
    have hlt1 : ‖x t‖ * r ^ t.natAbs < 1 := by
      by_contra hnot
      exact absurd (hT t hnot) (not_le.mpr ht)
    have hrpow : r ^ t.natAbs = (Real.exp (δ * (t.natAbs : ℝ)))⁻¹ := by
      dsimp [r]
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; ring
    rw [hrpow] at hlt1
    have hexp_pos : 0 < Real.exp (δ * (t.natAbs : ℝ)) := Real.exp_pos _
    calc
      ‖x t‖ = (‖x t‖ * (Real.exp (δ * (t.natAbs : ℝ)))⁻¹) * Real.exp (δ * (t.natAbs : ℝ)) := by
            rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one]
      _ < 1 * Real.exp (δ * (t.natAbs : ℝ)) :=
            mul_lt_mul_of_pos_right hlt1 hexp_pos
      _ = Real.exp (δ * (t.natAbs : ℝ)) := one_mul _
  · intro hbound r hr
    have hlog_neg : Real.log r < 0 := Real.log_neg hr.1 hr.2
    let δ : ℝ := -(Real.log r) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨T, hT⟩ := hbound δ hδ
    let q : ℝ := Real.exp (-δ)
    have hq_nonneg : 0 ≤ q := (Real.exp_pos (-δ)).le
    have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
    have hdom : Summable (fun t : ℤ => q ^ t.natAbs) :=
      summable_int_natAbs (fun n => pow_nonneg hq_nonneg n)
        (summable_geometric_of_lt_one hq_nonneg hq_lt_one)
    let g : ℤ → ℝ := fun t => if T < t.natAbs then ‖x t‖ * r ^ t.natAbs else q ^ t.natAbs
    have hg_sum : Summable g := by
      refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) hdom
      · dsimp [g]; split_ifs
        · exact mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _)
        · exact pow_nonneg hq_nonneg _
      · dsimp [g]; split_ifs with ht
        · have hle_x : ‖x t‖ ≤ Real.exp (δ * (t.natAbs : ℝ)) := (hT t ht).le
          have hr_eq : r = Real.exp (-2 * δ) := by
            have h1 : -2 * δ = Real.log r := by dsimp [δ]; ring
            rw [h1, Real.exp_log hr.1]
          calc
            ‖x t‖ * r ^ t.natAbs
                ≤ Real.exp (δ * (t.natAbs : ℝ)) * (Real.exp (-2 * δ)) ^ t.natAbs := by
                  rw [← hr_eq]
                  exact mul_le_mul_of_nonneg_right hle_x (pow_nonneg hr.1.le _)
            _ = Real.exp (δ * (t.natAbs : ℝ)) * Real.exp ((t.natAbs : ℝ) * (-2 * δ)) := by
                  rw [← Real.exp_nat_mul]
            _ = Real.exp ((t.natAbs : ℝ) * (-δ)) := by
                  rw [← Real.exp_add]; congr 1; ring
            _ = q ^ t.natAbs := by
                  dsimp [q]; rw [← Real.exp_nat_mul]
        · exact le_rfl
    refine summable_int_of_cofinite hg_sum ?_
    have hfin : {t : ℤ | ¬ (T < t.natAbs)}.Finite := by
      refine (Set.Finite.subset (Finset.finite_toSet (Finset.Icc (-(T : ℤ)) (T : ℤ))) ?_)
      intro t ht
      simp only [Set.mem_ofPred_eq, not_lt] at ht
      simp only [Finset.coe_Icc, mem_Icc]
      omega
    have hcompl : {t : ℤ | T < t.natAbs}ᶜ = {t : ℤ | ¬ (T < t.natAbs)} := rfl
    filter_upwards [Filter.mem_cofinite.mpr (hcompl ▸ hfin)] with t ht
    dsimp [g]; split_ifs; rfl

/-- Root-limsup characterization of subexponentiality:
$\limsup_{|t| \to \infty} \|\mathbf{x}_t\|^{1/|t|} \le 1$. -/
theorem isSubexponential_iff_limsup_le_one (x : ℤ → E) :
    IsSubexponential x ↔
      Filter.limsup (fun t : ℤ => ((‖x t‖ ^ (t.natAbs : ℝ)⁻¹ : ℝ) : EReal))
        (Filter.cocompact ℤ) ≤ 1 := by
  rw [isSubexponential_iff_forall_exp_bound, Filter.limsup_le_iff]
  constructor
  · intro hbound b hb
    cases b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      exact Filter.Eventually.of_forall fun t => EReal.coe_lt_top _
    | coe y =>
      have hy1 : (1 : ℝ) < y := EReal.coe_lt_coe_iff.mp hb
      have hy0 : 0 < y := zero_lt_one.trans hy1
      let δ : ℝ := Real.log y
      have hδ : 0 < δ := Real.log_pos hy1
      obtain ⟨T, hT⟩ := hbound δ hδ
      let M : ℕ := max T 1
      have hfin : {t : ℤ | t.natAbs ≤ M}.Finite := by
        refine (Set.Finite.subset (Finset.finite_toSet (Finset.Icc (-(M : ℤ)) (M : ℤ))) ?_)
        intro t ht
        simp only [Set.mem_ofPred_eq] at ht
        simp only [Finset.coe_Icc, mem_Icc]
        omega
      have hcompl : {t : ℤ | M < t.natAbs}ᶜ = {t : ℤ | t.natAbs ≤ M} := by
        ext t; simp
      rw [Filter.cocompact_eq_cofinite]
      filter_upwards [Filter.mem_cofinite.mpr (hcompl ▸ hfin)] with t ht
      have ht_T : T < t.natAbs := (le_max_left T 1).trans_lt ht
      have ht_pos : (0 : ℝ) < (t.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx_lt : ‖x t‖ < y ^ (t.natAbs : ℝ) := by
        calc
          ‖x t‖ < Real.exp (δ * (t.natAbs : ℝ)) := hT t ht_T
          _ = (Real.exp δ) ^ (t.natAbs : ℝ) := Real.exp_mul δ (t.natAbs : ℝ)
          _ = y ^ (t.natAbs : ℝ) := by dsimp [δ]; rw [Real.exp_log hy0]
      rw [EReal.coe_lt_coe_iff]
      calc
        ‖x t‖ ^ (t.natAbs : ℝ)⁻¹
            < (y ^ (t.natAbs : ℝ)) ^ (t.natAbs : ℝ)⁻¹ :=
              Real.rpow_lt_rpow (norm_nonneg _) hx_lt (inv_pos.mpr ht_pos)
        _ = y := by
              rw [← Real.rpow_mul hy0.le, mul_inv_cancel₀ ht_pos.ne', Real.rpow_one]
  · intro hlim δ hδ
    let y : ℝ := Real.exp δ
    have hy1 : (1 : ℝ) < y := Real.one_lt_exp_iff.mpr hδ
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have hev := hlim (y : EReal) (EReal.coe_lt_coe_iff.mpr hy1)
    rw [Filter.cocompact_eq_cofinite, Filter.eventually_cofinite] at hev
    obtain ⟨T₀, hT₀⟩ := exists_nat_bound_of_finite hev
    refine ⟨max T₀ 1, fun t ht => ?_⟩
    have ht_T₀ : T₀ < t.natAbs := (le_max_left T₀ 1).trans_lt ht
    have ht_pos : (0 : ℝ) < (t.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : ‖x t‖ ^ (t.natAbs : ℝ)⁻¹ < y := by
      by_contra hnot
      have hmem : t ∈ {t : ℤ | ¬ (((‖x t‖ ^ (t.natAbs : ℝ)⁻¹ : ℝ) : EReal) < (y : EReal))} := by
        simp only [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff]
        exact hnot
      exact absurd (hT₀ t hmem) (not_le.mpr ht_T₀)
    calc
      ‖x t‖ = (‖x t‖ ^ (t.natAbs : ℝ)⁻¹) ^ (t.natAbs : ℝ) := by
            rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ ht_pos.ne', Real.rpow_one]
      _ < y ^ (t.natAbs : ℝ) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt ht_pos
      _ = Real.exp (δ * (t.natAbs : ℝ)) := by
            dsimp [y]; rw [Real.exp_mul]

/-- The zero time series is subexponential. -/
theorem isSubexponential_zero : IsSubexponential (0 : ℤ → E) := fun r _ => by
  simp

/-- Pointwise sum of two subexponential time series is subexponential. -/
theorem IsSubexponential.add {x y : ℤ → E} (hx : IsSubexponential x) (hy : IsSubexponential y) :
    IsSubexponential (x + y) := fun r hr => by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) ((hx r hr).add (hy r hr))
  calc
    ‖(x + y) t‖ * r ^ t.natAbs
        ≤ (‖x t‖ + ‖y t‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr.1.le _)
    _ = ‖x t‖ * r ^ t.natAbs + ‖y t‖ * r ^ t.natAbs := add_mul _ _ _

/-- Pointwise negation of a subexponential time series is subexponential. -/
theorem IsSubexponential.neg {x : ℤ → E} (hx : IsSubexponential x) :
    IsSubexponential (-x) := fun r hr => by
  simpa using hx r hr

/-- Pointwise difference of two subexponential time series is subexponential. -/
theorem IsSubexponential.sub {x y : ℤ → E} (hx : IsSubexponential x) (hy : IsSubexponential y) :
    IsSubexponential (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- Scalar multiple of a subexponential time series is subexponential. -/
theorem IsSubexponential.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {x : ℤ → E} (hx : IsSubexponential x) :
    IsSubexponential (c • x) := fun r hr => by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) ((hx r hr).mul_left ‖c‖)
  calc
    ‖(c • x) t‖ * r ^ t.natAbs
        ≤ (‖c‖ * ‖x t‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (norm_smul_le c (x t)) (pow_nonneg hr.1.le _)
    _ = ‖c‖ * (‖x t‖ * r ^ t.natAbs) := mul_assoc _ _ _

/-- Image of a subexponential time series under a bounded linear operator is subexponential. -/
theorem IsSubexponential.comp_continuousLinearMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (T : E →L[ℂ] F) {x : ℤ → E} (hx : IsSubexponential x) :
    IsSubexponential (T ∘ x) := fun r hr => by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) ((hx r hr).mul_left ‖T‖)
  calc
    ‖(T ∘ x) t‖ * r ^ t.natAbs
        ≤ (‖T‖ * ‖x t‖) * r ^ t.natAbs :=
          mul_le_mul_of_nonneg_right (T.le_opNorm (x t)) (pow_nonneg hr.1.le _)
    _ = ‖T‖ * (‖x t‖ * r ^ t.natAbs) := mul_assoc _ _ _

/-- Time-shift invariance of subexponentiality: `t ↦ x (t + k)` is subexponential whenever `x`
is. -/
theorem IsSubexponential.shift {x : ℤ → E} (hx : IsSubexponential x) (k : ℤ) :
    IsSubexponential (fun t => x (t + k)) := fun r hr => by
  have hshift : Summable (fun t : ℤ => ‖x (t + k)‖ * r ^ (t + k).natAbs) :=
    (Equiv.addRight k).summable_iff.mpr (hx r hr)
  have hrk_pos : 0 < r ^ k.natAbs := pow_pos hr.1 k.natAbs
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => ?_) (hshift.mul_left (r ^ k.natAbs)⁻¹)
  have hpow_le : r ^ (t.natAbs + k.natAbs) ≤ r ^ (t + k).natAbs :=
    pow_le_pow_of_le_one hr.1.le hr.2.le (Int.natAbs_add_le t k)
  have hpow_le' : r ^ t.natAbs ≤ (r ^ k.natAbs)⁻¹ * r ^ (t + k).natAbs := by
    calc
      r ^ t.natAbs
          = (r ^ k.natAbs)⁻¹ * (r ^ t.natAbs * r ^ k.natAbs) := by
              rw [mul_comm (r ^ t.natAbs), ← mul_assoc, inv_mul_cancel₀ hrk_pos.ne', one_mul]
      _ = (r ^ k.natAbs)⁻¹ * r ^ (t.natAbs + k.natAbs) := by rw [pow_add]
      _ ≤ (r ^ k.natAbs)⁻¹ * r ^ (t + k).natAbs :=
            mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hrk_pos.le)
  calc
    ‖x (t + k)‖ * r ^ t.natAbs
        ≤ ‖x (t + k)‖ * ((r ^ k.natAbs)⁻¹ * r ^ (t + k).natAbs) :=
          mul_le_mul_of_nonneg_left hpow_le' (norm_nonneg _)
    _ = (r ^ k.natAbs)⁻¹ * (‖x (t + k)‖ * r ^ (t + k).natAbs) := by ring

/-- Finite sums of subexponential time series are subexponential. -/
theorem isSubexponential_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℤ → E}
    (hf : ∀ i ∈ s, IsSubexponential (f i)) :
    IsSubexponential (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isSubexponential_zero
  | @insert i s hi ih =>
    have hsum : (fun t : ℤ => ∑ j ∈ insert i s, f j t) = f i + fun t => ∑ j ∈ s, f j t := by
      ext t; simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end SubexponentialSeries

section RandomAR1

private lemma summable_of_tsum_ofReal_lt_top {f : ℤ → ℝ} (hf : ∀ t : ℤ, 0 ≤ f t)
    (htsum : (∑' t : ℤ, ENNReal.ofReal (f t)) < ⊤) :
    Summable f := by
  refine summable_of_sum_le (c := (∑' t : ℤ, ENNReal.ofReal (f t)).toReal) hf fun s => ?_
  have hsum_eq : ENNReal.ofReal (∑ t ∈ s, f t) = ∑ t ∈ s, ENNReal.ofReal (f t) :=
    ENNReal.ofReal_sum_of_nonneg fun t _ => hf t
  have hle : ENNReal.ofReal (∑ t ∈ s, f t) ≤ ∑' t : ℤ, ENNReal.ofReal (f t) := by
    rw [hsum_eq]; exact sum_le_tsum s
  exact (ENNReal.ofReal_le_iff_le_toReal htsum.ne).mp hle

/-- Almost-sure subexponentiality of a random innovation process
$\boldsymbol{\varepsilon} : \mathbb{Z} \times \Omega \to Y$ when
$\sum_{t \in \mathbb{Z}} \mathbb{E}[\|\boldsymbol{\varepsilon}_t\|] r^{|t|} < \infty$
(in the Lebesgue sense) for all $r \in (0, 1)$. -/
theorem ae_isSubexponential_of_tsum_lintegral_lt_top
    {Ω Y : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup Y] {ε : ℤ → Ω → Y}
    (hmeas : ∀ t : ℤ, AEStronglyMeasurable (ε t) μ)
    (hfin : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∑' t : ℤ, (∫⁻ ω, (‖ε t ω‖₊ : ENNReal) ∂μ) * ENNReal.ofReal (r ^ t.natAbs)) < ⊤) :
    ∀ᵐ ω ∂μ, IsSubexponential (fun t => ε t ω) := by
  let rSeq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrSeq_mem : ∀ n : ℕ, rSeq n ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    exact ⟨by dsimp [rSeq]; linarith, by dsimp [rSeq]; linarith⟩
  have hae_seq : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      Summable (fun t : ℤ => ‖ε t ω‖ * (rSeq n) ^ t.natAbs) := by
    intro n
    let r : ℝ := rSeq n
    have hr := hrSeq_mem n
    let g : ℤ → Ω → ℝ≥0∞ := fun t ω => (‖ε t ω‖₊ : ENNReal) * ENNReal.ofReal (r ^ t.natAbs)
    have hg_meas : ∀ t : ℤ, AEMeasurable (g t) μ := fun t =>
      (hmeas t).eNorm.mul_const _
    have hlint : (∫⁻ ω, ∑' t : ℤ, g t ω ∂μ) < ⊤ := by
      rw [lintegral_tsum hg_meas]
      calc
        (∑' t : ℤ, ∫⁻ ω, g t ω ∂μ)
            = ∑' t : ℤ, (∫⁻ ω, (‖ε t ω‖₊ : ENNReal) ∂μ) * ENNReal.ofReal (r ^ t.natAbs) := by
              refine tsum_congr fun t => ?_
              exact lintegral_mul_const'' _ (hmeas t).eNorm
        _ < ⊤ := hfin r hr
    have hae_lt : ∀ᵐ ω ∂μ, (∑' t : ℤ, g t ω) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hg_meas) hlint.ne
    filter_upwards [hae_lt] with ω hω
    have hEq : (fun t : ℤ => ENNReal.ofReal (‖ε t ω‖ * r ^ t.natAbs)) = fun t => g t ω := by
      ext t
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      rfl
    rw [← hEq] at hω
    exact summable_of_tsum_ofReal_lt_top
      (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _)) hω
  filter_upwards [ae_all_iff.mpr hae_seq] with ω hω r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - r))
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 - r := by
    rw [div_lt_iff₀ hn2]
    have hmul := (div_lt_iff₀ h1r).mp hn
    nlinarith
  have hr_le : r ≤ rSeq n := by dsimp [rSeq]; linarith
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _))
    (fun t => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr_le _) (norm_nonneg _))
    (hω n)

/-- Almost-sure subexponentiality of a Bochner-integrable random innovation process when
$\sum_{t \in \mathbb{Z}} \mathbb{E}[\|\boldsymbol{\varepsilon}_t\|] r^{|t|} < \infty$ for all
$r \in (0, 1)$. -/
theorem ae_isSubexponential_of_summable_integral
    {Ω Y : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup Y] {ε : ℤ → Ω → Y}
    (hint : ∀ t : ℤ, Integrable (ε t) μ)
    (hsum : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Summable (fun t : ℤ => (∫ ω, ‖ε t ω‖ ∂μ) * r ^ t.natAbs)) :
    ∀ᵐ ω ∂μ, IsSubexponential (fun t => ε t ω) := by
  refine ae_isSubexponential_of_tsum_lintegral_lt_top (fun t => (hint t).aestronglyMeasurable) ?_
  intro r hr
  have hr_nonneg : ∀ t : ℤ, 0 ≤ r ^ t.natAbs := fun t => pow_nonneg hr.1.le _
  have hEq : (fun t : ℤ => (∫⁻ ω, (‖ε t ω‖₊ : ENNReal) ∂μ) * ENNReal.ofReal (r ^ t.natAbs)) =
      fun t : ℤ => ENNReal.ofReal ((∫ ω, ‖ε t ω‖ ∂μ) * r ^ t.natAbs) := by
    ext t
    rw [ENNReal.ofReal_mul (integral_nonneg fun ω => norm_nonneg _),
      ofReal_integral_norm_eq_lintegral_eNorm (hint t)]
    rfl
  rw [hEq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun t => mul_nonneg (integral_nonneg fun ω => norm_nonneg _) (hr_nonneg t)) (hsum r hr)]
  exact ENNReal.ofReal_lt_top

end RandomAR1

section ExtendedSpectralProjections

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Unified spectral projection $P_\zeta \in \mathcal{B}(X)$ for $\zeta \in \mathbb{C}_\infty$,
combining $P_\zeta$ ($\zeta \in \mathbb{C}$) and $P_\infty$ ($\zeta = \infty$). -/
noncomputable def specProjX (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) : X →L[ℂ] X :=
  OnePoint.rec (projXInfty A₀ A₁) (projX A₀ A₁) ζ

/-- Unified spectral projection $Q_\zeta \in \mathcal{B}(Y)$ for $\zeta \in \mathbb{C}_\infty$,
combining $Q_\zeta$ ($\zeta \in \mathbb{C}$) and $Q_\infty$ ($\zeta = \infty$). -/
noncomputable def specProjY (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) : Y →L[ℂ] Y :=
  OnePoint.rec (projYInfty A₀ A₁) (projY A₀ A₁) ζ

omit [CompleteSpace X] in
theorem specProjX_def (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) :
    specProjX A₀ A₁ ζ = OnePoint.rec (projXInfty A₀ A₁) (projX A₀ A₁) ζ := rfl

omit [CompleteSpace X] in
theorem specProjY_def (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) :
    specProjY A₀ A₁ ζ = OnePoint.rec (projYInfty A₀ A₁) (projY A₀ A₁) ζ := rfl

omit [CompleteSpace X] in
@[simp]
theorem specProjX_coe (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) :
    specProjX A₀ A₁ ζ = projX A₀ A₁ ζ := rfl

omit [CompleteSpace X] in
@[simp]
theorem specProjX_infty (A₀ A₁ : X →L[ℂ] Y) :
    specProjX A₀ A₁ OnePoint.infty = projXInfty A₀ A₁ := rfl

omit [CompleteSpace X] in
@[simp]
theorem specProjY_coe (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) :
    specProjY A₀ A₁ ζ = projY A₀ A₁ ζ := rfl

omit [CompleteSpace X] in
@[simp]
theorem specProjY_infty (A₀ A₁ : X →L[ℂ] Y) :
    specProjY A₀ A₁ OnePoint.infty = projYInfty A₀ A₁ := rfl

/-- Idempotence $P_\zeta^2 = P_\zeta$ for all $\zeta \in \mathbb{C}_\infty$. -/
theorem specProjX_mul_self {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : OnePoint ℂ) :
    specProjX A₀ A₁ ζ * specProjX A₀ A₁ ζ = specProjX A₀ A₁ ζ := by
  cases ζ with
  | infty =>
    obtain ⟨r, hr, hsub⟩ := h.swap.exists_punctured_ball_subset_compl 0
    exact projXInfty_mul_self hr hsub
  | coe z =>
    obtain ⟨r, hr, hsub⟩ := h.exists_punctured_ball_subset_compl z
    exact projX_mul_self hr hsub

/-- Idempotence $Q_\zeta^2 = Q_\zeta$ for all $\zeta \in \mathbb{C}_\infty$. -/
theorem specProjY_mul_self {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : OnePoint ℂ) :
    specProjY A₀ A₁ ζ * specProjY A₀ A₁ ζ = specProjY A₀ A₁ ζ := by
  cases ζ with
  | infty =>
    obtain ⟨r, hr, hsub⟩ := h.swap.exists_punctured_ball_subset_compl 0
    exact projYInfty_mul_self hr hsub
  | coe z =>
    obtain ⟨r, hr, hsub⟩ := h.exists_punctured_ball_subset_compl z
    exact projY_mul_self hr hsub

/-- Pairwise orthogonality $P_\zeta P_\eta = 0$ for distinct $\zeta \ne \eta \in \mathbb{C}_\infty$.
-/
theorem specProjX_mul_of_ne [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) {ζ η : OnePoint ℂ} (hne : ζ ≠ η) :
    specProjX A₀ A₁ ζ * specProjX A₀ A₁ η = 0 := by
  cases ζ with
  | infty =>
    cases η with
    | infty => exact absurd rfl hne
    | coe w => exact projXInfty_mul_projX h w
  | coe z =>
    cases η with
    | infty => exact projX_mul_projXInfty h z
    | coe w => exact projX_mul_projX_of_ne h fun hzw => hne (congrArg _ hzw)

/-- Pairwise orthogonality $Q_\zeta Q_\eta = 0$ for distinct $\zeta \ne \eta \in \mathbb{C}_\infty$.
-/
theorem specProjY_mul_of_ne [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) {ζ η : OnePoint ℂ} (hne : ζ ≠ η) :
    specProjY A₀ A₁ ζ * specProjY A₀ A₁ η = 0 := by
  cases ζ with
  | infty =>
    cases η with
    | infty => exact absurd rfl hne
    | coe w => exact projYInfty_mul_projY h w
  | coe z =>
    cases η with
    | infty => exact projY_mul_projYInfty h z
    | coe w => exact projY_mul_projY_of_ne h fun hzw => hne (congrArg _ hzw)

omit [CompleteSpace X] in
private lemma finset_eq_insert_infty_of_mem [DecidableEq (OnePoint ℂ)] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (hinf : inftyMemSpectrum A₀ A₁) :
    h.finset = insert OnePoint.infty (h.finiteFinset.image ((↑) : ℂ → OnePoint ℂ)) := by
  ext ζ
  cases ζ with
  | infty =>
    simp only [HasIsolatedFiniteSpectrum.mem_finset, infty_mem_extendedSpectrum_iff,
      Finset.mem_insert, true_or, iff_true]
    exact hinf
  | coe z =>
    simp only [HasIsolatedFiniteSpectrum.mem_finset, coe_mem_extendedSpectrum_iff,
      Finset.mem_insert, OnePoint.coe_ne_infty, Finset.mem_image,
      HasIsolatedFiniteSpectrum.mem_finiteFinset, OnePoint.coe_eq_coe, exists_eq_right, false_or]

omit [CompleteSpace X] in
private lemma finset_eq_image_of_not_mem [DecidableEq (OnePoint ℂ)] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (hinf : ¬ inftyMemSpectrum A₀ A₁) :
    h.finset = h.finiteFinset.image ((↑) : ℂ → OnePoint ℂ) := by
  ext ζ
  cases ζ with
  | infty =>
    simp only [HasIsolatedFiniteSpectrum.mem_finset, infty_mem_extendedSpectrum_iff,
      Finset.mem_image, OnePoint.coe_ne_infty, and_false, exists_false, iff_false]
    exact hinf
  | coe z =>
    simp only [HasIsolatedFiniteSpectrum.mem_finset, coe_mem_extendedSpectrum_iff,
      Finset.mem_image, HasIsolatedFiniteSpectrum.mem_finiteFinset, OnePoint.coe_eq_coe,
      exists_eq_right]

private lemma projXInfty_eq_zero_of_not_mem {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (hinf : ¬ inftyMemSpectrum A₀ A₁) :
    projXInfty A₀ A₁ = 0 := by
  have h0 : (0 : ℂ) ∉ finiteSpectrum A₁ A₀ := by
    rwa [zero_mem_finiteSpectrum_swap_iff]
  have hcoeff := laurentCoeff_neg_one_eq_zero_of_not_mem h.swap h0
  have hidx : (-(0 : ℤ) - 1) = -1 := by ring
  have hdef : projXInfty A₀ A₁ = (inftyLaurentCoeff A₀ A₁ 0).comp A₀ := rfl
  rw [hdef, inftyLaurentCoeff_def, hidx, hcoeff]
  ext x; simp

private lemma projYInfty_eq_zero_of_not_mem {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (hinf : ¬ inftyMemSpectrum A₀ A₁) :
    projYInfty A₀ A₁ = 0 := by
  have h0 : (0 : ℂ) ∉ finiteSpectrum A₁ A₀ := by
    rwa [zero_mem_finiteSpectrum_swap_iff]
  have hcoeff := laurentCoeff_neg_one_eq_zero_of_not_mem h.swap h0
  have hidx : (-(0 : ℤ) - 1) = -1 := by ring
  have hdef : projYInfty A₀ A₁ = A₀.comp (inftyLaurentCoeff A₀ A₁ 0) := rfl
  rw [hdef, inftyLaurentCoeff_def, hidx, hcoeff]
  ext y; simp

/-- Partition of unity $\sum_{\zeta \in \sigma(A)} P_\zeta = I_X$ over the extended spectrum. -/
theorem sum_specProjX_eq_one [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    ∑ ζ ∈ h.finset, specProjX A₀ A₁ ζ = 1 := by
  classical
  by_cases hinf : inftyMemSpectrum A₀ A₁
  · have hnot : (OnePoint.infty : OnePoint ℂ) ∉
        h.finiteFinset.image ((↑) : ℂ → OnePoint ℂ) := by
      simp only [Finset.mem_image, OnePoint.coe_ne_infty, and_false, exists_false,
        not_false_eq_true]
    rw [finset_eq_insert_infty_of_mem h hinf, Finset.sum_insert hnot,
      Finset.sum_image (fun _ _ _ _ hzw => OnePoint.coe_injective hzw)]
    simpa [add_comm] using sum_projX_add_projXInfty h
  · rw [finset_eq_image_of_not_mem h hinf,
      Finset.sum_image (fun _ _ _ _ hzw => OnePoint.coe_injective hzw)]
    have hsum := sum_projX_add_projXInfty h
    rwa [projXInfty_eq_zero_of_not_mem h hinf, add_zero] at hsum

/-- Partition of unity $\sum_{\zeta \in \sigma(A)} Q_\zeta = I_Y$ over the extended spectrum. -/
theorem sum_specProjY_eq_one [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    ∑ ζ ∈ h.finset, specProjY A₀ A₁ ζ = 1 := by
  classical
  by_cases hinf : inftyMemSpectrum A₀ A₁
  · have hnot : (OnePoint.infty : OnePoint ℂ) ∉
        h.finiteFinset.image ((↑) : ℂ → OnePoint ℂ) := by
      simp only [Finset.mem_image, OnePoint.coe_ne_infty, and_false, exists_false,
        not_false_eq_true]
    rw [finset_eq_insert_infty_of_mem h hinf, Finset.sum_insert hnot,
      Finset.sum_image (fun _ _ _ _ hzw => OnePoint.coe_injective hzw)]
    simpa [add_comm] using sum_projY_add_projYInfty h
  · rw [finset_eq_image_of_not_mem h hinf,
      Finset.sum_image (fun _ _ _ _ hzw => OnePoint.coe_injective hzw)]
    have hsum := sum_projY_add_projYInfty h
    rwa [projYInfty_eq_zero_of_not_mem h hinf, add_zero] at hsum

/-- Intertwining relation $Q_\zeta A_0 = A_0 P_\zeta$ for all $\zeta \in \mathbb{C}_\infty$. -/
theorem specProjY_mul_A₀ [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : OnePoint ℂ) :
    (specProjY A₀ A₁ ζ).comp A₀ = A₀.comp (specProjX A₀ A₁ ζ) := by
  cases ζ with
  | infty => exact projYInfty_mul_A₀ A₀ A₁
  | coe z =>
    obtain ⟨r, hr, hsub⟩ := h.exists_punctured_ball_subset_compl z
    exact projY_mul_A₀ hr hsub

/-- Intertwining relation $Q_\zeta A_1 = A_1 P_\zeta$ for all $\zeta \in \mathbb{C}_\infty$. -/
theorem specProjY_mul_A₁ [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : OnePoint ℂ) :
    (specProjY A₀ A₁ ζ).comp A₁ = A₁.comp (specProjX A₀ A₁ ζ) := by
  cases ζ with
  | infty =>
    obtain ⟨r, hr, hsub⟩ := h.swap.exists_punctured_ball_subset_compl 0
    exact projYInfty_mul_A₁ hr hsub
  | coe z => exact projY_mul_A₁ A₀ A₁ z

/-- The spectral subspace $X_\zeta = P_\zeta(X) \subset X$ associated with
$\zeta \in \mathbb{C}_\infty$. -/
noncomputable def spectralSubspaceX (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) : Submodule ℂ X :=
  LinearMap.range (specProjX A₀ A₁ ζ).toLinearMap

/-- The spectral subspace $Y_\zeta = Q_\zeta(Y) \subset Y$ associated with
$\zeta \in \mathbb{C}_\infty$. -/
noncomputable def spectralSubspaceY (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) : Submodule ℂ Y :=
  LinearMap.range (specProjY A₀ A₁ ζ).toLinearMap

omit [CompleteSpace X] in
theorem spectralSubspaceX_def (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) :
    spectralSubspaceX A₀ A₁ ζ = LinearMap.range (specProjX A₀ A₁ ζ).toLinearMap := rfl

omit [CompleteSpace X] in
theorem spectralSubspaceY_def (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) :
    spectralSubspaceY A₀ A₁ ζ = LinearMap.range (specProjY A₀ A₁ ζ).toLinearMap := rfl

omit [CompleteSpace X] in
theorem specProjX_mem_spectralSubspaceX (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) (x : X) :
    specProjX A₀ A₁ ζ x ∈ spectralSubspaceX A₀ A₁ ζ :=
  ⟨x, rfl⟩

omit [CompleteSpace X] in
theorem specProjY_mem_spectralSubspaceY (A₀ A₁ : X →L[ℂ] Y) (ζ : OnePoint ℂ) (y : Y) :
    specProjY A₀ A₁ ζ y ∈ spectralSubspaceY A₀ A₁ ζ :=
  ⟨y, rfl⟩

theorem mem_spectralSubspaceX_iff {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) {ζ : OnePoint ℂ} {x : X} :
    x ∈ spectralSubspaceX A₀ A₁ ζ ↔ specProjX A₀ A₁ ζ x = x := by
  refine ⟨?_, fun hx => ⟨x, hx⟩⟩
  rintro ⟨u, rfl⟩
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (specProjX_mul_self h ζ) u

theorem mem_spectralSubspaceY_iff {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) {ζ : OnePoint ℂ} {y : Y} :
    y ∈ spectralSubspaceY A₀ A₁ ζ ↔ specProjY A₀ A₁ ζ y = y := by
  refine ⟨?_, fun hy => ⟨y, hy⟩⟩
  rintro ⟨v, rfl⟩
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (specProjY_mul_self h ζ) v

/-- Each spectral subspace $X_\zeta = P_\zeta(X)$ is closed in $X$ (hence a Banach subspace). -/
theorem isClosed_spectralSubspaceX {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : OnePoint ℂ) :
    IsClosed (spectralSubspaceX A₀ A₁ ζ : Set X) := by
  have heq : (spectralSubspaceX A₀ A₁ ζ : Set X) =
      (fun x : X => specProjX A₀ A₁ ζ x - x) ⁻¹' {0} := by
    ext x
    simp [mem_spectralSubspaceX_iff h, sub_eq_zero]
  rw [heq]
  exact isClosed_singleton.preimage ((specProjX A₀ A₁ ζ).continuous.sub continuous_id)

/-- Each spectral subspace $Y_\zeta = Q_\zeta(Y)$ is closed in $Y$ (hence a Banach subspace). -/
theorem isClosed_spectralSubspaceY {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : OnePoint ℂ) :
    IsClosed (spectralSubspaceY A₀ A₁ ζ : Set Y) := by
  have heq : (spectralSubspaceY A₀ A₁ ζ : Set Y) =
      (fun y : Y => specProjY A₀ A₁ ζ y - y) ⁻¹' {0} := by
    ext y
    simp [mem_spectralSubspaceY_iff h, sub_eq_zero]
  rw [heq]
  exact isClosed_singleton.preimage ((specProjY A₀ A₁ ζ).continuous.sub continuous_id)

/-- Canonical Banach space isomorphism
$\Phi_X : X \xrightarrow{\sim} \prod_{\zeta \in \sigma(A)} X_\zeta$,
sending $\mathbf{x} \mapsto (P_\zeta \mathbf{x})_{\zeta \in \sigma(A)}$ with inverse
$(\mathbf{x}_\zeta)_{\zeta \in \sigma(A)} \mapsto \sum_{\zeta \in \sigma(A)} \mathbf{x}_\zeta$. -/
noncomputable def spectralProductEquivX [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    X ≃L[ℂ] (∀ ζ : h.finset, spectralSubspaceX A₀ A₁ ζ.1) where
  toFun x ζ := ⟨specProjX A₀ A₁ ζ.1 x, specProjX_mem_spectralSubspaceX A₀ A₁ ζ.1 x⟩
  map_add' x₁ x₂ := by ext ζ; simp
  map_smul' c x := by ext ζ; simp
  invFun u := ∑ ζ : h.finset, (u ζ : X)
  left_inv x := by
    have hsum := DFunLike.congr_fun (sum_specProjX_eq_one h) x
    simp only [sum_apply, one_apply_eq_self] at hsum
    exact (Finset.sum_coe_sort h.finset (fun ζ => specProjX A₀ A₁ ζ x)).trans hsum
  right_inv u := by
    ext η
    simp only [map_sum]
    rw [Finset.sum_eq_single η]
    · exact (mem_spectralSubspaceX_iff h).mp (u η).2
    · intro ζ _ hne
      obtain ⟨w, hw⟩ := (u ζ).2
      rw [← hw]
      have horth := DFunLike.congr_fun
        (specProjX_mul_of_ne h (Subtype.coe_ne_coe.mpr hne.symm)) w
      simpa [mul_apply_eq_comp] using horth
    · intro hnot
      exact absurd (Finset.mem_univ η) hnot
  continuous_toFun :=
    continuous_pi fun ζ => (specProjX A₀ A₁ ζ.1).continuous.subtype_mk _
  continuous_invFun := by
    classical
    induction (Finset.univ : Finset h.finset) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert ζ s hζ ih =>
      simp_rw [Finset.sum_insert hζ]
      exact (continuous_subtype_val.comp (continuous_apply ζ)).add ih

@[simp]
theorem spectralProductEquivX_apply [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (x : X) (ζ : h.finset) :
    spectralProductEquivX h x ζ =
      ⟨specProjX A₀ A₁ ζ.1 x, specProjX_mem_spectralSubspaceX A₀ A₁ ζ.1 x⟩ :=
  rfl

@[simp]
theorem spectralProductEquivX_symm_apply [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁)
    (u : ∀ ζ : h.finset, spectralSubspaceX A₀ A₁ ζ.1) :
    (spectralProductEquivX h).symm u = ∑ ζ : h.finset, (u ζ : X) :=
  rfl

/-- Canonical Banach space isomorphism
$\Phi_Y : Y \xrightarrow{\sim} \prod_{\zeta \in \sigma(A)} Y_\zeta$,
sending $\mathbf{y} \mapsto (Q_\zeta \mathbf{y})_{\zeta \in \sigma(A)}$ with inverse
$(\mathbf{y}_\zeta)_{\zeta \in \sigma(A)} \mapsto \sum_{\zeta \in \sigma(A)} \mathbf{y}_\zeta$. -/
noncomputable def spectralProductEquivY [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    Y ≃L[ℂ] (∀ ζ : h.finset, spectralSubspaceY A₀ A₁ ζ.1) where
  toFun y ζ := ⟨specProjY A₀ A₁ ζ.1 y, specProjY_mem_spectralSubspaceY A₀ A₁ ζ.1 y⟩
  map_add' y₁ y₂ := by ext ζ; simp
  map_smul' c y := by ext ζ; simp
  invFun v := ∑ ζ : h.finset, (v ζ : Y)
  left_inv y := by
    have hsum := DFunLike.congr_fun (sum_specProjY_eq_one h) y
    simp only [sum_apply, one_apply_eq_self] at hsum
    exact (Finset.sum_coe_sort h.finset (fun ζ => specProjY A₀ A₁ ζ y)).trans hsum
  right_inv v := by
    ext η
    simp only [map_sum]
    rw [Finset.sum_eq_single η]
    · exact (mem_spectralSubspaceY_iff h).mp (v η).2
    · intro ζ _ hne
      obtain ⟨w, hw⟩ := (v ζ).2
      rw [← hw]
      have horth := DFunLike.congr_fun
        (specProjY_mul_of_ne h (Subtype.coe_ne_coe.mpr hne.symm)) w
      simpa [mul_apply_eq_comp] using horth
    · intro hnot
      exact absurd (Finset.mem_univ η) hnot
  continuous_toFun :=
    continuous_pi fun ζ => (specProjY A₀ A₁ ζ.1).continuous.subtype_mk _
  continuous_invFun := by
    classical
    induction (Finset.univ : Finset h.finset) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert ζ s hζ ih =>
      simp_rw [Finset.sum_insert hζ]
      exact (continuous_subtype_val.comp (continuous_apply ζ)).add ih

@[simp]
theorem spectralProductEquivY_apply [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (y : Y) (ζ : h.finset) :
    spectralProductEquivY h y ζ =
      ⟨specProjY A₀ A₁ ζ.1 y, specProjY_mem_spectralSubspaceY A₀ A₁ ζ.1 y⟩ :=
  rfl

@[simp]
theorem spectralProductEquivY_symm_apply [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁)
    (v : ∀ ζ : h.finset, spectralSubspaceY A₀ A₁ ζ.1) :
    (spectralProductEquivY h).symm v = ∑ ζ : h.finset, (v ζ : Y) :=
  rfl

/-- Canonical decoupling of the $\mathrm{AR}(1)$ equation of motion into independent spectral
components: $\mathbf{x}$ solves
$A_0 \mathbf{x}_t + A_1 \mathbf{x}_{t-1} = \boldsymbol{\varepsilon}_t$
if and only if each spectral projection $\mathbf{x}_\zeta = P_\zeta \mathbf{x}$ solves
$A_0 \mathbf{x}_{\zeta, t} + A_1 \mathbf{x}_{\zeta, t-1} = Q_\zeta \boldsymbol{\varepsilon}_t$
for every $\zeta \in \sigma(A)$. -/
theorem isAR1Solution_iff_components [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (x : ℤ → X) (ε : ℤ → Y) :
    IsAR1Solution A₀ A₁ x ε ↔
      ∀ ζ ∈ extendedSpectrum A₀ A₁,
        IsAR1Solution A₀ A₁ (fun t => specProjX A₀ A₁ ζ (x t))
          (fun t => specProjY A₀ A₁ ζ (ε t)) := by
  constructor
  · intro hx ζ _ t
    have h0 := DFunLike.congr_fun (specProjY_mul_A₀ h ζ) (x t)
    have h1 := DFunLike.congr_fun (specProjY_mul_A₁ h ζ) (x (t - 1))
    simp only [ContinuousLinearMap.comp_apply] at h0 h1
    rw [← h0, ← h1, ← map_add, hx t]
  · intro hcomp t
    have hx_sum : x t = ∑ ζ ∈ h.finset, specProjX A₀ A₁ ζ (x t) := by
      simpa using (DFunLike.congr_fun (sum_specProjX_eq_one h) (x t)).symm
    have hx1_sum : x (t - 1) = ∑ ζ ∈ h.finset, specProjX A₀ A₁ ζ (x (t - 1)) := by
      simpa using (DFunLike.congr_fun (sum_specProjX_eq_one h) (x (t - 1))).symm
    have hε_sum : ε t = ∑ ζ ∈ h.finset, specProjY A₀ A₁ ζ (ε t) := by
      simpa using (DFunLike.congr_fun (sum_specProjY_eq_one h) (ε t)).symm
    rw [hx_sum, hx1_sum, hε_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ζ hζ => ?_
    exact hcomp ζ (h.mem_finset.mp hζ) t

/-- Subexponentiality of a time series $\mathbf{x} : \mathbb{Z} \to X$ is equivalent to
subexponentiality of each of its spectral components $\mathbf{x}_\zeta = P_\zeta \mathbf{x}$ for
$\zeta \in \sigma(A)$. -/
theorem isSubexponential_iff_components [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (h : HasIsolatedFiniteSpectrum A₀ A₁) (x : ℤ → X) :
    IsSubexponential x ↔
      ∀ ζ ∈ extendedSpectrum A₀ A₁, IsSubexponential (fun t => specProjX A₀ A₁ ζ (x t)) := by
  constructor
  · intro hx ζ _
    exact hx.comp_continuousLinearMap (specProjX A₀ A₁ ζ)
  · intro hcomp
    have hx_eq : x = fun t : ℤ => ∑ ζ ∈ h.finset, specProjX A₀ A₁ ζ (x t) := by
      ext t
      simpa using (DFunLike.congr_fun (sum_specProjX_eq_one h) (x t)).symm
    rw [hx_eq]
    exact isSubexponential_finset_sum h.finset fun ζ hζ => hcomp ζ (h.mem_finset.mp hζ)

end ExtendedSpectralProjections

end Papers.arxiv_2609_17960
