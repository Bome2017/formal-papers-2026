module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.CrossDerivative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hessian Continuity and Joint Fréchet Differentiability (Sections 3.1, 3.4)

Proves continuity of all four blocks of the full Hessian `H(c, b)` at `(cStar, bStar)` and
assembles the joint Fréchet derivatives of `∇_c F` and `∇_b F` under coefficient regularity
(`a ∈ C¹([0, 1])`, `r₁, r₂, f ∈ C([0, 1])`) and strict interior breakpoints `bStar`
(`Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1`):

* `continuousAt_hessian11`, `continuousAt_hessian12`, `continuousAt_hessian21`,
  `continuousAt_hessian22`: continuity of the Hessian blocks at `(cStar, bStar)`.
* `hasFDerivAt_gradC`, `hasFDerivAt_gradB`: joint Fréchet differentiability of `∇_c F` and
  `∇_b F` at `(cStar, bStar)` used in Theorems 3.1 and 3.2.

## Source correspondence

`main.tex` (Sections 3.1 and 3.4, lines 479–547, 824–888):
`\label{hessianc}`,
`\label{thmDR}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitHcont :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg

private lemma ii_congr_eq {g h : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (hgh : ∀ x, g x = h x) : IntervalIntegrable h volume a b := by
  rwa [show h = g from funext fun x ↦ (hgh x).symm]

private lemma memLp_top_congr {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hgh : ∀ x, g x = h x) :
    MemLp h ⊤ μ₀ := by
  rwa [show h = g from funext fun x ↦ (hgh x).symm]

private lemma continuousAt_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} {x₀ : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simpa using continuousAt_const)
    fun a s ha ih hf ↦ ?_
  convert (hf a (Finset.mem_insert_self a s)).add
    (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
  ext x
  exact Finset.sum_insert ha

private lemma memLp_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    MemLp (fun x ↦ g x * h x) ⊤ μ₀ := by
  refine MemLp.of_bound (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (‖hg.toLp g‖ * ‖hh.toLp h‖) ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g),
    Lp.ae_norm_le_norm_top (hh.toLp h)] with x hgx hhx hg_le hh_le
  rw [hgx, Real.norm_eq_abs] at hg_le; rw [hhx, Real.norm_eq_abs] at hh_le
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hg_le hh_le (abs_nonneg _) (norm_nonneg _)

private lemma memLp_top_pow {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) :
    ∀ k : ℕ, MemLp (fun x ↦ g x ^ k) ⊤ μ₀
  | 0 => by simpa only [pow_zero] using memLp_const (1 : ℝ)
  | k + 1 => by simpa only [pow_succ'] using memLp_top_mul hg (memLp_top_pow hg k)

private lemma continuous_memLp_top {g : ℝ → ℝ} (hg : Continuous g) : MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C <| (ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦ hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma continuousOn_memLp_top {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm
  exact MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc |>.mono_measure
    (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)) C <|
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
      hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma ii_val_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 :=
  ii_Ioo ((memLp_top_mul hg hh).integrable le_top)

/-! ### 1. Uniform Lipschitz Estimates and Continuity of Hessian Blocks -/

private lemma reluExpansion_bound_and_lip {n : ℕ} (α : ℝ)
    (cStar : Fin (n + 1) → ℝ) (bStar : Fin n → ℝ) :
    ∃ M_u L_u : ℝ, 0 ≤ M_u ∧ 0 ≤ L_u ∧
      ∀ (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ),
        ‖c - cStar‖ ≤ 1 → ‖b - bStar‖ ≤ 1 →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x| ≤ M_u ∧
          |FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x -
            FreeKnotSpline.reluExpansion (mkKnotVec bStar) (mkCoeffVec α cStar) x| ≤
            L_u * ‖(c, b) - (cStar, bStar)‖ := by
  let C_sum := ∑ i : Fin (n + 1), (|cStar i| + 1)
  let K_sum := ∑ i : Fin (n + 1), (|mkKnotVec bStar i.castSucc| + 1)
  let M_u := |α| + C_sum * (1 + K_sum)
  let L_u := C_sum + (n + 1 : ℝ) * (1 + K_sum)
  refine ⟨M_u, L_u, by dsimp only [M_u, C_sum, K_sum]; positivity,
    by dsimp only [L_u, C_sum, K_sum]; positivity, fun c b hc hb x hx ↦ ?_⟩
  have hci : ∀ i : Fin (n + 1), |c i| ≤ |cStar i| + 1 := fun i ↦ by
    have h1 := norm_le_pi_norm (c - cStar) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    linarith [abs_sub_abs_le_abs_sub (c i) (cStar i)]
  have hki : ∀ i : Fin (n + 1),
      |mkKnotVec b i.castSucc - mkKnotVec bStar i.castSucc| ≤ ‖b - bStar‖ := fun i ↦ by
    obtain rfl | ⟨m, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp [norm_nonneg]
    · rw [← Fin.succ_castSucc, mkKnotVec_interior, mkKnotVec_interior, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (b - bStar) m
  have hki_abs : ∀ i : Fin (n + 1), |mkKnotVec b i.castSucc| ≤ |mkKnotVec bStar i.castSucc| + 1 :=
    fun i ↦ by
      have h1 := (hki i).trans hb
      linarith [abs_sub_abs_le_abs_sub (mkKnotVec b i.castSucc) (mkKnotVec bStar i.castSucc)]
  have hrel_bd : ∀ i : Fin (n + 1),
      |FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)| ≤ 1 + K_sum := fun i ↦ by
    rw [FreeKnotSpline.relu_def, abs_of_nonneg (le_max_left _ _)]
    have hle1 : x - mkKnotVec b i.castSucc ≤ |x| + |mkKnotVec b i.castSucc| := by
      linarith [le_abs_self x, neg_abs_le (mkKnotVec b i.castSucc)]
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hk_single : |mkKnotVec bStar i.castSucc| + 1 ≤ K_sum :=
      Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ |mkKnotVec bStar j.castSucc| + 1)
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
    exact max_le (by positivity) (by linarith [hki_abs i])
  have hrelStar_bd : ∀ i : Fin (n + 1),
      |FreeKnotSpline.relu (x - mkKnotVec bStar i.castSucc)| ≤ 1 + K_sum := fun i ↦ by
    rw [FreeKnotSpline.relu_def, abs_of_nonneg (le_max_left _ _)]
    have hle1 : x - mkKnotVec bStar i.castSucc ≤ |x| + |mkKnotVec bStar i.castSucc| := by
      linarith [le_abs_self x, neg_abs_le (mkKnotVec bStar i.castSucc)]
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hk_single : |mkKnotVec bStar i.castSucc| + 1 ≤ K_sum :=
      Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ |mkKnotVec bStar j.castSucc| + 1)
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
    exact max_le (by positivity) (by linarith)
  have hrel_lip : ∀ i : Fin (n + 1),
      |FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) -
        FreeKnotSpline.relu (x - mkKnotVec bStar i.castSucc)| ≤ ‖b - bStar‖ := fun i ↦ by
    rw [FreeKnotSpline.relu_def, FreeKnotSpline.relu_def, max_comm (0 : ℝ), max_comm (0 : ℝ)]
    calc |max (x - mkKnotVec b i.castSucc) 0 - max (x - mkKnotVec bStar i.castSucc) 0|
        ≤ |(x - mkKnotVec b i.castSucc) - (x - mkKnotVec bStar i.castSucc)| :=
          abs_max_sub_max_le_abs _ _ _
      _ = |mkKnotVec b i.castSucc - mkKnotVec bStar i.castSucc| := by
          rw [abs_sub_comm]; congr 1; ring
      _ ≤ ‖b - bStar‖ := hki i
  refine ⟨?_, ?_⟩
  · rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero]
    calc |α + ∑ i : Fin (n + 1),
          mkCoeffVec α c i.succ * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)|
        ≤ |α| + ∑ i : Fin (n + 1),
          |c i| * |FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)| := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [mkCoeffVec_succ, abs_mul]
      _ ≤ |α| + ∑ i : Fin (n + 1), (|cStar i| + 1) * (1 + K_sum) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
          exact mul_le_mul (hci i) (hrel_bd i) (abs_nonneg _) (by positivity)
      _ = M_u := by rw [← Finset.sum_mul]
  · rw [FreeKnotSpline.reluExpansion_eq_add_sum, FreeKnotSpline.reluExpansion_eq_add_sum,
      mkCoeffVec_zero, mkCoeffVec_zero, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin (n + 1),
          (mkCoeffVec α c i.succ * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) -
            mkCoeffVec α cStar i.succ * FreeKnotSpline.relu (x - mkKnotVec bStar i.castSucc))|
        ≤ ∑ i : Fin (n + 1),
          (|c i| * |FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) -
            FreeKnotSpline.relu (x - mkKnotVec bStar i.castSucc)| +
            |c i - cStar i| * |FreeKnotSpline.relu (x - mkKnotVec bStar i.castSucc)|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [mkCoeffVec_succ, mkCoeffVec_succ,
            show c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) -
              cStar i * FreeKnotSpline.relu (x - mkKnotVec bStar i.castSucc) =
              c i * (FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) -
                FreeKnotSpline.relu (x - mkKnotVec bStar i.castSucc)) +
              (c i - cStar i) * FreeKnotSpline.relu (x - mkKnotVec bStar i.castSucc) by ring]
          exact (abs_add_le _ _).trans (by simp only [abs_mul, le_refl])
      _ ≤ ∑ i : Fin (n + 1),
          ((|cStar i| + 1) * ‖(c, b) - (cStar, bStar)‖ +
            ‖(c, b) - (cStar, bStar)‖ * (1 + K_sum)) := by
          refine Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
          · exact mul_le_mul (hci i) ((hrel_lip i).trans (le_max_right _ _))
              (abs_nonneg _) (by positivity)
          · have hci_diff : |c i - cStar i| ≤ ‖(c, b) - (cStar, bStar)‖ := by
              rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (c - cStar) i).trans (le_max_left _ _)
            exact mul_le_mul hci_diff (hrelStar_bd i) (abs_nonneg _) (norm_nonneg _)
      _ = L_u * ‖(c, b) - (cStar, bStar)‖ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          dsimp only [L_u, C_sum]; ring

private lemma hessianWeight_bound_and_lip {n : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (α : ℝ) (cStar : Fin (n + 1) → ℝ) (bStar : Fin n → ℝ) :
    ∃ M_w L_w : ℝ, 0 ≤ M_w ∧ 0 ≤ L_w ∧
      ∀ (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ),
        ‖c - cStar‖ ≤ 1 → ‖b - bStar‖ ≤ 1 →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |hessianWeight r₁ r₂ α c b x| ≤ M_w ∧
          |hessianWeight r₁ r₂ α c b x - hessianWeight r₁ r₂ α cStar bStar x| ≤
            L_w * ‖(c, b) - (cStar, bStar)‖ := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.bddAbove_image hr₁.norm
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.bddAbove_image hr₂.norm
  let B₁ := max C₁ 0
  let B₂ := max C₂ 0
  obtain ⟨M_u, L_u, hMu, hLu, hu⟩ := reluExpansion_bound_and_lip α cStar bStar
  let M_w := 3 * B₁ * M_u ^ 2 + B₂
  let L_w := 6 * B₁ * M_u * L_u
  refine ⟨M_w, L_w, by dsimp only [M_w]; positivity, by dsimp only [L_w]; positivity,
    fun c b hc hb x hx ↦ ?_⟩
  have hr1_x : |r₁ x| ≤ B₁ := (hC₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hr2_x : |r₂ x| ≤ B₂ := (hC₂ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨hu_bd, hu_lip⟩ := hu c b hc hb x hx
  have huStar_bd := (hu cStar bStar (by simp) (by simp) x hx).1
  refine ⟨?_, ?_⟩
  · rw [hessianWeight_apply]
    calc |3 * r₁ x * (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2 + r₂ x|
        ≤ 3 * |r₁ x| * |FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x| ^ 2 +
            |r₂ x| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          simp [abs_mul, abs_pow]
      _ ≤ M_w := by dsimp only [M_w]; gcongr
  · rw [hessianWeight_apply, hessianWeight_apply]
    let u := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x
    let uStar := FreeKnotSpline.reluExpansion (mkKnotVec bStar) (mkCoeffVec α cStar) x
    have hdiff : (3 * r₁ x * u ^ 2 + r₂ x) - (3 * r₁ x * uStar ^ 2 + r₂ x) =
        3 * r₁ x * (u + uStar) * (u - uStar) := by ring
    rw [hdiff, abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]
    have hsum_bd : |u + uStar| ≤ 2 * M_u :=
      (abs_add_le u uStar).trans (by linarith [hu_bd, huStar_bd])
    calc 3 * |r₁ x| * |u + uStar| * |u - uStar|
        ≤ 3 * B₁ * (2 * M_u) * (L_u * ‖(c, b) - (cStar, bStar)‖) := by gcongr
      _ = L_w * ‖(c, b) - (cStar, bStar)‖ := by dsimp only [L_w]; ring

private lemma reactionHat_bound_and_lip {n : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (α : ℝ) (cStar : Fin (n + 1) → ℝ) (bStar : Fin n → ℝ) :
    ∃ M_r L_r : ℝ, 0 ≤ M_r ∧ 0 ≤ L_r ∧
      ∀ (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ),
        ‖c - cStar‖ ≤ 1 → ‖b - bStar‖ ≤ 1 →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x| ≤ M_r ∧
          |reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x -
            reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec bStar) (mkCoeffVec α cStar)) x| ≤
            L_r * ‖(c, b) - (cStar, bStar)‖ := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.bddAbove_image hr₁.norm
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.bddAbove_image hr₂.norm
  let B₁ := max C₁ 0
  let B₂ := max C₂ 0
  obtain ⟨M_u, L_u, hMu, hLu, hu⟩ := reluExpansion_bound_and_lip α cStar bStar
  let M_r := B₁ * M_u ^ 3 + B₂ * M_u
  let L_r := (3 * B₁ * M_u ^ 2 + B₂) * L_u
  refine ⟨M_r, L_r, by dsimp only [M_r]; positivity, by dsimp only [L_r]; positivity,
    fun c b hc hb x hx ↦ ?_⟩
  have hr1_x : |r₁ x| ≤ B₁ := (hC₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hr2_x : |r₂ x| ≤ B₂ := (hC₂ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨hu_bd, hu_lip⟩ := hu c b hc hb x hx
  have huStar_bd := (hu cStar bStar (by simp) (by simp) x hx).1
  refine ⟨?_, ?_⟩
  · rw [reactionHat_apply]
    calc |r₁ x * (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 3 +
            r₂ x * FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x|
        ≤ |r₁ x| * |FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x| ^ 3 +
            |r₂ x| * |FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> simp [abs_mul, abs_pow]
      _ ≤ M_r := by dsimp only [M_r]; gcongr
  · rw [reactionHat_apply, reactionHat_apply]
    let u := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x
    let uStar := FreeKnotSpline.reluExpansion (mkKnotVec bStar) (mkCoeffVec α cStar) x
    have hdiff : (r₁ x * u ^ 3 + r₂ x * u) - (r₁ x * uStar ^ 3 + r₂ x * uStar) =
        (r₁ x * (u ^ 2 + u * uStar + uStar ^ 2) + r₂ x) * (u - uStar) := by ring
    rw [hdiff, abs_mul]
    have hquad : |r₁ x * (u ^ 2 + u * uStar + uStar ^ 2) + r₂ x| ≤ 3 * B₁ * M_u ^ 2 + B₂ := by
      have h1 : |u ^ 2 + u * uStar + uStar ^ 2| ≤ 3 * M_u ^ 2 := by
        calc |u ^ 2 + u * uStar + uStar ^ 2|
            ≤ |u ^ 2 + u * uStar| + |uStar ^ 2| := abs_add_le _ _
          _ ≤ |u| ^ 2 + |u| * |uStar| + |uStar| ^ 2 := by
              linarith [abs_add_le (u ^ 2) (u * uStar), abs_pow u 2,
                abs_mul u uStar, abs_pow uStar 2]
          _ ≤ M_u ^ 2 + M_u * M_u + M_u ^ 2 := by gcongr
          _ = 3 * M_u ^ 2 := by ring
      calc |r₁ x * (u ^ 2 + u * uStar + uStar ^ 2) + r₂ x|
          ≤ |r₁ x| * |u ^ 2 + u * uStar + uStar ^ 2| + |r₂ x| := by
            linarith [abs_add_le (r₁ x * (u ^ 2 + u * uStar + uStar ^ 2)) (r₂ x),
              abs_mul (r₁ x) (u ^ 2 + u * uStar + uStar ^ 2)]
        _ ≤ B₁ * (3 * M_u ^ 2) + B₂ := by gcongr
        _ = 3 * B₁ * M_u ^ 2 + B₂ := by ring
    calc |r₁ x * (u ^ 2 + u * uStar + uStar ^ 2) + r₂ x| * |u - uStar|
        ≤ (3 * B₁ * M_u ^ 2 + B₂) * (L_u * ‖(c, b) - (cStar, bStar)‖) := by gcongr
      _ = L_r * ‖(c, b) - (cStar, bStar)‖ := by dsimp only [L_r]; ring

private lemma continuousAt_integral_upper_param {Y : Type*} [SeminormedAddCommGroup Y]
    {g : Y → ℝ → ℝ} {s : Y → ℝ} {y₀ : Y} {M_g L_g : ℝ}
    (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hg_ii : ∀ y, IntervalIntegrable (g y) volume 0 1)
    (hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g y₀ t| ≤ M_g)
    (hg_lip : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g y t - g y₀ t| ≤ L_g * ‖y - y₀‖)
    (hs_cont : ContinuousAt s y₀)
    (hs_ev : ∀ᶠ y in 𝓝 y₀, s y ∈ Set.Icc (0 : ℝ) 1)
    (hs0 : s y₀ ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun y ↦ ∫ t in (s y)..1, g y t) y₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K := L_g + M_g + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨δ₁, hδ₁, hball_s⟩ := Metric.continuousAt_iff.mp hs_cont (ε / K) (div_pos hε hK)
  obtain ⟨δ₂, hδ₂, hball_ev⟩ := Metric.mem_nhds_iff.mp (hg_lip.and hs_ev)
  let δ := min (min δ₁ δ₂) (ε / K)
  refine ⟨δ, lt_min (lt_min hδ₁ hδ₂) (div_pos hε hK), fun {y} hy ↦ ?_⟩
  have hy1 : dist y y₀ < δ₁ := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hy2 : dist y y₀ < δ₂ := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hy_norm : ‖y - y₀‖ < ε / K := by
    rw [← dist_eq_norm]; exact hy.trans_le (min_le_right _ _)
  obtain ⟨hglip_y, hsy⟩ := hball_ev hy2
  have hs_dist : |s y - s y₀| < ε / K := by simpa [Real.dist_eq] using hball_s hy1
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hg_ii y₀).mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le hsy.1 hsy.2) (Set.mem_uIcc_of_le hs0.1 hs0.2)))
    ((hg_ii y₀).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hs0.1 hs0.2)))
  have hdiff_eq : (∫ t in (s y)..1, g y t) - (∫ t in (s y₀)..1, g y₀ t) =
      (∫ t in (s y)..1, (g y t - g y₀ t)) + (∫ t in (s y)..(s y₀), g y₀ t) := by
    rw [intervalIntegral.integral_sub
      ((hg_ii y).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hsy.1 hsy.2)))
      ((hg_ii y₀).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hsy.1 hsy.2))),
      ← hadj]
    ring
  have hterm1 : |∫ t in (s y)..1, (g y t - g y₀ t)| ≤ L_g * ‖y - y₀‖ := by
    rw [← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := L_g * ‖y - y₀‖)
      (a := s y) (b := 1) (f := fun t ↦ g y t - g y₀ t) fun t ht ↦ by
        rw [Set.uIoc_of_le hsy.2] at ht
        rw [Real.norm_eq_abs]
        exact hglip_y t ⟨hsy.1.trans ht.1.le, ht.2⟩
    refine hnorm.trans ?_
    have hlen : |1 - s y| ≤ 1 := abs_le.mpr ⟨by linarith [hsy.2], by linarith [hsy.1]⟩
    calc (L_g * ‖y - y₀‖) * |1 - s y| ≤ (L_g * ‖y - y₀‖) * 1 := by gcongr
      _ = L_g * ‖y - y₀‖ := mul_one _
  have hterm2 : |∫ t in (s y)..(s y₀), g y₀ t| ≤ M_g * |s y - s y₀| := by
    rw [← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_g)
      (a := s y) (b := s y₀) (f := g y₀) fun t ht ↦ by
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
          Set.uIcc_subset_Icc hsy hs0 (Set.uIoc_subset_uIcc ht)
        rw [Real.norm_eq_abs]; exact hg_bd t ht_icc
    simpa [abs_sub_comm] using hnorm
  rw [Real.dist_eq, hdiff_eq]
  calc |(∫ t in (s y)..1, (g y t - g y₀ t)) + (∫ t in (s y)..(s y₀), g y₀ t)|
      ≤ |∫ t in (s y)..1, (g y t - g y₀ t)| + |∫ t in (s y)..(s y₀), g y₀ t| := abs_add_le _ _
    _ ≤ L_g * ‖y - y₀‖ + M_g * |s y - s y₀| := add_le_add hterm1 hterm2
    _ ≤ L_g * (ε / K) + M_g * (ε / K) := by gcongr
    _ < K * (ε / K) := by dsimp only [K]; nlinarith [div_pos hε hK]
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hK)

/-- Continuity of the `(1, 1)` Hessian block `H_{11}(c, b)` at `(cStar, bStar)`. -/
theorem continuousAt_hessian11 {n : ℕ} {a r₁ r₂ : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (α : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1) :
    ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ hessian11 a r₁ r₂ α θ.1 θ.2)
      (cStar, bStar) := by
  change ContinuousAt
    (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ fun i k ↦ hessian11 a r₁ r₂ α θ.1 θ.2 i k)
    (cStar, bStar)
  rw [continuousAt_pi]; intro i
  rw [continuousAt_pi]; intro k
  obtain ⟨Ca, hCa⟩ := isCompact_Icc.bddAbove_image ha.norm
  let M_a := max Ca 0
  have ha_ii : IntervalIntegrable a volume 0 1 :=
    ii_Ioo ((continuousOn_memLp_top ha).integrable le_top)
  obtain ⟨M_w, L_w, hMw, hLw, hw⟩ := hessianWeight_bound_and_lip hr₁ hr₂ α cStar bStar
  obtain ⟨M_u, L_u, hMu, hLu, hu⟩ := reluExpansion_bound_and_lip α cStar bStar
  have hU_nhds : ∀ᶠ θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) in 𝓝 (cStar, bStar),
      Order.IsStrictIntervalSubdivision (mkKnotVec θ.2) 0 1 :=
    continuousAt_snd ((isOpen_strictInteriorKnots (n := n)).mem_nhds hb)
  have hk_cont : ∀ m : Fin (n + 1),
      ContinuousAt (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ mkKnotVec θ.2 m.castSucc)
        (cStar, bStar) := fun m ↦ by
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ m
    · simpa [mkKnotVec_zero] using continuousAt_const
    · have heq : (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
          mkKnotVec θ.2 j.succ.castSucc) = fun θ ↦ θ.2 j := by
        ext θ; rw [← Fin.succ_castSucc, mkKnotVec_interior]
      rw [heq]
      exact (continuous_apply j).continuousAt.comp continuousAt_snd
  let s : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → ℝ :=
    fun θ ↦ max (mkKnotVec θ.2 i.castSucc) (mkKnotVec θ.2 k.castSucc)
  have hs_cont : ContinuousAt s (cStar, bStar) := (hk_cont i).max (hk_cont k)
  have hs_sub : ∀ {b : Fin n → ℝ}, Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 →
      max (mkKnotVec b i.castSucc) (mkKnotVec b k.castSucc) ∈ Set.Icc (0 : ℝ) 1 := fun {b} hb' ↦
    ⟨le_max_of_le_left (by
        rw [← mkKnotVec_zero b]; exact hb'.isIntervalSubdivision.monotone (Fin.zero_le _)),
     max_le (by rw [← mkKnotVec_last b]; exact hb'.isIntervalSubdivision.monotone (Fin.le_last _))
       (by rw [← mkKnotVec_last b]; exact hb'.isIntervalSubdivision.monotone (Fin.le_last _))⟩
  have hstiff_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ stiffMatFull a θ.2 i k) (cStar, bStar) := by
    have hcont_int := continuousAt_integral_upper_param (Y := (Fin (n + 1) → ℝ) × (Fin n → ℝ))
      (g := fun _ x ↦ a x) (s := s) (y₀ := (cStar, bStar)) (M_g := M_a) (L_g := 0)
      (by positivity) le_rfl (fun _ ↦ ha_ii)
      (fun t ht ↦ (hCa ⟨t, ht, rfl⟩).trans (le_max_left _ _))
      (Filter.Eventually.of_forall fun _ t _ ↦ by simp)
      hs_cont (hU_nhds.mono fun _ hθ ↦ hs_sub hθ) (hs_sub hb)
    refine hcont_int.congr ?_
    filter_upwards [hU_nhds] with θ hθ
    rw [stiffMatFull_apply, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (hs_sub hθ).2, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hae1 : ∀ᵐ x ∂volume, x ≠ mkKnotVec θ.2 i.castSucc := by rw [ae_iff]; simp
    have hae2 : ∀ᵐ x ∂volume, x ≠ mkKnotVec θ.2 k.castSucc := by rw [ae_iff]; simp
    filter_upwards [hae1, hae2] with x hxi hxk
    simp only [Set.indicator_apply, Set.mem_Ioo, heavisideFull_apply]
    split_ifs with hsx1 hx01 hx02
    · have h1 : mkKnotVec θ.2 i.castSucc < x := (le_max_left _ _).trans_lt hsx1.1
      have h2 : mkKnotVec θ.2 k.castSucc < x := (le_max_right _ _).trans_lt hsx1.1
      rw [heaviside_of_pos (sub_pos.mpr h1), heaviside_of_pos (sub_pos.mpr h2)]; ring
    · exfalso; exact hx01 ⟨(hs_sub hθ).1.trans_lt hsx1.1, hsx1.2⟩
    · rcases le_max_iff.mp (not_lt.mp (fun h ↦ hsx1 ⟨h, hx02.2⟩)) with hle1 | hle2
      · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne hle1 hxi))]; ring
      · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne hle2 hxk))]; ring
    · rfl
  let M_b := 1 + (|mkKnotVec bStar i.castSucc| + 1) + (|mkKnotVec bStar k.castSucc| + 1)
  let M_g := M_w * M_b ^ 2
  let L_g := L_w * M_b ^ 2 + 2 * M_w * M_b
  have hmass_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
        massMatFull (hessianWeight r₁ r₂ α θ.1 θ.2) θ.2 i k) (cStar, bStar) := by
    have hcont_int := continuousAt_integral_upper_param (Y := (Fin (n + 1) → ℝ) × (Fin n → ℝ))
      (g := fun θ x ↦ hessianWeight r₁ r₂ α θ.1 θ.2 x *
        reluBasisFull θ.2 i x * reluBasisFull θ.2 k x)
      (s := fun _ ↦ (0 : ℝ)) (y₀ := (cStar, bStar)) (M_g := M_g) (L_g := L_g)
      (by dsimp only [M_g, M_b]; positivity) (by dsimp only [L_g, M_b]; positivity)
      (fun θ ↦ by
        have hr₁_m := continuousOn_memLp_top hr₁
        have hr₂_m := continuousOn_memLp_top hr₂
        have hu_m : MemLp (FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1)) ⊤ μ₀ :=
          continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
        have hw_m : MemLp (hessianWeight r₁ r₂ α θ.1 θ.2) ⊤ μ₀ :=
          memLp_top_congr
            ((memLp_top_mul (memLp_const (3 : ℝ))
              (memLp_top_mul hr₁_m (memLp_top_pow hu_m 2))).add hr₂_m)
            (fun x ↦ by rw [hessianWeight_apply]; simp only [Pi.add_apply]; ring)
        have hbi_m : MemLp (reluBasisFull θ.2 i) ⊤ μ₀ :=
          continuous_memLp_top (by
            rw [show reluBasisFull θ.2 i =
              fun x ↦ FreeKnotSpline.relu (x - mkKnotVec θ.2 i.castSucc) from
              funext (reluBasisFull_apply θ.2 i)]
            exact FreeKnotSpline.continuous_relu.comp (continuous_id.sub continuous_const))
        have hbk_m : MemLp (reluBasisFull θ.2 k) ⊤ μ₀ :=
          continuous_memLp_top (by
            rw [show reluBasisFull θ.2 k =
              fun x ↦ FreeKnotSpline.relu (x - mkKnotVec θ.2 k.castSucc) from
              funext (reluBasisFull_apply θ.2 k)]
            exact FreeKnotSpline.continuous_relu.comp (continuous_id.sub continuous_const))
        exact ii_val_mul (memLp_top_mul hw_m hbi_m) hbk_m)
      (fun t ht ↦ by
        have hw0 := (hw cStar bStar (by simp) (by simp) t ht).1
        have hrel_bd : ∀ m : Fin (n + 1),
            |reluBasisFull bStar m t| ≤ 1 + (|mkKnotVec bStar m.castSucc| + 1) := fun m ↦ by
          rw [reluBasisFull_apply, FreeKnotSpline.relu_def, abs_of_nonneg (le_max_left _ _)]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          exact max_le (by positivity)
            (by linarith [le_abs_self t, neg_abs_le (mkKnotVec bStar m.castSucc)])
        have hi0 : |reluBasisFull bStar i t| ≤ M_b :=
          (hrel_bd i).trans
            (by dsimp only [M_b]; linarith [abs_nonneg (mkKnotVec bStar k.castSucc)])
        have hk0 : |reluBasisFull bStar k t| ≤ M_b :=
          (hrel_bd k).trans
            (by dsimp only [M_b]; linarith [abs_nonneg (mkKnotVec bStar i.castSucc)])
        rw [abs_mul, abs_mul]
        calc |hessianWeight r₁ r₂ α cStar bStar t| * |reluBasisFull bStar i t| *
              |reluBasisFull bStar k t|
            ≤ M_w * M_b * M_b := by gcongr
          _ = M_g := by dsimp only [M_g]; ring)
      (by
        filter_upwards [Metric.ball_mem_nhds (cStar, bStar) zero_lt_one] with θ hθ t ht
        rw [Metric.mem_ball, dist_eq_norm] at hθ
        have hc1 : ‖θ.1 - cStar‖ ≤ 1 := (le_max_left _ _).trans hθ.le
        have hb1 : ‖θ.2 - bStar‖ ≤ 1 := (le_max_right _ _).trans hθ.le
        obtain ⟨hw_bd, hw_lip⟩ := hw θ.1 θ.2 hc1 hb1 t ht
        have hki : ∀ m : Fin (n + 1),
            |mkKnotVec θ.2 m.castSucc - mkKnotVec bStar m.castSucc| ≤ ‖θ.2 - bStar‖ := fun m ↦ by
          obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ m
          · simp [norm_nonneg]
          · rw [← Fin.succ_castSucc, mkKnotVec_interior, mkKnotVec_interior, ← Real.norm_eq_abs]
            exact norm_le_pi_norm (θ.2 - bStar) j
        have hrel_bd : ∀ m : Fin (n + 1),
            |reluBasisFull θ.2 m t| ≤ 1 + (|mkKnotVec bStar m.castSucc| + 1) := fun m ↦ by
          rw [reluBasisFull_apply, FreeKnotSpline.relu_def, abs_of_nonneg (le_max_left _ _)]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have h1 := (hki m).trans hb1
          have h2 := abs_sub_abs_le_abs_sub (mkKnotVec θ.2 m.castSucc) (mkKnotVec bStar m.castSucc)
          exact max_le (by positivity)
            (by linarith [le_abs_self t, neg_abs_le (mkKnotVec θ.2 m.castSucc)])
        have hrel_lip : ∀ m : Fin (n + 1),
            |reluBasisFull θ.2 m t - reluBasisFull bStar m t| ≤ ‖θ - (cStar, bStar)‖ := fun m ↦ by
          rw [reluBasisFull_apply, reluBasisFull_apply, FreeKnotSpline.relu_def,
            FreeKnotSpline.relu_def, max_comm (0 : ℝ), max_comm (0 : ℝ)]
          calc |max (t - mkKnotVec θ.2 m.castSucc) 0 - max (t - mkKnotVec bStar m.castSucc) 0|
              ≤ |(t - mkKnotVec θ.2 m.castSucc) - (t - mkKnotVec bStar m.castSucc)| :=
                abs_max_sub_max_le_abs _ _ _
            _ = |mkKnotVec θ.2 m.castSucc - mkKnotVec bStar m.castSucc| := by
                rw [abs_sub_comm]; congr 1; ring
            _ ≤ ‖θ.2 - bStar‖ := hki m
            _ ≤ ‖θ - (cStar, bStar)‖ := le_max_right _ _
        have hi_bd : |reluBasisFull θ.2 i t| ≤ M_b :=
          (hrel_bd i).trans
            (by dsimp only [M_b]; linarith [abs_nonneg (mkKnotVec bStar k.castSucc)])
        have hk_bd : |reluBasisFull θ.2 k t| ≤ M_b :=
          (hrel_bd k).trans
            (by dsimp only [M_b]; linarith [abs_nonneg (mkKnotVec bStar i.castSucc)])
        have hk0_bd : |reluBasisFull bStar k t| ≤ M_b := by
          rw [reluBasisFull_apply, FreeKnotSpline.relu_def, abs_of_nonneg (le_max_left _ _)]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have h1 : t - mkKnotVec bStar k.castSucc ≤ 1 + (|mkKnotVec bStar k.castSucc| + 1) := by
            linarith [le_abs_self t, neg_abs_le (mkKnotVec bStar k.castSucc)]
          exact (max_le (by positivity) h1).trans
            (by dsimp only [M_b]; linarith [abs_nonneg (mkKnotVec bStar i.castSucc)])
        let w := hessianWeight r₁ r₂ α θ.1 θ.2 t
        let w0 := hessianWeight r₁ r₂ α cStar bStar t
        let bi := reluBasisFull θ.2 i t
        let bi0 := reluBasisFull bStar i t
        let bk := reluBasisFull θ.2 k t
        let bk0 := reluBasisFull bStar k t
        have hsplit : w * bi * bk - w0 * bi0 * bk0 =
            (w - w0) * bi * bk + w0 * (bi - bi0) * bk + w0 * bi0 * (bk - bk0) := by ring
        rw [hsplit]
        have hw0_bd := (hw cStar bStar (by simp) (by simp) t ht).1
        have hbi0_bd : |bi0| ≤ M_b := by
          dsimp only [bi0]
          rw [reluBasisFull_apply, FreeKnotSpline.relu_def, abs_of_nonneg (le_max_left _ _)]
          have h1 : max 0 (t - mkKnotVec bStar i.castSucc) ≤
              1 + (|mkKnotVec bStar i.castSucc| + 1) :=
            max_le (by positivity) (by linarith [ht.2, neg_abs_le (mkKnotVec bStar i.castSucc)])
          exact h1.trans (by dsimp only [M_b]; linarith [abs_nonneg (mkKnotVec bStar k.castSucc)])
        have hbi_lip : |bi - bi0| ≤ ‖θ - (cStar, bStar)‖ := hrel_lip i
        have hbk_lip : |bk - bk0| ≤ ‖θ - (cStar, bStar)‖ := hrel_lip k
        calc |(w - w0) * bi * bk + w0 * (bi - bi0) * bk + w0 * bi0 * (bk - bk0)|
            ≤ |(w - w0) * bi * bk| + |w0 * (bi - bi0) * bk| + |w0 * bi0 * (bk - bk0)| := by
              linarith [abs_add_le
                ((w - w0) * bi * bk + w0 * (bi - bi0) * bk) (w0 * bi0 * (bk - bk0)),
                abs_add_le ((w - w0) * bi * bk) (w0 * (bi - bi0) * bk)]
          _ = |w - w0| * |bi| * |bk| + |w0| * |bi - bi0| * |bk| + |w0| * |bi0| * |bk - bk0| := by
              simp only [abs_mul]
          _ ≤ (L_w * ‖θ - (cStar, bStar)‖) * M_b * M_b +
                M_w * ‖θ - (cStar, bStar)‖ * M_b +
                M_w * M_b * ‖θ - (cStar, bStar)‖ := by gcongr
          _ = L_g * ‖θ - (cStar, bStar)‖ := by dsimp only [L_g]; ring)
      continuousAt_const
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩) ⟨le_rfl, zero_le_one⟩
    simpa [massMatFull_apply] using hcont_int
  exact hstiff_cont.add hmass_cont

/-- Continuity of the `(1, 2)` Hessian block `H_{12}(c, b)` at `(cStar, bStar)`. -/
theorem continuousAt_hessian12 {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1) :
    ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ hessian12 a r₁ r₂ f α β θ.1 θ.2)
      (cStar, bStar) := by
  change ContinuousAt
    (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ fun i j ↦ hessian12 a r₁ r₂ f α β θ.1 θ.2 i j)
    (cStar, bStar)
  rw [continuousAt_pi]; intro i
  rw [continuousAt_pi]; intro j
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.bddAbove_image hf.norm
  let M_f := max Cf 0
  have hf_ii : IntervalIntegrable f volume 0 1 :=
    ii_Ioo ((continuousOn_memLp_top hf).integrable le_top)
  obtain ⟨M_r, L_r, hMr, hLr, hr⟩ := reactionHat_bound_and_lip hr₁ hr₂ α cStar bStar
  obtain ⟨M_w, L_w, hMw, hLw, hw⟩ := hessianWeight_bound_and_lip hr₁ hr₂ α cStar bStar
  have hU_nhds : ∀ᶠ θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) in 𝓝 (cStar, bStar),
      Order.IsStrictIntervalSubdivision (mkKnotVec θ.2) 0 1 :=
    continuousAt_snd ((isOpen_strictInteriorKnots (n := n)).mem_nhds hb)
  have hbj_cont : ContinuousAt (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ θ.2 j) (cStar, bStar) :=
    (continuous_apply j).continuousAt.comp continuousAt_snd
  have hbj_Ioo : bStar j ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by simpa using hb.strictMono (Fin.succ_pos j.castSucc),
     by simpa using hb.strictMono (Fin.castSucc_lt_last j.succ)⟩
  have ha_at : ContinuousAt a (bStar j) :=
    (ha (bStar j) (Set.Ioo_subset_Icc_self hbj_Ioo)).continuousAt
      (Icc_mem_nhds hbj_Ioo.1 hbj_Ioo.2)
  have ha_bj : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ a (θ.2 j)) (cStar, bStar) :=
    ContinuousAt.comp (g := a) ha_at hbj_cont
  have hbj_ev : ∀ᶠ θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) in 𝓝 (cStar, bStar),
      θ.2 j ∈ Set.Icc (0 : ℝ) 1 :=
    hU_nhds.mono fun _ hθ ↦
      ⟨(by simpa using hθ.strictMono (Fin.succ_pos j.castSucc) : (0 : ℝ) < _).le,
       (by simpa using hθ.strictMono (Fin.castSucc_lt_last j.succ) : _ < (1 : ℝ)).le⟩
  have hres_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
        residualOffDiag a r₁ r₂ f α β θ.1 θ.2 i j) (cStar, bStar) := by
    simp only [residualOffDiag_apply]
    by_cases hij : i = j.succ
    · simp only [hij, ↓reduceIte]
      have hf_int := continuousAt_integral_upper_param (Y := (Fin (n + 1) → ℝ) × (Fin n → ℝ))
        (g := fun _ x ↦ f x) (s := fun θ ↦ θ.2 j) (y₀ := (cStar, bStar)) (M_g := M_f) (L_g := 0)
        (by positivity) le_rfl (fun _ ↦ hf_ii)
        (fun t ht ↦ (hCf ⟨t, ht, rfl⟩).trans (le_max_left _ _))
        (Filter.Eventually.of_forall fun _ t _ ↦ by simp)
        hbj_cont hbj_ev (Set.Ioo_subset_Icc_self hbj_Ioo)
      have hr_int := continuousAt_integral_upper_param (Y := (Fin (n + 1) → ℝ) × (Fin n → ℝ))
        (g := fun θ x ↦ reactionHat r₁ r₂
          (FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1)) x)
        (s := fun θ ↦ θ.2 j) (y₀ := (cStar, bStar)) (M_g := M_r) (L_g := L_r)
        hMr hLr
        (fun θ ↦ by
          have hr₁_m := continuousOn_memLp_top hr₁
          have hr₂_m := continuousOn_memLp_top hr₂
          have hu_m : MemLp
              (FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1)) ⊤ μ₀ :=
            continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
          exact ii_congr_eq ((ii_val_mul hr₁_m (memLp_top_pow hu_m 3)).add
            (ii_val_mul hr₂_m hu_m)) (fun x ↦ by rw [reactionHat_apply]))
        (fun t ht ↦ (hr cStar bStar (by simp) (by simp) t ht).1)
        (by
          filter_upwards [Metric.ball_mem_nhds (cStar, bStar) zero_lt_one] with θ hθ t ht
          rw [Metric.mem_ball, dist_eq_norm] at hθ
          exact (hr θ.1 θ.2
            ((le_max_left _ _).trans hθ.le) ((le_max_right _ _).trans hθ.le) t ht).2)
        hbj_cont hbj_ev (Set.Ioo_subset_Icc_self hbj_Ioo)
      have hsl_cont : ContinuousAt
          (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ interiorLeftRightSlope θ.1 j)
          (cStar, bStar) := by
        simp only [interiorLeftRightSlope_def]
        exact (continuousAt_sum_finset _ fun m _ ↦
          (continuous_apply m).continuousAt.comp continuousAt_fst).add
          (((continuous_apply j.succ).continuousAt.comp continuousAt_fst).div_const 2)
      have hq_cont : ContinuousAt
          (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
            breakpointResidual a r₁ r₂ f α θ.1 θ.2 j) (cStar, bStar) := by
        refine ((hf_int.sub hr_int).sub (ha_bj.mul hsl_cont)).congr ?_
        filter_upwards [hbj_ev] with θ hθ
        simp only [Pi.sub_apply, Pi.mul_apply, breakpointResidual_apply]
        have hr₁_m := continuousOn_memLp_top hr₁
        have hr₂_m := continuousOn_memLp_top hr₂
        have hu_m : MemLp
            (FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1)) ⊤ μ₀ :=
          continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
        have h1 := hf_ii.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hθ.1 hθ.2))
        have h2 : IntervalIntegrable
            (reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1)))
            volume (θ.2 j) 1 :=
          (ii_congr_eq ((ii_val_mul hr₁_m (memLp_top_pow hu_m 3)).add
            (ii_val_mul hr₂_m hu_m)) (fun x ↦ by rw [reactionHat_apply])).mono_set
            (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hθ.1 hθ.2))
        rw [intervalIntegral.integral_sub h1 h2]
      exact hq_cont.add continuousAt_const
    · simp only [hij, ↓reduceIte]; exact continuousAt_const
  have hjump_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ crossJumpMat a θ.2 i j) (cStar, bStar) := by
    have hhev_ev : (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
          heavisideFull θ.2 i (θ.2 j)) =ᶠ[𝓝 (cStar, bStar)]
        fun _ ↦ heavisideFull bStar i (bStar j) := by
      filter_upwards [hU_nhds] with θ hθ
      rcases lt_trichotomy i j.succ with hlt | heq | hgt
      · have h1 : mkKnotVec θ.2 i.castSucc < θ.2 j := by
          simpa [← Fin.succ_castSucc, mkKnotVec_interior] using
            hθ.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hlt)
        have h2 : mkKnotVec bStar i.castSucc < bStar j := by
          simpa [← Fin.succ_castSucc, mkKnotVec_interior] using
            hb.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hlt)
        rw [heavisideFull_apply, heavisideFull_apply, heaviside_of_pos (sub_pos.mpr h1),
          heaviside_of_pos (sub_pos.mpr h2)]
      · subst heq
        simp [heavisideFull_apply, mkKnotVec_interior]
      · have h1 : θ.2 j < mkKnotVec θ.2 i.castSucc := by
          simpa [← Fin.succ_castSucc, mkKnotVec_interior] using
            hθ.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hgt)
        have h2 : bStar j < mkKnotVec bStar i.castSucc := by
          simpa [← Fin.succ_castSucc, mkKnotVec_interior] using
            hb.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hgt)
        have hn1 : θ.2 j - mkKnotVec θ.2 i.castSucc < 0 := sub_neg.mpr h1
        have hn2 : bStar j - mkKnotVec bStar i.castSucc < 0 := sub_neg.mpr h2
        rw [heavisideFull_apply, heavisideFull_apply, heaviside_of_neg hn1, heaviside_of_neg hn2]
    exact (ha_bj.mul ((continuousAt_const).congr_of_eventuallyEq hhev_ev))
  let M_b := 1 + (|mkKnotVec bStar i.castSucc| + 1)
  let M_g := M_w * M_b
  let L_g := L_w * M_b + M_w
  have hcmass_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
        crossMassInt (hessianWeight r₁ r₂ α θ.1 θ.2) θ.2 i j) (cStar, bStar) := by
    have hcont_int := continuousAt_integral_upper_param (Y := (Fin (n + 1) → ℝ) × (Fin n → ℝ))
      (g := fun θ x ↦ hessianWeight r₁ r₂ α θ.1 θ.2 x * reluBasisFull θ.2 i x)
      (s := fun θ ↦ θ.2 j) (y₀ := (cStar, bStar)) (M_g := M_g) (L_g := L_g)
      (by dsimp only [M_g, M_b]; positivity) (by dsimp only [L_g, M_b]; positivity)
      (fun θ ↦ by
        have hr₁_m := continuousOn_memLp_top hr₁
        have hr₂_m := continuousOn_memLp_top hr₂
        have hu_m : MemLp
            (FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1)) ⊤ μ₀ :=
          continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
        have hw_m : MemLp (hessianWeight r₁ r₂ α θ.1 θ.2) ⊤ μ₀ :=
          memLp_top_congr
            ((memLp_top_mul (memLp_const (3 : ℝ))
              (memLp_top_mul hr₁_m (memLp_top_pow hu_m 2))).add hr₂_m)
            (fun x ↦ by rw [hessianWeight_apply]; simp only [Pi.add_apply]; ring)
        have hbi_m : MemLp (reluBasisFull θ.2 i) ⊤ μ₀ :=
          continuous_memLp_top (by
            rw [show reluBasisFull θ.2 i =
              fun x ↦ FreeKnotSpline.relu (x - mkKnotVec θ.2 i.castSucc) from
              funext (reluBasisFull_apply θ.2 i)]
            exact FreeKnotSpline.continuous_relu.comp (continuous_id.sub continuous_const))
        exact ii_val_mul hw_m hbi_m)
      (fun t ht ↦ by
        have hw0 := (hw cStar bStar (by simp) (by simp) t ht).1
        have hbi0 : |reluBasisFull bStar i t| ≤ M_b := by
          rw [reluBasisFull_apply, FreeKnotSpline.relu_def, abs_of_nonneg (le_max_left _ _)]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          exact max_le (by positivity)
            (by linarith [le_abs_self t, neg_abs_le (mkKnotVec bStar i.castSucc)])
        rw [abs_mul]; exact mul_le_mul hw0 hbi0 (abs_nonneg _) hMw)
      (by
        filter_upwards [Metric.ball_mem_nhds (cStar, bStar) zero_lt_one] with θ hθ t ht
        rw [Metric.mem_ball, dist_eq_norm] at hθ
        have hc1 : ‖θ.1 - cStar‖ ≤ 1 := (le_max_left _ _).trans hθ.le
        have hb1 : ‖θ.2 - bStar‖ ≤ 1 := (le_max_right _ _).trans hθ.le
        obtain ⟨_, hw_lip⟩ := hw θ.1 θ.2 hc1 hb1 t ht
        have hw0 := (hw cStar bStar (by simp) (by simp) t ht).1
        have hki : |mkKnotVec θ.2 i.castSucc - mkKnotVec bStar i.castSucc| ≤ ‖θ.2 - bStar‖ := by
          obtain rfl | ⟨m, rfl⟩ := Fin.eq_zero_or_eq_succ i
          · simp [norm_nonneg]
          · rw [← Fin.succ_castSucc, mkKnotVec_interior, mkKnotVec_interior, ← Real.norm_eq_abs]
            exact norm_le_pi_norm (θ.2 - bStar) m
        have hi_bd : |reluBasisFull θ.2 i t| ≤ M_b := by
          rw [reluBasisFull_apply, FreeKnotSpline.relu_def, abs_of_nonneg (le_max_left _ _)]
          have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have h1 := (hki.trans hb1)
          have h2 := abs_sub_abs_le_abs_sub (mkKnotVec θ.2 i.castSucc) (mkKnotVec bStar i.castSucc)
          exact max_le (by positivity)
            (by linarith [le_abs_self t, neg_abs_le (mkKnotVec θ.2 i.castSucc)])
        have hi_lip : |reluBasisFull θ.2 i t - reluBasisFull bStar i t| ≤ ‖θ - (cStar, bStar)‖ := by
          rw [reluBasisFull_apply, reluBasisFull_apply, FreeKnotSpline.relu_def,
            FreeKnotSpline.relu_def, max_comm (0 : ℝ), max_comm (0 : ℝ)]
          calc |max (t - mkKnotVec θ.2 i.castSucc) 0 - max (t - mkKnotVec bStar i.castSucc) 0|
              ≤ |(t - mkKnotVec θ.2 i.castSucc) - (t - mkKnotVec bStar i.castSucc)| :=
                abs_max_sub_max_le_abs _ _ _
            _ = |mkKnotVec θ.2 i.castSucc - mkKnotVec bStar i.castSucc| := by
                rw [abs_sub_comm]; congr 1; ring
            _ ≤ ‖θ.2 - bStar‖ := hki
            _ ≤ ‖θ - (cStar, bStar)‖ := le_max_right _ _
        let w := hessianWeight r₁ r₂ α θ.1 θ.2 t
        let w0 := hessianWeight r₁ r₂ α cStar bStar t
        let bi := reluBasisFull θ.2 i t
        let bi0 := reluBasisFull bStar i t
        have hsplit : w * bi - w0 * bi0 = (w - w0) * bi + w0 * (bi - bi0) := by ring
        rw [hsplit]
        calc |(w - w0) * bi + w0 * (bi - bi0)|
            ≤ |w - w0| * |bi| + |w0| * |bi - bi0| := by
              linarith [abs_add_le ((w - w0) * bi) (w0 * (bi - bi0)),
                abs_mul (w - w0) bi, abs_mul w0 (bi - bi0)]
          _ ≤ (L_w * ‖θ - (cStar, bStar)‖) * M_b + M_w * ‖θ - (cStar, bStar)‖ := by gcongr
          _ = L_g * ‖θ - (cStar, bStar)‖ := by dsimp only [L_g]; ring)
      hbj_cont hbj_ev (Set.Ioo_subset_Icc_self hbj_Ioo)
    refine hcont_int.congr ?_
    filter_upwards [hbj_ev] with θ hθ
    rw [crossMassInt_apply, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hθ.2, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ≠ θ.2 j := by rw [ae_iff]; simp
    filter_upwards [hae] with x hxj
    simp only [Set.indicator_apply, Set.mem_Ioo, heavisideInt_apply]
    split_ifs with hjx1 hx01 hx02
    · rw [heaviside_of_pos (sub_pos.mpr hjx1.1), mul_one]
    · exfalso; exact hx01 ⟨hθ.1.trans_lt hjx1.1, hjx1.2⟩
    · rw [heaviside_of_neg (sub_neg.mpr
        (lt_of_le_of_ne (not_lt.mp (fun h ↦ hjx1 ⟨h, hx02.2⟩)) hxj)), mul_zero]
    · rfl
  have hcj_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ θ.1 j.succ) (cStar, bStar) :=
    (continuous_apply j.succ).continuousAt.comp continuousAt_fst
  have hentry : (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
        hessian12 a r₁ r₂ f α β θ.1 θ.2 i j) =
      fun θ ↦ residualOffDiag a r₁ r₂ f α β θ.1 θ.2 i j -
        (crossJumpMat a θ.2 i j + crossMassInt (hessianWeight r₁ r₂ α θ.1 θ.2) θ.2 i j) *
          θ.1 j.succ := by
    ext θ
    simp only [hessian12_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hentry]
  exact hres_cont.sub ((hjump_cont.add hcmass_cont).mul hcj_cont)

/-- Continuity of the `(2, 1)` Hessian block `H_{21}(c, b) = H_{12}(c, b)ᵀ` at `(cStar, bStar)`. -/
theorem continuousAt_hessian21 {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1) :
    ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ hessian21 a r₁ r₂ f α β θ.1 θ.2)
      (cStar, bStar) := by
  have h12 := continuousAt_hessian12 ha hr₁ hr₂ hf α β (cStar := cStar) hb
  change ContinuousAt
    (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ fun j i ↦ hessian21 a r₁ r₂ f α β θ.1 θ.2 j i)
    (cStar, bStar)
  rw [continuousAt_pi]; intro j
  rw [continuousAt_pi]; intro i
  exact (continuousAt_pi.mp ((continuousAt_pi.mp h12) i)) j

/-- Continuity of the `(2, 2)` Hessian block `H_{22}(c, b)` at `(cStar, bStar)`. -/
theorem continuousAt_hessian22 {n : ℕ} {a' r₁ r₂ f : ℝ → ℝ}
    (ha' : ContinuousOn a' (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1) :
    ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ hessian22 a' r₁ r₂ f α θ.1 θ.2)
      (cStar, bStar) := by
  change ContinuousAt
    (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ fun j k ↦ hessian22 a' r₁ r₂ f α θ.1 θ.2 j k)
    (cStar, bStar)
  rw [continuousAt_pi]; intro j
  rw [continuousAt_pi]; intro k
  obtain ⟨M_w, L_w, hMw, hLw, hw⟩ := hessianWeight_bound_and_lip hr₁ hr₂ α cStar bStar
  have hU_nhds : ∀ᶠ θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) in 𝓝 (cStar, bStar),
      Order.IsStrictIntervalSubdivision (mkKnotVec θ.2) 0 1 :=
    continuousAt_snd ((isOpen_strictInteriorKnots (n := n)).mem_nhds hb)
  have hstiff_cont : ∀ m : Fin n, ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
        stiffMatInt (hessianWeight r₁ r₂ α θ.1 θ.2) θ.2 j m) (cStar, bStar) := fun m ↦ by
    have hbj_cont : ContinuousAt (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ θ.2 j) (cStar, bStar) :=
      (continuous_apply j).continuousAt.comp continuousAt_snd
    have hbm_cont : ContinuousAt (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ θ.2 m) (cStar, bStar) :=
      (continuous_apply m).continuousAt.comp continuousAt_snd
    have hs_sub : ∀ {b : Fin n → ℝ}, Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 →
        max (b j) (b m) ∈ Set.Icc (0 : ℝ) 1 := fun hb' ↦
      ⟨le_max_of_le_left (by simpa using hb'.strictMono (Fin.succ_pos j.castSucc) : (0 : ℝ) < _).le,
       max_le (by simpa using hb'.strictMono (Fin.castSucc_lt_last j.succ) : _ < (1 : ℝ)).le
         (by simpa using hb'.strictMono (Fin.castSucc_lt_last m.succ) : _ < (1 : ℝ)).le⟩
    have hcont_int := continuousAt_integral_upper_param (Y := (Fin (n + 1) → ℝ) × (Fin n → ℝ))
      (g := fun θ x ↦ hessianWeight r₁ r₂ α θ.1 θ.2 x)
      (s := fun θ ↦ max (θ.2 j) (θ.2 m)) (y₀ := (cStar, bStar)) (M_g := M_w) (L_g := L_w)
      hMw hLw
      (fun θ ↦ by
        have hr₁_m := continuousOn_memLp_top hr₁
        have hr₂_m := continuousOn_memLp_top hr₂
        have hu_m : MemLp
            (FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1)) ⊤ μ₀ :=
          continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
        exact ii_congr_eq ((ii_val_mul hr₁_m (memLp_top_pow hu_m 2)).const_mul 3 |>.add
          (ii_val_mul hr₂_m (memLp_const 1))) (fun x ↦ by rw [hessianWeight_apply]; ring))
      (fun t ht ↦ (hw cStar bStar (by simp) (by simp) t ht).1)
      (by
        filter_upwards [Metric.ball_mem_nhds (cStar, bStar) zero_lt_one] with θ hθ t ht
        rw [Metric.mem_ball, dist_eq_norm] at hθ
        exact (hw θ.1 θ.2
          ((le_max_left _ _).trans hθ.le) ((le_max_right _ _).trans hθ.le) t ht).2)
      (hbj_cont.max hbm_cont) (hU_nhds.mono fun _ hθ ↦ hs_sub hθ) (hs_sub hb)
    refine hcont_int.congr ?_
    filter_upwards [hU_nhds] with θ hθ
    rw [stiffMatInt_apply, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (hs_sub hθ).2, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hae1 : ∀ᵐ x ∂volume, x ≠ θ.2 j := by rw [ae_iff]; simp
    have hae2 : ∀ᵐ x ∂volume, x ≠ θ.2 m := by rw [ae_iff]; simp
    filter_upwards [hae1, hae2] with x hxj hxm
    simp only [Set.indicator_apply, Set.mem_Ioo, heavisideInt_apply]
    split_ifs with hmx1 hx01 hx02
    · have h1 : θ.2 j < x := (le_max_left _ _).trans_lt hmx1.1
      have h2 : θ.2 m < x := (le_max_right _ _).trans_lt hmx1.1
      rw [heaviside_of_pos (sub_pos.mpr h1), heaviside_of_pos (sub_pos.mpr h2)]; ring
    · exfalso; exact hx01 ⟨(hs_sub hθ).1.trans_lt hmx1.1, hmx1.2⟩
    · rcases le_max_iff.mp (not_lt.mp (fun h ↦ hmx1 ⟨h, hx02.2⟩)) with hle1 | hle2
      · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne hle1 hxj))]; ring
      · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne hle2 hxm))]; ring
    · rfl
  have hdiag_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
        diagSensitivity a' r₁ r₂ f α θ.1 θ.2 j) (cStar, bStar) := by
    have hbj_cont : ContinuousAt (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ θ.2 j) (cStar, bStar) :=
      (continuous_apply j).continuousAt.comp continuousAt_snd
    have hbj_Ioo : bStar j ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by simpa using hb.strictMono (Fin.succ_pos j.castSucc),
       by simpa using hb.strictMono (Fin.castSucc_lt_last j.succ)⟩
    have hr1_c : ContinuousAt r₁ (bStar j) :=
      (hr₁ (bStar j) (Set.Ioo_subset_Icc_self hbj_Ioo)).continuousAt
        (Icc_mem_nhds hbj_Ioo.1 hbj_Ioo.2)
    have hr2_c : ContinuousAt r₂ (bStar j) :=
      (hr₂ (bStar j) (Set.Ioo_subset_Icc_self hbj_Ioo)).continuousAt
        (Icc_mem_nhds hbj_Ioo.1 hbj_Ioo.2)
    have hf_c : ContinuousAt f (bStar j) :=
      (hf (bStar j) (Set.Ioo_subset_Icc_self hbj_Ioo)).continuousAt
        (Icc_mem_nhds hbj_Ioo.1 hbj_Ioo.2)
    have ha'_c : ContinuousAt a' (bStar j) :=
      (ha' (bStar j) (Set.Ioo_subset_Icc_self hbj_Ioo)).continuousAt
        (Icc_mem_nhds hbj_Ioo.1 hbj_Ioo.2)
    have hr1_bj : ContinuousAt
        (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ r₁ (θ.2 j)) (cStar, bStar) :=
      ContinuousAt.comp (g := r₁) hr1_c hbj_cont
    have hr2_bj : ContinuousAt
        (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ r₂ (θ.2 j)) (cStar, bStar) :=
      ContinuousAt.comp (g := r₂) hr2_c hbj_cont
    have hf_bj : ContinuousAt
        (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ f (θ.2 j)) (cStar, bStar) :=
      ContinuousAt.comp (g := f) hf_c hbj_cont
    have ha'_bj : ContinuousAt
        (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ a' (θ.2 j)) (cStar, bStar) :=
      ContinuousAt.comp (g := a') ha'_c hbj_cont
    have hu_eval : ContinuousAt
        (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
          FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1) (θ.2 j))
        (cStar, bStar) := by
      have heq : (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
            FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1) (θ.2 j)) =
          fun θ ↦ α + ∑ m : Fin (n + 1),
            θ.1 m * FreeKnotSpline.relu (θ.2 j - mkKnotVec θ.2 m.castSucc) := by
        ext θ; rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero]
        congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [mkCoeffVec_succ]
      rw [heq]
      refine continuousAt_const.add (continuousAt_sum_finset _ fun m _ ↦ ?_)
      have hkm : ContinuousAt
          (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ mkKnotVec θ.2 m.castSucc) (cStar, bStar) := by
        obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ m
        · simpa [mkKnotVec_zero] using continuousAt_const
        · have heq' : (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
              mkKnotVec θ.2 l.succ.castSucc) = fun θ ↦ θ.2 l := by
            ext θ; rw [← Fin.succ_castSucc, mkKnotVec_interior]
          rw [heq']
          exact (continuous_apply l).continuousAt.comp continuousAt_snd
      exact ((continuous_apply m).continuousAt.comp continuousAt_fst).mul
        (FreeKnotSpline.continuous_relu.continuousAt.comp (hbj_cont.sub hkm))
    have hsl_cont : ContinuousAt
        (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ interiorLeftRightSlope θ.1 j)
        (cStar, bStar) := by
      simp only [interiorLeftRightSlope_def]
      exact (continuousAt_sum_finset _ fun m _ ↦
        (continuous_apply m).continuousAt.comp continuousAt_fst).add
        (((continuous_apply j.succ).continuousAt.comp continuousAt_fst).div_const 2)
    have hdef : (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
          diagSensitivity a' r₁ r₂ f α θ.1 θ.2 j) =
        fun θ ↦ (r₁ (θ.2 j) *
            (FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1) (θ.2 j)) ^ 3 +
          r₂ (θ.2 j) *
            FreeKnotSpline.reluExpansion (mkKnotVec θ.2) (mkCoeffVec α θ.1) (θ.2 j)) -
          f (θ.2 j) - a' (θ.2 j) * interiorLeftRightSlope θ.1 j := by
      ext θ; rw [diagSensitivity_apply, reactionHat_apply]
    rw [hdef]
    exact ((hr1_bj.mul (hu_eval.pow 3)).add (hr2_bj.mul hu_eval)).sub hf_bj |>.sub
      (ha'_bj.mul hsl_cont)
  have hentry : (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦
        hessian22 a' r₁ r₂ f α θ.1 θ.2 j k) =
      fun θ ↦ θ.1 j.succ * (stiffMatInt (hessianWeight r₁ r₂ α θ.1 θ.2) θ.2 j k * θ.1 k.succ +
        if j = k then diagSensitivity a' r₁ r₂ f α θ.1 θ.2 j else 0) := by
    ext θ
    simp only [hessian22_def, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply,
      mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hcj_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ θ.1 j.succ) (cStar, bStar) :=
    (continuous_apply j.succ).continuousAt.comp continuousAt_fst
  have hck_cont : ContinuousAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ θ.1 k.succ) (cStar, bStar) :=
    (continuous_apply k.succ).continuousAt.comp continuousAt_fst
  by_cases hjk : j = k
  · subst hjk
    rw [hentry]
    simp only [↓reduceIte]
    exact hck_cont.mul (((hstiff_cont j).mul hck_cont).add hdiag_cont)
  · rw [hentry]
    simp only [hjk, ↓reduceIte]
    exact hcj_cont.mul (((hstiff_cont k).mul hck_cont).add continuousAt_const)

/-! ### 2. Joint Fréchet Differentiability of `(∇_c F, ∇_b F)` -/

/-- Joint Fréchet differentiability of `∇_c F(c, b)` at `(cStar, bStar)` with Jacobian
`(H_{11}(cStar, bStar), H_{12}(cStar, bStar))`. -/
theorem hasFDerivAt_gradC {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1) :
    HasFDerivAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ gradC a r₁ r₂ f α β θ.1 θ.2)
      ((Matrix.toLin' (hessian11 a r₁ r₂ α cStar bStar)).comp (LinearMap.fst ℝ _ _) +
        (Matrix.toLin' (hessian12 a r₁ r₂ f α β cStar bStar)).comp
          (LinearMap.snd ℝ _ _)).toContinuousLinearMap
      (cStar, bStar) :=
  hasFDerivAt_of_coord_partials
    (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ gradC a r₁ r₂ f α β θ.1 θ.2)
    (fun θ ↦ hessian11 a r₁ r₂ α θ.1 θ.2)
    (fun θ ↦ hessian12 a r₁ r₂ f α β θ.1 θ.2)
    (isOpen_strictInteriorKnots (n := n)) hb
    (fun c b _ i k ↦
      hasDerivAt_gradC_coordC a (continuousOn_memLp_top hr₁)
        (continuousOn_memLp_top hr₂) α β c b i k)
    (fun c _b hb' i j ↦ hasDerivAt_gradC_coordB ha hr₁ hr₂ hf α β c hb' i j)
    (continuousAt_hessian11 ha hr₁ hr₂ α hb)
    (continuousAt_hessian12 ha hr₁ hr₂ hf α β hb)

/-- Joint Fréchet differentiability of `∇_b F(c, b)` at `(cStar, bStar)` with Jacobian
`(H_{21}(cStar, bStar), H_{22}(cStar, bStar))`. -/
theorem hasFDerivAt_gradB {n : ℕ} {a a' r₁ r₂ f : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1)) (ha' : ContinuousOn a' (Set.Icc (0 : ℝ) 1))
    (hda : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' x) x)
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec bStar) 0 1) :
    HasFDerivAt
      (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ gradB a r₁ r₂ f α β θ.1 θ.2)
      ((Matrix.toLin' (hessian21 a r₁ r₂ f α β cStar bStar)).comp (LinearMap.fst ℝ _ _) +
        (Matrix.toLin' (hessian22 a' r₁ r₂ f α cStar bStar)).comp
          (LinearMap.snd ℝ _ _)).toContinuousLinearMap
      (cStar, bStar) :=
  hasFDerivAt_of_coord_partials
    (fun θ : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ gradB a r₁ r₂ f α β θ.1 θ.2)
    (fun θ ↦ hessian21 a r₁ r₂ f α β θ.1 θ.2)
    (fun θ ↦ hessian22 a' r₁ r₂ f α θ.1 θ.2)
    (isOpen_strictInteriorKnots (n := n)) hb
    (fun c _b hb' j k ↦
      hasDerivAt_gradB_coordC a f (continuousOn_memLp_top hr₁) (continuousOn_memLp_top hr₂)
        ((continuousOn_memLp_top hf).integrable le_top) α β c hb' j k)
    (fun c _b hb' j k ↦ hasDerivAt_gradB_coordB ha' hda hr₁ hr₂ hf α β c hb' j k)
    (continuousAt_hessian21 ha hr₁ hr₂ hf α β hb)
    (continuousAt_hessian22 ha' hr₁ hr₂ hf α hb)

end Papers.arxiv_2610_17553
