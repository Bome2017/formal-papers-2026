module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_33937.BergmanMetric

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Bergman Distance Shell Estimates and Bergman Ball Volume Asymptotics

Formalization of the two-sided radial shell distance estimates (`bergmanDist_asymp_near_shell` and
`bergmanDist_asymp_far_shell`), Bergman balls `bergmanBall`, and the two-sided Euclidean area
estimate `volume_real_bergmanBall_asymp` for radial Fock weights `α * ‖z‖ ^ m` (`m > 2`, `α > 0`).

## Main declarations

* `Papers.arxiv_2610_33937.bergmanDist_asymp_near_shell`,
  `Papers.arxiv_2610_33937.bergmanDist_asymp_far_shell`
* `Papers.arxiv_2610_33937.bergmanBall`,
  `Papers.arxiv_2610_33937.measurableSet_bergmanBall`,
  `Papers.arxiv_2610_33937.volume_real_bergmanBall_asymp`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

* `\label{tfdist}` (lines 313–321): `bergmanDist_asymp_near_shell`,
  `bergmanDist_asymp_far_shell`.
* `\label{tfarea}` (lines 323–329): `bergmanBall`, `volume_real_bergmanBall_asymp`.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology
open MeasureTheory Set Filter

/-! ### Two-Sided Radial Shell Distance Bounds -/

private lemma ae_derivWithin_eq_deriv {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    (fun t ↦ derivWithin γ (Set.Icc a b) t) =ᶠ[ae (volume.restrict (Set.uIoc a b))] deriv γ := by
  rw [uIoc_of_le hab, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  have h : ∀ᵐ t ∂volume, t ∈ Set.Ioc a b ↔ t ∈ Set.Ioo a b := by
    filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).symm] with t ht
    exact ht
  filter_upwards [h] with t ht hmem
  have hioo : t ∈ Set.Ioo a b := ht.mp hmem
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hioo.1 hioo.2)

private lemma fin_sum_sub {E : Type*} [AddCommGroup E] {n : ℕ} (f : Fin (n + 2) → E) :
    ∑ i : Fin (n + 1), (f i.succ - f i.castSucc) = f (Fin.last (n + 1)) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (n + 1), (f i.succ.castSucc - f i.castSucc.castSucc)) +
      (f (Fin.last (n + 1)).succ - f (Fin.last (n + 1)).castSucc) = _
    rw [ih (fun k : Fin (n + 2) ↦ f k.castSucc)]
    have hl : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
    rw [hl, add_comm]
    exact sub_add_sub_cancel (f (Fin.last (n + 2))) (f (Fin.last (n + 1)).castSucc) (f 0)

private lemma fin_intervalIntegrable_of_pieces {n : ℕ} (s : Fin (n + 2) → ℝ) (g : ℝ → ℝ)
    (hint : ∀ i : Fin (n + 1), IntervalIntegrable g volume (s i.castSucc) (s i.succ)) :
    IntervalIntegrable g volume (s 0) (s (Fin.last (n + 1))) := by
  let a : ℕ → ℝ := fun k ↦ if hk : k ≤ n + 1 then s ⟨k, Nat.lt_succ_of_le hk⟩ else s 0
  have ha0 : a 0 = s 0 := by simp [a]
  have han : a (n + 1) = s (Fin.last (n + 1)) := by
    simp only [a, le_rfl, ↓reduceDIte]
    rfl
  have h := IntervalIntegrable.trans_iterate (a := a) (n := n + 1) (f := g) fun k hk ↦ by
    have hk1 : k ≤ n + 1 := Nat.le_of_lt hk
    have hk2 : k + 1 ≤ n + 1 := Nat.succ_le_of_lt hk
    simp only [a, hk1, hk2, ↓reduceDIte]
    exact hint ⟨k, hk⟩
  rwa [ha0, han] at h

private lemma fin_sum_integral_adjacent {n : ℕ} (s : Fin (n + 2) → ℝ) (g : ℝ → ℝ)
    (hint : ∀ i : Fin (n + 1), IntervalIntegrable g volume (s i.castSucc) (s i.succ)) :
    ∑ i : Fin (n + 1), ∫ u in (s i.castSucc)..(s i.succ), g u =
      ∫ u in (s 0)..(s (Fin.last (n + 1))), g u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (n + 1), ∫ u in (s i.castSucc.castSucc)..(s i.succ.castSucc), g u) +
      ∫ u in (s (Fin.last (n + 1)).castSucc)..(s (Fin.last (n + 1)).succ), g u = _
    rw [ih (fun k : Fin (n + 2) ↦ s k.castSucc) (fun i ↦ hint i.castSucc)]
    have hl : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
    rw [hl]
    exact intervalIntegral.integral_add_adjacent_intervals
      (fin_intervalIntegrable_of_pieces (fun k : Fin (n + 2) ↦ s k.castSucc) g
        (fun i ↦ hint i.castSucc))
      (hint (Fin.last (n + 1)))

private lemma norm_sub_le_integral_norm_deriv {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖γ b - γ a‖ ≤ ∫ t in a..b, ‖deriv γ t‖ := by
  rcases hγ with ⟨_, n, t, hmono, ht0, ht1, hpieces⟩
  let s : Fin (n + 2) → ℝ := fun k ↦ max a (min b (t k))
  have hs0 : s 0 = a := by simp [s, ht0, ha]
  have hs1 : s (Fin.last (n + 1)) = b := by simp [s, ht1, hab, hb]
  have hs_mono : Monotone s := fun i j hij ↦
    max_le_max_left a (min_le_min_left b (hmono.monotone hij))
  have hseg : ∀ (i : Fin (n + 1)), s i.castSucc < s i.succ →
      ContDiffOn ℝ 1 γ (Set.Icc (s i.castSucc) (s i.succ)) := by
    intro i hlt
    have hlt' : max a (min b (t i.castSucc)) < max a (min b (t i.succ)) := hlt
    have ha_lt : a < min b (t i.succ) :=
      (lt_max_iff.1 (lt_of_le_of_lt (le_max_left a (min b (t i.castSucc))) hlt')).resolve_left
        (lt_irrefl a)
    have hmin_lt : min b (t i.castSucc) < min b (t i.succ) := by
      by_contra hle_min
      push Not at hle_min
      exact not_lt_of_ge (max_le_max_left a hle_min) hlt'
    have hti_lt_b : t i.castSucc < b := by
      by_contra hb_le
      push Not at hb_le
      have h1 : min b (t i.castSucc) = b := min_eq_left hb_le
      have h2 : min b (t i.succ) = b :=
        min_eq_left (le_trans hb_le (hmono (Fin.castSucc_lt_succ (i := i))).le)
      rw [h1, h2] at hmin_lt
      exact lt_irrefl b hmin_lt
    have h1 : t i.castSucc ≤ s i.castSucc :=
      le_max_of_le_right (le_min hti_lt_b.le le_rfl)
    have h2 : s i.succ ≤ t i.succ := max_le (lt_min_iff.1 ha_lt).2.le (min_le_right b _)
    exact (hpieces i).mono fun _ hu ↦ ⟨le_trans h1 hu.1, le_trans hu.2 h2⟩
  have hint_piece : ∀ i : Fin (n + 1),
      IntervalIntegrable (fun u ↦ ‖deriv γ u‖) volume (s i.castSucc) (s i.succ) := by
    intro i
    have hle : s i.castSucc ≤ s i.succ := hs_mono (Fin.castSucc_le_succ (i := i))
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · have hcd := hseg i hlt
      have hcont : ContinuousOn (fun u ↦ ‖derivWithin γ (Set.Icc (s i.castSucc) (s i.succ)) u‖)
          (Set.Icc (s i.castSucc) (s i.succ)) :=
        (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).norm
      have hint' : IntervalIntegrable
          (fun u ↦ ‖derivWithin γ (Set.Icc (s i.castSucc) (s i.succ)) u‖)
          volume (s i.castSucc) (s i.succ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rwa [uIcc_of_le hle]
      refine hint'.congr_ae ?_
      filter_upwards [ae_derivWithin_eq_deriv hle] with u hu
      rw [hu]
  have hsub : ∀ i : Fin (n + 1),
      ‖γ (s i.succ) - γ (s i.castSucc)‖ ≤ ∫ u in (s i.castSucc)..(s i.succ), ‖deriv γ u‖ := by
    intro i
    have hle : s i.castSucc ≤ s i.succ := hs_mono (Fin.castSucc_le_succ (i := i))
    rcases eq_or_lt_of_le hle with heq | hlt
    · simp [heq]
    · have hcd := hseg i hlt
      have hint_d : IntervalIntegrable (deriv γ) volume (s i.castSucc) (s i.succ) := by
        have hcont : ContinuousOn (derivWithin γ (Set.Icc (s i.castSucc) (s i.succ)))
            (Set.Icc (s i.castSucc) (s i.succ)) :=
          hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
        have hint' : IntervalIntegrable (derivWithin γ (Set.Icc (s i.castSucc) (s i.succ)))
            volume (s i.castSucc) (s i.succ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rwa [uIcc_of_le hle]
        exact hint'.congr_ae (ae_derivWithin_eq_deriv hle)
      have hftc : ∫ u in (s i.castSucc)..(s i.succ), deriv γ u =
          γ (s i.succ) - γ (s i.castSucc) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
          (fun u (hu : u ∈ Set.Ioo (s i.castSucc) (s i.succ)) ↦
            ((hcd.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt one_ne_zero).hasDerivAt)
          hint_d
          ((hcd.continuousOn.continuousWithinAt (left_mem_Icc.2 hle)).tendsto.mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hlt) Ioo_subset_Icc_self)))
          ((hcd.continuousOn.continuousWithinAt (right_mem_Icc.2 hle)).tendsto.mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hlt) Ioo_subset_Icc_self)))
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hle
  have hsum_int :
      ∑ i : Fin (n + 1), ∫ u in (s i.castSucc)..(s i.succ), ‖deriv γ u‖ =
        ∫ u in a..b, ‖deriv γ u‖ := by
    have h := fin_sum_integral_adjacent s (fun u ↦ ‖deriv γ u‖) hint_piece
    rwa [hs0, hs1] at h
  have htel : ∑ i : Fin (n + 1), (γ (s i.succ) - γ (s i.castSucc)) = γ b - γ a := by
    have h := fin_sum_sub (fun k : Fin (n + 2) ↦ γ (s k))
    rwa [hs0, hs1] at h
  calc
    ‖γ b - γ a‖ = ‖∑ i : Fin (n + 1), (γ (s i.succ) - γ (s i.castSucc))‖ := by rw [htel]
    _ ≤ ∑ i : Fin (n + 1), ‖γ (s i.succ) - γ (s i.castSucc)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (n + 1), ∫ u in (s i.castSucc)..(s i.succ), ‖deriv γ u‖ :=
      Finset.sum_le_sum fun i _ ↦ hsub i
    _ = ∫ u in a..b, ‖deriv γ u‖ := hsum_int

private lemma hasFDerivAt_norm_rpow_half {m : ℝ} (hm : 2 < m) (ζ : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ (m / 2)) L ζ ∧
      ‖L‖ ≤ (m / 2) * ‖ζ‖ ^ (m / 2 - 1) := by
  by_cases hζ : ζ = 0
  · subst hζ
    refine ⟨0, ?_, by simp only [norm_zero]; positivity⟩
    rw [hasFDerivAt_iff_tendsto]
    have hlim : Tendsto (fun x : ℂ ↦ ‖x‖ ^ (m / 2 - 1)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℂ ↦ ‖x‖ ^ (m / 2 - 1)) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
      have h0 : ‖(0 : ℂ)‖ ^ (m / 2 - 1) = 0 := by
        simp [Real.zero_rpow (by linarith : m / 2 - 1 ≠ 0)]
      rw [← h0]
      exact hc.continuousAt.tendsto
    refine hlim.congr fun x ↦ ?_
    simp only [sub_zero, zero_apply, norm_zero, Real.zero_rpow (by linarith : m / 2 ≠ 0),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    by_cases hx : x = 0
    · subst hx
      simp [Real.zero_rpow (by linarith : m / 2 - 1 ≠ 0)]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      calc
        ‖x‖ ^ (m / 2 - 1) = ‖x‖ ^ (-1 + m / 2) := by congr 1; ring
        _ = ‖x‖ ^ (-1 : ℝ) * ‖x‖ ^ (m / 2) := Real.rpow_add hxpos _ _
        _ = ‖x‖⁻¹ * ‖x‖ ^ (m / 2) := by rw [Real.rpow_neg_one]
  · have hζpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have hsq_pos : 0 < ‖ζ‖ ^ 2 := sq_pos_of_pos hζpos
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (m / 4))
        ((m / 4) * (‖ζ‖ ^ 2) ^ (m / 4 - 1)) (‖ζ‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hsq_pos.ne')
    have hd2 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ ζ).comp (ContinuousLinearMap.id ℝ ℂ)) ζ := by
      have h := (hasFDerivAt_id ζ).norm_sq
      simp only [id_eq] at h
      rwa [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat] at h
    have heq : (fun w : ℂ ↦ ‖w‖ ^ (m / 2)) =
        (fun s : ℝ ↦ s ^ (m / 4)) ∘ (fun w : ℂ ↦ ‖w‖ ^ 2) := by
      ext w
      simp only [Function.comp_apply]
      rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]
      ring_nf
    let L : ℂ →L[ℝ] ℝ := ((m / 4) * (‖ζ‖ ^ 2) ^ (m / 4 - 1)) •
      ((2 : ℝ) • (innerSL ℝ ζ).comp (ContinuousLinearMap.id ℝ ℂ))
    refine ⟨L, ?_, ?_⟩
    · rw [heq]
      exact hd1.comp_hasFDerivAt ζ hd2
    · dsimp [L]
      have hcomp_eq : (innerSL ℝ ζ).comp (ContinuousLinearMap.id ℝ ℂ) = innerSL ℝ ζ :=
        ContinuousLinearMap.comp_id _
      rw [hcomp_eq, norm_smul, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hrp : (‖ζ‖ ^ 2) ^ (m / 4 - 1) = ‖ζ‖ ^ (m / 2 - 2) := by
        rw [← Real.rpow_natCast ‖ζ‖ 2, ← Real.rpow_mul hζpos.le]
        ring_nf
      have hrp2 : ‖ζ‖ ^ (m / 2 - 2) * ‖ζ‖ = ‖ζ‖ ^ (m / 2 - 1) := by
        conv_rhs => rw [show m / 2 - 1 = (m / 2 - 2) + 1 by ring]
        rw [Real.rpow_add_one hζpos.ne']
      rw [hrp]
      calc
        m / 4 * ‖ζ‖ ^ (m / 2 - 2) * (2 * ‖ζ‖) = (m / 2) * (‖ζ‖ ^ (m / 2 - 2) * ‖ζ‖) := by ring
        _ ≤ (m / 2) * ‖ζ‖ ^ (m / 2 - 1) := by rw [hrp2]

private lemma radial_rpow_sub_le_integral {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Real.sqrt α * |‖γ b‖ ^ (m / 2) - ‖γ a‖ ^ (m / 2)| ≤
      ∫ t in a..b, ‖deriv γ t‖ / intrinsicScale m α (γ t) := by
  let F : ℂ → ℝ := fun ζ ↦ Real.sqrt α * ‖ζ‖ ^ (m / 2)
  have hF_deriv : ∀ ζ : ℂ, ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt F L ζ ∧
      ∀ v : ℂ, ‖L v‖ ≤ ‖v‖ / intrinsicScale m α ζ := by
    intro ζ
    rcases hasFDerivAt_norm_rpow_half hm ζ with ⟨L₀, hL₀, hnormL₀⟩
    refine ⟨Real.sqrt α • L₀, hL₀.const_smul (Real.sqrt α), fun v ↦ ?_⟩
    rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.sqrt_pos.2 hα)]
    have h1 : ‖L₀ v‖ ≤ (m / 2) * ‖ζ‖ ^ (m / 2 - 1) * ‖v‖ :=
      le_trans (L₀.le_opNorm v) (mul_le_mul_of_nonneg_right hnormL₀ (norm_nonneg v))
    have h2 : ‖ζ‖ ^ (m / 2 - 1) ≤ (max 1 ‖ζ‖) ^ (m / 2 - 1) :=
      Real.rpow_le_rpow (norm_nonneg ζ) (le_max_right 1 ‖ζ‖) (by linarith)
    have hsc_inv : Real.sqrt α * ((m / 2) * (max 1 ‖ζ‖) ^ (m / 2 - 1)) =
        1 / intrinsicScale m α ζ := by
      rw [intrinsicScale_def]
      have hmax : 0 < max 1 ‖ζ‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have hpow1 : (max 1 ‖ζ‖) ^ (m / 2 - 1) * (max 1 ‖ζ‖) ^ (1 - m / 2) = 1 := by
        rw [← Real.rpow_add hmax]; ring_nf; exact Real.rpow_zero _
      rw [eq_inv_of_mul_eq_one_left hpow1, one_div, mul_inv, inv_div]
      ring
    calc
      Real.sqrt α * ‖L₀ v‖
          ≤ Real.sqrt α * ((m / 2) * (max 1 ‖ζ‖) ^ (m / 2 - 1) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left (le_trans h1 ?_) (Real.sqrt_nonneg α)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith))
          (norm_nonneg v)
      _ = (Real.sqrt α * ((m / 2) * (max 1 ‖ζ‖) ^ (m / 2 - 1))) * ‖v‖ := by ring
      _ = (1 / intrinsicScale m α ζ) * ‖v‖ := by rw [hsc_inv]
      _ = ‖v‖ / intrinsicScale m α ζ := one_div_mul_eq_div _ _
  have hint_all :
      IntervalIntegrable (fun t ↦ ‖deriv γ t‖ / intrinsicScale m α (γ t)) volume a b :=
    (intervalIntegrable_bergmanIntegrand (by linarith : 0 < m) hα hγ).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc ha hb)
  rcases hγ with ⟨_, n, t, hmono, ht0, ht1, hpieces⟩
  let s : Fin (n + 2) → ℝ := fun k ↦ max a (min b (t k))
  have hs0 : s 0 = a := by simp [s, ht0, ha]
  have hs1 : s (Fin.last (n + 1)) = b := by simp [s, ht1, hab, hb]
  have hs_mono : Monotone s := fun i j hij ↦
    max_le_max_left a (min_le_min_left b (hmono.monotone hij))
  have hint_piece : ∀ i : Fin (n + 1),
      IntervalIntegrable (fun u ↦ ‖deriv γ u‖ / intrinsicScale m α (γ u)) volume
        (s i.castSucc) (s i.succ) := by
    intro i
    have hle : s i.castSucc ≤ s i.succ := hs_mono (Fin.castSucc_le_succ (i := i))
    exact hint_all.mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le hab]
      refine Set.Icc_subset_Icc ?_ ?_
      · rw [← hs0]; exact hs_mono (Fin.zero_le _)
      · rw [← hs1]; exact hs_mono (Fin.le_last _))
  have hsub : ∀ i : Fin (n + 1),
      |F (γ (s i.succ)) - F (γ (s i.castSucc))| ≤
        ∫ u in (s i.castSucc)..(s i.succ), ‖deriv γ u‖ / intrinsicScale m α (γ u) := by
    intro i
    have hle : s i.castSucc ≤ s i.succ := hs_mono (Fin.castSucc_le_succ (i := i))
    rcases eq_or_lt_of_le hle with heq | hlt
    · simp [heq]
    · have hlt' : max a (min b (t i.castSucc)) < max a (min b (t i.succ)) := hlt
      have ha_lt : a < min b (t i.succ) :=
        (lt_max_iff.1 (lt_of_le_of_lt (le_max_left a (min b (t i.castSucc))) hlt')).resolve_left
          (lt_irrefl a)
      have hmin_lt : min b (t i.castSucc) < min b (t i.succ) := by
        by_contra hle_min
        push Not at hle_min
        exact not_lt_of_ge (max_le_max_left a hle_min) hlt'
      have hti_lt_b : t i.castSucc < b := by
        by_contra hb_le
        push Not at hb_le
        have h1 : min b (t i.castSucc) = b := min_eq_left hb_le
        have h2 : min b (t i.succ) = b :=
          min_eq_left (le_trans hb_le (hmono (Fin.castSucc_lt_succ (i := i))).le)
        rw [h1, h2] at hmin_lt
        exact lt_irrefl b hmin_lt
      have h1 : t i.castSucc ≤ s i.castSucc :=
        le_max_of_le_right (le_min hti_lt_b.le le_rfl)
      have h2 : s i.succ ≤ t i.succ := max_le (lt_min_iff.1 ha_lt).2.le (min_le_right b _)
      have hcd : ContDiffOn ℝ 1 γ (Set.Icc (s i.castSucc) (s i.succ)) :=
        (hpieces i).mono fun _ hu ↦ ⟨le_trans h1 hu.1, le_trans hu.2 h2⟩
      have hF_cont : Continuous F :=
        continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))
      have hint_sub : IntervalIntegrable (fun u ↦ ‖deriv γ u‖ / intrinsicScale m α (γ u))
          volume (s i.castSucc) (s i.succ) :=
        hint_piece i
      have hd_sub : ∀ u ∈ Set.Ioo (s i.castSucc) (s i.succ),
          HasDerivAt (fun v ↦ F (γ v)) (deriv (fun v ↦ F (γ v)) u) u ∧
            ‖deriv (fun v ↦ F (γ v)) u‖ ≤ ‖deriv γ u‖ / intrinsicScale m α (γ u) := by
        intro u hu
        have hγu : HasDerivAt γ (deriv γ u) u :=
          ((hcd.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt one_ne_zero).hasDerivAt
        rcases hF_deriv (γ u) with ⟨L, hFL, hLb⟩
        have hcomp : HasDerivAt (fun v ↦ F (γ v)) (L (deriv γ u)) u := hFL.comp_hasDerivAt u hγu
        refine ⟨hcomp.deriv ▸ hcomp, ?_⟩
        rw [hcomp.deriv]
        exact hLb (deriv γ u)
      have hint_dF :
          IntervalIntegrable (deriv (fun v ↦ F (γ v))) volume (s i.castSucc) (s i.succ) := by
        refine hint_sub.mono_fun' (aestronglyMeasurable_deriv _ _) ?_
        rw [uIoc_of_le hle, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        have hioo : ∀ᵐ u ∂volume, u ∈ Set.Ioc (s i.castSucc) (s i.succ) ↔
            u ∈ Set.Ioo (s i.castSucc) (s i.succ) := by
          filter_upwards
            [(Ioo_ae_eq_Ioc (μ := volume) (a := s i.castSucc) (b := s i.succ)).symm] with u hu
          exact hu
        filter_upwards [hioo] with u hu hmem
        exact (hd_sub u (hu.mp hmem)).2
      have hF_cd : ContinuousOn (fun v ↦ F (γ v)) (Set.Icc (s i.castSucc) (s i.succ)) :=
        hF_cont.comp_continuousOn hcd.continuousOn
      have hftc : ∫ u in (s i.castSucc)..(s i.succ), deriv (fun v ↦ F (γ v)) u =
          F (γ (s i.succ)) - F (γ (s i.castSucc)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
          (fun u hu ↦ (hd_sub u hu).1) hint_dF
          ((hF_cd.continuousWithinAt (left_mem_Icc.2 hle)).tendsto.mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hlt) Ioo_subset_Icc_self)))
          ((hF_cd.continuousWithinAt (right_mem_Icc.2 hle)).tendsto.mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hlt) Ioo_subset_Icc_self)))
      calc
        |F (γ (s i.succ)) - F (γ (s i.castSucc))|
            = ‖∫ u in (s i.castSucc)..(s i.succ), deriv (fun v ↦ F (γ v)) u‖ := by
          rw [hftc, Real.norm_eq_abs]
        _ ≤ ∫ u in (s i.castSucc)..(s i.succ), ‖deriv (fun v ↦ F (γ v)) u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
        _ ≤ ∫ u in (s i.castSucc)..(s i.succ), ‖deriv γ u‖ / intrinsicScale m α (γ u) := by
          refine intervalIntegral.integral_mono_ae_restrict hle hint_dF.norm hint_sub ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          have hioo : ∀ᵐ u ∂volume, u ∈ Set.Icc (s i.castSucc) (s i.succ) ↔
              u ∈ Set.Ioo (s i.castSucc) (s i.succ) := by
            filter_upwards
              [(Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc).symm] with u hu
            exact hu
          filter_upwards [hioo] with u hu hmem
          exact (hd_sub u (hu.mp hmem)).2
  have hsum_int :
      ∑ i : Fin (n + 1), ∫ u in (s i.castSucc)..(s i.succ), ‖deriv γ u‖ / intrinsicScale m α (γ u) =
        ∫ u in a..b, ‖deriv γ u‖ / intrinsicScale m α (γ u) := by
    have h := fin_sum_integral_adjacent s (fun u ↦ ‖deriv γ u‖ / intrinsicScale m α (γ u))
      hint_piece
    rwa [hs0, hs1] at h
  have htel :
      ∑ i : Fin (n + 1), (F (γ (s i.succ)) - F (γ (s i.castSucc))) = F (γ b) - F (γ a) := by
    have h := fin_sum_sub (fun k : Fin (n + 2) ↦ F (γ (s k)))
    rwa [hs0, hs1] at h
  have hF_diff :
      F (γ b) - F (γ a) = Real.sqrt α * (‖γ b‖ ^ (m / 2) - ‖γ a‖ ^ (m / 2)) := by
    dsimp [F]; ring
  calc
    Real.sqrt α * |‖γ b‖ ^ (m / 2) - ‖γ a‖ ^ (m / 2)|
        = |F (γ b) - F (γ a)| := by
      rw [hF_diff, abs_mul, abs_of_pos (Real.sqrt_pos.2 hα)]
    _ = |∑ i : Fin (n + 1), (F (γ (s i.succ)) - F (γ (s i.castSucc)))| := by rw [htel]
    _ ≤ ∑ i : Fin (n + 1), |F (γ (s i.succ)) - F (γ (s i.castSucc))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1),
          ∫ u in (s i.castSucc)..(s i.succ), ‖deriv γ u‖ / intrinsicScale m α (γ u) :=
      Finset.sum_le_sum fun i _ ↦ hsub i
    _ = ∫ u in a..b, ‖deriv γ u‖ / intrinsicScale m α (γ u) := hsum_int

private lemma bergmanDist_arc_le {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z' w : ℂ} (hz' : 1 ≤ ‖z'‖) (hnorm : ‖w‖ = ‖z'‖) :
    bergmanDist m α z' w ≤ ((m * Real.sqrt α) / 2) * ‖w‖ ^ (m / 2 - 1) * (Real.pi * ‖w‖) := by
  have hz'ne : z' ≠ 0 := norm_pos_iff.1 (by linarith)
  let u : ℂ := w / z'
  have hunorm : ‖u‖ = 1 := by simp [u, hnorm, hz'ne]
  let θ : ℝ := Complex.arg u
  have hθabs : |θ| ≤ Real.pi := abs_le.2 ⟨(Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩
  have hu_exp : u = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hunorm] at h
    simpa [θ] using h.symm
  let γ : ℝ → ℂ := fun t ↦ z' * Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I)
  have hγ : IsPiecewiseC1Curve γ := by
    have hcd_re : ContDiff ℝ 1 (fun s : ℝ ↦ ((s * θ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)
    exact isPiecewiseC1Curve_of_contDiffOn (ContDiff.contDiffOn
      (contDiff_const.mul (Complex.contDiff_exp.comp (hcd_re.mul contDiff_const))))
  have hγ0 : γ 0 = z' := by simp [γ]
  have hγ1 : γ 1 = w := by
    simp only [γ, one_mul, ← hu_exp, u]
    exact mul_div_cancel₀ w hz'ne
  have hdist : bergmanDist m α z' w ≤ bergmanCurveLength m α γ := by
    rw [← hγ0, ← hγ1]
    exact bergmanDist_le_curveLength (by linarith) hα hγ
  have hnorm_t : ∀ t : ℝ, ‖γ t‖ = ‖w‖ := by
    intro t
    dsimp only [γ]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hnorm]
  have hderiv_t : ∀ t : ℝ, ‖deriv γ t‖ = ‖w‖ * |θ| := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ ((s * θ : ℝ) : ℂ) * Complex.I) ((θ : ℂ) * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by simpa using (hasDerivAt_id t).mul_const θ
      convert (h1.ofReal_comp).mul_const Complex.I using 1
    have hd2 : HasDerivAt γ (z' * (Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) *
        ((θ : ℂ) * Complex.I))) t :=
      (Complex.hasDerivAt_exp _ |>.comp t hd1).const_mul z'
    rw [hd2.deriv, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hnorm]
    ring
  have hsc_t : ∀ t : ℝ, intrinsicScale m α (γ t) = (2 / (m * Real.sqrt α)) * ‖w‖ ^ (1 - m / 2) := by
    intro t
    have hw1 : 1 ≤ ‖γ t‖ := by rw [hnorm_t t, hnorm]; exact hz'
    rw [intrinsicScale_of_one_le_norm m α hw1, hnorm_t t]
  have hbound_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv γ t‖ / intrinsicScale m α (γ t) ≤
        ((m * Real.sqrt α) / 2) * ‖w‖ ^ (m / 2 - 1) * (Real.pi * ‖w‖) := by
    intro t _
    rw [hderiv_t t, hsc_t t]
    have hwpos : 0 < ‖w‖ := by linarith
    have hm_ne : m * Real.sqrt α ≠ 0 := by positivity
    have hrp_ne : ‖w‖ ^ (1 - m / 2) ≠ 0 := (Real.rpow_pos_of_pos hwpos _).ne'
    have hpow1 : ‖w‖ ^ (m / 2 - 1) * ‖w‖ ^ (1 - m / 2) = 1 := by
      rw [← Real.rpow_add hwpos]; ring_nf; exact Real.rpow_zero _
    have heq : (‖w‖ * |θ|) / ((2 / (m * Real.sqrt α)) * ‖w‖ ^ (1 - m / 2)) =
        ((m * Real.sqrt α) / 2) * ‖w‖ ^ (m / 2 - 1) * (|θ| * ‖w‖) := by
      calc
        (‖w‖ * |θ|) / ((2 / (m * Real.sqrt α)) * ‖w‖ ^ (1 - m / 2))
            = ((m * Real.sqrt α) / 2) * (|θ| * ‖w‖) / ‖w‖ ^ (1 - m / 2) := by
              field_simp [hm_ne, hrp_ne]
        _ = ((m * Real.sqrt α) / 2) * (|θ| * ‖w‖) * ‖w‖ ^ (m / 2 - 1) /
              (‖w‖ ^ (1 - m / 2) * ‖w‖ ^ (m / 2 - 1)) := by
              rw [mul_div_mul_right _ _ (Real.rpow_pos_of_pos hwpos _).ne']
        _ = ((m * Real.sqrt α) / 2) * ‖w‖ ^ (m / 2 - 1) * (|θ| * ‖w‖) := by
              rw [mul_comm (‖w‖ ^ (1 - m / 2)), hpow1, div_one]; ring
    rw [heq]
    have hpre : 0 ≤ ((m * Real.sqrt α) / 2) * ‖w‖ ^ (m / 2 - 1) := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθabs hwpos.le) hpre
  have hint : bergmanCurveLength m α γ ≤
      ∫ _ in (0 : ℝ)..1, ((m * Real.sqrt α) / 2) * ‖w‖ ^ (m / 2 - 1) * (Real.pi * ‖w‖) :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_bergmanIntegrand (by linarith : 0 < m) hα hγ)
      intervalIntegrable_const hbound_t
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint
  linarith

private lemma intervalIntegrable_norm_deriv {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ) :
    IntervalIntegrable (fun t ↦ ‖deriv γ t‖) volume 0 1 := by
  rcases hγ with ⟨_, n, t, hmono, ht0, ht1, hpieces⟩
  have hsub : ∀ i : Fin (n + 1),
      IntervalIntegrable (fun s ↦ ‖deriv γ s‖) volume (t i.castSucc) (t i.succ) := by
    intro i
    have hab : t i.castSucc < t i.succ := hmono (Fin.castSucc_lt_succ (i := i))
    have hcont : ContinuousOn (fun s ↦ ‖derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s‖)
        (Set.Icc (t i.castSucc) (t i.succ)) :=
      ((hpieces i).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
    have hint : IntervalIntegrable
        (fun s ↦ ‖derivWithin γ (Set.Icc (t i.castSucc) (t i.succ)) s‖)
        volume (t i.castSucc) (t i.succ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hab.le]
    refine hint.congr_ae ?_
    filter_upwards [ae_derivWithin_eq_deriv hab.le] with s hs
    rw [hs]
  have hsum := fin_intervalIntegrable_of_pieces t (fun s ↦ ‖deriv γ s‖) hsub
  rwa [ht0, ht1] at hsum

private lemma le_bergmanDist_of_forall_curve {m α : ℝ} {z w : ℂ} {B : ℝ}
    (h : ∀ γ : ℝ → ℂ, IsPiecewiseC1Curve γ → γ 0 = z → γ 1 = w → B ≤ bergmanCurveLength m α γ) :
    B ≤ bergmanDist m α z w := by
  have hne : {L : ℝ | ∃ γ : ℝ → ℂ, IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = w ∧
      bergmanCurveLength m α γ = L}.Nonempty :=
    ⟨_, fun t : ℝ ↦ (1 - t) • z + t • w, isPiecewiseC1Curve_line z w, by simp, by simp, rfl⟩
  exact le_csInf hne (by rintro L ⟨γ, hγ, hγ0, hγ1, rfl⟩; exact h γ hγ hγ0 hγ1)

private lemma exists_curve_lt_of_bergmanDist_lt {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {z w : ℂ} {r : ℝ} (h : bergmanDist m α z w < r) :
    ∃ γ : ℝ → ℂ, IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = w ∧ bergmanCurveLength m α γ < r := by
  have hne : {L : ℝ | ∃ γ : ℝ → ℂ, IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = w ∧
      bergmanCurveLength m α γ = L}.Nonempty :=
    ⟨_, fun t : ℝ ↦ (1 - t) • z + t • w, isPiecewiseC1Curve_line z w, by simp, by simp, rfl⟩
  have hbdd : BddBelow {L : ℝ | ∃ γ : ℝ → ℂ, IsPiecewiseC1Curve γ ∧ γ 0 = z ∧ γ 1 = w ∧
      bergmanCurveLength m α γ = L} :=
    ⟨0, by rintro L ⟨γ, _, _, _, rfl⟩; exact bergmanCurveLength_nonneg hm hα γ⟩
  rcases (csInf_lt_iff hbdd hne).1 h with ⟨_, ⟨γ, hγ, hγ0, hγ1, rfl⟩, hLr⟩
  exact ⟨γ, hγ, hγ0, hγ1, hLr⟩

private lemma bergmanCurveLength_ge_of_stay {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖z‖ / 4 ≤ ‖γ t‖) :
    ((m * Real.sqrt α) / 2) * (4 : ℝ) ^ (1 - m / 2) * ‖z‖ ^ (m / 2 - 1) * ‖γ 1 - γ 0‖ ≤
      bergmanCurveLength m α γ := by
  let A := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  have hsc_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      A * (4 : ℝ) ^ (1 - m / 2) * ‖z‖ ^ (m / 2 - 1) * ‖deriv γ t‖ ≤
        ‖deriv γ t‖ / intrinsicScale m α (γ t) := by
    intro t ht
    have hmax_ge : ‖z‖ / 4 ≤ max 1 ‖γ t‖ := le_trans (hstay t ht) (le_max_right 1 _)
    have hrp_ge : (‖z‖ / 4) ^ (m / 2 - 1) ≤ (max 1 ‖γ t‖) ^ (m / 2 - 1) :=
      Real.rpow_le_rpow (by positivity) hmax_ge (by linarith)
    rw [div_eq_mul_inv ‖deriv γ t‖ _, intrinsicScale_def]
    have hmax_pos : 0 < max 1 ‖γ t‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hinv : ((2 / (m * Real.sqrt α)) * (max 1 ‖γ t‖) ^ (1 - m / 2))⁻¹ =
        A * (max 1 ‖γ t‖) ^ (m / 2 - 1) := by
      dsimp [A]
      calc
        ((2 / (m * Real.sqrt α)) * (max 1 ‖γ t‖) ^ (1 - m / 2))⁻¹
            = ((m * Real.sqrt α) / 2) * ((max 1 ‖γ t‖) ^ (1 - m / 2))⁻¹ := by
              rw [mul_inv, inv_div]
        _ = ((m * Real.sqrt α) / 2) * (max 1 ‖γ t‖) ^ (m / 2 - 1) := by
              rw [← Real.rpow_neg hmax_pos.le]; congr 2; ring
    have hdiv4 : ‖z‖ / 4 = ‖z‖ * (4 : ℝ)⁻¹ := div_eq_mul_inv ‖z‖ 4
    rw [hdiv4, Real.mul_rpow (norm_nonneg z) (by positivity),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm] at hrp_ge
    rw [hinv]
    have hstep : A * ((4 : ℝ) ^ (-(m / 2 - 1)) * ‖z‖ ^ (m / 2 - 1)) ≤
        A * (max 1 ‖γ t‖) ^ (m / 2 - 1) :=
      mul_le_mul_of_nonneg_left hrp_ge hA.le
    have hexp_eq : -(m / 2 - 1) = 1 - m / 2 := by ring
    rw [hexp_eq] at hstep
    nlinarith [norm_nonneg (deriv γ t)]
  have hint_mono :
      ∫ t in (0 : ℝ)..1, A * (4 : ℝ) ^ (1 - m / 2) * ‖z‖ ^ (m / 2 - 1) * ‖deriv γ t‖ ≤
        bergmanCurveLength m α γ :=
    intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_norm_deriv hγ).const_mul _)
      (intervalIntegrable_bergmanIntegrand (by linarith : 0 < m) hα hγ) hsc_bound
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hnorm_sub := norm_sub_le_integral_norm_deriv hγ le_rfl zero_le_one le_rfl
  have hpre : 0 ≤ A * (4 : ℝ) ^ (1 - m / 2) * ‖z‖ ^ (m / 2 - 1) := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left hnorm_sub hpre) hint_mono

private lemma bergmanCurveLength_ge_of_norm_lt {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} {γ : ℝ → ℂ} (hγ : IsPiecewiseC1Curve γ) (hγ0 : γ 0 = z)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (hlt : ‖γ t₀‖ < ‖z‖ / 4) :
    ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) * ‖z‖ ^ (m / 2) ≤
      bergmanCurveLength m α γ := by
  have hrad := radial_rpow_sub_le_integral hm hα hγ le_rfl ht₀.1 ht₀.2
  rw [hγ0] at hrad
  have hsplit : bergmanCurveLength m α γ =
      (∫ t in (0 : ℝ)..t₀, ‖deriv γ t‖ / intrinsicScale m α (γ t)) +
        ∫ t in t₀..1, ‖deriv γ t‖ / intrinsicScale m α (γ t) := by
    have hint := intervalIntegrable_bergmanIntegrand (by linarith : 0 < m) hα hγ
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le ht₀.1, uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right ht₀.2))
      (hint.mono_set (by
        rw [uIcc_of_le ht₀.2, uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left ht₀.1))).symm
  have hnonneg2 : 0 ≤ ∫ t in t₀..1, ‖deriv γ t‖ / intrinsicScale m α (γ t) :=
    intervalIntegral.integral_nonneg ht₀.2 fun t _ ↦
      div_nonneg (norm_nonneg _) (intrinsicScale_pos (by linarith : 0 < m) hα (γ t)).le
  have hgt0_rpow : ‖γ t₀‖ ^ (m / 2) ≤ (4 : ℝ) ^ (-(m / 2)) * ‖z‖ ^ (m / 2) := by
    have h1 : ‖γ t₀‖ ^ (m / 2) ≤ (‖z‖ / 4) ^ (m / 2) :=
      Real.rpow_le_rpow (norm_nonneg _) hlt.le (by linarith)
    have hdiv4 : ‖z‖ / 4 = ‖z‖ * (4 : ℝ)⁻¹ := div_eq_mul_inv ‖z‖ 4
    rw [hdiv4, Real.mul_rpow (norm_nonneg z) (by positivity),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at h1
    linarith
  have habs_ge :
      (1 - (4 : ℝ) ^ (-(m / 2))) * ‖z‖ ^ (m / 2) ≤ |‖γ t₀‖ ^ (m / 2) - ‖z‖ ^ (m / 2)| := by
    have := neg_le_abs (‖γ t₀‖ ^ (m / 2) - ‖z‖ ^ (m / 2))
    linarith
  calc
    ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) * ‖z‖ ^ (m / 2)
        = Real.sqrt α * ((1 - (4 : ℝ) ^ (-(m / 2))) * ‖z‖ ^ (m / 2)) := by ring
    _ ≤ Real.sqrt α * |‖γ t₀‖ ^ (m / 2) - ‖z‖ ^ (m / 2)| :=
      mul_le_mul_of_nonneg_left habs_ge (Real.sqrt_nonneg α)
    _ ≤ bergmanCurveLength m α γ := by linarith

private lemma near_shell_lower_of_general {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw_upper : ‖w‖ ≤ (3 / 2 : ℝ) * ‖z‖) :
    min (((m * Real.sqrt α) / 2) * (4 : ℝ) ^ (1 - m / 2) * (2 : ℝ) ^ (1 - m / 2))
        ((2 / 5 : ℝ) * ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) * (2 : ℝ) ^ (1 - m / 2)) *
      (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) ≤ bergmanDist m α z w := by
  let A := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let c₁a := A * (4 : ℝ) ^ (1 - m / 2) * (2 : ℝ) ^ (1 - m / 2)
  let c₁b := (2 / 5 : ℝ) * ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) * (2 : ℝ) ^ (1 - m / 2)
  have h1z_le : (1 + ‖z‖) ^ (m / 2 - 1) ≤ (2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) := by
    have h1 : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ m / 2 - 1)
    rwa [Real.mul_rpow zero_le_two (norm_nonneg z)] at h2
  have hz_ge_1z : (2 : ℝ) ^ (1 - m / 2) * (1 + ‖z‖) ^ (m / 2 - 1) ≤ ‖z‖ ^ (m / 2 - 1) := by
    have hpos : 0 < (2 : ℝ) ^ (1 - m / 2) := Real.rpow_pos_of_pos two_pos _
    have hinv : (2 : ℝ) ^ (1 - m / 2) * (2 : ℝ) ^ (m / 2 - 1) = 1 := by
      rw [← Real.rpow_add two_pos]; ring_nf; exact Real.rpow_zero 2
    calc
      (2 : ℝ) ^ (1 - m / 2) * (1 + ‖z‖) ^ (m / 2 - 1)
          ≤ (2 : ℝ) ^ (1 - m / 2) * ((2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) :=
        mul_le_mul_of_nonneg_left h1z_le hpos.le
      _ = ‖z‖ ^ (m / 2 - 1) := by rw [← mul_assoc, hinv, one_mul]
  refine le_bergmanDist_of_forall_curve fun γ hγ hγ0 hγ1 ↦ ?_
  by_cases hstay : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖z‖ / 4 ≤ ‖γ t‖
  · have hlen := bergmanCurveLength_ge_of_stay hm hα hz hγ hstay
    rw [hγ0, hγ1, norm_sub_rev] at hlen
    calc
      min c₁a c₁b * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1))
          ≤ c₁a * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = A * (4 : ℝ) ^ (1 - m / 2) * ((2 : ℝ) ^ (1 - m / 2) * (1 + ‖z‖) ^ (m / 2 - 1)) *
            ‖z - w‖ := by dsimp [c₁a]; ring
      _ ≤ A * (4 : ℝ) ^ (1 - m / 2) * ‖z‖ ^ (m / 2 - 1) * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_ge_1z (by positivity))
          (norm_nonneg _)
      _ ≤ bergmanCurveLength m α γ := hlen
  · push Not at hstay
    rcases hstay with ⟨t₀, ht₀, hlt⟩
    have hlen := bergmanCurveLength_ge_of_norm_lt hm hα hγ hγ0 ht₀ hlt
    have hzw_le : ‖z - w‖ ≤ (5 / 2 : ℝ) * ‖z‖ := by
      calc
        ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
        _ ≤ ‖z‖ + (3 / 2 : ℝ) * ‖z‖ := by linarith
        _ = (5 / 2 : ℝ) * ‖z‖ := by ring
    have hz_rpow_split : ‖z‖ ^ (m / 2) = ‖z‖ * ‖z‖ ^ (m / 2 - 1) := by
      conv_lhs => rw [show m / 2 = (m / 2 - 1) + 1 by ring]
      rw [Real.rpow_add_one (by linarith), mul_comm]
    have hpos_coef : 0 ≤ (1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α := by
      have : (4 : ℝ) ^ (-(m / 2)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      positivity
    calc
      min c₁a c₁b * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1))
          ≤ c₁b * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) *
            (((2 / 5 : ℝ) * ‖z - w‖) * ((2 : ℝ) ^ (1 - m / 2) * (1 + ‖z‖) ^ (m / 2 - 1))) := by
        dsimp [c₁b]; ring
      _ ≤ ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) * (‖z‖ * ‖z‖ ^ (m / 2 - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpos_coef
        exact mul_le_mul (by linarith) hz_ge_1z (by positivity) (by positivity)
      _ = ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) * ‖z‖ ^ (m / 2) := by rw [← hz_rpow_split]
      _ ≤ bergmanCurveLength m α γ := hlen

public section

/-- Two-sided intrinsic distance estimate on nearby radial shells (`|‖z‖ - ‖w‖| < ‖z‖ / 2`)
for `1 ≤ ‖z‖` and `1 ≤ ‖w‖`. -/
theorem bergmanDist_asymp_near_shell {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z w : ℂ, 1 ≤ ‖z‖ → 1 ≤ ‖w‖ → |‖z‖ - ‖w‖| < ‖z‖ / 2 →
        c₁ * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) ≤ bergmanDist m α z w ∧
          bergmanDist m α z w ≤ c₂ * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := by
  let A := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let c₁a := A * (4 : ℝ) ^ (1 - m / 2) * (2 : ℝ) ^ (1 - m / 2)
  let c₁b := (2 / 5 : ℝ) * ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) * (2 : ℝ) ^ (1 - m / 2)
  let c₁ := min c₁a c₁b
  let c₂ := A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (1 + 3 * Real.pi)
  have hc₁b : 0 < c₁b := by
    have : (4 : ℝ) ^ (-(m / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp [c₁b]; positivity
  have hc₁ : 0 < c₁ := lt_min (by positivity) hc₁b
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    refine le_trans (min_le_left _ _) ?_
    have h4 : (4 : ℝ) ^ (1 - m / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (1 - m / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h32 : 1 ≤ (3 / 2 : ℝ) ^ (m / 2 - 1) := Real.one_le_rpow (by norm_num) (by linarith)
    have hpi : 1 ≤ 1 + 3 * Real.pi := by linarith [Real.pi_pos]
    have h2_nonneg : 0 ≤ (2 : ℝ) ^ (1 - m / 2) := by positivity
    dsimp [c₁a, c₂]
    calc
      A * (4 : ℝ) ^ (1 - m / 2) * (2 : ℝ) ^ (1 - m / 2) ≤ A * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 hA.le) h2 h2_nonneg (by positivity)
      _ ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (1 + 3 * Real.pi) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h32 hA.le) hpi zero_le_one (by positivity)
  refine ⟨c₁, c₂, hc₁, hc₁_le_c₂, fun z w hz hw hshell ↦ ?_⟩
  have hw_upper : ‖w‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by linarith [(abs_lt.1 hshell).1]
  refine ⟨near_shell_lower_of_general hm hα hz hw_upper, ?_⟩
  have h1z_ge : ‖z‖ ^ (m / 2 - 1) ≤ (1 + ‖z‖) ^ (m / 2 - 1) :=
    Real.rpow_le_rpow (norm_nonneg z) (by linarith) (by linarith)
  have h32z : 1 ≤ (3 / 2 : ℝ) * ‖z‖ := by linarith
  have hz_32z : ‖z‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by linarith
  by_cases hclose : ‖z - w‖ ≤ ‖z‖ / 2
  · have hline := bergmanDist_line_le hm hα h32z hz_32z hw_upper
    have hrp : ((3 / 2 : ℝ) * ‖z‖) ^ (m / 2 - 1) =
        (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) :=
      Real.mul_rpow (by norm_num) (norm_nonneg z)
    rw [hrp] at hline
    have hpi : 1 ≤ 1 + 3 * Real.pi := by linarith [Real.pi_pos]
    calc
      bergmanDist m α z w ≤ A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) * ‖w - z‖ := hline
      _ = A * (3 / 2 : ℝ) ^ (m / 2 - 1) * 1 * (‖z - w‖ * ‖z‖ ^ (m / 2 - 1)) := by
        rw [norm_sub_rev]; ring
      _ ≤ c₂ * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := by
        dsimp [c₂]
        exact mul_le_mul (by nlinarith)
          (mul_le_mul_of_nonneg_left h1z_ge (norm_nonneg _)) (by positivity) (by positivity)
  · push Not at hclose
    have hzne : z ≠ 0 := norm_pos_iff.1 (by linarith)
    let z' : ℂ := ((‖w‖ / ‖z‖ : ℝ) : ℂ) * z
    have hz'norm : ‖z'‖ = ‖w‖ := by
      simp [z', div_mul_cancel₀ _ (norm_pos_iff.2 hzne).ne']
    have hrad := bergmanDist_line_le hm hα h32z hz_32z (by rw [hz'norm]; exact hw_upper)
    have hz'diff : ‖z' - z‖ ≤ ‖z - w‖ := by
      have heq : z' - z = (((‖w‖ - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z := by
        have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hzne).ne'
        dsimp [z']
        push_cast
        rw [sub_div, div_self hzc, sub_mul, one_mul]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (norm_pos_iff.2 hzne), div_mul_cancel₀ _ (norm_pos_iff.2 hzne).ne', abs_sub_comm]
      exact abs_norm_sub_norm_le z w
    have harc := bergmanDist_arc_le hm hα (by rw [hz'norm]; exact hw) hz'norm.symm
    have htri := bergmanDist_triangle (by linarith : 0 < m) hα z z' w
    have hw_rpow : ‖w‖ ^ (m / 2 - 1) ≤ (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) := by
      calc
        ‖w‖ ^ (m / 2 - 1) ≤ ((3 / 2 : ℝ) * ‖z‖) ^ (m / 2 - 1) :=
          Real.rpow_le_rpow (norm_nonneg w) hw_upper (by linarith)
        _ = (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) :=
          Real.mul_rpow (by norm_num) (norm_nonneg z)
    have hrp32 : ((3 / 2 : ℝ) * ‖z‖) ^ (m / 2 - 1) =
        (3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1) :=
      Real.mul_rpow (by norm_num) (norm_nonneg z)
    rw [hrp32] at hrad
    have h1 : bergmanDist m α z z' ≤
        A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := by
      calc
        bergmanDist m α z z'
            ≤ A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) * ‖z' - z‖ := hrad
        _ ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := by
          have := mul_le_mul hz'diff h1z_ge (by positivity) (norm_nonneg _)
          nlinarith [show 0 ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) by positivity]
    have h2 : bergmanDist m α z' w ≤
        A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (3 * Real.pi) * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := by
      have hpi_w : Real.pi * ‖w‖ ≤ 3 * Real.pi * ‖z - w‖ := by nlinarith [Real.pi_pos]
      calc
        bergmanDist m α z' w ≤ A * ‖w‖ ^ (m / 2 - 1) * (Real.pi * ‖w‖) := harc
        _ ≤ A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) * (3 * Real.pi * ‖z - w‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw_rpow hA.le) hpi_w (by positivity) (by positivity)
        _ ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (3 * Real.pi) *
              (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := by
          have hpre : 0 ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (3 * Real.pi) := by positivity
          calc
            A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) * (3 * Real.pi * ‖z - w‖)
                = A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (3 * Real.pi) *
                    (‖z - w‖ * ‖z‖ ^ (m / 2 - 1)) := by ring
            _ ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (3 * Real.pi) *
                  (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1z_ge (norm_nonneg _)) hpre
    calc
      bergmanDist m α z w ≤ bergmanDist m α z z' + bergmanDist m α z' w := htri
      _ ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) +
            A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (3 * Real.pi) *
              (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := add_le_add h1 h2
      _ = c₂ * (‖z - w‖ * (1 + ‖z‖) ^ (m / 2 - 1)) := by dsimp [c₂]; ring

/-- Two-sided intrinsic distance estimate across separated radial shells (`‖z‖ / 2 ≤ |‖z‖ - ‖w‖|`)
for `1 ≤ ‖z‖` and `1 ≤ ‖w‖`. -/
theorem bergmanDist_asymp_far_shell {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z w : ℂ, 1 ≤ ‖z‖ → 1 ≤ ‖w‖ → ‖z‖ / 2 ≤ |‖z‖ - ‖w‖| →
        c₁ * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) ≤ bergmanDist m α z w ∧
          bergmanDist m α z w ≤ c₂ * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) := by
  let A := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let c₁ := ((1 - (2 / 3 : ℝ) ^ (m / 2)) * Real.sqrt α) / 2
  let c₂ := max c₁ A
  have h23 : (2 / 3 : ℝ) ^ (m / 2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁, c₂, hc₁, le_max_left c₁ A, fun z w hz hw hfar ↦ ?_⟩
  constructor
  · refine le_bergmanDist_of_forall_curve fun γ hγ hγ0 hγ1 ↦ ?_
    have hrad := radial_rpow_sub_le_integral hm hα hγ le_rfl zero_le_one le_rfl
    rw [hγ0, hγ1] at hrad
    have hdiff_ge : ((1 - (2 / 3 : ℝ) ^ (m / 2)) / 2) * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) ≤
        |‖w‖ ^ (m / 2) - ‖z‖ ^ (m / 2)| := by
      rcases le_total ‖z‖ ‖w‖ with hzw | hwz
      · have hw_ge : (3 / 2 : ℝ) * ‖z‖ ≤ ‖w‖ := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hfar
          linarith
        have hratio : ‖z‖ ^ (m / 2) ≤ (2 / 3 : ℝ) ^ (m / 2) * ‖w‖ ^ (m / 2) := by
          calc
            ‖z‖ ^ (m / 2) ≤ ((2 / 3 : ℝ) * ‖w‖) ^ (m / 2) :=
              Real.rpow_le_rpow (norm_nonneg z) (by linarith) (by linarith)
            _ = (2 / 3 : ℝ) ^ (m / 2) * ‖w‖ ^ (m / 2) :=
              Real.mul_rpow (by norm_num) (norm_nonneg w)
        have hz_nonneg : 0 ≤ ‖z‖ ^ (m / 2) := Real.rpow_nonneg (norm_nonneg z) _
        have hw_nonneg : 0 ≤ ‖w‖ ^ (m / 2) := Real.rpow_nonneg (norm_nonneg w) _
        have hzw_rpow : ‖z‖ ^ (m / 2) ≤ ‖w‖ ^ (m / 2) :=
          Real.rpow_le_rpow (norm_nonneg z) hzw (by positivity)
        have hle := le_abs_self (‖w‖ ^ (m / 2) - ‖z‖ ^ (m / 2))
        nlinarith
      · have hw_le : ‖w‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
          rw [abs_of_nonneg (by linarith)] at hfar
          linarith
        have hratio : ‖w‖ ^ (m / 2) ≤ (2 / 3 : ℝ) ^ (m / 2) * ‖z‖ ^ (m / 2) := by
          calc
            ‖w‖ ^ (m / 2) ≤ ((2 / 3 : ℝ) * ‖z‖) ^ (m / 2) :=
              Real.rpow_le_rpow (norm_nonneg w) (by linarith) (by linarith)
            _ = (2 / 3 : ℝ) ^ (m / 2) * ‖z‖ ^ (m / 2) :=
              Real.mul_rpow (by norm_num) (norm_nonneg z)
        have hwz_rpow : ‖w‖ ^ (m / 2) ≤ ‖z‖ ^ (m / 2) :=
          Real.rpow_le_rpow (norm_nonneg w) hwz (by positivity)
        have hle := neg_le_abs (‖w‖ ^ (m / 2) - ‖z‖ ^ (m / 2))
        nlinarith [Real.rpow_nonneg (norm_nonneg z) (m / 2), hwz_rpow]
    calc
      c₁ * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2))
          = Real.sqrt α *
              (((1 - (2 / 3 : ℝ) ^ (m / 2)) / 2) * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2))) := by
        dsimp [c₁]; ring
      _ ≤ Real.sqrt α * |‖w‖ ^ (m / 2) - ‖z‖ ^ (m / 2)| :=
        mul_le_mul_of_nonneg_left hdiff_ge (Real.sqrt_nonneg α)
      _ ≤ bergmanCurveLength m α γ := hrad
  · have htri := bergmanDist_triangle (by linarith : 0 < m) hα z 0 w
    have hz0 := bergmanDist_line_le hm hα hz le_rfl (by simp : ‖(0 : ℂ)‖ ≤ ‖z‖)
    have h0w := bergmanDist_line_le hm hα hw (by simp : ‖(0 : ℂ)‖ ≤ ‖w‖) le_rfl
    simp only [zero_sub, sub_zero, norm_neg] at hz0 h0w
    have hzr : ‖z‖ ^ (m / 2 - 1) * ‖z‖ = ‖z‖ ^ (m / 2) := by
      conv_rhs => rw [show m / 2 = (m / 2 - 1) + 1 by ring]
      rw [Real.rpow_add_one (by linarith)]
    have hwr : ‖w‖ ^ (m / 2 - 1) * ‖w‖ = ‖w‖ ^ (m / 2) := by
      conv_rhs => rw [show m / 2 = (m / 2 - 1) + 1 by ring]
      rw [Real.rpow_add_one (by linarith)]
    rw [mul_assoc, hzr] at hz0
    rw [mul_assoc, hwr] at h0w
    have hsum_nonneg : 0 ≤ ‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2) := by positivity
    calc
      bergmanDist m α z w ≤ bergmanDist m α z 0 + bergmanDist m α 0 w := htri
      _ ≤ A * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) := by dsimp [A] at hz0 h0w ⊢; linarith
      _ ≤ c₂ * (‖z‖ ^ (m / 2) + ‖w‖ ^ (m / 2)) :=
        mul_le_mul_of_nonneg_right (le_max_right c₁ A) hsum_nonneg

/-! ### Bergman Balls and Euclidean Area Bounds -/

/-- The Bergman ball `D_α(z, r) = {w ∈ ℂ | d_α(z, w) < r}` of center `z` and radius `r`. -/
def bergmanBall (m α : ℝ) (z : ℂ) (r : ℝ) : Set ℂ :=
  {w : ℂ | bergmanDist m α z w < r}

/-- Membership characterization for `bergmanBall`. -/
@[simp, grind =]
theorem mem_bergmanBall_iff (m α : ℝ) (z w : ℂ) (r : ℝ) :
    w ∈ bergmanBall m α z r ↔ bergmanDist m α z w < r :=
  Iff.rfl

/-- Every Bergman ball `bergmanBall m α z r` is open in `ℂ` when `2 < m` and `0 < α`. -/
theorem isOpen_bergmanBall {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) (r : ℝ) :
    IsOpen (bergmanBall m α z r) := by
  have hcont : Continuous (fun w : ℂ ↦ bergmanDist m α z w) :=
    (bergmanDist_continuous hm hα).comp (continuous_const.prodMk continuous_id)
  exact isOpen_lt hcont continuous_const

/-- Every Bergman ball `bergmanBall m α z r` is Lebesgue measurable when `2 < m` and `0 < α`. -/
theorem measurableSet_bergmanBall {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (z : ℂ) (r : ℝ) :
    MeasurableSet (bergmanBall m α z r) :=
  (isOpen_bergmanBall hm hα z r).measurableSet

end

private lemma volume_real_ball_eq {w₀ : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume.real (Metric.ball w₀ ρ) = Real.pi * ρ ^ 2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

private lemma rpow_two_sub_mul_sq_le_rpow_four_div {m x r : ℝ} (hm : 2 < m) (hx1 : 1 ≤ x)
    (hr : 0 < r) (hx : r ≤ x ^ (m / 2)) :
    x ^ (2 - m) * r ^ 2 ≤ r ^ (4 / m) := by
  have hm0 : m ≠ 0 := by linarith
  have hxpos : 0 < x := by linarith
  have h1 : r ^ (2 / m) ≤ x := by
    calc
      r ^ (2 / m) ≤ (x ^ (m / 2)) ^ (2 / m) :=
        Real.rpow_le_rpow hr.le hx (by positivity)
      _ = x ^ ((m / 2) * (2 / m)) := (Real.rpow_mul hxpos.le _ _).symm
      _ = x := by
        have : (m / 2) * (2 / m) = 1 := by field_simp [hm0]
        rw [this, Real.rpow_one]
  have h2 : x ^ (2 - m) ≤ r ^ ((2 / m) * (2 - m)) := by
    calc
      x ^ (2 - m) ≤ (r ^ (2 / m)) ^ (2 - m) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) h1 (by linarith)
      _ = r ^ ((2 / m) * (2 - m)) := (Real.rpow_mul hr.le _ _).symm
  calc
    x ^ (2 - m) * r ^ 2 ≤ r ^ ((2 / m) * (2 - m)) * r ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
    _ = r ^ ((2 / m) * (2 - m) + 2) := (Real.rpow_add hr _ _).symm
    _ = r ^ (4 / m) := by
      congr 1
      field_simp [hm0]
      ring

private lemma rpow_four_div_le_rpow_two_sub_mul_sq {m x r : ℝ} (hm : 2 < m) (hx1 : 1 ≤ x)
    (hr : 0 < r) (hx : x ^ (m / 2) ≤ r) :
    r ^ (4 / m) ≤ x ^ (2 - m) * r ^ 2 := by
  have hm0 : m ≠ 0 := by linarith
  have hxpos : 0 < x := by linarith
  have h1 : x ≤ r ^ (2 / m) := by
    calc
      x = x ^ ((m / 2) * (2 / m)) := by
        have : (m / 2) * (2 / m) = 1 := by field_simp [hm0]
        rw [this, Real.rpow_one]
      _ = (x ^ (m / 2)) ^ (2 / m) := Real.rpow_mul hxpos.le _ _
      _ ≤ r ^ (2 / m) := Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hx (by positivity)
  have h2 : r ^ ((2 / m) * (2 - m)) ≤ x ^ (2 - m) := by
    calc
      r ^ ((2 / m) * (2 - m)) = (r ^ (2 / m)) ^ (2 - m) := Real.rpow_mul hr.le _ _
      _ ≤ x ^ (2 - m) := Real.rpow_le_rpow_of_nonpos hxpos h1 (by linarith)
  calc
    r ^ (4 / m) = r ^ ((2 / m) * (2 - m) + 2) := by
      congr 1; field_simp [hm0]; ring
    _ = r ^ ((2 / m) * (2 - m)) * r ^ (2 : ℝ) := Real.rpow_add hr _ _
    _ ≤ x ^ (2 - m) * r ^ 2 := by
      rw [Real.rpow_two]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg r)

private lemma bergmanBall_subset_ball {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) {r : ℝ} (hr : 1 ≤ r) :
    ∃ (w₀ : ℂ) (ρ : ℝ), 0 ≤ ρ ∧
      ρ ^ 2 ≤ max ((1 + 1 / Real.sqrt α) ^ (4 / m))
          (max (((4 : ℝ) ^ (m / 2 - 1) / ((m * Real.sqrt α) / 2)) ^ 2)
            ((1 + 1 / Real.sqrt α) ^ (4 / m) /
              (min 1 ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α)) ^ 2)) *
        min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) ∧
      bergmanBall m α z r ⊆ Metric.ball w₀ ρ := by
  let A := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let δ₀ := min 1 ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α)
  have h4m : (4 : ℝ) ^ (-(m / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  let K := max ((1 + 1 / Real.sqrt α) ^ (4 / m))
    (max (((4 : ℝ) ^ (m / 2 - 1) / A) ^ 2) ((1 + 1 / Real.sqrt α) ^ (4 / m) / δ₀ ^ 2))
  have hrad_bound :
      ∀ w ∈ bergmanBall m α z r, |‖w‖ ^ (m / 2) - ‖z‖ ^ (m / 2)| < r / Real.sqrt α := by
    intro w hw
    rw [mem_bergmanBall_iff] at hw
    rcases exists_curve_lt_of_bergmanDist_lt (by linarith : 0 < m) hα hw with
      ⟨γ, hγ, hγ0, hγ1, hLr⟩
    have hrad := radial_rpow_sub_le_integral hm hα hγ le_rfl zero_le_one le_rfl
    rw [hγ0, hγ1] at hrad
    rw [lt_div_iff₀ (Real.sqrt_pos.2 hα), mul_comm]
    exact lt_of_le_of_lt hrad hLr
  have hm0 : m ≠ 0 := by linarith
  by_cases hlarge : ‖z‖ ^ (m / 2) < r
  · refine ⟨0, (1 + 1 / Real.sqrt α) ^ (2 / m) * r ^ (2 / m), by positivity, ?_, ?_⟩
    · rw [min_eq_right (rpow_four_div_le_rpow_two_sub_mul_sq hm hz (by linarith) hlarge.le),
        mul_pow, ← Real.rpow_natCast ((1 + 1 / Real.sqrt α) ^ (2 / m)) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (r ^ (2 / m)) 2,
        ← Real.rpow_mul (by linarith), Nat.cast_ofNat, show (2 / m) * (2 : ℝ) = 4 / m by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · intro w hw
      rw [Metric.mem_ball, dist_zero_right]
      have hrb := hrad_bound w hw
      have hw_rpow : ‖w‖ ^ (m / 2) < (1 + 1 / Real.sqrt α) * r := by
        have := le_abs_self (‖w‖ ^ (m / 2) - ‖z‖ ^ (m / 2))
        rw [div_eq_mul_inv r (Real.sqrt α)] at hrb
        rw [one_div]
        linarith
      have hlt :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg w) _) hw_rpow (by positivity : 0 < 2 / m)
      rw [← Real.rpow_mul (norm_nonneg w), Real.mul_rpow (by positivity) (by linarith),
        show (m / 2) * (2 / m) = 1 by field_simp [hm0], Real.rpow_one] at hlt
      exact hlt
  · push Not at hlarge
    have hmin : min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) = ‖z‖ ^ (2 - m) * r ^ 2 :=
      min_eq_left (rpow_two_sub_mul_sq_le_rpow_four_div hm hz (by linarith) hlarge)
    by_cases hsmall : r ≤ δ₀ * ‖z‖ ^ (m / 2)
    · refine ⟨z, ((4 : ℝ) ^ (m / 2 - 1) / A) * r * ‖z‖ ^ (1 - m / 2), by positivity, ?_, ?_⟩
      · rw [hmin, mul_pow, mul_pow, ← Real.rpow_natCast (‖z‖ ^ (1 - m / 2)) 2,
          ← Real.rpow_mul (norm_nonneg z), show (1 - m / 2) * (2 : Nat) = 2 - m by push_cast; ring]
        have hcoef : ((4 : ℝ) ^ (m / 2 - 1) / A) ^ 2 ≤ K :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        calc
          ((4 : ℝ) ^ (m / 2 - 1) / A) ^ 2 * r ^ 2 * ‖z‖ ^ (2 - m)
              = ((4 : ℝ) ^ (m / 2 - 1) / A) ^ 2 * (‖z‖ ^ (2 - m) * r ^ 2) := by ring
          _ ≤ K * (‖z‖ ^ (2 - m) * r ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      · intro w hw
        rw [Metric.mem_ball, dist_eq_norm]
        rw [mem_bergmanBall_iff] at hw
        rcases exists_curve_lt_of_bergmanDist_lt (by linarith : 0 < m) hα hw with
          ⟨γ, hγ, hγ0, hγ1, hLr⟩
        have hstay : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖z‖ / 4 ≤ ‖γ t‖ := by
          intro t ht
          by_contra hlt
          push Not at hlt
          have hlen_ge := bergmanCurveLength_ge_of_norm_lt hm hα hγ hγ0 ht hlt
          have hδ_le : δ₀ ≤ (1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α := min_le_right _ _
          have hr_bound :
              r ≤ ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α) * ‖z‖ ^ (m / 2) :=
            le_trans hsmall (mul_le_mul_of_nonneg_right hδ_le (Real.rpow_nonneg (norm_nonneg z) _))
          linarith
        have hlen := bergmanCurveLength_ge_of_stay hm hα hz hγ hstay
        rw [hγ0, hγ1] at hlen
        have hpre : 0 < A * (4 : ℝ) ^ (1 - m / 2) * ‖z‖ ^ (m / 2 - 1) := by positivity
        have hmul_lt : A * (4 : ℝ) ^ (1 - m / 2) * ‖z‖ ^ (m / 2 - 1) * ‖w - z‖ < r :=
          lt_of_le_of_lt hlen hLr
        rw [← lt_div_iff₀' hpre] at hmul_lt
        have hrew : r / (A * (4 : ℝ) ^ (1 - m / 2) * ‖z‖ ^ (m / 2 - 1)) =
            ((4 : ℝ) ^ (m / 2 - 1) / A) * r * ‖z‖ ^ (1 - m / 2) := by
          have h4 : ((4 : ℝ) ^ (1 - m / 2))⁻¹ = (4 : ℝ) ^ (m / 2 - 1) := by
            rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
          have hz' : (‖z‖ ^ (m / 2 - 1))⁻¹ = ‖z‖ ^ (1 - m / 2) := by
            rw [← Real.rpow_neg (by linarith)]; congr 1; ring
          rw [div_eq_mul_inv r, mul_inv, mul_inv, h4, hz', div_eq_mul_inv]
          ring
        rwa [hrew] at hmul_lt
    · push Not at hsmall
      refine ⟨0, (1 + 1 / Real.sqrt α) ^ (2 / m) * ‖z‖, by positivity, ?_, ?_⟩
      · rw [hmin, mul_pow, ← Real.rpow_natCast ((1 + 1 / Real.sqrt α) ^ (2 / m)) 2,
          ← Real.rpow_mul (by positivity), Nat.cast_ofNat, show (2 / m) * (2 : ℝ) = 4 / m by ring]
        have hz_eq : ‖z‖ ^ 2 = ‖z‖ ^ (2 - m) * (‖z‖ ^ (m / 2)) ^ 2 := by
          rw [← Real.rpow_natCast (‖z‖ ^ (m / 2)) 2, ← Real.rpow_mul (norm_nonneg z),
            ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add (by linarith)]
          congr 1; ring
        have hz_rpow_le : (‖z‖ ^ (m / 2)) ^ 2 ≤ (r / δ₀) ^ 2 := by
          refine sq_le_sq' ?_ ((le_div_iff₀' hδ₀).2 hsmall.le)
          have : 0 ≤ r / δ₀ := by positivity
          have : 0 ≤ ‖z‖ ^ (m / 2) := Real.rpow_nonneg (norm_nonneg z) _
          linarith
        have hcoef : (1 + 1 / Real.sqrt α) ^ (4 / m) / δ₀ ^ 2 ≤ K :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        calc
          (1 + 1 / Real.sqrt α) ^ (4 / m) * ‖z‖ ^ 2
              = (1 + 1 / Real.sqrt α) ^ (4 / m) * (‖z‖ ^ (2 - m) * (‖z‖ ^ (m / 2)) ^ 2) := by
                rw [hz_eq]
          _ ≤ (1 + 1 / Real.sqrt α) ^ (4 / m) * (‖z‖ ^ (2 - m) * (r / δ₀) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_rpow_le (by positivity))
              (by positivity)
          _ = ((1 + 1 / Real.sqrt α) ^ (4 / m) / δ₀ ^ 2) * (‖z‖ ^ (2 - m) * r ^ 2) := by
            rw [div_pow]; ring
          _ ≤ K * (‖z‖ ^ (2 - m) * r ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      · intro w hw
        rw [Metric.mem_ball, dist_zero_right]
        have hrb := hrad_bound w hw
        have hw_rpow : ‖w‖ ^ (m / 2) < (1 + 1 / Real.sqrt α) * ‖z‖ ^ (m / 2) := by
          have := le_abs_self (‖w‖ ^ (m / 2) - ‖z‖ ^ (m / 2))
          have hsr : r / Real.sqrt α ≤ (1 / Real.sqrt α) * ‖z‖ ^ (m / 2) := by
            rw [div_eq_mul_inv r (Real.sqrt α), one_div, mul_comm (Real.sqrt α)⁻¹]
            exact mul_le_mul_of_nonneg_right hlarge (by positivity)
          linarith
        have hlt :=
          Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg w) _) hw_rpow (by positivity : 0 < 2 / m)
        rw [← Real.rpow_mul (norm_nonneg w),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg z) _),
          ← Real.rpow_mul (norm_nonneg z),
          show (m / 2) * (2 / m) = 1 by field_simp [hm0]] at hlt
        simp only [Real.rpow_one] at hlt
        exact hlt

private lemma ball_subset_bergmanBall {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    {z : ℂ} (hz : 1 ≤ ‖z‖) {r : ℝ} (hr : 1 ≤ r) :
    ∃ (w₀ : ℂ) (ρ : ℝ), 0 ≤ ρ ∧
      min ((min (1 / 4 : ℝ) (1 / (2 * ((m * Real.sqrt α) / 2) * (3 / 2 : ℝ) ^ (m / 2 - 1)))) ^ 2 /
          (2 * ((m * Real.sqrt α) / 2) + 1) ^ (4 / m))
        ((min 1 (1 / (2 * ((m * Real.sqrt α) / 2)))) ^ 2) *
        min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) ≤ ρ ^ 2 ∧
      Metric.ball w₀ ρ ⊆ bergmanBall m α z r := by
  let A := (m * Real.sqrt α) / 2
  have hA : 0 < A := by positivity
  let η₁ := min (1 / 4 : ℝ) (1 / (2 * A * (3 / 2 : ℝ) ^ (m / 2 - 1)))
  have hη₁ : 0 < η₁ := lt_min (by norm_num) (by positivity)
  let η₂ := min 1 (1 / (2 * A))
  have hη₂ : 0 < η₂ := lt_min zero_lt_one (by positivity)
  let K := min (η₁ ^ 2 / (2 * A + 1) ^ (4 / m)) (η₂ ^ 2)
  have hm0 : m ≠ 0 := by linarith
  have hz_split : ‖z‖ ^ (m / 2) * ‖z‖ ^ (1 - m / 2) = ‖z‖ := by
    rw [← Real.rpow_add (by linarith)]; ring_nf; exact Real.rpow_one ‖z‖
  have hsmall_case : ∀ {r₀ : ℝ}, 1 ≤ r₀ → r₀ ≤ ‖z‖ ^ (m / 2) →
      Metric.ball z (η₁ * r₀ * ‖z‖ ^ (1 - m / 2)) ⊆ bergmanBall m α z r₀ := by
    intro r₀ hr₀ hr₀_le w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [mem_bergmanBall_iff]
    have hstep1 : η₁ * r₀ * ‖z‖ ^ (1 - m / 2) ≤ (1 / 4) * ‖z‖ := by
      have hη₁_quarter : η₁ ≤ 1 / 4 := min_le_left _ _
      have hm1 := mul_le_mul hη₁_quarter hr₀_le (by linarith) (by norm_num)
      calc
        η₁ * r₀ * ‖z‖ ^ (1 - m / 2) ≤ (1 / 4) * ‖z‖ ^ (m / 2) * ‖z‖ ^ (1 - m / 2) :=
          mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = (1 / 4) * ‖z‖ := by rw [mul_assoc, hz_split]
    have hw_norm : ‖w‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
      have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
      linarith
    have hline := bergmanDist_line_le hm hα (by linarith : 1 ≤ (3 / 2 : ℝ) * ‖z‖)
      (by linarith : ‖z‖ ≤ (3 / 2 : ℝ) * ‖z‖) hw_norm
    rw [Real.mul_rpow (by norm_num) (norm_nonneg z)] at hline
    have hzinv : ‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (1 - m / 2) = 1 := by
      rw [← Real.rpow_add (by linarith)]; ring_nf; exact Real.rpow_zero _
    have hpre : 0 < A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) := by positivity
    have hη₁_prod : A * (3 / 2 : ℝ) ^ (m / 2 - 1) * η₁ ≤ 1 / 2 := by
      have hden : 0 < 2 * A * (3 / 2 : ℝ) ^ (m / 2 - 1) := by positivity
      calc
        A * (3 / 2 : ℝ) ^ (m / 2 - 1) * η₁
            ≤ A * (3 / 2 : ℝ) ^ (m / 2 - 1) * (1 / (2 * A * (3 / 2 : ℝ) ^ (m / 2 - 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 / 2 := by field_simp [hden.ne']
    calc
      bergmanDist m α z w
          ≤ A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) * ‖w - z‖ := hline
      _ < A * ((3 / 2 : ℝ) ^ (m / 2 - 1) * ‖z‖ ^ (m / 2 - 1)) *
            (η₁ * r₀ * ‖z‖ ^ (1 - m / 2)) :=
        mul_lt_mul_of_pos_left hw hpre
      _ = (A * (3 / 2 : ℝ) ^ (m / 2 - 1) * η₁) * r₀ *
            (‖z‖ ^ (m / 2 - 1) * ‖z‖ ^ (1 - m / 2)) := by ring
      _ ≤ (1 / 2) * r₀ := by
        rw [hzinv, mul_one]; exact mul_le_mul_of_nonneg_right hη₁_prod (by linarith)
      _ < r₀ := by linarith
  by_cases hle : r ≤ ‖z‖ ^ (m / 2)
  · refine ⟨z, η₁ * r * ‖z‖ ^ (1 - m / 2), by positivity, ?_, hsmall_case hr hle⟩
    rw [min_eq_left (rpow_two_sub_mul_sq_le_rpow_four_div hm hz (by linarith) hle),
      mul_pow, mul_pow, ← Real.rpow_natCast (‖z‖ ^ (1 - m / 2)) 2,
      ← Real.rpow_mul (norm_nonneg z), show (1 - m / 2) * (2 : Nat) = 2 - m by push_cast; ring]
    have hK_le : K ≤ η₁ ^ 2 := le_trans (min_le_left _ _)
      (div_le_self (sq_nonneg η₁) (Real.one_le_rpow (by linarith) (by positivity)))
    calc
      K * (‖z‖ ^ (2 - m) * r ^ 2) ≤ η₁ ^ 2 * (‖z‖ ^ (2 - m) * r ^ 2) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = η₁ ^ 2 * r ^ 2 * ‖z‖ ^ (2 - m) := by ring
  · push Not at hle
    have hmin : min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) = r ^ (4 / m) :=
      min_eq_right (rpow_four_div_le_rpow_two_sub_mul_sq hm hz (by linarith) hle.le)
    by_cases hvery_large : (2 * A + 1) * ‖z‖ ^ (m / 2) ≤ r
    · refine ⟨0, η₂ * r ^ (2 / m), by positivity, ?_, ?_⟩
      · rw [hmin, mul_pow, ← Real.rpow_natCast (r ^ (2 / m)) 2, ← Real.rpow_mul (by linarith),
          Nat.cast_ofNat, show (2 / m) * (2 : ℝ) = 4 / m by ring]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      · intro w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [mem_bergmanBall_iff]
        have hr2m : 1 ≤ r ^ (2 / m) := Real.one_le_rpow hr (by positivity)
        have hw_le : ‖w‖ ≤ r ^ (2 / m) := by
          have : η₂ ≤ 1 := min_le_left _ _
          nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < r) (2 / m)]
        have hz0 := bergmanDist_line_le hm hα hz le_rfl (by simp : ‖(0 : ℂ)‖ ≤ ‖z‖)
        have h0w := bergmanDist_line_le hm hα hr2m (by rw [norm_zero]; positivity) hw_le
        simp only [zero_sub, sub_zero, norm_neg] at hz0 h0w
        have hzr : ‖z‖ ^ (m / 2 - 1) * ‖z‖ = ‖z‖ ^ (m / 2) := by
          conv_rhs => rw [show m / 2 = (m / 2 - 1) + 1 by ring]
          rw [Real.rpow_add_one (by linarith)]
        have hz0_lt : bergmanDist m α z 0 < r / 2 := by
          have : 0 < ‖z‖ ^ (m / 2) := Real.rpow_pos_of_pos (by linarith) _
          have h1 : A * ‖z‖ ^ (m / 2) < r / 2 := by linarith
          dsimp [A] at h1; rw [mul_assoc, hzr] at hz0; linarith
        have h0w_lt : bergmanDist m α 0 w < r / 2 := by
          have hrp_prod : (r ^ (2 / m)) ^ (m / 2 - 1) * r ^ (2 / m) = r := by
            rw [← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith),
              show (2 / m) * (m / 2 - 1) + 2 / m = 1 by field_simp [hm0]; ring, Real.rpow_one]
          have hη₂_prod : A * η₂ ≤ 1 / 2 := by
            calc
              A * η₂ ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
              _ = 1 / 2 := by field_simp [hA.ne']
          calc
            bergmanDist m α 0 w ≤ A * (r ^ (2 / m)) ^ (m / 2 - 1) * ‖w‖ := h0w
            _ < A * (r ^ (2 / m)) ^ (m / 2 - 1) * (η₂ * r ^ (2 / m)) :=
              mul_lt_mul_of_pos_left hw (by positivity)
            _ = (A * η₂) * ((r ^ (2 / m)) ^ (m / 2 - 1) * r ^ (2 / m)) := by ring
            _ ≤ (1 / 2) * r := by
              rw [hrp_prod]; exact mul_le_mul_of_nonneg_right hη₂_prod (by linarith)
            _ = r / 2 := by ring
        have htri := bergmanDist_triangle (by linarith : 0 < m) hα z 0 w
        linarith
    · push Not at hvery_large
      let r₀ := ‖z‖ ^ (m / 2)
      have hr₀ : 1 ≤ r₀ := Real.one_le_rpow hz (by linarith)
      refine ⟨z, η₁ * r₀ * ‖z‖ ^ (1 - m / 2), by positivity, ?_, ?_⟩
      · rw [hmin, show η₁ * r₀ * ‖z‖ ^ (1 - m / 2) = η₁ * ‖z‖ by
          dsimp [r₀]; rw [mul_assoc, hz_split], mul_pow]
        have hr_pow : r ^ (4 / m) ≤ (2 * A + 1) ^ (4 / m) * ‖z‖ ^ 2 := by
          calc
            r ^ (4 / m) ≤ ((2 * A + 1) * r₀) ^ (4 / m) :=
              Real.rpow_le_rpow (by linarith) hvery_large.le (by positivity)
            _ = (2 * A + 1) ^ (4 / m) * (‖z‖ ^ (m / 2)) ^ (4 / m) :=
              Real.mul_rpow (by positivity) (by positivity)
            _ = (2 * A + 1) ^ (4 / m) * ‖z‖ ^ 2 := by
              rw [← Real.rpow_mul (norm_nonneg z), ← Real.rpow_natCast ‖z‖ 2]
              congr 2; field_simp [hm0]; ring
        have hden : 0 < (2 * A + 1) ^ (4 / m) := by positivity
        calc
          K * r ^ (4 / m) ≤ (η₁ ^ 2 / (2 * A + 1) ^ (4 / m)) * r ^ (4 / m) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ ≤ (η₁ ^ 2 / (2 * A + 1) ^ (4 / m)) * ((2 * A + 1) ^ (4 / m) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
          _ = η₁ ^ 2 * ‖z‖ ^ 2 := by field_simp [hden.ne']
      · intro w hw
        have hw0 := hsmall_case hr₀ le_rfl hw
        rw [mem_bergmanBall_iff] at hw0 ⊢
        linarith

public section

/-- Two-sided Euclidean area estimate `|D_α(z, r)| ≍ min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m))`
for Bergman balls `bergmanBall m α z r` when `1 ≤ ‖z‖` and `1 ≤ r`. -/
theorem volume_real_bergmanBall_asymp {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (z : ℂ) (r : ℝ), 1 ≤ ‖z‖ → 1 ≤ r →
        c₁ * min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) ≤
            MeasureTheory.volume.real (bergmanBall m α z r) ∧
          MeasureTheory.volume.real (bergmanBall m α z r) ≤
            c₂ * min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) := by
  let A := (m * Real.sqrt α) / 2
  let η₁ := min (1 / 4 : ℝ) (1 / (2 * A * (3 / 2 : ℝ) ^ (m / 2 - 1)))
  let η₂ := min 1 (1 / (2 * A))
  let δ₀ := min 1 ((1 - (4 : ℝ) ^ (-(m / 2))) * Real.sqrt α)
  have h4m : (4 : ℝ) ^ (-(m / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let K₁ := min (η₁ ^ 2 / (2 * A + 1) ^ (4 / m)) (η₂ ^ 2)
  let K₂ := max ((1 + 1 / Real.sqrt α) ^ (4 / m))
    (max (((4 : ℝ) ^ (m / 2 - 1) / A) ^ 2) ((1 + 1 / Real.sqrt α) ^ (4 / m) / δ₀ ^ 2))
  let c₁ := Real.pi * K₁
  let c₂ := Real.pi * max K₁ K₂
  have hA : 0 < A := by positivity
  have hη₁ : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have hη₂ : 0 < η₂ := lt_min zero_lt_one (by positivity)
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hK₁ : 0 < K₁ := lt_min (by positivity) (by positivity)
  refine ⟨c₁, c₂, mul_pos Real.pi_pos hK₁,
    mul_le_mul_of_nonneg_left (le_max_left _ _) Real.pi_pos.le, fun z r hz hr ↦ ?_⟩
  rcases ball_subset_bergmanBall hm hα hz hr with ⟨w₁, ρ₁, hρ₁, hρ₁_sq, hsub₁⟩
  rcases bergmanBall_subset_ball hm hα hz hr with ⟨w₂, ρ₂, hρ₂, hρ₂_sq, hsub₂⟩
  have hfin₂ : MeasureTheory.volume (Metric.ball w₂ ρ₂) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hfin_ball : MeasureTheory.volume (bergmanBall m α z r) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₂ (measure_mono hsub₂)
  have hmin_nonneg : 0 ≤ min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) := by positivity
  constructor
  · have hm₁ := measureReal_mono hsub₁ hfin_ball
    rw [volume_real_ball_eq hρ₁] at hm₁
    calc
      c₁ * min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m))
          = Real.pi * (K₁ * min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m))) := by dsimp [c₁]; ring
      _ ≤ Real.pi * ρ₁ ^ 2 := mul_le_mul_of_nonneg_left hρ₁_sq Real.pi_pos.le
      _ ≤ MeasureTheory.volume.real (bergmanBall m α z r) := hm₁
  · have hm₂ := measureReal_mono hsub₂ hfin₂
    rw [volume_real_ball_eq hρ₂] at hm₂
    calc
      MeasureTheory.volume.real (bergmanBall m α z r) ≤ Real.pi * ρ₂ ^ 2 := hm₂
      _ ≤ Real.pi * (K₂ * min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m))) :=
        mul_le_mul_of_nonneg_left hρ₂_sq Real.pi_pos.le
      _ ≤ c₂ * min (‖z‖ ^ (2 - m) * r ^ 2) (r ^ (4 / m)) := by
        have hK₂_le := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hmin_nonneg
        dsimp [c₂]; nlinarith [Real.pi_pos]

end
end
end Papers.arxiv_2610_33937
