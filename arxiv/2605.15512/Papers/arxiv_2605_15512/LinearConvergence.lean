module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15512.Acceleration
public import Papers.arxiv_2605_15512.AwayStepSubroutine
public import Papers.arxiv_2605_15512.BasicSubroutines
public import Papers.arxiv_2605_15512.GeneralConvergence
public import Papers.arxiv_2605_15512.GeometricQuantities
public import Papers.arxiv_2605_15512.PairwiseSubroutine

/-!
# Linear Convergence and Full-Sequence Specializations

Formalization of Theorem 4 (`\label{thm:linear-subroutines}`, `unified.tex:1415-1428, 1525-1596`)
and full-sequence specializations combining Lemmas 5–8 with Corollaries 1–2 and Theorems 3–4 for
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`).

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{thm:linear-subroutines}`,
  `\label{cor:nonconvex}`, `\label{cor:convex-full-sequence}`, `\label{thm:accelerate}`,
  `\label{lem:fw-sub}`, `\label{lem:mp-sub}`, `\label{lem:pairwise-sub}`,
  `\label{lem:away-sub}`, `\label{lem:quadratic-gap}`.

## Formalization notes

As in `Papers/arxiv-2605.15512/GeneralConvergence.lean`, the nonconvex `O(1 / \sqrt{t})` corollary
specializes `\label{cor:nonconvex}` together with the linear good-significant growth bounds
established in Lemmas 5–8.
-/

public section

namespace Papers.arxiv_2605_15512

open Filter Set Topology
open scoped Asymptotics RealInnerProductSpace

section LinearConvergence

variable {E St : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear contraction factor in Theorem 4 (`\label{thm:linear-subroutines}`) lies in
`(0, 1)` when `η ∈ (1, 2)`, `1 ≤ R`, `0 < G`, `0 < L`, and `0 < D_A`. -/
theorem acFw_linear_rate_mem_Ioo {η R G L D_A : ℝ} (hη1 : 1 < η) (hη2 : η < 2)
    (hR1 : 1 ≤ R) (hG : 0 < G) (hL : 0 < L) (hD : 0 < D_A) :
    max (1 - (1 - η / 2) / R) (1 - (1 - η / 2) / (G * L * D_A ^ 2)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hη_pos : 0 < 1 - η / 2 := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have h1 : 0 < 1 - (1 - η / 2) / R := by
    linarith [(div_lt_one hR_pos).mpr (by linarith : 1 - η / 2 < R)]
  have h2 : 1 - (1 - η / 2) / R < 1 := by linarith [div_pos hη_pos hR_pos]
  have h3 : 1 - (1 - η / 2) / (G * L * D_A ^ 2) < 1 := by
    linarith [div_pos hη_pos (mul_pos (mul_pos hG hL) (sq_pos_of_pos hD))]
  exact ⟨lt_of_lt_of_le h1 (le_max_left _ _), max_lt h2 h3⟩

/-- **Theorem 4 (abstract recursion, `\label{thm:linear-subroutines}`, `unified.tex:1527-1596`):**
linear convergence along `goodSigIndex` under convex gap and quadratic error bounds. -/
theorem acFw_linear_rate_of_quadratic_gap {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ}
    (hdamp : IsAdmissibleDamping rSeq) {sub : AcFwSubroutine E St} {lmo : ℕ → E → E}
    {x₀ : E} {L₀ : ℝ} {X : Set E} {D_A : ℝ} {xStar : E}
    (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {η : ℝ} (hη1 : 1 < η) (hη2 : η < 2) {R : ℝ} (hR1 : 1 ≤ R)
    (hgap : ∀ k, (f (acFwX f gradf rSeq sub lmo x₀ L₀ k) - f xStar) / R ≤
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k), acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)
    {G : ℝ} (hG_pos : 0 < G)
    (hquad : ∀ k, f (acFwX f gradf rSeq sub lmo x₀ L₀ k) - f xStar ≤
      G * ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k), acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫ ^ 2)
    (t : ℕ) :
    f (acFwX f gradf rSeq sub lmo x₀ L₀ (goodSigIndex f gradf rSeq sub lmo x₀ L₀ η t)) -
        f xStar ≤
      (f x₀ - f xStar) *
        (max (1 - (1 - η / 2) / R) (1 - (1 - η / 2) / (G * L * D_A ^ 2))) ^ t := by
  set h := goodSigIndex f gradf rSeq sub lmo x₀ L₀ η
  set ρ : ℝ := max (1 - (1 - η / 2) / R) (1 - (1 - η / 2) / (G * L * D_A ^ 2))
  have hη_pos : 0 < 1 - η / 2 := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le
    (by linarith [(div_lt_one hR_pos).mpr (by linarith : 1 - η / 2 < R)]) (le_max_left _ _)
  rcases eq_or_lt_of_le ((norm_nonneg _).trans (hadm.dir_norm_le 0)) with hD0 | hD_pos
  · have hdk0 : acFwDir f gradf rSeq sub lmo x₀ L₀ (h t) = 0 :=
      norm_le_zero_iff.mp (hD0 ▸ hadm.dir_norm_le (h t))
    exact (by simpa [hdk0] using hquad (h t) :
        f (acFwX f gradf rSeq sub lmo x₀ L₀ (h t)) - f xStar ≤ 0).trans
      (mul_nonneg (sub_nonneg.mpr (hxStar x₀ hx₀)) (pow_nonneg hρ_pos.le t))
  · obtain ⟨hr_bounds, _⟩ := isAdmissibleDamping_iff.mp hdamp
    have hinf := goodSigSet_infinite hsmooth hdamp sub lmo x₀ hη1 hL₀_pos hL₀_le hadm.good_infinite
    have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL₀_le
    have hLD_pos : 0 < L * D_A ^ 2 := mul_pos hL_pos (sq_pos_of_pos hD_pos)
    have hGLD_pos : 0 < G * L * D_A ^ 2 := by positivity
    induction t with
    | zero =>
      have h0 : f (acFwX f gradf rSeq sub lmo x₀ L₀ (h 0)) ≤ f x₀ := by
        simpa [acFwX_zero] using acFw_apply_antitone f gradf rSeq sub lmo x₀ L₀ (Nat.zero_le _)
      simp only [pow_zero, mul_one]; linarith
    | succ s ih =>
      have hmono_next := acFw_apply_antitone f gradf rSeq sub lmo x₀ L₀
        (Nat.succ_le_of_lt (goodSigIndex_strictMono hinf (Nat.lt_succ_self s)))
      obtain ⟨hkG, hkI⟩ := mem_goodSigSet_iff.mp (goodSigIndex_mem hinf s)
      set x_s := acFwX f gradf rSeq sub lmo x₀ L₀ (h s)
      set d_s := acFwDir f gradf rSeq sub lmo x₀ L₀ (h s)
      set L_s := acFwL f gradf rSeq sub lmo x₀ L₀ (h s)
      set g_s := ⟪gradf x_s, d_s⟫
      set Δ_s := f x_s - f xStar
      have hΔ_nn : 0 ≤ Δ_s := sub_nonneg.mpr (hxStar _ (acFwX_mem f gradf rSeq sub lmo hx₀
        hL₀_pos.le hadm.dir_nonneg hadm.gammaMax_nonneg hadm.segment_mem (h s)))
      have hstep : f (acFwX f gradf rSeq sub lmo x₀ L₀ (h (s + 1))) - f xStar ≤ ρ * Δ_s := by
        by_cases hd0 : d_s = 0
        · have hΔ0 : Δ_s = 0 := le_antisymm (by simpa [Δ_s, x_s, d_s, hd0] using hquad (h s))
            hΔ_nn
          have hle := hmono_next.trans (acFw_apply_succ_le f gradf rSeq sub lmo x₀ L₀ (h s))
          rw [hΔ0, mul_zero]; exact (sub_le_sub_right hle _).trans_eq hΔ0
        · have hLs_pos := acFwL_pos f gradf rSeq sub lmo x₀ hL₀_pos (fun j ↦ (hr_bounds j).1) (h s)
          have hLs_le : L_s ≤ L := acFwL_le_L hsmooth (fun j ↦ (hr_bounds j).2) sub lmo
            (x₀ := x₀) hL₀_pos.le hL₀_le (h s)
          have hden_pos : 0 < L_s * ‖d_s‖ ^ 2 :=
            mul_pos hLs_pos (sq_pos_of_pos (norm_pos_iff.mpr hd0))
          have hden_le : L_s * ‖d_s‖ ^ 2 ≤ L * D_A ^ 2 := mul_le_mul hLs_le
            (pow_le_pow_left₀ (norm_nonneg _) (hadm.dir_norm_le (h s)) 2)
            (sq_nonneg _) hsmooth.nonneg
          have hmin_le := min_le_min_left 1
            (div_le_div_of_nonneg_left (hadm.dir_nonneg (h s)) hden_pos hden_le)
          have hdesc := acFw_descent_good_sig f gradf rSeq sub lmo x₀ L₀ η hη2 hLs_pos
            (hadm.gammaMax_nonneg (h s)) (hadm.dir_nonneg (h s)) hkG hkI
          have hmul := mul_le_mul_of_nonneg_left hmin_le
            (mul_nonneg hη_pos.le (hadm.dir_nonneg (h s)))
          have hdesc_unif : f (acFwX f gradf rSeq sub lmo x₀ L₀ (h (s + 1))) - f xStar ≤
              Δ_s - (1 - η / 2) * min 1 (g_s / (L * D_A ^ 2)) * g_s := by
            dsimp only at hdesc; linarith
          rcases le_or_gt (L * D_A ^ 2) g_s with hge | hlt
          · rw [min_eq_left ((one_le_div hLD_pos).mpr hge), mul_one] at hdesc_unif
            have hlin_gap := mul_le_mul_of_nonneg_left (hgap (h s)) hη_pos.le
            have hid : Δ_s - (1 - η / 2) * (Δ_s / R) = (1 - (1 - η / 2) / R) * Δ_s := by ring
            exact (by linarith : f _ - f xStar ≤ (1 - (1 - η / 2) / R) * Δ_s).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ_nn)
          · rw [min_eq_right ((div_le_one hLD_pos).mpr hlt.le)] at hdesc_unif
            have hquad_div : Δ_s / (G * L * D_A ^ 2) ≤ g_s ^ 2 / (L * D_A ^ 2) := by
              rw [div_le_div_iff₀ hGLD_pos hLD_pos]
              exact (mul_le_mul_of_nonneg_right (hquad (h s)) hLD_pos.le).trans_eq (by ring)
            have hmul_quad : (1 - η / 2) * (Δ_s / (G * L * D_A ^ 2)) ≤
                (1 - η / 2) * (g_s / (L * D_A ^ 2)) * g_s := by
              rw [show (1 - η / 2) * (g_s / (L * D_A ^ 2)) * g_s =
                (1 - η / 2) * (g_s ^ 2 / (L * D_A ^ 2)) by ring]
              exact mul_le_mul_of_nonneg_left hquad_div hη_pos.le
            have hid : Δ_s - (1 - η / 2) * (Δ_s / (G * L * D_A ^ 2)) =
                (1 - (1 - η / 2) / (G * L * D_A ^ 2)) * Δ_s := by ring
            exact (by linarith : f _ - f xStar ≤
                (1 - (1 - η / 2) / (G * L * D_A ^ 2)) * Δ_s).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ_nn)
      calc f (acFwX f gradf rSeq sub lmo x₀ L₀ (h (s + 1))) - f xStar
          ≤ ρ * Δ_s := hstep
        _ ≤ ρ * ((f x₀ - f xStar) * ρ ^ s) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = (f x₀ - f xStar) * ρ ^ (s + 1) := by ring

/-- **Theorem 4 for Matching Pursuit (`\label{thm:linear-subroutines}`,
`unified.tex:1415-1428`):** linear convergence of `mpSubroutine E` along `goodSigIndex`. -/
theorem mp_accelerate_linear [FiniteDimensional ℝ E] {L μ D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq) (lmo : ℕ → E → E)
    {A : Set E} {x₀ xStar : E} {L₀ η : ℝ} (hAcpt : IsCompact A) (hAne : A.Nonempty)
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ Submodule.span ℝ A) (hxStar : xStar ∈ Submodule.span ℝ A)
    (hopt : ∀ x ∈ Submodule.span ℝ A, f xStar ≤ f x) (hreg : IsRegularDictionary A f x₀ xStar)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    f (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀
        (goodSigIndex f gradf rSeq (mpSubroutine E) lmo x₀ L₀ η t)) - f xStar ≤
      (f x₀ - f xStar) *
        (max (1 - (1 - η / 2) / atomicRadius A f x₀ xStar)
          (1 - (1 - η / 2) / ((1 / (2 * μ * minDirectionalWidth A ^ 2)) * L * D_A ^ 2))) ^ t := by
  by_cases hAnz : ∃ a ∈ A, a ≠ 0
  · have hw_pos : 0 < minDirectionalWidth A := minDirectionalWidth_pos hAcpt hreg.symm hAnz
    have hadm := mp_isAdmissibleSubroutine f gradf rSeq lmo x₀ L₀ hAne hAdiam hlmo hx₀ hxStar
      hreg hsmooth.hasFDerivAt
    have hgap := mp_convex_gap_atomicRadius f gradf rSeq lmo x₀ L₀ hAne hlmo hx₀ hxStar hreg
      (strongConvexOn_univ_convexOn hf hμ.le) hsmooth.hasFDerivAt
    have hquad : ∀ k, f (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ k) - f xStar ≤
        (1 / (2 * μ * minDirectionalWidth A ^ 2)) *
          ⟪gradf (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ k),
            acFwDir f gradf rSeq (mpSubroutine E) lmo x₀ L₀ k⟫ ^ 2 := fun k ↦ by
      have hxk := acFwX_mem f gradf rSeq (mpSubroutine E) lmo hx₀ hL₀_pos.le hadm.dir_nonneg
        hadm.gammaMax_nonneg hadm.segment_mem k
      have hq := quadratic_gap_mp hf hμ hsmooth.hasFDerivAt hAcpt hreg.symm hAnz hxk hxStar
        (hlmo k _).1 (hlmo k _).2
      rw [mpSubroutine_dir, acFwV_def]; exact hq.trans_eq (by ring)
    exact acFw_linear_rate_of_quadratic_gap hsmooth hdamp hadm hx₀ hopt hL₀_pos hL₀_le hη1 hη2
      (one_le_atomicRadius A f x₀ xStar) hgap (by positivity) hquad t
  · push Not at hAnz
    have hspan : Submodule.span ℝ A = ⊥ := Submodule.span_eq_bot.mpr hAnz
    have hx₀_eq : x₀ = 0 := by simpa [hspan] using hx₀
    have hxStar_eq : xStar = 0 := by simpa [hspan] using hxStar
    simpa [acFwX_zero, hx₀_eq, hxStar_eq] using acFw_apply_antitone f gradf rSeq
      (mpSubroutine E) lmo x₀ L₀ (Nat.zero_le _)

/-- **Theorem 4 for Pairwise Frank-Wolfe (`\label{thm:linear-subroutines}`,
`unified.tex:1415-1428`):** linear convergence of `pfwSubroutine amo` along `goodSigIndex`. -/
theorem pfw_accelerate_linear {L μ D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀
        (goodSigIndex f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ η t)) - f xStar ≤
      (f x₀ - f xStar) *
        (max (η / 2)
          (1 - (1 - η / 2) / ((1 / (2 * geoStrongConvexity A f gradf)) * L * D_A ^ 2))) ^ t := by
  by_cases hAnt : A.Nontrivial
  · have hμA_pos := geoStrongConvexity_pos hf hμ hsmooth.hasFDerivAt hAfin hAnt
    have hadm := pfw_isAdmissibleSubroutine hsmooth hdamp hAfin hAdiam hamo hlmo hx₀ hxStar
      hsmooth.hasFDerivAt hL₀_pos hL₀_le
    have hconv := strongConvexOn_univ_convexOn hf hμ.le
    have hgap : ∀ k, (f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k) - f xStar) / 1 ≤
        ⟪gradf (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k),
          acFwDir f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k⟫ := fun k ↦ by
      rw [div_one]; exact pfw_convex_gap_one rSeq hamo hlmo hx₀ hxStar hL₀_pos.le hconv
        hsmooth.hasFDerivAt k
    have hquad : ∀ k, f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k) - f xStar ≤
        (1 / (2 * geoStrongConvexity A f gradf)) *
          ⟪gradf (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k),
            acFwDir f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k⟫ ^ 2 := fun k ↦ by
      have hrep := pfw_isActiveSetRep f gradf rSeq hamo hlmo hx₀ hL₀_pos.le k
      have hs := (isAmoFor_iff.mp hamo) k
        (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k)
        (acFwState f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k).support hrep.support_nonempty
      have hq := quadratic_gap_pairwise hf hμ hsmooth.hasFDerivAt hAfin hrep.mem_convexHull
        hxStar hrep (hlmo k _).1 (hlmo k _).2 hs.1 hs.2
      rw [pfwSubroutine_dir, acFwV_def]; exact hq.trans_eq (by ring)
    have hres := acFw_linear_rate_of_quadratic_gap hsmooth hdamp hadm
      (subset_convexHull ℝ A hx₀) hopt hL₀_pos hL₀_le hη1 hη2 le_rfl hgap (by positivity) hquad t
    rwa [show (1 - (1 - η / 2) / 1 : ℝ) = η / 2 by ring] at hres
  · have hhull_sub : convexHull ℝ A ⊆ {x₀} := (convexHull_mono fun a ha ↦
      Set.mem_singleton_iff.mpr (Set.not_nontrivial_iff.mp hAnt ha hx₀)).trans_eq
      (convexHull_singleton x₀)
    have hxStar_eq : xStar = x₀ := Set.mem_singleton_iff.mp (hhull_sub hxStar)
    simpa [acFwX_zero, hxStar_eq] using acFw_apply_antitone f gradf rSeq
      (pfwSubroutine amo) lmo x₀ L₀ (Nat.zero_le _)

/-- **Theorem 4 for Away-Step Frank-Wolfe (`\label{thm:linear-subroutines}`,
`unified.tex:1415-1428`):** linear convergence of `afwSubroutine gradf amo` along
`goodSigIndex`. -/
theorem afw_accelerate_linear {L μ D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (t : ℕ) :
    f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀
        (goodSigIndex f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ η t)) - f xStar ≤
      (f x₀ - f xStar) *
        (max (η / 2)
          (1 - (1 - η / 2) / ((2 / geoStrongConvexity A f gradf) * L * D_A ^ 2))) ^ t := by
  by_cases hAnt : A.Nontrivial
  · have hμA_pos := geoStrongConvexity_pos hf hμ hsmooth.hasFDerivAt hAfin hAnt
    have hadm := afw_isAdmissibleSubroutine hsmooth hdamp amo lmo hAdiam hlmo hamo hx₀ hxStar
      hL₀_pos hL₀_le
    have hconv := strongConvexOn_univ_convexOn hf hμ.le
    have hgap : ∀ k, (f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k) - f xStar) / 1 ≤
        ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k),
          acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k⟫ := fun k ↦ by
      rw [div_one]; exact afw_convex_gap_one rSeq amo lmo x₀ L₀ hconv hsmooth.hasFDerivAt hxStar
        hlmo k
    have hquad : ∀ k, f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k) - f xStar ≤
        (2 / geoStrongConvexity A f gradf) *
          ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k),
            acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k⟫ ^ 2 := fun k ↦ by
      set x_k := acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k
      set α_k := acFwState f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k
      set s_k := amo k x_k α_k.support; set v_k := lmo k x_k
      have hrep := afw_isActiveSetRep f gradf rSeq amo lmo hx₀ hlmo hamo hL₀_pos.le k
      have hs := (isAmoFor_iff.mp hamo) k x_k α_k.support hrep.support_nonempty
      have hq := quadratic_gap_away hf hμ hsmooth.hasFDerivAt hAfin hrep.mem_convexHull
        hxStar hrep (hlmo k x_k).1 (hlmo k x_k).2 hs.1 hs.2
      dsimp only at hq
      have hdir_eq : acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k =
          if ⟪gradf x_k, s_k - x_k⟫ ≤ ⟪gradf x_k, x_k - v_k⟫ then x_k - v_k else s_k - x_k := by
        rw [acFwDir_def]
        by_cases hfw : ⟪gradf x_k, s_k - x_k⟫ ≤ ⟪gradf x_k, x_k - v_k⟫
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfw h), acFwV_def]
          exact congrArg Prod.fst (afwSubroutine_step_fw hfw)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfw), acFwV_def]
          exact congrArg Prod.fst (afwSubroutine_step_aw hfw)
      rw [hdir_eq]; exact hq.trans_eq (by ring)
    have hres := acFw_linear_rate_of_quadratic_gap hsmooth hdamp hadm
      (subset_convexHull ℝ A hx₀) hopt hL₀_pos hL₀_le hη1 hη2 le_rfl hgap (by positivity) hquad t
    rwa [show (1 - (1 - η / 2) / 1 : ℝ) = η / 2 by ring] at hres
  · have hhull_sub : convexHull ℝ A ⊆ {x₀} := (convexHull_mono fun a ha ↦
      Set.mem_singleton_iff.mpr (Set.not_nontrivial_iff.mp hAnt ha hx₀)).trans_eq
      (convexHull_singleton x₀)
    have hxStar_eq : xStar = x₀ := Set.mem_singleton_iff.mp (hhull_sub hxStar)
    simpa [acFwX_zero, hxStar_eq] using acFw_apply_antitone f gradf rSeq
      (afwSubroutine gradf amo) lmo x₀ L₀ (Nat.zero_le _)

end LinearConvergence

section NonconvexSpecializations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Corollary 1 for Closed-Loop Frank-Wolfe (`\label{cor:nonconvex}` + `\label{lem:fw-sub}`).** -/
theorem cfw_nonconvex_isBigO {L D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq) (lmo : ℕ → E → E)
    {A : Set E} {x₀ xStar : E} {L₀ η : ℝ} (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ convexHull ℝ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (fun t : ℕ ↦ ((Finset.range (t + 1)).image
        (fun k ↦ ⟪gradf (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k),
          acFwDir f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k⟫)).min' (by simp))
      =O[Filter.atTop] (fun t : ℕ ↦ 1 / Real.sqrt (t : ℝ)) := by
  have hadm := cfw_isAdmissibleSubroutine f gradf rSeq lmo x₀ L₀
    (convexHull_nonempty_iff.mp ⟨x₀, hx₀⟩) hAdiam hlmo hx₀ hxStar hsmooth.hasFDerivAt hL₀_pos.le
  obtain ⟨hr_bounds, r, hr_mem, hprod⟩ := isAdmissibleDamping_iff.mp hdamp
  refine acFw_nonconvex_isBigO_of_linear_good hsmooth hdamp hadm hx₀ hopt hL₀_pos hL₀_le hη2
    ⟨1, one_pos, (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ), Nat.cast_nonneg _, fun s ↦ ?_⟩
  have hlb := cfw_good_sig_card_ge hsmooth ⟨hr_bounds, hr_mem, hprod⟩ lmo x₀ hη1 hL₀_pos hL₀_le s
  rw [goodSigSet_def]; linarith

/-- **Corollary 1 for Matching Pursuit (`\label{cor:nonconvex}` + `\label{lem:mp-sub}`).** -/
theorem mp_nonconvex_isBigO {L D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq) (lmo : ℕ → E → E)
    {A : Set E} {x₀ xStar : E} {L₀ η : ℝ} (hAne : A.Nonempty)
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ Submodule.span ℝ A) (hxStar : xStar ∈ Submodule.span ℝ A)
    (hopt : ∀ x ∈ Submodule.span ℝ A, f xStar ≤ f x) (hreg : IsRegularDictionary A f x₀ xStar)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (fun t : ℕ ↦ ((Finset.range (t + 1)).image
        (fun k ↦ ⟪gradf (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ k),
          acFwDir f gradf rSeq (mpSubroutine E) lmo x₀ L₀ k⟫)).min' (by simp))
      =O[Filter.atTop] (fun t : ℕ ↦ 1 / Real.sqrt (t : ℝ)) := by
  have hadm := mp_isAdmissibleSubroutine f gradf rSeq lmo x₀ L₀ hAne hAdiam hlmo hx₀ hxStar hreg
    hsmooth.hasFDerivAt
  obtain ⟨hr_bounds, r, hr_mem, hprod⟩ := isAdmissibleDamping_iff.mp hdamp
  refine acFw_nonconvex_isBigO_of_linear_good hsmooth hdamp hadm hx₀ hopt hL₀_pos hL₀_le hη2
    ⟨1, one_pos, (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ), Nat.cast_nonneg _, fun s ↦ ?_⟩
  have hlb := mp_good_sig_card_ge hsmooth ⟨hr_bounds, hr_mem, hprod⟩ lmo x₀ hη1 hL₀_pos hL₀_le s
  rw [goodSigSet_def]; linarith

/-- **Corollary 1 for Pairwise Frank-Wolfe (`\label{cor:nonconvex}` +
`\label{lem:pairwise-sub}`).** -/
theorem pfw_nonconvex_isBigO {L D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (fun t : ℕ ↦ ((Finset.range (t + 1)).image
        (fun k ↦ ⟪gradf (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k),
          acFwDir f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k⟫)).min' (by simp))
      =O[Filter.atTop] (fun t : ℕ ↦ 1 / Real.sqrt (t : ℝ)) := by
  have hadm := pfw_isAdmissibleSubroutine hsmooth hdamp hAfin hAdiam hamo hlmo hx₀ hxStar
    hsmooth.hasFDerivAt hL₀_pos hL₀_le
  obtain ⟨hr_bounds, r, hr_mem, hprod⟩ := isAdmissibleDamping_iff.mp hdamp
  set a : ℝ := 1 / (3 * (Nat.factorial A.ncard : ℝ) + 1)
  refine acFw_nonconvex_isBigO_of_linear_good hsmooth hdamp hadm (subset_convexHull ℝ A hx₀) hopt
    hL₀_pos hL₀_le hη2 ⟨a, by positivity, (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ),
      Nat.cast_nonneg _, fun s ↦ ?_⟩
  have hlb := pfw_good_sig_card_ge hsmooth ⟨hr_bounds, hr_mem, hprod⟩ hAfin hamo hlmo hx₀ hη1 hη2
    hL₀_pos hL₀_le s
  have ha_le : a * (s : ℝ) ≤ ((s : ℝ) + 1) / (3 * (Nat.factorial A.ncard : ℝ) + 1) := by
    dsimp [a]; rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [goodSigSet_def]; linarith

/-- **Corollary 1 for Away-Step Frank-Wolfe (`\label{cor:nonconvex}` +
`\label{lem:away-sub}`).** -/
theorem afw_nonconvex_isBigO {L D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo) (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) :
    (fun t : ℕ ↦ ((Finset.range (t + 1)).image
        (fun k ↦ ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k),
          acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k⟫)).min' (by simp))
      =O[Filter.atTop] (fun t : ℕ ↦ 1 / Real.sqrt (t : ℝ)) := by
  have hadm := afw_isAdmissibleSubroutine hsmooth hdamp amo lmo hAdiam hlmo hamo hx₀ hxStar
    hL₀_pos hL₀_le
  obtain ⟨hr_bounds, r, hr_mem, hprod⟩ := isAdmissibleDamping_iff.mp hdamp
  refine acFw_nonconvex_isBigO_of_linear_good hsmooth hdamp hadm (subset_convexHull ℝ A hx₀) hopt
    hL₀_pos hL₀_le hη2 ⟨1 / 2, by norm_num, (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ),
      Nat.cast_nonneg _, fun s ↦ ?_⟩
  have hlb := afw_good_sig_card_ge hsmooth ⟨hr_bounds, hr_mem, hprod⟩ amo lmo hx₀ hlmo hamo hη1 hη2
    hL₀_pos hL₀_le s
  rw [goodSigSet_def]; linarith

end NonconvexSpecializations

section FullSequenceHelpers

variable {E St : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma full_seq_sublinear_one {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} (hdamp : IsAdmissibleDamping rSeq)
    {sub : AcFwSubroutine E St} {lmo : ℕ → E → E} {x₀ : E} {L₀ : ℝ} {X : Set E} {D_A : ℝ}
    {xStar : E} (hadm : IsAdmissibleSubroutine f gradf rSeq sub lmo x₀ L₀ X D_A xStar)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ x ∈ X, f xStar ≤ f x) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {η : ℝ} (hη1 : 1 < η) (hη2 : η < 2)
    (hgap : ∀ k, (f (acFwX f gradf rSeq sub lmo x₀ L₀ k) - f xStar) / 1 ≤
      ⟪gradf (acFwX f gradf rSeq sub lmo x₀ L₀ k), acFwDir f gradf rSeq sub lmo x₀ L₀ k⟫)
    {a b : ℝ} (ha : 0 < a)
    (hlin : ∀ s : ℕ, a * (s : ℝ) - b ≤
      ((goodSigSet f gradf rSeq sub lmo x₀ L₀ η ∩ Set.Iic s).ncard : ℝ))
    {t : ℕ} (ht : (b + 1) / a ≤ (t : ℝ)) :
    f (acFwX f gradf rSeq sub lmo x₀ L₀ t) - f xStar ≤
      max ((η / (2 - η)) * (f x₀ - f xStar)) (2 * L * D_A ^ 2 / (2 - η)) /
        (a * (t : ℝ) - b + η / (2 - η) - 1) := by
  have hsub := acFw_convex_full_sequence_sublinear hsmooth hdamp hadm hx₀ hxStar hL₀_pos hL₀_le
    hη1 hη2 le_rfl hgap ha hlin ht
  have h2 : 2 * (1 : ℝ) / (2 - η) - 1 = η / (2 - η) := by
    have hne : 2 - η ≠ 0 := by linarith
    field_simp; ring
  rwa [show max ((2 * 1 / (2 - η) - 1) * (f x₀ - f xStar))
      (2 * L * 1 ^ 2 * D_A ^ 2 / (2 - η)) =
      max ((η / (2 - η)) * (f x₀ - f xStar)) (2 * L * D_A ^ 2 / (2 - η)) by
      rw [h2, one_pow, mul_one],
    show a * (t : ℝ) - b + 2 * 1 / (2 - η) - 2 = a * (t : ℝ) - b + η / (2 - η) - 1 by
      linarith [h2]] at hsub

private lemma ceil_sub_add_one {t C : ℕ} (ht : C ≤ t) :
    Nat.ceil (1 * (t : ℝ) - ((C : ℝ) - 1)) - 1 = t - C := by
  have h1 : 1 * (t : ℝ) - ((C : ℝ) - 1) = ((t + 1 - C : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : C ≤ t + 1), Nat.cast_add, Nat.cast_one]; ring
  rw [h1, Nat.ceil_natCast]; omega

private lemma ceil_div_sub_eq_div_sub {t K C : ℕ} (hK : 0 < K) (ht : (C + 1) * K - 1 ≤ t) :
    Nat.ceil (((t : ℝ) + 1) / (K : ℝ) - (C : ℝ)) - 1 = t / K - C := by
  have hK1 : 1 ≤ (C + 1) * K := Nat.mul_pos (Nat.succ_pos C) hK
  have hlt_K : t % K < K := Nat.mod_lt t hK
  have hdiv_mod : t / K * K + t % K = t := Nat.div_add_mod' t K
  have hle_mul : (C + 1) * K ≤ (t / K + 1) * K := by
    have h1 : (C + 1) * K ≤ t + 1 := by omega
    have h2 : t + 1 ≤ (t / K + 1) * K := by
      rw [Nat.add_mul, one_mul]; linarith [hdiv_mod, hlt_K]
    exact h1.trans h2
  have hC_le : C ≤ t / K := by have h1 := Nat.le_of_mul_le_mul_right hle_mul hK; omega
  set m : ℕ := t / K - C
  have hm_eq : (m + C) * K = t / K * K := by rw [Nat.sub_add_cancel hC_le]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have ht_eq : (t : ℝ) + 1 = ((m + C : ℕ) : ℝ) * (K : ℝ) + ((t % K : ℕ) : ℝ) + 1 := by
    have hnat : t + 1 = (m + C) * K + t % K + 1 := by
      calc t + 1 = t / K * K + t % K + 1 := by rw [hdiv_mod]
        _ = (m + C) * K + t % K + 1 := by rw [hm_eq]
    exact_mod_cast hnat
  have hval : ((t : ℝ) + 1) / (K : ℝ) - (C : ℝ) =
      (m : ℝ) + (((t % K : ℕ) : ℝ) + 1) / (K : ℝ) := by
    rw [ht_eq, Nat.cast_add]; field_simp [hK_pos.ne']; ring
  have hfrac_pos : 0 < (((t % K : ℕ) : ℝ) + 1) / (K : ℝ) := by positivity
  have hfrac_le : (((t % K : ℕ) : ℝ) + 1) / (K : ℝ) ≤ 1 := by
    rw [div_le_one hK_pos]; exact_mod_cast (by omega : t % K + 1 ≤ K)
  have hceil_eq : Nat.ceil (((t : ℝ) + 1) / (K : ℝ) - (C : ℝ)) = m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m)]; push_cast
    exact ⟨by linarith [hval], by linarith [hval]⟩
  rw [hceil_eq]; omega

private lemma cfw_goodSig_lin {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ} (hη1 : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    (s : ℕ) :
    1 * (s : ℝ) - ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) ≤
      ((goodSigSet f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η ∩ Set.Iic s).ncard : ℝ) := by
  have hlb := cfw_good_sig_card_ge hsmooth hdamp lmo x₀ hη1 hL₀_pos hL₀_le s
  rw [goodSigSet_def]; linarith

private lemma mp_goodSig_lin {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) (x₀ : E) {L₀ η : ℝ} (hη1 : 1 < η) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    (s : ℕ) :
    1 * (s : ℝ) - ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) ≤
      ((goodSigSet f gradf rSeq (mpSubroutine E) lmo x₀ L₀ η ∩ Set.Iic s).ncard : ℝ) := by
  have hlb := mp_good_sig_card_ge hsmooth hdamp lmo x₀ hη1 hL₀_pos hL₀_le s
  rw [goodSigSet_def]; linarith

private lemma pfw_goodSig_lin {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    {amo : ℕ → E → Finset E → E} {lmo : ℕ → E → E} {A : Set E} {x₀ : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (s : ℕ) :
    let a : ℝ := 1 / ((3 * A.ncard.factorial + 1 : ℕ) : ℝ)
    a * (s : ℝ) - ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - a) ≤
      ((goodSigSet f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ η ∩ Set.Iic s).ncard : ℝ) := by
  have hlb := pfw_good_sig_card_ge hsmooth hdamp hAfin hamo hlmo hx₀ hη1 hη2 hL₀_pos hL₀_le s
  rw [goodSigSet_def]; dsimp only
  rw [show 1 / ((3 * A.ncard.factorial + 1 : ℕ) : ℝ) * (s : ℝ) -
    ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1 / ((3 * A.ncard.factorial + 1 : ℕ) : ℝ)) =
    ((s : ℝ) + 1) / (3 * (Nat.factorial A.ncard : ℝ) + 1) -
      (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) by push_cast; ring]
  exact hlb

private lemma afw_goodSig_lin {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ : E} {L₀ η : ℝ}
    (hx₀ : x₀ ∈ A) (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hamo : IsAmoFor gradf amo) (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    (s : ℕ) :
    (1 / 2 : ℝ) * (s : ℝ) - ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1 / 2) ≤
      ((goodSigSet f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ η ∩ Set.Iic s).ncard :
        ℝ) := by
  have hlb := afw_good_sig_card_ge hsmooth hdamp amo lmo hx₀ hlmo hamo hη1 hη2 hL₀_pos hL₀_le s
  rw [goodSigSet_def]; linarith

private lemma pfw_threshold_le {C K t : ℕ} (hK : 0 < K) (ht : (C + 1) * K - 1 ≤ t) :
    (((C : ℝ) - 1 / (K : ℝ)) + 1) / (1 / (K : ℝ)) ≤ (t : ℝ) := by
  have hK1 : 1 ≤ (C + 1) * K := Nat.mul_pos (Nat.succ_pos C) hK
  have hreal : ((C : ℝ) + 1) * (K : ℝ) ≤ (t : ℝ) + 1 := by
    exact_mod_cast (by omega : (C + 1) * K ≤ t + 1)
  rw [show (((C : ℝ) - 1 / (K : ℝ)) + 1) / (1 / (K : ℝ)) = ((C : ℝ) + 1) * (K : ℝ) - 1 by
    field_simp [(Nat.cast_pos.mpr hK).ne']; ring]
  linarith

end FullSequenceHelpers

section ConvexFullSequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Corollary 2 for Closed-Loop Frank-Wolfe (`\label{cor:convex-full-sequence}` +
`\label{lem:fw-sub}`).** -/
theorem cfw_convex_full_sequence {L D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : ConvexOn ℝ Set.univ f)
    {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ convexHull ℝ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {t : ℕ} (ht : Nat.floor (Real.logb η (L / (r * L₀))) ≤ t) :
    f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t) - f xStar ≤
      max ((η / (2 - η)) * (f x₀ - f xStar)) (2 * L * D_A ^ 2 / (2 - η)) /
        ((t : ℝ) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) + η / (2 - η)) := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  have hadm := cfw_isAdmissibleSubroutine f gradf rSeq lmo x₀ L₀
    (convexHull_nonempty_iff.mp ⟨x₀, hx₀⟩) hAdiam hlmo hx₀ hxStar hsmooth.hasFDerivAt hL₀_pos.le
  have hgap : ∀ k, (f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k) - f xStar) / 1 ≤
      ⟪gradf (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k),
        acFwDir f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ k⟫ := fun k ↦ by
    rw [div_one, cfwSubroutine_dir, acFwV_def]
    exact frankWolfeGap_convex_ge hf hsmooth.hasFDerivAt hxStar (hlmo k _).2
  have hsub := full_seq_sublinear_one hsmooth hdamp' hadm hx₀ hopt hL₀_pos hL₀_le hη1 hη2 hgap
    one_pos (cfw_goodSig_lin hsmooth hdamp lmo x₀ hη1 hL₀_pos hL₀_le)
    (by linarith [Nat.cast_le (α := ℝ).mpr ht] :
      (((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) + 1) / 1 ≤ (t : ℝ))
  rwa [show 1 * (t : ℝ) - ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) +
      η / (2 - η) - 1 = (t : ℝ) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) +
      η / (2 - η) by ring] at hsub

/-- **Corollary 2 for Matching Pursuit (`\label{cor:convex-full-sequence}` +
`\label{lem:mp-sub}`).** -/
theorem mp_convex_full_sequence {L D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : ConvexOn ℝ Set.univ f)
    {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ} (hAne : A.Nonempty)
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ Submodule.span ℝ A) (hxStar : xStar ∈ Submodule.span ℝ A)
    (hopt : ∀ x ∈ Submodule.span ℝ A, f xStar ≤ f x) (hreg : IsRegularDictionary A f x₀ xStar)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {t : ℕ} (ht : Nat.floor (Real.logb η (L / (r * L₀))) ≤ t) :
    f (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t) - f xStar ≤
      max ((2 * atomicRadius A f x₀ xStar / (2 - η) - 1) * (f x₀ - f xStar))
          (2 * L * atomicRadius A f x₀ xStar ^ 2 * D_A ^ 2 / (2 - η)) /
        ((t : ℝ) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) +
          2 * atomicRadius A f x₀ xStar / (2 - η) - 1) := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  have hadm := mp_isAdmissibleSubroutine f gradf rSeq lmo x₀ L₀ hAne hAdiam hlmo hx₀ hxStar hreg
    hsmooth.hasFDerivAt
  have hgap := mp_convex_gap_atomicRadius f gradf rSeq lmo x₀ L₀ hAne hlmo hx₀ hxStar hreg hf
    hsmooth.hasFDerivAt
  have hsub := acFw_convex_full_sequence_sublinear hsmooth hdamp' hadm hx₀ hopt hL₀_pos hL₀_le
    hη1 hη2 (one_le_atomicRadius A f x₀ xStar) hgap one_pos
    (mp_goodSig_lin hsmooth hdamp lmo x₀ hη1 hL₀_pos hL₀_le)
    (by linarith [Nat.cast_le (α := ℝ).mpr ht] :
      (((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) + 1) / 1 ≤ (t : ℝ))
  rwa [show 1 * (t : ℝ) - ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) +
      2 * atomicRadius A f x₀ xStar / (2 - η) - 2 =
    (t : ℝ) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) +
      2 * atomicRadius A f x₀ xStar / (2 - η) - 1 by ring] at hsub

/-- **Corollary 2 for Pairwise Frank-Wolfe (`\label{cor:convex-full-sequence}` +
`\label{lem:pairwise-sub}`).** -/
theorem pfw_convex_full_sequence {L D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : ConvexOn ℝ Set.univ f)
    {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {t : ℕ}
    (ht : (Nat.floor (Real.logb η (L / (r * L₀))) + 1) * (3 * A.ncard.factorial + 1) - 1 ≤ t) :
    f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t) - f xStar ≤
      max ((η / (2 - η)) * (f x₀ - f xStar)) (2 * L * D_A ^ 2 / (2 - η)) /
        (((t : ℝ) + 1) / (3 * (Nat.factorial A.ncard : ℝ) + 1) -
          (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) + η / (2 - η) - 1) := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  have hadm := pfw_isAdmissibleSubroutine hsmooth hdamp' hAfin hAdiam hamo hlmo hx₀ hxStar
    hsmooth.hasFDerivAt hL₀_pos hL₀_le
  have hgap : ∀ k, (f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k) - f xStar) / 1 ≤
      ⟪gradf (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k),
        acFwDir f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ k⟫ := fun k ↦ by
    rw [div_one]; exact pfw_convex_gap_one rSeq hamo hlmo hx₀ hxStar hL₀_pos.le hf
      hsmooth.hasFDerivAt k
  set K : ℕ := 3 * A.ncard.factorial + 1
  have hsub := full_seq_sublinear_one hsmooth hdamp' hadm (subset_convexHull ℝ A hx₀) hopt
    hL₀_pos hL₀_le hη1 hη2 hgap (by positivity)
    (pfw_goodSig_lin hsmooth hdamp hAfin hamo hlmo hx₀ hη1 hη2 hL₀_pos hL₀_le)
    (pfw_threshold_le (Nat.succ_pos _) ht)
  rwa [show 1 / (K : ℝ) * (t : ℝ) -
      ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1 / (K : ℝ)) + η / (2 - η) - 1 =
      ((t : ℝ) + 1) / (3 * (Nat.factorial A.ncard : ℝ) + 1) -
        (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) + η / (2 - η) - 1 by
      have hK : (K : ℝ) = 3 * (Nat.factorial A.ncard : ℝ) + 1 := by dsimp [K]; push_cast; ring
      rw [← hK]; ring] at hsub

/-- **Corollary 2 for Away-Step Frank-Wolfe (`\label{cor:convex-full-sequence}` +
`\label{lem:away-sub}`).** -/
theorem afw_convex_full_sequence {L D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : ConvexOn ℝ Set.univ f)
    {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hamo : IsAmoFor gradf amo) (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A)
    (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {t : ℕ} (ht : 2 * Nat.floor (Real.logb η (L / (r * L₀))) + 1 ≤ t) :
    f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t) - f xStar ≤
      max ((η / (2 - η)) * (f x₀ - f xStar)) (2 * L * D_A ^ 2 / (2 - η)) /
        (((t : ℝ) + 1) / 2 - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) + η / (2 - η) - 1) := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  have hadm := afw_isAdmissibleSubroutine hsmooth hdamp' amo lmo hAdiam hlmo hamo hx₀ hxStar
    hL₀_pos hL₀_le
  have hgap : ∀ k, (f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k) - f xStar) / 1 ≤
      ⟪gradf (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k),
        acFwDir f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ k⟫ := fun k ↦ by
    rw [div_one]; exact afw_convex_gap_one rSeq amo lmo x₀ L₀ hf hsmooth.hasFDerivAt hxStar hlmo k
  have ht_r : 2 * (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) + 1 ≤ (t : ℝ) := by
    exact_mod_cast ht
  have hsub := full_seq_sublinear_one hsmooth hdamp' hadm (subset_convexHull ℝ A hx₀) hopt
    hL₀_pos hL₀_le hη1 hη2 hgap (by norm_num)
    (afw_goodSig_lin hsmooth hdamp amo lmo hx₀ hlmo hamo hη1 hη2 hL₀_pos hL₀_le)
    (by linarith : (((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1 / 2) + 1) /
      (1 / 2 : ℝ) ≤ (t : ℝ))
  rwa [show (1 / 2 : ℝ) * (t : ℝ) -
      ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1 / 2) + η / (2 - η) - 1 =
      ((t : ℝ) + 1) / 2 - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) +
        η / (2 - η) - 1 by ring] at hsub

end ConvexFullSequence

section LinearAndAcceleratedFullSequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Full-sequence linear convergence for Matching Pursuit (`\label{thm:linear-subroutines}` +
`\label{cor:convex-full-sequence}` + `\label{lem:mp-sub}`).** -/
theorem mp_accelerate_linear_full_sequence [FiniteDimensional ℝ E]
    {L μ D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ} (hAcpt : IsCompact A)
    (hAne : A.Nonempty) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hx₀ : x₀ ∈ Submodule.span ℝ A) (hxStar : xStar ∈ Submodule.span ℝ A)
    (hopt : ∀ x ∈ Submodule.span ℝ A, f xStar ≤ f x) (hreg : IsRegularDictionary A f x₀ xStar)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {t : ℕ} (ht : Nat.floor (Real.logb η (L / (r * L₀))) ≤ t) :
    f (acFwX f gradf rSeq (mpSubroutine E) lmo x₀ L₀ t) - f xStar ≤
      (f x₀ - f xStar) *
        (max (1 - (1 - η / 2) / atomicRadius A f x₀ xStar)
          (1 - (1 - η / 2) / ((1 / (2 * μ * minDirectionalWidth A ^ 2)) * L * D_A ^ 2))) ^
          (t - Nat.floor (Real.logb η (L / (r * L₀)))) := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  have hfull := acFw_convex_full_sequence f gradf rSeq (mpSubroutine E) lmo x₀ xStar L₀ η
    one_pos (mp_goodSig_lin hsmooth hdamp lmo x₀ hη1 hL₀_pos hL₀_le)
    (mp_accelerate_linear hsmooth hf hμ hdamp' lmo hAcpt hAne hAdiam hlmo hx₀ hxStar hopt hreg
      hη1 hη2 hL₀_pos hL₀_le)
    (by linarith [Nat.cast_le (α := ℝ).mpr ht] :
      (((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) + 1) / 1 ≤ (t : ℝ))
  rwa [ceil_sub_add_one ht] at hfull

/-- **Full-sequence linear convergence for Pairwise Frank-Wolfe
(`\label{thm:linear-subroutines}` + `\label{cor:convex-full-sequence}` +
`\label{lem:pairwise-sub}`).** -/
theorem pfw_accelerate_linear_full_sequence {L μ D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) {t : ℕ}
    (ht : (Nat.floor (Real.logb η (L / (r * L₀))) + 1) * (3 * A.ncard.factorial + 1) - 1 ≤ t) :
    f (acFwX f gradf rSeq (pfwSubroutine amo) lmo x₀ L₀ t) - f xStar ≤
      (f x₀ - f xStar) *
        (max (η / 2)
          (1 - (1 - η / 2) / ((1 / (2 * geoStrongConvexity A f gradf)) * L * D_A ^ 2))) ^
          (t / (3 * A.ncard.factorial + 1) - Nat.floor (Real.logb η (L / (r * L₀)))) := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  set K : ℕ := 3 * A.ncard.factorial + 1
  have hfull := acFw_convex_full_sequence f gradf rSeq (pfwSubroutine amo) lmo x₀ xStar L₀ η
    (by positivity) (pfw_goodSig_lin hsmooth hdamp hAfin hamo hlmo hx₀ hη1 hη2 hL₀_pos hL₀_le)
    (pfw_accelerate_linear hsmooth hf hμ hdamp' amo lmo hAfin hAdiam hamo hlmo hx₀ hxStar hopt
      hη1 hη2 hL₀_pos hL₀_le)
    (pfw_threshold_le (Nat.succ_pos _) ht)
  rw [show 1 / (K : ℝ) * (t : ℝ) -
      ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1 / (K : ℝ)) =
      ((t : ℝ) + 1) / (K : ℝ) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) by ring,
    ceil_div_sub_eq_div_sub (Nat.succ_pos _) ht] at hfull
  exact hfull

/-- **Full-sequence linear convergence for Away-Step Frank-Wolfe
(`\label{thm:linear-subroutines}` + `\label{cor:convex-full-sequence}` +
`\label{lem:away-sub}`).** -/
theorem afw_accelerate_linear_full_sequence {L μ D_A : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (amo : ℕ → E → Finset E → E) (lmo : ℕ → E → E) {A : Set E} {x₀ xStar : E} {L₀ η : ℝ}
    (hAfin : A.Finite) (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A) (hamo : IsAmoFor gradf amo)
    (hlmo : ∀ k x, lmo k x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo k x))
    (hx₀ : x₀ ∈ A) (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {t : ℕ} (ht : 2 * Nat.floor (Real.logb η (L / (r * L₀))) + 1 ≤ t) :
    f (acFwX f gradf rSeq (afwSubroutine gradf amo) lmo x₀ L₀ t) - f xStar ≤
      (f x₀ - f xStar) *
        (max (η / 2)
          (1 - (1 - η / 2) / ((2 / geoStrongConvexity A f gradf) * L * D_A ^ 2))) ^
          (t / 2 - Nat.floor (Real.logb η (L / (r * L₀)))) := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  have ht_r : 2 * (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) + 1 ≤ (t : ℝ) := by
    exact_mod_cast ht
  have hfull := acFw_convex_full_sequence f gradf rSeq (afwSubroutine gradf amo) lmo x₀ xStar L₀ η
    (by norm_num) (afw_goodSig_lin hsmooth hdamp amo lmo hx₀ hlmo hamo hη1 hη2 hL₀_pos hL₀_le)
    (afw_accelerate_linear hsmooth hf hμ hdamp' amo lmo hAfin hAdiam hamo hlmo hx₀ hxStar hopt
      hη1 hη2 hL₀_pos hL₀_le)
    (by linarith : (((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1 / 2) + 1) /
      (1 / 2 : ℝ) ≤ (t : ℝ))
  rw [show (1 / 2 : ℝ) * (t : ℝ) -
      ((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1 / 2) =
      ((t : ℝ) + 1) / ((2 : ℕ) : ℝ) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) by
      push_cast; ring,
    ceil_div_sub_eq_div_sub (by norm_num : 0 < 2) (by omega)] at hfull
  exact hfull

/-- **Full-sequence accelerated `O(1 / t^2)` sublinear convergence for Closed-Loop Frank-Wolfe
(`\label{thm:accelerate:sublinear}` + `\label{cor:convex-full-sequence}` +
`\label{lem:fw-sub}`).** -/
theorem cfw_accelerate_sublinear_full_sequence {L D_A α μ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) {A : Set E} {xNeg1 x₀ xStar : E} {L₀ η : ℝ}
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hxNeg1 : xNeg1 ∈ A) (hx₀ : x₀ ∈ A) (hx₀_min : IsMinOn (fun v ↦ ⟪gradf xNeg1, v⟫) A x₀)
    (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hscX : IsStronglyConvexSet α (convexHull ℝ A))
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {t : ℕ} (ht : Nat.floor (Real.logb η (L / (r * L₀))) ≤ t) :
    f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t) - f xStar ≤
      (max (L * D_A ^ 2 / 2)
        (18 * (1 / (1 + Real.sqrt (η / 2))) ^ 2 *
          ((α * Real.sqrt μ) / (8 * Real.sqrt 2 * L)) ^ (-2 : ℤ)) *
        (1 / (1 - Real.sqrt (η / 2))) ^ 2) /
        ((t : ℝ) - (Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) +
          1 / (1 - Real.sqrt (η / 2))) ^ 2 := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  have hsubseq : ∀ k : ℕ, f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀
        (goodSigIndex f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η k)) - f xStar ≤
      (max (L * D_A ^ 2 / 2)
        (18 * (1 / (1 + Real.sqrt (η / 2))) ^ 2 *
          ((α * Real.sqrt μ) / (8 * Real.sqrt 2 * L)) ^ (-2 : ℤ)) *
        (1 / (1 - Real.sqrt (η / 2))) ^ 2) /
        ((k : ℝ) + 1 / (1 - Real.sqrt (η / 2))) ^ 2 := fun k ↦ by
    rw [goodSigIndex_def, goodSigSet_def, cfw_goodSigIndex_eq_sigIndex]
    exact cfw_accelerate_sublinear hsmooth hf hμ hdamp' lmo hAdiam hlmo hxNeg1 hx₀ hx₀_min
      hxStar hopt hscX hη1 hη2 hL₀_pos hL₀_le k
  have hfull := acFw_convex_full_sequence f gradf rSeq (cfwSubroutine E) lmo x₀ xStar L₀ η
    one_pos (cfw_goodSig_lin hsmooth hdamp lmo x₀ hη1 hL₀_pos hL₀_le) hsubseq
    (by linarith [Nat.cast_le (α := ℝ).mpr ht] :
      (((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) + 1) / 1 ≤ (t : ℝ))
  rwa [ceil_sub_add_one ht, Nat.cast_sub ht] at hfull

/-- **Full-sequence accelerated linear convergence for Closed-Loop Frank-Wolfe
(`\label{thm:accelerate:linear}` + `\label{cor:convex-full-sequence}` +
`\label{lem:fw-sub}`).** -/
theorem cfw_accelerate_linear_full_sequence {L D_A α g : ℝ} {f : E → ℝ} {gradf : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hf : ConvexOn ℝ Set.univ f)
    {rSeq : ℕ → ℝ} {r : ℝ}
    (hdamp : (∀ k, rSeq k ∈ Set.Ioc (0 : ℝ) 1) ∧ r ∈ Set.Ioc (0 : ℝ) 1 ∧ HasProd rSeq r)
    (lmo : ℕ → E → E) {A : Set E} {xNeg1 x₀ xStar : E} {L₀ η : ℝ}
    (hAdiam : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D_A)
    (hlmo : ∀ t x, lmo t x ∈ A ∧ IsMinOn (fun u ↦ ⟪gradf x, u⟫) A (lmo t x))
    (hxNeg1 : xNeg1 ∈ A) (hx₀ : x₀ ∈ A) (hx₀_min : IsMinOn (fun v ↦ ⟪gradf xNeg1, v⟫) A x₀)
    (hxStar : xStar ∈ convexHull ℝ A) (hopt : ∀ x ∈ convexHull ℝ A, f xStar ≤ f x)
    (hscX : IsStronglyConvexSet α (convexHull ℝ A))
    (hgrad_nz : HasNonzeroGradOn g (convexHull ℝ A) gradf)
    (hη1 : 1 < η) (hη2 : η < 2) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L)
    {t : ℕ} (ht : Nat.floor (Real.logb η (L / (r * L₀))) ≤ t) :
    f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ t) - f xStar ≤
      (L * D_A ^ 2 / 2) *
        (max (η / 2) (1 - (1 - η / 2) * (α * g / (8 * L)))) ^
          (t - Nat.floor (Real.logb η (L / (r * L₀)))) := by
  have hdamp' : IsAdmissibleDamping rSeq := isAdmissibleDamping_iff.mpr ⟨hdamp.1, r, hdamp.2⟩
  have hsubseq : ∀ k : ℕ, f (acFwX f gradf rSeq (cfwSubroutine E) lmo x₀ L₀
        (goodSigIndex f gradf rSeq (cfwSubroutine E) lmo x₀ L₀ η k)) - f xStar ≤
      (L * D_A ^ 2 / 2) *
        (max (η / 2) (1 - (1 - η / 2) * (α * g / (8 * L)))) ^ k := fun k ↦ by
    rw [goodSigIndex_def, goodSigSet_def, cfw_goodSigIndex_eq_sigIndex]
    exact cfw_accelerate_linear hsmooth hf hdamp' lmo hAdiam hlmo hxNeg1 hx₀ hx₀_min hxStar hopt
      hscX hgrad_nz hη1 hη2 hL₀_pos hL₀_le k
  have hfull := acFw_convex_full_sequence f gradf rSeq (cfwSubroutine E) lmo x₀ xStar L₀ η
    one_pos (cfw_goodSig_lin hsmooth hdamp lmo x₀ hη1 hL₀_pos hL₀_le) hsubseq
    (by linarith [Nat.cast_le (α := ℝ).mpr ht] :
      (((Nat.floor (Real.logb η (L / (r * L₀))) : ℝ) - 1) + 1) / 1 ≤ (t : ℝ))
  rwa [ceil_sub_add_one ht] at hfull

end LinearAndAcceleratedFullSequence

end Papers.arxiv_2605_15512
