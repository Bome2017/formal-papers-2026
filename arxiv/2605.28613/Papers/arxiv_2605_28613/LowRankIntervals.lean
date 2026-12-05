module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Existence of Low-Rank Intervals (`arXiv:2605.28613`, Section 3)

Formalizes Section 3 and the corresponding appendix proofs of Wang and Chou (2026),
*Implicit Regularization in Perturbed Deep Matrix Factorization: Spectral Conditions and
Stability* (`arXiv:2605.28613`), under standard Lean axioms:
- `kEps_pos` and `t2Id_antitone_eps`: positivity of `K_ε` and antitonicity of `T_2^{Id}` in `ε`.
- `lemma_T0`: simplification of the lower endpoint `T_0` when `T_2^{Id}` is monotone along the
  nonincreasing spectrum.
- `tFun_eq_add`, `lemma_suff_decay`, `lemma_t_root`, `lemma_A_add_C_bound`, and
  `lemma_suff_decay_gap`: decomposition `T(x) = A(x) + B(x) + C(x)`, derivative bounds, and
  sufficient spectral-gap conditions for `T(λ_ℓ) ≥ T(λ_{ℓ+1})`.
- `thm_spectral_time_explicit` and `thm_spectral_time_gap_pos`: explicit expressions for `T_0`
  and `T_1` and positivity of the low-rank interval `T_0 < T_1` under the sharp repaired
  thresholds `α < α*` and `η < η*` (`+ 3 K_ε` sign in `main.tex` line 432).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_28613

private theorem kEps_eq (ε : ℝ) :
    kEps ε = Real.log (8 / ε) - |Real.log (1 - Real.sqrt (1 / 3))| := rfl

private theorem t2Id_eq (lam eps α η : ℝ) :
    t2Id lam eps α η =
      1 / (2 * η * lam) * (Real.log (lam / α ^ 2 - 1) - Real.log 2) +
        (⌈Real.sqrt (lam / 3) * (1 / α)⌉ : ℝ) +
        (Real.log (Real.sqrt lam / eps) - |Real.log (1 - Real.sqrt (1 / 3))|) /
          |Real.log (1 - 2 * η * lam / 3)| := rfl

private theorem tFun_eq (ε α η x : ℝ) :
    tFun ε α η x = t2Id x (Real.sqrt x / 8 * ε) α η := rfl

private theorem aFun_eq (α η x : ℝ) :
    aFun α η x = 1 / (2 * η * x) * (Real.log (x / α ^ 2 - 1) - Real.log 2) := rfl

private theorem bFun_eq (α x : ℝ) :
    bFun α x = (⌈Real.sqrt (x / 3) * (1 / α)⌉ : ℝ) := rfl

private theorem cFun_eq (ε η x : ℝ) :
    cFun ε η x = kEps ε / |Real.log (1 - 2 / 3 * η * x)| := rfl

private theorem phiFun_eq (t : ℝ) :
    phiFun t = Real.log (t / 2) - 1 / t - 1 := rfl

private theorem kappaBound_eq (ε η x₁ x₂ : ℝ) :
    kappaBound ε η x₁ x₂ =
      2 * η * kEps ε / (3 * (1 - 2 / 3 * η * x₁) * (Real.log (1 - 2 / 3 * η * x₂)) ^ 2) := rfl

private theorem alphaStar_eq (lamL lamNext ε ε' : ℝ) :
    alphaStar lamL lamNext ε ε' =
      Real.exp (1 / (2 * (lamL - lamNext)) *
        (lamL * Real.log (ε' * lamNext) -
          lamNext * (Real.log lamL - Real.log 2 - 3 * kEps ε))) := rfl

private theorem etaStar_eq (lamL lamNext ε ε' α : ℝ) :
    etaStar lamL lamNext ε ε' α =
      ((1 / lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / ε' - 1)) -
        (1 / lamL) * (Real.log (lamL / α ^ 2 - 1) - Real.log 2 - 3 * kEps ε)) /
        (2 * (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ)) := rfl

/-! ### 1. Monotonicity in Precision and Simplification of `T₀` -/

/-- Positivity of `K_ε = ln(8 / ε) - |ln(1 - √(1 / 3))|` for `ε ∈ (0, 1)` (`main.tex` eq. (13)). -/
theorem kEps_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : 0 < kEps ε := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 / 3) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt (1 / 3) < 7 / 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub_pos : 0 < 1 - Real.sqrt (1 / 3) := by linarith
  have hlog_nonpos : Real.log (1 - Real.sqrt (1 / 3)) ≤ 0 :=
    Real.log_nonpos hsub_pos.le (by linarith)
  have h8_div_pos : 0 < 8 / ε := div_pos (by norm_num) hε.1
  have h8_lt : 8 < 8 / ε := (lt_div_iff₀ hε.1).mpr (by linarith [hε.2])
  have hprod_gt : 1 < (8 / ε) * (1 - Real.sqrt (1 / 3)) := by
    have h2 : 8 * (1 - Real.sqrt (1 / 3)) < (8 / ε) * (1 - Real.sqrt (1 / 3)) :=
      mul_lt_mul_of_pos_right h8_lt hsub_pos
    linarith
  rw [kEps_eq, abs_of_nonpos hlog_nonpos, sub_neg_eq_add,
    ← Real.log_mul h8_div_pos.ne' hsub_pos.ne']
  exact Real.log_pos hprod_gt

/-- `T_2^{Id}(λ, ε, α, η)` is antitone in `ε > 0` when `0 < η`, `0 < λ`, and `2 η λ / 3 < 1`
(`main.tex`, Appendix proof of Lemma 3.1). -/
theorem t2Id_antitone_eps {lam eps₁ eps₂ α η : ℝ} (hη : 0 < η) (hlam : 0 < lam)
    (hηlam : 2 * η * lam / 3 < 1) (heps₁ : 0 < eps₁) (heps : eps₁ ≤ eps₂) :
    t2Id lam eps₂ α η ≤ t2Id lam eps₁ α η := by
  have heps₂ : 0 < eps₂ := lt_of_lt_of_le heps₁ heps
  have hu_pos : 0 < 2 * η * lam / 3 := by positivity
  have hlog_neg : Real.log (1 - 2 * η * lam / 3) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  have habs_pos : 0 < |Real.log (1 - 2 * η * lam / 3)| := abs_pos.mpr hlog_neg.ne
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hlog_le : Real.log (Real.sqrt lam / eps₂) ≤ Real.log (Real.sqrt lam / eps₁) :=
    Real.log_le_log (div_pos hsqrt_pos heps₂)
      (div_le_div_of_nonneg_left hsqrt_pos.le heps₁ heps)
  rw [t2Id_eq, t2Id_eq]
  gcongr

/-- If `ε ∈ (0, 1)`, `λ_0 > 1/16`, `0 < η`, `2 η λ_0 / 3 < 1`, and
`l ↦ T_2^{Id}(λ_l, (√λ_l / 8) ε, α, η)` is nondecreasing in index `l`, then `T_0` simplifies to
the final eigenvalue's time `T_2^{Id}(λ_{L-1}, (√λ_{L-1} / 8) ε, α, η)` (`main.tex` Lemma 3.1). -/
theorem lemma_T0 {L : ℕ} (hL : 0 < L) (lams : Fin L → ℝ) (ε α η : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hlam0 : 1 / 16 < lams ⟨0, hL⟩)
    (hη₀ : 0 < η) (hηlam0 : 2 * η * lams ⟨0, hL⟩ / 3 < 1)
    (hmono : Monotone (fun l : Fin L ↦ tFun ε α η (lams l))) :
    t0Threshold hL lams ε α η =
      t2Id (lams ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)
        (Real.sqrt (lams ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) / 8 * ε) α η := by
  let l₀ : Fin L := ⟨0, hL⟩
  let lLast : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  have hlam0_sq : (1 / 4 : ℝ) ^ 2 < lams l₀ := by dsimp [l₀]; linarith
  have hlam0_pos : 0 < lams l₀ := by linarith
  have hsqrt0_gt : 1 / 4 < Real.sqrt (lams l₀) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) hlam0_sq
  have hsqrt0_pos : 0 < Real.sqrt (lams l₀) := by linarith
  have hsqrt0_mul : Real.sqrt (lams l₀) / 4 < lams l₀ := by
    calc
      Real.sqrt (lams l₀) / 4 = (1 / 4) * Real.sqrt (lams l₀) := by ring
      _ < Real.sqrt (lams l₀) * Real.sqrt (lams l₀) :=
        mul_lt_mul_of_pos_right hsqrt0_gt hsqrt0_pos
      _ = lams l₀ := Real.mul_self_sqrt hlam0_pos.le
  have heps_le : Real.sqrt (lams l₀) / 8 * ε ≤ lams l₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hε₁.le (by positivity : 0 ≤ Real.sqrt (lams l₀) / 8)
    linarith
  have hhead : t2Id (lams l₀) (lams l₀ / 2) α η ≤ tFun ε α η (lams l₀) :=
    t2Id_antitone_eps hη₀ hlam0_pos hηlam0 (by positivity) heps_le
  have hsup_eq :
      (Finset.sup' Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun l : Fin L ↦ tFun ε α η (lams l)) =
        tFun ε α η (lams lLast) :=
    le_antisymm
      (Finset.sup'_le _ _ fun l _ ↦ hmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.2)))
      (Finset.le_sup' (fun l : Fin L ↦ tFun ε α η (lams l)) (Finset.mem_univ lLast))
  have hhead_le : t2Id (lams l₀) (lams l₀ / 2) α η ≤ tFun ε α η (lams lLast) :=
    hhead.trans (hmono (Fin.le_def.mpr (Nat.zero_le _)))
  change max (t2Id (lams l₀) (lams l₀ / 2) α η)
      (Finset.sup' Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun l : Fin L ↦ tFun ε α η (lams l)) =
    tFun ε α η (lams lLast)
  rw [hsup_eq, max_eq_right hhead_le]

/-- Additive decomposition `T(x) = A(x) + B(x) + C(x)` for `x > 0` (`main.tex` eq. (11)). -/
theorem tFun_eq_add {ε α η x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    tFun ε α η x = aFun α η x + bFun α x + cFun ε η x := by
  have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hquot : Real.sqrt x / (Real.sqrt x / 8 * ε) = 8 / ε := by field_simp [hsqrt_ne, hε.ne']
  have harg : 1 - 2 * η * x / 3 = 1 - 2 / 3 * η * x := by ring
  rw [tFun_eq, t2Id_eq, aFun_eq, bFun_eq, cFun_eq, kEps_eq, hquot, harg]

/-! ### 2. Derivative Bounds and Mean Value Decay -/

/-- Exact derivative of `A(x)` for `x > α^2`, `α > 0`, `η > 0` (`main.tex` Section 3). -/
private theorem hasDerivAt_aFun {α η x : ℝ} (hα : 0 < α) (hη : 0 < η) (hx : α ^ 2 < x) :
    HasDerivAt (aFun α η) (-phiFun (x / α ^ 2 - 1) / (2 * η * x ^ 2)) x := by
  have hx_pos : 0 < x := lt_trans (sq_pos_of_pos hα) hx
  have ht_pos : 0 < x / α ^ 2 - 1 := by
    rw [sub_pos, one_lt_div (sq_pos_of_pos hα)]; exact hx
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 / (2 * η * y)) (-1 / (2 * η * x ^ 2)) x := by
    have hmul : HasDerivAt (fun y : ℝ ↦ 2 * η * y) (2 * η * 1) x :=
      (hasDerivAt_id x).const_mul (2 * η)
    have hinv := hmul.inv (by positivity : 2 * η * x ≠ 0)
    have hfun : (fun y : ℝ ↦ 1 / (2 * η * y)) = (fun y : ℝ ↦ 2 * η * y)⁻¹ :=
      funext fun y ↦ one_div _
    rw [← hfun] at hinv
    have hval : -(2 * η * 1) / (2 * η * x) ^ 2 = -1 / (2 * η * x ^ 2) := by
      field_simp [hη.ne', hx_pos.ne']
    rwa [hval] at hinv
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (y / α ^ 2 - 1) - Real.log 2)
      (1 / (x - α ^ 2)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ y / α ^ 2 - 1) (1 / α ^ 2) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const (α ^ 2)).sub_const 1
    have hlog := (hlin.log ht_pos.ne').sub_const (Real.log 2)
    have hxα_ne : x - α ^ 2 ≠ 0 := sub_ne_zero.mpr hx.ne'
    have hval : 1 / α ^ 2 / (x / α ^ 2 - 1) = 1 / (x - α ^ 2) := by
      field_simp [hα.ne', hxα_ne]
    rwa [hval] at hlog
  have hprod := h1.mul h2
  change HasDerivAt (aFun α η) _ x at hprod
  have hxα_ne : x - α ^ 2 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hval : (-1 / (2 * η * x ^ 2)) * (Real.log (x / α ^ 2 - 1) - Real.log 2) +
      (1 / (2 * η * x)) * (1 / (x - α ^ 2)) = -phiFun (x / α ^ 2 - 1) / (2 * η * x ^ 2) := by
    rw [phiFun_eq, Real.log_div ht_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp [hη.ne', hx_pos.ne', hα.ne', hxα_ne]
    ring
  rwa [hval] at hprod

/-- Exact derivative of `C(x)` for `0 < x` and `2 / 3 * η * x < 1` (`main.tex` eq. (15)). -/
private theorem hasDerivAt_cFun (ε : ℝ) {η x : ℝ} (hη : 0 < η) (hx : 0 < x)
    (hηx : 2 / 3 * η * x < 1) :
    HasDerivAt (cFun ε η) (-kappaBound ε η x x) x := by
  have hu_pos : 0 < 2 / 3 * η * x := by positivity
  have h1u_pos : 0 < 1 - 2 / 3 * η * x := by linarith
  have hlog_ne : Real.log (1 - 2 / 3 * η * x) ≠ 0 :=
    (Real.log_neg h1u_pos (by linarith)).ne
  have hev : (fun y : ℝ ↦ |Real.log (1 - 2 / 3 * η * y)|) =ᶠ[nhds x]
      (fun y : ℝ ↦ -Real.log (1 - 2 / 3 * η * y)) := by
    have hmem : Set.Ioo 0 (3 / (2 * η)) ∈ nhds x :=
      Ioo_mem_nhds hx ((lt_div_iff₀ (by positivity : 0 < 2 * η)).mpr (by linarith))
    refine Filter.eventuallyEq_of_mem hmem fun y hy ↦ ?_
    have hy_lt : 2 / 3 * η * y < 1 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * η)).mp hy.2; linarith
    have hy_pos : 0 < 2 / 3 * η * y := by have := hy.1; positivity
    exact abs_of_neg (Real.log_neg (by linarith) (by linarith))
  have hneg_log : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - 2 / 3 * η * y))
      ((2 / 3 * η) / (1 - 2 / 3 * η * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - 2 / 3 * η * y) (-(2 / 3 * η)) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 / 3 * η)).const_sub 1
    convert (hlin.log h1u_pos.ne').neg using 1
    ring
  have habs_deriv := hneg_log.congr_of_eventuallyEq hev
  have hmul := (habs_deriv.inv (abs_ne_zero.mpr hlog_ne)).const_mul (kEps ε)
  change HasDerivAt (cFun ε η) _ x at hmul
  have hval : kEps ε * (-((2 / 3 * η) / (1 - 2 / 3 * η * x)) /
      |Real.log (1 - 2 / 3 * η * x)| ^ 2) = -kappaBound ε η x x := by
    rw [kappaBound_eq, sq_abs]
    field_simp [h1u_pos.ne', hlog_ne]
  rwa [hval] at hmul

/-- Combined derivative of `A + C` on `(α^2, 3 / (2 η))`. -/
private theorem hasDerivAt_aFun_add_cFun (ε : ℝ) {α η x : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hx_low : α ^ 2 < x) (hx_high : 2 / 3 * η * x < 1) :
    HasDerivAt (fun y : ℝ ↦ aFun α η y + cFun ε η y)
      (-phiFun (x / α ^ 2 - 1) / (2 * η * x ^ 2) - kappaBound ε η x x) x := by
  have hx_pos : 0 < x := lt_trans (sq_pos_of_pos hα) hx_low
  have hsum := (hasDerivAt_aFun hα hη hx_low).add (hasDerivAt_cFun ε hη hx_pos hx_high)
  have hval : -phiFun (x / α ^ 2 - 1) / (2 * η * x ^ 2) + -kappaBound ε η x x =
      -phiFun (x / α ^ 2 - 1) / (2 * η * x ^ 2) - kappaBound ε η x x := by ring
  rwa [hval] at hsum

/-- Sufficient decay condition across `m` ceiling levels: if `x₁ < x₂`, `[x₁, x₂] ⊆ D`,
`B(x₂) - B(x₁) ≤ m`, `deriv (A + C) x ≤ -κ` on `[x₁, x₂]`, and `m / κ ≤ x₂ - x₁`, then
`T(x₂) ≤ T(x₁)` (`main.tex` Lemma 3.2). -/
theorem lemma_suff_decay {ε ε' α η x₁ x₂ κ : ℝ} {m : ℕ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 3))
    (hα : 0 < α) (hη : 0 < η) (hx₁₂ : x₁ < x₂)
    (hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo (α ^ 2 / ε') (1 / (4 * η)))
    (hb : bFun α x₂ - bFun α x₁ ≤ (m : ℝ))
    (hκ : 0 < κ)
    (hderiv : ∀ x ∈ Set.Icc x₁ x₂, deriv (fun y ↦ aFun α η y + cFun ε η y) x ≤ -κ)
    (hgap : (m : ℝ) / κ ≤ x₂ - x₁) :
    tFun ε α η x₂ ≤ tFun ε α η x₁ := by
  let f : ℝ → ℝ := fun y ↦ aFun α η y + cFun ε η y
  have hpoint : ∀ x ∈ Set.Icc x₁ x₂, α ^ 2 < x ∧ 2 / 3 * η * x < 1 := by
    intro x hx
    have hxD := hsub hx
    have hα_lt : α ^ 2 < x := by
      have h1 : α ^ 2 < α ^ 2 / ε' := by
        rw [lt_div_iff₀ hε'.1]
        nlinarith [sq_pos_of_pos hα, hε'.2]
      exact lt_trans h1 hxD.1
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * η)).mp hxD.2
    have h2 : 0 < η * x := mul_pos hη (lt_trans (sq_pos_of_pos hα) hα_lt)
    exact ⟨hα_lt, by linarith⟩
  have hdiff : ∀ x ∈ Set.Icc x₁ x₂, HasDerivAt f (deriv f x) x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpoint x hx
    have hd : HasDerivAt f (-phiFun (x / α ^ 2 - 1) / (2 * η * x ^ 2) - kappaBound ε η x x) x :=
      hasDerivAt_aFun_add_cFun ε hα hη h1 h2
    have hdeq := hd.deriv
    rwa [hdeq]
  have hcont : ContinuousOn f (Set.Icc x₁ x₂) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hx₁₂ hcont
    (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
  have hslope_le : (f x₂ - f x₁) / (x₂ - x₁) ≤ -κ :=
    hc_eq ▸ hderiv c (Set.Ioo_subset_Icc_self hc_mem)
  have hf_le : f x₂ - f x₁ ≤ -κ * (x₂ - x₁) := (div_le_iff₀ (sub_pos.mpr hx₁₂)).mp hslope_le
  have hm_le : (m : ℝ) ≤ (x₂ - x₁) * κ := (div_le_iff₀ hκ).mp hgap
  obtain ⟨hx₁_low, hx₁_high⟩ := hpoint x₁ (Set.left_mem_Icc.mpr hx₁₂.le)
  obtain ⟨hx₂_low, hx₂_high⟩ := hpoint x₂ (Set.right_mem_Icc.mpr hx₁₂.le)
  have ht₁ := tFun_eq_add (α := α) (η := η) hε.1 (lt_trans (sq_pos_of_pos hα) hx₁_low)
  have ht₂ := tFun_eq_add (α := α) (η := η) hε.1 (lt_trans (sq_pos_of_pos hα) hx₂_low)
  dsimp only [f] at hf_le
  linarith

/-- `φ(t) = ln(t / 2) - 1 / t - 1` is strictly increasing on `(0, ∞)`. -/
private theorem phiFun_strictMonoOn : StrictMonoOn phiFun (Set.Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  have hs_pos : 0 < s := hs
  have ht_pos : 0 < t := ht
  have hlog : Real.log (s / 2) < Real.log (t / 2) := Real.log_lt_log (by linarith) (by linarith)
  have hinv : 1 / t < 1 / s := one_div_lt_one_div_of_lt hs_pos hst
  rw [phiFun_eq, phiFun_eq]
  linarith

/-- `φ(t) = ln(t / 2) - 1 / t - 1` has a unique positive root `t* < 2 e + 1`, and `φ(t) > 0`
for all `t > t*` (`main.tex` Lemma 3.3). -/
theorem lemma_t_root :
    (∃! t_star : ℝ, 0 < t_star ∧ phiFun t_star = 0) ∧
      ∀ t_star : ℝ, 0 < t_star → phiFun t_star = 0 →
        (∀ t : ℝ, t_star < t → 0 < phiFun t) ∧ t_star < 2 * Real.exp 1 + 1 := by
  let t₀ : ℝ := 2 * Real.exp 1 + 1
  have hexp_gt : 2 < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
  have hphi2 : phiFun 2 < 0 := by
    rw [phiFun_eq, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]; norm_num
  have hphit₀ : 0 < phiFun t₀ := by
    have hlt_exp : (2 * Real.exp 1) / t₀ < Real.exp (-1 / t₀) := by
      have h1 := Real.add_one_lt_exp (by positivity : (-1 / t₀) ≠ 0)
      have h2 : -1 / t₀ + 1 = (2 * Real.exp 1) / t₀ := by
        dsimp [t₀]; field_simp [ht₀_pos.ne']; ring
      linarith
    have hlog_lt := Real.log_lt_log (by positivity : 0 < (2 * Real.exp 1) / t₀) hlt_exp
    rw [Real.log_exp, Real.log_div (by positivity) ht₀_pos.ne',
      Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp, neg_div] at hlog_lt
    have hlog_half : Real.log (t₀ / 2) = Real.log t₀ - Real.log 2 :=
      Real.log_div ht₀_pos.ne' (by norm_num)
    rw [phiFun_eq]
    linarith
  have hcont : ContinuousOn phiFun (Set.Icc 2 t₀) := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hdiv2 : ContinuousAt (fun y : ℝ ↦ y / 2) x := continuousAt_id.div_const 2
    have h1 : ContinuousAt (fun y : ℝ ↦ Real.log (y / 2)) x := hdiv2.log (by linarith)
    have h2 : ContinuousAt (fun y : ℝ ↦ (1 : ℝ) / y) x :=
      continuousAt_const.div continuousAt_id hx_pos.ne'
    exact ((h1.sub h2).sub continuousAt_const).continuousWithinAt
  obtain ⟨t_star, ht_mem, ht_zero⟩ :=
    intermediate_value_Icc (by dsimp [t₀]; linarith : (2 : ℝ) ≤ t₀) hcont ⟨hphi2.le, hphit₀.le⟩
  have ht_pos : 0 < t_star := by linarith [ht_mem.1]
  refine ⟨⟨t_star, ⟨ht_pos, ht_zero⟩, ?_⟩, ?_⟩
  · intro s ⟨hs_pos, hs_zero⟩
    rcases lt_trichotomy s t_star with hlt | rfl | hgt
    · linarith [phiFun_strictMonoOn hs_pos ht_pos hlt]
    · rfl
    · linarith [phiFun_strictMonoOn ht_pos hs_pos hgt]
  · intro r hr_pos hr_zero
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · linarith [phiFun_strictMonoOn hr_pos (lt_trans hr_pos ht) ht]
    · by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · linarith [phiFun_strictMonoOn ht₀_pos hr_pos hlt]

/-- Positivity of `κ(x₁, x₂)` for `0 < x₁ ≤ x₂` and `2 / 3 * η * x₂ < 1`. -/
private theorem kappaBound_pos {ε η x₁ x₂ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (hηx₂ : 2 / 3 * η * x₂ < 1) :
    0 < kappaBound ε η x₁ x₂ := by
  have hk_pos : 0 < kEps ε := kEps_pos hε
  have h1u₁_pos : 0 < 1 - 2 / 3 * η * x₁ := by nlinarith
  have hu₂_pos : 0 < 2 / 3 * η * x₂ := by nlinarith
  have h1u₂_pos : 0 < 1 - 2 / 3 * η * x₂ := by linarith
  have hlog₂_ne : Real.log (1 - 2 / 3 * η * x₂) ≠ 0 :=
    (Real.log_neg h1u₂_pos (by linarith)).ne
  rw [kappaBound_eq]
  positivity

/-- Uniform derivative upper bound `A'(x) + C'(x) ≤ -κ(x₁, x₂)` for `x ∈ [x₁, x₂] ⊆ D` when
`x₁ ≥ 2 (e + 1) α^2` (`main.tex` Lemma 3.4). -/
theorem lemma_A_add_C_bound {ε ε' α η x₁ x₂ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 3))
    (hα : 0 < α) (hη : 0 < η) (hx₁₂ : x₁ ≤ x₂)
    (hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo (α ^ 2 / ε') (1 / (4 * η)))
    (hx₁_large : 2 * (Real.exp 1 + 1) * α ^ 2 ≤ x₁) :
    ∀ x ∈ Set.Icc x₁ x₂,
      HasDerivAt (fun y ↦ aFun α η y + cFun ε η y)
        (-phiFun (x / α ^ 2 - 1) / (2 * η * x ^ 2) - kappaBound ε η x x) x ∧
      deriv (fun y ↦ aFun α η y + cFun ε η y) x ≤ -kappaBound ε η x₁ x₂ := by
  obtain ⟨⟨t_star, ⟨ht_star_pos, ht_star_zero⟩, _⟩, ht_star_props⟩ := lemma_t_root
  obtain ⟨ht_star_gt, ht_star_lt⟩ := ht_star_props t_star ht_star_pos ht_star_zero
  have hx₁_pos : 0 < x₁ := by
    have : 0 < α ^ 2 / ε' := div_pos (sq_pos_of_pos hα) hε'.1
    linarith [(hsub (Set.left_mem_Icc.mpr hx₁₂)).1]
  have hηx₂ : 2 / 3 * η * x₂ < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * η)).mp
      (hsub (Set.right_mem_Icc.mpr hx₁₂)).2
    have h2 : 0 < η * x₂ := mul_pos hη (lt_of_lt_of_le hx₁_pos hx₁₂)
    linarith
  intro x hx
  have hxD := hsub hx
  have hx_low : α ^ 2 < x := by
    have h1 : α ^ 2 < α ^ 2 / ε' := (lt_div_iff₀ hε'.1).mpr (by nlinarith [sq_pos_of_pos hα, hε'.2])
    exact lt_trans h1 hxD.1
  have hx_pos : 0 < x := lt_of_lt_of_le hx₁_pos hx.1
  have hηx : 2 / 3 * η * x < 1 := by nlinarith [hx.2]
  have hderiv := hasDerivAt_aFun_add_cFun ε hα hη hx_low hηx
  refine ⟨hderiv, ?_⟩
  rw [hderiv.deriv]
  have ht_ge : 2 * Real.exp 1 + 1 ≤ x / α ^ 2 - 1 := by
    have hdiv : 2 * (Real.exp 1 + 1) ≤ x / α ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hα)).mpr (by linarith [hx.1])
    linarith
  have hphi_pos : 0 < phiFun (x / α ^ 2 - 1) := ht_star_gt _ (lt_of_lt_of_le ht_star_lt ht_ge)
  have ha_nonpos : -phiFun (x / α ^ 2 - 1) / (2 * η * x ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h1u_le : 1 - 2 / 3 * η * x ≤ 1 - 2 / 3 * η * x₁ := by nlinarith [hx.1]
  have h1u₂_pos : 0 < 1 - 2 / 3 * η * x₂ := by linarith
  have h1u_pos : 0 < 1 - 2 / 3 * η * x := by linarith
  have hlog_neg : Real.log (1 - 2 / 3 * η * x) < 0 := by
    have : 0 < 2 / 3 * η * x := by positivity
    exact Real.log_neg h1u_pos (by linarith)
  have hlog_le : Real.log (1 - 2 / 3 * η * x₂) ≤ Real.log (1 - 2 / 3 * η * x) :=
    Real.log_le_log h1u₂_pos (by nlinarith [hx.2])
  have hsq_le : (Real.log (1 - 2 / 3 * η * x)) ^ 2 ≤ (Real.log (1 - 2 / 3 * η * x₂)) ^ 2 := by
    nlinarith
  have hsq_pos : 0 < (Real.log (1 - 2 / 3 * η * x)) ^ 2 := sq_pos_of_ne_zero hlog_neg.ne
  have hden_pos :
      0 < 3 * (1 - 2 / 3 * η * x) * (Real.log (1 - 2 / 3 * η * x)) ^ 2 := by positivity
  have hden_le :
      3 * (1 - 2 / 3 * η * x) * (Real.log (1 - 2 / 3 * η * x)) ^ 2 ≤
        3 * (1 - 2 / 3 * η * x₁) * (Real.log (1 - 2 / 3 * η * x₂)) ^ 2 := by nlinarith
  have hkappa_le : kappaBound ε η x₁ x₂ ≤ kappaBound ε η x x := by
    rw [kappaBound_eq, kappaBound_eq]
    exact div_le_div_of_nonneg_left (by have := kEps_pos hε; positivity) hden_pos hden_le
  linarith

/-! ### 3. Spectral Gap Condition and Existence of Low-Rank Intervals -/

/-- Under `λ_1 ≥ 1`, `λ_L ≥ 2 (e + 1) α^2`, `α^2 < ε' λ_{L+1}`, `η < (4 max{1, λ_1})^{-1}`, and the
consecutive spectral-gap bound (`main.tex` eq. (18)), `T_0` reduces to `T(λ_L)`
(`main.tex` Lemma 3.5). -/
theorem lemma_suff_decay_gap {L : ℕ} (hL : 0 < L) (lams : Fin (L + 1) → ℝ)
    {ε ε' α η : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 3))
    (hα : 0 < α) (hη : 0 < η)
    (hlams_anti : Antitone lams)
    (hlam0 : 1 ≤ lams ⟨0, Nat.succ_pos L⟩)
    (hlamL : 2 * (Real.exp 1 + 1) * α ^ 2 ≤
      lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩)
    (hα_upper : α ^ 2 < ε' * lams ⟨L, Nat.lt_succ_self L⟩)
    (hη_upper : η < 1 / (4 * max 1 (lams ⟨0, Nat.succ_pos L⟩)))
    (hgap : ∀ l : Fin (L - 1),
      (1 / kappaBound ε η (lams ⟨l.1 + 1, by omega⟩) (lams ⟨l.1, by omega⟩)) *
        (bFun α (lams ⟨l.1, by omega⟩) - bFun α (lams ⟨l.1 + 1, by omega⟩)) ≤
          lams ⟨l.1, by omega⟩ - lams ⟨l.1 + 1, by omega⟩) :
    t0Threshold hL (fun j : Fin L ↦ lams j.castSucc) ε α η =
      tFun ε α η (lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩) := by
  have hmax_pos : 0 < max 1 (lams ⟨0, Nat.succ_pos L⟩) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hη_max : 4 * η * max 1 (lams ⟨0, Nat.succ_pos L⟩) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * max 1 (lams ⟨0, Nat.succ_pos L⟩))).mp hη_upper
    linarith
  have hstep : ∀ l : Fin (L - 1),
      tFun ε α η (lams ⟨l.1, by omega⟩) ≤ tFun ε α η (lams ⟨l.1 + 1, by omega⟩) := by
    intro l
    let x₂ : ℝ := lams ⟨l.1, by omega⟩
    let x₁ : ℝ := lams ⟨l.1 + 1, by omega⟩
    change tFun ε α η x₂ ≤ tFun ε α η x₁
    have hx₁₂_le : x₁ ≤ x₂ := hlams_anti (Fin.le_def.mpr (Nat.le_succ _))
    rcases eq_or_lt_of_le hx₁₂_le with h_eq | hx₁₂
    · rw [h_eq]
    · have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo (α ^ 2 / ε') (1 / (4 * η)) := by
        intro x hx
        refine ⟨?_, ?_⟩
        · have hle_L : lams ⟨L, Nat.lt_succ_self L⟩ ≤ x₁ :=
            hlams_anti (Fin.le_def.mpr (by dsimp; omega))
          have hlow : α ^ 2 / ε' < lams ⟨L, Nat.lt_succ_self L⟩ :=
            (div_lt_iff₀ hε'.1).mpr (by linarith)
          linarith [hx.1]
        · have hle_0 : x₂ ≤ lams ⟨0, Nat.succ_pos L⟩ :=
            hlams_anti (Fin.le_def.mpr (Nat.zero_le _))
          have hle_max : x₂ ≤ max 1 (lams ⟨0, Nat.succ_pos L⟩) := le_trans hle_0 (le_max_right _ _)
          exact (lt_div_iff₀ (by positivity : 0 < 4 * η)).mpr (by nlinarith [hx.2])
      have hx₁_large : 2 * (Real.exp 1 + 1) * α ^ 2 ≤ x₁ :=
        le_trans hlamL (hlams_anti (Fin.le_def.mpr (by dsimp; omega)))
      have hx₁_pos : 0 < x₁ := by
        have : 0 < α ^ 2 / ε' := div_pos (sq_pos_of_pos hα) hε'.1
        linarith [(hsub (Set.left_mem_Icc.mpr hx₁₂.le)).1]
      have hηx₂ : 2 / 3 * η * x₂ < 1 := by
        have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * η)).mp
          (hsub (Set.right_mem_Icc.mpr hx₁₂.le)).2
        have h2 : 0 < η * x₂ := mul_pos hη (lt_trans hx₁_pos hx₁₂)
        linarith
      have hκ_pos : 0 < kappaBound ε η x₁ x₂ := kappaBound_pos hε hη hx₁_pos hx₁₂.le hηx₂
      have hceil_le : ⌈Real.sqrt (x₁ / 3) * (1 / α)⌉ ≤ ⌈Real.sqrt (x₂ / 3) * (1 / α)⌉ :=
        Int.ceil_mono (by gcongr)
      let m : ℕ := (⌈Real.sqrt (x₂ / 3) * (1 / α)⌉ - ⌈Real.sqrt (x₁ / 3) * (1 / α)⌉).toNat
      have hm_eq : (m : ℝ) = bFun α x₂ - bFun α x₁ := by
        rw [bFun_eq, bFun_eq]
        have htonat :
            ((⌈Real.sqrt (x₂ / 3) * (1 / α)⌉ - ⌈Real.sqrt (x₁ / 3) * (1 / α)⌉).toNat : ℤ) =
              ⌈Real.sqrt (x₂ / 3) * (1 / α)⌉ - ⌈Real.sqrt (x₁ / 3) * (1 / α)⌉ :=
          Int.toNat_of_nonneg (sub_nonneg.mpr hceil_le)
        exact_mod_cast htonat
      have hgap_m : (m : ℝ) / kappaBound ε η x₁ x₂ ≤ x₂ - x₁ := by
        have hdiv : (m : ℝ) / kappaBound ε η x₁ x₂ =
            (1 / kappaBound ε η x₁ x₂) * (bFun α x₂ - bFun α x₁) := by rw [hm_eq]; ring
        rw [hdiv]; exact hgap l
      exact lemma_suff_decay hε hε' hα hη hx₁₂ hsub hm_eq.ge hκ_pos
        (fun x hx ↦ (lemma_A_add_C_bound hε hε' hα hη hx₁₂.le hsub hx₁_large x hx).2) hgap_m
  have hmono : Monotone (fun j : Fin L ↦ tFun ε α η (lams j.castSucc)) := by
    intro i j hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
    induction k generalizing j hij with
    | zero =>
      have hij_eq : i = j := Fin.ext (by omega)
      rw [hij_eq]
    | succ k ih =>
      let j1 : Fin L := ⟨i.1 + k, by omega⟩
      have hle1 := @ih j1 (Fin.le_def.mpr (Nat.le_add_right i.1 k)) rfl
      have hstep1 := hstep ⟨i.1 + k, by omega⟩
      have hj_eq : (⟨i.1 + k + 1, by omega⟩ : Fin (L + 1)) = j.castSucc :=
        Fin.ext (by simp; omega)
      rw [hj_eq] at hstep1
      exact hle1.trans hstep1
  have hηlam0 : 2 * η * lams ⟨0, Nat.succ_pos L⟩ / 3 < 1 := by
    have hle_max : lams ⟨0, Nat.succ_pos L⟩ ≤ max 1 (lams ⟨0, Nat.succ_pos L⟩) := le_max_right _ _
    have hpos0 : 0 < lams ⟨0, Nat.succ_pos L⟩ := lt_of_lt_of_le zero_lt_one hlam0
    nlinarith
  exact lemma_T0 hL (fun j : Fin L ↦ lams j.castSucc) ε α η hε.1 hε.2
    (by linarith : (1 : ℝ) / 16 < lams ⟨0, Nat.succ_pos L⟩) hη hηlam0 hmono

/-- Explicit expressions for `T_0` and `T_1` under the spectral-gap hypothesis
(`main.tex` Theorem 3.6, part 1). -/
theorem thm_spectral_time_explicit {L : ℕ} (hL : 0 < L) (lams : Fin (L + 1) → ℝ)
    {ε ε' α η : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 3))
    (hα : 0 < α) (hη : 0 < η)
    (hlams_anti : Antitone lams)
    (hlam0 : 1 ≤ lams ⟨0, Nat.succ_pos L⟩)
    (hlamL : 2 * (Real.exp 1 + 1) * α ^ 2 ≤
      lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩)
    (hα_upper : α ^ 2 < ε' * lams ⟨L, Nat.lt_succ_self L⟩)
    (hη_upper : η < 1 / (4 * max 1 (lams ⟨0, Nat.succ_pos L⟩)))
    (hgap : ∀ l : Fin (L - 1),
      (1 / kappaBound ε η (lams ⟨l.1 + 1, by omega⟩) (lams ⟨l.1, by omega⟩)) *
        (bFun α (lams ⟨l.1, by omega⟩) - bFun α (lams ⟨l.1 + 1, by omega⟩)) ≤
          lams ⟨l.1, by omega⟩ - lams ⟨l.1 + 1, by omega⟩) :
    let lamL := lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩
    let lamNext := lams ⟨L, Nat.lt_succ_self L⟩
    t0Threshold hL (fun j : Fin L ↦ lams j.castSucc) ε α η =
      1 / (2 * η * lamL) * (Real.log (lamL / α ^ 2 - 1) - Real.log 2) +
        (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ) +
        kEps ε / |Real.log (1 - 2 * η * lamL / 3)| ∧
    t1Threshold lamNext ε' α η =
      1 / (2 * η * lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / ε' - 1)) := by
  dsimp only
  have hT0 := lemma_suff_decay_gap hL lams hε hε' hα hη hlams_anti hlam0 hlamL hα_upper
    hη_upper hgap
  have hlamL_pos : 0 < lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩ := by
    have : 0 < 2 * (Real.exp 1 + 1) * α ^ 2 := by positivity
    linarith
  have hlamL_le : lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩ ≤
      max 1 (lams ⟨0, Nat.succ_pos L⟩) :=
    le_trans (hlams_anti (Fin.le_def.mpr (Nat.zero_le _))) (le_max_right _ _)
  have hmax_pos : 0 < max 1 (lams ⟨0, Nat.succ_pos L⟩) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hη_max : 4 * η * max 1 (lams ⟨0, Nat.succ_pos L⟩) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * max 1 (lams ⟨0, Nat.succ_pos L⟩))).mp hη_upper
    linarith
  have hηlamL : 2 * η * lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩ / 3 < 1 := by
    nlinarith
  have hadd := tFun_eq_add (α := α) (η := η) hε.1 hlamL_pos
  have harg : 1 - 2 / 3 * η * lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩ =
      1 - 2 * η * lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩ / 3 := by ring
  refine ⟨?_, rfl⟩
  rw [hT0, hadd, aFun_eq, bFun_eq, cFun_eq, harg]

/-- Repaired initialization threshold `α*` with `+ 3 K_ε` (`main.tex` eq. (21), correcting the
`- 3 K_ε` sign in `main.tex` line 432). -/
def alphaStarRepaired (lamL lamNext ε ε' : ℝ) : ℝ :=
  Real.exp (1 / (2 * (lamL - lamNext)) *
    (lamL * Real.log (ε' * lamNext) - lamNext * (Real.log lamL - Real.log 2 + 3 * kEps ε)))

/-- Equation lemma for `alphaStarRepaired`. -/
theorem alphaStarRepaired_def (lamL lamNext ε ε' : ℝ) :
    alphaStarRepaired lamL lamNext ε ε' =
      Real.exp (1 / (2 * (lamL - lamNext)) *
        (lamL * Real.log (ε' * lamNext) - lamNext * (Real.log lamL - Real.log 2 + 3 * kEps ε))) :=
  rfl

/-- Repaired step-size threshold `η*` with `+ 3 K_ε` (`main.tex` eq. (22), correcting the
`- 3 K_ε` sign in `main.tex` line 432). -/
def etaStarRepaired (lamL lamNext ε ε' α : ℝ) : ℝ :=
  ((1 / lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / ε' - 1)) -
    (1 / lamL) * (Real.log (lamL / α ^ 2 - 1) - Real.log 2 + 3 * kEps ε)) /
    (2 * (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ))

/-- Equation lemma for `etaStarRepaired`. -/
theorem etaStarRepaired_def (lamL lamNext ε ε' α : ℝ) :
    etaStarRepaired lamL lamNext ε ε' α =
      ((1 / lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / ε' - 1)) -
        (1 / lamL) * (Real.log (lamL / α ^ 2 - 1) - Real.log 2 + 3 * kEps ε)) /
        (2 * (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ)) :=
  rfl

/-- `alphaStarRepaired` is strictly smaller than `alphaStar` when `0 < lamNext < lamL` and
`ε ∈ (0, 1)`. -/
theorem alphaStarRepaired_lt_alphaStar {lamL lamNext ε ε' : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hlamNext : 0 < lamNext) (hgap : lamNext < lamL) :
    alphaStarRepaired lamL lamNext ε ε' < alphaStar lamL lamNext ε ε' := by
  rw [alphaStarRepaired_def, alphaStar_eq, Real.exp_lt_exp]
  have hk_pos : 0 < kEps ε := kEps_pos hε
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr (by linarith))
  nlinarith

/-- `etaStarRepaired` is strictly smaller than `etaStar` when `0 < lamL`, `0 < α`, and
`ε ∈ (0, 1)`. -/
theorem etaStarRepaired_lt_etaStar {lamL lamNext ε ε' α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hlamL : 0 < lamL) (hα : 0 < α) :
    etaStarRepaired lamL lamNext ε ε' α < etaStar lamL lamNext ε ε' α := by
  rw [etaStarRepaired_def, etaStar_eq]
  have hk_pos : 0 < kEps ε := kEps_pos hε
  have hceil_pos : (1 : ℤ) ≤ ⌈Real.sqrt (lamL / 3) * (1 / α)⌉ :=
    Int.one_le_ceil_iff.mpr (by positivity)
  have hceil_real : (1 : ℝ) ≤ (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ) := by exact_mod_cast hceil_pos
  refine div_lt_div_of_pos_right ?_ (by linarith : 0 < 2 * (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ))
  have hinv_pos : 0 < 1 / lamL := one_div_pos.mpr hlamL
  nlinarith

/-- If `λ_{L+1} < λ_L`, `α < alphaStarRepaired`, and `0 < η < etaStarRepaired` in addition to the
hypotheses of part 1, then the low-rank interval is strictly nonempty: `T_0 < T_1`
(`main.tex` Theorem 3.6, part 2, repaired threshold). -/
theorem thm_spectral_time_gap_pos {L : ℕ} (hL : 0 < L) (lams : Fin (L + 1) → ℝ)
    {ε ε' α η : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 3))
    (hα : 0 < α) (hη : 0 < η)
    (hlams_anti : Antitone lams)
    (hlam0 : 1 ≤ lams ⟨0, Nat.succ_pos L⟩)
    (hlamL : 2 * (Real.exp 1 + 1) * α ^ 2 ≤
      lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩)
    (hα_upper : α ^ 2 < ε' * lams ⟨L, Nat.lt_succ_self L⟩)
    (hη_upper : η < 1 / (4 * max 1 (lams ⟨0, Nat.succ_pos L⟩)))
    (hgap : ∀ l : Fin (L - 1),
      (1 / kappaBound ε η (lams ⟨l.1 + 1, by omega⟩) (lams ⟨l.1, by omega⟩)) *
        (bFun α (lams ⟨l.1, by omega⟩) - bFun α (lams ⟨l.1 + 1, by omega⟩)) ≤
          lams ⟨l.1, by omega⟩ - lams ⟨l.1 + 1, by omega⟩)
    (hgapL : lams ⟨L, Nat.lt_succ_self L⟩ <
      lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩)
    (hα_star : α < alphaStarRepaired (lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩)
      (lams ⟨L, Nat.lt_succ_self L⟩) ε ε')
    (hη_star : η < etaStarRepaired (lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩)
      (lams ⟨L, Nat.lt_succ_self L⟩) ε ε' α) :
    t0Threshold hL (fun j : Fin L ↦ lams j.castSucc) ε α η <
      t1Threshold (lams ⟨L, Nat.lt_succ_self L⟩) ε' α η := by
  let lamL : ℝ := lams ⟨L - 1, Nat.lt_succ_of_lt (Nat.sub_lt hL Nat.one_pos)⟩
  let lamNext : ℝ := lams ⟨L, Nat.lt_succ_self L⟩
  have hlamNext_pos : 0 < lamNext :=
    pos_of_mul_pos_right (lt_trans (sq_pos_of_pos hα) hα_upper) hε'.1.le
  have hlamL_pos : 0 < lamL := lt_trans hlamNext_pos hgapL
  have hdiff_lam_pos : 0 < lamL - lamNext := sub_pos.mpr hgapL
  let g₀ : ℝ := (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ)
  let g₁ : ℝ :=
    (1 / lamNext) * (Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / ε' - 1)) -
      (1 / lamL) * (Real.log (lamL / α ^ 2 - 1) - Real.log 2 + 3 * kEps ε)
  have hg₀_pos : 0 < g₀ := by
    have hceil_pos : (1 : ℤ) ≤ ⌈Real.sqrt (lamL / 3) * (1 / α)⌉ :=
      Int.one_le_ceil_iff.mpr (by positivity)
    have h1 : (1 : ℝ) ≤ (⌈Real.sqrt (lamL / 3) * (1 / α)⌉ : ℝ) := by exact_mod_cast hceil_pos
    change (1 : ℝ) ≤ g₀ at h1; linarith
  have hg₁_pos : 0 < g₁ := by
    have hlogα : Real.log α <
        1 / (2 * (lamL - lamNext)) *
          (lamL * Real.log (ε' * lamNext) -
            lamNext * (Real.log lamL - Real.log 2 + 3 * kEps ε)) := by
      have h1 := Real.log_lt_log hα hα_star; rwa [alphaStarRepaired, Real.log_exp] at h1
    have hmul_log : 2 * (lamL - lamNext) * Real.log α <
        lamL * Real.log (ε' * lamNext) -
          lamNext * (Real.log lamL - Real.log 2 + 3 * kEps ε) := by
      rw [one_div_mul_eq_div, lt_div_iff₀' (by positivity : 0 < 2 * (lamL - lamNext))] at hlogα
      exact hlogα
    have hsub_next_pos : 0 < lamNext - α ^ 2 := by nlinarith [hε'.2]
    have h1ε'_pos : 0 < 1 - ε' := by linarith [hε'.2]
    have hlog_next_ge : Real.log ((1 - ε') * lamNext) - 2 * Real.log α ≤
        Real.log (lamNext / α ^ 2 - 1) := by
      have heq : lamNext / α ^ 2 - 1 = (lamNext - α ^ 2) / α ^ 2 := by field_simp [hα.ne']
      rw [heq, Real.log_div hsub_next_pos.ne' (sq_pos_of_pos hα).ne', Real.log_pow]
      have hlog_le := Real.log_le_log (mul_pos h1ε'_pos hlamNext_pos)
        (by linarith : (1 - ε') * lamNext ≤ lamNext - α ^ 2)
      push_cast; linarith
    have hlog_cε' : Real.log (1 / ε' - 1) = Real.log (1 - ε') - Real.log ε' := by
      have heq : 1 / ε' - 1 = (1 - ε') / ε' := by field_simp [hε'.1.ne']
      rw [heq, Real.log_div h1ε'_pos.ne' hε'.1.ne']
    have hterm_next : Real.log (ε' * lamNext) - 2 * Real.log α ≤
        Real.log (lamNext / α ^ 2 - 1) - Real.log (1 / ε' - 1) := by
      rw [Real.log_mul hε'.1.ne' hlamNext_pos.ne',
        Real.log_mul h1ε'_pos.ne' hlamNext_pos.ne'] at *
      linarith
    have hdiv_L_pos : 0 < lamL / α ^ 2 - 1 := by
      rw [sub_pos, one_lt_div (sq_pos_of_pos hα)]; nlinarith [hε'.2]
    have hlog_L_le : Real.log (lamL / α ^ 2 - 1) ≤ Real.log lamL - 2 * Real.log α := by
      have h1 := Real.log_le_log hdiv_L_pos (by linarith : lamL / α ^ 2 - 1 ≤ lamL / α ^ 2)
      rw [Real.log_div hlamL_pos.ne' (sq_pos_of_pos hα).ne', Real.log_pow] at h1
      push_cast at h1; linarith
    have hbound1 :
        (1 / lamNext) * (Real.log (ε' * lamNext) - 2 * Real.log α) -
          (1 / lamL) * (Real.log lamL - 2 * Real.log α - Real.log 2 + 3 * kEps ε) ≤ g₁ := by
      dsimp only [g₁]; gcongr
    have hbound2 :
        0 < (1 / lamNext) * (Real.log (ε' * lamNext) - 2 * Real.log α) -
          (1 / lamL) * (Real.log lamL - 2 * Real.log α - Real.log 2 + 3 * kEps ε) := by
      have hprod_pos : 0 < lamL * lamNext := mul_pos hlamL_pos hlamNext_pos
      rw [← div_pos_iff_of_pos_right hprod_pos]
      have hid :
          ((1 / lamNext) * (Real.log (ε' * lamNext) - 2 * Real.log α) -
            (1 / lamL) * (Real.log lamL - 2 * Real.log α - Real.log 2 + 3 * kEps ε)) /
              (lamL * lamNext) =
            (lamL * Real.log (ε' * lamNext) -
              lamNext * (Real.log lamL - Real.log 2 + 3 * kEps ε) -
              2 * (lamL - lamNext) * Real.log α) / (lamL * lamNext) ^ 2 := by
        field_simp [hlamL_pos.ne', hlamNext_pos.ne']; ring
      rw [hid]; exact div_pos (sub_pos.mpr hmul_log) (sq_pos_of_pos hprod_pos)
    linarith
  have hexpl := thm_spectral_time_explicit hL lams hε hε' hα hη hlams_anti hlam0 hlamL hα_upper
    hη_upper hgap
  dsimp only at hexpl
  have hlamL_le : lamL ≤ max 1 (lams ⟨0, Nat.succ_pos L⟩) :=
    le_trans (hlams_anti (Fin.le_def.mpr (Nat.zero_le _))) (le_max_right _ _)
  have hmax_pos : 0 < max 1 (lams ⟨0, Nat.succ_pos L⟩) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hη_max : 4 * η * max 1 (lams ⟨0, Nat.succ_pos L⟩) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * max 1 (lams ⟨0, Nat.succ_pos L⟩))).mp hη_upper
    linarith
  let u : ℝ := 2 * η * lamL / 3
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_lt : u < 1 := by dsimp [u]; nlinarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hlog_u_le : Real.log (1 - u) ≤ -u := by
    have := Real.log_le_sub_one_of_pos h1u_pos; linarith
  have habs_ge : u ≤ |Real.log (1 - u)| := by
    rw [abs_of_neg (Real.log_neg h1u_pos (by linarith))]; linarith
  have hc_le : kEps ε / |Real.log (1 - u)| ≤ 3 * kEps ε / (2 * η * lamL) := by
    have h1 : kEps ε / |Real.log (1 - u)| ≤ kEps ε / u :=
      div_le_div_of_nonneg_left (kEps_pos hε).le hu_pos habs_ge
    have h2 : kEps ε / u = 3 * kEps ε / (2 * η * lamL) := by
      dsimp [u]; field_simp [hη.ne', hlamL_pos.ne']
    linarith
  have hη_star' : η < g₁ / (2 * g₀) := hη_star
  have hη_bound : 2 * η * g₀ < g₁ := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * g₀)).mp hη_star'; linarith
  have hgap_pos : 0 < g₁ / (2 * η) - g₀ := by
    rw [sub_pos, lt_div_iff₀ (by positivity : 0 < 2 * η)]; linarith
  have hdiff_eq :
      t1Threshold lamNext ε' α η - t0Threshold hL (fun j : Fin L ↦ lams j.castSucc) ε α η =
        g₁ / (2 * η) - g₀ + (3 * kEps ε / (2 * η * lamL) - kEps ε / |Real.log (1 - u)|) := by
    rw [hexpl.1, hexpl.2]
    dsimp only [g₁, g₀, u, lamL, lamNext]
    field_simp [hη.ne', hlamL_pos.ne', hlamNext_pos.ne']
    ring
  linarith

end Papers.arxiv_2605_28613
