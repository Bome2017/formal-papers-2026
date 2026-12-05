module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25145.RidgeWOT

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Ridge Weak OT Envelope and Spectral Outer Minimax Swap

This module formalizes Subsection 8.3 of `arXiv:2608.25145` (*Barycentric Weak Inner-Product
Gromov–Wasserstein* by Youssef Mroueh), establishing the moment-matrix expansion of
`ridgeMapMatrixFunc`, the four-way ridge weak OT envelope and quadratic convex-potential dual
(Theorem 8.3), the strongly concave $B$-subproblem `ridgeOuterOptB` and nested outer minimizer
existence, the spectral cross-moment norm bound $\lVert M_u \rVert_F^2 \le
\lambda_{\max}(S_\mu) \lVert u \rVert_{L^2(\mu)}^2$, and the outer $A$–$B$ minimax equality under
$\varepsilon \ge 2 \lambda_{\max}(S_\mu)$ (Theorem 8.4), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».ridgeMapMatrixFunc_eq_moment_inner`,
  `Papers.«arxiv-2608.25145».ridge_wigw_envelope`: Theorem 8.3 (`\label{thm:ridge-dual}`,
  `\label{eq:ridge-map-matrix-functional}`, `\label{eq:ridge-map-matrix-form}`).
- `Papers.«arxiv-2608.25145».ridgeOuterMax`,
  `Papers.«arxiv-2608.25145».strongConcaveOn_ridgeEnvelope_snd`,
  `Papers.«arxiv-2608.25145».ridgeOuterOptB`,
  `Papers.«arxiv-2608.25145».ridgeOuterOptB_spec`,
  `Papers.«arxiv-2608.25145».exists_ridgeOuterMax_minimizer`: outer envelope maximizer on
  $\mathcal{B}_2(\nu)$ and nested outer minimizer on $\mathcal{A}_2(\mu, \nu)$.
- `Papers.«arxiv-2608.25145».integral_norm_toEuclideanLin_sq_le_maxEigenvalue`,
  `Papers.«arxiv-2608.25145».norm_lpCrossMoment_sq_le_maxEigenvalue`,
  `Papers.«arxiv-2608.25145».ridge_outer_minimax_swap`: Theorem 8.4 (`\label{thm:swap}`).

## Source correspondence

- `main.tex`: Subsection 8.3 (lines 2104–2332).
- `proofs_appendix_v_4.tex`: Appendix C.1 (`\label{proof:8.3}`,
  lines 878–978; `\label{proof:8.4}`, lines 979–1037).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma lp_norm_sq_eq_integral_rd {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 μ) _ _ m, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (m x))

/-! ### Subsection 8.3: Ridge weak OT envelope (Theorem 8.3) and outer minimax swap (Theorem 8.4) -/

private lemma sSup_const_add_image {α : Type*} {s : Set α} (hs : s.Nonempty) (c : ℝ) {g : α → ℝ}
    (hbdd : BddAbove (g '' s)) :
    sSup ((fun x ↦ c + g x) '' s) = c + sSup (g '' s) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd' : BddAbove ((fun x ↦ c + g x) '' s) :=
    ⟨c + M, by rintro _ ⟨x, hx, rfl⟩; linarith [hM ⟨x, hx, rfl⟩]⟩
  refine le_antisymm (csSup_le (hs.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup ⟨M, hM⟩ ⟨x, hx, rfl⟩]
  · have hsub : sSup (g '' s) ≤ sSup ((fun x ↦ c + g x) '' s) - c :=
      csSup_le (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup hbdd' ⟨x, hx, rfl⟩])
    linarith

private lemma sInf_const_add_image {α : Type*} {s : Set α} (hs : s.Nonempty) (c : ℝ) {g : α → ℝ}
    (hbdd : BddBelow (g '' s)) :
    sInf ((fun x ↦ c + g x) '' s) = c + sInf (g '' s) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow ((fun x ↦ c + g x) '' s) :=
    ⟨c + m, by rintro _ ⟨x, hx, rfl⟩; linarith [hm ⟨x, hx, rfl⟩]⟩
  refine le_antisymm ?_ (le_csInf (hs.image _) ?_)
  · have hsub : sInf ((fun x ↦ c + g x) '' s) - c ≤ sInf (g '' s) :=
      le_csInf (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hbdd' ⟨x, hx, rfl⟩])
    linarith
  · rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le ⟨m, hm⟩ ⟨x, hx, rfl⟩]

private lemma sInf_comm_image {α β : Type*} {s : Set α} {t : Set β} (hs : s.Nonempty)
    (ht : t.Nonempty) {f : α → β → ℝ} {L : ℝ} (hL : ∀ x ∈ s, ∀ y ∈ t, L ≤ f x y) :
    sInf ((fun x ↦ sInf ((fun y ↦ f x y) '' t)) '' s) =
      sInf ((fun y ↦ sInf ((fun x ↦ f x y) '' s)) '' t) := by
  have hbt : ∀ x ∈ s, BddBelow ((fun y ↦ f x y) '' t) :=
    fun x hx ↦ ⟨L, by rintro _ ⟨y, hy, rfl⟩; exact hL x hx y hy⟩
  have hbs : ∀ y ∈ t, BddBelow ((fun x ↦ f x y) '' s) :=
    fun y hy ↦ ⟨L, by rintro _ ⟨x, hx, rfl⟩; exact hL x hx y hy⟩
  have hb_st : BddBelow ((fun x ↦ sInf ((fun y ↦ f x y) '' t)) '' s) :=
    ⟨L, by
      rintro _ ⟨x, hx, rfl⟩
      exact le_csInf (ht.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hL x hx y hy)⟩
  have hb_ts : BddBelow ((fun y ↦ sInf ((fun x ↦ f x y) '' s)) '' t) :=
    ⟨L, by
      rintro _ ⟨y, hy, rfl⟩
      exact le_csInf (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hL x hx y hy)⟩
  refine le_antisymm (le_csInf (ht.image _) ?_) (le_csInf (hs.image _) ?_)
  · rintro _ ⟨y, hy, rfl⟩
    refine le_csInf (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le hb_st ⟨x, hx, rfl⟩).trans (csInf_le (hbt x hx) ⟨y, hy, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    refine le_csInf (ht.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le hb_ts ⟨y, hy, rfl⟩).trans (csInf_le (hbs y hy) ⟨x, hx, rfl⟩)

private lemma sSup_prod_image {α β : Type*} {s : Set α} {t : Set β} (hs : s.Nonempty)
    (ht : t.Nonempty) {f : α → β → ℝ} {U : ℝ} (hU : ∀ x ∈ s, ∀ y ∈ t, f x y ≤ U) :
    sSup ((fun x ↦ sSup ((fun y ↦ f x y) '' t)) '' s) =
      sSup ((fun p : α × β ↦ f p.1 p.2) '' (s ×ˢ t)) := by
  have hbt : ∀ x ∈ s, BddAbove ((fun y ↦ f x y) '' t) :=
    fun x hx ↦ ⟨U, by rintro _ ⟨y, hy, rfl⟩; exact hU x hx y hy⟩
  have hb_prod : BddAbove ((fun p : α × β ↦ f p.1 p.2) '' (s ×ˢ t)) :=
    ⟨U, by rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact hU x hx y hy⟩
  have hb_iter : BddAbove ((fun x ↦ sSup ((fun y ↦ f x y) '' t)) '' s) :=
    ⟨U, by
      rintro _ ⟨x, hx, rfl⟩
      exact csSup_le (ht.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hU x hx y hy)⟩
  refine le_antisymm (csSup_le (hs.image _) ?_) (csSup_le ((hs.prod ht).image _) ?_)
  · rintro _ ⟨x, hx, rfl⟩
    refine csSup_le (ht.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact le_csSup hb_prod ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact (le_csSup (hbt x hx) ⟨y, hy, rfl⟩).trans (le_csSup hb_iter ⟨x, hx, rfl⟩)

private lemma lpCrossMoment_combo {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (a b : ℝ) (m₁ m₂ : Lp (Eucl dy) 2 μ) :
    lpCrossMoment (a • m₁ + b • m₂) = a • lpCrossMoment m₁ + b • lpCrossMoment m₂ := by
  ext i j
  simp only [lpCrossMoment_def, mapCrossMoment_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h1 : Integrable (fun x : Eucl dx ↦ x i * m₁ x j) μ :=
    integrable_coord_mul_of_memLp_two hμ (Lp.memLp m₁) i j
  have h2 : Integrable (fun x : Eucl dx ↦ x i * m₂ x j) μ :=
    integrable_coord_mul_of_memLp_two hμ (Lp.memLp m₂) i j
  have hae : (fun x ↦ x i * (a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x j) =ᵐ[μ]
      fun x ↦ a * (x i * m₁ x j) + b * (x i * m₂ x j) := by
    filter_upwards [Lp.coeFn_add (a • m₁) (b • m₂), Lp.coeFn_smul a m₁, Lp.coeFn_smul b m₂]
      with x hadd hs1 hs2
    simp only [Pi.add_apply, Pi.smul_apply] at hadd hs1 hs2 ⊢
    rw [hadd]
    simp only [PiLp.add_apply]
    rw [hs1, hs2]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hae, integral_add (h1.const_mul a) (h2.const_mul b),
    integral_const_mul, integral_const_mul]

private lemma lpCrossMoment_sub {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (m₁ m₂ : Lp (Eucl dy) 2 μ) :
    lpCrossMoment (m₁ - m₂) = lpCrossMoment m₁ - lpCrossMoment m₂ := by
  have h := lpCrossMoment_combo hμ 1 (-1) m₁ m₂
  simpa [sub_eq_add_neg] using h

private lemma norm_lpCrossMoment_sub_le {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (m₁ m₂ : Lp (Eucl dy) 2 μ) :
    ‖lpCrossMoment m₁ - lpCrossMoment m₂‖ ≤ Real.sqrt (secondMoment μ) * ‖m₁ - m₂‖ := by
  rw [← lpCrossMoment_sub hμ]
  calc ‖lpCrossMoment (m₁ - m₂)‖
      ≤ Real.sqrt (secondMoment μ * ∫ x, ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ^ 2 ∂μ) := by
        rw [lpCrossMoment_def]; exact frobNorm_mapCrossMoment_le hμ (Lp.memLp _)
    _ = Real.sqrt (secondMoment μ) * ‖m₁ - m₂‖ := by
        rw [← lp_norm_sq_eq_integral_rd, Real.sqrt_mul (secondMoment_nonneg μ),
          Real.sqrt_sq (norm_nonneg _)]

private lemma integral_norm_mul_norm_le {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (u v : Lp (Eucl dy) 2 μ) :
    Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ ∧ (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  have hu : MemLp (fun x ↦ ‖u x‖) 2 μ := (Lp.memLp u).norm
  have hv : MemLp (fun x ↦ ‖v x‖) 2 μ := (Lp.memLp v).norm
  refine ⟨hu.integrable_mul hv, ?_⟩
  let fu : Lp ℝ 2 μ := hu.toLp (fun x ↦ ‖u x‖)
  let fv : Lp ℝ 2 μ := hv.toLp (fun x ↦ ‖v x‖)
  have hfu_sq : ‖fu‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq (Lp ℝ 2 μ) _ _ fu, L2.inner_def,
      lp_norm_sq_eq_integral_rd u]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp [sq])
  have hfv_sq : ‖fv‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq (Lp ℝ 2 μ) _ _ fv, L2.inner_def,
      lp_norm_sq_eq_integral_rd v]
    exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]; simp [sq])
  have hfu : ‖fu‖ = ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg fu), ← Real.sqrt_sq (norm_nonneg u), hfu_sq]
  have hfv : ‖fv‖ = ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg fv), ← Real.sqrt_sq (norm_nonneg v), hfv_sq]
  have hinner : ⟪fu, fv⟫ = ∫ x, ‖u x‖ * ‖v x‖ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hu.coeFn_toLp.mp (hv.coeFn_toLp.mono fun x hvx hux ↦ ?_))
    dsimp only; rw [hux, hvx]; simp [mul_comm]
  exact hinner ▸ (real_inner_le_norm fu fv).trans_eq (by rw [hfu, hfv])

private lemma norm_lpSecondMoment_sub_le {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (m₁ m₂ : Lp (Eucl dy) 2 μ) :
    ‖lpSecondMoment m₁ - lpSecondMoment m₂‖ ≤ (‖m₁‖ + ‖m₂‖) * ‖m₁ - m₂‖ := by
  let H : Matrix (Fin dy) (Fin dy) ℝ := lpSecondMoment m₁ - lpSecondMoment m₂
  have h_id : ∀ m : Lp (Eucl dy) 2 μ,
      Integrable (fun x ↦ 2 * ⟪m x, H.toEuclideanLin (m x)⟫) μ ∧
        (∫ x, 2 * ⟪m x, H.toEuclideanLin (m x)⟫ ∂μ) = 2 * ⟪H, lpSecondMoment m⟫ := fun m ↦ by
    have h1 := integral_unregCost_eq_inner_moments hμ (Lp.memLp m)
      (0 : Matrix (Fin dx) (Fin dy) ℝ) H
    have hpt : (fun x ↦ unregCost (0 : Matrix (Fin dx) (Fin dy) ℝ) H x (m x)) =
        fun x ↦ 2 * ⟪m x, H.toEuclideanLin (m x)⟫ := by ext x; simp [unregCost_def]
    rw [hpt, inner_zero_left, mul_zero, zero_add, ← lpSecondMoment_def] at h1
    refine ⟨?_, h1⟩
    have hpt2 : (fun x ↦ 2 * ⟪m x, H.toEuclideanLin (m x)⟫) = fun x ↦
        2 * ∑ j : Fin dy, ∑ k : Fin dy, H j k * (m x j * m x k) := by
      ext x; rw [eucl_inner_eq_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpt2]
    exact (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_coord_mul_of_memLp_two (Lp.memLp m) (Lp.memLp m) j k).const_mul
        (H j k)).const_mul 2
  obtain ⟨hi1, he1⟩ := h_id m₁
  obtain ⟨hi2, he2⟩ := h_id m₂
  have h2norm : 2 * ‖H‖ ^ 2 = ∫ x, (2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ -
      2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫) ∂μ := by
    rw [integral_sub hi1 hi2, he1, he2, ← mul_sub, ← inner_sub_right]
    change 2 * ‖H‖ ^ 2 = 2 * ⟪H, H⟫
    rw [real_inner_self_eq_norm_sq]
  obtain ⟨hprod1_int, hprod1_le⟩ := integral_norm_mul_norm_le (m₁ - m₂) m₁
  obtain ⟨hprod2_int, hprod2_le⟩ := integral_norm_mul_norm_le m₂ (m₁ - m₂)
  have hae_bd : ∀ᵐ x ∂μ, |2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ -
      2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫| ≤
      2 * ‖H‖ * (‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ * ‖m₁ x‖ +
        ‖m₂ x‖ * ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖) := by
    filter_upwards [Lp.coeFn_sub m₁ m₂] with x hx
    simp only [Pi.sub_apply] at hx
    have hsplit : 2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ - 2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫ =
        2 * (⟪m₁ x - m₂ x, H.toEuclideanLin (m₁ x)⟫ +
          ⟪m₂ x, H.toEuclideanLin (m₁ x - m₂ x)⟫) := by
      simp only [map_sub, inner_sub_left, inner_sub_right]; ring
    rw [hsplit, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hx]
    have hb1 := abs_inner_toEuclideanLin_le_frob H (m₁ x - m₂ x) (m₁ x)
    have hb2 := abs_inner_toEuclideanLin_le_frob H (m₂ x) (m₁ x - m₂ x)
    linarith [abs_add_le ⟪m₁ x - m₂ x, H.toEuclideanLin (m₁ x)⟫
      ⟪m₂ x, H.toEuclideanLin (m₁ x - m₂ x)⟫]
  have hle_int : 2 * ‖H‖ ^ 2 ≤ 2 * ‖H‖ * ((‖m₁‖ + ‖m₂‖) * ‖m₁ - m₂‖) := by
    have habs : 2 * ‖H‖ ^ 2 ≤ ∫ x, |2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ -
        2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫| ∂μ := by
      have h := abs_integral_le_integral_abs (f := fun x ↦
        2 * ⟪m₁ x, H.toEuclideanLin (m₁ x)⟫ - 2 * ⟪m₂ x, H.toEuclideanLin (m₂ x)⟫) (μ := μ)
      rw [← h2norm, abs_of_nonneg (by positivity)] at h
      exact h
    have hmono := integral_mono_ae (hi1.sub hi2).abs
      ((hprod1_int.fun_add hprod2_int).const_mul (2 * ‖H‖)) hae_bd
    rw [integral_const_mul, integral_add hprod1_int hprod2_int] at hmono
    have hsum : (∫ x, ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ * ‖m₁ x‖ ∂μ) +
        (∫ x, ‖m₂ x‖ * ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ∂μ) ≤
        (‖m₁‖ + ‖m₂‖) * ‖m₁ - m₂‖ := by linarith [hprod1_le, hprod2_le]
    exact habs.trans (hmono.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
  rcases eq_or_lt_of_le (norm_nonneg H) with hH0 | hH_pos
  · change ‖H‖ ≤ _; rw [← hH0]; positivity
  · exact le_of_mul_le_mul_left
      (by simpa only [sq, mul_assoc] using hle_int : 2 * ‖H‖ * ‖H‖ ≤ 2 * ‖H‖ * _)
      (by positivity : 0 < 2 * ‖H‖)

private lemma continuous_lpCrossMoment {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) :
    Continuous (lpCrossMoment : Lp (Eucl dy) 2 μ → Matrix (Fin dx) (Fin dy) ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.sqrt (secondMoment μ)))
    fun m₁ m₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact norm_lpCrossMoment_sub_le hμ m₁ m₂

private lemma matrix_norm_sq_combo_excess {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    a * ‖M₁‖ ^ 2 + b * ‖M₂‖ ^ 2 - ‖a • M₁ + b • M₂‖ ^ 2 = a * b * ‖M₁ - M₂‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (a + b) * (a * M₁ i j ^ 2 + b * M₂ i j ^ 2) -
      (a * M₁ i j + b * M₂ i j) ^ 2 = a * b * (M₁ i j - M₂ i j) ^ 2 := by ring
  rwa [hab, one_mul] at h

private lemma continuous_lpSecondMoment {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) :
    Continuous (lpSecondMoment : Lp (Eucl dy) 2 μ → Matrix (Fin dy) (Fin dy) ℝ) := by
  rw [continuous_iff_continuousAt]
  intro m₀
  have hlip : LipschitzOnWith (Real.toNNReal (2 * ‖m₀‖ + 2))
      (lpSecondMoment : Lp (Eucl dy) 2 μ → Matrix (Fin dy) (Fin dy) ℝ) (Metric.ball m₀ 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun m₁ hm₁ m₂ hm₂ ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hm₁ hm₂
    have hn₁ : ‖m₁‖ ≤ ‖m₀‖ + 1 := by linarith [norm_sub_norm_le m₁ m₀]
    have hn₂ : ‖m₂‖ ≤ ‖m₀‖ + 1 := by linarith [norm_sub_norm_le m₂ m₀]
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact (norm_lpSecondMoment_sub_le hμ m₁ m₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact hlip.continuousOn.continuousAt (Metric.ball_mem_nhds m₀ one_pos)

private lemma integral_ridgeCost_combo_le {dx dy : ℕ} {μ : Measure (Eucl dx)}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (ε μ_c : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (hcurv : ∀ z : Eucl dy, μ_c * ‖z‖ ^ 2 ≤ ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫)
    (m₁ m₂ : Lp (Eucl dy) 2 μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (∫ x, ridgeCost ε A B x ((a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x) ∂μ) ≤
      a * (∫ x, ridgeCost ε A B x (m₁ x) ∂μ) +
        b * (∫ x, ridgeCost ε A B x (m₂ x) ∂μ) -
        μ_c * a * b * ‖m₁ - m₂‖ ^ 2 := by
  have hint_c := integrable_ridgeCost_lp hμ ε A B (a • m₁ + b • m₂)
  have hint₁ := integrable_ridgeCost_lp hμ ε A B m₁
  have hint₂ := integrable_ridgeCost_lp hμ ε A B m₂
  have hint_diff : Integrable (fun x ↦ (μ_c * a * b) * ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ^ 2) μ :=
    ((Lp.memLp (m₁ - m₂)).integrable_norm_pow two_ne_zero).const_mul (μ_c * a * b)
  rw [lp_norm_sq_eq_integral_rd (m₁ - m₂)]
  have hrhs : a * (∫ x, ridgeCost ε A B x (m₁ x) ∂μ) +
        b * (∫ x, ridgeCost ε A B x (m₂ x) ∂μ) -
        μ_c * a * b * (∫ x, ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ^ 2 ∂μ) =
      ∫ x, ((a * ridgeCost ε A B x (m₁ x) + b * ridgeCost ε A B x (m₂ x)) -
        (μ_c * a * b) * ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ^ 2) ∂μ := by
    rw [integral_sub ((hint₁.const_mul a).fun_add (hint₂.const_mul b)) hint_diff,
      integral_add (hint₁.const_mul a) (hint₂.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrhs]
  refine integral_mono_ae hint_c
    (((hint₁.const_mul a).fun_add (hint₂.const_mul b)).sub hint_diff) ?_
  filter_upwards [Lp.coeFn_add (a • m₁) (b • m₂), Lp.coeFn_smul a m₁, Lp.coeFn_smul b m₂,
    Lp.coeFn_sub m₁ m₂] with x hadd hs1 hs2 hsub
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hadd hs1 hs2 hsub
  rw [hadd, hs1, hs2, hsub]
  simp only [ridgeCost_def]
  have hex := quad_bilinear_excess (ridgeMatrix B ε) (m₁ x) (m₂ x) hab
  have hlin : ⟪a • m₁ x + b • m₂ x, Aᵀ.toEuclideanLin x⟫ =
      a * ⟪m₁ x, Aᵀ.toEuclideanLin x⟫ + b * ⟪m₂ x, Aᵀ.toEuclideanLin x⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hcv := mul_le_mul_of_nonneg_left (hcurv (m₁ x - m₂ x)) (mul_nonneg ha hb)
  linarith

/-- Moment-matrix inner-product expansion of `ridgeMapMatrixFunc`:
$\mathcal{H}_\varepsilon(m, A, B) = 2 \lVert A \rVert_F^2 - \lVert B \rVert_F^2 -
4 \langle A, M_m \rangle_F + 2 \langle B, S_m \rangle_F +
\varepsilon \lVert m \rVert_{L^2(\mu)}^2$. -/
theorem ridgeMapMatrixFunc_eq_moment_inner {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (ε : ℝ) (m : Lp (Eucl dy) 2 μ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    ridgeMapMatrixFunc ε μ m A B =
      2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + 2 * ⟪B, lpSecondMoment m⟫ +
        ε * ‖m‖ ^ 2 := by
  rw [ridgeMapMatrixFunc_def, integral_ridgeCost_eq_inner_moments hμ ε m A B]
  ring

private lemma ridge_weak_duality_le {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    (0 : Eucl dy → ℝ) ∈ quadConvexPotentials dy ∧
      ∀ u ∈ quadConvexPotentials dy,
        (∫ x, ridgeQTransform ε A B u x ∂μ) - (∫ y, u y ∂ν) ≤ ridgeWOT ε A B μ ν := by
  refine ⟨by rw [mem_quadConvexPotentials_iff]; exact ⟨continuous_const,
    convexOn_const 0 convex_univ, 0, fun _ ↦ by simp⟩, fun u hu ↦ ?_⟩
  obtain ⟨hlb_raw, ⟨C₀, hC₀_nn, hub_raw⟩, hsc⟩ := ridgeCost_coercive_and_strongConvex hε A hB
  let C_tot : ℝ := max (8 * ‖A‖ ^ 2 / ε) C₀
  have hC_lb : ∀ x z, (ε / 2) * ‖z‖ ^ 2 - C_tot * (1 + ‖x‖ ^ 2) ≤ ridgeCost ε A B x z :=
    fun x z ↦ by
      have hle : 8 * ‖A‖ ^ 2 / ε ≤ C_tot := le_max_left _ _
      have hC_nn : 0 ≤ C_tot := hC₀_nn.trans (le_max_right _ _)
      nlinarith [hlb_raw x z, sq_nonneg ‖x‖]
  have hC_ub : ∀ x z, ridgeCost ε A B x z ≤ C_tot * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2) := fun x z ↦
    (le_abs_self _).trans ((hub_raw x z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hconv : ∀ x, ConvexOn ℝ Set.univ (ridgeCost ε A B x) := fun x ↦
    (hsc x).convexOn fun _ ↦ by dsimp only; positivity
  obtain ⟨hbdd_u, hQ_int, _⟩ := (barycentric_wot_blueprint hμ hν
    (continuous_uncurry_ridgeCost ε A B) hconv (by positivity : 0 < ε / 2) hC_lb hC_ub).1 u hu
  let m₀ := ridgeOptMap hμ hν hε A hB
  obtain ⟨hm₀_mem, _, hm₀_val, _⟩ := ridgeOptMap_spec hμ hν hε A hB
  obtain ⟨hu_cont, hu_conv, Cu, hCu⟩ := mem_quadConvexPotentials_iff.mp hu
  have hum_int : Integrable (fun x ↦ u (m₀ x)) μ :=
    (((integrable_const (1 : ℝ)).fun_add
      ((Lp.memLp m₀).integrable_norm_pow two_ne_zero)).const_mul (max Cu 0)).mono'
      (hu_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m₀))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hCu (m₀ x)).trans
          (mul_le_mul_of_nonneg_right (le_max_left Cu 0) (by positivity)))
  have hu_ν_int : Integrable u ν :=
    (((integrable_const (1 : ℝ)).fun_add (hν.integrable_norm_pow two_ne_zero)).const_mul
      (max Cu 0)).mono' hu_cont.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact (hCu y).trans
          (mul_le_mul_of_nonneg_right (le_max_left Cu 0) (by positivity)))
  have hcx_le : ∫ x, u (m₀ x) ∂μ ≤ ∫ y, u y ∂ν := by
    rw [← integral_map (Lp.aestronglyMeasurable m₀).aemeasurable hu_cont.aestronglyMeasurable]
    have hmap_int : Integrable u (μ.map m₀) :=
      (integrable_map_measure hu_cont.aestronglyMeasurable
        (Lp.aestronglyMeasurable m₀).aemeasurable).mpr hum_int
    have hlp := mem_admissibleMapSet_iff.mp hm₀_mem
    rw [lpPushforward_def] at hlp
    exact hlp.integral_le hu_conv hu_cont hmap_int hu_ν_int
  have hQ_eq : ridgeQTransform ε A B u = barycentricQTransform (ridgeCost ε A B) u :=
    funext (ridgeQTransform_eq_barycentricQTransform ε A B u)
  rw [hQ_eq, ← hm₀_val]
  have hcm_int := integrable_ridgeCost_lp hμ ε A B m₀
  have hle1 : ∫ x, barycentricQTransform (ridgeCost ε A B) u x ∂μ ≤
      ∫ x, (ridgeCost ε A B x (m₀ x) + u (m₀ x)) ∂μ :=
    integral_mono hQ_int (hcm_int.fun_add hum_int) fun x ↦ by
      rw [barycentricQTransform_def]; exact csInf_le (hbdd_u x) ⟨m₀ x, rfl⟩
  rw [integral_add hcm_int hum_int] at hle1
  linarith

/-- Weak optimal transport envelope and convex-potential dual for ridge wIGW: for
$\varepsilon > 0$,
$\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}^2(\mu, \nu) - \lVert S_\mu \rVert_F^2$ equals
(1) $\inf_{A \in \mathcal{A}_2} \inf_{m \in \mathcal{C}_\nu} \sup_{B \in \mathcal{B}_2}
\mathcal{H}_\varepsilon(m, A, B)$,
(2) $\inf_{A \in \mathcal{A}_2} \sup_{B \in \mathcal{B}_2} \inf_{m \in \mathcal{C}_\nu}
\mathcal{H}_\varepsilon(m, A, B)$,
(3) $\inf_{A \in \mathcal{A}_2} \sup_{B \in \mathcal{B}_2} F_\varepsilon(A, B)$, and
(4) $\inf_{A \in \mathcal{A}_2} \sup_{(B, u) \in \mathcal{B}_2 \times \mathcal{U}_2}
\mathcal{D}_\varepsilon(A, B, u)$. -/
theorem ridge_wigw_envelope {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    let val := wigwRidgeSq ε μ ν - ‖secondMomentMatrix μ‖ ^ 2
    val = sInf ((fun A ↦ sInf ((fun m : Lp (Eucl dy) 2 μ ↦
        sSup ((fun B ↦ ridgeMapMatrixFunc ε μ m A B) '' outerBallB ν)) ''
          admissibleMapSet μ ν)) '' outerBallA μ ν) ∧
    val = sInf ((fun A ↦ sSup ((fun B ↦
        sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ridgeMapMatrixFunc ε μ m A B) ''
          admissibleMapSet μ ν)) '' outerBallB ν)) '' outerBallA μ ν) ∧
    val = sInf ((fun A ↦ sSup ((fun B ↦ ridgeEnvelope ε μ ν A B) '' outerBallB ν)) ''
        outerBallA μ ν) ∧
    val = sInf ((fun A ↦ sSup ((fun p : Matrix (Fin dy) (Fin dy) ℝ × (Eucl dy → ℝ) ↦
        ridgeDualFunc ε μ ν A p.1 p.2) '' (outerBallB ν ×ˢ quadConvexPotentials dy))) ''
        outerBallA μ ν) := by
  intro val
  have hC_ne : (admissibleMapSet μ ν).Nonempty := admissibleMapSet_nonempty hν
  have hA_ne : (outerBallA μ ν).Nonempty := ⟨0, zero_mem_outerBallA μ ν⟩
  have hB_ne : (outerBallB ν).Nonempty := ⟨0, zero_mem_outerBallB ν⟩
  have hsup_B : ∀ m ∈ admissibleMapSet μ ν, ∀ A : Matrix (Fin dx) (Fin dy) ℝ,
      sSup ((fun B ↦ ridgeMapMatrixFunc ε μ m A B) '' outerBallB ν) =
        2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ε * ‖m‖ ^ 2 + ‖lpSecondMoment m‖ ^ 2 := by
    intro m hm A
    have hrew : ∀ B, ridgeMapMatrixFunc ε μ m A B =
        (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ε * ‖m‖ ^ 2) +
          (2 * ⟪B, lpSecondMoment m⟫ - ‖B‖ ^ 2) := fun B ↦ by
      rw [ridgeMapMatrixFunc_eq_moment_inner hμ ε m A B]; ring
    have hbdd_B : BddAbove ((fun B ↦ 2 * ⟪B, lpSecondMoment m⟫ - ‖B‖ ^ 2) '' outerBallB ν) :=
      ⟨‖lpSecondMoment m‖ ^ 2, by
        rintro _ ⟨B, _, rfl⟩
        dsimp only; rw [two_mul_inner_sub_norm_sq]; nlinarith [sq_nonneg ‖B - lpSecondMoment m‖]⟩
    rw [Set.image_congr (fun B _ ↦ hrew B), sSup_const_add_image hB_ne _ hbdd_B,
      (fenchel_outerBallB (lpSecondMoment_mem_outerBallB hν hm)).1]
  have hinf_A_sup_B : ∀ m ∈ admissibleMapSet μ ν,
      sInf ((fun A ↦ sSup ((fun B ↦ ridgeMapMatrixFunc ε μ m A B) '' outerBallB ν)) ''
        outerBallA μ ν) =
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 + ε * ‖m‖ ^ 2 := by
    intro m hm
    have hrew : ∀ A, (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ε * ‖m‖ ^ 2 +
          ‖lpSecondMoment m‖ ^ 2) =
        (‖lpSecondMoment m‖ ^ 2 + ε * ‖m‖ ^ 2) + (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) :=
      fun A ↦ by ring
    have hbdd_A : BddBelow ((fun A ↦ 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) ''
        outerBallA μ ν) :=
      ⟨-2 * ‖lpCrossMoment m‖ ^ 2, by
        rintro _ ⟨A, _, rfl⟩
        dsimp only; rw [two_mul_norm_sq_sub_four_inner]
        nlinarith [sq_nonneg ‖A - lpCrossMoment m‖]⟩
    rw [Set.image_congr (fun A _ ↦ (hsup_B m hm A).trans (hrew A)),
      sInf_const_add_image hA_ne _ hbdd_A,
      (fenchel_outerBallA (lpCrossMoment_mem_outerBallA hμ hν hm)).1]
    ring
  have heq1 : val = sInf ((fun A ↦ sInf ((fun m : Lp (Eucl dy) 2 μ ↦
        sSup ((fun B ↦ ridgeMapMatrixFunc ε μ m A B) '' outerBallB ν)) ''
          admissibleMapSet μ ν)) '' outerBallA μ ν) := by
    have hmom := wigwRidgeSq_eq_moment_inf hμ hν ε
    have hval_m : val = sInf ((fun m : Lp (Eucl dy) 2 μ ↦
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 + ε * ‖m‖ ^ 2) ''
          admissibleMapSet μ ν) := by dsimp only [val]; linarith
    rw [hval_m, Set.image_congr (fun m hm ↦ (hinf_A_sup_B m hm).symm)]
    refine sInf_comm_image hC_ne hA_ne (L := -2 * (secondMoment μ * secondMoment ν)) ?_
    intro m hm A _
    rw [hsup_B m hm A, two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)]
    have hM : ‖lpCrossMoment m‖ ^ 2 ≤ secondMoment μ * secondMoment ν := by
      have h1 := mem_outerBallA_iff.mp (lpCrossMoment_mem_outerBallA hμ hν hm)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [Real.sq_sqrt (mul_nonneg (secondMoment_nonneg μ) (secondMoment_nonneg ν))] at hsq
    nlinarith [sq_nonneg ‖A - lpCrossMoment m‖, sq_nonneg ‖m‖, sq_nonneg ‖lpSecondMoment m‖]
  have hsion_A : ∀ A : Matrix (Fin dx) (Fin dy) ℝ,
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦
        sSup ((fun B ↦ ridgeMapMatrixFunc ε μ m A B) '' outerBallB ν)) ''
          admissibleMapSet μ ν) =
      sSup ((fun B ↦ sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ridgeMapMatrixFunc ε μ m A B) ''
        admissibleMapSet μ ν)) '' outerBallB ν) := by
    intro A
    let e := toWeakSpace ℝ (Lp (Eucl dy) 2 μ)
    let X : Set (WeakSpace ℝ (Lp (Eucl dy) 2 μ)) := e '' admissibleMapSet μ ν
    let f : WeakSpace ℝ (Lp (Eucl dy) 2 μ) → Matrix (Fin dy) (Fin dy) ℝ → ℝ :=
      fun w B ↦ ridgeMapMatrixFunc ε μ (e.symm w) A B
    have hX_ne : X.Nonempty := hC_ne.image e
    have hX_conv : Convex ℝ X := convex_admissibleMapSet.linear_image e.toLinearMap
    have hX_comp : IsCompact X := by simpa only [isWeaklyCompact_def] using
      isWeaklyCompact_admissibleMapSet hν
    have hm_cont : ∀ B, Continuous (fun m : Lp (Eucl dy) 2 μ ↦ ridgeMapMatrixFunc ε μ m A B) :=
      fun B ↦ by
        have heq : (fun m : Lp (Eucl dy) 2 μ ↦ ridgeMapMatrixFunc ε μ m A B) = fun m ↦
            2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + 2 * ⟪B, lpSecondMoment m⟫ +
              ε * ‖m‖ ^ 2 := funext fun m ↦ ridgeMapMatrixFunc_eq_moment_inner hμ ε m A B
        rw [heq]
        have hc1 := continuous_lpCrossMoment (dy := dy) hμ
        have hc2 := continuous_lpSecondMoment (dy := dy) hμ
        fun_prop
    have hm_conv : ∀ B ∈ outerBallB ν,
        ConvexOn ℝ (admissibleMapSet μ ν) (fun m ↦ ridgeMapMatrixFunc ε μ m A B) := by
      intro B hB
      have hB_psd := (mem_outerBallB_iff.mp hB).1
      have hcurv : ∀ z : Eucl dy, 0 * ‖z‖ ^ 2 ≤ ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ :=
        fun z ↦ by
          have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
          simp only [ridgeMatrix_def, map_add, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, zero_mul]
          linarith [inner_toEuclideanLin_nonneg_of_posSemidef hB_psd z,
            mul_nonneg hε.le (sq_nonneg ‖z‖)]
      refine ⟨convex_admissibleMapSet, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
      simp only [ridgeMapMatrixFunc_def, smul_eq_mul]
      have hle := integral_ridgeCost_combo_le hμ ε 0 A B hcurv m₁ m₂ ha hb hab
      nlinarith
    have hlsc_x : ∀ B ∈ outerBallB ν, LowerSemicontinuousOn (fun w ↦ f w B) X := fun B hB ↦
      isWeaklyLSCOn_of_continuousOn_of_convexOn (isClosed_admissibleMapSet hν)
        convex_admissibleMapSet (hm_cont B).continuousOn (hm_conv B hB)
    have hqconv_x : ∀ B ∈ outerBallB ν, QuasiconvexOn ℝ X (fun w ↦ f w B) := by
      intro B hB
      refine ConvexOn.quasiconvexOn ⟨hX_conv, ?_⟩
      rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩ a b ha hb hab
      have hmap : a • e m₁ + b • e m₂ = e (a • m₁ + b • m₂) := by simp [map_add, map_smul]
      dsimp only [f]
      rw [hmap]
      simpa only [LinearEquiv.symm_apply_apply] using (hm_conv B hB).2 hm₁ hm₂ ha hb hab
    have hB_cont : ∀ m : Lp (Eucl dy) 2 μ,
        Continuous (fun B ↦ ridgeMapMatrixFunc ε μ m A B) := fun m ↦ by
      have heq : (fun B ↦ ridgeMapMatrixFunc ε μ m A B) = fun B ↦
          2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + 2 * ⟪B, lpSecondMoment m⟫ +
            ε * ‖m‖ ^ 2 := funext fun B ↦ ridgeMapMatrixFunc_eq_moment_inner hμ ε m A B
      rw [heq]; fun_prop
    have husc_y : ∀ w ∈ X, UpperSemicontinuousOn (fun B ↦ f w B) (outerBallB ν) :=
      fun w _ ↦ (hB_cont (e.symm w)).continuousOn.upperSemicontinuousOn
    have hqconc_y : ∀ w ∈ X, QuasiconcaveOn ℝ (outerBallB ν) (fun B ↦ f w B) := by
      intro w _
      refine ConcaveOn.quasiconcaveOn ⟨convex_outerBallB ν, fun B₁ _ B₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only [f]
      have hdiff : ridgeMapMatrixFunc ε μ (e.symm w) A (a • B₁ + b • B₂) -
          (a * ridgeMapMatrixFunc ε μ (e.symm w) A B₁ +
            b * ridgeMapMatrixFunc ε μ (e.symm w) A B₂) =
          a * b * ‖B₁ - B₂‖ ^ 2 := by
        rw [ridgeMapMatrixFunc_eq_moment_inner hμ ε (e.symm w) A (a • B₁ + b • B₂),
          ridgeMapMatrixFunc_eq_moment_inner hμ ε (e.symm w) A B₁,
          ridgeMapMatrixFunc_eq_moment_inner hμ ε (e.symm w) A B₂, inner_add_left,
          Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]
        have hex := matrix_norm_sq_combo_excess B₁ B₂ hab
        set C : ℝ := 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment (e.symm w)⟫ + ε * ‖e.symm w‖ ^ 2
        linear_combination -C * hab + hex
      simp only [smul_eq_mul]
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖B₁ - B₂‖)]
    have hbdd_y : ∀ w ∈ X, BddAbove ((fun B ↦ f w B) '' outerBallB ν) :=
      fun w _ ↦ (isCompact_outerBallB ν).bddAbove_image (hB_cont (e.symm w)).continuousOn
    have hsion := (sion_minimax hX_ne hX_conv hX_comp hB_ne (convex_outerBallB ν)
      hlsc_x hqconv_x husc_y hqconc_y hbdd_y).1
    have himg1 : ((fun w ↦ sSup ((fun B ↦ f w B) '' outerBallB ν)) '' X) =
        ((fun m : Lp (Eucl dy) 2 μ ↦
          sSup ((fun B ↦ ridgeMapMatrixFunc ε μ m A B) '' outerBallB ν)) ''
            admissibleMapSet μ ν) := by
      dsimp only [X, f]; rw [← Set.image_comp]; simp
    have himg2 : ∀ B, ((fun w ↦ f w B) '' X) =
        ((fun m : Lp (Eucl dy) 2 μ ↦ ridgeMapMatrixFunc ε μ m A B) ''
          admissibleMapSet μ ν) := fun B ↦ by
      dsimp only [X, f]; rw [← Set.image_comp]; simp
    simpa only [himg1, himg2] using hsion
  have heq2 : val = sInf ((fun A ↦ sSup ((fun B ↦
        sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ridgeMapMatrixFunc ε μ m A B) ''
          admissibleMapSet μ ν)) '' outerBallB ν)) '' outerBallA μ ν) := by
    rw [heq1]
    congr 1; ext r; constructor <;>
      (rintro ⟨A, hA, rfl⟩; exact ⟨A, hA, by dsimp only; rw [hsion_A A]⟩)
  have hinner_wot : ∀ A : Matrix (Fin dx) (Fin dy) ℝ, ∀ B ∈ outerBallB ν,
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ridgeMapMatrixFunc ε μ m A B) ''
        admissibleMapSet μ ν) = ridgeEnvelope ε μ ν A B := by
    intro A B hB
    have hB_psd := (mem_outerBallB_iff.mp hB).1
    obtain ⟨m₀, hm₀_mem, hm₀_min, hm₀_val⟩ := (ridge_wot_duality hμ hν hε A hB_psd).2.1.2.exists
    have hbdd_c : BddBelow ((fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m x) ∂μ) ''
        admissibleMapSet μ ν) :=
      ⟨ridgeWOT ε A B μ ν, by
        rintro _ ⟨m, hm, rfl⟩; rw [← hm₀_val]; exact isMinOn_iff.mp hm₀_min m hm⟩
    have hrew : ∀ m, ridgeMapMatrixFunc ε μ m A B =
        (2 * ‖A‖ ^ 2 - ‖B‖ ^ 2) + ∫ x, ridgeCost ε A B x (m x) ∂μ :=
      fun m ↦ ridgeMapMatrixFunc_def ε μ m A B
    rw [Set.image_congr (fun m _ ↦ hrew m), sInf_const_add_image hC_ne _ hbdd_c,
      ← (ridge_wot_duality hμ hν hε A hB_psd).2.1.1, ridgeEnvelope_def]
  have heq3 : val = sInf ((fun A ↦ sSup ((fun B ↦ ridgeEnvelope ε μ ν A B) '' outerBallB ν)) ''
      outerBallA μ ν) := by
    rw [heq2]
    congr 1
    exact Set.image_congr fun A _ ↦ congrArg sSup
      (Set.image_congr fun B hB ↦ hinner_wot A B hB)
  have heq4 : val = sInf ((fun A ↦ sSup ((fun p : Matrix (Fin dy) (Fin dy) ℝ × (Eucl dy → ℝ) ↦
        ridgeDualFunc ε μ ν A p.1 p.2) '' (outerBallB ν ×ˢ quadConvexPotentials dy))) ''
        outerBallA μ ν) := by
    rw [heq3]
    congr 1
    refine Set.image_congr fun A _ ↦ ?_
    have hU_ne : (quadConvexPotentials dy).Nonempty :=
      ⟨0, (ridge_weak_duality_le hμ hν hε A Matrix.PosSemidef.zero).1⟩
    have henv_dual : ∀ B ∈ outerBallB ν,
        ridgeEnvelope ε μ ν A B =
          sSup ((fun u : Eucl dy → ℝ ↦ ridgeDualFunc ε μ ν A B u) '' quadConvexPotentials dy) := by
      intro B hB
      have hB_psd := (mem_outerBallB_iff.mp hB).1
      have hwd := (ridge_weak_duality_le hμ hν hε A hB_psd).2
      have hbdd_u : BddAbove ((fun u : Eucl dy → ℝ ↦
          (∫ x, ridgeQTransform ε A B u x ∂μ) - ∫ y, u y ∂ν) '' quadConvexPotentials dy) :=
        ⟨ridgeWOT ε A B μ ν, by rintro _ ⟨u, hu, rfl⟩; exact hwd u hu⟩
      have hrew_u : ∀ u, ridgeDualFunc ε μ ν A B u =
          (2 * ‖A‖ ^ 2 - ‖B‖ ^ 2) + ((∫ x, ridgeQTransform ε A B u x ∂μ) - ∫ y, u y ∂ν) :=
        fun u ↦ by rw [ridgeDualFunc_def]; ring
      rw [Set.image_congr (fun u _ ↦ hrew_u u), sSup_const_add_image hU_ne _ hbdd_u,
        ← (ridge_wot_duality hμ hν hε A hB_psd).2.2.2.2, ridgeEnvelope_def]
    rw [Set.image_congr (fun B hB ↦ henv_dual B hB)]
    refine sSup_prod_image hB_ne hU_ne
      (U := 2 * ‖A‖ ^ 2 + ridgeWOT ε A 0 μ ν + 2 * secondMoment ν ^ 2) ?_
    intro B hB u hu
    obtain ⟨hB_psd, hB_norm⟩ := mem_outerBallB_iff.mp hB
    have hdu : ridgeDualFunc ε μ ν A B u ≤ ridgeEnvelope ε μ ν A B := by
      rw [ridgeDualFunc_def, ridgeEnvelope_def]
      linarith [(ridge_weak_duality_le hμ hν hε A hB_psd).2 u hu]
    have hlip := ridgeWOT_lipschitz hμ hν hε A A hB_psd Matrix.PosSemidef.zero
    simp only [sub_self, norm_zero, mul_zero, zero_add] at hlip
    have hwot_ub : ridgeWOT ε A B μ ν ≤ ridgeWOT ε A 0 μ ν + 2 * secondMoment ν ^ 2 := by
      have h1 : ridgeWOT ε A B μ ν - ridgeWOT ε A 0 μ ν ≤ 2 * secondMoment ν * ‖B‖ := by
        simpa using (abs_le.mp hlip).2
      have h2 : 2 * secondMoment ν * ‖B‖ ≤ 2 * secondMoment ν * secondMoment ν :=
        mul_le_mul_of_nonneg_left hB_norm (mul_nonneg zero_le_two (secondMoment_nonneg ν))
      nlinarith
    rw [ridgeEnvelope_def] at hdu
    nlinarith [sq_nonneg ‖B‖]
  exact ⟨heq1, heq2, heq3, heq4⟩

/-- Outer maximization objective
$g_\varepsilon(A) = \sup_{B \in \mathcal{B}_2(\nu)} F_\varepsilon(A, B)$. -/
def ridgeOuterMax {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) : ℝ :=
  sSup ((fun B ↦ ridgeEnvelope ε μ ν A B) '' outerBallB ν)

/-- Definitional formula for `ridgeOuterMax`. -/
lemma ridgeOuterMax_def {dx dy : ℕ} (ε : ℝ) (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) :
    ridgeOuterMax ε μ ν A = sSup ((fun B ↦ ridgeEnvelope ε μ ν A B) '' outerBallB ν) := by rfl

private lemma continuousOn_ridgeEnvelope_prod {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦
      ridgeEnvelope ε μ ν p.1 p.2) (Set.univ ×ˢ { B | B.PosSemidef }) := by
  have hwot_cont : ContinuousOn (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦
      ridgeWOT ε p.1 p.2 μ ν) (Set.univ ×ˢ { B | B.PosSemidef }) := by
    let L : ℝ := 4 * Real.sqrt (secondMoment μ * secondMoment ν) + 2 * secondMoment ν
    have hL_nn : 0 ≤ L := by
      dsimp only [L]
      exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg zero_le_two (secondMoment_nonneg ν))
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun p hp q hq ↦ ?_).continuousOn
    rw [Real.coe_toNNReal L hL_nn, Real.dist_eq]
    have hlip := ridgeWOT_lipschitz hμ hν hε p.1 q.1 hp.2 hq.2
    have hd1 : ‖p.1 - q.1‖ ≤ dist p q := (dist_eq_norm p.1 q.1).symm.trans_le (le_max_left _ _)
    have hd2 : ‖p.2 - q.2‖ ≤ dist p q := (dist_eq_norm p.2 q.2).symm.trans_le (le_max_right _ _)
    dsimp only [L]
    nlinarith [Real.sqrt_nonneg (secondMoment μ * secondMoment ν), secondMoment_nonneg ν,
      dist_nonneg (x := p) (y := q)]
  have hquad_cont : Continuous (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦
      2 * ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) := by fun_prop
  have heq : (fun p : Matrix (Fin dx) (Fin dy) ℝ × Matrix (Fin dy) (Fin dy) ℝ ↦
      ridgeEnvelope ε μ ν p.1 p.2) =
      fun p ↦ (2 * ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) + ridgeWOT ε p.1 p.2 μ ν :=
    funext fun p ↦ ridgeEnvelope_def ε μ ν p.1 p.2
  rw [heq]
  exact hquad_cont.continuousOn.add hwot_cont

/-- The ridge envelope $B \mapsto F_\varepsilon(A, B)$ is $2$-strongly concave and continuous on
the positive-semidefinite Frobenius ball $\mathcal{B}_2(\nu)$. -/
theorem strongConcaveOn_ridgeEnvelope_snd {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ) :
    StrongConcaveOn (outerBallB ν) 2 (fun B ↦ ridgeEnvelope ε μ ν A B) ∧
      ContinuousOn (fun B ↦ ridgeEnvelope ε μ ν A B) (outerBallB ν) := by
  refine ⟨⟨convex_outerBallB ν, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩, ?_⟩
  · have hBt_mem : a • B₁ + b • B₂ ∈ outerBallB ν := (convex_outerBallB ν) hB₁ hB₂ ha hb hab
    have hBt_psd := (mem_outerBallB_iff.mp hBt_mem).1
    let mt := ridgeOptMap hμ hν hε A hBt_psd
    obtain ⟨hmt_mem, _, hmt_val, _⟩ := ridgeOptMap_spec hμ hν hε A hBt_psd
    obtain ⟨_, hmin₁, hval₁, _⟩ := ridgeOptMap_spec hμ hν hε A (mem_outerBallB_iff.mp hB₁).1
    obtain ⟨_, hmin₂, hval₂, _⟩ := ridgeOptMap_spec hμ hν hε A (mem_outerBallB_iff.mp hB₂).1
    have hle₁ : ridgeWOT ε A B₁ μ ν ≤ ∫ x, ridgeCost ε A B₁ x (mt x) ∂μ :=
      hval₁ ▸ isMinOn_iff.mp hmin₁ mt hmt_mem
    have hle₂ : ridgeWOT ε A B₂ μ ν ≤ ∫ x, ridgeCost ε A B₂ x (mt x) ∂μ :=
      hval₂ ▸ isMinOn_iff.mp hmin₂ mt hmt_mem
    have hlin : a * (∫ x, ridgeCost ε A B₁ x (mt x) ∂μ) +
        b * (∫ x, ridgeCost ε A B₂ x (mt x) ∂μ) = ridgeWOT ε A (a • B₁ + b • B₂) μ ν := by
      rw [← hmt_val, integral_ridgeCost_eq_inner_moments hμ ε mt A B₁,
        integral_ridgeCost_eq_inner_moments hμ ε mt A B₂,
        integral_ridgeCost_eq_inner_moments hμ ε mt A (a • B₁ + b • B₂),
        inner_add_left, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]
      have ha_add_b : a * (-4 * ⟪A, lpCrossMoment mt⟫ + ε * ‖mt‖ ^ 2) +
          b * (-4 * ⟪A, lpCrossMoment mt⟫ + ε * ‖mt‖ ^ 2) =
          -4 * ⟪A, lpCrossMoment mt⟫ + ε * ‖mt‖ ^ 2 := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hex := matrix_norm_sq_combo_excess B₁ B₂ hab
    have hwa := mul_le_mul_of_nonneg_left hle₁ ha
    have hwb := mul_le_mul_of_nonneg_left hle₂ hb
    simp only [ridgeEnvelope_def, smul_eq_mul]
    calc a * (2 * ‖A‖ ^ 2 - ‖B₁‖ ^ 2 + ridgeWOT ε A B₁ μ ν) +
          b * (2 * ‖A‖ ^ 2 - ‖B₂‖ ^ 2 + ridgeWOT ε A B₂ μ ν) +
          a * b * ((2 : ℝ) / 2 * ‖B₁ - B₂‖ ^ 2)
        = (a + b) * (2 * ‖A‖ ^ 2) - (a * ‖B₁‖ ^ 2 + b * ‖B₂‖ ^ 2 - a * b * ‖B₁ - B₂‖ ^ 2) +
            (a * ridgeWOT ε A B₁ μ ν + b * ridgeWOT ε A B₂ μ ν) := by ring
      _ ≤ 1 * (2 * ‖A‖ ^ 2) - ‖a • B₁ + b • B₂‖ ^ 2 +
            (a * ∫ x, ridgeCost ε A B₁ x (mt x) ∂μ + b * ∫ x, ridgeCost ε A B₂ x (mt x) ∂μ) := by
          rw [hab, ← hex]; linarith
      _ = 2 * ‖A‖ ^ 2 - ‖a • B₁ + b • B₂‖ ^ 2 + ridgeWOT ε A (a • B₁ + b • B₂) μ ν := by
          rw [hlin]; ring
  · exact (continuousOn_ridgeEnvelope_prod hμ hν hε).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun B hB ↦ ⟨mem_univ A, (mem_outerBallB_iff.mp hB).1⟩)

/-- Unique maximizer $B^\star(A) \in \mathcal{B}_2(\nu)$ of the $2$-strongly concave inner matrix
problem $B \mapsto F_\varepsilon(A, B)$ on $\mathcal{B}_2(\nu)$. -/
def ridgeOuterOptB {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ) : Matrix (Fin dy) (Fin dy) ℝ :=
  Classical.choose <| Optimization.existsUnique_isMaxOn_of_strongConcaveOn
    ⟨0, zero_mem_outerBallB ν⟩ (isCompact_outerBallB ν).isClosed
    (strongConcaveOn_ridgeEnvelope_snd hμ hν hε A).2
    (strongConcaveOn_ridgeEnvelope_snd hμ hν hε A).1 two_pos

/-- Specification and uniqueness of `ridgeOuterOptB`: for every $A$, `ridgeOuterOptB hμ hν hε A` is
the unique maximizer of $B \mapsto F_\varepsilon(A, B)$ over $\mathcal{B}_2(\nu)$ and attains
`ridgeOuterMax ε μ ν A`. -/
theorem ridgeOuterOptB_spec {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ) :
    let BStar := ridgeOuterOptB hμ hν hε A
    BStar ∈ outerBallB ν ∧
      IsMaxOn (fun B ↦ ridgeEnvelope ε μ ν A B) (outerBallB ν) BStar ∧
      ridgeOuterMax ε μ ν A = ridgeEnvelope ε μ ν A BStar ∧
      ∀ B ∈ outerBallB ν, IsMaxOn (fun B' ↦ ridgeEnvelope ε μ ν A B') (outerBallB ν) B →
        B = BStar := by
  intro BStar
  have hex := Optimization.existsUnique_isMaxOn_of_strongConcaveOn
    ⟨0, zero_mem_outerBallB ν⟩ (isCompact_outerBallB ν).isClosed
    (strongConcaveOn_ridgeEnvelope_snd hμ hν hε A).2
    (strongConcaveOn_ridgeEnvelope_snd hμ hν hε A).1 two_pos
  have hspec := Classical.choose_spec hex
  have hBStar : BStar = Classical.choose hex := rfl
  rw [← hBStar] at hspec
  obtain ⟨⟨hmem, hmax⟩, huniq⟩ := hspec
  exact ⟨hmem, hmax,
    (ridgeOuterMax_def ε μ ν A).trans (Optimization.sSup_image_eq_of_isMaxOn hmem hmax),
    fun B hB hBm ↦ huniq B ⟨hB, hBm⟩⟩

private lemma continuous_ridgeOuterMax {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (ridgeOuterMax ε μ ν) := by
  rw [continuous_iff_continuousAt]
  intro A₀
  change Tendsto (ridgeOuterMax ε μ ν) (𝓝 A₀) (𝓝 (ridgeOuterMax ε μ ν A₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := 4 * ‖A₀‖ + 4 + 4 * Real.sqrt (secondMoment μ * secondMoment ν)
  have hone_dir : ∀ A₁ A₂ : Matrix (Fin dx) (Fin dy) ℝ,
      ridgeOuterMax ε μ ν A₁ - ridgeOuterMax ε μ ν A₂ ≤
        (2 * (‖A₁‖ + ‖A₂‖) + 4 * Real.sqrt (secondMoment μ * secondMoment ν)) * ‖A₁ - A₂‖ := by
    intro A₁ A₂
    let B₁ := ridgeOuterOptB hμ hν hε A₁
    obtain ⟨hB₁_mem, _, hval₁, _⟩ := ridgeOuterOptB_spec hμ hν hε A₁
    obtain ⟨_, hmax₂, hval₂, _⟩ := ridgeOuterOptB_spec hμ hν hε A₂
    have hle₂ : ridgeEnvelope ε μ ν A₂ B₁ ≤ ridgeOuterMax ε μ ν A₂ :=
      hval₂.symm ▸ isMaxOn_iff.mp hmax₂ B₁ hB₁_mem
    have hB₁_psd := (mem_outerBallB_iff.mp hB₁_mem).1
    have hlip := (abs_le.mp (ridgeWOT_lipschitz hμ hν hε A₁ A₂ hB₁_psd hB₁_psd)).2
    simp only [sub_self, norm_zero, mul_zero, add_zero] at hlip
    have hsq_diff : 2 * ‖A₁‖ ^ 2 - 2 * ‖A₂‖ ^ 2 ≤ 2 * (‖A₁‖ + ‖A₂‖) * ‖A₁ - A₂‖ := by
      have hle : ‖A₁‖ - ‖A₂‖ ≤ ‖A₁ - A₂‖ := (le_abs_self _).trans (abs_norm_sub_norm_le A₁ A₂)
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (‖A₁‖ + ‖A₂‖))
      linarith
    rw [hval₁]
    have hdiff : ridgeEnvelope ε μ ν A₁ B₁ - ridgeEnvelope ε μ ν A₂ B₁ =
        (2 * ‖A₁‖ ^ 2 - 2 * ‖A₂‖ ^ 2) + (ridgeWOT ε A₁ B₁ μ ν - ridgeWOT ε A₂ B₁ μ ν) := by
      simp only [ridgeEnvelope_def]; ring
    linarith
  have hbound : ∀ A ∈ Metric.ball A₀ 1,
      ‖ridgeOuterMax ε μ ν A - ridgeOuterMax ε μ ν A₀‖ ≤ C * ‖A - A₀‖ := fun A hA ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hA
    have hnormA : ‖A‖ ≤ ‖A₀‖ + 1 := by linarith [norm_sub_norm_le A A₀]
    have hub1 := hone_dir A A₀
    have hub2 := hone_dir A₀ A
    rw [norm_sub_rev A₀ A] at hub2
    rw [Real.norm_eq_abs, abs_le]
    have hC_ge : 2 * (‖A‖ + ‖A₀‖) + 4 * Real.sqrt (secondMoment μ * secondMoment ν) ≤ C := by
      dsimp only [C]; linarith
    have hm := mul_le_mul_of_nonneg_right hC_ge (norm_nonneg (A - A₀))
    exact ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun A : Matrix (Fin dx) (Fin dy) ℝ ↦ C * ‖A - A₀‖) (𝓝 A₀) (𝓝 0) := by
    have h0 : Tendsto (fun A : Matrix (Fin dx) (Fin dy) ℝ ↦ ‖A - A₀‖) (𝓝 A₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
    simpa only [mul_zero] using h0.const_mul C
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.mono (Metric.ball_mem_nhds A₀ one_pos) hbound) hlim

/-- Existence of a nested outer minimizer $A^\star \in \mathcal{A}_2(\mu, \nu)$ of
`ridgeOuterMax ε μ ν`. -/
theorem exists_ridgeOuterMax_minimizer {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ AStar ∈ outerBallA μ ν, IsMinOn (ridgeOuterMax ε μ ν) (outerBallA μ ν) AStar :=
  (isCompact_outerBallA μ ν).exists_isMinOn ⟨0, zero_mem_outerBallA μ ν⟩
    (continuous_ridgeOuterMax hμ hν hε).continuousOn

/-- Adjoint spectral operator bound for the cross-moment map $Tm = M_m$:
$\int \lVert H^\top x \rVert^2 \, d\mu(x) \le \lambda_{\max}(S_\mu) \lVert H \rVert_F^2$. -/
theorem integral_norm_toEuclideanLin_sq_le_maxEigenvalue {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (H : Matrix (Fin dx) (Fin dy) ℝ) :
    (∫ x, ‖Hᵀ.toEuclideanLin x‖ ^ 2 ∂μ) ≤ maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2 := by
  let hCol : Fin dy → Eucl dx := fun j ↦ WithLp.toLp 2 fun i ↦ H i j
  have hpt : (fun x : Eucl dx ↦ ‖Hᵀ.toEuclideanLin x‖ ^ 2) = fun x ↦
      ∑ j : Fin dy, ∑ i₁ : Fin dx, ∑ i₂ : Fin dx, (H i₁ j * H i₂ j) * (x i₁ * x i₂) := by
    ext x
    rw [eucl_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
  have hint : ∀ j i₁ i₂,
      Integrable (fun x : Eucl dx ↦ (H i₁ j * H i₂ j) * (x i₁ * x i₂)) μ := fun j i₁ i₂ ↦
    (integrable_coord_mul_of_memLp_two hμ hμ i₁ i₂).const_mul (H i₁ j * H i₂ j)
  rw [hpt, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i₁ _ ↦
    integrable_finsetSum _ fun i₂ _ ↦ hint j i₁ i₂]
  have hcol_int : ∀ j : Fin dy,
      (∫ x, ∑ i₁ : Fin dx, ∑ i₂ : Fin dx, (H i₁ j * H i₂ j) * (x i₁ * x i₂) ∂μ) =
        ⟪hCol j, (secondMomentMatrix μ).toEuclideanLin (hCol j)⟫ := fun j ↦ by
    rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hint j i₁ i₂,
      eucl_inner_eq_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finsetSum _ fun i₂ _ ↦ hint j i₁ i₂]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, hCol,
      WithLp.ofLp_toLp]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [integral_const_mul, secondMomentMatrix_apply]; ring
  calc (∑ j : Fin dy, ∫ x, ∑ i₁ : Fin dx, ∑ i₂ : Fin dx, (H i₁ j * H i₂ j) * (x i₁ * x i₂) ∂μ)
      = ∑ j : Fin dy, ⟪hCol j, (secondMomentMatrix μ).toEuclideanLin (hCol j)⟫ :=
        Finset.sum_congr rfl fun j _ ↦ hcol_int j
    _ ≤ ∑ j : Fin dy, maxEigenvalue (secondMomentMatrix μ) * ‖hCol j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ inner_toEuclideanLin_le_maxEigenvalue (secondMomentMatrix μ) _
    _ = maxEigenvalue (secondMomentMatrix μ) * ∑ j : Fin dy, ‖hCol j‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2 := by
        congr 1
        rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [eucl_norm_sq_eq_sum, hCol]

/-- Spectral norm bound
$\lVert M_u \rVert_F^2 \le \lambda_{\max}(S_\mu) \lVert u \rVert_{L^2(\mu)}^2$
for the cross-moment operator $T u = M_u$. -/
theorem norm_lpCrossMoment_sq_le_maxEigenvalue {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (u : Lp (Eucl dy) 2 μ) :
    ‖lpCrossMoment u‖ ^ 2 ≤ maxEigenvalue (secondMomentMatrix μ) * ‖u‖ ^ 2 := by
  let H : Matrix (Fin dx) (Fin dy) ℝ := lpCrossMoment u
  have hcont : Continuous (fun x : Eucl dx ↦ Hᵀ.toEuclideanLin x) :=
    (Matrix.toEuclideanLin Hᵀ).continuous_of_finiteDimensional
  have hw_lp : MemLp (fun x : Eucl dx ↦ Hᵀ.toEuclideanLin x) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (hcont.comp_aestronglyMeasurable aestronglyMeasurable_id)).mpr ?_
    exact ((hμ.integrable_norm_pow two_ne_zero).const_mul (‖H‖ ^ 2)).mono'
      ((hcont.norm.pow 2).comp_aestronglyMeasurable aestronglyMeasurable_id)
      (Eventually.of_forall fun x ↦ by
        dsimp only [id_eq]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_transpose_toEuclideanLin_le_frob H x) 2)
  let w : Lp (Eucl dy) 2 μ := hw_lp.toLp (fun x ↦ Hᵀ.toEuclideanLin x)
  have hw_sq : ‖w‖ ^ 2 ≤ maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral_rd w]
    have hae : (fun x ↦ ‖w x‖ ^ 2) =ᵐ[μ] fun x ↦ ‖Hᵀ.toEuclideanLin x‖ ^ 2 :=
      hw_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hae]
    exact integral_norm_toEuclideanLin_sq_le_maxEigenvalue hμ H
  have hH_id : ‖H‖ ^ 2 = ∫ x, ⟪u x, Hᵀ.toEuclideanLin x⟫ ∂μ := by
    have h1 := integral_unregCost_eq_inner_moments hμ (Lp.memLp u) H 0
    have hpt : (fun x ↦ unregCost H 0 x (u x)) = fun x ↦ (-4) * ⟪u x, Hᵀ.toEuclideanLin x⟫ := by
      ext x; simp [unregCost_def]
    rw [hpt, integral_const_mul, inner_zero_left, mul_zero, add_zero, ← lpCrossMoment_def] at h1
    change (-4) * (∫ x, ⟪u x, Hᵀ.toEuclideanLin x⟫ ∂μ) = -4 * ⟪H, H⟫ at h1
    rw [real_inner_self_eq_norm_sq] at h1
    linarith
  obtain ⟨hprod_int, hprod_le⟩ := integral_norm_mul_norm_le u w
  have hint_in : Integrable (fun x ↦ ⟪u x, Hᵀ.toEuclideanLin x⟫) μ := by
    have hpt : (fun x ↦ ⟪u x, Hᵀ.toEuclideanLin x⟫) = fun x ↦
        ∑ j : Fin dy, ∑ i : Fin dx, H i j * (x i * u x j) := by
      ext x; rw [eucl_inner_eq_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
      (integrable_coord_mul_of_memLp_two hμ (Lp.memLp u) i j).const_mul (H i j)
  have hH_le : ‖H‖ ^ 2 ≤ ‖u‖ * ‖w‖ := by
    rw [hH_id]
    refine (integral_mono_ae hint_in hprod_int ?_).trans hprod_le
    filter_upwards [hw_lp.coeFn_toLp] with x hx
    rw [hx]
    exact real_inner_le_norm (u x) (Hᵀ.toEuclideanLin x)
  have hpow : (‖H‖ ^ 2) ^ 2 ≤ maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2 * ‖u‖ ^ 2 := by
    calc (‖H‖ ^ 2) ^ 2
        ≤ (‖u‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hH_le 2
      _ = ‖w‖ ^ 2 * ‖u‖ ^ 2 := by ring
      _ ≤ (maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw_sq (sq_nonneg ‖u‖)
  rcases eq_or_lt_of_le (sq_nonneg ‖H‖) with h0 | hpos
  · change ‖H‖ ^ 2 ≤ _; rw [← h0]; exact mul_nonneg (maxEigenvalue_nonneg _) (sq_nonneg _)
  · exact le_of_mul_le_mul_left (by
      calc ‖H‖ ^ 2 * ‖H‖ ^ 2 = (‖H‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2 * ‖u‖ ^ 2 := hpow
        _ = ‖H‖ ^ 2 * (maxEigenvalue (secondMomentMatrix μ) * ‖u‖ ^ 2) := by ring) hpos

/-- Outer $A$–$B$ minimax equality under the spectral ridge threshold
$\varepsilon \ge 2 \lambda_{\max}(S_\mu)$:
(i) $A \mapsto F_\varepsilon(A, B)$ is convex and continuous on $\mathcal{A}_2(\mu, \nu)$ for every
$B \in \mathcal{B}_2(\nu)$;
(ii) $B \mapsto F_\varepsilon(A, B)$ is concave and continuous on $\mathcal{B}_2(\nu)$ for every
$A \in \mathcal{A}_2(\mu, \nu)$;
(iii) $g_\varepsilon(A) = \max_{B \in \mathcal{B}_2(\nu)} F_\varepsilon(A, B)$ is attained on
$\mathcal{B}_2(\nu)$, is convex and continuous on $\mathcal{A}_2(\mu, \nu)$, and attains its
minimum on $\mathcal{A}_2(\mu, \nu)$; and
(iv) $\inf_{A \in \mathcal{A}_2} \sup_{B \in \mathcal{B}_2} F_\varepsilon(A, B) =
\sup_{B \in \mathcal{B}_2} \inf_{A \in \mathcal{A}_2} F_\varepsilon(A, B)$. -/
theorem ridge_outer_minimax_swap {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (hspec : 2 * maxEigenvalue (secondMomentMatrix μ) ≤ ε) :
    (∀ B ∈ outerBallB ν,
      ConvexOn ℝ (outerBallA μ ν) (fun A ↦ ridgeEnvelope ε μ ν A B) ∧
        ContinuousOn (fun A ↦ ridgeEnvelope ε μ ν A B) (outerBallA μ ν)) ∧
    (∀ A ∈ outerBallA μ ν,
      ConcaveOn ℝ (outerBallB ν) (fun B ↦ ridgeEnvelope ε μ ν A B) ∧
        ContinuousOn (fun B ↦ ridgeEnvelope ε μ ν A B) (outerBallB ν)) ∧
    ((∀ A ∈ outerBallA μ ν, ∃ BStar ∈ outerBallB ν,
        IsMaxOn (fun B ↦ ridgeEnvelope ε μ ν A B) (outerBallB ν) BStar ∧
        ridgeOuterMax ε μ ν A = ridgeEnvelope ε μ ν A BStar) ∧
      ConvexOn ℝ (outerBallA μ ν) (ridgeOuterMax ε μ ν) ∧
      ContinuousOn (ridgeOuterMax ε μ ν) (outerBallA μ ν) ∧
      ∃ AStar ∈ outerBallA μ ν, IsMinOn (ridgeOuterMax ε μ ν) (outerBallA μ ν) AStar) ∧
    sInf ((fun A ↦ sSup ((fun B ↦ ridgeEnvelope ε μ ν A B) '' outerBallB ν)) '' outerBallA μ ν) =
      sSup ((fun B ↦ sInf ((fun A ↦ ridgeEnvelope ε μ ν A B) '' outerBallA μ ν)) ''
        outerBallB ν) := by
  have hjoint_conv : ∀ {B : Matrix (Fin dy) (Fin dy) ℝ}, B.PosSemidef →
      ∀ (A₁ A₂ : Matrix (Fin dx) (Fin dy) ℝ) (m₁ m₂ : Lp (Eucl dy) 2 μ) {a b : ℝ},
        0 ≤ a → 0 ≤ b → a + b = 1 →
        ridgeMapMatrixFunc ε μ (a • m₁ + b • m₂) (a • A₁ + b • A₂) B ≤
          a * ridgeMapMatrixFunc ε μ m₁ A₁ B + b * ridgeMapMatrixFunc ε μ m₂ A₂ B := by
    intro B hB A₁ A₂ m₁ m₂ a b ha hb hab
    have hsplit : ∀ A m, ridgeMapMatrixFunc ε μ m A B =
        2 * ‖A - lpCrossMoment m‖ ^ 2 + (ε * ‖m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2) - ‖B‖ ^ 2 +
          ∫ x, ridgeCost 0 0 B x (m x) ∂μ := fun A m ↦ by
      rw [ridgeMapMatrixFunc_eq_moment_inner hμ ε m A B,
        integral_ridgeCost_eq_inner_moments hμ 0 m 0 B]
      have hsq := two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)
      simp only [inner_zero_left, mul_zero, zero_add]
      linarith
    rw [hsplit (a • A₁ + b • A₂) (a • m₁ + b • m₂), hsplit A₁ m₁, hsplit A₂ m₂]
    have hlin_M := lpCrossMoment_combo hμ a b m₁ m₂
    have hdiff_AM : (a • A₁ + b • A₂) - lpCrossMoment (a • m₁ + b • m₂) =
        a • (A₁ - lpCrossMoment m₁) + b • (A₂ - lpCrossMoment m₂) := by
      rw [hlin_M, smul_sub, smul_sub]; abel
    have hex1 := matrix_norm_sq_combo_excess (A₁ - lpCrossMoment m₁) (A₂ - lpCrossMoment m₂) hab
    have hex_m := norm_sq_combo_excess m₁ m₂ hab
    have hex_M : a * ‖lpCrossMoment m₁‖ ^ 2 + b * ‖lpCrossMoment m₂‖ ^ 2 -
        ‖lpCrossMoment (a • m₁ + b • m₂)‖ ^ 2 =
        a * b * ‖lpCrossMoment (m₁ - m₂)‖ ^ 2 := by
      rw [hlin_M, lpCrossMoment_sub hμ]
      exact matrix_norm_sq_combo_excess (lpCrossMoment m₁) (lpCrossMoment m₂) hab
    have hspec_m : 2 * ‖lpCrossMoment (m₁ - m₂)‖ ^ 2 ≤ ε * ‖m₁ - m₂‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (norm_lpCrossMoment_sq_le_maxEigenvalue hμ (m₁ - m₂))
        zero_le_two).trans (by nlinarith [sq_nonneg ‖m₁ - m₂‖])
    have hB_curv : ∀ z : Eucl dy, 0 * ‖z‖ ^ 2 ≤ ⟪z, (ridgeMatrix B 0).toEuclideanLin z⟫ :=
      fun z ↦ by
        simp only [ridgeMatrix_def, zero_smul, add_zero, map_smul, LinearMap.smul_apply,
          real_inner_smul_right, zero_mul]
        linarith [inner_toEuclideanLin_nonneg_of_posSemidef hB z]
    have hB_conv := integral_ridgeCost_combo_le hμ 0 0 0 B hB_curv m₁ m₂ ha hb hab
    rw [hdiff_AM]
    have ha_B : a * ‖B‖ ^ 2 + b * ‖B‖ ^ 2 = ‖B‖ ^ 2 := by rw [← add_mul, hab, one_mul]
    have h1 : 2 * (a * ‖A₁ - lpCrossMoment m₁‖ ^ 2 + b * ‖A₂ - lpCrossMoment m₂‖ ^ 2 -
        ‖a • (A₁ - lpCrossMoment m₁) + b • (A₂ - lpCrossMoment m₂)‖ ^ 2) =
        2 * (a * b * ‖A₁ - lpCrossMoment m₁ - (A₂ - lpCrossMoment m₂)‖ ^ 2) := by
      rw [hex1]
    have h2 : ε * (a * ‖m₁‖ ^ 2 + b * ‖m₂‖ ^ 2 - ‖a • m₁ + b • m₂‖ ^ 2) -
        2 * (a * ‖lpCrossMoment m₁‖ ^ 2 + b * ‖lpCrossMoment m₂‖ ^ 2 -
          ‖lpCrossMoment (a • m₁ + b • m₂)‖ ^ 2) =
        a * b * (ε * ‖m₁ - m₂‖ ^ 2 - 2 * ‖lpCrossMoment (m₁ - m₂)‖ ^ 2) := by
      rw [hex_m, hex_M]; ring
    have h_diff1 : 0 ≤ 2 * (a * b * ‖A₁ - lpCrossMoment m₁ - (A₂ - lpCrossMoment m₂)‖ ^ 2) :=
      by positivity
    have h_diff2 : 0 ≤ a * b * (ε * ‖m₁ - m₂‖ ^ 2 - 2 * ‖lpCrossMoment (m₁ - m₂)‖ ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hspec_m)
    simp only [mul_add, mul_sub] at h1 h2 ⊢
    linarith
  have hA_conv_cont : ∀ B ∈ outerBallB ν,
      ConvexOn ℝ (outerBallA μ ν) (fun A ↦ ridgeEnvelope ε μ ν A B) ∧
        ContinuousOn (fun A ↦ ridgeEnvelope ε μ ν A B) (outerBallA μ ν) := by
    intro B hB
    have hB_psd := (mem_outerBallB_iff.mp hB).1
    refine ⟨⟨convex_outerBallA μ ν, fun A₁ _ A₂ _ a b ha hb hab ↦ ?_⟩, ?_⟩
    · let m₁ := ridgeOptMap hμ hν hε A₁ hB_psd
      let m₂ := ridgeOptMap hμ hν hε A₂ hB_psd
      obtain ⟨hm₁_mem, _, hm₁_val, _⟩ := ridgeOptMap_spec hμ hν hε A₁ hB_psd
      obtain ⟨hm₂_mem, _, hm₂_val, _⟩ := ridgeOptMap_spec hμ hν hε A₂ hB_psd
      obtain ⟨_, hmin_t, hval_t, _⟩ := ridgeOptMap_spec hμ hν hε (a • A₁ + b • A₂) hB_psd
      have hmt_mem : a • m₁ + b • m₂ ∈ admissibleMapSet μ ν :=
        convex_admissibleMapSet hm₁_mem hm₂_mem ha hb hab
      have hle_t : ridgeEnvelope ε μ ν (a • A₁ + b • A₂) B ≤
          ridgeMapMatrixFunc ε μ (a • m₁ + b • m₂) (a • A₁ + b • A₂) B := by
        rw [ridgeEnvelope_def, ridgeMapMatrixFunc_def, ← hval_t]
        linarith [isMinOn_iff.mp hmin_t _ hmt_mem]
      have he1 : ridgeMapMatrixFunc ε μ m₁ A₁ B = ridgeEnvelope ε μ ν A₁ B := by
        rw [ridgeMapMatrixFunc_def, ridgeEnvelope_def, hm₁_val]
      have he2 : ridgeMapMatrixFunc ε μ m₂ A₂ B = ridgeEnvelope ε μ ν A₂ B := by
        rw [ridgeMapMatrixFunc_def, ridgeEnvelope_def, hm₂_val]
      have hj := hjoint_conv hB_psd A₁ A₂ m₁ m₂ ha hb hab
      exact hle_t.trans (hj.trans_eq (by simp only [smul_eq_mul, he1, he2]))
    · exact (continuousOn_ridgeEnvelope_prod hμ hν hε).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun A _ ↦ ⟨mem_univ A, hB_psd⟩)
  have hB_conc_cont : ∀ A ∈ outerBallA μ ν,
      ConcaveOn ℝ (outerBallB ν) (fun B ↦ ridgeEnvelope ε μ ν A B) ∧
        ContinuousOn (fun B ↦ ridgeEnvelope ε μ ν A B) (outerBallB ν) := by
    intro A _
    obtain ⟨hsc, hcont⟩ := strongConcaveOn_ridgeEnvelope_snd hμ hν hε A
    exact ⟨hsc.concaveOn fun _ ↦ by dsimp only; positivity, hcont⟩
  have hg_conv : ConvexOn ℝ (outerBallA μ ν) (ridgeOuterMax ε μ ν) := by
    refine ⟨convex_outerBallA μ ν, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
    let Bt := ridgeOuterOptB hμ hν hε (a • A₁ + b • A₂)
    obtain ⟨hBt_mem, _, hval_t, _⟩ := ridgeOuterOptB_spec hμ hν hε (a • A₁ + b • A₂)
    obtain ⟨_, hmax₁, hval₁, _⟩ := ridgeOuterOptB_spec hμ hν hε A₁
    obtain ⟨_, hmax₂, hval₂, _⟩ := ridgeOuterOptB_spec hμ hν hε A₂
    have hle1 : ridgeEnvelope ε μ ν A₁ Bt ≤ ridgeOuterMax ε μ ν A₁ :=
      hval₁.symm ▸ isMaxOn_iff.mp hmax₁ Bt hBt_mem
    have hle2 : ridgeEnvelope ε μ ν A₂ Bt ≤ ridgeOuterMax ε μ ν A₂ :=
      hval₂.symm ▸ isMaxOn_iff.mp hmax₂ Bt hBt_mem
    have hc := (hA_conv_cont Bt hBt_mem).1.2 hA₁ hA₂ ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    rw [hval_t]
    have ha1 := mul_le_mul_of_nonneg_left hle1 ha
    have hb2 := mul_le_mul_of_nonneg_left hle2 hb
    linarith
  have hsion := (sion_minimax ⟨0, zero_mem_outerBallA μ ν⟩ (convex_outerBallA μ ν)
    (isCompact_outerBallA μ ν) ⟨0, zero_mem_outerBallB ν⟩ (convex_outerBallB ν)
    (fun B hB ↦ (hA_conv_cont B hB).2.lowerSemicontinuousOn)
    (fun B hB ↦ (hA_conv_cont B hB).1.quasiconvexOn)
    (fun A hA ↦ (hB_conc_cont A hA).2.upperSemicontinuousOn)
    (fun A hA ↦ (hB_conc_cont A hA).1.quasiconcaveOn)
    (fun A hA ↦ (isCompact_outerBallB ν).bddAbove_image (hB_conc_cont A hA).2)).1
  refine ⟨hA_conv_cont, hB_conc_cont, ⟨fun A _ ↦ ?_, hg_conv,
    (continuous_ridgeOuterMax hμ hν hε).continuousOn,
    exists_ridgeOuterMax_minimizer hμ hν hε⟩, hsion⟩
  obtain ⟨hmem, hmax, hval, _⟩ := ridgeOuterOptB_spec hμ hν hε A
  exact ⟨ridgeOuterOptB hμ hν hε A, hmem, hmax, hval⟩

end Papers.arxiv_2608_25145

end
