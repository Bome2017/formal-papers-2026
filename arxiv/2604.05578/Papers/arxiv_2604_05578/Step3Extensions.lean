/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.ImplicitBoundaryGraphs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.MetricSpace.Lipschitz.Extension

/-!
# Global Extensions and Coordinate Pullback Calculus (`Section 6, Step 3`)

Formalizes compact-to-global extensions and coordinate pullback calculus for `arXiv:2604.05578v1`
(Section 6, Steps 2–3: `\eqref{hat-gamma-beta}`–`\eqref{hat_beta}`, `\eqref{hat-positive}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped BoundedContinuousFunction Gradient Matrix MatrixOrder Matrix.Norms.Frobenius NNReal
  RealInnerProductSpace

/-! ### Section 1: Global Lipschitz, Modulus, and Tietze Extensions -/

section GlobalExtensions

private lemma rowVecToThin_fst {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (rowVecToThin r s).fst = r := by rw [rowVecToThin_apply]; rfl
private lemma rowVecToThin_snd {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    (rowVecToThin r s).snd = s := by rw [rowVecToThin_apply]; rfl
private lemma rowVecToThin_fst_snd {N : ℕ} (z : ThinVec N) : rowVecToThin z.fst z.snd = z := by
  rw [rowVecToThin_apply]; exact WithLp.ofLp_injective 2 rfl
private lemma thinVec_ext {N : ℕ} {z w : ThinVec N} (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) :
    z = w := WithLp.ofLp_injective 2 (Prod.ext h1 h2)
private lemma norm_fst_le_thinVec {N : ℕ} (z : ThinVec N) : ‖z.fst‖ ≤ ‖z‖ := by
  have h := norm_sq_rowVecToThin z.fst z.snd; rw [rowVecToThin_fst_snd] at h
  nlinarith [norm_nonneg z.fst, norm_nonneg z, sq_nonneg z.snd]
private lemma abs_snd_le_thinVec {N : ℕ} (z : ThinVec N) : |z.snd| ≤ ‖z‖ := by
  have h := norm_sq_rowVecToThin z.fst z.snd; rw [rowVecToThin_fst_snd, ← sq_abs z.snd] at h
  nlinarith [abs_nonneg z.snd, norm_nonneg z, sq_nonneg ‖z.fst‖]
private lemma norm_rowVecToThin_le {N : ℕ} (r : SpatialVec N) (s : ℝ) :
    ‖rowVecToThin r s‖ ≤ ‖r‖ + |s| := by
  have h := norm_sq_rowVecToThin r s; rw [← sq_abs s] at h
  nlinarith [norm_nonneg (rowVecToThin r s), norm_nonneg r, abs_nonneg s]
private lemma continuous_of_lip {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {g : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x x', ‖g x - g x'‖ ≤ C * ‖x - x'‖) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun x y ↦
    by rw [dist_eq_norm, dist_eq_norm]; exact hlip x y).continuous
private lemma norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  have hA : ∑ i : Fin m, ∑ j : Fin n, |A i j| ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; simp
  have hsq : ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hA, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2).trans (by
      simpa only [abs_mul, Real.norm_eq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |A i j|) (fun j ↦ |v.ofLp j|))
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A v), mul_nonneg (norm_nonneg A) (norm_nonneg v)]
private lemma toEuclideanLin_t_mul {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Matrix.toEuclideanLin (Sᵀ * S)ᵀ v =
      Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
private lemma norm_transpose_mul_self_le {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ ≤ ‖S‖ * ‖Matrix.toEuclideanLin S v‖ :=
  (toEuclideanLin_t_mul S v).symm ▸
    (norm_toEuclideanLin_le Sᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])
private lemma sq_norm_toEuclideanLin_le {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ * ‖v‖ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [toEuclideanLin_t_mul, ← real_inner_self_eq_norm_sq, hadj, ← LinearMap.adjoint_inner_left,
    ← hadj]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

/-- Global McShane-type extension for bounded Lipschitz scalar functions on `ThinVec N`. -/
theorem exists_lipschitz_extension_with_bound {N : ℕ} {K : Set (ThinVec N)} {C : ℝ}
    (hC : 0 ≤ C) {u : ThinVec N → ℝ} (hbdd : ∀ z ∈ K, |u z| ≤ C)
    (hlip : ∀ z ∈ K, ∀ z' ∈ K, |u z - u z'| ≤ C * ‖z - z'‖) :
    ∃ uExt : ThinVec N → ℝ, EqOn uExt u K ∧ (∀ z, |uExt z| ≤ C) ∧
      (∀ z z', |uExt z - uExt z'| ≤ C * ‖z - z'‖) := by
  obtain ⟨g, hgl, hge, hgm⟩ := (LipschitzOnWith.of_dist_le_mul (K := ⟨C, hC⟩) fun x hx y hy ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hlip x hx y hy).extend_real_mem_Icc (by linarith)
    fun z hz ↦ abs_le.mp (hbdd z hz)
  exact ⟨g, hge.symm, fun z ↦ abs_le.mpr (hgm z), fun z z' ↦
    by rw [← Real.dist_eq, ← dist_eq_norm]; exact hgl.dist_le_mul z z'⟩

/-- Concave subadditive majorant `ωHat(t)` built from `ω_F` and cutoff `2 * C_F`. -/
def uniformModulusMajorant (C_F : ℝ) (ω_F : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ 0 then 0 else
  sInf (range fun δ : {d : ℝ // 0 < d} ↦ min (2 * C_F) (ω_F δ.1 + (2 * C_F / δ.1) * t))
theorem uniformModulusMajorant_def (C_F : ℝ) (ω_F : ℝ → ℝ) (t : ℝ) :
    uniformModulusMajorant C_F ω_F t = if t ≤ 0 then 0 else sInf (Set.range fun δ :
      {d : ℝ // 0 < d} ↦ min (2 * C_F) (ω_F δ.1 + (2 * C_F / δ.1) * t)) := by
  rw [uniformModulusMajorant]
@[simp, grind =] theorem uniformModulusMajorant_apply (C_F : ℝ) (ω_F : ℝ → ℝ) (t : ℝ) :
    uniformModulusMajorant C_F ω_F t = if t ≤ 0 then 0 else sInf (Set.range fun δ :
      {d : ℝ // 0 < d} ↦ min (2 * C_F) (ω_F δ.1 + (2 * C_F / δ.1) * t)) := by
  rw [uniformModulusMajorant]

/-- `uniformModulusMajorant C_F ω_F` is a monotone subadditive uniform modulus dominating
`min (2 * C_F) (ω_F t)` on `[0, ∞)` and bounded by `2 * C_F`. -/
theorem exists_uniformModulus_concave_majorant {C_F : ℝ} (hCF : 0 < C_F) {ω_F : ℝ → ℝ}
    (hω : IsUniformModulus ω_F) :
    let ωHat := uniformModulusMajorant C_F ω_F
    IsUniformModulus ωHat ∧ (∀ t, 0 ≤ ωHat t ∧ ωHat t ≤ 2 * C_F) ∧
      (∀ t ≥ 0, min (2 * C_F) (ω_F t) ≤ ωHat t) ∧ (∀ a b, a ≤ b → ωHat a ≤ ωHat b) ∧
      (∀ a ≥ 0, ∀ b ≥ 0, ωHat (a + b) ≤ ωHat a + ωHat b) := by
  intro ωHat; obtain ⟨hω0, hω_nn, hω_mono, hω_tend⟩ := isUniformModulus_iff.mp hω
  let f (δ : {d : ℝ // 0 < d}) (t : ℝ) := min (2 * C_F) (ω_F δ.1 + (2 * C_F / δ.1) * t)
  have h0 : ωHat 0 = 0 := by simp [ωHat]
  have hpos {t} (ht : 0 < t) : ωHat t = sInf (range (f · t)) := by simp [ωHat, ht.not_ge, f]
  have hfnn (δ : {d : ℝ // 0 < d}) {t} (ht : 0 ≤ t) : 0 ≤ f δ t :=
    have := δ.2; le_min (by positivity) (add_nonneg (hω_nn _ δ.2.le) (by positivity))
  have hbb {t} (ht : 0 ≤ t) : BddBelow (range (f · t)) := ⟨0, fun _ ⟨δ, h⟩ ↦ h ▸ hfnn δ ht⟩
  have hbd (t) : 0 ≤ ωHat t ∧ ωHat t ≤ 2 * C_F := if ht : t ≤ 0 then by
    simp [ωHat, ht, hCF.le] else let htp := not_le.mp ht
    ⟨hpos htp ▸ le_csInf (range_nonempty _) fun _ ⟨δ, h⟩ ↦ h ▸ hfnn δ htp.le,
      (hpos htp ▸ csInf_le (hbb htp.le) ⟨⟨1, one_pos⟩, rfl⟩).trans (min_le_left _ _)⟩
  have hmono (a b) (hab : a ≤ b) : ωHat a ≤ ωHat b := if ha : a ≤ 0 then by
    simpa [ωHat, ha] using (hbd b).1 else let hap := not_le.mp ha
    hpos hap ▸ hpos (hap.trans_le hab) ▸ le_csInf (range_nonempty _) fun _ ⟨δ, h⟩ ↦ h ▸
      have := δ.2; (csInf_le (hbb hap.le) ⟨δ, rfl⟩).trans (min_le_min le_rfl
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (by positivity))))
  have hdom (t) (ht : 0 ≤ t) : min (2 * C_F) (ω_F t) ≤ ωHat t := by
    rcases eq_or_lt_of_le ht with rfl | htp; · simp [h0, hω0]
    refine hpos htp ▸ le_csInf (range_nonempty _) fun _ ⟨δ, h⟩ ↦ h ▸ le_min (min_le_left _ _) ?_
    rcases le_or_gt t δ.1 with htd | hdt
    · have := δ.2; exact (min_le_right _ _).trans
        ((hω_mono ht δ.2.le htd).trans (le_add_of_nonneg_right (by positivity)))
    · have : 2 * C_F ≤ (2 * C_F / δ.1) * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ δ.2]; nlinarith
      exact (min_le_left _ _).trans (by linarith [hω_nn δ.1 δ.2.le])
  have hsub (a) (ha : 0 ≤ a) (b) (hb : 0 ≤ b) : ωHat (a + b) ≤ ωHat a + ωHat b := by
    rcases eq_or_lt_of_le ha with rfl | hap; · simp [h0]
    rcases eq_or_lt_of_le hb with rfl | hbp; · simp [h0]
    have hpair (δ₁ δ₂ : {d : ℝ // 0 < d}) : ωHat (a + b) ≤ f δ₁ a + f δ₂ b := by
      dsimp only [f]
      rcases le_or_gt (2 * C_F) (ω_F δ₁.1 + (2 * C_F / δ₁.1) * a) with h1 | h1
      · rw [min_eq_left h1]; linarith [(hbd (a + b)).2, hfnn δ₂ hb]
      rcases le_or_gt (2 * C_F) (ω_F δ₂.1 + (2 * C_F / δ₂.1) * b) with h2 | h2
      · rw [min_eq_left h2]; linarith [(hbd (a + b)).2, hfnn δ₁ ha]
      let δ : {d : ℝ // 0 < d} := ⟨max δ₁.1 δ₂.1, lt_of_lt_of_le δ₁.2 (le_max_left _ _)⟩
      have hinf := (hpos (add_pos hap hbp) ▸ csInf_le (hbb (add_pos hap hbp).le)
        ⟨δ, rfl⟩).trans (min_le_right _ _)
      have hωl : ω_F δ.1 ≤ ω_F δ₁.1 + ω_F δ₂.1 := by
        rcases max_choice δ₁.1 δ₂.1 with h | h <;> dsimp [δ] <;> rw [h] <;>
          linarith [hω_nn δ₁.1 δ₁.2.le, hω_nn δ₂.1 δ₂.2.le]
      have hd (x : {d : ℝ // 0 < d}) {t} (ht : 0 ≤ t) (hx : x.1 ≤ δ.1) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * C_F) x.2 hx) ht
      rw [min_eq_right h1.le, min_eq_right h2.le]
      linarith [hinf, hωl, hd δ₁ hap.le (le_max_left _ _), hd δ₂ hbp.le (le_max_right _ _)]
    have hsb (δ₁) : ωHat (a + b) - f δ₁ a ≤ ωHat b :=
      hpos hbp ▸ le_csInf (range_nonempty _) fun _ ⟨δ₂, h⟩ ↦ by
        rw [← h]; linarith [hpair δ₁ δ₂]
    have h1 : ωHat (a + b) - ωHat b ≤ ωHat a :=
      hpos hap ▸ le_csInf (range_nonempty _) fun _ ⟨δ₁, h⟩ ↦ by
        rw [← h]; linarith [hsb δ₁]
    linarith
  have htend : Tendsto ωHat (𝓝[≥] 0) (𝓝 0) := Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ by
    obtain ⟨η, hηp, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω_tend (ε / 2) (half_pos hε)
    let δ₀ := min (η / 2) 1; have hδ₀ : 0 < δ₀ := lt_min (half_pos hηp) zero_lt_one
    have hωδ₀ : ω_F δ₀ < ε / 2 := by
      have h1 := hη (mem_Ici.mpr hδ₀.le) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀]
        exact (min_le_left (η / 2) 1).trans_lt (half_lt_self hηp))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hω_nn δ₀ hδ₀.le)] at h1
    refine ⟨δ₀ * ε / (4 * C_F), by positivity, fun t ht htd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbd t).1]
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htp
    · simpa [h0] using hε
    rw [Real.dist_eq, sub_zero, abs_of_pos htp] at htd
    have hlin : (2 * C_F / δ₀) * t < ε / 2 :=
      (mul_lt_mul_of_pos_left htd (by positivity)).trans_eq (by field_simp; ring)
    linarith [(hpos htp ▸ csInf_le (hbb htp.le) ⟨⟨δ₀, hδ₀⟩, rfl⟩).trans (min_le_right _ _)]
  exact ⟨isUniformModulus_iff.mpr ⟨h0, fun t _ ↦ (hbd t).1, fun a _ b _ ↦ hmono a b, htend⟩,
    hbd, hdom, hmono, hsub⟩

/-- Global modulus-preserving extension of `u : ThinVec N → ℝ` from `K` clamped to `[a, b]`. -/
theorem exists_modulus_extension_with_bound {N : ℕ} {K : Set (ThinVec N)} {a b C_F : ℝ}
    (hab : a ≤ b) (_hba : b - a ≤ 2 * C_F) (hCF : 0 < C_F) {ω_F : ℝ → ℝ}
    (hω : IsUniformModulus ω_F) {u : ThinVec N → ℝ} (hbdd : ∀ z ∈ K, u z ∈ Icc a b)
    (hmod : ∀ z ∈ K, ∀ z' ∈ K, |u z - u z'| ≤ ω_F ‖z - z'‖) :
    let ωHat := uniformModulusMajorant C_F ω_F
    ∃ uExt : ThinVec N → ℝ, EqOn uExt u K ∧ (∀ z, uExt z ∈ Icc a b) ∧
      (∀ z z', |uExt z - uExt z'| ≤ ωHat ‖z - z'‖) ∧ Continuous uExt := by
  intro ωHat; obtain ⟨hωHat, hωHat_b, hωHat_dom, hωHat_mono, hωHat_sub⟩ :=
    exists_uniformModulus_concave_majorant hCF hω
  obtain ⟨-, -, -, hωHat_tend⟩ := isUniformModulus_iff.mp hωHat
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨fun _ ↦ a, fun _ hx ↦ hx.elim, fun _ ↦ left_mem_Icc.mpr hab,
      fun z z' ↦ by simpa only [sub_self, abs_zero] using (hωHat_b ‖z - z'‖).1, continuous_const⟩
  let S (z : ThinVec N) := { r | ∃ y ∈ K, r = u y - ωHat ‖z - y‖ }; let g z := sSup (S z)
  have hS_ne (z) : (S z).Nonempty := ⟨_, y₀, hy₀, rfl⟩
  have hS_bdd (z) : BddAbove (S z) :=
    ⟨b, fun _ ⟨y, hy, h⟩ ↦ by linarith [h, (hbdd y hy).2, (hωHat_b ‖z - y‖).1]⟩
  have hg_eq : EqOn g u K := fun z hz ↦ le_antisymm (csSup_le (hS_ne z) fun _ ⟨y, hy, h⟩ ↦ by
    have h1 := (le_min (abs_le.mpr ⟨by linarith [(hbdd y hy).1, (hbdd z hz).2],
      by linarith [(hbdd y hy).2, (hbdd z hz).1]⟩) (hmod y hy z hz)).trans
      (hωHat_dom ‖y - z‖ (norm_nonneg _))
    rw [norm_sub_rev] at h1; linarith [h, (abs_le.mp h1).2]) (le_csSup (hS_bdd z) ⟨z, hz, by
      simp [ωHat]⟩)
  have hg_mod (z z') : |g z - g z'| ≤ ωHat ‖z - z'‖ :=
    have hle (x x' : ThinVec N) : g x' - g x ≤ ωHat ‖x - x'‖ := sub_le_iff_le_add.mpr
      (csSup_le (hS_ne x') fun _ ⟨y, hy, h⟩ ↦ by linarith [h, le_csSup (hS_bdd x) ⟨y, hy, rfl⟩,
        (hωHat_mono _ _ (norm_sub_le_norm_sub_add_norm_sub x x' y)).trans (hωHat_sub ‖x - x'‖
          (norm_nonneg _) ‖x' - y‖ (norm_nonneg _))])
    abs_sub_le_iff.mpr ⟨by rw [norm_sub_rev]; exact hle z' z, hle z z'⟩
  let uExt (z : ThinVec N) : ℝ := (Set.projIcc a b hab (g z) : ℝ)
  have huExt_mod (z z') : |uExt z - uExt z'| ≤ ωHat ‖z - z'‖ := by
    have hd := (LipschitzWith.projIcc hab).dist_le_mul (g z) (g z')
    have hd' : |uExt z - uExt z'| ≤ |g z - g z'| := by
      simpa only [uExt, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using hd
    exact hd'.trans (hg_mod z z')
  refine ⟨uExt, fun z hz ↦ by simp only [uExt, hg_eq hz, Set.projIcc_of_mem hab (hbdd z hz)],
    fun z ↦ (Set.projIcc a b hab (g z)).property, huExt_mod, Metric.continuous_iff.mpr
    fun z ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hωδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hωHat_tend ε hε
  exact ⟨δ, hδ, fun z' hz' ↦ (huExt_mod z' z).trans_lt (by
    have h1 := hωδ (mem_Ici.mpr (norm_nonneg (z' - z)))
      (by simpa [Real.dist_eq, dist_eq_norm] using hz')
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hωHat_b ‖z' - z‖).1] at h1)⟩

private lemma matrix_norm_le_of_entry_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) : ‖A‖ ≤ Real.sqrt ((m * n : ℕ) : ℝ) * B := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hle : ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) ≤ ↑(m * n) * B ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2)
      |>.trans_eq (by simp : ∑ _ : Fin n, B ^ 2 = (n : ℝ) * B ^ 2)).trans_eq (by
        simp [Finset.sum_const, nsmul_eq_mul]; ring)
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (by rw [Nat.cast_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hB])
private lemma piLp_norm_le_of_entry_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ j, |v.ofLp j| ≤ B) : ‖v‖ ≤ Real.sqrt ((n : ℕ) : ℝ) * B := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hB, ← Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_le_sqrt_iff (by positivity), EuclideanSpace.norm_sq_eq]
  exact (Finset.sum_le_sum fun j _ ↦ Real.norm_eq_abs _ ▸
    pow_le_pow_left₀ (abs_nonneg _) (hv j) 2).trans_eq (by simp)
private lemma isBellmanIsaacsRegular_univ_of {N k : ℕ} {L M : Type*}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ} {C : ℝ} (hC : 0 < C)
    {ω : ℝ → ℝ} (hω : IsUniformModulus ω)
    (hc : ∀ l m, Continuous (σ l m) ∧ Continuous (b l m) ∧ Continuous (c l m) ∧
      Continuous (f l m))
    (hb : ∀ z l m, ‖σ l m z‖ ≤ C ∧ ‖b l m z‖ ≤ C ∧ |c l m z| ≤ C ∧ |f l m z| ≤ C ∧ 0 ≤ c l m z)
    (hl : ∀ z z' l m, ‖σ l m z - σ l m z'‖ ≤ C * ‖z - z'‖ ∧ ‖b l m z - b l m z'‖ ≤ C *
      ‖z - z'‖ ∧ |c l m z - c l m z'| ≤ ω ‖z - z'‖ ∧ |f l m z - f l m z'| ≤ ω ‖z - z'‖)
    (Ω' : Set (SpatialVec N)) : IsBellmanIsaacsRegular Ω' σ b c f C ω ∧ IsCoeffNonneg Ω' c :=
  ⟨isBellmanIsaacsRegular_iff.mpr ⟨hC, hω, fun l m ↦ ⟨(hc l m).1.continuousOn,
    (hc l m).2.1.continuousOn, (hc l m).2.2.1.continuousOn, (hc l m).2.2.2.continuousOn⟩,
    fun z _ l m ↦ ⟨(hb z l m).1, (hb z l m).2.1, (hb z l m).2.2.1, (hb z l m).2.2.2.1⟩,
    fun z _ z' _ l m ↦ hl z z' l m⟩, isCoeffNonneg_iff.mpr fun z _ l m ↦ (hb z l m).2.2.2.2⟩

/-- Global extension of regular nonnegative Bellman–Isaacs coefficients `(σ, b, c, f)` from
`thinProd (closure Ω) (Icc (-1) 1)` to all of `ThinVec N`. -/
theorem exists_bellmanIsaacs_extension {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hc : IsCoeffNonneg Ω c) :
    ∃ (σExt : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
      (bExt : L → M → ThinVec N → ThinVec N) (cExt fExt : L → M → ThinVec N → ℝ),
      ∃ C_F' > 0, ∃ ω_F' : ℝ → ℝ, IsUniformModulus ω_F' ∧
        (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M),
          σExt lam mu z = σ lam mu z ∧ bExt lam mu z = b lam mu z ∧
          cExt lam mu z = c lam mu z ∧ fExt lam mu z = f lam mu z) ∧
        (∀ (lam : L) (mu : M), Continuous (σExt lam mu) ∧ Continuous (bExt lam mu) ∧
          Continuous (cExt lam mu) ∧ Continuous (fExt lam mu)) ∧
        (∀ z (lam : L) (mu : M), ‖σExt lam mu z‖ ≤ C_F' ∧ ‖bExt lam mu z‖ ≤ C_F' ∧
          |cExt lam mu z| ≤ C_F' ∧ |fExt lam mu z| ≤ C_F' ∧ 0 ≤ cExt lam mu z) ∧
        (∀ z z' (lam : L) (mu : M),
          ‖σExt lam mu z - σExt lam mu z'‖ ≤ C_F' * ‖z - z'‖ ∧
          ‖bExt lam mu z - bExt lam mu z'‖ ≤ C_F' * ‖z - z'‖ ∧
          |cExt lam mu z - cExt lam mu z'| ≤ ω_F' ‖z - z'‖ ∧
          |fExt lam mu z - fExt lam mu z'| ≤ ω_F' ‖z - z'‖) ∧
        ∀ Ω' : Set (SpatialVec N),
          IsBellmanIsaacsRegular Ω' σExt bExt cExt fExt C_F' ω_F' ∧ IsCoeffNonneg Ω' cExt := by
  obtain ⟨hCF, hωF, -, hbdd_c, hlip_c⟩ := isBellmanIsaacsRegular_iff.mp hreg
  have hcnn := isCoeffNonneg_iff.mp hc; let K := thinProd (closure Ω) (Icc (-1 : ℝ) 1)
  obtain ⟨hω_F', -, -, -, -⟩ := exists_uniformModulus_concave_majorant hCF hωF
  let C_F' := Real.sqrt ((k * (N + 1) + (N + 1) + 1 : ℕ) : ℝ) * C_F
  have hCF' : 0 < C_F' := by positivity
  have hsq (m : ℕ) (hm : m ≤ k * (N + 1) + (N + 1) + 1) : Real.sqrt (m : ℝ) * C_F ≤ C_F' :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hm)) hCF.le
  have hb_ent (v : ThinVec N) (j : Fin (N + 1)) : |((thinSplitEquiv N).symm v).ofLp j| ≤ ‖v‖ :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((thinSplitEquiv N).symm v) j).trans_eq
      (LinearIsometryEquiv.norm_map _ _)
  choose σE hσE_eq hσE_b hσE_l using fun (lam : L) (mu : M) (i : Fin k) (j : Fin (N + 1)) ↦
    exists_lipschitz_extension_with_bound (K := K) hCF.le (fun z hz ↦ (Real.norm_eq_abs _ ▸
      Matrix.norm_apply_le_frobenius_norm (σ lam mu z) i j).trans (hbdd_c z hz lam mu).1)
      (fun z hz z' hz' ↦ (Real.norm_eq_abs _ ▸ Matrix.norm_apply_le_frobenius_norm
        (σ lam mu z - σ lam mu z') i j).trans (hlip_c z hz z' hz' lam mu).1)
  choose bE hbE_eq hbE_b hbE_l using fun (lam : L) (mu : M) (j : Fin (N + 1)) ↦
    exists_lipschitz_extension_with_bound (K := K) hCF.le
      (fun z hz ↦ (hb_ent (b lam mu z) j).trans (hbdd_c z hz lam mu).2.1)
      (fun z hz z' hz' ↦ by
        have h1 := hb_ent (b lam mu z - b lam mu z') j; rw [map_sub, PiLp.sub_apply] at h1
        exact h1.trans (hlip_c z hz z' hz' lam mu).2.1)
  choose cExt hcE_eq hcE_b hcE_m hcE_c using fun (lam : L) (mu : M) ↦
    exists_modulus_extension_with_bound (K := K) hCF.le (by linarith) hCF hωF
      (fun z hz ↦ ⟨hcnn z hz lam mu, (abs_le.mp (hbdd_c z hz lam mu).2.2.1).2⟩)
      (fun z hz z' hz' ↦ (hlip_c z hz z' hz' lam mu).2.2.1)
  choose fExt hfE_eq hfE_b hfE_m hfE_c using fun (lam : L) (mu : M) ↦
    exists_modulus_extension_with_bound (K := K) (by linarith) (by linarith) hCF hωF
      (fun z hz ↦ abs_le.mp (hbdd_c z hz lam mu).2.2.2)
      (fun z hz z' hz' ↦ (hlip_c z hz z' hz' lam mu).2.2.2)
  let σExt (lam : L) (mu : M) (z : ThinVec N) := Matrix.of fun i j ↦ σE lam mu i j z
  let bExt (lam : L) (mu : M) (z : ThinVec N) :=
    thinSplitEquiv N (WithLp.toLp 2 fun j ↦ bE lam mu j z)
  have hσ_l (lam mu z z') : ‖σExt lam mu z - σExt lam mu z'‖ ≤ C_F' * ‖z - z'‖ :=
    (matrix_norm_le_of_entry_le _ (by positivity) fun i j ↦ hσE_l lam mu i j z z').trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hsq _ (by omega)) (norm_nonneg _))
  have hb_l (lam mu z z') : ‖bExt lam mu z - bExt lam mu z'‖ ≤ C_F' * ‖z - z'‖ := by
    rw [show bExt lam mu z - bExt lam mu z' = thinSplitEquiv N (WithLp.toLp 2 fun j ↦
      bE lam mu j z - bE lam mu j z') from by dsimp [bExt]; rw [← map_sub]; rfl,
      LinearIsometryEquiv.norm_map]
    exact (piLp_norm_le_of_entry_le _ (by positivity) fun j ↦ hbE_l lam mu j z z').trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hsq _ (by omega)) (norm_nonneg _))
  have hbd (z lam mu) : ‖σExt lam mu z‖ ≤ C_F' ∧ ‖bExt lam mu z‖ ≤ C_F' ∧
      |cExt lam mu z| ≤ C_F' ∧ |fExt lam mu z| ≤ C_F' ∧ 0 ≤ cExt lam mu z :=
    ⟨(matrix_norm_le_of_entry_le _ hCF.le fun i j ↦ hσE_b lam mu i j z).trans
        (hsq (k * (N + 1)) (by omega)), (thinSplitEquiv N).norm_map _ ▸
      (piLp_norm_le_of_entry_le _ hCF.le fun j ↦ hbE_b lam mu j z).trans (hsq (N + 1) (by omega)),
      (abs_le.mpr ⟨by linarith [(hcE_b lam mu z).1], (hcE_b lam mu z).2⟩).trans
        (by simpa using hsq 1 (by omega)),
      (abs_le.mpr (hfE_b lam mu z)).trans (by simpa using hsq 1 (by omega)), (hcE_b lam mu z).1⟩
  have hcont (lam mu) := And.intro (continuous_of_lip hCF'.le (hσ_l lam mu))
    (And.intro (continuous_of_lip hCF'.le (hb_l lam mu)) (And.intro (hcE_c lam mu) (hfE_c lam mu)))
  have hlip (z z' lam mu) := And.intro (hσ_l lam mu z z') (And.intro (hb_l lam mu z z')
    (And.intro (hcE_m lam mu z z') (hfE_m lam mu z z')))
  refine ⟨σExt, bExt, cExt, fExt, C_F', hCF', uniformModulusMajorant C_F ω_F, hω_F',
    fun z hz lam mu ↦ ⟨Matrix.ext fun i j ↦ hσE_eq lam mu i j hz, by
      dsimp [bExt]; rw [show (WithLp.toLp 2 fun j ↦ bE lam mu j z) = (thinSplitEquiv N).symm
        (b lam mu z) from WithLp.ofLp_injective 2 (funext fun j ↦ hbE_eq lam mu j hz),
        LinearIsometryEquiv.apply_symm_apply], hcE_eq lam mu hz, hfE_eq lam mu hz⟩,
    hcont, hbd, hlip, isBellmanIsaacsRegular_univ_of hCF' hω_F' hcont hbd hlip⟩

private lemma exists_tietze_extension_real {X : Type*} [MetricSpace X] {K : Set X}
    (hK_cl : IsClosed K) (hK : IsCompact K) {u : X → ℝ} (hu : ContinuousOn u K) :
    ∃ uExt : X → ℝ, Continuous uExt ∧ EqOn uExt u K ∧ ∃ M ≥ 0, ∀ x, |uExt x| ≤ M := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, _, hres⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.mkOfCompact ⟨fun x : K ↦ u x.1,
      continuousOn_iff_continuous_domRestrict.mp hu⟩) hK_cl
  exact ⟨g, g.continuous, fun x hx ↦ congrArg (fun φ : K →ᵇ ℝ ↦ φ ⟨x, hx⟩) hres,
    ‖g‖, norm_nonneg g, fun x ↦ Real.norm_eq_abs _ ▸ g.norm_coe_le_norm x⟩
private lemma exists_tietze_extension_spatial {N : ℕ} {X : Type*} [MetricSpace X] {K : Set X}
    (hK_cl : IsClosed K) (hK : IsCompact K) {u : X → SpatialVec N} (hu : ContinuousOn u K) :
    ∃ uExt : X → SpatialVec N, Continuous uExt ∧ EqOn uExt u K ∧ ∃ M ≥ 0, ∀ x, ‖uExt x‖ ≤ M := by
  choose g hg_c hg_eq M _ hMb using fun i : Fin N ↦ exists_tietze_extension_real hK_cl hK
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).continuousOn.comp hu (mapsTo_univ _ _))
  refine ⟨fun x ↦ WithLp.toLp 2 fun i ↦ g i x, (PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).comp
    (continuous_pi hg_c), fun x hx ↦ WithLp.ofLp_injective 2 (funext fun i ↦ hg_eq i hx),
    Real.sqrt (∑ i : Fin N, M i ^ 2), Real.sqrt_nonneg _, fun x ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_sqrt_iff (by positivity),
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ Real.norm_eq_abs _ ▸
    pow_le_pow_left₀ (abs_nonneg _) (hMb i x) 2

private lemma exists_asymp_diffQuot_ext {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (SpatialVec N)}
    (htietze : ∀ u : ThinVec N → F, ContinuousOn u (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) →
      ∃ uExt : ThinVec N → F, Continuous uExt ∧
        EqOn uExt u (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧ ∃ M ≥ 0, ∀ z, ‖uExt z‖ ≤ M)
    {g : ThinVec N → F} {g₀ g₀Ext k : SpatialVec N → F}
    (hg : ContinuousOn g (thinProd (closure Ω) (Icc (-1 : ℝ) 1)))
    (hg₀ : ContinuousOn g₀ (closure Ω)) (hg₀Ext : Continuous g₀Ext)
    (hg₀_eq : ∀ x ∈ closure Ω, g₀Ext x = g₀ x) (hk : ContinuousOn k (closure Ω))
    (hzero : ∀ x ∈ closure Ω, g (rowVecToThin x 0) = g₀ x)
    (hexp : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1, |y| < δ →
      ‖g (rowVecToThin x y) - (g₀ x + y • k x)‖ ≤ ε * |y|) :
    ∃ gExt : ThinVec N → F, Continuous gExt ∧
      EqOn gExt g (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ∃ C ≥ 0, ∀ x y, ‖gExt (rowVecToThin x y) - g₀Ext x‖ ≤ C * |y| := by
  let Lfst := WithLp.fstL 2 ℝ (SpatialVec N) ℝ; let Lsnd := WithLp.sndL 2 ℝ (SpatialVec N) ℝ
  let q : ThinVec N → F := fun z ↦ if z.snd = 0 then k z.fst else z.snd⁻¹ • (g z - g₀ z.fst)
  have hqc : ContinuousOn q (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) := fun z₀ hz₀ ↦ by
    by_cases hy0 : z₀.snd = 0
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := hexp (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp
        (hk z₀.fst (mem_thinProd_iff.mp hz₀).1) (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hdz ↦ ?_⟩
      have hzm := mem_thinProd_iff.mp hz; rw [dist_eq_norm] at hdz
      have hkd : ‖k z.fst - k z₀.fst‖ < ε / 2 := dist_eq_norm (k z.fst) (k z₀.fst) ▸ h2 hzm.1
        (by rw [dist_eq_norm]; exact (show ‖z.fst - z₀.fst‖ ≤ ‖z - z₀‖ by
          simpa using norm_fst_le_thinVec (z - z₀)).trans_lt (hdz.trans_le (min_le_right _ _)))
      have hqk : ‖q z - k z.fst‖ ≤ ε / 2 := by
        by_cases hzy : z.snd = 0
        · simp only [q, hzy, ↓reduceIte, sub_self, norm_zero]; exact (half_pos hε).le
        · have hs : |z.snd| < δ₁ := by simpa [hy0] using
            (abs_snd_le_thinVec (z - z₀)).trans_lt (hdz.trans_le (min_le_left _ _))
          have hrem := h1 z.fst hzm.1 z.snd hzm.2 hs; rw [rowVecToThin_fst_snd] at hrem
          rw [show q z - k z.fst = z.snd⁻¹ • (g z - (g₀ z.fst + z.snd • k z.fst)) by
            simp only [q, hzy, ↓reduceIte, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hzy,
              one_smul]; abel, norm_smul, Real.norm_eq_abs, abs_inv]
          exact (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_eq (by field_simp)
      rw [dist_eq_norm, show q z₀ = k z₀.fst by simp [q, hy0]]
      linarith [norm_sub_le_norm_sub_add_norm_sub (q z) (k z.fst) (k z₀.fst)]
    · refine ((Lsnd.continuous.continuousWithinAt.inv₀ hy0).smul ((hg z₀ hz₀).sub
        ((hg₀ z₀.fst (mem_thinProd_iff.mp hz₀).1).comp Lfst.continuous.continuousWithinAt
          fun _ hz ↦ (mem_thinProd_iff.mp hz).1))).congr_of_eventuallyEq (EventuallyEq.symm ?_)
        (by simp [q, hy0, Lsnd, WithLp.sndL_apply])
      filter_upwards [nhdsWithin_le_nhds ((isOpen_ne.preimage Lsnd.continuous).mem_nhds hy0)]
        with z (hz : z.snd ≠ 0); simp [q, hz, Lsnd, WithLp.sndL_apply]
  obtain ⟨qExt, hqExt_c, hqExt_eq, C, hC, hq_b⟩ := htietze q hqc
  refine ⟨fun z ↦ g₀Ext z.fst + z.snd • qExt z, (hg₀Ext.comp Lfst.continuous).add
    (Lsnd.continuous.smul hqExt_c), fun z hz ↦ ?_, C, hC, fun x y ↦ ?_⟩
  · have hzf := (mem_thinProd_iff.mp hz).1; dsimp only
    rw [hg₀_eq z.fst hzf, hqExt_eq hz]; dsimp only [q]; split_ifs with hy0
    · rw [hy0, zero_smul, add_zero, ← hzero z.fst hzf,
        thinVec_ext (rowVecToThin_fst _ _) (by rw [rowVecToThin_snd, hy0])]
    · rw [smul_smul, mul_inv_cancel₀ hy0, one_smul, add_sub_cancel]
  · dsimp only
    rw [rowVecToThin_fst, rowVecToThin_snd, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hq_b (rowVecToThin x y)) (abs_nonneg y)

/-- Global extensions of the boundary data `(β, γ±, β±, γ₀, β₀, k±, l±)` to all of `ℝ^N` and
`ThinVec N`, preserving `C^2`/`C^1` regularity near `closure Ω`, uniform bounds, `γ_2^± = ±1`, and
global `O(|y|)` asymptotic bounds around `±γ₀Ext` and `±β₀Ext`. -/
theorem exists_boundaryData_extension {N : ℕ} {Ω : Set (SpatialVec N)}
    (hΩ : Bornology.IsBounded Ω) {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus) :
    ∃ (βExt : ThinVec N → ℝ) (γPlusExt γMinusExt : ThinVec N → ThinVec N)
      (βPlusExt βMinusExt : ThinVec N → ℝ) (γ₀Ext : SpatialVec N → SpatialVec N)
      (β₀Ext : SpatialVec N → ℝ) (kPlusExt kMinusExt : SpatialVec N → SpatialVec N)
      (lPlusExt lMinusExt : SpatialVec N → ℝ),
      (∃ V : Set (SpatialVec N), IsOpen V ∧ closure Ω ⊆ V ∧ ∀ x ∈ V,
        γ₀Ext x = γ₀ x ∧ β₀Ext x = β₀ x ∧ kPlusExt x = kPlus x ∧ kMinusExt x = kMinus x) ∧
      ContDiff ℝ 2 γ₀Ext ∧ ContDiff ℝ 2 β₀Ext ∧ ContDiff ℝ 1 kPlusExt ∧
      ContDiff ℝ 1 kMinusExt ∧
      (∃ M₀ ≥ 0, ∀ x, ‖γ₀Ext x‖ ≤ M₀ ∧ ‖fderiv ℝ γ₀Ext x‖ ≤ M₀ ∧
        ‖fderiv ℝ (fderiv ℝ γ₀Ext) x‖ ≤ M₀ ∧ |β₀Ext x| ≤ M₀ ∧ ‖fderiv ℝ β₀Ext x‖ ≤ M₀ ∧
        ‖fderiv ℝ (fderiv ℝ β₀Ext) x‖ ≤ M₀ ∧ ‖kPlusExt x‖ ≤ M₀ ∧
        ‖fderiv ℝ kPlusExt x‖ ≤ M₀ ∧ ‖kMinusExt x‖ ≤ M₀ ∧ ‖fderiv ℝ kMinusExt x‖ ≤ M₀) ∧
      Continuous βExt ∧ (∃ M_β ≥ 0, ∀ z, |βExt z| ≤ M_β) ∧
      Continuous γPlusExt ∧ Continuous γMinusExt ∧ Continuous βPlusExt ∧ Continuous βMinusExt ∧
      Continuous lPlusExt ∧ Continuous lMinusExt ∧
      (∀ x ∈ closure Ω, lPlusExt x = lPlus x ∧ lMinusExt x = lMinus x) ∧
      (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1),
        βExt z = β z ∧ γPlusExt z = γPlus z ∧ γMinusExt z = γMinus z ∧
        βPlusExt z = βPlus z ∧ βMinusExt z = βMinus z) ∧
      (∀ z, (γPlusExt z).snd = 1 ∧ (γMinusExt z).snd = -1) ∧
      (∃ C_γ C_β : ℝ, 0 ≤ C_γ ∧ 0 ≤ C_β ∧ ∀ x : SpatialVec N, ∀ y : ℝ,
        ‖(γPlusExt (rowVecToThin x y)).fst - γ₀Ext x‖ ≤ C_γ * |y| ∧
        ‖(γMinusExt (rowVecToThin x y)).fst + γ₀Ext x‖ ≤ C_γ * |y| ∧
        |βPlusExt (rowVecToThin x y) - β₀Ext x| ≤ C_β * |y| ∧
        |βMinusExt (rowVecToThin x y) + β₀Ext x| ≤ C_β * |y|) := by
  obtain ⟨hβ_c, hγP_c, hγM_c, hβP_c, hβM_c, hγ_snd, hγ₀_cd, hβ₀_cd, hkP_cd, hkM_cd,
    hlP_c, hlM_c, hexp⟩ := isBoundaryRegularity_iff.mp hbdy
  have hh7 := h6_implies_h7 hbdy
  obtain ⟨γ₀Ext, hγ₀Ext_cd, ⟨V1, hV1, hKV1, hγ₀Ext_eq⟩, M1, _, hM1₀, hM1₁, hM1₂⟩ :=
    exists_contDiff_extension_with_bounds hΩ hγ₀_cd
  obtain ⟨β₀Ext, hβ₀Ext_cd, ⟨V2, hV2, hKV2, hβ₀Ext_eq⟩, M2, _, hM2₀, hM2₁, hM2₂⟩ :=
    exists_contDiff_extension_with_bounds hΩ hβ₀_cd
  obtain ⟨kPlusExt, hkPExt_cd, ⟨V3, hV3, hKV3, hkPExt_eq⟩, M3, _, hM3₀, hM3₁⟩ :=
    exists_contDiff_one_extension_with_bounds hΩ hkP_cd
  obtain ⟨kMinusExt, hkMExt_cd, ⟨V4, hV4, hKV4, hkMExt_eq⟩, M4, _, hM4₀, hM4₁⟩ :=
    exists_contDiff_one_extension_with_bounds hΩ hkM_cd
  have hS_cl := isClosed_thinProd hΩ.isCompact_closure.isClosed (isClosed_Icc (a := -1) (b := 1))
  have hS_cp := isCompact_thinProd hΩ.isCompact_closure (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  obtain ⟨βExt, hβExt_c, hβExt_eq, M_β, hMβ_nn, hMβ_b⟩ :=
    exists_tietze_extension_real hS_cl hS_cp hβ_c
  obtain ⟨lPlusExt, hlPExt_c, hlPExt_eq, _⟩ :=
    exists_tietze_extension_real isClosed_closure hΩ.isCompact_closure hlP_c
  obtain ⟨lMinusExt, hlMExt_c, hlMExt_eq, _⟩ :=
    exists_tietze_extension_real isClosed_closure hΩ.isCompact_closure hlM_c
  have hfstL := (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous
  obtain ⟨γPF, hγPF_c, hγPF_eq, Cγ1, hCγ1, hγPF_b⟩ := exists_asymp_diffQuot_ext
    (fun _ hu ↦ exists_tietze_extension_spatial (N := N) (X := ThinVec N) hS_cl hS_cp hu)
    (hfstL.continuousOn.comp hγP_c (mapsTo_univ _ _)) hγ₀_cd.continuousOn hγ₀Ext_cd.continuous
    (fun x hx ↦ hγ₀Ext_eq x (hKV1 hx)) hkP_cd.continuousOn (fun x hx ↦ (hh7 x hx).2.2.1)
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hexp ε hε; ⟨δ, hδ, fun x hx y hy hd ↦ (h x hx y hy hd).1⟩
  obtain ⟨γMF, hγMF_c, hγMF_eq, Cγ2, _, hγMF_b⟩ := exists_asymp_diffQuot_ext
    (fun _ hu ↦ exists_tietze_extension_spatial (N := N) (X := ThinVec N) hS_cl hS_cp hu)
    (g₀ := -γ₀) (g₀Ext := -γ₀Ext) (hfstL.continuousOn.comp hγM_c (mapsTo_univ _ _))
    hγ₀_cd.continuousOn.neg hγ₀Ext_cd.continuous.neg
    (fun x hx ↦ congrArg Neg.neg (hγ₀Ext_eq x (hKV1 hx))) hkM_cd.continuousOn
    (fun x hx ↦ (hh7 x hx).2.2.2)
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hexp ε hε; ⟨δ, hδ, fun x hx y hy hd ↦ (h x hx y hy hd).2.1⟩
  obtain ⟨βPlusExt, hβP_c', hβP_eq, Cβ1, hCβ1, hβP_b⟩ := exists_asymp_diffQuot_ext
    (fun _ hu ↦ exists_tietze_extension_real (X := ThinVec N) hS_cl hS_cp hu) hβP_c
    hβ₀_cd.continuousOn hβ₀Ext_cd.continuous (fun x hx ↦ hβ₀Ext_eq x (hKV2 hx)) hlP_c
    (fun x hx ↦ (hh7 x hx).1)
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hexp ε hε; ⟨δ, hδ, fun x hx y hy hd ↦ (h x hx y hy hd).2.2.1⟩
  obtain ⟨βMinusExt, hβM_c', hβM_eq, Cβ2, _, hβM_b⟩ := exists_asymp_diffQuot_ext
    (fun _ hu ↦ exists_tietze_extension_real (X := ThinVec N) hS_cl hS_cp hu) (g₀ := -β₀)
    (g₀Ext := -β₀Ext) hβM_c hβ₀_cd.continuousOn.neg hβ₀Ext_cd.continuous.neg
    (fun x hx ↦ congrArg Neg.neg (hβ₀Ext_eq x (hKV2 hx))) hlM_c (fun x hx ↦ (hh7 x hx).2.1)
    fun ε hε ↦ let ⟨δ, hδ, h⟩ := hexp ε hε; ⟨δ, hδ, fun x hx y hy hd ↦ (h x hx y hy hd).2.2.2⟩
  let M₀ := max (max M1 M2) (max M3 M4)
  have h1 : M1 ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : M2 ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : M3 ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : M4 ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨βExt, fun z ↦ rowVecToThin (γPF z) 1, fun z ↦ rowVecToThin (γMF z) (-1), βPlusExt,
    βMinusExt, γ₀Ext, β₀Ext, kPlusExt, kMinusExt, lPlusExt, lMinusExt,
    ⟨V1 ∩ (V2 ∩ (V3 ∩ V4)), hV1.inter (hV2.inter (hV3.inter hV4)),
      fun x hx ↦ ⟨hKV1 hx, hKV2 hx, hKV3 hx, hKV4 hx⟩, fun x hx ↦ ⟨hγ₀Ext_eq x hx.1,
        hβ₀Ext_eq x hx.2.1, hkPExt_eq x hx.2.2.1, hkMExt_eq x hx.2.2.2⟩⟩,
    hγ₀Ext_cd, hβ₀Ext_cd, hkPExt_cd, hkMExt_cd,
    ⟨M₀, by positivity, fun x ↦ ⟨(hM1₀ x).trans h1, (hM1₁ x).trans h1, (hM1₂ x).trans h1,
      (Real.norm_eq_abs _ ▸ hM2₀ x).trans h2, (hM2₁ x).trans h2, (hM2₂ x).trans h2,
      (hM3₀ x).trans h3, (hM3₁ x).trans h3, (hM4₀ x).trans h4, (hM4₁ x).trans h4⟩⟩,
    hβExt_c, ⟨M_β, hMβ_nn, hMβ_b⟩, continuous_rowVecToThin.comp (hγPF_c.prodMk continuous_const),
    continuous_rowVecToThin.comp (hγMF_c.prodMk continuous_const), hβP_c', hβM_c', hlPExt_c,
    hlMExt_c, fun x hx ↦ ⟨hlPExt_eq hx, hlMExt_eq hx⟩, fun z hz ↦ ⟨hβExt_eq hz,
      thinVec_ext (by simp [hγPF_eq hz]) (by simp [(hγ_snd z hz).1]),
      thinVec_ext (by simp [hγMF_eq hz]) (by simp [(hγ_snd z hz).2]), hβP_eq hz, hβM_eq hz⟩,
    fun z ↦ ⟨rowVecToThin_snd _ _, rowVecToThin_snd _ _⟩, max Cγ1 Cγ2, max Cβ1 Cβ2,
    hCγ1.trans (le_max_left _ _), hCβ1.trans (le_max_left _ _), fun x y ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rowVecToThin_fst]
    exact (hγPF_b x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · rw [rowVecToThin_fst, ← sub_neg_eq_add]
    exact (hγMF_b x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · rw [← Real.norm_eq_abs]
    exact (hβP_b x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · rw [← Real.norm_eq_abs, ← sub_neg_eq_add]
    exact (hβM_b x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Extends the global ellipticity potential `s` to a bounded `C^2` function `sExt` on `ℝ^N` and
produces open `U_ell ⊇ closure Ω` with `IsGlobalEllipticWith Ωhat σ γ₀Ext sExt` for
`closure Ωhat ⊆ U_ell`. -/
theorem exists_isGlobalEllipticWith_nhds {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    (hΩ : Bornology.IsBounded Ω) {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {C_F : ℝ} (hCF : 0 < C_F) (hσ_bdd : ∀ x lam mu, ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    (hσ_lip : ∀ x x' lam mu,
      ‖σ lam mu (rowVecToThin x 0) - σ lam mu (rowVecToThin x' 0)‖ ≤ C_F * ‖x - x'‖)
    {γ₀ γ₀Ext : SpatialVec N → SpatialVec N} (hγ₀_cd : ContDiff ℝ 2 γ₀Ext)
    (hγ₀_eq : ∃ V, IsOpen V ∧ closure Ω ⊆ V ∧ ∀ x ∈ V, γ₀Ext x = γ₀ x)
    {s : SpatialVec N → ℝ} (hglob : IsGlobalEllipticWith Ω σ γ₀ s) :
    ∃ sExt : SpatialVec N → ℝ, ContDiff ℝ 2 sExt ∧
      (∃ V_s, IsOpen V_s ∧ closure Ω ⊆ V_s ∧ ∀ x ∈ V_s, sExt x = s x) ∧
      (∃ M_s ≥ 0, ∀ x, |sExt x| ≤ M_s ∧ ‖fderiv ℝ sExt x‖ ≤ M_s ∧
        ‖fderiv ℝ (fderiv ℝ sExt) x‖ ≤ M_s) ∧
      ∃ U_ell : Set (SpatialVec N), IsOpen U_ell ∧ closure Ω ⊆ U_ell ∧
        ∀ Ωhat : Set (SpatialVec N), closure Ωhat ⊆ U_ell →
          IsGlobalEllipticWith Ωhat σ γ₀Ext sExt := by
  obtain ⟨hs_cd, hglob_pt⟩ := isGlobalEllipticWith_iff.mp hglob
  obtain ⟨sExt, hsExt_cd, ⟨V_s, hVs_open, hKVs, hsExt_eq⟩, M_s, hMs0, hMs₀, hMs₁, hMs₂⟩ :=
    exists_contDiff_extension_with_bounds hΩ hs_cd
  obtain ⟨V_γ, _, hKVγ, hγ₀Ext_eq⟩ := hγ₀_eq
  let v (x : SpatialVec N) :=
    (thinSplitEquiv N).symm (rowVecToThin (∇ sExt x) (-⟪∇ sExt x, γ₀Ext x⟫_ℝ))
  have hv_cont : Continuous v := (thinSplitEquiv N).symm.continuous.comp
    (continuous_rowVecToThin.comp ((hsExt_cd.continuous_gradient (by norm_num)).prodMk
      ((hsExt_cd.continuous_gradient (by norm_num)).inner hγ₀_cd.continuous).neg))
  let S x lam mu := Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0))
  have hopen_cover : ∀ x ∈ closure Ω, ∃ c₀ > 0, ∃ r > 0,
      ∀ y ∈ Metric.ball x r, ∀ (lam : L) (mu : M), c₀ ≤ ‖S y lam mu (v y)‖ := fun x hx ↦ by
    obtain ⟨c_x, hcx_pos, hcx⟩ := hglob_pt x hx
    have hv_eq : v x = (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ)) := by
      have hfd : fderiv ℝ sExt x = fderiv ℝ s x := Filter.EventuallyEq.fderiv_eq
        (Filter.eventually_of_mem (hVs_open.mem_nhds (hKVs hx)) hsExt_eq)
      dsimp only [v]; simp only [gradient, hfd, hγ₀Ext_eq x (hKVγ hx)]
    let c₀ : ℝ := c_x / (2 * C_F)
    have hpt (lam : L) (mu : M) : 2 * c₀ ≤ ‖S x lam mu (v x)‖ := by
      have h2 := (hv_eq.symm ▸ hcx lam mu).trans ((norm_transpose_mul_self_le
        (σ lam mu (rowVecToThin x 0)) (v x)).trans
        (mul_le_mul_of_nonneg_right (hσ_bdd x lam mu) (norm_nonneg _)))
      dsimp only [c₀, S] at h2 ⊢
      rwa [show 2 * (c_x / (2 * C_F)) = c_x / C_F by field_simp, div_le_iff₀' hCF]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hv_cont x (c₀ / (2 * C_F)) (by positivity)
    set P := ‖v x‖ + c₀ / (2 * C_F) + 1; have hP : 0 < P := by positivity
    refine ⟨c₀, by positivity, min δ (c₀ / (2 * C_F * P)), lt_min hδ_pos (by positivity),
      fun y hy lam mu ↦ ?_⟩
    have hyx : ‖y - x‖ < min δ (c₀ / (2 * C_F * P)) := by simpa [dist_eq_norm] using hy
    have hvy_vx : ‖v y - v x‖ < c₀ / (2 * C_F) :=
      dist_eq_norm (v y) (v x) ▸ hδ y (hyx.trans_le (min_le_left _ _))
    have hvy_le : ‖v y‖ ≤ P := by
      have h := norm_add_le (v y - v x) (v x); rw [sub_add_cancel] at h; linarith
    have h1 : ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0) -
        σ lam mu (rowVecToThin y 0)) (v y)‖ ≤ c₀ / 2 := (norm_toEuclideanLin_le _ _).trans
      (((mul_le_mul (norm_sub_rev (σ _ _ _) (σ _ _ _) ▸ hσ_lip y x lam mu) hvy_le
        (norm_nonneg _) (by positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hyx.trans_le (min_le_right _ _)).le hCF.le) hP.le)).trans_eq
        (by field_simp))
    have h2 : ‖S x lam mu (v x - v y)‖ ≤ c₀ / 2 := (norm_toEuclideanLin_le _ _).trans
      ((mul_le_mul (hσ_bdd x lam mu) (norm_sub_rev (v y) (v x) ▸ hvy_vx.le)
        (norm_nonneg _) hCF.le).trans_eq (by field_simp))
    have hdiff : ‖S x lam mu (v x) - S y lam mu (v y)‖ ≤ c₀ := by
      rw [show S x lam mu (v x) - S y lam mu (v y) = Matrix.toEuclideanLin
        (σ lam mu (rowVecToThin x 0) - σ lam mu (rowVecToThin y 0)) (v y) +
        S x lam mu (v x - v y) by simp only [S, map_sub, LinearMap.sub_apply]; abel]
      exact (norm_add_le _ _).trans (by linarith)
    linarith [hpt lam mu, norm_sub_norm_le (S x lam mu (v x)) (S y lam mu (v y))]
  choose! c_x hc_pos r_x hr_pos hball using hopen_cover
  obtain ⟨t, hts, hcov⟩ := hΩ.isCompact_closure.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r_x x)) (fun x hx ↦ Metric.ball_mem_nhds x (hr_pos x hx))
  refine ⟨sExt, hsExt_cd, ⟨V_s, hVs_open, hKVs, hsExt_eq⟩,
    ⟨M_s, hMs0, fun x ↦ ⟨Real.norm_eq_abs _ ▸ hMs₀ x, hMs₁ x, hMs₂ x⟩⟩,
    ⋃ x ∈ t, Metric.ball x (r_x x), isOpen_biUnion fun _ _ ↦ isOpen_ball, hcov,
    fun Ωhat hsub ↦ isGlobalEllipticWith_iff.mpr
      ⟨isContDiffOnClosure_of_contDiff hsExt_cd _, fun y hy ↦ ?_⟩⟩
  obtain ⟨x, hxt, hy_ball⟩ := mem_iUnion₂.mp (hsub hy)
  refine ⟨c_x x ^ 2 / (‖v y‖ + 1), div_pos (sq_pos_of_pos (hc_pos x (hts x hxt))) (by positivity),
    fun lam mu ↦ (div_le_iff₀ (by positivity : 0 < ‖v y‖ + 1)).mpr ((pow_le_pow_left₀
      (hc_pos x (hts x hxt)).le (hball x (hts x hxt) y hy_ball lam mu) 2).trans
      ((sq_norm_toEuclideanLin_le (σ lam mu (rowVecToThin y 0)) (v y)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))))⟩

end GlobalExtensions

end Papers.arxiv_2604_05578
