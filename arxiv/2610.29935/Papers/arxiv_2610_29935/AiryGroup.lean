module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.SobolevSpaces

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Periodic Airy Propagator and Quadratic KdV Nonlinearity

This module defines the periodic Airy propagator $S(t) = e^{-t \partial_x^3}$ and the quadratic
KdV nonlinearity $\partial_x(fg) \in H^{-3/2-\varepsilon}(\mathbb{T})$ on the periodic Sobolev
spaces of `Papers.arxiv_2610_29935.SobolevSpaces`:

* `airyPhase`, `airyGroupS`, `airyGroupReal`, `airyGroupRealZero` ($S(t) = e^{-t \partial_x^3}$),
  with unitarity, group law, commutation with Fourier projectors, and joint continuity on
  $\mathbb{R} \times H^s$.
* `discreteConv`, `kdvNonlin`, `kdvNonlinRealZero` ($\partial_x(fg)$), with the quantitative
  $L^2 \times L^2 \to H^{-3/2-\varepsilon}$ bound and continuity.

## Main declarations

* `Papers.arxiv_2610_29935.airyPhase`, `Papers.arxiv_2610_29935.airyGroupS`,
  `Papers.arxiv_2610_29935.airyGroupReal`, `Papers.arxiv_2610_29935.airyGroupRealZero`.
* `Papers.arxiv_2610_29935.discreteConv`, `Papers.arxiv_2610_29935.kdvNonlin`,
  `Papers.arxiv_2610_29935.kdvNonlinRealZero`,
  `Papers.arxiv_2610_29935.norm_kdvNonlin_le`,
  `Papers.arxiv_2610_29935.continuous_kdvNonlin_sq`.

## Source correspondence

* Section 2.1 and Section 5.2 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Periodic Airy Propagator $S(t) = e^{-t \partial_x^3}$ -/

/-- Periodic Airy phase factor $e^{i t n^3}$ on frequency $n \in \mathbb{Z}$. -/
def airyPhase (t : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((t * (n : ℝ) ^ 3 : ℝ) : ℂ))

theorem airyPhase_def (t : ℝ) (n : ℤ) :
    airyPhase t n = Complex.exp (Complex.I * ((t * (n : ℝ) ^ 3 : ℝ) : ℂ)) := by rfl

@[simp] theorem norm_airyPhase (t : ℝ) (n : ℤ) : ‖airyPhase t n‖ = 1 := by
  unfold airyPhase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem airyPhase_zero_time (n : ℤ) : airyPhase 0 n = 1 := by
  simp [airyPhase]

@[simp] theorem airyPhase_zero_freq (t : ℝ) : airyPhase t 0 = 1 := by
  simp [airyPhase]

theorem airyPhase_add_time (t₁ t₂ : ℝ) (n : ℤ) :
    airyPhase (t₁ + t₂) n = airyPhase t₁ n * airyPhase t₂ n := by
  unfold airyPhase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem airyPhase_neg_time (t : ℝ) (n : ℤ) :
    airyPhase (-t) n = star (airyPhase t n) := by
  unfold airyPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

theorem airyPhase_neg_freq (t : ℝ) (n : ℤ) :
    airyPhase t (-n) = star (airyPhase t n) := by
  unfold airyPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, neg_pow,
    show (-1 : ℝ) ^ 3 = -1 by norm_num]
  push_cast; ring

/-- The periodic Airy propagator $S(t) = e^{-t \partial_x^3}$ acting on `HSpace s` by multiplying
the $n$-th Fourier coefficient by $e^{i t n^3}$. -/
def airyGroupS (s t : ℝ) : HSpace s →L[ℂ] HSpace s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ airyPhase t n * f.coeff n,
          f.memℓp_weight_smul_coeff.mono' fun n ↦ by
            rw [norm_smul, norm_smul, norm_mul, norm_airyPhase, one_mul]⟩
      map_add' := fun f g ↦ TauCeti.CircleSobolev.ext (funext fun n ↦ by simp [mul_add])
      map_smul' := fun c f ↦ TauCeti.CircleSobolev.ext (funext fun n ↦ by
        simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }
    1 fun f ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun n ↦ ?_) (TauCeti.CircleSobolev.hasSum_norm_sq _)
        (TauCeti.CircleSobolev.hasSum_norm_sq f)
      simp [norm_airyPhase]

@[simp] theorem coeff_airyGroupS (s t : ℝ) (f : HSpace s) (n : ℤ) :
    (airyGroupS s t f).coeff n = airyPhase t n * f.coeff n := rfl

@[simp] theorem norm_airyGroupS (s t : ℝ) (f : HSpace s) : ‖airyGroupS s t f‖ = ‖f‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (TauCeti.CircleSobolev.hasSum_norm_sq (airyGroupS s t f)).unique ?_
  convert TauCeti.CircleSobolev.hasSum_norm_sq f using 2 with n
  simp [norm_airyPhase]

@[simp] theorem airyGroupS_zero (s : ℝ) (f : HSpace s) : airyGroupS s 0 f = f :=
  TauCeti.CircleSobolev.ext (funext fun n ↦ by simp)

theorem airyGroupS_add (s t₁ t₂ : ℝ) (f : HSpace s) :
    airyGroupS s (t₁ + t₂) f = airyGroupS s t₁ (airyGroupS s t₂ f) :=
  TauCeti.CircleSobolev.ext (funext fun n ↦ by
    simp only [coeff_airyGroupS, airyPhase_add_time]; ring)

theorem airyGroupS_dirichletProj (s t : ℝ) (N : ℕ) (f : HSpace s) :
    airyGroupS s t (dirichletProj s N f) = dirichletProj s N (airyGroupS s t f) := by
  apply TauCeti.CircleSobolev.ext; funext n
  simp only [coeff_airyGroupS, coeff_dirichletProj]
  split_ifs <;> simp

theorem continuous_airyGroupS_apply (s : ℝ) (f : HSpace s) :
    Continuous (fun t : ℝ ↦ airyGroupS s t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hsum : Summable (fun n : ℤ ↦
      4 * (TauCeti.CircleSobolev.weight (2 * s) n * ‖f.coeff n‖ ^ 2)) :=
    (TauCeti.CircleSobolev.hasSum_norm_sq f).summable.mul_left 4
  refine TauCeti.CircleSobolev.tendsto_of_tendsto_coeff hsum (fun n ↦ ?_)
    (Eventually.of_forall fun t n ↦ ?_)
  · have hc : Continuous (fun t : ℝ ↦ airyPhase t n * f.coeff n) := by
      unfold airyPhase; fun_prop
    exact hc.continuousAt.tendsto
  · rw [coeff_airyGroupS, coeff_airyGroupS, mul_pow,
      sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add, ← two_mul]
    have hle : ‖airyPhase t n * f.coeff n - airyPhase t₀ n * f.coeff n‖ ≤ 2 * ‖f.coeff n‖ := by
      calc ‖airyPhase t n * f.coeff n - airyPhase t₀ n * f.coeff n‖
          ≤ ‖airyPhase t n * f.coeff n‖ + ‖airyPhase t₀ n * f.coeff n‖ := norm_sub_le _ _
        _ = 2 * ‖f.coeff n‖ := by simp [norm_airyPhase]; ring
    have hsq : ‖airyPhase t n * f.coeff n - airyPhase t₀ n * f.coeff n‖ ^ 2 ≤
        4 * ‖f.coeff n‖ ^ 2 := by
      calc ‖airyPhase t n * f.coeff n - airyPhase t₀ n * f.coeff n‖ ^ 2
          ≤ (2 * ‖f.coeff n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 4 * ‖f.coeff n‖ ^ 2 := by ring
    have hw := TauCeti.CircleSobolev.weight_nonneg (2 * s) n
    nlinarith

/-- Joint continuity of $(t, f) \mapsto S(t) f$ on $\mathbb{R} \times H^s(\mathbb{T})$. -/
theorem continuous_airyGroupS_uncurry (s : ℝ) :
    Continuous (fun p : ℝ × HSpace s ↦ airyGroupS s p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, f₀⟩ ε hε
  obtain ⟨δ₁, hδ₁, hcont⟩ :=
    Metric.continuousAt_iff.1 (continuous_airyGroupS_apply s f₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun ⟨t, f⟩ hdist ↦ ?_⟩
  have ht : dist t t₀ < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hf : dist f f₀ < ε / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have h1 : dist (airyGroupS s t f) (airyGroupS s t f₀) = dist f f₀ := by
    rw [dist_eq_norm, ← map_sub, norm_airyGroupS, ← dist_eq_norm]
  calc dist (airyGroupS s t f) (airyGroupS s t₀ f₀)
      ≤ dist (airyGroupS s t f) (airyGroupS s t f₀) +
          dist (airyGroupS s t f₀) (airyGroupS s t₀ f₀) := dist_triangle _ _ _
    _ = dist f f₀ + dist (airyGroupS s t f₀) (airyGroupS s t₀ f₀) := by rw [h1]
    _ < ε / 2 + ε / 2 := add_lt_add hf (hcont ht)
    _ = ε := add_halves ε

/-- Periodic Airy propagator $S(t)$ on `RealHSpace s`. -/
def airyGroupReal (s t : ℝ) : RealHSpace s →L[ℝ] RealHSpace s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨airyGroupS s t f.toSob, fun n ↦ by
        simp only [coeff_airyGroupS, airyPhase_neg_freq, f.isReal n, star_mul']⟩
      map_add' := fun f g ↦ RealHSpace.ext (map_add (airyGroupS s t) f.toSob g.toSob)
      map_smul' := fun r f ↦ RealHSpace.ext (map_smul (airyGroupS s t) (r : ℂ) f.toSob) }
    1 fun f ↦ by
      rw [one_mul]
      change ‖airyGroupS s t f.toSob‖ ≤ ‖f.toSob‖
      rw [norm_airyGroupS]

@[simp] theorem coeff_airyGroupReal (s t : ℝ) (f : RealHSpace s) (n : ℤ) :
    (airyGroupReal s t f).coeff n = airyPhase t n * f.coeff n := rfl

@[simp] theorem norm_airyGroupReal (s t : ℝ) (f : RealHSpace s) :
    ‖airyGroupReal s t f‖ = ‖f‖ := norm_airyGroupS s t f.toSob

@[simp] theorem airyGroupReal_zero (s : ℝ) (f : RealHSpace s) : airyGroupReal s 0 f = f :=
  RealHSpace.ext (airyGroupS_zero s f.toSob)

theorem airyGroupReal_add (s t₁ t₂ : ℝ) (f : RealHSpace s) :
    airyGroupReal s (t₁ + t₂) f = airyGroupReal s t₁ (airyGroupReal s t₂ f) :=
  RealHSpace.ext (airyGroupS_add s t₁ t₂ f.toSob)

theorem continuous_airyGroupReal_apply (s : ℝ) (f : RealHSpace s) :
    Continuous (fun t : ℝ ↦ airyGroupReal s t f) :=
  RealHSpace.toSobₗᵢ.isometry.isUniformInducing.isInducing.continuous_iff.2
    (continuous_airyGroupS_apply s f.toSob)

theorem continuous_airyGroupReal_uncurry (s : ℝ) :
    Continuous (fun p : ℝ × RealHSpace s ↦ airyGroupReal s p.1 p.2) :=
  RealHSpace.toSobₗᵢ.isometry.isUniformInducing.isInducing.continuous_iff.2
    ((continuous_airyGroupS_uncurry s).comp
      (continuous_fst.prodMk (RealHSpace.toSobₗᵢ.continuous.comp continuous_snd)))

/-- Periodic Airy propagator $S(t)$ on the mean-zero real Sobolev space `RealHSpaceZero s`. -/
def airyGroupRealZero (s t : ℝ) : RealHSpaceZero s →L[ℝ] RealHSpaceZero s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨airyGroupReal s t f.1, by
        change (airyGroupReal s t f.1).coeff 0 = 0
        rw [coeff_airyGroupReal, f.2, mul_zero]⟩
      map_add' := fun f g ↦ Subtype.ext (map_add (airyGroupReal s t) f.1 g.1)
      map_smul' := fun r f ↦ Subtype.ext (map_smul (airyGroupReal s t) r f.1) }
    1 fun f ↦ by
      rw [one_mul]
      change ‖airyGroupReal s t f.1‖ ≤ ‖f.1‖
      rw [norm_airyGroupReal]

@[simp] theorem coeff_airyGroupRealZero (s t : ℝ) (f : RealHSpaceZero s) (n : ℤ) :
    (airyGroupRealZero s t f).coeff n = airyPhase t n * f.coeff n := rfl

theorem norm_airyGroupRealZero (s t : ℝ) (f : RealHSpaceZero s) :
    ‖airyGroupRealZero s t f‖ = ‖f‖ := norm_airyGroupReal s t f.1

@[simp] theorem airyGroupRealZero_zero (s : ℝ) (f : RealHSpaceZero s) :
    airyGroupRealZero s 0 f = f := Subtype.ext (airyGroupReal_zero s f.1)

theorem airyGroupRealZero_add (s t₁ t₂ : ℝ) (f : RealHSpaceZero s) :
    airyGroupRealZero s (t₁ + t₂) f = airyGroupRealZero s t₁ (airyGroupRealZero s t₂ f) :=
  Subtype.ext (airyGroupReal_add s t₁ t₂ f.1)

theorem airyGroupRealZero_dirichletProj (s t : ℝ) (N : ℕ) (f : RealHSpaceZero s) :
    airyGroupRealZero s t (dirichletProjRealZero s N f) =
      dirichletProjRealZero s N (airyGroupRealZero s t f) :=
  Subtype.ext (RealHSpace.ext (airyGroupS_dirichletProj s t N f.toSob))

theorem continuous_airyGroupRealZero_apply (s : ℝ) (f : RealHSpaceZero s) :
    Continuous (fun t : ℝ ↦ airyGroupRealZero s t f) :=
  (continuous_airyGroupReal_apply s f.1).subtype_mk _

theorem continuous_airyGroupRealZero_uncurry (s : ℝ) :
    Continuous (fun p : ℝ × RealHSpaceZero s ↦ airyGroupRealZero s p.1 p.2) :=
  ((continuous_airyGroupReal_uncurry s).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-! ### Quadratic KdV Nonlinearity $\partial_x(fg) \in H^{-3/2-\varepsilon}(\mathbb{T})$ -/

/-- Fourier convolution $(a * b)(n) = \sum_{n_1 \in \mathbb{Z}} a(n_1) b(n - n_1)$ on $\mathbb{Z}$
(matching normalized Haar measure $(2\pi)^{-1} dx$ on $\mathbb{T}$). -/
def discreteConv (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' n₁ : ℤ, a n₁ * b (n - n₁)

/-- Cauchy–Schwarz bound for the discrete convolution of two $L^2(\mathbb{T})$ functions:
$|(f * g)(n)| \le \|f\|_{L^2} \|g\|_{L^2}$. -/
theorem norm_discreteConv_le (f g : HSpace 0) (n : ℤ) :
    ‖discreteConv f.coeff g.coeff n‖ ≤ ‖f‖ * ‖g‖ := by
  have hf : Summable (fun k : ℤ ↦ ‖f.coeff k‖ ^ (2 : ℝ)) := by
    simpa [TauCeti.CircleSobolev.weight_zero_left] using
      (TauCeti.CircleSobolev.hasSum_norm_sq f).summable
  have hg : Summable (fun k : ℤ ↦ ‖g.coeff (n - k)‖ ^ (2 : ℝ)) := by
    have hg0 : Summable (fun k : ℤ ↦ ‖g.coeff k‖ ^ (2 : ℝ)) := by
      simpa [TauCeti.CircleSobolev.weight_zero_left] using
        (TauCeti.CircleSobolev.hasSum_norm_sq g).summable
    exact ((Equiv.subLeft n).summable_iff.2 hg0)
  obtain ⟨hsum, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hf hg
  have hnorm_le : ‖discreteConv f.coeff g.coeff n‖ ≤ ∑' k : ℤ, ‖f.coeff k‖ * ‖g.coeff (n - k)‖ :=
    (norm_tsum_le_tsum_norm (by simpa only [norm_mul] using hsum)).trans_eq
      (tsum_congr fun k ↦ norm_mul _ _)
  refine hnorm_le.trans (hle.trans_eq ?_)
  have hfn : (∑' k : ℤ, ‖f.coeff k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖f‖ := by
    have h1 := (TauCeti.CircleSobolev.hasSum_norm_sq f).tsum_eq
    simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul] at h1
    simp only [Real.rpow_two, h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg f)]
  have hgn : (∑' k : ℤ, ‖g.coeff (n - k)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖g‖ := by
    have h1 := (TauCeti.CircleSobolev.hasSum_norm_sq g).tsum_eq
    simp only [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul] at h1
    rw [show (∑' k : ℤ, ‖g.coeff (n - k)‖ ^ (2 : ℝ)) = ∑' k : ℤ, ‖g.coeff k‖ ^ (2 : ℝ) from
      (Equiv.subLeft n).tsum_eq fun k ↦ ‖g.coeff k‖ ^ (2 : ℝ)]
    simp only [Real.rpow_two, h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg g)]
  rw [hfn, hgn]

/-- Summability of $(1 + |n|)^{-(1 + 2\varepsilon)}$ over $n \in \mathbb{Z}$ for
$\varepsilon > 0$. -/
theorem summable_weight_neg_one_sub_two_eps {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n) := by
  have h1 : 1 < 1 + 2 * ε := by linarith
  have hnat : Summable (fun k : ℕ ↦ ((1 + (k : ℝ)) ^ (1 + 2 * ε))⁻¹) := by
    have h0 := (Real.summable_nat_rpow_inv.2 h1).comp_injective Nat.succ_injective
    exact h0.congr fun k ↦ by simp [Nat.cast_succ, add_comm]
  have hpos : Summable (fun k : ℕ ↦ TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) (k : ℤ)) :=
    hnat.congr fun k ↦ by
      rw [TauCeti.CircleSobolev.weight_def, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ))]
  have hneg : Summable (fun k : ℕ ↦
      TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) (-(k : ℤ))) :=
    hpos.congr fun k ↦ (TauCeti.CircleSobolev.weight_neg_right _ _).symm
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hpos, hneg⟩

/-- The KdV bilinear nonlinearity $\partial_x(fg) \in H^{-3/2 - \varepsilon}(\mathbb{T})$ for
$f, g \in L^2(\mathbb{T})$ and $\varepsilon > 0$, with $n$-th Fourier coefficient
$i n \sum_{n_1 + n_2 = n} \hat f(n_1) \hat g(n_2)$. -/
def kdvNonlin {ε : ℝ} (hε : 0 < ε) (f g : HSpace 0) : HSpace (-(3 / 2 : ℝ) - ε) where
  coeff n := Complex.I * (n : ℂ) * discreteConv f.coeff g.coeff n
  memℓp_weight_smul_coeff := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine ((summable_weight_neg_one_sub_two_eps hε).mul_right ((‖f‖ * ‖g‖) ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _),
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, mul_pow]
    have hconv2 : ‖discreteConv f.coeff g.coeff n‖ ^ 2 ≤ (‖f‖ * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_discreteConv_le f g n) 2
    have hw : TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ) - ε) n ^ 2 * |(n : ℝ)| ^ 2 ≤
        TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n := by
      have hsq : TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ) - ε) n ^ 2 =
          TauCeti.CircleSobolev.weight (-(3 + 2 * ε)) n := by
        rw [sq, ← TauCeti.CircleSobolev.weight_add]
        congr 1; ring
      have h1 : |(n : ℝ)| ^ 2 ≤ TauCeti.CircleSobolev.weight 2 n := by
        rw [TauCeti.CircleSobolev.weight_def, Real.rpow_two]
        nlinarith [abs_nonneg (n : ℝ)]
      rw [hsq]
      calc TauCeti.CircleSobolev.weight (-(3 + 2 * ε)) n * |(n : ℝ)| ^ 2
          ≤ TauCeti.CircleSobolev.weight (-(3 + 2 * ε)) n * TauCeti.CircleSobolev.weight 2 n :=
            mul_le_mul_of_nonneg_left h1 (TauCeti.CircleSobolev.weight_nonneg _ _)
        _ = TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n := by
            rw [← TauCeti.CircleSobolev.weight_add]; congr 1; ring
    calc TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ) - ε) n ^ 2 *
            (|(n : ℝ)| ^ 2 * ‖discreteConv f.coeff g.coeff n‖ ^ 2)
        = (TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ) - ε) n ^ 2 * |(n : ℝ)| ^ 2) *
            ‖discreteConv f.coeff g.coeff n‖ ^ 2 := by ring
      _ ≤ TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n * (‖f‖ * ‖g‖) ^ 2 :=
          mul_le_mul hw hconv2 (sq_nonneg _) (TauCeti.CircleSobolev.weight_nonneg _ _)

@[simp] theorem coeff_kdvNonlin {ε : ℝ} (hε : 0 < ε) (f g : HSpace 0) (n : ℤ) :
    (kdvNonlin hε f g).coeff n = Complex.I * (n : ℂ) * discreteConv f.coeff g.coeff n := rfl

/-- Quantitative $H^{-3/2-\varepsilon}$ bound $\|\partial_x(fg)\|_{H^{-3/2-\varepsilon}} \le
C_\varepsilon \|f\|_{L^2} \|g\|_{L^2}$ (Section 5.2, Lemma 5.6). -/
theorem norm_kdvNonlin_le {ε : ℝ} (hε : 0 < ε) (f g : HSpace 0) :
    ‖kdvNonlin hε f g‖ ≤
      Real.sqrt (∑' n : ℤ, TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n) * ‖f‖ * ‖g‖ := by
  set C := ∑' n : ℤ, TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n
  have hC : 0 ≤ C := tsum_nonneg fun n ↦ TauCeti.CircleSobolev.weight_nonneg _ n
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have hrhs : (Real.sqrt C * ‖f‖ * ‖g‖) ^ 2 = C * (‖f‖ * ‖g‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
  rw [hrhs]
  have hsum : HasSum (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n * (‖f‖ * ‖g‖) ^ 2)
      (C * (‖f‖ * ‖g‖) ^ 2) :=
    (summable_weight_neg_one_sub_two_eps hε).hasSum.mul_right _
  refine hasSum_le (fun n ↦ ?_) (TauCeti.CircleSobolev.hasSum_norm_sq (kdvNonlin hε f g)) hsum
  rw [coeff_kdvNonlin, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow]
  have hconv2 : ‖discreteConv f.coeff g.coeff n‖ ^ 2 ≤ (‖f‖ * ‖g‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_discreteConv_le f g n) 2
  have hw : TauCeti.CircleSobolev.weight (2 * (-(3 / 2 : ℝ) - ε)) n * |(n : ℝ)| ^ 2 ≤
      TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n := by
    have h1 : |(n : ℝ)| ^ 2 ≤ TauCeti.CircleSobolev.weight 2 n := by
      rw [TauCeti.CircleSobolev.weight_def, Real.rpow_two]
      nlinarith [abs_nonneg (n : ℝ)]
    calc TauCeti.CircleSobolev.weight (2 * (-(3 / 2 : ℝ) - ε)) n * |(n : ℝ)| ^ 2
        ≤ TauCeti.CircleSobolev.weight (2 * (-(3 / 2 : ℝ) - ε)) n *
            TauCeti.CircleSobolev.weight 2 n :=
          mul_le_mul_of_nonneg_left h1 (TauCeti.CircleSobolev.weight_nonneg _ _)
      _ = TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n := by
          rw [← TauCeti.CircleSobolev.weight_add]; congr 1; ring
  calc TauCeti.CircleSobolev.weight (2 * (-(3 / 2 : ℝ) - ε)) n *
          (|(n : ℝ)| ^ 2 * ‖discreteConv f.coeff g.coeff n‖ ^ 2)
      = (TauCeti.CircleSobolev.weight (2 * (-(3 / 2 : ℝ) - ε)) n * |(n : ℝ)| ^ 2) *
          ‖discreteConv f.coeff g.coeff n‖ ^ 2 := by ring
    _ ≤ TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n * (‖f‖ * ‖g‖) ^ 2 :=
        mul_le_mul hw hconv2 (sq_nonneg _) (TauCeti.CircleSobolev.weight_nonneg _ _)

private theorem summable_conv_terms (f g : HSpace 0) (n : ℤ) :
    Summable (fun k : ℤ ↦ f.coeff k * g.coeff (n - k)) := by
  refine Summable.of_norm ?_
  have hf : Summable (fun k : ℤ ↦ ‖f.coeff k‖ ^ (2 : ℝ)) := by
    simpa [TauCeti.CircleSobolev.weight_zero_left] using
      (TauCeti.CircleSobolev.hasSum_norm_sq f).summable
  have hg : Summable (fun k : ℤ ↦ ‖g.coeff (n - k)‖ ^ (2 : ℝ)) := by
    have hg0 : Summable (fun k : ℤ ↦ ‖g.coeff k‖ ^ (2 : ℝ)) := by
      simpa [TauCeti.CircleSobolev.weight_zero_left] using
        (TauCeti.CircleSobolev.hasSum_norm_sq g).summable
    exact (Equiv.subLeft n).summable_iff.2 hg0
  simpa only [norm_mul] using
    (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hf hg).1

theorem kdvNonlin_add_left {ε : ℝ} (hε : 0 < ε) (f₁ f₂ g : HSpace 0) :
    kdvNonlin hε (f₁ + f₂) g = kdvNonlin hε f₁ g + kdvNonlin hε f₂ g := by
  apply TauCeti.CircleSobolev.ext; funext n
  simp only [coeff_kdvNonlin, TauCeti.CircleSobolev.coeff_add, Pi.add_apply, discreteConv]
  have hsum : (∑' k : ℤ, (f₁.coeff k + f₂.coeff k) * g.coeff (n - k)) =
      (∑' k : ℤ, f₁.coeff k * g.coeff (n - k)) + ∑' k : ℤ, f₂.coeff k * g.coeff (n - k) := by
    simpa only [add_mul] using (summable_conv_terms f₁ g n).tsum_add (summable_conv_terms f₂ g n)
  rw [hsum, mul_add]

theorem kdvNonlin_comm {ε : ℝ} (hε : 0 < ε) (f g : HSpace 0) :
    kdvNonlin hε f g = kdvNonlin hε g f := by
  apply TauCeti.CircleSobolev.ext; funext n
  simp only [coeff_kdvNonlin, discreteConv]
  congr 1
  rw [← (Equiv.subLeft n).tsum_eq (fun k ↦ f.coeff k * g.coeff (n - k))]
  refine tsum_congr fun k ↦ ?_
  simp [mul_comm]

theorem kdvNonlin_sub_sq {ε : ℝ} (hε : 0 < ε) (f g : HSpace 0) :
    kdvNonlin hε f f - kdvNonlin hε g g = kdvNonlin hε (f - g) (f + g) := by
  have h1 : kdvNonlin hε f f = kdvNonlin hε (f - g) (f + g) + kdvNonlin hε g g := by
    have hsplit : f = (f - g) + g := (sub_add_cancel f g).symm
    conv_lhs => rw [hsplit]
    rw [kdvNonlin_add_left, kdvNonlin_comm hε (f - g) ((f - g) + g), kdvNonlin_add_left,
      kdvNonlin_comm hε g ((f - g) + g), kdvNonlin_add_left]
    have hrhs : kdvNonlin hε (f - g) (f + g) =
        kdvNonlin hε (f - g) (f - g) + kdvNonlin hε (f - g) g + kdvNonlin hε (f - g) g := by
      have hfg : f + g = (f - g) + (g + g) := by abel
      rw [hfg, kdvNonlin_comm hε (f - g) ((f - g) + (g + g)), kdvNonlin_add_left,
        kdvNonlin_add_left, kdvNonlin_comm hε g (f - g)]
      abel
    rw [hrhs, kdvNonlin_comm hε g (f - g)]
    abel
  exact sub_eq_of_eq_add h1

theorem continuous_kdvNonlin_sq {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun f : HSpace 0 ↦ kdvNonlin hε f f) := by
  rw [Metric.continuous_iff]
  intro f₀ δ hδ
  set C := Real.sqrt (∑' n : ℤ, TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n) + 1
  have hC : 0 < C := by positivity
  refine ⟨min 1 (δ / (C * (2 * ‖f₀‖ + 1))), lt_min zero_lt_one (by positivity), fun f hf ↦ ?_⟩
  have h1 : ‖f - f₀‖ < 1 := by simpa [dist_eq_norm] using lt_of_lt_of_le hf (min_le_left _ _)
  have h2 : ‖f - f₀‖ < δ / (C * (2 * ‖f₀‖ + 1)) := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hf (min_le_right _ _)
  rw [dist_eq_norm, kdvNonlin_sub_sq]
  have hle := norm_kdvNonlin_le hε (f - f₀) (f + f₀)
  have hsum_le : ‖f + f₀‖ ≤ 2 * ‖f₀‖ + 1 := by
    have : f + f₀ = (f - f₀) + (2 : ℂ) • f₀ := by rw [two_smul]; abel
    rw [this]
    calc ‖(f - f₀) + (2 : ℂ) • f₀‖
        ≤ ‖f - f₀‖ + ‖(2 : ℂ) • f₀‖ := norm_add_le _ _
      _ ≤ 1 + 2 * ‖f₀‖ := by rw [norm_smul, Complex.norm_ofNat]; linarith
      _ = 2 * ‖f₀‖ + 1 := by ring
  have hC_le : Real.sqrt (∑' n : ℤ, TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n) ≤ C := by
    dsimp [C]; linarith
  calc ‖kdvNonlin hε (f - f₀) (f + f₀)‖
      ≤ Real.sqrt (∑' n : ℤ, TauCeti.CircleSobolev.weight (-(1 + 2 * ε)) n) *
          ‖f - f₀‖ * ‖f + f₀‖ := hle
    _ ≤ C * ‖f - f₀‖ * (2 * ‖f₀‖ + 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)) hsum_le
          (norm_nonneg _) (by positivity)
    _ = (C * (2 * ‖f₀‖ + 1)) * ‖f - f₀‖ := by ring
    _ < (C * (2 * ‖f₀‖ + 1)) * (δ / (C * (2 * ‖f₀‖ + 1))) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

/-- Mean-zero real-valued version of the quadratic KdV nonlinearity
$\partial_x(fg) \in H^{-3/2-\varepsilon}_0(\mathbb{T}; \mathbb{R})$ for
$f, g \in L^2(\mathbb{T}; \mathbb{R})$. -/
def kdvNonlinRealZero {ε : ℝ} (hε : 0 < ε) (f g : RealHSpace 0) :
    RealHSpaceZero (-(3 / 2 : ℝ) - ε) :=
  ⟨⟨kdvNonlin hε f.toSob g.toSob, fun n ↦ by
    simp only [coeff_kdvNonlin, discreteConv]
    have hconj : star (∑' k : ℤ, f.toSob.coeff k * g.toSob.coeff (n - k)) =
        ∑' k : ℤ, f.toSob.coeff k * g.toSob.coeff (-n - k) := by
      have hsum := (summable_conv_terms f.toSob g.toSob n).hasSum
      have h1 := hsum.map (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toAddMonoidHom Complex.conjCLE.continuous
      have h2 := (Equiv.neg ℤ).hasSum_iff.2 h1
      refine (h2.congr_fun fun k ↦ ?_).tsum_eq.symm
      change f.toSob.coeff k * g.toSob.coeff (-n - k) =
        star (f.toSob.coeff (-k) * g.toSob.coeff (n - (-k)))
      rw [star_mul', f.isReal k, star_star, show n - (-k) = -(-n - k) by ring,
        g.isReal (-n - k), star_star]
    rw [star_mul', star_mul', Complex.star_def, Complex.conj_I, map_intCast,
      ← Complex.star_def, hconj, Int.cast_neg]
    ring⟩, by
    change (kdvNonlin hε f.toSob g.toSob).coeff 0 = 0
    simp [coeff_kdvNonlin]⟩

@[simp] theorem coeff_kdvNonlinRealZero {ε : ℝ} (hε : 0 < ε) (f g : RealHSpace 0) (n : ℤ) :
    (kdvNonlinRealZero hε f g).coeff n =
      Complex.I * (n : ℂ) * discreteConv f.coeff g.coeff n := rfl

end Papers.arxiv_2610_29935
