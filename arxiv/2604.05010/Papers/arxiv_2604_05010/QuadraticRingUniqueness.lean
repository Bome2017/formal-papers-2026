module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2604_05010.MetallicRatioTiles
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.Real.Irrational

/-!
# Uniqueness of $\mathbb{Z}[i]$ Among Imaginary Quadratic Rings for Metallic-Ratio Tiles

This module formalizes Corollary 20 of `arXiv:2604.05010`: among all
rings of integers $\mathcal{O}_K$ of imaginary quadratic number fields $K$, the Gaussian integers
$\mathbb{Z}[i]$ ($K \cong \mathbb{Q}(i)$) are the unique ring admitting collinear
self-similar tiles (or collinear equal-contraction IFSs) with reciprocal metallic-mean aspect ratios
$1/\mu_m$.

## Main declarations

- `Papers.arxiv_2604_05010.not_collinear_metallicRatio_of_squarefree_ne_one`,
  `Papers.arxiv_2604_05010.exists_collinear_metallicRatio_quadraticAlgebra_iff`,
  `Papers.arxiv_2604_05010.imaginaryQuadratic_nonempty_algEquiv_neg_one_iff_discr_eq_neg_four`,
  `Papers.arxiv_2604_05010.exists_collinear_metallicRatio_imaginaryQuadratic_iff`,
  `Papers.arxiv_2604_05010.exists_collinear_crsTile_imaginaryQuadratic_iff`

## Source correspondence

- `cor:unique-Zi`:
  `Papers.arxiv_2604_05010.not_collinear_metallicRatio_of_squarefree_ne_one`,
  `Papers.arxiv_2604_05010.exists_collinear_metallicRatio_quadraticAlgebra_iff`,
  `Papers.arxiv_2604_05010.imaginaryQuadratic_nonempty_algEquiv_neg_one_iff_discr_eq_neg_four`,
  `Papers.arxiv_2604_05010.exists_collinear_metallicRatio_imaginaryQuadratic_iff`,
  `Papers.arxiv_2604_05010.exists_collinear_crsTile_imaginaryQuadratic_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_05010

open Dynamics

section ImaginaryQuadraticUniqueness

open NumberField
open scoped NumberField Real Papers.arxiv_2604_05010

/-- $-1 \in \mathbb{Q}$ is not a rational square. -/
local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩

private lemma not_isSquare_int_of_neg {d : ℤ} (hd : d < 0) : ¬ IsSquare d :=
  fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]

private lemma norm_sq_ringHom_quadraticAlgebra {a : ℚ} [Fact (¬ IsSquare a)] (ha : a ≤ 0)
    (φ : QuadraticAlgebra ℚ a 0 →+* ℂ) (lam : 𝓞 (QuadraticAlgebra ℚ a 0)) :
    ‖φ (lam : QuadraticAlgebra ℚ a 0)‖ ^ 2 = (Algebra.norm ℤ lam : ℝ) ∧
      |(φ (lam : QuadraticAlgebra ℚ a 0)).im| =
        |((lam : QuadraticAlgebra ℚ a 0).im : ℝ)| * √(-(a : ℝ)) := by
  set x : QuadraticAlgebra ℚ a 0 := (lam : QuadraticAlgebra ℚ a 0)
  set φ₀ : QuadraticAlgebra ℚ a 0 →+* ℂ :=
    (QuadraticAlgebra.complexEmbedding ha : QuadraticAlgebra ℚ a 0 →+* ℂ)
  have hnorm_φ₀ : ‖φ₀ x‖ ^ 2 = (Algebra.norm ℤ lam : ℝ) := by
    have hre : (φ₀ x).re = (x.re : ℝ) := QuadraticAlgebra.re_complexEmbedding ha x
    have him : (φ₀ x).im = (x.im : ℝ) * √(-(a : ℝ)) := QuadraticAlgebra.im_complexEmbedding ha x
    have hsq_a : √(-(a : ℝ)) ^ 2 = -(a : ℝ) :=
      Real.sq_sqrt (neg_nonneg.mpr (Rat.cast_nonpos.mpr ha))
    have hnormQ : ((Algebra.norm ℤ lam : ℤ) : ℚ) = x.re ^ 2 - a * x.im ^ 2 := by
      rw [Algebra.coe_norm_int, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
      ring
    have hnormR : (Algebra.norm ℤ lam : ℝ) = (x.re : ℝ) ^ 2 - (a : ℝ) * (x.im : ℝ) ^ 2 := by
      exact_mod_cast hnormQ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, hnormR]
    calc (x.re : ℝ) * (x.re : ℝ) + (x.im : ℝ) * √(-(a : ℝ)) * ((x.im : ℝ) * √(-(a : ℝ)))
        = (x.re : ℝ) ^ 2 + (x.im : ℝ) ^ 2 * (√(-(a : ℝ)) ^ 2) := by ring
      _ = (x.re : ℝ) ^ 2 - (a : ℝ) * (x.im : ℝ) ^ 2 := by rw [hsq_a]; ring
  have him_φ₀ : |(φ₀ x).im| = |(x.im : ℝ)| * √(-(a : ℝ)) := by
    have him : (φ₀ x).im = (x.im : ℝ) * √(-(a : ℝ)) := QuadraticAlgebra.im_complexEmbedding ha x
    rw [him, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases QuadraticAlgebra.ringHom_eq_or_eq_conjugate ha φ with rfl | rfl
  · exact ⟨hnorm_φ₀, him_φ₀⟩
  · simp only [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj, Complex.conj_im, abs_neg]
    exact ⟨hnorm_φ₀, him_φ₀⟩

/-- For any square-free integer $D > 1$, no non-real algebraic integer $\lambda \in
\mathcal{O}_{\mathbb{Q}(\sqrt{-D})}$ with $\|\varphi(\lambda)\| > 1$ admits a collinear centered
IFS achieving aspect ratio $(\mathrm{metallicRatio}\,m)^{-1}$ ($m \ge 1$). -/
theorem not_collinear_metallicRatio_of_squarefree_ne_one {D : ℕ} [NeZero D]
    (hD_sf : Squarefree D) (hD_ne : D ≠ 1) (φ : QuadraticAlgebra ℚ (-(D : ℚ)) 0 →+* ℂ)
    {ι : Type*} [Fintype ι] [Nonempty ι] (lam : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    (hlam : 1 < ‖φ (lam : QuadraticAlgebra ℚ (-(D : ℚ)) 0)‖)
    (him : (φ (lam : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).im ≠ 0)
    (ha : ‖(φ (lam : QuadraticAlgebra ℚ (-(D : ℚ)) 0))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) ≠ (Real.metallicRatio m)⁻¹ := by
  intro hAR
  have htarget := (measureAspectRatio_eq_inv_metallicRatio_iff hlam ha hs hs₁ ht₀ ht_ne hpres m).mp
    hAR
  rw [hκ, eq_comm] at htarget
  have heq := (metallicTargetAnisotropy_eq_one_iff hlam m).mp htarget
  have ha_le : -(D : ℚ) ≤ 0 := neg_nonpos.mpr D.cast_nonneg
  obtain ⟨hnorm_sq, him_abs⟩ := norm_sq_ringHom_quadraticAlgebra ha_le φ lam
  rw [show √(-((-(D : ℚ) : ℚ) : ℝ)) = √(D : ℝ) by simp] at him_abs
  set q : ℚ := |(lam : QuadraticAlgebra ℚ (-(D : ℚ)) 0).im|
  have hq_cast : (q : ℝ) = |((lam : QuadraticAlgebra ℚ (-(D : ℚ)) 0).im : ℝ)| := Rat.cast_abs _
  have hq_ne : q ≠ 0 := fun hq0 ↦ him (abs_eq_zero.mp (by
    rw [him_abs, ← hq_cast, hq0, Rat.cast_zero, zero_mul]))
  have hnot_sq : ¬ IsSquare D := fun ⟨k, hk⟩ ↦ hD_ne (by
    subst hk; rcases Nat.isUnit_iff.mp (hD_sf k dvd_rfl) with rfl; rfl)
  have hirr : Irrational ((q : ℝ) * √(D : ℝ)) :=
    (_root_.irrational_sqrt_natCast_iff.mpr hnot_sq).ratCast_mul hq_ne
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat_eq : (q : ℝ) * √(D : ℝ) = (((Algebra.norm ℤ lam - 1 : ℚ) / (m : ℚ) : ℚ) : ℝ) := by
    rw [hq_cast, ← him_abs, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_one,
      Rat.cast_natCast, eq_div_iff hm_ne]
    rw [hnorm_sq] at heq; linear_combination heq
  exact hirr.ne_rat _ hrat_eq

private lemma range_ringOfIntegers_neg_one (ψ : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0 →+* ℂ) :
    (ψ.comp (algebraMap (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) _)).range = gaussSubring ∧
      (ψ (((QuadraticAlgebra.ringOfIntegersEquiv isUnit_one.neg.squarefree
          (by decide : (-1 : ℤ) % 4 ≠ 1)).symm ⟨1, 1⟩ : 𝓞 _) : _) = ((⟨1, 1⟩ : GaussianInt) : ℂ) ∨
       ψ (((QuadraticAlgebra.ringOfIntegersEquiv isUnit_one.neg.squarefree
          (by decide : (-1 : ℤ) % 4 ≠ 1)).symm ⟨1, 1⟩ : 𝓞 _) : _) =
        ((⟨1, -1⟩ : GaussianInt) : ℂ)) := by
  have hsf1 : Squarefree (-1 : ℤ) := isUnit_one.neg.squarefree
  have hd4 : (-1 : ℤ) % 4 ≠ 1 := by decide
  have ha_le : ((-1 : ℤ) : ℚ) ≤ 0 := by norm_num
  have hsymm : ∀ w : QuadraticAlgebra ℤ (-1) 0,
      (QuadraticAlgebra.complexEmbedding ha_le : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0 →+* ℂ)
        ((QuadraticAlgebra.ringOfIntegersEquiv hsf1 hd4).symm w : _) =
          (w.re : ℂ) + (w.im : ℂ) * Complex.I := fun w ↦ by
    change QuadraticAlgebra.complexEmbedding ha_le _ = _
    simpa using QuadraticAlgebra.complexEmbedding_ringOfIntegersEquiv_symm hsf1 hd4 ha_le w
  rcases QuadraticAlgebra.ringHom_eq_or_eq_conjugate ha_le ψ with rfl | rfl
  · refine ⟨?_, Or.inl (by rw [hsymm ⟨1, 1⟩, GaussianInt.toComplex_def'])⟩
    ext z; rw [RingHom.mem_range, mem_gaussSubring_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨a, b, hz⟩ ↦ ⟨(QuadraticAlgebra.ringOfIntegersEquiv hsf1
      hd4).symm ⟨a, b⟩, by rw [hz, RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap, hsymm]⟩⟩
    let y := QuadraticAlgebra.ringOfIntegersEquiv hsf1 hd4 x
    have hy := (QuadraticAlgebra.ringOfIntegersEquiv hsf1 hd4).symm_apply_apply x
    exact ⟨y.re, y.im, by rw [← hx, RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap,
      ← hy, hsymm y]⟩
  · refine ⟨?_, Or.inr (by rw [ComplexEmbedding.conjugate_coe_eq, hsymm ⟨1, 1⟩,
      GaussianInt.toComplex_def']; simp)⟩
    ext z; rw [RingHom.mem_range, mem_gaussSubring_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨a, b, hz⟩ ↦ ⟨(QuadraticAlgebra.ringOfIntegersEquiv hsf1
      hd4).symm ⟨a, -b⟩, by rw [hz, RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap,
        ComplexEmbedding.conjugate_coe_eq, hsymm ⟨a, -b⟩]; simp⟩⟩
    let y := QuadraticAlgebra.ringOfIntegersEquiv hsf1 hd4 x
    have hy := (QuadraticAlgebra.ringOfIntegersEquiv hsf1 hd4).symm_apply_apply x
    exact ⟨y.re, -y.im, by rw [← hx, RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap, ← hy,
      ComplexEmbedding.conjugate_coe_eq, hsymm y]; simp⟩

private lemma exists_collinear_crsTile_of_algEquiv_neg_one {K : Type*} [Field K] [NumberField K]
    (f : K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-1) 0) (φ : K →+* ℂ) :
    ∃ (lam : 𝓞 K) (N : ℕ) (d : Fin (N + 2) → ℂ) (m : ℕ)
      (hcrs : IsDiscreteSubringCRS (φ.comp (algebraMap (𝓞 K) K)).range (φ (lam : K)) d),
      let K_tile : Set ℂ :=
        (ifsAttractor hcrs.inv_norm_bounds.2 (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
      (φ (lam : K)).im ≠ 0 ∧ digitAnisotropy (centerDigits d) = 1 ∧ 1 ≤ m ∧
        (interior K_tile).Nonempty ∧ 0 < MeasureTheory.volume K_tile ∧
        SatisfiesOSC (simIFS (φ (lam : K))⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
        (⋃ q : ↥(φ.comp (algebraMap (𝓞 K) K)).range, (fun w : ℂ ↦ w + (q : ℂ)) '' K_tile) =
          Set.univ ∧
        measureAspectRatio ((MeasureTheory.volume K_tile)⁻¹ •
            MeasureTheory.volume.restrict K_tile) = (Real.metallicRatio m)⁻¹ := by
  let e1 := f.trans (QuadraticAlgebra.smulOmegaEquiv (1 : ℚˣ)
    (by norm_num : (-1 : ℚ) = (1 : ℚˣ) ^ 2 * ((-1 : ℤ) : ℚ)))
  let ψ : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0 →+* ℂ := φ.comp e1.symm.toAlgHom.toRingHom
  let eO := RingOfIntegers.mapAlgEquiv e1
  have hψ_apply : ∀ x : 𝓞 K, ψ ((eO x : 𝓞 _) : _) = φ (x : K) := fun x ↦ by
    change φ (e1.symm (e1 (x : K))) = φ (x : K); rw [e1.symm_apply_apply]
  obtain ⟨hL_ψ, hφ_cases⟩ := range_ringOfIntegers_neg_one ψ
  have hL : (φ.comp (algebraMap (𝓞 K) K)).range = gaussSubring := by
    rw [← hL_ψ]; ext z
    simp only [RingHom.mem_range, RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨eO x, by rwa [hψ_apply]⟩,
      fun ⟨y, hy⟩ ↦ ⟨eO.symm y, by rwa [← hψ_apply, eO.apply_symm_apply]⟩⟩
  let lam : 𝓞 K := eO.symm ((QuadraticAlgebra.ringOfIntegersEquiv isUnit_one.neg.squarefree
    (by decide : (-1 : ℤ) % 4 ≠ 1)).symm ⟨1, 1⟩)
  let d : Fin 2 → ℂ := fun k ↦ ((k : ℕ) : ℂ)
  have hlam_eq : φ (lam : K) = ψ (((QuadraticAlgebra.ringOfIntegersEquiv isUnit_one.neg.squarefree
      (by decide : (-1 : ℤ) % 4 ≠ 1)).symm ⟨1, 1⟩ : 𝓞 _) : _) := by
    rw [← hψ_apply, eO.apply_symm_apply]
  rw [← hlam_eq] at hφ_cases
  rcases hφ_cases with hφ_eq | hφ_eq <;>
    · have hcrsG : IsDiscreteSubringCRS gaussSubring (φ (lam : K)) d := by
        rw [hφ_eq, GaussianInt.toComplex_def']
        exact isDiscreteSubringCRS_gaussSubring_primitive (by decide) (by decide) (by decide)
      have hcrs : IsDiscreteSubringCRS (φ.comp (algebraMap (𝓞 K) K)).range (φ (lam : K)) d :=
        hL.symm ▸ hcrsG
      have htarget : metallicTargetAnisotropy (φ (lam : K)) 1 = 1 := by
        rw [hφ_eq, metallicTargetAnisotropy_gaussianInt_one_eq_one_iff (by decide) (by decide)]
        simp
      obtain ⟨hint, hvol, hosc, hcov, -, hAR⟩ := crs_tile_metallicRatio_of_anisotropy hcrs
        ((digitAnisotropy_centerDigits_natCast (by decide)).trans htarget.symm)
      have him : (φ (lam : K)).im ≠ 0 := by rw [hφ_eq, ← GaussianInt.intCast_im]; norm_num
      exact ⟨lam, 0, d, 1, hcrs, him, digitAnisotropy_centerDigits_natCast (by decide), le_rfl,
        hint, hvol, hosc, hcov, hAR⟩

/-- **Uniqueness of $\mathbb{Q}(i)$ in the Canonical Model Family**: for square-free $D > 0$
(`[NeZero D]`) and $\varphi : \mathbb{Q}(\sqrt{-D}) \to \mathbb{C}$, $\mathcal{O}_{\mathbb{Q}
(\sqrt{-D})}$ admits a non-real base and collinear centered digits achieving a metallic-ratio
reciprocal aspect ratio iff $D = 1$. -/
theorem exists_collinear_metallicRatio_quadraticAlgebra_iff {D : ℕ} [NeZero D]
    (hD_sf : Squarefree D) (φ : QuadraticAlgebra ℚ (-(D : ℚ)) 0 →+* ℂ) :
    (∃ (lam : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) (N : ℕ) (t : Fin (N + 2) → ℂ) (m : ℕ)
        (ha : ‖(φ (lam : QuadraticAlgebra ℚ (-(D : ℚ)) 0))⁻¹‖ < 1),
        1 < ‖φ (lam : QuadraticAlgebra ℚ (-(D : ℚ)) 0)‖ ∧
          (φ (lam : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).im ≠ 0 ∧ (∑ k : Fin (N + 2), t k = 0) ∧
          0 < digitVariance t ∧ digitAnisotropy t = 1 ∧ 1 ≤ m ∧
          measureAspectRatio (ifsSelfSimilarMeasure ha (fun _ ↦ norm_one) t (fun _ ↦ true)) =
            (Real.metallicRatio m)⁻¹) ↔ D = 1 := by
  constructor
  · rintro ⟨lam, N, t, m, ha, hlam, him, ht₀, hσ, hκ, hm, hAR⟩
    by_contra hD_ne
    exact not_collinear_metallicRatio_of_squarefree_ne_one hD_sf hD_ne φ lam hlam him ha
      (fun _ ↦ norm_one) (fun _ ↦ rfl) ht₀ (digitVariance_pos_iff.mp hσ) (fun _ ↦ rfl) hκ hm hAR
  · rintro rfl
    obtain ⟨lam, N, d, m, hcrs, him, hκ, hm, -, -, -, -, hAR⟩ :=
      exists_collinear_crsTile_of_algEquiv_neg_one
        (QuadraticAlgebra.smulOmegaEquiv (1 : ℚˣ) (by norm_num)) φ
    obtain ⟨-, -, -, -, -, hσ, hAR_eq⟩ := crs_selfSimilarTile_and_aspectRatio hcrs
    exact ⟨lam, N, centerDigits d, m, hcrs.inv_norm_bounds.2, hcrs.one_lt_norm, him,
      sum_centerDigits_eq_zero d, hσ, hκ, hm, hAR_eq.symm.trans hAR⟩

/-- An imaginary quadratic field $K$ ($[K : \mathbb{Q}] = 2$, `IsTotallyComplex K`) is
$\mathbb{Q}$-isomorphic to $\mathbb{Q}(i)$ iff $\mathrm{discr}(K) = -4$. -/
theorem imaginaryQuadratic_nonempty_algEquiv_neg_one_iff_discr_eq_neg_four {K : Type*} [Field K]
    [NumberField K] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-1) 0) ↔ NumberField.discr K = -4 := by
  have : Fact (¬ IsSquare (-1 : ℤ)) := ⟨not_isSquare_int_of_neg (by decide)⟩
  obtain ⟨d, ⟨hd_neg, hd_sf, ⟨e⟩⟩, _⟩ := existsUnique_neg_squarefree_algEquiv hK
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_int_of_neg hd_neg⟩
  constructor
  · rintro ⟨f⟩
    let hf' : K ≃ₐ[ℚ] QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0 :=
      f.trans (QuadraticAlgebra.smulOmegaEquiv (1 : ℚˣ) (by norm_num))
    rw [NumberField.discr_eq_discr_of_algEquiv K hf',
      QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one isUnit_one.neg.squarefree (by decide)]
    norm_num
  · intro hdiscr
    rw [NumberField.discr_eq_discr_of_algEquiv K e] at hdiscr
    by_cases hd4 : d % 4 = 1
    · rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hd_sf hd4] at hdiscr; omega
    · rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hd_sf hd4] at hdiscr
      have hd_eq : d = -1 := by omega
      subst hd_eq; exact ⟨e.trans (QuadraticAlgebra.smulOmegaEquiv (1 : ℚˣ) (by norm_num))⟩

/-- **Uniqueness of $\mathbb{Z}[i]$ Among Imaginary Quadratic Rings of Integers**: for an imaginary
quadratic field $K$ ($[K : \mathbb{Q}] = 2$, `IsTotallyComplex K`) and $\varphi : K \to \mathbb{C}$,
$\mathcal{O}_K$ admits a non-real base and collinear centered digits achieving a metallic-ratio
reciprocal aspect ratio iff $K \simeq_{\mathbb{Q}} \mathbb{Q}(i)$. -/
theorem exists_collinear_metallicRatio_imaginaryQuadratic_iff {K : Type*} [Field K]
    [NumberField K] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (φ : K →+* ℂ) :
    (∃ (lam : 𝓞 K) (N : ℕ) (t : Fin (N + 2) → ℂ) (m : ℕ) (ha : ‖(φ (lam : K))⁻¹‖ < 1),
        1 < ‖φ (lam : K)‖ ∧ (φ (lam : K)).im ≠ 0 ∧ (∑ k : Fin (N + 2), t k = 0) ∧
          0 < digitVariance t ∧ digitAnisotropy t = 1 ∧ 1 ≤ m ∧
          measureAspectRatio (ifsSelfSimilarMeasure ha (fun _ ↦ norm_one) t (fun _ ↦ true)) =
            (Real.metallicRatio m)⁻¹) ↔
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-1) 0) := by
  constructor
  · rintro ⟨lam, N, t, m, ha, hlam, him, ht₀, hσ, hκ, hm, hAR⟩
    obtain ⟨d, ⟨hd_neg, hd_sf, ⟨e⟩⟩, _⟩ := existsUnique_neg_squarefree_algEquiv hK
    obtain ⟨D, rfl⟩ : ∃ D : ℕ, d = -(D : ℤ) := ⟨(-d).toNat, by omega⟩
    have hD_pos : 0 < D := by omega
    have hD_sf : Squarefree D := Int.squarefree_natCast.mp fun y hy ↦ hd_sf y (dvd_neg.mpr hy)
    let _ : NeZero D := ⟨hD_pos.ne'⟩
    let e' : K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-(D : ℚ)) 0 :=
      e.trans (QuadraticAlgebra.smulOmegaEquiv (1 : ℚˣ) (by push_cast; ring))
    let ψ : QuadraticAlgebra ℚ (-(D : ℚ)) 0 →+* ℂ := φ.comp e'.symm.toAlgHom.toRingHom
    let eO : 𝓞 K ≃ₐ[𝓞 ℚ] 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0) := RingOfIntegers.mapAlgEquiv e'
    have hψ_apply : ψ ((eO lam : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
        QuadraticAlgebra ℚ (-(D : ℚ)) 0) = φ (lam : K) := by
      change φ (e'.symm (e' (lam : K))) = φ (lam : K); rw [e'.symm_apply_apply]
    have hD1 : D = 1 := (exists_collinear_metallicRatio_quadraticAlgebra_iff hD_sf ψ).mp <| by
      refine ⟨eO lam, N, t, m, ?_⟩
      rw [hψ_apply]
      exact ⟨ha, hlam, him, ht₀, hσ, hκ, hm, hAR⟩
    subst hD1
    exact ⟨e'.trans (QuadraticAlgebra.smulOmegaEquiv (1 : ℚˣ) (by norm_num))⟩
  · rintro ⟨f⟩
    obtain ⟨lam, N, d, m, hcrs, him, hκ, hm, -, -, -, -, hAR⟩ :=
      exists_collinear_crsTile_of_algEquiv_neg_one f φ
    obtain ⟨-, -, -, -, -, hσ, hAR_eq⟩ := crs_selfSimilarTile_and_aspectRatio hcrs
    exact ⟨lam, N, centerDigits d, m, hcrs.inv_norm_bounds.2, hcrs.one_lt_norm, him,
      sum_centerDigits_eq_zero d, hσ, hκ, hm, hAR_eq.symm.trans hAR⟩

/-- Plane-filling CRS tile form of
`Papers.arxiv_2604_05010.exists_collinear_metallicRatio_imaginaryQuadratic_iff`:
for an imaginary quadratic field $K$ ($[K : \mathbb{Q}] = 2$, `IsTotallyComplex K`) and complex
embedding $\varphi : K \to \mathbb{C}$, the embedded ring of integers $\varphi(\mathcal{O}_K)
\subseteq \mathbb{C}$ admits a non-real base $\lambda \in \mathcal{O}_K$ and collinear CRS digits
whose plane-filling self-similar OSC tile has aspect ratio $(\mathrm{metallicRatio}\,m)^{-1}$
($m \ge 1$) if and only if $K \simeq_{\mathbb{Q}} \mathbb{Q}(i)$. -/
theorem exists_collinear_crsTile_imaginaryQuadratic_iff {K : Type*} [Field K]
    [NumberField K] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (φ : K →+* ℂ) :
    (∃ (lam : 𝓞 K) (N : ℕ) (d : Fin (N + 2) → ℂ) (m : ℕ)
        (hcrs : IsDiscreteSubringCRS (φ.comp (algebraMap (𝓞 K) K)).range (φ (lam : K)) d),
        let K_tile : Set ℂ :=
          (ifsAttractor hcrs.inv_norm_bounds.2 (fun _ ↦ norm_one) d (fun _ ↦ true) : Set ℂ)
        (φ (lam : K)).im ≠ 0 ∧ digitAnisotropy (centerDigits d) = 1 ∧ 1 ≤ m ∧
          (interior K_tile).Nonempty ∧ 0 < MeasureTheory.volume K_tile ∧
          SatisfiesOSC (simIFS (φ (lam : K))⁻¹ (fun _ ↦ 1) d (fun _ ↦ true)) ∧
          (⋃ q : ↥(φ.comp (algebraMap (𝓞 K) K)).range, (fun w : ℂ ↦ w + (q : ℂ)) '' K_tile) =
            Set.univ ∧
          measureAspectRatio ((MeasureTheory.volume K_tile)⁻¹ •
              MeasureTheory.volume.restrict K_tile) = (Real.metallicRatio m)⁻¹) ↔
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-1) 0) := by
  constructor
  · rintro ⟨lam, N, d, m, hcrs, him, hκ, hm, -, -, -, -, hAR⟩
    obtain ⟨-, -, -, -, -, hσ, hAR_eq⟩ := crs_selfSimilarTile_and_aspectRatio hcrs
    exact (exists_collinear_metallicRatio_imaginaryQuadratic_iff hK φ).mp
      ⟨lam, N, centerDigits d, m, hcrs.inv_norm_bounds.2, hcrs.one_lt_norm, him,
        sum_centerDigits_eq_zero d, hσ, hκ, hm, hAR_eq.symm.trans hAR⟩
  · rintro ⟨f⟩; exact exists_collinear_crsTile_of_algEquiv_neg_one f φ

end ImaginaryQuadraticUniqueness

end Papers.arxiv_2604_05010

