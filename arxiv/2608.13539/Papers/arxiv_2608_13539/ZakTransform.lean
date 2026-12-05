module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "HRT
   counterexamples with exponential tails", arXiv:2608.13539, https://arxiv.org/abs/2608.13539.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2608_13539.ZakTransformBase

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# The Vector-Zak Transform: Inversion, Analyticity, and Intertwining (`arXiv:2608.13539`)

Formalization of Sections 2.2–2.3 of *HRT counterexamples with exponential tails*
(`arXiv:2608.13539`), building on `Papers.arxiv_2608_13539.ZakTransformBase`:

* **Schwartz embedding and uniqueness**: `memWienerShiftSpace_of_schwartz`,
  `memWienerShiftSpace_timeFreqShiftFun`, `eq_of_vectorZak_eq_of_memWienerShiftSpace`, and
  `isVectorZakSection_vectorZak`.
* **Analyticity and Gelfand–Shilov regularity (`lem:analytic-zak`)**:
  `existsUnique_schwartz_vectorZak_eq`, `vectorZakInv`, `isGelfandShilovS11_vectorZakInv`, and
  `isGelfandShilovS11_of_stripHolo`.
* **Time-frequency intertwining (`lem:lattice-action`, `lem:irrational-action`)**:
  `vectorZak_timeFreqShiftFun_halfInt`, `vectorZak_timeFreqShiftFun`, and the `L²(ℝ, ℂ)` bridge
  `timeFreqShiftLp_eq_sum_of_vectorZak_eq`.

## Source correspondence

From `hrt_exp.tex` (`arXiv:2608.13539`, Section 2):
* Section 2.2: `existsUnique_schwartz_vectorZak_eq`,
  `isGelfandShilovS11_of_stripHolo`.
* Section 2.3:
  `vectorZak_timeFreqShiftFun_halfInt`, `vectorZak_timeFreqShiftFun`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Nat SchwartzMap

namespace Papers.arxiv_2608_13539

/-! ### Schwartz Space Embedding, Uniqueness, and Smoothness of `vectorZak` -/

/-- Every Schwartz function on `ℝ` belongs to the Wiener shift space `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_of_schwartz (f : 𝓢(ℝ, ℂ)) :
    Gabor.MemWienerShiftSpace f := by
  rcases f.decay 0 0 with ⟨C₀, _, hC₀⟩
  rcases f.decay 2 0 with ⟨C₂, _, hC₂⟩
  refine Gabor.memWienerShiftSpace_of_inv_one_add_sq f.continuous.aestronglyMeasurable
    (C := |C₀| + |C₂|) (by positivity) fun x ↦ ?_
  have h0 : ‖f x‖ ≤ C₀ := by simpa using hC₀ x
  have h2 : x ^ 2 * ‖f x‖ ≤ C₂ := by simpa [Real.norm_eq_abs, sq_abs] using hC₂ x
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  calc ‖f x‖ * (1 + x ^ 2) = ‖f x‖ + x ^ 2 * ‖f x‖ := by ring
    _ ≤ C₀ + C₂ := add_le_add h0 h2
    _ ≤ |C₀| + |C₂| := add_le_add (le_abs_self _) (le_abs_self _)

/-- `W(L∞, ℓ¹)` is closed under time-frequency shifts `M_b T_a`. -/
theorem memWienerShiftSpace_timeFreqShiftFun (a b : ℝ) {g : ℝ → ℂ}
    (hg : Gabor.MemWienerShiftSpace g) :
    Gabor.MemWienerShiftSpace (Gabor.timeFreqShiftFun a b g) := by
  rw [Gabor.memWienerShiftSpace_iff] at hg ⊢
  rcases hg with ⟨hmeas, w, hw0, hwsum, hbound⟩
  have hmeas' : AEStronglyMeasurable (Gabor.timeFreqShiftFun a b g) volume := by
    have hfun : Gabor.timeFreqShiftFun a b g = fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) * g (x - a) :=
      funext (Gabor.timeFreqShiftFun_apply a b g)
    rw [hfun]
    exact ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
      (hmeas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume a).quasiMeasurePreserving)
  let m₀ : ℤ := ⌊-a⌋
  have hw1 : Summable (fun k : ℤ ↦ w (k + m₀)) := (Equiv.addRight m₀).summable_iff.mpr hwsum
  have hw2 : Summable (fun k : ℤ ↦ w (k + m₀ + 1)) := by
    have h := (Equiv.addRight (m₀ + 1)).summable_iff.mpr hwsum
    simpa only [Function.comp_def, Equiv.coe_addRight, ← add_assoc] using h
  refine ⟨hmeas', fun k ↦ w (k + m₀) + w (k + m₀ + 1),
    fun k ↦ add_nonneg (hw0 _) (hw0 _), hw1.add hw2, fun k x hx ↦ ?_⟩
  rw [Gabor.timeFreqShiftFun_apply]
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * b * ((x + k : ℝ) : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * b * ((x + k : ℝ) : ℂ) =
      ((2 * Real.pi * b * (x + k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hnorm, one_mul]
  let y : ℝ := x - a - m₀
  have hlo : (0 : ℝ) ≤ y := by have : (m₀ : ℝ) ≤ -a := Int.floor_le (-a); linarith [hx.1]
  have hhi : y < 2 := by have : -a < (m₀ : ℝ) + 1 := Int.lt_floor_add_one (-a); linarith [hx.2]
  rcases lt_or_ge y 1 with hy1 | hy1
  · have heq : x + k - a = y + ((k + m₀ : ℤ) : ℝ) := by dsimp [y]; push_cast; ring
    rw [heq]; exact (hbound (k + m₀) y ⟨hlo, hy1⟩).trans (le_add_of_nonneg_right (hw0 _))
  · have heq : x + k - a = (y - 1) + ((k + m₀ + 1 : ℤ) : ℝ) := by dsimp [y]; push_cast; ring
    rw [heq]
    exact (hbound (k + m₀ + 1) (y - 1) ⟨by linarith, by linarith⟩).trans
      (le_add_of_nonneg_left (hw0 _))

/-- Two continuous functions in `W(L∞, ℓ¹)` with identical scalar Zak transforms agree
everywhere on `ℝ`. -/
theorem eq_of_zakTransform_eq_of_memWienerShiftSpace {g₁ g₂ : ℝ → ℂ}
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hg₁ : Gabor.MemWienerShiftSpace g₁) (hg₂ : Gabor.MemWienerShiftSpace g₂)
    (h : ∀ x θ : ℝ, Gabor.zakTransform g₁ x θ = Gabor.zakTransform g₂ x θ) (t : ℝ) :
    g₁ t = g₂ t := by
  have hz : Gabor.zakTransformLp (hg₁.memLp_two.toLp g₁) =
      Gabor.zakTransformLp (hg₂.memLp_two.toLp g₂) := by
    refine Lp.ext ?_
    filter_upwards [Gabor.coeFn_zakTransformLp_toLp hg₁,
      Gabor.coeFn_zakTransformLp_toLp hg₂] with p hp₁ hp₂
    rw [hp₁, hp₂, h p.1 p.2]
  have hlp : hg₁.memLp_two.toLp g₁ = hg₂.memLp_two.toLp g₂ := Gabor.zakTransformLp.injective hz
  have hae : g₁ =ᵐ[volume] g₂ := by
    filter_upwards [hg₁.memLp_two.coeFn_toLp, hg₂.memLp_two.coeFn_toLp] with x hx₁ hx₂
    rw [← hx₁, ← hx₂, hlp]
  exact congrFun ((hc₁.ae_eq_iff_eq volume hc₂).mp hae) t

/-- Two continuous functions in `W(L∞, ℓ¹)` with identical vector-Zak transforms agree
everywhere on `ℝ`. -/
theorem eq_of_vectorZak_eq_of_memWienerShiftSpace {g₁ g₂ : ℝ → ℂ}
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hg₁ : Gabor.MemWienerShiftSpace g₁) (hg₂ : Gabor.MemWienerShiftSpace g₂)
    (h : ∀ x ω : ℝ, vectorZak g₁ x ω = vectorZak g₂ x ω) (t : ℝ) : g₁ t = g₂ t := by
  have hsqrt : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), Complex.ofReal_one]
  refine eq_of_zakTransform_eq_of_memWienerShiftSpace hc₁ hc₂ hg₁ hg₂ (fun x θ ↦ ?_) t
  have h0 : vectorZak g₁ x (2 * θ) 0 = vectorZak g₂ x (2 * θ) 0 :=
    congrArg (fun v ↦ v 0) (h x (2 * θ))
  simp only [vectorZak_apply_zero, show (2 * θ) / 2 = θ by ring] at h0
  calc Gabor.zakTransform g₁ x θ
      = (Real.sqrt 2 : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Gabor.zakTransform g₁ x θ) := by
          rw [← mul_assoc, hsqrt, one_mul]
    _ = (Real.sqrt 2 : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Gabor.zakTransform g₂ x θ) := by rw [h0]
    _ = Gabor.zakTransform g₂ x θ := by rw [← mul_assoc, hsqrt, one_mul]

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (j : ℕ) (θ : ℝ) :
    iteratedDeriv j (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) θ =
      c ^ j * Complex.exp (c * (θ : ℂ)) := by
  induction j generalizing θ with
  | zero => simp
  | succ j ih =>
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ c ^ j * Complex.exp (c * (t : ℂ)))
        (c ^ (j + 1) * Complex.exp (c * (s : ℂ))) s := fun s ↦ by
      have he : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
      convert (he.cexp).const_mul (c ^ j) using 1
      ring
    rw [iteratedDeriv_succ, funext (fun s ↦ ih s), (hd θ).deriv]

private lemma summable_inv_one_add_sq_int :
    Summable (fun m : ℤ ↦ (1 : ℝ) / (1 + (m : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
    have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      ((Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).comp_injective
        Nat.succ_injective).congr fun n ↦ by simp [one_div]
    refine (h2.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  exact ⟨by simpa only [Int.cast_natCast] using hnat,
    by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

private lemma norm_iteratedFDeriv_comp_proj_le {g : ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (p : ℝ × ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (g ∘ L) p‖ ≤ ‖iteratedDeriv i g (L p)‖ := by
  rw [L.iteratedFDeriv_comp_right hg p (by simp)]
  refine ((iteratedFDeriv ℝ i g (L p)).norm_compContinuousLinearMap_le _).trans ?_
  have hpr : (∏ _ : Fin i, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    mul_le_mul_of_nonneg_left hpr (norm_nonneg _)

private lemma contDiff_zakTransform_schwartz (f : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Gabor.zakTransform f p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  let χ : ContDiffBump p₀.1 := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : ℤ → ℝ × ℝ → ℂ := fun m p ↦
    ((χ p.1 : ℝ) : ℂ) * f (p.1 - m) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p.2 : ℂ))
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ((χ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hudiff : ∀ m : ℤ, ContDiff ℝ (⊤ : ℕ∞) (u m) := fun m ↦
    ((hχc.comp contDiff_fst).mul ((f.smooth ⊤).comp (contDiff_fst.sub contDiff_const))).mul
      (((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
        ((contDiff_const (c := (2 * Real.pi * Complex.I * (m : ℂ) : ℂ))).mul
          (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
  have hex : ∀ k : ℕ, ∃ w : ℤ → ℝ, Summable w ∧
      ∀ (m : ℤ) (p : ℝ × ℝ), ‖iteratedFDeriv ℝ k (u m) p‖ ≤ w m := fun k ↦ by
    have hχbd : ∀ r : ℕ, ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ x : ℝ,
        ‖iteratedDeriv r (fun t : ℝ ↦ ((χ t : ℝ) : ℂ)) x‖ ≤ Cχ := fun r ↦ by
      obtain ⟨Cχ, hCχ⟩ := (isCompact_closedBall p₀.1 2).exists_bound_of_continuousOn
        ((hχc.continuous_iteratedDeriv r (by simp)).continuousOn)
      refine ⟨max Cχ 0, le_max_right _ _, fun x ↦ ?_⟩
      by_cases hx : x ∈ Metric.closedBall p₀.1 2
      · exact (hCχ x hx).trans (le_max_left _ _)
      · have hzero : (fun t : ℝ ↦ ((χ t : ℝ) : ℂ)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hx] with t ht
          simp [χ.zero_of_le_dist (le_of_not_ge (mt Metric.mem_closedBall.mpr ht))]
        rw [hzero.iteratedDeriv_eq r, iteratedDeriv_const_zero, norm_zero]
        exact le_max_right _ _
    choose Cχ hCχ0 hCχ using hχbd
    let Cχmax : ℝ := ∑ r ∈ Finset.range (k + 1), Cχ r
    let Sf : ℝ := 2 ^ (k + 2) * (Finset.Iic (k + 2, k)).sup
      (fun q ↦ SchwartzMap.seminorm ℂ q.1 q.2) f
    let Kx : ℝ := 6 + 2 * |p₀.1|
    let Ce : ℝ := (2 * Real.pi + 1) ^ k
    let Ctot : ℝ := (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      (∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * Cχmax)) * Kx ^ (k + 2) * Sf * Ce
    have hCχmax0 : 0 ≤ Cχmax := Finset.sum_nonneg fun r _ ↦ hCχ0 r
    have hSf0 : 0 ≤ Sf := by positivity
    refine ⟨fun m ↦ Ctot / (1 + (m : ℝ) ^ 2),
      (summable_inv_one_add_sq_int.mul_left Ctot).congr (fun m ↦ by ring), fun m p ↦ ?_⟩
    let ψ : ℝ → ℂ := fun x ↦ ((χ x : ℝ) : ℂ) * f (x - m)
    let e : ℝ → ℂ := fun θ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ))
    have hψc : ContDiff ℝ (⊤ : ℕ∞) ψ := hχc.mul ((f.smooth ⊤).comp (contDiff_id.sub contDiff_const))
    have hec : ContDiff ℝ (⊤ : ℕ∞) e :=
      ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
        ((contDiff_const (c := (2 * Real.pi * Complex.I * (m : ℂ) : ℂ))).mul
          Complex.ofRealCLM.contDiff)
    have hprod := norm_iteratedFDeriv_mul_le (hψc.comp contDiff_fst) (hec.comp contDiff_snd) p
      (n := k) (mod_cast le_top)
    have hebd : ∀ j ≤ k, ‖iteratedDeriv j e p.2‖ ≤ Ce * (1 + |(m : ℝ)|) ^ k := fun j hj ↦ by
      dsimp only [e]
      rw [iteratedDeriv_cexp_const_mul, norm_mul, norm_pow,
        show ‖2 * Real.pi * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| by
          simp [abs_of_pos Real.pi_pos],
        show ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p.2 : ℂ))‖ = 1 by
          rw [show 2 * Real.pi * Complex.I * (m : ℂ) * (p.2 : ℂ) =
            ((2 * Real.pi * (m : ℝ) * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I], mul_one]
      have hle1 : 2 * Real.pi * |(m : ℝ)| ≤ (2 * Real.pi + 1) * (1 + |(m : ℝ)|) := by
        nlinarith [Real.pi_pos, abs_nonneg (m : ℝ)]
      have hpi1 : (1 : ℝ) ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
      have hm1 : (1 : ℝ) ≤ 1 + |(m : ℝ)| := by linarith [abs_nonneg (m : ℝ)]
      calc (2 * Real.pi * |(m : ℝ)|) ^ j
          ≤ ((2 * Real.pi + 1) * (1 + |(m : ℝ)|)) ^ j := pow_le_pow_left₀ (by positivity) hle1 j
        _ = (2 * Real.pi + 1) ^ j * (1 + |(m : ℝ)|) ^ j := mul_pow _ _ _
        _ ≤ Ce * (1 + |(m : ℝ)|) ^ k :=
            mul_le_mul (pow_le_pow_right₀ hpi1 hj) (pow_le_pow_right₀ hm1 hj)
              (by positivity) (by positivity)
    have hψbd : ∀ i ≤ k, ‖iteratedDeriv i ψ p.1‖ ≤
        (∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * Cχmax) *
          Kx ^ (k + 2) * Sf / (1 + |(m : ℝ)|) ^ (k + 2) := fun i hi ↦ by
      by_cases hp1 : p.1 ∈ Metric.closedBall p₀.1 2
      · have hmle : 1 + |(m : ℝ)| ≤ Kx * (1 + |p.1 - (m : ℝ)|) := by
          have hpdist : |p.1| ≤ |p₀.1| + 2 := by
            have := Metric.mem_closedBall.mp hp1; rw [Real.dist_eq] at this
            linarith [abs_sub_abs_le_abs_sub p.1 p₀.1]
          have hm1 : |(m : ℝ)| ≤ |p.1| + |p.1 - (m : ℝ)| := by
            simpa [sub_sub_cancel] using abs_sub p.1 (p.1 - (m : ℝ))
          nlinarith [abs_nonneg p₀.1, abs_nonneg (p.1 - (m : ℝ))]
        have hfbd : ∀ l ≤ k, ‖iteratedDeriv l f (p.1 - m)‖ ≤
            Kx ^ (k + 2) * Sf / (1 + |(m : ℝ)|) ^ (k + 2) := fun l hl ↦ by
          have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + 2, k))
            (k := k + 2) (n := l) le_rfl hl f (p.1 - m)
          rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h1
          rw [le_div_iff₀ (by positivity)]
          calc ‖iteratedDeriv l f (p.1 - m)‖ * (1 + |(m : ℝ)|) ^ (k + 2)
              ≤ ‖iteratedDeriv l f (p.1 - m)‖ * (Kx * (1 + |p.1 - (m : ℝ)|)) ^ (k + 2) := by
                gcongr
            _ = Kx ^ (k + 2) * ((1 + |p.1 - (m : ℝ)|) ^ (k + 2) *
                  ‖iteratedDeriv l f (p.1 - m)‖) := by rw [mul_pow]; ring
            _ ≤ Kx ^ (k + 2) * Sf := by gcongr
        have hmul_eq : (fun x : ℝ ↦ ((χ x : ℝ) : ℂ) * f (x - m)) =
            (fun x : ℝ ↦ ((χ x : ℝ) : ℂ)) * (fun x : ℝ ↦ f (x - m)) := rfl
        have hfg_cd : ContDiffAt ℝ i (fun x : ℝ ↦ f (x - m)) p.1 :=
          (((f.smooth ⊤).comp (contDiff_id.sub contDiff_const)).of_le (mod_cast le_top)).contDiffAt
        dsimp only [ψ]
        rw [hmul_eq, iteratedDeriv_mul (hχc.of_le (mod_cast le_top)).contDiffAt hfg_cd]
        refine (norm_sum_le _ _).trans ?_
        have hsum_le : ∑ r ∈ Finset.range (i + 1),
              ‖(i.choose r : ℝ) * iteratedDeriv r (fun t : ℝ ↦ ((χ t : ℝ) : ℂ)) p.1 *
                iteratedDeriv (i - r) (fun x ↦ f (x - m)) p.1‖ ≤
            ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * Cχmax *
              (Kx ^ (k + 2) * Sf / (1 + |(m : ℝ)|) ^ (k + 2)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrk : r ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans hi
          have hCχ_le : Cχ r ≤ Cχmax := Finset.single_le_sum (fun j _ ↦ hCχ0 j)
            (Finset.mem_range.mpr (by omega))
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_natCast,
            congrFun (iteratedDeriv_comp_sub_const (f := ⇑f) (s := (m : ℝ)) (n := i - r)) p.1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ((hCχ r p.1).trans hCχ_le)
            (Nat.cast_nonneg _)) (hfbd (i - r) (by omega)) (norm_nonneg _) (by positivity)
        exact hsum_le.trans_eq (by rw [← Finset.sum_mul]; ring)
      · have hzero : ψ =ᶠ[𝓝 p.1] 0 := by
          filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hp1] with t ht
          simp [ψ, χ.zero_of_le_dist (le_of_not_ge (mt Metric.mem_closedBall.mpr ht))]
        rw [hzero.iteratedDeriv_eq i, iteratedDeriv_const_zero, norm_zero]
        positivity
    refine hprod.trans ?_
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ ↦ ψ q.1) p‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun q : ℝ × ℝ ↦ e q.2) p‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ((∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * Cχmax) *
              Kx ^ (k + 2) * Sf / (1 + |(m : ℝ)|) ^ (k + 2)) *
            (Ce * (1 + |(m : ℝ)|) ^ k) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := norm_iteratedFDeriv_comp_proj_le hψc (ContinuousLinearMap.fst ℝ ℝ ℝ)
            (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) p i
          have h2 := norm_iteratedFDeriv_comp_proj_le hec (ContinuousLinearMap.snd ℝ ℝ ℝ)
            (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) p (k - i)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans (hψbd i hik))
            (Nat.cast_nonneg _)) (h2.trans (hebd (k - i) (Nat.sub_le _ _)))
            (norm_nonneg _) (by positivity)
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            (∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * Cχmax)) *
            (Kx ^ (k + 2) * Sf / (1 + |(m : ℝ)|) ^ (k + 2)) *
            (Ce * (1 + |(m : ℝ)|) ^ k) := by
          have hterm : ∀ i : ℕ, (k.choose i : ℝ) *
                ((∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * Cχmax) *
                  Kx ^ (k + 2) * Sf / (1 + |(m : ℝ)|) ^ (k + 2)) *
                (Ce * (1 + |(m : ℝ)|) ^ k) =
              ((k.choose i : ℝ) * (∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) * Cχmax)) *
                (Kx ^ (k + 2) * Sf / (1 + |(m : ℝ)|) ^ (k + 2) * (Ce * (1 + |(m : ℝ)|) ^ k)) :=
            fun i ↦ by ring
          simp_rw [hterm, ← Finset.sum_mul]; ring
      _ = Ctot * ((1 + |(m : ℝ)|) ^ k / (1 + |(m : ℝ)|) ^ (k + 2)) := by
          dsimp only [Ctot]; ring
      _ ≤ Ctot / (1 + (m : ℝ) ^ 2) := by
          have hdiv : (1 + |(m : ℝ)|) ^ k / (1 + |(m : ℝ)|) ^ (k + 2) ≤ 1 / (1 + (m : ℝ) ^ 2) := by
            rw [pow_add, div_mul_eq_div_div, div_self (by positivity), one_div, one_div,
              inv_le_inv₀ (by positivity) (by positivity)]
            have : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs (m : ℝ)).symm
            nlinarith [abs_nonneg (m : ℝ)]
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hdiv (by positivity)
  choose w hwsum hwbd using hex
  have htsum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ∑' m : ℤ, u m p) :=
    contDiff_tsum hudiff (fun k _ ↦ hwsum k) (fun k m p _ ↦ hwbd k m p)
  refine htsum.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [((Metric.isOpen_ball (x := p₀.1) (ε := 1)).prod isOpen_univ).mem_nhds
    ⟨Metric.mem_ball_self zero_lt_one, trivial⟩] with p hp
  have hχ1 : χ p.1 = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.1)
  simp only [Gabor.zakTransform_def, u, hχ1, Complex.ofReal_one, one_mul]

/-- Every Schwartz function `f ∈ 𝓢(ℝ, ℂ)` maps under `vectorZak` to a vector-Zak section
`vectorZak f ∈ ℱ`. -/
theorem isVectorZakSection_vectorZak (f : 𝓢(ℝ, ℂ)) :
    IsVectorZakSection (vectorZak f) := by
  rw [isVectorZakSection_iff]
  refine ⟨?_, vectorZak_add_one_left f, vectorZak_add_one_right f⟩
  let e : (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    ((PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap).restrictScalars ℝ
  have heq : Function.uncurry (vectorZak f) =
      fun p : ℝ × ℝ ↦ e (fun i ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        if i = 0 then Gabor.zakTransform f p.1 (p.2 / 2)
        else Gabor.zakTransform f p.1 ((p.2 + 1) / 2)) := by
    ext ⟨x, ω⟩ i; simp [vectorZak_apply, e]
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hz := contDiff_zakTransform_schwartz f
  fin_cases i
  · exact contDiff_const.mul (hz.comp (contDiff_fst.prodMk (contDiff_snd.div_const 2)))
  · exact contDiff_const.mul (hz.comp (contDiff_fst.prodMk
      ((contDiff_snd.add contDiff_const).div_const 2)))

/-! ### Inversion of Vector-Zak Sections and Lemma `lem:analytic-zak` -/

/-- Pointwise inverse formula `(𝒵₂⁻¹ F)(t) = √2 ∫₀¹ F₀(t, 2θ) dθ`. -/
def vectorZakInvFun (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) (t : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, (Real.sqrt 2 : ℂ) * F t (2 * θ) 0

private def invKern (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) (p : ℝ × ℝ) : ℂ :=
  (Real.sqrt 2 : ℂ) * F p.1 (2 * p.2) 0

private lemma contDiff_invKern {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) : ContDiff ℝ (⊤ : ℕ∞) (invKern F) :=
  (contDiff_const (c := (Real.sqrt 2 : ℂ))).mul
    ((((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0).restrictScalars ℝ).contDiff.comp
      hF.contDiff).comp (contDiff_fst.prodMk ((contDiff_const (c := (2 : ℝ))).mul contDiff_snd)))

private lemma invKern_periodic_right {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (x θ : ℝ) : invKern F (x, θ + 1) = invKern F (x, θ) := by
  simp only [invKern, mul_add, mul_one]
  rw [show 2 * θ + 2 = (2 * θ + 1) + 1 by ring, hF.add_one_right, hF.add_one_right,
    mulVec2_pauliX_zero, mulVec2_pauliX_one]

private lemma invKern_add_int_left {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (k : ℤ) (x θ : ℝ) :
    invKern F (x + (k : ℝ), θ) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) * invKern F (x, θ) := by
  have hstep : ∀ y : ℝ, invKern F (y + 1, θ) =
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) * invKern F (y, θ) := fun y ↦ by
    simp only [invKern, hF.add_one_left, PiLp.smul_apply, smul_eq_mul, mulVec2_pauliZ_zero]
    rw [show Real.pi * Complex.I * ((2 * θ : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (θ : ℂ) by
      push_cast; ring]; ring
  have hstep_sub : ∀ y : ℝ, invKern F (y - 1, θ) =
      Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) * invKern F (y, θ) := fun y ↦ by
    have h := hstep (y - 1); rw [sub_add_cancel] at h
    calc invKern F (y - 1, θ)
        = Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) *
            (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) * invKern F (y - 1, θ)) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) * invKern F (y, θ) := by rw [← h]
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show x + (((n : ℤ) + 1 : ℤ) : ℝ) = (x + ((n : ℤ) : ℝ)) + 1 by push_cast; ring,
      hstep, ih, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  | pred n ih =>
    rw [show x + (((-n : ℤ) - 1 : ℤ) : ℝ) = (x + ((-n : ℤ) : ℝ)) - 1 by push_cast; ring,
      hstep_sub, ih, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

private lemma invKern_sub_int_left {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (k : ℤ) (x θ : ℝ) :
    invKern F (x - (k : ℝ), θ) =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) * invKern F (x, θ) := by
  simpa only [Int.cast_neg, ← sub_eq_add_neg, neg_mul, mul_neg] using
    invKern_add_int_left hF (-k) x θ

private lemma iteratedDeriv_prod_left {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (n : ℕ) (x θ : ℝ) :
    iteratedFDeriv ℝ n g (x, θ) (fun _ ↦ (1, 0)) = iteratedDeriv n (fun s ↦ g (s, θ)) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hd : Differentiable ℝ (iteratedFDeriv ℝ n g) :=
      (hg.iteratedFDeriv_right (m := 1) (mod_cast le_top)).differentiable (by simp)
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ n g (s, θ) (fun _ ↦ (1, 0)))
        (iteratedFDeriv ℝ (n + 1) g (x, θ) (fun _ ↦ (1, 0))) x := by
      let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℂ (fun _ ↦ (1, 0))
      have h1 := (L.hasFDerivAt.comp x ((hd (x, θ)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x θ))).hasDerivAt
      convert h1 using 1
      · rfl
      · simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousMultilinearMap.apply_apply]
        exact (iteratedFDeriv_succ_apply_left (f := g) (x := (x, θ)) (m := fun _ ↦ (1, 0))).symm
    rw [iteratedDeriv_succ, funext (fun s ↦ (ih s).symm), hcomp.deriv]

private lemma iteratedDeriv_prod_right {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (m : ℕ) (t θ : ℝ) :
    iteratedFDeriv ℝ m g (t, θ) (fun _ ↦ (0, 1)) = iteratedDeriv m (fun s ↦ g (t, s)) θ := by
  induction m generalizing θ with
  | zero => simp
  | succ m ih =>
    have hd : Differentiable ℝ (iteratedFDeriv ℝ m g) :=
      (hg.iteratedFDeriv_right (m := 1) (mod_cast le_top)).differentiable (by simp)
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ m g (t, s) (fun _ ↦ (0, 1)))
        (iteratedFDeriv ℝ (m + 1) g (t, θ) (fun _ ↦ (0, 1))) θ := by
      let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℂ (fun _ ↦ (0, 1))
      have h1 := (L.hasFDerivAt.comp θ ((hd (t, θ)).hasFDerivAt.comp θ
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t θ))).hasDerivAt
      convert h1 using 1
      · rfl
      · simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousMultilinearMap.apply_apply]
        exact (iteratedFDeriv_succ_apply_left (f := g) (x := (t, θ)) (m := fun _ ↦ (0, 1))).symm
    rw [iteratedDeriv_succ, funext (fun s ↦ (ih s).symm), hcomp.deriv]

private def invKernDeriv (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  iteratedFDeriv ℝ n (invKern F) p (fun _ ↦ (1, 0))

private lemma contDiff_invKernDeriv {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (invKernDeriv F n) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℂ (fun _ ↦ (1, 0))).contDiff.comp
    ((contDiff_invKern hF).iteratedFDeriv_right (by simp))

private lemma invKernDeriv_eq_iteratedDeriv {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (n : ℕ) (x θ : ℝ) :
    invKernDeriv F n (x, θ) = iteratedDeriv n (fun s : ℝ ↦ invKern F (s, θ)) x :=
  iteratedDeriv_prod_left (contDiff_invKern hF) n x θ

private lemma invKernDeriv_periodic_right {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (n : ℕ) (x θ : ℝ) :
    invKernDeriv F n (x, θ + 1) = invKernDeriv F n (x, θ) := by
  rw [invKernDeriv_eq_iteratedDeriv hF, invKernDeriv_eq_iteratedDeriv hF]
  congr 1 with s; exact invKern_periodic_right hF s θ

private lemma invKernDeriv_sub_int_left {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (n : ℕ) (k : ℤ) (x θ : ℝ) :
    invKernDeriv F n (x - (k : ℝ), θ) =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) * invKernDeriv F n (x, θ) := by
  rw [invKernDeriv_eq_iteratedDeriv hF, invKernDeriv_eq_iteratedDeriv hF,
    ← congrFun (iteratedDeriv_comp_sub_const (f := fun s : ℝ ↦ invKern F (s, θ)) (s := (k : ℝ))
      (n := n)) x]
  simp_rw [invKern_sub_int_left hF k _ θ, iteratedDeriv_const_mul_field]

private lemma hasDerivAt_integral_invKernDeriv {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..1, invKernDeriv F n (s, θ))
      (∫ θ in (0 : ℝ)..1, invKernDeriv F (n + 1) (x, θ)) x := by
  have h := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    ((contDiff_invKernDeriv hF n).contDiffOn.of_le (mod_cast le_top)) (x₀ := x) (a := 0) (b := 1)
    (Set.subset_univ _)).2
  convert h using 2
  ext θ
  have h1 : HasDerivAt (fun s : ℝ ↦ invKernDeriv F n (s, θ)) (invKernDeriv F (n + 1) (x, θ)) x := by
    rw [funext (fun s ↦ invKernDeriv_eq_iteratedDeriv hF n s θ),
      invKernDeriv_eq_iteratedDeriv hF (n + 1) x θ, iteratedDeriv_succ]
    have hsn : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ iteratedDeriv n (fun u ↦ invKern F (u, θ)) s) := by
      simp_rw [← invKernDeriv_eq_iteratedDeriv hF]
      exact (contDiff_invKernDeriv hF n).comp (contDiff_id.prodMk contDiff_const)
    exact (hsn.differentiable (by simp) x).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ invKernDeriv F n (s, θ))
      (fderiv ℝ (invKernDeriv F n) (x, θ) (1, 0)) x := by
    convert (HasFDerivAt.comp x (((contDiff_invKernDeriv hF n).differentiable (by simp)
      (x, θ)).hasFDerivAt) (hasFDerivAt_prodMk_left (𝕜 := ℝ) x θ)).hasDerivAt using 1
    · rfl
    · simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  exact (h2.unique h1).symm

private lemma iteratedDeriv_vectorZakInvFun {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (vectorZakInvFun F) x = ∫ θ in (0 : ℝ)..1, invKernDeriv F n (x, θ) := by
  induction n generalizing x with
  | zero => simp [vectorZakInvFun, invKernDeriv, invKern]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext (fun s ↦ ih s), (hasDerivAt_integral_invKernDeriv hF n x).deriv]

private lemma contDiff_vectorZakInvFun {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) : ContDiff ℝ (⊤ : ℕ∞) (vectorZakInvFun F) := by
  rw [← contDiffOn_univ]
  refine contDiffOn_of_differentiableOn_deriv fun m _ x _ ↦ ?_
  have hfun : iteratedDerivWithin m (vectorZakInvFun F) Set.univ =
      fun s ↦ ∫ θ in (0 : ℝ)..1, invKernDeriv F m (s, θ) := by
    ext s; rw [iteratedDerivWithin_univ, iteratedDeriv_vectorZakInvFun hF m s]
  rw [hfun]
  exact (hasDerivAt_integral_invKernDeriv hF m x).differentiableAt.differentiableWithinAt

private lemma iteratedDeriv_vectorZakInvFun_sub_int {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (n : ℕ) (k : ℤ) (t : ℝ) :
    iteratedDeriv n (vectorZakInvFun F) (t - (k : ℝ)) =
      fourierCoeffOn zero_lt_one (fun θ : ℝ ↦ invKernDeriv F n (t, θ)) k := by
  rw [iteratedDeriv_vectorZakInvFun hF n (t - k), fourierCoeffOn_eq_integral, sub_zero, one_div_one,
    one_smul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [invKernDeriv_sub_int_left hF n k t θ]
  simp only [fourier_coe_apply, smul_eq_mul, Complex.ofReal_one, div_one]
  congr 2; push_cast; ring

/-- The inverse map `vectorZakInv` sends every vector-Zak section `F ∈ ℱ` to a Schwartz function
`f ∈ 𝓢(ℝ, ℂ)`. -/
def vectorZakInv {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)} (hF : IsVectorZakSection F) :
    𝓢(ℝ, ℂ) where
  toFun := vectorZakInvFun F
  smooth' := contDiff_vectorZakInvFun hF
  decay' m n := by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have hcont0 : Continuous (invKernDeriv F n) := (contDiff_invKernDeriv hF n).continuous
    have hcontm : Continuous (fun p : ℝ × ℝ ↦
        iteratedDeriv m (fun θ : ℝ ↦ invKernDeriv F n (p.1, θ)) p.2) := by
      have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
          iteratedFDeriv ℝ m (invKernDeriv F n) p (fun _ ↦ (0, 1))) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℂ
          (fun _ ↦ (0, 1))).contDiff.comp
            ((contDiff_invKernDeriv hF n).iteratedFDeriv_right (by simp))
      simpa only [show (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ m (invKernDeriv F n) p (fun _ ↦ (0, 1))) =
          fun p : ℝ × ℝ ↦ iteratedDeriv m (fun θ : ℝ ↦ invKernDeriv F n (p.1, θ)) p.2 from
        funext fun p ↦ iteratedDeriv_prod_right (contDiff_invKernDeriv hF n) m p.1 p.2] using
        hsm.continuous
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hK : IsCompact K := (isCompact_Icc).prod isCompact_Icc
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont0.continuousOn
    obtain ⟨Mm, hMm⟩ := hK.exists_bound_of_continuousOn hcontm.continuousOn
    let M : ℝ := max (max M₀ Mm) 0
    have hM : 0 ≤ M := le_max_right _ _
    let C₀ : ℝ := (1 / (2 * Real.pi)) ^ m * M
    have hbd0 : ∀ (t : ℝ) (k : ℤ), t ∈ Set.Icc (0 : ℝ) 1 →
        |(k : ℝ)| ^ m * ‖iteratedDeriv n (vectorZakInvFun F) (t - k)‖ ≤ C₀ := fun t k ht ↦ by
      rw [iteratedDeriv_vectorZakInvFun_sub_int hF n k t]
      have hslice : ContDiff ℝ (m : ℕ) (fun θ : ℝ ↦ invKernDeriv F n (t, θ)) :=
        ((contDiff_invKernDeriv hF n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      have hfc := TauCeti.fourierCoeffOn_iteratedDeriv (T := (1 : ℝ)) hslice
        (fun θ ↦ invKernDeriv_periodic_right hF n t θ) 0 k le_rfl
      have hnorm : ‖fourierCoeffOn (lt_add_of_pos_right 0 zero_lt_one)
            (iteratedDeriv m fun θ ↦ invKernDeriv F n (t, θ)) k‖ ≤ M :=
        TauCeti.norm_fourierCoeffOn_le (lt_add_of_pos_right 0 zero_lt_one) (fun θ hθ ↦ by
          have hθ' : θ ∈ Set.Ioc (0 : ℝ) 1 := by simpa using hθ
          exact (hMm (t, θ) ⟨ht, Set.Ioc_subset_Icc_self hθ'⟩).trans
            ((le_max_right M₀ Mm).trans (le_max_left _ _))) k
      have hfc_eq : fourierCoeffOn zero_lt_one (fun θ ↦ invKernDeriv F n (t, θ)) k =
          fourierCoeffOn (lt_add_of_pos_right 0 zero_lt_one)
            (fun θ ↦ invKernDeriv F n (t, θ)) k := by
        simp only [fourierCoeffOn_eq_integral, zero_add]
      rw [hfc_eq]
      rcases eq_or_ne k 0 with rfl | hk
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simpa [C₀] using hnorm
        · simp only [Int.cast_zero, abs_zero, zero_pow hm.ne', zero_mul]; positivity
      · rw [hfc, norm_mul, norm_pow] at hnorm
        have h2pi : ‖(2 * Real.pi * Complex.I * (k : ℂ) / ((1 : ℝ) : ℂ))‖ =
            2 * Real.pi * |(k : ℝ)| := by
          simp [abs_of_pos Real.pi_pos]
        rw [h2pi, mul_pow] at hnorm
        have hne : (2 * Real.pi) ^ m ≠ 0 := by positivity
        calc |(k : ℝ)| ^ m * ‖fourierCoeffOn (lt_add_of_pos_right 0 zero_lt_one)
              (fun θ ↦ invKernDeriv F n (t, θ)) k‖
            = (1 / (2 * Real.pi)) ^ m * ((2 * Real.pi) ^ m * |(k : ℝ)| ^ m *
                ‖fourierCoeffOn (lt_add_of_pos_right 0 zero_lt_one)
                  (fun θ ↦ invKernDeriv F n (t, θ)) k‖) := by
                rw [div_pow, one_pow]; field_simp [hne]
          _ ≤ (1 / (2 * Real.pi)) ^ m * M := by gcongr
    have hbd1 : ∀ (t : ℝ) (k : ℤ), t ∈ Set.Icc (0 : ℝ) 1 →
        ‖iteratedDeriv n (vectorZakInvFun F) (t - k)‖ ≤ M := fun t k ht ↦ by
      rw [iteratedDeriv_vectorZakInvFun_sub_int hF n k t]
      exact TauCeti.norm_fourierCoeffOn_le zero_lt_one (fun θ hθ ↦
        (hM₀ (t, θ) ⟨ht, Set.Ioc_subset_Icc_self hθ⟩).trans
          ((le_max_left M₀ Mm).trans (le_max_left _ _))) k
    refine ⟨2 ^ m * (M + C₀), fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    let k : ℤ := -⌊x⌋
    let t : ℝ := x - (⌊x⌋ : ℝ)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),
      sub_le_iff_le_add'.mpr (Int.lt_floor_add_one x).le⟩
    have hx_eq : t - (k : ℝ) = x := by
      dsimp only [t, k]; rw [Int.cast_neg, sub_neg_eq_add, sub_add_cancel]
    have hxk : |x| ≤ 1 + |(k : ℝ)| := by
      have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      calc |x| = |t - (k : ℝ)| := by rw [hx_eq]
        _ ≤ |t| + |(k : ℝ)| := abs_sub _ _
        _ ≤ 1 + |(k : ℝ)| := by linarith
    have hpow : (1 + |(k : ℝ)|) ^ m * ‖iteratedDeriv n (vectorZakInvFun F) x‖ ≤
        2 ^ m * (M + C₀) := by
      rw [← hx_eq]
      rcases le_or_gt |(k : ℝ)| 1 with hk1 | hk1
      · have h1k : (1 + |(k : ℝ)|) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        calc (1 + |(k : ℝ)|) ^ m * ‖iteratedDeriv n (vectorZakInvFun F) (t - k)‖
            ≤ 2 ^ m * M := mul_le_mul h1k (hbd1 t k ht) (norm_nonneg _) (by positivity)
          _ ≤ 2 ^ m * (M + C₀) := by gcongr; exact le_add_of_nonneg_right (by positivity)
      · have h1k : 1 + |(k : ℝ)| ≤ 2 * |(k : ℝ)| := by linarith
        calc (1 + |(k : ℝ)|) ^ m * ‖iteratedDeriv n (vectorZakInvFun F) (t - k)‖
            ≤ (2 * |(k : ℝ)|) ^ m * ‖iteratedDeriv n (vectorZakInvFun F) (t - k)‖ := by gcongr
          _ = 2 ^ m * (|(k : ℝ)| ^ m * ‖iteratedDeriv n (vectorZakInvFun F) (t - k)‖) := by
                rw [mul_pow]; ring
          _ ≤ 2 ^ m * C₀ := by gcongr; exact hbd0 t k ht
          _ ≤ 2 ^ m * (M + C₀) := by gcongr; exact le_add_of_nonneg_left hM
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hxk m)
      (norm_nonneg _)).trans hpow

@[simp] theorem vectorZakInv_apply {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (t : ℝ) : vectorZakInv hF t = vectorZakInvFun F t := by rfl

private lemma zakTransform_vectorZakInv {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (x θ : ℝ) :
    Gabor.zakTransform (vectorZakInv hF) x θ = invKern F (x, θ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hcont : Continuous (fun s : ℝ ↦ invKern F (x, s)) :=
    (contDiff_invKern hF).continuous.comp (continuous_const.prodMk continuous_id)
  have hper : Function.Periodic (fun s : ℝ ↦ invKern F (x, s)) 1 :=
    fun s ↦ invKern_periodic_right hF x s
  let u : C(UnitAddCircle, ℂ) :=
    ⟨Function.Periodic.lift hper, continuous_coinduced_dom.mpr hcont⟩
  have hfc : ∀ k : ℤ, fourierCoeff u k = vectorZakInv hF (x - k) := fun k ↦ by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 u k, vectorZakInv_apply,
      ← iteratedDeriv_zero (f := vectorZakInvFun F),
      iteratedDeriv_vectorZakInvFun_sub_int hF 0 k x]
    simp only [fourierCoeffOn_eq_integral, zero_add, sub_zero, one_div_one, one_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [fourier_coe_apply, smul_eq_mul, sub_zero, Complex.ofReal_one, div_one]
    dsimp only [u, ContinuousMap.coe_mk, invKernDeriv, iteratedFDeriv_zero_apply]
    rw [Function.Periodic.lift_coe hper s]
  have hsum : Summable (fourierCoeff u) :=
    ((memWienerShiftSpace_of_schwartz (vectorZakInv hF)).summable_norm_shift x).of_norm_bounded
      fun k ↦ (by rw [hfc k] : ‖fourierCoeff u k‖ ≤ ‖vectorZakInv hF (x - k)‖)
  have hpt := (has_pointwise_sum_fourier_series_of_summable hsum (θ : UnitAddCircle)).tsum_eq
  have hcoe : u (θ : UnitAddCircle) = invKern F (x, θ) := Function.Periodic.lift_coe hper θ
  rw [hcoe] at hpt
  rw [Gabor.zakTransform_def, ← hpt]
  refine tsum_congr fun k ↦ ?_
  rw [hfc k, smul_eq_mul, fourier_coe_apply]
  congr 2; push_cast; ring

/-- Right inverse identity: `vectorZak (vectorZakInv hF) = F` for every `F ∈ ℱ`. -/
theorem vectorZak_vectorZakInv {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) (x ω : ℝ) : vectorZak (vectorZakInv hF) x ω = F x ω := by
  have hsqrt : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), Complex.ofReal_one]
  ext i; fin_cases i
  · change vectorZak (vectorZakInv hF) x ω 0 = F x ω 0
    rw [vectorZak_apply_zero, zakTransform_vectorZakInv hF, invKern, mul_div_cancel₀ _ two_ne_zero,
      ← mul_assoc, hsqrt, one_mul]
  · change vectorZak (vectorZakInv hF) x ω 1 = F x ω 1
    rw [vectorZak_apply_one, zakTransform_vectorZakInv hF, invKern,
      mul_div_cancel₀ _ two_ne_zero, ← mul_assoc, hsqrt, one_mul, hF.add_one_right,
      mulVec2_pauliX_zero]

/-- Left inverse identity: `vectorZakInv (isVectorZakSection_vectorZak f) = f` for every
`f ∈ 𝓢(ℝ, ℂ)`. -/
theorem vectorZakInv_vectorZak (f : 𝓢(ℝ, ℂ)) :
    vectorZakInv (isVectorZakSection_vectorZak f) = f := by
  ext t
  exact eq_of_vectorZak_eq_of_memWienerShiftSpace
    (vectorZakInv (isVectorZakSection_vectorZak f)).continuous f.continuous
    (memWienerShiftSpace_of_schwartz (vectorZakInv (isVectorZakSection_vectorZak f)))
    (memWienerShiftSpace_of_schwartz f)
    (vectorZak_vectorZakInv (isVectorZakSection_vectorZak f)) t

/-- Existence and uniqueness of Schwartz preimage (`lem:analytic-zak`, Part 1): for every
`F ∈ ℱ`, there exists a unique `f ∈ 𝓢(ℝ, ℂ)` with `vectorZak f = F`. -/
theorem existsUnique_schwartz_vectorZak_eq {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsVectorZakSection F) :
    ∃! f : 𝓢(ℝ, ℂ), ∀ x ω : ℝ, vectorZak f x ω = F x ω :=
  ⟨vectorZakInv hF, vectorZak_vectorZakInv hF, fun g hg ↦ by
    ext t
    exact eq_of_vectorZak_eq_of_memWienerShiftSpace g.continuous (vectorZakInv hF).continuous
      (memWienerShiftSpace_of_schwartz g) (memWienerShiftSpace_of_schwartz (vectorZakInv hF))
      (fun x ω ↦ (hg x ω).trans (vectorZak_vectorZakInv hF x ω).symm) t⟩

private lemma iteratedDeriv_comp_ofReal_strip {ρ : ℝ} (hρ : 0 < ρ) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h {ζ : ℂ | |ζ.im| < ρ}) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ h (s : ℂ)) t = iteratedDeriv n h (t : ℂ) := by
  have hcn : ContDiffOn ℂ (⊤ : ℕ∞) h {ζ : ℂ | |ζ.im| < ρ} :=
    hd.contDiffOn_of_finiteDimensional (isOpen_strip1D ρ)
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have htmem : (t : ℂ) ∈ {ζ : ℂ | |ζ.im| < ρ} := by
      rw [Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]; exact hρ
    have hdn : DifferentiableOn ℂ (iteratedDerivWithin n h {ζ : ℂ | |ζ.im| < ρ})
        {ζ : ℂ | |ζ.im| < ρ} :=
      hcn.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
        (isOpen_strip1D ρ).uniqueDiffOn
    have hda : DifferentiableAt ℂ (iteratedDeriv n h) (t : ℂ) := by
      refine (hdn.differentiableAt ((isOpen_strip1D ρ).mem_nhds htmem)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_strip1D ρ).mem_nhds htmem] with z hz
      exact (iteratedDerivWithin_of_isOpen (isOpen_strip1D ρ) hz).symm
    rw [iteratedDeriv_succ, funext (fun s ↦ ih s), iteratedDeriv_succ]
    exact (hda.hasDerivAt.comp_ofReal).deriv

/-- Gelfand–Shilov regularity of strip-holomorphic sections (`lem:analytic-zak`, Part 2):
if `F` is a strip-holomorphic vector-Zak section, then `vectorZakInv hF.isVectorZakSection`
belongs to `S_1^1(ℝ)`. -/
theorem isGelfandShilovS11_vectorZakInv {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsStripHoloSection F) :
    IsGelfandShilovS11 (vectorZakInv hF.isVectorZakSection) := by
  have hsec := hF.isVectorZakSection
  obtain ⟨ρ, hρ, Ftilde, hdiff, hext, _, hqp2⟩ := hF.exists_holoExt
  change IsGelfandShilovS11 (vectorZakInv hsec)
  let δ : ℝ := min (ρ / 3) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (by linarith)
  have h2δρ : 2 * δ < ρ := by linarith [min_le_left (ρ / 3) (1 / 4 : ℝ)]
  let hmkC2 : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun p ↦ mkC2 p.1 (2 * p.2)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp; ring
      cont := contDiff_mkC2_prod.continuous.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)) }
  let hproj0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) 0
  let hsmul : ℂ →L[ℂ] ℂ := (Real.sqrt 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  let Gtilde : ℂ → ℂ → ℂ := fun z₁ z₂ ↦ hsmul (hproj0 (Ftilde (hmkC2 (z₁, z₂))))
  have hanF : AnalyticOnNhd ℂ Ftilde (omegaStrip ρ) :=
    hdiff.analyticOnNhd_of_finiteDimensional (isOpen_omegaStrip ρ)
  let U : Set (ℂ × ℂ) := {z₁ : ℂ | |z₁.im| < ρ} ×ˢ {z₂ : ℂ | |z₂.im| < ρ / 2}
  have hmem_omega : ∀ p ∈ U, hmkC2 p ∈ omegaStrip ρ := fun p hp ↦ by
    change mkC2 p.1 (2 * p.2) ∈ omegaStrip ρ
    rw [mkC2_mem_omegaStrip_iff]
    have hp1 : |p.1.im| < ρ := hp.1
    have hp2 : |p.2.im| < ρ / 2 := hp.2
    refine ⟨hp1, ?_⟩
    have him : (2 * p.2).im = 2 * p.2.im := by simp
    rw [him, abs_mul, abs_of_pos two_pos]; linarith
  have hanG : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ Gtilde p.1 p.2) U := fun p hp ↦
    (hsmul.analyticAt _).comp ((hproj0.analyticAt _).comp
      ((hanF _ (hmem_omega p hp)).comp (f := ⇑hmkC2) (hmkC2.analyticAt p)))
  have hperG : ∀ (z₁ z₂ : ℂ), |z₁.im| < ρ → |z₂.im| < ρ / 2 →
      Gtilde z₁ (z₂ + 1) = Gtilde z₁ z₂ := by
    intro z₁ z₂ hz₁ hz₂
    have hz0 : hmkC2 (z₁, z₂) ∈ omegaStrip ρ := hmem_omega (z₁, z₂) ⟨hz₁, hz₂⟩
    have hz1 : hmkC2 (z₁, z₂) + Pi.single 1 1 ∈ omegaStrip ρ := by
      simpa using add_single_one_mem_omegaStrip hz0 1
    have hadd : mkC2 z₁ (2 * (z₂ + 1)) = mkC2 z₁ (2 * z₂) + Pi.single 1 1 + Pi.single 1 1 := by
      ext i; fin_cases i <;> simp; ring
    change (Real.sqrt 2 : ℂ) * Ftilde (mkC2 z₁ (2 * (z₂ + 1))) 0 =
      (Real.sqrt 2 : ℂ) * Ftilde (mkC2 z₁ (2 * z₂)) 0
    simp only [hadd]
    change (Real.sqrt 2 : ℂ) * Ftilde (hmkC2 (z₁, z₂) + Pi.single 1 1 + Pi.single 1 1) 0 =
      (Real.sqrt 2 : ℂ) * Ftilde (hmkC2 (z₁, z₂)) 0
    simp only [hqp2 _ hz1, hqp2 _ hz0, mulVec2_pauliX_zero, mulVec2_pauliX_one]
  have hperG_int : ∀ (k : ℤ) (z₁ z₂ : ℂ), |z₁.im| < ρ → |z₂.im| < ρ / 2 →
      Gtilde z₁ (z₂ + (k : ℂ)) = Gtilde z₁ z₂ := fun k z₁ z₂ hz₁ hz₂ ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show z₂ + (((n : ℤ) + 1 : ℤ) : ℂ) = (z₂ + ((n : ℤ) : ℂ)) + 1 by push_cast; ring,
        hperG z₁ _ hz₁ (by simpa using hz₂), ih]
    | pred n ih =>
      have h1 := hperG z₁ (z₂ + ((-n : ℤ) : ℂ) - 1) hz₁ (by simpa using hz₂)
      rw [sub_add_cancel] at h1
      rw [show z₂ + (((-n : ℤ) - 1 : ℤ) : ℂ) = z₂ + ((-n : ℤ) : ℂ) - 1 by push_cast; ring,
        ← h1, ih]
  let box : Set (ℝ × ℝ) → Set ℂ := fun S ↦
    (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) '' S
  let K₁ : Set ℂ := box (Set.Icc (-δ) (1 + δ) ×ˢ Set.Icc (-δ) δ)
  let K₂ : Set ℂ := box (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-δ) δ)
  have hK₁ : IsCompact K₁ := ((isCompact_Icc).prod isCompact_Icc).image (by fun_prop)
  have hK₂ : IsCompact K₂ := ((isCompact_Icc).prod isCompact_Icc).image (by fun_prop)
  have hK_sub : K₁ ×ˢ K₂ ⊆ U := by
    rintro ⟨z₁, z₂⟩ ⟨⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, hz₁⟩, ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, hz₂⟩⟩
    subst hz₁; subst hz₂
    refine ⟨?_, ?_⟩
    · change |((x₁ : ℂ) + (y₁ : ℂ) * Complex.I).im| < ρ
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      rw [abs_lt]; constructor <;> linarith [hy₁.1, hy₁.2, hδρ]
    · change |((x₂ : ℂ) + (y₂ : ℂ) * Complex.I).im| < ρ / 2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      rw [abs_lt]; constructor <;> linarith [hy₂.1, hy₂.2, h2δρ]
  obtain ⟨M₁, hM₁⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn
    (hanG.continuousOn.mono hK_sub)
  let M₀ : ℝ := max M₁ 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbdG : ∀ z₁ ∈ K₁, ∀ z₂ : ℂ, |z₂.im| ≤ δ → ‖Gtilde z₁ z₂‖ ≤ M₀ := by
    intro z₁ hz₁ z₂ hz₂
    let k : ℤ := ⌊z₂.re⌋
    let z₂' : ℂ := z₂ - (k : ℂ)
    have hz₂'_mem : z₂' ∈ K₂ := by
      refine ⟨(z₂'.re, z₂'.im), ⟨⟨?_, ?_⟩, abs_le.mp (by simpa [z₂'] using hz₂)⟩,
        Complex.re_add_im z₂'⟩
      · simp [z₂', k]
      · simp only [z₂', k, Complex.sub_re, Complex.intCast_re]
        exact sub_le_iff_le_add'.mpr (Int.lt_floor_add_one z₂.re).le
    have hz_mem := hK_sub (Set.mk_mem_prod hz₁ hz₂'_mem)
    have hz₁_strip : |z₁.im| < ρ := hz_mem.1
    have hz₂'_strip : |z₂'.im| < ρ / 2 := hz_mem.2
    have hshift : Gtilde z₁ z₂ = Gtilde z₁ z₂' := by
      simpa [z₂', sub_add_cancel] using hperG_int k z₁ z₂' hz₁_strip hz₂'_strip
    rw [hshift]
    exact (hM₁ (z₁, z₂') ⟨hz₁, hz₂'_mem⟩).trans (le_max_left _ _)
  have hmain : ∀ (t : ℝ) (k : ℤ) (n : ℕ), t ∈ Set.Icc (0 : ℝ) 1 →
      ‖iteratedDeriv n (vectorZakInvFun F) (t - k)‖ ≤
        (Nat.factorial n : ℝ) * M₀ / δ ^ n * Real.exp (-(2 * Real.pi * |(k : ℝ)| * δ)) := by
    intro t k n ht
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have hball_K₁ : Metric.closedBall (t : ℂ) δ ⊆ K₁ := fun w hw ↦ by
      rw [Metric.mem_closedBall, Complex.dist_eq] at hw
      have hre : |w.re - t| ≤ δ := by
        simpa using (Complex.abs_re_le_norm (w - t)).trans hw
      have him : |w.im| ≤ δ := by
        simpa using (Complex.abs_im_le_norm (w - t)).trans hw
      refine ⟨(w.re, w.im), ⟨⟨?_, ?_⟩, abs_le.mp him⟩, Complex.re_add_im w⟩ <;>
        linarith [abs_le.mp hre, ht.1, ht.2]
    let g : ℂ → ℂ := fun z₂ ↦ iteratedDeriv n (fun z₁ : ℂ ↦ Gtilde z₁ z₂) (t : ℂ)
    have hdiff₁ : ∀ z₂ : ℂ, |z₂.im| < ρ / 2 →
        DifferentiableOn ℂ (fun z₁ : ℂ ↦ Gtilde z₁ z₂) {z₁ : ℂ | |z₁.im| < ρ} := fun z₂ hz₂ z₁ hz₁ ↦
      ((hanG (z₁, z₂) ⟨hz₁, hz₂⟩).differentiableAt.comp (g := fun p : ℂ × ℂ ↦ Gtilde p.1 p.2)
        z₁ (hasFDerivAt_prodMk_left (𝕜 := ℂ) z₁ z₂).differentiableAt).differentiableWithinAt
    have h0_K₂ : (0 : ℂ) ∈ K₂ := by
      refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, by simp [hδ.le]⟩, by simp⟩
    have hball_strip : Metric.closedBall (t : ℂ) δ ⊆ {z₁ : ℂ | |z₁.im| < ρ} := fun z₁ hz₁ ↦
      (hK_sub (Set.mk_mem_prod (hball_K₁ hz₁) h0_K₂)).1
    have hcirc : ∀ z₂ : ℂ, |z₂.im| ≤ δ →
        g z₂ = ((Nat.factorial n : ℂ) / (2 * Real.pi * Complex.I)) *
          ∮ ζ in C((t : ℂ), δ), (1 / (ζ - (t : ℂ)) ^ (n + 1)) * Gtilde ζ z₂ := fun z₂ hz₂ ↦ by
      have hd_cb : DifferentiableOn ℂ (fun z₁ : ℂ ↦ Gtilde z₁ z₂) (Metric.closedBall (t : ℂ) δ) :=
        (hdiff₁ z₂ (by linarith [h2δρ])).mono hball_strip
      have hf := hd_cb.circleIntegral_one_div_sub_center_pow_smul hδ n
      rw [smul_eq_mul] at hf
      have hf' := congrArg (fun v ↦ ((Nat.factorial n : ℂ) / (2 * Real.pi * Complex.I)) * v) hf
      rw [← mul_assoc, show ((Nat.factorial n : ℂ) / (2 * Real.pi * Complex.I)) *
          (2 * Real.pi * Complex.I / (Nat.factorial n : ℂ)) = 1 by
        field_simp [Real.pi_ne_zero, Complex.I_ne_zero, Nat.factorial_ne_zero], one_mul] at hf'
      exact hf'.symm
    have hcauchy : ∀ z₂ : ℂ, |z₂.im| ≤ δ →
        ‖g z₂‖ ≤ (Nat.factorial n : ℝ) * M₀ / δ ^ n := fun z₂ hz₂ ↦ by
      rw [hcirc z₂ hz₂, norm_mul]
      have h2pi_norm : ‖(Nat.factorial n : ℂ) / (2 * Real.pi * Complex.I)‖ =
          (Nat.factorial n : ℝ) / (2 * Real.pi) := by
        simp [abs_of_pos Real.pi_pos]
      have hcirc_bd : ‖∮ ζ in C((t : ℂ), δ), (1 / (ζ - (t : ℂ)) ^ (n + 1)) * Gtilde ζ z₂‖ ≤
          (2 * Real.pi * δ) * (M₀ / δ ^ (n + 1)) :=
        circleIntegral.norm_integral_le_of_norm_le_const hδ.le fun ζ hζ ↦ by
          rw [Metric.mem_sphere, dist_eq_norm] at hζ
          have hG : ‖Gtilde ζ z₂‖ ≤ M₀ := hbdG ζ
            (hball_K₁ (Metric.sphere_subset_closedBall (Metric.mem_sphere.mpr (by
              simpa [dist_eq_norm] using hζ)))) z₂ hz₂
          rw [norm_mul, norm_div, norm_one, norm_pow, hζ]
          calc 1 / δ ^ (n + 1) * ‖Gtilde ζ z₂‖
              ≤ 1 / δ ^ (n + 1) * M₀ := by gcongr
            _ = M₀ / δ ^ (n + 1) := by ring
      rw [h2pi_norm]
      calc ((Nat.factorial n : ℝ) / (2 * Real.pi)) *
            ‖∮ ζ in C((t : ℂ), δ), (1 / (ζ - (t : ℂ)) ^ (n + 1)) * Gtilde ζ z₂‖
          ≤ ((Nat.factorial n : ℝ) / (2 * Real.pi)) * ((2 * Real.pi * δ) * (M₀ / δ ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left hcirc_bd (by positivity)
        _ = (Nat.factorial n : ℝ) * M₀ / δ ^ n := by
            rw [pow_succ]; field_simp [Real.pi_ne_zero, hδ.ne']
    have hdiff_g : DifferentiableOn ℂ g {z₂ : ℂ | |z₂.im| ≤ δ} := by
      let S : Set ℂ := {z₂ : ℂ | |z₂.im| ≤ δ}
      have han_ker : AnalyticOnNhd ℂ
          (fun p : ℂ × ℂ ↦ (1 / (p.2 - (t : ℂ)) ^ (n + 1)) * Gtilde p.2 p.1)
          (S ×ˢ Metric.sphere (t : ℂ) |δ|) := by
        rintro ⟨z₂, ζ⟩ ⟨hz₂, hζ⟩
        rw [abs_of_pos hδ] at hζ
        have hz₂' : |z₂.im| ≤ δ := hz₂
        have hζ_ne : ζ - (t : ℂ) ≠ 0 := by
          rw [Metric.mem_sphere, dist_eq_norm] at hζ
          exact norm_pos_iff.mp (hζ ▸ hδ)
        have hker1 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ 1 / (p.2 - (t : ℂ)) ^ (n + 1)) (z₂, ζ) :=
          analyticAt_const.div (((analyticAt_snd.sub analyticAt_const).pow (n + 1)))
            (pow_ne_zero _ hζ_ne)
        have hker2 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Gtilde p.2 p.1) (z₂, ζ) :=
          AnalyticAt.comp (g := fun p : ℂ × ℂ ↦ Gtilde p.1 p.2) (f := fun p : ℂ × ℂ ↦ (p.2, p.1))
            (hanG (ζ, z₂) ⟨hball_strip (Metric.sphere_subset_closedBall hζ), by
              change |z₂.im| < ρ / 2; linarith [hz₂', h2δρ]⟩)
            (analyticAt_snd.prod analyticAt_fst)
        exact hker1.mul hker2
      have han_int : AnalyticOnNhd ℂ (fun z₂ : ℂ ↦
          ∮ ζ in C((t : ℂ), δ), (1 / (ζ - (t : ℂ)) ^ (n + 1)) * Gtilde ζ z₂) S :=
        TauCeti.analyticOnNhd_circleIntegral han_ker
      have han_g : AnalyticOnNhd ℂ (fun z₂ : ℂ ↦ ((Nat.factorial n : ℂ) /
          (2 * Real.pi * Complex.I)) *
          ∮ ζ in C((t : ℂ), δ), (1 / (ζ - (t : ℂ)) ^ (n + 1)) * Gtilde ζ z₂) S :=
        fun z₂ hz₂ ↦ analyticAt_const.mul (han_int z₂ hz₂)
      exact han_g.differentiableOn.congr fun z₂ hz₂ ↦ hcirc z₂ hz₂
    have hper_g : ∀ z₂ : ℂ, |z₂.im| ≤ δ → g (z₂ + 1) = g z₂ := fun z₂ hz₂ ↦ by
      dsimp only [g]
      have hev : (fun z₁ : ℂ ↦ Gtilde z₁ (z₂ + 1)) =ᶠ[𝓝 (t : ℂ)] fun z₁ : ℂ ↦ Gtilde z₁ z₂ := by
        filter_upwards [(isOpen_strip1D ρ).mem_nhds (by simpa using hρ)] with z₁ hz₁
        exact hperG z₁ z₂ hz₁ (by linarith [hz₂, h2δρ])
      exact hev.iteratedDeriv_eq n
    have hg_real : ∀ θ : ℝ, invKernDeriv F n (t, θ) = g (θ : ℂ) := fun θ ↦ by
      rw [invKernDeriv_eq_iteratedDeriv hsec n t θ]
      have hfn : (fun s : ℝ ↦ invKern F (s, θ)) = fun s : ℝ ↦ Gtilde (s : ℂ) (θ : ℂ) := by
        ext s
        change (Real.sqrt 2 : ℂ) * F s (2 * θ) 0 =
          (Real.sqrt 2 : ℂ) * Ftilde (mkC2 (s : ℂ) (2 * (θ : ℂ))) 0
        have hpt : realPt s (2 * θ) = mkC2 (s : ℂ) (2 * (θ : ℂ)) :=
          funext fun i ↦ by fin_cases i <;> simp
        rw [← hext s (2 * θ), hpt]
      rw [hfn]
      exact iteratedDeriv_comp_ofReal_strip hρ (hdiff₁ (θ : ℂ) (by simpa using half_pos hρ)) n t
    have hper_u : Function.Periodic (fun θ ↦ invKernDeriv F n (t, θ)) 1 :=
      fun θ ↦ invKernDeriv_periodic_right hsec n t θ
    let u : UnitAddCircle → ℂ := Function.Periodic.lift hper_u
    have hu_real : ∀ θ : ℝ, u (θ : UnitAddCircle) = g (θ : ℂ) := fun θ ↦ by
      dsimp only [u]; rw [Function.Periodic.lift_coe hper_u θ, hg_real θ]
    have hfc := TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip (T := (1 : ℝ)) (f := u)
      (g := g) (M := (Nat.factorial n : ℝ) * M₀ / δ ^ n) hδ.le hu_real hper_g hdiff_g hcauchy k
    have hfc_eq : fourierCoeff u k = iteratedDeriv n (vectorZakInvFun F) (t - k) := by
      rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 u k,
        iteratedDeriv_vectorZakInvFun_sub_int hsec n k t]
      simp only [fourierCoeffOn_eq_integral, zero_add, sub_zero, one_div_one, one_smul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [u]; rw [Function.Periodic.lift_coe hper_u θ]
    rw [hfc_eq] at hfc
    simpa only [div_one] using hfc
  let Cgs : ℝ := M₀ * Real.exp (2 * Real.pi * δ)
  let Ags : ℝ := max δ⁻¹ (2 * Real.pi * δ)⁻¹
  rw [isGelfandShilovS11_iff]
  refine ⟨contDiff_vectorZakInvFun hsec, Cgs, by positivity, Ags,
    lt_of_lt_of_le (inv_pos.mpr hδ) (le_max_left _ _), fun m n x ↦ ?_⟩
  let k : ℤ := -⌊x⌋
  let t : ℝ := x - (⌊x⌋ : ℝ)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),
    sub_le_iff_le_add'.mpr (Int.lt_floor_add_one x).le⟩
  have hx_eq : t - (k : ℝ) = x := by
    dsimp only [t, k]; rw [Int.cast_neg, sub_neg_eq_add, sub_add_cancel]
  have hxk : |x| ≤ 1 + |(k : ℝ)| := by
    have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    calc |x| = |t - (k : ℝ)| := by rw [hx_eq]
      _ ≤ |t| + |(k : ℝ)| := abs_sub _ _
      _ ≤ 1 + |(k : ℝ)| := by linarith
  have hpow_fac : (1 + |(k : ℝ)|) ^ m ≤
      (2 * Real.pi * δ)⁻¹ ^ m * (Nat.factorial m : ℝ) *
        Real.exp (2 * Real.pi * δ * (1 + |(k : ℝ)|)) := by
    have hu : 0 ≤ (2 * Real.pi * δ) * (1 + |(k : ℝ)|) := by positivity
    have hexp := Real.pow_div_factorial_le_exp ((2 * Real.pi * δ) * (1 + |(k : ℝ)|)) hu m
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
    have hpos2 : 0 < (2 * Real.pi * δ) ^ m := by positivity
    calc (1 + |(k : ℝ)|) ^ m
        = (2 * Real.pi * δ)⁻¹ ^ m * ((2 * Real.pi * δ) ^ m * (1 + |(k : ℝ)|) ^ m) := by
          rw [inv_pow]; field_simp
      _ ≤ (2 * Real.pi * δ)⁻¹ ^ m * (Real.exp (2 * Real.pi * δ * (1 + |(k : ℝ)|)) *
            (Nat.factorial m : ℝ)) := by gcongr
      _ = (2 * Real.pi * δ)⁻¹ ^ m * (Nat.factorial m : ℝ) *
            Real.exp (2 * Real.pi * δ * (1 + |(k : ℝ)|)) := by ring
  have hderiv := hx_eq ▸ hmain t k n ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    show (⇑(vectorZakInv hsec) : ℝ → ℂ) = vectorZakInvFun F from
      funext (vectorZakInv_apply hsec)]
  calc |x| ^ m * ‖iteratedDeriv n (vectorZakInvFun F) x‖
      ≤ (1 + |(k : ℝ)|) ^ m * ‖iteratedDeriv n (vectorZakInvFun F) x‖ := by gcongr
    _ ≤ ((2 * Real.pi * δ)⁻¹ ^ m * (Nat.factorial m : ℝ) *
          Real.exp (2 * Real.pi * δ * (1 + |(k : ℝ)|))) *
          ((Nat.factorial n : ℝ) * M₀ / δ ^ n * Real.exp (-(2 * Real.pi * |(k : ℝ)| * δ))) :=
        mul_le_mul hpow_fac hderiv (norm_nonneg _) (by positivity)
    _ = Cgs * (2 * Real.pi * δ)⁻¹ ^ m * δ⁻¹ ^ n *
          (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) := by
        have heq : Real.exp (2 * Real.pi * δ * (1 + |(k : ℝ)|)) *
            Real.exp (-(2 * Real.pi * |(k : ℝ)| * δ)) = Real.exp (2 * Real.pi * δ) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [inv_pow, inv_pow]; dsimp only [Cgs]
        calc ((2 * Real.pi * δ) ^ m)⁻¹ * (Nat.factorial m : ℝ) *
              Real.exp (2 * Real.pi * δ * (1 + |(k : ℝ)|)) *
              ((Nat.factorial n : ℝ) * M₀ / δ ^ n * Real.exp (-(2 * Real.pi * |(k : ℝ)| * δ)))
            = M₀ * (Real.exp (2 * Real.pi * δ * (1 + |(k : ℝ)|)) *
                Real.exp (-(2 * Real.pi * |(k : ℝ)| * δ))) *
                ((2 * Real.pi * δ) ^ m)⁻¹ * (δ ^ n)⁻¹ * (Nat.factorial m : ℝ) *
                (Nat.factorial n : ℝ) := by ring
          _ = M₀ * Real.exp (2 * Real.pi * δ) * ((2 * Real.pi * δ) ^ m)⁻¹ * (δ ^ n)⁻¹ *
                (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) := by rw [heq]
    _ ≤ Cgs * Ags ^ m * Ags ^ n * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) := by
        gcongr
        · exact le_max_right _ _
        · exact le_max_left _ _
    _ = Cgs * Ags ^ (m + n) * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) := by
        rw [pow_add]; ring

/-- Gelfand–Shilov regularity (`lem:analytic-zak`, Part 2): any Schwartz function `f ∈ 𝓢(ℝ, ℂ)`
whose vector-Zak transform is strip-holomorphic belongs to `S_1^1(ℝ)`. -/
theorem isGelfandShilovS11_of_stripHolo {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (hF : IsStripHoloSection F) {f : 𝓢(ℝ, ℂ)} (hf : ∀ x ω : ℝ, vectorZak f x ω = F x ω) :
    IsGelfandShilovS11 f := by
  have hEq : f = vectorZakInv hF.isVectorZakSection := by
    ext t
    exact eq_of_vectorZak_eq_of_memWienerShiftSpace f.continuous
      (vectorZakInv hF.isVectorZakSection).continuous (memWienerShiftSpace_of_schwartz f)
      (memWienerShiftSpace_of_schwartz (vectorZakInv hF.isVectorZakSection))
      (fun x ω ↦ (hf x ω).trans (vectorZak_vectorZakInv hF.isVectorZakSection x ω).symm) t
  rw [hEq]
  exact isGelfandShilovS11_vectorZakInv hF

/-! ### Time-Frequency Intertwining (`lem:lattice-action`, `lem:irrational-action`) and `L²` -/

/-- Intertwining of arbitrary time-frequency shifts `M_b T_a` under `vectorZak`
(`lem:irrational-action`). -/
theorem vectorZak_timeFreqShiftFun (a b : ℝ) (f : ℝ → ℂ) (x ω : ℝ) :
    vectorZak (Gabor.timeFreqShiftFun a b f) x ω =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) •
        vectorZak f (x - a) (ω - 2 * b) := by
  have hzak (θ : ℝ) : Gabor.zakTransform (Gabor.timeFreqShiftFun a b f) x θ =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) *
        Gabor.zakTransform f (x - a) (θ - b) := by
    simp only [Gabor.zakTransform_def, Gabor.timeFreqShiftFun_apply, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * ((x - (k : ℝ) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((θ - b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [show x - (k : ℝ) - a = x - a - (k : ℝ) by ring]
    calc Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * ((x - (k : ℝ) : ℝ) : ℂ)) *
          f (x - a - (k : ℝ)) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))
        = (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * ((x - (k : ℝ) : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) *
            f (x - a - (k : ℝ)) := by ring
      _ = Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) *
            (f (x - a - (k : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((θ - b : ℝ) : ℂ))) := by
          rw [hexp]; ring
  ext i; fin_cases i
  · change vectorZak (Gabor.timeFreqShiftFun a b f) x ω 0 =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) *
        vectorZak f (x - a) (ω - 2 * b) 0
    rw [vectorZak_apply_zero, vectorZak_apply_zero, hzak,
      show ω / 2 - b = (ω - 2 * b) / 2 by ring]; ring
  · change vectorZak (Gabor.timeFreqShiftFun a b f) x ω 1 =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)) *
        vectorZak f (x - a) (ω - 2 * b) 1
    rw [vectorZak_apply_one, vectorZak_apply_one, hzak,
      show (ω + 1) / 2 - b = (ω - 2 * b + 1) / 2 by ring]; ring

private lemma vectorZakSection_shift_int {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    (h1 : ∀ x ω : ℝ,
      F (x + 1) ω = Complex.exp (Real.pi * Complex.I * ω) • mulVec2 pauliZ (F x ω))
    (h2 : ∀ x ω : ℝ, F x (ω + 1) = mulVec2 pauliX (F x ω)) (m n : ℤ) (x ω : ℝ) :
    F (x - (m : ℝ)) (ω - (n : ℝ)) =
      Complex.exp (-(Real.pi * Complex.I * (m : ℂ) * (ω : ℂ)) +
          Real.pi * Complex.I * ((m * n : ℤ) : ℂ)) •
        mulVec2 (pauliZPow m * pauliXPow n) (F x ω) := by
  have hω : ∀ (q : ℤ) (x' ω' : ℝ), F x' (ω' - (q : ℝ)) = mulVec2 (pauliXPow q) (F x' ω') := by
    intro q x' ω'
    have hstep1 : ∀ y : ℝ, F x' (y - 1) = mulVec2 pauliX (F x' y) := fun y ↦ by
      have h := h2 x' (y - 1); rw [sub_add_cancel] at h
      calc F x' (y - 1) = mulVec2 pauliX (mulVec2 pauliX (F x' (y - 1))) :=
            (mulVec2_pauliX_pauliX _).symm
        _ = mulVec2 pauliX (F x' y) := by rw [← h]
    induction q using Int.induction_on generalizing ω' with
    | zero => simp
    | succ k ih =>
      rw [show ω' - (((k : ℤ) + 1 : ℤ) : ℝ) = (ω' - 1) - ((k : ℤ) : ℝ) by push_cast; ring,
        ih, hstep1, ← mulVec2_mul, ← pauliXPow_one, ← pauliXPow_add]
    | pred k ih =>
      rw [show ω' - (((-k : ℤ) - 1 : ℤ) : ℝ) = (ω' + 1) - ((-k : ℤ) : ℝ) by push_cast; ring,
        ih, h2, ← mulVec2_mul, ← pauliXPow_one, ← pauliXPow_neg 1, ← pauliXPow_add,
        ← sub_eq_add_neg]
  have hx : ∀ (p : ℤ) (x' ω' : ℝ), F (x' - (p : ℝ)) ω' =
      Complex.exp (-(Real.pi * Complex.I * (p : ℂ) * (ω' : ℂ))) •
        mulVec2 (pauliZPow p) (F x' ω') := by
    intro p x' ω'
    have hstep_sub : ∀ y : ℝ, F (y - 1) ω' =
        Complex.exp (-(Real.pi * Complex.I * (ω' : ℂ))) • mulVec2 pauliZ (F y ω') := fun y ↦ by
      have h := h1 (y - 1) ω'; rw [sub_add_cancel] at h
      have h' := congrArg (fun v ↦
        Complex.exp (-(Real.pi * Complex.I * (ω' : ℂ))) • mulVec2 pauliZ v) h
      rw [mulVec2_smul, mulVec2_pauliZ_pauliZ, smul_smul, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_smul] at h'
      exact h'.symm
    induction p using Int.induction_on generalizing x' with
    | zero => simp
    | succ k ih =>
      rw [show x' - (((k : ℤ) + 1 : ℤ) : ℝ) = (x' - 1) - ((k : ℤ) : ℝ) by push_cast; ring,
        ih, hstep_sub, mulVec2_smul, smul_smul, ← Complex.exp_add, ← mulVec2_mul, ← pauliZPow_one,
        ← pauliZPow_add]
      congr 2; push_cast; ring
    | pred k ih =>
      rw [show x' - (((-k : ℤ) - 1 : ℤ) : ℝ) = (x' + 1) - ((-k : ℤ) : ℝ) by push_cast; ring,
        ih, h1, mulVec2_smul, smul_smul, ← Complex.exp_add, ← mulVec2_mul, ← pauliZPow_one,
        ← pauliZPow_neg 1, ← pauliZPow_add, ← sub_eq_add_neg]
      congr 2; push_cast; ring
  rw [hx m x (ω - n), hω n x ω, mulVec2_mul]
  congr 1; push_cast; ring_nf

/-- Half-lattice time-frequency shift intertwining (`lem:lattice-action`):
`𝒵₂ (M_{n/2} T_m f)(x, ω) = L_{m,n}(x, ω) (𝒵₂ f)(x, ω)`. -/
theorem vectorZak_timeFreqShiftFun_halfInt (m n : ℤ) (f : ℝ → ℂ) (x ω : ℝ) :
    vectorZak (Gabor.timeFreqShiftFun (m : ℝ) ((n : ℝ) / 2) f) x ω =
      mulVec2 (vectorZakMode m n x ω) (vectorZak f x ω) := by
  rw [vectorZak_timeFreqShiftFun, show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring,
    vectorZakSection_shift_int (vectorZak_add_one_left f) (vectorZak_add_one_right f) m n x ω,
    smul_smul, ← Complex.exp_add, vectorZakMode_def, smul_mulVec2]
  congr 1; congr 1; push_cast; ring

/-- Time-frequency shift as a continuous linear map on Schwartz space `𝓢(ℝ, ℂ)`. -/
def timeFreqShiftSchwartz (a b : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (x : ℂ)))
    (f.compSubConstCLM ℂ a)

@[simp] theorem timeFreqShiftSchwartz_apply (a b : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    timeFreqShiftSchwartz a b f x = Gabor.timeFreqShiftFun a b f x := by
  have htemp : Function.HasTemperateGrowth
      (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (s : ℂ))) := by
    refine ⟨((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
      ((contDiff_const (c := (2 * Real.pi * Complex.I * (b : ℂ) : ℂ))).mul
        Complex.ofRealCLM.contDiff), fun k ↦ ⟨0, (2 * Real.pi * |b|) ^ k, fun x ↦ ?_⟩⟩
    rw [pow_zero, mul_one,
      show (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (b : ℂ)) * (s : ℂ)) from
        funext fun s ↦ by ring_nf,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_const_mul, norm_mul, norm_pow,
      show ‖2 * Real.pi * Complex.I * (b : ℂ)‖ = 2 * Real.pi * |b| by
        simp [abs_of_pos Real.pi_pos],
      show ‖Complex.exp ((2 * Real.pi * Complex.I * (b : ℂ)) * (x : ℂ))‖ = 1 by
        rw [show (2 * Real.pi * Complex.I * (b : ℂ)) * (x : ℂ) =
          ((2 * Real.pi * b * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I], mul_one]
  rw [timeFreqShiftSchwartz, SchwartzMap.smulLeftCLM_apply_apply htemp,
    SchwartzMap.compSubConstCLM_apply, smul_eq_mul, Gabor.timeFreqShiftFun_apply]

private lemma memWienerShiftSpace_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, Gabor.MemWienerShiftSpace (g i)) :
    Gabor.MemWienerShiftSpace (fun t ↦ ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Gabor.MemWienerShiftSpace (0 : ℝ → ℂ)
    exact Gabor.memWienerShiftSpace_of_inv_one_add_sq aestronglyMeasurable_zero (C := 0) le_rfl
      fun _ ↦ by simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma vectorZak_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, Gabor.MemWienerShiftSpace (g i)) (x ω : ℝ) :
    vectorZak (fun t ↦ ∑ i ∈ s, g i t) x ω = ∑ i ∈ s, vectorZak (g i) x ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change vectorZak (0 : ℝ → ℂ) x ω = 0
    exact vectorZak_zero x ω
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [vectorZak_add (hg i (Finset.mem_insert_self i s))
      (memWienerShiftSpace_sum s g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma coeFn_sum_timeFreqShiftLp (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (f : 𝓢(ℝ, ℂ)) :
    (⇑(∑ mn ∈ I, a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2)
      (f.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ ∑ mn ∈ I, a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.Lp.coeFn_zero ℂ 2 volume
  | @insert mn J hmn ih =>
    rw [Finset.sum_insert hmn]
    have htoLp : f.toLp 2 volume = (f.memLp 2 volume).toLp ⇑f := rfl
    have hae1 : (⇑(a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2)
        (f.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
        fun t ↦ a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t := by
      filter_upwards [Lp.coeFn_smul (a mn)
        (Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2) (f.toLp 2 volume)),
        Gabor.coeFn_timeFreqShiftLp_toLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2)
          (f.memLp 2 volume)] with t h1 h2
      rw [htoLp] at h1 ⊢
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_add (a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2)
      (f.toLp 2 volume)) (∑ p ∈ J, a p • Gabor.timeFreqShiftLp (p.1 : ℝ) ((p.2 : ℝ) / 2)
      (f.toLp 2 volume)), hae1, ih] with t hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Finset.sum_insert hmn]

/-- Bridge to `L²(ℝ, ℂ)`: if a vector-Zak identity holds for `f ∈ 𝓢(ℝ, ℂ)` with `vectorZak f = F`,
then `Gabor.timeFreqShiftLp α β (f.toLp 2 volume)` equals the finite linear combination
`∑ (m, n) ∈ I, a (m, n) • Gabor.timeFreqShiftLp m (n / 2) (f.toLp 2 volume)`. -/
theorem timeFreqShiftLp_eq_sum_of_vectorZak_eq {F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)}
    {f : 𝓢(ℝ, ℂ)} (hf : ∀ x ω : ℝ, vectorZak f x ω = F x ω)
    (α β : ℝ) (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ)
    (hid : ∀ x ω : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (x : ℂ)) • F (x - α) (ω - 2 * β) =
        ∑ mn ∈ I, a mn • mulVec2 (vectorZakMode mn.1 mn.2 x ω) (F x ω)) :
    Gabor.timeFreqShiftLp α β (f.toLp 2 volume) =
      ∑ mn ∈ I, a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2) (f.toLp 2 volume) := by
  let lhsS : 𝓢(ℝ, ℂ) := timeFreqShiftSchwartz α β f
  let rhsS : 𝓢(ℝ, ℂ) := ∑ mn ∈ I, a mn • timeFreqShiftSchwartz (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f
  have hlhs_eq : (⇑lhsS : ℝ → ℂ) = Gabor.timeFreqShiftFun α β f := by
    ext t; exact timeFreqShiftSchwartz_apply α β f t
  have hrhs_eq : (⇑rhsS : ℝ → ℂ) =
      fun t ↦ ∑ mn ∈ I, a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t := by
    ext t; simp [rhsS]
  have hlhs_vz : ∀ x ω : ℝ, vectorZak lhsS x ω =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (x : ℂ)) • F (x - α) (ω - 2 * β) := by
    intro x ω; rw [hlhs_eq, vectorZak_timeFreqShiftFun, hf]
  have hrhs_vz : ∀ x ω : ℝ, vectorZak rhsS x ω =
      ∑ mn ∈ I, a mn • mulVec2 (vectorZakMode mn.1 mn.2 x ω) (F x ω) := by
    intro x ω
    rw [hrhs_eq, vectorZak_sum I _ fun mn _ ↦
      (memWienerShiftSpace_timeFreqShiftFun _ _ (memWienerShiftSpace_of_schwartz f)).const_mul _]
    refine Finset.sum_congr rfl fun mn _ ↦ ?_
    rw [vectorZak_const_mul, vectorZak_timeFreqShiftFun_halfInt, hf]
  have hpt : ∀ t : ℝ, lhsS t = rhsS t := eq_of_vectorZak_eq_of_memWienerShiftSpace
    lhsS.continuous rhsS.continuous (memWienerShiftSpace_of_schwartz lhsS)
    (memWienerShiftSpace_of_schwartz rhsS)
    (fun x ω ↦ by rw [hlhs_vz, hrhs_vz, hid])
  have hae_lhs : (⇑(Gabor.timeFreqShiftLp α β (f.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume] ⇑lhsS := by
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp α β (f.memLp 2 volume)] with t ht
    change (⇑(Gabor.timeFreqShiftLp α β ((f.memLp 2 volume).toLp ⇑f)) : ℝ → ℂ) t = _
    rw [ht, hlhs_eq]
  have hae_rhs : (⇑(∑ mn ∈ I, a mn •
      Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2) (f.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
      ⇑rhsS := by
    rw [hrhs_eq]
    exact coeFn_sum_timeFreqShiftLp I a f
  refine Lp.ext ?_
  filter_upwards [hae_lhs, hae_rhs] with t ht1 ht2
  rw [ht1, ht2, hpt t]

end Papers.arxiv_2608_13539
