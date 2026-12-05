module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.HomogSobolevMihlin
public import Papers.arxiv_2610_23591.LinearOperators

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Trilinear Navier--Stokes Estimates (`lem:basics` (i)) and Endpoint Counterexample

Formalization of Lemma 2.2 (i) (`\label{lem:basics}` (i),
`draft_34_submission.tex` lines 422–440) under standard Lean axioms: sharp gradient and
$\dot{W}^{1, p_3}$ ($1 < p_3 < \infty$) repairs, plus an explicit $(2, 2, \infty)$ endpoint
counterexample for $d \ge 2$ with $\nabla \cdot f = 0$.
-/

public noncomputable section
namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Smooth NSE Bilinear Form and $L^2$ Inner Product -/

/-- Smooth Navier--Stokes bilinear form $B(g, h) = -\Pi((g \cdot \nabla) h)$. -/
def smoothNseB {d : ℕ} (g h : Torus d → Vec d) : Torus d → Vec d := -leraySmooth (torusAdvect g h)

theorem smoothNseB_def {d : ℕ} (g h : Torus d → Vec d) :
    smoothNseB g h = -leraySmooth (torusAdvect g h) := by rfl

@[simp] theorem smoothNseB_apply {d : ℕ} (g h : Torus d → Vec d) (z : Torus d) :
    smoothNseB g h z = -leraySmooth (torusAdvect g h) z := by rfl

/-- Smoothness of `smoothNseB g h` for smooth periodic vector fields `g` and `h`. -/
theorem IsSmoothVec.smoothNseB {d : ℕ} {g h : Torus d → Vec d} (hg : IsSmoothVec g)
    (hh : IsSmoothVec h) : IsSmoothVec (smoothNseB g h) := (hg.torusAdvect hh).leraySmooth.neg

/-- Spatial $L^2(\mathbb{T}^d; \mathbb{R}^d)$ inner product $\langle f, u \rangle$. -/
def l2InnerVec {d : ℕ} (f u : Torus d → Vec d) : ℝ := ∫ z : Torus d, ⟪f z, u z⟫_ℝ

theorem l2InnerVec_def {d : ℕ} (f u : Torus d → Vec d) :
    l2InnerVec f u = ∫ z : Torus d, ⟪f z, u z⟫_ℝ := by rfl

private theorem integrable_of_cont {E : Type*} [NormedAddCommGroup E] {d : ℕ} {f : Torus d → E}
    (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem eq_of_mFourierCoeff_eq {d : ℕ} {f g : Torus d → ℝ} (hf : IsSmoothScalar f)
    (hg : IsSmoothScalar g) (h : ∀ n, mFourierCoeff (fun z ↦ (f z : ℂ)) n =
      mFourierCoeff (fun z ↦ (g z : ℂ)) n) : f = g := funext fun z ↦ Complex.ofReal_injective <|
  congrFun (TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq ((isSmoothScalar_def _).mp hf)
    ((isSmoothScalar_def _).mp hg) h) z

/-- Duality $\langle f, B(g, h) \rangle = -\langle \Pi f, (g \cdot \nabla) h \rangle$ for smooth
mean-zero `f` and smooth `g, h`. -/
theorem l2InnerVec_smoothNseB_eq {d : ℕ} {f g h : Torus d → Vec d}
    (hf : IsSmoothVec f) (hf0 : vecFourierCoeff f 0 = 0) (hg : IsSmoothVec g)
    (hh : IsSmoothVec h) :
    l2InnerVec f (smoothNseB g h) = -l2InnerVec (leraySmooth f) (torusAdvect g h) := by
  let v := torusAdvect g h; let c : Vec d := WithLp.toLp 2 fun i ↦ ∫ z : Torus d, v z i
  let v' : Torus d → Vec d := fun z ↦ v z - c
  have hv : IsSmoothVec v := hg.torusAdvect hh
  have hv' : IsSmoothVec v' := hv.sub (isSmoothVec_const c)
  have hv'n (n : Fin d → ℤ) :
      vecFourierCoeff v' n = if n = 0 then 0 else vecFourierCoeff v n := by
    ext i; rw [vecFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hi : Integrable fun z : Torus d ↦ mFourier (-n) z * (v z i : ℂ) := integrable_of_cont <|
      (mFourier (-n)).continuous.mul <|
        Complex.continuous_ofReal.comp ((isSmoothVec_def v).mp hv i).continuous
    have hc : Integrable fun z : Torus d ↦ mFourier (-n) z * (c i : ℂ) :=
      integrable_of_cont ((mFourier (-n)).continuous.mul continuous_const)
    simp_rw [v', PiLp.sub_apply, Complex.ofReal_sub, smul_eq_mul, mul_sub]
    rw [integral_sub hi hc, integral_mul_const, TauCeti.UnitAddTorus.integral_mFourier]
    by_cases hn : n = 0 <;> simp [hn, c, UnitAddTorus.mFourier_zero, integral_complex_ofReal,
      vecFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hv'0 : vecFourierCoeff v' 0 = 0 := by simpa using hv'n 0
  have hleray : leraySmooth v = leraySmooth v' := funext fun z ↦ by
    ext i; refine congrFun (eq_of_mFourierCoeff_eq ((isSmoothVec_def _).mp hv.leraySmooth i)
      ((isSmoothVec_def _).mp hv'.leraySmooth i) fun n ↦ ?_) z
    simp only [← vecFourierCoeff_apply, vecFourierCoeff_leraySmooth hv,
      vecFourierCoeff_leraySmooth hv', hv'n]; rcases eq_or_ne n 0 with rfl | hn <;> simp [*]
  have hc0 : ∫ z : Torus d, ⟪leraySmooth f z, c⟫_ℝ = 0 := by
    rw [show (fun z : Torus d ↦ ⟪leraySmooth f z, c⟫_ℝ) = fun z ↦ ∑ i, leraySmooth f z i * c i
        from funext fun z ↦ by simp [PiLp.inner_apply, mul_comm], integral_finsetSum Finset.univ
      fun i _ ↦ ((isSmoothVec_def _).mp hf.leraySmooth i).integrable.mul_const _]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_mul_const, show ∫ z : Torus d, leraySmooth f z i = 0 from by
        simpa [vecFourierCoeff_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          UnitAddTorus.mFourier_zero, integral_complex_ofReal] using
          congrArg (fun u : CVec d ↦ u i) (vecFourierCoeff_leraySmooth_zero hf), zero_mul]
  have hpt (z : Torus d) : ⟪f z, smoothNseB g h z⟫_ℝ = -⟪f z, leraySmooth v' z⟫_ℝ := by
    rw [smoothNseB_apply, hleray, inner_neg_right]
  rw [l2InnerVec_def, funext hpt, integral_neg, ← Hdot.inner_ofSmooth_zero hf hf0
    hv'.leraySmooth (vecFourierCoeff_leraySmooth_zero hv'), ofSmooth_leraySmooth 0 hv' hv'0,
    ← inner_lerayProj_left, ← ofSmooth_leraySmooth 0 hf hf0, Hdot.inner_ofSmooth_zero
    hf.leraySmooth (vecFourierCoeff_leraySmooth_zero hf) hv' hv'0, l2InnerVec_def]
  simp_rw [v', inner_sub_right]
  rw [integral_sub (integrable_of_cont <| Continuous.inner (𝕜 := ℝ) hf.leraySmooth.continuous
    hv.continuous) (integrable_of_cont <| Continuous.inner (𝕜 := ℝ) hf.leraySmooth.continuous
      continuous_const), hc0, sub_zero]

/-! ### 2. Sharp Gradient and $\dot{W}^{1, p_3}$ Trilinear Estimates (`lem:basics` (i)) -/

private def matVecMul {d : ℕ} (v : Vec d) (M : Mat d) : Vec d :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin d, v j * M (j, i)

private theorem abs_l2InnerVec_torusAdvect_le {d : ℕ} {p₁ p₂ p₃ : ℝ≥0∞}
    (hp_sum : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1) (u g h : Torus d → Vec d) (hu : IsSmoothVec u)
    (hg : IsSmoothVec g) (hh : IsSmoothVec h) : |l2InnerVec u (torusAdvect g h)| ≤
      (eLpNorm u p₁ volume).toReal * (eLpNorm g p₂ volume).toReal *
        (eLpNorm (torusVecGrad h) p₃ volume).toReal := by
  let q : ℝ≥0∞ := (p₂⁻¹ + p₃⁻¹)⁻¹
  have : ENNReal.HolderTriple p₂ p₃ q := ENNReal.HolderTriple.of p₂ p₃
  have : ENNReal.HolderTriple p₁ q 1 := ⟨by simpa [q, inv_inv, add_assoc] using hp_sum⟩
  have hmv : Continuous (Function.uncurry (matVecMul (d := d))) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp <| continuous_pi fun i ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ((PiLp.continuous_apply 2 _ j).comp
        continuous_fst).mul ((PiLp.continuous_apply 2 _ (j, i)).comp continuous_snd)
  have hnorm_mv (v : Vec d) (M : Mat d) : ‖matVecMul v M‖ ≤ ‖v‖ * ‖M‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; simpa [matVecMul, Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ v j) (fun j ↦ M (j, i))
  have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun x y : Vec d ↦ ⟪x, y⟫_ℝ) 1
    (Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd) hu.continuous.aestronglyMeasurable
    (hg.torusAdvect hh).continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (u z) (torusAdvect g h z))
    (μ := volume) (p := p₁) (q := q) (r := 1)
  have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm matVecMul 1 hmv
    hg.continuous.aestronglyMeasurable hh.torusVecGrad.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by simpa using hnorm_mv (g z) (torusVecGrad h z))
    (μ := volume) (p := p₂) (q := p₃) (r := q)
  simp only [ENNReal.coe_one, one_mul] at h1 h2
  rw [show (fun z ↦ matVecMul (g z) (torusVecGrad h z)) = torusAdvect g h from by
    ext z i; simp [matVecMul]] at h2
  have hfin {E : Type} [NormedAddCommGroup E] {F : Torus d → E} (hF : Continuous F) (p : ℝ≥0∞) :
      eLpNorm F p (volume : Measure (Torus d)) ≠ ⊤ :=
    (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
  have hint := integrable_of_cont <|
    Continuous.inner (𝕜 := ℝ) hu.continuous (hg.torusAdvect hh).continuous
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hfin hu.continuous
    p₁) (hfin hg.continuous p₂)) (hfin hh.torusVecGrad.continuous p₃))
    (h1.trans <| by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      norm_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul] at htoReal
  exact abs_integral_le_integral_abs.trans (by simpa [Real.norm_eq_abs] using htoReal)

/-- Sharp gradient-norm trilinear estimate for `\label{lem:basics}` (i) when $1 < p_1 < \infty$. -/
theorem abs_l2InnerVec_smoothNseB_le_grad {d : ℕ} (hd : 1 ≤ d) {p₁ p₂ p₃ : ℝ≥0∞}
    (_hp₁ : 1 ≤ p₁) (_hp₂ : 1 ≤ p₂) (_hp₃ : 1 ≤ p₃) (hp_sum : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1)
    (hp₁_open : 1 < p₁ ∧ p₁ ≠ ∞) :
    ∃ C > 0, ∀ (f g h : Torus d → Vec d), IsSmoothVec f → vecFourierCoeff f 0 = 0 →
      IsSmoothVec g → vecFourierCoeff g 0 = 0 → IsSmoothVec h → vecFourierCoeff h 0 = 0 →
      |l2InnerVec f (smoothNseB g h)| ≤ C * (eLpNorm f p₁ volume).toReal *
        (eLpNorm g p₂ volume).toReal * (eLpNorm (torusVecGrad h) p₃ volume).toReal := by
  obtain ⟨C, hC0, hC⟩ := eLpNorm_leraySmooth_le hd hp₁_open.1 hp₁_open.2
  refine ⟨C, hC0, fun f g h hf hf0 hg _ hh _ ↦ ?_⟩
  rw [l2InnerVec_smoothNseB_eq hf hf0 hg hh, abs_neg]
  exact (abs_l2InnerVec_torusAdvect_le hp_sum _ g h hf.leraySmooth hg hh).trans <| by
    rw [mul_assoc, mul_assoc]; gcongr; exact hC f hf hf0

/-- Sharp gradient-norm trilinear estimate for `\label{lem:basics}` (i) when
$\nabla \cdot f = 0$. -/
theorem abs_l2InnerVec_smoothNseB_le_grad_of_divFree {d : ℕ} {p₁ p₂ p₃ : ℝ≥0∞}
    (_hp₁ : 1 ≤ p₁) (_hp₂ : 1 ≤ p₂) (_hp₃ : 1 ≤ p₃) (hp_sum : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1)
    (f g h : Torus d → Vec d) (hf : IsSmoothVec f) (hf0 : vecFourierCoeff f 0 = 0)
    (hf_div : torusDiv f = 0) (hg : IsSmoothVec g) (hh : IsSmoothVec h) :
    |l2InnerVec f (smoothNseB g h)| ≤ (eLpNorm f p₁ volume).toReal *
      (eLpNorm g p₂ volume).toReal * (eLpNorm (torusVecGrad h) p₃ volume).toReal := by
  rw [l2InnerVec_smoothNseB_eq hf hf0 hg hh, leraySmooth_eq_self_of_torusDiv_zero hf hf_div hf0,
    abs_neg]; exact abs_l2InnerVec_torusAdvect_le hp_sum f g h hf hg hh

/-- Repaired `\label{lem:basics}` (i) in $\dot{W}^{1, p_3}$ under
$1 < p_3 < \infty$. -/
theorem abs_l2InnerVec_smoothNseB_le_homogWspNorm {d : ℕ} (hd : 1 ≤ d)
    {p₁ p₂ p₃ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₃ : 1 < p₃ ∧ p₃ ≠ ∞)
    (hp_sum : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1) :
    ∃ C > 0, ∀ (f g h : Torus d → Vec d), IsSmoothVec f → vecFourierCoeff f 0 = 0 →
      IsSmoothVec g → vecFourierCoeff g 0 = 0 → IsSmoothVec h → vecFourierCoeff h 0 = 0 →
      ((1 < p₁ ∧ p₁ ≠ ∞) ∨ torusDiv f = 0) →
      |l2InnerVec f (smoothNseB g h)| ≤ C * (eLpNorm f p₁ volume).toReal *
        (eLpNorm g p₂ volume).toReal * homogWspNorm 1 p₃ h := by
  obtain ⟨Cg, hCg0, hCg⟩ := eLpNorm_torusVecGrad_le_homogWspNorm hd hp₃.1 hp₃.2
  by_cases hp₁o : 1 < p₁ ∧ p₁ ≠ ∞
  · obtain ⟨Cl, hCl0, hCl⟩ := abs_l2InnerVec_smoothNseB_le_grad hd hp₁ hp₂ hp₃.1.le hp_sum hp₁o
    exact ⟨Cl * Cg, mul_pos hCl0 hCg0, fun f g h hf hf0 hg hg0 hh hh0 _ ↦ ((hCl f g h hf hf0 hg
      hg0 hh hh0).trans (mul_le_mul_of_nonneg_left (hCg h hh hh0) (by positivity))).trans_eq
      (by ring)⟩
  · exact ⟨Cg, hCg0, fun f g h hf hf0 hg _ hh hh0 hor ↦
      ((abs_l2InnerVec_smoothNseB_le_grad_of_divFree hp₁ hp₂ hp₃.1.le hp_sum f g h hf hf0
        (hor.resolve_left hp₁o) hg hh).trans
        (mul_le_mul_of_nonneg_left (hCg h hh hh0) (by positivity))).trans_eq (by ring)⟩

/-! ### 3. Uniform Bound on the Conjugate Dirichlet Sine Sum -/

private theorem abs_sum_Ico_diff_mul_le {f a : ℕ → ℝ} (M r : ℕ) (hf : ∀ j, |f j| ≤ 1)
    (ha_nn : ∀ j, M ≤ j → 0 ≤ a j) (ha_anti : ∀ j, M ≤ j → a (j + 1) ≤ a j) :
    |∑ j ∈ Finset.Ico M (M + r), (f j - f (j + 1)) * a j| ≤ 2 * a M := by
  have hid (g : ℕ → ℝ) (n : ℕ) : ∑ j ∈ Finset.Ico M (M + n), (g j - g (j + 1)) * a j =
      g M * a M - g (M + n) * a (M + n) -
        ∑ j ∈ Finset.Ico M (M + n), g (j + 1) * (a j - a (j + 1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih,
        Finset.sum_Ico_succ_top (by omega)]; ring
  have hsub : ∑ j ∈ Finset.Ico M (M + r), (a j - a (j + 1)) = a M - a (M + r) := by
    have h1 := hid (fun _ ↦ 1) r
    simp only [sub_self, zero_mul, Finset.sum_const_zero, one_mul] at h1; linarith
  have hterm (k : ℕ) (hk : M ≤ k) : |f k * a k| ≤ a k := by
    rw [abs_mul, abs_of_nonneg (ha_nn _ hk)]; exact mul_le_of_le_one_left (ha_nn _ hk) (hf _)
  have h2 : |∑ j ∈ Finset.Ico M (M + r), f (j + 1) * (a j - a (j + 1))| ≤ a M - a (M + r) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
      have hd := sub_nonneg.mpr (ha_anti j (Finset.mem_Ico.mp hj).1)
      rw [abs_mul, abs_of_nonneg hd]; exact mul_le_of_le_one_left hd (hf _))).trans_eq hsub
  rw [hid f r]; exact (abs_sub _ _).trans (by
    linarith [(abs_sub _ _).trans (add_le_add (hterm M le_rfl) (hterm (M + r) (by omega)))])

private theorem abs_sum_sin_div_le_of_Ioc_pi (N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 8 := by
  let K : ℕ := min N ⌊1 / θ⌋₊; have hKN : K ≤ N := min_le_left _ _
  have hhead : |∑ k ∈ Finset.Ico 1 (K + 1), Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 1 := by
    have hKθ : (K : ℝ) * θ ≤ 1 := (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
      (min_le_right _ _)).trans (Nat.floor_le (by positivity))) hθ0.le).trans_eq
      (div_mul_cancel₀ 1 hθ0.ne')
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)).trans
      (by simpa [Nat.card_Ico] using hKθ : (∑ _k ∈ Finset.Ico 1 (K + 1), θ) ≤ 1)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1
    rw [abs_div, abs_of_pos hkpos]; exact (div_le_iff₀ hkpos).mpr <| (Real.abs_sin_le_abs
      (x := (k : ℝ) * θ)).trans_eq <| by rw [abs_mul, abs_of_pos hkpos, abs_of_pos hθ0, mul_comm]
  have htail : |∑ k ∈ Finset.Ico (K + 1) (N + 1), Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ Real.pi := by
    rcases eq_or_lt_of_le hKN with hEq | hlt
    · simp [hEq, Real.pi_pos.le]
    · have hinv : ((K + 1 : ℕ) : ℝ)⁻¹ < θ := by
        rw [Nat.cast_add, Nat.cast_one, inv_lt_comm₀ (by positivity) hθ0, ← one_div,
          show K = ⌊1 / θ⌋₊ from by dsimp only [K] at hlt ⊢; omega]; exact Nat.lt_floor_add_one _
      have hsin_lo : θ / Real.pi ≤ Real.sin (θ / 2) := (by ring : θ / Real.pi =
        2 / Real.pi * (θ / 2)).symm ▸ Real.mul_le_sin (half_pos hθ0).le (by linarith)
      have hsin_pos : 0 < Real.sin (θ / 2) := lt_of_lt_of_le (div_pos hθ0 Real.pi_pos) hsin_lo
      have hstep (j : ℕ) : 2 * Real.sin (θ / 2) * (Real.sin ((j : ℝ) * θ) / (j : ℝ)) =
          (Real.cos (((j : ℝ) - 1 / 2) * θ) - Real.cos ((((j + 1 : ℕ) : ℝ) - 1 / 2) * θ)) *
            (j : ℝ)⁻¹ := by
        rw [show ((j : ℝ) - 1 / 2) * θ = (j : ℝ) * θ - θ / 2 by ring,
          show (((j + 1 : ℕ) : ℝ) - 1 / 2) * θ = (j : ℝ) * θ + θ / 2 by push_cast; ring,
          Real.cos_sub, Real.cos_add]; ring
      have hbd : 2 * Real.sin (θ / 2) *
          |∑ j ∈ Finset.Ico (K + 1) (N + 1), Real.sin ((j : ℝ) * θ) / (j : ℝ)| ≤ 2 * θ := by
        rw [← abs_of_pos (mul_pos two_pos hsin_pos), ← abs_mul, Finset.mul_sum,
          show N + 1 = (K + 1) + (N - K) by omega]; simp_rw [hstep]
        exact (abs_sum_Ico_diff_mul_le (K + 1) (N - K) (fun _ ↦ Real.abs_cos_le_one _)
          (fun _ _ ↦ by positivity) (fun j hj ↦ inv_anti₀ (Nat.cast_pos.mpr (by omega))
          (by push_cast; linarith))).trans (by linarith)
      exact le_of_mul_le_mul_left (hbd.trans (by
        linarith [(div_le_iff₀' Real.pi_pos).mp hsin_lo])) (mul_pos two_pos hsin_pos)
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from by ext; simp,
    ← Finset.sum_Ico_consecutive _ (Nat.le_add_left 1 K) (Nat.succ_le_succ hKN)]
  exact (abs_add_le _ _).trans (by linarith [Real.pi_lt_four])

/-- Uniform bound $|\sum_{k=1}^N \frac{\sin(k \theta)}{k}| \le 8$ for all $N, \theta$. -/
theorem abs_sum_sin_div_le (N : ℕ) (θ : ℝ) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ)| ≤ 8 := by
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋; let φ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hφ0 : 0 ≤ φ := sub_nonneg.mpr <| (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hφ2pi : φ < 2 * Real.pi := sub_lt_iff_lt_add'.mpr <| by
    linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
  have hsh : ∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * θ) / (k : ℝ) = ∑ k ∈ Finset.Icc 1 N,
      Real.sin ((k : ℝ) * φ) / (k : ℝ) := Finset.sum_congr rfl fun k _ ↦ by
    rw [show (k : ℝ) * θ = (k : ℝ) * φ + ((k : ℤ) * m : ℤ) * (2 * Real.pi) by
      simp only [φ, Int.cast_mul, Int.cast_natCast]; ring, Real.sin_add_int_mul_two_pi]
  rw [hsh]; rcases le_or_gt φ Real.pi with hφpi | hpiφ
  · exact (eq_or_lt_of_le hφ0).elim (fun h ↦ by simp [← h]) (abs_sum_sin_div_le_of_Ioc_pi N · hφpi)
  · have hneg : ∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * φ) / (k : ℝ) =
        -(∑ k ∈ Finset.Icc 1 N, Real.sin ((k : ℝ) * (2 * Real.pi - φ)) / (k : ℝ)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (k : ℝ) * φ = -((k : ℝ) * (2 * Real.pi - φ)) + (k : ℤ) * (2 * Real.pi) by
          simp only [Int.cast_natCast]; ring, Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_div]
    rw [hneg, abs_neg]; exact abs_sum_sin_div_le_of_Ioc_pi N (by linarith) (by linarith)

/-! ### 4. Endpoint Counterexample at $(p_1, p_2, p_3) = (2, 2, \infty)$ -/

/-- Scalar profile $\varphi_N(z) = N^{-1/2} \sum_{m=1}^{2N} \cos(2\pi m z_0)$. -/
def cePhi {d : ℕ} (hd : 2 ≤ d) (N : ℕ) : Torus d → ℝ := fun z ↦ (N : ℝ) ^ (-1 / 2 : ℝ) *
  ∑ m ∈ Finset.Icc 1 (2 * N), (mFourier (Pi.single ⟨0, by omega⟩ (m : ℤ)) z).re

/-- Scalar profile $u_N(z) = \sum_{k=1}^{N} k^{-2} \sin(2\pi k z_0)$. -/
def ceU {d : ℕ} (hd : 2 ≤ d) (N : ℕ) : Torus d → ℝ := fun z ↦
  ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ * (mFourier (Pi.single ⟨0, by omega⟩ (k : ℤ)) z).im

/-- Counterexample test vector field $f_N(z) = \varphi_N(z) e_1$. -/
def ceF (d N : ℕ) : Torus d → Vec d :=
  if hd : 2 ≤ d then fun z ↦ cePhi hd N z • WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ (1 : ℝ)) else 0

theorem ceF_def (d N : ℕ) : ceF d N = if hd : 2 ≤ d then
    fun z ↦ cePhi hd N z • WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ (1 : ℝ)) else 0 := by rfl

/-- Counterexample advecting vector field $g_N(z) = \varphi_N(z) e_0$. -/
def ceG (d N : ℕ) : Torus d → Vec d :=
  if hd : 2 ≤ d then fun z ↦ cePhi hd N z • WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ)) else 0

theorem ceG_def (d N : ℕ) : ceG d N = if hd : 2 ≤ d then
    fun z ↦ cePhi hd N z • WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ)) else 0 := by rfl

/-- Counterexample advected vector field $h_N(z) = u_N(z) e_1$. -/
def ceH (d N : ℕ) : Torus d → Vec d :=
  if hd : 2 ≤ d then fun z ↦ ceU hd N z • WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ (1 : ℝ)) else 0

theorem ceH_def (d N : ℕ) : ceH d N = if hd : 2 ≤ d then
    fun z ↦ ceU hd N z • WithLp.toLp 2 (Pi.single ⟨1, by omega⟩ (1 : ℝ)) else 0 := by rfl

private abbrev ceCos {d : ℕ} (e : Fin d) (k : ℤ) (z : Torus d) : ℝ :=
  (mFourier (Pi.single e k) z).re

private abbrev ceSin {d : ℕ} (e : Fin d) (k : ℤ) (z : Torus d) : ℝ :=
  (mFourier (Pi.single e k) z).im

private abbrev ceUnit {d : ℕ} (e : Fin d) : Vec d := WithLp.toLp 2 (Pi.single e (1 : ℝ))

private theorem isSmoothScalar_cePhi {d : ℕ} (hd : 2 ≤ d) (N : ℕ) : IsSmoothScalar (cePhi hd N) :=
  (isSmoothScalar_sum _ fun _ _ ↦ isSmoothScalar_mFourier_re _).smul _

private theorem isSmoothScalar_ceU {d : ℕ} (hd : 2 ≤ d) (N : ℕ) : IsSmoothScalar (ceU hd N) :=
  isSmoothScalar_sum _ fun _ _ ↦ (isSmoothScalar_mFourier_im _).smul _

private theorem mFourierCoeff_sum_mul {d : ℕ} (s : Finset ℕ) (c : ℕ → ℝ) (φ : ℕ → Torus d → ℝ)
    (hφ : ∀ k ∈ s, IsSmoothScalar (φ k)) (n : Fin d → ℤ) :
    mFourierCoeff (fun z : Torus d ↦ ((∑ k ∈ s, c k * φ k z : ℝ) : ℂ)) n =
      ∑ k ∈ s, (c k : ℂ) * mFourierCoeff (fun z ↦ (φ k z : ℂ)) n := by
  have hint (k : ℕ) (hk : k ∈ s) : Integrable fun z : Torus d ↦ (c k : ℂ) * (mFourier (-n) z *
      (φ k z : ℂ)) := integrable_of_cont <| continuous_const.mul ((mFourier (-n)).continuous.mul <|
    Complex.continuous_ofReal.comp (hφ k hk).continuous)
  have hpt (z : Torus d) : mFourier (-n) z • ((∑ k ∈ s, c k * φ k z : ℝ) : ℂ) =
      ∑ k ∈ s, (c k : ℂ) * (mFourier (-n) z * (φ k z : ℂ)) := by
    simp only [smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, funext hpt, integral_finsetSum s hint]
  simp_rw [integral_const_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, smul_eq_mul]

private theorem mFourierCoeff_single_pair {d : ℕ} (e : Fin d) {k : ℕ} (hk : 1 ≤ k) (a b : ℂ)
    (n : Fin d → ℤ) : mFourierCoeff (fun z : Torus d ↦ a * mFourier (Pi.single e (k : ℤ)) z +
      b * mFourier (-Pi.single e (k : ℤ)) z) n = if n = Pi.single e (k : ℤ) then a
      else if n = -Pi.single e (k : ℤ) then b else 0 := by
  let q : Fin d → ℤ := Pi.single e (k : ℤ)
  have hne : q ≠ -q := fun h ↦ by have := congrFun h e; simp [q] at this; omega
  rw [show (fun z : Torus d ↦ a * mFourier q z + b * mFourier (-q) z) = a • ⇑(mFourier q) +
      b • ⇑(mFourier (-q)) from rfl, UnitAddTorus.mFourierCoeff_add ((integrable_of_cont
        (mFourier q).continuous).smul a) ((integrable_of_cont (mFourier (-q)).continuous).smul b),
    UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_smul,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  simp only [Pi.single_apply, smul_eq_mul, eq_comm]
  split_ifs with h1 h2 <;> [exact (hne (h1.symm.trans h2)).elim; ring; ring; ring]

private theorem mFourierCoeff_ceCos {d : ℕ} (e : Fin d) {k : ℕ} (hk : 1 ≤ k) (n : Fin d → ℤ) :
    mFourierCoeff (fun z : Torus d ↦ (ceCos e k z : ℂ)) n = if n = Pi.single e (k : ℤ)
      then 1 / 2 else if n = -Pi.single e (k : ℤ) then 1 / 2 else 0 := by
  have hpt (z : Torus d) : (ceCos e k z : ℂ) = (1 / 2 : ℂ) * mFourier (Pi.single e (k : ℤ)) z +
      (1 / 2 : ℂ) * mFourier (-Pi.single e (k : ℤ)) z := by
    rw [UnitAddTorus.mFourier_neg]; exact Complex.ext (by simp; ring) (by simp)
  rw [funext hpt, mFourierCoeff_single_pair e hk]

private theorem mFourierCoeff_ceSin {d : ℕ} (e : Fin d) {k : ℕ} (hk : 1 ≤ k) (n : Fin d → ℤ) :
    mFourierCoeff (fun z : Torus d ↦ (ceSin e k z : ℂ)) n = if n = Pi.single e (k : ℤ)
      then -I / 2 else if n = -Pi.single e (k : ℤ) then I / 2 else 0 := by
  have hpt (z : Torus d) : (ceSin e k z : ℂ) = (-I / 2 : ℂ) * mFourier (Pi.single e (k : ℤ)) z +
      (I / 2 : ℂ) * mFourier (-Pi.single e (k : ℤ)) z := by
    rw [UnitAddTorus.mFourier_neg]; exact Complex.ext (by simp; ring) (by simp; ring)
  rw [funext hpt, mFourierCoeff_single_pair e hk]

private theorem mFourierCoeff_single_zero {d : ℕ} (e : Fin d) {k : ℕ} (hk : 1 ≤ k) :
    mFourierCoeff (fun z : Torus d ↦ (ceCos e k z : ℂ)) 0 = 0 ∧
    mFourierCoeff (fun z : Torus d ↦ (ceSin e k z : ℂ)) 0 = 0 := by
  have hne : (Pi.single e (k : ℤ) : Fin d → ℤ) ≠ 0 := fun h ↦ by
    have := congrFun h e; simp at this; omega
  simp [mFourierCoeff_ceCos e hk, mFourierCoeff_ceSin e hk, hne.symm, (neg_ne_zero.mpr hne).symm]

private theorem isSmoothVec_smul_single {d : ℕ} {ψ : Torus d → ℝ} (hψ : IsSmoothScalar ψ)
    (e : Fin d) : IsSmoothVec (fun z ↦ ψ z • ceUnit e) := by
  rw [isSmoothVec_def]; intro i; by_cases hie : i = e
  · subst hie; simpa [Pi.single_eq_same] using hψ
  · convert isSmoothScalar_zero (d := d) using 1; funext z; simp [hie]

private theorem vecFourierCoeff_smul_single {d : ℕ} (ψ : Torus d → ℝ) (e : Fin d)
    (n : Fin d → ℤ) (i : Fin d) : vecFourierCoeff (fun z ↦ ψ z • ceUnit e) n i =
      if i = e then mFourierCoeff (fun z ↦ (ψ z : ℂ)) n else 0 := by
  rw [vecFourierCoeff_apply]; by_cases hie : i = e <;> simp [hie, mFourierCoeff]

private theorem mFourier_re_mul_re {d : ℕ} (p q : Fin d → ℤ) (z : Torus d) : (mFourier p z).re *
    (mFourier q z).re = ((mFourier (p + q) z).re + (mFourier (p - q) z).re) / 2 := by
  rw [UnitAddTorus.mFourier_add, sub_eq_add_neg, UnitAddTorus.mFourier_add,
    UnitAddTorus.mFourier_neg]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

private theorem integral_ceCos_triple {d : ℕ} (e : Fin d) (m₁ m₂ k : ℕ) :
    ∫ z : Torus d, ceCos e m₁ z * ceCos e m₂ z * ceCos e k z =
      (((if (m₁ : ℤ) + m₂ + k = 0 then (1 : ℝ) else 0) +
        (if (m₁ : ℤ) + m₂ - k = 0 then 1 else 0)) +
       ((if (m₁ : ℤ) - m₂ + k = 0 then 1 else 0) +
        (if (m₁ : ℤ) - m₂ - k = 0 then 1 else 0))) / 4 := by
  have hi1 (a : ℤ) : Integrable fun z : Torus d ↦ ceCos e a z :=
    (isSmoothScalar_mFourier_re _).integrable
  have hi2 (a b : ℤ) : Integrable fun z : Torus d ↦ ceCos e a z + ceCos e b z := (hi1 a).add (hi1 b)
  have hsing (r : ℤ) : ∫ z : Torus d, ceCos e r z = if r = 0 then 1 else 0 := by
    rw [show (fun z : Torus d ↦ ceCos e r z) = fun z ↦ Complex.reCLM (mFourier (Pi.single e r) z)
        from rfl, Complex.reCLM.integral_comp_comm (integrable_of_cont (mFourier _).continuous),
      TauCeti.UnitAddTorus.integral_mFourier]
    have : (Pi.single e r : Fin d → ℤ) = 0 ↔ r = 0 :=
      ⟨fun h ↦ by simpa using congrFun h e, fun h ↦ by simp [h]⟩
    split_ifs <;> simp_all
  have hpt (z : Torus d) : ceCos e m₁ z * ceCos e m₂ z * ceCos e k z =
      (((ceCos e ((m₁ : ℤ) + m₂ + k) z + ceCos e ((m₁ : ℤ) + m₂ - k) z) +
        (ceCos e ((m₁ : ℤ) - m₂ + k) z + ceCos e ((m₁ : ℤ) - m₂ - k) z))) / 4 := by
    simp only [ceCos]; rw [mFourier_re_mul_re, div_mul_eq_mul_div, add_mul, mFourier_re_mul_re,
      mFourier_re_mul_re]; simp only [← Pi.single_add, ← Pi.single_sub]; ring
  simp_rw [hpt, integral_div]; rw [integral_add (hi2 _ _) (hi2 _ _),
    integral_add (hi1 _) (hi1 _), integral_add (hi1 _) (hi1 _), hsing, hsing, hsing, hsing]

private theorem integral_cePhi_sq_mul {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : N ≠ 0)
    {ψ : Torus d → ℝ} (hψ : IsSmoothScalar ψ) :
    ∫ z : Torus d, cePhi hd N z ^ 2 * ψ z = (N : ℝ)⁻¹ * ∑ m₁ ∈ Finset.Icc 1 (2 * N),
      ∑ m₂ ∈ Finset.Icc 1 (2 * N), ∫ z : Torus d, ceCos ⟨0, by omega⟩ (m₁ : ℤ) z *
        ceCos ⟨0, by omega⟩ (m₂ : ℤ) z * ψ z := by
  let e₀ : Fin d := ⟨0, by omega⟩
  have hint (m₁ m₂ : ℕ) : Integrable fun z : Torus d ↦ ceCos e₀ m₁ z * ceCos e₀ m₂ z * ψ z :=
    (((isSmoothScalar_mFourier_re _).mul (isSmoothScalar_mFourier_re _)).mul hψ).integrable
  have hrpow : (N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)),
      show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hpt (z : Torus d) : cePhi hd N z ^ 2 * ψ z = (N : ℝ)⁻¹ * ∑ m₁ ∈ Finset.Icc 1 (2 * N),
      ∑ m₂ ∈ Finset.Icc 1 (2 * N), ceCos e₀ m₁ z * ceCos e₀ m₂ z * ψ z := by
    simp only [cePhi, sq, Finset.mul_sum, Finset.sum_mul, ceCos, e₀]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [← hrpow]; ring
  rw [funext hpt, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ integral_finsetSum _ fun _ _ ↦ hint _ _)

private theorem integral_cePhi_sq_le_one {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ∫ z : Torus d, cePhi hd N z ^ 2 ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [cePhi]
  · let e₀ : Fin d := ⟨0, by omega⟩
    have hterm (m₁ m₂ : ℕ) (h1 : 1 ≤ m₁) : ∫ z : Torus d, ceCos e₀ (m₁ : ℤ) z *
        ceCos e₀ (m₂ : ℤ) z * 1 = if m₁ = m₂ then (1 / 2 : ℝ) else 0 := by
      rw [show (∫ z : Torus d, ceCos e₀ (m₁ : ℤ) z * ceCos e₀ (m₂ : ℤ) z * 1) = ∫ z : Torus d,
          ceCos e₀ m₁ z * ceCos e₀ m₂ z * ceCos e₀ ((0 : ℕ) : ℤ) z from by
            simp [ceCos, UnitAddTorus.mFourier_zero], integral_ceCos_triple]
      simp only [Nat.cast_zero, add_zero, sub_zero, show (m₁ : ℤ) + m₂ ≠ 0 by omega,
        show (m₁ : ℤ) - m₂ = 0 ↔ m₁ = m₂ by omega, ↓reduceIte]; split_ifs <;> norm_num
    rw [show (∫ z : Torus d, cePhi hd N z ^ 2) = ∫ z : Torus d, cePhi hd N z ^ 2 * 1 by
        simp_rw [mul_one], integral_cePhi_sq_mul hd hN (isSmoothScalar_const 1),
      Finset.sum_congr rfl fun m₁ hm₁ ↦ (Finset.sum_congr rfl fun m₂ _ ↦ hterm m₁ m₂
        (Finset.mem_Icc.mp hm₁).1).trans (by
          rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hm₁).elim]),
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show 2 * N + 1 - 1 = 2 * N by omega]
    push_cast; rw [show (N : ℝ)⁻¹ * (2 * (N : ℝ) * (1 / 2)) = 1 by
      field_simp [Nat.cast_ne_zero.mpr hN]]

private theorem mFourierCoeff_cePhi {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (n : Fin d → ℤ) :
    mFourierCoeff (fun z : Torus d ↦ (cePhi hd N z : ℂ)) n = (((N : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      ∑ m ∈ Finset.Icc 1 (2 * N), mFourierCoeff (fun z ↦ (ceCos ⟨0, by omega⟩ m z : ℂ)) n := by
  rw [show (fun z : Torus d ↦ (cePhi hd N z : ℂ)) = fun z ↦ ((∑ m ∈ Finset.Icc 1 (2 * N),
      (N : ℝ) ^ (-1 / 2 : ℝ) * ceCos ⟨0, by omega⟩ m z : ℝ) : ℂ) from funext fun z ↦ by
        simp [cePhi, ceCos, Finset.mul_sum],
    mFourierCoeff_sum_mul _ _ _ fun _ _ ↦ isSmoothScalar_mFourier_re _, Finset.mul_sum]

private theorem cePhi_smul_props {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (e : Fin d) :
    let f : Torus d → Vec d := fun z ↦ cePhi hd N z • ceUnit e
    IsSmoothVec f ∧ vecFourierCoeff f 0 = 0 ∧ (eLpNorm f 2 volume).toReal ≤ 1 := by
  let f : Torus d → Vec d := fun z ↦ cePhi hd N z • ceUnit e
  have h0 : vecFourierCoeff f 0 = 0 := by
    ext i; rw [vecFourierCoeff_smul_single, mFourierCoeff_cePhi hd N 0]
    simp [Finset.sum_eq_zero fun m hm ↦ (mFourierCoeff_single_zero _ (Finset.mem_Icc.mp hm).1).1]
  have hmem : MemLp f 2 (volume : Measure (Torus d)) := (isSmoothVec_smul_single
    (isSmoothScalar_cePhi hd N) e).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hsq : ‖hmem.toLp f‖ ^ 2 = ∫ z : Torus d, cePhi hd N z ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with z hz
    rw [hz, real_inner_self_eq_norm_sq]; simp [f, ceUnit, norm_smul, Real.norm_eq_abs, sq_abs]
  exact ⟨isSmoothVec_smul_single (isSmoothScalar_cePhi hd N) e, h0, by
    rw [← Lp.norm_toLp f hmem]
    nlinarith [norm_nonneg (hmem.toLp f), hsq.symm ▸ integral_cePhi_sq_le_one hd N]⟩

/-- Properties of `ceF d N`: smooth, mean zero, divergence-free, and $\|f_N\|_{L^2} \le 1$. -/
theorem ceF_props {d : ℕ} (hd : 2 ≤ d) (N : ℕ) : IsSmoothVec (ceF d N) ∧
    vecFourierCoeff (ceF d N) 0 = 0 ∧ torusDiv (ceF d N) = 0 ∧
      (eLpNorm (ceF d N) 2 volume).toReal ≤ 1 := by
  have hdef : ceF d N = fun z ↦ cePhi hd N z • ceUnit ⟨1, by omega⟩ := by
    rw [ceF_def, dite_eq_left hd]
  obtain ⟨hs, h0, hl2⟩ := hdef ▸ cePhi_smul_props hd N ⟨1, by omega⟩
  refine ⟨hs, h0, eq_of_mFourierCoeff_eq hs.torusDiv isSmoothScalar_zero fun n ↦ ?_, hl2⟩
  rw [mFourierCoeff_torusDiv hs n]
  have hdot : cvecDot (vecFourierCoeff (ceF d N) n) (freqCVec n) = 0 := by
    rw [cvecDot_def, Finset.sum_eq_single ⟨1, by omega⟩ (fun i _ hie ↦ by
        rw [hdef, vecFourierCoeff_smul_single, ite_eq_right hie, zero_mul]) (by simp),
      hdef, vecFourierCoeff_smul_single, ite_eq_left rfl, mFourierCoeff_cePhi hd N n,
      freqCVec_apply, mul_assoc, Finset.sum_mul, mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun m hm ↦ ?_)
    rw [mFourierCoeff_ceCos _ (Finset.mem_Icc.mp hm).1]
    split_ifs with h1 h2 <;> simp [*, Fin.ext_iff]
  simp [hdot, mFourierCoeff]

/-- Properties of `ceG d N`: smooth, mean zero, and $\|g_N\|_{L^2} \le 1$. -/
theorem ceG_props {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    IsSmoothVec (ceG d N) ∧ vecFourierCoeff (ceG d N) 0 = 0 ∧
      (eLpNorm (ceG d N) 2 volume).toReal ≤ 1 :=
  (show ceG d N = fun z ↦ cePhi hd N z • ceUnit ⟨0, by omega⟩ by
    rw [ceG_def, dite_eq_left hd]) ▸ cePhi_smul_props hd N ⟨0, by omega⟩

private theorem fracGradScalar_ceU {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    fracGradScalar 1 (ceU hd N) =
      fun z ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ * ceSin ⟨0, by omega⟩ k z := by
  let e₀ : Fin d := ⟨0, by omega⟩
  refine eq_of_mFourierCoeff_eq ((isSmoothScalar_ceU hd N).fracGradScalar 1)
    (isSmoothScalar_sum _ fun _ _ ↦ (isSmoothScalar_mFourier_im _).smul _) fun n ↦ ?_
  rw [mFourierCoeff_fracGradScalar 1 (isSmoothScalar_ceU hd N) n]; dsimp only [ceU]
  rw [mFourierCoeff_sum_mul _ _ _ (fun _ _ ↦ isSmoothScalar_mFourier_im _) n,
    mFourierCoeff_sum_mul _ _ _ fun _ _ ↦ isSmoothScalar_mFourier_im _]
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte]; symm; exact Finset.sum_eq_zero fun k hk ↦ by
      rw [(mFourierCoeff_single_zero e₀ (Finset.mem_Icc.mp hk).1).2, mul_zero]
  · rw [ite_eq_right hn, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1; have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hfq : (freqSq (Pi.single e₀ (k : ℤ)) : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by
      have hsq : freqSq (Pi.single e₀ (k : ℤ)) = k ^ 2 := by
        rw [freqSq_def, Finset.sum_eq_single e₀] <;> simp +contextual [Pi.single_eq_of_ne]
      rw [hsq, Nat.cast_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hkpos.le]
    rw [mFourierCoeff_ceSin e₀ hk1]; split_ifs with h1 h2
    · subst h1; rw [hfq]; push_cast; field_simp [hkpos.ne']
    · subst h2; rw [freqSq_neg, hfq]; push_cast; field_simp [hkpos.ne']
    · simp

/-- Properties of `ceH d N`: smooth, mean zero, and $\|h_N\|_{\dot{W}^{1,\infty}} \le 8$. -/
theorem ceH_props {d : ℕ} (hd : 2 ≤ d) (N : ℕ) : IsSmoothVec (ceH d N) ∧
    vecFourierCoeff (ceH d N) 0 = 0 ∧ homogWspNorm 1 ∞ (ceH d N) ≤ 8 := by
  have hdef : ceH d N = fun z ↦ ceU hd N z • ceUnit ⟨1, by omega⟩ := by
    rw [ceH_def, dite_eq_left hd]
  have hs : IsSmoothVec (ceH d N) := hdef ▸ isSmoothVec_smul_single (isSmoothScalar_ceU hd N) _
  have h0 : vecFourierCoeff (ceH d N) 0 = 0 := by
    ext i; rw [hdef, vecFourierCoeff_smul_single]; split_ifs
    · dsimp only [ceU]
      rw [mFourierCoeff_sum_mul _ _ _ (fun _ _ ↦ isSmoothScalar_mFourier_im _) 0]
      exact Finset.sum_eq_zero fun k hk ↦ by
        rw [(mFourierCoeff_single_zero _ (Finset.mem_Icc.mp hk).1).2, mul_zero]
    · rfl
  have hf0 : fracGradScalar 1 (0 : Torus d → ℝ) = 0 := eq_of_mFourierCoeff_eq
    (isSmoothScalar_zero.fracGradScalar 1) isSmoothScalar_zero fun n ↦ by
      rw [mFourierCoeff_fracGradScalar 1 isSmoothScalar_zero n]; simp [mFourierCoeff]
  have hbd (z : Torus d) : ‖fracGradVec 1 (ceH d N) z‖ ≤ 8 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨1, by omega⟩ (fun i _ hie ↦ by
        rw [fracGradVec_apply, show (fun w : Torus d ↦ ceH d N w i) = 0 from funext fun w ↦ by
          rw [hdef]; simp [ceUnit, hie], hf0]; simp) (by simp),
      fracGradVec_apply, show (fun w : Torus d ↦ ceH d N w ⟨1, by omega⟩) = ceU hd N from
        funext fun w ↦ by rw [hdef]; simp [ceUnit],
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, fracGradScalar_ceU hd N]
    choose x hx using fun j : Fin d ↦ QuotientAddGroup.mk_surjective (z j)
    have hsin (k : ℕ) : ceSin ⟨0, by omega⟩ k z =
        Real.sin ((k : ℝ) * (2 * Real.pi * x ⟨0, by omega⟩)) := by
      rw [show z = fun j ↦ (x j : UnitAddCircle) from funext fun j ↦ (hx j).symm, ceSin,
        TauCeti.UnitAddTorus.mFourier_coe_apply, Finset.sum_eq_single ⟨0, by omega⟩
          (fun i _ hie ↦ by simp [hie]) (by simp), Pi.single_eq_same, Int.cast_natCast,
        show 2 * (Real.pi : ℂ) * I * ((k : ℂ) * (x ⟨0, by omega⟩ : ℂ)) =
          (((k : ℝ) * (2 * Real.pi * x ⟨0, by omega⟩) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
    simp_rw [hsin, inv_mul_eq_div]; exact abs_sum_sin_div_le N (2 * Real.pi * x ⟨0, by omega⟩)
  refine ⟨hs, h0, ?_⟩
  rw [homogWspNorm_def, eLpNorm_exponent_top (hs.fracGradVec 1).continuous.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall hbd))).trans_eq (ENNReal.toReal_ofReal (by norm_num))

private theorem torusPartial_ceU {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    torusPartial ⟨0, by omega⟩ (ceU hd N) = fun z ↦ ∑ k ∈ Finset.Icc 1 N,
      (k : ℝ)⁻¹ * ceCos ⟨0, by omega⟩ k z := by
  let e₀ : Fin d := ⟨0, by omega⟩
  refine eq_of_mFourierCoeff_eq ((isSmoothScalar_ceU hd N).torusPartial e₀)
    (isSmoothScalar_sum _ fun _ _ ↦ (isSmoothScalar_mFourier_re _).smul _) fun n ↦ ?_
  rw [mFourierCoeff_torusPartial (isSmoothScalar_ceU hd N) e₀ n]; dsimp only [ceU]
  rw [mFourierCoeff_sum_mul _ _ _ (fun _ _ ↦ isSmoothScalar_mFourier_im _) n, Finset.mul_sum,
    mFourierCoeff_sum_mul _ _ _ fun _ _ ↦ isSmoothScalar_mFourier_re _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.mp hk).1; have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mFourierCoeff_ceSin e₀ hk1, mFourierCoeff_ceCos e₀ hk1]; split_ifs with h1 h2
  · subst h1; simp [e₀]; field_simp [hkC]; rw [Complex.I_sq]; ring
  · subst h2; simp [e₀]; field_simp [hkC]; rw [Complex.I_sq]; ring
  · simp

/-- Harmonic lower bound:
$\frac{1}{8} \sum_{k=1}^N k^{-1} \le |\langle f_N, B(g_N, h_N) \rangle|$. -/
theorem ce_harmonic_lb {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    (1 / 8 : ℝ) * (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) ≤
      |l2InnerVec (ceF d N) (smoothNseB (ceG d N) (ceH d N))| := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · obtain ⟨hf_s, hf_0, hf_div, _⟩ := ceF_props hd N
    obtain ⟨hg_s, _, _⟩ := ceG_props hd N; obtain ⟨hh_s, _, _⟩ := ceH_props hd N
    rw [l2InnerVec_smoothNseB_eq hf_s hf_0 hg_s hh_s,
      leraySmooth_eq_self_of_torusDiv_zero hf_s hf_div hf_0, abs_neg, l2InnerVec_def]
    let e₀ : Fin d := ⟨0, by omega⟩; let e₁ : Fin d := ⟨1, by omega⟩
    have hh1 : (fun w : Torus d ↦ ceH d N w e₁) = ceU hd N :=
      funext fun w ↦ by rw [ceH_def, dite_eq_left hd]; simp [e₁]
    have hsum_z (z : Torus d) : ⟪ceF d N z, torusAdvect (ceG d N) (ceH d N) z⟫_ℝ =
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ * (cePhi hd N z ^ 2 * ceCos e₀ k z) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single e₁ (fun i _ hie ↦ by
          rw [ceF_def, dite_eq_left hd]; simp [e₁, hie]) (by simp), torusAdvect_apply,
        Finset.sum_eq_single e₀ (fun j _ hje ↦ by
          rw [ceG_def, dite_eq_left hd]; simp [e₀, hje]) (by simp),
        ceF_def, dite_eq_left hd, ceG_def, dite_eq_left hd]
      simp only [PiLp.toLp_single, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, hh1,
        torusPartial_ceU hd N, Finset.mul_sum, RCLike.inner_apply, conj_trivial, Finset.sum_mul, e₁,
        e₀]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hval : ∫ z : Torus d, ⟪ceF d N z, torusAdvect (ceG d N) (ceH d N) z⟫_ℝ =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ * ∑ m₁ ∈ Finset.Icc 1 (2 * N),
          ∑ m₂ ∈ Finset.Icc 1 (2 * N), ∫ z : Torus d, ceCos e₀ (m₁ : ℤ) z * ceCos e₀ (m₂ : ℤ) z *
            ceCos e₀ (k : ℤ) z := by
      rw [funext hsum_z, integral_finsetSum _ fun k _ ↦ by
          simpa only [sq] using (((isSmoothScalar_cePhi hd N).mul (isSmoothScalar_cePhi hd N)).mul
            (isSmoothScalar_mFourier_re _)).integrable.const_mul (k : ℝ)⁻¹, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul,
        integral_cePhi_sq_mul hd hN (isSmoothScalar_mFourier_re _)]; simp only [e₀]; ring
    have hnn (m₁ m₂ k : ℕ) : 0 ≤ ∫ z : Torus d, ceCos e₀ m₁ z * ceCos e₀ m₂ z * ceCos e₀ k z := by
      rw [integral_ceCos_triple]; split_ifs <;> norm_num
    have hk_bd (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : (N : ℝ) * (1 / 8 : ℝ) ≤
        ∑ m₁ ∈ Finset.Icc 1 (2 * N), ∑ m₂ ∈ Finset.Icc 1 (2 * N),
          ∫ z : Torus d, ceCos e₀ m₁ z * ceCos e₀ m₂ z * ceCos e₀ k z := by
      have hk_le := (Finset.mem_Icc.mp hk).2
      rw [show (N : ℝ) * (1 / 8 : ℝ) = ∑ _m₁ ∈ Finset.Icc 1 N, (1 / 8 : ℝ) by simp [Nat.card_Icc]]
      refine (Finset.sum_le_sum fun m₁ hm₁ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _ _)
      have hm1 := Finset.mem_Icc.mp hm₁
      refine le_trans ?_ (Finset.single_le_sum (a := m₁ + k) (fun m₂ _ ↦ hnn m₁ m₂ k)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      rw [integral_ceCos_triple]
      simp only [Nat.cast_add, show (m₁ : ℤ) - ((m₁ : ℤ) + k) + k = 0 by ring, ↓reduceIte]
      split_ifs <;> norm_num
    refine le_trans ?_ (le_abs_self _)
    calc _ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ * ((N : ℝ) * (1 / 8 : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by field_simp [Nat.cast_ne_zero.mpr hN]
      _ ≤ _ := by rw [hval]; gcongr with k hk; exact hk_bd k hk

/-- Counterexample showing `\eqref{eqn:NSE Hoelder}` fails at $(p_1, p_2, p_3) = (2, 2, \infty)$
for every $d \ge 2$ when $\|h\|_{\dot{W}^{1, \infty}} := \||\nabla| h\|_{L^\infty}$, even for
divergence-free smooth mean-zero `f`. -/
theorem errata_nse_hoelder_infty_counterexample {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ C : ℝ, ∀ f g h : Torus d → Vec d,
      IsSmoothVec f → vecFourierCoeff f 0 = 0 → torusDiv f = 0 →
      IsSmoothVec g → vecFourierCoeff g 0 = 0 → IsSmoothVec h → vecFourierCoeff h 0 = 0 →
      |l2InnerVec f (smoothNseB g h)| ≤
        C * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal * homogWspNorm 1 ∞ h := by
  rintro ⟨C, hC⟩
  have hsum_eq (N : ℕ) : ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) =
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]; simp [one_div, add_comm]
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop)
    (64 * max C 0 + 1)
  obtain ⟨hf_s, hf_0, hf_div, hf_l2⟩ := ceF_props hd N
  obtain ⟨hg_s, hg_0, hg_l2⟩ := ceG_props hd N; obtain ⟨hh_s, hh_0, hh_w⟩ := ceH_props hd N
  have hbd := hC (ceF d N) (ceG d N) (ceH d N) hf_s hf_0 hf_div hg_s hg_0 hh_s hh_0
  have hw0 := homogWspNorm_nonneg (d := d) 1 ∞ (ceH d N)
  have hup : C * (eLpNorm (ceF d N) 2 volume).toReal * (eLpNorm (ceG d N) 2 volume).toReal *
      homogWspNorm 1 ∞ (ceH d N) ≤ 8 * max C 0 :=
    (by gcongr; exact le_max_left C 0 : _ ≤ max C 0 * _ * _ * _).trans <|
      (by gcongr : _ ≤ max C 0 * 1 * 1 * 8).trans_eq (by ring)
  linarith [ce_harmonic_lb hd N, le_max_right C 0, mul_le_mul_of_nonneg_left
    (hsum_eq N ▸ hN N le_rfl) (by norm_num : (0 : ℝ) ≤ 1 / 8)]

end Papers.arxiv_2610_23591
