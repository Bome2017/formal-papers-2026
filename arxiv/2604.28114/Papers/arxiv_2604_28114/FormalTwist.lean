module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.ExpBidiffStar
public import Papers.arxiv_2604_28114.Harmonics

/-!
# Formal Angular Twist, Bidifferential Star Series, and Cylindrical Braided Symmetry

Formalization of the formal bidifferential star product on `MvPolynomial (Fin 4) ℂ`, the
bivariate angular twist operator series `twistOpSeries`, the braided symmetric tensor product
`braidedSymmCyl` on cylindrical antifield harmonics, and Erratum 2 (`\label{SintCyl}`) for
$\phi^3$-theory on $\lambda$-Minkowski space (`arXiv:2604.28114v1`), using standard Lean axioms.

## Main declarations

* `polyDerivZ`, `polyDerivPhi`, `polyStarCochain`, `isBidifferentialStarProduct_polyStarCochain`:
  formal bidifferential star product `\label{star}` (L165) on `MvPolynomial (Fin 4) ℂ` and its
  semiclassical Poisson bracket.
* `twistGen`, `twistOpSeries`, `braidedSymmCyl`, `cylRMatrixPhase`: angular Drinfel'd twist
  operator series `\label{TwistLambda}` and braided symmetric product `⊙_R`.
* `braidedSymm_cylAntifield_phase`, `erratum_cylAntifield_braiding_sign`: Erratum 2 refuting the
  `+i λ` sign in `c^{k₁} ⊙_R c^{k₂}` at `\label{SintCyl}` (L368) in favor of
  `exp (-i λ (k₁.kz k₂.l - k₂.kz k₁.l))`.
-/

public section

noncomputable section

open Complex Real
open scoped Nat

namespace Papers.arxiv_2604_28114

/-! ### 1. Formal bidifferential star series on polynomials -/

/-- Longitudinal derivation `∂_z` on `MvPolynomial (Fin 4) ℂ`. -/
def polyDerivZ : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ) :=
  MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 3

theorem polyDerivZ_def : polyDerivZ = MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 3 := by rfl

@[simp] theorem polyDerivZ_apply (p : MvPolynomial (Fin 4) ℂ) :
    polyDerivZ p = MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 3 p := by rfl

/-- Angular rotation derivation `∂_φ = x ∂_y - y ∂_x` on `MvPolynomial (Fin 4) ℂ`. -/
def polyDerivPhi : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ) :=
  (MvPolynomial.X (R := ℂ) (1 : Fin 4)) • MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 2 -
    (MvPolynomial.X (R := ℂ) (2 : Fin 4)) • MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 1

theorem polyDerivPhi_def : polyDerivPhi =
    (MvPolynomial.X (R := ℂ) (1 : Fin 4)) • MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 2 -
      (MvPolynomial.X (R := ℂ) (2 : Fin 4)) • MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 1 := by
  rfl

@[simp] theorem polyDerivPhi_apply (p : MvPolynomial (Fin 4) ℂ) : polyDerivPhi p =
    MvPolynomial.X 1 * MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 2 p -
      MvPolynomial.X 2 * MvPolynomial.pderiv (R := ℂ) (σ := Fin 4) 1 p := by
  simp only [polyDerivPhi_def, sub_apply, smul_apply, smul_eq_mul]

/-- Commutativity `[∂_z, ∂_φ] = 0` on `MvPolynomial (Fin 4) ℂ`. -/
theorem polyDerivZ_polyDerivPhi_comm (p : MvPolynomial (Fin 4) ℂ) :
    polyDerivZ (polyDerivPhi p) = polyDerivPhi (polyDerivZ p) := by
  simp only [polyDerivZ_apply, polyDerivPhi_apply, map_sub, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add]
  rw [MvPolynomial.pderiv_comm 3 2, MvPolynomial.pderiv_comm 3 1]

/-- Order-`n` bidifferential star-product cochain (`\label{star}` L165) on
`MvPolynomial (Fin 4) ℂ`. -/
def polyStarCochain (lam : ℝ) (n : ℕ) :
    MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  LinearMap.expBidiffCoeffs polyDerivZ polyDerivPhi
    (Complex.I * (lam / 2 : ℂ)) (-Complex.I * (lam / 2 : ℂ)) n

theorem polyStarCochain_def (lam : ℝ) : polyStarCochain lam = LinearMap.expBidiffCoeffs
    polyDerivZ polyDerivPhi (Complex.I * (lam / 2 : ℂ)) (-Complex.I * (lam / 2 : ℂ)) := by rfl

@[simp] theorem polyStarCochain_zero (lam : ℝ) :
    polyStarCochain lam 0 = LinearMap.mul ℂ (MvPolynomial (Fin 4) ℂ) :=
  LinearMap.expBidiffCoeffs_zero _ _ _ _

/-- Explicit expansion matching `\label{star}` (L165):
`(i λ / 2)^n ∑_{k=0}^n ((-1)^k / (k! (n - k)!)) ∂_z^{n-k} ∂_φ^k a · ∂_φ^{n-k} ∂_z^k b`. -/
theorem polyStarCochain_apply_eq_sum (lam : ℝ) (n : ℕ) (a b : MvPolynomial (Fin 4) ℂ) :
    polyStarCochain lam n a b = ∑ k ∈ Finset.range (n + 1),
      ((Complex.I * (lam / 2 : ℂ)) ^ n * (-1 : ℂ) ^ k / ((k ! * (n - k)! : ℕ) : ℂ)) •
        (polyDerivZ^[n - k] (polyDerivPhi^[k] a) *
          polyDerivPhi^[n - k] (polyDerivZ^[k] b)) := by
  rw [polyStarCochain_def, LinearMap.expBidiffCoeffs_apply_apply,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hle]; congr 1
  have hneg : (-Complex.I * (lam / 2 : ℂ)) ^ k =
      (-1 : ℂ) ^ k * (Complex.I * (lam / 2 : ℂ)) ^ k := by rw [← mul_pow]; congr 1; ring
  have hpow : (Complex.I * (lam / 2 : ℂ)) ^ (n - k) * (Complex.I * (lam / 2 : ℂ)) ^ k =
      (Complex.I * (lam / 2 : ℂ)) ^ n := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hneg]; simp only [eq_ratCast, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast, Nat.cast_mul,
    mul_inv, div_eq_mul_inv]
  linear_combination ((n - k)! : ℂ)⁻¹ * (k ! : ℂ)⁻¹ * (-1 : ℂ) ^ k * hpow

/-- Normalization and Gerstenhaber associativity for `polyStarCochain`. -/
theorem isStarProductCoeffs_polyStarCochain (lam : ℝ) :
    LinearMap.IsStarProductCoeffs (polyStarCochain lam) :=
  LinearMap.isStarProductCoeffs_expBidiffCoeffs polyDerivZ polyDerivPhi
    polyDerivZ_polyDerivPhi_comm _ _

/-- `polyStarCochain lam` is a genuine bidifferential star product on `MvPolynomial (Fin 4) ℂ`. -/
theorem isBidifferentialStarProduct_polyStarCochain (lam : ℝ) :
    LinearMap.IsBidifferentialStarProduct (polyStarCochain lam) :=
  LinearMap.isBidifferentialStarProduct_expBidiffCoeffs polyDerivZ polyDerivPhi
    polyDerivZ_polyDerivPhi_comm _ _

/-- Semiclassical Poisson bracket `i λ (∂_z a · ∂_φ b - ∂_φ a · ∂_z b)`. -/
theorem starPoissonBracket_polyStarCochain (lam : ℝ) (a b : MvPolynomial (Fin 4) ℂ) :
    FormalStarSeries.starPoissonBracket (polyStarCochain lam) a b =
      (Complex.I * (lam : ℂ)) •
        (polyDerivZ a * polyDerivPhi b - polyDerivPhi a * polyDerivZ b) := by
  have h := FormalStarSeries.starPoissonBracket_expBidiffCoeffs polyDerivZ polyDerivPhi
    (Complex.I * (lam / 2 : ℂ)) (-Complex.I * (lam / 2 : ℂ)) a b
  rw [← polyStarCochain_def] at h; rw [h]; congr 1; ring

/-- First-order noncommutativity witness for `polyStarCochain lam` whenever `lam ≠ 0`. -/
theorem polyStarCochain_noncomm_witness {lam : ℝ} (hlam : lam ≠ 0) :
    polyStarCochain lam 1 (MvPolynomial.X 3) (MvPolynomial.X 1) ≠
      polyStarCochain lam 1 (MvPolynomial.X 1) (MvPolynomial.X 3) := by
  intro heq
  rw [polyStarCochain_def, LinearMap.expBidiffCoeffs_one_apply_apply,
    LinearMap.expBidiffCoeffs_one_apply_apply] at heq
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℂ))) heq
  simp only [polyDerivZ_apply, polyDerivPhi_apply, MvPolynomial.pderiv_X, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_sub, sub_zero, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.eval_mul, MvPolynomial.eval_C, map_one, map_neg, MvPolynomial.eval_X, smul_zero,
    zero_add, add_zero] at hev
  exact hlam (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -hev : Complex.I * (lam : ℂ) = 0)).resolve_left Complex.I_ne_zero))

/-! ### 2. Erratum 2: Braided symmetry phase of cylindrical antifield modes (`\label{SintCyl}`) -/

/-- Bivariate twist generator `(∂_z ⊗ ∂_φ - ∂_φ ⊗ ∂_z)(F)` on `Minkowski4 × Minkowski4`. -/
def twistGen (F : Minkowski4 → Minkowski4 → ℂ) (x y : Minkowski4) : ℂ :=
  derivZ (fun u ↦ derivPhi (F u) y) x - derivPhi (fun u ↦ derivZ (F u) y) x

theorem twistGen_def (F : Minkowski4 → Minkowski4 → ℂ) (x y : Minkowski4) : twistGen F x y =
    derivZ (fun u ↦ derivPhi (F u) y) x - derivPhi (fun u ↦ derivZ (F u) y) x := by rfl

/-- Exponential twist operator series `exp(a (∂_z ⊗ ∂_φ - ∂_φ ⊗ ∂_z))(F)`. -/
def twistOpSeries (a : ℂ) (F : Minkowski4 → Minkowski4 → ℂ) (x y : Minkowski4) : ℂ :=
  ∑' n : ℕ, (a ^ n / (n ! : ℂ)) * twistGen^[n] F x y

theorem twistOpSeries_def (a : ℂ) (F : Minkowski4 → Minkowski4 → ℂ) (x y : Minkowski4) :
    twistOpSeries a F x y = ∑' n : ℕ, (a ^ n / (n ! : ℂ)) * twistGen^[n] F x y := by rfl

/-- Braided symmetric tensor product `(a ⊙_R b)(x, y) = ⊙ (F⁻¹ (a ⊗ b))(x, y)` on
`Minkowski4 × Minkowski4`. -/
def braidedSymmCyl (lam : ℝ) (a b : Minkowski4 → ℂ) (x y : Minkowski4) : ℂ :=
  (2 : ℂ)⁻¹ * (twistOpSeries (Complex.I * (lam / 2 : ℂ)) (fun u v ↦ a u * b v) x y +
    twistOpSeries (Complex.I * (lam / 2 : ℂ)) (fun u v ↦ a u * b v) y x)

theorem braidedSymmCyl_def (lam : ℝ) (a b : Minkowski4 → ℂ) (x y : Minkowski4) :
    braidedSymmCyl lam a b x y = (2 : ℂ)⁻¹ *
      (twistOpSeries (Complex.I * (lam / 2 : ℂ)) (fun u v ↦ a u * b v) x y +
        twistOpSeries (Complex.I * (lam / 2 : ℂ)) (fun u v ↦ a u * b v) y x) := by rfl

/-- Exact R-matrix braiding phase `exp (-i λ (k₁.kz k₂.l - k₂.kz k₁.l))` for cylindrical
antifield modes (`c^{k₁} ⊙_R c^{k₂}`). -/
def cylRMatrixPhase (lam : ℝ) (k₁ k₂ : CylMomentum) : ℂ :=
  Complex.exp (-Complex.I * (twistPhase lam k₁ k₂ : ℂ))

theorem cylRMatrixPhase_def (lam : ℝ) (k₁ k₂ : CylMomentum) :
    cylRMatrixPhase lam k₁ k₂ = Complex.exp (-Complex.I * (twistPhase lam k₁ k₂ : ℂ)) := by rfl

private lemma twistGen_iterate_eigen {a b : Minkowski4 → ℂ} {a₁ b₁ a₂ b₂ : ℂ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hza : ∀ x, derivZ a x = a₁ * a x) (hpa : ∀ x, derivPhi a x = b₁ * a x)
    (hzb : ∀ x, derivZ b x = a₂ * b x) (hpb : ∀ x, derivPhi b x = b₂ * b x) (n : ℕ) :
    twistGen^[n] (fun u v ↦ a u * b v) = fun x y ↦ (a₁ * b₂ - b₁ * a₂) ^ n * (a x * b y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']; ext x y; rw [ih, twistGen_def]
    set c := (a₁ * b₂ - b₁ * a₂) ^ n
    have h1 : ∀ u, derivPhi (fun v ↦ c * (a u * b v)) y = (c * (b₂ * b y)) * a u := fun u ↦ by
      rw [show (fun v ↦ c * (a u * b v)) = fun v ↦ (c * a u) * b v from funext fun _ ↦ by ring,
        derivPhi_const_mul (hb y), hpb]; ring
    have h2 : ∀ u, derivZ (fun v ↦ c * (a u * b v)) y = (c * (a₂ * b y)) * a u := fun u ↦ by
      rw [show (fun v ↦ c * (a u * b v)) = fun v ↦ (c * a u) * b v from funext fun _ ↦ by ring,
        derivZ_def, derivMink_const_mul (hb y), ← derivZ_def, hzb]; ring
    simp_rw [h1, h2]; rw [derivZ_def, derivMink_const_mul (ha x), derivPhi_const_mul (ha x),
      ← derivZ_def, hza, hpa]; ring

/-- Exponential twist operator `twistOpSeries a` evaluated on
`cylHarmonicDual k₁ ⊗ cylHarmonicDual k₂`. -/
theorem twistOpSeries_cylHarmonicDual (a : ℂ) (k₁ k₂ : CylMomentum) (x y : Minkowski4) :
    twistOpSeries a (fun u v ↦ cylHarmonicDual k₁ u * cylHarmonicDual k₂ v) x y =
      Complex.exp (-a * (k₁.kz * k₂.l - k₂.kz * k₁.l : ℂ)) *
        (cylHarmonicDual k₁ x * cylHarmonicDual k₂ y) := by
  have hiter := twistGen_iterate_eigen ((contDiff_cylHarmonicDual k₁).differentiable (by simp))
    ((contDiff_cylHarmonicDual k₂).differentiable (by simp)) (derivZ_cylHarmonicDual k₁)
    (derivPhi_cylHarmonicDual k₁) (derivZ_cylHarmonicDual k₂) (derivPhi_cylHarmonicDual k₂)
  have heig : (-Complex.I * (k₁.kz : ℂ)) * (-Complex.I * (k₂.l : ℂ)) -
      (-Complex.I * (k₁.l : ℂ)) * (-Complex.I * (k₂.kz : ℂ)) =
      -(k₁.kz * k₂.l - k₂.kz * k₁.l : ℂ) := by
    linear_combination ((k₁.kz : ℂ) * (k₂.l : ℂ) - (k₂.kz : ℂ) * (k₁.l : ℂ)) * Complex.I_sq
  rw [twistOpSeries_def]; simp_rw [hiter, heig, ← mul_assoc (a ^ _ / (_ ! : ℂ))]
  rw [tsum_mul_right]; congr 1; rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)]
  exact tsum_congr fun n ↦ by
    rw [show a ^ n / (n ! : ℂ) * (-(k₁.kz * k₂.l - k₂.kz * k₁.l : ℂ)) ^ n =
      (a ^ n * (-(k₁.kz * k₂.l - k₂.kz * k₁.l : ℂ)) ^ n) / (n ! : ℂ) by ring, ← mul_pow]
    congr 2; ring

/-- Explicit action of `R⁻¹ = F²` on `(c^{k₂} ⊗ c^{k₁})` giving
`exp(-i λ (k₁.kz k₂.l - k₂.kz k₁.l))`. -/
theorem cylInvRMatrix_cylHarmonicDual (lam : ℝ) (k₁ k₂ : CylMomentum) (x y : Minkowski4) :
    twistOpSeries (-Complex.I * (lam : ℂ))
        (fun u v ↦ cylHarmonicDual k₂ u * cylHarmonicDual k₁ v) x y =
      cylRMatrixPhase lam k₁ k₂ * (cylHarmonicDual k₂ x * cylHarmonicDual k₁ y) := by
  rw [twistOpSeries_cylHarmonicDual, cylRMatrixPhase_def, twistPhase_def]
  congr 2; push_cast; ring

/-- Corrected braided symmetry of `c^{k₁} ⊙_R c^{k₂}` (`\label{SintCyl}` L368):
`c^{k₁} ⊙_R c^{k₂} = exp (-i λ (k₁.kz k₂.l - k₂.kz k₁.l)) c^{k₂} ⊙_R c^{k₁}`. -/
theorem braidedSymm_cylAntifield_phase (lam : ℝ) (k₁ k₂ : CylMomentum) (x y : Minkowski4) :
    braidedSymmCyl lam (cylHarmonicDual k₁) (cylHarmonicDual k₂) x y =
      cylRMatrixPhase lam k₁ k₂ *
        braidedSymmCyl lam (cylHarmonicDual k₂) (cylHarmonicDual k₁) x y := by
  simp only [braidedSymmCyl_def, twistOpSeries_cylHarmonicDual, cylRMatrixPhase_def,
    twistPhase_def]
  set p := cylHarmonicDual k₁ x * cylHarmonicDual k₂ y +
    cylHarmonicDual k₁ y * cylHarmonicDual k₂ x
  have hsymm : cylHarmonicDual k₂ x * cylHarmonicDual k₁ y +
      cylHarmonicDual k₂ y * cylHarmonicDual k₁ x = p := by dsimp [p]; ring
  rw [← mul_add, ← mul_add, hsymm, show cylHarmonicDual k₁ x * cylHarmonicDual k₂ y +
    cylHarmonicDual k₁ y * cylHarmonicDual k₂ x = p from rfl]
  simp_rw [mul_left_comm (2 : ℂ)⁻¹]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]; congr 2; push_cast; ring

/-- Explicit counterexample for **Erratum 2 (`\label{SintCyl}` L368)**: at `λ = π/2`,
`k₁ = (0, 0, 0, 1)`, `k₂ = (0, 1, 1, 0)`, and `x = (0, 1, 0, 0)`, `c^{k₁} ⊙_R c^{k₂}` picks up
`-i = exp (-i λ (k₁.kz k₂.l - k₂.kz k₁.l))` rather than `+i = exp (+i λ ...)`. -/
theorem erratum_cylAntifield_braiding_sign :
    ∃ (lam : ℝ) (k₁ k₂ : CylMomentum) (x : Minkowski4),
      braidedSymmCyl lam (cylHarmonicDual k₁) (cylHarmonicDual k₂) x x =
        Complex.exp (-Complex.I * (twistPhase lam k₁ k₂ : ℂ)) *
          braidedSymmCyl lam (cylHarmonicDual k₂) (cylHarmonicDual k₁) x x ∧
      braidedSymmCyl lam (cylHarmonicDual k₁) (cylHarmonicDual k₂) x x ≠
        Complex.exp (Complex.I * (twistPhase lam k₁ k₂ : ℂ)) *
          braidedSymmCyl lam (cylHarmonicDual k₂) (cylHarmonicDual k₁) x x := by
  let lam : ℝ := Real.pi / 2; let k₁ : CylMomentum := ⟨0, 0, 0, 1⟩
  let k₂ : CylMomentum := ⟨0, 1, 1, 0⟩
  let x : Minkowski4 := WithLp.toLp 2 ![0, 1 * Real.cos 0, 1 * Real.sin 0, 0]
  refine ⟨lam, k₁, k₂, x, braidedSymm_cylAntifield_phase lam k₁ k₂ x x, fun heq ↦ ?_⟩
  rw [braidedSymm_cylAntifield_phase lam k₁ k₂ x x, cylRMatrixPhase_def] at heq
  have hb0 : Real.besselJ 0 0 = 1 := Complex.ofReal_inj.mp (by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, Real.ofReal_besselJ_intCast]
    simp [Complex.besselJ_zero])
  have h1 : cylHarmonicDual k₁ x = 1 := by
    rw [cylHarmonicDual_polar k₁ zero_le_one 0 0 0]; simp [k₁, hb0]
  have h2 : cylHarmonicDual k₂ x = (Real.besselJ 1 1 : ℂ) := by
    rw [cylHarmonicDual_polar k₂ zero_le_one 0 0 0]; simp [k₂]
  have hrhs : braidedSymmCyl lam (cylHarmonicDual k₂) (cylHarmonicDual k₁) x x ≠ 0 := by
    rw [braidedSymmCyl_def, twistOpSeries_cylHarmonicDual, h1, h2, mul_one, ← two_mul,
      ← mul_assoc, inv_mul_cancel₀ (two_ne_zero' ℂ), one_mul]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr besselJ_one_one_pos.ne')
  have hexp := mul_right_cancel₀ hrhs heq
  rw [show twistPhase lam k₁ k₂ = Real.pi / 2 by simp [twistPhase_def, lam, k₁, k₂]] at hexp
  have hl : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hr : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [hl, hr] at hexp
  exact Complex.I_ne_zero ((mul_eq_zero.mp (by linear_combination -hexp :
    (2 : ℂ) * Complex.I = 0)).resolve_left (by norm_num))

end Papers.arxiv_2604_28114

end
