module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Papers.arxiv_2609_09449.ADMM
public import Papers.arxiv_2609_09449.AfterimageTheory
public import Papers.arxiv_2609_09449.SlowRegionCalculus

/-!
# Semidefinite Square-Root Hölder Afterimage Slow Region under ADMM

Complete formalization of the $2 \times 2$ positive semidefinite square-root Hölder sensitivity
example under unit-step ADMM ($\sigma = \tau = 1$) from `arXiv:2609.09449v1`, proved under standard
Lean axioms:

1. **Explicit $2 \times 2$ Frobenius symmetric matrix calculus (`symm2`)**: coordinate constructor
   `symm2 a b d` on `Matrix.SymmFrobenius (Fin 2)`, Frobenius inner-product and norm formulas,
   Hilbert–Schmidt operator norm expansion over $\mathbb{S}^2$, Sylvester's $2 \times 2$ positive
   semidefinite characterization `symm2_mem_psdCone_iff`, and complementary Moreau decomposition on
   `ProperCone.psdCone`.
2. **SDP square-root Hölder data, standing assumptions, and exact KKT/ADMM fixed-point sets**:
   constraint matrix `sdpA1`, diagonal units `sdpE11` and `sdpE22`, row-coercive operator
   `sdpHolderOp` ($\bar{\mathcal{A}}\bar{\mathcal{A}}^* = 3$), frozen center parameter
   `sdpHolderLimitParam` with fixed-point ray `sdpCenterRay` ($\{\mathrm{diag}(t, -1) \mid t \ge
   0\}$), and moving petal parameter `sdpHolderPetalParam` with unique KKT triple
   `(sdpPrimalOpt ε, sdpYPlus ε, sdpDualSlack ε)` and singleton ADMM fixed-point set
   `{sdpPetalPoint ε}` for all $\varepsilon > 0$.
3. **Exact endpoint dislocation, square-root Hölder instantiation, and $\Theta(\varepsilon)$
   vanishing modulus**: negativity of the $(0, 0)$ entry of `sdpPetalPoint ε` on $(0, 1/2]$, exact
   projection onto the ray endpoint `symm2 0 0 (-1)` with
   $\mathrm{dist}(Z_\varepsilon, V_\varepsilon^{\mathrm{c}}) / \varepsilon \to \sqrt{3}$
   ($= \Theta(h_\varepsilon^{1/2})$), instantiation of `isAfterimageSlowRegionFamily_holderRegion`
   at $\gamma = 1 / 2$ (where `holderRegion` simplifies to `{sdpPetalPoint ε}`), exact state-free
   residual defect $-\tfrac{\varepsilon^3}{3} A_1 + \varepsilon^2 E_{11}$ of norm
   $\varepsilon^2 \sqrt{1 + \varepsilon^2 / 3}$, and $\rho_\varepsilon / \varepsilon \to 1 /
   \sqrt{3}$ ($\rho_\varepsilon = \Theta(\varepsilon)$) with identically zero petal drift defect.

## Main declarations

- $2 \times 2$ symmetric matrix API: `symm2`, `eq_symm2`, `inner_symm2`, `norm_symm2_sq`,
  `symm2_mem_psdCone_iff`, `psdCone_proj_sub_of_orth`, `hilbertSchmidtNorm_sq_symm2`.
- SDP problem data & regularity: `sdpA1`, `sdpE11`, `sdpE22`, `sdpHolderOp`,
  `isRowCoercive_sdpHolderOp`, `moorePenrose_sdpHolderOp`, `kerOpProj_sdpHolderOp`,
  `sdpHolderLimitParam`, `sdpHolderPetalParam`, `norm_sdpHolderPetalParam_sub`,
  `sdpHolderParamSet`, `standingAssumptions_sdpHolder`, `hasConstantResidualDiff_sdpHolder`.
- Exact KKT & fixed-point sets: `sdpCenterRay`, `kktSet_sdpHolderLimitParam`,
  `fixedPoints_sdpHolderLimitParam`, `sdpYPlus`, `sdpPrimalOpt`, `sdpDualSlack`, `sdpPetalPoint`,
  `sdpYPlus_sq`, `kktSet_sdpHolderPetalParam`, `fixedPoints_sdpHolderPetalParam`.
- Dislocation, Hölder ASR & exact modulus: `sdpPetalPoint_00_neg`,
  `infDist_sdpPetalPoint_sdpCenterRay_eq`, `tendsto_infDist_sdpPetalPoint_div`,
  `isTheta_infDist_sdpPetalPoint`, `holderRegion_sdpHolder_eq_singleton`,
  `isAfterimageSlowRegionFamily_sdpHolder`, `residualMap_sdpHolder_sub`,
  `norm_residualMap_sdpHolderLimitParam_sdpPetalPoint`, `vanishingModulus_sdpHolder_eq`,
  `tendsto_vanishingModulus_sdpHolder_div`, `isTheta_vanishingModulus_sdpHolder`.

## Source correspondence

Anchored to `sections/examples.tex`,
`figs/exp3/sqrt_holder.tex`, and
`sections/appendix.tex`:
- `\label{exp:sqrt}`, `\label{app:exp:sqrt}`:
  `sdpA1`, `sdpE11`, `sdpE22`, `sdpHolderOp`, `sdpHolderLimitParam`, `sdpHolderPetalParam`,
  `sdpCenterRay`, `fixedPoints_sdpHolderLimitParam`, `sdpYPlus`, `sdpPrimalOpt`, `sdpDualSlack`,
  `sdpPetalPoint`, `fixedPoints_sdpHolderPetalParam`, `infDist_sdpPetalPoint_sdpCenterRay_eq`,
  `tendsto_infDist_sdpPetalPoint_div`, `isTheta_infDist_sdpPetalPoint`,
  `residualMap_sdpHolder_sub`, `tendsto_vanishingModulus_sdpHolder_div`,
  `isTheta_vanishingModulus_sdpHolder`.
- `\label{thm:asr:holder-sensitivity}` ($\gamma = 1 / 2$ instantiation):
  `holderRegion_sdpHolder_eq_singleton`, `isAfterimageSlowRegionFamily_sdpHolder`.
- `\label{thm:asr:partial-superposition}`(i) (state-free ADMM defect):
  `hasConstantResidualDiff_sdpHolder`, `residualMap_sdpHolder_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2609_09449

/-! ### 1. Explicit $2 \times 2$ Symmetric Frobenius Matrix Calculus (`symm2`) -/

section Symm2Calculus

/-- Explicit $2 \times 2$ real symmetric matrix $\begin{bmatrix} a & b \\ b & d \end{bmatrix}$ in
`Matrix.SymmFrobenius (Fin 2)`. -/
def symm2 (a b d : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b)
      else (if j = 0 then b else d))
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)

/-- Entry $(0, 0)$ of `symm2 a b d`. -/
@[simp, grind =]
theorem toMatrix_symm2_00 (a b d : ℝ) : (symm2 a b d).toMatrix 0 0 = a := rfl

/-- Entry $(0, 1)$ of `symm2 a b d`. -/
@[simp, grind =]
theorem toMatrix_symm2_01 (a b d : ℝ) : (symm2 a b d).toMatrix 0 1 = b := rfl

/-- Entry $(1, 0)$ of `symm2 a b d`. -/
@[simp, grind =]
theorem toMatrix_symm2_10 (a b d : ℝ) : (symm2 a b d).toMatrix 1 0 = b := rfl

/-- Entry $(1, 1)$ of `symm2 a b d`. -/
@[simp, grind =]
theorem toMatrix_symm2_11 (a b d : ℝ) : (symm2 a b d).toMatrix 1 1 = d := rfl

/-- Coordinate decomposition of any $X \in \mathbb{S}^2$ as `symm2 X₀₀ X₀₁ X₁₁`. -/
theorem eq_symm2 (X : Matrix.SymmFrobenius (Fin 2)) :
    X = symm2 (X.toMatrix 0 0) (X.toMatrix 0 1) (X.toMatrix 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact X.toMatrix_apply_comm 1 0
  · rfl

/-- Coordinatewise equality criterion for `symm2`. -/
@[simp, grind =]
theorem symm2_inj {a₁ b₁ d₁ a₂ b₂ d₂ : ℝ} :
    symm2 a₁ b₁ d₁ = symm2 a₂ b₂ d₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hd⟩ ↦ by rw [ha, hb, hd]⟩
  exact ⟨by simpa using congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) 0) 0,
    by simpa using congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) 0) 1,
    by simpa using congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) 1) 1⟩

/-- `symm2 0 0 0` is the zero element of `Matrix.SymmFrobenius (Fin 2)`. -/
@[simp]
theorem symm2_zero : symm2 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Addition of `symm2` matrices is coordinatewise. -/
theorem add_symm2 (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    symm2 a₁ b₁ d₁ + symm2 a₂ b₂ d₂ = symm2 (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Negation of a `symm2` matrix is coordinatewise. -/
theorem neg_symm2 (a b d : ℝ) : -symm2 a b d = symm2 (-a) (-b) (-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Subtraction of `symm2` matrices is coordinatewise. -/
theorem sub_symm2 (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    symm2 a₁ b₁ d₁ - symm2 a₂ b₂ d₂ = symm2 (a₁ - a₂) (b₁ - b₂) (d₁ - d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Real scalar multiplication on `symm2` is coordinatewise. -/
theorem smul_symm2 (r a b d : ℝ) : r • symm2 a b d = symm2 (r * a) (r * b) (r * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Frobenius inner product of two `symm2` matrices:
$\langle \mathrm{symm2}(a_1, b_1, d_1), \mathrm{symm2}(a_2, b_2, d_2) \rangle =
a_1 a_2 + 2 b_1 b_2 + d_1 d_2$. -/
theorem inner_symm2 (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    ⟪symm2 a₁ b₁ d₁, symm2 a₂ b₂ d₂⟫_ℝ = a₁ * a₂ + 2 * b₁ * b₂ + d₁ * d₂ := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [toMatrix_symm2_00, toMatrix_symm2_01, toMatrix_symm2_10, toMatrix_symm2_11]
  ring

/-- Frobenius inner product of `symm2 a b d` with an arbitrary $X \in \mathbb{S}^2$. -/
theorem inner_symm2_left (a b d : ℝ) (X : Matrix.SymmFrobenius (Fin 2)) :
    ⟪symm2 a b d, X⟫_ℝ =
      a * X.toMatrix 0 0 + 2 * b * X.toMatrix 0 1 + d * X.toMatrix 1 1 := by
  conv_lhs => rw [eq_symm2 X]
  exact inner_symm2 a b d _ _ _

/-- Squared Frobenius norm of `symm2 a b d`:
$\|\mathrm{symm2}(a, b, d)\|_F^2 = a^2 + 2 b^2 + d^2$. -/
theorem norm_symm2_sq (a b d : ℝ) :
    ‖symm2 a b d‖ ^ 2 = a ^ 2 + 2 * b ^ 2 + d ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_symm2]
  ring

/-- Continuity of `(a, b, d) ↦ symm2 a b d` from any topological parameter space. -/
theorem continuous_symm2 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x ↦ symm2 (f x) (g x) (h x) := by
  have heq : (fun x ↦ symm2 (f x) (g x) (h x)) =
      fun x ↦ f x • symm2 1 0 0 + g x • symm2 0 1 0 + h x • symm2 0 0 1 := by
    funext x
    rw [smul_symm2, smul_symm2, smul_symm2, add_symm2, add_symm2]
    congr 1 <;> ring
  rw [heq]
  exact ((hf.smul continuous_const).add (hg.smul continuous_const)).add (hh.smul continuous_const)

private lemma dotProduct_symm2_mulVec (a b d : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (symm2 a b d).toMatrix.mulVec x =
      a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, toMatrix_symm2_00, toMatrix_symm2_01,
    toMatrix_symm2_10, toMatrix_symm2_11]
  ring

/-- Sylvester's $2 \times 2$ positive semidefinite criterion on `ProperCone.psdCone (Fin 2)`:
`symm2 a b d ∈ ProperCone.psdCone (Fin 2)` iff $a \ge 0$, $d \ge 0$, and $b^2 \le a d$. -/
theorem symm2_mem_psdCone_iff {a b d : ℝ} :
    symm2 a b d ∈ ProperCone.psdCone (Fin 2) ↔ 0 ≤ a ∧ 0 ≤ d ∧ b ^ 2 ≤ a * d := by
  rw [ProperCone.mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun ⟨ha, hd, hdet⟩ ↦ ⟨(symm2 a b d).isHermitian_toMatrix, fun x ↦ ?_⟩⟩
  · have eval_at : ∀ u v : ℝ, 0 ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2 := fun u v ↦ by
      let x : Fin 2 → ℝ := fun i ↦ if i = 0 then u else v
      have hx := hq x
      rw [star_trivial, dotProduct_symm2_mulVec] at hx
      simpa [x] using hx
    have ha : 0 ≤ a := by simpa using eval_at 1 0
    have hd : 0 ≤ d := by simpa using eval_at 0 1
    refine ⟨ha, hd, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have h0 := eval_at (-(d + 1)) b
      nlinarith [sq_nonneg b]
    · have h1 := eval_at (-b) a
      nlinarith
  · rw [star_trivial, dotProduct_symm2_mulVec]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb0 : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using hdet) (sq_nonneg b))
      subst hb0
      nlinarith [sq_nonneg (x 1)]
    · have hident : a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2) =
          (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by ring
      have hnn : 0 ≤ a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2) := by
        rw [hident]
        nlinarith [sq_nonneg (a * x 0 + b * x 1), sq_nonneg (x 1)]
      exact nonneg_of_mul_nonneg_right hnn ha_pos

/-- Moreau projection recovery on `ProperCone.psdCone n`: if $X, S \in \mathbb{S}_+^n$ satisfy
$\langle X, S \rangle = 0$, then $\Pi_{\mathbb{S}_+^n}(X - S) = X$ and
$\Pi_{(\mathbb{S}_+^n)^*}(-(X - S)) = S$. -/
theorem psdCone_proj_sub_of_orth {n : Type*} [Fintype n] {X S : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) (hS : S ∈ ProperCone.psdCone n) (horth : ⟪X, S⟫_ℝ = 0) :
    (ProperCone.psdCone n).proj (X - S) = X ∧
      (ProperCone.innerDual (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n))).proj
        (-(X - S)) = S := by
  have hpolar : -S ∈ (ProperCone.psdCone n).polar := by
    rw [ProperCone.mem_polar_psdCone_iff, neg_neg]
    exact hS
  have hm := (ProperCone.eq_proj_and_polar_proj_iff (K := ProperCone.psdCone n)
    (z := X - S) (x := X) (y := -S)).mpr
    ⟨hX, hpolar, by rw [inner_neg_right, horth, neg_zero], sub_eq_add_neg X S⟩
  refine ⟨hm.1.symm, ?_⟩
  have hp := hm.2
  rw [(ProperCone.psdCone n).polar_proj_eq_neg_innerDual_proj_neg] at hp
  exact (neg_inj.mp hp).symm

private noncomputable def symm2Iso : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] Matrix.SymmFrobenius (Fin 2) :=
  { toFun := fun v ↦ symm2 (v.ofLp 0) (v.ofLp 1 / √2) (v.ofLp 2)
    map_add' := fun u v ↦ by
      simp only [WithLp.ofLp_add, Pi.add_apply, add_div, add_symm2]
    map_smul' := fun r v ↦ by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_symm2,
        mul_div_assoc]
    invFun := fun X ↦ WithLp.toLp 2 fun i : Fin 3 ↦
      match i with
      | 0 => X.toMatrix 0 0
      | 1 => √2 * X.toMatrix 0 1
      | 2 => X.toMatrix 1 1
    left_inv := fun v ↦ by
      ext i
      fin_cases i
      · rfl
      · change √2 * (v.ofLp 1 / √2) = v.ofLp 1
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
      · rfl
    right_inv := fun X ↦ by
      change symm2 (X.toMatrix 0 0) (√2 * X.toMatrix 0 1 / √2) (X.toMatrix 1 1) = X
      rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
      exact (eq_symm2 X).symm
    norm_map' := fun v ↦ by
      have hsq : ‖symm2 (v.ofLp 0) (v.ofLp 1 / √2) (v.ofLp 2)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_symm2_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt zero_le_two]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Squared Hilbert–Schmidt norm expansion on `Matrix.SymmFrobenius (Fin 2)` over the canonical
orthonormal basis $\{E_{11}, \tfrac{1}{\sqrt{2}}(E_{12} + E_{21}), E_{22}\}$. -/
theorem hilbertSchmidtNorm_sq_symm2 {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] Y) :
    A.hilbertSchmidtNorm ^ 2 =
      ‖A (symm2 1 0 0)‖ ^ 2 + ‖A (symm2 0 (1 / √2) 0)‖ ^ 2 + ‖A (symm2 0 0 1)‖ ^ 2 := by
  let b₀ : OrthonormalBasis (Fin 3) ℝ (Matrix.SymmFrobenius (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).map symm2Iso
  let b := b₀.toHilbertBasis
  rw [A.sq_hilbertSchmidtNorm b, A.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b,
    ENNReal.toReal_ofReal (sq_nonneg _),
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b₀, Fin.sum_univ_three]
  have hb0 : b₀ 0 = symm2 1 0 0 := by
    simp [b₀, symm2Iso, EuclideanSpace.basisFun_apply]
  have hb1 : b₀ 1 = symm2 0 (1 / √2) 0 := by
    simp [b₀, symm2Iso, EuclideanSpace.basisFun_apply]
  have hb2 : b₀ 2 = symm2 0 0 1 := by
    simp [b₀, symm2Iso, EuclideanSpace.basisFun_apply]
  rw [hb0, hb1, hb2]
  rfl

/-- Asymptotic `=Θ[l]` helper from a nonzero limit of the quotient $f / g$. -/
theorem sdpIsTheta_of_tendsto_div {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hg : ∀ᶠ x in l, g x ≠ 0) (htend : Tendsto (fun x ↦ f x / g x) l (𝓝 c)) :
    f =Θ[l] g := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hdist : ∀ᶠ x in l, |f x / g x - c| < |c| / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp htend (|c| / 2) (half_pos hc_pos)
  refine ⟨IsBigO.of_bound (3 * |c| / 2) ?_, IsBigO.of_bound (2 / |c|) ?_⟩
  · filter_upwards [hg, hdist] with x hgx hx
    have hupper : |f x / g x| ≤ 3 * |c| / 2 := by
      have htri := abs_add_le (f x / g x - c) c
      rw [sub_add_cancel] at htri
      linarith
    rw [abs_div] at hupper
    have hmul := (div_le_iff₀ (abs_pos.mpr hgx)).mp hupper
    simpa only [Real.norm_eq_abs] using hmul
  · filter_upwards [hg, hdist] with x hgx hx
    have hlower : |c| / 2 ≤ |f x / g x| := by
      have htri := abs_sub_abs_le_abs_sub c (f x / g x)
      rw [abs_sub_comm] at htri
      linarith
    rw [abs_div] at hlower
    have hmul := (le_div_iff₀ (abs_pos.mpr hgx)).mp hlower
    have hrew : |g x| ≤ (2 / |c|) * |f x| := by
      have h1 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 / |c| by positivity)
      have h2 : (2 / |c|) * (|c| / 2 * |g x|) = |g x| := by field_simp [hc_pos.ne']
      linarith
    simpa only [Real.norm_eq_abs] using hrew

end Symm2Calculus

/-! ### 2. SDP Square-Root Hölder Problem Data, Projections, and Regularity -/

section SDPProblemData

/-- Constraint matrix $A_1 = \begin{bmatrix} 0 & 1 \\ 1 & -1 \end{bmatrix} \in \mathbb{S}^2$. -/
def sdpA1 : Matrix.SymmFrobenius (Fin 2) := symm2 0 1 (-1)

/-- Definitional unfolding of `sdpA1`. -/
theorem sdpA1_def : sdpA1 = symm2 0 1 (-1) := rfl

/-- Diagonal matrix unit $E_{11} = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix} \in \mathbb{S}^2$.
-/
def sdpE11 : Matrix.SymmFrobenius (Fin 2) := symm2 1 0 0

/-- Definitional unfolding of `sdpE11`. -/
theorem sdpE11_def : sdpE11 = symm2 1 0 0 := rfl

/-- Diagonal matrix unit $E_{22} = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix} \in \mathbb{S}^2$.
-/
def sdpE22 : Matrix.SymmFrobenius (Fin 2) := symm2 0 0 1

/-- Definitional unfolding of `sdpE22`. -/
theorem sdpE22_def : sdpE22 = symm2 0 0 1 := rfl

/-- Squared Frobenius norm $\|A_1\|_F^2 = 3$. -/
@[simp]
theorem norm_sdpA1_sq : ‖sdpA1‖ ^ 2 = 3 := by
  rw [sdpA1, norm_symm2_sq]; norm_num

/-- Frobenius norm $\|A_1\|_F = \sqrt{3}$. -/
theorem norm_sdpA1 : ‖sdpA1‖ = √3 := by
  rw [← Real.sqrt_sq (norm_nonneg sdpA1), norm_sdpA1_sq]

/-- Frobenius norm $\|E_{11}\|_F = 1$. -/
@[simp]
theorem norm_sdpE11 : ‖sdpE11‖ = 1 := by
  have hsq : ‖sdpE11‖ ^ 2 = 1 ^ 2 := by rw [sdpE11, norm_symm2_sq]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Frobenius norm $\|E_{22}\|_F = 1$. -/
@[simp]
theorem norm_sdpE22 : ‖sdpE22‖ = 1 := by
  have hsq : ‖sdpE22‖ ^ 2 = 1 ^ 2 := by rw [sdpE22, norm_symm2_sq]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Orthogonality $\langle A_1, E_{11} \rangle_F = 0$. -/
@[simp]
theorem inner_sdpA1_sdpE11 : ⟪sdpA1, sdpE11⟫_ℝ = 0 := by
  rw [sdpA1, sdpE11, inner_symm2]; norm_num

/-- Pairing $\langle A_1, E_{22} \rangle_F = -1$. -/
@[simp]
theorem inner_sdpA1_sdpE22 : ⟪sdpA1, sdpE22⟫_ℝ = -1 := by
  rw [sdpA1, sdpE22, inner_symm2]; norm_num

/-- Orthogonality $\langle E_{11}, E_{22} \rangle_F = 0$. -/
@[simp]
theorem inner_sdpE11_sdpE22 : ⟪sdpE11, sdpE22⟫_ℝ = 0 := by
  rw [sdpE11, sdpE22, inner_symm2]; norm_num

/-- Linear constraint operator $\bar{\mathcal{A}} : \mathbb{S}^2 \to_L \mathbb{R}$ mapping
$X \mapsto \langle A_1, X \rangle_F = 2 X_{0 1} - X_{1 1}$. -/
noncomputable def sdpHolderOp : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ := innerSL ℝ sdpA1

/-- Inner-product evaluation formula for `sdpHolderOp`. -/
theorem sdpHolderOp_apply_inner (X : Matrix.SymmFrobenius (Fin 2)) :
    sdpHolderOp X = ⟪sdpA1, X⟫_ℝ := rfl

/-- Coordinate evaluation formula $\bar{\mathcal{A}}(X) = 2 X_{0 1} - X_{1 1}$. -/
@[simp, grind =]
theorem sdpHolderOp_apply (X : Matrix.SymmFrobenius (Fin 2)) :
    sdpHolderOp X = 2 * X.toMatrix 0 1 - X.toMatrix 1 1 := by
  rw [sdpHolderOp_apply_inner, sdpA1, inner_symm2_left]
  ring

/-- Adjoint formula $\bar{\mathcal{A}}^*(y) = y A_1$. -/
@[simp]
theorem adjoint_sdpHolderOp (y : ℝ) :
    ContinuousLinearMap.adjoint sdpHolderOp y = y • sdpA1 := by
  refine ext_inner_left ℝ fun X ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, sdpHolderOp_apply_inner, real_inner_smul_right,
    real_inner_comm sdpA1 X, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- Gram operator evaluation $\bar{\mathcal{A}}(\bar{\mathcal{A}}^* y) = 3 y$. -/
theorem gram_sdpHolderOp (y : ℝ) :
    sdpHolderOp (ContinuousLinearMap.adjoint sdpHolderOp y) = 3 * y := by
  rw [adjoint_sdpHolderOp, map_smul, sdpHolderOp_apply_inner, real_inner_self_eq_norm_sq,
    norm_sdpA1_sq, smul_eq_mul, mul_comm]

/-- Uniform row coercivity
$\bar{\mathcal{A}}\bar{\mathcal{A}}^* \succeq 3\,\mathrm{Id}_{\mathbb{R}}$ of `sdpHolderOp`. -/
theorem isRowCoercive_sdpHolderOp : IsRowCoercive 3 sdpHolderOp := by
  refine ⟨by norm_num, fun y ↦ ?_⟩
  rw [gram_sdpHolderOp, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, RCLike.conj_to_real]
  linarith [sq_nonneg y]

/-- Gram inverse $(\bar{\mathcal{A}}\bar{\mathcal{A}}^*)^{-1}(b) = b / 3$. -/
@[simp]
theorem gramInv_sdpHolderOp (b : ℝ) : gramInv sdpHolderOp b = b / 3 := by
  have h := DFunLike.congr_fun (comp_adjoint_comp_gramInv isRowCoercive_sdpHolderOp) b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, gram_sdpHolderOp] at h
  linarith

/-- Moore–Penrose right pseudo-inverse $\bar{\mathcal{A}}^\dagger(b) = (b / 3) A_1$. -/
theorem moorePenrose_sdpHolderOp (b : ℝ) :
    moorePenrose sdpHolderOp b = (b / 3) • sdpA1 := by
  rw [moorePenrose_apply, gramInv_sdpHolderOp, adjoint_sdpHolderOp]

/-- Orthogonal projection $P_{\bar{\mathcal{A}}}(Y) = \tfrac{1}{3}\langle A_1, Y \rangle_F A_1$. -/
theorem rangeAdjProj_sdpHolderOp (Y : Matrix.SymmFrobenius (Fin 2)) :
    rangeAdjProj sdpHolderOp Y = (⟪sdpA1, Y⟫_ℝ / 3) • sdpA1 := by
  rw [rangeAdjProj_def, ContinuousLinearMap.comp_apply, moorePenrose_sdpHolderOp,
    sdpHolderOp_apply_inner]

/-- Kernel orthogonal projection
$P_{\bar{\mathcal{A}}}^\perp(Y) = Y - \tfrac{1}{3}\langle A_1, Y \rangle_F A_1$. -/
theorem kerOpProj_sdpHolderOp (Y : Matrix.SymmFrobenius (Fin 2)) :
    kerOpProj sdpHolderOp Y = Y - (⟪sdpA1, Y⟫_ℝ / 3) • sdpA1 := by
  rw [kerOpProj_apply, rangeAdjProj_sdpHolderOp]

/-- Limit (and frozen center) conic-LP parameter
$\bar{\theta} = (\bar{\mathcal{A}}, 0, E_{22})$. -/
noncomputable def sdpHolderLimitParam : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) ℝ :=
  ⟨sdpHolderOp, 0, sdpE22⟩

/-- Definitional unfolding of `sdpHolderLimitParam`. -/
theorem sdpHolderLimitParam_def : sdpHolderLimitParam = ⟨sdpHolderOp, 0, sdpE22⟩ := rfl

/-- Perturbed petal conic-LP parameter
$\theta_\varepsilon^{\mathrm{p}} = (\bar{\mathcal{A}}, \varepsilon^3, E_{22} + \varepsilon^2
E_{11})$. -/
noncomputable def sdpHolderPetalParam (ε : ℝ) : ConicLPParam (Matrix.SymmFrobenius (Fin 2)) ℝ :=
  ⟨sdpHolderOp, ε ^ 3, sdpE22 + (ε ^ 2) • sdpE11⟩

/-- Definitional unfolding of `sdpHolderPetalParam`. -/
theorem sdpHolderPetalParam_def (ε : ℝ) :
    sdpHolderPetalParam ε = ⟨sdpHolderOp, ε ^ 3, sdpE22 + (ε ^ 2) • sdpE11⟩ := rfl

/-- At $\varepsilon = 0$, `sdpHolderPetalParam 0` coincides with `sdpHolderLimitParam`. -/
@[simp]
theorem sdpHolderPetalParam_zero : sdpHolderPetalParam 0 = sdpHolderLimitParam := by
  ext <;> simp [sdpHolderPetalParam, sdpHolderLimitParam]

/-- Continuity of `ε ↦ sdpHolderPetalParam ε`. -/
theorem continuous_sdpHolderPetalParam : Continuous sdpHolderPetalParam := by
  refine continuous_iff_continuousAt.mpr fun ε₀ ↦ ?_
  rw [ContinuousAt, ConicLPParam.tendsto_iff]
  refine ⟨tendsto_const_nhds, (continuous_pow 3).continuousAt, ?_⟩
  exact (continuous_const.add ((continuous_pow 2).smul continuous_const)).continuousAt

/-- Exact parameter perturbation norm
$\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|_{\mathcal{D}} = \sqrt{\varepsilon^6 +
\varepsilon^4}$. -/
theorem norm_sdpHolderPetalParam_sub (ε : ℝ) :
    ‖sdpHolderPetalParam ε - sdpHolderLimitParam‖ = √(ε ^ 6 + ε ^ 4) := by
  rw [ConicLPParam.norm_eq_sqrt]
  have hop : (sdpHolderPetalParam ε - sdpHolderLimitParam).op.hilbertSchmidtNorm = 0 := by
    have h0 : (sdpHolderPetalParam ε - sdpHolderLimitParam).op = 0 := by
      simp [sdpHolderPetalParam, sdpHolderLimitParam]
    rw [h0]
    have hsq := hilbertSchmidtNorm_sq_symm2 (0 : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ)
    simp only [zero_apply, norm_zero, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff] at hsq
    exact hsq
  have hrhs : ‖(sdpHolderPetalParam ε - sdpHolderLimitParam).rhs‖ ^ 2 = ε ^ 6 := by
    simp only [ConicLPParam.sub_rhs, sdpHolderPetalParam, sdpHolderLimitParam, sub_zero,
      Real.norm_eq_abs, sq_abs]
    ring
  have hcost : ‖(sdpHolderPetalParam ε - sdpHolderLimitParam).cost‖ ^ 2 = ε ^ 4 := by
    have hc : (sdpHolderPetalParam ε - sdpHolderLimitParam).cost = (ε ^ 2) • sdpE11 := by
      simp [sdpHolderPetalParam, sdpHolderLimitParam]
    rw [hc, norm_smul, norm_sdpE11, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [hop, hrhs, hcost]
  ring_nf

/-- Factored perturbation norm
$\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|_{\mathcal{D}} = \varepsilon^2 \sqrt{1 +
\varepsilon^2}$. -/
theorem norm_sdpHolderPetalParam_sub_eq_mul (ε : ℝ) :
    ‖sdpHolderPetalParam ε - sdpHolderLimitParam‖ = ε ^ 2 * √(1 + ε ^ 2) := by
  rw [norm_sdpHolderPetalParam_sub, show ε ^ 6 + ε ^ 4 = (ε ^ 2) ^ 2 * (1 + ε ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg ε)]

/-- Compact parameter domain $U = \{\theta_\varepsilon^{\mathrm{p}} \mid \varepsilon \in [0, 1]\}$.
-/
noncomputable def sdpHolderParamSet : Set (ConicLPParam (Matrix.SymmFrobenius (Fin 2)) ℝ) :=
  sdpHolderPetalParam '' Set.Icc 0 1

/-- Compactness of `sdpHolderParamSet`. -/
theorem isCompact_sdpHolderParamSet : IsCompact sdpHolderParamSet :=
  isCompact_Icc.image continuous_sdpHolderPetalParam

/-- Membership $\bar{\theta} \in U$ of the limit parameter in `sdpHolderParamSet`. -/
theorem sdpHolderLimitParam_mem_paramSet : sdpHolderLimitParam ∈ sdpHolderParamSet :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, sdpHolderPetalParam_zero⟩

/-- Verification of `StandingAssumptions` for unit-step ADMM ($\sigma = \tau = 1$) on
`sdpHolderParamSet`. -/
theorem standingAssumptions_sdpHolder :
    ∃ L_U : ℝ → ℝ,
      StandingAssumptions (ProperCone.psdCone (Fin 2)) sdpHolderParamSet
        (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (admmMetricOp 1)
        (fun _ ↦ (1 / 2 : ℝ) * max 1 1) (min 1 (1 : ℝ)⁻¹) (max 1 (1 : ℝ)⁻¹) L_U := by
  refine standingAssumptions_admm (κ := 3) (ProperCone.psdCone (Fin 2)) isCompact_sdpHolderParamSet
    zero_lt_one ⟨zero_lt_one, one_lt_two⟩ ?_
  rintro _ ⟨_, -, rfl⟩
  exact isRowCoercive_sdpHolderOp

/-- State-independent linear residual difference property `HasConstantResidualDiff` on
`sdpHolderParamSet`. -/
theorem hasConstantResidualDiff_sdpHolder :
    HasConstantResidualDiff sdpHolderParamSet (admmMap (ProperCone.psdCone (Fin 2)) 1 1) := by
  refine hasConstantResidualDiff_admm (ProperCone.psdCone (Fin 2)) 1 1 isRowCoercive_sdpHolderOp ?_
  rintro _ ⟨_, -, rfl⟩
  rfl

/-- `sdpHolderPetalParam` forms a valid petal family in `sdpHolderParamSet` converging to
`sdpHolderLimitParam` as $\varepsilon \downarrow 0$. -/
theorem isPetalFamily_sdpHolderPetalParam :
    IsPetalFamily sdpHolderParamSet sdpHolderLimitParam sdpHolderPetalParam where
  mem_limit := sdpHolderLimitParam_mem_paramSet
  eventually_mem := Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
    ⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩
  tendsto_limit := by
    have h : Tendsto sdpHolderPetalParam (𝓝[>] 0) (𝓝 (sdpHolderPetalParam 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (continuous_sdpHolderPetalParam.tendsto 0)
    rwa [sdpHolderPetalParam_zero] at h

end SDPProblemData

/-! ### 3. Exact KKT Sets and ADMM Fixed-Point Sets (`σ = τ = 1`) -/

section ExactFixedPointSets

/-- Center ADMM fixed-point ray $V_Z = \{\mathrm{diag}(t, -1) \mid t \ge 0\} \subset \mathbb{S}^2$.
-/
def sdpCenterRay : Set (Matrix.SymmFrobenius (Fin 2)) :=
  (fun t : ℝ ↦ symm2 t 0 (-1)) '' Set.Ici 0

/-- Membership characterization for `sdpCenterRay`. -/
@[simp, grind =]
theorem mem_sdpCenterRay_iff {Z : Matrix.SymmFrobenius (Fin 2)} :
    Z ∈ sdpCenterRay ↔ ∃ t : ℝ, 0 ≤ t ∧ symm2 t 0 (-1) = Z := Iff.rfl

/-- Exact KKT set of `sdpHolderLimitParam`:
$\mathrm{KKT}(\bar{\theta}) = \{(\mathrm{diag}(t, 0), 0, E_{22}) \mid t \ge 0\}$. -/
theorem kktSet_sdpHolderLimitParam :
    kktSet (ProperCone.psdCone (Fin 2)) sdpHolderLimitParam =
      (fun t : ℝ ↦ (symm2 t 0 0, (0 : ℝ), sdpE22)) '' Set.Ici 0 := by
  ext ⟨X, y, S⟩
  rw [mem_kktSet_iff, isKKTPoint_iff, ProperCone.innerDual_psdCone]
  simp only [sdpHolderLimitParam, sdpHolderOp_apply, adjoint_sdpHolderOp, Set.mem_image,
    Set.mem_Ici, Prod.mk.injEq]
  constructor
  · rintro ⟨hAX, hdual, hcompl, hXK, hSK⟩
    have hS_eq : S = symm2 0 (-y) (1 + y) := by
      have hsub : S = sdpE22 - y • sdpA1 := eq_sub_of_add_eq' hdual
      rw [hsub, sdpE22, sdpA1, smul_symm2, sub_symm2]
      congr 1 <;> ring
    rw [hS_eq, symm2_mem_psdCone_iff] at hSK
    have hy0 : y = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [hSK.2.2]) (sq_nonneg y))
    have hS_e22 : S = sdpE22 := by
      rw [hS_eq, hy0, sdpE22]; congr 1 <;> ring
    rw [hS_e22, sdpE22, real_inner_comm, inner_symm2_left] at hcompl
    have hX11 : X.toMatrix 1 1 = 0 := by linarith
    have hX01 : X.toMatrix 0 1 = 0 := by linarith
    have hX_psd : symm2 (X.toMatrix 0 0) 0 0 ∈ ProperCone.psdCone (Fin 2) := by
      have hX_eq := eq_symm2 X
      rw [hX01, hX11] at hX_eq
      rwa [← hX_eq]
    have hX00 : 0 ≤ X.toMatrix 0 0 := (symm2_mem_psdCone_iff.mp hX_psd).1
    refine ⟨X.toMatrix 0 0, hX00, ?_, hy0.symm, hS_e22.symm⟩
    have hX_eq := (eq_symm2 X).symm
    rwa [hX01, hX11] at hX_eq
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · rw [sdpE22, inner_symm2]; ring
    · rw [symm2_mem_psdCone_iff]; exact ⟨ht, le_rfl, by norm_num⟩
    · rw [sdpE22, symm2_mem_psdCone_iff]; norm_num

/-- Exact ADMM fixed-point ray at `sdpHolderLimitParam`:
$\mathrm{Fix}(T_{\bar{\theta}}) = \{\mathrm{diag}(t, -1) \mid t \ge 0\}$. -/
theorem fixedPoints_sdpHolderLimitParam :
    fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 sdpHolderLimitParam) = sdpCenterRay := by
  have hbij := bijOn_kktSet_fixedPoints_admmMap (ProperCone.psdCone (Fin 2))
    (θ := sdpHolderLimitParam) isRowCoercive_sdpHolderOp zero_lt_one one_ne_zero
  rw [← hbij.image_eq, kktSet_sdpHolderLimitParam, ← Set.image_comp]
  refine Set.image_congr fun t _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [one_smul, sdpE22, sub_symm2]
  congr 1 <;> ring

/-- Solvability $\bar{\theta} \in \mathcal{D}_{\mathrm{KKT}}$ of `sdpHolderLimitParam`. -/
theorem sdpHolderLimitParam_mem_kktDomain :
    sdpHolderLimitParam ∈ kktDomain (ProperCone.psdCone (Fin 2)) := by
  rw [mem_kktDomain_iff, kktSet_sdpHolderLimitParam]
  exact ⟨(symm2 0 0 0, 0, sdpE22), 0, le_rfl, rfl⟩

/-- The constant family $\varepsilon \mapsto \bar{\theta}$ is a valid center family in
`sdpHolderParamSet`. -/
theorem isCenterFamily_sdpHolderConst :
    IsCenterFamily (ProperCone.psdCone (Fin 2)) sdpHolderParamSet sdpHolderLimitParam
      (fun _ ↦ sdpHolderLimitParam) where
  mem_limit := sdpHolderLimitParam_mem_paramSet
  mem_closure_kkt := subset_closure sdpHolderLimitParam_mem_kktDomain
  eventually_mem := Eventually.of_forall fun _ ↦
    ⟨sdpHolderLimitParam_mem_paramSet, sdpHolderLimitParam_mem_kktDomain⟩
  tendsto_limit := tendsto_const_nhds

/-- Parameter tag $\mathrm{tag}(\bar{\theta}) = (0, \mathrm{fin})$ for `sdpHolderLimitParam`. -/
theorem paramTag_sdpHolderLimitParam :
    paramTag (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpHolderLimitParam =
      (.zero, .fin) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_sdpHolder
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss sdpHolderLimitParam_mem_paramSet).mpr
    sdpHolderLimitParam_mem_kktDomain

/-- Upper root $y_\varepsilon = \tfrac{1}{2}(\varepsilon^2 + \varepsilon\sqrt{\varepsilon^2 + 4})$
of the dual PSD boundary quadratic $y^2 = \varepsilon^2(1 + y)$. -/
noncomputable def sdpYPlus (ε : ℝ) : ℝ := (ε ^ 2 + ε * √(ε ^ 2 + 4)) / 2

/-- Definitional unfolding of `sdpYPlus`. -/
theorem sdpYPlus_def (ε : ℝ) : sdpYPlus ε = (ε ^ 2 + ε * √(ε ^ 2 + 4)) / 2 := rfl

/-- At $\varepsilon = 0$, `sdpYPlus 0 = 0`. -/
@[simp]
theorem sdpYPlus_zero : sdpYPlus 0 = 0 := by simp [sdpYPlus]

/-- Unique primal optimal matrix
$X_\varepsilon = (\varepsilon^2 + 4)^{-1/2} u_\varepsilon u_\varepsilon^\top$ with
$u_\varepsilon = (y_\varepsilon, \varepsilon^2)^\top$. -/
noncomputable def sdpPrimalOpt (ε : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  (1 / √(ε ^ 2 + 4)) • symm2 (sdpYPlus ε ^ 2) (sdpYPlus ε * ε ^ 2) (ε ^ 4)

/-- Definitional unfolding of `sdpPrimalOpt`. -/
theorem sdpPrimalOpt_def (ε : ℝ) :
    sdpPrimalOpt ε =
      (1 / √(ε ^ 2 + 4)) • symm2 (sdpYPlus ε ^ 2) (sdpYPlus ε * ε ^ 2) (ε ^ 4) := rfl

/-- At $\varepsilon = 0$, `sdpPrimalOpt 0 = 0`. -/
@[simp]
theorem sdpPrimalOpt_zero : sdpPrimalOpt 0 = 0 := by simp [sdpPrimalOpt]

/-- Optimal dual slack matrix
$S_\varepsilon = \begin{bmatrix} \varepsilon^2 & -y_\varepsilon \\ -y_\varepsilon & 1 +
y_\varepsilon \end{bmatrix}$. -/
noncomputable def sdpDualSlack (ε : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  symm2 (ε ^ 2) (-sdpYPlus ε) (1 + sdpYPlus ε)

/-- Definitional unfolding of `sdpDualSlack`. -/
theorem sdpDualSlack_def (ε : ℝ) :
    sdpDualSlack ε = symm2 (ε ^ 2) (-sdpYPlus ε) (1 + sdpYPlus ε) := rfl

/-- Unique petal ADMM fixed point $Z_\varepsilon = X_\varepsilon - S_\varepsilon$. -/
noncomputable def sdpPetalPoint (ε : ℝ) : Matrix.SymmFrobenius (Fin 2) :=
  sdpPrimalOpt ε - sdpDualSlack ε

/-- Definitional unfolding of `sdpPetalPoint`. -/
theorem sdpPetalPoint_def (ε : ℝ) : sdpPetalPoint ε = sdpPrimalOpt ε - sdpDualSlack ε := rfl

/-- Exact quadratic identity $y_\varepsilon^2 = \varepsilon^2(1 + y_\varepsilon)$ for all
$\varepsilon \in \mathbb{R}$. -/
theorem sdpYPlus_sq (ε : ℝ) : sdpYPlus ε ^ 2 = ε ^ 2 * (1 + sdpYPlus ε) := by
  dsimp only [sdpYPlus]
  have hsq : √(ε ^ 2 + 4) ^ 2 = ε ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc ((ε ^ 2 + ε * √(ε ^ 2 + 4)) / 2) ^ 2
      = (ε ^ 4 + 2 * ε ^ 3 * √(ε ^ 2 + 4) + ε ^ 2 * √(ε ^ 2 + 4) ^ 2) / 4 := by ring
    _ = ε ^ 2 * (1 + (ε ^ 2 + ε * √(ε ^ 2 + 4)) / 2) := by rw [hsq]; ring

/-- Strict positivity $y_\varepsilon > 0$ for $\varepsilon > 0$. -/
theorem sdpYPlus_pos {ε : ℝ} (hε : 0 < ε) : 0 < sdpYPlus ε := by
  dsimp only [sdpYPlus]
  have hsp : 0 < √(ε ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Lower bound $\varepsilon^2 < y_\varepsilon$ for every $\varepsilon > 0$. -/
theorem sq_lt_sdpYPlus {ε : ℝ} (hε : 0 < ε) : ε ^ 2 < sdpYPlus ε := by
  have hlt : ε < √(ε ^ 2 + 4) := by
    conv_lhs => rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg ε) (by linarith)
  dsimp only [sdpYPlus]
  nlinarith

/-- Continuity of `sdpYPlus`. -/
theorem continuous_sdpYPlus : Continuous sdpYPlus :=
  ((continuous_pow 2).add
    (continuous_id.mul (Real.continuous_sqrt.comp
      ((continuous_pow 2).add continuous_const)))).div_const 2

/-- Continuity of `sdpPetalPoint`. -/
theorem continuous_sdpPetalPoint : Continuous sdpPetalPoint := by
  have hden : ∀ ε : ℝ, √(ε ^ 2 + 4) ≠ 0 := fun ε ↦
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc_inv : Continuous fun ε : ℝ ↦ 1 / √(ε ^ 2 + 4) :=
    continuous_const.div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)) hden
  have hc_X : Continuous sdpPrimalOpt :=
    hc_inv.smul (continuous_symm2 (continuous_sdpYPlus.pow 2)
      (continuous_sdpYPlus.mul (continuous_pow 2)) (continuous_pow 4))
  have hc_S : Continuous sdpDualSlack :=
    continuous_symm2 (continuous_pow 2) continuous_sdpYPlus.neg
      (continuous_const.add continuous_sdpYPlus)
  exact hc_X.sub hc_S

/-- At $\varepsilon = 0$, `sdpPetalPoint 0` equals the ray endpoint `symm2 0 0 (-1)`. -/
@[simp]
theorem sdpPetalPoint_zero : sdpPetalPoint 0 = symm2 0 0 (-1) := by
  have hy0 : sdpYPlus 0 = 0 := by simp [sdpYPlus]
  have hX0 : sdpPrimalOpt 0 = 0 := by
    rw [sdpPrimalOpt, hy0]; simp
  have hS0 : sdpDualSlack 0 = symm2 0 0 1 := by
    rw [sdpDualSlack, hy0]; congr 1 <;> ring
  rw [sdpPetalPoint, hX0, hS0, zero_sub, neg_symm2]
  congr 1 <;> ring

/-- Exact singleton KKT set of `sdpHolderPetalParam ε` for every $\varepsilon > 0$:
$\mathrm{KKT}(\theta_\varepsilon^{\mathrm{p}}) = \{(X_\varepsilon, y_\varepsilon,
S_\varepsilon)\}$. -/
theorem kktSet_sdpHolderPetalParam {ε : ℝ} (hε : 0 < ε) :
    kktSet (ProperCone.psdCone (Fin 2)) (sdpHolderPetalParam ε) =
      {(sdpPrimalOpt ε, sdpYPlus ε, sdpDualSlack ε)} := by
  have hsp : 0 < √(ε ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hy_pos : 0 < sdpYPlus ε := sdpYPlus_pos hε
  ext ⟨X, y, S⟩
  rw [mem_kktSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hp
    have hgap := hp.inner_cost_eq_inner_rhs
    rw [isKKTPoint_iff, ProperCone.innerDual_psdCone] at hp
    obtain ⟨hAX, hdual, hcompl, hXK, hSK⟩ := hp
    simp only [sdpHolderPetalParam, sdpHolderOp_apply, adjoint_sdpHolderOp] at hAX hdual hgap
    have hS_eq : S = symm2 (ε ^ 2) (-y) (1 + y) := by
      have hsub : S = sdpE22 + (ε ^ 2) • sdpE11 - y • sdpA1 := eq_sub_of_add_eq' hdual
      rw [hsub, sdpE22, sdpE11, sdpA1, smul_symm2, smul_symm2, add_symm2, sub_symm2]
      congr 1 <;> ring
    have hS_psd := symm2_mem_psdCone_iff.mp (hS_eq ▸ hSK)
    have hX_psd : 0 ≤ X.toMatrix 0 0 ∧ 0 ≤ X.toMatrix 1 1 ∧
        (X.toMatrix 0 1) ^ 2 ≤ X.toMatrix 0 0 * X.toMatrix 1 1 := by
      have h := hXK; rw [eq_symm2 X] at h; exact symm2_mem_psdCone_iff.mp h
    have hX11_pos : 0 < X.toMatrix 1 1 := by
      rcases eq_or_lt_of_le hX_psd.2.1 with h0 | hpos
      · have h01 : X.toMatrix 0 1 = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hX_psd.2.2]) (sq_nonneg _))
        linarith [pow_pos hε 3]
      · exact hpos
    have hy_pos' : 0 < y := by
      have hcost_X : ⟪sdpE22 + (ε ^ 2) • sdpE11, X⟫_ℝ =
          ε ^ 2 * X.toMatrix 0 0 + X.toMatrix 1 1 := by
        rw [sdpE22, sdpE11, smul_symm2, add_symm2, inner_symm2_left]; ring
      rw [hcost_X, RCLike.inner_apply, RCLike.conj_to_real] at hgap
      have hmul_pos : 0 < y * ε ^ 3 := by nlinarith [hX_psd.1, sq_nonneg ε]
      exact pos_of_mul_pos_left hmul_pos (pow_pos hε 3).le
    rw [hS_eq, real_inner_comm, inner_symm2_left] at hcompl
    have hsq_rel : 4 * y ^ 2 * (X.toMatrix 0 1) ^ 2 =
        (ε ^ 2 * X.toMatrix 0 0 - (1 + y) * X.toMatrix 1 1) ^ 2 +
          4 * (ε ^ 2 * (1 + y)) * (X.toMatrix 0 0 * X.toMatrix 1 1) := by
      have hlin : 2 * y * X.toMatrix 0 1 = ε ^ 2 * X.toMatrix 0 0 + (1 + y) * X.toMatrix 1 1 := by
        linarith
      calc 4 * y ^ 2 * (X.toMatrix 0 1) ^ 2
          = (2 * y * X.toMatrix 0 1) ^ 2 := by ring
        _ = (ε ^ 2 * X.toMatrix 0 0 + (1 + y) * X.toMatrix 1 1) ^ 2 := by rw [hlin]
        _ = (ε ^ 2 * X.toMatrix 0 0 - (1 + y) * X.toMatrix 1 1) ^ 2 +
              4 * (ε ^ 2 * (1 + y)) * (X.toMatrix 0 0 * X.toMatrix 1 1) := by ring
    have hy_quad_le : y ^ 2 ≤ ε ^ 2 * (1 + y) := by linarith [hS_psd.2.2]
    have hprod_le : y ^ 2 * (X.toMatrix 0 1) ^ 2 ≤
        (ε ^ 2 * (1 + y)) * (X.toMatrix 0 0 * X.toMatrix 1 1) :=
      mul_le_mul hy_quad_le hX_psd.2.2 (sq_nonneg _) (by positivity)
    have hdiag_eq : ε ^ 2 * X.toMatrix 0 0 = (1 + y) * X.toMatrix 1 1 := by
      have hsq0 : (ε ^ 2 * X.toMatrix 0 0 - (1 + y) * X.toMatrix 1 1) ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    have hX00_pos : 0 < X.toMatrix 0 0 := by
      have hpos : 0 < (1 + y) * X.toMatrix 1 1 := by positivity
      exact pos_of_mul_pos_right (hpos.trans_eq hdiag_eq.symm) (sq_nonneg ε)
    have hy_quad_eq : y ^ 2 = ε ^ 2 * (1 + y) := by
      have heq_prod : y ^ 2 * (X.toMatrix 0 1) ^ 2 =
          (ε ^ 2 * (1 + y)) * (X.toMatrix 0 0 * X.toMatrix 1 1) := by
        rw [hdiag_eq, sub_self, zero_pow two_ne_zero, zero_add] at hsq_rel
        linarith
      by_contra hne
      have hlt : y ^ 2 < ε ^ 2 * (1 + y) := lt_of_le_of_ne hy_quad_le hne
      have hstrict : y ^ 2 * (X.toMatrix 0 1) ^ 2 <
          (ε ^ 2 * (1 + y)) * (X.toMatrix 0 0 * X.toMatrix 1 1) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hX_psd.2.2 (sq_nonneg y))
          (mul_lt_mul_of_pos_right hlt (mul_pos hX00_pos hX11_pos))
      linarith
    have hy_eq : y = sdpYPlus ε := by
      have hfac : (y - sdpYPlus ε) * (y + (sdpYPlus ε - ε ^ 2)) = 0 := by
        calc (y - sdpYPlus ε) * (y + (sdpYPlus ε - ε ^ 2))
            = y ^ 2 - ε ^ 2 * y - (sdpYPlus ε ^ 2 - ε ^ 2 * sdpYPlus ε) := by ring
          _ = (y ^ 2 - ε ^ 2 * (1 + y)) - (sdpYPlus ε ^ 2 - ε ^ 2 * (1 + sdpYPlus ε)) := by ring
          _ = 0 := by rw [hy_quad_eq, sdpYPlus_sq]; ring
      have hpos2 : 0 < y + (sdpYPlus ε - ε ^ 2) := by linarith [sq_lt_sdpYPlus hε]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos2.ne')
    subst hy_eq
    have hX01_eq : ε ^ 2 * X.toMatrix 0 1 = sdpYPlus ε * X.toMatrix 1 1 := by
      have hlin : 2 * sdpYPlus ε * X.toMatrix 0 1 = 2 * (1 + sdpYPlus ε) * X.toMatrix 1 1 := by
        linarith
      have hmul : ε ^ 2 * (2 * sdpYPlus ε * X.toMatrix 0 1) =
          2 * sdpYPlus ε * (sdpYPlus ε * X.toMatrix 1 1) := by
        calc ε ^ 2 * (2 * sdpYPlus ε * X.toMatrix 0 1)
            = ε ^ 2 * (2 * (1 + sdpYPlus ε) * X.toMatrix 1 1) := by rw [hlin]
          _ = 2 * (ε ^ 2 * (1 + sdpYPlus ε)) * X.toMatrix 1 1 := by ring
          _ = 2 * sdpYPlus ε ^ 2 * X.toMatrix 1 1 := by rw [← sdpYPlus_sq]
          _ = 2 * sdpYPlus ε * (sdpYPlus ε * X.toMatrix 1 1) := by ring
      have hpos_2y : (2 * sdpYPlus ε) ≠ 0 := (by positivity : 0 < 2 * sdpYPlus ε).ne'
      exact mul_left_cancel₀ hpos_2y (by linarith)
    have h2y_sub : 2 * sdpYPlus ε - ε ^ 2 = ε * √(ε ^ 2 + 4) := by
      dsimp only [sdpYPlus]; ring
    have hX11_val : X.toMatrix 1 1 = ε ^ 4 / √(ε ^ 2 + 4) := by
      have h1 : ε ^ 2 * (2 * X.toMatrix 0 1 - X.toMatrix 1 1) = ε ^ 5 := by
        rw [hAX]; ring
      have h2 : ε ^ 2 * (2 * X.toMatrix 0 1 - X.toMatrix 1 1) =
          (2 * sdpYPlus ε - ε ^ 2) * X.toMatrix 1 1 := by
        calc ε ^ 2 * (2 * X.toMatrix 0 1 - X.toMatrix 1 1)
            = 2 * (ε ^ 2 * X.toMatrix 0 1) - ε ^ 2 * X.toMatrix 1 1 := by ring
          _ = (2 * sdpYPlus ε - ε ^ 2) * X.toMatrix 1 1 := by rw [hX01_eq]; ring
      rw [h2, h2y_sub] at h1
      have h3 : √(ε ^ 2 + 4) * X.toMatrix 1 1 = ε ^ 4 :=
        mul_left_cancel₀ hε.ne' (by linarith)
      exact (eq_div_iff hsp.ne').mpr (by linarith)
    have hX01_val : X.toMatrix 0 1 = sdpYPlus ε * ε ^ 2 / √(ε ^ 2 + 4) := by
      have h1 := hX01_eq
      rw [hX11_val] at h1
      have h2 : ε ^ 2 * X.toMatrix 0 1 = ε ^ 2 * (sdpYPlus ε * ε ^ 2 / √(ε ^ 2 + 4)) := by
        calc ε ^ 2 * X.toMatrix 0 1 = sdpYPlus ε * (ε ^ 4 / √(ε ^ 2 + 4)) := h1
          _ = ε ^ 2 * (sdpYPlus ε * ε ^ 2 / √(ε ^ 2 + 4)) := by ring
      exact mul_left_cancel₀ (pow_pos hε 2).ne' h2
    have hX00_val : X.toMatrix 0 0 = sdpYPlus ε ^ 2 / √(ε ^ 2 + 4) := by
      have h1 := hdiag_eq
      rw [hX11_val] at h1
      have h2 : ε ^ 2 * X.toMatrix 0 0 = ε ^ 2 * (sdpYPlus ε ^ 2 / √(ε ^ 2 + 4)) := by
        calc ε ^ 2 * X.toMatrix 0 0 = (1 + sdpYPlus ε) * (ε ^ 4 / √(ε ^ 2 + 4)) := h1
          _ = ε ^ 2 * ((ε ^ 2 * (1 + sdpYPlus ε)) / √(ε ^ 2 + 4)) := by ring
          _ = ε ^ 2 * (sdpYPlus ε ^ 2 / √(ε ^ 2 + 4)) := by rw [← sdpYPlus_sq]
      exact mul_left_cancel₀ (pow_pos hε 2).ne' h2
    have hX_eq : X = sdpPrimalOpt ε := by
      rw [eq_symm2 X, hX00_val, hX01_val, hX11_val, sdpPrimalOpt, smul_symm2, symm2_inj]
      exact ⟨by ring, by ring, by ring⟩
    have hS_opt : S = sdpDualSlack ε := hS_eq
    rw [hX_eq, hS_opt]
  · rintro ⟨rfl, rfl, rfl⟩
    rw [isKKTPoint_iff, ProperCone.innerDual_psdCone]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sdpHolderPetalParam, sdpPrimalOpt, map_smul, sdpHolderOp_apply, toMatrix_symm2_01,
        toMatrix_symm2_11, smul_eq_mul]
      have h2y : 2 * sdpYPlus ε - ε ^ 2 = ε * √(ε ^ 2 + 4) := by dsimp only [sdpYPlus]; ring
      calc 1 / √(ε ^ 2 + 4) * (2 * (sdpYPlus ε * ε ^ 2) - ε ^ 4)
          = 1 / √(ε ^ 2 + 4) * (ε ^ 2 * (2 * sdpYPlus ε - ε ^ 2)) := by ring
        _ = 1 / √(ε ^ 2 + 4) * (ε ^ 2 * (ε * √(ε ^ 2 + 4))) := by rw [h2y]
        _ = ε ^ 3 := by field_simp [hsp.ne']
    · rw [sdpHolderPetalParam, adjoint_sdpHolderOp, sdpA1, sdpDualSlack, sdpE22, sdpE11,
        smul_symm2, smul_symm2, add_symm2, add_symm2]
      congr 1 <;> ring
    · rw [sdpPrimalOpt, sdpDualSlack, real_inner_smul_left, inner_symm2]
      have h0 : sdpYPlus ε ^ 2 * ε ^ 2 + 2 * (sdpYPlus ε * ε ^ 2) * (-sdpYPlus ε) +
          ε ^ 4 * (1 + sdpYPlus ε) = 0 := by
        calc sdpYPlus ε ^ 2 * ε ^ 2 + 2 * (sdpYPlus ε * ε ^ 2) * (-sdpYPlus ε) +
                ε ^ 4 * (1 + sdpYPlus ε)
            = ε ^ 2 * (-sdpYPlus ε ^ 2 + ε ^ 2 * (1 + sdpYPlus ε)) := by ring
          _ = 0 := by rw [sdpYPlus_sq]; ring
      rw [h0, mul_zero]
    · refine (ProperCone.psdCone (Fin 2)).smul_mem ?_ (by positivity)
      rw [symm2_mem_psdCone_iff]
      exact ⟨sq_nonneg _, by positivity, by ring_nf; exact le_rfl⟩
    · rw [sdpDualSlack, symm2_mem_psdCone_iff]
      exact ⟨sq_nonneg ε, by linarith, by rw [neg_sq, sdpYPlus_sq]⟩

/-- Exact singleton ADMM fixed-point set of `sdpHolderPetalParam ε` for every $\varepsilon > 0$:
$\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{p}}}) = \{Z_\varepsilon\}$. -/
theorem fixedPoints_sdpHolderPetalParam {ε : ℝ} (hε : 0 < ε) :
    fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpHolderPetalParam ε)) =
      {sdpPetalPoint ε} := by
  have hbij := bijOn_kktSet_fixedPoints_admmMap (ProperCone.psdCone (Fin 2))
    (θ := sdpHolderPetalParam ε) isRowCoercive_sdpHolderOp zero_lt_one one_ne_zero
  rw [← hbij.image_eq, kktSet_sdpHolderPetalParam hε, Set.image_singleton, one_smul]
  rfl

/-- Solvability $\theta_\varepsilon^{\mathrm{p}} \in \mathcal{D}_{\mathrm{KKT}}$ for every
$\varepsilon \ge 0$. -/
theorem sdpHolderPetalParam_mem_kktDomain {ε : ℝ} (hε : 0 ≤ ε) :
    sdpHolderPetalParam ε ∈ kktDomain (ProperCone.psdCone (Fin 2)) := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · simpa using sdpHolderLimitParam_mem_kktDomain
  · rw [mem_kktDomain_iff, kktSet_sdpHolderPetalParam hpos]
    exact Set.singleton_nonempty _

/-- Parameter tag $\mathrm{tag}(\theta_\varepsilon^{\mathrm{p}}) = (0, \mathrm{fin})$ for all
$\varepsilon \ge 0$. -/
theorem paramTag_sdpHolderPetalParam {ε : ℝ} (hε : 0 ≤ ε) :
    paramTag (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpHolderPetalParam ε) = (.zero, .fin) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_admm (ProperCone.psdCone (Fin 2))
    (U := {sdpHolderPetalParam ε}) isCompact_singleton zero_lt_one ⟨zero_lt_one, one_lt_two⟩
    fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ]; exact isRowCoercive_sdpHolderOp
  exact (paramTag_eq_zero_fin_iff_mem_kktDomain hAss (Set.mem_singleton _)).mpr
    (sdpHolderPetalParam_mem_kktDomain hε)

end ExactFixedPointSets

/-! ### 4. Endpoint Dislocation, Square-Root Hölder ASR, and Exact Vanishing Modulus -/

section DislocationAndModulus

/-- Explicit formula for the $(0, 0)$ entry of `sdpPetalPoint ε`:
$(Z_\varepsilon)_{0 0} = \varepsilon^2 \bigl(\tfrac{1 + y_\varepsilon}{\sqrt{\varepsilon^2 + 4}} -
1\bigr)$. -/
theorem sdpPetalPoint_00_eq (ε : ℝ) :
    (sdpPetalPoint ε).toMatrix 0 0 =
      ε ^ 2 * ((1 + sdpYPlus ε) / √(ε ^ 2 + 4) - 1) := by
  have hsp : √(ε ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change ((1 / √(ε ^ 2 + 4)) • symm2 (sdpYPlus ε ^ 2) (sdpYPlus ε * ε ^ 2) (ε ^ 4) -
      symm2 (ε ^ 2) (-sdpYPlus ε) (1 + sdpYPlus ε)).toMatrix 0 0 = _
  rw [smul_symm2, sub_symm2, toMatrix_symm2_00, sdpYPlus_sq]
  field_simp [hsp]

/-- Strict negativity $(Z_\varepsilon)_{0 0} < 0$ for $\varepsilon \in (0, 1 / 2]$. -/
theorem sdpPetalPoint_00_neg {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (sdpPetalPoint ε).toMatrix 0 0 < 0 := by
  rw [sdpPetalPoint_00_eq]
  have hsp2 : (2 : ℝ) ≤ √(ε ^ 2 + 4) := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hsp3 : √(ε ^ 2 + 4) < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hε.1, hε.2])
  have hy_lt : 1 + sdpYPlus ε < 2 := by
    dsimp only [sdpYPlus]
    nlinarith [hε.1, hε.2]
  have hdiv_lt : (1 + sdpYPlus ε) / √(ε ^ 2 + 4) < 1 :=
    (div_lt_one (by positivity)).mpr (hy_lt.trans_le hsp2)
  exact mul_neg_of_pos_of_neg (pow_pos hε.1 2) (sub_neg.mpr hdiv_lt)

/-- Exact distance from `sdpPetalPoint ε` to `sdpCenterRay` on $(0, 1 / 2]$: the nearest point on
the ray is the endpoint `symm2 0 0 (-1)`. -/
theorem infDist_sdpPetalPoint_sdpCenterRay_eq {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Metric.infDist (sdpPetalPoint ε) sdpCenterRay =
      ‖sdpPetalPoint ε - symm2 0 0 (-1)‖ := by
  have h0_mem : symm2 0 0 (-1) ∈ sdpCenterRay := ⟨0, le_rfl, rfl⟩
  refine le_antisymm ?_ ?_
  · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem h0_mem
  · refine (Metric.le_infDist ⟨symm2 0 0 (-1), h0_mem⟩).mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    change dist (sdpPetalPoint ε) (symm2 0 0 (-1)) ≤ dist (sdpPetalPoint ε) (symm2 t 0 (-1))
    rw [dist_eq_norm, dist_eq_norm]
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have hneg := sdpPetalPoint_00_neg hε
    have hsq : ‖sdpPetalPoint ε - symm2 0 0 (-1)‖ ^ 2 ≤
        ‖sdpPetalPoint ε - symm2 t 0 (-1)‖ ^ 2 := by
      conv_lhs => rw [eq_symm2 (sdpPetalPoint ε)]
      conv_rhs => rw [eq_symm2 (sdpPetalPoint ε)]
      rw [sub_symm2, sub_symm2, norm_symm2_sq, norm_symm2_sq]
      nlinarith [sq_nonneg t]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Right-hand limit $y_\varepsilon / \varepsilon \to 1$ as $\varepsilon \downarrow 0$. -/
theorem tendsto_sdpYPlus_div :
    Tendsto (fun ε : ℝ ↦ sdpYPlus ε / ε) (𝓝[>] 0) (𝓝 1) := by
  have heq : (fun ε : ℝ ↦ sdpYPlus ε / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (ε + √(ε ^ 2 + 4)) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [sdpYPlus]
    field_simp [hε.ne']
  have hcont : Continuous fun ε : ℝ ↦ (ε + √(ε ^ 2 + 4)) / 2 :=
    (continuous_id.add (Real.continuous_sqrt.comp
      ((continuous_pow 2).add continuous_const))).div_const 2
  have hval : ((0 : ℝ) + √((0 : ℝ) ^ 2 + 4)) / 2 = 1 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have htend : Tendsto (fun ε : ℝ ↦ (ε + √(ε ^ 2 + 4)) / 2) (𝓝[>] 0) (𝓝 1) := by
    simpa only [hval] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)
  exact htend.congr' heq.symm

/-- First-order vector expansion
$\varepsilon^{-1}(Z_\varepsilon - \mathrm{diag}(0, -1)) \to A_1$ in $\mathbb{S}^2$ as
$\varepsilon \downarrow 0$. -/
theorem tendsto_inv_smul_sdpPetalPoint_sub_endpoint :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ • (sdpPetalPoint ε - symm2 0 0 (-1))) (𝓝[>] 0) (𝓝 sdpA1) := by
  let f₀ : ℝ → ℝ := fun ε ↦ ε * ((1 + sdpYPlus ε) / √(ε ^ 2 + 4) - 1)
  let f₁ : ℝ → ℝ := fun ε ↦ (sdpYPlus ε / ε) * (ε ^ 2 / √(ε ^ 2 + 4) + 1)
  let f₂ : ℝ → ℝ := fun ε ↦ ε ^ 3 / √(ε ^ 2 + 4) - sdpYPlus ε / ε
  have heq : (fun ε : ℝ ↦ ε⁻¹ • (sdpPetalPoint ε - symm2 0 0 (-1))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε ↦ symm2 (f₀ ε) (f₁ ε) (f₂ ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsp : √(ε ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    ext i j
    fin_cases i <;> fin_cases j
    · change ε⁻¹ * ((sdpPetalPoint ε).toMatrix 0 0 - 0) = f₀ ε
      rw [sub_zero, sdpPetalPoint_00_eq]; dsimp only [f₀]; field_simp [hε.ne']
    · change ε⁻¹ * (1 / √(ε ^ 2 + 4) * (sdpYPlus ε * ε ^ 2) - (-sdpYPlus ε) - 0) = f₁ ε
      dsimp only [f₁]; field_simp [hε.ne', hsp]; ring
    · change ε⁻¹ * (1 / √(ε ^ 2 + 4) * (sdpYPlus ε * ε ^ 2) - (-sdpYPlus ε) - 0) = f₁ ε
      dsimp only [f₁]; field_simp [hε.ne', hsp]; ring
    · change ε⁻¹ * (1 / √(ε ^ 2 + 4) * ε ^ 4 - (1 + sdpYPlus ε) - (-1)) = f₂ ε
      dsimp only [f₂]; field_simp [hε.ne', hsp]; ring
  have hden : ∀ ε : ℝ, √(ε ^ 2 + 4) ≠ 0 := fun ε ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc₀ : Continuous f₀ :=
    continuous_id.mul (((continuous_const.add continuous_sdpYPlus).div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)) hden).sub
      continuous_const)
  have hf₀ : Tendsto f₀ (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto f₀ (𝓝[>] 0) (𝓝 (f₀ 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hc₀.tendsto 0)
    simpa [f₀] using h
  have hc_aux1 : Continuous fun ε : ℝ ↦ ε ^ 2 / √(ε ^ 2 + 4) + 1 :=
    ((continuous_pow 2).div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
      hden).add continuous_const
  have hf₁ : Tendsto f₁ (𝓝[>] 0) (𝓝 1) := by
    have haux1 : Tendsto (fun ε : ℝ ↦ ε ^ 2 / √(ε ^ 2 + 4) + 1) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ 2 / √((0 : ℝ) ^ 2 + 4) + 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hc_aux1.tendsto 0)
    have h := tendsto_sdpYPlus_div.mul haux1
    simpa [f₁] using h
  have hc_aux2 : Continuous fun ε : ℝ ↦ ε ^ 3 / √(ε ^ 2 + 4) :=
    (continuous_pow 3).div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
      hden
  have hf₂ : Tendsto f₂ (𝓝[>] 0) (𝓝 (-1)) := by
    have haux2 : Tendsto (fun ε : ℝ ↦ ε ^ 3 / √(ε ^ 2 + 4)) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) ^ 3 / √((0 : ℝ) ^ 2 + 4))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hc_aux2.tendsto 0)
    have h := haux2.sub tendsto_sdpYPlus_div
    simpa [f₂] using h
  have hsymm : Tendsto (fun ε ↦ symm2 (f₀ ε) (f₁ ε) (f₂ ε)) (𝓝[>] 0) (𝓝 sdpA1) := by
    have hcont : Continuous fun p : ℝ × ℝ × ℝ ↦ symm2 p.1 p.2.1 p.2.2 :=
      continuous_symm2 continuous_fst (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)
    have hp := hf₀.prodMk_nhds (hf₁.prodMk_nhds hf₂)
    exact (hcont.tendsto (0, 1, -1)).comp hp
  exact hsymm.congr' heq.symm

/-- Exact first-order dislocation limit
$\mathrm{dist}(Z_\varepsilon, \mathrm{Fix}(T_{\bar{\theta}})) / \varepsilon \to \sqrt{3}$ as
$\varepsilon \downarrow 0$. -/
theorem tendsto_infDist_sdpPetalPoint_div :
    Tendsto
      (fun ε : ℝ ↦ Metric.infDist (sdpPetalPoint ε)
        (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 sdpHolderLimitParam)) / ε)
      (𝓝[>] 0) (𝓝 √3) := by
  rw [fixedPoints_sdpHolderLimitParam]
  have heq : (fun ε : ℝ ↦ Metric.infDist (sdpPetalPoint ε) sdpCenterRay / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ‖ε⁻¹ • (sdpPetalPoint ε - symm2 0 0 (-1))‖ := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [infDist_sdpPetalPoint_sdpCenterRay_eq hε, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hε.1.le), div_eq_inv_mul]
  have hnorm := tendsto_inv_smul_sdpPetalPoint_sub_endpoint.norm
  rw [norm_sdpA1] at hnorm
  exact hnorm.congr' heq.symm

/-- Square-root Hölder dislocation rate
$\mathrm{dist}(Z_\varepsilon, \mathrm{Fix}(T_{\bar{\theta}})) =
\Theta(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|_{\mathcal{D}}^{1 / 2})$ as
$\varepsilon \downarrow 0$. -/
theorem isTheta_infDist_sdpPetalPoint :
    (fun ε : ℝ ↦ Metric.infDist (sdpPetalPoint ε)
      (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 sdpHolderLimitParam))) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ ‖sdpHolderPetalParam ε - sdpHolderLimitParam‖ ^ (1 / 2 : ℝ)) := by
  have h1 : (fun ε : ℝ ↦ Metric.infDist (sdpPetalPoint ε)
      (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 sdpHolderLimitParam))) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ ε) :=
    sdpIsTheta_of_tendsto_div (Real.sqrt_pos.mpr (by norm_num)).ne'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ ne_of_gt hε)
      tendsto_infDist_sdpPetalPoint_div
  have h2_lim : Tendsto
      (fun ε : ℝ ↦ ‖sdpHolderPetalParam ε - sdpHolderLimitParam‖ ^ (1 / 2 : ℝ) / ε)
      (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun ε : ℝ ↦ ‖sdpHolderPetalParam ε - sdpHolderLimitParam‖ ^ (1 / 2 : ℝ) / ε)
        =ᶠ[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ (√(1 + ε ^ 2)) ^ (1 / 2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [norm_sdpHolderPetalParam_sub_eq_mul ε,
        Real.mul_rpow (sq_nonneg ε) (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow (ε ^ 2),
        Real.sqrt_sq hε.le, mul_div_cancel_left₀ _ hε.ne']
    have hcont : Continuous fun ε : ℝ ↦ (√(1 + ε ^ 2)) ^ (1 / 2 : ℝ) :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).rpow_const
        fun _ ↦ Or.inr (by norm_num)
    have hval : (√(1 + (0 : ℝ) ^ 2)) ^ (1 / 2 : ℝ) = 1 := by simp
    have htend : Tendsto (fun ε : ℝ ↦ (√(1 + ε ^ 2)) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [hval] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hcont.tendsto 0)
    exact htend.congr' heq.symm
  have h2 : (fun ε : ℝ ↦ ‖sdpHolderPetalParam ε - sdpHolderLimitParam‖ ^ (1 / 2 : ℝ)) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ ε) :=
    sdpIsTheta_of_tendsto_div one_ne_zero
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ ne_of_gt hε) h2_lim
  exact h1.trans h2.symm

/-- For every $\varepsilon > 0$, `holderRegion` for the SDP square-root Hölder family simplifies to
the singleton `{sdpPetalPoint ε}`. -/
theorem holderRegion_sdpHolder_eq_singleton {ε : ℝ} (hε : 0 < ε) :
    holderRegion (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpHolderLimitParam
      sdpHolderPetalParam sdpPetalPoint ε = {sdpPetalPoint ε} := by
  rw [holderRegion_def,
    shiftedFixedSet_eq_fixedPoints_of_paramTag_zero_fin (paramTag_sdpHolderPetalParam hε.le),
    fixedPoints_sdpHolderPetalParam hε]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Metric.mem_closedBall, and_iff_left_iff_imp]
  rintro rfl
  rw [dist_self]
  exact mul_nonneg (by norm_num) Metric.infDist_nonneg

/-- Instantiation of the square-root Hölder afterimage slow region certificate ($\gamma = 1 / 2$)
showing `{sdpPetalPoint ε}` is an afterimage slow region family for the frozen center
`sdpHolderLimitParam` with respect to `sdpHolderPetalParam`. -/
theorem isAfterimageSlowRegionFamily_sdpHolder :
    IsAfterimageSlowRegionFamily (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (fun _ ↦ sdpHolderLimitParam) sdpHolderPetalParam (fun ε ↦ {sdpPetalPoint ε}) ∧
      vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (fun _ ↦ sdpHolderLimitParam)
        (fun ε ↦ {sdpPetalPoint ε}) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ‖sdpHolderPetalParam ε - sdpHolderLimitParam‖ ^ (1 - (1 / 2 : ℝ))) := by
  obtain ⟨L_U, hAss⟩ := standingAssumptions_sdpHolder
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sdpHolderPetalParam ε ≠ sdpHolderLimitParam := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) hEq
    have hrhs := congrArg ConicLPParam.rhs hEq
    simp only [sdpHolderPetalParam, sdpHolderLimitParam] at hrhs
    exact (pow_pos hε 3).ne' hrhs
  have htag_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      paramTag (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        (sdpHolderPetalParam ε) = (.zero, .fin) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      paramTag_sdpHolderPetalParam hε.le
  have hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      sdpPetalPoint ε ∈ shiftedFixedSet (admmMetricOp 1)
        (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpHolderPetalParam ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [shiftedFixedSet_eq_fixedPoints_of_paramTag_zero_fin (paramTag_sdpHolderPetalParam hε.le),
      fixedPoints_sdpHolderPetalParam hε]
    exact Set.mem_singleton _
  have hz_bdd : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖sdpPetalPoint ε‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image continuous_sdpPetalPoint).isBounded.subset_closedBall 0
    refine ⟨B, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hB ⟨ε, ⟨hε.1.le, hε.2.le⟩, rfl⟩
  obtain ⟨hASR_hold, hBigO_hold⟩ := isAfterimageSlowRegionFamily_holderRegion
    hAss isPetalFamily_sdpHolderPetalParam paramTag_sdpHolderLimitParam
    ⟨by norm_num, by norm_num⟩ hne htag_p hz_mem hz_bdd isTheta_infDist_sdpPetalPoint
  let Hreg := holderRegion (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
    sdpHolderLimitParam sdpHolderPetalParam sdpPetalPoint
  have hev_set : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Hreg ε = {sdpPetalPoint ε} :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ holderRegion_sdpHolder_eq_singleton hε
  have hev_mod : vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (fun _ ↦ sdpHolderLimitParam) (fun ε ↦ {sdpPetalPoint ε}) =ᶠ[𝓝[>] (0 : ℝ)]
      vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        (fun _ ↦ sdpHolderLimitParam) Hreg :=
    hev_set.mono fun ε hε ↦ by simp only [vanishingModulus_apply, hε]
  have hSR : IsSlowRegionFamily (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (fun _ ↦ sdpHolderLimitParam) (fun ε ↦ {sdpPetalPoint ε}) :=
    { eventually_nonempty_disjoint :=
        (hASR_hold.1.eventually_nonempty_disjoint.and hev_set).mono fun ε ⟨h, hε⟩ ↦ hε ▸ h
      eventually_bddAbove :=
        (hASR_hold.1.eventually_bddAbove.and hev_set).mono fun ε ⟨h, hε⟩ ↦ hε ▸ h
      tendsto_vanishingModulus := hASR_hold.1.tendsto_vanishingModulus.congr' hev_mod.symm }
  obtain ⟨μ, hμ_nn, hμ_tend, hμ_bd⟩ := hASR_hold.2
  refine ⟨⟨hSR, μ, hμ_nn, hμ_tend,
    (hμ_bd.and hev_set).mono fun ε ⟨h, hε⟩ z hz ↦ h z (by change z ∈ Hreg ε; rwa [hε])⟩, ?_⟩
  exact hBigO_hold.congr' hev_mod.symm EventuallyEq.rfl

/-- Identically zero petal drift defect ($\mu_\varepsilon \equiv 0$) on `{sdpPetalPoint ε}` for all
$\varepsilon > 0$. -/
theorem norm_petalDriftDefect_sdpHolder_eq_zero {ε : ℝ} (hε : 0 < ε)
    {z : Matrix.SymmFrobenius (Fin 2)} (hz : z ∈ ({sdpPetalPoint ε} : Set _)) :
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpHolderPetalParam ε) z -
        forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
          (sdpHolderPetalParam ε)‖ = 0 := by
  rw [Set.mem_singleton_iff.mp hz]
  have hfix : sdpPetalPoint ε ∈
      fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 (sdpHolderPetalParam ε)) := by
    rw [fixedPoints_sdpHolderPetalParam hε]; exact Set.mem_singleton _
  have hres : residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpHolderPetalParam ε)
      (sdpPetalPoint ε) = 0 :=
    (residualMap_eq_zero_iff_mem_fixedPoints _ _ _).mpr hfix
  have hv : forwardDrift (admmMetricOp 1) (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
      (sdpHolderPetalParam ε) = 0 :=
    fst_paramTag_eq_zero_iff.mp (congrArg Prod.fst (paramTag_sdpHolderPetalParam hε.le))
  rw [hres, hv, sub_self, norm_zero]

/-- Exact state-free residual defect
$\delta_{\bar{\theta}}(Z) - \delta_{\theta_\varepsilon^{\mathrm{p}}}(Z) =
-\tfrac{\varepsilon^3}{3} A_1 + \varepsilon^2 E_{11}$. -/
theorem residualMap_sdpHolder_sub (ε : ℝ) (Z : Matrix.SymmFrobenius (Fin 2)) :
    residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpHolderLimitParam Z -
        residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpHolderPetalParam ε) Z =
      -(ε ^ 3 / 3) • sdpA1 + (ε ^ 2) • sdpE11 := by
  rw [residualMap_admmMap_sub_of_isRowCoercive (ProperCone.psdCone (Fin 2)) 1 1
    (θ := sdpHolderLimitParam) (θ' := sdpHolderPetalParam ε) isRowCoercive_sdpHolderOp rfl Z]
  simp only [sdpHolderLimitParam, sdpHolderPetalParam, zero_sub, one_mul, one_smul,
    moorePenrose_sdpHolderOp, kerOpProj_sdpHolderOp]
  have hsub : sdpE22 - (sdpE22 + (ε ^ 2) • sdpE11) = -((ε ^ 2) • sdpE11) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, inner_sdpA1_sdpE11, mul_zero, neg_zero,
    zero_div, zero_smul, sub_zero, neg_div, neg_smul, sub_neg_eq_add]

/-- Squared Frobenius norm of the state-free defect:
$\|-\tfrac{\varepsilon^3}{3} A_1 + \varepsilon^2 E_{11}\|_F^2 = \varepsilon^4(1 + \varepsilon^2 /
3)$. -/
theorem norm_sdpHolderDefect_sq (ε : ℝ) :
    ‖-(ε ^ 3 / 3) • sdpA1 + (ε ^ 2) • sdpE11‖ ^ 2 = ε ^ 4 * (1 + ε ^ 2 / 3) := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_sdpA1_sdpE11,
    norm_smul, norm_smul, mul_pow, mul_pow, norm_sdpA1_sq, norm_sdpE11,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- Exact center residual norm at `sdpPetalPoint ε` for $\varepsilon > 0$:
$\|\delta_{\bar{\theta}}(Z_\varepsilon)\|_F = \varepsilon^2 \sqrt{1 + \varepsilon^2 / 3}$. -/
theorem norm_residualMap_sdpHolderLimitParam_sdpPetalPoint {ε : ℝ} (hε : 0 < ε) :
    ‖residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) sdpHolderLimitParam
        (sdpPetalPoint ε)‖ = ε ^ 2 * √(1 + ε ^ 2 / 3) := by
  have hres0 : residualMap (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (sdpHolderPetalParam ε)
      (sdpPetalPoint ε) = 0 := by
    rw [residualMap_eq_zero_iff_mem_fixedPoints, fixedPoints_sdpHolderPetalParam hε]
    exact Set.mem_singleton _
  have hdef := residualMap_sdpHolder_sub ε (sdpPetalPoint ε)
  rw [hres0, sub_zero] at hdef
  rw [hdef, ← Real.sqrt_sq (norm_nonneg _), norm_sdpHolderDefect_sq,
    show ε ^ 4 = (ε ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg ε)]

/-- Exact closed-form formula for the vanishing modulus of `{sdpPetalPoint ε}` on $\varepsilon > 0$.
-/
theorem vanishingModulus_sdpHolder_eq {ε : ℝ} (hε : 0 < ε) :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (fun _ ↦ sdpHolderLimitParam)
        (fun ε' ↦ {sdpPetalPoint ε'}) ε =
      (ε ^ 2 * √(1 + ε ^ 2 / 3)) / Metric.infDist (sdpPetalPoint ε) sdpCenterRay := by
  rw [vanishingModulus_apply, srRatioSet_def, Set.image_singleton, csSup_singleton,
    norm_residualMap_sdpHolderLimitParam_sdpPetalPoint hε, fixedPoints_sdpHolderLimitParam]

/-- Exact asymptotic slope
$\rho_\varepsilon / \varepsilon \to 1 / \sqrt{3}$ of the SDP square-root Hölder vanishing modulus as
$\varepsilon \downarrow 0$. -/
theorem tendsto_vanishingModulus_sdpHolder_div :
    Tendsto
      (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        (fun _ ↦ sdpHolderLimitParam) (fun ε' ↦ {sdpPetalPoint ε'}) ε / ε)
      (𝓝[>] 0) (𝓝 (1 / √3)) := by
  have heq : (fun ε : ℝ ↦ vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1)
        (fun _ ↦ sdpHolderLimitParam) (fun ε' ↦ {sdpPetalPoint ε'}) ε / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ √(1 + ε ^ 2 / 3) /
        (Metric.infDist (sdpPetalPoint ε)
          (fixedPoints (admmMap (ProperCone.psdCone (Fin 2)) 1 1 sdpHolderLimitParam)) / ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [vanishingModulus_sdpHolder_eq hε, fixedPoints_sdpHolderLimitParam]
    field_simp [hε.ne']
  have hnum_cont : Continuous fun ε : ℝ ↦ √(1 + ε ^ 2 / 3) :=
    Real.continuous_sqrt.comp (continuous_const.add ((continuous_pow 2).div_const 3))
  have hnum : Tendsto (fun ε : ℝ ↦ √(1 + ε ^ 2 / 3)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : √(1 + (0 : ℝ) ^ 2 / 3) = 1 := by simp
    simpa only [h1] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hnum_cont.tendsto 0)
  have hdiv := hnum.div tendsto_infDist_sdpPetalPoint_div (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact hdiv.congr' heq.symm

/-- Exact $\Theta(\varepsilon)$ scaling of the vanishing modulus $\rho_\varepsilon$ for the SDP
square-root Hölder slow region family. -/
theorem isTheta_vanishingModulus_sdpHolder :
    vanishingModulus (admmMap (ProperCone.psdCone (Fin 2)) 1 1) (fun _ ↦ sdpHolderLimitParam)
      (fun ε ↦ {sdpPetalPoint ε}) =Θ[𝓝[>] 0] id :=
  sdpIsTheta_of_tendsto_div (one_div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hε ↦ ne_of_gt hε)
    tendsto_vanishingModulus_sdpHolder_div

end DislocationAndModulus

end Papers.arxiv_2609_09449
