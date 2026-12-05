module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Subspace Leakage Gap and Cayley Cubic Character Variety

This module formalizes Section 6 of Michel Planat's paper *Symmetry-Fixed Holonomies and Spectral
Isolation in Two-Cycle Photonic Geometries: A Square Parent Manifold for a Qubit and a Hexagonal
Qutrit Manifold* (`arXiv:2608.16501v1`).

## Main declarations

- **Subspace leakage gap (, Section 6.2)**:
  - `Papers.arxiv_2608_16501.IsOrthProjector`,
    `Papers.arxiv_2608_16501.rayleighQuotient`,
    `Papers.arxiv_2608_16501.sqNormVec`,
    `Papers.arxiv_2608_16501.offDiag_coupling_eq`,
    `Papers.arxiv_2608_16501.leakageGap_perturbation_bound`,
    `Papers.arxiv_2608_16501.leakageGap_pos_of_small_selector`: orthogonal projector decomposition
    $Q = I - P$ and Rayleigh-quotient spectral gap persistence under a selector perturbation $V$.
- **Cayley cubic character variety**:
  - `Papers.arxiv_2608_16501.cayleyTraces`,
    `Papers.arxiv_2608_16501.cayleyCubicPoly`,
    `Papers.arxiv_2608_16501.cayleyCubicPoly_cayleyTraces`,
    `Papers.arxiv_2608_16501.cayleyTraces_mem_box`,
    `Papers.arxiv_2608_16501.cayleyTraces_half_half`,
    `Papers.arxiv_2608_16501.cayleyCubicPoly_sheet_identity`: $\mathrm{SU}(2)$ trace coordinates
    $x^2 + y^2 + z^2 - xyz - 4 = 0$, compactness $[-2, 2]^3$, and node $(-2, -2, 2)$ at
    $(1/2, 1/2)$.

## Formalization Notes

None.
-/

public section

open Matrix Complex Real

namespace Papers.arxiv_2608_16501

/-! ### Section 6: Subspace Leakage Gap -/

section SubspaceLeakage

variable {n : Type*} [Fintype n]

/-- An orthogonal projector on $\mathbb{C}^n$ satisfies $P^2 = P$ and $P^\dagger = P$. -/
def IsOrthProjector (P : Matrix n n ℂ) : Prop :=
  P * P = P ∧ P.IsHermitian

/-- Real Rayleigh quadratic form $\mathrm{Re}\langle x, H x\rangle$ on $\mathbb{C}^n$. -/
noncomputable def rayleighQuotient (H : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ (H *ᵥ x)).re

/-- Squared Euclidean norm $\mathrm{Re}\langle x, x\rangle$ of a vector in $\mathbb{C}^n$. -/
noncomputable def sqNormVec (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ x).re

lemma isOrthProjector_one_sub [DecidableEq n] {P : Matrix n n ℂ} (hP : IsOrthProjector P) :
    IsOrthProjector (1 - P) := by
  refine ⟨?_, IsHermitian.sub isHermitian_one hP.2⟩
  calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P := by rw [hP.1]; abel

lemma isOrthProjector_mul_compl [DecidableEq n] {P : Matrix n n ℂ} (hP : IsOrthProjector P) :
    P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.1, sub_self]

lemma compl_mul_isOrthProjector [DecidableEq n] {P : Matrix n n ℂ} (hP : IsOrthProjector P) :
    (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.1, sub_self]

lemma isHermitian_proj_mul_proj {H P : Matrix n n ℂ}
    (hH : H.IsHermitian) (hP : IsOrthProjector P) :
    (P * H * P).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hP.2.eq, hH.eq, Matrix.mul_assoc]

/-- If $H_0$ preserves the $P$-subspace ($H_0 P = P H_0$), the off-diagonal leakage block of
$H_0 + V$ between $\mathrm{ran} P$ and $\mathrm{ran}(1 - P)$ is $(1 - P) V P$. -/
theorem offDiag_coupling_eq [DecidableEq n] {H₀ V P : Matrix n n ℂ}
    (hP : IsOrthProjector P) (hcomm : H₀ * P = P * H₀) :
    (1 - P) * (H₀ + V) * P = (1 - P) * V * P := by
  have hzero : (1 - P) * H₀ * P = 0 := by
    calc (1 - P) * H₀ * P = (1 - P) * (H₀ * P) := by rw [Matrix.mul_assoc]
      _ = (1 - P) * (P * H₀) := by rw [hcomm]
      _ = ((1 - P) * P) * H₀ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [compl_mul_isOrthProjector hP, Matrix.zero_mul]
  calc (1 - P) * (H₀ + V) * P = (1 - P) * H₀ * P + (1 - P) * V * P := by noncomm_ring
    _ = (1 - P) * V * P := by rw [hzero, zero_add]

lemma rayleighQuotient_proj_of_mem {H P : Matrix n n ℂ} (hP : IsOrthProjector P)
    {x : n → ℂ} (hx : P *ᵥ x = x) :
    rayleighQuotient (P * H * P) x = rayleighQuotient H x := by
  unfold rayleighQuotient
  have hstar : star x ᵥ* P = star x := by
    calc star x ᵥ* P = star (P *ᵥ x) ᵥ* P := by rw [hx]
      _ = (star x ᵥ* Pᴴ) ᵥ* P := by rw [star_mulVec]
      _ = star x ᵥ* (P * P) := by rw [hP.2.eq, vecMul_vecMul]
      _ = star x ᵥ* P := by rw [hP.1]
      _ = star (P *ᵥ x) := by rw [star_mulVec, hP.2.eq]
      _ = star x := by rw [hx]
  have hmul : (P * H * P) *ᵥ x = P *ᵥ (H *ᵥ x) := by
    calc (P * H * P) *ᵥ x = (P * H) *ᵥ (P *ᵥ x) := (mulVec_mulVec x (P * H) P).symm
      _ = (P * H) *ᵥ x := by rw [hx]
      _ = P *ᵥ (H *ᵥ x) := (mulVec_mulVec x P H).symm
  calc (star x ⬝ᵥ ((P * H * P) *ᵥ x)).re
      = (star x ⬝ᵥ (P *ᵥ (H *ᵥ x))).re := by rw [hmul]
    _ = ((star x ᵥ* P) ⬝ᵥ (H *ᵥ x)).re := by rw [dotProduct_mulVec]
    _ = (star x ⬝ᵥ (H *ᵥ x)).re := by rw [hstar]

lemma rayleighQuotient_add (H₀ V : Matrix n n ℂ) (x : n → ℂ) :
    rayleighQuotient (H₀ + V) x = rayleighQuotient H₀ x + rayleighQuotient V x := by
  unfold rayleighQuotient
  rw [add_mulVec, dotProduct_add, add_re]

lemma abs_rayleighQuotient_le_opNorm [DecidableEq n] (V : Matrix n n ℂ) (x : n → ℂ) :
    |rayleighQuotient V x| ≤
      ‖(Matrix.toEuclideanLin V).toContinuousLinearMap‖ * sqNormVec x := by
  let u : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hinner :
      (inner ℂ u ((Matrix.toEuclideanLin V).toContinuousLinearMap u)).re =
        rayleighQuotient V x := by
    simp only [u, Matrix.toEuclideanLin, PiLp.inner_apply, RCLike.inner_apply,
      rayleighQuotient, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hnorm : ‖u‖ ^ 2 = sqNormVec x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [u, sqNormVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [← hinner, ← hnorm]
  calc |(inner ℂ u ((Matrix.toEuclideanLin V).toContinuousLinearMap u)).re|
      ≤ ‖inner ℂ u ((Matrix.toEuclideanLin V).toContinuousLinearMap u)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖(Matrix.toEuclideanLin V).toContinuousLinearMap u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖(Matrix.toEuclideanLin V).toContinuousLinearMap‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖(Matrix.toEuclideanLin V).toContinuousLinearMap‖ * ‖u‖ ^ 2 := by ring

/-- **Subspace leakage gap bound (, Section 6.2)**: if $H_0$ separates the
$P$-subspace from $Q = 1 - P$ by a parent shell gap $\Delta_{\mathrm{parent}}$ and a selector
perturbation $V$ satisfies $\|V\| \le \eta$, then the Rayleigh-quotient gap between $Q(H_0 + V)Q$
and $P(H_0 + V)P$ is at least $\Delta_{\mathrm{parent}} - 2\eta$. -/
theorem leakageGap_perturbation_bound [DecidableEq n]
    {H₀ V P : Matrix n n ℂ} {Δ_parent η : ℝ}
    (hP : IsOrthProjector P)
    (hV : ‖(Matrix.toEuclideanLin V).toContinuousLinearMap‖ ≤ η)
    {y z : n → ℂ} (hyP : P *ᵥ y = y) (hzQ : (1 - P) *ᵥ z = z)
    (hy1 : sqNormVec y = 1) (hz1 : sqNormVec z = 1)
    (hgap : Δ_parent ≤ rayleighQuotient H₀ z - rayleighQuotient H₀ y) :
    Δ_parent - 2 * η ≤
      rayleighQuotient ((1 - P) * (H₀ + V) * (1 - P)) z -
        rayleighQuotient (P * (H₀ + V) * P) y := by
  have hQ : IsOrthProjector (1 - P) := isOrthProjector_one_sub hP
  rw [rayleighQuotient_proj_of_mem hQ hzQ, rayleighQuotient_proj_of_mem hP hyP,
    rayleighQuotient_add, rayleighQuotient_add]
  have hVy : |rayleighQuotient V y| ≤ η := by
    have := abs_rayleighQuotient_le_opNorm V y
    rw [hy1, mul_one] at this
    exact this.trans hV
  have hVz : |rayleighQuotient V z| ≤ η := by
    have := abs_rayleighQuotient_le_opNorm V z
    rw [hz1, mul_one] at this
    exact this.trans hV
  have hVy_ub : rayleighQuotient V y ≤ η := (abs_le.mp hVy).2
  have hVz_lb : -η ≤ rayleighQuotient V z := (abs_le.mp hVz).1
  linarith

/-- Whenever $2\eta < \Delta_{\mathrm{parent}}$, the perturbed leakage gap between $Q(H_0+V)Q$ and
$P(H_0+V)P$ remains strictly positive. -/
theorem leakageGap_pos_of_small_selector [DecidableEq n]
    {H₀ V P : Matrix n n ℂ} {Δ_parent η : ℝ}
    (hP : IsOrthProjector P)
    (hV : ‖(Matrix.toEuclideanLin V).toContinuousLinearMap‖ ≤ η)
    (hsmall : 2 * η < Δ_parent)
    {y z : n → ℂ} (hyP : P *ᵥ y = y) (hzQ : (1 - P) *ᵥ z = z)
    (hy1 : sqNormVec y = 1) (hz1 : sqNormVec z = 1)
    (hgap : Δ_parent ≤ rayleighQuotient H₀ z - rayleighQuotient H₀ y) :
    0 < rayleighQuotient ((1 - P) * (H₀ + V) * (1 - P)) z -
      rayleighQuotient (P * (H₀ + V) * P) y := by
  have h := leakageGap_perturbation_bound hP hV hyP hzQ hy1 hz1 hgap
  linarith

end SubspaceLeakage

/-! ### Section 6: Cayley Cubic Character Variety -/

/-- The $\mathrm{SU}(2)$ character trace map $(u, v) \mapsto (2\cos 2\pi u, 2\cos 2\pi v,
2\cos 2\pi(u + v))$. -/
noncomputable def cayleyTraces (u v : ℝ) : ℝ × ℝ × ℝ :=
  (2 * Real.cos (2 * Real.pi * u), 2 * Real.cos (2 * Real.pi * v),
    2 * Real.cos (2 * Real.pi * (u + v)))

/-- The Cayley cubic character polynomial $x^2 + y^2 + z^2 - xyz - 4$. -/
def cayleyCubicPoly (x y z : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 4

/-- **Remark**: the trace coordinates $(x, y, z) =
$\mathrm{cayleyTraces}(u, v)$ lie identically on the Cayley cubic
$x^2 + y^2 + z^2 - xyz - 4 = 0$. -/
theorem cayleyCubicPoly_cayleyTraces (u v : ℝ) :
    let (x, y, z) := cayleyTraces u v
    cayleyCubicPoly x y z = 0 := by
  dsimp only [cayleyTraces, cayleyCubicPoly]
  have hadd : 2 * Real.pi * (u + v) = 2 * Real.pi * u + 2 * Real.pi * v := by ring
  rw [hadd, Real.cos_add]
  have hs1 := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have hs2 := Real.sin_sq_add_cos_sq (2 * Real.pi * v)
  linear_combination
    (4 * Real.sin (2 * Real.pi * v) ^ 2 * hs1 +
      (4 - 4 * Real.cos (2 * Real.pi * u) ^ 2) * hs2)

/-- Compactness of the $\mathrm{SU}(2)$ locus: $(x, y, z) \in [-2, 2]^3$. -/
theorem cayleyTraces_mem_box (u v : ℝ) :
    let (x, y, z) := cayleyTraces u v;
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 ∧ -2 ≤ z ∧ z ≤ 2 := by
  dsimp only [cayleyTraces]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [Real.neg_one_le_cos (2 * Real.pi * u), Real.cos_le_one (2 * Real.pi * u),
      Real.neg_one_le_cos (2 * Real.pi * v), Real.cos_le_one (2 * Real.pi * v),
      Real.neg_one_le_cos (2 * Real.pi * (u + v)), Real.cos_le_one (2 * Real.pi * (u + v))]

/-- At the antiperiodic square point $(u, v) = (1/2, 1/2)$, the character traces hit the Cayley
cubic node $(-2, -2, 2)$. -/
theorem cayleyTraces_half_half :
    cayleyTraces (1 / 2) (1 / 2) = (-2, -2, 2) := by
  unfold cayleyTraces
  have h1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have h2 : 2 * Real.pi * ((1 / 2 : ℝ) + 1 / 2) = 2 * Real.pi := by ring
  rw [h1, h2, Real.cos_pi, Real.cos_two_pi]
  norm_num

/-- Sheet factorization $4(x^2 + y^2 + z^2 - xyz - 4) = (2z - xy)^2 - (x^2 - 4)(y^2 - 4)$. -/
theorem cayleyCubicPoly_sheet_identity (x y z : ℝ) :
    4 * cayleyCubicPoly x y z = (2 * z - x * y) ^ 2 - (x ^ 2 - 4) * (y ^ 2 - 4) := by
  unfold cayleyCubicPoly
  ring

end Papers.arxiv_2608_16501
