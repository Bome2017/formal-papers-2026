module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2608_21238.Lattice
public import Papers.arxiv_2608_21238.Automorphisms

/-!
# $\mathrm{dP}_9$ Surfaces $S_0, S$, Threefolds $X_S, \tilde{X}_S, X_S^f$, and Mordell–Weil Groups

Formalizes Sections 3.1, 4.1–4.3, and Appendix B of Braun, Lewis, Sacchi, and Schäfer-Nameki,
*$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`) under standard Lean
axioms:
- Tate model `estringTateCurve`, $II^*$ divisibilities at $u = 0$, non-minimal $(4, 6, 12)$
  vanishing at $u = v = 0$, residual $2 I_1$ scaling, and $I_1$ vanishing at $v = 0$.
- Bihomogeneous $(2, 2)$ polynomials `polyP`, `polyQ`, loci $S_0, S, X_{S_0}, X_S, \tilde{X}_S,
  X_S^f$, projections to $\tilde{X}_S$, non-flat fibers at $u = v = 0$, singularity of $S$, Bezout
  base-locus collapse, Jacobian `surfaceSWeierstrass` ($I_8 + 4 I_1$), 2-torsion cubic
  factorization, affine $\widehat{A}_7$ components `i8FiberComponent`, and non-primitivity of $U$.
- Mordell–Weil sections `mwSectionS0`, `shiodaS0` bijection, translations `mwTranslation` and
  `mwTranslationS`, lattices `trivialSubmoduleS` ($I_{1,9}/T \simeq \mathbb{Z} \times
  \mathbb{Z}_2$) and `essentialSubmoduleS`, and Shioda projection `shiodaMapS` on $\sigma_\pm,
  \sigma_\pm^{-1}, \sigma_{\mathrm{tor}}, \sigma_{\alpha_1}$.

## Main declarations

- `Papers.arxiv_2608_21238.estringTateCurve`, `estringTateCurve_iiStar_dvd`
- `Papers.arxiv_2608_21238.InSurfaceS0`, `InSurfaceS`, `InThreefoldXS`, `InFloppedXS`
- `Papers.arxiv_2608_21238.surfaceSWeierstrass`, `surfaceSWeierstrass_cubic_factorization`,
  `i8NonIdSubmodule_not_primitive`
- `Papers.arxiv_2608_21238.mwSectionS0`, `shiodaS0_bijection`, `mwTranslationS`,
  `shiodaMapS`, `quotientTrivialSubmoduleSEquiv`, `mordellWeil_relations_mod_trivialS`

## Source correspondence

- `G2-SCFT.tex` `\label{eq: II* fiber}` (Section 3.1)
- `G2-SCFT.tex` `\label{eq:dp9_p1cubed}`, `\label{eq: def of XS}`
  (Sections 4.1–4.3)
- `G2-SCFT.tex` `\label{app:sections}`,
  `\label{eq: section intersection conditions}` (Appendix B)

## Formalization notes

- Section 4.1 Eq. (4.7) evaluates to $-E \notin \Lambda_{E_8}$ at $i = 1$
  (`mwSectionS0_zero_counterexample`; repaired for $i \ge 2$ in
  `mwSectionS0_matterCurve_recovery`).
- Section 4.2 Eq. (4.19) has $12 X x_1^4$ instead of $12 X x_1^2$
  (`surfaceSWeierstrass_cubic_counterexample`), and Footnote 6 Eq. (4.20) writes
  $2F + 2\Sigma + 2M_3 + 2M_5 + 2M_6$ instead of $2(F + \Sigma - M_2 - M_4 - M_6 - M_8)$
  (`i8HalfSumVector_counterexample`).
- Appendix B Eq. (B.10) omits $-\sigma_0 = -M_1$
  (`shiodaSectionS_formulas_and_counterexample`), and Eq. (B.14) reverses the sign of
  $\sigma_- \boxminus \sigma_+$ (`mordellWeil_relations_mod_trivialS`).
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti

/-! ### 1. Tate Model of the Rank-1 E-String Threefold -/

/-- Tate model $y^2 + b_1 u x y + b_3 u^3 y = x^3 + b_2 u^2 x^2 + b_4 u^4 x + b_6 u^5 v$
of the rank-1 E-string threefold. -/
def estringTateCurve (R : Type*) [CommRing R] (b1 b2 b3 b4 b6 u v : R) : WeierstrassCurve R :=
  ⟨b1 * u, b2 * u ^ 2, b3 * u ^ 3, b4 * u ^ 4, b6 * u ^ 5 * v⟩

@[simp] theorem estringTateCurve_a₁ {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) :
    (estringTateCurve R b1 b2 b3 b4 b6 u v).a₁ = b1 * u := by rfl
@[simp] theorem estringTateCurve_a₂ {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) :
    (estringTateCurve R b1 b2 b3 b4 b6 u v).a₂ = b2 * u ^ 2 := by rfl
@[simp] theorem estringTateCurve_a₃ {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) :
    (estringTateCurve R b1 b2 b3 b4 b6 u v).a₃ = b3 * u ^ 3 := by rfl
@[simp] theorem estringTateCurve_a₄ {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) :
    (estringTateCurve R b1 b2 b3 b4 b6 u v).a₄ = b4 * u ^ 4 := by rfl
@[simp] theorem estringTateCurve_a₆ {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) :
    (estringTateCurve R b1 b2 b3 b4 b6 u v).a₆ = b6 * u ^ 5 * v := by rfl

/-- Homogeneous degree-2 residual discriminant $\Delta / u^{10}$ for the two $I_1$ loci. -/
def estringResidualDiscr {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) : R :=
  -432 * b6 ^ 2 * v ^ 2 + b6 * (-(b1 ^ 2 + 4 * b2) ^ 3 + 36 * (b1 ^ 2 + 4 * b2) *
    (2 * b4 + b1 * b3) - 216 * b3 ^ 2) * u * v + (-(b1 ^ 2 + 4 * b2) ^ 2 *
      (b2 * b3 ^ 2 - b1 * b3 * b4 - b4 ^ 2) - 8 * (2 * b4 + b1 * b3) ^ 3 - 27 * b3 ^ 4 +
      9 * (b1 ^ 2 + 4 * b2) * (2 * b4 + b1 * b3) * b3 ^ 2) * u ^ 2

theorem estringResidualDiscr_def {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) :
    estringResidualDiscr b1 b2 b3 b4 b6 u v = -432 * b6 ^ 2 * v ^ 2 + b6 *
      (-(b1 ^ 2 + 4 * b2) ^ 3 + 36 * (b1 ^ 2 + 4 * b2) * (2 * b4 + b1 * b3) - 216 * b3 ^ 2) *
        u * v + (-(b1 ^ 2 + 4 * b2) ^ 2 * (b2 * b3 ^ 2 - b1 * b3 * b4 - b4 ^ 2) -
        8 * (2 * b4 + b1 * b3) ^ 3 - 27 * b3 ^ 4 +
        9 * (b1 ^ 2 + 4 * b2) * (2 * b4 + b1 * b3) * b3 ^ 2) * u ^ 2 := by rfl

/-- Exact formulas for $c_4, c_6, \Delta$ of `estringTateCurve` over any commutative ring. -/
theorem estringTateCurve_invariants {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) :
    (estringTateCurve R b1 b2 b3 b4 b6 u v).c₄ =
        ((b1 ^ 2 + 4 * b2) ^ 2 - 24 * (2 * b4 + b1 * b3)) * u ^ 4 ∧
      (estringTateCurve R b1 b2 b3 b4 b6 u v).c₆ =
        u ^ 5 * (((-(b1 ^ 2 + 4 * b2) ^ 3 + 36 * (b1 ^ 2 + 4 * b2) * (2 * b4 + b1 * b3) -
          216 * b3 ^ 2) * u) - 864 * b6 * v) ∧
      (estringTateCurve R b1 b2 b3 b4 b6 u v).Δ =
        u ^ 10 * estringResidualDiscr b1 b2 b3 b4 b6 u v := by
  let W := estringTateCurve R b1 b2 b3 b4 b6 u v
  refine ⟨?_, ?_, ?_⟩
  · change (W.a₁ ^ 2 + 4 * W.a₂) ^ 2 - 24 * (2 * W.a₄ + W.a₁ * W.a₃) = _
    simp only [W, estringTateCurve_a₁, estringTateCurve_a₂, estringTateCurve_a₃,
      estringTateCurve_a₄]; ring
  · change -(W.a₁ ^ 2 + 4 * W.a₂) ^ 3 + 36 * (W.a₁ ^ 2 + 4 * W.a₂) * (2 * W.a₄ + W.a₁ * W.a₃) -
        216 * (W.a₃ ^ 2 + 4 * W.a₆) = _
    simp only [W, estringTateCurve_a₁, estringTateCurve_a₂, estringTateCurve_a₃,
      estringTateCurve_a₄, estringTateCurve_a₆]; ring
  · change -(W.a₁ ^ 2 + 4 * W.a₂) ^ 2 *
          (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2) -
        8 * (2 * W.a₄ + W.a₁ * W.a₃) ^ 3 - 27 * (W.a₃ ^ 2 + 4 * W.a₆) ^ 2 +
        9 * (W.a₁ ^ 2 + 4 * W.a₂) * (2 * W.a₄ + W.a₁ * W.a₃) * (W.a₃ ^ 2 + 4 * W.a₆) = _
    simp only [W, estringTateCurve_a₁, estringTateCurve_a₂, estringTateCurve_a₃,
      estringTateCurve_a₄, estringTateCurve_a₆, estringResidualDiscr_def]; ring

/-- Kodaira $II^*$ divisibilities at $u = 0$: $u^4 \mid c_4, u^5 \mid c_6, u^{10} \mid \Delta$. -/
theorem estringTateCurve_iiStar_dvd {R : Type*} [CommRing R] (b1 b2 b3 b4 b6 u v : R) :
    u ^ 4 ∣ (estringTateCurve R b1 b2 b3 b4 b6 u v).c₄ ∧
      u ^ 5 ∣ (estringTateCurve R b1 b2 b3 b4 b6 u v).c₆ ∧
      u ^ 10 ∣ (estringTateCurve R b1 b2 b3 b4 b6 u v).Δ := by
  obtain ⟨hc4, hc6, hD⟩ := estringTateCurve_invariants b1 b2 b3 b4 b6 u v
  exact ⟨⟨_, hc4.trans (mul_comm _ _)⟩, ⟨_, hc6⟩, ⟨_, hD⟩⟩

/-- Non-minimal $(4, 6, 12)$ vanishing at $u = v = 0$ and degree-2 residual scaling. -/
theorem estringTateCurve_origin_nonminimal_dvd {R : Type*} [CommRing R]
    (b1 b2 b3 b4 b6 t u0 v0 : R) :
    t ^ 4 ∣ (estringTateCurve R b1 b2 b3 b4 b6 (t * u0) (t * v0)).c₄ ∧
      t ^ 6 ∣ (estringTateCurve R b1 b2 b3 b4 b6 (t * u0) (t * v0)).c₆ ∧
      t ^ 12 ∣ (estringTateCurve R b1 b2 b3 b4 b6 (t * u0) (t * v0)).Δ ∧
      estringResidualDiscr b1 b2 b3 b4 b6 (t * u0) (t * v0) =
        t ^ 2 * estringResidualDiscr b1 b2 b3 b4 b6 u0 v0 := by
  obtain ⟨hc4, hc6, hD⟩ := estringTateCurve_invariants b1 b2 b3 b4 b6 (t * u0) (t * v0)
  have hres : estringResidualDiscr b1 b2 b3 b4 b6 (t * u0) (t * v0) =
      t ^ 2 * estringResidualDiscr b1 b2 b3 b4 b6 u0 v0 := by
    rw [estringResidualDiscr_def, estringResidualDiscr_def]; ring
  exact ⟨⟨((b1 ^ 2 + 4 * b2) ^ 2 - 24 * (2 * b4 + b1 * b3)) * u0 ^ 4, by rw [hc4]; ring⟩,
    ⟨u0 ^ 5 * (((-(b1 ^ 2 + 4 * b2) ^ 3 + 36 * (b1 ^ 2 + 4 * b2) * (2 * b4 + b1 * b3) -
      216 * b3 ^ 2) * u0) - 864 * b6 * v0), by rw [hc6]; ring⟩,
    ⟨u0 ^ 10 * estringResidualDiscr b1 b2 b3 b4 b6 u0 v0, by rw [hD, hres]; ring⟩, hres⟩

/-- At $v = 0$ ($b_2 = b_3 = b_4 = 0$), $\Delta$ vanishes to order $1$ while $c_4, c_6 \neq 0$. -/
theorem estringTateCurve_i1_locus {R : Type*} [CommRing R] (b1 b6 u v : R) :
    (estringTateCurve R b1 0 0 0 b6 u v).Δ = -b6 * u ^ 10 * v * (b1 ^ 6 * u + 432 * b6 * v) ∧
      (estringTateCurve R b1 0 0 0 b6 u 0).c₄ = b1 ^ 4 * u ^ 4 ∧
      (estringTateCurve R b1 0 0 0 b6 u 0).c₆ = -b1 ^ 6 * u ^ 6 := by
  obtain ⟨_, _, hD⟩ := estringTateCurve_invariants b1 0 0 0 b6 u v
  obtain ⟨hc4, hc6, _⟩ := estringTateCurve_invariants b1 0 0 0 b6 u 0
  exact ⟨by rw [hD, estringResidualDiscr_def]; ring, by rw [hc4]; ring, by rw [hc6]; ring⟩

/-! ### 2. Hypersurfaces $S_0, S$ and Threefolds $X_S, \tilde{X}_S, X_S^f$ -/

/-- Bihomogeneity of bidegree $(d_y, d_z)$ in $(y_1, y_2)$ and $(z_1, z_2)$ (`Fin 4`). -/
def IsBihomogeneous {R : Type*} [CommRing R] (F : MvPolynomial (Fin 4) R) (dy dz : ℕ) : Prop :=
  ∀ d, F.coeff d ≠ 0 → d 0 + d 1 = dy ∧ d 2 + d 3 = dz

/-- Every bihomogeneous polynomial of bidegree $(d_y, d_z)$ has total homogeneous degree
$d_y + d_z$. -/
theorem IsBihomogeneous.isHomogeneous {R : Type*} [CommRing R] {F : MvPolynomial (Fin 4) R}
    {dy dz : ℕ} (hF : IsBihomogeneous F dy dz) : F.IsHomogeneous (dy + dz) := by
  intro d hd; obtain ⟨hy, hz⟩ := hF d hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Fin.sum_univ_four]; omega

/-- Independent projective rescaling of $(y_1, y_2)$ and $(z_1, z_2)$ on bihomogeneous forms. -/
theorem IsBihomogeneous.eval_scale {R : Type*} [CommRing R] {F : MvPolynomial (Fin 4) R}
    {dy dz : ℕ} (hF : IsBihomogeneous F dy dz) (s t y1 y2 z1 z2 : R) :
    MvPolynomial.eval ![s * y1, s * y2, t * z1, t * z2] F =
      s ^ dy * t ^ dz * MvPolynomial.eval ![y1, y2, z1, z2] F := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hy, hz⟩ := hF d (MvPolynomial.mem_support_iff.mp hd)
  simp [Fin.prod_univ_four, mul_pow, ← hy, ← hz, pow_add]; ring

private theorem isBihomogeneous_monomial_22 {R : Type*} [CommRing R] (a b c e : ℕ)
    (hy : a + b = 2) (hz : c + e = 2) :
    IsBihomogeneous (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
      MvPolynomial.X 3 ^ e : MvPolynomial (Fin 4) R) 2 2 := fun d hd ↦ by
  have hmon : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
      MvPolynomial.X 3 ^ e : MvPolynomial (Fin 4) R) = MvPolynomial.monomial
        (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c +
          Finsupp.single 3 e) 1 := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmon, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with hdeq
  · subst hdeq; simp [hy, hz]
  · exact absurd rfl hd

private theorem IsBihomogeneous.add {R : Type*} [CommRing R] {F G : MvPolynomial (Fin 4) R}
    {dy dz : ℕ} (hF : IsBihomogeneous F dy dz) (hG : IsBihomogeneous G dy dz) :
    IsBihomogeneous (F + G) dy dz := fun d hd ↦ by
  have hadd : (F + G).coeff d = F.coeff d + G.coeff d := by simp
  rw [hadd] at hd; by_cases h0 : F.coeff d = 0
  · rw [h0, zero_add] at hd; exact hG d hd
  · exact hF d h0

private theorem IsBihomogeneous.sub {R : Type*} [CommRing R] {F G : MvPolynomial (Fin 4) R}
    {dy dz : ℕ} (hF : IsBihomogeneous F dy dz) (hG : IsBihomogeneous G dy dz) :
    IsBihomogeneous (F - G) dy dz := fun d hd ↦ by
  have hsub : (F - G).coeff d = F.coeff d - G.coeff d := by simp
  rw [hsub] at hd; by_cases h0 : F.coeff d = 0
  · rw [h0, zero_sub] at hd; exact hG d (neg_ne_zero.mp hd)
  · exact hF d h0

private theorem IsBihomogeneous.C_mul {R : Type*} [CommRing R] {F : MvPolynomial (Fin 4) R}
    {dy dz : ℕ} (c : R) (hF : IsBihomogeneous F dy dz) :
    IsBihomogeneous (MvPolynomial.C c * F) dy dz :=
  fun d hd ↦ hF d (right_ne_zero_of_mul (by rwa [MvPolynomial.coeff_C_mul] at hd))

/-- Tuned bihomogeneous degree-$(2, 2)$ polynomial $P(y, z)$. -/
noncomputable def polyP (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 ^ 2 - MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C 4 * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 ^ 2)
/-- Tuned bihomogeneous degree-$(2, 2)$ polynomial $Q(y, z)$. -/
noncomputable def polyQ (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2) +
    MvPolynomial.X 2 * MvPolynomial.X 3 * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2)

theorem eval_polyP {R : Type*} [CommRing R] (y1 y2 z1 z2 : R) :
    MvPolynomial.eval ![y1, y2, z1, z2] (polyP R) =
      y1 ^ 2 * z2 ^ 2 - z1 ^ 2 * y2 ^ 2 - 4 * (y2 ^ 2 * z2 ^ 2) := by simp [polyP]
theorem eval_polyQ {R : Type*} [CommRing R] (y1 y2 z1 z2 : R) :
    MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R) =
      y1 * y2 * (z1 ^ 2 + z2 ^ 2) + z1 * z2 * (y1 ^ 2 - y2 ^ 2) := by simp [polyQ]

/-- Both `polyP` and `polyQ` are bihomogeneous of bidegree $(2, 2)$ in $(y, z)$. -/
theorem polyP_and_polyQ_isBihomogeneous (R : Type*) [CommRing R] :
    IsBihomogeneous (polyP R) 2 2 ∧ IsBihomogeneous (polyQ R) 2 2 := by
  let m := fun a b c e ↦ (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
    MvPolynomial.X 3 ^ e : MvPolynomial (Fin 4) R)
  have hP : polyP R = m 2 0 0 2 - m 0 2 2 0 - MvPolynomial.C 4 * m 0 2 0 2 := by
    simp [polyP, m]; ring
  have hQ : polyQ R = m 1 1 2 0 + m 1 1 0 2 + m 2 0 1 1 - m 0 2 1 1 := by simp [polyQ, m]; ring
  exact ⟨hP ▸ ((isBihomogeneous_monomial_22 2 0 0 2 rfl rfl).sub
      (isBihomogeneous_monomial_22 0 2 2 0 rfl rfl)).sub
      ((isBihomogeneous_monomial_22 0 2 0 2 rfl rfl).C_mul 4),
    hQ ▸ (((isBihomogeneous_monomial_22 1 1 2 0 rfl rfl).add
      (isBihomogeneous_monomial_22 1 1 0 2 rfl rfl)).add
      (isBihomogeneous_monomial_22 2 0 1 1 rfl rfl)).sub
      (isBihomogeneous_monomial_22 0 2 1 1 rfl rfl)⟩

/-- Defining polynomial $P_0(y, z) x_1 - Q_0(y, z) x_2$ of $S_0 \subset (\mathbb{P}^1)^3$. -/
noncomputable def surfaceS0Poly {R : Type*} [CommRing R]
    (P0 Q0 : MvPolynomial (Fin 4) R) : MvPolynomial (Fin 6) R :=
  MvPolynomial.rename (Fin.natAdd 2) P0 * MvPolynomial.X 0 -
    MvPolynomial.rename (Fin.natAdd 2) Q0 * MvPolynomial.X 1
/-- Defining polynomial $P(y, z) x_1 - Q(y, z) x_2$ of the tuned surface $S$. -/
noncomputable def surfaceSPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 6) R :=
  surfaceS0Poly (polyP R) (polyQ R)
/-- Locus predicate $P_0(y, z) x_1 - Q_0(y, z) x_2 = 0$ for $S_0 \subset (\mathbb{P}^1)^3$. -/
def InSurfaceS0 {R : Type*} [CommRing R] (P0 Q0 : MvPolynomial (Fin 4) R)
    (x1 x2 y1 y2 z1 z2 : R) : Prop :=
  MvPolynomial.eval ![y1, y2, z1, z2] P0 * x1 - MvPolynomial.eval ![y1, y2, z1, z2] Q0 * x2 = 0
/-- Locus predicate for the local Calabi–Yau threefold $X_{S_0}$. -/
def InThreefoldXS0 {R : Type*} [CommRing R] (P0 Q0 : MvPolynomial (Fin 4) R)
    (x1 x2 y1 y2 z1 z2 u v : R) : Prop :=
  InSurfaceS0 P0 Q0 x1 x2 y1 y2 z1 z2 ∧ u * x1 + v * x2 = 0
/-- Locus predicate $P(y, z) x_1 - Q(y, z) x_2 = 0$ for the tuned surface $S$. -/
def InSurfaceS {R : Type*} [CommRing R] (x1 x2 y1 y2 z1 z2 : R) : Prop :=
  InSurfaceS0 (polyP R) (polyQ R) x1 x2 y1 y2 z1 z2
/-- Locus predicate for the canonical-bundle threefold $X_S$. -/
def InThreefoldXS {R : Type*} [CommRing R] (x1 x2 y1 y2 z1 z2 u v : R) : Prop :=
  InSurfaceS x1 x2 y1 y2 z1 z2 ∧ u * x1 + v * x2 = 0
/-- Locus predicate $P(y, z) v - Q(y, z) u = 0$ for the blown-down threefold $\tilde{X}_S$. -/
def InBlownDownXS {R : Type*} [CommRing R] (y1 y2 z1 z2 u v : R) : Prop :=
  MvPolynomial.eval ![y1, y2, z1, z2] (polyP R) * v -
    MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R) * u = 0
/-- Locus predicate $P x_1 + u x_2 = 0 \land -Q x_1 + v x_2 = 0$ for the flopped $X_S^f$. -/
def InFloppedXS {R : Type*} [CommRing R] (x1 x2 y1 y2 z1 z2 u v : R) : Prop :=
  MvPolynomial.eval ![y1, y2, z1, z2] (polyP R) * x1 + u * x2 = 0 ∧
    -MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R) * x1 + v * x2 = 0
/-- Coefficient matrix defining $X_S$, whose transpose defines $X_S^f$. -/
noncomputable def matrixXS {R : Type*} [CommRing R] (y1 y2 z1 z2 u v : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![MvPolynomial.eval ![y1, y2, z1, z2] (polyP R),
    -MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R)], ![u, v]]

/-- Matrix equations $M x = 0$ for $X_S$ and $M^T x = 0$ for $X_S^f$. -/
theorem matrixXS_mulVec_iff {R : Type*} [CommRing R] (x1 x2 y1 y2 z1 z2 u v : R) :
    ((matrixXS y1 y2 z1 z2 u v).mulVec ![x1, x2] = 0 ↔ InThreefoldXS x1 x2 y1 y2 z1 z2 u v) ∧
      ((matrixXS y1 y2 z1 z2 u v).transpose.mulVec ![x1, x2] = 0 ↔
        InFloppedXS x1 x2 y1 y2 z1 z2 u v) := by
  refine ⟨⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩, ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩⟩
  · have h0 := congrFun h 0
    simp only [matrixXS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0
    change MvPolynomial.eval ![y1, y2, z1, z2] (polyP R) * x1 -
      MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R) * x2 = 0
    linear_combination h0
  · simpa [matrixXS, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  · ext i; fin_cases i
    · change MvPolynomial.eval ![y1, y2, z1, z2] (polyP R) * x1 -
        MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R) * x2 = 0 at h1
      simp only [Fin.zero_eta, matrixXS, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      linear_combination h1
    · simpa [matrixXS, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
  · simpa [matrixXS, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · simpa [matrixXS, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  · ext i; fin_cases i
    · simpa [matrixXS, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    · simpa [matrixXS, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2

/-- Both $X_S$ and $X_S^f$ project to $\tilde{X}_S$ when $(x_1, x_2) \neq (0, 0)$. -/
theorem projections_to_blownDownXS {R : Type*} [CommRing R] [IsDomain R]
    {x1 x2 y1 y2 z1 z2 u v : R} (hx : x1 ≠ 0 ∨ x2 ≠ 0) :
    (InThreefoldXS x1 x2 y1 y2 z1 z2 u v → InBlownDownXS y1 y2 z1 z2 u (-v)) ∧
      (InFloppedXS x1 x2 y1 y2 z1 z2 u v → InBlownDownXS y1 y2 z1 z2 u (-v)) := by
  set P := MvPolynomial.eval ![y1, y2, z1, z2] (polyP R)
  set Q := MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R)
  refine ⟨fun ⟨hS, hB⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · change P * x1 - Q * x2 = 0 at hS; change P * (-v) - Q * u = 0
    rcases hx with hx1 | hx2
    · exact (mul_eq_zero.mp (by linear_combination -v * hS - Q * hB :
        (P * (-v) - Q * u) * x1 = 0)).resolve_right hx1
    · exact (mul_eq_zero.mp (by linear_combination u * hS - P * hB :
        (P * (-v) - Q * u) * x2 = 0)).resolve_right hx2
  · change P * x1 + u * x2 = 0 at h1; change -Q * x1 + v * x2 = 0 at h2
    change P * (-v) - Q * u = 0
    rcases hx with hx1 | hx2
    · exact (mul_eq_zero.mp (by linear_combination -v * h1 + u * h2 :
        (P * (-v) - Q * u) * x1 = 0)).resolve_right hx1
    · exact (mul_eq_zero.mp (by linear_combination -P * h2 - Q * h1 :
        (P * (-v) - Q * u) * x2 = 0)).resolve_right hx2

/-- Non-flat fiber structure at $u = v = 0$ for $X_S, \tilde{X}_S, X_S^f$. -/
theorem nonflat_fiber_over_origin {R : Type*} [CommRing R] (x1 x2 y1 y2 z1 z2 : R) :
    (InThreefoldXS x1 x2 y1 y2 z1 z2 0 0 ↔ InSurfaceS x1 x2 y1 y2 z1 z2) ∧
      InBlownDownXS y1 y2 z1 z2 0 0 ∧ InFloppedXS 0 x2 y1 y2 z1 z2 0 0 :=
  ⟨by simp [InThreefoldXS], by simp [InBlownDownXS], by simp [InFloppedXS]⟩

/-- `surfaceSPoly` and all six partial derivatives vanish at $x_2 = y_2 = z_2 = 0$. -/
theorem surfaceSPoly_singular_at_x2_y2_z2_zero {R : Type*} [CommRing R] (x1 y1 z1 : R) :
    MvPolynomial.eval ![x1, 0, y1, 0, z1, 0] (surfaceSPoly R) = 0 ∧ ∀ k : Fin 6,
      MvPolynomial.eval ![x1, 0, y1, 0, z1, 0] (MvPolynomial.pderiv k (surfaceSPoly R)) = 0 := by
  have hexpr : surfaceSPoly R =
      (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5 ^ 2 - MvPolynomial.X 4 ^ 2 * MvPolynomial.X 3 ^ 2 -
          MvPolynomial.C 4 * (MvPolynomial.X 3 ^ 2 * MvPolynomial.X 5 ^ 2)) * MvPolynomial.X 0 -
      (MvPolynomial.X 2 * MvPolynomial.X 3 * (MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2) +
          MvPolynomial.X 4 * MvPolynomial.X 5 * (MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2)) *
        MvPolynomial.X 1 := by
    simp [surfaceSPoly, surfaceS0Poly, polyP, polyQ, MvPolynomial.rename_X, Fin.natAdd]
  rw [hexpr]; refine ⟨by simp, fun k ↦ ?_⟩; fin_cases k <;> simp

/-- Bezout elimination identities $4 z_1^3 y_2^8, 4 y_1^3 z_2^8 \in (P, Q)$ (multiplicity $8$). -/
theorem polyP_polyQ_bezout_elimination {R : Type*} [CommRing R] (y1 y2 z1 z2 : R) :
    let P := MvPolynomial.eval ![y1, y2, z1, z2] (polyP R)
    let Q := MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R)
    let Lz := -(y1 ^ 2 - 4 * y2 ^ 2) * (y1 ^ 2 - y2 ^ 2) * z2 +
      y1 * y2 * (y1 ^ 2 - 3 * y2 ^ 2) * z1
    let Ly := (z1 ^ 2 + 4 * z2 ^ 2) * (z1 ^ 2 + z2 ^ 2) * y2 -
      z1 * z2 * (z1 ^ 2 + 3 * z2 ^ 2) * y1
    ((y1 ^ 2 - 4 * y2 ^ 2) * (y1 ^ 2 - y2 ^ 2) ^ 2 * z1 - y1 * y2 * Lz) * P +
        (y1 ^ 2 - 4 * y2 ^ 2) * Lz * Q = 4 * z1 ^ 3 * y2 ^ 8 ∧
      ((z1 ^ 2 + 4 * z2 ^ 2) * (z1 ^ 2 + z2 ^ 2) ^ 2 * y1 - z1 * z2 * Ly) * P +
        (z1 ^ 2 + 4 * z2 ^ 2) * Ly * Q = 4 * y1 ^ 3 * z2 ^ 8 := by
  dsimp only; rw [eval_polyP, eval_polyQ]; constructor <;> ring

/-- Over an integral domain of char $\neq 2$, $P = Q = 0$ collapses to $y_2 = z_2 = 0$. -/
theorem polyP_polyQ_common_zero_iff {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    {y1 y2 z1 z2 : R} (hy : y1 ≠ 0 ∨ y2 ≠ 0) (hz : z1 ≠ 0 ∨ z2 ≠ 0) :
    (MvPolynomial.eval ![y1, y2, z1, z2] (polyP R) = 0 ∧
      MvPolynomial.eval ![y1, y2, z1, z2] (polyQ R) = 0) ↔ y2 = 0 ∧ z2 = 0 := by
  refine ⟨fun ⟨hP, hQ⟩ ↦ ?_, fun ⟨hy2, hz2⟩ ↦ by subst hy2 hz2; simp [eval_polyP, eval_polyQ]⟩
  have h4 : (4 : R) ≠ 0 := by rw [show (4 : R) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  obtain ⟨hb1, hb2⟩ := polyP_polyQ_bezout_elimination y1 y2 z1 z2
  rw [hP, hQ, mul_zero, mul_zero, add_zero] at hb1 hb2
  rcases mul_eq_zero.mp hb1.symm with h4z1 | hy2_8
  · have hz1 : z1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h4z1).resolve_left h4)
    have hz2 : z2 ≠ 0 := hz.resolve_left (fun hc ↦ hc hz1)
    have hy1_3 := (mul_eq_zero.mp hb2.symm).resolve_right (pow_ne_zero 8 hz2)
    have hy1 : y1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy1_3).resolve_left h4)
    have hy2 : y2 ≠ 0 := hy.resolve_left (fun hc ↦ hc hy1)
    rw [eval_polyP, hy1, hz1] at hP
    exact absurd (by linear_combination -hP : 4 * (y2 ^ 2 * z2 ^ 2) = 0)
      (mul_ne_zero h4 (mul_ne_zero (pow_ne_zero 2 hy2) (pow_ne_zero 2 hz2)))
  · have hy2 : y2 = 0 := eq_zero_of_pow_eq_zero hy2_8
    have hy1 : y1 ≠ 0 := hy.resolve_right (fun hc ↦ hc hy2)
    rw [eval_polyP, hy2] at hP
    exact ⟨hy2, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp
      (by linear_combination hP : y1 ^ 2 * z2 ^ 2 = 0)).resolve_left (pow_ne_zero 2 hy1))⟩

/-! ### 3. Jacobian Weierstrass Model of $S$ and Non-Primitive $I_8$ Fiber Lattice -/

/-- Jacobian Weierstrass curve of $S$ over $\mathbb{P}^1_{[x_1 : x_2]}$. -/
def surfaceSWeierstrass (R : Type*) [CommRing R] (x1 x2 : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, -432 * (x1 ^ 4 + 3 * x2 ^ 4), 1728 * (2 * x1 ^ 4 + 9 * x2 ^ 4) * x1 ^ 2⟩

@[simp] theorem surfaceSWeierstrass_a₁ {R : Type*} [CommRing R] (x1 x2 : R) :
    (surfaceSWeierstrass R x1 x2).a₁ = 0 := by rfl
@[simp] theorem surfaceSWeierstrass_a₂ {R : Type*} [CommRing R] (x1 x2 : R) :
    (surfaceSWeierstrass R x1 x2).a₂ = 0 := by rfl
@[simp] theorem surfaceSWeierstrass_a₃ {R : Type*} [CommRing R] (x1 x2 : R) :
    (surfaceSWeierstrass R x1 x2).a₃ = 0 := by rfl
@[simp] theorem surfaceSWeierstrass_a₄ {R : Type*} [CommRing R] (x1 x2 : R) :
    (surfaceSWeierstrass R x1 x2).a₄ = -432 * (x1 ^ 4 + 3 * x2 ^ 4) := by rfl
@[simp] theorem surfaceSWeierstrass_a₆ {R : Type*} [CommRing R] (x1 x2 : R) :
    (surfaceSWeierstrass R x1 x2).a₆ = 1728 * (2 * x1 ^ 4 + 9 * x2 ^ 4) * x1 ^ 2 := by rfl

/-- Discriminant factorization of `surfaceSWeierstrass` ($I_8$ at $x_2 = 0$ and four $I_1$s). -/
theorem surfaceSWeierstrass_Δ {R : Type*} [CommRing R] (x1 x2 : R) :
    (surfaceSWeierstrass R x1 x2).Δ = 2 ^ 16 * 3 ^ 12 * x2 ^ 8 *
      (x1 ^ 2 - 2 * x1 * x2 + 2 * x2 ^ 2) * (x1 ^ 2 + 2 * x1 * x2 + 2 * x2 ^ 2) := by
  let W := surfaceSWeierstrass R x1 x2
  change -(W.a₁ ^ 2 + 4 * W.a₂) ^ 2 *
        (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2) -
      8 * (2 * W.a₄ + W.a₁ * W.a₃) ^ 3 - 27 * (W.a₃ ^ 2 + 4 * W.a₆) ^ 2 +
      9 * (W.a₁ ^ 2 + 4 * W.a₂) * (2 * W.a₄ + W.a₁ * W.a₃) * (W.a₃ ^ 2 + 4 * W.a₆) = _
  simp only [W, surfaceSWeierstrass_a₁, surfaceSWeierstrass_a₂, surfaceSWeierstrass_a₃,
    surfaceSWeierstrass_a₄, surfaceSWeierstrass_a₆]; ring

/-- Vanishing locus of $\Delta$ over an integral domain of characteristic $\neq 2, 3$: the $I_8$
locus $x_2 = 0$ and the four $I_1$ fibers $x_1^2 \mp 2 x_1 x_2 + 2 x_2^2 = 0$. -/
theorem surfaceSWeierstrass_Δ_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) (x1 x2 : R) :
    (surfaceSWeierstrass R x1 x2).Δ = 0 ↔
      x2 = 0 ∨ x1 ^ 2 - 2 * x1 * x2 + 2 * x2 ^ 2 = 0 ∨
        x1 ^ 2 + 2 * x1 * x2 + 2 * x2 ^ 2 = 0 := by
  rw [surfaceSWeierstrass_Δ, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  have hc : (2 : R) ^ 16 * 3 ^ 12 ≠ 0 := mul_ne_zero (pow_ne_zero 16 h2) (pow_ne_zero 12 h3)
  simp [hc, or_assoc]

/-- Counterexample to the printed exponent $12 X x_1^4$ in the cubic factorization at
$(1, 2, 0)$. -/
theorem surfaceSWeierstrass_cubic_counterexample :
    let X : ℤ := 1; let x1 : ℤ := 2; let x2 : ℤ := 0
    X ^ 3 + (surfaceSWeierstrass ℤ x1 x2).a₄ * X + (surfaceSWeierstrass ℤ x1 x2).a₆ ≠
      (X - 12 * x1 ^ 2) * (-288 * x1 ^ 4 - 1296 * x2 ^ 4 + 12 * X * x1 ^ 4 + X ^ 2) := by
  intro X x1 x2; simp [X, x1, x2]

/-- Repaired cubic factorization of $X^3 + f X + g$ and 2-torsion vanishing at $X = 12 x_1^2$. -/
theorem surfaceSWeierstrass_cubic_factorization {R : Type*} [CommRing R] (X x1 x2 : R) :
    X ^ 3 + (surfaceSWeierstrass R x1 x2).a₄ * X + (surfaceSWeierstrass R x1 x2).a₆ =
        (X - 12 * x1 ^ 2) * (X ^ 2 + 12 * x1 ^ 2 * X - 288 * x1 ^ 4 - 1296 * x2 ^ 4) ∧
      (surfaceSWeierstrass R x1 x2).twoTorsionPolynomial.toPoly.eval (12 * x1 ^ 2) = 0 := by
  refine ⟨by simp; ring, ?_⟩
  rw [WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
  let W := surfaceSWeierstrass R x1 x2
  change 4 * (12 * x1 ^ 2) ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * (12 * x1 ^ 2) ^ 2 +
      2 * (2 * W.a₄ + W.a₁ * W.a₃) * (12 * x1 ^ 2) + (W.a₃ ^ 2 + 4 * W.a₆) = 0
  simp only [W, surfaceSWeierstrass_a₁, surfaceSWeierstrass_a₂, surfaceSWeierstrass_a₃,
    surfaceSWeierstrass_a₄, surfaceSWeierstrass_a₆]; ring

/-- Irreducible $I_8$ fiber components $\beta_1, \dots, \beta_7, E + M_1 - M_8$ on $S$. -/
noncomputable def i8FiberComponent (k : Fin 8) : dp9Lattice :=
  if h : k.val < 7 then a7SimpleRoot ⟨k.val, h⟩ else ellipticFiber + matterCurve 0 - matterCurve 7
/-- Non-identity $I_8$ fiber components $E_1, \dots, E_7$ disjoint from $\sigma_0$. -/
noncomputable def i8NonIdComponent (i : Fin 7) : dp9Lattice := i8FiberComponent i.succ
/-- Sublattice $U = \langle \beta_2, \dots, \beta_7, E + M_1 - M_8 \rangle_{\mathbb{Z}}$. -/
noncomputable def i8NonIdSubmodule : Submodule ℤ dp9Lattice :=
  Submodule.span ℤ (Set.range i8NonIdComponent)

private def dp9CoordFormS (u v : Fin 10 → ℤ) : ℤ :=
  u 0 * v 1 + u 1 * v 0 - ∑ i : Fin 8, u (Fin.natAdd 2 i) * v (Fin.natAdd 2 i)

private theorem dp9Lattice_integralForm_eq_dp9CoordFormS (x y : dp9Lattice) :
    dp9Lattice.integralForm x y = dp9CoordFormS (dp9Coord x) (dp9Coord y) :=
  dp9Lattice_integralForm_apply x y

private def i8FiberVec : Fin 8 → Fin 10 → ℤ
  | ⟨0, _⟩ => ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 0, 0, -1, 1, 0, 0, 0, 0]
  | ⟨3, _⟩ => ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0]
  | ⟨4, _⟩ => ![0, 0, 0, 0, 0, 0, -1, 1, 0, 0]
  | ⟨5, _⟩ => ![0, 0, 0, 0, 0, 0, 0, -1, 1, 0]
  | ⟨6, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1]
  | ⟨7, _⟩ => ![2, 2, 0, -1, -1, -1, -1, -1, -1, -2]

private theorem dp9Coord_i8FiberComponent (k : Fin 8) :
    dp9Coord (i8FiberComponent k) = i8FiberVec k := by
  fin_cases k <;> dsimp only
  · rw [i8FiberComponent, dite_eq_left (by decide), a7SimpleRoot_apply, boxSimpleRoot_def,
      map_sub, dp9Coord_matterCurve, dp9Coord_matterCurve]; decide
  · rw [i8FiberComponent, dite_eq_left (by decide), a7SimpleRoot_apply, boxSimpleRoot_def,
      map_sub, dp9Coord_matterCurve, dp9Coord_matterCurve]; decide
  · rw [i8FiberComponent, dite_eq_left (by decide), a7SimpleRoot_apply, boxSimpleRoot_def,
      map_sub, dp9Coord_matterCurve, dp9Coord_matterCurve]; decide
  · rw [i8FiberComponent, dite_eq_left (by decide), a7SimpleRoot_apply, boxSimpleRoot_def,
      map_sub, dp9Coord_matterCurve, dp9Coord_matterCurve]; decide
  · rw [i8FiberComponent, dite_eq_left (by decide), a7SimpleRoot_apply, boxSimpleRoot_def,
      map_sub, dp9Coord_matterCurve, dp9Coord_matterCurve]; decide
  · rw [i8FiberComponent, dite_eq_left (by decide), a7SimpleRoot_apply, boxSimpleRoot_def,
      map_sub, dp9Coord_matterCurve, dp9Coord_matterCurve]; decide
  · rw [i8FiberComponent, dite_eq_left (by decide), a7SimpleRoot_apply, boxSimpleRoot_def,
      map_sub, dp9Coord_matterCurve, dp9Coord_matterCurve]; decide
  · rw [i8FiberComponent, dite_eq_right (by decide), map_sub, map_add, dp9Coord_matterCurve,
      dp9Coord_matterCurve]
    have hE : dp9Coord ellipticFiber = fun j ↦ if j.val < 2 then 2 else -1 :=
      funext dp9Coord_ellipticFiber
    rw [hE]; decide

/-- The eight $I_8$ fiber components sum to the elliptic fiber class $E$. -/
theorem sum_i8FiberComponent_eq_ellipticFiber :
    ∑ k : Fin 8, i8FiberComponent k = ellipticFiber := by
  apply dp9Coord.injective
  have hE : dp9Coord ellipticFiber = fun j ↦ if j.val < 2 then 2 else -1 :=
    funext dp9Coord_ellipticFiber
  rw [map_sum, Finset.sum_congr rfl fun k _ ↦ dp9Coord_i8FiberComponent k, hE]
  decide

/-- Affine $\widehat{A}_7$ intersection matrix of the eight $I_8$ fiber components. -/
theorem integralForm_i8FiberComponent (i j : Fin 8) :
    dp9Lattice.integralForm (i8FiberComponent i) (i8FiberComponent j) =
      if i = j then -2
      else if (i.val + 1) % 8 = j.val ∨ (j.val + 1) % 8 = i.val then 1 else 0 := by
  have hmat :
      Matrix.of (fun a b : Fin 8 ↦ dp9CoordFormS (i8FiberVec a) (i8FiberVec b)) =
        Matrix.of (fun a b : Fin 8 ↦
          if a = b then (-2 : ℤ)
          else if (a.val + 1) % 8 = b.val ∨ (b.val + 1) % 8 = a.val then 1 else 0) := by
    decide
  rw [dp9Lattice_integralForm_eq_dp9CoordFormS, dp9Coord_i8FiberComponent,
    dp9Coord_i8FiberComponent]
  exact congrFun (congrFun hmat i) j

@[simp] theorem integralForm_zeroSection_i8FiberComponent (k : Fin 8) :
    dp9Lattice.integralForm zeroSection (i8FiberComponent k) = if k = 0 then 1 else 0 := by
  have hmat :
      Matrix.of (fun a (_ : Fin 1) ↦ dp9CoordFormS (Pi.single 2 1) (i8FiberVec a)) =
        Matrix.of (fun a (_ : Fin 1) ↦ if a = 0 then (1 : ℤ) else 0) := by
    decide
  rw [dp9Lattice_integralForm_eq_dp9CoordFormS, dp9Coord_zeroSection, dp9Coord_i8FiberComponent]
  exact congrFun (congrFun hmat k) 0

@[simp] theorem integralForm_ellipticFiber_i8FiberComponent (k : Fin 8) :
    dp9Lattice.integralForm ellipticFiber (i8FiberComponent k) = 0 := by
  have hmat :
      Matrix.of (fun (a : Fin 8) (_ : Fin 1) ↦
        dp9CoordFormS (fun j ↦ if j.val < 2 then 2 else -1) (i8FiberVec a)) =
        (0 : Matrix (Fin 8) (Fin 1) ℤ) := by
    decide
  rw [dp9Lattice_integralForm_eq_dp9CoordFormS]
  have hE : dp9Coord ellipticFiber = fun j ↦ if j.val < 2 then 2 else -1 :=
    funext dp9Coord_ellipticFiber
  rw [hE, dp9Coord_i8FiberComponent]
  exact congrFun (congrFun hmat k) 0

/-- Intersection pairing $-C_{A_7}$ of the seven non-identity $I_8$ fiber components. -/
theorem integralForm_i8NonIdComponent (i j : Fin 7) :
    dp9Lattice.integralForm (i8NonIdComponent i) (i8NonIdComponent j) =
      -CartanMatrix.A 7 i j := by
  have hmat :
      Matrix.of (fun a b : Fin 7 ↦ dp9CoordFormS (i8FiberVec a.succ) (i8FiberVec b.succ)) =
        -CartanMatrix.A 7 := by
    decide
  rw [i8NonIdComponent, i8NonIdComponent, dp9Lattice_integralForm_eq_dp9CoordFormS,
    dp9Coord_i8FiberComponent, dp9Coord_i8FiberComponent]
  exact congrFun (congrFun hmat i) j

/-- Half-sum vector $w = F + \Sigma - M_2 - M_4 - M_6 - M_8 \in I_{1,9} \setminus U$. -/
noncomputable def i8HalfSumVector : dp9Lattice :=
  rulingFiber + rulingSection - matterCurve 1 - matterCurve 3 - matterCurve 5 - matterCurve 7

/-- Counterexample showing $E_7 + \beta_2 + \beta_4 + \beta_6 \neq 2F + 2\Sigma + 2M_3 + 2M_5 +
2M_6$ in $I_{1,9}$. -/
theorem i8HalfSumVector_counterexample :
    i8NonIdComponent 6 + i8NonIdComponent 0 + i8NonIdComponent 2 + i8NonIdComponent 4 ≠
      2 • rulingFiber + 2 • rulingSection + 2 • matterCurve 2 + 2 • matterCurve 4 +
        2 • matterCurve 5 := by
  intro h; have hc := congrArg (fun x ↦ dp9Coord x 3) h
  simp [i8NonIdComponent, i8FiberComponent, a7SimpleRoot_apply, boxSimpleRoot_def] at hc

/-- Repaired half-sum identity $E_7 + \beta_2 + \beta_4 + \beta_6 = 2w$ and non-primitivity of
$U \subset I_{1,9}$. -/
theorem i8NonIdSubmodule_not_primitive :
    i8NonIdComponent 6 + i8NonIdComponent 0 + i8NonIdComponent 2 + i8NonIdComponent 4 =
        (2 : ℤ) • i8HalfSumVector ∧
      (2 : ℤ) • i8HalfSumVector ∈ i8NonIdSubmodule ∧ i8HalfSumVector ∉ i8NonIdSubmodule := by
  have heq : i8NonIdComponent 6 + i8NonIdComponent 0 + i8NonIdComponent 2 + i8NonIdComponent 4 =
      (2 : ℤ) • i8HalfSumVector := by
    apply dp9Coord.injective; ext j
    fin_cases j <;> simp [i8NonIdComponent, i8FiberComponent, a7SimpleRoot_apply,
      boxSimpleRoot_def, i8HalfSumVector]
  refine ⟨heq, heq ▸ Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.subset_span ⟨6, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.subset_span ⟨2, rfl⟩)) (Submodule.subset_span ⟨4, rfl⟩), fun hmem ↦ ?_⟩
  have hdvd : ∀ x ∈ i8NonIdSubmodule, 2 ∣ dp9Coord x 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy; fin_cases i <;>
        simp [i8NonIdComponent, i8FiberComponent, a7SimpleRoot_apply, boxSimpleRoot_def]
    | zero => simp
    | add _ _ _ _ hy hz => rw [map_add, Pi.add_apply]; exact dvd_add hy hz
    | smul r _ _ hy =>
      rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul]; exact dvd_mul_of_dvd_right hy r
  have h1 := hdvd i8HalfSumVector hmem; simp [i8HalfSumVector] at h1

/-! ### 4. Mordell–Weil Sections and Translations $\tau_\alpha$ on $S_0$ and $S$ -/

/-- Mordell–Weil section class $\sigma_\alpha = \sigma_0 + \alpha - \frac{\alpha^2}{2} E$ on
$S_0$. -/
noncomputable def mwSectionS0 (a : dp9Lattice) : dp9Lattice :=
  zeroSection + a - (dp9Lattice.integralNorm a / 2) • ellipticFiber
theorem mwSectionS0_def (a : dp9Lattice) :
    mwSectionS0 a = zeroSection + a - (dp9Lattice.integralNorm a / 2) • ellipticFiber := by rfl
@[simp] theorem mwSectionS0_zero : mwSectionS0 0 = zeroSection := by simp [mwSectionS0_def]

/-- Shioda projection $\varphi_{S_0}(s) = s - \sigma_0 - (s \cdot \sigma_0 + 1) E$ on $S_0$. -/
noncomputable def shiodaS0 (s : dp9Lattice) : dp9Lattice :=
  s - zeroSection - (dp9Lattice.integralForm s zeroSection + 1) • ellipticFiber
theorem shiodaS0_def (s : dp9Lattice) : shiodaS0 s =
    s - zeroSection - (dp9Lattice.integralForm s zeroSection + 1) • ellipticFiber := by rfl

private theorem two_mul_half_integralNorm_of_mem_affineE8 {a : dp9Lattice}
    (ha : a ∈ affineE8Submodule) :
    2 * (dp9Lattice.integralNorm a / 2) = dp9Lattice.integralNorm a := by
  obtain ⟨k, hk⟩ := (IntegralLattice.mem_evenOrthogonal_iff.mp
    (mem_evenOrthogonal_ellipticFiber_of_mem_affineE8 ha)).2; omega

private theorem half_integralNorm_add {a b : dp9Lattice} (ha : a ∈ e8Submodule)
    (hb : b ∈ e8Submodule) :
    dp9Lattice.integralNorm (a + b) / 2 = dp9Lattice.integralNorm a / 2 +
      dp9Lattice.integralForm a b + dp9Lattice.integralNorm b / 2 := by
  have h2a := two_mul_half_integralNorm_of_mem_affineE8 (e8Submodule_le_affineE8Submodule ha)
  have h2b := two_mul_half_integralNorm_of_mem_affineE8 (e8Submodule_le_affineE8Submodule hb)
  have h2ab := two_mul_half_integralNorm_of_mem_affineE8
    (e8Submodule_le_affineE8Submodule (e8Submodule.add_mem ha hb))
  have hexp : dp9Lattice.integralNorm (a + b) = dp9Lattice.integralNorm a +
      2 * dp9Lattice.integralForm a b + dp9Lattice.integralNorm b := by
    simp only [IntegralLattice.integralNorm_apply, map_add, LinearMap.add_apply,
      dp9Lattice.isSymm_integralForm.eq b a]; ring
  omega

/-- Every section $\sigma_\alpha$ ($\alpha \in \Lambda_{E_8}$) obeys $\sigma_\alpha^2 = -1$ and
$\sigma_\alpha \cdot E = 1$. -/
theorem mwSectionS0_norm_and_fiber {a : dp9Lattice} (ha : a ∈ e8Submodule) :
    dp9Lattice.integralNorm (mwSectionS0 a) = -1 ∧
      dp9Lattice.integralForm (mwSectionS0 a) ellipticFiber = 1 := by
  obtain ⟨haE, haσ⟩ := (mem_e8Submodule_iff a).mp ha
  have h2 := two_mul_half_integralNorm_of_mem_affineE8 (e8Submodule_le_affineE8Submodule ha)
  have haa : dp9Lattice.integralForm a a = dp9Lattice.integralNorm a := by
    rw [IntegralLattice.integralNorm_apply]
  refine ⟨?_, by rw [mwSectionS0_def]; simp [haE]⟩
  rw [IntegralLattice.integralNorm_apply, mwSectionS0_def]
  simp only [map_sub, map_add, map_zsmul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, integralForm_zeroSection_self, integralForm_zeroSection_ellipticFiber,
    integralForm_ellipticFiber_zeroSection, integralForm_ellipticFiber_self, haE, haσ,
    dp9Lattice.isSymm_integralForm.eq zeroSection a,
    dp9Lattice.isSymm_integralForm.eq ellipticFiber a, haa, zsmul_eq_mul, Int.cast_id]; linarith

/-- Section-lattice bijection on $S_0$ between $\{s \mid s \cdot E = 1, s^2 = -1\}$ and
$\Lambda_{E_8}$. -/
theorem shiodaS0_bijection :
    (∀ s : dp9Lattice, dp9Lattice.integralForm s ellipticFiber = 1 →
      dp9Lattice.integralNorm s = -1 →
      shiodaS0 s ∈ e8Submodule ∧
        dp9Lattice.integralNorm (shiodaS0 s) = -2 * dp9Lattice.integralForm s zeroSection - 2 ∧
        mwSectionS0 (shiodaS0 s) = s) ∧
      ∀ a ∈ e8Submodule, shiodaS0 (mwSectionS0 a) = a := by
  refine ⟨fun s hsE hs2 ↦ ?_, fun a ha ↦ ?_⟩
  · have hmem : shiodaS0 s ∈ e8Submodule := by rw [mem_e8Submodule_iff, shiodaS0_def]; simp [hsE]
    have hss : dp9Lattice.integralForm s s = -1 := by rwa [← IntegralLattice.integralNorm_apply]
    have hnorm : dp9Lattice.integralNorm (shiodaS0 s) =
        -2 * dp9Lattice.integralForm s zeroSection - 2 := by
      rw [IntegralLattice.integralNorm_apply, shiodaS0_def]
      simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, hss, hsE,
        dp9Lattice.isSymm_integralForm.eq zeroSection s,
        dp9Lattice.isSymm_integralForm.eq ellipticFiber s, integralForm_zeroSection_self,
        integralForm_zeroSection_ellipticFiber, integralForm_ellipticFiber_zeroSection,
        integralForm_ellipticFiber_self, zsmul_eq_mul, Int.cast_id]; ring
    refine ⟨hmem, hnorm, ?_⟩
    rw [mwSectionS0_def, hnorm, shiodaS0_def,
      show (-2 * dp9Lattice.integralForm s zeroSection - 2) / 2 =
        -(dp9Lattice.integralForm s zeroSection + 1) by omega, neg_smul, sub_neg_eq_add]; abel
  · obtain ⟨_, haσ⟩ := (mem_e8Submodule_iff a).mp ha
    rw [shiodaS0_def, mwSectionS0_def]
    simp only [map_sub, map_add, map_zsmul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, integralForm_zeroSection_self, haσ,
      integralForm_ellipticFiber_zeroSection, zsmul_eq_mul, Int.cast_id, mul_one]
    rw [show -1 + 0 - dp9Lattice.integralNorm a / 2 + 1 =
      -(dp9Lattice.integralNorm a / 2) by omega, neg_smul, sub_neg_eq_add]; abel

/-- At $i = 1$ ($M_1 = \sigma_0$), the $i \ge 2$ root formula gives $-E \notin \Lambda_{E_8}$
with $\sigma_{-E} \neq M_1$. -/
theorem mwSectionS0_zero_counterexample :
    let a0 := -2 • rulingSection - 2 • rulingFiber + matterCurve 0 - matterCurve 0 +
      ∑ j : Fin 8, matterCurve j
    a0 = -ellipticFiber ∧ a0 ∉ e8Submodule ∧ mwSectionS0 a0 ≠ matterCurve 0 := by
  intro a0; have ha0 : a0 = -ellipticFiber := by dsimp [a0]; rw [ellipticFiber_def]; abel
  refine ⟨ha0, by rw [ha0, mem_e8Submodule_iff]; simp, ?_⟩
  rw [ha0, mwSectionS0_def]; intro h
  have hc := congrArg (fun x ↦ dp9Coord x 0) h; simp [zeroSection_def] at hc

/-- Repaired recovery of $M_1, \dots, M_8$ as Mordell–Weil sections on $S_0$. -/
theorem mwSectionS0_matterCurve_recovery (i : Fin 8) :
    let a := if i = 0 then 0 else -2 • rulingSection - 2 • rulingFiber + matterCurve i -
      matterCurve 0 + ∑ j : Fin 8, matterCurve j
    a ∈ e8Submodule ∧ mwSectionS0 a = matterCurve i := by
  intro a; by_cases hi : i = 0
  · subst hi; simp [a, e8Submodule.zero_mem, zeroSection_def]
  · have ha_eq : a = matterCurve i - matterCurve 0 - ellipticFiber := by
      simp only [a, hi, ↓reduceIte, ellipticFiber_def]; abel
    have hEm0 : dp9Lattice.integralForm ellipticFiber (matterCurve 0) = 1 := by
      rw [dp9Lattice.isSymm_integralForm.eq, integralForm_matterCurve_ellipticFiber]
    have hEmi : dp9Lattice.integralForm ellipticFiber (matterCurve i) = 1 := by
      rw [dp9Lattice.isSymm_integralForm.eq, integralForm_matterCurve_ellipticFiber]
    have hnorm : dp9Lattice.integralNorm a = -2 := by
      rw [ha_eq, IntegralLattice.integralNorm_apply]; simp [hi, Ne.symm hi, hEm0, hEmi]
    refine ⟨by rw [ha_eq, mem_e8Submodule_iff]; simp [zeroSection_def, hi, hEm0], ?_⟩
    rw [mwSectionS0_def, hnorm, ha_eq, zeroSection_def, show (-2 : ℤ) / 2 = -1 by decide,
      neg_one_smul]; abel

/-- Mordell–Weil translation $\tau_\alpha = \mathcal{M}[-2\alpha]$ on $S_0$. -/
noncomputable def mwTranslation (a : dp9Lattice) (ha : a ∈ e8Submodule) :
    IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  fluxMonodromy (-a) (e8Submodule_le_affineE8Submodule (e8Submodule.neg_mem ha))

theorem mwTranslation_carrierEquiv_apply (a : dp9Lattice) (ha : a ∈ e8Submodule)
    (x : dp9Lattice) :
    (mwTranslation a ha).carrierEquiv x = x - dp9Lattice.integralForm a x • ellipticFiber +
      dp9Lattice.integralForm ellipticFiber x • a -
      (dp9Lattice.integralNorm a / 2 * dp9Lattice.integralForm ellipticFiber x) •
        ellipticFiber := by
  rw [mwTranslation, fluxMonodromy_carrierEquiv_apply]
  simp only [map_neg, LinearMap.neg_apply, IntegralLattice.integralNorm_neg, neg_smul, smul_neg]
  abel

@[simp] theorem mwTranslation_zeroSection (a : dp9Lattice) (ha : a ∈ e8Submodule) :
    (mwTranslation a ha).carrierEquiv zeroSection = mwSectionS0 a := by
  obtain ⟨_, haσ⟩ := (mem_e8Submodule_iff a).mp ha
  rw [mwTranslation_carrierEquiv_apply, mwSectionS0_def, haσ]; simp

@[simp] theorem mwTranslation_ellipticFiber (a : dp9Lattice) (ha : a ∈ e8Submodule) :
    (mwTranslation a ha).carrierEquiv ellipticFiber = ellipticFiber := by
  obtain ⟨haE, _⟩ := (mem_e8Submodule_iff a).mp ha
  rw [mwTranslation_carrierEquiv_apply, haE]; simp

/-- Action of $\tau_\alpha$ on elements $\beta \in \Lambda_{E_8}$ by fiber shifts. -/
theorem mwTranslation_mem_e8Submodule (a : dp9Lattice) (ha : a ∈ e8Submodule)
    {b : dp9Lattice} (hb : b ∈ e8Submodule) :
    (mwTranslation a ha).carrierEquiv b = b - dp9Lattice.integralForm a b • ellipticFiber := by
  obtain ⟨hbE, _⟩ := (mem_e8Submodule_iff b).mp hb
  rw [mwTranslation_carrierEquiv_apply, dp9Lattice.isSymm_integralForm.eq ellipticFiber b, hbE]
  simp

/-- Group law $\tau_\alpha(\sigma_\beta) = \sigma_{\alpha + \beta}$ on Mordell–Weil sections. -/
theorem mwTranslation_mwSectionS0 (a b : dp9Lattice) (ha : a ∈ e8Submodule)
    (hb : b ∈ e8Submodule) :
    (mwTranslation a ha).carrierEquiv (mwSectionS0 b) = mwSectionS0 (a + b) := by
  rw [mwSectionS0_def b, map_sub, map_add, map_zsmul, mwTranslation_zeroSection,
    mwTranslation_mem_e8Submodule a ha hb, mwTranslation_ellipticFiber, mwSectionS0_def a,
    mwSectionS0_def (a + b), half_integralNorm_add ha hb, add_smul, add_smul]; abel

/-- Composition homomorphism $\tau_\alpha \circ \tau_\beta = \tau_{\alpha + \beta}$ on $S_0$. -/
theorem mwTranslation_mul (a b : dp9Lattice) (ha : a ∈ e8Submodule) (hb : b ∈ e8Submodule) :
    mwTranslation a ha * mwTranslation b hb =
      mwTranslation (a + b) (e8Submodule.add_mem ha hb) := by
  apply dp9Isom_ext; intro x
  rw [dp9Isom_mul_carrierEquiv, mwTranslation_carrierEquiv_apply b hb x,
    mwTranslation_carrierEquiv_apply a ha, mwTranslation_carrierEquiv_apply (a + b)]
  obtain ⟨haE, _⟩ := (mem_e8Submodule_iff a).mp ha
  obtain ⟨hbE, _⟩ := (mem_e8Submodule_iff b).mp hb
  have hEb : dp9Lattice.integralForm ellipticFiber b = 0 := by
    rw [dp9Lattice.isSymm_integralForm.eq, hbE]
  simp only [map_sub, map_add, map_zsmul, LinearMap.add_apply, haE, hEb,
    integralForm_ellipticFiber_self, zsmul_eq_mul, Int.cast_id, mul_zero, add_zero, sub_zero,
    half_integralNorm_add ha hb]
  rw [add_smul, add_mul, add_mul, add_smul, add_smul, smul_add, add_smul,
    mul_comm (dp9Lattice.integralForm a b) (dp9Lattice.integralForm ellipticFiber x)]; abel

/-- Surviving non-torsional Mordell–Weil sections $\sigma_{\ell \alpha_1}$ on $S$. -/
noncomputable def mwSectionS (l : ℤ) : dp9Lattice := mwSectionS0 (l • e8SimpleRoot 0)

/-- The root $\alpha_1 = \Sigma - F$ belongs to the $E_8$ sublattice $\Lambda_{E_8}$. -/
theorem e8SimpleRoot_zero_mem : e8SimpleRoot 0 ∈ e8Submodule :=
  (mem_e8Submodule_iff _).mpr ⟨integralForm_e8SimpleRoot_ellipticFiber 0,
    integralForm_e8SimpleRoot_zeroSection 0⟩

private theorem integralNorm_zsmul_e8SimpleRoot_zero (l : ℤ) :
    dp9Lattice.integralNorm (l • e8SimpleRoot 0) = -2 * l ^ 2 := by
  simp only [IntegralLattice.integralNorm_apply, map_zsmul, LinearMap.smul_apply,
    integralForm_e8SimpleRoot, zsmul_eq_mul, Int.cast_id]
  rw [show CartanMatrix.E 8 0 0 = 2 by decide]; ring

/-- Expansion $\sigma_{\ell \alpha_1} = \sigma_0 + \ell(\Sigma - F) + \ell^2 E$ on $S$. -/
theorem mwSectionS_eq (l : ℤ) :
    mwSectionS l = zeroSection + l • (rulingSection - rulingFiber) + l ^ 2 • ellipticFiber := by
  rw [mwSectionS, mwSectionS0_def, integralNorm_zsmul_e8SimpleRoot_zero,
    show (-2 * l ^ 2) / 2 = -(l ^ 2) by omega, e8SimpleRoot_zero, neg_smul, sub_neg_eq_add]

/-- Eichler–Siegel Mordell–Weil translation $\tau_{\ell \alpha_1}$ on $S$. -/
noncomputable def mwTranslationS (l : ℤ) : IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  mwTranslation (l • e8SimpleRoot 0) (e8Submodule.smul_mem l e8SimpleRoot_zero_mem)

theorem mwTranslationS_carrierEquiv_apply (l : ℤ) (x : dp9Lattice) :
    (mwTranslationS l).carrierEquiv x =
      x - (l * dp9Lattice.integralForm (e8SimpleRoot 0) x) • ellipticFiber +
        (l * dp9Lattice.integralForm ellipticFiber x) • e8SimpleRoot 0 +
        (l ^ 2 * dp9Lattice.integralForm ellipticFiber x) • ellipticFiber := by
  rw [mwTranslationS, mwTranslation_carrierEquiv_apply, integralNorm_zsmul_e8SimpleRoot_zero,
    show (-2 * l ^ 2) / 2 = -(l ^ 2) by omega]
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id, neg_mul, neg_smul,
    sub_neg_eq_add]
  rw [← mul_smul, mul_comm (dp9Lattice.integralForm ellipticFiber x) l]

/-- Invariance of $\Lambda_{A_7}$ and $I_8$ components, section shifts, composition law, and
flux-monodromy relation $\tau_{-\alpha_1} = \mathcal{M}[2\alpha_1]$ on $S$. -/
theorem mwTranslationS_properties (l l' : ℤ) :
    (∀ b ∈ a7Submodule, (mwTranslationS l).carrierEquiv b = b) ∧
      (∀ k : Fin 8, (mwTranslationS l).carrierEquiv (i8FiberComponent k) = i8FiberComponent k) ∧
      (mwTranslationS l).carrierEquiv ellipticFiber = ellipticFiber ∧
      (mwTranslationS l).carrierEquiv (mwSectionS l') = mwSectionS (l + l') ∧
      mwTranslationS l * mwTranslationS l' = mwTranslationS (l + l') ∧
      mwTranslationS (-1) =
        fluxMonodromy (e8SimpleRoot 0) (e8Submodule_le_affineE8Submodule e8SimpleRoot_zero_mem) :=
  by
  refine ⟨fun b hb ↦ ?_, fun k ↦ ?_, mwTranslation_ellipticFiber _ _, ?_, ?_, ?_⟩
  · obtain ⟨hbE, hbF, hbS⟩ := (mem_a7Submodule_iff b).mp hb
    rw [mwTranslationS_carrierEquiv_apply, e8SimpleRoot_zero,
      dp9Lattice.isSymm_integralForm.eq ellipticFiber b, hbE]
    have ha1b : dp9Lattice.integralForm (rulingSection - rulingFiber) b = 0 := by
      rw [map_sub, LinearMap.sub_apply, dp9Lattice.isSymm_integralForm.eq rulingSection b,
        dp9Lattice.isSymm_integralForm.eq rulingFiber b, hbS, hbF, sub_zero]
    rw [ha1b]; simp
  · rw [mwTranslationS_carrierEquiv_apply, integralForm_ellipticFiber_i8FiberComponent]
    have ha1k : dp9Lattice.integralForm (e8SimpleRoot 0) (i8FiberComponent k) = 0 := by
      rw [e8SimpleRoot_zero]; fin_cases k <;> simp [i8FiberComponent, a7SimpleRoot_apply,
        boxSimpleRoot_def, dp9Lattice_integralForm_apply, Fin.sum_univ_eight]
    rw [ha1k]; simp
  · rw [mwTranslationS, mwSectionS, mwSectionS,
      mwTranslation_mwSectionS0 _ _ _ (e8Submodule.smul_mem l' e8SimpleRoot_zero_mem), add_smul]
  · apply dp9Isom_ext; intro x
    have hmul := congrArg (fun f ↦ f.carrierEquiv x)
      (mwTranslation_mul (l • e8SimpleRoot 0) (l' • e8SimpleRoot 0)
        (e8Submodule.smul_mem l e8SimpleRoot_zero_mem)
        (e8Submodule.smul_mem l' e8SimpleRoot_zero_mem))
    rw [mwTranslationS, mwTranslationS, mwTranslationS, hmul]
    simp [mwTranslation_carrierEquiv_apply, add_smul]
  · rw [mwTranslationS, mwTranslation]; congr 1; simp

/-! ### 5. Appendix B: Trivial Lattice $T$, Essential Lattice $L$, and Shioda Projection on $S$ -/

/-- Trivial sublattice $T = \langle \sigma_0, E, E_1, \dots, E_7 \rangle_{\mathbb{Z}}$ on $S$. -/
noncomputable def trivialSubmoduleS : Submodule ℤ dp9Lattice :=
  Submodule.span ℤ ({zeroSection, ellipticFiber} ∪ Set.range i8NonIdComponent)
/-- Essential sublattice $L = T^\perp \subset I_{1,9}$ on $S$. -/
noncomputable def essentialSubmoduleS : Submodule ℤ dp9Lattice :=
  ⨅ t : trivialSubmoduleS, LinearMap.ker (dp9Lattice.integralForm.flip t.1)

theorem mem_trivialSubmoduleS_iff (x : dp9Lattice) :
    x ∈ trivialSubmoduleS ↔ dp9Coord x 0 = dp9Coord x 1 ∧ 2 ∣ dp9Coord x 0 := by
  have hσ : zeroSection ∈ trivialSubmoduleS := Submodule.subset_span (Or.inl (Or.inl rfl))
  have hE : ellipticFiber ∈ trivialSubmoduleS := Submodule.subset_span (Or.inl (Or.inr rfl))
  have hEi : ∀ i : Fin 7, i8NonIdComponent i ∈ trivialSubmoduleS :=
    fun i ↦ Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hM7 : matterCurve 7 ∈ trivialSubmoduleS := by
    have heq : matterCurve 7 = ellipticFiber + zeroSection - i8NonIdComponent 6 := by
      apply dp9Coord.injective; ext j
      fin_cases j <;> simp [i8NonIdComponent, i8FiberComponent, zeroSection_def]
    exact heq ▸ Submodule.sub_mem _ (Submodule.add_mem _ hE hσ) (hEi 6)
  have hstep : ∀ i : Fin 6, matterCurve ⟨i.val + 2, by omega⟩ ∈ trivialSubmoduleS →
      matterCurve ⟨i.val + 1, by omega⟩ ∈ trivialSubmoduleS := fun i hnext ↦ by
    have heq : matterCurve ⟨i.val + 1, by omega⟩ =
        matterCurve ⟨i.val + 2, by omega⟩ - i8NonIdComponent ⟨i.val, by omega⟩ := by
      apply dp9Coord.injective; ext j; fin_cases i <;> fin_cases j <;>
        simp [i8NonIdComponent, i8FiberComponent, a7SimpleRoot_apply, boxSimpleRoot_def]
    exact heq ▸ Submodule.sub_mem _ hnext (hEi ⟨i.val, by omega⟩)
  have hM : ∀ i : Fin 8, matterCurve i ∈ trivialSubmoduleS := fun i ↦ by
    fin_cases i <;> dsimp only
    · exact zeroSection_def ▸ hσ
    · exact hstep 0 (hstep 1 (hstep 2 (hstep 3 (hstep 4 (hstep 5 hM7)))))
    · exact hstep 1 (hstep 2 (hstep 3 (hstep 4 (hstep 5 hM7))))
    · exact hstep 2 (hstep 3 (hstep 4 (hstep 5 hM7)))
    · exact hstep 3 (hstep 4 (hstep 5 hM7))
    · exact hstep 4 (hstep 5 hM7)
    · exact hstep 5 hM7
    · exact hM7
  have h2FS : (2 : ℤ) • (rulingFiber + rulingSection) ∈ trivialSubmoduleS := by
    have heq : (2 : ℤ) • (rulingFiber + rulingSection) =
        ellipticFiber + ∑ i : Fin 8, matterCurve i := by
      rw [ellipticFiber_def, smul_add, two_zsmul, two_zsmul, two_nsmul, two_nsmul]; abel
    exact heq ▸ Submodule.add_mem _ hE (Submodule.sum_mem _ fun i _ ↦ hM i)
  refine ⟨fun hx ↦ ?_, fun ⟨hc, k, hk⟩ ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with (rfl | rfl) | ⟨i, rfl⟩
      · simp
      · simp
      · fin_cases i <;>
          simp [i8NonIdComponent, i8FiberComponent, a7SimpleRoot_apply, boxSimpleRoot_def]
    | zero => simp
    | add _ _ _ _ hy hz => simp only [map_add, Pi.add_apply]; exact ⟨by omega, dvd_add hy.2 hz.2⟩
    | smul r _ _ hy =>
      simp only [map_zsmul, Pi.smul_apply, zsmul_eq_mul]
      exact ⟨by rw [hy.1], dvd_mul_of_dvd_right hy.2 r⟩
  · have hx_eq : x = k • ((2 : ℤ) • (rulingFiber + rulingSection)) +
        ∑ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) • matterCurve i := by
      apply dp9Coord.injective; ext j
      simp only [map_add, map_zsmul, dp9Coord_rulingFiber, dp9Coord_rulingSection,
        dp9Coord_matterCurve, Fin.sum_univ_eight]
      fin_cases j <;> simp [← hc, hk, zsmul_eq_mul] <;> ring
    exact hx_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ k h2FS)
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hM i))

/-- The essential lattice $L = T^\perp$ on $S$ is spanned over $\mathbb{Z}$ by $F - \Sigma$. -/
theorem essentialSubmoduleS_eq_span :
    essentialSubmoduleS = Submodule.span ℤ {rulingFiber - rulingSection} := by
  apply le_antisymm
  · intro x hx; rw [essentialSubmoduleS, Submodule.mem_iInf] at hx
    have hM : ∀ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) = 0 := fun i ↦ by
      have hi : matterCurve i ∈ trivialSubmoduleS := by
        rw [mem_trivialSubmoduleS_iff]; fin_cases i <;> simp
      have h0 : dp9Lattice.integralForm x (matterCurve i) = 0 := hx ⟨matterCurve i, hi⟩
      rw [dp9Lattice_integralForm_apply] at h0
      fin_cases i <;> (simp [Fin.sum_univ_eight] at h0 ⊢; omega)
    have h0 : dp9Lattice.integralForm x ((2 : ℤ) • (rulingFiber + rulingSection)) = 0 :=
      hx ⟨_, (mem_trivialSubmoduleS_iff _).mpr (by simp)⟩
    rw [dp9Lattice_integralForm_apply] at h0
    simp only [hM, zero_mul, Finset.sum_const_zero, sub_zero, map_zsmul, map_add,
      dp9Coord_rulingFiber, dp9Coord_rulingSection] at h0; norm_num at h0
    have hx_eq : x = dp9Coord x 0 • (rulingFiber - rulingSection) := by
      conv_lhs => rw [eq_ruling_matter_comb x]
      have hc1 : dp9Coord x 1 = -dp9Coord x 0 := by linarith
      simp only [hc1, hM, zero_smul, Finset.sum_const_zero, add_zero, smul_sub, neg_smul]; abel
    exact hx_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · refine Submodule.span_le.mpr ?_; rintro _ rfl
    rw [SetLike.mem_coe, essentialSubmoduleS, Submodule.mem_iInf]; rintro ⟨t, ht⟩
    obtain ⟨htc, _⟩ := (mem_trivialSubmoduleS_iff t).mp ht
    change dp9Lattice.integralForm (rulingFiber - rulingSection) t = 0
    rw [dp9Lattice_integralForm_apply]; simp [Fin.sum_univ_eight, htc]

/-- Inverse Gram matrix $A = (E_i \cdot E_j)^{-1} = -C_{A_7}^{-1}$ on $S$. -/
def i8NonIdInvMatrix : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun i j ↦ -(((min i.val j.val + 1 : ℕ) * (7 - max i.val j.val : ℕ) : ℚ) / 8)

theorem i8NonIdInvMatrix_apply (i j : Fin 7) :
    i8NonIdInvMatrix i j = -(((min i.val j.val + 1 : ℕ) * (7 - max i.val j.val : ℕ) : ℚ) / 8) :=
  by rfl

/-- `i8NonIdInvMatrix` is the inverse of the rational Gram matrix $(E_i \cdot E_j)$. -/
theorem i8NonIdInvMatrix_mul_gram :
    i8NonIdInvMatrix * Matrix.of (fun i j : Fin 7 ↦
      (dp9Lattice.integralForm (i8NonIdComponent i) (i8NonIdComponent j) : ℚ)) = 1 := by
  let invInt : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j ↦
    -(((min i.val j.val + 1 : ℕ) * (7 - max i.val j.val : ℕ) : ℕ) : ℤ)
  have hmul : invInt * (-CartanMatrix.A 7) = (8 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
    decide
  ext i j
  have hij := congrArg (fun z : ℤ ↦ (z : ℚ) / 8) (congrFun (congrFun hmul i) j)
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Int.cast_sum, Int.cast_mul, Int.cast_neg, invInt, Matrix.of_apply, Int.cast_natCast,
    div_eq_mul_inv, Finset.sum_mul] at hij
  simp only [Matrix.mul_apply, i8NonIdInvMatrix_apply, integralForm_i8NonIdComponent,
    Matrix.of_apply, Matrix.one_apply, Int.cast_neg]
  convert hij using 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]; ring
  · split_ifs with h <;> norm_num

/-- Section-level Shioda formula $\varphi(s)$ on $S$. -/
noncomputable def shiodaSectionS (s : dp9Lattice) : Fin 10 → ℚ :=
  (s : Fin 10 → ℚ) - (zeroSection : Fin 10 → ℚ) -
    ((dp9Lattice.integralForm s zeroSection + 1 : ℤ) : ℚ) • (ellipticFiber : Fin 10 → ℚ) -
    ∑ i : Fin 7, ∑ j : Fin 7,
      (i8NonIdInvMatrix i j * (dp9Lattice.integralForm s (i8NonIdComponent j) : ℚ)) •
        (i8NonIdComponent i : Fin 10 → ℚ)

/-- Linearized Shioda homomorphism $\varphi : I_{1,9} \to_{\mathbb{Z}} \mathbb{Q}^{10}$ on $S$. -/
noncomputable def shiodaMapS : dp9Lattice →ₗ[ℤ] (Fin 10 → ℚ) :=
  dp9Lattice.carrier.subtype -
    (dp9Lattice.integralForm ellipticFiber).smulRight (zeroSection : Fin 10 → ℚ) -
    (dp9Lattice.integralForm zeroSection +
      dp9Lattice.integralForm ellipticFiber).smulRight (ellipticFiber : Fin 10 → ℚ) -
    ∑ i : Fin 7, ∑ j : Fin 7,
      (dp9Lattice.integralForm (i8NonIdComponent j)).smulRight
        (i8NonIdInvMatrix i j • (i8NonIdComponent i : Fin 10 → ℚ))

/-- Agreement of `shiodaMapS` and `shiodaSectionS` on classes with $s \cdot E = 1$. -/
theorem shiodaMapS_eq_shiodaSectionS {s : dp9Lattice}
    (hs : dp9Lattice.integralForm s ellipticFiber = 1) :
    shiodaMapS s = shiodaSectionS s := by
  ext k
  have hEs : dp9Lattice.integralForm ellipticFiber s = 1 := by
    rw [dp9Lattice.isSymm_integralForm.eq, hs]
  have hzs : dp9Lattice.integralForm zeroSection s = dp9Lattice.integralForm s zeroSection :=
    dp9Lattice.isSymm_integralForm.eq _ _
  simp only [shiodaMapS, shiodaSectionS, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.coe_smulRight, Submodule.coe_subtype, LinearMap.sum_apply, hEs, hzs, one_smul,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_add, Int.cast_one]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dp9Lattice.isSymm_integralForm.eq (i8NonIdComponent j) s]; ring

private theorem trivialSubmoduleS_le_ker_shiodaMapS :
    trivialSubmoduleS ≤ LinearMap.ker shiodaMapS := by
  refine Submodule.span_le.mpr ?_; rintro x ((rfl | rfl) | ⟨m, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, shiodaMapS]
    have hj : ∀ j : Fin 7, dp9Lattice.integralForm (i8NonIdComponent j) zeroSection = 0 := fun j ↦
      by rw [dp9Lattice.isSymm_integralForm.eq, i8NonIdComponent,
        integralForm_zeroSection_i8FiberComponent]; simp
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_smulRight,
      Submodule.coe_subtype, LinearMap.sum_apply, integralForm_ellipticFiber_zeroSection,
      integralForm_zeroSection_self, hj, zero_smul, Finset.sum_const_zero, neg_add_cancel,
      one_smul, sub_self]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, shiodaMapS]
    have hj : ∀ j : Fin 7, dp9Lattice.integralForm (i8NonIdComponent j) ellipticFiber = 0 :=
      fun j ↦ by rw [dp9Lattice.isSymm_integralForm.eq, i8NonIdComponent,
        integralForm_ellipticFiber_i8FiberComponent]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_smulRight,
      Submodule.coe_subtype, LinearMap.sum_apply, integralForm_ellipticFiber_self,
      integralForm_zeroSection_ellipticFiber, hj, zero_smul, Finset.sum_const_zero, sub_zero,
      add_zero, one_smul, sub_self]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, shiodaMapS]
    have hEm : dp9Lattice.integralForm ellipticFiber (i8NonIdComponent m) = 0 := by
      rw [i8NonIdComponent, integralForm_ellipticFiber_i8FiberComponent]
    have hzm : dp9Lattice.integralForm zeroSection (i8NonIdComponent m) = 0 := by
      rw [i8NonIdComponent, integralForm_zeroSection_i8FiberComponent]; simp
    ext k
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_smulRight,
      Submodule.coe_subtype, LinearMap.sum_apply, hEm, hzm, add_zero, zero_smul, sub_zero,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    simp only [zsmul_eq_mul, smul_eq_mul]
    have hgram : ∀ i : Fin 7,
        ∑ j : Fin 7, (dp9Lattice.integralForm (i8NonIdComponent j) (i8NonIdComponent m) : ℚ) *
          (i8NonIdInvMatrix i j * (i8NonIdComponent i : Fin 10 → ℚ) k) =
        (if i = m then (1 : ℚ) else 0) * (i8NonIdComponent i : Fin 10 → ℚ) k := fun i ↦ by
      have hrow : ∑ j : Fin 7, i8NonIdInvMatrix i j *
          (dp9Lattice.integralForm (i8NonIdComponent j) (i8NonIdComponent m) : ℚ) =
          if i = m then 1 else 0 := by
        have h := congrFun (congrFun i8NonIdInvMatrix_mul_gram i) m
        rw [Matrix.mul_apply, Matrix.one_apply] at h; exact h
      rw [← hrow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [sub_eq_zero, eq_comm, Finset.sum_congr rfl fun i _ ↦ hgram i, Finset.sum_eq_single m]
    · simp
    · intro i _ him; simp [him]
    · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Closed-form orthogonal projection of `shiodaMapS` onto $L \otimes \mathbb{Q}$. -/
theorem shiodaMapS_apply_eq (x : dp9Lattice) :
    shiodaMapS x = (((dp9Coord x 0 - dp9Coord x 1 : ℤ) : ℚ) / 2) •
      ((rulingFiber - rulingSection : dp9Lattice) : Fin 10 → ℚ) := by
  have hFS_orth : ∀ t ∈ trivialSubmoduleS,
      dp9Lattice.integralForm t (rulingFiber - rulingSection) = 0 := fun t ht ↦ by
    have hmem : rulingFiber - rulingSection ∈ essentialSubmoduleS := by
      rw [essentialSubmoduleS_eq_span]; exact Submodule.subset_span rfl
    rw [essentialSubmoduleS, Submodule.mem_iInf] at hmem
    rw [dp9Lattice.isSymm_integralForm.eq]; exact hmem ⟨t, ht⟩
  have hFS_map : shiodaMapS (rulingFiber - rulingSection) =
      ((rulingFiber - rulingSection : dp9Lattice) : Fin 10 → ℚ) := by
    have hE := hFS_orth ellipticFiber (Submodule.subset_span (Or.inl (Or.inr rfl)))
    have hz := hFS_orth zeroSection (Submodule.subset_span (Or.inl (Or.inl rfl)))
    have hj : ∀ j : Fin 7,
        dp9Lattice.integralForm (i8NonIdComponent j) (rulingFiber - rulingSection) = 0 :=
      fun j ↦ hFS_orth _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    simp only [shiodaMapS, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_smulRight,
      Submodule.coe_subtype, LinearMap.sum_apply, hE, hz, hj, add_zero, zero_smul,
      Finset.sum_const_zero, sub_zero]
  set t : dp9Lattice :=
    (4 : ℤ) • x - (2 * (dp9Coord x 0 - dp9Coord x 1)) • (rulingFiber - rulingSection)
  have ht : t ∈ trivialSubmoduleS := by
    rw [mem_trivialSubmoduleS_iff]
    simp only [t, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, dp9Coord_rulingFiber,
      dp9Coord_rulingSection]
    exact ⟨by simp; ring, ⟨2 * dp9Coord x 0 - (dp9Coord x 0 - dp9Coord x 1), by simp; ring⟩⟩
  have h0 : shiodaMapS t = 0 := trivialSubmoduleS_le_ker_shiodaMapS ht
  rw [show shiodaMapS t = (4 : ℤ) • shiodaMapS x -
      (2 * (dp9Coord x 0 - dp9Coord x 1)) • shiodaMapS (rulingFiber - rulingSection) by
    simp only [t, map_sub, map_zsmul], hFS_map] at h0
  ext k; have hk := congrFun h0 k
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hk ⊢
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at hk ⊢
  linarith

/-- Kernel characterization of `shiodaMapS` as the primitive saturation of $T$ in $I_{1,9}$. -/
theorem trivialSubmoduleS_and_ker_shiodaMapS (x : dp9Lattice) :
    trivialSubmoduleS ≤ LinearMap.ker shiodaMapS ∧
      (x ∈ LinearMap.ker shiodaMapS ↔ (2 : ℤ) • x ∈ trivialSubmoduleS) := by
  have hker : ∀ y : dp9Lattice, y ∈ LinearMap.ker shiodaMapS ↔ dp9Coord y 0 = dp9Coord y 1 := by
    intro y; rw [LinearMap.mem_ker, shiodaMapS_apply_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ by ext k; simp [h]⟩
    have h0 : (((dp9Coord y 0 - dp9Coord y 1 : ℤ) : ℚ) / 2) = 0 := by simpa using congrFun h 0
    have hsub : ((dp9Coord y 0 - dp9Coord y 1 : ℤ) : ℚ) = 0 := by linarith
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp hsub)
  refine ⟨trivialSubmoduleS_le_ker_shiodaMapS, ?_⟩
  rw [hker x, mem_trivialSubmoduleS_iff]
  simp only [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  exact ⟨fun h ↦ ⟨by omega, dvd_mul_right 2 _⟩, fun ⟨_, _⟩ ↦ by omega⟩

/-- Mordell–Weil generator class $\sigma_+ = M_1 + M_2 + M_3 - \Sigma + E$ on $S$. -/
noncomputable def mwPlusS : dp9Lattice :=
  matterCurve 0 + matterCurve 1 + matterCurve 2 - rulingSection + ellipticFiber
/-- Mordell–Weil generator class $\sigma_- = M_1 + M_2 + M_3 - F + E$ on $S$. -/
noncomputable def mwMinusS : dp9Lattice :=
  matterCurve 0 + matterCurve 1 + matterCurve 2 - rulingFiber + ellipticFiber
/-- Inverse section class $\sigma_+^{-1} = \Sigma - M_8$ meeting $E_6 = \beta_7$ on $S$. -/
noncomputable def mwPlusInvS : dp9Lattice := rulingSection - matterCurve 7
/-- Inverse section class $\sigma_-^{-1} = F - M_8$ meeting $E_6 = \beta_7$ on $S$. -/
noncomputable def mwMinusInvS : dp9Lattice := rulingFiber - matterCurve 7
/-- Two-torsion section class $\sigma_{\mathrm{tor}} = M_1 - F - \Sigma + \sum_{i=2}^5 M_i + E$
on $S$. -/
noncomputable def mwTorsionS : dp9Lattice :=
  matterCurve 0 - rulingFiber - rulingSection + matterCurve 1 + matterCurve 2 + matterCurve 3 +
    matterCurve 4 + ellipticFiber
/-- Mordell–Weil section class $\sigma_{\alpha_1} = M_1 + \Sigma - F + E$ on $S$. -/
noncomputable def mwAlpha1S : dp9Lattice := mwSectionS 1

/-- Section intersection conditions for a curve class meeting component $k$ of the $I_8$ fiber. -/
def IsSectionClassOnS (s : dp9Lattice) (k : Fin 8) : Prop :=
  dp9Lattice.integralForm s ellipticFiber = 1 ∧ dp9Lattice.integralNorm s = -1 ∧
    ∀ j : Fin 8, dp9Lattice.integralForm s (i8FiberComponent j) = if j = k then 1 else 0

private theorem isSectionClass_plus_minus :
    IsSectionClassOnS mwPlusS 2 ∧ IsSectionClassOnS mwMinusS 2 ∧
      IsSectionClassOnS mwPlusInvS 6 :=
  ⟨⟨by simp [mwPlusS], by simp [mwPlusS, dp9Lattice_integralNorm_apply, Fin.sum_univ_eight],
      fun j ↦ by fin_cases j <;> simp [mwPlusS, i8FiberComponent, a7SimpleRoot_apply,
        boxSimpleRoot_def, dp9Lattice_integralForm_apply, Fin.sum_univ_eight]⟩,
    ⟨by simp [mwMinusS], by simp [mwMinusS, dp9Lattice_integralNorm_apply, Fin.sum_univ_eight],
      fun j ↦ by fin_cases j <;> simp [mwMinusS, i8FiberComponent, a7SimpleRoot_apply,
        boxSimpleRoot_def, dp9Lattice_integralForm_apply, Fin.sum_univ_eight]⟩,
    ⟨by simp [mwPlusInvS],
      by simp [mwPlusInvS, dp9Lattice_integralNorm_apply, Fin.sum_univ_eight],
      fun j ↦ by fin_cases j <;> simp [mwPlusInvS, i8FiberComponent, a7SimpleRoot_apply,
        boxSimpleRoot_def, dp9Lattice_integralForm_apply, Fin.sum_univ_eight]⟩⟩

private theorem isSectionClass_inv_tor_alpha :
    IsSectionClassOnS mwMinusInvS 6 ∧ IsSectionClassOnS mwTorsionS 4 ∧
      IsSectionClassOnS mwAlpha1S 0 :=
  ⟨⟨by simp [mwMinusInvS],
      by simp [mwMinusInvS, dp9Lattice_integralNorm_apply, Fin.sum_univ_eight],
      fun j ↦ by fin_cases j <;> simp [mwMinusInvS, i8FiberComponent, a7SimpleRoot_apply,
        boxSimpleRoot_def, dp9Lattice_integralForm_apply, Fin.sum_univ_eight]⟩,
    ⟨by simp [mwTorsionS],
      by simp [mwTorsionS, dp9Lattice_integralNorm_apply, Fin.sum_univ_eight],
      fun j ↦ by fin_cases j <;> simp [mwTorsionS, i8FiberComponent, a7SimpleRoot_apply,
        boxSimpleRoot_def, dp9Lattice_integralForm_apply, Fin.sum_univ_eight]⟩,
    ⟨by rw [mwAlpha1S, mwSectionS_eq]; simp,
      by rw [mwAlpha1S, mwSectionS_eq]; simp [dp9Lattice_integralNorm_apply, Fin.sum_univ_eight],
      fun j ↦ by rw [mwAlpha1S, mwSectionS_eq]; fin_cases j <;> simp [i8FiberComponent,
        a7SimpleRoot_apply, boxSimpleRoot_def, dp9Lattice_integralForm_apply,
        Fin.sum_univ_eight]⟩⟩

/-- Verification of section intersection conditions for $\sigma_\pm, \sigma_\pm^{-1},
\sigma_{\mathrm{tor}}, \sigma_{\alpha_1}$ on $S$. -/
theorem section_intersection_conditions_on_S :
    IsSectionClassOnS mwPlusS 2 ∧ IsSectionClassOnS mwMinusS 2 ∧
      IsSectionClassOnS mwPlusInvS 6 ∧ IsSectionClassOnS mwMinusInvS 6 ∧
      IsSectionClassOnS mwTorsionS 4 ∧ IsSectionClassOnS mwAlpha1S 0 :=
  ⟨isSectionClass_plus_minus.1, isSectionClass_plus_minus.2.1, isSectionClass_plus_minus.2.2,
    isSectionClass_inv_tor_alpha⟩

/-- Shioda projection formulas for sections meeting $E_2 = \beta_3$ (showing $-\sigma_0$ cannot be
omitted), together with $\varphi(\sigma_\pm) = \pm \frac{1}{2}(F - \Sigma)$ and
$\varphi(\sigma_{\mathrm{tor}}) = 0$. -/
theorem shiodaSectionS_formulas_and_counterexample :
    shiodaSectionS mwPlusS ≠
        (mwPlusS : Fin 10 → ℚ) - (ellipticFiber : Fin 10 → ℚ) +
          (1 / 4 : ℚ) • ((2 • rulingFiber + 2 • rulingSection - 4 • matterCurve 1 -
            4 • matterCurve 2 : dp9Lattice) : Fin 10 → ℚ) ∧
      (∀ s : dp9Lattice,
        (∀ j : Fin 7, dp9Lattice.integralForm s (i8NonIdComponent j) = if j = 1 then 1 else 0) →
        shiodaSectionS s =
          (s : Fin 10 → ℚ) - (zeroSection : Fin 10 → ℚ) -
            ((dp9Lattice.integralForm s zeroSection + 1 : ℤ) : ℚ) • (ellipticFiber : Fin 10 → ℚ) +
            (1 / 4 : ℚ) • ((2 • rulingFiber + 2 • rulingSection - 4 • matterCurve 1 -
              4 • matterCurve 2 : dp9Lattice) : Fin 10 → ℚ)) ∧
      shiodaSectionS mwPlusS =
        (1 / 2 : ℚ) • ((rulingFiber - rulingSection : dp9Lattice) : Fin 10 → ℚ) ∧
      shiodaSectionS mwMinusS =
        (-1 / 2 : ℚ) • ((rulingFiber - rulingSection : dp9Lattice) : Fin 10 → ℚ) ∧
      shiodaSectionS mwTorsionS = 0 := by
  obtain ⟨hP, hM, _, _, hT, _⟩ := section_intersection_conditions_on_S
  have hp_eq : shiodaSectionS mwPlusS =
      (1 / 2 : ℚ) • ((rulingFiber - rulingSection : dp9Lattice) : Fin 10 → ℚ) := by
    rw [← shiodaMapS_eq_shiodaSectionS hP.1, shiodaMapS_apply_eq]; ext k; simp [mwPlusS]
  have hm_eq : shiodaSectionS mwMinusS =
      (-1 / 2 : ℚ) • ((rulingFiber - rulingSection : dp9Lattice) : Fin 10 → ℚ) := by
    rw [← shiodaMapS_eq_shiodaSectionS hM.1, shiodaMapS_apply_eq]; ext k; simp [mwMinusS]
  have ht_eq : shiodaSectionS mwTorsionS = 0 := by
    rw [← shiodaMapS_eq_shiodaSectionS hT.1, shiodaMapS_apply_eq]; ext k; simp [mwTorsionS]
  set vE2 : dp9Lattice :=
    2 • rulingFiber + 2 • rulingSection - 4 • matterCurve 1 - 4 • matterCurve 2
  have hcol1 : ∑ i : Fin 7,
      (-((min i.val 1 + 1 : ℤ) * (7 - max i.val 1 : ℤ))) • i8NonIdComponent i =
      (-2 : ℤ) • vE2 := by
    apply dp9Coord.injective; ext k
    simp only [vE2, map_zsmul, map_sub, map_add, map_nsmul, Fin.sum_univ_seven, i8NonIdComponent,
      i8FiberComponent, a7SimpleRoot_apply, boxSimpleRoot_def, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply]
    fin_cases k <;> simp
  refine ⟨fun hbad ↦ ?_, fun s hs ↦ ?_, hp_eq, hm_eq, ht_eq⟩
  · have hc := congrFun (hp_eq.symm.trans hbad) 2
    simp [vE2, mwPlusS, coe_dp9Lattice_apply] at hc
  · ext k
    have hj_sum : ∀ i : Fin 7,
        ∑ j : Fin 7, (i8NonIdInvMatrix i j *
          (dp9Lattice.integralForm s (i8NonIdComponent j) : ℚ)) *
            (dp9Coord (i8NonIdComponent i) k : ℚ) =
        i8NonIdInvMatrix i 1 * (dp9Coord (i8NonIdComponent i) k : ℚ) := fun i ↦ by
      rw [Finset.sum_eq_single 1]
      · rw [hs 1]; simp
      · intro j _ hj1; rw [hs j]; simp [hj1]
      · intro h1; exact absurd (Finset.mem_univ 1) h1
    have hsum : (∑ i : Fin 7, ∑ j : Fin 7,
        (i8NonIdInvMatrix i j * (dp9Lattice.integralForm s (i8NonIdComponent j) : ℚ)) •
          (i8NonIdComponent i : Fin 10 → ℚ)) k =
        (dp9Coord (∑ i : Fin 7,
          (-((min i.val 1 + 1 : ℤ) * (7 - max i.val 1 : ℤ))) • i8NonIdComponent i) k : ℚ) *
            (8 : ℚ)⁻¹ := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coe_dp9Lattice_apply]
      rw [Finset.sum_congr rfl fun i _ ↦ hj_sum i]
      simp only [i8NonIdInvMatrix_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
      simp only [zsmul_eq_mul]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> (dsimp only; norm_num; ring)
    rw [shiodaSectionS]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coe_dp9Lattice_apply]
    rw [hsum, hcol1]; simp only [map_zsmul, Pi.smul_apply]; simp only [zsmul_eq_mul]
    push_cast; ring

/-- Additive group isomorphism $I_{1,9} / T \simeq \mathbb{Z} \times \mathbb{Z}_2$. -/
noncomputable def quotientTrivialSubmoduleSEquiv :
    (dp9Lattice ⧸ trivialSubmoduleS) ≃+ ℤ × ZMod 2 := by
  let φ : dp9Lattice →ₗ[ℤ] ℤ × ZMod 2 :=
    { toFun := fun x ↦ (dp9Coord x 0 - dp9Coord x 1, (dp9Coord x 1 : ZMod 2))
      map_add' := fun x y ↦ by ext <;> simp; ring
      map_smul' := fun r x ↦ Prod.ext (by simp [zsmul_eq_mul]; ring) (by simp [zsmul_eq_mul]) }
  have hker : ∀ x : dp9Lattice, x ∈ trivialSubmoduleS ↔ φ x = 0 := fun x ↦ by
    rw [mem_trivialSubmoduleS_iff]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, sub_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
  have hsurj : Function.Surjective φ := fun ⟨m, b⟩ ↦ by
    have hb : b = 0 ∨ b = 1 := by revert b; decide
    rcases hb with rfl | rfl
    · exact ⟨m • rulingFiber, by ext <;> simp [φ]⟩
    · exact ⟨(m + 1) • rulingFiber + rulingSection, by ext <;> simp [φ]⟩
  exact (Submodule.quotEquivOfEq trivialSubmoduleS (LinearMap.ker φ)
    (SetLike.ext hker)).toAddEquiv.trans (LinearMap.quotKerEquivOfSurjective φ hsurj).toAddEquiv

/-- Mordell–Weil torsion, inverse, and difference relations modulo $T$ on $S$. -/
theorem mordellWeil_relations_mod_trivialS :
    mwTorsionS - (mwPlusS + mwMinusS - zeroSection) ∈ trivialSubmoduleS ∧
      mwTorsionS - zeroSection ∉ trivialSubmoduleS ∧
      (2 : ℤ) • (mwTorsionS - zeroSection) ∈ trivialSubmoduleS ∧
      mwPlusS + mwPlusInvS - (2 : ℤ) • zeroSection ∈ trivialSubmoduleS ∧
      mwMinusS + mwMinusInvS - (2 : ℤ) • zeroSection ∈ trivialSubmoduleS ∧
      mwMinusS + mwPlusInvS - mwAlpha1S - zeroSection ∈ trivialSubmoduleS ∧
      mwAlpha1S - (mwPlusS - mwMinusS) ∉ trivialSubmoduleS ∧
      mwAlpha1S - (mwPlusS - mwMinusS) - zeroSection ∉ trivialSubmoduleS ∧
      mwAlpha1S - (mwMinusS - mwPlusS) - zeroSection = ellipticFiber ∧
      mwAlpha1S - (mwMinusS - mwPlusS) - zeroSection ∈ trivialSubmoduleS := by
  have heq_alpha : mwAlpha1S - (mwMinusS - mwPlusS) - zeroSection = ellipticFiber := by
    rw [mwAlpha1S, mwSectionS_eq 1, mwMinusS, mwPlusS, zeroSection_def]
    simp only [one_pow, one_smul]; abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, heq_alpha,
    heq_alpha ▸ Submodule.subset_span (Or.inl (Or.inr rfl))⟩
  · rw [mem_trivialSubmoduleS_iff]; simp [mwTorsionS, mwPlusS, mwMinusS]
  · rw [mem_trivialSubmoduleS_iff]; simp [mwTorsionS]
  · rw [mem_trivialSubmoduleS_iff]; simp [mwTorsionS]
  · rw [mem_trivialSubmoduleS_iff]; simp [mwPlusS, mwPlusInvS]
  · rw [mem_trivialSubmoduleS_iff]; simp [mwMinusS, mwMinusInvS]
  · rw [mem_trivialSubmoduleS_iff, mwAlpha1S, mwSectionS_eq 1]; simp [mwMinusS, mwPlusInvS]
  · rw [mem_trivialSubmoduleS_iff, mwAlpha1S, mwSectionS_eq 1]; simp [mwPlusS, mwMinusS]
  · rw [mem_trivialSubmoduleS_iff, mwAlpha1S, mwSectionS_eq 1]; simp [mwPlusS, mwMinusS]

/-- Unconditional non-degenerate witness over $\mathbb{Q}$ for `polyP_polyQ_common_zero_iff`,
`surfaceSWeierstrass_Δ_eq_zero_iff`, `surfaceSWeierstrass_cubic_factorization`, and
`section_intersection_conditions_on_S`. -/
theorem surfaceS_and_threefold_witness :
    (MvPolynomial.eval ![(1 : ℚ), 0, 1, 0] (polyP ℚ) = 0 ∧
      MvPolynomial.eval ![(1 : ℚ), 0, 1, 0] (polyQ ℚ) = 0) ∧
      InThreefoldXS0 (polyP ℚ) (polyQ ℚ) 1 1 1 0 1 0 1 (-1) ∧
      (surfaceSWeierstrass ℚ 1 1).Δ ≠ 0 ∧
      (surfaceSWeierstrass ℚ 1 1).twoTorsionPolynomial.toPoly.eval 12 = 0 ∧
      IsSectionClassOnS mwPlusS 2 := by
  have hPQ : MvPolynomial.eval ![(1 : ℚ), 0, 1, 0] (polyP ℚ) = 0 ∧
      MvPolynomial.eval ![(1 : ℚ), 0, 1, 0] (polyQ ℚ) = 0 :=
    (polyP_polyQ_common_zero_iff (by norm_num) (Or.inl one_ne_zero)
      (Or.inl one_ne_zero)).mpr ⟨rfl, rfl⟩
  refine ⟨hPQ, ⟨?_, by norm_num⟩, ?_, ?_, section_intersection_conditions_on_S.1⟩
  · change MvPolynomial.eval ![(1 : ℚ), 0, 1, 0] (polyP ℚ) * 1 -
      MvPolynomial.eval ![(1 : ℚ), 0, 1, 0] (polyQ ℚ) * 1 = 0
    rw [hPQ.1, hPQ.2]; norm_num
  · intro hΔ
    have h := (surfaceSWeierstrass_Δ_eq_zero_iff (by norm_num) (by norm_num) (1 : ℚ) 1).mp hΔ
    norm_num at h
  · simpa using (surfaceSWeierstrass_cubic_factorization (12 : ℚ) 1 1).2

end Papers.arxiv_2608_21238
