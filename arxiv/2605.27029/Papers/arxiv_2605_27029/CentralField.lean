module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rafael López,
"Generalization of Newton's minimal resistance problem to Riemannian surfaces",
arXiv:2605.27029 (v1), https://arxiv.org/abs/2605.27029.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_27029.LocalMinimizers

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Central Field of Loxodromes and Weak Local Minimization Sufficiency

Formalization of Section 5 Lemma 5.4, Theorem 5.5, and
Corollary 5.6, together with the $k \ge 1$ counterexample and classification for
Corollary 5.6, of Rafael López, *Generalization of Newton's minimal resistance problem to
Riemannian surfaces*, `arXiv:2605.27029v1`, proved under standard Lean axioms.

## Main declarations

- **Central field of extremals (Lemma 5.4)**:
  `Papers.arxiv_2605_27029.GeodesicSurface.centralFieldDomain`,
  `Papers.arxiv_2605_27029.GeodesicSurface.centralFieldParam`,
  `Papers.arxiv_2605_27029.GeodesicSurface.centralFieldSlope`,
  `Papers.arxiv_2605_27029.GeodesicSurface.centralFieldJacobian`,
  `Papers.arxiv_2605_27029.GeodesicSurface.existsUnique_centralFieldParam_eq`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodromeProfile_mem_centralFieldDomain_on_Ioc`,
  `Papers.arxiv_2605_27029.GeodesicSurface.hasFDerivAt_centralFieldParam`,
  `Papers.arxiv_2605_27029.GeodesicSurface.det_centralFieldJacobian`,
  `Papers.arxiv_2605_27029.GeodesicSurface.det_centralFieldJacobian_neg`,
  `Papers.arxiv_2605_27029.GeodesicSurface.centralFieldParam_contDiffOn_equiv`.
- **Hilbert invariant integral and Weierstrass potential excess**:
  `Papers.arxiv_2605_27029.potentialExcess`,
  `Papers.arxiv_2605_27029.potentialExcess_eq`,
  `Papers.arxiv_2605_27029.hjValue`,
  `Papers.arxiv_2605_27029.hjValue_eq_div`,
  `Papers.arxiv_2605_27029.centralField_hilbertInvariant_exact`,
  `Papers.arxiv_2605_27029.GeodesicSurface.centralField_excess_integral_eq`.
- **Weak local minimizer sufficiency (Theorem 5.5)**:
  `Papers.arxiv_2605_27029.potentialExcess_nonneg_of_near`,
  `Papers.arxiv_2605_27029.GeodesicSurface.resistance_sub_loxodrome_eq_integral_excess`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_isStrictPiecewiseWeakLocalMinOn`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_isStrictWeakLocalMinOn`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_in_centralField_isWeakLocalMin`.
- **Corollary 5.6 and $k \ge 1$ erratum**:
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_not_isStrongLocalMinOn_of_lt_one`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_strictWeakMin_not_strongMin_of_lt_one`,
  `Papers.arxiv_2605_27029.GeodesicSurface.loxodrome_isStrongLocalMinOn_of_ge_one`,
  `Papers.arxiv_2605_27029.exp_loxodrome_counterexample_corollary56`.

## Formalization Notes

- **Strong local minimality in Corollary 5.6 (`\label{co44}`, `arXiv:2605.27029v1`)**:
  Corollary 5.6 asserts that any regular loxodromic extremal satisfying the strict Legendre
  condition $3 u'^2 > f(u)^2$ (i.e., $|k| > 1 / \sqrt{3}$) fails to be a strong local minimizer.
  Failure of strong local minimality occurs only for $0 < u' < f(u)$ ($0 < k < 1$), where
  `loxodrome_strictWeakMin_not_strongMin_of_lt_one` confirms both strict weak local minimality
  and failure of strong local minimality on $(1 / \sqrt{3}, 1)$. Whenever $k \ge 1$ (equivalently
  $v_1 - v_0 \le \Phi_{u_0}(u_1)$), the smooth loxodrome is the unique global minimizer in
  $\mathcal{C}_{0,1}^m$ and therefore IS a strong local minimizer
  (`loxodrome_isStrongLocalMinOn_of_ge_one`); concretely, $u(v) = e^v$ on $[0, 1]$ on
  `euclideanGeodesicSurface` satisfies `IsGraphExtremal`, $f(u)^2 < 3 u'^2$,
  `IsStrictWeakLocalMinOn`, and `IsStrongLocalMinOn`
  (`exp_loxodrome_counterexample_corollary56`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology

noncomputable section

namespace Papers.arxiv_2605_27029

/-! ### Potential excess, Hamilton–Jacobi value, and Hilbert invariant exactness -/

section ExcessAndHJ

/-- Normalized Weierstrass excess function
$\mathcal{E}_g(p, q) = g(q) - g(p) - (q - p) g'(p)$ for $g(p) = (1 + p^2)^{-1}$. -/
def potentialExcess (p q : ℝ) : ℝ :=
  1 / (1 + q ^ 2) - 1 / (1 + p ^ 2) - (q - p) * (-2 * p / (1 + p ^ 2) ^ 2)
theorem potentialExcess_def :
    potentialExcess = fun p q ↦
      1 / (1 + q ^ 2) - 1 / (1 + p ^ 2) - (q - p) * (-2 * p / (1 + p ^ 2) ^ 2) := by rfl
@[simp, grind =] theorem potentialExcess_apply (p q : ℝ) :
    potentialExcess p q =
      1 / (1 + q ^ 2) - 1 / (1 + p ^ 2) - (q - p) * (-2 * p / (1 + p ^ 2) ^ 2) := by rfl

/-- Exact factored rational form
$\mathcal{E}_g(p, q) = \frac{(p - q)^2 (p^2 + 2pq - 1)}{(1 + q^2)(1 + p^2)^2}$. -/
theorem potentialExcess_eq (p q : ℝ) :
    potentialExcess p q =
      (p - q) ^ 2 * (p ^ 2 + 2 * p * q - 1) / ((1 + q ^ 2) * (1 + p ^ 2) ^ 2) := by
  have h1 : 1 + q ^ 2 ≠ 0 := by positivity
  have h2 : 1 + p ^ 2 ≠ 0 := by positivity
  rw [potentialExcess_apply]; field_simp [h1, h2]; ring

/-- Hamilton–Jacobi / central-field value function
$S(v, y) = \frac{(v - v_0)^3}{(v - v_0)^2 + y^2}$ for the radial potential field radiating from
$(0, v_0)$. -/
def hjValue (v₀ v y : ℝ) : ℝ := (v - v₀) ^ 3 / ((v - v₀) ^ 2 + y ^ 2)
theorem hjValue_def :
    hjValue = fun v₀ v y ↦ (v - v₀) ^ 3 / ((v - v₀) ^ 2 + y ^ 2) := by rfl
@[simp, grind =] theorem hjValue_apply (v₀ v y : ℝ) :
    hjValue v₀ v y = (v - v₀) ^ 3 / ((v - v₀) ^ 2 + y ^ 2) := by rfl

/-- Quotient representation `hjValue v₀ v y = (v - v₀) / (1 + (y / (v - v₀)) ^ 2)` when
`v ≠ v₀`. -/
theorem hjValue_eq_div {v₀ v y : ℝ} (hv : v ≠ v₀) :
    hjValue v₀ v y = (v - v₀) / (1 + (y / (v - v₀)) ^ 2) := by
  have hd : v - v₀ ≠ 0 := sub_ne_zero.mpr hv
  have hden : (v - v₀) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hden' : 1 + (y / (v - v₀)) ^ 2 ≠ 0 := by positivity
  rw [hjValue_apply]; field_simp [hd, hden, hden']

/-- **Hilbert invariant exactness along the central field.** At any point `v ≠ v₀` where `y` has
derivative `y'`, `hjValue v₀ t (y t)` has derivative
`1 / (1 + p^2) - (y' - p) * (2 p / (1 + p^2)^2)` where `p = y v / (v - v₀)`. -/
theorem centralField_hilbertInvariant_exact {v₀ v y' : ℝ} {y : ℝ → ℝ}
    (hv : v ≠ v₀) (hy : HasDerivAt y y' v) :
    let p := y v / (v - v₀)
    HasDerivAt (fun t ↦ hjValue v₀ t (y t))
      (1 / (1 + p ^ 2) - (y' - p) * (2 * p / (1 + p ^ 2) ^ 2)) v := by
  dsimp only
  have hd : v - v₀ ≠ 0 := sub_ne_zero.mpr hv
  have hden_pos : 0 < (v - v₀) ^ 2 + (y v) ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd)
    (sq_nonneg _)
  have hN : HasDerivAt (fun t : ℝ ↦ (t - v₀) ^ 3) (3 * (v - v₀) ^ 2) v :=
    (((hasDerivAt_id' v).sub_const v₀).pow 3).congr_deriv (by push_cast; ring)
  have hD : HasDerivAt (fun t : ℝ ↦ (t - v₀) ^ 2 + (y t) ^ 2)
      (2 * (v - v₀) + 2 * y v * y') v :=
    ((((hasDerivAt_id' v).sub_const v₀).pow 2).add (hy.pow 2)).congr_deriv (by push_cast; ring)
  refine (hN.div hD hden_pos.ne').congr_deriv ?_
  have hp_den : 1 + (y v / (v - v₀)) ^ 2 ≠ 0 := by positivity
  field_simp [hd, hden_pos.ne', hp_den]; ring

/-- **Strict positivity of the Weierstrass potential excess near a Legendre-strict slope.**
Whenever `1 < 3 * k^2` and both `p` and `q` lie within `(3 * k^2 - 1) / (6 * |k|)` of `k`,
`potentialExcess p q ≥ 0` with equality iff `p = q`. -/
theorem potentialExcess_nonneg_of_near {k p q : ℝ} (hk : 1 < 3 * k ^ 2)
    (hp : |p - k| < (3 * k ^ 2 - 1) / (6 * |k|))
    (hq : |q - k| < (3 * k ^ 2 - 1) / (6 * |k|)) :
    0 ≤ potentialExcess p q ∧ (potentialExcess p q = 0 ↔ p = q) := by
  have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0] at hk; norm_num at hk
  set δ : ℝ := (3 * k ^ 2 - 1) / (6 * |k|)
  have hm_pos : 0 < |k| - δ := by
    have h6 : 0 < 6 * |k| := by positivity
    rw [show |k| - δ = (3 * k ^ 2 + 1) / (6 * |k|) by
      dsimp only [δ]; field_simp [abs_ne_zero.mpr hk_ne]; rw [sq_abs]; ring]
    positivity
  have h3m_pos : 0 < 3 * (|k| - δ) ^ 2 - 1 := by
    rw [show 3 * (|k| - δ) ^ 2 - 1 = (3 * k ^ 2 - 1) ^ 2 / (12 * k ^ 2) by
      dsimp only [δ]; field_simp [hk_ne, abs_ne_zero.mpr hk_ne]; rw [sq_abs]; ring]
    positivity
  have hpoly_pos : 0 < p ^ 2 + 2 * p * q - 1 := by
    have hp_abs := abs_lt.mp hp
    have hq_abs := abs_lt.mp hq
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · have hkp : |k| - δ < -p := by rw [abs_of_neg hk_neg]; linarith [hp_abs.2]
      have hkq : |k| - δ < -q := by rw [abs_of_neg hk_neg]; linarith [hq_abs.2]
      have h1 : (|k| - δ) ^ 2 < p ^ 2 := by nlinarith [sq_nonneg (-p - (|k| - δ))]
      have h2 : (|k| - δ) ^ 2 < p * q := by
        calc (|k| - δ) ^ 2 = (|k| - δ) * (|k| - δ) := sq _
          _ < (-p) * (-q) := mul_lt_mul' hkp.le hkq hm_pos.le (hm_pos.trans hkp)
          _ = p * q := by ring
      linarith
    · have hkp : |k| - δ < p := by rw [abs_of_pos hk_pos]; linarith [hp_abs.1]
      have hkq : |k| - δ < q := by rw [abs_of_pos hk_pos]; linarith [hq_abs.1]
      have h1 : (|k| - δ) ^ 2 < p ^ 2 := by nlinarith [sq_nonneg (p - (|k| - δ))]
      have h2 : (|k| - δ) ^ 2 < p * q := by
        calc (|k| - δ) ^ 2 = (|k| - δ) * (|k| - δ) := sq _
          _ < p * q := mul_lt_mul' hkp.le hkq hm_pos.le (hm_pos.trans hkp)
      linarith
  have hden_pos : 0 < (1 + q ^ 2) * (1 + p ^ 2) ^ 2 := by positivity
  rw [potentialExcess_eq]
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) hpoly_pos.le) hden_pos.le, ?_⟩
  rw [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun h ↦ ((h.resolve_right hden_pos.ne').resolve_right hpoly_pos.ne'),
    fun hpq ↦ Or.inl (Or.inl hpq)⟩

end ExcessAndHJ

namespace GeodesicSurface

/-! ### Central field of extremals (Lemma 5.4) -/

section CentralField

variable (S : GeodesicSurface)

/-- Quadrant domain $\mathcal{D} = \{(u, v) \in \Sigma : u > u_0,\, v > v_0\}$ covered by the
central field of loxodromes radiating from $(u_0, v_0)$. -/
def centralFieldDomain (u₀ v₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ S.radialDomain ∧ u₀ < p.1 ∧ v₀ < p.2}
theorem centralFieldDomain_def (u₀ v₀ : ℝ) :
    S.centralFieldDomain u₀ v₀ = {p | p.1 ∈ S.radialDomain ∧ u₀ < p.1 ∧ v₀ < p.2} := by rfl
@[simp, grind =] theorem mem_centralFieldDomain_iff {u₀ v₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ S.centralFieldDomain u₀ v₀ ↔ p.1 ∈ S.radialDomain ∧ u₀ < p.1 ∧ v₀ < p.2 := by
  exact Iff.rfl

/-- Openness of `S.centralFieldDomain u₀ v₀` in `ℝ × ℝ`. -/
theorem isOpen_centralFieldDomain (u₀ v₀ : ℝ) : IsOpen (S.centralFieldDomain u₀ v₀) := by
  have heq : S.centralFieldDomain u₀ v₀ =
      (Prod.fst ⁻¹' (S.radialDomain ∩ Ioi u₀)) ∩ (Prod.snd ⁻¹' Ioi v₀) := by
    ext p; simp [centralFieldDomain_def, and_assoc]
  rw [heq]
  exact ((S.isOpen_radialDomain.inter isOpen_Ioi).preimage continuous_fst).inter
    (isOpen_Ioi.preimage continuous_snd)

/-- Central-field loxodrome parametrization $(u, k) \mapsto (u, v_0 + \frac{1}{k} G(u))$. -/
def centralFieldParam (u₀ v₀ u k : ℝ) : ℝ × ℝ :=
  (u, v₀ + (1 / k) * S.radialPotential u₀ u)
theorem centralFieldParam_def (u₀ v₀ u k : ℝ) :
    S.centralFieldParam u₀ v₀ u k = (u, v₀ + (1 / k) * S.radialPotential u₀ u) := by rfl
@[simp, grind =] theorem centralFieldParam_apply (u₀ v₀ u k : ℝ) :
    S.centralFieldParam u₀ v₀ u k = (u, v₀ + (1 / k) * S.radialPotential u₀ u) := by rfl

/-- Central-field slope function $k(u, v) = \frac{G(u)}{v - v_0}$. -/
def centralFieldSlope (u₀ v₀ u v : ℝ) : ℝ := S.radialPotential u₀ u / (v - v₀)
theorem centralFieldSlope_def (u₀ v₀ u v : ℝ) :
    S.centralFieldSlope u₀ v₀ u v = S.radialPotential u₀ u / (v - v₀) := by rfl
@[simp, grind =] theorem centralFieldSlope_apply (u₀ v₀ u v : ℝ) :
    S.centralFieldSlope u₀ v₀ u v = S.radialPotential u₀ u / (v - v₀) := by rfl

/-- Jacobian matrix $\frac{\partial (u, v)}{\partial (u, k)}$ of `S.centralFieldParam`:
$\begin{pmatrix} 1 & 0 \\ \frac{1}{k f(u)} & -\frac{G(u)}{k^2} \end{pmatrix}$. -/
def centralFieldJacobian (u₀ u k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 1 / (k * S.warping u), -(S.radialPotential u₀ u) / k ^ 2]
theorem centralFieldJacobian_def (u₀ u k : ℝ) :
    S.centralFieldJacobian u₀ u k =
      !![1, 0; 1 / (k * S.warping u), -(S.radialPotential u₀ u) / k ^ 2] := by rfl
@[simp, grind =] theorem centralFieldJacobian_apply (u₀ u k : ℝ) :
    S.centralFieldJacobian u₀ u k =
      !![1, 0; 1 / (k * S.warping u), -(S.radialPotential u₀ u) / k ^ 2] := by rfl

/-- **Existence and uniqueness of the ray connecting `(u₀, v₀)` to `(u₁, v₁)` in the central
field (Lemma 5.4, part 1).** -/
theorem existsUnique_centralFieldParam_eq {u₀ v₀ u₁ v₁ : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hB : (u₁, v₁) ∈ S.centralFieldDomain u₀ v₀) :
    ∃! k : ℝ, 0 < k ∧ S.centralFieldParam u₀ v₀ u₁ k = (u₁, v₁) := by
  obtain ⟨hu₁, hu, hv⟩ := S.mem_centralFieldDomain_iff.mp hB
  have hG : 0 < S.radialPotential u₀ u₁ := S.radialDistance_pos hu₀ hu₁ hu
  have hv_pos : 0 < v₁ - v₀ := sub_pos.mpr hv
  refine ⟨S.centralFieldSlope u₀ v₀ u₁ v₁, ⟨div_pos hG hv_pos, ?_⟩, ?_⟩
  · rw [centralFieldParam_apply, centralFieldSlope_apply]
    refine Prod.ext rfl ?_
    dsimp only; field_simp [hG.ne', hv_pos.ne']; ring
  · rintro k ⟨hk_pos, hpeq⟩
    have h2 : v₀ + 1 / k * S.radialPotential u₀ u₁ = v₁ := congrArg Prod.snd hpeq
    rw [centralFieldSlope_apply, eq_comm, div_eq_iff hv_pos.ne']
    have h3 : 1 / k * S.radialPotential u₀ u₁ = v₁ - v₀ := by linarith
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hk_pos.ne'] at h3
    linarith

/-- **Ray parametrization by `S.loxodromeProfile` (Lemma 5.4, part 2).** For
`(u₁, v₁) ∈ S.centralFieldDomain u₀ v₀`, `S.loxodromeProfile u₀ u₁ v₀ v₁` passes through
`(u₀, v₀)` and `(u₁, v₁)`, stays inside `S.centralFieldDomain u₀ v₀` on `(v₀, v₁]`, and solves
the central-field equation with slope `k = S.centralFieldSlope u₀ v₀ u₁ v₁`. -/
theorem loxodromeProfile_mem_centralFieldDomain_on_Ioc {u₀ v₀ u₁ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hB : (u₁, v₁) ∈ S.centralFieldDomain u₀ v₀) :
    let u := S.loxodromeProfile u₀ u₁ v₀ v₁
    let k := S.centralFieldSlope u₀ v₀ u₁ v₁
    u v₀ = u₀ ∧ u v₁ = u₁ ∧
      ∀ v ∈ Ioc v₀ v₁,
        (u v, v) ∈ S.centralFieldDomain u₀ v₀ ∧
          S.centralFieldParam u₀ v₀ (u v) k = (u v, v) := by
  dsimp only
  obtain ⟨hu₁, hu, hv⟩ := S.mem_centralFieldDomain_iff.mp hB
  have hk_pos : 0 < S.centralFieldSlope u₀ v₀ u₁ v₁ :=
    div_pos (S.radialDistance_pos hu₀ hu₁ hu) (sub_pos.mpr hv)
  obtain ⟨-, hdom, -, -, -⟩ := S.loxodromeProfile_mem_admissibleMonotone hu₀ hu₁ hu.le hv
  refine ⟨S.loxodromeProfile_left hu₀ u₁ v₀ v₁, S.loxodromeProfile_right hu₀ hu₁ hv.ne, ?_⟩
  intro v hv_m
  have hv_Icc : v ∈ Icc v₀ v₁ := Ioc_subset_Icc_self hv_m
  have huv_dom : S.loxodromeProfile u₀ u₁ v₀ v₁ v ∈ S.radialDomain := hdom v hv_Icc
  have hpot : S.radialPotential u₀ (S.loxodromeProfile u₀ u₁ v₀ v₁ v) =
      S.centralFieldSlope u₀ v₀ u₁ v₁ * (v - v₀) := by
    rw [S.radialPotential_loxodromeProfile hu₀ hu₁ hu.le hv hv_Icc, centralFieldSlope_apply,
      radialDistance_def]
  have hu_lt : u₀ < S.loxodromeProfile u₀ u₁ v₀ v₁ v := by
    have hG_pos : 0 < S.radialPotential u₀ (S.loxodromeProfile u₀ u₁ v₀ v₁ v) := by
      rw [hpot]; exact mul_pos hk_pos (sub_pos.mpr hv_m.1)
    by_contra hle; push Not at hle
    have hmon := (S.strictMonoOn_radialPotential hu₀).monotoneOn huv_dom hu₀ hle
    rw [S.radialPotential_self] at hmon; linarith
  refine ⟨⟨huv_dom, hu_lt, hv_m.1⟩, ?_⟩
  rw [centralFieldParam_apply, hpot]
  refine Prod.ext rfl ?_
  dsimp only; field_simp [hk_pos.ne']; ring

/-- **Fréchet derivative of `S.centralFieldParam` (Lemma 5.4, part 3).** At any `(u, k)` with
`u₀, u ∈ S.radialDomain` and `k ≠ 0`, `fun p ↦ S.centralFieldParam u₀ v₀ p.1 p.2` is Fréchet
differentiable with derivative represented by `S.centralFieldJacobian u₀ u k`. -/
theorem hasFDerivAt_centralFieldParam {u₀ v₀ u k : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu : u ∈ S.radialDomain) (hk : k ≠ 0) :
    let M := S.centralFieldJacobian u₀ u k
    HasFDerivAt (fun p : ℝ × ℝ ↦ S.centralFieldParam u₀ v₀ p.1 p.2)
      ((M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (u, k) := by
  dsimp only
  have hF : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, k) :=
    hasFDerivAt_fst
  have hG : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, k) :=
    hasFDerivAt_snd
  have hinv := (hasFDerivAt_inv hk).comp (u, k) hG
  have hpot := (S.hasDerivAt_radialPotential hu₀ hu).hasFDerivAt.comp (u, k) hF
  have hsnd := (hasFDerivAt_const v₀ (u, k)).add (hinv.mul hpot)
  refine ((hF.prodMk hsnd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by simp [centralFieldParam_apply, one_div])).congr_fderiv
    ?_
  ext
  · simp
  · simp [div_eq_mul_inv]; ring
  · simp
  · simp [div_eq_mul_inv]

/-- Closed-form Jacobian determinant
$\det \frac{\partial (u, v)}{\partial (u, k)} = -\frac{G(u)}{k^2}$. -/
theorem det_centralFieldJacobian (u₀ u k : ℝ) :
    (S.centralFieldJacobian u₀ u k).det = -(S.radialPotential u₀ u) / k ^ 2 := by
  rw [centralFieldJacobian_apply, Matrix.det_fin_two]; simp

/-- Strict negativity (hence non-vanishing) of the Jacobian determinant on the central field
domain (`u₀ < u`, `k ≠ 0`). -/
theorem det_centralFieldJacobian_neg {u₀ u k : ℝ} (hu₀ : u₀ ∈ S.radialDomain)
    (hu : u ∈ S.radialDomain) (hult : u₀ < u) (hk : k ≠ 0) :
    (S.centralFieldJacobian u₀ u k).det < 0 := by
  rw [S.det_centralFieldJacobian, neg_div, neg_lt_zero]
  exact div_pos (S.radialDistance_pos hu₀ hu hult) (sq_pos_of_ne_zero hk)

/-- **Global smooth diffeomorphism of the central field (Lemma 5.4, part 4).**
The coordinate map `(u, k) ↦ (u, v₀ + (1 / k) G(u))` and slope map
`(u, v) ↦ (u, G(u) / (v - v₀))` are mutual `ContDiffOn ℝ ∞` inverses between
`{p : ℝ × ℝ | p.1 ∈ S.radialDomain ∧ u₀ < p.1 ∧ 0 < p.2}` and `S.centralFieldDomain u₀ v₀`. -/
theorem centralFieldParam_contDiffOn_equiv {u₀ v₀ : ℝ} (hu₀ : u₀ ∈ S.radialDomain) :
    let U := {p : ℝ × ℝ | p.1 ∈ S.radialDomain ∧ u₀ < p.1 ∧ 0 < p.2}
    let D := S.centralFieldDomain u₀ v₀
    let Φ := fun p : ℝ × ℝ ↦ S.centralFieldParam u₀ v₀ p.1 p.2
    let Ψ := fun p : ℝ × ℝ ↦ (p.1, S.centralFieldSlope u₀ v₀ p.1 p.2)
    MapsTo Φ U D ∧ MapsTo Ψ D U ∧ LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ D ∧
      ContDiffOn ℝ ∞ Φ U ∧ ContDiffOn ℝ ∞ Ψ D := by
  dsimp only
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩
  · have hG : 0 < S.radialPotential u₀ p.1 := S.radialDistance_pos hu₀ hp.1 hp.2.1
    refine ⟨hp.1, hp.2.1, ?_⟩
    dsimp only
    rw [centralFieldParam_apply]
    linarith [mul_pos (one_div_pos.mpr hp.2.2) hG]
  · have hG : 0 < S.radialPotential u₀ p.1 := S.radialDistance_pos hu₀ hp.1 hp.2.1
    exact ⟨hp.1, hp.2.1, div_pos hG (sub_pos.mpr hp.2.2)⟩
  · have hG : 0 < S.radialPotential u₀ p.1 := S.radialDistance_pos hu₀ hp.1 hp.2.1
    refine Prod.ext rfl ?_
    dsimp only
    rw [centralFieldParam_apply, centralFieldSlope_apply]
    field_simp [hG.ne', hp.2.2.ne']; ring
  · have hG : 0 < S.radialPotential u₀ p.1 := S.radialDistance_pos hu₀ hp.1 hp.2.1
    have hdv : 0 < p.2 - v₀ := sub_pos.mpr hp.2.2
    refine Prod.ext rfl ?_
    dsimp only
    rw [centralFieldParam_apply, centralFieldSlope_apply]
    field_simp [hG.ne', hdv.ne']; ring
  · have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1)
        {p : ℝ × ℝ | p.1 ∈ S.radialDomain ∧ u₀ < p.1 ∧ 0 < p.2} := contDiff_fst.contDiffOn
    have hpot : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ S.radialPotential u₀ p.1)
        {p : ℝ × ℝ | p.1 ∈ S.radialDomain ∧ u₀ < p.1 ∧ 0 < p.2} :=
      (S.contDiffOn_radialPotential hu₀).comp h1 fun _ hp ↦ hp.1
    have hinv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (1 : ℝ) / p.2)
        {p : ℝ × ℝ | p.1 ∈ S.radialDomain ∧ u₀ < p.1 ∧ 0 < p.2} :=
      contDiffOn_const.div contDiff_snd.contDiffOn fun _ hp ↦ hp.2.2.ne'
    exact h1.prodMk (contDiffOn_const.add (hinv.mul hpot))
  · have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) (S.centralFieldDomain u₀ v₀) :=
      contDiff_fst.contDiffOn
    have hpot : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ S.radialPotential u₀ p.1)
        (S.centralFieldDomain u₀ v₀) :=
      (S.contDiffOn_radialPotential hu₀).comp h1 fun _ hp ↦ hp.1
    have hdv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 - v₀) (S.centralFieldDomain u₀ v₀) :=
      (contDiff_snd.sub contDiff_const).contDiffOn
    exact h1.prodMk (hpot.div hdv fun _ hp ↦ (sub_pos.mpr hp.2.2).ne')

/-- **Central-field excess integral identity.** For any piecewise-`C¹` profile `w` on
`[v_a, v_b]` (`v_a ≤ v_b`) whose graph stays inside `S.centralFieldDomain u₀ v₀`,
`S.resistance w v_a v_b` minus the boundary Hilbert-invariant difference equals the integral of
`potentialExcess (S.centralFieldSlope u₀ v₀ (w v) v) (deriv (S.radialPotential u₀ ∘ w) v)`. -/
theorem centralField_excess_integral_eq {w : ℝ → ℝ} {u₀ v₀ v_a v_b : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hva_b : v_a ≤ v_b) (hw : TauCeti.IsPiecewiseC1On w v_a v_b)
    (hfield : ∀ v ∈ Icc v_a v_b, (w v, v) ∈ S.centralFieldDomain u₀ v₀) :
    S.resistance w v_a v_b -
        (hjValue v₀ v_b (S.radialPotential u₀ (w v_b)) -
          hjValue v₀ v_a (S.radialPotential u₀ (w v_a))) =
      ∫ v in v_a..v_b,
        potentialExcess (S.centralFieldSlope u₀ v₀ (w v) v)
          (deriv (S.radialPotential u₀ ∘ w) v) := by
  have hdom : ∀ v ∈ Icc v_a v_b, w v ∈ S.radialDomain := fun v hv ↦ (hfield v hv).1
  let y : ℝ → ℝ := S.radialPotential u₀ ∘ w
  have hy_pw : TauCeti.IsPiecewiseC1On y v_a v_b :=
    S.isPiecewiseC1On_radialPotential_comp hva_b hw hu₀ hdom
  let H : ℝ → ℝ := fun v ↦ hjValue v₀ v (y v)
  have hH_pw : TauCeti.IsPiecewiseC1On H v_a v_b := by
    have hγ₁ : TauCeti.IsPiecewiseC1On (fun v : ℝ ↦ (v, (0 : ℝ))) v_a v_b :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_id.prodMk contDiff_const).contDiffOn
    have hγ₂ : TauCeti.IsPiecewiseC1On (fun v : ℝ ↦ ((0 : ℝ), y v)) v_a v_b :=
      (contDiff_const.prodMk contDiff_id).contDiffOn.comp_isPiecewiseC1On hy_pw (mapsTo_univ _ _)
    have hγ : TauCeti.IsPiecewiseC1On (fun v : ℝ ↦ (v, y v)) v_a v_b := by
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using hγ₁.add hγ₂
    let W : Set (ℝ × ℝ) := {q | v₀ < q.1}
    have hφ_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ hjValue v₀ q.1 q.2) W := by
      have hnum : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 - v₀) ^ 3) W :=
        ((contDiff_fst.sub contDiff_const).pow 3).contDiffOn
      have hden : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 - v₀) ^ 2 + q.2 ^ 2) W :=
        (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2)).contDiffOn
      exact hnum.div hden fun q hq ↦
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_pos.mpr hq).ne') (sq_nonneg _)).ne'
    exact hφ_cd.comp_isPiecewiseC1On hγ fun v hv ↦ by
      rw [uIcc_of_le hva_b] at hv; exact (hfield v hv).2.2
  have hH_ftc : ∫ v in v_a..v_b, deriv H v =
      hjValue v₀ v_b (S.radialPotential u₀ (w v_b)) -
        hjValue v₀ v_a (S.radialPotential u₀ (w v_a)) :=
    IsPiecewiseC1On.integral_deriv_eq_sub hva_b hH_pw
  have hw_res : S.resistance w v_a v_b = ∫ v in v_a..v_b, potentialIntegrand (deriv y v) := by
    simpa only [potentialIntegrand_apply] using
      S.resistance_eq_potential_integral hva_b hw hu₀ hdom
  have hint_pot := GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hy_pw
  rw [hw_res, ← hH_ftc, ← intervalIntegral.integral_sub hint_pot hH_pw.intervalIntegrable_deriv]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hva_b, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  obtain ⟨p, hp⟩ := hy_pw.exists_finset_differentiableAt
  rw [min_eq_left hva_b, max_eq_right hva_b] at hp
  have hnull : volume (({v_b} ∪ (p : Set ℝ)) : Set ℝ) = 0 :=
    ((Set.finite_singleton v_b).union p.finite_toSet).measure_zero volume
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hnull) fun v hv_n hm ↦ ?_
  have hv_oo : v ∈ Ioo v_a v_b := ⟨hm.1, lt_of_le_of_ne hm.2 fun h ↦ hv_n (Or.inl (by simp [h]))⟩
  have hy_diff : DifferentiableAt ℝ y v := hp v ⟨hv_oo, fun hmem ↦ hv_n (Or.inr hmem)⟩
  have hv_ne : v ≠ v₀ := (hfield v (Ioo_subset_Icc_self hv_oo)).2.2.ne'
  have hdH := (centralField_hilbertInvariant_exact hv_ne hy_diff.hasDerivAt).deriv
  rw [hdH, potentialIntegrand_apply, potentialExcess_apply, centralFieldSlope_apply]
  have hy_eq : y v / (v - v₀) = S.radialPotential u₀ (w v) / (v - v₀) := rfl
  rw [← hy_eq]; ring

end CentralField

/-! ### Weak local minimizer sufficiency (Theorem 5.5) -/

section WeakLocalMinSufficiency

variable (S : GeodesicSurface)

private lemma exists_compact_domain_nbhd {u : ℝ → ℝ} {v_a v_b : ℝ} (hv : v_a ≤ v_b)
    (hu_cont : ContinuousOn u (Icc v_a v_b)) (hdom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain) :
    ∃ r > 0, ∃ m M : ℝ, (∀ v ∈ Icc v_a v_b, u v ∈ Icc m M) ∧
      Icc (m - r) (M + r) ⊆ S.radialDomain := by
  have hne : (Icc v_a v_b).Nonempty := ⟨v_a, left_mem_Icc.mpr hv⟩
  obtain ⟨vm, hvm, hm⟩ := isCompact_Icc.exists_isMinOn hne hu_cont
  obtain ⟨vM, hvM, hM⟩ := isCompact_Icc.exists_isMaxOn hne hu_cont
  obtain ⟨rm, hrm, hbm⟩ := Metric.isOpen_iff.mp S.isOpen_radialDomain (u vm) (hdom vm hvm)
  obtain ⟨rM, hrM, hbM⟩ := Metric.isOpen_iff.mp S.isOpen_radialDomain (u vM) (hdom vM hvM)
  let r : ℝ := min rm rM / 2; have hr : 0 < r := half_pos (lt_min hrm hrM)
  have hr_rm : r ≤ rm / 2 := div_le_div_of_nonneg_right (min_le_left rm rM) zero_le_two
  have hr_rM : r ≤ rM / 2 := div_le_div_of_nonneg_right (min_le_right rm rM) zero_le_two
  have hm_in : u vm - r ∈ S.radialDomain := hbm <| by
    rw [Metric.mem_ball, Real.dist_eq, show u vm - r - u vm = -r by ring, abs_neg, abs_of_pos hr]
    linarith
  have hM_in : u vM + r ∈ S.radialDomain := hbM <| by
    rw [Metric.mem_ball, Real.dist_eq, show u vM + r - u vM = r by ring, abs_of_pos hr]
    linarith
  have hmM : u vm ≤ u vM := hm hvM
  refine ⟨r, hr, u vm, u vM, fun v hv_m ↦ ⟨hm hv_m, hM hv_m⟩, ?_⟩
  rw [← segment_eq_Icc (by linarith)]
  exact S.convex_radialDomain.segment_subset hm_in hM_in

private lemma exists_loxodrome_weak_potential_nbhd {u : ℝ → ℝ} {u₀ v_a v_b k η : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hv : v_a < v_b) (hu : ContDiffOn ℝ 1 u (Icc v_a v_b))
    (hdom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v))
    (hη : 0 < η) :
    ∃ δ > 0, ∀ w : ℝ → ℝ,
      (∀ v ∈ Icc v_a v_b, |w v - u v| < δ) →
      (∀ v ∈ Icc v_a v_b, |S.radialPotential u₀ (w v) - S.radialPotential u₀ (u v)| < η) ∧
      (∀ v ∈ Ioo v_a v_b, DifferentiableAt ℝ w v →
        |deriv w v - deriv u v| < δ → |deriv (S.radialPotential u₀ ∘ w) v - k| < η) := by
  obtain ⟨r, hr, m, M, hu_Icc, hK_sub⟩ := S.exists_compact_domain_nbhd hv.le hu.continuousOn hdom
  let K : Set ℝ := Icc (m - r) (M + r)
  have hK_ne : K.Nonempty := ⟨u v_a, by
    have h0 := hu_Icc v_a ⟨le_rfl, hv.le⟩; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩⟩
  have hf_c : ContinuousOn S.warping K := S.contDiffOn_warping.continuousOn.mono hK_sub
  obtain ⟨x_m, hx_m, hf_min⟩ := isCompact_Icc.exists_isMinOn hK_ne hf_c
  let mf : ℝ := S.warping x_m
  have hmf : 0 < mf := S.warping_pos x_m (hK_sub hx_m)
  obtain ⟨η₁, hη₁, huc_f⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_c)
    (mf * η / (2 * (|k| + 1))) (by positivity)
  have hpot_c : ContinuousOn (S.radialPotential u₀) K :=
    (S.contDiffOn_radialPotential hu₀).continuousOn.mono hK_sub
  obtain ⟨η₂, hη₂, huc_p⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hpot_c) η hη
  let δ : ℝ := min (min r η₂) (min η₁ (mf * η / 2))
  refine ⟨δ, lt_min (lt_min hr hη₂) (lt_min hη₁ (by positivity)), fun w hC0 ↦ ?_⟩
  have hw_K : ∀ v ∈ Icc v_a v_b, w v ∈ K := fun v hm ↦ by
    have h0 := hu_Icc v hm
    have hd := abs_lt.mp ((hC0 v hm).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨by linarith [h0.1, hd.1], by linarith [h0.2, hd.2]⟩
  have hu_K : ∀ v ∈ Icc v_a v_b, u v ∈ K := fun v hm ↦ by
    have h0 := hu_Icc v hm; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  refine ⟨fun v hm ↦ ?_, fun v hv_oo hw_diff hdw ↦ ?_⟩
  · rw [← Real.dist_eq]
    exact huc_p (w v) (hw_K v hm) (u v) (hu_K v hm)
      ((hC0 v hm).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  · have hm : v ∈ Icc v_a v_b := Ioo_subset_Icc_self hv_oo
    have hw_dom : w v ∈ S.radialDomain := hK_sub (hw_K v hm)
    have hfw_ge : mf ≤ S.warping (w v) := hf_min (hw_K v hm)
    have hdu : deriv u v = k * S.warping (u v) := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hv_oo.1 hv_oo.2), hk v hm]
    have hdy : deriv (S.radialPotential u₀ ∘ w) v - k =
        ((deriv w v - deriv u v) + k * (S.warping (u v) - S.warping (w v))) /
          S.warping (w v) := by
      rw [S.deriv_radialPotential_comp hu₀ hw_dom hw_diff, hdu]
      field_simp [(S.warping_pos _ hw_dom).ne']; ring
    have h1 : |deriv w v - deriv u v| < mf * η / 2 :=
      hdw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hfw_diff : |S.warping (u v) - S.warping (w v)| < mf * η / (2 * (|k| + 1)) := by
      rw [← Real.dist_eq]
      exact huc_f (u v) (hu_K v hm) (w v) (hw_K v hm) (by
        rw [Real.dist_eq, abs_sub_comm]
        exact (hC0 v hm).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hk_le : |k| * (mf * η / (2 * (|k| + 1))) ≤ mf * η / 2 := by
      have hpos : 0 < |k| + 1 := by positivity
      calc |k| * (mf * η / (2 * (|k| + 1)))
          = (|k| / (|k| + 1)) * (mf * η / 2) := by field_simp [hpos.ne']
        _ ≤ 1 * (mf * η / 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr (by linarith)) (by positivity)
        _ = mf * η / 2 := one_mul _
    have h2 : |k * (S.warping (u v) - S.warping (w v))| ≤ mf * η / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hfw_diff.le (abs_nonneg _)).trans hk_le
    have hnum : |(deriv w v - deriv u v) + k * (S.warping (u v) - S.warping (w v))| < mf * η := by
      linarith [abs_add_le (deriv w v - deriv u v) (k * (S.warping (u v) - S.warping (w v)))]
    rw [hdy, abs_div, abs_of_pos (S.warping_pos _ hw_dom)]
    calc |(deriv w v - deriv u v) + k * (S.warping (u v) - S.warping (w v))| / S.warping (w v)
        < (mf * η) / S.warping (w v) := div_lt_div_of_pos_right hnum (S.warping_pos _ hw_dom)
      _ ≤ (mf * η) / mf := div_le_div_of_nonneg_left (by positivity) hmf hfw_ge
      _ = η := mul_div_cancel_left₀ η hmf.ne'

private lemma loxodrome_potential_eq_affine {u : ℝ → ℝ} {v_a v_b k : ℝ} (hv : v_a < v_b)
    (hu : ContDiffOn ℝ 1 u (Icc v_a v_b)) (hdom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v)) :
    let u₀ := u v_a
    ∀ v ∈ Icc v_a v_b, S.radialPotential u₀ (u v) = k * (v - v_a) := by
  dsimp only
  let u₀ := u v_a; have hu₀ : u₀ ∈ S.radialDomain := hdom v_a ⟨le_rfl, hv.le⟩
  have hy_pw := S.isPiecewiseC1On_radialPotential_comp hv.le
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le])) hu₀ hdom
  have hae : ∀ᵐ v ∂volume.restrict (Icc v_a v_b), deriv (S.radialPotential u₀ ∘ u) v = k := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hnull : volume ({v_a, v_b} : Set ℝ) = 0 :=
      (Set.Finite.insert v_a (Set.finite_singleton v_b)).measure_zero volume
    refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hnull) fun v hv_n hm ↦ ?_
    have hv_oo : v ∈ Ioo v_a v_b :=
      ⟨lt_of_le_of_ne hm.1 fun h ↦ hv_n (Or.inl h.symm),
        lt_of_le_of_ne hm.2 fun h ↦ hv_n (Or.inr h)⟩
    have hd := (hu.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hv_oo.1 hv_oo.2)
    rw [S.deriv_radialPotential_comp hu₀ (hdom v hm) hd,
      ← derivWithin_of_mem_nhds (Icc_mem_nhds hv_oo.1 hv_oo.2), hk v hm,
      mul_div_cancel_right₀ _ (S.warping_ne_zero (hdom v hm))]
  have haff := IsPiecewiseC1On.eq_affine_of_ae_deriv_eq_const hv.le hy_pw hae
  intro v hv_m; have hv' := haff v hv_m
  simp only [Function.comp_apply, u₀, S.radialPotential_self, zero_add] at hv'
  exact hv'

private lemma eq_loxodrome_of_ae_potential_deriv {u w : ℝ → ℝ} {u₀ v_a v_b k : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hv : v_a < v_b) (hu : ContDiffOn ℝ 1 u (Icc v_a v_b))
    (hu_dom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v))
    (hw : TauCeti.IsPiecewiseC1On w v_a v_b) (hw_dom : ∀ v ∈ Icc v_a v_b, w v ∈ S.radialDomain)
    (hw0 : w v_a = u v_a)
    (hae : ∀ᵐ v ∂volume.restrict (Icc v_a v_b), deriv (S.radialPotential u₀ ∘ w) v = k) :
    EqOn w u (Icc v_a v_b) := by
  have hy_w_pw := S.isPiecewiseC1On_radialPotential_comp hv.le hw hu₀ hw_dom
  have haff_w := IsPiecewiseC1On.eq_affine_of_ae_deriv_eq_const hv.le hy_w_pw hae
  have haff_u := S.loxodrome_potential_eq_affine hv hu hu_dom hk
  have hua : u v_a ∈ S.radialDomain := hu_dom v_a ⟨le_rfl, hv.le⟩
  intro v hm
  have hsub : S.radialPotential u₀ (w v) - S.radialPotential u₀ (w v_a) =
      S.radialPotential (u v_a) (u v) := by
    have h1 := haff_w v hm; simp only [Function.comp_apply] at h1
    linarith [haff_u v hm]
  rw [hw0, S.radialPotential_sub hu₀ hua (hw_dom v hm)] at hsub
  exact (S.strictMonoOn_radialPotential hua).injOn (hw_dom v hm) (hu_dom v hm) hsub

/-- **Exact Weierstrass excess integral along any constant-slope loxodrome.** For any `C¹`
loxodrome `u` on `[v_a, v_b]` (`v_a < v_b`) with `u'(v) = k f(u(v))` and any piecewise-`C¹`
competitor `w` with matching endpoints,
`S.resistance w v_a v_b - S.resistance u v_a v_b =
  ∫ v in v_a..v_b, potentialExcess k (deriv (S.radialPotential (u v_a) ∘ w) v)`. -/
theorem resistance_sub_loxodrome_eq_integral_excess {u w : ℝ → ℝ} {v_a v_b k : ℝ}
    (hv : v_a < v_b) (hu : ContDiffOn ℝ 1 u (Icc v_a v_b))
    (hu_dom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v))
    (hw : TauCeti.IsPiecewiseC1On w v_a v_b) (hw_dom : ∀ v ∈ Icc v_a v_b, w v ∈ S.radialDomain)
    (hw0 : w v_a = u v_a) (hw1 : w v_b = u v_b) :
    S.resistance w v_a v_b - S.resistance u v_a v_b =
      ∫ v in v_a..v_b, potentialExcess k (deriv (S.radialPotential (u v_a) ∘ w) v) := by
  let u₀ := u v_a; have hu₀ : u₀ ∈ S.radialDomain := hu_dom v_a ⟨le_rfl, hv.le⟩
  let y := S.radialPotential u₀ ∘ w
  have hy_pw := S.isPiecewiseC1On_radialPotential_comp hv.le hw hu₀ hw_dom
  have hu_res := S.resistance_of_const_slope hv.le hu hu_dom hk
  have hw_res : S.resistance w v_a v_b = ∫ v in v_a..v_b, potentialIntegrand (deriv y v) := by
    simpa only [potentialIntegrand_apply] using
      S.resistance_eq_potential_integral hv.le hw hu₀ hw_dom
  have hy_ftc : ∫ v in v_a..v_b, deriv y v = k * (v_b - v_a) := by
    rw [IsPiecewiseC1On.integral_deriv_eq_sub hv.le hy_pw]
    simp only [Function.comp_apply, hw0, hw1, u₀, S.radialPotential_self, sub_zero]
    exact S.loxodrome_potential_eq_affine hv hu hu_dom hk v_b ⟨hv.le, le_rfl⟩
  let c : ℝ := -2 * k / (1 + k ^ 2) ^ 2
  have hint_lin : IntervalIntegrable (fun v ↦ 1 / (1 + k ^ 2) + (deriv y v - k) * c)
      volume v_a v_b :=
    intervalIntegrable_const.add
      ((hy_pw.intervalIntegrable_deriv.sub intervalIntegrable_const).mul_const c)
  have hlin_val : ∫ v in v_a..v_b, (1 / (1 + k ^ 2) + (deriv y v - k) * c) =
      S.resistance u v_a v_b := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hy_pw.intervalIntegrable_deriv.sub intervalIntegrable_const).mul_const c),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub hy_pw.intervalIntegrable_deriv intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, hy_ftc, smul_eq_mul,
      smul_eq_mul, hu_res]
    ring
  rw [hw_res, ← hlin_val, ← intervalIntegral.integral_sub
    (GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hy_pw) hint_lin]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [potentialIntegrand_apply, potentialExcess_apply]; dsimp only [c]; ring

private lemma ae_Ioc_potentialExcess_of_pw {u w q : ℝ → ℝ} {u₀ v_a v_b k δ₀ : ℝ}
    (hv : v_a < v_b) (hu : ContDiffOn ℝ 1 u (Icc v_a v_b))
    (hw : TauCeti.IsPiecewiseC1On w v_a v_b) (h3k2 : 1 < 3 * k ^ 2)
    (hq : ∀ v ∈ Ioo v_a v_b, |q v - k| < (3 * k ^ 2 - 1) / (6 * |k|))
    (hdy : ∀ v ∈ Ioo v_a v_b, DifferentiableAt ℝ w v → |deriv w v - deriv u v| < δ₀ →
      |deriv (S.radialPotential u₀ ∘ w) v - k| < (3 * k ^ 2 - 1) / (6 * |k|))
    (hC1 : ∀ v ∈ Ioo v_a v_b, DifferentiableAt ℝ w v → DifferentiableAt ℝ u v →
      |deriv w v - deriv u v| < δ₀) :
    ∀ᵐ v ∂volume.restrict (Ioc v_a v_b),
      v ∈ Ioo v_a v_b ∧ DifferentiableAt ℝ w v ∧
        0 ≤ potentialExcess (q v) (deriv (S.radialPotential u₀ ∘ w) v) ∧
        (potentialExcess (q v) (deriv (S.radialPotential u₀ ∘ w) v) = 0 →
          q v = deriv (S.radialPotential u₀ ∘ w) v) := by
  obtain ⟨p, hp⟩ := hw.exists_finset_differentiableAt
  rw [min_eq_left hv.le, max_eq_right hv.le] at hp
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnull : volume (({v_b} ∪ (p : Set ℝ)) : Set ℝ) = 0 :=
    ((Set.finite_singleton v_b).union p.finite_toSet).measure_zero volume
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hnull) fun v hv_n hm ↦ ?_
  have hv_oo : v ∈ Ioo v_a v_b :=
    ⟨hm.1, lt_of_le_of_ne hm.2 fun h ↦ hv_n (Or.inl (by simp [h]))⟩
  have hw_d := hp v ⟨hv_oo, fun hmem ↦ hv_n (Or.inr hmem)⟩
  have hu_d := (hu.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hv_oo.1 hv_oo.2)
  have hex := potentialExcess_nonneg_of_near h3k2 (hq v hv_oo)
    (hdy v hv_oo hw_d (hC1 v hv_oo hw_d hu_d))
  exact ⟨hv_oo, hw_d, hex.1, hex.2.mp⟩

/-- **Strict piecewise weak local sufficiency for Legendre-strict loxodromes.** Any `C¹`
loxodrome `u` on `[v_a, v_b]` (`v_a < v_b`) satisfying `(S.warping (u v))^2 < 3 * (u'(v))^2`
is a strict piecewise weak local minimizer of `S.resistance` on `[v_a, v_b]`. -/
theorem loxodrome_isStrictPiecewiseWeakLocalMinOn {u : ℝ → ℝ} {v_a v_b k : ℝ}
    (hv : v_a < v_b) (hu : ContDiffOn ℝ 1 u (Icc v_a v_b))
    (hu_dom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v))
    (hleg : ∀ v ∈ Icc v_a v_b, (S.warping (u v)) ^ 2 < 3 * (derivWithin u (Icc v_a v_b) v) ^ 2) :
    S.IsStrictPiecewiseWeakLocalMinOn u v_a v_b := by
  let u₀ := u v_a; have hu₀ : u₀ ∈ S.radialDomain := hu_dom v_a ⟨le_rfl, hv.le⟩
  have h3k2 : 1 < 3 * k ^ 2 := by
    have ha := hleg v_a ⟨le_rfl, hv.le⟩
    rw [hk v_a ⟨le_rfl, hv.le⟩, mul_pow] at ha
    nlinarith [S.warping_sq_pos hu₀]
  have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0] at h3k2; norm_num at h3k2
  let η : ℝ := (3 * k ^ 2 - 1) / (6 * |k|)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨δ, hδ, hnbhd⟩ := S.exists_loxodrome_weak_potential_nbhd hu₀ hv hu hu_dom hk hη
  refine S.isStrictPiecewiseWeakLocalMinOn_iff.mpr
    ⟨δ, hδ, fun w hw hw_dom hw0 hw1 hC0 hC1 hne ↦ ?_⟩
  let y := S.radialPotential u₀ ∘ w
  have hy_pw := S.isPiecewiseC1On_radialPotential_comp hv.le hw hu₀ hw_dom
  let φ : ℝ → ℝ := fun v ↦ potentialExcess k (deriv y v)
  have hint_φ : IntegrableOn φ (Ioc v_a v_b) volume := by
    let c : ℝ := -2 * k / (1 + k ^ 2) ^ 2
    have hφ_eq : φ = fun v ↦
        potentialIntegrand (deriv y v) - (1 / (1 + k ^ 2) + (deriv y v - k) * c) :=
      funext fun v ↦ by
        dsimp only [φ, c]; rw [potentialIntegrand_apply, potentialExcess_apply]; ring
    rw [← uIoc_of_le hv.le, ← intervalIntegrable_iff, hφ_eq]
    exact (GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hy_pw).sub
      (intervalIntegrable_const.add
        ((hy_pw.intervalIntegrable_deriv.sub intervalIntegrable_const).mul_const c))
  have hae_all := S.ae_Ioc_potentialExcess_of_pw (q := fun _ ↦ k) hv hu hw h3k2
    (fun _ _ ↦ by simpa [sub_self, abs_zero] using hη) (hnbhd w hC0).2 hC1
  have hae_nonneg : ∀ᵐ v ∂volume.restrict (Ioc v_a v_b), 0 ≤ φ v :=
    hae_all.mono fun _ h ↦ h.2.2.1
  have hdiff_eq := S.resistance_sub_loxodrome_eq_integral_excess hv hu hu_dom hk hw hw_dom hw0 hw1
  have hle : 0 ≤ S.resistance w v_a v_b - S.resistance u v_a v_b := by
    rw [hdiff_eq, intervalIntegral.integral_of_le hv.le]
    exact integral_nonneg_of_ae hae_nonneg
  rcases hle.eq_or_lt with hzero | hpos
  · exfalso; rw [← hzero, intervalIntegral.integral_of_le hv.le] at hdiff_eq
    have hae_zero : ∀ᵐ v ∂volume.restrict (Ioc v_a v_b), φ v = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_φ).mp hdiff_eq.symm
    have hae_eq : ∀ᵐ v ∂volume.restrict (Icc v_a v_b), deriv y v = k := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (hae_zero.and hae_all).mono fun _ ⟨h1, h2⟩ ↦ (h2.2.2.2 h1).symm
    exact hne (S.eq_loxodrome_of_ae_potential_deriv hu₀ hv hu hu_dom hk hw hw_dom hw0 hae_eq)
  · linarith

/-- **Strict `C¹` weak local sufficiency for Legendre-strict loxodromes.** Any `C¹` loxodrome `u`
on `[v_a, v_b]` (`v_a < v_b`) satisfying `(S.warping (u v))^2 < 3 * (u'(v))^2` is both a strict
weak local minimizer and a weak local minimizer of `S.resistance` on `[v_a, v_b]`. -/
theorem loxodrome_isStrictWeakLocalMinOn {u : ℝ → ℝ} {v_a v_b k : ℝ}
    (hv : v_a < v_b) (hu : ContDiffOn ℝ 1 u (Icc v_a v_b))
    (hu_dom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v))
    (hleg : ∀ v ∈ Icc v_a v_b, (S.warping (u v)) ^ 2 < 3 * (derivWithin u (Icc v_a v_b) v) ^ 2) :
    S.IsStrictWeakLocalMinOn u v_a v_b ∧ S.IsWeakLocalMinOn u v_a v_b :=
  let hs := GeodesicSurface.IsStrictPiecewiseWeakLocalMinOn.isStrictWeakLocalMinOn S hv
    (S.loxodrome_isStrictPiecewiseWeakLocalMinOn hv hu hu_dom hk hleg)
  ⟨hs, GeodesicSurface.IsStrictWeakLocalMinOn.isWeakLocalMinOn S hv.le hs⟩

/-- **Theorem 5.5 (`\label{t43}`, central-field sufficiency).** Let `(u_a, v_a)` and
`(u_b, v_b)` lie on a single ray `k > 1 / √3` of the central field `S.centralFieldDomain u₀ v₀`
with `v_a < v_b`. Then the loxodrome `S.loxodromeProfile u_a u_b v_a v_b` connecting `(u_a, v_a)`
to `(u_b, v_b)` satisfies `S.IsStrictPiecewiseWeakLocalMinOn`, `S.IsStrictWeakLocalMinOn`, and
`S.IsWeakLocalMinOn`, proved via the central-field Hilbert invariant excess integral. -/
theorem loxodrome_in_centralField_isWeakLocalMin {u₀ v₀ u_a v_a u_b v_b k : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hA : (u_a, v_a) ∈ S.centralFieldDomain u₀ v₀)
    (hB : (u_b, v_b) ∈ S.centralFieldDomain u₀ v₀) (hv_ab : v_a < v_b)
    (hray_a : S.centralFieldSlope u₀ v₀ u_a v_a = k)
    (hray_b : S.centralFieldSlope u₀ v₀ u_b v_b = k) (hk : 1 / √3 < k) :
    S.IsStrictPiecewiseWeakLocalMinOn (S.loxodromeProfile u_a u_b v_a v_b) v_a v_b ∧
      S.IsStrictWeakLocalMinOn (S.loxodromeProfile u_a u_b v_a v_b) v_a v_b ∧
      S.IsWeakLocalMinOn (S.loxodromeProfile u_a u_b v_a v_b) v_a v_b := by
  obtain ⟨hu_a, hu₀_a, hv₀_a⟩ := S.mem_centralFieldDomain_iff.mp hA
  obtain ⟨hu_b, -, hv₀_b⟩ := S.mem_centralFieldDomain_iff.mp hB
  dsimp only at hu_a hu₀_a hv₀_a hu_b hv₀_b
  have hdv_a : 0 < v_a - v₀ := sub_pos.mpr hv₀_a
  have hdv_b : 0 < v_b - v₀ := sub_pos.mpr hv₀_b
  have hk_pos : 0 < k := lt_trans (by positivity) hk
  have h3k2 : 1 < 3 * k ^ 2 := by
    have hsq : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hk2 : 1 / 3 < k ^ 2 := hsq ▸ pow_lt_pow_left₀ hk (by positivity) two_ne_zero
    linarith
  have hGa : S.radialPotential u₀ u_a = k * (v_a - v₀) := by
    rw [← hray_a, centralFieldSlope_apply, div_mul_cancel₀ _ hdv_a.ne']
  have hGb : S.radialPotential u₀ u_b = k * (v_b - v₀) := by
    rw [← hray_b, centralFieldSlope_apply, div_mul_cancel₀ _ hdv_b.ne']
  have hdist_ab : S.radialDistance u_a u_b = k * (v_b - v_a) := by
    rw [← S.radialPotential_sub hu₀ hu_a hu_b, hGa, hGb]; ring
  have hu_ab : u_a < u_b := by
    have hpot_lt : S.radialPotential u₀ u_a < S.radialPotential u₀ u_b := by
      rw [hGa, hGb]; nlinarith
    by_contra hle; push Not at hle
    exact hpot_lt.not_ge ((S.strictMonoOn_radialPotential hu₀).monotoneOn hu_b hu_a hle)
  let u := S.loxodromeProfile u_a u_b v_a v_b
  have hu_cd1 : ContDiffOn ℝ 1 u (Icc v_a v_b) :=
    (S.contDiffOn_loxodromeProfile hu_a hu_b hu_ab.le hv_ab).of_le (by simp)
  obtain ⟨-, hu_dom, -, hu_left, hu_right⟩ :=
    S.loxodromeProfile_mem_admissibleMonotone hu_a hu_b hu_ab.le hv_ab
  have hs := uniqueDiffOn_Icc hv_ab
  have hk_eq : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v) := by
    intro v hm
    rw [(S.hasDerivAt_loxodromeProfile hu_a hu_b hu_ab.le hv_ab hm).hasDerivWithinAt.derivWithin
      (hs v hm), hdist_ab, mul_div_cancel_right₀ _ (sub_pos.mpr hv_ab).ne']
  have hpot_u : ∀ v ∈ Icc v_a v_b, S.radialPotential u₀ (u v) = k * (v - v₀) := by
    intro v hm
    have h1 := S.radialPotential_sub hu₀ hu_a (hu_dom v hm)
    have h2 := S.radialPotential_loxodromeProfile hu_a hu_b hu_ab.le hv_ab hm
    rw [S.radialDistance_def] at h1
    rw [hdist_ab, mul_div_cancel_right₀ _ (sub_pos.mpr hv_ab).ne'] at h2; linarith
  let η : ℝ := (3 * k ^ 2 - 1) / (6 * |k|)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  let η' : ℝ := min η ((v_a - v₀) * η)
  have hη' : 0 < η' := lt_min hη (mul_pos hdv_a hη)
  obtain ⟨δ₀, hδ₀, hnbhd⟩ :=
    S.exists_loxodrome_weak_potential_nbhd hu₀ hv_ab hu_cd1 hu_dom hk_eq hη'
  let δ : ℝ := min δ₀ ((u_a - u₀) / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos (sub_pos.mpr hu₀_a))
  have hpw_min : S.IsStrictPiecewiseWeakLocalMinOn u v_a v_b := by
    refine S.isStrictPiecewiseWeakLocalMinOn_iff.mpr
      ⟨δ, hδ, fun w hw hw_dom hw0 hw1 hC0 hC1 hne ↦ ?_⟩
    have hC0' : ∀ v ∈ Icc v_a v_b, |w v - u v| < δ₀ := fun v hm ↦
      (hC0 v hm).trans_le (min_le_left _ _)
    have hfield : ∀ v ∈ Icc v_a v_b, (w v, v) ∈ S.centralFieldDomain u₀ v₀ := fun v hm ↦ by
      have hu_ge : u_a ≤ u v := by
        have hsub := S.radialPotential_sub hu₀ hu_a (hu_dom v hm)
        rw [S.radialDistance_def] at hsub
        have hpot_ge : S.radialPotential u₀ u_a ≤ S.radialPotential u₀ (u v) := by
          rw [hGa, hpot_u v hm]; nlinarith [hm.1]
        by_contra hlt; push Not at hlt
        exact hpot_ge.not_gt (S.strictMonoOn_radialPotential hu₀ (hu_dom v hm) hu_a hlt)
      have hwu := (abs_lt.mp ((hC0 v hm).trans_le (min_le_right _ _))).1
      exact ⟨hw_dom v hm, by linarith, lt_of_lt_of_le hv₀_a hm.1⟩
    have hslope_near : ∀ v ∈ Icc v_a v_b, |S.centralFieldSlope u₀ v₀ (w v) v - k| < η :=
      fun v hm ↦ by
        have hdv : 0 < v - v₀ := sub_pos.mpr (hfield v hm).2.2
        have hpot_diff :
            |S.radialPotential u₀ (w v) - S.radialPotential u₀ (u v)| < (v_a - v₀) * η :=
          ((hnbhd w hC0').1 v hm).trans_le (min_le_right _ _)
        rw [centralFieldSlope_apply,
          show S.radialPotential u₀ (w v) / (v - v₀) - k =
              (S.radialPotential u₀ (w v) - S.radialPotential u₀ (u v)) / (v - v₀) by
            rw [hpot_u v hm]; field_simp [hdv.ne'],
          abs_div, abs_of_pos hdv]
        calc |S.radialPotential u₀ (w v) - S.radialPotential u₀ (u v)| / (v - v₀)
            < ((v_a - v₀) * η) / (v - v₀) := div_lt_div_of_pos_right hpot_diff hdv
          _ ≤ ((v_a - v₀) * η) / (v_a - v₀) :=
              div_le_div_of_nonneg_left (by positivity) hdv_a (sub_le_sub_right hm.1 v₀)
          _ = η := mul_div_cancel_left₀ η hdv_a.ne'
    let y := S.radialPotential u₀ ∘ w
    have hy_pw := S.isPiecewiseC1On_radialPotential_comp hv_ab.le hw hu₀ hw_dom
    have hu_res : S.resistance u v_a v_b =
        hjValue v₀ v_b (S.radialPotential u₀ (w v_b)) -
          hjValue v₀ v_a (S.radialPotential u₀ (w v_a)) := by
      rw [hw0, hw1, show u v_a = u_a from hu_left, show u v_b = u_b from hu_right,
        hjValue_eq_div hv₀_b.ne', hjValue_eq_div hv₀_a.ne',
        hGb, hGa, mul_div_cancel_right₀ _ hdv_b.ne', mul_div_cancel_right₀ _ hdv_a.ne',
        S.resistance_of_const_slope hv_ab.le hu_cd1 hu_dom hk_eq]
      ring
    have hex_eq : S.resistance w v_a v_b - S.resistance u v_a v_b =
        ∫ v in v_a..v_b, potentialExcess (S.centralFieldSlope u₀ v₀ (w v) v) (deriv y v) := by
      rw [hu_res]; exact S.centralField_excess_integral_eq hu₀ hv_ab.le hw hfield
    let φ : ℝ → ℝ := fun v ↦ potentialExcess (S.centralFieldSlope u₀ v₀ (w v) v) (deriv y v)
    let slope : ℝ → ℝ := fun v ↦ S.centralFieldSlope u₀ v₀ (w v) v
    have hq_pw : TauCeti.IsPiecewiseC1On slope v_a v_b := by
      have hdiv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 / (p.2 - v₀)) {p : ℝ × ℝ | v₀ < p.2} :=
        contDiff_fst.contDiffOn.div (contDiff_snd.sub contDiff_const).contDiffOn
          fun p hp ↦ (sub_pos.mpr hp).ne'
      have hγ₁ : TauCeti.IsPiecewiseC1On (fun v : ℝ ↦ (y v, (0 : ℝ))) v_a v_b :=
        (contDiff_id.prodMk contDiff_const).contDiffOn.comp_isPiecewiseC1On hy_pw
          (mapsTo_univ _ _)
      have hγ₂ : TauCeti.IsPiecewiseC1On (fun v : ℝ ↦ ((0 : ℝ), v)) v_a v_b :=
        TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_const.prodMk contDiff_id).contDiffOn
      have hγ : TauCeti.IsPiecewiseC1On (fun v : ℝ ↦ (y v, v)) v_a v_b := by
        simpa only [Prod.mk_add_mk, add_zero, zero_add] using hγ₁.add hγ₂
      exact hdiv.comp_isPiecewiseC1On hγ fun v hv ↦ by
        rw [uIcc_of_le hv_ab.le] at hv; exact lt_of_lt_of_le hv₀_a hv.1
    have hint_φ : IntegrableOn φ (Ioc v_a v_b) volume := by
      have hsc : ContinuousOn slope (Icc v_a v_b) :=
        hq_pw.continuousOn.mono (by rw [uIcc_of_le hv_ab.le])
      have hden1 : ∀ v ∈ Icc v_a v_b, 1 + (slope v) ^ 2 ≠ 0 := fun _ _ ↦ by positivity
      have hden2 : ∀ v ∈ Icc v_a v_b, (1 + (slope v) ^ 2) ^ 2 ≠ 0 := fun _ _ ↦ by positivity
      have hc2 : ContinuousOn (fun v ↦ -2 * slope v / (1 + (slope v) ^ 2) ^ 2) (Icc v_a v_b) :=
        (continuousOn_const.mul hsc).div ((continuousOn_const.add (hsc.pow 2)).pow 2) hden2
      have hc1 : ContinuousOn (fun v ↦ 1 / (1 + (slope v) ^ 2) -
          slope v * (-2 * slope v / (1 + (slope v) ^ 2) ^ 2)) (Icc v_a v_b) :=
        (continuousOn_const.div (continuousOn_const.add (hsc.pow 2)) hden1).sub (hsc.mul hc2)
      have hφ_eq : φ = fun v ↦ potentialIntegrand (deriv y v) -
          ((1 / (1 + (slope v) ^ 2) - slope v * (-2 * slope v / (1 + (slope v) ^ 2) ^ 2)) +
            deriv y v * (-2 * slope v / (1 + (slope v) ^ 2) ^ 2)) :=
        funext fun v ↦ by
          dsimp only [φ, slope]; rw [potentialIntegrand_apply, potentialExcess_apply]; ring
      rw [← uIoc_of_le hv_ab.le, ← intervalIntegrable_iff, hφ_eq]
      have hint_2 : IntervalIntegrable
          (fun v ↦ deriv y v * (-2 * slope v / (1 + (slope v) ^ 2) ^ 2)) volume v_a v_b :=
        hy_pw.intervalIntegrable_deriv.mul_continuousOn (hc2.mono (by rw [uIcc_of_le hv_ab.le]))
      exact (GeodesicSurface.intervalIntegrable_potentialIntegrand_pw hy_pw).sub
        (((hc1.mono (by rw [uIcc_of_le hv_ab.le])).intervalIntegrable).add hint_2)
    have hae_all := S.ae_Ioc_potentialExcess_of_pw (q := slope) hv_ab hu_cd1 hw h3k2
      (fun v hv_oo ↦ hslope_near v (Ioo_subset_Icc_self hv_oo))
      (fun v hv_oo hw_d hdw ↦ ((hnbhd w hC0').2 v hv_oo hw_d hdw).trans_le (min_le_left _ _))
      (fun v hv_oo hw_d hu_d ↦ (hC1 v hv_oo hw_d hu_d).trans_le (min_le_left _ _))
    have hae_nonneg : ∀ᵐ v ∂volume.restrict (Ioc v_a v_b), 0 ≤ φ v :=
      hae_all.mono fun _ h ↦ h.2.2.1
    have hle : 0 ≤ S.resistance w v_a v_b - S.resistance u v_a v_b := by
      rw [hex_eq, intervalIntegral.integral_of_le hv_ab.le]
      exact integral_nonneg_of_ae hae_nonneg
    rcases hle.eq_or_lt with hzero | hpos
    · exfalso; rw [← hzero, intervalIntegral.integral_of_le hv_ab.le] at hex_eq
      have hae_zero : ∀ᵐ v ∂volume.restrict (Ioc v_a v_b), φ v = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_φ).mp hex_eq.symm
      have hae_q0 : ∀ᵐ v ∂volume.restrict (Icc v_a v_b), deriv slope v = 0 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        refine (hae_zero.and hae_all).mono fun v ⟨hφ0, hv_oo, hw_d, _, hq_imp⟩ ↦ ?_
        have hy_d : DifferentiableAt ℝ y v :=
          (S.hasDerivAt_radialPotential hu₀ (hw_dom v (Ioo_subset_Icc_self hv_oo))).comp v
            hw_d.hasDerivAt |>.differentiableAt
        have hdv_ne : v - v₀ ≠ 0 := (lt_trans hv₀_a hv_oo.1 |> sub_pos.mpr).ne'
        have hdq := (hy_d.hasDerivAt.div ((hasDerivAt_id' v).sub_const v₀) hdv_ne).deriv
        change deriv slope v = _ at hdq; rw [hdq]
        have heq' : y v / (v - v₀) = deriv y v := hq_imp hφ0
        rw [← heq']; field_simp [hdv_ne]; ring
      have hq_const := IsPiecewiseC1On.eq_affine_of_ae_deriv_eq_const hv_ab.le hq_pw hae_q0
      have hneq_ae : EqOn w u (Icc v_a v_b) := fun v hv_m ↦ by
        have hqv := hq_const v hv_m
        have hqa : slope v_a = k := by
          dsimp only [slope]
          rw [hw0, show u v_a = u_a from hu_left, centralFieldSlope_apply, hGa]
          field_simp [hdv_a.ne']
        have hdv_ne : v - v₀ ≠ 0 := (lt_of_lt_of_le hv₀_a hv_m.1 |> sub_pos.mpr).ne'
        have hyv : S.radialPotential u₀ (w v) = k * (v - v₀) := by
          rw [hqa, zero_mul, add_zero] at hqv
          dsimp only [slope] at hqv; rw [centralFieldSlope_apply] at hqv
          exact (div_eq_iff hdv_ne).mp hqv
        rw [← hpot_u v hv_m] at hyv
        exact (S.strictMonoOn_radialPotential hu₀).injOn (hw_dom v hv_m) (hu_dom v hv_m) hyv
      exact hne hneq_ae
    · linarith
  have hs_weak := GeodesicSurface.IsStrictPiecewiseWeakLocalMinOn.isStrictWeakLocalMinOn S hv_ab
    hpw_min
  exact ⟨hpw_min, hs_weak, GeodesicSurface.IsStrictWeakLocalMinOn.isWeakLocalMinOn S hv_ab.le
    hs_weak⟩

end WeakLocalMinSufficiency

/-! ### Corollary 5.6 and the `k ≥ 1` erratum -/

section Corollary56

variable (S : GeodesicSurface)

/-- **Failure of strong local minimality for low-slope loxodromes (`0 < k < 1`).** If a `C¹`
loxodrome `u` on `[v_a, v_b]` (`v_a < v_b`) has slope `0 < k < 1`, then replacing an arbitrarily
short initial subsegment with a truncated loxodrome decreases resistance inside any uniform
`C⁰`-neighborhood in `AdmissibleMonotone`, so `¬ S.IsStrongLocalMinOn u v_a v_b`. -/
theorem loxodrome_not_isStrongLocalMinOn_of_lt_one {u : ℝ → ℝ} {v_a v_b k : ℝ}
    (hv : v_a < v_b) (hu : ContDiffOn ℝ 1 u (Icc v_a v_b))
    (hu_dom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v))
    (hk_pos : 0 < k) (hk_lt : k < 1) :
    ¬ S.IsStrongLocalMinOn u v_a v_b := by
  intro hstrong
  obtain ⟨δ, hδ, hmin⟩ := S.isStrongLocalMinOn_iff.mp hstrong
  have hu_pw : TauCeti.IsPiecewiseC1On u v_a v_b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by rwa [uIcc_of_le hv.le])
  have hu_mono : MonotoneOn u (Icc v_a v_b) := by
    refine (IsPiecewiseC1On.monotoneOn_iff_deriv_nonneg hv.le hu_pw).mpr fun v hv_oo _ ↦ ?_
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hv_oo.1 hv_oo.2),
      hk v (Ioo_subset_Icc_self hv_oo)]
    exact mul_nonneg hk_pos.le (S.warping_pos _ (hu_dom v (Ioo_subset_Icc_self hv_oo))).le
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hu.continuousOn v_a ⟨le_rfl, hv.le⟩).eventually (Metric.ball_mem_nhds (u v_a) hδ))
  let v_c : ℝ := min v_b (v_a + r / 2)
  have hv_ac : v_a < v_c := lt_min hv (by linarith)
  have hv_cb : v_c ≤ v_b := min_le_left _ _
  have hvc_mem : v_c ∈ Icc v_a v_b := ⟨hv_ac.le, hv_cb⟩
  have huc_diff : u v_c - u v_a < δ := by
    have hdist : dist (u v_c) (u v_a) < δ :=
      hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv_ac.le)]
        linarith [min_le_right v_b (v_a + r / 2)], hvc_mem⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu_mono ⟨le_rfl, hv.le⟩ hvc_mem hv_ac.le))]
      at hdist
    exact hdist
  let u_a := u v_a; let u_c := u v_c
  have hua : u_a ∈ S.radialDomain := hu_dom v_a ⟨le_rfl, hv.le⟩
  have huc : u_c ∈ S.radialDomain := hu_dom v_c hvc_mem
  have haff : ∀ v ∈ Icc v_a v_b, S.radialPotential u_a (u v) = k * (v - v_a) :=
    S.loxodrome_potential_eq_affine hv hu hu_dom hk
  have hdist_ac : S.radialDistance u_a u_c = k * (v_c - v_a) := by
    rw [S.radialDistance_def]; exact haff v_c hvc_mem
  have hua_c : u_a < u_c := by
    have hpos : S.radialPotential u_a u_a < S.radialPotential u_a u_c := by
      rw [S.radialPotential_self, haff v_c hvc_mem]; exact mul_pos hk_pos (sub_pos.mpr hv_ac)
    by_contra hle; push Not at hle
    exact hpos.not_ge ((S.strictMonoOn_radialPotential hua).monotoneOn huc hua hle)
  have hΔ : S.radialDistance u_a u_c < v_c - v_a := by
    rw [hdist_ac]; exact (mul_lt_iff_lt_one_left (sub_pos.mpr hv_ac)).mpr hk_lt
  let V := v_a + S.radialDistance u_a u_c
  let w₁ := S.truncatedLoxodrome u_a u_c v_a v_c V
  obtain ⟨hw₁_pw, hw₁_dom, hw₁_mono, hw₁_a, hw₁_c⟩ := S.mem_admissibleMonotone_iff.mp
    (S.truncatedLoxodrome_mem_admissibleMonotone hua huc hua_c.le
      (S.optimal_truncatedLoxodrome hua huc hua_c hΔ).1)
  let w : ℝ → ℝ := fun v ↦ if v ≤ v_c then w₁ v else u v
  have hw_pw : TauCeti.IsPiecewiseC1On w v_a v_b :=
    hw₁_pw.if_le
      (hu_pw.mono (by
        rw [uIcc_of_le hv_cb, uIcc_of_le hv.le]; exact Icc_subset_Icc_left hv_ac.le))
      hv_ac.le hv_cb hw₁_c
  have hw_dom : ∀ v ∈ Icc v_a v_b, w v ∈ S.radialDomain := fun v hm ↦ by
    dsimp only [w]; split_ifs with hle
    · exact hw₁_dom v ⟨hm.1, hle⟩
    · exact hu_dom v hm
  have hw_mono : MonotoneOn w (Icc v_a v_b) := by
    intro x hx y hy hxy; dsimp only [w]
    split_ifs with hx_le hy_le hy_le'
    · exact hw₁_mono ⟨hx.1, hx_le⟩ ⟨hy.1, hy_le⟩ hxy
    · exact (hw₁_mono ⟨hx.1, hx_le⟩ ⟨hv_ac.le, le_rfl⟩ hx_le).trans_eq hw₁_c |>.trans
        (hu_mono hvc_mem hy (le_of_not_ge hy_le))
    · exact absurd (hxy.trans hy_le') hx_le
    · exact hu_mono ⟨hv_ac.le.trans (le_of_not_ge hx_le), hx.2⟩
        ⟨hv_ac.le.trans (le_of_not_ge hy_le'), hy.2⟩ hxy
  have hw_mem : w ∈ S.AdmissibleMonotone u_a (u v_b) v_a v_b := by
    refine S.mem_admissibleMonotone_iff.mpr ⟨hw_pw, hw_dom, hw_mono, ?_, ?_⟩
    · dsimp only [w]; rw [ite_eq_left hv_ac.le]; exact hw₁_a
    · dsimp only [w]; split_ifs with hle
      · rw [le_antisymm hle hv_cb]; exact hw₁_c
      · rfl
  have hw_C0 : ∀ v ∈ Icc v_a v_b, |w v - u v| < δ := fun v hm ↦ by
    dsimp only [w]; split_ifs with hle
    · have hw_bounds : u_a ≤ w₁ v ∧ w₁ v ≤ u_c :=
        ⟨hw₁_a ▸ hw₁_mono ⟨le_rfl, hv_ac.le⟩ ⟨hm.1, hle⟩ hm.1,
          hw₁_c ▸ hw₁_mono ⟨hm.1, hle⟩ ⟨hv_ac.le, le_rfl⟩ hle⟩
      have hu_bounds : u_a ≤ u v ∧ u v ≤ u_c :=
        ⟨hu_mono ⟨le_rfl, hv.le⟩ hm hm.1, hu_mono hm hvc_mem hle⟩
      have habs : |w₁ v - u v| ≤ u_c - u_a := abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans_lt huc_diff
    · rw [sub_self, abs_zero]; exact hδ
  have hu_eq_lox : EqOn u (S.loxodromeProfile u_a u_c v_a v_c) (Icc v_a v_c) := fun v hm ↦ by
    have hpot_v : S.radialPotential u_a (u v) =
        S.radialPotential u_a (S.loxodromeProfile u_a u_c v_a v_c v) := by
      rw [haff v ⟨hm.1, hm.2.trans hv_cb⟩,
        S.radialPotential_loxodromeProfile hua huc hua_c.le hv_ac hm, hdist_ac,
        mul_div_cancel_right₀ _ (sub_pos.mpr hv_ac).ne']
    exact (S.strictMonoOn_radialPotential hua).injOn
      (hu_dom v ⟨hm.1, hm.2.trans hv_cb⟩)
      ((S.loxodromeProfile_mem_admissibleMonotone hua huc hua_c.le hv_ac).2.1 v hm) hpot_v
  have hw_res_lt : S.resistance w v_a v_b < S.resistance u v_a v_b := by
    rw [S.resistance_split hw_pw hw_dom hv_ac.le hv_cb,
      S.resistance_split hu_pw hu_dom hv_ac.le hv_cb]
    have heq₁ : EqOn w w₁ (Icc v_a v_c) := fun v hm ↦ by dsimp only [w]; rw [ite_eq_left hm.2]
    have heq₂ : EqOn w u (Icc v_c v_b) := fun v hm ↦ by
      dsimp only [w]; split_ifs with hle
      · rw [le_antisymm hle hm.1]; exact hw₁_c
      · rfl
    rw [S.resistance_congr heq₁ hv_ac.le, S.resistance_congr heq₂ hv_cb,
      S.resistance_congr hu_eq_lox hv_ac.le]
    linarith [(S.loxodromeProfile_not_minimizer_of_lt_amplitude hua huc hua_c hΔ).1]
  exact hw_res_lt.not_ge (hmin w hw_mem hw_C0)

/-- **Corollary 5.6 (`\label{co44}`, positive regime `1 / √3 < k < 1`).** For a `C¹` loxodrome
`u` on `[v_a, v_b]` (`v_a < v_b`) with slope `k` satisfying `1 / √3 < k` and `k < 1` (so both
`f(u)^2 < 3 u'^2` and `0 < u' < f(u)` hold), `u` is a strict weak local minimizer and fails to be
a strong local minimizer. -/
theorem loxodrome_strictWeakMin_not_strongMin_of_lt_one {u : ℝ → ℝ} {v_a v_b k : ℝ}
    (hv : v_a < v_b) (hu : ContDiffOn ℝ 1 u (Icc v_a v_b))
    (hu_dom : ∀ v ∈ Icc v_a v_b, u v ∈ S.radialDomain)
    (hk : ∀ v ∈ Icc v_a v_b, derivWithin u (Icc v_a v_b) v = k * S.warping (u v))
    (hk_low : 1 / √3 < k) (hk_high : k < 1) :
    S.IsStrictWeakLocalMinOn u v_a v_b ∧ ¬ S.IsStrongLocalMinOn u v_a v_b := by
  have hk_pos : 0 < k := lt_trans (by positivity) hk_low
  have hsq : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h3k2 : 1 < 3 * k ^ 2 := by
    have hk2 : 1 / 3 < k ^ 2 := hsq ▸ pow_lt_pow_left₀ hk_low (by positivity) two_ne_zero
    linarith
  have hleg : ∀ v ∈ Icc v_a v_b,
      (S.warping (u v)) ^ 2 < 3 * (derivWithin u (Icc v_a v_b) v) ^ 2 :=
    fun v hm ↦ by
      rw [hk v hm, mul_pow]
      nlinarith [S.warping_sq_pos (hu_dom v hm)]
  exact ⟨(S.loxodrome_isStrictWeakLocalMinOn hv hu hu_dom hk hleg).1,
    S.loxodrome_not_isStrongLocalMinOn_of_lt_one hv hu hu_dom hk hk_pos hk_high⟩

/-- **Refutation of the blanket failure in Corollary 5.6 for `k ≥ 1`.** Whenever
`v₀ < v₁`, `u₀ < u₁` in `S.radialDomain`, and `v₁ - v₀ ≤ S.radialDistance u₀ u₁` (slope `k ≥ 1`),
`S.loxodromeProfile u₀ u₁ v₀ v₁` is a strict weak local minimizer AND a strong local minimizer
(indeed the unique global minimizer in `AdmissibleMonotone`). -/
theorem loxodrome_isStrongLocalMinOn_of_ge_one {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ S.radialDomain) (hu₁ : u₁ ∈ S.radialDomain) (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hΔ : v₁ - v₀ ≤ S.radialDistance u₀ u₁) :
    S.IsStrictWeakLocalMinOn (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ ∧
      S.IsStrongLocalMinOn (S.loxodromeProfile u₀ u₁ v₀ v₁) v₀ v₁ := by
  let u := S.loxodromeProfile u₀ u₁ v₀ v₁
  let k : ℝ := S.radialDistance u₀ u₁ / (v₁ - v₀)
  have hdv : 0 < v₁ - v₀ := sub_pos.mpr hv
  have hk_ge : 1 ≤ k := (one_le_div hdv).mpr hΔ
  obtain ⟨-, -, hmin, -⟩ := S.loxodromeProfile_isUniqueGlobalMin_of_amplitude_le hu₀ hu₁ hu hv hΔ
  have hu_cd1 : ContDiffOn ℝ 1 u (Icc v₀ v₁) :=
    (S.contDiffOn_loxodromeProfile hu₀ hu₁ hu.le hv).of_le (by simp)
  obtain ⟨-, hu_dom, -, -, -⟩ := S.loxodromeProfile_mem_admissibleMonotone hu₀ hu₁ hu.le hv
  have hs := uniqueDiffOn_Icc hv
  have hk_eq : ∀ v ∈ Icc v₀ v₁, derivWithin u (Icc v₀ v₁) v = k * S.warping (u v) := fun v hm ↦
    (S.hasDerivAt_loxodromeProfile hu₀ hu₁ hu.le hv hm).hasDerivWithinAt.derivWithin (hs v hm)
  have hleg : ∀ v ∈ Icc v₀ v₁, (S.warping (u v)) ^ 2 < 3 * (derivWithin u (Icc v₀ v₁) v) ^ 2 :=
    fun v hm ↦ by
      rw [hk_eq v hm, mul_pow]
      have hk2 : 1 ≤ k ^ 2 := by nlinarith
      nlinarith [S.warping_sq_pos (hu_dom v hm)]
  refine ⟨(S.loxodrome_isStrictWeakLocalMinOn hv hu_cd1 hu_dom hk_eq hleg).1, ?_⟩
  refine S.isStrongLocalMinOn_iff.mpr ⟨1, one_pos, fun w hw _ ↦ ?_⟩
  rw [S.loxodromeProfile_left hu₀ u₁ v₀ v₁, S.loxodromeProfile_right hu₀ hu₁ hv.ne] at hw
  exact hmin w hw

end Corollary56

end GeodesicSurface

/-- **Concrete `k = 1` counterexample to Corollary 5.6.** On
`euclideanGeodesicSurface`, `u(v) = Real.exp v` on `[0, 1]` satisfies `IsGraphExtremal`,
the strict Legendre condition `f(u)^2 < 3 u'^2`, `IsStrictPiecewiseWeakLocalMinOn`, and
`IsStrictWeakLocalMinOn`, yet IS also a strong local minimizer (`IsStrongLocalMinOn`). -/
theorem exp_loxodrome_counterexample_corollary56 :
    euclideanGeodesicSurface.IsGraphExtremal Real.exp 0 1 ∧
      (∀ v ∈ Icc (0 : ℝ) 1,
        (euclideanGeodesicSurface.warping (Real.exp v)) ^ 2 <
          3 * (derivWithin Real.exp (Icc 0 1) v) ^ 2) ∧
      euclideanGeodesicSurface.IsStrictPiecewiseWeakLocalMinOn Real.exp 0 1 ∧
      euclideanGeodesicSurface.IsStrictWeakLocalMinOn Real.exp 0 1 ∧
      euclideanGeodesicSurface.IsStrongLocalMinOn Real.exp 0 1 := by
  have hu₀ : (1 : ℝ) ∈ euclideanGeodesicSurface.radialDomain :=
    euclideanGeodesicSurface_radialDomain ▸ zero_lt_one
  have hu₁ : Real.exp 1 ∈ euclideanGeodesicSurface.radialDomain :=
    euclideanGeodesicSurface_radialDomain ▸ Real.exp_pos 1
  have hu_lt : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hdist : euclideanGeodesicSurface.radialDistance 1 (Real.exp 1) = 1 := by
    rw [GeodesicSurface.radialDistance_def,
      radialPotential_euclideanGeodesicSurface_one (Real.exp_pos 1), Real.log_exp]
  have hΔ : (1 : ℝ) - 0 ≤ euclideanGeodesicSurface.radialDistance 1 (Real.exp 1) := by linarith
  have heq_lox : EqOn Real.exp
      (euclideanGeodesicSurface.loxodromeProfile 1 (Real.exp 1) 0 1) (Icc 0 1) := fun v _ ↦ by
    rw [GeodesicSurface.loxodromeProfile_def, hdist, sub_zero, div_one, one_mul, sub_zero]
    calc Real.exp v = euclideanGeodesicSurface.invRadialPotential 1
          (euclideanGeodesicSurface.radialPotential 1 (Real.exp v)) :=
          (euclideanGeodesicSurface.invRadialPotential_radialPotential hu₀
            (by rw [euclideanGeodesicSurface_radialDomain]; exact Real.exp_pos v)).symm
      _ = euclideanGeodesicSurface.invRadialPotential 1 v := by
          rw [radialPotential_euclideanGeodesicSurface_one (Real.exp_pos v), Real.log_exp]
  have hs := uniqueDiffOn_Icc zero_lt_one
  have hk_exp : ∀ v ∈ Icc (0 : ℝ) 1,
      derivWithin Real.exp (Icc 0 1) v = 1 * euclideanGeodesicSurface.warping (Real.exp v) :=
    fun v hm ↦ by
      rw [(Real.hasDerivAt_exp v).hasDerivWithinAt.derivWithin (hs v hm),
        euclideanGeodesicSurface_warping, one_mul]
  have hleg : ∀ v ∈ Icc (0 : ℝ) 1,
      (euclideanGeodesicSurface.warping (Real.exp v)) ^ 2 <
        3 * (derivWithin Real.exp (Icc 0 1) v) ^ 2 := fun v hm ↦ by
    rw [hk_exp v hm, one_mul]
    linarith [euclideanGeodesicSurface.warping_sq_pos
      (by rw [euclideanGeodesicSurface_radialDomain]; exact Real.exp_pos v)]
  have hext : euclideanGeodesicSurface.IsGraphExtremal Real.exp 0 1 :=
    euclideanGeodesicSurface.isGraphExtremal_iff_const_slope.mpr
      ⟨zero_lt_one, Real.contDiff_exp.contDiffOn,
        fun v _ ↦ euclideanGeodesicSurface_radialDomain ▸ Real.exp_pos v, 1, hk_exp⟩
  have hpw : euclideanGeodesicSurface.IsStrictPiecewiseWeakLocalMinOn Real.exp 0 1 :=
    euclideanGeodesicSurface.loxodrome_isStrictPiecewiseWeakLocalMinOn zero_lt_one
      Real.contDiff_exp.contDiffOn
      (fun v _ ↦ euclideanGeodesicSurface_radialDomain ▸ Real.exp_pos v) hk_exp hleg
  have hweak := GeodesicSurface.IsStrictPiecewiseWeakLocalMinOn.isStrictWeakLocalMinOn
    euclideanGeodesicSurface zero_lt_one hpw
  have hstrong_lox :=
    (euclideanGeodesicSurface.loxodrome_isStrongLocalMinOn_of_ge_one
      hu₀ hu₁ hu_lt zero_lt_one hΔ).2
  obtain ⟨δ, hδ, hmin⟩ := euclideanGeodesicSurface.isStrongLocalMinOn_iff.mp hstrong_lox
  refine ⟨hext, hleg, hpw, hweak,
    euclideanGeodesicSurface.isStrongLocalMinOn_iff.mpr ⟨δ, hδ, fun w hw hC0 ↦ ?_⟩⟩
  have hw' : w ∈ euclideanGeodesicSurface.AdmissibleMonotone
      (euclideanGeodesicSurface.loxodromeProfile 1 (Real.exp 1) 0 1 0)
      (euclideanGeodesicSurface.loxodromeProfile 1 (Real.exp 1) 0 1 1) 0 1 := by
    rwa [← heq_lox ⟨le_rfl, zero_le_one⟩, ← heq_lox ⟨zero_le_one, le_rfl⟩]
  have hC0' : ∀ v ∈ Icc (0 : ℝ) 1,
      |w v - euclideanGeodesicSurface.loxodromeProfile 1 (Real.exp 1) 0 1 v| < δ :=
    fun v hm ↦ by rw [← heq_lox hm]; exact hC0 v hm
  rw [euclideanGeodesicSurface.resistance_congr heq_lox zero_le_one]
  exact hmin w hw' hC0'

end Papers.arxiv_2605_27029
