module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2606_04416.NullMoments

/-!
# Extended-Real Multivariate Sensitivity Payoff and Conic Reformulation

Formalization of the extended-real multivariate sensitivity payoff $F(\boldsymbol{\lambda},
\boldsymbol{\varrho})$, the quadratic variational kernel $f(\boldsymbol{\varrho}, B)$, the conic
hull $K_\Lambda$, the scalar positive-part variational identity (Lemma 1), and the conic hull
supremum reformulation (Lemma 2) from Section 4.3 and Appendix B of Bekerman, Mehta, Hasson,
Robinson, Small, and Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Extended-real payoff, quadratic kernel, and conic hull** (`extendedPayoff`,
  `extendedPayoff_def`, `extendedPayoff_of_pos`, `extendedPayoff_of_nonpos_pos`,
  `extendedPayoff_of_nonpos_nonpos`, `extendedPayoff_of_zero_pos`, `extendedPayoff_of_zero_nonpos`,
  `extendedPayoff_zero_left`, `extendedPayoff_nonneg`, `extendedPayoff_smul_left`,
  `quadraticPayoff`, `quadraticPayoff_def`, `quadraticPayoff_apply`, `quadraticPayoff_zero_left`,
  `quadraticPayoff_smul_left`, `conicHull`, `conicHull_def`, `mem_conicHull_iff`,
  `subset_conicHull`, `smul_mem_conicHull`, `nonempty_conicHull`, `zero_mem_conicHull`,
  `convex_conicHull`): extended-real standardized deviate squared payoff $F(\lambda, \varrho)$,
  quadratic variational kernel $f(\varrho, B) = 2 \langle B, t - \mu(\varrho) \rangle -
  B^\top \Sigma(\varrho) B$, and convex conic hull $K_\Lambda$.
- **Scalar positive-part variational identity (Lemma 1)** (`scalar_posPart_sq_div_eq_real_sSup`,
  `scalar_posPart_sq_div_eq_sSup`): exact representation $\max\{0, a\}^2 / V =
  \sup_{s \ge 0} (2 s a - s^2 V)$ for $V > 0$ in `ℝ` and `EReal`.
- **Conic hull reformulation (Lemma 2)** (`extendedPayoff_eq_sSup_ray`,
  `sSup_extendedPayoff_eq_sSup_conicHull`,
  `sSup_extendedPayoff_eq_sSup_conicHull_of_mem_sensitivityPolyhedron`): ray representation of
  $F(\lambda, \varrho)$ and equivalence $\sup_{\lambda \in \Lambda} F(\lambda, \varrho) =
  \sup_{B \in K_\Lambda} f(\varrho, B)$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`):
  - Section 4.3 (lines 418--448): `extendedPayoff`.
  - Appendix B (`Lemma \ref{lem:scalar_positive_part_identity}`, lines 670--725):
    `scalar_posPart_sq_div_eq_real_sSup`, `scalar_posPart_sq_div_eq_sSup`.
  - Appendix B (`Lemma \ref{lem:cone_reformulation}`, lines 728--824):
    `quadraticPayoff`, `conicHull`, `extendedPayoff_eq_sSup_ray`,
    `sSup_extendedPayoff_eq_sSup_conicHull`,
    `sSup_extendedPayoff_eq_sSup_conicHull_of_mem_sensitivityPolyhedron`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Finset Metric Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Extended-Real Payoff, Quadratic Kernel, and Conic Hull -/

section PayoffAndCone

variable {I K : ℕ} {n : Fin I → ℕ}

/-- Extended-real squared standardized deviate payoff $F(\lambda, \varrho) \in [0, \infty]$
for linear combination $\lambda \in \mathbb{R}^K$ and treatment assignment probabilities
$\varrho$: equals $\max\{0, \langle \lambda, t - \mu(\varrho) \rangle\}^2 /
(\lambda^\top \Sigma(\varrho) \lambda)$ when $\lambda^\top \Sigma(\varrho) \lambda > 0$,
$\top$ when $\lambda^\top \Sigma(\varrho) \lambda \le 0$ and
$\langle \lambda, t - \mu(\varrho) \rangle > 0$, and $0$ otherwise. -/
noncomputable def extendedPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t w : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) : EReal :=
  if 0 < quadFormCov q ϱ w then
    (((max (0 : ℝ) ⟪w, t - nullMean q ϱ⟫_ℝ) ^ 2 / quadFormCov q ϱ w : ℝ) : EReal)
  else if 0 < ⟪w, t - nullMean q ϱ⟫_ℝ then ⊤ else 0

/-- Definitional unfolding of `extendedPayoff`. -/
theorem extendedPayoff_def
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t w : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    extendedPayoff q t w ϱ =
      if 0 < quadFormCov q ϱ w then
        (((max (0 : ℝ) ⟪w, t - nullMean q ϱ⟫_ℝ) ^ 2 / quadFormCov q ϱ w : ℝ) : EReal)
      else if 0 < ⟪w, t - nullMean q ϱ⟫_ℝ then ⊤ else 0 :=
  rfl

/-- Evaluation of `extendedPayoff` in the strictly positive variance regime
`0 < quadFormCov q ϱ w`. -/
theorem extendedPayoff_of_pos
    {q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ}
    {t w : EuclideanSpace ℝ (Fin K)}
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hV : 0 < quadFormCov q ϱ w) :
    extendedPayoff q t w ϱ =
      (((max (0 : ℝ) ⟪w, t - nullMean q ϱ⟫_ℝ) ^ 2 / quadFormCov q ϱ w : ℝ) : EReal) := by
  rw [extendedPayoff_def, ite_eq_left_iff]
  intro h
  exact absurd hV h

/-- Evaluation of `extendedPayoff` when `quadFormCov q ϱ w ≤ 0` and
`0 < ⟪w, t - nullMean q ϱ⟫_ℝ`. -/
theorem extendedPayoff_of_nonpos_pos
    {q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ}
    {t w : EuclideanSpace ℝ (Fin K)}
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hV : quadFormCov q ϱ w ≤ 0) (ha : 0 < ⟪w, t - nullMean q ϱ⟫_ℝ) :
    extendedPayoff q t w ϱ = ⊤ := by
  rw [extendedPayoff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hV)),
    ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]

/-- Evaluation of `extendedPayoff` when `quadFormCov q ϱ w ≤ 0` and
`⟪w, t - nullMean q ϱ⟫_ℝ ≤ 0`. -/
theorem extendedPayoff_of_nonpos_nonpos
    {q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ}
    {t w : EuclideanSpace ℝ (Fin K)}
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hV : quadFormCov q ϱ w ≤ 0) (ha : ⟪w, t - nullMean q ϱ⟫_ℝ ≤ 0) :
    extendedPayoff q t w ϱ = 0 := by
  rw [extendedPayoff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hV)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ha))]

/-- Evaluation of `extendedPayoff` when `quadFormCov q ϱ w = 0` and
`0 < ⟪w, t - nullMean q ϱ⟫_ℝ`. -/
theorem extendedPayoff_of_zero_pos
    {q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ}
    {t w : EuclideanSpace ℝ (Fin K)}
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hV : quadFormCov q ϱ w = 0) (ha : 0 < ⟪w, t - nullMean q ϱ⟫_ℝ) :
    extendedPayoff q t w ϱ = ⊤ :=
  extendedPayoff_of_nonpos_pos hV.le ha

/-- Evaluation of `extendedPayoff` when `quadFormCov q ϱ w = 0` and
`⟪w, t - nullMean q ϱ⟫_ℝ ≤ 0`. -/
theorem extendedPayoff_of_zero_nonpos
    {q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ}
    {t w : EuclideanSpace ℝ (Fin K)}
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hV : quadFormCov q ϱ w = 0) (ha : ⟪w, t - nullMean q ϱ⟫_ℝ ≤ 0) :
    extendedPayoff q t w ϱ = 0 :=
  extendedPayoff_of_nonpos_nonpos hV.le ha

/-- At `w = 0`, `extendedPayoff q t 0 ϱ` equals `0`. -/
@[simp]
theorem extendedPayoff_zero_left
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    extendedPayoff q t 0 ϱ = 0 :=
  extendedPayoff_of_zero_nonpos (quadFormCov_zero_right q ϱ) (by simp)

/-- `extendedPayoff` takes values in `[0, ∞]`. -/
theorem extendedPayoff_nonneg
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t w : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    0 ≤ extendedPayoff q t w ϱ := by
  by_cases hV : 0 < quadFormCov q ϱ w
  · rw [extendedPayoff_of_pos hV]
    exact EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) hV.le)
  · by_cases ha : 0 < ⟪w, t - nullMean q ϱ⟫_ℝ
    · rw [extendedPayoff_of_nonpos_pos (not_lt.mp hV) ha]
      exact le_top
    · rw [extendedPayoff_of_nonpos_nonpos (not_lt.mp hV) (not_lt.mp ha)]

/-- Positive homogeneity of `extendedPayoff` in its direction argument: for `0 < c`,
`extendedPayoff q t (c • w) ϱ = extendedPayoff q t w ϱ`. -/
theorem extendedPayoff_smul_left
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t w : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ)
    {c : ℝ} (hc : 0 < c) :
    extendedPayoff q t (c • w) ϱ = extendedPayoff q t w ϱ := by
  have hinner : ⟪c • w, t - nullMean q ϱ⟫_ℝ = c * ⟪w, t - nullMean q ϱ⟫_ℝ :=
    real_inner_smul_left w (t - nullMean q ϱ) c
  have hcov : quadFormCov q ϱ (c • w) = c ^ 2 * quadFormCov q ϱ w :=
    quadFormCov_smul_right q ϱ c w
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  by_cases hV : 0 < quadFormCov q ϱ w
  · have hVc : 0 < quadFormCov q ϱ (c • w) := hcov ▸ mul_pos hc2 hV
    have hmax : max (0 : ℝ) (c * ⟪w, t - nullMean q ϱ⟫_ℝ) =
        c * max (0 : ℝ) ⟪w, t - nullMean q ϱ⟫_ℝ := by
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
    rw [extendedPayoff_of_pos hVc, extendedPayoff_of_pos hV, hinner, hcov, hmax,
      mul_pow, mul_div_mul_left _ _ hc2.ne']
  · have hVle : quadFormCov q ϱ w ≤ 0 := not_lt.mp hV
    have hVcle : quadFormCov q ϱ (c • w) ≤ 0 := hcov ▸ mul_nonpos_of_nonneg_of_nonpos hc2.le hVle
    by_cases ha : 0 < ⟪w, t - nullMean q ϱ⟫_ℝ
    · have hac : 0 < ⟪c • w, t - nullMean q ϱ⟫_ℝ := hinner ▸ mul_pos hc ha
      rw [extendedPayoff_of_nonpos_pos hVcle hac, extendedPayoff_of_nonpos_pos hVle ha]
    · have hale : ⟪w, t - nullMean q ϱ⟫_ℝ ≤ 0 := not_lt.mp ha
      have hacle : ⟪c • w, t - nullMean q ϱ⟫_ℝ ≤ 0 :=
        hinner ▸ mul_nonpos_of_nonneg_of_nonpos hc.le hale
      rw [extendedPayoff_of_nonpos_nonpos hVcle hacle, extendedPayoff_of_nonpos_nonpos hVle hale]

/-- Quadratic variational kernel $f(\varrho, B) := 2 \langle B, t - \mu(\varrho) \rangle -
B^\top \Sigma(\varrho) B$ for $B \in \mathbb{R}^K$ and assignment probabilities $\varrho$. -/
noncomputable def quadraticPayoff
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t B : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) : ℝ :=
  2 * ⟪B, t - nullMean q ϱ⟫_ℝ - quadFormCov q ϱ B

/-- Definitional unfolding of `quadraticPayoff`. -/
theorem quadraticPayoff_def
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t B : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    quadraticPayoff q t B ϱ = 2 * ⟪B, t - nullMean q ϱ⟫_ℝ - quadFormCov q ϱ B :=
  rfl

/-- Evaluation lemma for `quadraticPayoff`. -/
@[simp, grind =]
theorem quadraticPayoff_apply
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t B : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    quadraticPayoff q t B ϱ = 2 * ⟪B, t - nullMean q ϱ⟫_ℝ - quadFormCov q ϱ B :=
  rfl

/-- At `B = 0`, `quadraticPayoff q t 0 ϱ` vanishes. -/
theorem quadraticPayoff_zero_left
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) :
    quadraticPayoff q t 0 ϱ = 0 := by
  simp [quadraticPayoff_apply, quadFormCov_zero_right]

/-- Scaling along a ray `s • w` expresses `quadraticPayoff q t (s • w) ϱ` as a quadratic
polynomial in `s`. -/
theorem quadraticPayoff_smul_left
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t w : EuclideanSpace ℝ (Fin K))
    (ϱ : ∀ i : Fin I, Fin (n i) → ℝ) (s : ℝ) :
    quadraticPayoff q t (s • w) ϱ =
      2 * s * ⟪w, t - nullMean q ϱ⟫_ℝ - s ^ 2 * quadFormCov q ϱ w := by
  rw [quadraticPayoff_apply, real_inner_smul_left, quadFormCov_smul_right]
  ring

/-- Conic hull $K_\Lambda := \{ s \lambda \mid \lambda \in \Lambda,\, s \ge 0 \}$ generated by
$\Lambda \subseteq \mathbb{R}^K$. -/
def conicHull (Λ : Set (EuclideanSpace ℝ (Fin K))) : Set (EuclideanSpace ℝ (Fin K)) :=
  { B | ∃ w ∈ Λ, ∃ s : ℝ, 0 ≤ s ∧ B = s • w }

/-- Definitional unfolding of `conicHull`. -/
theorem conicHull_def (Λ : Set (EuclideanSpace ℝ (Fin K))) :
    conicHull Λ = { B | ∃ w ∈ Λ, ∃ s : ℝ, 0 ≤ s ∧ B = s • w } :=
  rfl

/-- Membership characterization for `conicHull`. -/
@[simp, grind =]
theorem mem_conicHull_iff {Λ : Set (EuclideanSpace ℝ (Fin K))}
    {B : EuclideanSpace ℝ (Fin K)} :
    B ∈ conicHull Λ ↔ ∃ w ∈ Λ, ∃ s : ℝ, 0 ≤ s ∧ B = s • w :=
  Iff.rfl

/-- Every set `Λ` is contained in `conicHull Λ`. -/
theorem subset_conicHull (Λ : Set (EuclideanSpace ℝ (Fin K))) : Λ ⊆ conicHull Λ :=
  fun w hw ↦ ⟨w, hw, 1, zero_le_one, (one_smul ℝ w).symm⟩

/-- `conicHull Λ` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_conicHull {Λ : Set (EuclideanSpace ℝ (Fin K))}
    {B : EuclideanSpace ℝ (Fin K)} (hB : B ∈ conicHull Λ) {c : ℝ} (hc : 0 ≤ c) :
    c • B ∈ conicHull Λ := by
  obtain ⟨w, hw, s, hs, rfl⟩ := hB
  exact ⟨w, hw, c * s, mul_nonneg hc hs, smul_smul c s w⟩

/-- Whenever `Λ` is nonempty, its conic hull `conicHull Λ` is nonempty. -/
theorem nonempty_conicHull {Λ : Set (EuclideanSpace ℝ (Fin K))} (hΛ : Λ.Nonempty) :
    (conicHull Λ).Nonempty :=
  hΛ.mono (subset_conicHull Λ)

/-- Whenever `Λ` is nonempty, `0` belongs to `conicHull Λ`. -/
theorem zero_mem_conicHull {Λ : Set (EuclideanSpace ℝ (Fin K))} (hΛ : Λ.Nonempty) :
    (0 : EuclideanSpace ℝ (Fin K)) ∈ conicHull Λ := by
  obtain ⟨w, hw⟩ := hΛ
  exact ⟨w, hw, 0, le_rfl, (zero_smul ℝ w).symm⟩

/-- Whenever `Λ` is convex over `ℝ`, its conic hull `conicHull Λ` is convex over `ℝ`. -/
theorem convex_conicHull {Λ : Set (EuclideanSpace ℝ (Fin K))} (hΛ : Convex ℝ Λ) :
    Convex ℝ (conicHull Λ) := by
  rintro B₁ ⟨w₁, hw₁, s₁, hs₁, rfl⟩ B₂ ⟨w₂, hw₂, s₂, hs₂, rfl⟩ a b ha hb hab
  set S : ℝ := a * s₁ + b * s₂
  have hS_nonneg : 0 ≤ S := add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂)
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have has1 : a * s₁ = 0 :=
      le_antisymm (by linarith [mul_nonneg hb hs₂]) (mul_nonneg ha hs₁)
    have hbs2 : b * s₂ = 0 :=
      le_antisymm (by linarith [mul_nonneg ha hs₁]) (mul_nonneg hb hs₂)
    refine ⟨w₁, hw₁, 0, le_rfl, ?_⟩
    rw [smul_smul, smul_smul, has1, hbs2, zero_smul, zero_smul, add_zero]
  · set u : EuclideanSpace ℝ (Fin K) := (a * s₁ / S) • w₁ + (b * s₂ / S) • w₂
    have hu_mem : u ∈ Λ := by
      refine hΛ hw₁ hw₂ (div_nonneg (mul_nonneg ha hs₁) hSpos.le)
        (div_nonneg (mul_nonneg hb hs₂) hSpos.le) ?_
      dsimp [S]
      rw [← add_div]
      exact div_self hSpos.ne'
    refine ⟨u, hu_mem, S, hSpos.le, ?_⟩
    dsimp [u]
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hSpos.ne']

end PayoffAndCone

/-! ### 2. Scalar Positive-Part Variational Identity -/

section ScalarIdentity

private lemma quad_sub_upper {a V : ℝ} (hV : 0 < V) (s : ℝ) (hs : 0 ≤ s) :
    2 * s * a - s ^ 2 * V ≤ max (0 : ℝ) a ^ 2 / V := by
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_left ha]
    have h0 : (0 : ℝ) ^ 2 / V = 0 := by simp
    have h1 : 2 * s * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hs) ha
    have h2 : 0 ≤ s ^ 2 * V := mul_nonneg (sq_nonneg s) hV.le
    linarith
  · rw [max_eq_right ha.le]
    have h1 : V * (s - a / V) ^ 2 =
        V * s ^ 2 - 2 * s * a * (V * V⁻¹) + a ^ 2 * V⁻¹ * (V * V⁻¹) := by ring
    rw [mul_inv_cancel₀ hV.ne', mul_one, mul_one] at h1
    have hpos : 0 ≤ V * (s - a / V) ^ 2 := mul_nonneg hV.le (sq_nonneg _)
    rw [div_eq_mul_inv]
    linarith

private lemma quad_sub_attained (a : ℝ) {V : ℝ} (hV : 0 < V) :
    2 * (max (0 : ℝ) a / V) * a - (max (0 : ℝ) a / V) ^ 2 * V = max (0 : ℝ) a ^ 2 / V := by
  rcases le_or_gt a 0 with ha | ha
  · simp [max_eq_left ha]
  · rw [max_eq_right ha.le]
    calc 2 * (a / V) * a - (a / V) ^ 2 * V
        = 2 * a ^ 2 * V⁻¹ - a ^ 2 * (V⁻¹ * V) * V⁻¹ := by ring
      _ = 2 * a ^ 2 * V⁻¹ - a ^ 2 * 1 * V⁻¹ := by rw [inv_mul_cancel₀ hV.ne']
      _ = a ^ 2 / V := by ring

/-- Real-valued scalar variational identity: for all $a \in \mathbb{R}$ and $V > 0$,
$\max\{0, a\}^2 / V = \sup_{s \ge 0} (2 s a - s^2 V)$. -/
theorem scalar_posPart_sq_div_eq_real_sSup (a : ℝ) {V : ℝ} (hV : 0 < V) :
    max (0 : ℝ) a ^ 2 / V =
      sSup ((fun s : ℝ ↦ 2 * s * a - s ^ 2 * V) '' Set.Ici (0 : ℝ)) := by
  set S : Set ℝ := (fun s : ℝ ↦ 2 * s * a - s ^ 2 * V) '' Set.Ici (0 : ℝ)
  have hSne : S.Nonempty := ⟨0, ⟨0, le_rfl, by simp⟩⟩
  have hupper : ∀ y ∈ S, y ≤ max (0 : ℝ) a ^ 2 / V := by
    rintro y ⟨s, hs, rfl⟩
    exact quad_sub_upper hV s hs
  have hmem : max (0 : ℝ) a ^ 2 / V ∈ S :=
    ⟨max (0 : ℝ) a / V, div_nonneg (le_max_left (0 : ℝ) a) hV.le, quad_sub_attained a hV⟩
  exact le_antisymm (le_csSup ⟨max (0 : ℝ) a ^ 2 / V, hupper⟩ hmem) (csSup_le hSne hupper)

/-- Extended-real scalar variational identity: for all $a \in \mathbb{R}$ and $V > 0$,
$(\max\{0, a\}^2 / V : \mathrm{EReal}) = \sup_{s \ge 0} ((2 s a - s^2 V : \mathbb{R}) :
\mathrm{EReal})$. -/
theorem scalar_posPart_sq_div_eq_sSup (a : ℝ) {V : ℝ} (hV : 0 < V) :
    ((max (0 : ℝ) a ^ 2 / V : ℝ) : EReal) =
      sSup ((fun s : ℝ ↦ ((2 * s * a - s ^ 2 * V : ℝ) : EReal)) '' Set.Ici (0 : ℝ)) := by
  have hmem : ((max (0 : ℝ) a ^ 2 / V : ℝ) : EReal) ∈
      (fun s : ℝ ↦ ((2 * s * a - s ^ 2 * V : ℝ) : EReal)) '' Set.Ici (0 : ℝ) :=
    ⟨max (0 : ℝ) a / V, div_nonneg (le_max_left (0 : ℝ) a) hV.le,
      congrArg Real.toEReal (quad_sub_attained a hV)⟩
  refine le_antisymm (le_sSup hmem) (sSup_le ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (quad_sub_upper hV s hs)

end ScalarIdentity

/-! ### 3. Conic Hull Supremum Reformulation -/

section ConeReformulation

variable {I K : ℕ} {n : Fin I → ℕ}

/-- Ray supremum representation of `extendedPayoff`: whenever `0 ≤ quadFormCov q ϱ w`,
`extendedPayoff q t w ϱ` equals the `EReal` supremum of `quadraticPayoff q t (s • w) ϱ` over
`s ∈ Set.Ici 0`. -/
theorem extendedPayoff_eq_sSup_ray
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t w : EuclideanSpace ℝ (Fin K))
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hV : 0 ≤ quadFormCov q ϱ w) :
    extendedPayoff q t w ϱ =
      sSup ((fun s : ℝ ↦ ((quadraticPayoff q t (s • w) ϱ : ℝ) : EReal)) '' Set.Ici (0 : ℝ)) := by
  simp_rw [quadraticPayoff_smul_left]
  rcases lt_or_eq_of_le hV with hVpos | hV0
  · rw [extendedPayoff_of_pos hVpos]
    exact scalar_posPart_sq_div_eq_sSup ⟪w, t - nullMean q ϱ⟫_ℝ hVpos
  · have hzero : ∀ s : ℝ,
        2 * s * ⟪w, t - nullMean q ϱ⟫_ℝ - s ^ 2 * quadFormCov q ϱ w =
          2 * s * ⟪w, t - nullMean q ϱ⟫_ℝ := fun s ↦ by
      rw [← hV0, mul_zero, sub_zero]
    simp_rw [hzero]
    rcases lt_or_ge 0 ⟪w, t - nullMean q ϱ⟫_ℝ with hapos | hanonpos
    · rw [extendedPayoff_of_zero_pos hV0.symm hapos, eq_comm, sSup_eq_top]
      intro b hb
      induction b using EReal.rec with
      | bot => exact ⟨0, ⟨0, le_rfl, by simp⟩, EReal.bot_lt_coe _⟩
      | coe r =>
        let s : ℝ := max 0 (r / (2 * ⟪w, t - nullMean q ϱ⟫_ℝ) + 1)
        have hs0 : 0 ≤ s := le_max_left 0 _
        refine ⟨((2 * s * ⟪w, t - nullMean q ϱ⟫_ℝ : ℝ) : EReal), ⟨s, hs0, rfl⟩, ?_⟩
        rw [EReal.coe_lt_coe_iff]
        have hs1 : r / (2 * ⟪w, t - nullMean q ϱ⟫_ℝ) + 1 ≤ s := le_max_right 0 _
        have h2a : 0 < 2 * ⟪w, t - nullMean q ϱ⟫_ℝ := by positivity
        calc r < r + 2 * ⟪w, t - nullMean q ϱ⟫_ℝ := by linarith
          _ = (r / (2 * ⟪w, t - nullMean q ϱ⟫_ℝ) + 1) * (2 * ⟪w, t - nullMean q ϱ⟫_ℝ) := by
            rw [add_mul, div_mul_cancel₀ _ h2a.ne', one_mul]
          _ ≤ s * (2 * ⟪w, t - nullMean q ϱ⟫_ℝ) :=
            mul_le_mul_of_nonneg_right hs1 h2a.le
          _ = 2 * s * ⟪w, t - nullMean q ϱ⟫_ℝ := by ring
      | top => exact absurd hb (lt_irrefl ⊤)
    · rw [extendedPayoff_of_zero_nonpos hV0.symm hanonpos]
      refine le_antisymm (le_sSup ⟨0, le_rfl, by simp⟩) (sSup_le ?_)
      rintro _ ⟨s, hs, rfl⟩
      have hnonpos : 2 * s * ⟪w, t - nullMean q ϱ⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hs) hanonpos
      exact EReal.coe_nonpos.mpr hnonpos

/-- Conic hull supremum reformulation: for any `Λ` and any `ϱ` with
`∀ w ∈ Λ, 0 ≤ quadFormCov q ϱ w`, the supremum of `extendedPayoff q t w ϱ` over `w ∈ Λ` equals
the supremum of `(quadraticPayoff q t B ϱ : EReal)` over `B ∈ conicHull Λ`. -/
theorem sSup_extendedPayoff_eq_sSup_conicHull
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hV : ∀ w ∈ Λ, 0 ≤ quadFormCov q ϱ w) :
    sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ) =
      sSup ((fun B ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) '' conicHull Λ) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [extendedPayoff_eq_sSup_ray q t w (hV w hw)]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    exact le_sSup ⟨s • w, ⟨w, hw, s, hs, rfl⟩, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨B, ⟨w, hw, s, hs, rfl⟩, rfl⟩
    refine le_trans ?_ (le_sSup ⟨w, hw, rfl⟩)
    dsimp only
    rw [extendedPayoff_eq_sSup_ray q t w (hV w hw)]
    exact le_sSup ⟨s, hs, rfl⟩

/-- Conic hull supremum reformulation on `sensitivityPolyhedron I n Γ`. -/
theorem sSup_extendedPayoff_eq_sSup_conicHull_of_mem_sensitivityPolyhedron
    (q : ∀ i : Fin I, Fin (n i) → Fin K → ℝ)
    (t : EuclideanSpace ℝ (Fin K))
    (Λ : Set (EuclideanSpace ℝ (Fin K)))
    {Γ : ℝ} {ϱ : ∀ i : Fin I, Fin (n i) → ℝ}
    (hϱ : ϱ ∈ sensitivityPolyhedron I n Γ) :
    sSup ((fun w ↦ extendedPayoff q t w ϱ) '' Λ) =
      sSup ((fun B ↦ ((quadraticPayoff q t B ϱ : ℝ) : EReal)) '' conicHull Λ) :=
  sSup_extendedPayoff_eq_sSup_conicHull q t Λ fun w _ ↦ quadFormCov_nonneg q hϱ.1 hϱ.2.1 w

end ConeReformulation

end

end Papers.arxiv_2606_04416
