module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Ignacio Echave-Sustaeta
   Rodríguez, Frank Röttger, "Extremal conditional independence for Hüsler-Reiss distributions
   via modular functions", arXiv:2601.21931, https://arxiv.org/abs/2601.21931. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import Papers.arxiv_2601_21931.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Geometry of Variogram Matrices and the Hüsler–Reiss Elliptope

This module formalizes Section 5 of Devriendt, Echave-Sustaeta Rodríguez,
and Röttger, *Extremal conditional independence for Hüsler–Reiss distributions via modular
functions* (`arXiv:2601.21931v1`), using standard Lean axioms:

1. **Gaussian and Hüsler–Reiss elliptopes (Definitions 5 and 6)**:
   reuses `Matrix.elliptope d` for the Gaussian elliptope $\mathcal{E}_d$, defines its interior
   $\mathcal{E}_d^\circ$ (`gaussianElliptopeInterior`), boundary $\partial\mathcal{E}_d$
   (`gaussianElliptopeBoundary`), active boundary $\partial\mathcal{E}_d^*$
   (`gaussianElliptopeBoundaryStar`), the Hüsler–Reiss elliptope $\mathcal{F}_d$ (`hrElliptope`),
   and the upper-triangular coordinate projection onto $\mathbb{R}^{\binom{d}{2}}$ (`upperTriProj`).
2. **Variational bound and positivity of $\sigma^2$**:
   proves the variational inequality $\frac{1}{2}\mathbf{x}^\top\Gamma\mathbf{x} \le \sigma^2$ for
   all $\mathbf{1}^\top\mathbf{x} = 1$ with equality at $\mathbf{x} = \mathbf{p}$, strict
   positivity $\sigma^2(\Gamma) > 0$ for $d \ge 2$, and positive-scaling homogeneity.
3. **Proposition 5.1**:
   bijective correspondence between variograms $\Gamma$ (up to $\sigma^2$-scaling) and rank-$(d-1)$
   correlation matrices $R \in \partial\mathcal{E}_d^*$ via `corrOfVariogram` and `variogramOfCorr`.
4. **Proposition 5.2**:
   characterizes $\mathcal{F}_d$ both as $2(\mathbf{1}\mathbf{1}^\top - (\mathcal{E}_d^\circ \cup
   \partial\mathcal{E}_d^*))$ and as $\bigcup_{t \in (0, 1]} 2t(\mathbf{1}\mathbf{1}^\top -
   \partial\mathcal{E}_d^*)$, at the matrix level and under the upper-triangular projection.
5. **Example 5 ($d = 3$)**:
   derives closed-form $3 \times 3$ Cayley–Menger inverses, proves
   $\mathrm{EMTP}_2 \iff \mathbf{p} \ge \mathbf{0}$ (`isEMTP2_iff_resistanceCurvature_nonneg_fin3`),
   proves $Y_i \perp_e Y_j \mid Y_k \iff \Gamma_{ij} = \Gamma_{ik} + \Gamma_{jk}$
   (`extremalCondIndep_fin3_iff_add`), and constructs explicit non-vacuity and face witnesses in
   $\mathcal{F}_3$.
-/

public section

noncomputable section

open Matrix Real

namespace Papers.arxiv_2601_21931

/-! ### 1. Gaussian and Hüsler–Reiss elliptopes (Definitions 5 and 6) -/

/-- The interior $\mathcal{E}_d^\circ$ of the $d$-dimensional Gaussian elliptope, consisting of
positive definite correlation matrices (`arxiv_v1.tex:730`). -/
def gaussianElliptopeInterior (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R | R.PosDef ∧ R.IsStandardized}

theorem gaussianElliptopeInterior_def (d : ℕ) :
    gaussianElliptopeInterior d = {R | R.PosDef ∧ R.IsStandardized} := by rfl

@[simp]
theorem mem_gaussianElliptopeInterior_iff {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ gaussianElliptopeInterior d ↔ R.PosDef ∧ R.IsStandardized := by rfl

theorem gaussianElliptopeInterior_subset_elliptope (d : ℕ) :
    gaussianElliptopeInterior d ⊆ Matrix.elliptope d := fun _ hR ↦
  Matrix.mem_elliptope_iff.mpr ⟨hR.1.posSemidef, hR.2⟩

/-- The boundary $\partial\mathcal{E}_d = \{R \in \mathcal{E}_d \mid \det(R) = 0\}$ of the
$d$-dimensional Gaussian elliptope (`arxiv_v1.tex:730`). -/
def gaussianElliptopeBoundary (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R ∈ Matrix.elliptope d | R.det = 0}

theorem gaussianElliptopeBoundary_def (d : ℕ) :
    gaussianElliptopeBoundary d = {R ∈ Matrix.elliptope d | R.det = 0} := by rfl

@[simp]
theorem mem_gaussianElliptopeBoundary_iff {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ gaussianElliptopeBoundary d ↔ R ∈ Matrix.elliptope d ∧ R.det = 0 := by rfl

theorem gaussianElliptopeBoundary_subset_elliptope (d : ℕ) :
    gaussianElliptopeBoundary d ⊆ Matrix.elliptope d := fun _ hR ↦ hR.1

/-- The active boundary subset
$\partial\mathcal{E}_d^* = \{R \in \mathcal{E}_d \mid \ker(R) = \mathrm{span}(\mathbf{w})
\text{ with } \mathbf{w}^\top \mathbf{1} \neq 0\}$ (`arxiv_v1.tex:755`). -/
def gaussianElliptopeBoundaryStar (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R ∈ Matrix.elliptope d |
    ∃ w : Fin d → ℝ,
      LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} ∧ onesVec (Fin d) ⬝ᵥ w ≠ 0}

theorem gaussianElliptopeBoundaryStar_def (d : ℕ) :
    gaussianElliptopeBoundaryStar d =
      {R ∈ Matrix.elliptope d |
        ∃ w : Fin d → ℝ,
          LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} ∧ onesVec (Fin d) ⬝ᵥ w ≠ 0} := by
  rfl

@[simp]
theorem mem_gaussianElliptopeBoundaryStar_iff {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ gaussianElliptopeBoundaryStar d ↔
      R ∈ Matrix.elliptope d ∧
        ∃ w : Fin d → ℝ,
          LinearMap.ker R.mulVecLin = Submodule.span ℝ {w} ∧ onesVec (Fin d) ⬝ᵥ w ≠ 0 := by
  rfl

/-- Every matrix in $\partial\mathcal{E}_d^*$ is singular, hence lies in
$\partial\mathcal{E}_d$ (`arxiv_v1.tex:755`). -/
theorem gaussianElliptopeBoundaryStar_subset_boundary (d : ℕ) :
    gaussianElliptopeBoundaryStar d ⊆ gaussianElliptopeBoundary d := by
  rintro R ⟨hR, w, hker, hw⟩
  refine ⟨hR, ?_⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ hw (by simp [h0])
  have hw_ker : R *ᵥ w = 0 := by
    have hmem : w ∈ LinearMap.ker R.mulVecLin := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton w)
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hmem
  by_contra hdet
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hdet
  have hinv := congrArg (R⁻¹ *ᵥ ·) hw_ker
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul R hunit, one_mulVec, mulVec_zero] at hinv
  exact hw_ne hinv

/-- Every matrix $R \in \partial\mathcal{E}_d^*$ has rank $d - 1$. -/
theorem rank_eq_sub_one_of_mem_gaussianElliptopeBoundaryStar {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ gaussianElliptopeBoundaryStar d) :
    R.rank = d - 1 := by
  rcases hR with ⟨_, w, hker, hw⟩
  have hw_ne : w ≠ 0 := fun h0 ↦ hw (by simp [h0])
  have hdim_ker : Module.finrank ℝ (LinearMap.ker R.mulVecLin) = 1 := by
    rw [hker]
    exact finrank_span_singleton hw_ne
  have hrn := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  rw [hdim_ker, Module.finrank_fin_fun] at hrn
  change Module.finrank ℝ (LinearMap.range R.mulVecLin) = d - 1
  omega

/-- **Definition 6 (`arxiv_v1.tex:733-738`)**: The $d$-dimensional Hüsler–Reiss elliptope
$\mathcal{F}_d := \{\Gamma \in \mathcal{D}^d \mid \sigma^2(\Gamma) \le 1\}$. -/
def hrElliptope (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {Γ | IsVariogram Γ ∧ resistanceRadius Γ ≤ 1}

theorem hrElliptope_def (d : ℕ) :
    hrElliptope d = {Γ | IsVariogram Γ ∧ resistanceRadius Γ ≤ 1} := by rfl

@[simp]
theorem mem_hrElliptope_iff {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} :
    Γ ∈ hrElliptope d ↔ IsVariogram Γ ∧ resistanceRadius Γ ≤ 1 := by rfl

/-- Projection of a $d \times d$ matrix onto its $\binom{d}{2}$ strict upper-triangular
coordinates (`arxiv_v1.tex:728`, `arxiv_v1.tex:732`). -/
def upperTriProj (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    {p : Fin d × Fin d // p.1 < p.2} → ℝ :=
  fun p ↦ M p.1.1 p.1.2

theorem upperTriProj_def (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    upperTriProj d M = fun p ↦ M p.1.1 p.1.2 := by rfl

@[simp]
theorem upperTriProj_apply (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (p : {p : Fin d × Fin d // p.1 < p.2}) :
    upperTriProj d M p = M p.1.1 p.1.2 := by rfl

/-- Two symmetric matrices with identical diagonals and identical upper-triangular projections
are equal. -/
theorem upperTriProj_injective_of_isSymm_of_diag_eq {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hdiag : ∀ i : Fin d, A i i = B i i) (hproj : upperTriProj d A = upperTriProj d B) :
    A = B := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact congrFun hproj ⟨(i, j), hij⟩
  · exact hdiag i
  · rw [← hA.apply i j, ← hB.apply i j]
    exact congrFun hproj ⟨(j, i), hji⟩

theorem upperTriProj_injOn_variogramSpace (d : ℕ) :
    Set.InjOn (upperTriProj d) (variogramSpace (Fin d)) := by
  intro A hA B hB hproj
  rw [mem_variogramSpace_iff] at hA hB
  exact upperTriProj_injective_of_isSymm_of_diag_eq hA.isSymm hB.isSymm
    (fun i ↦ by rw [hA.diag_eq_zero, hB.diag_eq_zero]) hproj

theorem upperTriProj_injOn_elliptope (d : ℕ) :
    Set.InjOn (upperTriProj d) (Matrix.elliptope d) := by
  intro A hA B hB hproj
  exact upperTriProj_injective_of_isSymm_of_diag_eq
    (Matrix.isSymm_of_mem_elliptope hA) (Matrix.isSymm_of_mem_elliptope hB)
    (fun i ↦ by
      rw [Matrix.diag_eq_one_of_mem_elliptope hA, Matrix.diag_eq_one_of_mem_elliptope hB])
    hproj

/-! ### 2. Variational bound, positivity, and scaling of $\sigma^2$ -/

private theorem posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef) {x : Fin d → ℝ}
    (hx : x ⬝ᵥ (R *ᵥ x) = 0) : R *ᵥ x = 0 := by
  have hsymm : R.IsSymm := isHermitian_iff_isSymm.mp hR.isHermitian
  let y := R *ᵥ x
  have hnonneg : ∀ t : ℝ, 0 ≤ 2 * t * (y ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ (R *ᵥ y)) := fun t ↦ by
    have h := hR.dotProduct_mulVec_nonneg (x + t • y)
    have hyx : x ⬝ᵥ (R *ᵥ y) = y ⬝ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq]
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hyx] at h
    change 0 ≤ _ at h
    linarith
  have hyy : y ⬝ᵥ y = 0 := by
    by_contra hne
    have hpos : 0 < y ⬝ᵥ y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (Ne.symm hne)
    have ha : 0 ≤ y ⬝ᵥ (R *ᵥ y) := by simpa [star_trivial] using hR.dotProduct_mulVec_nonneg y
    have hden : 0 < y ⬝ᵥ (R *ᵥ y) + 1 := by linarith
    have hbad := hnonneg (-(y ⬝ᵥ y) / (y ⬝ᵥ (R *ᵥ y) + 1))
    have hident : 2 * (-(y ⬝ᵥ y) / (y ⬝ᵥ (R *ᵥ y) + 1)) * (y ⬝ᵥ y) +
        (-(y ⬝ᵥ y) / (y ⬝ᵥ (R *ᵥ y) + 1)) ^ 2 * (y ⬝ᵥ (R *ᵥ y)) =
        -((y ⬝ᵥ y) ^ 2 * (y ⬝ᵥ (R *ᵥ y) + 2)) / (y ⬝ᵥ (R *ᵥ y) + 1) ^ 2 := by
      field_simp [hden.ne']
      ring
    rw [hident] at hbad
    have hneg : -((y ⬝ᵥ y) ^ 2 * (y ⬝ᵥ (R *ᵥ y) + 2)) / (y ⬝ᵥ (R *ᵥ y) + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hden)
    linarith
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (y j))).mp hyy i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

theorem onesMatrix_mulVec {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    onesMatrix ι *ᵥ x = (onesVec ι ⬝ᵥ x) • onesVec ι := by
  ext i
  simp [mulVec, dotProduct]

theorem dotProduct_onesMatrix_mulVec {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ (onesMatrix ι *ᵥ x) = (onesVec ι ⬝ᵥ x) ^ 2 := by
  rw [onesMatrix_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_onesVec, onesVec_dotProduct, sq]

/-- Uniqueness characterization of $(\mathbf{p}(\Gamma), \sigma^2(\Gamma))$ from the linear
system $\Gamma \mathbf{p} = 2\sigma^2 \mathbf{1}$ and $\mathbf{1}^\top \mathbf{p} = 1$. -/
theorem eq_resistanceCurvature_and_resistanceRadius_of_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {p : ι → ℝ} {s : ℝ}
    (hmul : Γ *ᵥ p = (2 * s) • onesVec ι) (hsum : onesVec ι ⬝ᵥ p = 1) :
    resistanceCurvature Γ = p ∧ resistanceRadius Γ = s := by
  have hcm : cayleyMenger Γ *ᵥ Sum.elim p (fun _ : Unit ↦ s) =
      Sum.elim (0 : ι → ℝ) (fun _ : Unit ↦ (1 : ℝ)) := by
    rw [cayleyMenger_def, Matrix.blockBorder_mulVec]
    ext (i | ⟨⟩)
    · simp only [Sum.elim_inl, Pi.add_apply, smul_mulVec, hmul, Pi.smul_apply, smul_eq_mul,
        onesVec_apply, Pi.zero_apply]
      ring
    · simp [hsum]
  have hinv := congrArg ((cayleyMenger Γ)⁻¹ *ᵥ ·) hcm
  rw [mulVec_mulVec, inv_mul_cayleyMenger hΓ, one_mulVec,
    inv_cayleyMenger_eq_blockBorder hΓ.isSymm, Matrix.blockBorder_mulVec] at hinv
  constructor
  · ext i
    have hi := congrFun hinv (Sum.inl i)
    simpa using hi.symm
  · have hu := congrFun hinv (Sum.inr ())
    simpa using hu.symm

/-- Equality in the variational formula at the resistance curvature vector:
$\frac{1}{2}\mathbf{p}^\top \Gamma \mathbf{p} = \sigma^2(\Gamma)$. -/
theorem half_quad_resistanceCurvature {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    (1 / 2 : ℝ) * (resistanceCurvature Γ ⬝ᵥ (Γ *ᵥ resistanceCurvature Γ)) =
      resistanceRadius Γ := by
  rw [variogram_mulVec_resistanceCurvature hΓ, dotProduct_smul, smul_eq_mul,
    resistanceCurvature_dotProduct_onesVec hΓ]
  ring

/-- Variational upper bound (`arxiv_v1.tex:772`): for any $\mathbf{x} \in \mathbb{R}^\iota$ with
$\mathbf{1}^\top \mathbf{x} = 1$,
$\frac{1}{2}\mathbf{x}^\top \Gamma \mathbf{x} \le \sigma^2(\Gamma)$,
with equality at $\mathbf{x} = \mathbf{p}(\Gamma)$. -/
theorem half_quad_le_resistanceRadius {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {x : ι → ℝ} (hx : onesVec ι ⬝ᵥ x = 1) :
    (1 / 2 : ℝ) * (x ⬝ᵥ (Γ *ᵥ x)) ≤ resistanceRadius Γ := by
  let p := resistanceCurvature Γ
  let v := x - p
  have hv_orth : onesVec ι ⬝ᵥ v = 0 := by
    dsimp only [v, p]
    rw [dotProduct_sub, hx, onesVec_dotProduct_resistanceCurvature hΓ, sub_self]
  have hx_eq : x = p + v := by
    ext i; simp [v]
  have hcross1 : v ⬝ᵥ (Γ *ᵥ p) = 0 := by
    rw [variogram_mulVec_resistanceCurvature hΓ, dotProduct_smul, smul_eq_mul,
      dotProduct_comm, hv_orth, mul_zero]
  have hcross2 : p ⬝ᵥ (Γ *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hΓ.isSymm.eq,
      variogram_mulVec_resistanceCurvature hΓ, smul_dotProduct, smul_eq_mul, hv_orth, mul_zero]
  have hquad : x ⬝ᵥ (Γ *ᵥ x) = 2 * resistanceRadius Γ + v ⬝ᵥ (Γ *ᵥ v) := by
    rw [hx_eq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross1, hcross2]
    have hp := half_quad_resistanceCurvature hΓ
    linarith
  have hv_nonpos := hΓ.quad_nonpos hv_orth
  linarith

/-- For any index set of cardinality at least $2$ and any variogram $\Gamma$, the resistance
radius is strictly positive: $\sigma^2(\Gamma) > 0$. -/
theorem resistanceRadius_pos_of_two_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) :
    0 < resistanceRadius Γ := by
  have hlt : 1 < Fintype.card ι := by omega
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hlt
  have : Nonempty ι := ⟨i⟩
  let x : ι → ℝ := (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1
  have hx : onesVec ι ⬝ᵥ x = 1 := by
    simp only [x, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single,
      onesVec_apply, mul_one]
    norm_num
  have hquad : x ⬝ᵥ (Γ *ᵥ x) = (1 / 2 : ℝ) * Γ i j := by
    simp only [x, mulVec_add, mulVec_smul, mulVec_single, MulOpposite.op_one, one_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      single_dotProduct, Matrix.col_apply, hΓ.diag_eq_zero]
    rw [hΓ.apply_comm j i]
    ring
  have hle := half_quad_le_resistanceRadius hΓ hx
  have hpos := hΓ.pos_of_ne hij
  linarith

/-- Scaling a variogram by $c > 0$ leaves $\mathbf{p}$ unchanged and scales $\sigma^2$ by $c$. -/
theorem resistanceCurvature_and_radius_smul {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {c : ℝ} (hc : 0 < c) :
    resistanceCurvature (c • Γ) = resistanceCurvature Γ ∧
      resistanceRadius (c • Γ) = c * resistanceRadius Γ := by
  refine eq_resistanceCurvature_and_resistanceRadius_of_mulVec (hΓ.smul hc) ?_
    (onesVec_dotProduct_resistanceCurvature hΓ)
  rw [smul_mulVec, variogram_mulVec_resistanceCurvature hΓ, smul_smul]
  congr 1
  ring

theorem resistanceRadius_smul {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {c : ℝ} (hc : 0 < c) :
    resistanceRadius (c • Γ) = c * resistanceRadius Γ :=
  (resistanceCurvature_and_radius_smul hΓ hc).2

theorem resistanceCurvature_smul {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {c : ℝ} (hc : 0 < c) :
    resistanceCurvature (c • Γ) = resistanceCurvature Γ :=
  (resistanceCurvature_and_radius_smul hΓ hc).1

/-! ### 3. Proposition 5.1 -/

/-- The correlation matrix $R(\Gamma) := -\frac{1}{2\sigma^2(\Gamma)}\Gamma +
\mathbf{1}\mathbf{1}^\top$ associated to a variogram $\Gamma$ (`arxiv_v1.tex:745`). -/
def corrOfVariogram {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(1 / (2 * resistanceRadius Γ)) • Γ + onesMatrix (Fin d)

theorem corrOfVariogram_def {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    corrOfVariogram Γ = -(1 / (2 * resistanceRadius Γ)) • Γ + onesMatrix (Fin d) := by rfl

@[simp]
theorem corrOfVariogram_apply {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    corrOfVariogram Γ i j = -(1 / (2 * resistanceRadius Γ)) * Γ i j + 1 := by
  simp [corrOfVariogram]

/-- The variogram matrix $\Gamma(R) := 2(\mathbf{1}\mathbf{1}^\top - R)$ associated to a
correlation matrix $R$ (`arxiv_v1.tex:745`). -/
def variogramOfCorr {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • (onesMatrix (Fin d) - R)

theorem variogramOfCorr_def {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    variogramOfCorr R = (2 : ℝ) • (onesMatrix (Fin d) - R) := by rfl

@[simp]
theorem variogramOfCorr_apply {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    variogramOfCorr R i j = 2 * (1 - R i j) := by
  simp [variogramOfCorr]

private theorem corrOfVariogram_mulVec_curvature {d : ℕ} (hd : 2 ≤ d)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogram Γ) :
    corrOfVariogram Γ *ᵥ resistanceCurvature Γ = 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hσ : 0 < resistanceRadius Γ :=
    resistanceRadius_pos_of_two_le (by simpa using hd) hΓ
  have hσ_ne : resistanceRadius Γ ≠ 0 := hσ.ne'
  rw [corrOfVariogram_def, add_mulVec, smul_mulVec, variogram_mulVec_resistanceCurvature hΓ,
    onesMatrix_mulVec, onesVec_dotProduct_resistanceCurvature hΓ, smul_smul, one_smul]
  have hcoeff : -(1 / (2 * resistanceRadius Γ)) * (2 * resistanceRadius Γ) = -1 := by
    field_simp
  rw [hcoeff, neg_one_smul, neg_add_cancel]

/-- **Proposition 5.1, forward direction (`\label{prop: R and Gamma}`, `arxiv_v1.tex:744-749`)**:
for any variogram $\Gamma \in \mathcal{D}^d$ ($d \ge 2$), the matrix
$R(\Gamma) = -\frac{1}{2\sigma^2}\Gamma + \mathbf{1}\mathbf{1}^\top$ is a correlation matrix
($R(\Gamma) \in \mathcal{E}_d$) of rank $d - 1$ with
$\ker(R(\Gamma)) = \mathrm{span}(\mathbf{p}(\Gamma))$ and
$\mathbf{1}^\top \mathbf{p}(\Gamma) \neq 0$. -/
theorem corrOfVariogram_props {d : ℕ} (hd : 2 ≤ d)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogram Γ) :
    corrOfVariogram Γ ∈ Matrix.elliptope d ∧
      (corrOfVariogram Γ).rank = d - 1 ∧
      LinearMap.ker (corrOfVariogram Γ).mulVecLin =
        Submodule.span ℝ {resistanceCurvature Γ} ∧
      onesVec (Fin d) ⬝ᵥ resistanceCurvature Γ ≠ 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hσ : 0 < resistanceRadius Γ :=
    resistanceRadius_pos_of_two_le (by simpa using hd) hΓ
  let R := corrOfVariogram Γ
  let p := resistanceCurvature Γ
  have hR_symm : R.IsSymm := by
    rw [show R = -(1 / (2 * resistanceRadius Γ)) • Γ + onesMatrix (Fin d) from rfl]
    exact (hΓ.isSymm.smul _).add (isSymm_onesMatrix (Fin d))
  have hRp : R *ᵥ p = 0 := corrOfVariogram_mulVec_curvature hd hΓ
  have hquad_decomp : ∀ y : Fin d → ℝ,
      let x := y - (onesVec (Fin d) ⬝ᵥ y) • p
      onesVec (Fin d) ⬝ᵥ x = 0 ∧
        y ⬝ᵥ (R *ᵥ y) = -(1 / (2 * resistanceRadius Γ)) * (x ⬝ᵥ (Γ *ᵥ x)) := by
    intro y
    let c := onesVec (Fin d) ⬝ᵥ y
    let x := y - c • p
    have hx_orth : onesVec (Fin d) ⬝ᵥ x = 0 := by
      dsimp only [x, c, p]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, onesVec_dotProduct_resistanceCurvature hΓ,
        mul_one, sub_self]
    have hy_eq : y = x + c • p := by
      ext i; simp [x]
    have hRy : R *ᵥ y = R *ᵥ x := by
      rw [hy_eq, mulVec_add, mulVec_smul, hRp, smul_zero, add_zero]
    have hpRx : p ⬝ᵥ (R *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hR_symm.eq, hRp, zero_dotProduct]
    have hRx : R *ᵥ x = -(1 / (2 * resistanceRadius Γ)) • (Γ *ᵥ x) := by
      rw [show R = -(1 / (2 * resistanceRadius Γ)) • Γ + onesMatrix (Fin d) from rfl,
        add_mulVec, smul_mulVec, onesMatrix_mulVec, hx_orth, zero_smul, add_zero]
    refine ⟨hx_orth, ?_⟩
    calc
      y ⬝ᵥ (R *ᵥ y) = y ⬝ᵥ (R *ᵥ x) := by rw [hRy]
      _ = (x + c • p) ⬝ᵥ (R *ᵥ x) := by rw [hy_eq]
      _ = x ⬝ᵥ (R *ᵥ x) := by rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hpRx, mul_zero,
            add_zero]
      _ = -(1 / (2 * resistanceRadius Γ)) * (x ⬝ᵥ (Γ *ᵥ x)) := by
            rw [hRx, dotProduct_smul, smul_eq_mul]
  have hR_psd : R.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hR_symm) fun y ↦ ?_
    rw [star_trivial]
    obtain ⟨hx_orth, hq⟩ := hquad_decomp y
    rw [hq]
    have hnonpos := hΓ.quad_nonpos hx_orth
    have hpos : 0 < 1 / (2 * resistanceRadius Γ) := by positivity
    nlinarith
  have hR_std : R.IsStandardized := by
    rw [Matrix.isStandardized_iff]
    intro i
    simp [R, hΓ.diag_eq_zero i]
  have hR_mem : R ∈ Matrix.elliptope d := Matrix.mem_elliptope_iff.mpr ⟨hR_psd, hR_std⟩
  have hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {p} := by
    ext y
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hRy0
      obtain ⟨hx_orth, hq⟩ := hquad_decomp y
      have hq0 : -(1 / (2 * resistanceRadius Γ)) *
          ((y - (onesVec (Fin d) ⬝ᵥ y) • p) ⬝ᵥ (Γ *ᵥ (y - (onesVec (Fin d) ⬝ᵥ y) • p))) = 0 := by
        rw [← hq, hRy0, dotProduct_zero]
      have hcoeff_ne : -(1 / (2 * resistanceRadius Γ)) ≠ 0 := by
        have : 0 < 1 / (2 * resistanceRadius Γ) := by positivity
        linarith
      have hxquad : (y - (onesVec (Fin d) ⬝ᵥ y) • p) ⬝ᵥ
          (Γ *ᵥ (y - (onesVec (Fin d) ⬝ᵥ y) • p)) = 0 :=
        (mul_eq_zero.mp hq0).resolve_left hcoeff_ne
      have hx0 : y - (onesVec (Fin d) ⬝ᵥ y) • p = 0 := (hΓ.quad_eq_zero_iff hx_orth).mp hxquad
      exact ⟨onesVec (Fin d) ⬝ᵥ y, (sub_eq_zero.mp hx0).symm⟩
    · rintro ⟨c, rfl⟩
      rw [mulVec_smul, hRp, smul_zero]
  have hp_sum : onesVec (Fin d) ⬝ᵥ p ≠ 0 := by
    rw [onesVec_dotProduct_resistanceCurvature hΓ]
    norm_num
  have hR_star : R ∈ gaussianElliptopeBoundaryStar d := ⟨hR_mem, p, hker, hp_sum⟩
  exact ⟨hR_mem, rank_eq_sub_one_of_mem_gaussianElliptopeBoundaryStar hR_star, hker, hp_sum⟩

theorem corrOfVariogram_mem_gaussianElliptopeBoundaryStar {d : ℕ} (hd : 2 ≤ d)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogram Γ) :
    corrOfVariogram Γ ∈ gaussianElliptopeBoundaryStar d := by
  obtain ⟨hmem, _, hker, hp⟩ := corrOfVariogram_props hd hΓ
  exact ⟨hmem, resistanceCurvature Γ, hker, hp⟩

/-- **Proposition 5.1, converse direction (`\label{prop: R and Gamma}`, `arxiv_v1.tex:745-751`)**:
if $R \in \mathcal{E}_d$ ($d \ge 2$) is a correlation matrix with
$\ker(R) = \mathrm{span}(\mathbf{w})$ and $\mathbf{1}^\top \mathbf{w} \neq 0$ (which
automatically implies $\mathrm{rank}(R) = d - 1$ via
`rank_eq_sub_one_of_mem_gaussianElliptopeBoundaryStar`), then
$\Gamma(R) = 2(\mathbf{1}\mathbf{1}^\top - R)$ is a variogram with $\sigma^2(\Gamma(R)) = 1$ and
$\mathbf{p}(\Gamma(R)) = \mathbf{w} / (\mathbf{1}^\top \mathbf{w})$. -/
theorem variogramOfCorr_props {d : ℕ} (hd : 2 ≤ d)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.elliptope d)
    {w : Fin d → ℝ}
    (hker : LinearMap.ker R.mulVecLin = Submodule.span ℝ {w})
    (hw : onesVec (Fin d) ⬝ᵥ w ≠ 0) :
    IsVariogram (variogramOfCorr R) ∧
      resistanceRadius (variogramOfCorr R) = 1 ∧
      resistanceCurvature (variogramOfCorr R) = (onesVec (Fin d) ⬝ᵥ w)⁻¹ • w := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hR_psd : R.PosSemidef := Matrix.posSemidef_of_mem_elliptope hR
  have hR_symm : R.IsSymm := Matrix.isSymm_of_mem_elliptope hR
  have hΓ : IsVariogram (variogramOfCorr R) := by
    rw [isVariogram_def]
    refine ⟨((isSymm_onesMatrix (Fin d)).sub hR_symm).smul 2, fun i ↦ ?_, fun x hx horth ↦ ?_⟩
    · simp [Matrix.diag_eq_one_of_mem_elliptope hR i]
    · have hquad : x ⬝ᵥ (variogramOfCorr R *ᵥ x) = -2 * (x ⬝ᵥ (R *ᵥ x)) := by
        rw [variogramOfCorr_def, smul_mulVec, sub_mulVec, onesMatrix_mulVec, horth, zero_smul,
          zero_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul]
        ring
      rw [hquad]
      have hnonneg : 0 ≤ x ⬝ᵥ (R *ᵥ x) := by
        simpa [star_trivial] using hR_psd.dotProduct_mulVec_nonneg x
      have hne : x ⬝ᵥ (R *ᵥ x) ≠ 0 := by
        intro h0
        have hRx : R *ᵥ x = 0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hR_psd h0
        have hx_span : x ∈ Submodule.span ℝ {w} := by
          rw [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
          exact hRx
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_span
        have hcw : c * (onesVec (Fin d) ⬝ᵥ w) = 0 := by
          rw [← smul_eq_mul, ← dotProduct_smul, hc, horth]
        have hc0 : c = 0 := (mul_eq_zero.mp hcw).resolve_right hw
        exact hx (by rw [← hc, hc0, zero_smul])
      have hpos : 0 < x ⬝ᵥ (R *ᵥ x) := lt_of_le_of_ne hnonneg hne.symm
      linarith
  have hRw : R *ᵥ w = 0 := by
    have hmem : w ∈ LinearMap.ker R.mulVecLin := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton w)
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hmem
  let p : Fin d → ℝ := (onesVec (Fin d) ⬝ᵥ w)⁻¹ • w
  have hp_sum : onesVec (Fin d) ⬝ᵥ p = 1 := by
    dsimp only [p]
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  have hp_mul : variogramOfCorr R *ᵥ p = ((2 : ℝ) * 1) • onesVec (Fin d) := by
    rw [variogramOfCorr_def, smul_mulVec, sub_mulVec, onesMatrix_mulVec, hp_sum, one_smul]
    have hRp : R *ᵥ p = 0 := by
      simp [p, mulVec_smul, hRw]
    rw [hRp, sub_zero, mul_one]
  obtain ⟨hcurv, hrad⟩ := eq_resistanceCurvature_and_resistanceRadius_of_mulVec hΓ hp_mul hp_sum
  exact ⟨hΓ, hrad, hcurv⟩

/-! ### 4. Proposition 5.2 -/

/-- **Proposition 5.2, scaled-boundary expression (`\label{PROP:ELLIPTOPE}`,
`arxiv_v1.tex:759-767`)**: for $d \ge 2$,
$\mathcal{F}_d = \bigcup_{t \in (0, 1]} 2t(\mathbf{1}\mathbf{1}^\top - \partial\mathcal{E}_d^*)$. -/
theorem hrElliptope_eq_iUnion_scaled {d : ℕ} (hd : 2 ≤ d) :
    hrElliptope d =
      ⋃ t ∈ Set.Ioc (0 : ℝ) 1,
        (fun R ↦ (2 * t) • (onesMatrix (Fin d) - R)) '' gaussianElliptopeBoundaryStar d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  ext Γ
  simp only [mem_hrElliptope_iff, Set.mem_iUnion, Set.mem_image, Set.mem_Ioc, exists_prop]
  constructor
  · rintro ⟨hΓ, hσ_le⟩
    have hσ_pos : 0 < resistanceRadius Γ :=
      resistanceRadius_pos_of_two_le (by simpa using hd) hΓ
    refine ⟨resistanceRadius Γ, ⟨hσ_pos, hσ_le⟩, corrOfVariogram Γ,
      corrOfVariogram_mem_gaussianElliptopeBoundaryStar hd hΓ, ?_⟩
    ext i j
    have hσ_ne : resistanceRadius Γ ≠ 0 := hσ_pos.ne'
    simp only [Matrix.smul_apply, Matrix.sub_apply, onesMatrix_apply, corrOfVariogram_apply,
      smul_eq_mul]
    field_simp
    ring
  · rintro ⟨t, ⟨ht_pos, ht_le⟩, R, hR_star, rfl⟩
    rcases hR_star with ⟨hR_ell, w, hker, hw⟩
    obtain ⟨hΓ0, hrad0, _⟩ := variogramOfCorr_props hd hR_ell hker hw
    have heq : (2 * t) • (onesMatrix (Fin d) - R) = t • variogramOfCorr R := by
      rw [variogramOfCorr_def, smul_smul, mul_comm]
    rw [heq]
    refine ⟨hΓ0.smul ht_pos, ?_⟩
    rw [resistanceRadius_smul hΓ0 ht_pos, hrad0, mul_one]
    exact ht_le

/-- **Proposition 5.2, interior-plus-active-boundary expression (`\label{PROP:ELLIPTOPE}`,
`arxiv_v1.tex:759-773`)**: for $d \ge 2$,
$\mathcal{F}_d = 2(\mathbf{1}\mathbf{1}^\top - (\mathcal{E}_d^\circ \cup
\partial\mathcal{E}_d^*))$. -/
theorem hrElliptope_eq_image_union {d : ℕ} (hd : 2 ≤ d) :
    hrElliptope d =
      (fun R ↦ (2 : ℝ) • (onesMatrix (Fin d) - R)) ''
        (gaussianElliptopeInterior d ∪ gaussianElliptopeBoundaryStar d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  ext Γ
  simp only [mem_hrElliptope_iff, Set.mem_image, Set.mem_union]
  constructor
  · rintro ⟨hΓ, hσ_le⟩
    have hσ_pos : 0 < resistanceRadius Γ :=
      resistanceRadius_pos_of_two_le (by simpa using hd) hΓ
    rcases eq_or_lt_of_le hσ_le with hσ_eq | hσ_lt
    · refine ⟨corrOfVariogram Γ, Or.inr (corrOfVariogram_mem_gaussianElliptopeBoundaryStar hd hΓ),
        ?_⟩
      ext i j
      simp [corrOfVariogram_apply, hσ_eq]
    · let R : Matrix (Fin d) (Fin d) ℝ := -(1 / 2 : ℝ) • Γ + onesMatrix (Fin d)
      have hR_eq : (2 : ℝ) • (onesMatrix (Fin d) - R) = Γ := by
        ext i j
        simp [R]
      refine ⟨R, Or.inl ⟨?_, ?_⟩, hR_eq⟩
      · -- Positive definiteness via `R = σ² • corrOfVariogram Γ + (1 - σ²) • onesMatrix (Fin d)`
        obtain ⟨hR0_ell, _, hR0_ker, _⟩ := corrOfVariogram_props hd hΓ
        have hR0_psd := Matrix.posSemidef_of_mem_elliptope hR0_ell
        have hR_symm : R.IsSymm := (hΓ.isSymm.smul _).add (isSymm_onesMatrix (Fin d))
        have hR_decomp : R = resistanceRadius Γ • corrOfVariogram Γ +
            (1 - resistanceRadius Γ) • onesMatrix (Fin d) := by
          ext i j
          have hσ_ne : resistanceRadius Γ ≠ 0 := hσ_pos.ne'
          simp only [R, Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply,
            corrOfVariogram_apply, smul_eq_mul]
          field_simp
          ring
        refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hR_symm) fun y hy ↦ ?_
        rw [star_trivial, hR_decomp, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_onesMatrix_mulVec]
        have hterm1 : 0 ≤ y ⬝ᵥ (corrOfVariogram Γ *ᵥ y) := by
          simpa [star_trivial] using hR0_psd.dotProduct_mulVec_nonneg y
        have hterm2 : 0 ≤ (onesVec (Fin d) ⬝ᵥ y) ^ 2 := sq_nonneg _
        have h1mσ : 0 < 1 - resistanceRadius Γ := sub_pos.mpr hσ_lt
        have hnonneg : 0 ≤ resistanceRadius Γ * (y ⬝ᵥ (corrOfVariogram Γ *ᵥ y)) +
            (1 - resistanceRadius Γ) * (onesVec (Fin d) ⬝ᵥ y) ^ 2 := by
          nlinarith
        refine lt_of_le_of_ne hnonneg (fun h0 ↦ ?_)
        have ht1_zero : y ⬝ᵥ (corrOfVariogram Γ *ᵥ y) = 0 := by nlinarith
        have ht2_zero : (onesVec (Fin d) ⬝ᵥ y) ^ 2 = 0 := by nlinarith
        have hy_orth : onesVec (Fin d) ⬝ᵥ y = 0 := sq_eq_zero_iff.mp ht2_zero
        have hR0y : corrOfVariogram Γ *ᵥ y = 0 :=
          posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hR0_psd ht1_zero
        have hy_span : y ∈ Submodule.span ℝ {resistanceCurvature Γ} := by
          rw [← hR0_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
          exact hR0y
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_span
        have hc0 : c = 0 := by
          have h1 := congrArg (onesVec (Fin d) ⬝ᵥ ·) hc
          rw [dotProduct_smul, onesVec_dotProduct_resistanceCurvature hΓ, smul_eq_mul, mul_one,
            hy_orth] at h1
          exact h1
        exact hy (by rw [← hc, hc0, zero_smul])
      · rw [Matrix.isStandardized_iff]
        intro i
        simp [R, hΓ.diag_eq_zero i]
  · rintro ⟨R, hR_int | hR_star, rfl⟩
    · rcases hR_int with ⟨hR_pd, hR_std⟩
      have hR_symm : R.IsSymm := isHermitian_iff_isSymm.mp hR_pd.isHermitian
      have hΓ : IsVariogram ((2 : ℝ) • (onesMatrix (Fin d) - R)) := by
        rw [isVariogram_def]
        refine ⟨((isSymm_onesMatrix (Fin d)).sub hR_symm).smul 2, fun i ↦ ?_, fun x hx horth ↦ ?_⟩
        · simp [hR_std.diag_apply i]
        · have hquad : x ⬝ᵥ (((2 : ℝ) • (onesMatrix (Fin d) - R)) *ᵥ x) =
              -2 * (x ⬝ᵥ (R *ᵥ x)) := by
            rw [smul_mulVec, sub_mulVec, onesMatrix_mulVec, horth, zero_smul, zero_sub,
              dotProduct_smul, dotProduct_neg, smul_eq_mul]
            ring
          rw [hquad]
          have hpos : 0 < x ⬝ᵥ (R *ᵥ x) := by
            simpa [star_trivial] using hR_pd.dotProduct_mulVec_pos hx
          linarith
      refine ⟨hΓ, ?_⟩
      let Γ' := (2 : ℝ) • (onesMatrix (Fin d) - R)
      let p := resistanceCurvature Γ'
      have hp_ne : p ≠ 0 := by
        intro h0
        have h1 := onesVec_dotProduct_resistanceCurvature hΓ
        simp [p, Γ', h0] at h1
      have hp_pos : 0 < p ⬝ᵥ (R *ᵥ p) := by
        simpa [star_trivial] using hR_pd.dotProduct_mulVec_pos hp_ne
      have hR_from_Γ : R = onesMatrix (Fin d) - (1 / 2 : ℝ) • Γ' := by
        ext i j
        simp [Γ']
      have hp_val : p ⬝ᵥ (R *ᵥ p) = 1 - resistanceRadius Γ' := by
        rw [hR_from_Γ, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          dotProduct_onesMatrix_mulVec, onesVec_dotProduct_resistanceCurvature hΓ, one_pow,
          half_quad_resistanceCurvature hΓ]
      linarith
    · rcases hR_star with ⟨hR_ell, w, hker, hw⟩
      obtain ⟨hΓ, hrad, _⟩ := variogramOfCorr_props hd hR_ell hker hw
      rw [← variogramOfCorr_def]
      exact ⟨hΓ, by rw [hrad]⟩

/-- Upper-triangular projection form of Proposition 5.2 (first expression) in
$\mathbb{R}^{\binom{d}{2}}$ (`arxiv_v1.tex:757-759`). -/
theorem upperTriProj_image_hrElliptope_eq_union {d : ℕ} (hd : 2 ≤ d) :
    upperTriProj d '' hrElliptope d =
      (fun R ↦ upperTriProj d ((2 : ℝ) • (onesMatrix (Fin d) - R))) ''
        (gaussianElliptopeInterior d ∪ gaussianElliptopeBoundaryStar d) := by
  rw [hrElliptope_eq_image_union hd, Set.image_image]

/-- Upper-triangular projection form of Proposition 5.2 (second expression) in
$\mathbb{R}^{\binom{d}{2}}$ (`arxiv_v1.tex:757-759`). -/
theorem upperTriProj_image_hrElliptope_eq_iUnion_scaled {d : ℕ} (hd : 2 ≤ d) :
    upperTriProj d '' hrElliptope d =
      ⋃ t ∈ Set.Ioc (0 : ℝ) 1,
        (fun R ↦ upperTriProj d ((2 * t) • (onesMatrix (Fin d) - R))) ''
          gaussianElliptopeBoundaryStar d := by
  rw [hrElliptope_eq_iUnion_scaled hd, Set.image_iUnion₂]
  refine Set.iUnion₂_congr fun t _ ↦ ?_
  rw [Set.image_image]

/-! ### 5. Example 5 ($d = 3$, `arxiv_v1.tex:777-799`) -/

/-- The Heron-type discriminant
$\Delta(\Gamma) = 2ab + 2ac + 2bc - a^2 - b^2 - c^2$ of a $3 \times 3$ variogram with
$(a, b, c) = (\Gamma_{01}, \Gamma_{02}, \Gamma_{12})$. -/
private def heronDisc3 (Γ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let a := Γ 0 1
  let b := Γ 0 2
  let c := Γ 1 2
  2 * a * b + 2 * a * c + 2 * b * c - a ^ 2 - b ^ 2 - c ^ 2

private theorem det_sigmaK_two_fin3 {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ) :
    (sigmaK Γ 2).det = (1 / 4 : ℝ) * heronDisc3 Γ := by
  let e : Fin 2 ≃ {i : Fin 3 // i ≠ 2} :=
    { toFun := fun k ↦ if k = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      invFun := fun i ↦ if i.1 = 0 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | exact absurd rfl hi | rfl }
  rw [← Matrix.det_submatrix_equiv_self e (sigmaK Γ 2), Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, sigmaK_apply, hΓ.diag_eq_zero, heronDisc3]
  rw [hΓ.apply_comm 2 0, hΓ.apply_comm 2 1, hΓ.apply_comm 1 0]
  ring

private theorem heronDisc3_pos {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ) :
    0 < heronDisc3 Γ := by
  have hpos := (posDef_sigmaK hΓ 2).det_pos
  rw [det_sigmaK_two_fin3 hΓ] at hpos
  linarith

private theorem det_cayleyMenger_fin3 {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ) :
    (cayleyMenger Γ).det = -(1 / 4 : ℝ) * heronDisc3 Γ := by
  rw [det_cayleyMenger_eq_neg_det_sigmaK (hΓ.diag_eq_zero 2), det_sigmaK_two_fin3 hΓ]
  ring

private def precisionMatrix3Explicit (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let a := Γ 0 1
  let b := Γ 0 2
  let c := Γ 1 2
  let Δ := heronDisc3 Γ
  Matrix.of ![
    ![4 * c / Δ, -2 * (b + c - a) / Δ, -2 * (a + c - b) / Δ],
    ![-2 * (b + c - a) / Δ, 4 * b / Δ, -2 * (a + b - c) / Δ],
    ![-2 * (a + c - b) / Δ, -2 * (a + b - c) / Δ, 4 * a / Δ]
  ]

private def resistanceCurvature3Explicit (Γ : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  let a := Γ 0 1
  let b := Γ 0 2
  let c := Γ 1 2
  let Δ := heronDisc3 Γ
  ![c * (a + b - c) / Δ, b * (a + c - b) / Δ, a * (b + c - a) / Δ]

private def resistanceRadius3Explicit (Γ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Γ 0 1 * Γ 0 2 * Γ 1 2 / heronDisc3 Γ

private theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem cayleyMenger_fin3_mul_inl_inl {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ)
    (i j : Fin 3) :
    (cayleyMenger Γ *
      Matrix.blockBorder (precisionMatrix3Explicit Γ)
        (resistanceCurvature3Explicit Γ) (resistanceRadius3Explicit Γ))
      (Sum.inl i) (Sum.inl j) =
      (1 : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ) (Sum.inl i) (Sum.inl j) := by
  have hΔ : heronDisc3 Γ ≠ 0 := (heronDisc3_pos hΓ).ne'
  have h00 := hΓ.diag_eq_zero 0; have h11 := hΓ.diag_eq_zero 1; have h22 := hΓ.diag_eq_zero 2
  have h10 := hΓ.apply_comm 1 0; have h20 := hΓ.apply_comm 2 0; have h21 := hΓ.apply_comm 2 1
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique,
    cayleyMenger_inl_inl, cayleyMenger_inl_inr, Matrix.blockBorder_apply_inl_inl,
    Matrix.blockBorder_apply_inr_inl, Matrix.one_apply, Sum.inl.injEq]
  have hdef : heronDisc3 Γ =
      2 * Γ 0 1 * Γ 0 2 + 2 * Γ 0 1 * Γ 1 2 + 2 * Γ 0 2 * Γ 1 2 -
        Γ 0 1 ^ 2 - Γ 0 2 ^ 2 - Γ 1 2 ^ 2 := rfl
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
  · simp only [Fin.reduceEq, ↓reduceIte, precisionMatrix3Explicit, resistanceCurvature3Explicit,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h00, h11, h22,
      h10, h20, h21]
    field_simp [hΔ]
    rw [hdef]
    ring

private theorem inv_cayleyMenger_fin3 {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ) :
    (cayleyMenger Γ)⁻¹ =
      Matrix.blockBorder (precisionMatrix3Explicit Γ)
        (resistanceCurvature3Explicit Γ) (resistanceRadius3Explicit Γ) := by
  have hΔ : heronDisc3 Γ ≠ 0 := (heronDisc3_pos hΓ).ne'
  have hdef : heronDisc3 Γ =
      2 * Γ 0 1 * Γ 0 2 + 2 * Γ 0 1 * Γ 1 2 + 2 * Γ 0 2 * Γ 1 2 -
        Γ 0 1 ^ 2 - Γ 0 2 ^ 2 - Γ 1 2 ^ 2 := rfl
  have hmul : cayleyMenger Γ *
      Matrix.blockBorder (precisionMatrix3Explicit Γ)
        (resistanceCurvature3Explicit Γ) (resistanceRadius3Explicit Γ) = 1 := by
    have h00 := hΓ.diag_eq_zero 0; have h11 := hΓ.diag_eq_zero 1; have h22 := hΓ.diag_eq_zero 2
    have h10 := hΓ.apply_comm 1 0; have h20 := hΓ.apply_comm 2 0; have h21 := hΓ.apply_comm 2 1
    ext (i | ⟨⟩) (j | ⟨⟩)
    · exact cayleyMenger_fin3_mul_inl_inl hΓ i j
    · rcases fin3_eq i with rfl | rfl | rfl <;>
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique,
          cayleyMenger_inl_inl, cayleyMenger_inl_inr, Matrix.blockBorder_apply_inl_inr,
          Matrix.blockBorder_apply_inr_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
          resistanceCurvature3Explicit, resistanceRadius3Explicit,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h00, h11, h22, h10, h20, h21]
        field_simp [hΔ]
        ring
    · rcases fin3_eq j with rfl | rfl | rfl <;>
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique,
          cayleyMenger_inr_inl, cayleyMenger_inr_inr, Matrix.blockBorder_apply_inl_inl,
          Matrix.blockBorder_apply_inr_inl, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
          precisionMatrix3Explicit, resistanceCurvature3Explicit, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hΔ]
        ring
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique,
        cayleyMenger_inr_inl, cayleyMenger_inr_inr, Matrix.blockBorder_apply_inl_inr,
        Matrix.blockBorder_apply_inr_inr, Matrix.one_apply_eq, resistanceCurvature3Explicit,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hΔ]
      rw [hdef]
      ring
  have h := congrArg ((cayleyMenger Γ)⁻¹ * ·) hmul
  rw [← Matrix.mul_assoc, inv_mul_cayleyMenger hΓ, Matrix.one_mul, Matrix.mul_one] at h
  exact h.symm

private theorem precisionMatrix_fin3_eq {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ) :
    precisionMatrix Γ = precisionMatrix3Explicit Γ := by
  ext i j
  rw [precisionMatrix_apply, inv_cayleyMenger_fin3 hΓ, Matrix.blockBorder_apply_inl_inl]

private theorem resistanceCurvature_fin3_eq {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ) :
    resistanceCurvature Γ = resistanceCurvature3Explicit Γ := by
  ext i
  rw [resistanceCurvature_apply, inv_cayleyMenger_fin3 hΓ, Matrix.blockBorder_apply_inl_inr]

private theorem resistanceRadius_fin3_eq {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ) :
    resistanceRadius Γ = resistanceRadius3Explicit Γ := by
  rw [resistanceRadius_def, inv_cayleyMenger_fin3 hΓ, Matrix.blockBorder_apply_inr_inr]

/-- **Example 5, $\mathrm{EMTP}_2$ characterization for $d = 3$ (`arxiv_v1.tex:787`)**:
for any $3 \times 3$ variogram $\Gamma$, the Hüsler–Reiss distribution is $\mathrm{EMTP}_2$ if
and only if its resistance curvature vector $\mathbf{p}(\Gamma)$ is entrywise nonnegative. -/
theorem isEMTP2_iff_resistanceCurvature_nonneg_fin3
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ) :
    IsEMTP2 Γ ↔ ∀ i : Fin 3, 0 ≤ resistanceCurvature Γ i := by
  have hΔ : 0 < heronDisc3 Γ := heronDisc3_pos hΓ
  have ha : 0 < Γ 0 1 := hΓ.pos_of_ne (by decide)
  have hb : 0 < Γ 0 2 := hΓ.pos_of_ne (by decide)
  have hc : 0 < Γ 1 2 := hΓ.pos_of_ne (by decide)
  rw [isEMTP2_iff, precisionMatrix_fin3_eq hΓ, resistanceCurvature_fin3_eq hΓ]
  constructor
  · intro h i
    rcases fin3_eq i with rfl | rfl | rfl
    · have h12 := h 1 2 (by decide)
      simp only [precisionMatrix3Explicit, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val]
        at h12
      simp only [resistanceCurvature3Explicit, Matrix.cons_val_zero]
      have hnum : 0 ≤ Γ 0 1 + Γ 0 2 - Γ 1 2 := by
        have h' : -2 * (Γ 0 1 + Γ 0 2 - Γ 1 2) ≤ 0 := (div_nonpos_iff.mp h12).elim
          (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ h1)
        linarith
      exact div_nonneg (mul_nonneg hc.le hnum) hΔ.le
    · have h02 := h 0 2 (by decide)
      simp only [precisionMatrix3Explicit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val]
        at h02
      simp only [resistanceCurvature3Explicit, Matrix.cons_val_one]
      have hnum : 0 ≤ Γ 0 1 + Γ 1 2 - Γ 0 2 := by
        have h' : -2 * (Γ 0 1 + Γ 1 2 - Γ 0 2) ≤ 0 := (div_nonpos_iff.mp h02).elim
          (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ h1)
        linarith
      exact div_nonneg (mul_nonneg hb.le hnum) hΔ.le
    · have h01 := h 0 1 (by decide)
      simp only [precisionMatrix3Explicit, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01
      simp only [resistanceCurvature3Explicit, Matrix.cons_val]
      have hnum : 0 ≤ Γ 0 2 + Γ 1 2 - Γ 0 1 := by
        have h' : -2 * (Γ 0 2 + Γ 1 2 - Γ 0 1) ≤ 0 := (div_nonpos_iff.mp h01).elim
          (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ h1)
        linarith
      exact div_nonneg (mul_nonneg ha.le hnum) hΔ.le
  · intro hp i j hij
    have hp0 := hp 0
    have hp1 := hp 1
    have hp2 := hp 2
    simp only [resistanceCurvature3Explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hp0 hp1 hp2
    have hnum0 : 0 ≤ Γ 0 1 + Γ 0 2 - Γ 1 2 :=
      nonneg_of_mul_nonneg_right
        ((div_nonneg_iff.mp hp0).elim (fun ⟨h1, _⟩ ↦ h1) (fun ⟨_, h2⟩ ↦ by linarith)) hc
    have hnum1 : 0 ≤ Γ 0 1 + Γ 1 2 - Γ 0 2 :=
      nonneg_of_mul_nonneg_right
        ((div_nonneg_iff.mp hp1).elim (fun ⟨h1, _⟩ ↦ h1) (fun ⟨_, h2⟩ ↦ by linarith)) hb
    have hnum2 : 0 ≤ Γ 0 2 + Γ 1 2 - Γ 0 1 :=
      nonneg_of_mul_nonneg_right
        ((div_nonneg_iff.mp hp2).elim (fun ⟨h1, _⟩ ↦ h1) (fun ⟨_, h2⟩ ↦ by linarith)) ha
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
    any_goals exact absurd rfl hij
    all_goals
      simp only [precisionMatrix3Explicit, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le

/-! #### Reindexing invariance and explicit 1D/2D/3D exponent measure densities -/

private theorem hrExponentDensity_submatrix_equiv {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Γ : Matrix ι ι ℝ} (e : κ ≃ ι) (y : ι → ℝ) :
    hrExponentDensity (Γ.submatrix e e) (y ∘ e) = hrExponentDensity Γ y := by
  let eS : κ ⊕ Unit ≃ ι ⊕ Unit := e.sumCongr (Equiv.refl Unit)
  have hcm : cayleyMenger (Γ.submatrix e e) = (cayleyMenger Γ).submatrix eS eS := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [eS]
  have hdet : (cayleyMenger (Γ.submatrix e e)).det = (cayleyMenger Γ).det := by
    rw [hcm, Matrix.det_submatrix_equiv_self]
  have hinv : (cayleyMenger (Γ.submatrix e e))⁻¹ = (cayleyMenger Γ)⁻¹.submatrix eS eS := by
    rw [hcm]
    exact Matrix.inv_submatrix_equiv (cayleyMenger Γ) eS eS
  have hcard : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  have hv : Sum.elim (y ∘ e) (fun _ : Unit ↦ (1 : ℝ)) =
      (Sum.elim y (fun _ : Unit ↦ (1 : ℝ))) ∘ eS := by
    ext (i | ⟨⟩) <;> rfl
  have hquad : Sum.elim (y ∘ e) (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        ((cayleyMenger (Γ.submatrix e e))⁻¹ *ᵥ Sum.elim (y ∘ e) (fun _ : Unit ↦ (1 : ℝ))) =
      Sum.elim y (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        ((cayleyMenger Γ)⁻¹ *ᵥ Sum.elim y (fun _ : Unit ↦ (1 : ℝ))) := by
    rw [hinv, hv]
    simp only [dotProduct, mulVec, Function.comp_apply, Matrix.submatrix_apply]
    have hinner : ∀ a : ι ⊕ Unit,
        (∑ b : κ ⊕ Unit, (cayleyMenger Γ)⁻¹ a (eS b) * Sum.elim y (fun _ ↦ 1) (eS b)) =
        ∑ b : ι ⊕ Unit, (cayleyMenger Γ)⁻¹ a b * Sum.elim y (fun _ ↦ 1) b := fun a ↦
      Equiv.sum_comp eS (fun b ↦ (cayleyMenger Γ)⁻¹ a b * Sum.elim y (fun _ ↦ 1) b)
    simp_rw [hinner]
    exact Equiv.sum_comp eS (fun a ↦ Sum.elim y (fun _ ↦ 1) a *
      ∑ b : ι ⊕ Unit, (cayleyMenger Γ)⁻¹ a b * Sum.elim y (fun _ ↦ 1) b)
  rw [hrExponentDensity_def, hrExponentDensity_def, hdet, hcard, hquad]

private theorem hrExponentDensity_fin1 {Γ : Matrix (Fin 1) (Fin 1) ℝ} (hΓ : IsVariogram Γ)
    (y : Fin 1 → ℝ) :
    hrExponentDensity Γ y = Real.exp (-y 0) := by
  have h00 : Γ 0 0 = 0 := hΓ.diag_eq_zero 0
  have hdet : (cayleyMenger Γ).det = -1 := by
    rw [det_cayleyMenger_eq_neg_det_sigmaK h00]
    have : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun ⟨i, hi⟩ ↦ hi (Fin.eq_zero i)⟩
    rw [Matrix.det_isEmpty]
  have hinv : (cayleyMenger Γ)⁻¹ = cayleyMenger Γ := by
    have hsq : cayleyMenger Γ * cayleyMenger Γ = 1 := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Fintype.sum_sum_type, h00]
      · fin_cases i
        simp [Matrix.mul_apply, Fintype.sum_sum_type, h00]
      · fin_cases j
        simp [Matrix.mul_apply, Fintype.sum_sum_type, h00]
      · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    have h := congrArg ((cayleyMenger Γ)⁻¹ * ·) hsq
    rw [← Matrix.mul_assoc, inv_mul_cayleyMenger hΓ, Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm
  rw [hrExponentDensity_def, hdet, hinv]
  simp only [Fintype.card_fin, Nat.cast_one, sub_self, zpow_zero, div_neg, div_one, neg_neg,
    Real.sqrt_one, one_mul]
  congr 1
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, Fin.default_eq_zero,
    Sum.elim_inl, Sum.elim_inr, cayleyMenger_inl_inl, cayleyMenger_inl_inr, cayleyMenger_inr_inl,
    cayleyMenger_inr_inr, h00]
  ring

private theorem hrExponentDensity_fin2 {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : IsVariogram Γ)
    (y : Fin 2 → ℝ) :
    hrExponentDensity Γ y =
      Real.sqrt (1 / (2 * Real.pi * Γ 0 1)) *
        Real.exp (-(1 / 2 : ℝ) *
          ((y 0 - y 1) ^ 2 / Γ 0 1 + (y 0 + y 1) + Γ 0 1 / 4)) := by
  have h00 : Γ 0 0 = 0 := hΓ.diag_eq_zero 0
  have h11 : Γ 1 1 = 0 := hΓ.diag_eq_zero 1
  have h10 : Γ 1 0 = Γ 0 1 := hΓ.apply_comm 1 0
  have hu : Γ 0 1 ≠ 0 := (hΓ.pos_of_ne (by decide)).ne'
  have hdet : (cayleyMenger Γ).det = -Γ 0 1 := by
    rw [det_cayleyMenger_eq_neg_det_sigmaK h11]
    let e : Fin 1 ≃ {i : Fin 2 // i ≠ 1} :=
      { toFun := fun _ ↦ ⟨0, by decide⟩
        invFun := fun _ ↦ 0
        left_inv := fun k ↦ by fin_cases k; rfl
        right_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | exact absurd rfl hi | rfl }
    rw [← Matrix.det_submatrix_equiv_self e (sigmaK Γ 1), Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, sigmaK_apply, h00, h10]
    ring
  let Θ₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 / Γ 0 1, -(1 / Γ 0 1)], ![-(1 / Γ 0 1), 1 / Γ 0 1]]
  let p₂ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let s₂ : ℝ := Γ 0 1 / 4
  have hinv : (cayleyMenger Γ)⁻¹ = Matrix.blockBorder Θ₂ p₂ s₂ := by
    have hmul : cayleyMenger Γ * Matrix.blockBorder Θ₂ p₂ s₂ = 1 := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique,
            cayleyMenger_inl_inl, cayleyMenger_inl_inr, Matrix.blockBorder_apply_inl_inl,
            Matrix.blockBorder_apply_inr_inl, Matrix.one_apply, Sum.inl.injEq, Fin.reduceEq,
            ↓reduceIte, Θ₂, p₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h00,
            h11, h10]
          field_simp [hu]
          ring
      · rcases fin2_eq i with rfl | rfl <;>
        · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique,
            cayleyMenger_inl_inl, cayleyMenger_inl_inr, Matrix.blockBorder_apply_inl_inr,
            Matrix.blockBorder_apply_inr_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte, p₂, s₂,
            Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11, h10]
          ring
      · rcases fin2_eq j with rfl | rfl <;>
        · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique,
            cayleyMenger_inr_inl, cayleyMenger_inr_inr, Matrix.blockBorder_apply_inl_inl,
            Matrix.blockBorder_apply_inr_inl, Matrix.one_apply, reduceCtorEq, ↓reduceIte, Θ₂, p₂,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique,
          cayleyMenger_inr_inl, cayleyMenger_inr_inr, Matrix.blockBorder_apply_inl_inr,
          Matrix.blockBorder_apply_inr_inr, Matrix.one_apply_eq, p₂, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
    have h := congrArg ((cayleyMenger Γ)⁻¹ * ·) hmul
    rw [← Matrix.mul_assoc, inv_mul_cayleyMenger hΓ, Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm
  rw [hrExponentDensity_def, hdet, hinv]
  have hpre : -(2 * Real.pi) ^ (1 - (Fintype.card (Fin 2) : ℤ)) / -Γ 0 1 =
      1 / (2 * Real.pi * Γ 0 1) := by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hz : (1 - (Fintype.card (Fin 2) : ℤ)) = -1 := by norm_num
    rw [hz, _root_.zpow_neg_one]
    field_simp [hpi, hu]
  rw [hpre]
  congr 2
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, Matrix.blockBorder_apply_inl_inl, Matrix.blockBorder_apply_inl_inr,
    Matrix.blockBorder_apply_inr_inl, Matrix.blockBorder_apply_inr_inr, Θ₂, p₂, s₂,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hu]
  ring

private theorem fin3_quad_form {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ)
    (y : Fin 3 → ℝ) :
    Sum.elim y (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        ((cayleyMenger Γ)⁻¹ *ᵥ Sum.elim y (fun _ : Unit ↦ (1 : ℝ))) =
      (precisionMatrix Γ 0 0 * y 0 ^ 2 + precisionMatrix Γ 1 1 * y 1 ^ 2 +
        precisionMatrix Γ 2 2 * y 2 ^ 2 +
        2 * precisionMatrix Γ 0 1 * y 0 * y 1 +
        2 * precisionMatrix Γ 0 2 * y 0 * y 2 +
        2 * precisionMatrix Γ 1 2 * y 1 * y 2) +
      2 * (resistanceCurvature Γ 0 * y 0 + resistanceCurvature Γ 1 * y 1 +
        resistanceCurvature Γ 2 * y 2) +
      resistanceRadius Γ := by
  rw [inv_cayleyMenger_eq_blockBorder hΓ.isSymm]
  have hsymm := isSymm_precisionMatrix hΓ.isSymm
  have h10 : precisionMatrix Γ 1 0 = precisionMatrix Γ 0 1 := (hsymm.apply 1 0).symm
  have h20 : precisionMatrix Γ 2 0 = precisionMatrix Γ 0 2 := (hsymm.apply 2 0).symm
  have h21 : precisionMatrix Γ 2 1 = precisionMatrix Γ 1 2 := (hsymm.apply 2 1).symm
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, Matrix.blockBorder_apply_inl_inl, Matrix.blockBorder_apply_inl_inr,
    Matrix.blockBorder_apply_inr_inl, Matrix.blockBorder_apply_inr_inr, h10, h20, h21]
  ring

private theorem hrMarginalDensity_singleton_fin3 {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ)
    (k : Fin 3) (y : Fin 3 → ℝ) :
    hrMarginalDensity Γ {k} (fun m ↦ y m.1) = Real.exp (-y k) := by
  let e : Fin 1 ≃ ↥({k} : Finset (Fin 3)) :=
    { toFun := fun _ ↦ ⟨k, Finset.mem_singleton_self k⟩
      invFun := fun _ ↦ 0
      left_inv := fun a ↦ by fin_cases a; rfl
      right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (Finset.mem_singleton.mp ha).symm }
  rw [hrMarginalDensity_def, ← hrExponentDensity_submatrix_equiv e (fun m ↦ y m.1)]
  have hΓ1 : IsVariogram ((marginalVariogram Γ {k}).submatrix e e) :=
    (isVariogram_marginalVariogram hΓ {k}).submatrix e.injective
  rw [hrExponentDensity_fin1 hΓ1]
  rfl

private theorem hrMarginalDensity_pair_fin3 {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ)
    {i k : Fin 3} (hik : i ≠ k) (y : Fin 3 → ℝ) :
    hrMarginalDensity Γ ({i} ∪ {k}) (fun m ↦ y m.1) =
      Real.sqrt (1 / (2 * Real.pi * Γ i k)) *
        Real.exp (-(1 / 2 : ℝ) *
          ((y i - y k) ^ 2 / Γ i k + (y i + y k) + Γ i k / 4)) := by
  let e : Fin 2 ≃ ↥(({i} ∪ {k} : Finset (Fin 3))) :=
    { toFun := fun a ↦ if a = 0 then ⟨i, by simp⟩ else ⟨k, by simp⟩
      invFun := fun m ↦ if m.1 = i then 0 else 1
      left_inv := fun a ↦ by fin_cases a <;> simp [hik.symm]
      right_inv := fun ⟨m, hm⟩ ↦ by
        simp only [Finset.mem_union, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · simp
        · simp [hik.symm] }
  have he0 : (e 0).1 = i := rfl
  have he1 : (e 1).1 = k := rfl
  rw [hrMarginalDensity_def, ← hrExponentDensity_submatrix_equiv e (fun m ↦ y m.1)]
  have hΓ2 : IsVariogram ((marginalVariogram Γ ({i} ∪ {k})).submatrix e e) :=
    (isVariogram_marginalVariogram hΓ ({i} ∪ {k})).submatrix e.injective
  rw [hrExponentDensity_fin2 hΓ2]
  simp only [Matrix.submatrix_apply, marginalVariogram_apply, Function.comp_apply, he0, he1]

/-- **Example 5, $3$-variable extremal conditional independence (`arxiv_v1.tex:789`)**:
for any $3 \times 3$ variogram $\Gamma$ and distinct $i, j, k \in \mathrm{Fin}\,3$,
$Y_i \perp_e Y_j \mid Y_k$ if and only if $\Gamma_{ij} = \Gamma_{ik} + \Gamma_{jk}$. -/
theorem extremalCondIndep_fin3_iff_add {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : IsVariogram Γ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ExtremalCondIndep Γ {i} {j} {k} ↔ Γ i j = Γ i k + Γ j k := by
  have htri : ∀ b : Fin 3, b = i ∨ b = j ∨ b = k := fun b ↦ by
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; have hb := b.isLt
    have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hik' : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    have hjk' : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    by_cases h1 : b.val = i.val
    · exact Or.inl (Fin.ext h1)
    · by_cases h2 : b.val = j.val
      · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  let perm : Fin 3 ≃ Fin 3 :=
    { toFun := fun a ↦ if a = 0 then i else if a = 1 then j else k
      invFun := fun b ↦ if b = i then 0 else if b = j then 1 else 2
      left_inv := fun a ↦ by fin_cases a <;> simp [hij.symm, hik.symm, hjk.symm]
      right_inv := fun b ↦ by
        rcases htri b with rfl | rfl | rfl <;> simp [hij.symm, hik.symm, hjk.symm] }
  have hperm0 : perm 0 = i := rfl
  have hperm1 : perm 1 = j := rfl
  have hperm2 : perm 2 = k := rfl
  have hperm_si : perm.symm i = 0 := perm.symm_apply_eq.mpr hperm0.symm
  have hperm_sj : perm.symm j = 1 := perm.symm_apply_eq.mpr hperm1.symm
  have hperm_sk : perm.symm k = 2 := perm.symm_apply_eq.mpr hperm2.symm
  have hmem_ijk : ∀ b : Fin 3, b ∈ ({i} ∪ {j} ∪ {k} : Finset (Fin 3)) := fun b ↦ by
    rcases htri b with rfl | rfl | rfl <;> simp
  let e3 : Fin 3 ≃ ↥(({i} ∪ {j} ∪ {k} : Finset (Fin 3))) :=
    { toFun := fun a ↦ ⟨perm a, hmem_ijk (perm a)⟩
      invFun := fun m ↦ perm.symm m.1
      left_inv := fun a ↦ by simp
      right_inv := fun ⟨m, hm⟩ ↦ by ext; simp }
  let Γ' : Matrix (Fin 3) (Fin 3) ℝ := (marginalVariogram Γ ({i} ∪ {j} ∪ {k})).submatrix e3 e3
  have hΓ' : IsVariogram Γ' :=
    (isVariogram_marginalVariogram hΓ ({i} ∪ {j} ∪ {k})).submatrix e3.injective
  have hΓ'_01 : Γ' 0 1 = Γ i j := by
    simp only [Γ', Matrix.submatrix_apply, marginalVariogram_apply]; exact congrArg₂ Γ hperm0 hperm1
  have hΓ'_02 : Γ' 0 2 = Γ i k := by
    simp only [Γ', Matrix.submatrix_apply, marginalVariogram_apply]; exact congrArg₂ Γ hperm0 hperm2
  have hΓ'_12 : Γ' 1 2 = Γ j k := by
    simp only [Γ', Matrix.submatrix_apply, marginalVariogram_apply]; exact congrArg₂ Γ hperm1 hperm2
  have hu : 0 < Γ i k := hΓ.pos_of_ne hik
  have hv : 0 < Γ j k := hΓ.pos_of_ne hjk
  have hΔ' : 0 < heronDisc3 Γ' := heronDisc3_pos hΓ'
  have hdens3 : ∀ y : Fin 3 → ℝ,
      hrMarginalDensity Γ ({i} ∪ {j} ∪ {k}) (fun m ↦ y m.1) =
        hrExponentDensity Γ' (y ∘ perm) := fun y ↦ by
    rw [hrMarginalDensity_def, ← hrExponentDensity_submatrix_equiv e3 (fun m ↦ y m.1)]
    rfl
  rw [extremalCondIndep_def]
  constructor
  · intro hci
    -- Extract the mixed second difference of log-densities at `(0,0,1), (1,0,1), (0,1,1), (1,1,1)`
    have hlog : ∀ y : Fin 3 → ℝ, 0 < y k →
        Real.log (hrExponentDensity Γ' (y ∘ perm)) + (-y k) =
          Real.log (Real.sqrt (1 / (2 * Real.pi * Γ i k))) +
            (-(1 / 2 : ℝ) * ((y i - y k) ^ 2 / Γ i k + (y i + y k) + Γ i k / 4)) +
          (Real.log (Real.sqrt (1 / (2 * Real.pi * Γ j k))) +
            (-(1 / 2 : ℝ) * ((y j - y k) ^ 2 / Γ j k + (y j + y k) + Γ j k / 4))) := by
      intro y hyk
      have hsup : (fun m : ↥({i} ∪ {j} ∪ {k} : Finset (Fin 3)) ↦ y m.1) ∈
          paretoSupport ↥({i} ∪ {j} ∪ {k} : Finset (Fin 3)) := by
        rw [mem_paretoSupport_iff]
        exact ⟨⟨k, hmem_ijk k⟩, hyk⟩
      have heq := hci y hsup
      rw [hdens3 y, hrMarginalDensity_singleton_fin3 hΓ k y,
        hrMarginalDensity_pair_fin3 hΓ hik y, hrMarginalDensity_pair_fin3 hΓ hjk y] at heq
      have hL1 : 0 < hrExponentDensity Γ' (y ∘ perm) := hrExponentDensity_pos hΓ' _
      have hL2 : 0 < Real.exp (-y k) := Real.exp_pos _
      have hR1 : 0 < Real.sqrt (1 / (2 * Real.pi * Γ i k)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hR2 : 0 < Real.sqrt (1 / (2 * Real.pi * Γ j k)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hlog_eq := congrArg Real.log heq
      rw [Real.log_mul hL1.ne' hL2.ne', Real.log_mul (mul_pos hR1 (Real.exp_pos _)).ne'
        (mul_pos hR2 (Real.exp_pos _)).ne', Real.log_mul hR1.ne' (Real.exp_pos _).ne',
        Real.log_mul hR2.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, Real.log_exp]
        at hlog_eq
      exact hlog_eq
    have hlog3 : ∀ y : Fin 3 → ℝ,
        Real.log (hrExponentDensity Γ' (y ∘ perm)) =
          Real.log (Real.sqrt (-(2 * Real.pi) ^ (1 - (3 : ℤ)) / (cayleyMenger Γ').det)) +
            (-(1 / 2 : ℝ) * (Sum.elim (y ∘ perm) (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
              ((cayleyMenger Γ')⁻¹ *ᵥ Sum.elim (y ∘ perm) (fun _ : Unit ↦ (1 : ℝ))))) := by
      intro y
      rw [hrExponentDensity_def]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      have hsq : 0 < Real.sqrt (-(2 * Real.pi) ^ (1 - (3 : ℤ)) / (cayleyMenger Γ').det) := by
        refine Real.sqrt_pos.mpr ?_
        have hpi : 0 < (2 * Real.pi) ^ (1 - (3 : ℤ)) := zpow_pos (by positivity) _
        exact div_pos_of_neg_of_neg (neg_neg_of_pos hpi) (det_cayleyMenger_neg hΓ')
      rw [Real.log_mul hsq.ne' (Real.exp_pos _).ne', Real.log_exp]
    let y00 : Fin 3 → ℝ := fun b ↦ (![(0 : ℝ), 0, 1]) (perm.symm b)
    let y10 : Fin 3 → ℝ := fun b ↦ (![(1 : ℝ), 0, 1]) (perm.symm b)
    let y01 : Fin 3 → ℝ := fun b ↦ (![(0 : ℝ), 1, 1]) (perm.symm b)
    let y11 : Fin 3 → ℝ := fun b ↦ (![(1 : ℝ), 1, 1]) (perm.symm b)
    have h00 := hlog y00 (by dsimp only [y00]; rw [hperm_sk]; norm_num)
    have h10 := hlog y10 (by dsimp only [y10]; rw [hperm_sk]; norm_num)
    have h01 := hlog y01 (by dsimp only [y01]; rw [hperm_sk]; norm_num)
    have h11 := hlog y11 (by dsimp only [y11]; rw [hperm_sk]; norm_num)
    rw [hlog3 y00, fin3_quad_form hΓ'] at h00
    rw [hlog3 y10, fin3_quad_form hΓ'] at h10
    rw [hlog3 y01, fin3_quad_form hΓ'] at h01
    rw [hlog3 y11, fin3_quad_form hΓ'] at h11
    simp only [y00, y10, y01, y11, Function.comp_apply, Equiv.symm_apply_apply,
      hperm_si, hperm_sj, hperm_sk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h00 h10 h01 h11
    have hΘ01 : precisionMatrix Γ' 0 1 = 0 := by linarith
    rw [precisionMatrix_fin3_eq hΓ'] at hΘ01
    simp only [precisionMatrix3Explicit, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hΓ'_01, hΓ'_02, hΓ'_12] at hΘ01
    have hnum : -2 * (Γ i k + Γ j k - Γ i j) = 0 :=
      (div_eq_zero_iff.mp hΘ01).resolve_right hΔ'.ne'
    linarith
  · intro hadd y _
    rw [hdens3 y, hrMarginalDensity_singleton_fin3 hΓ k y,
      hrMarginalDensity_pair_fin3 hΓ hik y, hrMarginalDensity_pair_fin3 hΓ hjk y]
    have hΔ_val : heronDisc3 Γ' = 4 * Γ i k * Γ j k := by
      simp only [heronDisc3, hΓ'_01, hΓ'_02, hΓ'_12, hadd]
      ring
    rw [hrExponentDensity_def, det_cayleyMenger_fin3 hΓ', hΔ_val, fin3_quad_form hΓ',
      precisionMatrix_fin3_eq hΓ', resistanceCurvature_fin3_eq hΓ', resistanceRadius_fin3_eq hΓ']
    have hpre : Real.sqrt (-(2 * Real.pi) ^ (1 - (Fintype.card (Fin 3) : ℤ)) /
          (-(1 / 4 : ℝ) * (4 * Γ i k * Γ j k))) =
        Real.sqrt (1 / (2 * Real.pi * Γ i k)) * Real.sqrt (1 / (2 * Real.pi * Γ j k)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hz : (1 - (Fintype.card (Fin 3) : ℤ)) = -2 := by norm_num
      rw [hz, _root_.zpow_neg, zpow_two]
      field_simp [hpi, hu.ne', hv.ne']
    rw [hpre]
    have hexp :
        Real.exp (-(1 / 2 : ℝ) *
            ((precisionMatrix3Explicit Γ' 0 0 * (y ∘ perm) 0 ^ 2 +
              precisionMatrix3Explicit Γ' 1 1 * (y ∘ perm) 1 ^ 2 +
              precisionMatrix3Explicit Γ' 2 2 * (y ∘ perm) 2 ^ 2 +
              2 * precisionMatrix3Explicit Γ' 0 1 * (y ∘ perm) 0 * (y ∘ perm) 1 +
              2 * precisionMatrix3Explicit Γ' 0 2 * (y ∘ perm) 0 * (y ∘ perm) 2 +
              2 * precisionMatrix3Explicit Γ' 1 2 * (y ∘ perm) 1 * (y ∘ perm) 2) +
            2 * (resistanceCurvature3Explicit Γ' 0 * (y ∘ perm) 0 +
              resistanceCurvature3Explicit Γ' 1 * (y ∘ perm) 1 +
              resistanceCurvature3Explicit Γ' 2 * (y ∘ perm) 2) +
            resistanceRadius3Explicit Γ')) * Real.exp (-y k) =
        Real.exp (-(1 / 2 : ℝ) * ((y i - y k) ^ 2 / Γ i k + (y i + y k) + Γ i k / 4)) *
          Real.exp (-(1 / 2 : ℝ) * ((y j - y k) ^ 2 / Γ j k + (y j + y k) + Γ j k / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [precisionMatrix3Explicit, resistanceCurvature3Explicit, resistanceRadius3Explicit,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hΔ_val,
        hΓ'_01, hΓ'_02, hΓ'_12, Function.comp_apply, hperm0, hperm1, hperm2, hadd]
      field_simp [hu.ne', hv.ne']
      ring
    calc
      Real.sqrt (1 / (2 * Real.pi * Γ i k)) * Real.sqrt (1 / (2 * Real.pi * Γ j k)) *
          Real.exp _ * Real.exp (-y k)
          = Real.sqrt (1 / (2 * Real.pi * Γ i k)) * Real.sqrt (1 / (2 * Real.pi * Γ j k)) *
              (Real.exp _ * Real.exp (-y k)) := by ring
      _ = Real.sqrt (1 / (2 * Real.pi * Γ i k)) * Real.sqrt (1 / (2 * Real.pi * Γ j k)) *
            (Real.exp (-(1 / 2 : ℝ) * ((y i - y k) ^ 2 / Γ i k + (y i + y k) + Γ i k / 4)) *
              Real.exp (-(1 / 2 : ℝ) * ((y j - y k) ^ 2 / Γ j k + (y j + y k) + Γ j k / 4))) := by
            rw [hexp]
      _ = _ := by ring

/-! #### Explicit $d = 3$ witnesses in $\mathcal{F}_3$ -/

/-- The equilateral $3 \times 3$ variogram with $\Gamma_{ij} = 2$ for $i \neq j$. -/
def equilateralVariogram3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 2

theorem equilateralVariogram3_def :
    equilateralVariogram3 = Matrix.of fun i j ↦ if i = j then 0 else 2 := by rfl

@[simp]
theorem equilateralVariogram3_apply (i j : Fin 3) :
    equilateralVariogram3 i j = if i = j then 0 else 2 := by rfl

/-- Non-vacuity witness in $\mathcal{F}_3$: the equilateral variogram lies in $\mathcal{F}_3$
with $\sigma^2 = 2/3 \le 1$, $\mathbf{p} = (1/3, 1/3, 1/3) > \mathbf{0}$, and satisfies
$\mathrm{EMTP}_2$. -/
theorem equilateralVariogram3_witness :
    IsVariogram equilateralVariogram3 ∧
      equilateralVariogram3 ∈ hrElliptope 3 ∧
      resistanceRadius equilateralVariogram3 = 2 / 3 ∧
      (∀ i : Fin 3, resistanceCurvature equilateralVariogram3 i = 1 / 3) ∧
      IsEMTP2 equilateralVariogram3 := by
  have hΓ : IsVariogram equilateralVariogram3 := by
    rw [isVariogram_def]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun i ↦ by simp,
      fun x hx horth ↦ ?_⟩
    have hsum : x 0 + x 1 + x 2 = 0 := by
      simpa [onesVec_dotProduct, Fin.sum_univ_three] using horth
    have hquad : x ⬝ᵥ (equilateralVariogram3 *ᵥ x) = -2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, equilateralVariogram3_apply,
        Fin.reduceEq, ↓reduceIte]
      nlinarith
    rw [hquad]
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith
      have h1 : x 1 = 0 := by nlinarith
      have h2 : x 2 = 0 := by nlinarith
      apply hx
      ext i
      fin_cases i <;> assumption
    linarith
  have hΔ : heronDisc3 equilateralVariogram3 = 12 := by
    simp [heronDisc3]
    norm_num
  have hrad : resistanceRadius equilateralVariogram3 = 2 / 3 := by
    rw [resistanceRadius_fin3_eq hΓ, resistanceRadius3Explicit, hΔ]
    simp
    norm_num
  have hcurv : ∀ i : Fin 3, resistanceCurvature equilateralVariogram3 i = 1 / 3 := by
    intro i
    rw [resistanceCurvature_fin3_eq hΓ]
    fin_cases i <;>
    · simp [resistanceCurvature3Explicit, hΔ]
      norm_num
  have hem : IsEMTP2 equilateralVariogram3 :=
    (isEMTP2_iff_resistanceCurvature_nonneg_fin3 hΓ).mpr fun i ↦ by rw [hcurv i]; norm_num
  exact ⟨hΓ, ⟨hΓ, by rw [hrad]; norm_num⟩, hrad, hcurv, hem⟩

/-- The right-triangle $3 \times 3$ variogram with $\Gamma_{02} = \Gamma_{12} = 1$ and
$\Gamma_{01} = 2$, lying on the conditional independence face $Y_0 \perp_e Y_1 \mid Y_2$. -/
def rightTriangleVariogram3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 2, 1], ![2, 0, 1], ![1, 1, 0]]

theorem rightTriangleVariogram3_def :
    rightTriangleVariogram3 = Matrix.of ![![0, 2, 1], ![2, 0, 1], ![1, 1, 0]] := by rfl

/-- Face witness in $\mathcal{F}_3$: the right-triangle variogram lies in $\mathcal{F}_3$ with
$\sigma^2 = 1/2 \le 1$, $p_2 = 0$, $\mathbf{p} \ge \mathbf{0}$, satisfies $\mathrm{EMTP}_2$, and
satisfies $Y_0 \perp_e Y_1 \mid Y_2$. -/
theorem rightTriangleVariogram3_witness :
    IsVariogram rightTriangleVariogram3 ∧
      rightTriangleVariogram3 ∈ hrElliptope 3 ∧
      resistanceRadius rightTriangleVariogram3 = 1 / 2 ∧
      resistanceCurvature rightTriangleVariogram3 2 = 0 ∧
      (∀ i : Fin 3, 0 ≤ resistanceCurvature rightTriangleVariogram3 i) ∧
      IsEMTP2 rightTriangleVariogram3 ∧
      ExtremalCondIndep rightTriangleVariogram3 {0} {1} {2} := by
  have hΓ : IsVariogram rightTriangleVariogram3 := by
    rw [isVariogram_def]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [rightTriangleVariogram3],
      fun i ↦ by fin_cases i <;> simp [rightTriangleVariogram3], fun x hx horth ↦ ?_⟩
    have hsum : x 0 + x 1 + x 2 = 0 := by
      simpa [onesVec_dotProduct, Fin.sum_univ_three] using horth
    have hx2 : x 2 = -(x 0 + x 1) := by linarith
    have hquad : x ⬝ᵥ (rightTriangleVariogram3 *ᵥ x) = -2 * (x 0 ^ 2 + x 1 ^ 2) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, rightTriangleVariogram3, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hx2]
      ring
    rw [hquad]
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith
      have h1 : x 1 = 0 := by nlinarith
      have h2 : x 2 = 0 := by linarith
      apply hx
      ext i
      fin_cases i <;> assumption
    linarith
  have hΔ : heronDisc3 rightTriangleVariogram3 = 4 := by
    simp [heronDisc3, rightTriangleVariogram3]
    norm_num
  have hrad : resistanceRadius rightTriangleVariogram3 = 1 / 2 := by
    rw [resistanceRadius_fin3_eq hΓ, resistanceRadius3Explicit, hΔ]
    simp [rightTriangleVariogram3]
    norm_num
  have hp2 : resistanceCurvature rightTriangleVariogram3 2 = 0 := by
    rw [resistanceCurvature_fin3_eq hΓ]
    simp [resistanceCurvature3Explicit, rightTriangleVariogram3]
    norm_num
  have hp_nonneg : ∀ i : Fin 3, 0 ≤ resistanceCurvature rightTriangleVariogram3 i := by
    intro i
    rw [resistanceCurvature_fin3_eq hΓ]
    rcases fin3_eq i with rfl | rfl | rfl <;>
    · dsimp only [resistanceCurvature3Explicit]
      rw [hΔ]
      simp only [rightTriangleVariogram3, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hem : IsEMTP2 rightTriangleVariogram3 :=
    (isEMTP2_iff_resistanceCurvature_nonneg_fin3 hΓ).mpr hp_nonneg
  have hci : ExtremalCondIndep rightTriangleVariogram3 {0} {1} {2} :=
    (extremalCondIndep_fin3_iff_add hΓ (by decide) (by decide) (by decide)).mpr (by
      simp [rightTriangleVariogram3]; norm_num)
  exact ⟨hΓ, ⟨hΓ, by rw [hrad]; norm_num⟩, hrad, hp2, hp_nonneg, hem, hci⟩

end Papers.arxiv_2601_21931

end
