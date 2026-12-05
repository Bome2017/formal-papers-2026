module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Remarks on pairwise
   comparisons, transition amplitudes, and qubit states", arXiv:2605.04092 (v1),
   https://arxiv.org/abs/2605.04092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2605_04092.BargmannDefects
public import PaperLib.Geometry.Sphere.Triangle
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Geometric Phase and the Bloch Sphere Representation

This module formalizes Section 4 of Jean-Pierre Magnot, *"Remarks on pairwise comparisons,
transition amplitudes, and qubit states"* (`arXiv:2605.04092v1`) under standard Lean axioms:

1. **Pancharatnam phase of a triple** (`pancharatnamPhase`): the modulo-$2\pi$ argument
   $\gamma_{ijk} := \arg(\mathrm{B}_{ijk}) \in \mathbb{R}/2\pi\mathbb{Z}$ of the Bargmann
   invariant, its identification with the argument of the triangular defect $\kappa_{ijk}$
   (`arg_bargmannInvariant_eq_arg_triangularDefect`, `pancharatnamPhase_eq_arg_triangularDefect`),
   and its projective ray invariance on $\mathbb{CP}^1$ (`pancharatnamPhase_rephase_invariant`).
2. **Pure state projectors and Bloch sphere representation** (`pureStateProjector`, `BlochSphere`,
   `blochVec`, `blochPoint`): representation of normalized qubit states $\psi \in \mathbb{C}^2$
   by rank-one orthogonal projectors
   $\rho_\psi = \frac{1}{2}(I + n_\psi \cdot \boldsymbol{\sigma})$ with unique unit Bloch vectors
   $n_\psi \in S^2 \subset \mathbb{R}^3$ (`pureStateProjector_eq_bloch`, `blochVec_unique`), the
   bijection between $\mathbb{CP}^1$ and $S^2$ (`blochPoint_eq_iff_ray_eq`), and the Euclidean
   transition-probability formula $|\langle \psi, \phi \rangle|^2 = (1 + n_\psi \cdot n_\phi) / 2$
   (`norm_inner_sq_eq_bloch`, `transitionProbMatrix_eq_bloch`, `inner_eq_zero_iff_bloch_eq_neg`).
3. **Bargmann invariants in Bloch coordinates** (`bargmannInvariant_eq_bloch`,
   `arg_bargmannInvariant_eq_arg_bloch`, `pancharatnamPhase_eq_arg_bloch`): expansion of
   $\mathrm{B}_{ijk} = \mathrm{Tr}(\rho_i \rho_j \rho_k)$ in terms of pairwise inner products and
   the scalar triple product $n_i \cdot (n_j \times n_k)$.
4. **Geodesic triangles and geometric phase** (`orientedSolidAngle`,
   `triangularDefect_eq_exp_orientedSolidAngle`,
   `pancharatnamPhase_eq_neg_orientedSolidAngle_div_two`,
   `arg_triangularDefect_eq_neg_orientedSolidAngle_div_two`): identification of $\kappa_{ijk}$
   with $\exp(-i \Omega_{ijk} / 2)$ and of $\gamma_{ijk}$ with $-\Omega_{ijk} / 2 \pmod{2\pi}$.

## Main declarations

- `Papers.arxiv_2605_04092.pancharatnamPhase`,
  `Papers.arxiv_2605_04092.arg_bargmannInvariant_eq_arg_triangularDefect`,
  `Papers.arxiv_2605_04092.pancharatnamPhase_eq_arg_triangularDefect`,
  `Papers.arxiv_2605_04092.pancharatnamPhase_rephase_invariant`.
- `Papers.arxiv_2605_04092.pureStateProjector`,
  `Papers.arxiv_2605_04092.pureStateProjector_isHermitian`,
  `Papers.arxiv_2605_04092.pureStateProjector_trace`,
  `Papers.arxiv_2605_04092.pureStateProjector_idem`,
  `Papers.arxiv_2605_04092.pureStateProjector_rank_one`,
  `Papers.arxiv_2605_04092.pureStateProjector_rephase_circle`,
  `Papers.arxiv_2605_04092.trace_pureStateProjector_mul`,
  `Papers.arxiv_2605_04092.trace_pureStateProjector_mul_three`.
- `Papers.arxiv_2605_04092.BlochSphere`, `Papers.arxiv_2605_04092.blochVec`,
  `Papers.arxiv_2605_04092.blochVec_norm_eq_one`, `Papers.arxiv_2605_04092.blochPoint`,
  `Papers.arxiv_2605_04092.pureStateProjector_eq_bloch`,
  `Papers.arxiv_2605_04092.blochVec_unique`, `Papers.arxiv_2605_04092.blochPoint_eq_iff_ray_eq`,
  `Papers.arxiv_2605_04092.blochPoint_surjective`,
  `Papers.arxiv_2605_04092.blochEquiv`,
  `Papers.arxiv_2605_04092.norm_inner_sq_eq_bloch`,
  `Papers.arxiv_2605_04092.transitionProbMatrix_eq_bloch`,
  `Papers.arxiv_2605_04092.inner_eq_zero_iff_bloch_eq_neg`.
- `Papers.arxiv_2605_04092.bargmannInvariant_eq_bloch`,
  `Papers.arxiv_2605_04092.arg_bargmannInvariant_eq_arg_bloch`,
  `Papers.arxiv_2605_04092.arg_triangularDefect_eq_arg_bloch`,
  `Papers.arxiv_2605_04092.pancharatnamPhase_eq_arg_bloch`,
  `Papers.arxiv_2605_04092.orientedSolidAngle`,
  `Papers.arxiv_2605_04092.abs_orientedSolidAngle_eq_sphericalExcess`,
  `Papers.arxiv_2605_04092.orientedSolidAngle_swap_last`,
  `Papers.arxiv_2605_04092.triangularDefect_eq_exp_orientedSolidAngle`,
  `Papers.arxiv_2605_04092.pancharatnamPhase_eq_neg_orientedSolidAngle_div_two`,
  `Papers.arxiv_2605_04092.arg_triangularDefect_eq_neg_orientedSolidAngle_div_two`,
  `Papers.arxiv_2605_04092.octant_solidAngle_and_pancharatnamPhase`.

## Source correspondence

- `main21.tex` (`arXiv:2605.04092v1`, Section 4):
  - Section 4.1: `pancharatnamPhase`, `arg_bargmannInvariant_eq_arg_triangularDefect`,
    `pancharatnamPhase_eq_arg_triangularDefect`, `pancharatnamPhase_rephase_invariant`.
  - Section 4.2: `pureStateProjector`, `pureStateProjector_rank_one`, `BlochSphere`, `blochVec`,
    `blochPoint`, `pureStateProjector_eq_bloch`, `blochVec_unique`, `blochPoint_eq_iff_ray_eq`,
    `blochPoint_surjective`, `blochEquiv`, `norm_inner_sq_eq_bloch`,
    `transitionProbMatrix_eq_bloch`, `inner_eq_zero_iff_bloch_eq_neg`.
  - Section 4.3: `bargmannInvariant_eq_bloch`, `arg_bargmannInvariant_eq_arg_bloch`,
    `arg_triangularDefect_eq_arg_bloch`, `pancharatnamPhase_eq_arg_bloch`.
  - Section 4.4: `orientedSolidAngle`, `abs_orientedSolidAngle_eq_sphericalExcess`,
    `orientedSolidAngle_swap_last`, `triangularDefect_eq_exp_orientedSolidAngle`,
    `pancharatnamPhase_eq_neg_orientedSolidAngle_div_two`,
    `arg_triangularDefect_eq_neg_orientedSolidAngle_div_two`,
    `octant_solidAngle_and_pancharatnamPhase`.
-/

public section

open Complex Matrix QuantumInformation
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_04092

/-! ### 1. Pancharatnam Phase of a Triple -/

section Pancharatnam

variable {N : ℕ}

/-- The **Pancharatnam phase** $\gamma_{ijk} := \arg(\mathrm{B}_{ijk}) \in
\mathbb{R}/2\pi\mathbb{Z}$ associated with a triple $(i, j, k)$ of qubit state vectors. -/
noncomputable def pancharatnamPhase (ψ : Fin N → QubitVec) (i j k : Fin N) : Real.Angle :=
  (Complex.arg (bargmannInvariant ψ i j k) : Real.Angle)

/-- Definitional unfolding of `pancharatnamPhase`. -/
theorem pancharatnamPhase_def (ψ : Fin N → QubitVec) (i j k : Fin N) :
    pancharatnamPhase ψ i j k = (Complex.arg (bargmannInvariant ψ i j k) : Real.Angle) := by rfl

/-- For every non-orthogonal triple $(i, j, k)$, the principal argument of the Bargmann invariant
$\mathrm{B}_{ijk}$ coincides with the principal argument of the triangular defect $\kappa_{ijk}$
of the phase comparison matrix. -/
theorem arg_bargmannInvariant_eq_arg_triangularDefect {ψ : Fin N → QubitVec}
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    Complex.arg (bargmannInvariant ψ i j k) =
      Complex.arg ((triangularDefect (phaseComparisonMatrix hnonorth) i j k : Circle) : ℂ) := by
  rw [triangularDefect_eq_normalizedBargmannInvariant hnonorth, coe_normalizedBargmannInvariant]
  set B := bargmannInvariant ψ i j k
  have hB_ne : B ≠ 0 :=
    bargmannInvariant_ne_zero (hnonorth i j) (hnonorth j k) (hnonorth k i)
  have hinv_pos : 0 < ‖B‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hB_ne)
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul B hinv_pos]

/-- For every non-orthogonal triple $(i, j, k)$, the Pancharatnam phase $\gamma_{ijk}$ equals the
argument of the triangular defect $\kappa_{ijk}$ in $\mathbb{R}/2\pi\mathbb{Z}$. -/
theorem pancharatnamPhase_eq_arg_triangularDefect {ψ : Fin N → QubitVec}
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    pancharatnamPhase ψ i j k =
      (Complex.arg ((triangularDefect (phaseComparisonMatrix hnonorth) i j k : Circle) : ℂ) :
        Real.Angle) :=
  congrArg Real.Angle.coe (arg_bargmannInvariant_eq_arg_triangularDefect hnonorth i j k)

/-- The Pancharatnam phase $\gamma_{ijk}$ depends only on the three projective rays
$[\psi_i], [\psi_j], [\psi_k] \in \mathbb{CP}^1$. -/
theorem pancharatnamPhase_rephase_invariant {ψ φ : Fin N → QubitVec} {i j k : Fin N}
    (hψi : IsNormalizedState (ψ i)) (hψj : IsNormalizedState (ψ j))
    (hψk : IsNormalizedState (ψ k))
    (hφi : IsNormalizedState (φ i)) (hφj : IsNormalizedState (φ j))
    (hφk : IsNormalizedState (φ k))
    (hi : rayOfNormalized (ψ i) hψi = rayOfNormalized (φ i) hφi)
    (hj : rayOfNormalized (ψ j) hψj = rayOfNormalized (φ j) hφj)
    (hk : rayOfNormalized (ψ k) hψk = rayOfNormalized (φ k) hφk) :
    pancharatnamPhase ψ i j k = pancharatnamPhase φ i j k := by
  rw [pancharatnamPhase_def, pancharatnamPhase_def,
    bargmannInvariant_eq_of_ray_eq hψi hψj hψk hφi hφj hφk hi hj hk]

end Pancharatnam

/-! ### 2. Pure State Projectors and Bloch Sphere Representation -/

section BlochRepresentation

private noncomputable def ketBra (ψ φ : QubitVec) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ ψ a * starRingEnd ℂ (φ b)

private lemma ketBra_mul_ketBra (ψ₁ φ₁ ψ₂ φ₂ : QubitVec) :
    ketBra ψ₁ φ₁ * ketBra ψ₂ φ₂ = ⟪φ₁, ψ₂⟫_ℂ • ketBra ψ₁ φ₂ := by
  ext a c
  simp only [ketBra, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def,
    Fin.sum_univ_two]
  ring

private lemma trace_ketBra (ψ φ : QubitVec) : (ketBra ψ φ).trace = ⟪φ, ψ⟫_ℂ := by
  simp only [ketBra, Matrix.trace_fin_two, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def,
    Fin.sum_univ_two]

/-- The rank-one projector $\rho_\psi = |\psi\rangle\langle\psi| \in M_2(\mathbb{C})$ with matrix
entries $(\rho_\psi)_{ab} = \psi_a \overline{\psi_b}$ associated with a qubit vector
$\psi \in \mathbb{C}^2$. -/
noncomputable def pureStateProjector (ψ : QubitVec) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ ψ a * starRingEnd ℂ (ψ b)

/-- Entrywise evaluation of `pureStateProjector`:
$(\rho_\psi)_{ab} = \psi_a \overline{\psi_b}$. -/
@[simp, grind =]
lemma pureStateProjector_apply (ψ : QubitVec) (a b : Fin 2) :
    pureStateProjector ψ a b = ψ a * starRingEnd ℂ (ψ b) := by rfl

/-- The projector $\rho_\psi$ is Hermitian for every $\psi \in \mathbb{C}^2$. -/
theorem pureStateProjector_isHermitian (ψ : QubitVec) : (pureStateProjector ψ).IsHermitian := by
  ext a b; simp only [Matrix.conjTranspose_apply, pureStateProjector_apply, star_mul,
    RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- For a normalized qubit state $\psi \in \mathbb{C}^2$, $\mathrm{Tr}(\rho_\psi) = 1$. -/
theorem pureStateProjector_trace {ψ : QubitVec} (hψ : IsNormalizedState ψ) :
    (pureStateProjector ψ).trace = 1 :=
  (trace_ketBra ψ ψ).trans hψ.inner_self_eq_one

/-- For a normalized qubit state $\psi \in \mathbb{C}^2$, $\rho_\psi$ is idempotent:
$\rho_\psi^2 = \rho_\psi$. -/
theorem pureStateProjector_idem {ψ : QubitVec} (hψ : IsNormalizedState ψ) :
    pureStateProjector ψ * pureStateProjector ψ = pureStateProjector ψ := by
  change ketBra ψ ψ * ketBra ψ ψ = ketBra ψ ψ
  rw [ketBra_mul_ketBra, hψ.inner_self_eq_one, one_smul]

/-- For a normalized qubit state $\psi \in \mathbb{C}^2$, the projector $\rho_\psi$ has rank $1$. -/
theorem pureStateProjector_rank_one {ψ : QubitVec} (hψ : IsNormalizedState ψ) :
    (pureStateProjector ψ).rank = 1 := by
  have hfac : pureStateProjector ψ =
      (Matrix.of fun (a : Fin 2) (_ : Fin 1) ↦ ψ a) *
        (Matrix.of fun (_ : Fin 1) (b : Fin 2) ↦ starRingEnd ℂ (ψ b)) := by
    ext a b
    simp [Matrix.mul_apply, pureStateProjector_apply]
  have hle : (pureStateProjector ψ).rank ≤ 1 := by
    rw [hfac]
    calc
      ((Matrix.of fun (a : Fin 2) (_ : Fin 1) ↦ ψ a) *
          (Matrix.of fun (_ : Fin 1) (b : Fin 2) ↦ starRingEnd ℂ (ψ b))).rank
        ≤ (Matrix.of fun (_ : Fin 1) (b : Fin 2) ↦ starRingEnd ℂ (ψ b)).rank :=
        Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_height _
      _ = 1 := Fintype.card_fin 1
  have hne : pureStateProjector ψ ≠ 0 := by
    intro h0
    have htr := pureStateProjector_trace hψ
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hpos : 0 < (pureStateProjector ψ).rank := by
    by_contra h0
    have hr0 : (pureStateProjector ψ).rank = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    have hbot : LinearMap.range (pureStateProjector ψ).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have hzero : pureStateProjector ψ = 0 := by
      ext a b
      have hmem : (pureStateProjector ψ).mulVecLin (Pi.single b 1) ∈
          LinearMap.range (pureStateProjector ψ).mulVecLin := ⟨Pi.single b 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hab := congrFun hmem a
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hab
    exact hne hzero
  omega

/-- Multiplying $\psi$ by a $U(1)$ phase $u \in \mathrm{Circle}$ leaves $\rho_\psi$ unchanged. -/
theorem pureStateProjector_rephase_circle (ψ : QubitVec) (u : Circle) :
    pureStateProjector ((u : ℂ) • ψ) = pureStateProjector ψ := by
  ext a b
  simp only [pureStateProjector_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    ← Circle.coe_inv_eq_conj]
  have hu : (u : ℂ) * (((u⁻¹ : Circle) : ℂ)) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  linear_combination (ψ a * starRingEnd ℂ (ψ b)) * hu

/-- The trace of the product of two pure state projectors equals the squared modulus of the
inner product: $\mathrm{Tr}(\rho_\psi \rho_\phi) = |\langle \psi, \phi \rangle|^2$. -/
theorem trace_pureStateProjector_mul (ψ φ : QubitVec) :
    (pureStateProjector ψ * pureStateProjector φ).trace = ((‖⟪ψ, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  change (ketBra ψ ψ * ketBra φ φ).trace = _
  rw [ketBra_mul_ketBra, Matrix.trace_smul, trace_ketBra, smul_eq_mul, ← inner_conj_symm φ ψ,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- The trace of the product of three pure state projectors equals the Bargmann invariant:
$\mathrm{Tr}(\rho_{\psi_i} \rho_{\psi_j} \rho_{\psi_k}) = \mathrm{B}_{ijk}$. -/
theorem trace_pureStateProjector_mul_three {N : ℕ} (ψ : Fin N → QubitVec) (i j k : Fin N) :
    (pureStateProjector (ψ i) * pureStateProjector (ψ j) * pureStateProjector (ψ k)).trace =
      bargmannInvariant ψ i j k := by
  change (ketBra (ψ i) (ψ i) * ketBra (ψ j) (ψ j) * ketBra (ψ k) (ψ k)).trace = _
  rw [ketBra_mul_ketBra, Matrix.smul_mul, ketBra_mul_ketBra, Matrix.trace_smul,
    Matrix.trace_smul, trace_ketBra, smul_eq_mul, smul_eq_mul, ← mul_assoc, bargmannInvariant_def]

/-- The **Bloch sphere** $S^2 \subset \mathbb{R}^3$, realized as the unit sphere in
`EuclideanSpace ℝ (Fin 3)`. -/
abbrev BlochSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The **Bloch vector** $n_\psi \in \mathbb{R}^3$ of a qubit vector $\psi \in \mathbb{C}^2$,
extracted via the Pauli coordinates of $2 \rho_\psi - I$. -/
noncomputable def blochVec (ψ : QubitVec) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (TauCeti.pauliCoord (2 • pureStateProjector ψ - 1))

/-- Definitional unfolding of `blochVec`. -/
theorem blochVec_def (ψ : QubitVec) :
    blochVec ψ = WithLp.toLp 2 (TauCeti.pauliCoord (2 • pureStateProjector ψ - 1)) := by rfl

/-- Pauli expansion of the pure state projector $\rho_\psi$ of a normalized qubit state:
$\rho_\psi = \frac{1}{2}(I + n_\psi \cdot \boldsymbol{\sigma})$. -/
theorem pureStateProjector_eq_bloch {ψ : QubitVec} (hψ : IsNormalizedState ψ) :
    pureStateProjector ψ =
      (1 / 2 : ℂ) • (1 + TauCeti.pauli (WithLp.ofLp (blochVec ψ))) := by
  have h2 : (2 : ℕ) • pureStateProjector ψ = (2 : ℂ) • pureStateProjector ψ := by
    ext a b; simp [two_smul]; ring
  have hherm : (2 • pureStateProjector ψ - 1).IsHermitian := by
    rw [h2]; exact ((pureStateProjector_isHermitian ψ).smul (by simp : star (2 : ℂ) = 2)).sub
      Matrix.isHermitian_one
  have htr : (2 • pureStateProjector ψ - 1).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, pureStateProjector_trace hψ, Matrix.trace_one,
      Fintype.card_fin]; norm_num
  have hp : TauCeti.pauli (WithLp.ofLp (blochVec ψ)) = 2 • pureStateProjector ψ - 1 :=
    TauCeti.pauli_pauliCoord hherm htr
  rw [hp, h2]; ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; norm_num; ring

/-- Transition probability between two normalized qubit states in terms of their Bloch vectors:
$|\langle \psi, \phi \rangle|^2 = (1 + \langle n_\psi, n_\phi \rangle_{\mathbb{R}}) / 2$. -/
theorem norm_inner_sq_eq_bloch {ψ φ : QubitVec}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = (1 + ⟪blochVec ψ, blochVec φ⟫_ℝ) / 2 := by
  let x := WithLp.ofLp (blochVec ψ); let y := WithLp.ofLp (blochVec φ)
  have htr : ((‖⟪ψ, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = (1 / 4 : ℂ) * (2 + 2 * ((x ⬝ᵥ y : ℝ) : ℂ)) := by
    rw [← trace_pureStateProjector_mul, pureStateProjector_eq_bloch hψ,
      pureStateProjector_eq_bloch hφ]
    change ((1 / 2 : ℂ) • (1 + TauCeti.pauli x) * ((1 / 2 : ℂ) • (1 + TauCeti.pauli y))).trace = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      add_mul, mul_add, one_mul, mul_one, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli]; ring
  have hre := congrArg Complex.re htr
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.ofReal_im] at hre
  norm_num at hre
  have hinner : ⟪blochVec ψ, blochVec φ⟫_ℝ = x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hinner]; linarith

/-- The Bloch vector $n_\psi$ of a normalized qubit state has Euclidean norm $1$. -/
theorem blochVec_norm_eq_one {ψ : QubitVec} (hψ : IsNormalizedState ψ) : ‖blochVec ψ‖ = 1 := by
  have h := norm_inner_sq_eq_bloch hψ hψ
  rw [hψ.inner_self_eq_one, norm_one, one_pow, real_inner_self_eq_norm_sq] at h
  have hsq : ‖blochVec ψ‖ ^ 2 = 1 := by linarith
  nlinarith [norm_nonneg (blochVec ψ)]

/-- The **Bloch sphere point** $n_\psi \in S^2 \subset \mathbb{R}^3$ representing a normalized qubit
state $\psi \in \mathbb{C}^2$. -/
noncomputable def blochPoint (ψ : QubitVec) (hψ : IsNormalizedState ψ) : BlochSphere :=
  ⟨blochVec ψ, mem_sphere_zero_iff_norm.mpr (blochVec_norm_eq_one hψ)⟩

/-- Coercion of `blochPoint ψ hψ` to `EuclideanSpace ℝ (Fin 3)` equals `blochVec ψ`. -/
@[simp, norm_cast]
lemma coe_blochPoint (ψ : QubitVec) (hψ : IsNormalizedState ψ) :
    ((blochPoint ψ hψ : BlochSphere) : EuclideanSpace ℝ (Fin 3)) = blochVec ψ := by rfl

/-- Uniqueness of the Bloch vector $n \in \mathbb{R}^3$ satisfying
$\rho_\psi = \frac{1}{2}(I + n \cdot \boldsymbol{\sigma})$. -/
theorem blochVec_unique {ψ : QubitVec} (hψ : IsNormalizedState ψ)
    {n : EuclideanSpace ℝ (Fin 3)}
    (hn : pureStateProjector ψ = (1 / 2 : ℂ) • (1 + TauCeti.pauli (WithLp.ofLp n))) :
    n = blochVec ψ := by
  have heq : (1 / 2 : ℂ) • (1 + TauCeti.pauli (WithLp.ofLp n)) =
      (1 / 2 : ℂ) • (1 + TauCeti.pauli (WithLp.ofLp (blochVec ψ))) :=
    hn.symm.trans (pureStateProjector_eq_bloch hψ)
  have hpauli : TauCeti.pauli (WithLp.ofLp n) = TauCeti.pauli (WithLp.ofLp (blochVec ψ)) := by
    ext a b; have hab := congrFun₂ heq a b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hab; linear_combination 2 * hab
  exact WithLp.ofLp_injective _ (TauCeti.pauli_injective hpauli)

/-- Two normalized qubit states represent the same projective ray in $\mathbb{CP}^1$ if and only
if they determine the same point on the Bloch sphere $S^2$. -/
theorem blochPoint_eq_iff_ray_eq {ψ φ : QubitVec}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    blochPoint ψ hψ = blochPoint φ hφ ↔ rayOfNormalized ψ hψ = rayOfNormalized φ hφ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hvec : blochVec ψ = blochVec φ := congrArg Subtype.val h
    have hinner : ⟪blochVec ψ, blochVec φ⟫_ℝ = 1 := by
      rw [← hvec, real_inner_self_eq_norm_sq, blochVec_norm_eq_one hψ, one_pow]
    have hnorm_sq : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = 1 := by
      rw [norm_inner_sq_eq_bloch hψ hφ, hinner]; norm_num
    have hnorm : ‖⟪ψ, φ⟫_ℂ‖ = 1 := by nlinarith [norm_nonneg (⟪ψ, φ⟫_ℂ)]
    have hw : φ - ⟪ψ, φ⟫_ℂ • ψ = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hφ.inner_self_eq_one, hψ.inner_self_eq_one, (inner_conj_symm φ ψ).symm]
      have hmc : starRingEnd ℂ ⟪ψ, φ⟫_ℂ * ⟪ψ, φ⟫_ℂ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
      linear_combination -hmc
    exact (rayOfNormalized_eq_iff hψ hφ).mpr
      ⟨⟨⟪ψ, φ⟫_ℂ, mem_sphere_zero_iff_norm.mpr hnorm⟩, sub_eq_zero.mp hw⟩
  · obtain ⟨u, rfl⟩ := (rayOfNormalized_eq_iff hψ hφ).mp h
    ext1; simp only [coe_blochPoint, blochVec_def, pureStateProjector_rephase_circle]

/-- Surjectivity of the Bloch sphere map: every point $n \in S^2 \subset \mathbb{R}^3$ arises as
the Bloch vector of a normalized qubit state $\psi \in \mathbb{C}^2$. -/
theorem blochPoint_surjective (n : BlochSphere) :
    ∃ (ψ : QubitVec) (hψ : IsNormalizedState ψ), blochPoint ψ hψ = n := by
  have hn_norm : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  have hn_sq : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq n.1
    rw [hn_norm, one_pow, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  by_cases hz : n.1 2 = -1
  · have hx : n.1 0 = 0 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
    have hy : n.1 1 = 0 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
    let ψ : QubitVec := WithLp.toLp 2 ![0, 1]
    have hψ : IsNormalizedState ψ :=
      (@isNormalizedState_iff_inner_self_eq_one _ _ ℂ _ _ ψ).mpr (by
        simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, RCLike.inner_apply, map_zero, map_one, mul_zero, mul_one, zero_add])
    refine ⟨ψ, hψ, Subtype.ext ?_⟩
    rw [coe_blochPoint, blochVec_def]
    ext i
    fin_cases i <;>
      simp [ψ, TauCeti.pauliCoord_apply, pureStateProjector_apply, two_smul, hx, hy, hz]
  · have hpos : 0 < 1 + n.1 2 := lt_of_le_of_ne
      (by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1), sq_nonneg (n.1 2 + 1)])
      fun h ↦ hz (by linarith)
    set d : ℝ := Real.sqrt (2 * (1 + n.1 2))
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hd_sq : d ^ 2 = 2 * (1 + n.1 2) := Real.sq_sqrt (by positivity)
    let ψ0 : ℂ := ((d / 2 : ℝ) : ℂ)
    let ψ1 : ℂ := ⟨n.1 0 / d, n.1 1 / d⟩
    let ψ : QubitVec := WithLp.toLp 2 ![ψ0, ψ1]
    have hψ0_sq : ψ0 * starRingEnd ℂ ψ0 = (((1 + n.1 2) / 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_ofReal]
      have : (d / 2) * (d / 2) = (1 + n.1 2) / 2 := by nlinarith [hd_sq]
      exact_mod_cast this
    have hψ1_sq : ψ1 * starRingEnd ℂ ψ1 = (((1 - n.1 2) / 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_apply]
      have hxy : n.1 0 ^ 2 + n.1 1 ^ 2 = (1 - n.1 2) * (1 + n.1 2) := by linarith [hn_sq]
      have hval : (n.1 0 / d) * (n.1 0 / d) + (n.1 1 / d) * (n.1 1 / d) = (1 - n.1 2) / 2 := by
        have hsum : (n.1 0 / d) * (n.1 0 / d) + (n.1 1 / d) * (n.1 1 / d) =
            (n.1 0 ^ 2 + n.1 1 ^ 2) / d ^ 2 := by ring
        rw [hsum, hxy, hd_sq]
        field_simp [hpos.ne']
      exact_mod_cast hval
    have hψ : IsNormalizedState ψ :=
      (@isNormalizedState_iff_inner_self_eq_one _ _ ℂ _ _ ψ).mpr (by
        simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, RCLike.inner_apply, hψ0_sq, hψ1_sq]
        rw [← Complex.ofReal_add]
        have h1 : (1 + n.1 2) / 2 + (1 - n.1 2) / 2 = 1 := by ring
        rw [h1, Complex.ofReal_one])
    refine ⟨ψ, hψ, Subtype.ext ?_⟩
    rw [coe_blochPoint, blochVec_def]
    have hψ0_conj : starRingEnd ℂ ψ0 = ψ0 := Complex.conj_ofReal _
    have h10 : ψ1 * starRingEnd ℂ ψ0 = ⟨n.1 0 / 2, n.1 1 / 2⟩ := by
      rw [hψ0_conj]
      apply Complex.ext
      · simp only [ψ0, ψ1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        field_simp [hd_ne]
      · simp only [ψ0, ψ1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          zero_add]
        field_simp [hd_ne]
    ext i
    fin_cases i
    · simp only [TauCeti.pauliCoord_apply, Matrix.sub_apply, pureStateProjector_apply, two_smul,
        Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
      change (ψ1 * starRingEnd ℂ ψ0 + ψ1 * starRingEnd ℂ ψ0).re = n.1 0
      rw [h10]; simp
    · simp only [TauCeti.pauliCoord_apply, Matrix.sub_apply, pureStateProjector_apply, two_smul,
        Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
      change (ψ1 * starRingEnd ℂ ψ0 + ψ1 * starRingEnd ℂ ψ0).im = n.1 1
      rw [h10]; simp
    · simp only [TauCeti.pauliCoord_apply, Matrix.sub_apply, pureStateProjector_apply, two_smul,
        Matrix.add_apply, Matrix.one_apply_eq]
      change (ψ0 * starRingEnd ℂ ψ0 + ψ0 * starRingEnd ℂ ψ0 - 1).re = n.1 2
      rw [hψ0_sq]; simp

/-- The canonical bijection $\mathbb{CP}^1 \simeq S^2$ identifying the space of pure qubit states
with the Bloch sphere via $[\psi] \mapsto n_\psi$. -/
noncomputable def blochEquiv : PureQubitState ≃ BlochSphere :=
  let toFun : PureQubitState → BlochSphere := fun x ↦
    let h := rayOfNormalized_surjective x
    blochPoint h.choose h.choose_spec.choose
  have hbi : Function.Bijective toFun := by
    refine ⟨fun x y hxy ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [toFun] at hxy
      have h1 := (rayOfNormalized_surjective x).choose_spec.choose_spec
      have h2 := (rayOfNormalized_surjective y).choose_spec.choose_spec
      rw [← h1, ← h2]
      exact (blochPoint_eq_iff_ray_eq _ _).mp hxy
    · obtain ⟨ψ, hψ, rfl⟩ := blochPoint_surjective n
      refine ⟨rayOfNormalized ψ hψ, ?_⟩
      dsimp only [toFun]
      exact (blochPoint_eq_iff_ray_eq _ _).mpr
        (rayOfNormalized_surjective (rayOfNormalized ψ hψ)).choose_spec.choose_spec
  Equiv.ofBijective toFun hbi

/-- Evaluation of `blochEquiv` on the ray $[\psi]$ of a normalized qubit vector $\psi$. -/
@[simp, grind =]
lemma blochEquiv_rayOfNormalized (ψ : QubitVec) (hψ : IsNormalizedState ψ) :
    blochEquiv (rayOfNormalized ψ hψ) = blochPoint ψ hψ := by
  dsimp only [blochEquiv, Equiv.ofBijective_apply]
  exact (blochPoint_eq_iff_ray_eq _ _).mpr
    (rayOfNormalized_surjective (rayOfNormalized ψ hψ)).choose_spec.choose_spec

/-- Entries of the transition probability matrix $P_{ij} = |\langle \psi_i, \psi_j \rangle|^2$
in Bloch coordinates: $P_{ij} = (1 + \langle n_i, n_j \rangle_{\mathbb{R}}) / 2$. -/
theorem transitionProbMatrix_eq_bloch {N : ℕ} {ψ : Fin N → QubitVec}
    (hψ : ∀ i : Fin N, IsNormalizedState (ψ i)) (i j : Fin N) :
    transitionProbMatrix ψ i j = (1 + ⟪blochVec (ψ i), blochVec (ψ j)⟫_ℝ) / 2 :=
  (transitionProbMatrix_apply ψ i j).trans (norm_inner_sq_eq_bloch (hψ i) (hψ j))

/-- Two normalized qubit states are orthogonal if and only if their Bloch vectors are antipodal:
$\langle \psi, \phi \rangle = 0 \iff n_\phi = -n_\psi$. -/
theorem inner_eq_zero_iff_bloch_eq_neg {ψ φ : QubitVec}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) :
    ⟪ψ, φ⟫_ℂ = 0 ↔ blochVec φ = -blochVec ψ := by
  have hsum : ‖blochVec φ + blochVec ψ‖ ^ 2 = 2 * (1 + ⟪blochVec ψ, blochVec φ⟫_ℝ) := by
    rw [norm_add_sq_real, blochVec_norm_eq_one hφ, blochVec_norm_eq_one hψ, real_inner_comm]; ring
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_inner_sq_eq_bloch hψ hφ]
  refine ⟨fun h0 ↦ eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
    fun hneg ↦ ?_⟩
  have hsq : ‖blochVec φ + blochVec ψ‖ ^ 2 = 0 := by rw [hneg, neg_add_cancel, norm_zero]; norm_num
  linarith

end BlochRepresentation

/-! ### 3. Bargmann Invariants in Bloch Coordinates -/

section BargmannBloch

variable {N : ℕ}

/-- Expression of the three-state Bargmann invariant $\mathrm{B}_{ijk}$ in Bloch coordinates:
$\mathrm{B}_{ijk} = \frac{1}{4}\bigl(1 + n_i\cdot n_j + n_j\cdot n_k + n_k\cdot n_i +
i\, n_i\cdot(n_j\times n_k)\bigr)$. -/
theorem bargmannInvariant_eq_bloch {ψ : Fin N → QubitVec}
    (hψ : ∀ ℓ : Fin N, IsNormalizedState (ψ ℓ)) (i j k : Fin N) :
    bargmannInvariant ψ i j k =
      (1 / 4 : ℂ) *
        (((1 + ⟪blochVec (ψ i), blochVec (ψ j)⟫_ℝ + ⟪blochVec (ψ j), blochVec (ψ k)⟫_ℝ +
          ⟪blochVec (ψ k), blochVec (ψ i)⟫_ℝ : ℝ) : ℂ) +
          (EuclideanSpace.tripleProd (blochVec (ψ i)) (blochVec (ψ j)) (blochVec (ψ k)) : ℂ) *
            Complex.I) := by
  let u := blochVec (ψ i); let v := blochVec (ψ j); let w := blochVec (ψ k)
  let x := WithLp.ofLp u; let y := WithLp.ofLp v; let z := WithLp.ofLp w
  rw [← trace_pureStateProjector_mul_three, pureStateProjector_eq_bloch (hψ i),
    pureStateProjector_eq_bloch (hψ j), pureStateProjector_eq_bloch (hψ k)]
  change (((1 / 2 : ℂ) • (1 + TauCeti.pauli x)) * ((1 / 2 : ℂ) • (1 + TauCeti.pauli y)) *
    ((1 / 2 : ℂ) • (1 + TauCeti.pauli z))).trace = _
  have hprod :
      (1 + TauCeti.pauli x) * (1 + TauCeti.pauli y) * (1 + TauCeti.pauli z) =
        1 + TauCeti.pauli x + TauCeti.pauli y + TauCeti.pauli z +
          TauCeti.pauli x * TauCeti.pauli y + TauCeti.pauli y * TauCeti.pauli z +
          TauCeti.pauli x * TauCeti.pauli z +
          ((y ⬝ᵥ z : ℝ) : ℂ) • TauCeti.pauli x +
          Complex.I • (TauCeti.pauli x * TauCeti.pauli (y ⨯₃ z)) := by
    have hexp : (1 + TauCeti.pauli x) * (1 + TauCeti.pauli y) * (1 + TauCeti.pauli z) =
        1 + TauCeti.pauli x + TauCeti.pauli y + TauCeti.pauli z +
          TauCeti.pauli x * TauCeti.pauli y + TauCeti.pauli y * TauCeti.pauli z +
          TauCeti.pauli x * TauCeti.pauli z +
          TauCeti.pauli x * (TauCeti.pauli y * TauCeti.pauli z) := by
      simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc]; abel
    rw [hexp, TauCeti.pauli_mul_pauli y z, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one,
      ← add_assoc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hprod, Matrix.trace_add,
    Matrix.trace_one, Fintype.card_fin, TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli,
    smul_eq_mul]
  have hxy : ⟪u, v⟫_ℝ = x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hyz : ⟪v, w⟫_ℝ = y ⬝ᵥ z := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hzx : ⟪w, u⟫_ℝ = x ⬝ᵥ z := by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have htrp : EuclideanSpace.tripleProd u v w = x ⬝ᵥ (y ⨯₃ z) := by
    rw [EuclideanSpace.tripleProd_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, EuclideanSpace.ofLp_cross]
  change (1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * _)) = (1 / 4 : ℂ) *
    (((1 + ⟪u, v⟫_ℝ + ⟪v, w⟫_ℝ + ⟪w, u⟫_ℝ : ℝ) : ℂ) +
      (EuclideanSpace.tripleProd u v w : ℂ) * Complex.I)
  rw [hxy, hyz, hzx, htrp]; push_cast; ring

/-- The principal argument of the Bargmann invariant $\mathrm{B}_{ijk}$ equals the principal
argument of $(1 + n_i\cdot n_j + n_j\cdot n_k + n_k\cdot n_i) + i\, n_i\cdot(n_j\times n_k)$. -/
theorem arg_bargmannInvariant_eq_arg_bloch {ψ : Fin N → QubitVec}
    (hψ : ∀ ℓ : Fin N, IsNormalizedState (ψ ℓ)) (i j k : Fin N) :
    Complex.arg (bargmannInvariant ψ i j k) =
      Complex.arg
        (((1 + ⟪blochVec (ψ i), blochVec (ψ j)⟫_ℝ + ⟪blochVec (ψ j), blochVec (ψ k)⟫_ℝ +
          ⟪blochVec (ψ k), blochVec (ψ i)⟫_ℝ : ℝ) : ℂ) +
          (EuclideanSpace.tripleProd (blochVec (ψ i)) (blochVec (ψ j)) (blochVec (ψ k)) : ℂ) *
            Complex.I) := by
  rw [bargmannInvariant_eq_bloch hψ i j k]
  have hquarter : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  rw [hquarter, Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 1 / 4)]

/-- For every non-orthogonal triple $(i, j, k)$, the principal argument of the triangular defect
$\kappa_{ijk}$ equals the principal argument of the Bloch-coordinate expression
$(1 + n_i\cdot n_j + n_j\cdot n_k + n_k\cdot n_i) + i\, n_i\cdot(n_j\times n_k)$. -/
theorem arg_triangularDefect_eq_arg_bloch {ψ : Fin N → QubitVec}
    (hψ : ∀ ℓ : Fin N, IsNormalizedState (ψ ℓ))
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    Complex.arg ((triangularDefect (phaseComparisonMatrix hnonorth) i j k : Circle) : ℂ) =
      Complex.arg
        (((1 + ⟪blochVec (ψ i), blochVec (ψ j)⟫_ℝ + ⟪blochVec (ψ j), blochVec (ψ k)⟫_ℝ +
          ⟪blochVec (ψ k), blochVec (ψ i)⟫_ℝ : ℝ) : ℂ) +
          (EuclideanSpace.tripleProd (blochVec (ψ i)) (blochVec (ψ j)) (blochVec (ψ k)) : ℂ) *
            Complex.I) :=
  (arg_bargmannInvariant_eq_arg_triangularDefect hnonorth i j k).symm.trans
    (arg_bargmannInvariant_eq_arg_bloch hψ i j k)

/-- The Pancharatnam phase $\gamma_{ijk}$ expressed in Bloch coordinates. -/
theorem pancharatnamPhase_eq_arg_bloch {ψ : Fin N → QubitVec}
    (hψ : ∀ ℓ : Fin N, IsNormalizedState (ψ ℓ)) (i j k : Fin N) :
    pancharatnamPhase ψ i j k =
      (Complex.arg
        (((1 + ⟪blochVec (ψ i), blochVec (ψ j)⟫_ℝ + ⟪blochVec (ψ j), blochVec (ψ k)⟫_ℝ +
          ⟪blochVec (ψ k), blochVec (ψ i)⟫_ℝ : ℝ) : ℂ) +
          (EuclideanSpace.tripleProd (blochVec (ψ i)) (blochVec (ψ j)) (blochVec (ψ k)) : ℂ) *
            Complex.I) : Real.Angle) :=
  congrArg Real.Angle.coe (arg_bargmannInvariant_eq_arg_bloch hψ i j k)

end BargmannBloch

/-! ### 4. Geodesic Triangles and Geometric Phase -/

section GeodesicTriangle

/-- The **oriented solid angle** $\Omega(A, B, C) \in (-2\pi, 2\pi]$ of a geodesic triangle on
the Bloch sphere $S^2$ with vertices $A, B, C \in S^2$, using the Pancharatnam–Berry clockwise /
inward-normal orientation convention so that $\arg(\mathrm{B}_{ijk}) = -\Omega_{ijk}/2 \pmod{2\pi}$:
- $-\Omega_{\mathrm{geom}}(A, B, C)$ when $\mathrm{tripleProd}(A, B, C) > 0$,
- $+\Omega_{\mathrm{geom}}(A, B, C)$ when $\mathrm{tripleProd}(A, B, C) < 0$,
- $0$ when $A, B, C$ are coplanar and lie in an open semicircle
  ($1 + \langle B, C \rangle + \langle C, A \rangle + \langle A, B \rangle > 0$),
- $2\pi$ when $A, B, C$ are coplanar non-antipodal points whose shortest geodesic arcs wrap around
  an entire great circle, enclosing a hemisphere ($1 + \langle B, C \rangle + \langle C, A \rangle +
  \langle A, B \rangle < 0$). -/
noncomputable def orientedSolidAngle (A B C : BlochSphere) : ℝ :=
  if 0 < EuclideanSpace.tripleProd A.1 B.1 C.1 then
    -InnerProductGeometry.sphericalExcess A B C
  else if EuclideanSpace.tripleProd A.1 B.1 C.1 < 0 then
    InnerProductGeometry.sphericalExcess A B C
  else if 0 < 1 + ⟪B.1, C.1⟫_ℝ + ⟪C.1, A.1⟫_ℝ + ⟪A.1, B.1⟫_ℝ then 0
  else 2 * Real.pi

/-- Definitional unfolding of `orientedSolidAngle`. -/
theorem orientedSolidAngle_def (A B C : BlochSphere) :
    orientedSolidAngle A B C =
      if 0 < EuclideanSpace.tripleProd A.1 B.1 C.1 then
        -InnerProductGeometry.sphericalExcess A B C
      else if EuclideanSpace.tripleProd A.1 B.1 C.1 < 0 then
        InnerProductGeometry.sphericalExcess A B C
      else if 0 < 1 + ⟪B.1, C.1⟫_ℝ + ⟪C.1, A.1⟫_ℝ + ⟪A.1, B.1⟫_ℝ then 0
      else 2 * Real.pi := by rfl

private lemma sphericalExcess_swap_last (A B C : BlochSphere) :
    InnerProductGeometry.sphericalExcess A C B = InnerProductGeometry.sphericalExcess A B C := by
  rw [InnerProductGeometry.sphericalExcess_def, InnerProductGeometry.sphericalExcess_def,
    InnerProductGeometry.sphericalAngle_comm C A B,
    InnerProductGeometry.sphericalAngle_comm B C A,
    InnerProductGeometry.sphericalAngle_comm A B C]; ring

/-- For any linearly independent triple on the Bloch sphere $S^2$, the absolute value of
`orientedSolidAngle A B C` equals the intrinsic spherical excess `sphericalExcess A B C`. -/
theorem abs_orientedSolidAngle_eq_sphericalExcess {A B C : BlochSphere}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    |orientedSolidAngle A B C| = InnerProductGeometry.sphericalExcess A B C := by
  have hpos : 0 < InnerProductGeometry.sphericalExcess A B C :=
    InnerProductGeometry.sphericalExcess_pos hli
  have hne : EuclideanSpace.tripleProd A.1 B.1 C.1 ≠ 0 :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli
  rw [orientedSolidAngle_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ (0 < EuclideanSpace.tripleProd A.1 B.1 C.1) := not_lt.mpr hlt.le
    simp only [hnot, hlt, ↓reduceIte, abs_of_pos hpos]
  · simp only [hgt, ↓reduceIte, abs_neg, abs_of_pos hpos]

/-- Reversing the orientation of a non-coplanar spherical triangle negates its oriented solid
angle: $\Omega(A, C, B) = -\Omega(A, B, C)$. -/
theorem orientedSolidAngle_swap_last {A B C : BlochSphere}
    (hne : EuclideanSpace.tripleProd A.1 B.1 C.1 ≠ 0) :
    orientedSolidAngle A C B = -orientedSolidAngle A B C := by
  rw [orientedSolidAngle_def, orientedSolidAngle_def, EuclideanSpace.tripleProd_swap_last,
    sphericalExcess_swap_last]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : 0 < -EuclideanSpace.tripleProd A.1 B.1 C.1 := neg_pos.mpr hlt
    have h2 : ¬ (0 < EuclideanSpace.tripleProd A.1 B.1 C.1) := not_lt.mpr hlt.le
    simp only [h1, h2, hlt, ↓reduceIte]
  · have h1 : ¬ (0 < -EuclideanSpace.tripleProd A.1 B.1 C.1) := not_lt.mpr (neg_nonpos.mpr hgt.le)
    have h2 : -EuclideanSpace.tripleProd A.1 B.1 C.1 < 0 := neg_lt_zero.mpr hgt
    simp only [h1, h2, hgt, ↓reduceIte, neg_neg]

private lemma unitPhase_ofReal_mul_circle {r : ℝ} (hr : 0 < r) (u : Circle)
    (hz : ((r : ℝ) : ℂ) * (u : ℂ) ≠ 0) :
    unitPhase (((r : ℝ) : ℂ) * (u : ℂ)) hz = u := by
  rw [unitPhase_ofReal_mul hr u.coe_ne_zero]; ext; simp [coe_unitPhase, Circle.norm_coe]

private lemma half_cos_prod_pos_of_tripleProd_pos {A B C : BlochSphere}
    (hδ : 0 < EuclideanSpace.tripleProd A.1 B.1 C.1) :
    0 < 4 * (Real.cos (InnerProductGeometry.angle B.1 C.1 / 2) *
      Real.cos (InnerProductGeometry.angle C.1 A.1 / 2) *
      Real.cos (InnerProductGeometry.angle A.1 B.1 / 2)) := by
  have hli : LinearIndependent ℝ ![A.1, B.1, C.1] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne'
  have hcos : ∀ X Y : BlochSphere, LinearIndependent ℝ ![X.1, Y.1] →
      0 < Real.cos (InnerProductGeometry.angle X.1 Y.1 / 2) := by
    intro X Y hXY
    have hsin_ne : Real.sin (InnerProductGeometry.angle X.1 Y.1) ≠ 0 := by
      intro hsin0
      have hsc := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle X.1 Y.1)
      rw [hsin0] at hsc
      have hX := mem_sphere_zero_iff_norm.mp X.2; have hY := mem_sphere_zero_iff_norm.mp Y.2
      have hinner : ⟪X.1, Y.1⟫_ℝ = Real.cos (InnerProductGeometry.angle X.1 Y.1) := by
        rw [InnerProductGeometry.cos_angle, hX, hY, one_mul, div_one]
      have hcr_sq : ‖X.1.cross Y.1‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_cross, hX, hY, hinner]; linarith
      exact EuclideanSpace.cross_ne_zero_iff_linearIndependent.mpr hXY
        (norm_eq_zero.mp (sq_eq_zero_iff.mp hcr_sq))
    have h0 := InnerProductGeometry.angle_nonneg X.1 Y.1
    have hπ : InnerProductGeometry.angle X.1 Y.1 < Real.pi := by
      rcases eq_or_lt_of_le (InnerProductGeometry.angle_le_pi X.1 Y.1) with h | h
      · exact absurd (by rw [h, Real.sin_pi]) hsin_ne
      · exact h
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hpair : ∀ i₀ i₁ : Fin 3, i₀ ≠ i₁ →
      LinearIndependent ℝ ![ (![A.1, B.1, C.1] i₀), (![A.1, B.1, C.1] i₁) ] := by
    intro i₀ i₁ hne
    have hinj : Function.Injective ![i₀, i₁] := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    convert hli.comp ![i₀, i₁] hinj using 1; ext a; fin_cases a <;> rfl
  have h1 := hcos B C (hpair 1 2 (by decide))
  have h2 := hcos C A (hpair 2 0 (by decide))
  have h3 := hcos A B (hpair 0 1 (by decide))
  positivity

private lemma one_add_inner_bloch_pos {ψ φ : QubitVec}
    (hψ : IsNormalizedState ψ) (hφ : IsNormalizedState φ) (hne : ⟪ψ, φ⟫_ℂ ≠ 0) :
    0 < 1 + ⟪blochVec ψ, blochVec φ⟫_ℝ := by
  have hsq : 0 < ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [norm_inner_sq_eq_bloch hψ hφ] at hsq; linarith

private lemma unitPhase_vos_pos {A B C : BlochSphere}
    (hδ : 0 < EuclideanSpace.tripleProd A.1 B.1 C.1)
    (hz : ((1 + ⟪B.1, C.1⟫_ℝ + ⟪C.1, A.1⟫_ℝ + ⟪A.1, B.1⟫_ℝ : ℝ) : ℂ) +
      (EuclideanSpace.tripleProd A.1 B.1 C.1 : ℂ) * Complex.I ≠ 0) :
    unitPhase (((1 + ⟪B.1, C.1⟫_ℝ + ⟪C.1, A.1⟫_ℝ + ⟪A.1, B.1⟫_ℝ : ℝ) : ℂ) +
      (EuclideanSpace.tripleProd A.1 B.1 C.1 : ℂ) * Complex.I) hz =
      Circle.exp (InnerProductGeometry.sphericalExcess A B C / 2) := by
  have hvos := InnerProductGeometry.vanOosterom_strackee_complex hδ; dsimp only at hvos
  have h4g := half_cos_prod_pos_of_tripleProd_pos hδ
  have hZ_exp : ((1 + ⟪B.1, C.1⟫_ℝ + ⟪C.1, A.1⟫_ℝ + ⟪A.1, B.1⟫_ℝ : ℝ) : ℂ) +
      (EuclideanSpace.tripleProd A.1 B.1 C.1 : ℂ) * Complex.I =
    ((4 * (Real.cos (InnerProductGeometry.angle B.1 C.1 / 2) *
      Real.cos (InnerProductGeometry.angle C.1 A.1 / 2) *
      Real.cos (InnerProductGeometry.angle A.1 B.1 / 2)) : ℝ) : ℂ) *
      ((Circle.exp (InnerProductGeometry.sphericalExcess A B C / 2) : Circle) : ℂ) := by
    rw [hvos, Circle.coe_exp, mul_comm Complex.I]
  simp_rw [hZ_exp]; exact unitPhase_ofReal_mul_circle h4g _ _

/-- For every non-orthogonal triple $(i, j, k)$ of normalized qubit states, the triangular defect
$\kappa_{ijk} \in U(1)$ of the phase comparison matrix equals $\exp(-i\,\Omega_{ijk}/2)$. -/
theorem triangularDefect_eq_exp_orientedSolidAngle {N : ℕ} {ψ : Fin N → QubitVec}
    (hnorm : ∀ ℓ : Fin N, IsNormalizedState (ψ ℓ))
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    triangularDefect (phaseComparisonMatrix hnonorth) i j k =
      Circle.exp
        (-orientedSolidAngle (blochPoint (ψ i) (hnorm i))
          (blochPoint (ψ j) (hnorm j)) (blochPoint (ψ k) (hnorm k)) / 2) := by
  let A := blochPoint (ψ i) (hnorm i)
  let B := blochPoint (ψ j) (hnorm j)
  let C := blochPoint (ψ k) (hnorm k)
  let α : ℝ := 1 + ⟪B.1, C.1⟫_ℝ + ⟪C.1, A.1⟫_ℝ + ⟪A.1, B.1⟫_ℝ
  let δ : ℝ := EuclideanSpace.tripleProd A.1 B.1 C.1
  let Z : ℂ := (α : ℂ) + (δ : ℂ) * Complex.I
  have hB_eq : bargmannInvariant ψ i j k = ((1 / 4 : ℝ) : ℂ) * Z := by
    rw [bargmannInvariant_eq_bloch hnorm i j k]
    dsimp only [Z, α, δ, A, B, C, coe_blochPoint]; push_cast; ring
  have hZ_ne : Z ≠ 0 := fun h0 ↦
    bargmannInvariant_ne_zero (hnonorth i j) (hnonorth j k) (hnonorth k i)
      (by rw [hB_eq, h0, mul_zero])
  have hκ : triangularDefect (phaseComparisonMatrix hnonorth) i j k = unitPhase Z hZ_ne := by
    rw [triangularDefect_eq_normalizedBargmannInvariant hnonorth, normalizedBargmannInvariant_def]
    convert unitPhase_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 4) hZ_ne using 1; congr 1
  rw [hκ]
  change unitPhase Z hZ_ne = Circle.exp (-orientedSolidAngle A B C / 2)
  rw [orientedSolidAngle_def]
  split_ifs with hδ_pos hδ_neg hα_pos
  · rw [neg_neg]; exact unitPhase_vos_pos hδ_pos hZ_ne
  · have hδ'_pos : 0 < EuclideanSpace.tripleProd A.1 C.1 B.1 := by
      rw [EuclideanSpace.tripleProd_swap_last]; linarith
    have hZ_conj : starRingEnd ℂ
        (((1 + ⟪C.1, B.1⟫_ℝ + ⟪B.1, A.1⟫_ℝ + ⟪A.1, C.1⟫_ℝ : ℝ) : ℂ) +
          (EuclideanSpace.tripleProd A.1 C.1 B.1 : ℂ) * Complex.I) = Z := by
      have h1 : ⟪C.1, B.1⟫_ℝ = ⟪B.1, C.1⟫_ℝ := real_inner_comm _ _
      have h2 : ⟪B.1, A.1⟫_ℝ = ⟪A.1, B.1⟫_ℝ := real_inner_comm _ _
      have h3 : ⟪A.1, C.1⟫_ℝ = ⟪C.1, A.1⟫_ℝ := real_inner_comm _ _
      have h4 := EuclideanSpace.tripleProd_swap_last A.1 B.1 C.1
      dsimp only [Z, α, δ]; rw [h1, h2, h3, h4]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    have hZ'_ne : ((1 + ⟪C.1, B.1⟫_ℝ + ⟪B.1, A.1⟫_ℝ + ⟪A.1, C.1⟫_ℝ : ℝ) : ℂ) +
        (EuclideanSpace.tripleProd A.1 C.1 B.1 : ℂ) * Complex.I ≠ 0 := by
      intro h0; apply hZ_ne; rw [← hZ_conj, h0, map_zero]
    have hunit_conj : unitPhase Z hZ_ne =
        (unitPhase (((1 + ⟪C.1, B.1⟫_ℝ + ⟪B.1, A.1⟫_ℝ + ⟪A.1, C.1⟫_ℝ : ℝ) : ℂ) +
          (EuclideanSpace.tripleProd A.1 C.1 B.1 : ℂ) * Complex.I) hZ'_ne)⁻¹ := by
      rw [← unitPhase_conj]; congr 1; exact hZ_conj.symm
    rw [hunit_conj, unitPhase_vos_pos hδ'_pos hZ'_ne, sphericalExcess_swap_last, ← Circle.exp_neg]
    congr 1; ring
  · have hδ_zero : δ = 0 := le_antisymm (not_lt.mp hδ_pos) (not_lt.mp hδ_neg)
    rw [neg_zero, zero_div, Circle.exp_zero]
    have hZ1 : Z = ((α : ℝ) : ℂ) * ((1 : Circle) : ℂ) := by simp [Z, hδ_zero]
    simp_rw [hZ1]; exact unitPhase_ofReal_mul_circle hα_pos 1 _
  · have hδ_zero : δ = 0 := le_antisymm (not_lt.mp hδ_pos) (not_lt.mp hδ_neg)
    have hα_sq : α ^ 2 =
        2 * (1 + ⟪B.1, C.1⟫_ℝ) * (1 + ⟪C.1, A.1⟫_ℝ) * (1 + ⟪A.1, B.1⟫_ℝ) := by
      have h1 := EuclideanSpace.tripleProd_sq_of_norm_one
        (mem_sphere_zero_iff_norm.mp A.2) (mem_sphere_zero_iff_norm.mp B.2)
        (mem_sphere_zero_iff_norm.mp C.2)
      have h2 := InnerProductGeometry.two_mul_one_add_prod_sub_sq
        ⟪B.1, C.1⟫_ℝ ⟪C.1, A.1⟫_ℝ ⟪A.1, B.1⟫_ℝ
      change δ ^ 2 = _ at h1
      change 2 * (1 + ⟪B.1, C.1⟫_ℝ) * (1 + ⟪C.1, A.1⟫_ℝ) * (1 + ⟪A.1, B.1⟫_ℝ) - α ^ 2 = _ at h2
      rw [hδ_zero] at h1; linarith
    have hα_ne : α ≠ 0 := by
      intro h0
      have hp := one_add_inner_bloch_pos (hnorm j) (hnorm k) (hnonorth j k)
      have hq := one_add_inner_bloch_pos (hnorm k) (hnorm i) (hnonorth k i)
      have hr := one_add_inner_bloch_pos (hnorm i) (hnorm j) (hnonorth i j)
      have hA : A.1 = blochVec (ψ i) := coe_blochPoint (ψ i) (hnorm i)
      have hB : B.1 = blochVec (ψ j) := coe_blochPoint (ψ j) (hnorm j)
      have hC : C.1 = blochVec (ψ k) := coe_blochPoint (ψ k) (hnorm k)
      have hpos : 0 < 2 * (1 + ⟪B.1, C.1⟫_ℝ) * (1 + ⟪C.1, A.1⟫_ℝ) * (1 + ⟪A.1, B.1⟫_ℝ) := by
        rw [hA, hB, hC]; positivity
      rw [h0] at hα_sq; linarith
    have hα_neg : α < 0 := lt_of_le_of_ne (not_lt.mp hα_pos) hα_ne
    have hneg_pi : Circle.exp (-(2 * Real.pi) / 2) = -1 := by
      ext; have hdiv : -(2 * Real.pi) / 2 = -Real.pi := by ring
      rw [hdiv, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]; simp
    rw [hneg_pi]
    have hZ_neg1 : Z = (((-α : ℝ) : ℂ)) * (((-1 : Circle) : ℂ)) := by
      have hZ_real : Z = (α : ℂ) := by simp [Z, hδ_zero]
      rw [hZ_real, Circle.coe_neg, Circle.coe_one, Complex.ofReal_neg]; ring
    simp_rw [hZ_neg1]; exact unitPhase_ofReal_mul_circle (neg_pos.mpr hα_neg) (-1) _

/-- For every non-orthogonal triple $(i, j, k)$ of normalized qubit states, the argument of the
triangular defect $\kappa_{ijk}$ equals $-\Omega_{ijk}/2$ in $\mathbb{R}/2\pi\mathbb{Z}$. -/
theorem arg_triangularDefect_eq_neg_orientedSolidAngle_div_two {N : ℕ} {ψ : Fin N → QubitVec}
    (hnorm : ∀ ℓ : Fin N, IsNormalizedState (ψ ℓ))
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    (Complex.arg ((triangularDefect (phaseComparisonMatrix hnonorth) i j k : Circle) : ℂ) :
        Real.Angle) =
      ((-orientedSolidAngle (blochPoint (ψ i) (hnorm i))
        (blochPoint (ψ j) (hnorm j)) (blochPoint (ψ k) (hnorm k)) / 2 : ℝ) : Real.Angle) := by
  let z := triangularDefect (phaseComparisonMatrix hnonorth) i j k
  let θ := -orientedSolidAngle (blochPoint (ψ i) (hnorm i))
    (blochPoint (ψ j) (hnorm j)) (blochPoint (ψ k) (hnorm k)) / 2
  change (Complex.arg (z : ℂ) : Real.Angle) = (θ : Real.Angle)
  have hexp : Circle.exp θ = Circle.exp (Complex.arg (z : ℂ)) :=
    (triangularDefect_eq_exp_orientedSolidAngle hnorm hnonorth i j k).symm.trans
      (Circle.exp_arg z).symm
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨-m, by push_cast; linarith⟩

/-- **Pancharatnam–Berry geometric phase theorem**: for every non-orthogonal triple $(i, j, k)$ of
normalized qubit states, the Pancharatnam phase $\gamma_{ijk}$ equals $-\Omega_{ijk}/2$ in
$\mathbb{R}/2\pi\mathbb{Z}$. -/
theorem pancharatnamPhase_eq_neg_orientedSolidAngle_div_two {N : ℕ} {ψ : Fin N → QubitVec}
    (hnorm : ∀ ℓ : Fin N, IsNormalizedState (ψ ℓ))
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    pancharatnamPhase ψ i j k =
      ((-orientedSolidAngle (blochPoint (ψ i) (hnorm i))
        (blochPoint (ψ j) (hnorm j)) (blochPoint (ψ k) (hnorm k)) / 2 : ℝ) : Real.Angle) := by
  rw [pancharatnamPhase_eq_arg_triangularDefect hnonorth,
    arg_triangularDefect_eq_neg_orientedSolidAngle_div_two hnorm hnonorth]

/-- Concrete octant-triangle verification on the Bloch sphere: the normalized qubit states
$\psi_0 = (1, 0)$, $\psi_1 = \frac{1}{\sqrt{2}}(1, 1)$, $\psi_2 = \frac{1}{\sqrt{2}}(1, i)$ map to
the standard basis vectors $e_3, e_1, e_2 \in S^2$, enclose oriented solid angle
$\Omega_{012} = -\pi/2$, and yield Pancharatnam phase $\gamma_{012} = \pi/4 \pmod{2\pi}$ and
triangular defect $\kappa_{012} = e^{i\pi/4}$. -/
theorem octant_solidAngle_and_pancharatnamPhase :
    ∃ (ψ : Fin 3 → QubitVec) (hnorm : ∀ i : Fin 3, IsNormalizedState (ψ i))
      (hnonorth : NonOrthogonalFamily ψ),
      orientedSolidAngle (blochPoint (ψ 0) (hnorm 0))
        (blochPoint (ψ 1) (hnorm 1)) (blochPoint (ψ 2) (hnorm 2)) = -(Real.pi / 2) ∧
      pancharatnamPhase ψ 0 1 2 = ((Real.pi / 4 : ℝ) : Real.Angle) ∧
      triangularDefect (phaseComparisonMatrix hnonorth) 0 1 2 = Circle.exp (Real.pi / 4) := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hs_ne : s ≠ 0 := by simp [s]
  have hs_conj : conj s = s := Complex.conj_ofReal _
  have hs_sq : s ^ 2 = (1 / 2 : ℂ) := by
    have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      s ^ 2 = ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ := by simp [s, inv_pow]
      _ = (2 : ℂ)⁻¹ := by rw [hsqrt2]
      _ = 1 / 2 := by norm_num
  let ψ : Fin 3 → QubitVec := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![s, s]
    | 2 => WithLp.toLp 2 ![s, s * Complex.I]
  have hnorm : ∀ i : Fin 3, IsNormalizedState (ψ i) := by
    intro i
    refine (@isNormalizedState_iff_inner_self_eq_one _ _ ℂ _ _ (ψ i)).mpr ?_
    fin_cases i
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_one, map_zero, mul_one, mul_zero, add_zero]
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, hs_conj]
      linear_combination 2 * hs_sq
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_mul, hs_conj, Complex.conj_I]
      linear_combination 2 * hs_sq - s ^ 2 * Complex.I_sq
  have h01 : ⟪ψ 0, ψ 1⟫_ℂ = s := by
    simp [ψ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have h12 : ⟪ψ 1, ψ 2⟫_ℂ = (1 + Complex.I) / 2 := by
    simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, hs_conj]
    linear_combination (1 + Complex.I) * hs_sq
  have h20 : ⟪ψ 2, ψ 0⟫_ℂ = s := by
    simp [ψ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, hs_conj]
  have h12_ne : ((1 + Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hnonorth : NonOrthogonalFamily ψ := by
    intro i j
    fin_cases i <;> fin_cases j
    · rw [(hnorm 0).inner_self_eq_one]; exact one_ne_zero
    · rw [h01]; exact hs_ne
    · rw [← inner_conj_symm, h20, hs_conj]; exact hs_ne
    · rw [← inner_conj_symm, h01, hs_conj]; exact hs_ne
    · rw [(hnorm 1).inner_self_eq_one]; exact one_ne_zero
    · rw [h12]; exact h12_ne
    · rw [h20]; exact hs_ne
    · rw [← inner_conj_symm, h12]; exact star_ne_zero.mpr h12_ne
    · rw [(hnorm 2).inner_self_eq_one]; exact one_ne_zero
  have hb0 : blochVec (ψ 0) = EuclideanSpace.single 2 1 := by
    symm; refine blochVec_unique (hnorm 0) ?_
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ψ, pureStateProjector_apply, TauCeti.pauli_apply, EuclideanSpace.single]; norm_num
  have hb1 : blochVec (ψ 1) = EuclideanSpace.single 0 1 := by
    symm; refine blochVec_unique (hnorm 1) ?_
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ψ, pureStateProjector_apply, TauCeti.pauli_apply, EuclideanSpace.single, hs_conj] <;>
      linear_combination hs_sq
  have hb2 : blochVec (ψ 2) = EuclideanSpace.single 1 1 := by
    symm; refine blochVec_unique (hnorm 2) ?_
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ψ, pureStateProjector_apply, TauCeti.pauli_apply, EuclideanSpace.single, hs_conj]
    · linear_combination hs_sq
    · linear_combination Complex.I * hs_sq
    · linear_combination Complex.I * hs_sq
    · linear_combination hs_sq - s ^ 2 * Complex.I_sq
  have htrp : EuclideanSpace.tripleProd (blochVec (ψ 0)) (blochVec (ψ 1)) (blochVec (ψ 2)) = 1 := by
    rw [hb0, hb1, hb2, EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]
    simp [EuclideanSpace.single]
  have hinner01 : ⟪blochVec (ψ 0), blochVec (ψ 1)⟫_ℝ = 0 := by
    rw [hb0, hb1, EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hinner12 : ⟪blochVec (ψ 1), blochVec (ψ 2)⟫_ℝ = 0 := by
    rw [hb1, hb2, EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hinner20 : ⟪blochVec (ψ 2), blochVec (ψ 0)⟫_ℝ = 0 := by
    rw [hb2, hb0, EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have harg_oct : Complex.arg (((1 + 0 + 0 + 0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) =
      Real.pi / 4 := by
    have h1I : (((1 + 0 + 0 + 0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) =
        ((Real.sqrt 2 : ℝ) : ℂ) *
          (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) +
            Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      apply Complex.ext <;> simp <;> field_simp <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1I, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num)),
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  have hvos := InnerProductGeometry.arg_vanOosterom_strackee (A := blochPoint (ψ 0) (hnorm 0))
    (B := blochPoint (ψ 1) (hnorm 1)) (C := blochPoint (ψ 2) (hnorm 2))
    (by simp only [coe_blochPoint, htrp]; norm_num)
  have hexcess : InnerProductGeometry.sphericalExcess (blochPoint (ψ 0) (hnorm 0))
      (blochPoint (ψ 1) (hnorm 1)) (blochPoint (ψ 2) (hnorm 2)) = Real.pi / 2 := by
    simp only [coe_blochPoint, hinner01, hinner12, hinner20, htrp] at hvos
    linarith [hvos, harg_oct]
  have hΩ : orientedSolidAngle (blochPoint (ψ 0) (hnorm 0))
      (blochPoint (ψ 1) (hnorm 1)) (blochPoint (ψ 2) (hnorm 2)) = -(Real.pi / 2) := by
    have hpos_trp : 0 < EuclideanSpace.tripleProd (blochPoint (ψ 0) (hnorm 0)).1
        (blochPoint (ψ 1) (hnorm 1)).1 (blochPoint (ψ 2) (hnorm 2)).1 := by
      simp only [coe_blochPoint, htrp]; norm_num
    rw [orientedSolidAngle_def, ite_eq_left hpos_trp, hexcess]
  have hκ : triangularDefect (phaseComparisonMatrix hnonorth) 0 1 2 = Circle.exp (Real.pi / 4) := by
    rw [triangularDefect_eq_exp_orientedSolidAngle hnorm hnonorth 0 1 2, hΩ]
    congr 1; ring
  have hγ : pancharatnamPhase ψ 0 1 2 = ((Real.pi / 4 : ℝ) : Real.Angle) := by
    rw [pancharatnamPhase_eq_neg_orientedSolidAngle_div_two hnorm hnonorth 0 1 2, hΩ]
    congr 1; ring
  exact ⟨ψ, hnorm, hnonorth, hΩ, hγ, hκ⟩

end GeodesicTriangle

end Papers.arxiv_2605_04092
