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

public import «Papers».arxiv_2605_04092.ComparisonData

/-!
# Triangular Defects and Bargmann Invariants

This module formalizes Section 3 of Jean-Pierre Magnot, *"Remarks on pairwise comparisons,
transition amplitudes, and qubit states"* (`arXiv:2605.04092v1`):

1. **Triangular defects of pairwise comparison matrices** (`triangularDefect`): for
   $U \in \mathrm{PC}_N(G)$, $\kappa_{ijk} = u_{ij} u_{jk} u_{ki} \in G$, together with
   local coherence (`IsTriangularCoherent`) and permutation symmetries in commutative groups
   (Lemma 3.3: cyclic invariance $\kappa_{jki} = \kappa_{kij} = \kappa_{ijk}$ and transposition
   inversion $\kappa_{ikj} = \kappa_{jik} = \kappa_{kji} = \kappa_{ijk}^{-1}$).
2. **Three-state Bargmann invariants** (`bargmannInvariant`):
   $\mathrm{B}_{ijk} = \langle \psi_i, \psi_j \rangle \langle \psi_j, \psi_k \rangle
   \langle \psi_k, \psi_i \rangle = g_{ij} g_{jk} g_{ki} \in \mathbb{C}$, and invariance under
   independent $U(1)$ rephasing $\psi_\ell \mapsto e^{i\theta_\ell} \psi_\ell$ of the state
   representatives (Lemma 3.6).
3. **Normalized Bargmann invariants and identification with triangular defects**
   (`normalizedBargmannInvariant`, Proposition 3.8 / `\label{prop:kappa-bargmann}`):
   for every non-orthogonal triple $(i, j, k)$,
   $\kappa_{ijk} = u_{ij} u_{jk} u_{ki} = \widetilde{\mathrm{B}}_{ijk} = \mathrm{B}_{ijk} /
   |\mathrm{B}_{ijk}|$.
4. **Consequences and modulus–phase factorization** (Corollaries 3.9–3.10 and Section 3.5):
   ray invariance of $\kappa_{ijk}$ on $\mathbb{CP}^1$, characterization $\kappa_{ijk} = 1 \iff
   \mathrm{B}_{ijk} \in \mathbb{R}_+^\times$, and the amplitude–phase splitting
   $\mathrm{B}_{ijk} = |g_{ij}| \, |g_{jk}| \, |g_{ki}| \, \kappa_{ijk}$.

## Main declarations

- `Papers.arxiv_2605_04092.triangularDefect`,
  `Papers.arxiv_2605_04092.IsTriangularCoherent`,
  `Papers.arxiv_2605_04092.isTriangularCoherent_iff_mul_eq`,
  `Papers.arxiv_2605_04092.triangularDefect_cyclic_left`,
  `Papers.arxiv_2605_04092.triangularDefect_cyclic_right`,
  `Papers.arxiv_2605_04092.triangularDefect_swap_last`,
  `Papers.arxiv_2605_04092.triangularDefect_swap_first`,
  `Papers.arxiv_2605_04092.triangularDefect_swap_outer`.
- `Papers.arxiv_2605_04092.bargmannInvariant`,
  `Papers.arxiv_2605_04092.bargmannInvariant_eq_gram`,
  `Papers.arxiv_2605_04092.bargmannInvariant_rephase_circle`,
  `Papers.arxiv_2605_04092.bargmannInvariant_rephase_exp`,
  `Papers.arxiv_2605_04092.bargmannInvariant_eq_of_ray_eq`,
  `Papers.arxiv_2605_04092.bargmannInvariant_ne_zero`.
- `Papers.arxiv_2605_04092.normalizedBargmannInvariant`,
  `Papers.arxiv_2605_04092.normalizedBargmannInvariant_def`,
  `Papers.arxiv_2605_04092.normalizedBargmannInvariant_eq_of_ray_eq`,
  `Papers.arxiv_2605_04092.triangularDefect_eq_normalizedBargmannInvariant`,
  `Papers.arxiv_2605_04092.triangularDefect_rephase_invariant`,
  `Papers.arxiv_2605_04092.triangularDefect_eq_one_iff_bargmann_pos`,
  `Papers.arxiv_2605_04092.bargmannInvariant_eq_norm_mul_triangularDefect`.

## Source correspondence

- `main21.tex` (`arXiv:2605.04092v1`, Section 3):
  - Section 3.1, triangular defect $\kappa_{ijk} = u_{ij} u_{jk} u_{ki}$ and local coherence:
    `triangularDefect`, `IsTriangularCoherent`, `isTriangularCoherent_iff_mul_eq`.
  - Section 3.1, permutation symmetries of triangular defects (Lemma 3.3):
    `triangularDefect_cyclic_left`, `triangularDefect_cyclic_right`,
    `triangularDefect_swap_last`, `triangularDefect_swap_first`, `triangularDefect_swap_outer`.
  - Section 3.2, Bargmann invariant $\mathrm{B}_{ijk}$ and rephasing invariance (Lemma 3.6):
    `bargmannInvariant`, `bargmannInvariant_eq_gram`, `bargmannInvariant_rephase_circle`,
    `bargmannInvariant_rephase_exp`, `bargmannInvariant_eq_of_ray_eq`.
  - Section 3.3, normalized Bargmann invariant and identification with triangular defects
    (Proposition 3.8, `\label{prop:kappa-bargmann}`):
    `normalizedBargmannInvariant`, `triangularDefect_eq_normalizedBargmannInvariant`.
  - Section 3.4, ray invariance and positive-real characterization (Corollaries 3.9–3.10):
    `normalizedBargmannInvariant_eq_of_ray_eq`, `triangularDefect_rephase_invariant`,
    `triangularDefect_eq_one_iff_bargmann_pos`.
  - Section 3.5, modulus–phase factorization of $\mathrm{B}_{ijk}$:
    `bargmannInvariant_eq_norm_mul_triangularDefect`.
-/

public section

open Complex Matrix QuantumInformation
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_04092

/-! ### 1. Triangular Defects and Permutation Symmetries -/

section Defects

variable {N : ℕ} {G : Type*} [Group G]

/-- The **triangular defect** $\kappa_{ijk} := u_{ij} u_{jk} u_{ki} \in G$ attached to a
triple of indices $(i, j, k)$ in a $G$-valued reciprocal pairwise comparison matrix
$U \in \mathrm{PC}_N(G)$. -/
def triangularDefect (U : PairwiseComparisonMatrix N G) (i j k : Fin N) : G :=
  U i j * U j k * U k i

/-- Definitional unfolding of `triangularDefect`. -/
theorem triangularDefect_def (U : PairwiseComparisonMatrix N G) (i j k : Fin N) :
    triangularDefect U i j k = U i j * U j k * U k i := by rfl

/-- Local multiplicative coherence of a triple $(i, j, k)$: $\kappa_{ijk} = 1$. -/
def IsTriangularCoherent (U : PairwiseComparisonMatrix N G) (i j k : Fin N) : Prop :=
  triangularDefect U i j k = 1

/-- Equivalence characterization of `IsTriangularCoherent`. -/
@[simp, grind =]
lemma isTriangularCoherent_iff (U : PairwiseComparisonMatrix N G) (i j k : Fin N) :
    IsTriangularCoherent U i j k ↔ triangularDefect U i j k = 1 := by rfl

/-- Local multiplicative coherence $\kappa_{ijk} = 1$ holds if and only if
$u_{ij} u_{jk} = u_{ik}$. -/
theorem isTriangularCoherent_iff_mul_eq (U : PairwiseComparisonMatrix N G) (i j k : Fin N) :
    IsTriangularCoherent U i j k ↔ U i j * U j k = U i k := by
  rw [isTriangularCoherent_iff, triangularDefect_def, U.apply_symm i k, mul_inv_eq_one]

end Defects

section CommDefects

variable {N : ℕ} {G : Type*} [CommGroup G]

/-- Cyclic invariance of the triangular defect under left rotation: $\kappa_{jki} = \kappa_{ijk}$
for commutative $G$. -/
theorem triangularDefect_cyclic_left (U : PairwiseComparisonMatrix N G) (i j k : Fin N) :
    triangularDefect U j k i = triangularDefect U i j k := by
  simp only [triangularDefect_def]
  ac_rfl

/-- Cyclic invariance of the triangular defect under right rotation: $\kappa_{kij} = \kappa_{ijk}$
for commutative $G$. -/
theorem triangularDefect_cyclic_right (U : PairwiseComparisonMatrix N G) (i j k : Fin N) :
    triangularDefect U k i j = triangularDefect U i j k := by
  simp only [triangularDefect_def]
  ac_rfl

/-- Orientation reversal of the triangular defect: swapping the last two indices inverts the
defect, $\kappa_{ikj} = \kappa_{ijk}^{-1}$, for commutative $G$. -/
theorem triangularDefect_swap_last (U : PairwiseComparisonMatrix N G) (i j k : Fin N) :
    triangularDefect U i k j = (triangularDefect U i j k)⁻¹ := by
  simp only [triangularDefect_def, U.apply_symm i k, U.apply_symm j k, U.apply_symm i j,
    mul_inv, inv_inv]
  ac_rfl

/-- Swapping the first two indices inverts the triangular defect:
$\kappa_{jik} = \kappa_{ijk}^{-1}$. -/
theorem triangularDefect_swap_first (U : PairwiseComparisonMatrix N G) (i j k : Fin N) :
    triangularDefect U j i k = (triangularDefect U i j k)⁻¹ := by
  simp only [triangularDefect_def, U.apply_symm i j, U.apply_symm i k, U.apply_symm j k,
    mul_inv, inv_inv]
  ac_rfl

/-- Swapping the outer two indices inverts the triangular defect:
$\kappa_{kji} = \kappa_{ijk}^{-1}$. -/
theorem triangularDefect_swap_outer (U : PairwiseComparisonMatrix N G) (i j k : Fin N) :
    triangularDefect U k j i = (triangularDefect U i j k)⁻¹ := by
  simp only [triangularDefect_def, U.apply_symm j k, U.apply_symm i j, U.apply_symm i k,
    mul_inv, inv_inv]
  ac_rfl

end CommDefects

/-! ### 2. Bargmann Invariants and Rephasing Invariance -/

section Bargmann

variable {N : ℕ}

/-- The **Bargmann invariant**
$\mathrm{B}_{ijk} := \langle \psi_i, \psi_j \rangle \langle \psi_j, \psi_k \rangle
\langle \psi_k, \psi_i \rangle \in \mathbb{C}$ associated with three qubit vectors
$\psi_i, \psi_j, \psi_k \in \mathbb{C}^2$. -/
noncomputable def bargmannInvariant (ψ : Fin N → QubitVec) (i j k : Fin N) : ℂ :=
  ⟪ψ i, ψ j⟫_ℂ * ⟪ψ j, ψ k⟫_ℂ * ⟪ψ k, ψ i⟫_ℂ

/-- Definitional unfolding of `bargmannInvariant`. -/
theorem bargmannInvariant_def (ψ : Fin N → QubitVec) (i j k : Fin N) :
    bargmannInvariant ψ i j k = ⟪ψ i, ψ j⟫_ℂ * ⟪ψ j, ψ k⟫_ℂ * ⟪ψ k, ψ i⟫_ℂ := by rfl

/-- The Bargmann invariant expressed directly in terms of the Gram matrix entries
$g_{ij} g_{jk} g_{ki}$. -/
theorem bargmannInvariant_eq_gram (ψ : Fin N → QubitVec) (i j k : Fin N) :
    bargmannInvariant ψ i j k =
      qubitGramMatrix ψ i j * qubitGramMatrix ψ j k * qubitGramMatrix ψ k i := by
  simp only [bargmannInvariant_def, qubitGramMatrix_apply]

/-- Cyclic invariance of the Bargmann invariant: $\mathrm{B}_{jki} = \mathrm{B}_{ijk}$. -/
theorem bargmannInvariant_cyclic_left (ψ : Fin N → QubitVec) (i j k : Fin N) :
    bargmannInvariant ψ j k i = bargmannInvariant ψ i j k := by
  simp only [bargmannInvariant_def]
  rw [mul_comm, ← mul_assoc]

/-- Reversing the cycle conjugates the Bargmann invariant:
$\mathrm{B}_{ikj} = \overline{\mathrm{B}_{ijk}}$. -/
theorem bargmannInvariant_swap_last (ψ : Fin N → QubitVec) (i j k : Fin N) :
    bargmannInvariant ψ i k j = conj (bargmannInvariant ψ i j k) := by
  rw [bargmannInvariant_def, bargmannInvariant_def, map_mul, map_mul,
    inner_conj_symm, inner_conj_symm, inner_conj_symm]
  ring

private lemma bargmann_triple_rephase (ψ₁ ψ₂ ψ₃ : QubitVec) (u₁ u₂ u₃ : Circle) :
    ⟪(u₁ : ℂ) • ψ₁, (u₂ : ℂ) • ψ₂⟫_ℂ * ⟪(u₂ : ℂ) • ψ₂, (u₃ : ℂ) • ψ₃⟫_ℂ *
      ⟪(u₃ : ℂ) • ψ₃, (u₁ : ℂ) • ψ₁⟫_ℂ =
    ⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ := by
  simp only [inner_smul_left, inner_smul_right, ← Circle.coe_inv_eq_conj]
  set a := ⟪ψ₁, ψ₂⟫_ℂ; set b := ⟪ψ₂, ψ₃⟫_ℂ; set c := ⟪ψ₃, ψ₁⟫_ℂ
  set v₁ : ℂ := (u₁ : ℂ); set v₁' : ℂ := (((u₁)⁻¹ : Circle) : ℂ)
  set v₂ : ℂ := (u₂ : ℂ); set v₂' : ℂ := (((u₂)⁻¹ : Circle) : ℂ)
  set v₃ : ℂ := (u₃ : ℂ); set v₃' : ℂ := (((u₃)⁻¹ : Circle) : ℂ)
  have h1 : v₁ * v₁' = 1 := by
    dsimp only [v₁, v₁']; rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have h2 : v₂ * v₂' = 1 := by
    dsimp only [v₂, v₂']; rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have h3 : v₃ * v₃' = 1 := by
    dsimp only [v₃, v₃']; rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  linear_combination (v₂ * a * v₃ * v₂' * b * v₃' * c) * h1 +
    (a * v₃ * b * v₃' * c) * h2 + (a * b * c) * h3

/-- The Bargmann invariant $\mathrm{B}_{ijk}$ is invariant under independent $U(1)$ rephasing
$\psi_\ell \mapsto u_\ell \cdot \psi_\ell$ of the state representatives. -/
theorem bargmannInvariant_rephase_circle (ψ : Fin N → QubitVec) (u : Fin N → Circle)
    (i j k : Fin N) :
    bargmannInvariant (fun ℓ ↦ (u ℓ : ℂ) • ψ ℓ) i j k = bargmannInvariant ψ i j k :=
  bargmann_triple_rephase (ψ i) (ψ j) (ψ k) (u i) (u j) (u k)

/-- The Bargmann invariant $\mathrm{B}_{ijk}$ is invariant under the phase rescaling
$\psi_\ell \mapsto e^{i\theta_\ell} \psi_\ell$ ($\theta_\ell \in \mathbb{R}$) of the
representatives of the rays $[\psi_\ell] \in \mathbb{CP}^1$. -/
theorem bargmannInvariant_rephase_exp (ψ : Fin N → QubitVec) (θ : Fin N → ℝ)
    (i j k : Fin N) :
    bargmannInvariant (fun ℓ ↦ Complex.exp ((θ ℓ : ℂ) * Complex.I) • ψ ℓ) i j k =
      bargmannInvariant ψ i j k := by
  have hcircle :
      (fun ℓ ↦ Complex.exp ((θ ℓ : ℂ) * Complex.I) • ψ ℓ) =
        fun ℓ ↦ ((Circle.exp (θ ℓ) : Circle) : ℂ) • ψ ℓ := by
    ext ℓ a
    rw [Circle.coe_exp]
  rw [hcircle, bargmannInvariant_rephase_circle]

/-- The Bargmann invariant $\mathrm{B}_{ijk}$ depends only on the three projective rays
$[\psi_i], [\psi_j], [\psi_k] \in \mathbb{CP}^1$. -/
theorem bargmannInvariant_eq_of_ray_eq {ψ φ : Fin N → QubitVec} {i j k : Fin N}
    (hψi : IsNormalizedState (ψ i)) (hψj : IsNormalizedState (ψ j))
    (hψk : IsNormalizedState (ψ k))
    (hφi : IsNormalizedState (φ i)) (hφj : IsNormalizedState (φ j))
    (hφk : IsNormalizedState (φ k))
    (hi : rayOfNormalized (ψ i) hψi = rayOfNormalized (φ i) hφi)
    (hj : rayOfNormalized (ψ j) hψj = rayOfNormalized (φ j) hφj)
    (hk : rayOfNormalized (ψ k) hψk = rayOfNormalized (φ k) hφk) :
    bargmannInvariant ψ i j k = bargmannInvariant φ i j k := by
  obtain ⟨ui, hui⟩ := (rayOfNormalized_eq_iff hψi hφi).mp hi
  obtain ⟨uj, huj⟩ := (rayOfNormalized_eq_iff hψj hφj).mp hj
  obtain ⟨uk, huk⟩ := (rayOfNormalized_eq_iff hψk hφk).mp hk
  rw [bargmannInvariant_def, bargmannInvariant_def, hui, huj, huk,
    bargmann_triple_rephase]

/-- Nonvanishing of $\mathrm{B}_{ijk}$ when all three pairwise overlaps are nonzero. -/
lemma bargmannInvariant_ne_zero {ψ : Fin N → QubitVec} {i j k : Fin N}
    (hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) (hjk : ⟪ψ j, ψ k⟫_ℂ ≠ 0) (hki : ⟪ψ k, ψ i⟫_ℂ ≠ 0) :
    bargmannInvariant ψ i j k ≠ 0 :=
  mul_ne_zero (mul_ne_zero hij hjk) hki

/-- The **normalized Bargmann invariant**
$\widetilde{\mathrm{B}}_{ijk} := \mathrm{B}_{ijk} / |\mathrm{B}_{ijk}| \in U(1)$
for a triple with nonzero pairwise overlaps. -/
noncomputable def normalizedBargmannInvariant (ψ : Fin N → QubitVec) (i j k : Fin N)
    (hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) (hjk : ⟪ψ j, ψ k⟫_ℂ ≠ 0) (hki : ⟪ψ k, ψ i⟫_ℂ ≠ 0) : Circle :=
  unitPhase (bargmannInvariant ψ i j k) (bargmannInvariant_ne_zero hij hjk hki)

/-- Definitional unfolding of `normalizedBargmannInvariant`. -/
theorem normalizedBargmannInvariant_def (ψ : Fin N → QubitVec) (i j k : Fin N)
    (hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) (hjk : ⟪ψ j, ψ k⟫_ℂ ≠ 0) (hki : ⟪ψ k, ψ i⟫_ℂ ≠ 0) :
    normalizedBargmannInvariant ψ i j k hij hjk hki =
      unitPhase (bargmannInvariant ψ i j k) (bargmannInvariant_ne_zero hij hjk hki) := by rfl

/-- Coercion of `normalizedBargmannInvariant` to $\mathbb{C}$. -/
@[simp, norm_cast]
lemma coe_normalizedBargmannInvariant (ψ : Fin N → QubitVec) (i j k : Fin N)
    (hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) (hjk : ⟪ψ j, ψ k⟫_ℂ ≠ 0) (hki : ⟪ψ k, ψ i⟫_ℂ ≠ 0) :
    ((normalizedBargmannInvariant ψ i j k hij hjk hki : Circle) : ℂ) =
      bargmannInvariant ψ i j k / (‖bargmannInvariant ψ i j k‖ : ℂ) := by
  rw [normalizedBargmannInvariant_def, coe_unitPhase]

/-- The normalized Bargmann invariant $\widetilde{\mathrm{B}}_{ijk}$ depends only on the three
projective rays $[\psi_i], [\psi_j], [\psi_k] \in \mathbb{CP}^1$. -/
theorem normalizedBargmannInvariant_eq_of_ray_eq {ψ φ : Fin N → QubitVec} {i j k : Fin N}
    (hψi : IsNormalizedState (ψ i)) (hψj : IsNormalizedState (ψ j))
    (hψk : IsNormalizedState (ψ k))
    (hφi : IsNormalizedState (φ i)) (hφj : IsNormalizedState (φ j))
    (hφk : IsNormalizedState (φ k))
    (hψij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) (hψjk : ⟪ψ j, ψ k⟫_ℂ ≠ 0) (hψki : ⟪ψ k, ψ i⟫_ℂ ≠ 0)
    (hφij : ⟪φ i, φ j⟫_ℂ ≠ 0) (hφjk : ⟪φ j, φ k⟫_ℂ ≠ 0) (hφki : ⟪φ k, φ i⟫_ℂ ≠ 0)
    (hi : rayOfNormalized (ψ i) hψi = rayOfNormalized (φ i) hφi)
    (hj : rayOfNormalized (ψ j) hψj = rayOfNormalized (φ j) hφj)
    (hk : rayOfNormalized (ψ k) hψk = rayOfNormalized (φ k) hφk) :
    normalizedBargmannInvariant ψ i j k hψij hψjk hψki =
      normalizedBargmannInvariant φ i j k hφij hφjk hφki := by
  have hb := bargmannInvariant_eq_of_ray_eq hψi hψj hψk hφi hφj hφk hi hj hk
  ext
  simp only [coe_normalizedBargmannInvariant, hb]

/-! ### 3. Identification of Triangular Defects with Normalized Bargmann Invariants -/

/-- For every non-orthogonal triple $(i, j, k)$, the triangular defect
$\kappa_{ijk} = u_{ij} u_{jk} u_{ki}$ of the phase comparison matrix equals the normalized
Bargmann invariant $\widetilde{\mathrm{B}}_{ijk}$. -/
theorem triangularDefect_eq_normalizedBargmannInvariant {ψ : Fin N → QubitVec}
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    triangularDefect (phaseComparisonMatrix hnonorth) i j k =
      normalizedBargmannInvariant ψ i j k (hnonorth i j) (hnonorth j k) (hnonorth k i) := by
  ext
  simp only [triangularDefect_def, Circle.coe_mul, phaseComparisonMatrix_apply,
    coe_unitPhase, coe_normalizedBargmannInvariant, bargmannInvariant_def, norm_mul,
    Complex.ofReal_mul]
  ring

/-- For every non-orthogonal triple $(i, j, k)$, the triangular defect $\kappa_{ijk}$ depends only
on the three projective rays $[\psi_i], [\psi_j], [\psi_k] \in \mathbb{CP}^1$. -/
theorem triangularDefect_rephase_invariant {ψ φ : Fin N → QubitVec} {i j k : Fin N}
    (hψi : IsNormalizedState (ψ i)) (hψj : IsNormalizedState (ψ j))
    (hψk : IsNormalizedState (ψ k))
    (hφi : IsNormalizedState (φ i)) (hφj : IsNormalizedState (φ j))
    (hφk : IsNormalizedState (φ k))
    (hψ_no : NonOrthogonalFamily ψ) (hφ_no : NonOrthogonalFamily φ)
    (hi : rayOfNormalized (ψ i) hψi = rayOfNormalized (φ i) hφi)
    (hj : rayOfNormalized (ψ j) hψj = rayOfNormalized (φ j) hφj)
    (hk : rayOfNormalized (ψ k) hψk = rayOfNormalized (φ k) hφk) :
    triangularDefect (phaseComparisonMatrix hψ_no) i j k =
      triangularDefect (phaseComparisonMatrix hφ_no) i j k := by
  rw [triangularDefect_eq_normalizedBargmannInvariant hψ_no,
    triangularDefect_eq_normalizedBargmannInvariant hφ_no]
  exact normalizedBargmannInvariant_eq_of_ray_eq hψi hψj hψk hφi hφj hφk
    (hψ_no i j) (hψ_no j k) (hψ_no k i) (hφ_no i j) (hφ_no j k) (hφ_no k i) hi hj hk

/-- For every non-orthogonal triple $(i, j, k)$, multiplicative coherence $\kappa_{ijk} = 1$ holds
if and only if the Bargmann invariant $\mathrm{B}_{ijk}$ is a strictly positive real number
($\mathrm{Re}(\mathrm{B}_{ijk}) > 0$ and $\mathrm{Im}(\mathrm{B}_{ijk}) = 0$). -/
theorem triangularDefect_eq_one_iff_bargmann_pos {ψ : Fin N → QubitVec}
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    triangularDefect (phaseComparisonMatrix hnonorth) i j k = 1 ↔
      0 < (bargmannInvariant ψ i j k).re ∧ (bargmannInvariant ψ i j k).im = 0 := by
  rw [triangularDefect_eq_normalizedBargmannInvariant hnonorth, ← Circle.coe_eq_one,
    coe_normalizedBargmannInvariant]
  set B := bargmannInvariant ψ i j k
  have hB_ne : B ≠ 0 :=
    bargmannInvariant_ne_zero (hnonorth i j) (hnonorth j k) (hnonorth k i)
  have hnorm_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
  have hnormC_ne : (‖B‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  rw [div_eq_one_iff_eq hnormC_ne]
  refine ⟨fun h ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · rw [h]
    simp [hnorm_pos]
  · have hB_real : B = (B.re : ℂ) := Complex.ext rfl him
    have hnorm_eq : ‖B‖ = B.re := by
      rw [hB_real, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg hre.le]
    rw [hnorm_eq, ← hB_real]

/-- Modulus–phase factorization of the Bargmann invariant: for every non-orthogonal triple
$(i, j, k)$, $\mathrm{B}_{ijk}$ factors into the product of the positive amplitude moduli and the
unit triangular defect:
$\mathrm{B}_{ijk} = |g_{ij}| \, |g_{jk}| \, |g_{ki}| \, \kappa_{ijk}$. -/
theorem bargmannInvariant_eq_norm_mul_triangularDefect {ψ : Fin N → QubitVec}
    (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    bargmannInvariant ψ i j k =
      ((‖⟪ψ i, ψ j⟫_ℂ‖ * ‖⟪ψ j, ψ k⟫_ℂ‖ * ‖⟪ψ k, ψ i⟫_ℂ‖ : ℝ) : ℂ) *
        ((triangularDefect (phaseComparisonMatrix hnonorth) i j k : Circle) : ℂ) := by
  rw [triangularDefect_eq_normalizedBargmannInvariant hnonorth,
    coe_normalizedBargmannInvariant, bargmannInvariant_def, norm_mul, norm_mul,
    Complex.ofReal_mul, Complex.ofReal_mul]
  have h1 : (‖⟪ψ i, ψ j⟫_ℂ‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnonorth i j))
  have h2 : (‖⟪ψ j, ψ k⟫_ℂ‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnonorth j k))
  have h3 : (‖⟪ψ k, ψ i⟫_ℂ‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnonorth k i))
  field_simp [h1, h2, h3]

end Bargmann

end Papers.arxiv_2605_04092
