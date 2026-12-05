module

public import Papers.arxiv_2608_23655.Determinant
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Tushar Parab, Tarkeshwar Singh,
   Mukesh Kumar Nagar, "On Spectra of $\mathbb{T}$-Gain Digraphs", arXiv:2608.23655,
   https://arxiv.org/abs/2608.23655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Laplacian and Signless Laplacian Matrices of $\mathbb{T}$-Gain Digraphs

This module formalizes Section 5 of *"On Spectra of $\mathbb{T}$-Gain Digraphs"*
(`arXiv:2608.23655`, `main-5.tex:656-901`):

- Out-degree diagonal matrix `outDegMatrix`, gain Laplacian matrix `gainLaplacianMatrix`
  $L(\Phi)$, and signless gain Laplacian matrix `gainSignlessLaplacianMatrix` $Q(\Phi)$, together
  with their switching invariance and $Q(\Phi) = L(-\Phi)$.
- **Theorem 5.1 (`thm:coates`)**: Coates determinant formulas for $\det L(\Phi)$ and
  $\det Q(\Phi)$ over all elementary subdigraphs `allElemSubdigraphs Φ.digraph`.
- **Corollary 5.2 (`cor:coates`)**: Coates characteristic polynomial expansions for
  $p_L(\Phi, \lambda)$ and $p_Q(\Phi, \lambda)$.
- **Theorem 5.3 (`thm:sc-balance`)**: For nonempty strongly connected digraphs, TFAE between
  cycle balance, switching equivalence to $(D, \mathbf{1})$, Laplacian cospectrality with $L(D)$,
  and $0 \in \mathrm{spec}(L(\Phi))$.
- **Example 5.4 (`ex:weak-zero`, Figure 3)**: 4-vertex weakly connected (non-strongly-connected)
  non-cycle-balanced $\mathbb{T}$-gain digraph with $0 \in \mathrm{spec}(L(\Phi))$.
- **Corollary 5.5 (`cor:signless-balance`)**: For strongly connected digraphs,
  $0 \in \mathrm{spec}(Q(\Phi)) \iff \Phi$ is cycle antibalanced, implying cospectrality of
  $Q(\Phi)$ and $L(D)$.
- **Theorem 5.6 (`thm:gersgorin`)**: Geršgorin circle theorem `gersgorin_circle`.
- **Theorem 5.7 (`thm:LQ-rhp`)** and **Positive Stability**: spectral localization in the closed
  right half-plane, imaginary-axis rigidity (`z.re = 0 → z = 0`), and strict positive stability of
  $L(\Phi)$ (when not cycle balanced) and $Q(\Phi)$ (when not cycle antibalanced) for strongly
  connected digraphs.
-/

public section

open Finset Function Complex Polynomial
open scoped Matrix

namespace Papers.arxiv_2608_23655

section LaplacianMatrices

variable {V : Type*}

/-- The diagonal out-degree matrix $D^+ = \mathrm{diag}(\deg^+(v_1), \dots, \deg^+(v_n))$
of a finite digraph $D$. -/
noncomputable def outDegMatrix [Fintype V] [DecidableEq V] (D : Digraph V) : Matrix V V ℂ :=
  Matrix.diagonal (fun v ↦ (D.outDegree v : ℂ))

theorem outDegMatrix_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    outDegMatrix D = Matrix.diagonal (fun v ↦ (D.outDegree v : ℂ)) := by
  rfl

@[simp]
theorem outDegMatrix_apply [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) :
    outDegMatrix D i j = if i = j then (D.outDegree i : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

theorem outDegMatrix_diag [Fintype V] [DecidableEq V] (D : Digraph V) (i : V) :
    outDegMatrix D i i = (D.outDegree i : ℂ) := by
  simp

theorem outDegMatrix_apply_ne [Fintype V] [DecidableEq V] (D : Digraph V) {i j : V} (h : i ≠ j) :
    outDegMatrix D i j = 0 := by
  simp [h]

/-- The Laplacian matrix $L(\Phi) = D^+ - A(\Phi)$ of a $\mathbb{T}$-gain digraph $\Phi$. -/
noncomputable def gainLaplacianMatrix [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) :
    Matrix V V ℂ :=
  outDegMatrix Φ.digraph - gainAdjMatrix Φ

theorem gainLaplacianMatrix_def [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) :
    gainLaplacianMatrix Φ = outDegMatrix Φ.digraph - gainAdjMatrix Φ := by
  rfl

@[simp]
theorem gainLaplacianMatrix_apply [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) (i j : V) :
    gainLaplacianMatrix Φ i j =
      (if i = j then (Φ.digraph.outDegree i : ℂ) else 0) - gainAdjMatrix Φ i j := by
  rw [gainLaplacianMatrix_def, Matrix.sub_apply, outDegMatrix_apply]

theorem gainLaplacianMatrix_diag [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) (i : V) :
    gainLaplacianMatrix Φ i i = (Φ.digraph.outDegree i : ℂ) := by
  simp [gainAdjMatrix_diag]

theorem gainLaplacianMatrix_apply_ne [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) {i j : V}
    (h : i ≠ j) : gainLaplacianMatrix Φ i j = -gainAdjMatrix Φ i j := by
  simp [h]

theorem gainLaplacianMatrix_trivial [Fintype V] [DecidableEq V] (D : Digraph V)
    (hD : D.IsLoopless) :
    gainLaplacianMatrix (TGainDigraph.trivial D hD) = outDegMatrix D - D.adjMatrix ℂ := by
  rw [gainLaplacianMatrix_def, TGainDigraph.trivial_digraph, gainAdjMatrix_trivial]

/-- The signless Laplacian matrix $Q(\Phi) = D^+ + A(\Phi)$ of a $\mathbb{T}$-gain digraph
$\Phi$. -/
noncomputable def gainSignlessLaplacianMatrix [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) :
    Matrix V V ℂ :=
  outDegMatrix Φ.digraph + gainAdjMatrix Φ

theorem gainSignlessLaplacianMatrix_def [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) :
    gainSignlessLaplacianMatrix Φ = outDegMatrix Φ.digraph + gainAdjMatrix Φ := by
  rfl

@[simp]
theorem gainSignlessLaplacianMatrix_apply [Fintype V] [DecidableEq V] (Φ : TGainDigraph V)
    (i j : V) :
    gainSignlessLaplacianMatrix Φ i j =
      (if i = j then (Φ.digraph.outDegree i : ℂ) else 0) + gainAdjMatrix Φ i j := by
  rw [gainSignlessLaplacianMatrix_def, Matrix.add_apply, outDegMatrix_apply]

theorem gainSignlessLaplacianMatrix_diag [Fintype V] [DecidableEq V] (Φ : TGainDigraph V)
    (i : V) : gainSignlessLaplacianMatrix Φ i i = (Φ.digraph.outDegree i : ℂ) := by
  simp [gainAdjMatrix_diag]

theorem gainSignlessLaplacianMatrix_apply_ne [Fintype V] [DecidableEq V] (Φ : TGainDigraph V)
    {i j : V} (h : i ≠ j) : gainSignlessLaplacianMatrix Φ i j = gainAdjMatrix Φ i j := by
  simp [h]

/-- Signless Laplacian equals the Laplacian of the negated gain digraph: $Q(\Phi) = L(-\Phi)$. -/
theorem gainSignlessLaplacianMatrix_eq_gainLaplacianMatrix_neg [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) :
    gainSignlessLaplacianMatrix Φ = gainLaplacianMatrix (-Φ) := by
  rw [gainSignlessLaplacianMatrix_def, gainLaplacianMatrix_def, neg_digraph, gainAdjMatrix_neg,
    sub_neg_eq_add]

private theorem switchMatrix_conj_diagonal [Fintype V] [DecidableEq V] (σ : V → Circle)
    (d : V → ℂ) :
    switchMatrix σ * Matrix.diagonal d * (switchMatrix σ)⁻¹ = Matrix.diagonal d := by
  have hcomm : switchMatrix σ * Matrix.diagonal d = Matrix.diagonal d * switchMatrix σ := by
    rw [switchMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext v
    exact mul_comm _ _
  rw [hcomm, mul_assoc, switchMatrix_inv_eq_conjTranspose, switchMatrix_isUnit, mul_one]

theorem gainLaplacianMatrix_switch [Fintype V] [DecidableEq V] (Φ : TGainDigraph V)
    (σ : V → Circle) :
    gainLaplacianMatrix (switch Φ σ) =
      switchMatrix σ * gainLaplacianMatrix Φ * (switchMatrix σ)⁻¹ := by
  rw [gainLaplacianMatrix_def, gainLaplacianMatrix_def, switch_digraph,
    gainAdjMatrix_switch, outDegMatrix_def]
  rw [Matrix.mul_sub, Matrix.sub_mul, switchMatrix_conj_diagonal]

theorem gainSignlessLaplacianMatrix_switch [Fintype V] [DecidableEq V] (Φ : TGainDigraph V)
    (σ : V → Circle) :
    gainSignlessLaplacianMatrix (switch Φ σ) =
      switchMatrix σ * gainSignlessLaplacianMatrix Φ * (switchMatrix σ)⁻¹ := by
  rw [gainSignlessLaplacianMatrix_def, gainSignlessLaplacianMatrix_def, switch_digraph,
    gainAdjMatrix_switch, outDegMatrix_def]
  rw [Matrix.mul_add, Matrix.add_mul, switchMatrix_conj_diagonal]

private theorem charpoly_switch_conj [Fintype V] [DecidableEq V] (M : Matrix V V ℂ)
    (σ : V → Circle) :
    (switchMatrix σ * M * (switchMatrix σ)⁻¹).charpoly = M.charpoly := by
  rw [switchMatrix_inv_eq_conjTranspose]
  have h1 : switchMatrix σ = (switchMatrix (fun v ↦ (σ v)⁻¹))ᴴ := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst hij
      rw [switchMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        switchMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Circle.coe_inv_eq_conj, starRingEnd_apply, star_star]
    · rw [switchMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        switchMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij)), star_zero]
  have hunit : ∀ v : V, ‖((σ v)⁻¹ : ℂ)‖ = 1 := fun v ↦ ((σ v)⁻¹).norm_coe
  have hinv_inv : (switchMatrix σ)ᴴ = switchMatrix (fun v ↦ (σ v)⁻¹) := by
    rw [h1, Matrix.conjTranspose_conjTranspose]
  rw [hinv_inv]
  conv_lhs => rw [h1]
  exact Matrix.charpoly_conjTranspose_diagonal_mul_mul_diagonal hunit M

theorem charpoly_gainLaplacianMatrix_switch [Fintype V] [DecidableEq V] (Φ : TGainDigraph V)
    (σ : V → Circle) :
    (gainLaplacianMatrix (switch Φ σ)).charpoly = (gainLaplacianMatrix Φ).charpoly := by
  rw [gainLaplacianMatrix_switch]
  exact charpoly_switch_conj (gainLaplacianMatrix Φ) σ

theorem charpoly_gainSignlessLaplacianMatrix_switch [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) (σ : V → Circle) :
    (gainSignlessLaplacianMatrix (switch Φ σ)).charpoly =
      (gainSignlessLaplacianMatrix Φ).charpoly := by
  rw [gainSignlessLaplacianMatrix_switch]
  exact charpoly_switch_conj (gainSignlessLaplacianMatrix Φ) σ

/-- All elementary subdigraphs $\mathcal{E}(D)$ of a finite digraph $D$ (across all vertex
subsets $S \subseteq V$, including the empty elementary subdigraph). -/
noncomputable def allElemSubdigraphs [Fintype V] (D : Digraph V) :
    Finset (Σ S : Finset V, Equiv.Perm S) := by
  classical
  exact (Finset.univ : Finset (Finset V)).sigma fun S ↦
    Finset.univ.filter fun σ : Equiv.Perm S ↦ (D.induce (S : Set V)).IsOneFactor σ

theorem allElemSubdigraphs_def [Fintype V] (D : Digraph V) :
    allElemSubdigraphs D =
      by
        classical
        exact (Finset.univ : Finset (Finset V)).sigma fun S ↦
          Finset.univ.filter fun σ : Equiv.Perm S ↦ (D.induce (S : Set V)).IsOneFactor σ := by
  rfl

@[simp]
theorem mem_allElemSubdigraphs_iff [Fintype V] {D : Digraph V}
    {E : Σ S : Finset V, Equiv.Perm S} :
    E ∈ allElemSubdigraphs D ↔ (D.induce (E.1 : Set V)).IsOneFactor E.2 := by
  classical
  simp [allElemSubdigraphs]

end LaplacianMatrices

section CoatesFormulas

private lemma neg_one_pow_sub_mul_neg_one_pow {R : Type*} [CommRing R] {a b : ℕ}
    (h : b ≤ a) : (-1 : R) ^ (a - b) * (-1 : R) ^ a = (-1 : R) ^ b := by
  have h1 : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : R) ^ (a - b) * (-1 : R) ^ a
      = (-1 : R) ^ ((a - b) + a) := (pow_add _ _ _).symm
    _ = (-1 : R) ^ (2 * a - b) := by congr 1; omega
    _ = (-1 : R) ^ (2 * a - b) * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [h1, mul_one]
    _ = ((-1 : R) ^ (2 * a - b) * (-1 : R) ^ b) * (-1 : R) ^ b := by ring
    _ = (-1 : R) ^ (2 * a) * (-1 : R) ^ b := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ = (-1 : R) ^ b := by rw [pow_mul]; norm_num

private lemma neg_one_pow_sub_eq_add {R : Type*} [CommRing R] {a b : ℕ} (h : b ≤ a) :
    (-1 : R) ^ (a - b) = (-1 : R) ^ (a + b) := by
  have h1 : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : R) ^ (a - b)
      = (-1 : R) ^ (a - b) * ((-1 : R) ^ b * (-1 : R) ^ b) := by rw [h1, mul_one]
    _ = ((-1 : R) ^ (a - b) * (-1 : R) ^ b) * (-1 : R) ^ b := by ring
    _ = (-1 : R) ^ a * (-1 : R) ^ b := by rw [← pow_add, Nat.sub_add_cancel h]
    _ = (-1 : R) ^ (a + b) := (pow_add _ _ _).symm

private theorem elemCycleCount_le_card {V : Type*} {S : Finset V}
    (τ : Equiv.Perm S) : elemCycleCount τ ≤ S.card := by
  rw [elemCycleCount_def]
  exact τ.orbitCount_le_card.trans_eq (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

/-- General Coates determinant expansion over any commutative ring `R` for
`Matrix.diagonal d + c • (gainAdjMatrix Φ).map f`. -/
private theorem det_diagonal_add_smul_map_gainAdjMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (Φ : TGainDigraph V) (d : V → R) (c : R) (f : ℂ →+* R) :
    (Matrix.diagonal d + c • (gainAdjMatrix Φ).map f).det =
      ∑ E ∈ allElemSubdigraphs Φ.digraph,
        (-1 : R) ^ (E.1.card - elemCycleCount E.2) * c ^ E.1.card *
          f (subdigraphElemGain Φ E : ℂ) * ∏ v ∉ E.1, d v := by
  classical
  let M : Matrix V V R := Matrix.diagonal d + c • (gainAdjMatrix Φ).map f
  rw [Matrix.det_apply]
  have hinv_sum :
      (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ i : V, M (σ i) i) =
        ∑ σ : Equiv.Perm V, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : V, M i (σ i) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm V)) _ _ fun σ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    simp
  rw [hinv_sum]
  let validPerms : Finset (Equiv.Perm V) :=
    Finset.univ.filter fun σ : Equiv.Perm V ↦ ∀ v ∈ σ.support, Φ.digraph.Adj v (σ v)
  have hvanish :
      (∑ σ : Equiv.Perm V, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : V, M i (σ i)) =
        ∑ σ ∈ validPerms, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : V, M i (σ i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : ∀ v ∈ σ.support, Φ.digraph.Adj v (σ v)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hσ hn)]
    · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hσ)]
      push Not at hσ
      obtain ⟨v₀, hv₀sup, hv₀not⟩ := hσ
      have hne : σ v₀ ≠ v₀ := Equiv.Perm.mem_support.mp hv₀sup
      have hM0 : M v₀ (σ v₀) = 0 := by
        simp [M, Matrix.diagonal_apply_ne _ hne.symm, hv₀not]
      have hprod0 : ∏ i : V, M i (σ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) hM0
      rw [hprod0, mul_zero]
  rw [hvanish]
  symm
  refine Finset.sum_bij (fun E _ ↦ Equiv.Perm.ofSubtype E.2) ?_ ?_ ?_ ?_
  · intro E hE
    rw [mem_allElemSubdigraphs_iff] at hE
    simp only [validPerms, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    rw [Equiv.Perm.mem_support] at hv
    by_cases hvE : v ∈ E.1
    · have h1f := Digraph.induce_adj.mp (hE ⟨v, hvE⟩)
      rwa [Equiv.Perm.ofSubtype_apply_of_mem _ hvE]
    · exact absurd (Equiv.Perm.ofSubtype_apply_of_not_mem _ hvE) hv
  · intro E₁ hE₁ E₂ hE₂ heq
    rw [mem_allElemSubdigraphs_iff] at hE₁ hE₂
    rcases E₁ with ⟨S₁, τ₁⟩
    rcases E₂ with ⟨S₂, τ₂⟩
    have hsup₁ : (Equiv.Perm.ofSubtype τ₁).support = S₁ := by
      ext v
      rw [Equiv.Perm.mem_support]
      by_cases hv : v ∈ S₁
      · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hv]
        refine ⟨fun _ ↦ hv, fun _ hfix ↦ ?_⟩
        have hadj := Digraph.induce_adj.mp (hE₁ ⟨v, hv⟩)
        have hsub : τ₁ ⟨v, hv⟩ = ⟨v, hv⟩ := Subtype.ext hfix
        rw [hsub] at hadj
        exact Φ.loopless v hadj
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hv]
        exact ⟨fun hne ↦ absurd rfl hne, fun hmem ↦ absurd hmem hv⟩
    have hsup₂ : (Equiv.Perm.ofSubtype τ₂).support = S₂ := by
      ext v
      rw [Equiv.Perm.mem_support]
      by_cases hv : v ∈ S₂
      · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hv]
        refine ⟨fun _ ↦ hv, fun _ hfix ↦ ?_⟩
        have hadj := Digraph.induce_adj.mp (hE₂ ⟨v, hv⟩)
        have hsub : τ₂ ⟨v, hv⟩ = ⟨v, hv⟩ := Subtype.ext hfix
        rw [hsub] at hadj
        exact Φ.loopless v hadj
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hv]
        exact ⟨fun hne ↦ absurd rfl hne, fun hmem ↦ absurd hmem hv⟩
    have hS : S₁ = S₂ := by rw [← hsup₁, ← hsup₂, heq]
    subst hS
    have hτ : τ₁ = τ₂ := Equiv.Perm.ofSubtype_injective heq
    subst hτ
    rfl
  · intro σ hσ
    simp only [validPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hmem_iff : ∀ v : V, σ v ∈ σ.support ↔ v ∈ σ.support := fun v ↦ by
      simpa only [Equiv.Perm.mem_support] using σ.injective.ne_iff
    let τ : Equiv.Perm σ.support := σ.subtypePerm hmem_iff
    have hE_mem :
        (⟨σ.support, τ⟩ : Σ S : Finset V, Equiv.Perm S) ∈ allElemSubdigraphs Φ.digraph := by
      rw [mem_allElemSubdigraphs_iff]
      intro v
      exact Digraph.induce_adj.mpr (hσ v.1 v.2)
    refine ⟨⟨σ.support, τ⟩, hE_mem, ?_⟩
    exact Equiv.Perm.ofSubtype_subtypePerm hmem_iff fun v hv ↦ Equiv.Perm.mem_support.mpr hv
  · intro E hE
    rw [mem_allElemSubdigraphs_iff] at hE
    let σ := Equiv.Perm.ofSubtype E.2
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) =
        (-1 : R) ^ (E.1.card - elemCycleCount E.2) := by
      change ((Equiv.Perm.sign (Equiv.Perm.ofSubtype E.2) : ℤ) : R) = _
      rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount]
      simp only [Fintype.card_coe, elemCycleCount_def]
      push_cast
      rfl
    have hprod_split :
        ∏ i : V, M i (σ i) =
          (∏ i ∈ E.1, M i (σ i)) * (∏ i ∈ E.1ᶜ, M i (σ i)) :=
      (Finset.prod_mul_prod_compl E.1 (fun i ↦ M i (σ i))).symm
    have hprod_in : ∏ i ∈ E.1, M i (σ i) =
        c ^ E.1.card * f (subdigraphElemGain Φ E : ℂ) := by
      have hterm_in : ∀ i (hi : i ∈ E.1), M i (σ i) = c * f (Φ.gain i (E.2 ⟨i, hi⟩).1 : ℂ) := by
        intro i hi
        have hσi : σ i = (E.2 ⟨i, hi⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem E.2 hi
        have hadj : Φ.digraph.Adj i (E.2 ⟨i, hi⟩).1 := Digraph.induce_adj.mp (hE ⟨i, hi⟩)
        have hne : i ≠ (E.2 ⟨i, hi⟩).1 := Φ.loopless.ne_of_adj hadj
        simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, hσi,
          Matrix.diagonal_apply_ne _ hne, zero_add, gainAdjMatrix_apply_of_adj hadj]
      calc ∏ i ∈ E.1, M i (σ i)
          = ∏ i : E.1, M i.1 (σ i.1) := (Finset.prod_coe_sort E.1 (fun i ↦ M i (σ i))).symm
        _ = ∏ i : E.1, (c * f (Φ.gain i.1 (E.2 i).1 : ℂ)) :=
            Finset.prod_congr rfl fun i _ ↦ hterm_in i.1 i.2
        _ = (∏ _i : E.1, c) * ∏ i : E.1, f (Φ.gain i.1 (E.2 i).1 : ℂ) := Finset.prod_mul_distrib
        _ = c ^ E.1.card * f (subdigraphElemGain Φ E : ℂ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, subdigraphElemGain_def]
            congr 1
            change (∏ i : E.1, f (Φ.gain i.1 (E.2 i).1 : ℂ)) =
              f (Circle.coeHom (∏ v : E.1, Φ.gain v.1 (E.2 v).1))
            rw [map_prod, map_prod]
            rfl
    have hprod_out : ∏ i ∈ E.1ᶜ, M i (σ i) = ∏ v ∉ E.1, d v := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnot : i ∉ E.1 := (Finset.mem_compl.mp hi)
      have hfix : σ i = i := Equiv.Perm.ofSubtype_apply_of_not_mem E.2 hnot
      simp only [M, hfix, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        smul_eq_mul, Matrix.map_apply, gainAdjMatrix_diag, map_zero, mul_zero, add_zero]
    rw [hsign, hprod_split, hprod_in, hprod_out]
    ring

/-- **Theorem 5.1 (`thm:coates`, Laplacian)**:
$\det L(\Phi) = \sum_{\mathsf{E} \in \mathcal{E}(D)}
  (-1)^{c(\mathsf{E})} \varphi(\mathsf{E}) \prod_{v \notin V(\mathsf{E})} \deg^+(v)$. -/
theorem det_gainLaplacianMatrix {V : Type*} [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) :
    (gainLaplacianMatrix Φ).det =
      ∑ E ∈ allElemSubdigraphs Φ.digraph,
        (-1 : ℂ) ^ elemCycleCount E.2 * (subdigraphElemGain Φ E : ℂ) *
          ∏ v ∉ E.1, (Φ.digraph.outDegree v : ℂ) := by
  have hmat : gainLaplacianMatrix Φ =
      Matrix.diagonal (fun v ↦ (Φ.digraph.outDegree v : ℂ)) +
        (-1 : ℂ) • (gainAdjMatrix Φ).map (RingHom.id ℂ) := by
    rw [gainLaplacianMatrix_def, outDegMatrix_def]
    simp [sub_eq_add_neg]
  rw [hmat, det_diagonal_add_smul_map_gainAdjMatrix]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [RingHom.id_apply, neg_one_pow_sub_mul_neg_one_pow (elemCycleCount_le_card E.2)]

/-- **Theorem 5.1 (`thm:coates`, signless Laplacian)**:
$\det Q(\Phi) = \sum_{\mathsf{E} \in \mathcal{E}(D)}
  (-1)^{|V(\mathsf{E})| + c(\mathsf{E})} \varphi(\mathsf{E})
  \prod_{v \notin V(\mathsf{E})} \deg^+(v)$. -/
theorem det_gainSignlessLaplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) :
    (gainSignlessLaplacianMatrix Φ).det =
      ∑ E ∈ allElemSubdigraphs Φ.digraph,
        (-1 : ℂ) ^ (E.1.card + elemCycleCount E.2) * (subdigraphElemGain Φ E : ℂ) *
          ∏ v ∉ E.1, (Φ.digraph.outDegree v : ℂ) := by
  have hmat : gainSignlessLaplacianMatrix Φ =
      Matrix.diagonal (fun v ↦ (Φ.digraph.outDegree v : ℂ)) +
        (1 : ℂ) • (gainAdjMatrix Φ).map (RingHom.id ℂ) := by
    rw [gainSignlessLaplacianMatrix_def, outDegMatrix_def]
    simp
  rw [hmat, det_diagonal_add_smul_map_gainAdjMatrix]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [RingHom.id_apply, one_pow, mul_one,
    neg_one_pow_sub_eq_add (elemCycleCount_le_card E.2)]

/-- **Corollary 5.2 (`cor:coates`, Laplacian characteristic polynomial)**:
$p_L(\Phi, \lambda) = \sum_{\mathsf{E} \in \mathcal{E}(D)}
  (-1)^{|V(\mathsf{E})| - c(\mathsf{E})} \varphi(\mathsf{E})
  \prod_{v \notin V(\mathsf{E})} (\lambda - \deg^+(v))$. -/
theorem charpoly_gainLaplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) :
    (gainLaplacianMatrix Φ).charpoly =
      ∑ E ∈ allElemSubdigraphs Φ.digraph,
        Polynomial.C ((-1 : ℂ) ^ (E.1.card - elemCycleCount E.2) *
          (subdigraphElemGain Φ E : ℂ)) *
          ∏ v ∉ E.1, (Polynomial.X - Polynomial.C (Φ.digraph.outDegree v : ℂ)) := by
  have hcm : (gainLaplacianMatrix Φ).charmatrix =
      Matrix.diagonal (fun v ↦ Polynomial.X - Polynomial.C (Φ.digraph.outDegree v : ℂ)) +
        (1 : ℂ[X]) • (gainAdjMatrix Φ).map Polynomial.C := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Matrix.charpoly, hcm, det_diagonal_add_smul_map_gainAdjMatrix]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [one_pow, mul_one, map_mul, map_pow, map_neg, map_one]

/-- **Corollary 5.2 (`cor:coates`, signless Laplacian characteristic polynomial)**:
$p_Q(\Phi, \lambda) = \sum_{\mathsf{E} \in \mathcal{E}(D)}
  (-1)^{c(\mathsf{E})} \varphi(\mathsf{E})
  \prod_{v \notin V(\mathsf{E})} (\lambda - \deg^+(v))$. -/
theorem charpoly_gainSignlessLaplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) :
    (gainSignlessLaplacianMatrix Φ).charpoly =
      ∑ E ∈ allElemSubdigraphs Φ.digraph,
        Polynomial.C ((-1 : ℂ) ^ elemCycleCount E.2 * (subdigraphElemGain Φ E : ℂ)) *
          ∏ v ∉ E.1, (Polynomial.X - Polynomial.C (Φ.digraph.outDegree v : ℂ)) := by
  have hcm : (gainSignlessLaplacianMatrix Φ).charmatrix =
      Matrix.diagonal (fun v ↦ Polynomial.X - Polynomial.C (Φ.digraph.outDegree v : ℂ)) +
        (-1 : ℂ[X]) • (gainAdjMatrix Φ).map Polynomial.C := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Matrix.charpoly, hcm, det_diagonal_add_smul_map_gainAdjMatrix]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [neg_one_pow_sub_mul_neg_one_pow (elemCycleCount_le_card E.2), map_mul, map_pow, map_neg,
    map_one]

end CoatesFormulas

section BalanceCriteria

private theorem zero_mem_spectrum_gainLaplacianMatrix_trivial {V : Type*} [Nonempty V] [Fintype V]
    [DecidableEq V] (D : Digraph V) (hD : D.IsLoopless) :
    (0 : ℂ) ∈ spectrum ℂ (gainLaplacianMatrix (TGainDigraph.trivial D hD)) := by
  classical
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun _ ↦ 1, Function.ne_iff.mpr ⟨Classical.arbitrary V, one_ne_zero⟩, ?_⟩
  ext i
  rw [Matrix.mulVec, Pi.smul_apply, smul_eq_mul, zero_mul]
  simp only [dotProduct, gainLaplacianMatrix_apply, TGainDigraph.trivial_digraph, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i (fun _ ↦ (D.outDegree i : ℂ))]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hadj_sum : (∑ j : V, gainAdjMatrix (TGainDigraph.trivial D hD) i j) =
      (D.outDegree i : ℂ) := by
    rw [gainAdjMatrix_trivial]
    simp only [Digraph.adjMatrix_apply, Finset.sum_boole, D.outDegree_eq_card_filter i]
  rw [hadj_sum, sub_self]

/-- **Theorem 5.3 (`thm:sc-balance`)**: for a $\mathbb{T}$-gain digraph $\Phi = (D, \varphi)$
on a nonempty finite vertex set whose underlying digraph $D$ is strongly connected, the following
are equivalent:
1. $\Phi$ is cycle balanced;
2. $\Phi \sim (D, \mathbf{1})$ (equivalently $\Phi$ admits a potential function);
3. $L(\Phi)$ is cospectral with $L(D)$;
4. $0 \in \mathrm{spec}(L(\Phi))$. -/
theorem gainLaplacian_balance_tfae {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    {Φ : TGainDigraph V} (hsc : Φ.digraph.IsStronglyConnected) :
    List.TFAE
      [ IsCycleBalanced Φ
      , IsSwitchingEquiv Φ (TGainDigraph.trivial Φ.digraph Φ.loopless)
      , AreCospectral (gainLaplacianMatrix Φ)
          (gainLaplacianMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless))
      , (0 : ℂ) ∈ spectrum ℂ (gainLaplacianMatrix Φ) ] := by
  have h12 : IsCycleBalanced Φ ↔
      IsSwitchingEquiv Φ (TGainDigraph.trivial Φ.digraph Φ.loopless) :=
    (isCycleBalanced_tfae_of_isStronglyConnected hsc).out 1 2
  have h23 : IsSwitchingEquiv Φ (TGainDigraph.trivial Φ.digraph Φ.loopless) →
      AreCospectral (gainLaplacianMatrix Φ)
        (gainLaplacianMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)) := by
    rintro ⟨σ, hσ⟩
    rw [areCospectral_iff, hσ, charpoly_gainLaplacianMatrix_switch]
  have h34 : AreCospectral (gainLaplacianMatrix Φ)
        (gainLaplacianMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)) →
      (0 : ℂ) ∈ spectrum ℂ (gainLaplacianMatrix Φ) := by
    intro hcos
    rw [areCospectral_iff] at hcos
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcos, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact zero_mem_spectrum_gainLaplacianMatrix_trivial Φ.digraph Φ.loopless
  have h42 : (0 : ℂ) ∈ spectrum ℂ (gainLaplacianMatrix Φ) →
      IsSwitchingEquiv Φ (TGainDigraph.trivial Φ.digraph Φ.loopless) := by
    classical
    intro hzero
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hzero
    obtain ⟨y, hy_ne, hy_eq⟩ := hzero
    have hrow : ∀ i : V,
        (Φ.digraph.outDegree i : ℂ) * y i =
          ∑ j ∈ Finset.univ.filter (Φ.digraph.Adj i), (Φ.gain i j : ℂ) * y j := by
      intro i
      have hi := congrFun hy_eq i
      rw [Matrix.mulVec, Pi.smul_apply, smul_eq_mul, zero_mul] at hi
      have hdot : dotProduct (gainLaplacianMatrix Φ i) y =
          (Φ.digraph.outDegree i : ℂ) * y i -
            ∑ j ∈ Finset.univ.filter (Φ.digraph.Adj i), (Φ.gain i j : ℂ) * y j := by
        simp only [dotProduct, gainLaplacianMatrix_apply, sub_mul, ite_mul, zero_mul]
        rw [Finset.sum_sub_distrib,
          Finset.sum_ite_eq Finset.univ i (fun x ↦ (Φ.digraph.outDegree i : ℂ) * y x)]
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hadj : Φ.digraph.Adj i j
        · rw [gainAdjMatrix_apply_of_adj hadj, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
        · rw [gainAdjMatrix_apply_of_not_adj hadj, zero_mul,
            ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
      rw [hdot] at hi
      exact sub_eq_zero.mp hi
    let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun v ↦ ‖y v‖)
    have hm_pos : 0 < m := by
      obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy_ne
      exact (norm_pos_iff.mpr hv₀).trans_le
        (Finset.le_sup' (fun v ↦ ‖y v‖) (Finset.mem_univ v₀))
    have hy_le : ∀ v : V, ‖y v‖ ≤ m := fun v ↦ Finset.le_sup' (fun w ↦ ‖y w‖) (Finset.mem_univ v)
    let U : Set V := {v : V | ‖y v‖ = m}
    have hU_ne : U.Nonempty := by
      obtain ⟨v₁, -, hv₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v ↦ ‖y v‖)
      exact ⟨v₁, hv₁.symm⟩
    have hU_closed : ∀ i ∈ U, ∀ j : V, Φ.digraph.Adj i j → j ∈ U := by
      intro i hi j hij
      let s := Finset.univ.filter (Φ.digraph.Adj i)
      have hcard : (s.card : ℝ) = (Φ.digraph.outDegree i : ℝ) := by
        rw [Φ.digraph.outDegree_eq_card_filter i]
      have hnorm_eq : ‖∑ k ∈ s, (Φ.gain i k : ℂ) * y k‖ = (s.card : ℝ) * m := by
        rw [← hrow i, norm_mul, Complex.norm_natCast, hcard, show ‖y i‖ = m from hi]
      have hsum_le : ∑ k ∈ s, ‖y k‖ ≤ ∑ _k ∈ s, m :=
        Finset.sum_le_sum fun k _ ↦ hy_le k
      have htri : ‖∑ k ∈ s, (Φ.gain i k : ℂ) * y k‖ ≤ ∑ k ∈ s, ‖y k‖ := by
        calc ‖∑ k ∈ s, (Φ.gain i k : ℂ) * y k‖
            ≤ ∑ k ∈ s, ‖(Φ.gain i k : ℂ) * y k‖ := norm_sum_le _ _
          _ = ∑ k ∈ s, ‖y k‖ := Finset.sum_congr rfl fun k _ ↦ by
              rw [norm_mul, Circle.norm_coe, one_mul]
      have hsum_const : ∑ _k ∈ s, m = (s.card : ℝ) * m := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have heq_sum : ∑ k ∈ s, ‖y k‖ = ∑ _k ∈ s, m :=
        le_antisymm hsum_le (hsum_const ▸ hnorm_eq ▸ htri)
      exact (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hy_le k)).mp heq_sum j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
    have hU_univ : U = Set.univ := by
      by_contra hnu
      obtain ⟨i, hiU, j, hjU, hij⟩ := hsc.exists_adj_mem_notMem hU_ne hnu
      exact hjU (hU_closed i hiU j hij)
    have hy_norm : ∀ v : V, ‖y v‖ = m := fun v ↦ by
      have hv : v ∈ U := hU_univ.symm ▸ Set.mem_univ v
      exact hv
    have hy_ne_all : ∀ v : V, y v ≠ 0 := fun v h ↦ by
      have hm0 := hy_norm v
      rw [h, norm_zero] at hm0
      linarith
    have hgain_eq : ∀ ⦃i j : V⦄, Φ.digraph.Adj i j → (Φ.gain i j : ℂ) * y j = y i := by
      intro i j hij
      let s := Finset.univ.filter (Φ.digraph.Adj i)
      have hcard : (Φ.digraph.outDegree i : ℂ) = (s.card : ℂ) := by
        rw [Φ.digraph.outDegree_eq_card_filter i]
      have hsum_one : ∑ k ∈ s, ((Φ.gain i k : ℂ) * y k / y i) = (s.card : ℂ) := by
        rw [← Finset.sum_div, ← hrow i, hcard]
        field_simp [hy_ne_all i]
      have hnorm_one : ∀ k ∈ s, ‖(Φ.gain i k : ℂ) * y k / y i‖ = 1 := fun k _ ↦ by
        rw [norm_div, norm_mul, Circle.norm_coe, one_mul, hy_norm k, hy_norm i,
          div_self hm_pos.ne']
      have hunit := eq_one_of_sum_eq_card_of_norm_eq_one s
        (fun k ↦ (Φ.gain i k : ℂ) * y k / y i) hnorm_one hsum_one j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      exact (div_eq_one_iff_eq (hy_ne_all i)).mp hunit
    let σ : V → Circle := fun v ↦
      ⟨starRingEnd ℂ (y v) / (m : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos,
          hy_norm v, div_self hm_pos.ne'])⟩
    rw [← exists_isPotential_iff_isSwitchingEquiv_trivial]
    refine ⟨σ, fun i j hij ↦ Circle.ext ?_⟩
    have hstarj : y j * starRingEnd ℂ (y j) = (m : ℂ) * (m : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hy_norm j, Complex.ofReal_pow]
      ring
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
    have hσ_coe : ∀ v : V, (σ v : ℂ) = starRingEnd ℂ (y v) / (m : ℂ) := fun _ ↦ rfl
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj, hσ_coe i, hσ_coe j, map_div₀,
      Complex.conj_conj, Complex.conj_ofReal]
    have heq := hgain_eq hij
    apply_fun (· * starRingEnd ℂ (y j)) at heq
    calc (Φ.gain i j : ℂ)
        = (Φ.gain i j : ℂ) * (y j * starRingEnd ℂ (y j)) / ((m : ℂ) * (m : ℂ)) := by
          rw [hstarj, mul_div_cancel_right₀ _ (mul_ne_zero hmC hmC)]
      _ = ((Φ.gain i j : ℂ) * y j * starRingEnd ℂ (y j)) / ((m : ℂ) * (m : ℂ)) := by ring
      _ = (y i * starRingEnd ℂ (y j)) / ((m : ℂ) * (m : ℂ)) := by rw [heq]
      _ = (y i / (m : ℂ)) * (starRingEnd ℂ (y j) / (m : ℂ)) := by ring
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 2 := h42
  tfae_finish

/-- **Corollary 5.5 (`cor:signless-balance`, zero eigenvalue)**: for a nonempty strongly connected
$\mathbb{T}$-gain digraph $\Phi$, $0 \in \mathrm{spec}(Q(\Phi))$ if and only if $\Phi$ is cycle
antibalanced. -/
theorem zero_mem_spectrum_signlessLaplacian_iff {V : Type*} [Nonempty V] [Fintype V]
    [DecidableEq V] {Φ : TGainDigraph V} (hsc : Φ.digraph.IsStronglyConnected) :
    (0 : ℂ) ∈ spectrum ℂ (gainSignlessLaplacianMatrix Φ) ↔ IsCycleAntibalanced Φ := by
  rw [gainSignlessLaplacianMatrix_eq_gainLaplacianMatrix_neg,
    isCycleAntibalanced_iff_neg_isCycleBalanced]
  have hsc' : (-Φ).digraph.IsStronglyConnected := by rwa [neg_digraph]
  exact (gainLaplacian_balance_tfae hsc').out 4 1

/-- **Corollary 5.5 (`cor:signless-balance`, cospectrality)**: if $\Phi$ is strongly connected
and cycle antibalanced, then $Q(\Phi)$ is cospectral with $L(D)$. -/
theorem areCospectral_signlessLaplacian_of_isCycleAntibalanced {V : Type*} [Fintype V]
    [DecidableEq V] {Φ : TGainDigraph V} (hsc : Φ.digraph.IsStronglyConnected)
    (hanti : IsCycleAntibalanced Φ) :
    AreCospectral (gainSignlessLaplacianMatrix Φ)
      (gainLaplacianMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)) := by
  rw [gainSignlessLaplacianMatrix_eq_gainLaplacianMatrix_neg]
  have hsc' : (-Φ).digraph.IsStronglyConnected := by rwa [neg_digraph]
  have hbal : IsCycleBalanced (-Φ) := (isCycleAntibalanced_iff_neg_isCycleBalanced Φ).mp hanti
  have hsw : IsSwitchingEquiv (-Φ) (TGainDigraph.trivial (-Φ).digraph (-Φ).loopless) :=
    ((isCycleBalanced_tfae_of_isStronglyConnected hsc').out 1 2).mp hbal
  obtain ⟨σ, hσ⟩ := hsw
  have htriv : TGainDigraph.trivial (-Φ).digraph (-Φ).loopless =
      TGainDigraph.trivial Φ.digraph Φ.loopless := by
    refine TGainDigraph.ext_on_adj rfl fun u v _ ↦ rfl
  rw [areCospectral_iff, ← htriv, hσ, charpoly_gainLaplacianMatrix_switch]

end BalanceCriteria

section Example54

/-- Underlying digraph of Example 5.4 (`ex:weak-zero`, Figure 3 `fig:weak`): vertices `Fin 4`
(`v₁ = 0`, `v₂ = 1`, `v₃ = 2`, `v₄ = 3`) and arcs `0 → 1`, `1 → 0`, `2 → 3`, `3 → 2`, `2 → 0`. -/
def exWeakZeroDigraph : Digraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

theorem exWeakZeroDigraph_loopless : exWeakZeroDigraph.IsLoopless := by
  intro v hv
  fin_cases v <;> simp [exWeakZeroDigraph] at hv

/-- Gain assignment for Example 5.4 (`ex:weak-zero`): `-1` on arc `3 → 2`, `1` elsewhere. -/
noncomputable def exWeakZeroGain (i j : Fin 4) : Circle :=
  if i = 3 ∧ j = 2 then -1 else 1

/-- **Example 5.4 (`ex:weak-zero`)**: the 4-vertex $\mathbb{T}$-gain digraph of Figure 3, which
is weakly connected, not strongly connected, and not cycle balanced, yet has
$0 \in \mathrm{spec}(L)$. -/
noncomputable def exWeakZero : TGainDigraph (Fin 4) :=
  TGainDigraph.ofFun exWeakZeroDigraph exWeakZeroDigraph_loopless exWeakZeroGain

theorem exWeakZero_connected : exWeakZero.digraph.toSimpleGraphInclusive.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : exWeakZero.digraph.toSimpleGraphInclusive.Adj 0 1 :=
    ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  have h20 : exWeakZero.digraph.toSimpleGraphInclusive.Adj 2 0 :=
    ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  have h23 : exWeakZero.digraph.toSimpleGraphInclusive.Adj 2 3 :=
    ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hreach0 : ∀ w : Fin 4, exWeakZero.digraph.toSimpleGraphInclusive.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h20.symm.reachable
    · exact h20.symm.reachable.trans h23.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

theorem exWeakZero_not_isStronglyConnected : ¬ exWeakZero.digraph.IsStronglyConnected := by
  intro h
  have h02 : Relation.ReflTransGen exWeakZero.digraph.Adj 0 2 := h 0 2
  have hclosed : ∀ x : Fin 4, Relation.ReflTransGen exWeakZero.digraph.Adj 0 x →
      x = 0 ∨ x = 1 := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rw [exWeakZero, TGainDigraph.ofFun_digraph] at hstep
      rcases ih with rfl | rfl
      · rcases hstep with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inr rfl
        all_goals exact absurd h (by decide)
      · rcases hstep with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact Or.inl rfl
        all_goals exact absurd h (by decide)
  rcases hclosed 2 h02 with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

theorem exWeakZero_not_isCycleBalanced : ¬ IsCycleBalanced exWeakZero := by
  intro hbal
  have hC : exWeakZero.digraph.IsDirectedCycle ([2, 3] : List (Fin 4)) := by
    refine ⟨by simp, by decide, ?_, ?_⟩
    · simp [exWeakZero, exWeakZeroDigraph]
    · simp [exWeakZero, exWeakZeroDigraph]
  have hgain := hbal [2, 3] hC
  have h23 : exWeakZeroDigraph.Adj 2 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h32 : exWeakZeroDigraph.Adj 3 2 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hg23 : exWeakZero.gain 2 3 = 1 := by
    rw [exWeakZero, TGainDigraph.ofFun_gain_of_adj _ _ h23]
    simp [exWeakZeroGain]
  have hg32 : exWeakZero.gain 3 2 = -1 := by
    rw [exWeakZero, TGainDigraph.ofFun_gain_of_adj _ _ h32]
    simp [exWeakZeroGain]
  simp only [cycleGain_cons, List.cons_append, List.nil_append, listGain_cons_cons,
    listGain_singleton, mul_one, hg23, hg32, one_mul] at hgain
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hgain
  simp only [Circle.coe_neg, Circle.coe_one] at hcoe
  norm_num at hcoe

theorem exWeakZero_zero_mem_spectrum_laplacian :
    (0 : ℂ) ∈ spectrum ℂ (gainLaplacianMatrix exWeakZero) := by
  classical
  rw [← Matrix.spectrum_transpose, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  let y : Fin 4 → ℂ := fun k ↦ if k = 0 ∨ k = 1 then 1 else 0
  refine ⟨y, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [y] at h0
  · have hd0 : exWeakZero.digraph.outDegree 0 = 1 := by
      rw [Digraph.outDegree_eq_card_filter]
      have hs : (Finset.univ.filter fun w : Fin 4 ↦ exWeakZero.digraph.Adj 0 w) = {1} := by
        ext w
        fin_cases w <;> simp [exWeakZero, exWeakZeroDigraph]
      rw [hs, Finset.card_singleton]
    have hd1 : exWeakZero.digraph.outDegree 1 = 1 := by
      rw [Digraph.outDegree_eq_card_filter]
      have hs : (Finset.univ.filter fun w : Fin 4 ↦ exWeakZero.digraph.Adj 1 w) = {0} := by
        ext w
        fin_cases w <;> simp [exWeakZero, exWeakZeroDigraph]
      rw [hs, Finset.card_singleton]
    have h01 : exWeakZeroDigraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h10 : exWeakZeroDigraph.Adj 1 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hg01 : (exWeakZero.gain 0 1 : ℂ) = 1 := by
      rw [exWeakZero, TGainDigraph.ofFun_gain_of_adj _ _ h01]
      simp [exWeakZeroGain]
    have hg10 : (exWeakZero.gain 1 0 : ℂ) = 1 := by
      rw [exWeakZero, TGainDigraph.ofFun_gain_of_adj _ _ h10]
      simp [exWeakZeroGain]
    have hy0 : y 0 = 1 := by simp [y]
    have hy1 : y 1 = 1 := by simp [y]
    have hy2 : y 2 = 0 := by simp [y]
    have hy3 : y 3 = 0 := by simp [y]
    ext i
    rw [Matrix.mulVec, Pi.smul_apply, smul_eq_mul, zero_mul, dotProduct, Fin.sum_univ_four]
    change (gainLaplacianMatrix exWeakZero)ᵀ i 0 * y 0 +
      (gainLaplacianMatrix exWeakZero)ᵀ i 1 * y 1 +
      (gainLaplacianMatrix exWeakZero)ᵀ i 2 * y 2 +
      (gainLaplacianMatrix exWeakZero)ᵀ i 3 * y 3 = 0
    rw [hy0, hy1, hy2, hy3, mul_one, mul_one, mul_zero, mul_zero, add_zero, add_zero]
    simp only [Matrix.transpose_apply, gainLaplacianMatrix_apply]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [gainAdjMatrix_diag, gainAdjMatrix_apply_of_adj h10, hd0, hg10]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, zero_ne_one, ↓reduceIte]
      rw [gainAdjMatrix_apply_of_adj h01, gainAdjMatrix_diag, hd1, hg01]
      norm_num
    · have h02n : (0 : Fin 4) ≠ 2 := by decide
      have h12n : (1 : Fin 4) ≠ 2 := by decide
      have hn02 : ¬ exWeakZero.digraph.Adj 0 2 := by simp [exWeakZero, exWeakZeroDigraph]
      have hn12 : ¬ exWeakZero.digraph.Adj 1 2 := by simp [exWeakZero, exWeakZeroDigraph]
      simp only [Fin.reduceFinMk, Fin.isValue, h02n, h12n, ↓reduceIte]
      rw [gainAdjMatrix_apply_of_not_adj hn02, gainAdjMatrix_apply_of_not_adj hn12]
      norm_num
    · have h03n : (0 : Fin 4) ≠ 3 := by decide
      have h13n : (1 : Fin 4) ≠ 3 := by decide
      have hn03 : ¬ exWeakZero.digraph.Adj 0 3 := by simp [exWeakZero, exWeakZeroDigraph]
      have hn13 : ¬ exWeakZero.digraph.Adj 1 3 := by simp [exWeakZero, exWeakZeroDigraph]
      simp only [Fin.reduceFinMk, Fin.isValue, h03n, h13n, ↓reduceIte]
      rw [gainAdjMatrix_apply_of_not_adj hn03, gainAdjMatrix_apply_of_not_adj hn13]
      norm_num

end Example54

section GersgorinLocalization

/-- **Theorem 5.6 (`thm:gersgorin`)**: every eigenvalue `z ∈ spectrum ℂ M` lies in at least one
row Geršgorin disc `{w | ‖w - M i i‖ ≤ ∑ j ≠ i, ‖M i j‖}`. -/
theorem gersgorin_circle {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℂ) {z : ℂ}
    (hz : z ∈ spectrum ℂ M) :
    ∃ i : V, ‖z - M i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := by
  have hmem := M.spectrum_subset_iUnion_gershgorinDisc hz
  rw [Set.mem_iUnion] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, by rwa [Matrix.mem_gershgorinDisc_iff, Matrix.offDiagRowSum_def] at hi⟩

private theorem sum_erase_norm_gainAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) (i : V) :
    ∑ j ∈ Finset.univ.erase i, ‖gainAdjMatrix Φ i j‖ = (Φ.digraph.outDegree i : ℝ) := by
  classical
  have hadd :=
    Finset.add_sum_erase Finset.univ (fun j ↦ ‖gainAdjMatrix Φ i j‖) (Finset.mem_univ i)
  rw [gainAdjMatrix_diag, norm_zero, zero_add] at hadd
  rw [hadd]
  have hterm : ∀ j : V, ‖gainAdjMatrix Φ i j‖ = if Φ.digraph.Adj i j then (1 : ℝ) else 0 := by
    intro j
    by_cases hadj : Φ.digraph.Adj i j
    · rw [gainAdjMatrix_apply_of_adj hadj, Circle.norm_coe,
        ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    · rw [gainAdjMatrix_apply_of_not_adj hadj, norm_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
  simp_rw [hterm]
  rw [Finset.sum_boole, Φ.digraph.outDegree_eq_card_filter i]

private theorem norm_sub_nat_le_self_re_nonneg {z : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hle : ‖z - (d : ℂ)‖ ≤ d) : 0 ≤ z.re := by
  have hsq : ‖z - (d : ℂ)‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg (z - (d : ℂ))]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero] at hsq
  have him : 0 ≤ z.im ^ 2 := sq_nonneg z.im
  by_cases hd0 : d = 0
  · subst hd0
    nlinarith [sq_nonneg z.re]
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    nlinarith [sq_nonneg z.re]

private theorem eq_zero_of_norm_sub_nat_le_self_of_re_eq_zero {z : ℂ} {d : ℝ}
    (hle : ‖z - (d : ℂ)‖ ≤ d) (hre : z.re = 0) : z = 0 := by
  have hsq : ‖z - (d : ℂ)‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg (z - (d : ℂ))]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, hre,
    zero_sub] at hsq
  have him : z.im = 0 := by nlinarith
  exact Complex.ext hre him

private theorem exists_norm_sub_outDegree_le_of_mem_spectrum_laplacian {V : Type*} [Fintype V]
    [DecidableEq V] (Φ : TGainDigraph V) {z : ℂ} (hz : z ∈ spectrum ℂ (gainLaplacianMatrix Φ)) :
    ∃ i : V, ‖z - (Φ.digraph.outDegree i : ℂ)‖ ≤ (Φ.digraph.outDegree i : ℝ) := by
  obtain ⟨i, hi⟩ := gersgorin_circle (gainLaplacianMatrix Φ) hz
  refine ⟨i, ?_⟩
  rw [gainLaplacianMatrix_diag] at hi
  have hrow : ∑ j ∈ Finset.univ.erase i, ‖gainLaplacianMatrix Φ i j‖ =
      ∑ j ∈ Finset.univ.erase i, ‖gainAdjMatrix Φ i j‖ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [gainLaplacianMatrix_apply_ne _ (Finset.mem_erase.mp hj).1.symm, norm_neg]
  rwa [hrow, sum_erase_norm_gainAdjMatrix] at hi

private theorem exists_norm_sub_outDegree_le_of_mem_spectrum_signlessLaplacian {V : Type*}
    [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) {z : ℂ}
    (hz : z ∈ spectrum ℂ (gainSignlessLaplacianMatrix Φ)) :
    ∃ i : V, ‖z - (Φ.digraph.outDegree i : ℂ)‖ ≤ (Φ.digraph.outDegree i : ℝ) := by
  obtain ⟨i, hi⟩ := gersgorin_circle (gainSignlessLaplacianMatrix Φ) hz
  refine ⟨i, ?_⟩
  rw [gainSignlessLaplacianMatrix_diag] at hi
  have hrow : ∑ j ∈ Finset.univ.erase i, ‖gainSignlessLaplacianMatrix Φ i j‖ =
      ∑ j ∈ Finset.univ.erase i, ‖gainAdjMatrix Φ i j‖ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [gainSignlessLaplacianMatrix_apply_ne _ (Finset.mem_erase.mp hj).1.symm]
  rwa [hrow, sum_erase_norm_gainAdjMatrix] at hi

/-- **Theorem 5.7 (`thm:LQ-rhp`, Laplacian)**: every eigenvalue of $L(\Phi)$ lies in the closed
right half-plane ($\mathrm{Re}(z) \ge 0$). -/
theorem eigenvalue_re_nonneg_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) {z : ℂ} (hz : z ∈ spectrum ℂ (gainLaplacianMatrix Φ)) :
    0 ≤ z.re := by
  obtain ⟨i, hi⟩ := exists_norm_sub_outDegree_le_of_mem_spectrum_laplacian Φ hz
  exact norm_sub_nat_le_self_re_nonneg (Nat.cast_nonneg _) hi

/-- **Theorem 5.7 (`thm:LQ-rhp`, signless Laplacian)**: every eigenvalue of $Q(\Phi)$ lies in the
closed right half-plane ($\mathrm{Re}(z) \ge 0$). -/
theorem eigenvalue_re_nonneg_signlessLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) {z : ℂ} (hz : z ∈ spectrum ℂ (gainSignlessLaplacianMatrix Φ)) :
    0 ≤ z.re := by
  obtain ⟨i, hi⟩ := exists_norm_sub_outDegree_le_of_mem_spectrum_signlessLaplacian Φ hz
  exact norm_sub_nat_le_self_re_nonneg (Nat.cast_nonneg _) hi

/-- **Imaginary-axis rigidity (Laplacian)**: the only possible eigenvalue of $L(\Phi)$ on the
imaginary axis is $0$. -/
theorem eq_zero_of_mem_spectrum_laplacian_of_re_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) {z : ℂ} (hz : z ∈ spectrum ℂ (gainLaplacianMatrix Φ))
    (hre : z.re = 0) : z = 0 := by
  obtain ⟨i, hi⟩ := exists_norm_sub_outDegree_le_of_mem_spectrum_laplacian Φ hz
  exact eq_zero_of_norm_sub_nat_le_self_of_re_eq_zero hi hre

/-- **Imaginary-axis rigidity (signless Laplacian)**: the only possible eigenvalue of $Q(\Phi)$ on
the imaginary axis is $0$. -/
theorem eq_zero_of_mem_spectrum_signlessLaplacian_of_re_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (Φ : TGainDigraph V) {z : ℂ}
    (hz : z ∈ spectrum ℂ (gainSignlessLaplacianMatrix Φ)) (hre : z.re = 0) : z = 0 := by
  obtain ⟨i, hi⟩ := exists_norm_sub_outDegree_le_of_mem_spectrum_signlessLaplacian Φ hz
  exact eq_zero_of_norm_sub_nat_le_self_of_re_eq_zero hi hre

/-- **Positive stability of $L(\Phi)$ (`main-5.tex:899-900`)**: when $D$ is strongly connected
and $\Phi$ is not cycle balanced, every eigenvalue of $L(\Phi)$ has strictly positive real
part. -/
theorem positive_stable_laplacian_of_not_isCycleBalanced {V : Type*} [Nonempty V] [Fintype V]
    [DecidableEq V] {Φ : TGainDigraph V} (hsc : Φ.digraph.IsStronglyConnected)
    (hnb : ¬ IsCycleBalanced Φ) {z : ℂ} (hz : z ∈ spectrum ℂ (gainLaplacianMatrix Φ)) :
    0 < z.re := by
  refine lt_of_le_of_ne (eigenvalue_re_nonneg_laplacian Φ hz) (fun hre ↦ ?_)
  have hz0 : z = 0 := eq_zero_of_mem_spectrum_laplacian_of_re_eq_zero Φ hz hre.symm
  subst hz0
  exact hnb (((gainLaplacian_balance_tfae hsc).out 4 1).mp hz)

/-- **Positive stability of $Q(\Phi)$ (`main-5.tex:899-900`)**: when $D$ is strongly connected
and $\Phi$ is not cycle antibalanced, every eigenvalue of $Q(\Phi)$ has strictly positive real
part. -/
theorem positive_stable_signlessLaplacian_of_not_isCycleAntibalanced {V : Type*} [Nonempty V]
    [Fintype V] [DecidableEq V] {Φ : TGainDigraph V} (hsc : Φ.digraph.IsStronglyConnected)
    (hna : ¬ IsCycleAntibalanced Φ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (gainSignlessLaplacianMatrix Φ)) :
    0 < z.re := by
  refine lt_of_le_of_ne (eigenvalue_re_nonneg_signlessLaplacian Φ hz) (fun hre ↦ ?_)
  have hz0 : z = 0 := eq_zero_of_mem_spectrum_signlessLaplacian_of_re_eq_zero Φ hz hre.symm
  subst hz0
  exact hna ((zero_mem_spectrum_signlessLaplacian_iff hsc).mp hz)

end GersgorinLocalization

end Papers.arxiv_2608_23655
