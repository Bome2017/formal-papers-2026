module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Harold Nieuwboer, Akshay
   Ramachandran, Michael Walter, "Robustness of Hidden-Variable Theories and Matrix Scaling",
   arXiv:2609.14519 (v1), https://arxiv.org/abs/2609.14519v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2609_14519.Defs
public import TauCeti.Combinatorics.Network.Hoffman
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-!
# Capped Schrödinger Theory: Feasibility, Convexity, and Tensor Identities

This module formalizes Section 2,
the tightness observation of Section 1.3, and
the first half of Section 4 (`\label{lem:C-rho-u feasible}`, Definition 4.1, symmetry,
indifference, and
`\label{lem:cst tensor identity}`) of Malavolta, Nieuwboer, Ramachandran, and Walter,
*Robustness of Hidden-Variable Theories and Matrix Scaling* (`arXiv:2609.14519v1`).

## Main declarations

- `Papers.arxiv_2609_14519.nonempty_cappedTransportPolytope_iff`
- `Papers.arxiv_2609_14519.nonempty_cstPolytope`,
  `Papers.arxiv_2609_14519.exists_unitary_empty_scaled_cstPolytope`
- `Papers.arxiv_2609_14519.half_l1Norm_sq_le_relEntropy`,
  `Papers.arxiv_2609_14519.relEntropy_strongConvexOn`
- `Papers.arxiv_2609_14519.absMat`, `Papers.arxiv_2609_14519.shannonEntropy`,
  `Papers.arxiv_2609_14519.isCompact_cstPolytope`,
  `Papers.arxiv_2609_14519.convex_cstPolytope`,
  `Papers.arxiv_2609_14519.relEntropy_absMat_sub_relEntropy_capacityMatrix`,
  `Papers.arxiv_2609_14519.strictConvexOn_relEntropy_absMat`
- `Papers.arxiv_2609_14519.cappedSchrodingerJoint`,
  `Papers.arxiv_2609_14519.cappedSchrodingerTrans`,
  `Papers.arxiv_2609_14519.cappedSchrodingerTheory`,
  `Papers.arxiv_2609_14519.cappedSchrodingerTheory_jointDist`
- `Papers.arxiv_2609_14519.isSymmetric_cappedSchrodingerTheory`,
  `Papers.arxiv_2609_14519.isIndifferent_cappedSchrodingerTheory`
- `Papers.arxiv_2609_14519.supportProj`,
  `Papers.arxiv_2609_14519.cappedSchrodingerJoint_kron_left`,
  `Papers.arxiv_2609_14519.cappedSchrodingerJoint_kron_right`,
  `Papers.arxiv_2609_14519.cappedSchrodingerTheory_kron_left`,
  `Papers.arxiv_2609_14519.cappedSchrodingerTheory_kron_right`,
  `Papers.arxiv_2609_14519.cappedSchrodingerTheory_distributional_comm_kronProd`,
  `Papers.arxiv_2609_14519.isDistributionalProductCommutative_cappedSchrodingerTheory`

## Source correspondence

- `draft.tex` (`arXiv:2609.14519v1`):
  - `\label{thm:max-flow min-cut}`: `nonempty_cappedTransportPolytope_iff`
  - `\label{eq:strong convex}`: `half_l1Norm_sq_le_relEntropy`, `relEntropy_strongConvexOn`
  - `\label{lem:C-rho-u feasible}`, `\label{subsec:intro capped schrodinger robust}`:
    `nonempty_cstPolytope`, `exists_unitary_empty_scaled_cstPolytope`
  - `\label{sec:capped}`, `\label{eq:KL absU to KL C}`:
    `cappedSchrodingerJoint`, `cappedSchrodingerTrans`, `cappedSchrodingerTheory`,
    `cappedSchrodingerTheory_jointDist`, `relEntropy_absMat_sub_relEntropy_capacityMatrix`,
    `isSymmetric_cappedSchrodingerTheory`, `isIndifferent_cappedSchrodingerTheory`
  - `\label{lem:cst tensor identity}`: `cappedSchrodingerJoint_kron_left`,
    `cappedSchrodingerJoint_kron_right`, `cappedSchrodingerTheory_kron_left`,
    `cappedSchrodingerTheory_kron_right`, `cappedSchrodingerTheory_distributional_comm_kronProd`,
    `isDistributionalProductCommutative_cappedSchrodingerTheory`

## Formalization Notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2609_14519
open Finset Matrix
open scoped BigOperators Kronecker ComplexOrder
/-! ### Max-flow min-cut characterization of capped transportation polytopes -/
section MaxFlowMinCut
private abbrev bipHom (N : ℕ) : (Fin N ⊕ Fin N) → (Fin N ⊕ Fin N) → Type
  | .inl _, .inr _ => Unit | _, _ => Empty
@[instance_reducible]
private def instFintypeBipHom (N : ℕ) : (x y : Fin N ⊕ Fin N) → Fintype (bipHom N x y)
  | .inl _, .inr _ => inferInstanceAs (Fintype Unit)
  | .inl _, .inl _ | .inr _, .inl _ | .inr _, .inr _ => inferInstanceAs (Fintype Empty)
attribute [local instance] instFintypeBipHom
private def bipCap {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) : TauCeti.Assignment (bipHom N) ℝ
  | .inl i, .inr j, () => C j i
  | .inl _, .inl _, e | .inr _, .inl _, e | .inr _, .inr _, e => e.elim
private def bipExcess {N : ℕ} (r s : Fin N → ℝ) : (Fin N ⊕ Fin N) → ℝ
  | .inl i => -r i | .inr j => s j
private lemma nonempty_bipExcessFlow_iff {N : ℕ} {r s : Fin N → ℝ} {C : Matrix (Fin N) (Fin N) ℝ} :
    Nonempty (TauCeti.ExcessFlow (0 : TauCeti.Assignment (bipHom N) ℝ) (bipCap C) (bipExcess r s)) ↔
      (cappedTransportPolytope r s C).Nonempty := by
  have hexc (f : TauCeti.Assignment (bipHom N) ℝ) :
      (∀ i, TauCeti.excessAt f (.inl i) = -r i) ∧ (∀ j, TauCeti.excessAt f (.inr j) = s j) ↔
        (∀ j, ∑ i, f (x := .inl i) (y := .inr j) () = s j) ∧
          (∀ i, ∑ j, f (x := .inl i) (y := .inr j) () = r i) := by
    simp [TauCeti.excessAt_def, Fintype.sum_sum_type, and_comm]
  constructor
  · rintro ⟨f⟩; refine ⟨Matrix.of fun j i ↦ f.val (x := .inl i) (y := .inr j) (), ?_⟩
    rw [mem_cappedTransportPolytope, Matrix.hasMarginals_def]
    exact ⟨fun j i ↦ f.mem_Icc.1 (.inl i) (.inr j) (),
      (hexc f.val).mp ⟨fun i ↦ f.excessAt_eq (.inl i), fun j ↦ f.excessAt_eq (.inr j)⟩,
      fun j i ↦ f.mem_Icc.2 (.inl i) (.inr j) ()⟩
  · rintro ⟨P, hP⟩; rw [mem_cappedTransportPolytope, Matrix.hasMarginals_def] at hP
    refine ⟨⟨bipCap P, ⟨fun x y e ↦ by cases x <;> cases y <;> cases e; exact hP.1 _ _,
      fun x y e ↦ by cases x <;> cases y <;> cases e; exact hP.2.2 _ _⟩, funext fun v ↦ ?_⟩⟩
    have hb := (hexc (bipCap P)).mpr hP.2.1
    cases v <;> simp [bipExcess, hb.1, hb.2]
private lemma arrowSum_bipCap_eq {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N ⊕ Fin N)) :
    TauCeti.arrowSum (bipCap C) Sᶜ S = ∑ j ∈ S.toRight, ∑ i ∈ S.toLeftᶜ, C j i := by
  classical
  rw [TauCeti.arrowSum_def, ← Finset.univ_inter Sᶜ, ← Finset.sum_ite_mem,
    Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter,
    show Finset.univ.filter (fun a : Fin N ↦ Sum.inl a ∈ Sᶜ) = S.toLeftᶜ by ext i; simp]
  have hinner (i : Fin N) : ∑ w ∈ S, ∑ e : bipHom N (.inl i) w, bipCap C e =
      ∑ j ∈ S.toRight, C j i := by
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, Fintype.sum_sum_type, ← Finset.sum_filter,
      ← Finset.sum_filter, Finset.sum_eq_zero fun _ _ ↦ Fintype.sum_empty _, zero_add,
      Finset.univ_inter]
    exact Finset.sum_congr (by ext j; simp) fun j _ ↦ by simp [bipCap]
  simp_rw [hinner]; rw [Finset.sum_comm, Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun w _ ↦ by cases w <;> exact Fintype.sum_empty _, add_zero]
/-- Max-flow min-cut criterion for nonemptiness of the capacity-constrained transportation polytope
$\mathcal{T}(r, s \mid C)$ when $\sum_i r_i = \sum_j s_j = V$ and $C \ge 0$. -/
theorem nonempty_cappedTransportPolytope_iff {N : ℕ} {r s : Fin N → ℝ}
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : ∀ j i : Fin N, 0 ≤ C j i) {V : ℝ}
    (hrV : ∑ i : Fin N, r i = V) (hsV : ∑ j : Fin N, s j = V) :
    (cappedTransportPolytope r s C).Nonempty ↔ ∀ I J : Finset (Fin N),
      (∑ i ∈ I, r i) + (∑ j ∈ J, s j) ≤ V + ∑ j ∈ J, ∑ i ∈ I, C j i := by
  classical
  have hlo : (0 : TauCeti.Assignment (bipHom N) ℝ) ≤ bipCap C := fun x y e ↦ by
    cases x <;> cases y <;> cases e; exact hC _ _
  rw [← nonempty_bipExcessFlow_iff, TauCeti.ExcessFlow.nonempty_iff hlo]
  simp only [show ∑ v : Fin N ⊕ Fin N, bipExcess r s v = 0 by
    simp [Fintype.sum_sum_type, bipExcess, hrV, hsV], true_and, TauCeti.arrowSum_zero, add_zero,
    arrowSum_bipCap_eq]
  have hsumS (S : Finset (Fin N ⊕ Fin N)) :
      ∑ v ∈ S, bipExcess r s v = (∑ i ∈ S.toLeftᶜ, r i) + (∑ j ∈ S.toRight, s j) - V := by
    conv_lhs => rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, Fintype.sum_sum_type]
    simp only [← Finset.sum_filter, bipExcess, Finset.sum_neg_distrib,
      show Finset.univ.filter (fun i : Fin N ↦ Sum.inl i ∈ S) = S.toLeft by ext i; simp,
      show Finset.univ.filter (fun j : Fin N ↦ Sum.inr j ∈ S) = S.toRight by ext j; simp]
    linarith [Finset.sum_add_sum_compl (s := S.toLeft) r]
  refine ⟨fun hcut I J ↦ ?_, fun hIJ S ↦ by rw [hsumS]; linarith [hIJ S.toLeftᶜ S.toRight]⟩
  let S : Finset (Fin N ⊕ Fin N) := Iᶜ.map Function.Embedding.inl ∪ J.map Function.Embedding.inr
  have hS := hcut S; rw [hsumS, show S.toLeftᶜ = I by ext i; simp [S],
    show S.toRight = J by ext j; simp [S]] at hS; linarith
end MaxFlowMinCut
/-! ### Feasibility of the quantum capacity polytope -/
section CstFeasibility
private lemma posSemidef_exists_factor' {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.PosSemidef) :
    ∃ R : Matrix (Fin N) (Fin N) ℂ, ρ = R * Rᴴ := by
  let U : Matrix (Fin N) (Fin N) ℂ := hρ.1.eigenvectorUnitary
  refine ⟨U * Matrix.diagonal fun i ↦ (Real.sqrt (hρ.1.eigenvalues i) : ℂ), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  have hspec : ρ = U * Matrix.diagonal (Complex.ofReal ∘ hρ.1.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.1.spectral_theorem
  refine hspec.trans ?_; congr 2; ext i j
  simp [Matrix.diagonal_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]
private lemma re_mul_star_eq_norm_sq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  simpa [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using
    congrArg Complex.re (Complex.mul_conj z)
private lemma re_trace_mul_nonneg_of_posSemidef {N : ℕ} {ρ A : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (ρ * A).trace.re := by
  obtain ⟨R, rfl⟩ := posSemidef_exists_factor' hρ; obtain ⟨S, rfl⟩ := posSemidef_exists_factor' hA
  rw [show (R * Rᴴ * (S * Sᴴ)).trace = ((Rᴴ * S) * (Rᴴ * S)ᴴ).trace by
      rw [Matrix.mul_assoc R, Matrix.trace_mul_comm R, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc],
    Matrix.trace, Complex.re_sum]; exact Finset.sum_nonneg fun i _ ↦
    (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose (Rᴴ * S)).diag_nonneg).1
private lemma norm_entry_mul_le_sqrt_bornMarginal {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.PosSemidef) (j i : Fin N) :
    ‖(U * ρ) j i‖ ≤ Real.sqrt (bornMarginal (U * ρ * Uᴴ) j * bornMarginal ρ i) := by
  obtain ⟨R, rfl⟩ := posSemidef_exists_factor' hρ
  let x : Fin N → ℂ := fun k ↦ (U * R) j k; let y : Fin N → ℂ := fun k ↦ star (R i k)
  have hcs : ‖(U * (R * Rᴴ)) j i‖ ^ 2 ≤
      bornMarginal (U * (R * Rᴴ) * Uᴴ) j * bornMarginal (R * Rᴴ) i := by
    rw [show (U * (R * Rᴴ)) j i = ∑ k : Fin N, x k * y k by
        rw [← Matrix.mul_assoc, Matrix.mul_apply]; rfl,
      show bornMarginal (U * (R * Rᴴ) * Uᴴ) j = ∑ k : Fin N, ‖x k‖ ^ 2 by
        rw [show U * (R * Rᴴ) * Uᴴ = (U * R) * (U * R)ᴴ by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
          bornMarginal_apply, Matrix.mul_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simpa [x, Matrix.conjTranspose_apply] using re_mul_star_eq_norm_sq ((U * R) j k),
      show bornMarginal (R * Rᴴ) i = ∑ k : Fin N, ‖y k‖ ^ 2 by
        rw [bornMarginal_apply, Matrix.mul_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simpa [y, Matrix.conjTranspose_apply] using re_mul_star_eq_norm_sq (R i k)]
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).2
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _))).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖x k‖) (fun k ↦ ‖y k‖))
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hcs)
private def diagInd {N : ℕ} (I : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ if i ∈ I then 1 else 0
private lemma diagInd_conjTranspose {N : ℕ} (I : Finset (Fin N)) :
    (diagInd I)ᴴ = diagInd I := by
  ext a b; simp only [diagInd, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all
private lemma diagInd_mul_self {N : ℕ} (I : Finset (Fin N)) :
    diagInd I * diagInd I = diagInd I := by
  rw [diagInd, Matrix.diagonal_mul_diagonal]; ext a b; simp [Matrix.diagonal_apply]
  split_ifs <;> simp
/-- For every density matrix $\rho$ and unitary matrix $U$, the capacity-constrained polytope
$\mathcal{C}(\rho, U)$ is nonempty. -/
theorem nonempty_cstPolytope {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (cstPolytope ρ U).Nonempty := by
  classical
  have hUρ := isDensityMatrix_conj_unitary hρ hU
  refine (nonempty_cappedTransportPolytope_iff (capacityMatrix_nonneg ρ U) (sum_bornMarginal hρ)
    (sum_bornMarginal hUρ)).mpr fun I J ↦ ?_
  let P := diagInd I; let Q := Uᴴ * diagInd J * U
  have hPh : Pᴴ = P := diagInd_conjTranspose I; have hPP : P * P = P := diagInd_mul_self I
  have hQh : Qᴴ = Q := by simp [Q, diagInd_conjTranspose, Matrix.mul_assoc]
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hQQ : Q * Q = Q := by
    rw [show Q * Q = Uᴴ * (diagInd J * ((U * Uᴴ) * diagInd J)) * U by simp [Q, Matrix.mul_assoc],
      hUU, Matrix.one_mul, diagInd_mul_self]
  let A : Matrix (Fin N) (Fin N) ℂ := 1 - P - Q + P * Q + Q * P
  have hA_eq : (P + Q - 1)ᴴ * (P + Q - 1) = A := by
    simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hPh, hQh, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hPP, hQQ]; abel
  have htr_nonneg : 0 ≤ (ρ * A).trace.re := re_trace_mul_nonneg_of_posSemidef hρ.posSemidef
    (hA_eq ▸ Matrix.posSemidef_conjTranspose_mul_self (P + Q - 1))
  have hcyc (M : Matrix (Fin N) (Fin N) ℂ) :
      (ρ * (M * (Uᴴ * diagInd J * U))).trace = ((U * ρ * M * Uᴴ) * diagInd J).trace := by
    rw [show ρ * (M * (Uᴴ * diagInd J * U)) = (ρ * M * Uᴴ * diagInd J) * U by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have htr_diag (M : Matrix (Fin N) (Fin N) ℂ) (K : Finset (Fin N)) :
      (M * diagInd K).trace.re = ∑ k ∈ K, bornMarginal M k := by
    simp [diagInd, Matrix.mul_diagonal, Matrix.trace, Complex.re_sum]
  have htrQ : (ρ * Q).trace.re = ∑ j ∈ J, bornMarginal (U * ρ * Uᴴ) j := by
    rw [show ρ * Q = ρ * (1 * (Uᴴ * diagInd J * U)) by simp [Q], hcyc 1, Matrix.mul_one, htr_diag]
  have htrPQ : (ρ * (P * Q)).trace = ∑ j ∈ J, ∑ i ∈ I, (U * ρ) j i * star (U j i) := by
    rw [show ρ * (P * Q) = ρ * (P * (Uᴴ * diagInd J * U)) by rfl, hcyc P, Matrix.trace]
    simp only [P, diagInd, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
  have htrQP : (ρ * (Q * P)).trace.re = (ρ * (P * Q)).trace.re := by
    have htr_conj := Matrix.trace_conjTranspose (ρ * (Q * P))
    rw [show (ρ * (Q * P))ᴴ = P * Q * ρ by
      simp only [Matrix.conjTranspose_mul, hρ.posSemidef.1.eq, hPh, hQh, Matrix.mul_assoc],
      Matrix.trace_mul_comm (P * Q), ← Matrix.mul_assoc] at htr_conj
    simpa [Complex.star_def, Matrix.mul_assoc] using (congrArg Complex.re htr_conj).symm
  have htrA : (ρ * A).trace.re = 1 - (∑ i ∈ I, bornMarginal ρ i) -
      (∑ j ∈ J, bornMarginal (U * ρ * Uᴴ) j) +
      2 * ∑ j ∈ J, ∑ i ∈ I, ((U * ρ) j i * star (U j i)).re := by
    simp only [A, P, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.add_re, Matrix.mul_one, hρ.trace, Complex.one_re,
      htr_diag ρ I, htrQ, htrQP, htrPQ, Complex.re_sum]; ring
  have hbound : ∑ j ∈ J, ∑ i ∈ I, ((U * ρ) j i * star (U j i)).re ≤ ∑ j ∈ J, ∑ i ∈ I,
      ‖U j i‖ * Real.sqrt (bornMarginal (U * ρ * Uᴴ) j * bornMarginal ρ i) :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ (Complex.re_le_norm _).trans
      ((by rw [norm_mul, norm_star, mul_comm] : ‖(U * ρ) j i * star (U j i)‖ = ‖U j i‖ *
        ‖(U * ρ) j i‖).trans_le (mul_le_mul_of_nonneg_left
          (norm_entry_mul_le_sqrt_bornMarginal hρ.posSemidef j i) (norm_nonneg _)))
  have hcap_sum : ∑ j ∈ J, ∑ i ∈ I, capacityMatrix ρ U j i = 2 * ∑ j ∈ J, ∑ i ∈ I,
      ‖U j i‖ * Real.sqrt (bornMarginal (U * ρ * Uᴴ) j * bornMarginal ρ i) := by
    simp only [capacityMatrix_apply, mul_assoc, Finset.mul_sum]
  linarith

/-- Sharpness of the constant $2$ in the capacity definition: for every $c < 2$, there exist a
two-dimensional density matrix $\rho = |+\rangle\langle+|$ and a $2 \times 2$ unitary matrix $U$
for which the rescaled capacity polytope with capacities $c |U_{ji}| \sqrt{q_j p_i}$ is empty. -/
theorem exists_unitary_empty_scaled_cstPolytope {c : ℝ} (hc : c < 2) :
    ∃ ρ U : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      cappedTransportPolytope (bornMarginal ρ) (bornMarginal (U * ρ * Uᴴ))
        ((c / 2) • capacityMatrix ρ U) = ∅ := by
  let c' : ℝ := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc'2 : c' < 2 := max_lt hc (by norm_num)
  let δ : ℝ := 4 - c' ^ 2
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  let t : ℝ := min (1 / 2) (δ / 16)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_δ : t ≤ δ / 16 := min_le_right _ _
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hts_sq : t ^ 2 + s ^ 2 = 1 := by dsimp [s]; rw [Real.sq_sqrt (by nlinarith)]; ring
  let ψ : Fin 2 → ℂ := fun _ ↦ ((Real.sqrt 2)⁻¹ : ℝ)
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := pureState ψ
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_pureState (by simp [ψ, Complex.normSq_ofReal])
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun j i ↦ match j, i with
    | 0, 0 => (t : ℂ) | 0, 1 => (s : ℂ) | 1, 0 => (s : ℂ) | 1, 1 => -(t : ℂ)
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j i
    have hs2 : (s : ℂ) * (s : ℂ) = 1 - (t : ℂ) * (t : ℂ) := by
      exact_mod_cast (show s * s = 1 - t * t by nlinarith [hts_sq])
    fin_cases j <;> fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, U, hs2] <;> ring
  refine ⟨ρ, U, hρ, hU, Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦ ?_⟩
  obtain ⟨hP0, hPm, hPc⟩ := mem_cappedTransportPolytope.mp hP
  obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def _ _ _).mp hPm
  have hp0 : bornMarginal ρ 0 = 1 / 2 := by
    simp only [ρ, bornMarginal_apply, pureState_apply, ψ, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hp1 : bornMarginal ρ 1 = 1 / 2 := by
    simp only [ρ, bornMarginal_apply, pureState_apply, ψ, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hq0 : bornMarginal (U * ρ * Uᴴ) 0 = 1 / 2 + t * s := by
    have hinv_sq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [bornMarginal_apply, Matrix.mul_apply, Fin.sum_univ_two, U, ρ, pureState_apply,
      ψ, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, ← Complex.ofReal_neg,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    rw [hinv_sq]; linear_combination (1 / 2) * hts_sq
  have hr0 := hrow 0; have hc0 := hcol 0; have hc1 := hcol 1
  simp only [Fin.sum_univ_two] at hr0 hc0 hc1
  have hP00_ge : t * s ≤ P 0 0 := by linarith [hP0 1 1]
  have hU00 : ‖U 0 0‖ = t := by simp [U, Complex.norm_real, abs_of_pos ht_pos]
  have hcap00 : ((c / 2) • capacityMatrix ρ U) 0 0 =
      c * t * Real.sqrt ((1 / 2 + t * s) * (1 / 2)) := by
    simp only [Matrix.smul_apply, smul_eq_mul, capacityMatrix_apply, hU00, hq0, hp0]; ring
  have hle_cap : t * s ≤ c * t * Real.sqrt ((1 / 2 + t * s) * (1 / 2)) :=
    hP00_ge.trans ((hPc 0 0).trans_eq hcap00)
  have hle_c' : t * s ≤ c' * t * Real.sqrt ((1 / 2 + t * s) * (1 / 2)) :=
    hle_cap.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left c 0) ht_pos.le) (Real.sqrt_nonneg _))
  have hs_le_one : s ≤ 1 := by nlinarith [hts_sq, hs_pos]
  have hsq_lhs : t ^ 2 * (1 - t) ≤ (t * s) ^ 2 := by
    have : 1 - t ≤ s ^ 2 := by nlinarith [hts_sq, ht_pos, ht_half]
    nlinarith
  have hfactor_lt : c' ^ 2 * ((1 / 2 + t * s) * (1 / 2)) < 1 - t := by
    have hc'sq : c' ^ 2 = 4 - δ := by dsimp [δ]; ring
    have hts_le : t * s ≤ t := mul_le_of_le_one_right ht_pos.le hs_le_one
    rw [hc'sq]
    nlinarith [ht_pos, ht_δ, hδ]
  have hsq_rhs : (c' * t * Real.sqrt ((1 / 2 + t * s) * (1 / 2))) ^ 2 < t ^ 2 * (1 - t) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      show c' ^ 2 * t ^ 2 * ((1 / 2 + t * s) * (1 / 2)) =
        t ^ 2 * (c' ^ 2 * ((1 / 2 + t * s) * (1 / 2))) by ring]
    exact mul_lt_mul_of_pos_left hfactor_lt (pow_pos ht_pos 2)
  have hsq_le : (t * s) ^ 2 ≤ (c' * t * Real.sqrt ((1 / 2 + t * s) * (1 / 2))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle_c' 2
  linarith
end CstFeasibility
/-! ### Strong convexity of KL divergence -/
section StrongConvexityKL
private lemma three_mul_sq_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    3 * (u - 1) ^ 2 ≤ (2 * u + 4) * (u * Real.log u - u + 1) := by
  rcases hu.eq_or_lt with rfl | hu_pos; · norm_num
  let g : ℝ → ℝ := fun x ↦ (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  let g' : ℝ → ℝ := fun x ↦ (4 * x + 4) * Real.log x - 8 * (x - 1)
  have hd1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt g (g' x) x :=
    ((((((hasDerivAt_id' x).const_mul 2).add_const 4).mul
      (((Real.hasDerivAt_mul_log hx).sub (hasDerivAt_id' x)).add_const 1)).sub
      ((((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 3))).congr_deriv (by dsimp [g']; ring)
  have hd2 {x : ℝ} (hx : x ≠ 0) : HasDerivAt g' (4 * (Real.log x + x⁻¹ - 1)) x :=
    ((((((hasDerivAt_id' x).const_mul 4).add_const 4).mul (Real.hasDerivAt_log hx)).sub
      (((hasDerivAt_id' x).sub_const 1).const_mul 8))).congr_deriv
      (by linear_combination 4 * (mul_inv_cancel₀ hx))
  have hg'_mono : MonotoneOn g' (Set.Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    ((ContinuousOn.mul (by fun_prop) (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)).sub
      (by fun_prop))
    (fun x hx ↦ (hd2 (interior_subset hx : 0 < x).ne').differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx0 : 0 < x := interior_subset hx; rw [(hd2 hx0.ne').deriv]
      linarith [Real.one_sub_inv_le_log_of_pos hx0])
  have hg_cont : ContinuousOn g (Set.Ioi 0) := Continuous.continuousOn (by dsimp [g]; fun_prop)
  have hg1 : g 1 = 0 := by simp [g]
  have hg'1 : g' 1 = 0 := by simp [g']
  have hg_nonneg : 0 ≤ g u := by
    rcases le_total 1 u with hu1 | hu1
    · rw [← hg1]; exact (monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hg_cont.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx)
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          exact (hd1 (zero_lt_one.trans hx).ne').differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ici] at hx; rw [(hd1 (zero_lt_one.trans hx).ne').deriv, ← hg'1]
          exact hg'_mono zero_lt_one (zero_lt_one.trans hx) hx.le)) Set.self_mem_Ici hu1 hu1
    · rw [← hg1]; exact (antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (hg_cont.mono fun _ hx ↦ hx.1)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx
          exact (hd1 hx.1.ne').differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx; rw [(hd1 hx.1.ne').deriv, ← hg'1]
          exact hg'_mono hx.1 zero_lt_one hx.2.le))
        ⟨hu_pos, hu1⟩ (Set.right_mem_Ioc.mpr one_pos) hu1
  dsimp [g] at hg_nonneg; linarith
private lemma scalar_pinsker_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    3 * (p - q) ^ 2 ≤ (2 * p + 4 * q) * (p * Real.log p - p * Real.log q - p + q) := by
  have h := three_mul_sq_sub_one_le (div_nonneg hp hq.le)
  rw [show (p / q - 1) ^ 2 = (p - q) ^ 2 / q ^ 2 by field_simp,
    show p / q * Real.log (p / q) - p / q + 1 = (p * Real.log p - p * Real.log q - p + q) / q by
      rcases hp.eq_or_lt with rfl | hp_pos; · simp [div_self hq.ne']
      · rw [Real.log_div hp_pos.ne' hq.ne']; field_simp] at h
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg q); field_simp at hmul; linarith
/-- Finite Pinsker's inequality: $\frac{1}{2} \|P - Q\|_1^2 \le \mathrm{KL}(P \Vert Q)$. -/
theorem half_l1Norm_sq_le_relEntropy {N : ℕ} {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hP : ∀ j i : Fin N, 0 ≤ P j i) (hQ : ∀ j i : Fin N, 0 ≤ Q j i)
    (hP_sum : ∑ j : Fin N, ∑ i : Fin N, P j i = 1) (hQ_sum : ∑ j : Fin N, ∑ i : Fin N, Q j i = 1)
    (hPQ : ∀ j i : Fin N, Q j i = 0 → P j i = 0) :
    (1 / 2 : ℝ) * l1Norm (P - Q) ^ 2 ≤ Matrix.relEntropy P Q := by
  classical
  let s := Finset.univ.filter fun p : Fin N × Fin N ↦ 0 < Q p.1 p.2
  have hzero_off (p : Fin N × Fin N) (hps : p ∉ s) : Q p.1 p.2 = 0 ∧ P p.1 p.2 = 0 := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hps
    have hq0 := le_antisymm hps (hQ p.1 p.2); exact ⟨hq0, hPQ p.1 p.2 hq0⟩
  let a : Fin N × Fin N → ℝ := fun p ↦ Real.sqrt (2 * P p.1 p.2 + 4 * Q p.1 p.2)
  let b : Fin N × Fin N → ℝ := fun p ↦ |P p.1 p.2 - Q p.1 p.2| / a p
  have hsum_a : ∑ p ∈ s, a p ^ 2 ≤ 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
      |>.trans_eq (by
        rw [Fintype.sum_prod_type]
        simp_rw [show ∀ p : Fin N × Fin N, a p ^ 2 = 2 * P p.1 p.2 + 4 * Q p.1 p.2 from
          fun p ↦ Real.sq_sqrt (by linarith [hP p.1 p.2, hQ p.1 p.2])]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hP_sum, hQ_sum]; ring)
  have hsum_b : ∑ p ∈ s, b p ^ 2 ≤ (1 / 3 : ℝ) * Matrix.relEntropy P Q := by
    have hle : ∑ p ∈ s, b p ^ 2 ≤ ∑ p ∈ s, (1 / 3 : ℝ) * (P p.1 p.2 * Real.log (P p.1 p.2) -
        P p.1 p.2 * Real.log (Q p.1 p.2) - P p.1 p.2 + Q p.1 p.2) :=
      Finset.sum_le_sum fun p hp ↦ by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hpos : 0 < 2 * P p.1 p.2 + 4 * Q p.1 p.2 := by linarith [hP p.1 p.2]
        dsimp [b, a]; rw [div_pow, sq_abs, Real.sq_sqrt hpos.le, div_le_iff₀ hpos]
        linarith [scalar_pinsker_bound (hP p.1 p.2) hp]
    refine hle.trans_eq ?_; rw [← Finset.mul_sum, Finset.sum_subset (Finset.filter_subset _ _)
      fun p _ hps ↦ by obtain ⟨hq0, hp0⟩ := hzero_off p hps; simp [hq0, hp0]]
    congr 1; rw [Fintype.sum_prod_type]
    have hsub : ∑ j : Fin N, ∑ i : Fin N, (P j i - Q j i) = 0 := by
      simp [Finset.sum_sub_distrib, hP_sum, hQ_sum]
    rw [Matrix.relEntropy_def, ← sub_zero (∑ j : Fin N, ∑ i : Fin N,
        (P j i * Real.log (P j i) - P j i * Real.log (Q j i))), ← hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b; rw [show l1Norm (P - Q) = ∑ p ∈ s, a p * b p by
    simp only [l1Norm_def, Matrix.sub_apply]; rw [← Fintype.sum_prod_type', ← Finset.sum_subset
      (Finset.filter_subset _ _)
      fun p _ hps ↦ by obtain ⟨hq0, hp0⟩ := hzero_off p hps; simp [hq0, hp0]]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp [b, a]; rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by linarith [hP p.1 p.2]))]]
  have hprod : (∑ p ∈ s, a p ^ 2) * (∑ p ∈ s, b p ^ 2) ≤
      6 * ((1 / 3 : ℝ) * Matrix.relEntropy P Q) :=
    mul_le_mul hsum_a hsum_b (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num); linarith
private lemma nonneg_comb_eq_zero {t a b : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1 - t) * a + t * b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : (1 - t) * a = 0 := le_antisymm (by nlinarith) (mul_nonneg (by linarith) ha)
  have hb0 : t * b = 0 := le_antisymm (by linarith) (mul_nonneg ht0.le hb)
  exact ⟨(mul_eq_zero.mp ha0).resolve_left (by linarith), (mul_eq_zero.mp hb0).resolve_left ht0.ne'⟩
private lemma relEntropy_convex_comb_identity {N : ℕ} {C P P' : Matrix (Fin N) (Fin N) ℝ}
    (hP : ∀ j i : Fin N, 0 ≤ P j i) (hP' : ∀ j i : Fin N, 0 ≤ P' j i)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) * Matrix.relEntropy P C + t * Matrix.relEntropy P' C -
      Matrix.relEntropy ((1 - t) • P + t • P') C =
    (1 - t) * Matrix.relEntropy P ((1 - t) • P + t • P') +
      t * Matrix.relEntropy P' ((1 - t) • P + t • P') := by
  simp only [Matrix.relEntropy_def, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) (hP j i))
    (mul_nonneg ht0.le (hP' j i))).eq_or_lt with hm0 | _
  · obtain ⟨ha0, hb0⟩ := nonneg_comb_eq_zero ht0 ht1 (hP j i) (hP' j i) hm0.symm
    rw [← hm0, ha0, hb0]; simp
  · ring
private lemma l1Norm_eq_mul_of_entry {N : ℕ} (M D : Matrix (Fin N) (Fin N) ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j i : Fin N, M j i = c * D j i) : l1Norm M = c * l1Norm D := by
  simp only [l1Norm_def, h, abs_mul, abs_of_nonneg hc, Finset.mul_sum]
/-- Strong convexity of relative entropy $\mathrm{KL}(\cdot \Vert C)$ with respect to the
entrywise $\ell^1$-norm on normalized nonnegative matrices. -/
theorem relEntropy_strongConvexOn {N : ℕ} {P P' : Matrix (Fin N) (Fin N) ℝ}
    (C : Matrix (Fin N) (Fin N) ℝ) (hP : ∀ j i : Fin N, 0 ≤ P j i)
    (hP' : ∀ j i : Fin N, 0 ≤ P' j i) (hP_sum : ∑ j : Fin N, ∑ i : Fin N, P j i = 1)
    (hP'_sum : ∑ j : Fin N, ∑ i : Fin N, P' j i = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * t / 2) * l1Norm (P - P') ^ 2 ≤
      (1 - t) * Matrix.relEntropy P C + t * Matrix.relEntropy P' C -
        Matrix.relEntropy ((1 - t) • P + t • P') C := by
  let Pt := (1 - t) • P + t • P'; have ht1' : 0 < 1 - t := by linarith
  have hPt : ∀ j i, 0 ≤ Pt j i := fun j i ↦
    add_nonneg (mul_nonneg ht1'.le (hP j i)) (mul_nonneg ht0.le (hP' j i))
  have hPt_sum : ∑ j, ∑ i, Pt j i = 1 := by
    simp only [Pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP_sum, hP'_sum]; ring
  have hsupp := fun j i h0 ↦ nonneg_comb_eq_zero ht0 ht1 (hP j i) (hP' j i) h0
  have hp1 := half_l1Norm_sq_le_relEntropy hP hPt hP_sum hPt_sum fun _ _ h ↦ (hsupp _ _ h).1
  have hp2 := half_l1Norm_sq_le_relEntropy hP' hPt hP'_sum hPt_sum fun _ _ h ↦ (hsupp _ _ h).2
  rw [l1Norm_eq_mul_of_entry (P - Pt) (P - P') ht0.le fun j i ↦ by
      simp [Pt, smul_eq_mul]; ring] at hp1
  rw [l1Norm_eq_mul_of_entry (P' - Pt) (P' - P) ht1'.le fun j i ↦ by
      simp [Pt, smul_eq_mul]; ring,
    l1Norm_def, show ∑ j, ∑ i, |(P' - P) j i| = l1Norm (P - P') by
      simp [l1Norm_def, abs_sub_comm]] at hp2
  rw [relEntropy_convex_comb_identity hP hP' ht0 ht1]; nlinarith
end StrongConvexityKL
/-! ### Capped Schrödinger theory, symmetry, and indifference -/
section CappedSchrodingerDefinition
/-- Entrywise modulus matrix $|U|$ with entries $\|U_{ji}\|$. -/
noncomputable def absMat {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) := Matrix.of fun j i ↦ ‖U j i‖
@[simp] theorem absMat_apply {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    absMat U j i = ‖U j i‖ := rfl
/-- Shannon entropy $H(p) = \sum_i (-p_i \ln p_i)$ of a finite real vector. -/
noncomputable def shannonEntropy {N : ℕ} (p : Fin N → ℝ) : ℝ := ∑ i : Fin N, Real.negMulLog (p i)
@[simp] theorem shannonEntropy_def {N : ℕ} (p : Fin N → ℝ) :
    shannonEntropy p = ∑ i : Fin N, Real.negMulLog (p i) := rfl
private lemma cstPolytope_eq_inter {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    cstPolytope ρ U = {P | (∀ j i, 0 ≤ P j i) ∧
        Matrix.HasMarginals P (bornMarginal (U * ρ * Uᴴ)) (bornMarginal ρ)} ∩
      ⋂ j : Fin N, ⋂ i : Fin N, {P | P j i ≤ capacityMatrix ρ U j i} := by
  ext P; simp only [mem_cstPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]; tauto
/-- The feasible polytope $\mathcal{C}(\rho, U)$ is compact. -/
theorem isCompact_cstPolytope {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    IsCompact (cstPolytope ρ U) := by
  rw [cstPolytope_eq_inter]; exact (Matrix.isCompact_setOf_nonneg_hasMarginals _ _).inter_right
    (isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_le
      (f := fun P : Matrix (Fin N) (Fin N) ℝ ↦ P j i) (g := fun _ ↦ _)
      (by fun_prop) continuous_const)
/-- The feasible polytope $\mathcal{C}(\rho, U)$ is convex. -/
theorem convex_cstPolytope {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    Convex ℝ (cstPolytope ρ U) := by
  rw [cstPolytope_eq_inter]
  refine (Matrix.convex_setOf_nonneg_hasMarginals _ _).inter fun P hP Q hQ a b ha hb hab ↦ ?_
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    at hP hQ ⊢
  exact fun j i ↦ (add_le_add (mul_le_mul_of_nonneg_left (hP j i) ha)
    (mul_le_mul_of_nonneg_left (hQ j i) hb)).trans_eq
    (by linear_combination hab * capacityMatrix ρ U j i)
/-- On $\mathcal{C}(\rho, U)$, the relative entropies $\mathrm{KL}(P \Vert |U|)$ and
$\mathrm{KL}(P \Vert C)$ differ by the constant shift $\ln 2 - \frac{1}{2}(H(p) + H(q))$. -/
theorem relEntropy_absMat_sub_relEntropy_capacityMatrix {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ cstPolytope ρ U) :
    Matrix.relEntropy P (absMat U) - Matrix.relEntropy P (capacityMatrix ρ U) =
      Real.log 2 - (shannonEntropy (bornMarginal ρ) +
        shannonEntropy (bornMarginal (U * ρ * Uᴴ))) / 2 := by
  obtain ⟨hP0, hmarg, hPcap⟩ := mem_cstPolytope.mp hP
  obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def _ _ _).mp hmarg
  have hUρ := isDensityMatrix_conj_unitary hρ hU
  let p := bornMarginal ρ; let q := bornMarginal (U * ρ * Uᴴ)
  have hcell (j i : Fin N) : (P j i * Real.log (P j i) - P j i * Real.log (absMat U j i)) -
        (P j i * Real.log (P j i) - P j i * Real.log (capacityMatrix ρ U j i)) =
      P j i * (Real.log 2 + (Real.log (q j) + Real.log (p i)) / 2) := by
    rcases (hP0 j i).eq_or_lt with h0 | hpos; · simp [← h0]
    · have hle := lt_of_lt_of_le hpos (hPcap j i); rw [capacityMatrix_apply] at hle
      have hU_pos : 0 < ‖U j i‖ := (norm_nonneg _).lt_of_ne' fun h0 ↦ by simp [h0] at hle
      have hq_pos : 0 < q j := (bornMarginal_nonneg hUρ.posSemidef j).lt_of_ne' fun h0 ↦ by
        change bornMarginal (U * ρ * Uᴴ) j = 0 at h0; rw [h0] at hle; simp at hle
      have hp_pos : 0 < p i := (bornMarginal_nonneg hρ.posSemidef i).lt_of_ne' fun h0 ↦ by
        change bornMarginal ρ i = 0 at h0; rw [h0] at hle; simp at hle
      simp only [absMat_apply, capacityMatrix_apply]
      rw [Real.log_mul (by positivity) (Real.sqrt_ne_zero'.mpr (mul_pos hq_pos hp_pos)),
        Real.log_mul two_ne_zero hU_pos.ne', Real.log_sqrt (mul_nonneg hq_pos.le hp_pos.le),
        Real.log_mul hq_pos.ne' hp_pos.ne']; ring
  have hsum_all : ∑ j : Fin N, ∑ i : Fin N, P j i = 1 :=
    (Finset.sum_congr rfl fun j _ ↦ hrow j).trans (sum_bornMarginal hUρ)
  simp only [Matrix.relEntropy_def, ← Finset.sum_sub_distrib, hcell, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_div_assoc, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun j i ↦ P j i * Real.log (p i))]; simp_rw [← Finset.sum_mul]
  dsimp only [p, q]; simp_rw [hsum_all, hrow, hcol, shannonEntropy_def, Real.negMulLog_def]
  simp only [Finset.sum_neg_distrib, neg_mul]; ring
/-- `Matrix.relEntropy · (absMat U)` is strictly convex on $\mathcal{C}(\rho, U)$. -/
theorem strictConvexOn_relEntropy_absMat {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    StrictConvexOn ℝ (cstPolytope ρ U) (Matrix.relEntropy · (absMat U)) := by
  refine ⟨convex_cstPolytope ρ U, fun P hP P' hP' hPP' a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq; have hcomb := convex_cstPolytope ρ U hP hP' ha.le hb.le hab
  obtain ⟨hP0, hPm, _⟩ := mem_cstPolytope.mp hP
  obtain ⟨hP'0, hP'm, _⟩ := mem_cstPolytope.mp hP'
  have hsum (Q : Matrix (Fin N) (Fin N) ℝ) (hc : ∀ i, ∑ j, Q j i = bornMarginal ρ i) :
      ∑ j, ∑ i, Q j i = 1 := (Finset.sum_comm (f := fun j i ↦ Q j i)).trans ((Finset.sum_congr rfl
    fun i _ ↦ hc i).trans (sum_bornMarginal hρ))
  have hstrong := relEntropy_strongConvexOn (capacityMatrix ρ U) hP0 hP'0
    (hsum P ((Matrix.hasMarginals_def _ _ _).mp hPm).2)
    (hsum P' ((Matrix.hasMarginals_def _ _ _).mp hP'm).2) hb (by linarith)
  have hl1_pos : 0 < l1Norm (P - P') := by
    obtain ⟨j₀, i₀, hji⟩ : ∃ j i : Fin N, P j i ≠ P' j i := by
      by_contra hall; push Not at hall; exact hPP' (Matrix.ext hall)
    rw [l1Norm_def]; exact (abs_pos.mpr (sub_ne_zero.mpr hji)).trans_le
      ((Finset.single_le_sum (f := fun i ↦ |(P - P') j₀ i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)).trans
        (Finset.single_le_sum (f := fun j ↦ ∑ i, |(P - P') j i|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)))
  have hquad_pos : 0 < ((1 - b) * b / 2) * l1Norm (P - P') ^ 2 := by positivity
  have hlin : (1 - b) * (P.relEntropy (absMat U) - P.relEntropy (capacityMatrix ρ U)) +
      b * (P'.relEntropy (absMat U) - P'.relEntropy (capacityMatrix ρ U)) -
      (((1 - b) • P + b • P').relEntropy (absMat U) -
        ((1 - b) • P + b • P').relEntropy (capacityMatrix ρ U)) = 0 := by
    rw [relEntropy_absMat_sub_relEntropy_capacityMatrix hρ hU hP,
      relEntropy_absMat_sub_relEntropy_capacityMatrix hρ hU hP',
      relEntropy_absMat_sub_relEntropy_capacityMatrix hρ hU hcomb]; ring
  simp only [smul_eq_mul] at hstrong hlin ⊢; linarith
/-- Unique minimizer $P_{\mathrm{CST}}(\rho, U)$ of $\mathrm{KL}(P \Vert |U|)$ over
$\mathcal{C}(\rho, U)$. -/
noncomputable def cappedSchrodingerJoint {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℝ := Classical.epsilon fun P ↦
  P ∈ cstPolytope ρ U ∧ IsMinOn (Matrix.relEntropy · (absMat U)) (cstPolytope ρ U) P
private lemma exists_cappedSchrodingerJoint {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ P, P ∈ cstPolytope ρ U ∧ IsMinOn (Matrix.relEntropy · (absMat U)) (cstPolytope ρ U) P :=
  (isCompact_cstPolytope ρ U).exists_isMinOn (nonempty_cstPolytope hρ hU)
    (Matrix.continuous_relEntropy (absMat U)).continuousOn
/-- $P_{\mathrm{CST}}(\rho, U)$ lies in $\mathcal{C}(\rho, U)$. -/
theorem cappedSchrodingerJoint_mem_cstPolytope {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    cappedSchrodingerJoint ρ U ∈ cstPolytope ρ U := (Classical.epsilon_spec
  (exists_cappedSchrodingerJoint hρ hU)).1
/-- $P_{\mathrm{CST}}(\rho, U)$ minimizes $\mathrm{KL}(\cdot\Vert|U|)$ on $\mathcal{C}(\rho, U)$. -/
theorem cappedSchrodingerJoint_isMinOn {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    IsMinOn (Matrix.relEntropy · (absMat U)) (cstPolytope ρ U) (cappedSchrodingerJoint ρ U) :=
  (Classical.epsilon_spec (exists_cappedSchrodingerJoint hρ hU)).2
/-- Uniqueness of the minimizer $P_{\mathrm{CST}}(\rho, U)$ of $\mathrm{KL}(\cdot \Vert |U|)$. -/
theorem eq_cappedSchrodingerJoint_of_isMinOn {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ cstPolytope ρ U)
    (hmin : IsMinOn (Matrix.relEntropy · (absMat U)) (cstPolytope ρ U) P) :
    P = cappedSchrodingerJoint ρ U := by
  by_contra hne; have hQ := cappedSchrodingerJoint_mem_cstPolytope hρ hU
  have hstrict := (strictConvexOn_relEntropy_absMat hρ hU).2 hP hQ hne
    (half_pos zero_lt_one) (half_pos zero_lt_one) (add_halves 1)
  have hle1 := isMinOn_iff.mp hmin _
    (convex_cstPolytope ρ U hP hQ (by positivity) (by positivity) (add_halves 1))
  have hle2 := isMinOn_iff.mp (cappedSchrodingerJoint_isMinOn hρ hU) P hP; simp only
    [smul_eq_mul] at hstrict; linarith
private lemma isMinOn_relEntropy_capacityMatrix_iff {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ cstPolytope ρ U) :
    IsMinOn (Matrix.relEntropy · (capacityMatrix ρ U)) (cstPolytope ρ U) P ↔
      IsMinOn (Matrix.relEntropy · (absMat U)) (cstPolytope ρ U) P := by
  simp only [isMinOn_iff]; refine ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩ <;>
    have := h Q hQ <;> have := relEntropy_absMat_sub_relEntropy_capacityMatrix hρ hU hP <;>
    have := relEntropy_absMat_sub_relEntropy_capacityMatrix hρ hU hQ <;> linarith
/-- $P_{\mathrm{CST}}(\rho, U)$ minimizes $\mathrm{KL}(\cdot \Vert C)$ on $\mathcal{C}(\rho, U)$. -/
theorem cappedSchrodingerJoint_isMinOn_capacityMatrix {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    IsMinOn (Matrix.relEntropy · (capacityMatrix ρ U)) (cstPolytope ρ U)
      (cappedSchrodingerJoint ρ U) := (isMinOn_relEntropy_capacityMatrix_iff hρ hU
  (cappedSchrodingerJoint_mem_cstPolytope hρ hU)).mpr (cappedSchrodingerJoint_isMinOn hρ hU)
/-- Uniqueness of the minimizer $P_{\mathrm{CST}}(\rho, U)$ of $\mathrm{KL}(\cdot \Vert C)$. -/
theorem eq_cappedSchrodingerJoint_of_isMinOn_capacityMatrix {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ cstPolytope ρ U)
    (hmin : IsMinOn (Matrix.relEntropy · (capacityMatrix ρ U)) (cstPolytope ρ U) P) :
    P = cappedSchrodingerJoint ρ U := eq_cappedSchrodingerJoint_of_isMinOn hρ hU hP
  ((isMinOn_relEntropy_capacityMatrix_iff hρ hU hP).mp hmin)
private lemma cappedSchrodingerJoint_eq_zero_of_capacity_eq_zero {N : ℕ}
    {ρ U : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {j i : Fin N}
    (hC0 : capacityMatrix ρ U j i = 0) : cappedSchrodingerJoint ρ U j i = 0 := by
  have hP := mem_cstPolytope.mp (cappedSchrodingerJoint_mem_cstPolytope hρ hU); exact
    le_antisymm (hC0 ▸ hP.2.2 j i) (hP.1 j i)
/-- Transition matrix $S_{\mathrm{CST}}(\rho, U)_{ji}$. -/
noncomputable def cappedSchrodingerTrans {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j i ↦ if 0 < bornMarginal ρ i then
  cappedSchrodingerJoint ρ U j i / bornMarginal ρ i else ‖U j i‖ ^ 2
@[simp] theorem cappedSchrodingerTrans_apply {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ)
    (j i : Fin N) : cappedSchrodingerTrans ρ U j i = if 0 < bornMarginal ρ i then
      cappedSchrodingerJoint ρ U j i / bornMarginal ρ i else ‖U j i‖ ^ 2 := rfl
private lemma cappedSchrodingerTrans_mul_marginal {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (j i : Fin N) :
    cappedSchrodingerTrans ρ U j i * bornMarginal ρ i = cappedSchrodingerJoint ρ U j i := by
  rw [cappedSchrodingerTrans_apply]; split_ifs with hpi; · exact div_mul_cancel₀ _ hpi.ne'
  · have hpi0 := le_antisymm (not_lt.mp hpi) (bornMarginal_nonneg hρ.posSemidef i); rw [hpi0,
      cappedSchrodingerJoint_eq_zero_of_capacity_eq_zero hρ hU
        (by rw [capacityMatrix_apply ρ U j i, hpi0, mul_zero, Real.sqrt_zero, mul_zero]), mul_zero]
/-- The capped Schrödinger hidden-variable theory $S_{\mathrm{CST}}$, assigning to $(\rho, U)$ the
transition matrix induced by the capacity-constrained KL minimizer $P_{\mathrm{CST}}(\rho, U)$. -/
noncomputable def cappedSchrodingerTheory : HiddenVariableTheory where
  trans N _ ρ U := cappedSchrodingerTrans ρ U
  colStochastic N _ ρ U hρ hU := by
    have hP := mem_cstPolytope.mp (cappedSchrodingerJoint_mem_cstPolytope hρ hU)
    rw [Matrix.mem_colStochastic_iff_sum]; refine ⟨fun j i ↦ ?_, fun i ↦ ?_⟩
    · rw [cappedSchrodingerTrans_apply]; split_ifs with hpi
      · exact div_nonneg (hP.1 j i) hpi.le
      · exact sq_nonneg _
    · simp only [cappedSchrodingerTrans_apply]; split_ifs with hpi
      · rw [← Finset.sum_div, ((Matrix.hasMarginals_def _ _ _).mp hP.2.1).2 i, div_self hpi.ne']
      · have hre := congrArg Complex.re (congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
          hU) i) i)
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
          Complex.re_sum, Complex.one_re] at hre
        exact (Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, ← re_mul_star_eq_norm_sq]).trans hre
  final_marginal N _ ρ U hρ hU j := by
    simp_rw [cappedSchrodingerTrans_mul_marginal hρ hU]; exact ((Matrix.hasMarginals_def _ _ _).mp
      (mem_cstPolytope.mp (cappedSchrodingerJoint_mem_cstPolytope hρ hU)).2.1).1 j
@[simp] theorem cappedSchrodingerTheory_trans_apply {N : ℕ} [NeZero N]
    (ρ U : Matrix (Fin N) (Fin N) ℂ) (j i : Fin N) :
    cappedSchrodingerTheory.trans N ρ U j i = cappedSchrodingerTrans ρ U j i := rfl
/-- The joint distribution of `cappedSchrodingerTheory` equals `cappedSchrodingerJoint`. -/
theorem cappedSchrodingerTheory_jointDist {N : ℕ} [NeZero N] {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    cappedSchrodingerTheory.jointDist N ρ U = cappedSchrodingerJoint ρ U := by
  ext j i; rw [HiddenVariableTheory.jointDist_apply]
  exact cappedSchrodingerTrans_mul_marginal hρ hU j i
private lemma submatrix_perm_conj {N : ℕ} (ρ U : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) :
    (U.submatrix σ σ) * (ρ.submatrix σ σ) * (U.submatrix σ σ)ᴴ = (U * ρ * Uᴴ).submatrix σ σ := by
  ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  simp_rw [fun k ↦ Equiv.sum_comp σ (fun l ↦ U (σ a) l * ρ l (σ k))]
  exact Equiv.sum_comp σ (fun k ↦ (∑ l : Fin N, U (σ a) l * ρ l k) * star (U (σ b) k))
private lemma submatrix_mem_cstPolytope {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ cstPolytope ρ U) (σ : Equiv.Perm (Fin N)) :
    P.submatrix σ σ ∈ cstPolytope (ρ.submatrix σ σ) (U.submatrix σ σ) := by
  rw [mem_cstPolytope, Matrix.hasMarginals_def] at hP ⊢; refine ⟨fun j i ↦ hP.1 (σ j) (σ i),
    ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun j i ↦ ?_⟩
  · simpa [submatrix_perm_conj] using Equiv.sum_comp σ (fun i ↦ P (σ j) i) |>.trans (hP.2.1.1 (σ j))
  · simpa using Equiv.sum_comp σ (fun j ↦ P j (σ i)) |>.trans (hP.2.1.2 (σ i))
  · simp only [Matrix.submatrix_apply, capacityMatrix_apply, submatrix_perm_conj]
    exact hP.2.2 (σ j) (σ i)
private lemma cappedSchrodingerJoint_submatrix {N : ℕ} {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (σ : Equiv.Perm (Fin N)) :
    (cappedSchrodingerJoint ρ U).submatrix σ σ =
      cappedSchrodingerJoint (ρ.submatrix σ σ) (U.submatrix σ σ) := by
  have hρ' : (ρ.submatrix σ σ).IsDensityMatrix := by
    let P : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b ↦ if σ a = b then 1 else 0
    have hP : P ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]; ext a b; simp [P, Matrix.mul_apply, Matrix.one_apply]
    rw [show ρ.submatrix σ σ = P * ρ * Pᴴ by
      ext a b; simp [P, Matrix.mul_apply, Matrix.conjTranspose_apply]]
    exact isDensityMatrix_conj_unitary hρ hP
  have hU' : U.submatrix σ σ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hU ⊢; ext a b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp σ (fun k ↦ U (σ a) k * star (U (σ b) k))]
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, σ.injective.eq_iff] using
      congrFun (congrFun hU (σ a)) (σ b)
  refine eq_cappedSchrodingerJoint_of_isMinOn hρ' hU'
    (submatrix_mem_cstPolytope (cappedSchrodingerJoint_mem_cstPolytope hρ hU) σ)
    (isMinOn_iff.mpr fun Q hQ ↦ ?_)
  have hrel (M K : Matrix (Fin N) (Fin N) ℝ) (τ : Equiv.Perm (Fin N)) :
      Matrix.relEntropy (M.submatrix τ τ) (K.submatrix τ τ) = Matrix.relEntropy M K := by
    simp only [Matrix.relEntropy_def, Matrix.submatrix_apply]; simp_rw [fun j ↦ Equiv.sum_comp τ
      (fun i ↦ M (τ j) i * Real.log (M (τ j) i) - M (τ j) i * Real.log (K (τ j) i))]
    exact Equiv.sum_comp τ fun j ↦ ∑ i, (M j i * Real.log (M j i) - M j i * Real.log (K j i))
  let Q' := Q.submatrix σ.symm σ.symm; have hQ' : Q' ∈ cstPolytope ρ U := by
    dsimp only [Q']; simpa [Matrix.submatrix_submatrix] using submatrix_mem_cstPolytope hQ σ.symm
  rw [show absMat (U.submatrix σ σ) = (absMat U).submatrix σ σ by ext j i; rfl, hrel,
    show Q = Q'.submatrix σ σ by ext j i; simp [Q'], hrel]
  exact isMinOn_iff.mp (cappedSchrodingerJoint_isMinOn hρ hU) Q' hQ'
/-- The capped Schrödinger theory is equivariant under basis permutations. -/
theorem isSymmetric_cappedSchrodingerTheory : IsSymmetric cappedSchrodingerTheory := by
  rw [isSymmetric_iff_submatrix]; intro N _ ρ U hρ hU σ j i; simp only
    [cappedSchrodingerTheory_trans_apply, cappedSchrodingerTrans_apply,
      ← cappedSchrodingerJoint_submatrix hρ hU σ, Matrix.submatrix_apply, bornMarginal_apply]; rfl
/-- The capped Schrödinger theory preserves every block of $U$. -/
theorem isIndifferent_cappedSchrodingerTheory : IsIndifferent cappedSchrodingerTheory := by
  intro N _ ρ U hρ hU I J ⟨hI, hJ, hentries⟩; have hzero (j i : Fin N) (hU0 : U j i = 0) :
      cappedSchrodingerTheory.trans N ρ U j i = 0 := by
    have hP0 := cappedSchrodingerJoint_eq_zero_of_capacity_eq_zero hρ hU (by
      rw [capacityMatrix_apply, hU0, norm_zero, mul_zero, zero_mul])
    simp [cappedSchrodingerTheory_trans_apply, cappedSchrodingerTrans_apply, hU0, hP0]
  exact ⟨hI, hJ, fun i j ↦ ⟨fun hi hj ↦ hzero j i ((hentries i j).1 hi hj),
    fun hi hj ↦ hzero j i ((hentries i j).2 hi hj)⟩⟩
end CappedSchrodingerDefinition
/-! ### Distributional product commutativity and tensor identities -/
section CstTensorIdentity
/-- Diagonal projection onto the support of the Born marginal of $\sigma$. -/
noncomputable def supportProj {K : ℕ} (σ : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun k ↦ if 0 < bornMarginal σ k then 1 else 0
@[simp] theorem supportProj_apply {K : ℕ} (σ : Matrix (Fin K) (Fin K) ℂ) (j i : Fin K) :
    supportProj σ j i = if j = i then (if 0 < bornMarginal σ i then 1 else 0) else 0 := by
  by_cases h : j = i <;> simp [supportProj, h]
private lemma kronProd_finProdFinEquiv {A B : ℕ} {R : Type*} [Mul R]
    (M_A : Matrix (Fin A) (Fin A) R) (M_B : Matrix (Fin B) (Fin B) R) (j_A i_A : Fin A)
    (j_B i_B : Fin B) : kronProd M_A M_B (finProdFinEquiv (j_A, j_B))
      (finProdFinEquiv (i_A, i_B)) = M_A j_A i_A * M_B j_B i_B := by simp [kronProd_apply]
private lemma bornMarginal_kronProd {A B : ℕ} {ρ_A : Matrix (Fin A) (Fin A) ℂ}
    {ρ_B : Matrix (Fin B) (Fin B) ℂ} (hρA : ρ_A.PosSemidef) (i_A : Fin A) (i_B : Fin B) :
    bornMarginal (kronProd ρ_A ρ_B) (finProdFinEquiv (i_A, i_B)) =
      bornMarginal ρ_A i_A * bornMarginal ρ_B i_B := by
  simp only [bornMarginal_apply, kronProd_finProdFinEquiv, Complex.mul_re,
    diag_im_eq_zero_of_posSemidef hρA i_A, zero_mul, sub_zero]
private lemma relEntropy_smul_of_pos {A : ℕ} (M K : Matrix (Fin A) (Fin A) ℝ) {r : ℝ} (hr : 0 < r) :
    Matrix.relEntropy (r • M) K =
      r * Matrix.relEntropy M K + (r * Real.log r) * (∑ j : Fin A, ∑ i : Fin A, M j i) := by
  simp only [Matrix.relEntropy_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hM : M j i = 0; · simp [hM]
  · rw [Real.log_mul hr.ne' hM]; ring
private lemma relEntropy_kronProd_diag_eq_sum {A B : ℕ}
    (M : Matrix (Fin (A * B)) (Fin (A * B)) ℝ) (U_A : Matrix (Fin A) (Fin A) ℂ)
    (hM_off : ∀ (j_A i_A : Fin A) (j_B i_B : Fin B), j_B ≠ i_B →
      M (finProdFinEquiv (j_A, j_B)) (finProdFinEquiv (i_A, i_B)) = 0) :
    Matrix.relEntropy M (absMat (kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ))) =
      ∑ i_B : Fin B, Matrix.relEntropy
        (Matrix.of fun j_A i_A ↦ M (finProdFinEquiv (j_A, i_B)) (finProdFinEquiv (i_A, i_B)))
        (absMat U_A) := by
  let e := finProdFinEquiv (m := A) (n := B); rw [Matrix.relEntropy_def, ← Equiv.sum_comp e,
    Fintype.sum_prod_type]; simp_rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner (j_A i_A : Fin A) (j_B : Fin B) :
      (∑ i_B : Fin B, (M (e (j_A, j_B)) (e (i_A, i_B)) *
          Real.log (M (e (j_A, j_B)) (e (i_A, i_B))) - M (e (j_A, j_B)) (e (i_A, i_B)) *
          Real.log (absMat (kronProd U_A 1) (e (j_A, j_B)) (e (i_A, i_B))))) =
      M (e (j_A, j_B)) (e (i_A, j_B)) * Real.log (M (e (j_A, j_B)) (e (i_A, j_B))) -
        M (e (j_A, j_B)) (e (i_A, j_B)) * Real.log (absMat U_A j_A i_A) := by
    rw [Finset.sum_eq_single j_B (fun i_B _ hne ↦ by simp [e, hM_off j_A i_A j_B i_B hne.symm])
      (fun h ↦ absurd (Finset.mem_univ j_B) h)]
    simp only [e, absMat_apply, kronProd_finProdFinEquiv, Matrix.one_apply_eq, mul_one]
  simp_rw [hinner]; rw [Finset.sum_comm]; simp [e, Matrix.relEntropy_def]
/-- Tensor factorization of $P_{\mathrm{CST}}(\rho_A \otimes \rho_B, U_A \otimes I_B)$ as
$P_{\mathrm{CST}}(\rho_A, U_A) \otimes D_{\rho_B}$. -/
theorem cappedSchrodingerJoint_kron_left {A B : ℕ} {ρ_A : Matrix (Fin A) (Fin A) ℂ}
    {ρ_B : Matrix (Fin B) (Fin B) ℂ} {U_A : Matrix (Fin A) (Fin A) ℂ} (hρA : ρ_A.IsDensityMatrix)
    (hρB : ρ_B.IsDensityMatrix) (hUA : U_A ∈ Matrix.unitaryGroup (Fin A) ℂ) :
    cappedSchrodingerJoint (kronProd ρ_A ρ_B) (kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ)) =
      kronProd (cappedSchrodingerJoint ρ_A U_A) (Matrix.diagonal (bornMarginal ρ_B)) := by
  let e := finProdFinEquiv (m := A) (n := B); let ρ := kronProd ρ_A ρ_B
  let 𝒰 : Matrix (Fin (A * B)) (Fin (A * B)) ℂ := kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ)
  have hρ := kronProd_isDensityMatrix hρA hρB; have hUρA := isDensityMatrix_conj_unitary hρA hUA
  have h𝒰 : 𝒰 ∈ Matrix.unitaryGroup (Fin (A * B)) ℂ := kronProd_mem_unitaryGroup hUA (one_mem _)
  have hconj : 𝒰 * ρ * 𝒰ᴴ = kronProd (U_A * ρ_A * U_Aᴴ) ρ_B := by
    simp only [𝒰, ρ, conjTranspose_kronProd, Matrix.conjTranspose_one, ← mul_kronProd_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hPA := mem_cstPolytope.mp (cappedSchrodingerJoint_mem_cstPolytope hρA hUA)
  have hPA_marg := (Matrix.hasMarginals_def _ _ _).mp hPA.2.1
  let Pstar := kronProd (cappedSchrodingerJoint ρ_A U_A) (Matrix.diagonal (bornMarginal ρ_B))
  have hcap_eq (j_A i_A : Fin A) (j_B i_B : Fin B) :
      capacityMatrix ρ 𝒰 (e (j_A, j_B)) (e (i_A, i_B)) =
        if j_B = i_B then capacityMatrix ρ_A U_A j_A i_A * bornMarginal ρ_B i_B else 0 := by
    rw [capacityMatrix_apply, hconj, bornMarginal_kronProd hUρA.posSemidef,
      bornMarginal_kronProd hρA.posSemidef]
    simp only [𝒰, e, kronProd_finProdFinEquiv, Matrix.one_apply]; split_ifs with hB
    · subst hB; simp only [mul_one, capacityMatrix_apply]
      rw [show bornMarginal (U_A * ρ_A * U_Aᴴ) j_A * bornMarginal ρ_B j_B *
            (bornMarginal ρ_A i_A * bornMarginal ρ_B j_B) =
          (bornMarginal (U_A * ρ_A * U_Aᴴ) j_A * bornMarginal ρ_A i_A) *
            bornMarginal ρ_B j_B ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg (bornMarginal_nonneg hUρA.posSemidef j_A)
          (bornMarginal_nonneg hρA.posSemidef i_A)),
        Real.sqrt_sq (bornMarginal_nonneg hρB.posSemidef j_B)]; ring
    · simp
  symm; refine eq_cappedSchrodingerJoint_of_isMinOn hρ h𝒰 ?_ ?_
  · rw [mem_cstPolytope, Matrix.hasMarginals_def]
    refine ⟨fun j i ↦ ?_, ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun j i ↦ ?_⟩
    · simp only [kronProd_apply, Matrix.diagonal_apply]; split_ifs
      · exact mul_nonneg (hPA.1 _ _) (bornMarginal_nonneg hρB.posSemidef _)
      · simp
    · obtain ⟨⟨j_A, j_B⟩, rfl⟩ := e.surjective j
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, hconj, bornMarginal_kronProd hUρA.posSemidef,
        Finset.sum_comm, Finset.sum_eq_single j_B (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [e, hne.symm]) (by simp)]; simp [e, ← Finset.sum_mul, hPA_marg.1]
    · obtain ⟨⟨i_A, i_B⟩, rfl⟩ := e.surjective i
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, bornMarginal_kronProd hρA.posSemidef,
        Finset.sum_comm, Finset.sum_eq_single i_B (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [e, hne]) (by simp)]; simp [e, ← Finset.sum_mul, hPA_marg.2]
    · obtain ⟨⟨j_A, j_B⟩, rfl⟩ := e.surjective j; obtain ⟨⟨i_A, i_B⟩, rfl⟩ := e.surjective i
      rw [hcap_eq]; simp only [e, kronProd_finProdFinEquiv, Matrix.diagonal_apply]
      split_ifs with hB
      · subst hB
        exact mul_le_mul_of_nonneg_right (hPA.2.2 j_A i_A) (bornMarginal_nonneg hρB.posSemidef j_B)
      · simp
  · rw [isMinOn_iff]; intro P hP; change P ∈ cstPolytope ρ 𝒰 at hP
    have hP_mem := mem_cstPolytope.mp hP; have hPm := (Matrix.hasMarginals_def _ _ _).mp hP_mem.2.1
    have hP_off (j_A i_A : Fin A) (j_B i_B : Fin B) (hne : j_B ≠ i_B) :
        P (e (j_A, j_B)) (e (i_A, i_B)) = 0 := le_antisymm ((hP_mem.2.2 (e (j_A, j_B))
      (e (i_A, i_B))).trans_eq (by rw [hcap_eq]; simp [hne])) (hP_mem.1 _ _)
    rw [relEntropy_kronProd_diag_eq_sum Pstar U_A (fun _ _ _ _ hne ↦ by simp [Pstar, hne]),
      relEntropy_kronProd_diag_eq_sum P U_A hP_off]
    refine Finset.sum_le_sum fun i_B _ ↦ ?_
    let P_sl : Matrix (Fin A) (Fin A) ℝ := Matrix.of fun j_A i_A ↦ P (e (j_A, i_B)) (e (i_A, i_B))
    change _ ≤ P_sl.relEntropy (absMat U_A)
    rw [show (Matrix.of fun j_A i_A ↦ Pstar (e (j_A, i_B)) (e (i_A, i_B))) =
        bornMarginal ρ_B i_B • cappedSchrodingerJoint ρ_A U_A by
      ext j_A i_A; simp [Pstar, e, mul_comm]]
    have hsl_row (j_A : Fin A) : ∑ i_A, P_sl j_A i_A =
        bornMarginal (U_A * ρ_A * U_Aᴴ) j_A * bornMarginal ρ_B i_B := by
      have hr := hPm.1 (e (j_A, i_B)); rw [← Equiv.sum_comp e, Fintype.sum_prod_type,
        Finset.sum_comm, Finset.sum_eq_single i_B (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
          hP_off j_A _ i_B _ hne.symm) (by simp),
        hconj, bornMarginal_kronProd hUρA.posSemidef] at hr; exact hr
    have hsl_col (i_A : Fin A) : ∑ j_A, P_sl j_A i_A =
        bornMarginal ρ_A i_A * bornMarginal ρ_B i_B := by
      have hc := hPm.2 (e (i_A, i_B)); rw [← Equiv.sum_comp e, Fintype.sum_prod_type,
        Finset.sum_comm, Finset.sum_eq_single i_B (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
          hP_off _ i_A _ i_B hne) (by simp), bornMarginal_kronProd hρA.posSemidef] at hc; exact hc
    rcases (bornMarginal_nonneg hρB.posSemidef i_B).eq_or_lt with hr0 | hr_pos
    · have h0_right : P_sl = 0 := by
        ext j_A i_A; have hle := Finset.single_le_sum (f := fun i' ↦ P_sl j_A i')
          (fun i' _ ↦ hP_mem.1 _ _) (Finset.mem_univ i_A)
        rw [hsl_row j_A, ← hr0, mul_zero] at hle; exact le_antisymm hle (hP_mem.1 _ _)
      rw [← hr0, zero_smul, h0_right]
    · let r := bornMarginal ρ_B i_B
      have hnorm_mem : r⁻¹ • P_sl ∈ cstPolytope ρ_A U_A := by
        rw [mem_cstPolytope, Matrix.hasMarginals_def]
        refine ⟨fun j_A i_A ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hP_mem.1 _ _),
          ⟨fun j_A ↦ ?_, fun i_A ↦ ?_⟩, fun j_A i_A ↦ ?_⟩
        · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsl_row j_A]
          rw [mul_comm _ r]; exact inv_mul_cancel_left₀ hr_pos.ne' _
        · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsl_col i_A]
          rw [mul_comm _ r]; exact inv_mul_cancel_left₀ hr_pos.ne' _
        · have hle := hP_mem.2.2 (e (j_A, i_B)) (e (i_A, i_B))
          rw [hcap_eq] at hle; simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul] at hle ⊢
          rw [inv_mul_le_iff₀ hr_pos]; exact hle.trans_eq (mul_comm _ _)
      have hminA := isMinOn_iff.mp (cappedSchrodingerJoint_isMinOn hρA hUA) (r⁻¹ • P_sl) hnorm_mem
      have hsum_cst {Q : Matrix (Fin A) (Fin A) ℝ} (hQ : Q ∈ cstPolytope ρ_A U_A) :
          ∑ j_A, ∑ i_A, Q j_A i_A = 1 := by
        simp_rw [((Matrix.hasMarginals_def _ _ _).mp (mem_cstPolytope.mp hQ).2.1).1]
        exact sum_bornMarginal hUρA
      rw [← smul_inv_smul₀ hr_pos.ne' P_sl, relEntropy_smul_of_pos _ _ hr_pos,
        relEntropy_smul_of_pos _ _ hr_pos,
        hsum_cst (cappedSchrodingerJoint_mem_cstPolytope hρA hUA),
        hsum_cst hnorm_mem]; nlinarith [hr_pos.le]
private def swapKronEquiv (A B : ℕ) : Fin (B * A) ≃ Fin (A * B) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin B) (Fin A)).trans finProdFinEquiv)
private lemma kronProd_reindex_swap {A B : ℕ} {R : Type} [CommRing R]
    (M_B : Matrix (Fin B) (Fin B) R) (M_A : Matrix (Fin A) (Fin A) R) :
    (kronProd M_B M_A).reindex (swapKronEquiv A B) (swapKronEquiv A B) = kronProd M_A M_B := by
  ext j i; obtain ⟨⟨j_A, j_B⟩, rfl⟩ := finProdFinEquiv.surjective j; obtain ⟨⟨i_A, i_B⟩, rfl⟩ :=
    finProdFinEquiv.surjective i; simp [swapKronEquiv, mul_comm]
private lemma cappedSchrodingerJoint_reindex {M N : ℕ} (hMN : M = N) (e : Fin M ≃ Fin N)
    {ρ U : Matrix (Fin M) (Fin M) ℂ} (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) : (cappedSchrodingerJoint ρ U).reindex e e =
      cappedSchrodingerJoint (ρ.reindex e e) (U.reindex e e) := by
  subst hMN; exact cappedSchrodingerJoint_submatrix hρ hU e.symm
/-- Tensor factorization of $P_{\mathrm{CST}}(\rho_A \otimes \rho_B, I_A \otimes V_B)$ as
$D_{\rho_A} \otimes P_{\mathrm{CST}}(\rho_B, V_B)$. -/
theorem cappedSchrodingerJoint_kron_right {A B : ℕ} {ρ_A : Matrix (Fin A) (Fin A) ℂ}
    {ρ_B : Matrix (Fin B) (Fin B) ℂ} {V_B : Matrix (Fin B) (Fin B) ℂ} (hρA : ρ_A.IsDensityMatrix)
    (hρB : ρ_B.IsDensityMatrix) (hVB : V_B ∈ Matrix.unitaryGroup (Fin B) ℂ) :
    cappedSchrodingerJoint (kronProd ρ_A ρ_B) (kronProd (1 : Matrix (Fin A) (Fin A) ℂ) V_B) =
      kronProd (Matrix.diagonal (bornMarginal ρ_A)) (cappedSchrodingerJoint ρ_B V_B) := by
  rw [← kronProd_reindex_swap ρ_B ρ_A, ← kronProd_reindex_swap V_B 1,
    ← cappedSchrodingerJoint_reindex (Nat.mul_comm B A) (swapKronEquiv A B)
      (kronProd_isDensityMatrix hρB hρA) (kronProd_mem_unitaryGroup hVB (one_mem _)),
    cappedSchrodingerJoint_kron_left hρB hρA hVB, kronProd_reindex_swap]
private lemma mul_kronProd_diagonal_apply {A B : ℕ} (M : Matrix (Fin (A * B)) (Fin (A * B)) ℝ)
    (d_A : Fin A → ℝ) (d_B : Fin B → ℝ) (j_A i_A : Fin A) (j_B i_B : Fin B) :
    (M * kronProd (Matrix.diagonal d_A) (Matrix.diagonal d_B))
      (finProdFinEquiv (j_A, j_B)) (finProdFinEquiv (i_A, i_B)) =
    M (finProdFinEquiv (j_A, j_B)) (finProdFinEquiv (i_A, i_B)) * (d_A i_A * d_B i_B) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [Matrix.diagonal_apply]
/-- Tensor factorization of $S_{\mathrm{CST}}(\rho_A \otimes \rho_B, U_A \otimes I_B)$
right-multiplied by $I_A \otimes P_{\rho_B}$. -/
theorem cappedSchrodingerTheory_kron_left {A B : ℕ} [NeZero A] [NeZero B]
    {ρ_A : Matrix (Fin A) (Fin A) ℂ} {ρ_B : Matrix (Fin B) (Fin B) ℂ}
    {U_A : Matrix (Fin A) (Fin A) ℂ} (hρA : ρ_A.IsDensityMatrix) (hρB : ρ_B.IsDensityMatrix)
    (hUA : U_A ∈ Matrix.unitaryGroup (Fin A) ℂ) :
    cappedSchrodingerTheory.trans (A * B) (kronProd ρ_A ρ_B) (kronProd U_A 1) *
      kronProd 1 (supportProj ρ_B) =
      kronProd (cappedSchrodingerTheory.trans A ρ_A U_A) (supportProj ρ_B) := by
  ext j i; obtain ⟨⟨j_A, j_B⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨i_A, i_B⟩, rfl⟩ := finProdFinEquiv.surjective i; simp only [supportProj]
  rw [show (1 : Matrix (Fin A) (Fin A) ℝ) = Matrix.diagonal 1 from Matrix.diagonal_one.symm,
    mul_kronProd_diagonal_apply, cappedSchrodingerTheory_trans_apply,
    cappedSchrodingerTrans_apply, cappedSchrodingerJoint_kron_left hρA hρB hUA,
    bornMarginal_kronProd hρA.posSemidef]
  simp only [cappedSchrodingerTheory_trans_apply, cappedSchrodingerTrans_apply,
    kronProd_finProdFinEquiv, Matrix.diagonal_apply, Pi.one_apply]
  by_cases hB : j_B = i_B
  · subst hB; by_cases hrB : 0 < bornMarginal ρ_B j_B
    · by_cases hpA : 0 < bornMarginal ρ_A i_A
      · rw [bornMarginal_apply] at hpA hrB; simp only [bornMarginal_apply, hpA, hrB,
          mul_pos hpA hrB, mul_div_mul_right _ _ hrB.ne', ↓reduceIte, mul_one]
      · have hpA0 : (ρ_A i_A i_A).re = 0 :=
          le_antisymm (not_lt.mp hpA) (bornMarginal_nonneg hρA.posSemidef i_A)
        simp [hpA0]
    · have hrB0 : (ρ_B j_B j_B).re = 0 :=
        le_antisymm (not_lt.mp hrB) (bornMarginal_nonneg hρB.posSemidef j_B)
      simp [hrB0]
  · simp [hB]
private lemma cappedSchrodingerTheory_trans_reindex {M N : ℕ} [NeZero M] [NeZero N] (hMN : M = N)
    (e : Fin M ≃ Fin N) {ρ U : Matrix (Fin M) (Fin M) ℂ} (hρ : ρ.IsDensityMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) : (cappedSchrodingerTheory.trans M ρ U).reindex e e =
      cappedSchrodingerTheory.trans N (ρ.reindex e e) (U.reindex e e) := by
  subst hMN; ext j i; simp only [cappedSchrodingerTheory_trans_apply, cappedSchrodingerTrans_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply,
    ← cappedSchrodingerJoint_submatrix hρ hU e.symm, bornMarginal_apply]; rfl
/-- Tensor factorization of $S_{\mathrm{CST}}(\rho_A \otimes \rho_B, I_A \otimes V_B)$
right-multiplied by $P_{\rho_A} \otimes I_B$. -/
theorem cappedSchrodingerTheory_kron_right {A B : ℕ} [NeZero A] [NeZero B]
    {ρ_A : Matrix (Fin A) (Fin A) ℂ} {ρ_B : Matrix (Fin B) (Fin B) ℂ}
    {V_B : Matrix (Fin B) (Fin B) ℂ} (hρA : ρ_A.IsDensityMatrix) (hρB : ρ_B.IsDensityMatrix)
    (hVB : V_B ∈ Matrix.unitaryGroup (Fin B) ℂ) :
    cappedSchrodingerTheory.trans (A * B) (kronProd ρ_A ρ_B) (kronProd 1 V_B) *
      kronProd (supportProj ρ_A) 1 =
      kronProd (supportProj ρ_A) (cappedSchrodingerTheory.trans B ρ_B V_B) := by
  let e := swapKronEquiv A B; have hmul_re (X Y : Matrix (Fin (B * A)) (Fin (B * A)) ℝ) :
      (X * Y).reindex e e = X.reindex e e * Y.reindex e e := by
    ext j i; simp [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
  rw [← kronProd_reindex_swap ρ_B ρ_A, ← kronProd_reindex_swap V_B 1,
    ← kronProd_reindex_swap 1 (supportProj ρ_A),
    ← kronProd_reindex_swap (cappedSchrodingerTheory.trans B ρ_B V_B) (supportProj ρ_A),
    ← cappedSchrodingerTheory_trans_reindex (Nat.mul_comm B A) e
      (kronProd_isDensityMatrix hρB hρA) (kronProd_mem_unitaryGroup hVB (one_mem _)),
    ← hmul_re, cappedSchrodingerTheory_kron_left hρB hρA hVB]
private lemma supportProj_mul_cappedSchrodingerJoint {A : ℕ} {ρ_A U_A : Matrix (Fin A) (Fin A) ℂ}
    (hρA : ρ_A.IsDensityMatrix) (hUA : U_A ∈ Matrix.unitaryGroup (Fin A) ℂ) :
    supportProj (U_A * ρ_A * U_Aᴴ) * cappedSchrodingerJoint ρ_A U_A =
      cappedSchrodingerJoint ρ_A U_A := by
  have hUρA := isDensityMatrix_conj_unitary hρA hUA
  have hP := mem_cstPolytope.mp (cappedSchrodingerJoint_mem_cstPolytope hρA hUA)
  have hrow := ((Matrix.hasMarginals_def _ _ _).mp hP.2.1).1; ext j i; rw [Matrix.mul_apply]
  simp only [supportProj_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with hq; · exact one_mul _
  · have hq0 := le_antisymm (not_lt.mp hq) (bornMarginal_nonneg hUρA.posSemidef j)
    have hle := Finset.single_le_sum (f := fun i' ↦ cappedSchrodingerJoint ρ_A U_A j i')
      (fun i' _ ↦ hP.1 j i') (Finset.mem_univ i)
    rw [hrow j, hq0] at hle; exact (le_antisymm hle (hP.1 j i)).symm
private lemma cappedSchrodingerJoint_eq_trans_mul_diagonal {B : ℕ} [NeZero B]
    {ρ_B V_B : Matrix (Fin B) (Fin B) ℂ} (hρB : ρ_B.IsDensityMatrix)
    (hVB : V_B ∈ Matrix.unitaryGroup (Fin B) ℂ) : cappedSchrodingerJoint ρ_B V_B =
      cappedSchrodingerTheory.trans B ρ_B V_B * Matrix.diagonal (bornMarginal ρ_B) := by
  ext j i; rw [Matrix.mul_diagonal, ← HiddenVariableTheory.jointDist_apply,
    cappedSchrodingerTheory_jointDist hρB hVB]
/-- For any product density matrix $\rho_A \otimes \rho_B$ and local unitaries $U_A, V_B$, both
sequential orders of applying $U_A \otimes I_B$ and $I_A \otimes V_B$ yield the joint distribution
$P_{\mathrm{CST}}(\rho_A, U_A) \otimes P_{\mathrm{CST}}(\rho_B, V_B)$ under
`cappedSchrodingerTheory`. -/
theorem cappedSchrodingerTheory_distributional_comm_kronProd {A B : ℕ} [NeZero A] [NeZero B]
    {ρ_A U_A : Matrix (Fin A) (Fin A) ℂ} {ρ_B V_B : Matrix (Fin B) (Fin B) ℂ}
    (hρA : ρ_A.IsDensityMatrix) (hρB : ρ_B.IsDensityMatrix)
    (hUA : U_A ∈ Matrix.unitaryGroup (Fin A) ℂ) (hVB : V_B ∈ Matrix.unitaryGroup (Fin B) ℂ) :
    cappedSchrodingerTheory.trans (A * B)
        (kronProd U_A 1 * kronProd ρ_A ρ_B * (kronProd U_A 1)ᴴ) (kronProd 1 V_B) *
      cappedSchrodingerTheory.jointDist (A * B) (kronProd ρ_A ρ_B) (kronProd U_A 1) =
        kronProd (cappedSchrodingerJoint ρ_A U_A) (cappedSchrodingerJoint ρ_B V_B) ∧
    cappedSchrodingerTheory.trans (A * B)
        (kronProd 1 V_B * kronProd ρ_A ρ_B * (kronProd 1 V_B)ᴴ) (kronProd U_A 1) *
      cappedSchrodingerTheory.jointDist (A * B) (kronProd ρ_A ρ_B) (kronProd 1 V_B) =
        kronProd (cappedSchrodingerJoint ρ_A U_A) (cappedSchrodingerJoint ρ_B V_B) := by
  have hρ := kronProd_isDensityMatrix hρA hρB
  have hUA' : kronProd U_A (1 : Matrix (Fin B) (Fin B) ℂ) ∈ Matrix.unitaryGroup (Fin (A * B)) ℂ :=
    kronProd_mem_unitaryGroup hUA (one_mem _)
  have hVB' : kronProd (1 : Matrix (Fin A) (Fin A) ℂ) V_B ∈ Matrix.unitaryGroup (Fin (A * B)) ℂ :=
    kronProd_mem_unitaryGroup (one_mem _) hVB
  rw [cappedSchrodingerTheory_jointDist hρ hUA', cappedSchrodingerTheory_jointDist hρ hVB']
  simp only [conjTranspose_kronProd, Matrix.conjTranspose_one, ← mul_kronProd_mul,
    Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · rw [cappedSchrodingerJoint_kron_left hρA hρB hUA,
      ← supportProj_mul_cappedSchrodingerJoint hρA hUA,
      ← Matrix.one_mul (Matrix.diagonal (bornMarginal ρ_B)), mul_kronProd_mul, ← Matrix.mul_assoc,
      cappedSchrodingerTheory_kron_right (isDensityMatrix_conj_unitary hρA hUA) hρB hVB,
      ← mul_kronProd_mul, supportProj_mul_cappedSchrodingerJoint hρA hUA,
      ← cappedSchrodingerJoint_eq_trans_mul_diagonal hρB hVB]
  · rw [cappedSchrodingerJoint_kron_right hρA hρB hVB,
      ← supportProj_mul_cappedSchrodingerJoint hρB hVB,
      ← Matrix.one_mul (Matrix.diagonal (bornMarginal ρ_A)), mul_kronProd_mul, ← Matrix.mul_assoc,
      cappedSchrodingerTheory_kron_left hρA (isDensityMatrix_conj_unitary hρB hVB) hUA,
      ← mul_kronProd_mul, supportProj_mul_cappedSchrodingerJoint hρB hVB,
      ← cappedSchrodingerJoint_eq_trans_mul_diagonal hρA hUA]
/-- The capped Schrödinger theory satisfies distributional product commutativity. -/
theorem isDistributionalProductCommutative_cappedSchrodingerTheory :
    IsDistributionalProductCommutative cappedSchrodingerTheory := by
  intro A B _ _ ψ_A ψ_B U_A U_B hA hB hUA hUB
  have h := cappedSchrodingerTheory_distributional_comm_kronProd
    (isDensityMatrix_pureState hA) (isDensityMatrix_pureState hB) hUA hUB
  simpa only [pureState_kronVec] using h.1.trans h.2.symm
end CstTensorIdentity
end Papers.arxiv_2609_14519
