module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.DoubleExtensionsOdd
public import Papers.arxiv_2605_20775.ClassificationNonDegBase
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Section 6.2 (Part 1): Two-Dimensional Degenerate Models and Admissible Data

Formalization of the first half of Section 6.2 of Saïd Benayadi, Sofiane Bouarroudj, and Hamza El
Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties* (`arXiv:2605.20775`):

- The 2-dimensional odd model `A_2^2(α)` (`modelA2_2*`) and Proposition `\ref{Dim2}`
  (`prop_dim2_even_not_degenerate`, `mul_eq_zero_of_even_finrank_two`, `prop_dim2_odd_degenerate`).
- Repaired Proposition `\ref{solutioneven}` (`prop_solutioneven_even`, `prop_solutioneven_odd`):
  complete classification of even and odd admissible data on a 2-dimensional trivial even
  pseudo-Euclidean superspace.
- Repaired Proposition `\ref{solutioneven1}` (`prop_solutioneven1_even`, `prop_solutioneven1_odd`):
  complete classification of even and odd admissible data on a 2-dimensional trivial odd
  pseudo-Euclidean superspace.
- Proposition `\ref{A22}` (`prop_A22_even`, `prop_A22_odd`): complete classification of even and odd
  admissible data on `A_2^2(α)` (`α ≠ 0`).

## Main declarations

- Coordinate model `A_2^2(α)`: `modelA2_2Par`, `modelA2_2Matrix`, `modelA2_2Const`,
  `modelA2_2Form`, `modelA2_2Mul`, `isPseudoEuclideanNovikovSuper_modelA2_2`,
  `prodSubmodule_degenerate_modelA2_2`.
- Proposition `\ref{Dim2}`: `prop_dim2_even_not_degenerate`, `mul_eq_zero_of_even_finrank_two`,
  `prop_dim2_odd_degenerate`.
- Repaired Proposition `\ref{solutioneven}`: `prop_solutioneven_even`, `prop_solutioneven_odd`.
- Repaired Proposition `\ref{solutioneven1}`: `prop_solutioneven1_even`, `prop_solutioneven1_odd`.
- Proposition `\ref{A22}`: `prop_A22_even`, `prop_A22_odd`.

## Source correspondence

- `Main-New.tex` (`arXiv:2605.20775`), Section 6.2:
  Proposition `\ref{Dim2}` (lines 3526–3580), Proposition `\ref{solutioneven}` (lines 3609–3733),
  Proposition `\ref{solutioneven1}` (lines 3735–3794), and Proposition `\ref{A22}` (lines
  3797–3842).

## Formalization Notes

- Proposition `\ref{solutioneven}` (`arXiv:2605.20775`, lines 3609–3733): on a purely odd
  2-dimensional superspace `(0|2)`, Part `(i)` omits the nilpotent traceless skew-symmetric
  endomorphism `D e₁ = 0, D e₂ = b • e₁` (`b ≠ 0` when `ξ = 0`, and `b ∈ K` arbitrary when
  `ξ ≠ 0`); Part `(ii)` writes a symmetric bilinear form `-e₁^* ⊗ e₁^* + ε e₂^* ⊗ e₂^*` instead of
  the symplectic form `-e₁^* ⊙ e₂^*` (`⟨e₁, e₂⟩ = 1, ⟨e₂, e₁⟩ = -1`).
- Proposition `\ref{solutioneven1}`(ii) (`arXiv:2605.20775`, lines 3749–3775): on a `(1|1)` odd
  pseudo-Euclidean superspace, cases `(iia)` and `(iic)` force `D = 0` instead of allowing the odd
  `form`-antisymmetric nilpotent endomorphism `D e₁ = 0, D f₁ = b • e₁` (`b ∈ K`).
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic and 2-dimensional superspace helpers -/

section Helpers

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B]

private lemma eq_zero_of_eq_neg_dim2 [CharZero K] {a : K} (h : a = -a) : a = 0 :=
  (mul_eq_zero.mp (by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a)).resolve_left two_ne_zero

private lemma finrank_grading_split [FiniteDimensional K B] (ℬ : ZMod 2 → Submodule K B)
    [DirectSum.Decomposition ℬ] :
    Module.finrank K ↥(ℬ 0) + Module.finrank K ↥(ℬ 1) = Module.finrank K B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ℬ 0) (ℬ 1)
  rw [Superalgebra.sup_eq_top ℬ, Superalgebra.inf_eq_bot ℬ, finrank_top, finrank_bot, add_zero] at h
  exact h.symm

private lemma mem_grading_of_finrank_other_zero [FiniteDimensional K B]
    {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ] (i j : ZMod 2) (hne : i ≠ j)
    (hz : Module.finrank K ↥(ℬ j) = 0) (x : B) : x ∈ ℬ i := by
  have hsub : Subsingleton ↥(ℬ j) := Module.finrank_zero_iff.mp hz
  have hj : proj ℬ j x = 0 :=
    congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨proj ℬ j x, proj_mem ℬ j x⟩ 0)
  rw [← proj_zero_add_proj_one ℬ x]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    first | exact absurd rfl hne |
      (rw [hj, add_zero]; exact proj_mem ℬ 0 x) | (rw [hj, zero_add]; exact proj_mem ℬ 1 x)

private lemma eq_zero_of_mem_other_pure {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    (i j : ZMod 2) (hne : i ≠ j) (hpure : ∀ x : B, x ∈ ℬ i) {x : B} (hx : x ∈ ℬ j) : x = 0 := by
  have hmem : x ∈ ℬ 0 ⊓ ℬ 1 := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      first | exact absurd rfl hne | exact ⟨hpure x, hx⟩ | exact ⟨hx, hpure x⟩
  rw [Superalgebra.inf_eq_bot ℬ, Submodule.mem_bot] at hmem; exact hmem

private lemma pure_of_basis_same {ℬ : ZMod 2 → Submodule K B} {i : ZMod 2}
    (e : Module.Basis (Fin 2) K B) (h0 : e 0 ∈ ℬ i) (h1 : e 1 ∈ ℬ i) (x : B) : x ∈ ℬ i := by
  rw [← e.sum_equivFun x, Fin.sum_univ_two]
  exact add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

private lemma linearMap_isHomogeneous_zero_of_pure {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {i : ZMod 2} (hpure : ∀ x : B, x ∈ ℬ i) (f : B →ₗ[K] B) :
    TauCeti.LinearMap.IsHomogeneous f ℬ ℬ 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro j x hx; rw [add_zero]
  by_cases hji : j = i
  · subst hji; exact hpure (f x)
  · rw [eq_zero_of_mem_other_pure i j (Ne.symm hji) hpure hx, map_zero]; exact zero_mem _

private lemma linearMap_eq_zero_of_isHomogeneous_one_of_pure {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {i : ZMod 2} (hpure : ∀ x : B, x ∈ ℬ i) {f : B →ₗ[K] B}
    (hf : TauCeti.LinearMap.IsHomogeneous f ℬ ℬ 1) : f = 0 :=
  LinearMap.ext fun x ↦ eq_zero_of_mem_other_pure i (i + 1)
    (by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide) hpure (hf.map_mem (hpure x))

private lemma basis_two_decomp (e : Module.Basis (Fin 2) K B) (x : B) :
    x = e.equivFun x 0 • e 0 + e.equivFun x 1 • e 1 := by
  simpa only [Fin.sum_univ_two] using (e.sum_equivFun x).symm

private lemma linearMap_ext_basis_two {M : Type*} [AddCommGroup M] [Module K M]
    (e : Module.Basis (Fin 2) K B) {f g : B →ₗ[K] M}
    (h0 : f (e 0) = g (e 0)) (h1 : f (e 1) = g (e 1)) : f = g :=
  e.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1]

private lemma odd_pair_mem_zero {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    (e : Module.Basis (Fin 2) K B) (h0 : e 0 ∈ ℬ 0) (h1 : e 1 ∈ ℬ 1) {x : B} (hx : x ∈ ℬ 0) :
    x = e.equivFun x 0 • e 0 := by
  set c₀ := e.equivFun x 0; set c₁ := e.equivFun x 1
  have hx' : x = c₀ • e 0 + c₁ • e 1 := basis_two_decomp e x
  have h1mem : c₁ • e 1 ∈ ℬ 0 ⊓ ℬ 1 :=
    ⟨by rw [show c₁ • e 1 = x - c₀ • e 0 by rw [hx']; abel]
        exact sub_mem hx (Submodule.smul_mem _ _ h0),
     Submodule.smul_mem _ _ h1⟩
  rw [Superalgebra.inf_eq_bot ℬ, Submodule.mem_bot] at h1mem
  rw [hx', h1mem, add_zero]

private lemma odd_pair_mem_one {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    (e : Module.Basis (Fin 2) K B) (h0 : e 0 ∈ ℬ 0) (h1 : e 1 ∈ ℬ 1) {x : B} (hx : x ∈ ℬ 1) :
    x = e.equivFun x 1 • e 1 := by
  set c₀ := e.equivFun x 0; set c₁ := e.equivFun x 1
  have hx' : x = c₀ • e 0 + c₁ • e 1 := basis_two_decomp e x
  have h0mem : c₀ • e 0 ∈ ℬ 0 ⊓ ℬ 1 :=
    ⟨Submodule.smul_mem _ _ h0,
     by rw [show c₀ • e 0 = x - c₁ • e 1 by rw [hx']; abel]
        exact sub_mem hx (Submodule.smul_mem _ _ h1)⟩
  rw [Superalgebra.inf_eq_bot ℬ, Submodule.mem_bot] at h0mem
  rw [hx', h0mem, zero_add]

private noncomputable def basisPairOfLinIndep [FiniteDimensional K B]
    (hdim : Module.finrank K B = 2) {e₁ e₂ : B} (hli : LinearIndependent K ![e₁, e₂]) :
    Module.Basis (Fin 2) K B :=
  basisOfLinearIndependentOfCardEqFinrank' ![e₁, e₂] hli (by rw [Fintype.card_fin, hdim])

private lemma basisPairOfLinIndep_zero [FiniteDimensional K B] (hdim : Module.finrank K B = 2)
    {e₁ e₂ : B} (hli : LinearIndependent K ![e₁, e₂]) :
    basisPairOfLinIndep hdim hli 0 = e₁ := by simp [basisPairOfLinIndep]

private lemma basisPairOfLinIndep_one [FiniteDimensional K B] (hdim : Module.finrank K B = 2)
    {e₁ e₂ : B} (hli : LinearIndependent K ![e₁, e₂]) :
    basisPairOfLinIndep hdim hli 1 = e₂ := by simp [basisPairOfLinIndep]

private lemma linearIndependent_of_gram_diag {form : LinearMap.BilinForm K B} {e₁ e₂ : B}
    {d₁ d₂ : K} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (h11 : form e₁ e₁ = d₁) (h22 : form e₂ e₂ = d₂)
    (h12 : form e₁ e₂ = 0) (h21 : form e₂ e₁ = 0) : LinearIndependent K ![e₁, e₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hc1 := congrArg (form e₁) hc; have hc2 := congrArg (form e₂) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
    smul_eq_mul, h11, h12, h21, h22, map_zero, mul_zero, add_zero, zero_add] at hc1 hc2
  fin_cases i
  · exact (mul_eq_zero.mp hc1).resolve_right hd₁
  · exact (mul_eq_zero.mp hc2).resolve_right hd₂

private lemma linearIndependent_of_gram_offdiag {form : LinearMap.BilinForm K B} {e₁ e₂ : B}
    (h11 : form e₁ e₁ = 0) (h22 : form e₂ e₂ = 0) (h12 : form e₁ e₂ = 1)
    (h21 : form e₂ e₁ = 1 ∨ form e₂ e₁ = -1) : LinearIndependent K ![e₁, e₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hc1 := congrArg (form e₁) hc; have hc2 := congrArg (form e₂) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
    smul_eq_mul, h11, h12, h22, map_zero, mul_zero, mul_one, zero_add, add_zero] at hc1 hc2
  fin_cases i
  · rcases h21 with h | h <;> rw [h] at hc2 <;> simpa using hc2
  · simpa using hc1

private lemma exists_orthonormal_basis_two [CharZero K] [IsAlgClosed K] [FiniteDimensional K B]
    {form : LinearMap.BilinForm K B} (hSymm : form.IsSymm) (hnd : form.Nondegenerate)
    (hdim : Module.finrank K B = 2) :
    ∃ e : Module.Basis (Fin 2) K B, form (e 0) (e 0) = 1 ∧ form (e 1) (e 1) = 1 ∧
      form (e 0) (e 1) = 0 ∧ form (e 1) (e 0) = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isSymm hSymm hnd
  let e : Module.Basis (Fin 2) K B := b.reindex (finCongr hdim)
  refine ⟨e, ?_, ?_, ?_, ?_⟩ <;> simp [e, hb]

private lemma exists_hyperbolic_partner [CharZero K] {form : LinearMap.BilinForm K B}
    (hSymm : form.IsSymm) (hnd : form.Nondegenerate) {e₁ : B} (he₁ : e₁ ≠ 0)
    (h11 : form e₁ e₁ = 0) :
    ∃ e₂ : B, form e₁ e₂ = 1 ∧ form e₂ e₁ = 1 ∧ form e₂ e₂ = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : B, form e₁ u ≠ 0 := by
    by_contra h; push Not at h; exact he₁ (hnd.1 e₁ h)
  let u' : B := (form e₁ u)⁻¹ • u
  have hu1 : form e₁ u' = 1 := by simp [u', map_smul, hu]
  have hu1' : form u' e₁ = 1 := by rw [hSymm.eq, hu1]
  refine ⟨u' - (form u' u' / 2) • e₁, by simp [hu1, h11], by simp [hu1', h11], ?_⟩
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hu1, hu1', h11, mul_one, mul_zero, sub_zero]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  field_simp [h2]; ring

private lemma isSuperSkewEnd_zero_of_basis {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {D : B →ₗ[K] B} (e : Module.Basis (Fin 2) K B)
    (hDhom : TauCeti.LinearMap.IsHomogeneous D ℬ ℬ 0)
    (h00 : form (D (e 0)) (e 0) = -form (e 0) (D (e 0)))
    (h01 : form (D (e 0)) (e 1) = -form (e 0) (D (e 1)))
    (h10 : form (D (e 1)) (e 0) = -form (e 1) (D (e 0)))
    (h11 : form (D (e 1)) (e 1) = -form (e 1) (D (e 1))) :
    IsSuperSkewEnd ℬ form 0 D := by
  refine isSuperSkewEnd_iff.mpr ⟨hDhom, fun _ u _ v ↦ ?_⟩
  simp only [koszulSign_zero_left, one_smul]
  conv_lhs => rw [basis_two_decomp e u, basis_two_decomp e v]
  conv_rhs => rw [basis_two_decomp e u, basis_two_decomp e v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h00, h01, h10, h11]
  ring

private lemma isEvenAdmissible_zero_of_fields {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hD : IsSuperSkewEnd ℬ form 0 D) (hξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 0)
    (hb₀ : b₀ ∈ ℬ 0) (hDξ : ∀ u, D (ξ u) = 0) (hξ2 : ξ.comp ξ = 0) (hξD : ξ.comp D = 0)
    (hξb : ξ b₀ = 0) : IsEvenAdmissible ℬ form 0 D ξ b₀ :=
  { skew_D := hD, hom_ξ := hξ, b₀_mem := hb₀
    ξ_mul := fun _ _ ↦ by simp, mul_ξ_left := fun _ _ ↦ rfl, mul_D_left := fun _ _ ↦ rfl
    mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp, D_mul := fun _ _ ↦ by simp
    D_comp_ξ := fun u ↦ by simpa using hDξ u, ξ_sq := hξ2, ξ_comp_D := hξD
    leftMul_b₀ := fun _ ↦ rfl, ξ_b₀ := hξb }

private lemma isOddAdmissibleEven_zero_of_fields {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {b₀ c₀ : B} (hb₀ : b₀ ∈ ℬ 0) (hc₀ : c₀ ∈ ℬ 0)
    (hbc : form b₀ c₀ = 0) (hbb : form b₀ b₀ = 0) :
    IsOddAdmissibleEven ℬ form 0 0 0 b₀ c₀ :=
  { skew_D := isSuperSkewEnd_iff.mpr
      ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _, fun _ _ _ _ ↦ by simp⟩
    hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _
    b₀_mem := hb₀, c₀_mem := hc₀, ξ_mul := fun _ _ ↦ rfl, mul_ξ_left := fun _ _ ↦ rfl
    mul_D_left := fun _ _ ↦ rfl, mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp
    D_mul := fun _ _ _ _ ↦ by simp, D_comp_ξ := fun _ _ _ ↦ by simp
    ξ_sq := rfl, form_ξ_ξ := fun _ _ ↦ by simp, ξ_comp_D := rfl, D_sq := rfl
    leftMul_b₀ := fun _ ↦ rfl, rightMul_c₀ := fun _ ↦ rfl, ξ_b₀ := rfl
    form_ξ_b₀ := fun _ ↦ by simp, D_b₀ := rfl, form_ξ_c₀ := fun _ ↦ by simp
    D_c₀ := rfl, form_b₀_c₀ := hbc, form_b₀_b₀ := hbb }

end Helpers

/-! ### Model `A_2^2(α)` and Proposition `\ref{Dim2}` -/

section ModelA2_2

variable {K : Type*} [Field K]

/-- Parity assignment `![0, 1]` for the 2-dimensional odd model `A_2^2(α)` with homogeneous basis
`![e₁, f₁]`. -/
def modelA2_2Par : Fin 2 → ZMod 2 := ![0, 1]
theorem modelA2_2Par_def : modelA2_2Par = ![0, 1] := by rfl
@[simp] theorem modelA2_2Par_zero : modelA2_2Par 0 = 0 := by rfl
@[simp] theorem modelA2_2Par_one : modelA2_2Par 1 = 1 := by rfl

/-- Odd Gram matrix `e₁^* ⊙ f₁^*` (`B 0 1 = B 1 0 = 1`) for `A_2^2(α)`. -/
def modelA2_2Matrix : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
theorem modelA2_2Matrix_def (i j : Fin 2) : modelA2_2Matrix (K := K) i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by rfl
@[simp] theorem modelA2_2Matrix_apply (i j : Fin 2) : modelA2_2Matrix (K := K) i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by rfl

/-- Structure constants for `A_2^2(α)`: `f₁ • f₁ = α e₁`. -/
def modelA2_2Const (α : K) (i j k : Fin 2) : K :=
  if i = 1 ∧ j = 1 ∧ k = 0 then α else 0
theorem modelA2_2Const_def (α : K) (i j k : Fin 2) : modelA2_2Const α i j k =
    if i = 1 ∧ j = 1 ∧ k = 0 then α else 0 := by rfl
@[simp] theorem modelA2_2Const_apply (α : K) (i j k : Fin 2) : modelA2_2Const α i j k =
    if i = 1 ∧ j = 1 ∧ k = 0 then α else 0 := by rfl

/-- Odd bilinear form `e₁^* ⊙ f₁^*` on `Fin 2 → K` for `A_2^2(α)`. -/
def modelA2_2Form : LinearMap.BilinForm K (Fin 2 → K) := coordForm modelA2_2Matrix
theorem modelA2_2Form_def : modelA2_2Form (K := K) = coordForm modelA2_2Matrix := by rfl
@[simp] theorem modelA2_2Form_apply (x y : Fin 2 → K) :
    modelA2_2Form x y = x 0 * y 1 + x 1 * y 0 := by
  simp [modelA2_2Form, coordForm_apply, Fin.sum_univ_two]

/-- Multiplication on `Fin 2 → K` for `A_2^2(α)`: `(x • y) 0 = α * (x 1 * y 1)`, `(x • y) 1 = 0`. -/
def modelA2_2Mul (α : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  coordMul (modelA2_2Const α)
theorem modelA2_2Mul_def (α : K) : modelA2_2Mul α = coordMul (modelA2_2Const α) := by rfl
@[simp] theorem modelA2_2Mul_apply (α : K) (x y : Fin 2 → K) (k : Fin 2) :
    modelA2_2Mul α x y k = if k = 0 then α * (x 1 * y 1) else 0 := by
  simp only [modelA2_2Mul, coordMul_apply, Fin.sum_univ_two, modelA2_2Const_apply]
  fin_cases k <;> simp; ring

private lemma modelA2_2Matrix_nd :
    ∀ x : Fin 2 → K, (∀ i, ∑ j, (modelA2_2Matrix (K := K)) i j * x j = 0) → x = 0 :=
  fun x hx ↦ funext fun k ↦ by
    have h0 := hx 0; have h1 := hx 1
    simp only [Fin.sum_univ_two, modelA2_2Matrix_apply] at h0 h1
    fin_cases k <;> [simpa using h1; simpa using h0]

/-- `A_2^2(α)` is an odd pseudo-Euclidean Novikov superalgebra for every `α : K`. -/
theorem isPseudoEuclideanNovikovSuper_modelA2_2 (α : K) :
    let _ := decompositionCoordGrading (K := K) modelA2_2Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) modelA2_2Par) 1
      modelA2_2Form (modelA2_2Mul α) := by
  intro _
  refine (isPseudoEuclideanNovikovSuper_iff _).mpr ⟨
    isPseudoEuclideanSuperspace_coordForm_of_matrix modelA2_2Par 1 modelA2_2Matrix
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) modelA2_2Matrix_nd,
    isNovikovSuper_coordMul_of_const modelA2_2Par (modelA2_2Const α)
      (fun i j k h ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [show (1 : ZMod 2) + 1 = 0 by decide] at h ⊢)
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_two, modelA2_2Const_apply]; fin_cases i <;> fin_cases j <;> simp)
      (fun i j _ _ ↦ by
        simp only [Fin.sum_univ_two, modelA2_2Const_apply]; fin_cases i <;> fin_cases j <;> simp),
    isLeftMulSkew_coordForm_coordMul_of_const modelA2_2Par modelA2_2Matrix (modelA2_2Const α)
      fun i j l ↦ by
        simp only [Fin.sum_univ_two, modelA2_2Const_apply, modelA2_2Matrix_apply]
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp⟩

/-- For `α ≠ 0`, `A • A` is degenerate in `A_2^2(α)`. -/
theorem prodSubmodule_degenerate_modelA2_2 {α : K} (hα : α ≠ 0) :
    prodSubmodule (modelA2_2Mul α) ⊓
      (modelA2_2Form (K := K)).orthogonal (prodSubmodule (modelA2_2Mul α)) ≠ ⊥ := by
  intro hbot
  have he_prod : Pi.single 0 (1 : K) ∈ prodSubmodule (modelA2_2Mul α) := by
    have hm := Submodule.smul_mem (prodSubmodule (modelA2_2Mul α)) α⁻¹
      (mul_mem_prodSubmodule (modelA2_2Mul α) (Pi.single 1 1) (Pi.single 1 1))
    convert hm using 1; ext k; fin_cases k <;> simp [inv_mul_cancel₀ hα]
  have he_orth : Pi.single 0 (1 : K) ∈
      (modelA2_2Form (K := K)).orthogonal (prodSubmodule (modelA2_2Mul α)) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro y hy
    have hy1 : y 1 = 0 := LinearMap.mem_ker.mp
      ((prodSubmodule_le_iff (U := LinearMap.ker (LinearMap.proj 1))).mpr (fun _ _ ↦ by simp) hy)
    simp [hy1]
  have hmem : Pi.single 0 (1 : K) ∈ (⊥ : Submodule K (Fin 2 → K)) := hbot ▸ ⟨he_prod, he_orth⟩
  exact one_ne_zero (congrFun ((Submodule.mem_bot K).mp hmem) 0)

end ModelA2_2

section PropDim2

variable {K A : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]

private lemma exists_hom_isotropic_of_deg {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {p : ZMod 2} {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 p B mul) (hdim : Module.finrank K A = 2)
    (hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥) :
    ∃ (p_e : ZMod 2) (e : A), e ≠ 0 ∧ e ∈ 𝒜 p_e ∧
      prodSubmodule mul = Submodule.span K ({e} : Set A) ∧
      (∀ x : A, mul e x = 0) ∧ (∀ x : A, mul x e = 0) ∧ B e e = 0 := by
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1
  have hgrP := isGradedSubmodule_prodSubmodule 𝒜 hhom
  have hgrI : IsGradedSubmodule 𝒜 (prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul)) :=
    fun i x hx ↦ ⟨hgrP i x hx.1, isGradedSubmodule_orthogonal hH hS hgrP i x hx.2⟩
  obtain ⟨x, hxI, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdeg
  obtain ⟨p_e, e, he_ne, he_hom, he_mem⟩ :
      ∃ (p_e : ZMod 2) (e : A), e ≠ 0 ∧ e ∈ 𝒜 p_e ∧
        e ∈ prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) := by
    by_cases h0 : proj 𝒜 0 x = 0
    · refine ⟨1, proj 𝒜 1 x, fun h1 ↦ hxne ?_, proj_mem 𝒜 1 x, hgrI 1 x hxI⟩
      rw [← proj_zero_add_proj_one 𝒜 x, h0, h1, add_zero]
    · exact ⟨0, proj 𝒜 0 x, h0, proj_mem 𝒜 0 x, hgrI 0 x hxI⟩
  have hmul_ne : mul ≠ 0 := fun h0 ↦ by
    have hbot : prodSubmodule mul = ⊥ :=
      le_bot_iff.mp (prodSubmodule_le_iff.mpr fun _ _ ↦ by simp [h0])
    exact he_ne ((Submodule.mem_bot K).mp (hbot ▸ he_mem.1))
  have hP_ne_top : prodSubmodule mul ≠ ⊤ := fun htop ↦ hmul_ne <| LinearMap.ext fun u ↦
    LinearMap.ext fun v ↦ hPEN.derived_and_prod_properties.1 u (htop.symm ▸ trivial) v
  have hP_lt : Module.finrank K (prodSubmodule mul) < 2 := by
    rw [← hdim, ← finrank_top K A]
    exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hP_ne_top)
  have hle : Submodule.span K ({e} : Set A) ≤ prodSubmodule mul :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_mem.1)
  have hspan_dim : Module.finrank K (Submodule.span K ({e} : Set A)) = 1 :=
    finrank_span_singleton he_ne
  exact ⟨p_e, e, he_ne, he_hom,
    (Submodule.eq_of_le_of_finrank_eq hle (by have := Submodule.finrank_mono hle; omega)).symm,
    fun u ↦ hPEN.derived_and_prod_properties.1 e he_mem.1 u,
    (mem_rightNormalizer_iff_forall_mul_eq_zero 𝒜 hhom).mp
      (orthogonal_prodSubmodule_eq_rightNormalizer hPE hhom hSkew ▸ he_mem.2),
    he_mem.2 e he_mem.1⟩

/-- Proposition `\ref{Dim2}`(i) (L3528): there is no 2-dimensional even pseudo-Euclidean Novikov
superalgebra whose square `A • A` is degenerate. -/
theorem prop_dim2_even_not_degenerate {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 2) :
    prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) = ⊥ := by
  by_contra hdeg
  obtain ⟨hPE, hNov, hSkew⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1
  obtain ⟨_, e, he_ne, _, hP_eq, heL, heR, hBee⟩ := exists_hom_isotropic_of_deg hPEN hdim hdeg
  have hsplit := finrank_grading_split 𝒜; rw [hdim] at hsplit
  rcases hPE.even_finrank_odd_part with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have hpure0 : ∀ x : A, x ∈ 𝒜 0 :=
      mem_grading_of_finrank_other_zero 0 1 (by decide) (by omega)
    obtain ⟨u, hu⟩ : ∃ u : A, B e u ≠ 0 := by
      by_contra h; push Not at h; exact he_ne (hnd.1 e h)
    let d : A := (B e u)⁻¹ • u
    have hBed : B e d = 1 := by simp [d, map_smul, hu]
    obtain ⟨α, hdd⟩ := Submodule.mem_span_singleton.mp (hP_eq ▸ mul_mem_prodSubmodule mul d d)
    have hsk := (isLeftMulSkew_iff 𝒜).mp hSkew 0 0 d d (hpure0 d) (hpure0 d) d
    have hsy := (isSuperSymmForm_iff.mp hS) 0 0 (mul d d) d (hpure0 _) (hpure0 d)
    rw [koszulSign_zero_left, one_smul] at hsk hsy
    have hBdd : B (mul d d) d = 0 := eq_zero_of_eq_neg_dim2 (by rw [hsy] at hsk; exact hsk)
    have hdd0 : mul d d = 0 := by
      have hα0 : α = 0 := by simpa [← hdd, hBed] using hBdd
      rw [← hdd, hα0, zero_smul]
    have hli : LinearIndependent K ![e, d] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h1 := congrArg (B e) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        smul_eq_mul, hBee, hBed, map_zero, mul_zero, mul_one, zero_add] at h1
      fin_cases i
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1, zero_smul,
          add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right he_ne
      · exact h1
    let bas := basisPairOfLinIndep hdim hli
    have hmul0 : mul = 0 :=
      linearMap_ext_basis_two bas
        (linearMap_ext_basis_two bas (by simp [bas, basisPairOfLinIndep_zero, heL])
          (by simp [bas, basisPairOfLinIndep_zero, heL]))
        (linearMap_ext_basis_two bas (by simp [bas, basisPairOfLinIndep_zero, heR])
          (by simp [bas, basisPairOfLinIndep_one, hdd0]))
    have hbot : prodSubmodule mul = ⊥ :=
      le_bot_iff.mp (prodSubmodule_le_iff.mpr fun _ _ ↦ by simp [hmul0])
    exact he_ne ((Submodule.mem_bot K).mp (hbot ▸ (hP_eq.symm ▸ Submodule.subset_span rfl)))
  · have hpure1 : ∀ x : A, x ∈ 𝒜 1 :=
      mem_grading_of_finrank_other_zero 1 0 (by decide) (by omega)
    have hmul0 : mul = 0 := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦
      eq_zero_of_mem_other_pure 1 0 (by decide) hpure1
        (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hhom (hpure1 u) (hpure1 v))
    have hbot : prodSubmodule mul = ⊥ :=
      le_bot_iff.mp (prodSubmodule_le_iff.mpr fun _ _ ↦ by simp [hmul0])
    exact he_ne ((Submodule.mem_bot K).mp (hbot ▸ (hP_eq.symm ▸ Submodule.subset_span rfl)))

/-- Corollary of Proposition `\ref{Dim2}`(i) and Proposition `\ref{de-23}`(1): every 2-dimensional
even pseudo-Euclidean Novikov superalgebra has trivial multiplication (`mul = 0`). -/
theorem mul_eq_zero_of_even_finrank_two {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul) (hdim : Module.finrank K A = 2) :
    mul = 0 := by
  obtain ⟨hPE, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, _⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  exact prop_de_23_dim2 hPEN hdim <|
    (restrict_nondegenerate_iff_disjoint_orthogonal hH hS
      (isGradedSubmodule_prodSubmodule 𝒜 hNov.isLieAdmissibleSuper.1)).mpr
      (disjoint_iff.mpr (prop_dim2_even_not_degenerate hPEN hdim))

/-- Proposition `\ref{Dim2}`(ii) (L3529): every 2-dimensional odd pseudo-Euclidean Novikov
superalgebra with degenerate `A • A` is isomorphic to `A_2^2(α)` for some `α ≠ 0`. -/
theorem prop_dim2_odd_degenerate {𝒜 : ZMod 2 → Submodule K A} [DirectSum.Decomposition 𝒜]
    {B : LinearMap.BilinForm K A} {mul : A →ₗ[K] A →ₗ[K] A}
    (hPEN : IsPseudoEuclideanNovikovSuper 𝒜 1 B mul) (hdim : Module.finrank K A = 2)
    (hdeg : prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ≠ ⊥) :
    ∃ α : K, α ≠ 0 ∧ Nonempty (PseudoEuclideanIso 𝒜 (coordGrading modelA2_2Par)
      mul (modelA2_2Mul α) B modelA2_2Form) := by
  obtain ⟨hPE, hNov, _⟩ := (isPseudoEuclideanNovikovSuper_iff 𝒜).mp hPEN
  obtain ⟨hH, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hhom := hNov.isLieAdmissibleSuper.1
  obtain ⟨p_e, e, he_ne, he_hom, hP_eq, heL, heR, _⟩ := exists_hom_isotropic_of_deg hPEN hdim hdeg
  have hsplit := finrank_grading_split 𝒜
  rw [hdim, ← hPE.finrank_even_eq_finrank_odd] at hsplit
  have he0 : e ∈ 𝒜 0 := by
    rcases eq_zero_or_eq_one p_e with rfl | rfl
    · exact he_hom
    · exfalso
      obtain ⟨⟨d, hd_mem⟩, hd_ne⟩ :=
        Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank K ↥(𝒜 0) by omega)
      have hdd_1 : mul d d ∈ 𝒜 1 := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hP_eq ▸ mul_mem_prodSubmodule mul d d)
        rw [← hc]; exact Submodule.smul_mem _ _ he_hom
      have hdd0 : mul d d = 0 := (Submodule.mem_bot K).mp <|
        Superalgebra.inf_eq_bot 𝒜 ▸ ⟨by simpa using hhom hd_mem hd_mem, hdd_1⟩
      have hli : LinearIndependent K ![d, e] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have hmem : c 0 • d ∈ 𝒜 0 ⊓ 𝒜 1 :=
          ⟨Submodule.smul_mem _ _ hd_mem,
           by have heq : c 0 • d = -(c 1 • e) :=
                eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_two] using hc)
              rw [heq]; exact neg_mem (Submodule.smul_mem _ _ he_hom)⟩
        rw [Superalgebra.inf_eq_bot 𝒜, Submodule.mem_bot] at hmem
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hmem).resolve_right (fun h ↦ hd_ne (Subtype.ext h))
        fin_cases i
        · exact hc0
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, zero_smul,
            zero_add] at hc
          exact (smul_eq_zero.mp hc).resolve_right he_ne
      let bas := basisPairOfLinIndep hdim hli
      have hmul0 : mul = 0 :=
        linearMap_ext_basis_two bas
          (linearMap_ext_basis_two bas (by simp [bas, basisPairOfLinIndep_zero, hdd0])
            (by simp [bas, basisPairOfLinIndep_one, heR]))
          (linearMap_ext_basis_two bas (by simp [bas, basisPairOfLinIndep_one, heL])
            (by simp [bas, basisPairOfLinIndep_one, heL]))
      have hbot : prodSubmodule mul = ⊥ :=
        le_bot_iff.mp (prodSubmodule_le_iff.mpr fun _ _ ↦ by simp [hmul0])
      exact he_ne ((Submodule.mem_bot K).mp (hbot ▸ (hP_eq.symm ▸ Submodule.subset_span rfl)))
  obtain ⟨f, hf_mem, hf_ne⟩ : ∃ f ∈ 𝒜 1, B e f ≠ 0 := by
    by_contra h; push Not at h
    exact he_ne (hnd.1 e fun y ↦ by
      rw [← proj_zero_add_proj_one 𝒜 y, map_add,
        (isHomogeneousForm_iff.mp hH) 0 0 e _ he0 (proj_mem 𝒜 0 y) (by decide), zero_add]
      exact h _ (proj_mem 𝒜 1 y))
  let f₁ : A := (B e f)⁻¹ • f
  have hf₁_mem : f₁ ∈ 𝒜 1 := Submodule.smul_mem _ _ hf_mem
  have h12 : B e f₁ = 1 := by simp [f₁, map_smul, hf_ne]
  have h21 : B f₁ e = 1 := by
    rw [(isSuperSymmForm_iff.mp hS) 0 1 e f₁ he0 hf₁_mem, koszulSign_zero_left, one_smul, h12]
  have h11 : B e e = 0 := (isHomogeneousForm_iff.mp hH) 0 0 e e he0 he0 (by decide)
  have h22 : B f₁ f₁ = 0 := (isHomogeneousForm_iff.mp hH) 1 1 f₁ f₁ hf₁_mem hf₁_mem (by decide)
  obtain ⟨α, hff⟩ := Submodule.mem_span_singleton.mp (hP_eq ▸ mul_mem_prodSubmodule mul f₁ f₁)
  let v : Fin 2 → A := ![e, f₁]
  have hgram : ∀ i j, B (v i) (v j) = modelA2_2Matrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [v, h11, h12, h21, h22]
  let bas := basisOfGramNondegenerate B v modelA2_2Matrix hdim hgram modelA2_2Matrix_nd
  have hα_nz : α ≠ 0 := fun h0 ↦ by
    have hff0 : mul f₁ f₁ = 0 := by rw [← hff, h0, zero_smul]
    have hmul0 : mul = 0 :=
      linearMap_ext_basis_two bas
        (linearMap_ext_basis_two bas (by simp [bas, v, heL]) (by simp [bas, v, heL]))
        (linearMap_ext_basis_two bas (by simp [bas, v, heR]) (by simp [bas, v, hff0]))
    have hbot : prodSubmodule mul = ⊥ :=
      le_bot_iff.mp (prodSubmodule_le_iff.mpr fun _ _ ↦ by simp [hmul0])
    exact he_ne ((Submodule.mem_bot K).mp (hbot ▸ (hP_eq.symm ▸ Submodule.subset_span rfl)))
  exact ⟨α, hα_nz, ⟨pseudoEuclideanIso_of_basis modelA2_2Par (modelA2_2Const α) modelA2_2Matrix bas
    (fun k ↦ by fin_cases k <;> simp [bas, v, he0, hf₁_mem])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [bas, v, heL, heR, ← hff])
    (fun i j ↦ by simp [bas, hgram])⟩⟩

end PropDim2

/-! ### Repaired Proposition `\ref{solutioneven}` (2-dimensional trivial even superspace) -/

section PropSolutionEven

variable {K B : Type*} [Field K] [CharZero K] [AddCommGroup B] [Module K B] [FiniteDimensional K B]

private lemma solutioneven_even_pure_even_xi_zero [IsAlgClosed K] {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {D : B →ₗ[K] B} {b₀ : B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 0 form) (hdim : Module.finrank K B = 2)
    (hpure : ∀ x : B, x ∈ ℬ 0) (hAdm : IsEvenAdmissible ℬ form 0 D 0 b₀) :
    ∃ e : Module.Basis (Fin 2) K B,
      e 0 ∈ ℬ 0 ∧ e 1 ∈ ℬ 0 ∧
      ∃ a α β eps : K, (eps = 1 ∨ eps = -1) ∧
        D (e 0) = -(eps * a) • e 1 ∧ D (e 1) = a • e 0 ∧ b₀ = α • e 0 + β • e 1 ∧
        form (e 0) (e 0) = 1 ∧ form (e 1) (e 1) = eps ∧
        form (e 0) (e 1) = 0 ∧ form (e 1) (e 0) = 0 := by
  obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hSymm : form.IsSymm := ⟨fun x y ↦ by
    simpa using ((isSuperSymmForm_iff.mp hS) 0 0 x y (hpure x) (hpure y)).symm⟩
  obtain ⟨e, h00, h11, h01, h10⟩ := exists_orthonormal_basis_two hSymm hnd hdim
  have hDsk := (isSuperSkewEnd_iff.mp hAdm.skew_D).2
  set d₀₀ := e.equivFun (D (e 0)) 0; set d₁₀ := e.equivFun (D (e 0)) 1
  set d₀₁ := e.equivFun (D (e 1)) 0; set d₁₁ := e.equivFun (D (e 1)) 1
  have hD0 : D (e 0) = d₀₀ • e 0 + d₁₀ • e 1 := basis_two_decomp e (D (e 0))
  have hD1 : D (e 1) = d₀₁ • e 0 + d₁₁ • e 1 := basis_two_decomp e (D (e 1))
  have hc00 : d₀₀ = 0 := eq_zero_of_eq_neg_dim2 <| by
    have h := hDsk 0 (e 0) (hpure _) (e 0); rw [koszulSign_zero_left, one_smul, hD0] at h
    simpa [h00, h01, h10] using h
  have hc11 : d₁₁ = 0 := eq_zero_of_eq_neg_dim2 <| by
    have h := hDsk 0 (e 1) (hpure _) (e 1); rw [koszulSign_zero_left, one_smul, hD1] at h
    simpa [h11, h01, h10] using h
  have hc10 : d₁₀ = -d₀₁ := by
    have h := hDsk 0 (e 0) (hpure _) (e 1); rw [koszulSign_zero_left, one_smul, hD0, hD1] at h
    simpa [h00, h11, h01, h10] using h
  exact ⟨e, hpure _, hpure _, d₀₁, e.equivFun b₀ 0, e.equivFun b₀ 1, 1, Or.inl rfl,
    by rw [hD0, hc00, hc10]; simp, by rw [hD1, hc11]; simp, basis_two_decomp e b₀,
    h00, h11, h01, h10⟩

private lemma solutioneven_even_pure_even_xi_ne [IsAlgClosed K] {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 0 form) (hdim : Module.finrank K B = 2)
    (hpure : ∀ x : B, x ∈ ℬ 0) (hAdm : IsEvenAdmissible ℬ form 0 D ξ b₀) (hξ_ne : ξ ≠ 0) :
    ∃ e : Module.Basis (Fin 2) K B,
      e 0 ∈ ℬ 0 ∧ e 1 ∈ ℬ 0 ∧
      ∃ a α : K, a ≠ 0 ∧ ξ (e 0) = 0 ∧ ξ (e 1) = a • e 0 ∧ D = 0 ∧ b₀ = α • e 0 ∧
        ((form (e 0) (e 0) = 1 ∧ form (e 1) (e 1) = 1 ∧
            form (e 0) (e 1) = 0 ∧ form (e 1) (e 0) = 0) ∨
         (form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
            form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = 1)) := by
  obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hSymm : form.IsSymm := ⟨fun x y ↦ by
    simpa using ((isSuperSymmForm_iff.mp hS) 0 0 x y (hpure x) (hpure y)).symm⟩
  have hξ2 : ∀ x, ξ (ξ x) = 0 := fun x ↦ LinearMap.congr_fun hAdm.ξ_sq x
  have hDξ : ∀ x, D (ξ x) = 0 := fun x ↦ by simpa using hAdm.D_comp_ξ x
  obtain ⟨v, hv⟩ : ∃ v : B, ξ v ≠ 0 := by
    by_contra h; push Not at h; exact hξ_ne (LinearMap.ext h)
  set e₁' : B := ξ v
  have hDsk := (isSuperSkewEnd_iff.mp hAdm.skew_D).2
  by_cases hsq : form e₁' e₁' = 0
  · obtain ⟨e₂, h12, h21, h22⟩ := exists_hyperbolic_partner hSymm hnd hv hsq
    let e := basisPairOfLinIndep hdim (linearIndependent_of_gram_offdiag hsq h22 h12 (Or.inl h21))
    have he0 : e 0 = e₁' := basisPairOfLinIndep_zero hdim _
    have he1 : e 1 = e₂ := basisPairOfLinIndep_one hdim _
    have hξe0 : ξ (e 0) = 0 := by rw [he0]; exact hξ2 v
    set a := e.equivFun (ξ (e 1)) 0; set a₁ := e.equivFun (ξ (e 1)) 1
    have hξ1d : ξ (e 1) = a • e 0 + a₁ • e 1 := basis_two_decomp e (ξ (e 1))
    have ha1 : a₁ = 0 := by
      have h0 : ξ (ξ (e 1)) = 0 := hξ2 (e 1)
      rw [hξ1d, map_add, map_smul, map_smul, hξe0, smul_zero, zero_add] at h0
      exact (smul_eq_zero.mp h0).resolve_right (fun hz ↦ hξ_ne (linearMap_ext_basis_two e hξe0 hz))
    have hξe1 : ξ (e 1) = a • e 0 := by rw [hξ1d, ha1]; simp
    have ha_ne : a ≠ 0 := fun ha0 ↦ hξ_ne
      (linearMap_ext_basis_two e hξe0 (by rw [hξe1, ha0, zero_smul]; rfl))
    have hDe0 : D (e 0) = 0 := by rw [he0]; exact hDξ v
    set d₀ := e.equivFun (D (e 1)) 0; set d₁ := e.equivFun (D (e 1)) 1
    have hD1d : D (e 1) = d₀ • e 0 + d₁ • e 1 := basis_two_decomp e (D (e 1))
    have hd0 : d₀ = 0 := eq_zero_of_eq_neg_dim2 <| by
      have h := hDsk 0 (e 1) (hpure _) (e 1)
      rw [koszulSign_zero_left, one_smul, hD1d] at h
      simpa [he0, he1, hsq, h12, h21, h22] using h
    have hd1 : d₁ = 0 := by
      have h := hDsk 0 (e 0) (hpure _) (e 1)
      rw [koszulSign_zero_left, one_smul, hDe0, hD1d] at h
      simpa [he0, he1, hsq, h12, h21, h22] using h.symm
    have hD0 : D = 0 := linearMap_ext_basis_two e hDe0 (by rw [hD1d, hd0, hd1]; simp)
    set b₀0 := e.equivFun b₀ 0; set b₀1 := e.equivFun b₀ 1
    have hb₀d : b₀ = b₀0 • e 0 + b₀1 • e 1 := basis_two_decomp e b₀
    have hb1 : b₀1 = 0 := by
      have hb := hAdm.ξ_b₀
      rw [hb₀d, map_add, map_smul, map_smul, hξe0, hξe1, smul_zero, zero_add, smul_smul] at hb
      exact (mul_eq_zero.mp ((smul_eq_zero.mp hb).resolve_right (e.ne_zero 0))).resolve_right ha_ne
    exact ⟨e, hpure _, hpure _, a, b₀0, ha_ne, hξe0, hξe1, hD0,
      by rw [hb₀d, hb1, zero_smul, add_zero],
      Or.inr ⟨by rw [he0]; exact hsq, by rw [he1]; exact h22,
        by rw [he0, he1]; exact h12, by rw [he0, he1]; exact h21⟩⟩
  · obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq (form e₁' e₁')).mp (IsAlgClosed.isSquare _)
    have hr_nz : r ≠ 0 := fun h0 ↦ hsq (by rw [hr, h0, sq, mul_zero])
    let e₁ : B := r⁻¹ • e₁'
    have h11 : form e₁ e₁ = 1 := by
      simp only [e₁, map_smul, LinearMap.smul_apply, smul_eq_mul]; rw [hr, sq]; field_simp [hr_nz]
    let w : B := v - form e₁ v • e₁
    have h1w : form e₁ w = 0 := by simp [w, h11]
    have hw1 : form w e₁ = 0 := by rw [hSymm.eq, h1w]
    have hξe₁ : ξ e₁ = 0 := by simp [e₁, e₁', hξ2 v]
    have hξw : ξ w = r • e₁ := by
      simp only [w, e₁, map_sub, map_smul, e₁', hξ2 v, smul_zero, sub_zero, smul_smul]
      rw [mul_inv_cancel₀ hr_nz, one_smul]
    have hw_ne : w ≠ 0 := fun h0 ↦
      (smul_eq_zero.mp (by rw [← hξw, h0, map_zero])).elim hr_nz
        (fun he ↦ zero_ne_one (α := K) (by simpa [he] using h11.symm))
    have hww_ne : form w w ≠ 0 := fun hww ↦ hw_ne <| hnd.1 w fun y ↦ by
      have hli_w : LinearIndependent K ![e₁, w] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have h1 := congrArg (form e₁) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          smul_eq_mul, h11, h1w, map_zero, mul_one, mul_zero, add_zero] at h1
        fin_cases i
        · exact h1
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1, zero_smul,
            zero_add] at hc
          exact (smul_eq_zero.mp hc).resolve_right hw_ne
      let bw := basisPairOfLinIndep hdim hli_w
      rw [basis_two_decomp bw y, map_add, map_smul, map_smul, basisPairOfLinIndep_zero,
        basisPairOfLinIndep_one, hw1, hww, smul_zero, smul_zero, add_zero]
    obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq (form w w)).mp (IsAlgClosed.isSquare _)
    have hs_nz : s ≠ 0 := fun h0 ↦ hww_ne (by rw [hs, h0, sq, mul_zero])
    let e₂ : B := s⁻¹ • w
    have h22 : form e₂ e₂ = 1 := by
      simp only [e₂, map_smul, LinearMap.smul_apply, smul_eq_mul]; rw [hs, sq]; field_simp [hs_nz]
    have h12 : form e₁ e₂ = 0 := by simp [e₂, h1w]
    have h21 : form e₂ e₁ = 0 := by simp [e₂, hw1]
    let e := basisPairOfLinIndep hdim
      (linearIndependent_of_gram_diag one_ne_zero one_ne_zero h11 h22 h12 h21)
    have he0 : e 0 = e₁ := basisPairOfLinIndep_zero hdim _
    have he1 : e 1 = e₂ := basisPairOfLinIndep_one hdim _
    have hξe0 : ξ (e 0) = 0 := by rw [he0]; exact hξe₁
    have hξe1 : ξ (e 1) = (s⁻¹ * r) • e 0 := by rw [he1, he0]; simp [e₂, hξw, smul_smul]
    have ha_ne : s⁻¹ * r ≠ 0 := mul_ne_zero (inv_ne_zero hs_nz) hr_nz
    have hDe0 : D (e 0) = 0 := by rw [he0]; simp [e₁, e₁', hDξ v]
    set d₀ := e.equivFun (D (e 1)) 0; set d₁ := e.equivFun (D (e 1)) 1
    have hD1d : D (e 1) = d₀ • e 0 + d₁ • e 1 := basis_two_decomp e (D (e 1))
    have hd1 : d₁ = 0 := eq_zero_of_eq_neg_dim2 <| by
      have h := hDsk 0 (e 1) (hpure _) (e 1); rw [koszulSign_zero_left, one_smul, hD1d] at h
      simpa [he0, he1, h11, h22, h12, h21] using h
    have hd0 : d₀ = 0 := by
      have h := hDsk 0 (e 0) (hpure _) (e 1); rw [koszulSign_zero_left, one_smul, hDe0, hD1d] at h
      simpa [he0, he1, h11, h22, h12, h21] using h.symm
    have hD0 : D = 0 := linearMap_ext_basis_two e hDe0 (by rw [hD1d, hd0, hd1]; simp)
    set b₀0 := e.equivFun b₀ 0; set b₀1 := e.equivFun b₀ 1
    have hb₀d : b₀ = b₀0 • e 0 + b₀1 • e 1 := basis_two_decomp e b₀
    have hb1 : b₀1 = 0 := by
      have hb := hAdm.ξ_b₀
      rw [hb₀d, map_add, map_smul, map_smul, hξe0, hξe1, smul_zero, zero_add, smul_smul] at hb
      exact (mul_eq_zero.mp ((smul_eq_zero.mp hb).resolve_right (e.ne_zero 0))).resolve_right ha_ne
    exact ⟨e, hpure _, hpure _, s⁻¹ * r, b₀0, ha_ne, hξe0, hξe1, hD0,
      by rw [hb₀d, hb1, zero_smul, add_zero],
      Or.inl ⟨by rw [he0]; exact h11, by rw [he1]; exact h22,
        by rw [he0, he1]; exact h12, by rw [he0, he1]; exact h21⟩⟩

private lemma basis_of_nilp_symplectic {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {f : B →ₗ[K] B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 0 form) (hdim : Module.finrank K B = 2)
    (hpure : ∀ x : B, x ∈ ℬ 1) (hf_ne : f ≠ 0) (hf2 : ∀ x, f (f x) = 0) :
    ∃ e : Module.Basis (Fin 2) K B, ∃ (a : K) (v : B), a ≠ 0 ∧ e 0 = f v ∧
      form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
      form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = -1 ∧ f (e 0) = 0 ∧ f (e 1) = a • e 0 := by
  obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hAlt : form.IsAlt := fun x ↦ eq_zero_of_eq_neg_dim2 <| by
    simpa [koszulSign_one_one] using (isSuperSymmForm_iff.mp hS) 1 1 x x (hpure x) (hpure x)
  obtain ⟨v, hv⟩ : ∃ v : B, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf_ne (LinearMap.ext h)
  let e₁ := f v
  have hli : LinearIndependent K ![e₁, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hfc := congrArg f hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      e₁, hf2 v, smul_zero, zero_add, map_zero] at hfc
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hfc).resolve_right hv
    fin_cases i
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc1, zero_smul,
        add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv
    · exact hc1
  have hfne : form e₁ v ≠ 0 := fun h0 ↦ hv <| hnd.1 e₁ fun y ↦ by
    let bv := basisPairOfLinIndep hdim hli
    rw [basis_two_decomp bv y, map_add, map_smul, map_smul, basisPairOfLinIndep_zero,
      basisPairOfLinIndep_one, hAlt e₁, h0, smul_zero, smul_zero, add_zero]
  let e₂ := (form e₁ v)⁻¹ • v
  have h12 : form e₁ e₂ = 1 := by simp [e₂, hfne]
  have h21 : form e₂ e₁ = -1 := by
    simpa [h12] using (isSuperSymmForm_iff.mp hS) 1 1 e₁ e₂ (hpure e₁) (hpure e₂)
  let e := basisPairOfLinIndep hdim
    (linearIndependent_of_gram_offdiag (hAlt e₁) (hAlt e₂) h12 (Or.inr h21))
  exact ⟨e, (form e₁ v)⁻¹, v, inv_ne_zero hfne, basisPairOfLinIndep_zero hdim _,
    by rw [basisPairOfLinIndep_zero]; exact hAlt e₁, by rw [basisPairOfLinIndep_one]; exact hAlt e₂,
    by rw [basisPairOfLinIndep_zero, basisPairOfLinIndep_one]; exact h12,
    by rw [basisPairOfLinIndep_zero, basisPairOfLinIndep_one]; exact h21,
    by rw [basisPairOfLinIndep_zero]; exact hf2 v,
    by simp [e, basisPairOfLinIndep_zero, basisPairOfLinIndep_one, e₂, e₁]⟩

private lemma solutioneven_even_pure_odd_xi_zero [IsAlgClosed K] {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {D : B →ₗ[K] B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 0 form) (hdim : Module.finrank K B = 2)
    (hpure : ∀ x : B, x ∈ ℬ 1) (hD : IsSuperSkewEnd ℬ form 0 D) :
    ∃ e : Module.Basis (Fin 2) K B,
      e 0 ∈ ℬ 1 ∧ e 1 ∈ ℬ 1 ∧
      form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
      form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = -1 ∧
      ((∃ a : K, D (e 0) = a • e 0 ∧ D (e 1) = (-a) • e 1) ∨
       (∃ b : K, b ≠ 0 ∧ D (e 0) = 0 ∧ D (e 1) = b • e 0)) := by
  obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
  have hAlt : form.IsAlt := fun x ↦ eq_zero_of_eq_neg_dim2 <| by
    simpa [koszulSign_one_one] using (isSuperSymmForm_iff.mp hS) 1 1 x x (hpure x) (hpure x)
  obtain ⟨v₁, v₂, hli_v, hv12, hv21, hv11, hv22⟩ :=
    exists_symplectic_pair_of_finrank_two hdim hAlt hnd
  let v := basisPairOfLinIndep hdim hli_v
  have hv0 : v 0 = v₁ := basisPairOfLinIndep_zero hdim hli_v
  have hv1 : v 1 = v₂ := basisPairOfLinIndep_one hdim hli_v
  set c₁₁ : K := v.equivFun (D v₁) 0; set c₂₁ : K := v.equivFun (D v₁) 1
  set c₁₂ : K := v.equivFun (D v₂) 0; set c₂₂ : K := v.equivFun (D v₂) 1
  have hDv₁ : D v₁ = c₁₁ • v₁ + c₂₁ • v₂ := by
    simpa only [hv0, hv1] using basis_two_decomp v (D v₁)
  have hDv₂ : D v₂ = c₁₂ • v₁ + c₂₂ • v₂ := by
    simpa only [hv0, hv1] using basis_two_decomp v (D v₂)
  have hc22 : c₂₂ = -c₁₁ := by
    have hsk := (isSuperSkewEnd_iff.mp hD).2 1 v₁ (hpure v₁) v₂
    rw [koszulSign_zero_left, one_smul, hDv₁, hDv₂] at hsk
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hv11, hv12, hv22, mul_one, mul_zero, add_zero, zero_add] at hsk
    linear_combination hsk
  obtain ⟨a, ha⟩ := (isSquare_iff_exists_sq (c₁₁ * c₁₁ + c₁₂ * c₂₁)).mp (IsAlgClosed.isSquare _)
  have mkDiag : ∀ {u₁ u₂ : B} {s : K}, s ≠ 0 → form u₁ u₂ = s →
      D u₁ = a • u₁ → D u₂ = (-a) • u₂ →
      ∃ e : Module.Basis (Fin 2) K B,
        e 0 ∈ ℬ 1 ∧ e 1 ∈ ℬ 1 ∧ form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
        form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = -1 ∧
        ((∃ a' : K, D (e 0) = a' • e 0 ∧ D (e 1) = (-a') • e 1) ∨
         (∃ b : K, b ≠ 0 ∧ D (e 0) = 0 ∧ D (e 1) = b • e 0)) := by
    intro u₁ u₂ s hs h12 hDu₁ hDu₂
    let e₂ := s⁻¹ • u₂
    have he12 : form u₁ e₂ = 1 := by simp [e₂, h12, hs]
    have he21 : form e₂ u₁ = -1 := by
      simpa [he12] using (isSuperSymmForm_iff.mp hS) 1 1 u₁ e₂ (hpure u₁) (hpure e₂)
    let e := basisPairOfLinIndep hdim
      (linearIndependent_of_gram_offdiag (hAlt u₁) (hAlt e₂) he12 (Or.inr he21))
    exact ⟨e, hpure _, hpure _, by rw [basisPairOfLinIndep_zero]; exact hAlt u₁,
      by rw [basisPairOfLinIndep_one]; exact hAlt e₂,
      by rw [basisPairOfLinIndep_zero, basisPairOfLinIndep_one]; exact he12,
      by rw [basisPairOfLinIndep_zero, basisPairOfLinIndep_one]; exact he21,
      Or.inl ⟨a, by simp [e, basisPairOfLinIndep_zero, hDu₁], by
        simp only [e, basisPairOfLinIndep_one, e₂, map_smul, hDu₂, smul_comm s⁻¹]⟩⟩
  by_cases ha0 : a = 0
  · have hdet : c₁₁ * c₁₁ + c₁₂ * c₂₁ = 0 := by rw [ha, ha0, sq, mul_zero]
    by_cases hD0 : D = 0
    · exact ⟨v, hpure _, hpure _, by rw [hv0]; exact hv11, by rw [hv1]; exact hv22,
        by rw [hv0, hv1]; exact hv12, by rw [hv0, hv1]; exact hv21,
        Or.inl ⟨0, by simp [hD0], by simp [hD0]⟩⟩
    · have hD2 : ∀ x : B, D (D x) = 0 := fun x ↦ by
        rw [basis_two_decomp v x, hv0, hv1]; simp only [map_add, map_smul, hDv₁, hDv₂, hc22]
        have h1 : c₁₁ • (c₁₁ • v₁ + c₂₁ • v₂) + c₂₁ • (c₁₂ • v₁ + (-c₁₁) • v₂) = 0 := by
          rw [show c₁₁ • (c₁₁ • v₁ + c₂₁ • v₂) + c₂₁ • (c₁₂ • v₁ + (-c₁₁) • v₂) =
            (c₁₁ * c₁₁ + c₁₂ * c₂₁) • v₁ + (0 : K) • v₂ by module, hdet]; simp
        have h2 : c₁₂ • (c₁₁ • v₁ + c₂₁ • v₂) + (-c₁₁) • (c₁₂ • v₁ + (-c₁₁) • v₂) = 0 := by
          rw [show c₁₂ • (c₁₁ • v₁ + c₂₁ • v₂) + (-c₁₁) • (c₁₂ • v₁ + (-c₁₁) • v₂) =
            (0 : K) • v₁ + (c₁₁ * c₁₁ + c₁₂ * c₂₁) • v₂ by module, hdet]; simp
        rw [h1, h2, smul_zero, smul_zero, add_zero]
      obtain ⟨e, b, _, hb, _, hf00, hf11, hf01, hf10, hD0', hD1'⟩ :=
        basis_of_nilp_symplectic hPE hdim hpure hD0 hD2
      exact ⟨e, hpure _, hpure _, hf00, hf11, hf01, hf10, Or.inr ⟨b, hb, hD0', hD1'⟩⟩
  · by_cases hc12 : c₁₂ = 0
    · rcases mul_self_eq_mul_self_iff.mp
        (show c₁₁ * c₁₁ = a * a by rw [← sq a, ← ha, hc12, zero_mul, add_zero]) with hpos | hneg
      · refine mkDiag (u₁ := (2 * a) • v₁ + c₂₁ • v₂) (u₂ := v₂) (s := 2 * a)
          (mul_ne_zero two_ne_zero ha0) (by simp [hv12, hv22])
          (by simp only [map_add, map_smul, hDv₁, hDv₂, hc22, hc12, hpos]; module)
          (by simp only [hDv₂, hc12, hc22, hpos, zero_smul, zero_add])
      · refine mkDiag (u₁ := v₂) (u₂ := (-(2 * a)) • v₁ + c₂₁ • v₂) (s := 2 * a)
          (mul_ne_zero two_ne_zero ha0) (by simp [hv21, hv22])
          (by simp only [hDv₂, hc12, hc22, hneg, neg_neg, zero_smul, zero_add])
          (by simp only [map_add, map_smul, hDv₁, hDv₂, hc22, hc12, hneg]; module)
    · have hprod : c₁₂ * c₂₁ = a * a - c₁₁ * c₁₁ := by rw [sq] at ha; linear_combination ha
      refine mkDiag (u₁ := c₁₂ • v₁ + (a - c₁₁) • v₂) (u₂ := c₁₂ • v₁ + (-a - c₁₁) • v₂)
        (s := -(2 * a * c₁₂))
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero ha0) hc12))
        (by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hv11, hv12, hv21, hv22]; ring)
        (by simp only [map_add, map_smul, hDv₁, hDv₂, hc22]
            calc c₁₂ • (c₁₁ • v₁ + c₂₁ • v₂) + (a - c₁₁) • (c₁₂ • v₁ + (-c₁₁) • v₂)
                = (a * c₁₂) • v₁ + (c₁₂ * c₂₁ + (a - c₁₁) * (-c₁₁)) • v₂ := by module
              _ = (a * c₁₂) • v₁ + (a * (a - c₁₁)) • v₂ := by rw [hprod]; congr 2; ring
              _ = a • (c₁₂ • v₁ + (a - c₁₁) • v₂) := by module)
        (by simp only [map_add, map_smul, hDv₁, hDv₂, hc22]
            calc c₁₂ • (c₁₁ • v₁ + c₂₁ • v₂) + (-a - c₁₁) • (c₁₂ • v₁ + (-c₁₁) • v₂)
                = (-a * c₁₂) • v₁ + (c₁₂ * c₂₁ + (-a - c₁₁) * (-c₁₁)) • v₂ := by module
              _ = (-a * c₁₂) • v₁ + (-a * (-a - c₁₁)) • v₂ := by rw [hprod]; congr 2; ring
              _ = (-a) • (c₁₂ • v₁ + (-a - c₁₁) • v₂) := by module)

private lemma solutioneven_even_pure_odd_xi_ne {ℬ : ZMod 2 → Submodule K B}
    {form : LinearMap.BilinForm K B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 0 form) (hdim : Module.finrank K B = 2)
    (hpure : ∀ x : B, x ∈ ℬ 1) (hAdm : IsEvenAdmissible ℬ form 0 D ξ b₀) (hξ_ne : ξ ≠ 0) :
    ∃ e : Module.Basis (Fin 2) K B,
      e 0 ∈ ℬ 1 ∧ e 1 ∈ ℬ 1 ∧
      form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
      form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = -1 ∧
      ∃ a b : K, a ≠ 0 ∧ ξ (e 0) = 0 ∧ ξ (e 1) = a • e 0 ∧
        D (e 0) = 0 ∧ D (e 1) = b • e 0 := by
  obtain ⟨e, a, v, ha, he0, hf00, hf11, hf01, hf10, hξ0, hξ1⟩ :=
    basis_of_nilp_symplectic hPE hdim hpure hξ_ne (fun x ↦ LinearMap.congr_fun hAdm.ξ_sq x)
  have hDe0 : D (e 0) = 0 := by rw [he0]; simpa using hAdm.D_comp_ξ v
  set d₀ := e.equivFun (D (e 1)) 0; set d₁ := e.equivFun (D (e 1)) 1
  have hD1d : D (e 1) = d₀ • e 0 + d₁ • e 1 := basis_two_decomp e (D (e 1))
  have hd1 : d₁ = 0 := by
    have hsk := (isSuperSkewEnd_iff.mp hAdm.skew_D).2 1 (e 0) (hpure _) (e 1)
    rw [koszulSign_zero_left, one_smul, hDe0, hD1d] at hsk
    simpa [hf00, hf01] using hsk.symm
  exact ⟨e, hpure _, hpure _, hf00, hf11, hf01, hf10, a, d₀, ha, hξ0, hξ1, hDe0,
    by rw [hD1d, hd1, zero_smul, add_zero]⟩

/-- Repaired Proposition `\ref{solutioneven}`(i) (L3612): characterization of even admissible
triples `(D, ξ, b₀)` on a 2-dimensional trivial even pseudo-Euclidean superspace over an
algebraically closed field of characteristic zero (including the nilpotent `D e₁ = 0, D e₂ = b e₁`
cases on purely odd `(0|2)` superspaces). -/
theorem prop_solutioneven_even [IsAlgClosed K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 0 form) (hdim : Module.finrank K B = 2) :
    IsEvenAdmissible ℬ form 0 D ξ b₀ ↔
      ∃ e : Module.Basis (Fin 2) K B,
        (e 0 ∈ ℬ 0 ∧ e 1 ∈ ℬ 0 ∧
          ((∃ a α β eps : K, (eps = 1 ∨ eps = -1) ∧
              ξ = 0 ∧ D (e 0) = -(eps * a) • e 1 ∧ D (e 1) = a • e 0 ∧
              b₀ = α • e 0 + β • e 1 ∧
              form (e 0) (e 0) = 1 ∧ form (e 1) (e 1) = eps ∧
              form (e 0) (e 1) = 0 ∧ form (e 1) (e 0) = 0) ∨
           (∃ a α : K, a ≠ 0 ∧
              ξ (e 0) = 0 ∧ ξ (e 1) = a • e 0 ∧ D = 0 ∧ b₀ = α • e 0 ∧
              ((form (e 0) (e 0) = 1 ∧ form (e 1) (e 1) = 1 ∧
                  form (e 0) (e 1) = 0 ∧ form (e 1) (e 0) = 0) ∨
               (form (e 0) (e 0) = -1 ∧ form (e 1) (e 1) = 1 ∧
                  form (e 0) (e 1) = 0 ∧ form (e 1) (e 0) = 0) ∨
               (form (e 0) (e 0) = 1 ∧ form (e 1) (e 1) = -1 ∧
                  form (e 0) (e 1) = 0 ∧ form (e 1) (e 0) = 0) ∨
               (form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
                  form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = 1))))) ∨
        (e 0 ∈ ℬ 1 ∧ e 1 ∈ ℬ 1 ∧
          form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
          form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = -1 ∧ b₀ = 0 ∧
          ((ξ = 0 ∧ ((∃ a : K, D (e 0) = a • e 0 ∧ D (e 1) = (-a) • e 1) ∨
                     (∃ b : K, b ≠ 0 ∧ D (e 0) = 0 ∧ D (e 1) = b • e 0))) ∨
           (∃ a b : K, a ≠ 0 ∧ ξ (e 0) = 0 ∧ ξ (e 1) = a • e 0 ∧
              D (e 0) = 0 ∧ D (e 1) = b • e 0))) := by
  constructor
  · intro hAdm
    have hsplit := finrank_grading_split ℬ; rw [hdim] at hsplit
    rcases hPE.even_finrank_odd_part with ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have hpure : ∀ x : B, x ∈ ℬ 0 :=
        mem_grading_of_finrank_other_zero 0 1 (by decide) (by omega)
      by_cases hξ : ξ = 0
      · subst hξ
        obtain ⟨e, h0, h1, a, α, β, eps, heps, hDe0, hDe1, hb₀, hf00, hf11, hf01, hf10⟩ :=
          solutioneven_even_pure_even_xi_zero hPE hdim hpure hAdm
        exact ⟨e, Or.inl ⟨h0, h1, Or.inl ⟨a, α, β, eps, heps, rfl, hDe0, hDe1, hb₀,
          hf00, hf11, hf01, hf10⟩⟩⟩
      · obtain ⟨e, h0, h1, a, α, ha, hξ0, hξ1, hD0, hb₀, hfm⟩ :=
          solutioneven_even_pure_even_xi_ne hPE hdim hpure hAdm hξ
        rcases hfm with hdiag | hhyp
        · exact ⟨e, Or.inl ⟨h0, h1, Or.inr ⟨a, α, ha, hξ0, hξ1, hD0, hb₀, Or.inl hdiag⟩⟩⟩
        · exact ⟨e, Or.inl ⟨h0, h1, Or.inr ⟨a, α, ha, hξ0, hξ1, hD0, hb₀,
            Or.inr (Or.inr (Or.inr hhyp))⟩⟩⟩
    · have hpure : ∀ x : B, x ∈ ℬ 1 :=
        mem_grading_of_finrank_other_zero 1 0 (by decide) (by omega)
      have hb₀ : b₀ = 0 := eq_zero_of_mem_other_pure 1 0 (by decide) hpure hAdm.b₀_mem
      by_cases hξ : ξ = 0
      · subst hξ
        obtain ⟨e, h0, h1, hf00, hf11, hf01, hf10, hD⟩ :=
          solutioneven_even_pure_odd_xi_zero hPE hdim hpure hAdm.skew_D
        exact ⟨e, Or.inr ⟨h0, h1, hf00, hf11, hf01, hf10, hb₀, Or.inl ⟨rfl, hD⟩⟩⟩
      · obtain ⟨e, h0, h1, hf00, hf11, hf01, hf10, a, b, ha, hξ0, hξ1, hD0, hD1⟩ :=
          solutioneven_even_pure_odd_xi_ne hPE hdim hpure hAdm hξ
        exact ⟨e, Or.inr ⟨h0, h1, hf00, hf11, hf01, hf10, hb₀,
          Or.inr ⟨a, b, ha, hξ0, hξ1, hD0, hD1⟩⟩⟩
  · rintro ⟨e, ⟨h0, h1, hcase⟩ | ⟨h0, h1, hf00, hf11, hf01, hf10, rfl, hcase⟩⟩
    · have hpure : ∀ x : B, x ∈ ℬ 0 := pure_of_basis_same e h0 h1
      rcases hcase with
        ⟨a, _, _, eps, heps, rfl, hDe0, hDe1, _, hf00, hf11, hf01, hf10⟩ |
        ⟨_, _, _, hξ0, hξ1, rfl, rfl, _⟩
      · refine isEvenAdmissible_zero_of_fields
          (isSuperSkewEnd_zero_of_basis e (linearMap_isHomogeneous_zero_of_pure hpure D)
            (by simp [hDe0, hf01, hf10])
            (by simp only [hDe0, hDe1, map_smul, LinearMap.smul_apply, smul_eq_mul, hf00, hf11]
                rcases heps with rfl | rfl <;> ring)
            (by simp only [hDe0, hDe1, map_smul, LinearMap.smul_apply, smul_eq_mul, hf00, hf11]
                rcases heps with rfl | rfl <;> ring)
            (by simp [hDe1, hf01, hf10]))
          (linearMap_isHomogeneous_zero_of_pure hpure 0) (hpure _) (fun _ ↦ by simp) rfl rfl rfl
      · refine isEvenAdmissible_zero_of_fields
          (isSuperSkewEnd_zero_of_basis e (linearMap_isHomogeneous_zero_of_pure hpure 0)
            (by simp) (by simp) (by simp) (by simp))
          (linearMap_isHomogeneous_zero_of_pure hpure ξ) (hpure _) (fun _ ↦ rfl)
          (linearMap_ext_basis_two e (by simp [hξ0]) (by simp [hξ1, hξ0])) (by simp) (by simp [hξ0])
    · have hpure : ∀ x : B, x ∈ ℬ 1 := pure_of_basis_same e h0 h1
      rcases hcase with
        ⟨rfl, ⟨a, hDe0, hDe1⟩ | ⟨b, _, hDe0, hDe1⟩⟩ |
        ⟨a, b, _, hξ0, hξ1, hDe0, hDe1⟩
      · exact isEvenAdmissible_zero_of_fields
          (isSuperSkewEnd_zero_of_basis e (linearMap_isHomogeneous_zero_of_pure hpure D)
            (by simp [hDe0, hf00]) (by simp [hDe0, hDe1, hf01])
            (by simp [hDe0, hDe1, hf10]) (by simp [hDe1, hf11]))
          (linearMap_isHomogeneous_zero_of_pure hpure 0) (zero_mem _) (fun _ ↦ by simp) rfl rfl rfl
      · exact isEvenAdmissible_zero_of_fields
          (isSuperSkewEnd_zero_of_basis e (linearMap_isHomogeneous_zero_of_pure hpure D)
            (by simp [hDe0]) (by simp [hDe0, hDe1, hf00])
            (by simp [hDe0, hDe1, hf00]) (by simp [hDe1, hf01, hf10]))
          (linearMap_isHomogeneous_zero_of_pure hpure 0) (zero_mem _) (fun _ ↦ by simp) rfl rfl rfl
      · exact isEvenAdmissible_zero_of_fields
          (isSuperSkewEnd_zero_of_basis e (linearMap_isHomogeneous_zero_of_pure hpure D)
            (by simp [hDe0]) (by simp [hDe0, hDe1, hf00])
            (by simp [hDe0, hDe1, hf00]) (by simp [hDe1, hf01, hf10]))
          (linearMap_isHomogeneous_zero_of_pure hpure ξ) (zero_mem _)
          (fun u ↦ by conv_lhs => rw [basis_two_decomp e u]; simp [hξ0, hξ1, hDe0])
          (linearMap_ext_basis_two e (by simp [hξ0]) (by simp [hξ1, hξ0]))
          (linearMap_ext_basis_two e (by simp [hDe0]) (by simp [hDe1, hξ0])) (by simp)

/-- Repaired Proposition `\ref{solutioneven}`(ii) (L3659): characterization of odd admissible
quadruples `(D, ξ, b₀, c₀)` on a 2-dimensional trivial even pseudo-Euclidean superspace over an
algebraically closed field of characteristic zero (with the symplectic form `-e₁^* ⊙ e₂^*` on the
purely odd `(0|2)` superspace). -/
theorem prop_solutioneven_odd [IsAlgClosed K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 0 form) (hdim : Module.finrank K B = 2) :
    IsOddAdmissibleEven ℬ form 0 D ξ b₀ c₀ ↔
      ∃ e : Module.Basis (Fin 2) K B,
        ξ = 0 ∧ D = 0 ∧
        ((e 0 ∈ ℬ 0 ∧ e 1 ∈ ℬ 0 ∧
          ((∃ α β eps : K, (eps = 1 ∨ eps = -1) ∧
              b₀ = 0 ∧ c₀ = α • e 0 + β • e 1 ∧
              form (e 0) (e 0) = 1 ∧ form (e 1) (e 1) = eps ∧
              form (e 0) (e 1) = 0 ∧ form (e 1) (e 0) = 0) ∨
           (∃ lam α : K, lam ≠ 0 ∧
              b₀ = lam • e 0 ∧ c₀ = α • e 0 ∧
              form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
              form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = 1))) ∨
         (e 0 ∈ ℬ 1 ∧ e 1 ∈ ℬ 1 ∧ b₀ = 0 ∧ c₀ = 0 ∧
          form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
          form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = -1)) := by
  constructor
  · intro hAdm
    obtain ⟨_, hS, hnd⟩ := isPseudoEuclideanSuperspace_iff.mp hPE
    have hsplit := finrank_grading_split ℬ; rw [hdim] at hsplit
    rcases hPE.even_finrank_odd_part with ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have hpure : ∀ x : B, x ∈ ℬ 0 :=
        mem_grading_of_finrank_other_zero 0 1 (by decide) (by omega)
      have hξ0 : ξ = 0 := linearMap_eq_zero_of_isHomogeneous_one_of_pure hpure hAdm.hom_ξ
      have hD0 : D = 0 := linearMap_eq_zero_of_isHomogeneous_one_of_pure hpure
        (isSuperSkewEnd_iff.mp hAdm.skew_D).1
      have hSymm : form.IsSymm := ⟨fun x y ↦ by
        simpa using ((isSuperSymmForm_iff.mp hS) 0 0 x y (hpure x) (hpure y)).symm⟩
      by_cases hb0 : b₀ = 0
      · obtain ⟨e, hf00, hf11, hf01, hf10⟩ := exists_orthonormal_basis_two hSymm hnd hdim
        exact ⟨e, hξ0, hD0, Or.inl ⟨hpure _, hpure _, Or.inl ⟨e.equivFun c₀ 0, e.equivFun c₀ 1, 1,
          Or.inl rfl, hb0, basis_two_decomp e c₀, hf00, hf11, hf01, hf10⟩⟩⟩
      · obtain ⟨e₂, h12, h21, h22⟩ := exists_hyperbolic_partner hSymm hnd hb0 hAdm.form_b₀_b₀
        let e := basisPairOfLinIndep hdim
          (linearIndependent_of_gram_offdiag hAdm.form_b₀_b₀ h22 h12 (Or.inl h21))
        have he0 : e 0 = b₀ := basisPairOfLinIndep_zero hdim _
        have he1 : e 1 = e₂ := basisPairOfLinIndep_one hdim _
        set c₀0 := e.equivFun c₀ 0; set c₀1 := e.equivFun c₀ 1
        have hc₀d : c₀ = c₀0 • e 0 + c₀1 • e 1 := basis_two_decomp e c₀
        have hc1 : c₀1 = 0 := by
          have hbc := hAdm.form_b₀_c₀
          rw [hc₀d] at hbc
          simpa only [map_add, map_smul, smul_eq_mul, he0, he1, hAdm.form_b₀_b₀, h12,
            mul_zero, mul_one, zero_add] using hbc
        exact ⟨e, hξ0, hD0, Or.inl ⟨hpure _, hpure _, Or.inr ⟨1, c₀0, one_ne_zero,
          by rw [he0, one_smul], by rw [hc₀d, hc1, zero_smul, add_zero],
          by rw [he0]; exact hAdm.form_b₀_b₀, by rw [he1]; exact h22,
          by rw [he0, he1]; exact h12, by rw [he0, he1]; exact h21⟩⟩⟩
    · have hpure : ∀ x : B, x ∈ ℬ 1 :=
        mem_grading_of_finrank_other_zero 1 0 (by decide) (by omega)
      have hξ0 : ξ = 0 := linearMap_eq_zero_of_isHomogeneous_one_of_pure hpure hAdm.hom_ξ
      have hD0 : D = 0 := linearMap_eq_zero_of_isHomogeneous_one_of_pure hpure
        (isSuperSkewEnd_iff.mp hAdm.skew_D).1
      have hAlt : form.IsAlt := fun x ↦ eq_zero_of_eq_neg_dim2 <| by
        simpa [koszulSign_one_one] using (isSuperSymmForm_iff.mp hS) 1 1 x x (hpure x) (hpure x)
      obtain ⟨e₁, e₂, hli, h12, h21, h11, h22⟩ :=
        exists_symplectic_pair_of_finrank_two hdim hAlt hnd
      let e := basisPairOfLinIndep hdim hli
      exact ⟨e, hξ0, hD0, Or.inr ⟨hpure _, hpure _,
        eq_zero_of_mem_other_pure 1 0 (by decide) hpure hAdm.b₀_mem,
        eq_zero_of_mem_other_pure 1 0 (by decide) hpure hAdm.c₀_mem,
        by rw [basisPairOfLinIndep_zero]; exact h11, by rw [basisPairOfLinIndep_one]; exact h22,
        by rw [basisPairOfLinIndep_zero, basisPairOfLinIndep_one]; exact h12,
        by rw [basisPairOfLinIndep_zero, basisPairOfLinIndep_one]; exact h21⟩⟩
  · rintro ⟨e, rfl, rfl, ⟨h0, h1, hcase⟩ | ⟨_, _, rfl, rfl, _, _, _, _⟩⟩
    · have hpure : ∀ x : B, x ∈ ℬ 0 := pure_of_basis_same e h0 h1
      rcases hcase with ⟨_, _, _, _, rfl, _, _, _, _, _⟩ | ⟨_, _, _, rfl, rfl, hf00, _, _, _⟩
      · exact isOddAdmissibleEven_zero_of_fields (zero_mem _) (hpure _) (by simp) (by simp)
      · exact isOddAdmissibleEven_zero_of_fields (hpure _) (hpure _) (by simp [hf00])
          (by simp [hf00])
    · exact isOddAdmissibleEven_zero_of_fields (zero_mem _) (zero_mem _) (by simp) (by simp)

end PropSolutionEven

/-! ### Repaired Proposition `\ref{solutioneven1}` (2-dimensional trivial odd superspace) -/

section PropSolutionEven1

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B] [FiniteDimensional K B]

/-- Proposition `\ref{solutioneven1}`(i) (L3738): characterization of even admissible triples
`(D, ξ, b₀)` on a 2-dimensional trivial odd pseudo-Euclidean superspace. -/
theorem prop_solutioneven1_even {ℬ : ZMod 2 → Submodule K B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm K B} {D ξ : B →ₗ[K] B} {b₀ : B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 1 form) (hdim : Module.finrank K B = 2) :
    IsEvenAdmissible ℬ form 0 D ξ b₀ ↔
      ∃ e : Module.Basis (Fin 2) K B, ∃ a α : K,
        e 0 ∈ ℬ 0 ∧ e 1 ∈ ℬ 1 ∧
        form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
        form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = 1 ∧
        ξ = 0 ∧ D (e 0) = a • e 0 ∧ D (e 1) = (-a) • e 1 ∧ b₀ = α • e 0 := by
  constructor
  · intro hAdm
    obtain ⟨e₁, he₁, f₁, hf₁, hli, h12, h21, h11, h22⟩ := exists_odd_pair_of_finrank_two hPE hdim
    let e := basisPairOfLinIndep hdim hli
    have he0 : e 0 = e₁ := basisPairOfLinIndep_zero hdim hli
    have he1 : e 1 = f₁ := basisPairOfLinIndep_one hdim hli
    have he0m : e 0 ∈ ℬ 0 := he0 ▸ he₁
    have he1m : e 1 ∈ ℬ 1 := he1 ▸ hf₁
    set x₀ := e.equivFun (ξ (e 0)) 0; set x₁ := e.equivFun (ξ (e 1)) 1
    have hξ0' : ξ (e 0) = x₀ • e 0 :=
      odd_pair_mem_zero e he0m he1m (by simpa using hAdm.hom_ξ.map_mem he0m)
    have hξ1' : ξ (e 1) = x₁ • e 1 :=
      odd_pair_mem_one e he0m he1m (by simpa using hAdm.hom_ξ.map_mem he1m)
    have hξ0 : ξ (e 0) = 0 := by
      have hsq : ξ (ξ (e 0)) = 0 := LinearMap.congr_fun hAdm.ξ_sq (e 0)
      rw [hξ0', map_smul, hξ0', smul_smul] at hsq
      rw [hξ0', mul_self_eq_zero.mp ((smul_eq_zero.mp hsq).resolve_right (e.ne_zero 0)), zero_smul]
    have hξ1 : ξ (e 1) = 0 := by
      have hsq : ξ (ξ (e 1)) = 0 := LinearMap.congr_fun hAdm.ξ_sq (e 1)
      rw [hξ1', map_smul, hξ1', smul_smul] at hsq
      rw [hξ1', mul_self_eq_zero.mp ((smul_eq_zero.mp hsq).resolve_right (e.ne_zero 1)), zero_smul]
    have hDhom := (isSuperSkewEnd_iff.mp hAdm.skew_D).1
    set d₀ := e.equivFun (D (e 0)) 0; set d₁ := e.equivFun (D (e 1)) 1
    have hDe0 : D (e 0) = d₀ • e 0 :=
      odd_pair_mem_zero e he0m he1m (by simpa using hDhom.map_mem he0m)
    have hDe1 : D (e 1) = d₁ • e 1 :=
      odd_pair_mem_one e he0m he1m (by simpa using hDhom.map_mem he1m)
    have hd1 : d₁ = -d₀ := by
      have hsk := (isSuperSkewEnd_iff.mp hAdm.skew_D).2 0 (e 0) he0m (e 1)
      rw [koszulSign_zero_left, one_smul, hDe0, hDe1] at hsk
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he0, he1, h12, mul_one] at hsk
      linear_combination hsk
    exact ⟨e, d₀, e.equivFun b₀ 0, he0m, he1m, by rw [he0]; exact h11, by rw [he1]; exact h22,
      by rw [he0, he1]; exact h12, by rw [he0, he1]; exact h21,
      linearMap_ext_basis_two e hξ0 hξ1, hDe0, by rw [hDe1, hd1],
      odd_pair_mem_zero e he0m he1m hAdm.b₀_mem⟩
  · rintro ⟨e, a, α, h0, h1, hf00, hf11, hf01, hf10, rfl, hDe0, hDe1, rfl⟩
    have hDhom : TauCeti.LinearMap.IsHomogeneous D ℬ ℬ 0 := by
      rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx; rw [add_zero]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [odd_pair_mem_zero e h0 h1 hx, map_smul, hDe0]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h0)
      · rw [odd_pair_mem_one e h0 h1 hx, map_smul, hDe1]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h1)
    exact isEvenAdmissible_zero_of_fields
      (isSuperSkewEnd_zero_of_basis e hDhom (by simp [hDe0, hf00]) (by simp [hDe0, hDe1, hf01])
        (by simp [hDe0, hDe1, hf10]) (by simp [hDe1, hf11]))
      (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _)
      (Submodule.smul_mem _ _ h0) (fun _ ↦ by simp) rfl rfl rfl

/-- Repaired Proposition `\ref{solutioneven1}`(ii) (L3749): characterization of odd admissible
quadruples `(D, ξ, b₀, c₀)` on a 2-dimensional trivial odd pseudo-Euclidean superspace (including
the nilpotent `D e₁ = 0, D f₁ = b • e₁` family in cases `(iia)` and `(iic)`). -/
theorem prop_solutioneven1_odd [CharZero K] {ℬ : ZMod 2 → Submodule K B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm K B} {D ξ : B →ₗ[K] B} {b₀ c₀ : B}
    (hPE : IsPseudoEuclideanSuperspace ℬ 1 form) (hdim : Module.finrank K B = 2) :
    IsOddAdmissibleOdd ℬ form 0 D ξ b₀ c₀ ↔
      ∃ e : Module.Basis (Fin 2) K B,
        e 0 ∈ ℬ 0 ∧ e 1 ∈ ℬ 1 ∧
        form (e 0) (e 0) = 0 ∧ form (e 1) (e 1) = 0 ∧
        form (e 0) (e 1) = 1 ∧ form (e 1) (e 0) = 1 ∧
        ((∃ b α β : K,
            ξ = 0 ∧ D (e 0) = 0 ∧ D (e 1) = b • e 0 ∧ b₀ = α • e 0 ∧ c₀ = β • e 0) ∨
         (∃ a : K, a ≠ 0 ∧
            ξ (e 0) = a • e 1 ∧ ξ (e 1) = 0 ∧ D = 0 ∧ b₀ = 0 ∧ c₀ = 0) ∨
         (∃ a b α β : K, a ≠ 0 ∧
            ξ (e 0) = 0 ∧ ξ (e 1) = a • e 0 ∧ D (e 0) = 0 ∧ D (e 1) = b • e 0 ∧
            b₀ = α • e 0 ∧ c₀ = β • e 0)) := by
  constructor
  · intro hAdm
    obtain ⟨e₁, he₁, f₁, hf₁, hli, h12, h21, h11, h22⟩ := exists_odd_pair_of_finrank_two hPE hdim
    let e := basisPairOfLinIndep hdim hli
    have he0 : e 0 = e₁ := basisPairOfLinIndep_zero hdim hli
    have he1 : e 1 = f₁ := basisPairOfLinIndep_one hdim hli
    have he0m : e 0 ∈ ℬ 0 := he0 ▸ he₁
    have he1m : e 1 ∈ ℬ 1 := he1 ▸ hf₁
    have hDhom := (isSuperSkewEnd_iff.mp hAdm.skew_D).1
    set d₁ := e.equivFun (D (e 0)) 1; set b := e.equivFun (D (e 1)) 0
    have hDe0' : D (e 0) = d₁ • e 1 :=
      odd_pair_mem_one e he0m he1m (by simpa using hDhom.map_mem he0m)
    have hDe1 : D (e 1) = b • e 0 := odd_pair_mem_zero e he0m he1m
      (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hDhom.map_mem he1m)
    have hDe0 : D (e 0) = 0 := by
      have hd1 : d₁ = 0 := eq_zero_of_eq_neg_dim2 <| by
        have hsk := (isSuperSkewEnd_iff.mp hAdm.skew_D).2 0 (e 0) he0m (e 0)
        rw [koszulSign_zero_right, one_smul, hDe0'] at hsk
        simpa [he0, he1, h12, h21] using hsk
      rw [hDe0', hd1, zero_smul]
    set x₁ := e.equivFun (ξ (e 0)) 1; set x₂ := e.equivFun (ξ (e 1)) 0
    have hξ0 : ξ (e 0) = x₁ • e 1 :=
      odd_pair_mem_one e he0m he1m (by simpa using hAdm.hom_ξ.map_mem he0m)
    have hξ1 : ξ (e 1) = x₂ • e 0 := odd_pair_mem_zero e he0m he1m
      (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hAdm.hom_ξ.map_mem he1m)
    have hprod : x₁ * x₂ = 0 := by
      have hsq : ξ (ξ (e 0)) = 0 := LinearMap.congr_fun hAdm.ξ_sq (e 0)
      rw [hξ0, map_smul, hξ1, smul_smul] at hsq
      exact (smul_eq_zero.mp hsq).resolve_right (e.ne_zero 0)
    set α := e.equivFun b₀ 0; set β := e.equivFun c₀ 0
    have hb₀ : b₀ = α • e 0 := odd_pair_mem_zero e he0m he1m hAdm.b₀_mem
    have hc₀ : c₀ = β • e 0 := odd_pair_mem_zero e he0m he1m hAdm.c₀_mem
    refine ⟨e, he0m, he1m, by rw [he0]; exact h11, by rw [he1]; exact h22,
      by rw [he0, he1]; exact h12, by rw [he0, he1]; exact h21, ?_⟩
    by_cases hx1 : x₁ = 0
    · by_cases hx2 : x₂ = 0
      · exact Or.inl ⟨b, α, β, linearMap_ext_basis_two e (by simp [hξ0, hx1]) (by simp [hξ1, hx2]),
          hDe0, hDe1, hb₀, hc₀⟩
      · exact Or.inr (Or.inr ⟨x₂, b, α, β, hx2, by simp [hξ0, hx1], hξ1, hDe0, hDe1, hb₀, hc₀⟩)
    · have hx2 : x₂ = 0 := (mul_eq_zero.mp hprod).resolve_left hx1
      have hb_zero : b = 0 := by
        have h := hAdm.D_comp_ξ he0m
        simp only [LinearMap.zero_apply, smul_zero] at h
        rw [hξ0, map_smul, hDe1, smul_smul] at h
        exact (mul_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (e.ne_zero 0))).resolve_left hx1
      have hD0 : D = 0 := linearMap_ext_basis_two e hDe0 (by rw [hDe1, hb_zero, zero_smul]; rfl)
      have hb₀0 : b₀ = 0 := by
        have h := hAdm.ξ_b₀; rw [hb₀, map_smul, hξ0, smul_smul] at h
        rw [hb₀, (mul_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (e.ne_zero 1))).resolve_right
          hx1, zero_smul]
      have hc₀0 : c₀ = 0 := by
        have h := hAdm.form_ξ_c₀ (e 0); rw [hξ0, hc₀] at h
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he0, he1, h21, mul_one] at h
        rw [hc₀, (mul_eq_zero.mp h).resolve_right hx1, zero_smul]
      exact Or.inr (Or.inl ⟨x₁, hx1, hξ0, by simp [hξ1, hx2], hD0, hb₀0, hc₀0⟩)
  · rintro ⟨e, h0, h1, hf00, hf11, hf01, hf10, hcase⟩
    have mkNilp : ∀ (a b α β : K), ξ (e 0) = 0 → ξ (e 1) = a • e 0 →
        D (e 0) = 0 → D (e 1) = b • e 0 → b₀ = α • e 0 → c₀ = β • e 0 →
        IsOddAdmissibleOdd ℬ form 0 D ξ b₀ c₀ := by
      intro a b α β hξ0 hξ1 hDe0 hDe1 hb₀ hc₀
      have hDval : ∀ u, D u = (e.equivFun u 1 * b) • e 0 := fun u ↦ by
        conv_lhs => rw [basis_two_decomp e u]
        rw [map_add, map_smul, map_smul, hDe0, hDe1, smul_zero, zero_add, smul_smul]
      have hξval : ∀ u, ξ u = (e.equivFun u 1 * a) • e 0 := fun u ↦ by
        conv_lhs => rw [basis_two_decomp e u]
        rw [map_add, map_smul, map_smul, hξ0, hξ1, smul_zero, zero_add, smul_smul]
      have hDhom : TauCeti.LinearMap.IsHomogeneous D ℬ ℬ 1 := by
        rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [odd_pair_mem_zero e h0 h1 hx, map_smul, hDe0, smul_zero]; exact zero_mem _
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, hDval]; exact Submodule.smul_mem _ _ h0
      have hξhom : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1 := by
        rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [odd_pair_mem_zero e h0 h1 hx, map_smul, hξ0, smul_zero]; exact zero_mem _
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, hξval]; exact Submodule.smul_mem _ _ h0
      refine
        { skew_D := isSuperSkewEnd_iff.mpr ⟨hDhom, fun i u hu v ↦ ?_⟩
          hom_ξ := hξhom, b₀_mem := hb₀ ▸ Submodule.smul_mem _ _ h0
          c₀_mem := hc₀ ▸ Submodule.smul_mem _ _ h0
          ξ_mul := fun _ _ ↦ by simp, mul_ξ_left := fun _ _ ↦ rfl, mul_D_left := fun _ _ ↦ rfl
          mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp, D_mul := fun _ _ _ _ ↦ by simp
          D_comp_ξ := fun _ u _ ↦ by simp [hξval u, hDe0]
          ξ_sq := LinearMap.ext fun u ↦ by simp [hξval u, hξ0]
          D_sq := LinearMap.ext fun u ↦ by simp [hDval u, hDe0]
          form_ξ_ξ := fun u v ↦ by simp [hξval u, hξval v, hf00]
          ξ_comp_D := LinearMap.ext fun u ↦ by simp [hDval u, hξ0]
          leftMul_b₀ := fun _ ↦ rfl, rightMul_c₀ := fun _ ↦ rfl
          ξ_b₀ := by simp [hb₀, hξ0], form_ξ_b₀ := fun u ↦ by simp [hξval u, hb₀, hf00]
          D_b₀ := by simp [hb₀, hDe0], form_ξ_c₀ := fun u ↦ by simp [hξval u, hc₀, hf00]
          D_c₀ := by simp [hc₀, hDe0] }
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [odd_pair_mem_zero e h0 h1 hu, hDval v]; simp [hDe0, hf00]
      · rw [odd_pair_mem_one e h0 h1 hu]
        conv_lhs => rw [basis_two_decomp e v]
        conv_rhs => rw [basis_two_decomp e v]
        simp only [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, map_add, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hDe0, hDe1, hf00, hf01, hf10, smul_zero, zero_add,
          mul_zero, mul_one]
        ring
    rcases hcase with
      ⟨b, α, β, rfl, hDe0, hDe1, hb₀, hc₀⟩ |
      ⟨a, _, hξ0, hξ1, rfl, rfl, rfl⟩ |
      ⟨a, b, α, β, _, hξ0, hξ1, hDe0, hDe1, hb₀, hc₀⟩
    · exact mkNilp 0 b α β rfl (by simp) hDe0 hDe1 hb₀ hc₀
    · have hξval : ∀ u, ξ u = (e.equivFun u 0 * a) • e 1 := fun u ↦ by
        conv_lhs => rw [basis_two_decomp e u]
        rw [map_add, map_smul, map_smul, hξ0, hξ1, smul_zero, add_zero, smul_smul]
      have hξhom : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1 := by
        rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [zero_add, hξval]; exact Submodule.smul_mem _ _ h1
        · rw [odd_pair_mem_one e h0 h1 hx, map_smul, hξ1, smul_zero]; exact zero_mem _
      exact
        { skew_D := isSuperSkewEnd_iff.mpr
            ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _, fun _ _ _ _ ↦ by simp⟩
          hom_ξ := hξhom, b₀_mem := zero_mem _, c₀_mem := zero_mem _
          ξ_mul := fun _ _ ↦ by simp, mul_ξ_left := fun _ _ ↦ rfl, mul_D_left := fun _ _ ↦ rfl
          mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp, D_mul := fun _ _ _ _ ↦ by simp
          D_comp_ξ := fun _ _ _ ↦ by simp
          ξ_sq := LinearMap.ext fun u ↦ by simp [hξval u, hξ1]
          D_sq := rfl, form_ξ_ξ := fun u v ↦ by simp [hξval u, hξval v, hf11]
          ξ_comp_D := by simp, leftMul_b₀ := fun _ ↦ rfl, rightMul_c₀ := fun _ ↦ rfl
          ξ_b₀ := by simp, form_ξ_b₀ := fun _ ↦ by simp, D_b₀ := rfl
          form_ξ_c₀ := fun _ ↦ by simp, D_c₀ := rfl }
    · exact mkNilp a b α β hξ0 hξ1 hDe0 hDe1 hb₀ hc₀

end PropSolutionEven1

/-! ### Proposition `\ref{A22}` (Admissible data on `A_2^2(α)`) -/

section PropA22

variable {K : Type*} [Field K]

private lemma fin2_decomp (x : Fin 2 → K) : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
  ext k; fin_cases k <;> simp

private lemma modelA2_2_mem_zero_iff (x : Fin 2 → K) :
    x ∈ coordGrading modelA2_2Par 0 ↔ x 1 = 0 := by
  rw [mem_coordGrading_iff]
  exact ⟨fun h ↦ h 1 (by decide), fun h k hk ↦ by fin_cases k <;> [exact absurd rfl hk; exact h]⟩

private lemma modelA2_2_mem_one_iff (x : Fin 2 → K) :
    x ∈ coordGrading modelA2_2Par 1 ↔ x 0 = 0 := by
  rw [mem_coordGrading_iff]
  exact ⟨fun h ↦ h 0 (by decide), fun h k hk ↦ by fin_cases k <;> [exact h; exact absurd rfl hk]⟩

private lemma modelA2_2_single_eq (x : Fin 2 → K) (h : x 1 = 0) : x = x 0 • Pi.single 0 1 := by
  ext k; fin_cases k <;> simp [h]

private lemma modelA2_2_single1_eq (x : Fin 2 → K) (h : x 0 = 0) : x = x 1 • Pi.single 1 1 := by
  ext k; fin_cases k <;> simp [h]

private lemma linearMap_fin2_ext {f g : (Fin 2 → K) →ₗ[K] (Fin 2 → K)}
    (h0 : f (Pi.single 0 1) = g (Pi.single 0 1)) (h1 : f (Pi.single 1 1) = g (Pi.single 1 1)) :
    f = g :=
  LinearMap.ext fun x ↦ by
    conv_lhs => rw [fin2_decomp x]
    conv_rhs => rw [fin2_decomp x]
    simp [h0, h1]

/-- Proposition `\ref{A22}`(i) (L3800): characterization of even admissible triples `(D, ξ, b₀)`
on `A_2^2(α)` (`α ≠ 0`). -/
theorem prop_A22_even {α : K} (hα : α ≠ 0) {D ξ : (Fin 2 → K) →ₗ[K] (Fin 2 → K)}
    {b₀ : Fin 2 → K} :
    IsEvenAdmissible (coordGrading modelA2_2Par) modelA2_2Form (modelA2_2Mul α) D ξ b₀ ↔
      ξ = 0 ∧ D = 0 ∧ ∃ β : K, b₀ = β • Pi.single 0 1 := by
  have he0 : Pi.single 0 (1 : K) ∈ coordGrading modelA2_2Par 0 :=
    pi_single_mem_coordGrading_of_eq modelA2_2Par_zero 1
  have hf1 : Pi.single 1 (1 : K) ∈ coordGrading modelA2_2Par 1 :=
    pi_single_mem_coordGrading_of_eq modelA2_2Par_one 1
  have hff : modelA2_2Mul α (Pi.single 1 1) (Pi.single 1 1) = α • Pi.single 0 1 := by
    ext k; fin_cases k <;> simp
  constructor
  · intro hAdm
    have hξ0 : ξ (Pi.single 0 1) = 0 := by
      have h := hAdm.ξ_mul (Pi.single 1 1) (Pi.single 1 1)
      rw [hff, map_smul] at h; exact (smul_eq_zero.mp h).resolve_left hα
    have hξ1 : ξ (Pi.single 1 1) = 0 := by
      set c := ξ (Pi.single 1 1) 1
      have h1 : ξ (Pi.single 1 1) = c • Pi.single 1 1 :=
        modelA2_2_single1_eq _
          ((modelA2_2_mem_one_iff _).mp (by simpa using hAdm.hom_ξ.map_mem hf1))
      have hsq : ξ (ξ (Pi.single 1 1)) = 0 := LinearMap.congr_fun hAdm.ξ_sq (Pi.single 1 1)
      rw [h1, map_smul, h1, smul_smul] at hsq
      have hc0 : c = 0 := by simpa using congrFun hsq 1
      rw [h1, hc0, zero_smul]
    have hDhom := (isSuperSkewEnd_iff.mp hAdm.skew_D).1
    have hD1 : D (Pi.single 1 1) = 0 := by
      have h := hAdm.mul_D_left (Pi.single 1 1) (Pi.single 1 1)
      have hc : α * D (Pi.single 1 1) 1 = 0 := by simpa using congrFun h 0
      rw [modelA2_2_single1_eq (D (Pi.single 1 1))
          ((modelA2_2_mem_one_iff _).mp (by simpa using hDhom.map_mem hf1)),
        (mul_eq_zero.mp hc).resolve_left hα, zero_smul]
    have hD0 : D (Pi.single 0 1) = 0 := by
      have h := hAdm.D_mul (Pi.single 1 1) (Pi.single 1 1)
      rw [hff, map_smul, hD1, map_zero] at h; exact (smul_eq_zero.mp h).resolve_left hα
    exact ⟨linearMap_fin2_ext hξ0 hξ1, linearMap_fin2_ext hD0 hD1,
      b₀ 0, modelA2_2_single_eq _ ((modelA2_2_mem_zero_iff _).mp hAdm.b₀_mem)⟩
  · rintro ⟨rfl, rfl, β, rfl⟩
    exact
      { skew_D := isSuperSkewEnd_iff.mpr
          ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _, fun _ _ _ _ ↦ by simp⟩
        hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _
        b₀_mem := Submodule.smul_mem _ _ he0
        ξ_mul := fun _ _ ↦ rfl, mul_ξ_left := fun _ _ ↦ by ext k; fin_cases k <;> simp
        mul_D_left := fun _ _ ↦ by ext k; fin_cases k <;> simp
        mul_ξ_comm := fun _ _ _ _ _ _ ↦ by ext k; fin_cases k <;> simp
        D_mul := fun _ _ ↦ by ext k; fin_cases k <;> simp
        D_comp_ξ := fun _ ↦ by ext k; fin_cases k <;> simp
        ξ_sq := rfl, ξ_comp_D := rfl
        leftMul_b₀ := fun _ ↦ by ext k; fin_cases k <;> simp, ξ_b₀ := rfl }

/-- Proposition `\ref{A22}`(ii) (L3803): characterization of odd admissible quadruples
`(D, ξ, b₀, c₀)` on `A_2^2(α)` (`α ≠ 0`). -/
theorem prop_A22_odd {α : K} (hα : α ≠ 0) {D ξ : (Fin 2 → K) →ₗ[K] (Fin 2 → K)}
    {b₀ c₀ : Fin 2 → K} :
    IsOddAdmissibleOdd (coordGrading modelA2_2Par) modelA2_2Form (modelA2_2Mul α) D ξ b₀ c₀ ↔
      ∃ a b β lam : K,
        ξ (Pi.single 0 1) = 0 ∧ ξ (Pi.single 1 1) = a • Pi.single 0 1 ∧
        D (Pi.single 0 1) = 0 ∧ D (Pi.single 1 1) = b • Pi.single 0 1 ∧
        b₀ = β • Pi.single 0 1 ∧ c₀ = lam • Pi.single 0 1 := by
  have he0 : Pi.single 0 (1 : K) ∈ coordGrading modelA2_2Par 0 :=
    pi_single_mem_coordGrading_of_eq modelA2_2Par_zero 1
  have hf1 : Pi.single 1 (1 : K) ∈ coordGrading modelA2_2Par 1 :=
    pi_single_mem_coordGrading_of_eq modelA2_2Par_one 1
  have hff : modelA2_2Mul α (Pi.single 1 1) (Pi.single 1 1) = α • Pi.single 0 1 := by
    ext k; fin_cases k <;> simp
  constructor
  · intro hAdm
    have hξ0 : ξ (Pi.single 0 1) = 0 := by
      have h := hAdm.ξ_mul (Pi.single 1 1) (Pi.single 1 1)
      rw [hff, map_smul] at h; exact (smul_eq_zero.mp h).resolve_left hα
    have hξ1_mem : ξ (Pi.single 1 1) 1 = 0 := (modelA2_2_mem_zero_iff _).mp
      (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hAdm.hom_ξ.map_mem hf1)
    have hDhom := (isSuperSkewEnd_iff.mp hAdm.skew_D).1
    have hD0 : D (Pi.single 0 1) = 0 := by
      have h := hAdm.mul_D_left (Pi.single 0 1) (Pi.single 1 1)
      have hc : α * D (Pi.single 0 1) 1 = 0 := by simpa using congrFun h 0
      rw [modelA2_2_single1_eq (D (Pi.single 0 1))
          ((modelA2_2_mem_one_iff _).mp (by simpa using hDhom.map_mem he0)),
        (mul_eq_zero.mp hc).resolve_left hα, zero_smul]
    have hD1_mem : D (Pi.single 1 1) 1 = 0 := (modelA2_2_mem_zero_iff _).mp
      (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hDhom.map_mem hf1)
    exact ⟨ξ (Pi.single 1 1) 0, D (Pi.single 1 1) 0, b₀ 0, c₀ 0,
      hξ0, modelA2_2_single_eq _ hξ1_mem, hD0, modelA2_2_single_eq _ hD1_mem,
      modelA2_2_single_eq _ ((modelA2_2_mem_zero_iff _).mp hAdm.b₀_mem),
      modelA2_2_single_eq _ ((modelA2_2_mem_zero_iff _).mp hAdm.c₀_mem)⟩
  · rintro ⟨a, b, β, lam, hξ0, hξ1, hD0, hD1, rfl, rfl⟩
    have hξval : ∀ u, ξ u = (u 1 * a) • Pi.single 0 1 := fun u ↦ by
      conv_lhs => rw [fin2_decomp u]
      rw [map_add, map_smul, map_smul, hξ0, hξ1, smul_zero, zero_add, smul_smul]
    have hDval : ∀ u, D u = (u 1 * b) • Pi.single 0 1 := fun u ↦ by
      conv_lhs => rw [fin2_decomp u]
      rw [map_add, map_smul, map_smul, hD0, hD1, smul_zero, zero_add, smul_smul]
    have hDhom : TauCeti.LinearMap.IsHomogeneous D (coordGrading modelA2_2Par)
        (coordGrading modelA2_2Par) 1 := by
      rw [TauCeti.LinearMap.isHomogeneous_def]; intro i u hu
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [hDval u, (modelA2_2_mem_zero_iff u).mp hu, zero_mul, zero_smul]; exact zero_mem _
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, hDval u]; exact Submodule.smul_mem _ _ he0
    have hξhom : TauCeti.LinearMap.IsHomogeneous ξ (coordGrading modelA2_2Par)
        (coordGrading modelA2_2Par) 1 := by
      rw [TauCeti.LinearMap.isHomogeneous_def]; intro i u hu
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [hξval u, (modelA2_2_mem_zero_iff u).mp hu, zero_mul, zero_smul]; exact zero_mem _
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, hξval u]; exact Submodule.smul_mem _ _ he0
    refine
      { skew_D := isSuperSkewEnd_iff.mpr ⟨hDhom, fun i u hu v ↦ ?_⟩
        hom_ξ := hξhom
        b₀_mem := Submodule.smul_mem _ _ he0, c₀_mem := Submodule.smul_mem _ _ he0
        ξ_mul := fun u v ↦ by simp [hξval]
        mul_ξ_left := fun u v ↦ by ext k; fin_cases k <;> simp [hξval]
        mul_D_left := fun u v ↦ by ext k; fin_cases k <;> simp [hDval]
        mul_ξ_comm := fun _ _ u v _ _ ↦ by ext k; fin_cases k <;> simp [hξval]
        D_mul := fun _ u _ v ↦ by ext k; fin_cases k <;> simp [hDval]
        D_comp_ξ := fun _ u _ ↦ by ext k; fin_cases k <;> simp [hξval, hDval]
        ξ_sq := LinearMap.ext fun u ↦ by simp [hξval]
        D_sq := LinearMap.ext fun u ↦ by simp [hDval]
        form_ξ_ξ := fun u v ↦ by simp [hξval]
        ξ_comp_D := LinearMap.ext fun u ↦ by simp [hξval, hDval]
        leftMul_b₀ := fun _ ↦ by ext k; fin_cases k <;> simp
        rightMul_c₀ := fun _ ↦ by ext k; fin_cases k <;> simp
        ξ_b₀ := by simp [hξval], form_ξ_b₀ := fun u ↦ by simp [hξval]
        D_b₀ := by simp [hDval], form_ξ_c₀ := fun u ↦ by simp [hξval]
        D_c₀ := by simp [hDval] }
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp [hDval, (modelA2_2_mem_zero_iff u).mp hu]
    · simp only [hDval, (modelA2_2_mem_one_iff u).mp hu, modelA2_2Form_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_one, mul_zero, zero_mul, add_zero, zero_add, koszulSign_one_one, Units.neg_smul,
        one_smul, neg_neg]
      ring

end PropA22

end Papers.arxiv_2605_20775
