module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, D. Leites, "Gordan-Rankin-Cohen
   operators on the spaces of weighted densities in superdimension $1\vert 1$",
   arXiv:2603.08280v2, https://arxiv.org/abs/2603.08280v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_08280/README.md.
-/

public import Papers.arxiv_2603_08280.Osp12Embedding
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# $\mathfrak{osp}(1|2)$-Singular Vectors in $I(V^*_{\mu_1}) \otimes I(V^*_{\mu_2})$

Formalization of Section 2.2 (part 2, eqs. `\eqref{Sect1}`–`\eqref{Case3}`) of
V. Bovdi and D. Leites, *Gordan-Rankin-Cohen operators on the spaces of weighted densities in
superdimension $1\vert 1$* (`arXiv:2603.08280v2`), proved under standard Lean axioms:

1. **Induced $\mathfrak{osp}(1|2)$-module $I(V^*_\mu) \simeq R[K_1, K_\theta]/(K_1 - 2K_\theta^2)
   \otimes V^*_\mu \sim R[K_\theta] \otimes V^*_\mu$ (`\eqref{hmm}`)**: Abstract commutator
   derivation from the $\mathfrak{osp}(1|2)$ superbrackets (`Osp12Embedding.lean`), polynomial-pair
   realization `Osp12InducedModule R`, and Koszul-graded $\nabla_+$-action on the four spanning
   families of degree $-n$ in $I(V^*_{\mu_1}, V^*_{\mu_2}) = I(V^*_{\mu_1}) \otimes
   I(V^*_{\mu_2})$.
2. **Even-level $\mathfrak{osp}(1|2)$-singular vectors $v_{2n}$ (Case `(i)`, `\eqref{Sect1}`,
   `\eqref{Sect2}`)**: Exact equivalence `tensorNablaPlus_evenSingularCandidate_eq_zero_iff`,
   complete dimension classification `finrank_evenSingularSubmodule` via the universal bidiagonal
   kernel theorem `finrank_bidiagKer` ($\dim = 2$ iff $\mu_1 = a, \mu_2 = b$ with
   $1 \le a, b < n \le a + b$, and $\dim = 1$ otherwise), concrete witnesses, and counterexample
   `printed_sect2_rescaled_counterexample` for the rescaled coefficient in `\eqref{Sect2}`.
3. **Odd-level $\mathfrak{osp}(1|2)$-singular vectors $v_{2n+1}$ (Case `(ii)`, `\eqref{Sect4}`)**:
   Truncated `\eqref{Sect4}` classification across **Case `(ii)1`** (`\eqref{Case1}`),
   **Case `(ii)2`** (`\eqref{Case2}`), and **Case `(ii)3`** (`\eqref{Case3}`), together with the
   full-range candidate `fullOddSingularCandidate`, system `IsFullOddSingularSystem`, equivalence
   `tensorNablaPlus_fullOddSingularCandidate_eq_zero_iff`, exact dimension classification
   `finrank_fullOddSingularSubmodule` ($\dim = 2$ iff $\mu_1 = a, \mu_2 = b$ with
   $a, b \le n \le a + b$, and $\dim = 1$ otherwise), and counterexample
   `truncated_sect4_misses_bn_counterexample`.
-/

namespace Papers.arxiv_2603_08280

open Superalgebra LieSuperalgebra Polynomial
open scoped TensorProduct

public section

/-! ### Section 2.2 (part 2): Induced $\mathfrak{osp}(1|2)$-Module $I(V^*_\mu)$ -/

section Osp12InducedModule

/-- Commutator derivation of the `K_t`- and `∇_+`-actions on `(K_1)^m v` and `K_θ (K_1)^m v`
from the `osp(1|2)` superbrackets `[∇_+, K_1] = -2 ∇_-`, `[∇_+, ∇_-] = K_t`,
`[K_t, K_1] = -2 K_1`, `[K_t, ∇_-] = -∇_-`, `[K_1, ∇_-] = 0`, and `2 ∇_-^2 = K_1`. -/
theorem osp12_induced_module_actions_from_brackets {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (k1 kθ kt np : M →ₗ[R] M) (mu : R) (v : M)
    (h_np_k1 : ∀ m, np (k1 m) = k1 (np m) - (2 : R) • kθ m)
    (h_np_kθ : ∀ m, np (kθ m) = kt m - kθ (np m))
    (h_kt_k1 : ∀ m, kt (k1 m) = k1 (kt m) - (2 : R) • k1 m)
    (h_kt_kθ : ∀ m, kt (kθ m) = kθ (kt m) - kθ m)
    (h_k1_kθ : ∀ m, k1 (kθ m) = kθ (k1 m))
    (h_kθ_sq : ∀ m, (2 : R) • kθ (kθ m) = k1 m)
    (h_kt_v : kt v = mu • v) (h_np_v : np v = 0) :
    (∀ m : ℕ, kt ((k1 ^ m) v) = (mu - (2 * m : R)) • (k1 ^ m) v) ∧
    (∀ m : ℕ, kt (kθ ((k1 ^ m) v)) = (mu - (2 * m + 1 : R)) • kθ ((k1 ^ m) v)) ∧
    (∀ m : ℕ, np ((k1 ^ m) v) = -((2 * m : R) • kθ ((k1 ^ (m - 1)) v))) ∧
    (∀ m : ℕ, np (kθ ((k1 ^ m) v)) = (mu - (m : R)) • (k1 ^ m) v) := by
  have hkt_even : ∀ m : ℕ, kt ((k1 ^ m) v) = (mu - (2 * m : R)) • (k1 ^ m) v := fun m ↦ by
    induction m with
    | zero => simp [h_kt_v]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, h_kt_k1, ih, map_smul, Nat.cast_add, Nat.cast_one]; module
  have hnp_even : ∀ m : ℕ, np ((k1 ^ m) v) = -((2 * m : R) • kθ ((k1 ^ (m - 1)) v)) := fun m ↦ by
    induction m with
    | zero => simp [h_np_v]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, h_np_k1, ih, map_neg, map_smul, Nat.add_sub_cancel]
      cases m with
      | zero => simp [Nat.cast_one]
      | succ m =>
        rw [Nat.add_sub_cancel, h_k1_kθ, show k1 ((k1 ^ m) v) = (k1 ^ (m + 1)) v by
          rw [pow_succ', mul_apply_eq_comp], Nat.cast_add, Nat.cast_one]; module
  refine ⟨hkt_even, fun m ↦ by rw [h_kt_kθ, hkt_even m, map_smul]; module, hnp_even, fun m ↦ ?_⟩
  rw [h_np_kθ, hkt_even m, hnp_even m, map_neg, map_smul]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, mul_comm (2 : R) _, mul_smul, h_kθ_sq,
      ← mul_apply_eq_comp, ← pow_succ', Nat.cast_add, Nat.cast_one]; module

/-- Specialization of `osp12_induced_module_actions_from_brackets` to any representation
`ρ : WittSuperalgebra R 1 1 →ₗ[R] (M →ₗ[R] M)` of the embedded `osp(1|2)` subalgebra
`osp12Submodule R ⊂ k(1|1) ⊂ W_R(1, 1)`, using
`wittBracket_nablaMinus_nablaMinus`, `wittBracket_nablaPlus_nablaMinus`,
`wittBracket_ospEvenCartan_ospEvenNeg`, `wittBracket_ospEvenCartan_nablaMinus`, and
`wittBracket_ospEvenNeg_nablaMinus`. -/
theorem osp12_induced_module_actions_of_embedding {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (ρ : WittSuperalgebra R 1 1 →ₗ[R] (M →ₗ[R] M))
    (h_even_even : ∀ X ∈ osp12Submodule R, ∀ Y ∈ osp12Submodule R,
      X ∈ wittGrading R 1 1 0 → Y ∈ wittGrading R 1 1 0 →
      ρ (wittBracket R X Y) = ρ X * ρ Y - ρ Y * ρ X)
    (h_even_odd : ∀ X ∈ osp12Submodule R, ∀ Y ∈ osp12Submodule R,
      X ∈ wittGrading R 1 1 0 → Y ∈ wittGrading R 1 1 1 →
      ρ (wittBracket R X Y) = ρ X * ρ Y - ρ Y * ρ X)
    (h_odd_odd : ∀ X ∈ osp12Submodule R, ∀ Y ∈ osp12Submodule R,
      X ∈ wittGrading R 1 1 1 → Y ∈ wittGrading R 1 1 1 →
      ρ (wittBracket R X Y) = ρ X * ρ Y + ρ Y * ρ X)
    (mu : R) (v : M)
    (h_kt_v : ρ (ospEvenCartan R) v = mu • v) (h_np_v : ρ (nablaPlus R) v = 0) :
    (∀ m : ℕ, ρ (ospEvenCartan R) (((ρ (ospEvenNeg R)) ^ m) v) =
      (mu - (2 * m : R)) • ((ρ (ospEvenNeg R)) ^ m) v) ∧
    (∀ m : ℕ, ρ (ospEvenCartan R) (ρ (nablaMinus R) (((ρ (ospEvenNeg R)) ^ m) v)) =
      (mu - (2 * m + 1 : R)) • ρ (nablaMinus R) (((ρ (ospEvenNeg R)) ^ m) v)) ∧
    (∀ m : ℕ, ρ (nablaPlus R) (((ρ (ospEvenNeg R)) ^ m) v) =
      -((2 * m : R) • ρ (nablaMinus R) (((ρ (ospEvenNeg R)) ^ (m - 1)) v))) ∧
    (∀ m : ℕ, ρ (nablaPlus R) (ρ (nablaMinus R) (((ρ (ospEvenNeg R)) ^ m) v)) =
      (mu - (m : R)) • ((ρ (ospEvenNeg R)) ^ m) v) := by
  have hm : ospEvenNeg R ∈ osp12Submodule R ∧ ospEvenCartan R ∈ osp12Submodule R ∧
      nablaMinus R ∈ osp12Submodule R ∧ nablaPlus R ∈ osp12Submodule R :=
    ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp),
     Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
  have hg : ospEvenNeg R ∈ wittGrading R 1 1 0 ∧ ospEvenCartan R ∈ wittGrading R 1 1 0 ∧
      nablaMinus R ∈ wittGrading R 1 1 1 ∧ nablaPlus R ∈ wittGrading R 1 1 1 :=
    ⟨contactVectorField_mem_wittGrading one_mem_dpGrassmannGrading_zero,
     contactVectorField_mem_wittGrading coordT_mem_dpGrassmannGrading_zero,
     contactVectorField_mem_wittGrading coordTheta_mem_dpGrassmannGrading_one,
     contactVectorField_mem_wittGrading coordTTheta_mem_dpGrassmannGrading_one⟩
  have hkθ_sq : ∀ m : M, (2 : R) • ρ (nablaMinus R) (ρ (nablaMinus R) m) = ρ (ospEvenNeg R) m :=
    fun m ↦ by
      have hbr := h_odd_odd _ hm.2.2.1 _ hm.2.2.1 hg.2.2.1 hg.2.2.1
      rw [wittBracket_nablaMinus_nablaMinus] at hbr
      simpa [two_smul, LinearMap.add_apply, mul_apply_eq_comp] using
        (LinearMap.congr_fun hbr m).symm
  have h_np_kθ : ∀ m : M, ρ (nablaPlus R) (ρ (nablaMinus R) m) =
      ρ (ospEvenCartan R) m - ρ (nablaMinus R) (ρ (nablaPlus R) m) := fun m ↦ by
    have hbr := h_odd_odd _ hm.2.2.2 _ hm.2.2.1 hg.2.2.2 hg.2.2.1
    rw [wittBracket_nablaPlus_nablaMinus] at hbr
    have h := LinearMap.congr_fun hbr m
    simp only [LinearMap.add_apply, mul_apply_eq_comp] at h; rw [h]; abel
  have h_kt_k1 : ∀ m : M, ρ (ospEvenCartan R) (ρ (ospEvenNeg R) m) =
      ρ (ospEvenNeg R) (ρ (ospEvenCartan R) m) - (2 : R) • ρ (ospEvenNeg R) m := fun m ↦ by
    have hbr := h_even_even _ hm.2.1 _ hm.1 hg.2.1 hg.1
    rw [wittBracket_ospEvenCartan_ospEvenNeg, map_neg, map_smul] at hbr
    have h := (LinearMap.congr_fun hbr m).symm
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      mul_apply_eq_comp] at h; rw [sub_eq_iff_eq_add.mp h]; abel
  have h_kt_kθ : ∀ m : M, ρ (ospEvenCartan R) (ρ (nablaMinus R) m) =
      ρ (nablaMinus R) (ρ (ospEvenCartan R) m) - ρ (nablaMinus R) m := fun m ↦ by
    have hbr := h_even_odd _ hm.2.1 _ hm.2.2.1 hg.2.1 hg.2.2.1
    rw [wittBracket_ospEvenCartan_nablaMinus, map_neg] at hbr
    have h := (LinearMap.congr_fun hbr m).symm
    simp only [LinearMap.neg_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h
    rw [sub_eq_iff_eq_add.mp h]; abel
  have h_k1_kθ : ∀ m : M,
      ρ (ospEvenNeg R) (ρ (nablaMinus R) m) = ρ (nablaMinus R) (ρ (ospEvenNeg R) m) := fun m ↦ by
    have hbr := h_even_odd _ hm.1 _ hm.2.2.1 hg.1 hg.2.2.1
    rw [wittBracket_ospEvenNeg_nablaMinus, map_zero] at hbr
    have h := (LinearMap.congr_fun hbr m).symm
    simp only [LinearMap.zero_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h
    exact sub_eq_zero.mp h
  have h_np_k1 : ∀ m : M, ρ (nablaPlus R) (ρ (ospEvenNeg R) m) =
      ρ (ospEvenNeg R) (ρ (nablaPlus R) m) - (2 : R) • ρ (nablaMinus R) m := fun m ↦ by
    calc ρ (nablaPlus R) (ρ (ospEvenNeg R) m)
        = (2 : R) • ρ (nablaPlus R) (ρ (nablaMinus R) (ρ (nablaMinus R) m)) := by
            rw [← hkθ_sq, map_smul]
      _ = (2 : R) • ((ρ (nablaMinus R) (ρ (ospEvenCartan R) m) - ρ (nablaMinus R) m) -
            ρ (nablaMinus R) (ρ (ospEvenCartan R) m -
              ρ (nablaMinus R) (ρ (nablaPlus R) m))) := by rw [h_np_kθ, h_kt_kθ, h_np_kθ]
      _ = ρ (ospEvenNeg R) (ρ (nablaPlus R) m) - (2 : R) • ρ (nablaMinus R) m := by
          rw [map_sub (ρ (nablaMinus R)), sub_sub_sub_cancel_left, smul_sub, hkθ_sq]
  exact osp12_induced_module_actions_from_brackets (ρ (ospEvenNeg R)) (ρ (nablaMinus R))
    (ρ (ospEvenCartan R)) (ρ (nablaPlus R)) mu v
    h_np_k1 h_np_kθ h_kt_k1 h_kt_kθ h_k1_kθ hkθ_sq h_kt_v h_np_v

/-- Carrier for `I(V^*_μ) ≃ R[K_1, K_θ]/(K_1 - 2 K_θ^2) ⊗ V^*_μ ∼ R[K_θ] ⊗ V^*_μ`:
`(p, q)` encodes `∑_m p_m (K_1)^m v + ∑_m q_m K_θ (K_1)^m v`. -/
abbrev Osp12InducedModule (R : Type*) [CommRing R] := Polynomial R × Polynomial R

section InducedAPI

variable (R : Type*) [CommRing R]

/-- Even basis vector `(K_1)^m v` of degree `-2m` in `I(V^*_μ)`. -/
noncomputable def indEvenBasis (m : ℕ) : Osp12InducedModule R := (Polynomial.monomial m 1, 0)

/-- Odd basis vector `K_θ (K_1)^m v` of degree `-2m - 1` in `I(V^*_μ)`. -/
noncomputable def indOddBasis (m : ℕ) : Osp12InducedModule R := (0, Polynomial.monomial m 1)

/-- Action of `K_1 = 2 ∇_-^2` on `I(V^*_μ)` (`(p, q) ↦ (X p, X q)`). -/
noncomputable def indK1 : Osp12InducedModule R →ₗ[R] Osp12InducedModule R where
  toFun u := (X * u.1, X * u.2)
  map_add' _ _ := Prod.ext (by simp [mul_add]) (by simp [mul_add])
  map_smul' _ _ := Prod.ext (by simp) (by simp)

/-- Action of Cartan element `K_t` on `I(V^*_μ)` (`K_t v = μ v`). -/
noncomputable def indKt (mu : R) : Osp12InducedModule R →ₗ[R] Osp12InducedModule R where
  toFun u := (mu • u.1 - (2 : R) • (X * u.1.derivative),
    (mu - 1) • u.2 - (2 : R) • (X * u.2.derivative))
  map_add' _ _ := Prod.ext (by simp [mul_add]; module) (by simp [mul_add]; module)
  map_smul' _ _ := Prod.ext (by simp; module) (by simp; module)

/-- Action of odd raising generator `∇_+ = K_{tθ}` on `I(V^*_μ)`:
`(p, q) ↦ (μ q - X q', -2 p')`. -/
noncomputable def indNablaPlus (mu : R) : Osp12InducedModule R →ₗ[R] Osp12InducedModule R where
  toFun u := (mu • u.2 - X * u.2.derivative, -((2 : R) • u.1.derivative))
  map_add' _ _ := Prod.ext (by simp [mul_add]; module) (by simp; module)
  map_smul' _ _ := Prod.ext (by simp; module) (by simp; module)

/-- Parity involution `(-1)^{p(-)}` on `I(V^*_μ)`: `+1` on `(p, 0)` and `-1` on `(0, q)`. -/
noncomputable def indParitySign : Osp12InducedModule R →ₗ[R] Osp12InducedModule R where
  toFun u := (u.1, -u.2)
  map_add' _ _ := Prod.ext rfl (by simp [add_comm])
  map_smul' _ _ := Prod.ext rfl (by simp)

variable {R}

@[simp] theorem indK1_indEvenBasis (m : ℕ) :
    indK1 R (indEvenBasis R m) = indEvenBasis R (m + 1) :=
  Prod.ext (by simp [indK1, indEvenBasis, X_mul_monomial]) (by simp [indK1, indEvenBasis])

@[simp] theorem indK1_indOddBasis (m : ℕ) :
    indK1 R (indOddBasis R m) = indOddBasis R (m + 1) :=
  Prod.ext (by simp [indK1, indOddBasis]) (by simp [indK1, indOddBasis, X_mul_monomial])

@[simp] theorem indParitySign_indEvenBasis (m : ℕ) :
    indParitySign R (indEvenBasis R m) = indEvenBasis R m :=
  Prod.ext rfl (by simp [indParitySign, indEvenBasis])

@[simp] theorem indParitySign_indOddBasis (m : ℕ) :
    indParitySign R (indOddBasis R m) = -indOddBasis R m :=
  Prod.ext (by simp [indParitySign, indOddBasis]) rfl

/-- `∇_+((K_1)^m v) = -2m K_θ (K_1)^{m-1} v` in `I(V^*_μ)`. -/
@[simp] theorem indNablaPlus_indEvenBasis (mu : R) (m : ℕ) :
    indNablaPlus R mu (indEvenBasis R m) = -((2 * m : R) • indOddBasis R (m - 1)) := by
  cases m with
  | zero => refine Prod.ext ?_ ?_ <;> simp [indNablaPlus, indEvenBasis, indOddBasis]
  | succ m =>
    refine Prod.ext (by simp [indNablaPlus, indEvenBasis, indOddBasis]) ?_
    simp only [indNablaPlus, indEvenBasis, indOddBasis, LinearMap.coe_mk, AddHom.coe_mk,
      derivative_monomial, one_mul, Nat.add_sub_cancel, Prod.snd_neg, Prod.smul_snd,
      smul_monomial, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, mul_comm (2 : R)]

/-- `∇_+(K_θ (K_1)^m v) = (μ - m) (K_1)^m v` in `I(V^*_μ)`. -/
@[simp] theorem indNablaPlus_indOddBasis (mu : R) (m : ℕ) :
    indNablaPlus R mu (indOddBasis R m) = (mu - (m : R)) • indEvenBasis R m := by
  cases m with
  | zero => refine Prod.ext ?_ ?_ <;> simp [indNablaPlus, indOddBasis, indEvenBasis]
  | succ m =>
    refine Prod.ext ?_ (by simp [indNablaPlus, indOddBasis, indEvenBasis])
    simp only [indNablaPlus, indOddBasis, indEvenBasis, LinearMap.coe_mk, AddHom.coe_mk,
      derivative_monomial, one_mul, Nat.add_sub_cancel, Prod.smul_fst, X_mul_monomial,
      smul_monomial, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, ← map_sub]

@[simp] theorem indKt_indEvenBasis (mu : R) (m : ℕ) :
    indKt R mu (indEvenBasis R m) = (mu - (2 * m : R)) • indEvenBasis R m := by
  cases m with
  | zero => exact Prod.ext (by simp [indKt, indEvenBasis]) (by simp [indKt, indEvenBasis])
  | succ m =>
    refine Prod.ext ?_ (by simp [indKt, indEvenBasis])
    simp only [indKt, indEvenBasis, LinearMap.coe_mk, AddHom.coe_mk, derivative_monomial, one_mul,
      Nat.add_sub_cancel, Prod.smul_fst, X_mul_monomial, smul_monomial, smul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one, ← map_sub]

@[simp] theorem indKt_indOddBasis (mu : R) (m : ℕ) :
    indKt R mu (indOddBasis R m) = (mu - (2 * m + 1 : R)) • indOddBasis R m := by
  cases m with
  | zero => exact Prod.ext (by simp [indKt, indOddBasis]) (by simp [indKt, indOddBasis])
  | succ m =>
    refine Prod.ext (by simp [indKt, indOddBasis]) ?_
    simp only [indKt, indOddBasis, LinearMap.coe_mk, AddHom.coe_mk, derivative_monomial, one_mul,
      Nat.add_sub_cancel, Prod.smul_snd, X_mul_monomial, smul_monomial, smul_eq_mul, mul_one,
      ← map_sub]; congr 1; push_cast; ring

end InducedAPI

section InducedNablaMinus

/-- Action of `∇_- = K_θ` on `I(V^*_μ)` (`(p, q) ↦ (2⁻¹ X q, p)` since `2 ∇_-^2 = K_1`,
i.e. `K_θ^2 = (1/2) K_1`). -/
noncomputable def indNablaMinus (R : Type*) [Field R] [NeZero (2 : R)] :
    Osp12InducedModule R →ₗ[R] Osp12InducedModule R where
  toFun u := (((Units.mk0 (2 : R) (NeZero.ne 2))⁻¹ : R) • (X * u.2), u.1)
  map_add' _ _ := Prod.ext (by simp [mul_add, smul_add]) rfl
  map_smul' c _ := Prod.ext (by simp [smul_comm (2 : R)⁻¹ c]) rfl

variable {R : Type*} [Field R] [NeZero (2 : R)]

@[simp] theorem indNablaMinus_indEvenBasis (m : ℕ) :
    indNablaMinus R (indEvenBasis R m) = indOddBasis R m :=
  Prod.ext (by simp [indNablaMinus, indEvenBasis, indOddBasis]) rfl

@[simp] theorem indNablaMinus_indOddBasis (m : ℕ) :
    indNablaMinus R (indOddBasis R m) = (2 : R)⁻¹ • indEvenBasis R (m + 1) :=
  Prod.ext (by simp [indNablaMinus, indEvenBasis, indOddBasis, X_mul_monomial])
    (by simp [indNablaMinus, indEvenBasis, indOddBasis])

/-- Relation `2 ∇_-^2 = K_1` on `Osp12InducedModule R`. -/
theorem two_smul_indNablaMinus_sq (u : Osp12InducedModule R) :
    (2 : R) • indNablaMinus R (indNablaMinus R u) = indK1 R u := by
  refine Prod.ext ?_ ?_ <;>
    simp [indNablaMinus, indK1, smul_smul, mul_inv_cancel₀ (NeZero.ne (2 : R))]

/-- Supercommutator `[∇_+, ∇_-] = K_t` on `Osp12InducedModule R`. -/
theorem indNablaPlus_indNablaMinus_supercomm (mu : R) (u : Osp12InducedModule R) :
    indNablaPlus R mu (indNablaMinus R u) + indNablaMinus R (indNablaPlus R mu u) =
      indKt R mu u := by
  have h2 : (2 : R) * (2 : R)⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : R))
  have h2' : (2 : R)⁻¹ * (2 : R) = 1 := inv_mul_cancel₀ (NeZero.ne (2 : R))
  exact Prod.ext
    (by simp only [Prod.fst_add, indNablaPlus, indNablaMinus, indKt, LinearMap.coe_mk,
          AddHom.coe_mk, Units.val_mk0, mul_neg, mul_smul_comm, smul_neg, smul_smul, h2',
          one_smul]; module)
    (by simp only [Prod.snd_add, indNablaPlus, indNablaMinus, indKt, LinearMap.coe_mk,
          AddHom.coe_mk, Units.val_mk0, derivative_smul, derivative_mul, derivative_X, one_mul,
          smul_smul, h2, one_smul]; module)

/-- Commutator `[∇_+, K_1] = -2 ∇_-` on `Osp12InducedModule R`. -/
theorem indNablaPlus_indK1_comm (mu : R) (u : Osp12InducedModule R) :
    indNablaPlus R mu (indK1 R u) - indK1 R (indNablaPlus R mu u) =
      -((2 : R) • indNablaMinus R u) := by
  have h2 : (2 : R) * (2 : R)⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : R))
  exact Prod.ext
    (by simp only [Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, indNablaPlus, indK1, indNablaMinus,
          LinearMap.coe_mk, AddHom.coe_mk, Units.val_mk0, derivative_mul, derivative_X, one_mul,
          mul_add, mul_sub, mul_smul_comm, smul_smul, h2, one_smul]; abel)
    (by simp only [Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, indNablaPlus, indK1, indNablaMinus,
          LinearMap.coe_mk, AddHom.coe_mk, Units.val_mk0, derivative_mul, derivative_X, one_mul,
          smul_add, mul_neg, mul_smul_comm]; abel)

end InducedNablaMinus

end Osp12InducedModule

/-! ### Koszul-Graded Action of $\nabla_+$ on $I(V^*_{\mu_1}, V^*_{\mu_2})$ -/

section TensorAction

variable (R : Type*) [CommRing R]

/-- Koszul-graded action of odd generator `∇_+` on `I(V^*_{μ_1}) ⊗_R I(V^*_{μ_2})`:
`∇_+(x ⊗ y) = (∇_+ x) ⊗ y + (-1)^{p(x)} x ⊗ (∇_+ y)`. -/
noncomputable def tensorNablaPlus (mu1 mu2 : R) :
    (Osp12InducedModule R ⊗[R] Osp12InducedModule R) →ₗ[R]
      (Osp12InducedModule R ⊗[R] Osp12InducedModule R) :=
  TensorProduct.map (indNablaPlus R mu1) LinearMap.id +
    TensorProduct.map (indParitySign R) (indNablaPlus R mu2)

variable {R}

theorem tensorNablaPlus_tmul (mu1 mu2 : R) (x y : Osp12InducedModule R) :
    tensorNablaPlus R mu1 mu2 (x ⊗ₜ[R] y) =
      indNablaPlus R mu1 x ⊗ₜ[R] y + indParitySign R x ⊗ₜ[R] indNablaPlus R mu2 y := by
  simp [tensorNablaPlus]

/-- Action of `∇_+` on `(K_1')^i v ⊗ (K_1'')^{n-i} w` (even `⊗` even). -/
theorem tensorNablaPlus_even_even (mu1 mu2 : R) (n i : ℕ) :
    tensorNablaPlus R mu1 mu2 (indEvenBasis R i ⊗ₜ[R] indEvenBasis R (n - i)) =
      -((2 * i : R) • (indOddBasis R (i - 1) ⊗ₜ[R] indEvenBasis R (n - i))) -
        ((2 * (n - i : ℕ) : R) • (indEvenBasis R i ⊗ₜ[R] indOddBasis R (n - i - 1))) := by
  rw [tensorNablaPlus_tmul, indNablaPlus_indEvenBasis, indParitySign_indEvenBasis,
    indNablaPlus_indEvenBasis, TensorProduct.neg_tmul, TensorProduct.smul_tmul',
    TensorProduct.tmul_neg, TensorProduct.tmul_smul, sub_eq_add_neg]

/-- Action of `∇_+` on `K_θ'(K_1')^i v ⊗ K_θ''(K_1'')^{n-i-1} w` (odd `⊗` odd, with Koszul sign
`-1` from passing odd `∇_+` across odd `K_θ'(K_1')^i v`). -/
theorem tensorNablaPlus_odd_odd (mu1 mu2 : R) (n i : ℕ) :
    tensorNablaPlus R mu1 mu2 (indOddBasis R i ⊗ₜ[R] indOddBasis R (n - i - 1)) =
      (mu1 - (i : R)) • (indEvenBasis R i ⊗ₜ[R] indOddBasis R (n - i - 1)) +
        (((n - i - 1 : ℕ) : R) - mu2) • (indOddBasis R i ⊗ₜ[R] indEvenBasis R (n - i - 1)) := by
  rw [tensorNablaPlus_tmul, indNablaPlus_indOddBasis, indParitySign_indOddBasis,
    indNablaPlus_indOddBasis, TensorProduct.smul_tmul', TensorProduct.neg_tmul,
    TensorProduct.tmul_smul, ← neg_smul, neg_sub]

/-- Action of `∇_+` on `K_θ'(K_1')^i v ⊗ (K_1'')^{n-i} w` (odd `⊗` even). -/
theorem tensorNablaPlus_odd_even (mu1 mu2 : R) (n i : ℕ) :
    tensorNablaPlus R mu1 mu2 (indOddBasis R i ⊗ₜ[R] indEvenBasis R (n - i)) =
      (mu1 - (i : R)) • (indEvenBasis R i ⊗ₜ[R] indEvenBasis R (n - i)) +
        ((2 * (n - i : ℕ) : R) • (indOddBasis R i ⊗ₜ[R] indOddBasis R (n - i - 1))) := by
  rw [tensorNablaPlus_tmul, indNablaPlus_indOddBasis, indParitySign_indOddBasis,
    indNablaPlus_indEvenBasis, TensorProduct.smul_tmul', TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, TensorProduct.tmul_smul, neg_neg]

/-- Action of `∇_+` on `(K_1')^i v ⊗ K_θ''(K_1'')^{n-i} w` (even `⊗` odd). -/
theorem tensorNablaPlus_even_odd (mu1 mu2 : R) (n i : ℕ) :
    tensorNablaPlus R mu1 mu2 (indEvenBasis R i ⊗ₜ[R] indOddBasis R (n - i)) =
      -((2 * i : R) • (indOddBasis R (i - 1) ⊗ₜ[R] indOddBasis R (n - i))) +
        (mu2 - ((n - i : ℕ) : R)) • (indEvenBasis R i ⊗ₜ[R] indEvenBasis R (n - i)) := by
  rw [tensorNablaPlus_tmul, indNablaPlus_indEvenBasis, indParitySign_indEvenBasis,
    indNablaPlus_indOddBasis, TensorProduct.neg_tmul, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

private noncomputable def coeffComp (isOdd : Bool) (k : ℕ) : Osp12InducedModule R →ₗ[R] R where
  toFun u := (if isOdd then u.2 else u.1).coeff k
  map_add' _ _ := by cases isOdd <;> simp
  map_smul' _ _ := by cases isOdd <;> simp

private noncomputable def evalBasis (b1 b2 : Bool) (k l : ℕ) :
    (Osp12InducedModule R ⊗[R] Osp12InducedModule R) →ₗ[R] R :=
  TensorProduct.lift
    ((LinearMap.mul R R).comp (coeffComp b1 k) |>.flip.comp (coeffComp b2 l)).flip

private theorem evalBasis_tmul (b1 b2 : Bool) (k l : ℕ) (x y : Osp12InducedModule R) :
    evalBasis b1 b2 k l (x ⊗ₜ[R] y) =
      (if b1 then x.2 else x.1).coeff k * (if b2 then y.2 else y.1).coeff l := rfl

private theorem sum_evenOdd_oddEven_eq_zero_iff {n : ℕ} (α β : Fin n → R) :
    (∑ k : Fin n, α k • (indEvenBasis R k.1 ⊗ₜ[R] indOddBasis R (n - 1 - k.1))) +
      (∑ k : Fin n, β k • (indOddBasis R k.1 ⊗ₜ[R] indEvenBasis R (n - 1 - k.1))) = 0 ↔
      α = 0 ∧ β = 0 := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩, by rintro ⟨rfl, rfl⟩; simp⟩
  · have h1 := congrArg (evalBasis false true j.1 (n - 1 - j.1)) h
    simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero, evalBasis_tmul,
      Bool.false_eq_true, ↓reduceIte, indEvenBasis, indOddBasis, coeff_zero, mul_zero,
      Finset.sum_const_zero, add_zero] at h1
    rw [Finset.sum_eq_single j (fun i _ hne ↦ by simp [coeff_monomial, Fin.val_ne_of_ne hne])
      (by simp)] at h1; simpa [coeff_monomial] using h1
  · have h2 := congrArg (evalBasis true false j.1 (n - 1 - j.1)) h
    simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero, evalBasis_tmul,
      Bool.false_eq_true, ↓reduceIte, indEvenBasis, indOddBasis, coeff_zero, mul_zero,
      Finset.sum_const_zero, zero_add] at h2
    rw [Finset.sum_eq_single j (fun i _ hne ↦ by simp [coeff_monomial, Fin.val_ne_of_ne hne])
      (by simp)] at h2; simpa [coeff_monomial] using h2

private theorem sum_evenEven_oddOdd_eq_zero_iff {n : ℕ} (α : Fin (n + 1) → R) (β : Fin n → R) :
    (∑ k : Fin (n + 1), α k • (indEvenBasis R k.1 ⊗ₜ[R] indEvenBasis R (n - k.1))) +
      (∑ k : Fin n, β k • (indOddBasis R k.1 ⊗ₜ[R] indOddBasis R (n - 1 - k.1))) = 0 ↔
      α = 0 ∧ β = 0 := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩, by rintro ⟨rfl, rfl⟩; simp⟩
  · have h1 := congrArg (evalBasis false false j.1 (n - j.1)) h
    simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero, evalBasis_tmul,
      Bool.false_eq_true, ↓reduceIte, indEvenBasis, indOddBasis, coeff_zero, zero_mul] at h1
    rw [Finset.sum_eq_single j (fun i _ hne ↦ by simp [coeff_monomial, Fin.val_ne_of_ne hne])
      (by simp)] at h1; simpa [coeff_monomial] using h1
  · have h2 := congrArg (evalBasis true true j.1 (n - 1 - j.1)) h
    simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero, evalBasis_tmul,
      ↓reduceIte, indEvenBasis, indOddBasis, coeff_zero, zero_mul] at h2
    rw [Finset.sum_eq_single j (fun i _ hne ↦ by simp [coeff_monomial, Fin.val_ne_of_ne hne])
      (by simp)] at h2; simpa [coeff_monomial] using h2

end TensorAction

/-! ### Universal Bidiagonal Kernel Classification -/

section BidiagonalKernel

/-- Kernel submodule of a bidiagonal linear recurrence
`α i * x_i + β i * x_{i+1} = 0` (`0 ≤ i < m`) in `Fin (m + 1) → R`. -/
def bidiagKer (R : Type*) [Field R] (m : ℕ) (α β : Fin m → R) :
    Submodule R (Fin (m + 1) → R) where
  carrier := {x | ∀ i : Fin m, α i * x i.castSucc + β i * x i.succ = 0}
  zero_mem' _ := by simp
  add_mem' ha hb i := by simp only [Pi.add_apply, mul_add]; linear_combination ha i + hb i
  smul_mem' s _ ha i := by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination s * ha i

private def bidiagMap {R : Type*} [Field R] {m : ℕ} (α β : Fin m → R) :
    (Fin (m + 1) → R) →ₗ[R] (Fin m → R) where
  toFun x i := α i * x i.castSucc + β i * x i.succ
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]; ring
  map_smul' _ _ := funext fun _ ↦ by simp [mul_add]; ring

private noncomputable def solveBwd {R : Type*} [Field R] {m : ℕ}
    (α β y : Fin m → R) (b : ℕ) (v : R) : ℕ → R
  | 0 => v
  | d + 1 => if h : b - (d + 1) < m then
      (y ⟨b - (d + 1), h⟩ - β ⟨b - (d + 1), h⟩ * solveBwd α β y b v d) / α ⟨b - (d + 1), h⟩
    else 0

private theorem solveBwd_step {R : Type*} [Field R] {m : ℕ}
    (α β y : Fin m → R) (b : ℕ) (v : R) (i : Fin m) (hib : i.1 < b) (hα : α i ≠ 0) :
    α i * solveBwd α β y b v (b - i.1) + β i * solveBwd α β y b v (b - (i.1 + 1)) = y i := by
  rw [show b - i.1 = (b - (i.1 + 1)) + 1 by omega, solveBwd]
  simp only [show b - (b - (i.1 + 1) + 1) = i.1 by omega, i.2, ↓reduceDIte, Fin.eta]
  field_simp [hα]; ring

private noncomputable def solveFwd {R : Type*} [Field R] {m : ℕ}
    (α β y : Fin m → R) (a : ℕ) (v : R) : ℕ → R
  | 0 => v
  | d + 1 => if h : a + d < m then
      (y ⟨a + d, h⟩ - α ⟨a + d, h⟩ * solveFwd α β y a v d) / β ⟨a + d, h⟩
    else 0

private theorem solveFwd_step {R : Type*} [Field R] {m : ℕ}
    (α β y : Fin m → R) (a : ℕ) (v : R) (i : Fin m) (hai : a ≤ i.1) (hβ : β i ≠ 0) :
    α i * solveFwd α β y a v (i.1 - a) + β i * solveFwd α β y a v (i.1 + 1 - a) = y i := by
  rw [show i.1 + 1 - a = (i.1 - a) + 1 by omega, solveFwd]
  simp only [show a + (i.1 - a) = i.1 by omega, i.2, ↓reduceDIte, Fin.eta]
  field_simp [hβ]; ring

private noncomputable def bidiagWeight {R : Type*} [Field R] {m : ℕ}
    (α β : Fin m → R) (i0 : ℕ) : ℕ → R
  | 0 => 1
  | d + 1 => if h : i0 + d + 1 < m then
      -(bidiagWeight α β i0 d * β ⟨i0 + d, by omega⟩) / α ⟨i0 + d + 1, h⟩
    else 0

private theorem ne_zero_of_uniq {R : Type*} [Field R] {m : ℕ} {f : Fin m → R} {k : Fin m}
    (hf : ∀ i j, f i = 0 → f j = 0 → i = j) (hk : f k = 0) {i : Fin m} (hne : i.1 ≠ k.1) :
    f i ≠ 0 := fun h ↦ hne (congrArg Fin.val (hf _ _ h hk))

private theorem bidiagWeight_ne_zero {R : Type*} [Field R] {m : ℕ}
    {α β : Fin m → R} {i0 j0 : Fin m}
    (hα : ∀ i j, α i = 0 → α j = 0 → i = j) (hβ : ∀ i j, β i = 0 → β j = 0 → i = j)
    (hα0 : α i0 = 0) (hβ0 : β j0 = 0) :
    ∀ d, i0.1 + d ≤ j0.1 → bidiagWeight α β i0.1 d ≠ 0 := by
  intro d; induction d with
  | zero => intro _; simp [bidiagWeight]
  | succ d ih =>
    intro hd; have hlt : i0.1 + d + 1 < m := by have := j0.2; omega
    simp only [bidiagWeight, hlt, ↓reduceDIte]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (ih (by omega))
      (ne_zero_of_uniq hβ hβ0 (i := ⟨i0.1 + d, by omega⟩) (by simp; omega))))
      (ne_zero_of_uniq hα hα0 (i := ⟨i0.1 + d + 1, hlt⟩) (by simp; omega))

/-- Exact dimension of `bidiagKer R m α β` when each of `α` and `β` vanishes at most once:
`dim = 2` iff there exist `i ≤ j` with `α i = 0` and `β j = 0`, and `dim = 1` otherwise. -/
theorem finrank_bidiagKer {R : Type*} [Field R] {m : ℕ} {α β : Fin m → R}
    [Decidable (∃ i j : Fin m, α i = 0 ∧ β j = 0 ∧ i.1 ≤ j.1)]
    (hα : ∀ i j, α i = 0 → α j = 0 → i = j) (hβ : ∀ i j, β i = 0 → β j = 0 → i = j) :
    Module.finrank R (bidiagKer R m α β) =
      if (∃ i j : Fin m, α i = 0 ∧ β j = 0 ∧ i.1 ≤ j.1) then 2 else 1 := by
  classical
  have hker : bidiagKer R m α β = LinearMap.ker (bidiagMap α β) := by
    ext x; simp [bidiagKer, bidiagMap, funext_iff]
  rw [hker]
  have hrnM := Submodule.finrank_quotient_add_finrank (LinearMap.ker (bidiagMap α β))
  rw [(bidiagMap α β).quotKerEquivRange.finrank_eq, Module.finrank_fin_fun] at hrnM
  split_ifs with hres
  · rcases hres with ⟨i0, j0, hα0, hβ0, hij⟩
    let L := j0.1 - i0.1
    let φ : (Fin m → R) →ₗ[R] R :=
      { toFun y := ∑ d ∈ Finset.range (L + 1),
          if h : i0.1 + d < m then bidiagWeight α β i0.1 d * y ⟨i0.1 + d, h⟩ else 0
        map_add' _ _ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_add]
        map_smul' _ _ := by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_left_comm] }
    have hφ_range : ∀ x, φ (bidiagMap α β x) = 0 := fun x ↦ by
      let G : ℕ → R
        | 0 => 0
        | d + 1 => if h : i0.1 + d < m then
            bidiagWeight α β i0.1 d * β ⟨i0.1 + d, h⟩ * x ⟨i0.1 + d + 1, by omega⟩ else 0
      have htele : φ (bidiagMap α β x) = ∑ d ∈ Finset.range (L + 1), (G (d + 1) - G d) := by
        change (∑ d ∈ Finset.range (L + 1), _) = _
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdL : d ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hlt : i0.1 + d < m := by have := j0.2; omega
        cases d with
        | zero =>
          simp only [G, bidiagMap, LinearMap.coe_mk, AddHom.coe_mk, add_zero, i0.2, ↓reduceDIte,
            Fin.eta, hα0, zero_mul, zero_add, sub_zero, mul_assoc]; rfl
        | succ d =>
          have h2 : i0.1 + d < m := by omega
          have h1 : i0.1 + d + 1 < m := by omega
          simp only [G, hlt, h2, ↓reduceDIte, bidiagMap, LinearMap.coe_mk, AddHom.coe_mk,
            Fin.castSucc_mk, Fin.succ_mk, bidiagWeight, h1]
          have hne := ne_zero_of_uniq hα hα0 (i := ⟨i0.1 + d + 1, h1⟩) (by simp; omega)
          have heq1 : (⟨i0.1 + (d + 1), hlt⟩ : Fin m) = ⟨i0.1 + d + 1, h1⟩ := by ext; simp; omega
          have heq2 : (⟨i0.1 + (d + 1), by omega⟩ : Fin (m + 1)) =
              ⟨i0.1 + d + 1, by omega⟩ := by ext; simp; omega
          rw [heq1, heq2]; field_simp [hne]; ring
      rw [htele, Finset.sum_range_sub]
      simp [G, show i0.1 + L = j0.1 by omega, j0.2, hβ0]
    have hrange_eq : LinearMap.range (bidiagMap α β) = LinearMap.ker φ := by
      refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact hφ_range x) fun y hy ↦ ?_
      let x : Fin (m + 1) → R := fun k ↦
        if k.1 ≤ i0.1 then solveBwd α β y i0.1 0 (i0.1 - k.1)
        else if k.1 ≤ j0.1 then solveFwd α β y i0.1 0 (k.1 - i0.1)
        else solveFwd α β y (j0.1 + 1) 0 (k.1 - (j0.1 + 1))
      have hne_j0 : ∀ i : Fin m, i ≠ j0 → bidiagMap α β x i = y i := fun i hij' ↦ by
        simp only [bidiagMap, LinearMap.coe_mk, AddHom.coe_mk, x, Fin.val_castSucc, Fin.val_succ]
        have hijv : i.1 ≠ j0.1 := fun h ↦ hij' (Fin.ext h)
        by_cases hlt : i.1 < i0.1
        · simp only [show i.1 ≤ i0.1 by omega, show i.1 + 1 ≤ i0.1 by omega, ↓reduceIte]
          exact solveBwd_step α β y i0.1 0 i hlt (ne_zero_of_uniq hα hα0 (by omega))
        · by_cases hmid : i.1 < j0.1
          · by_cases hi0 : i.1 = i0.1
            · have hs := solveFwd_step α β y i0.1 0 i (by omega) (ne_zero_of_uniq hβ hβ0 hijv)
              simp only [hi0, Nat.sub_self, solveFwd] at hs
              simpa [hi0, show ¬(i0.1 + 1 ≤ i0.1) by omega, show i0.1 + 1 ≤ j0.1 by omega,
                solveBwd] using hs
            · simp only [show ¬(i.1 ≤ i0.1) by omega, show ¬(i.1 + 1 ≤ i0.1) by omega,
                show i.1 ≤ j0.1 by omega, show i.1 + 1 ≤ j0.1 by omega, ↓reduceIte]
              exact solveFwd_step α β y i0.1 0 i (by omega) (ne_zero_of_uniq hβ hβ0 hijv)
          · simp only [show ¬(i.1 ≤ i0.1) by omega, show ¬(i.1 + 1 ≤ i0.1) by omega,
              show ¬(i.1 ≤ j0.1) by omega, show ¬(i.1 + 1 ≤ j0.1) by omega, ↓reduceIte]
            exact solveFwd_step α β y (j0.1 + 1) 0 i (by omega) (ne_zero_of_uniq hβ hβ0 hijv)
      refine ⟨x, funext fun i ↦ ?_⟩
      by_cases hij' : i = j0
      · rw [hij']
        have hdiff : bidiagWeight α β i0.1 L * (bidiagMap α β x j0 - y j0) = 0 := by
          have h0 : φ (bidiagMap α β x - y) = 0 := by rw [map_sub, hφ_range x, hy, sub_self]
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply] at h0
          rw [Finset.sum_range_succ, Finset.sum_eq_zero fun d hd ↦ ?_] at h0
          · simpa [show i0.1 + L = j0.1 by omega, j0.2] using h0
          · have hdL := Finset.mem_range.mp hd; split_ifs with h
            · rw [hne_j0 _ (show (⟨i0.1 + d, h⟩ : Fin m) ≠ j0 by
                intro he; have := congrArg Fin.val he; simp at this; omega), sub_self, mul_zero]
            · rfl
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
          (bidiagWeight_ne_zero hα hβ hα0 hβ0 L (by omega)))
      · exact hne_j0 i hij'
    have hφ_surj : Function.Surjective φ := fun r ↦ ⟨r • Pi.single i0 1, by
      rw [map_smul, smul_eq_mul, show φ (Pi.single i0 1) = 1 by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single 0 (fun d _ hd0 ↦ by
          split_ifs with h
          · simp [Pi.single_eq_of_ne (show (⟨i0.1 + d, h⟩ : Fin m) ≠ i0 by
              intro he; have := congrArg Fin.val he; simp at this; omega)]
          · rfl) (by simp)]
        simp [bidiagWeight, i0.2], mul_one]⟩
    have hrnφ := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
    rw [hrange_eq] at hrnM
    rw [φ.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top.mpr hφ_surj, finrank_top,
      Module.finrank_self, Module.finrank_fin_fun] at hrnφ
    have := i0.2; omega
  · have hsurj : Function.Surjective (bidiagMap α β) := fun y ↦ by
      by_cases hαex : ∃ i0 : Fin m, α i0 = 0
      · by_cases hβex : ∃ j0 : Fin m, β j0 = 0
        · rcases hαex with ⟨i0, hα0⟩; rcases hβex with ⟨j0, hβ0⟩
          have hji : j0.1 < i0.1 := by by_contra hle; exact hres ⟨i0, j0, hα0, hβ0, by omega⟩
          have hαn := fun i hi ↦ ne_zero_of_uniq hα hα0 (i := i) hi
          have hβn := fun i hi ↦ ne_zero_of_uniq hβ hβ0 (i := i) hi
          refine ⟨fun k ↦
            if k.1 ≤ j0.1 then solveBwd α β y j0.1 (y j0 / α j0) (j0.1 - k.1)
            else if k.1 ≤ i0.1 then solveFwd α β y (j0.1 + 1) 0 (k.1 - (j0.1 + 1))
            else solveFwd α β y (i0.1 + 1) (y i0 / β i0) (k.1 - (i0.1 + 1)), funext fun i ↦ ?_⟩
          simp only [bidiagMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, Fin.val_succ]
          by_cases h1 : i.1 < j0.1
          · simp only [show i.1 ≤ j0.1 by omega, show i.1 + 1 ≤ j0.1 by omega, ↓reduceIte]
            exact solveBwd_step α β y j0.1 (y j0 / α j0) i h1 (hαn i (by omega))
          · by_cases h2 : i.1 = j0.1
            · rw [show i = j0 from Fin.ext h2]
              simp only [le_refl, ↓reduceIte, Nat.sub_self, solveBwd, hβ0, zero_mul, add_zero]
              exact mul_div_cancel₀ _ (hαn j0 (by omega))
            · by_cases h3 : i.1 < i0.1
              · simp only [show ¬(i.1 ≤ j0.1) by omega, show ¬(i.1 + 1 ≤ j0.1) by omega,
                  show i.1 ≤ i0.1 by omega, show i.1 + 1 ≤ i0.1 by omega, ↓reduceIte]
                exact solveFwd_step α β y (j0.1 + 1) 0 i (by omega) (hβn i (by omega))
              · by_cases h4 : i.1 = i0.1
                · rw [show i = i0 from Fin.ext h4]
                  simp only [show ¬(i0.1 + 1 ≤ j0.1) by omega, show ¬(i0.1 + 1 ≤ i0.1) by omega,
                    ↓reduceIte, Nat.sub_self, solveFwd, hα0, zero_mul, zero_add]
                  exact mul_div_cancel₀ _ (hβn i0 (by omega))
                · simp only [show ¬(i.1 ≤ j0.1) by omega, show ¬(i.1 + 1 ≤ j0.1) by omega,
                    show ¬(i.1 ≤ i0.1) by omega, show ¬(i.1 + 1 ≤ i0.1) by omega, ↓reduceIte]
                  exact solveFwd_step α β y (i0.1 + 1) (y i0 / β i0) i (by omega) (hβn i (by omega))
        · push Not at hβex
          exact ⟨fun k ↦ solveFwd α β y 0 0 k.1, funext fun i ↦ by
            simpa [bidiagMap] using solveFwd_step α β y 0 0 i (Nat.zero_le _) (hβex i)⟩
      · push Not at hαex
        exact ⟨fun k ↦ solveBwd α β y m 0 (m - k.1), funext fun i ↦
          solveBwd_step α β y m 0 i i.2 (hαex i)⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hrnM; omega

end BidiagonalKernel

/-! ### Case `(i)`: Even-Level Singular Vectors $v_{2n}$ (`\eqref{Sect1}`–`\eqref{Hek00}`) -/

section EvenSingularVectors

private theorem factorial_prod_ne_zero {R : Type*} [Field R] [CharZero R] (a b : ℕ) :
    ((a.factorial * b.factorial : ℕ) : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b))

variable (R : Type*) [Field R] [CharZero R]

/-- Candidate degree-`(-2n)` vector `v_{2n}` in `I(V^*_{μ_1}) ⊗ I(V^*_{μ_2})`:
`∑_{0 ≤ i ≤ n} (c_i / (i!(n-i)!)) (K_1')^i v ⊗ (K_1'')^{n-i} w +
 ∑_{0 ≤ i ≤ n-1} (e_i / (i!(n-1-i)!)) K_θ'(K_1')^i v ⊗ K_θ''(K_1'')^{n-1-i} w`. -/
noncomputable def evenSingularCandidate (n : ℕ) (c : Fin (n + 1) → R) (e : Fin n → R) :
    Osp12InducedModule R ⊗[R] Osp12InducedModule R :=
  (∑ i : Fin (n + 1),
    (c i * ((Units.mk0 ((i.1.factorial * (n - i.1).factorial : ℕ) : R)
        (factorial_prod_ne_zero i.1 (n - i.1)))⁻¹ : R)) •
      (indEvenBasis R i.1 ⊗ₜ[R] indEvenBasis R (n - i.1))) +
  (∑ i : Fin n,
    (e i * ((Units.mk0 ((i.1.factorial * (n - 1 - i.1).factorial : ℕ) : R)
        (factorial_prod_ne_zero i.1 (n - 1 - i.1)))⁻¹ : R)) •
      (indOddBasis R i.1 ⊗ₜ[R] indOddBasis R (n - 1 - i.1)))

/-- Linear system for `∇_+(v_{2n}) = 0`:
`(μ_1 - i) e_i = 2 c_i` and `((n - i - 1) - μ_2) e_i = 2 c_{i+1}` for `0 ≤ i ≤ n - 1`. -/
@[expose] def IsEvenSingularSystem (mu1 mu2 : R) (n : ℕ)
    (c : Fin (n + 1) → R) (e : Fin n → R) : Prop :=
  ∀ i : Fin n,
    (mu1 - (i.1 : R)) * e i = 2 * c i.castSucc ∧
      (((n - i.1 - 1 : ℕ) : R) - mu2) * e i = 2 * c i.succ

/-- Solution submodule of `IsEvenSingularSystem` in `(Fin (n + 1) → R) × (Fin n → R)`. -/
def evenSingularSubmodule (mu1 mu2 : R) (n : ℕ) :
    Submodule R ((Fin (n + 1) → R) × (Fin n → R)) where
  carrier := {p | IsEvenSingularSystem R mu1 mu2 n p.1 p.2}
  zero_mem' _ := by simp
  add_mem' ha hb i := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add]
    exact ⟨by linear_combination (ha i).1 + (hb i).1, by linear_combination (ha i).2 + (hb i).2⟩
  smul_mem' s _ ha i := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination s * (ha i).1, by linear_combination s * (ha i).2⟩

variable {R}

private theorem tensorNablaPlus_evenSingularCandidate_eq_sum
    (mu1 mu2 : R) (n : ℕ) (c : Fin (n + 1) → R) (e : Fin n → R) :
    tensorNablaPlus R mu1 mu2 (evenSingularCandidate R n c e) =
      (∑ k : Fin n,
        (((mu1 - (k.1 : R)) * e k - 2 * c k.castSucc) /
          ((k.1.factorial * (n - 1 - k.1).factorial : ℕ) : R)) •
          (indEvenBasis R k.1 ⊗ₜ[R] indOddBasis R (n - 1 - k.1))) +
      (∑ k : Fin n,
        (((((n - k.1 - 1 : ℕ) : R) - mu2) * e k - 2 * c k.succ) /
          ((k.1.factorial * (n - 1 - k.1).factorial : ℕ) : R)) •
          (indOddBasis R k.1 ⊗ₜ[R] indEvenBasis R (n - 1 - k.1))) := by
  have hodd : ∀ k : Fin n,
      tensorNablaPlus R mu1 mu2 (indOddBasis R k.1 ⊗ₜ[R] indOddBasis R (n - 1 - k.1)) =
        (mu1 - (k.1 : R)) • (indEvenBasis R k.1 ⊗ₜ[R] indOddBasis R (n - 1 - k.1)) +
          (((n - k.1 - 1 : ℕ) : R) - mu2) •
            (indOddBasis R k.1 ⊗ₜ[R] indEvenBasis R (n - 1 - k.1)) := fun k ↦ by
    simpa [Nat.sub_right_comm] using tensorNablaPlus_odd_odd mu1 mu2 n k.1
  simp only [evenSingularCandidate, Units.val_mk0, ← div_eq_mul_inv, map_add, map_sum, map_smul,
    tensorNablaPlus_even_even, hodd, smul_add, smul_sub, smul_neg, smul_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin (n + 1),
      ((c i / ((i.1.factorial * (n - i.1).factorial : ℕ) : R)) * (2 * (i.1 : R))) •
        (indOddBasis R (i.1 - 1) ⊗ₜ[R] indEvenBasis R (n - i.1))) =
      ∑ k : Fin n, (2 * c k.succ / ((k.1.factorial * (n - 1 - k.1).factorial : ℕ) : R)) •
        (indOddBasis R k.1 ⊗ₜ[R] indEvenBasis R (n - 1 - k.1)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_smul, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.add_sub_cancel]; rw [show n - (k.1 + 1) = n - 1 - k.1 by omega]; congr 1
    rw [show (((k.1 + 1).factorial * (n - 1 - k.1).factorial : ℕ) : R) =
      ((k.1 + 1 : ℕ) : R) * ((k.1.factorial * (n - 1 - k.1).factorial : ℕ) : R) by
        rw [Nat.factorial_succ]; push_cast; ring]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (show k.1 + 1 ≠ 0 by omega),
      factorial_prod_ne_zero (R := R) k.1 (n - 1 - k.1)]
  have h2 : (∑ i : Fin (n + 1),
      ((c i / ((i.1.factorial * (n - i.1).factorial : ℕ) : R)) * (2 * ((n - i.1 : ℕ) : R))) •
        (indEvenBasis R i.1 ⊗ₜ[R] indOddBasis R (n - i.1 - 1))) =
      ∑ k : Fin n, (2 * c k.castSucc / ((k.1.factorial * (n - 1 - k.1).factorial : ℕ) : R)) •
        (indEvenBasis R k.1 ⊗ₜ[R] indOddBasis R (n - 1 - k.1)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero, mul_zero, zero_smul, add_zero,
      Fin.val_castSucc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n - k.1 - 1 = n - 1 - k.1 by omega]; congr 1
    have hfac : ((k.1.factorial * (n - k.1).factorial : ℕ) : R) =
        ((n - k.1 : ℕ) : R) * ((k.1.factorial * (n - 1 - k.1).factorial : ℕ) : R) := by
      conv_lhs => rw [show n - k.1 = (n - 1 - k.1) + 1 by omega, Nat.factorial_succ]
      push_cast; rw [show ((n - 1 - k.1 : ℕ) : R) + 1 = ((n - k.1 : ℕ) : R) by
        rw [← Nat.cast_add_one]; congr 1; omega]; ring
    have hne1 : ((n - k.1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac]; field_simp [hne1, factorial_prod_ne_zero (R := R) k.1 (n - 1 - k.1)]
  simp_rw [Finset.sum_neg_distrib]
  rw [h1, h2, show ∀ A B C D : Osp12InducedModule R ⊗[R] Osp12InducedModule R,
      -A - B + (C + D) = (C - B) + (D - A) from fun _ _ _ _ ↦ by module,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_smul]; congr 1; ring

/-- `∇_+(v_{2n}) = 0` is equivalent to `IsEvenSingularSystem`. -/
theorem tensorNablaPlus_evenSingularCandidate_eq_zero_iff
    (mu1 mu2 : R) (n : ℕ) (c : Fin (n + 1) → R) (e : Fin n → R) :
    tensorNablaPlus R mu1 mu2 (evenSingularCandidate R n c e) = 0 ↔
      IsEvenSingularSystem R mu1 mu2 n c e := by
  rw [tensorNablaPlus_evenSingularCandidate_eq_sum, sum_evenOdd_oddEven_eq_zero_iff]
  refine ⟨fun ⟨hα, hβ⟩ k ↦ ?_, fun hsys ↦ ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩⟩
  · have ha := congrFun hα k; have hb := congrFun hβ k
    have hne := factorial_prod_ne_zero (R := R) k.1 (n - 1 - k.1)
    rw [Pi.zero_apply, div_eq_zero_iff] at ha hb
    exact ⟨sub_eq_zero.mp (ha.resolve_right hne), sub_eq_zero.mp (hb.resolve_right hne)⟩
  · simp only [Pi.zero_apply, div_eq_zero_iff, sub_eq_zero]; left; exact (hsys k).1
  · simp only [Pi.zero_apply, div_eq_zero_iff, sub_eq_zero]; left; exact (hsys k).2

/-- Complete exact dimension classification of the even-level singular-vector solution space
`evenSingularSubmodule R mu1 mu2 n`: `dim = 2` iff `μ_1 = a`, `μ_2 = b` for integers
`1 ≤ a, b < n` with `n ≤ a + b`, and `dim = 1` otherwise. -/
theorem finrank_evenSingularSubmodule (mu1 mu2 : R) (n : ℕ)
    [Decidable (∃ a b : ℕ, 1 ≤ a ∧ a < n ∧ 1 ≤ b ∧ b < n ∧ n ≤ a + b ∧
      mu1 = (a : R) ∧ mu2 = (b : R))] :
    Module.finrank R (evenSingularSubmodule R mu1 mu2 n) =
      if (∃ a b : ℕ, 1 ≤ a ∧ a < n ∧ 1 ≤ b ∧ b < n ∧ n ≤ a + b ∧
          mu1 = (a : R) ∧ mu2 = (b : R)) then 2 else 1 := by
  classical
  cases n with
  | zero =>
    rw [ite_eq_right_iff.mpr fun ⟨_, _, _, ha, _⟩ ↦ by omega]
    let e0 : evenSingularSubmodule R mu1 mu2 0 ≃ₗ[R] R :=
      { toFun p := p.1.1 0, map_add' _ _ := rfl, map_smul' _ _ := rfl
        invFun r := ⟨(fun _ ↦ r, Fin.elim0), fun i ↦ Fin.elim0 i⟩
        left_inv p := Subtype.ext (Prod.ext (funext fun i ↦ by fin_cases i; rfl)
          (funext fun i ↦ Fin.elim0 i)), right_inv _ := rfl }
    rw [e0.finrank_eq, Module.finrank_self]
  | succ m =>
    let α : Fin m → R := fun i ↦ ((m - i.1 : ℕ) : R) - mu2
    let β : Fin m → R := fun i ↦ ((i.1 + 1 : ℕ) : R) - mu1
    let eqv : evenSingularSubmodule R mu1 mu2 (m + 1) ≃ₗ[R] bidiagKer R m α β :=
      { toFun p := ⟨p.1.2, fun i ↦ by
          have h2 := (p.2 i.castSucc).2; have h1 := (p.2 i.succ).1
          simp only [Fin.val_castSucc, Fin.val_succ, α, β] at h1 h2 ⊢
          rw [show m + 1 - i.1 - 1 = m - i.1 by omega,
            show i.castSucc.succ = i.succ.castSucc by ext; simp] at h2
          linear_combination h2 - h1⟩
        map_add' _ _ := rfl, map_smul' _ _ := rfl, right_inv _ := rfl
        invFun e :=
          ⟨(fun k ↦ if h : k.1 < m + 1 then ((mu1 - (k.1 : R)) / 2) * e.1 ⟨k.1, h⟩
              else (-mu2 / 2) * e.1 (Fin.last m), e.1), fun i ↦ by
            refine ⟨by simp [Fin.val_castSucc, i.2]; ring, ?_⟩
            by_cases hi : i.1 < m
            · have he := e.2 ⟨i.1, hi⟩
              simp only [α, β, Fin.val_succ, show i.1 + 1 < m + 1 by omega, ↓reduceDIte] at he ⊢
              rw [show m + 1 - i.1 - 1 = m - i.1 by omega]
              rw [show (⟨i.1, hi⟩ : Fin m).castSucc = i by ext; rfl,
                show (⟨i.1, hi⟩ : Fin m).succ = ⟨i.1 + 1, by omega⟩ by ext; rfl] at he
              linear_combination he
            · obtain rfl : i = Fin.last m := by ext; simp; omega
              simp only [Fin.val_last, Fin.val_succ, show ¬(m + 1 < m + 1) by omega, ↓reduceDIte,
                show m + 1 - m - 1 = 0 by omega, Nat.cast_zero, zero_sub]; ring⟩
        left_inv p := Subtype.ext (Prod.ext (funext fun k ↦ by
          dsimp only; split_ifs with hk
          · have h1 := (p.2 ⟨k.1, hk⟩).1
            rw [show (⟨k.1, hk⟩ : Fin (m + 1)).castSucc = k by ext; rfl] at h1
            linear_combination (1 / 2 : R) * h1
          · obtain rfl : k = Fin.last (m + 1) := by ext; simp; omega
            have h2 := (p.2 (Fin.last m)).2
            simp only [Fin.val_last, show m + 1 - m - 1 = 0 by omega, Nat.cast_zero, zero_sub] at h2
            rw [show (Fin.last m).succ = Fin.last (m + 1) by ext; simp] at h2
            linear_combination (1 / 2 : R) * h2) rfl) }
    rw [eqv.finrank_eq, finrank_bidiagKer
      (fun i j hi hj ↦ by
        have := Nat.cast_injective (show ((m - i.1 : ℕ) : R) = ((m - j.1 : ℕ) : R) by
          linear_combination hi - hj); ext; omega)
      (fun i j hi hj ↦ by
        have := Nat.cast_injective (show ((i.1 + 1 : ℕ) : R) = ((j.1 + 1 : ℕ) : R) by
          linear_combination hi - hj); ext; omega)]
    exact if_congr
      ⟨fun ⟨i, j, hi, hj, hij⟩ ↦ ⟨j.1 + 1, m - i.1, by omega, by omega, by omega, by omega,
          by omega, by linear_combination -hj, by linear_combination -hi⟩,
       fun ⟨a, b, ha1, han, hb1, hbn, hab, h1, h2⟩ ↦ ⟨⟨m - b, by omega⟩, ⟨a - 1, by omega⟩,
          by simp only [α, show m - (m - b) = b by omega, h2, sub_self],
          by simp only [β, show a - 1 + 1 = a by omega, h1, sub_self], by dsimp; omega⟩⟩
      rfl rfl

/-- Concrete `ℚ` dimension witnesses for `evenSingularSubmodule` across boundary (`n = 0, 1`),
non-resonant (`n = 2`), and resonant (`n = 3`) regimes. -/
theorem evenSingularSubmodule_witnesses :
    Module.finrank ℚ (evenSingularSubmodule ℚ 0 0 0) = 1 ∧
    Module.finrank ℚ (evenSingularSubmodule ℚ 1 5 1) = 1 ∧
    Module.finrank ℚ (evenSingularSubmodule ℚ 1 0 1) = 1 ∧
    Module.finrank ℚ (evenSingularSubmodule ℚ 5 1 2) = 1 ∧
    Module.finrank ℚ (evenSingularSubmodule ℚ 2 2 3) = 2 := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [finrank_evenSingularSubmodule]
  · exact ite_eq_right_iff.mpr fun ⟨_, _, _, ha, _⟩ ↦ by omega
  · exact ite_eq_right_iff.mpr fun ⟨_, _, _, ha, _⟩ ↦ by omega
  · exact ite_eq_right_iff.mpr fun ⟨_, _, _, ha, _⟩ ↦ by omega
  · refine ite_eq_right_iff.mpr fun ⟨a, _, ha1, ha2, _, _, _, h, _⟩ ↦ ?_
    obtain rfl : a = 1 := by omega
    norm_num at h
  · exact ite_eq_left_iff.mpr fun h ↦ absurd
      ⟨2, 2, by omega, by omega, by omega, by omega, by omega, by norm_num, by norm_num⟩ h

/-- Counterexample comparing `(n - i - 1) - μ_2` with `3(n + i + 1) - μ_2`: at `n = 1`,
`μ_1 = 0`, `μ_2 = 0`, the vector `v_2 = indOddBasis ℚ 0 ⊗ indOddBasis ℚ 0` (`e_0 = 1`,
`c_0 = c_1 = 0`) is genuinely annihilated by `∇_+`, whereas
`(3(1 + 0 + 1) - 0) e_0 + ((0 + 1) - 0) e_1 = 0` with `2 c_1 = (0 - 1) e_1` forces
`e_0 = 0 ≠ 1`. -/
theorem printed_sect2_rescaled_counterexample :
    tensorNablaPlus ℚ (0 : ℚ) (0 : ℚ)
      (evenSingularCandidate ℚ 1 (fun _ ↦ 0) (fun _ ↦ 1)) = 0 ∧
    ∀ e0 e1 : ℚ,
      ((3 * (1 + 0 + 1 : ℕ) : ℚ) - 0) * e0 + ((0 + 1 : ℚ) - 0) * e1 = 0 →
      (0 - (1 : ℚ)) * e1 = 2 * (0 : ℚ) → e0 = 0 := by
  refine ⟨?_, fun e0 e1 hprinted hc1 ↦ by norm_num at hprinted hc1; linarith⟩
  rw [tensorNablaPlus_evenSingularCandidate_eq_zero_iff]
  intro i; fin_cases i; simp

end EvenSingularVectors

/-! ### Case `(ii)`: Full-Range & Truncated Odd-Level Singular Vectors $v_{2n+1}$ -/

section FullOddSingularVectors

/-- Full-range degree-`(-(2n + 1))` odd singular-vector candidate in
`I(V^*_{μ_1}) ⊗ I(V^*_{μ_2})` summing both `a_i` and `b_i` over `0 ≤ i ≤ n`. -/
noncomputable def fullOddSingularCandidate (R : Type*) [CommRing R] (n : ℕ)
    (a b : Fin (n + 1) → R) : Osp12InducedModule R ⊗[R] Osp12InducedModule R :=
  (∑ i : Fin (n + 1), a i • (indOddBasis R i.1 ⊗ₜ[R] indEvenBasis R (n - i.1))) +
  (∑ i : Fin (n + 1), b i • (indEvenBasis R i.1 ⊗ₜ[R] indOddBasis R (n - i.1)))

/-- Relation between factorial-normalized `b_i / (i! (n - i)!)` and `fullOddSingularCandidate`,
together with non-vanishing of every factorial denominator in characteristic `0`. -/
theorem fullOddSingularCandidate_factorial_rescaled {R : Type*} [Field R] [CharZero R] (n : ℕ)
    (a b : Fin (n + 1) → R) :
    (∀ i : Fin (n + 1), ((i.1.factorial * (n - i.1).factorial : ℕ) : R) ≠ 0) ∧
    (∑ i : Fin (n + 1), a i • (indOddBasis R i.1 ⊗ₜ[R] indEvenBasis R (n - i.1))) +
      (∑ i : Fin (n + 1), (b i / ((i.1.factorial * (n - i.1).factorial : ℕ) : R)) •
        (indEvenBasis R i.1 ⊗ₜ[R] indOddBasis R (n - i.1))) =
      fullOddSingularCandidate R n a
        (fun i ↦ b i / ((i.1.factorial * (n - i.1).factorial : ℕ) : R)) :=
  ⟨fun _ ↦ Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)), rfl⟩

/-- Full-range linear system for `∇_+(v_{2n+1}) = 0` on `a, b : Fin (n + 1) → R`. -/
@[expose] def IsFullOddSingularSystem (R : Type*) [CommRing R] (mu1 mu2 : R) (n : ℕ)
    (a b : Fin (n + 1) → R) : Prop :=
  (∀ i : Fin (n + 1), (mu1 - (i.1 : R)) * a i + (mu2 - ((n - i.1 : ℕ) : R)) * b i = 0) ∧
  (∀ i : Fin n, ((n - i.1 : ℕ) : R) * a i.castSucc = ((i.1 + 1 : ℕ) : R) * b i.succ)

/-- Solution submodule of `IsFullOddSingularSystem` in
`(Fin (n + 1) → R) × (Fin (n + 1) → R)`. -/
def fullOddSingularSubmodule (R : Type*) [Field R] (mu1 mu2 : R) (n : ℕ) :
    Submodule R ((Fin (n + 1) → R) × (Fin (n + 1) → R)) where
  carrier := {p | IsFullOddSingularSystem R mu1 mu2 n p.1 p.2}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' hp hq := by
    simp only [Set.mem_ofPred_eq, IsFullOddSingularSystem, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, mul_add]
    exact ⟨fun i ↦ by linear_combination hp.1 i + hq.1 i,
      fun i ↦ by linear_combination hp.2 i + hq.2 i⟩
  smul_mem' s _ hp := by
    simp only [Set.mem_ofPred_eq, IsFullOddSingularSystem, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨fun i ↦ by linear_combination s * hp.1 i, fun i ↦ by linear_combination s * hp.2 i⟩

private theorem tensorNablaPlus_fullOddSingularCandidate_eq_sum {R : Type*} [CommRing R]
    (mu1 mu2 : R) (n : ℕ) (a b : Fin (n + 1) → R) :
    tensorNablaPlus R mu1 mu2 (fullOddSingularCandidate R n a b) =
      (∑ i : Fin (n + 1), ((mu1 - (i.1 : R)) * a i + (mu2 - ((n - i.1 : ℕ) : R)) * b i) •
        (indEvenBasis R i.1 ⊗ₜ[R] indEvenBasis R (n - i.1))) +
      (∑ i : Fin n,
        ((2 * ((n - i.1 : ℕ) : R)) * a i.castSucc - (2 * ((i.1 + 1 : ℕ) : R)) * b i.succ) •
          (indOddBasis R i.1 ⊗ₜ[R] indOddBasis R (n - 1 - i.1))) := by
  simp only [fullOddSingularCandidate, map_add, map_sum, map_smul, tensorNablaPlus_odd_even,
    tensorNablaPlus_even_odd, smul_add, smul_neg, smul_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  have h0 : (∑ i : Fin (n + 1), (a i * (2 * ((n - i.1 : ℕ) : R))) •
      (indOddBasis R i.1 ⊗ₜ[R] indOddBasis R (n - i.1 - 1))) =
      ∑ i : Fin n, (a i.castSucc * (2 * ((n - i.1 : ℕ) : R))) •
        (indOddBasis R i.1 ⊗ₜ[R] indOddBasis R (n - 1 - i.1)) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero, mul_zero,
      zero_smul, add_zero, Fin.val_castSucc]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show n - j.1 - 1 = n - 1 - j.1 by omega]
  have h2 : (∑ i : Fin (n + 1), (b i * (2 * (i.1 : R))) •
      (indOddBasis R (i.1 - 1) ⊗ₜ[R] indOddBasis R (n - i.1))) =
      ∑ i : Fin n, (b i.succ * (2 * ((i.1 + 1 : ℕ) : R))) •
        (indOddBasis R i.1 ⊗ₜ[R] indOddBasis R (n - 1 - i.1)) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_smul, zero_add,
      Fin.val_succ, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show n - (j.1 + 1) = n - 1 - j.1 by omega]
  rw [h0, h2, show ∀ A B C D : Osp12InducedModule R ⊗[R] Osp12InducedModule R,
      (A + B) + (-C + D) = (A + D) + (B - C) from fun _ _ _ _ ↦ by module,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> [rw [← add_smul]; rw [← sub_smul]] <;>
    (congr 1; ring)

/-- Over a field of characteristic zero, `∇_+(v_{2n+1}) = 0` on `fullOddSingularCandidate` is
equivalent to `IsFullOddSingularSystem`. -/
theorem tensorNablaPlus_fullOddSingularCandidate_eq_zero_iff {R : Type*} [Field R] [CharZero R]
    (mu1 mu2 : R) (n : ℕ) (a b : Fin (n + 1) → R) :
    tensorNablaPlus R mu1 mu2 (fullOddSingularCandidate R n a b) = 0 ↔
      IsFullOddSingularSystem R mu1 mu2 n a b := by
  rw [tensorNablaPlus_fullOddSingularCandidate_eq_sum, sum_evenEven_oddOdd_eq_zero_iff]
  refine ⟨fun ⟨hα, hβ⟩ ↦ ⟨fun i ↦ congrFun hα i, fun i ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨funext h1, funext fun i ↦ ?_⟩⟩
  · have hb := congrFun hβ i; simp only [Pi.zero_apply] at hb; linear_combination (1 / 2 : R) * hb
  · simp only [Pi.zero_apply]; linear_combination 2 * h2 i

/-- Complete exact dimension classification of the full-range odd-level singular-vector solution
space `fullOddSingularSubmodule R mu1 mu2 n`: `dim = 2` iff `μ_1 = a`, `μ_2 = b` for integers
`a, b ≤ n` with `n ≤ a + b`, and `dim = 1` otherwise. -/
theorem finrank_fullOddSingularSubmodule {R : Type*} [Field R] [CharZero R]
    (mu1 mu2 : R) (n : ℕ)
    [Decidable (∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ n ≤ a + b ∧ mu1 = (a : R) ∧ mu2 = (b : R))] :
    Module.finrank R (fullOddSingularSubmodule R mu1 mu2 n) =
      if (∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ n ≤ a + b ∧
          mu1 = (a : R) ∧ mu2 = (b : R)) then 2 else 1 := by
  classical
  let α : Fin (n + 1) → R := fun i ↦
    if i.1 < n then ((n - i.1 : ℕ) : R) * (mu2 - ((n - i.1 : ℕ) : R)) else mu2
  let β : Fin (n + 1) → R := fun i ↦
    if i.1 < n then ((i.1 + 1 : ℕ) : R) * (mu1 - (i.1 : R)) else mu1 - (n : R)
  let eqv : fullOddSingularSubmodule R mu1 mu2 n ≃ₗ[R] bidiagKer R (n + 1) α β :=
    { toFun p := ⟨fun k ↦ if h : k.1 < n + 1 then p.1.2 ⟨k.1, h⟩ else p.1.1 (Fin.last n),
        fun i ↦ by
          dsimp only [α, β]; by_cases hi : i.1 < n
          · simp only [hi, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
              show i.1 < n + 1 by omega, show i.1 + 1 < n + 1 by omega, ↓reduceDIte]
            have h1 := p.2.1 i; have h2 := p.2.2 ⟨i.1, hi⟩
            rw [show (⟨i.1, hi⟩ : Fin n).castSucc = i by ext; rfl,
              show (⟨i.1, hi⟩ : Fin n).succ = ⟨i.1 + 1, by omega⟩ by ext; rfl] at h2
            linear_combination ((n - i.1 : ℕ) : R) * h1 - (mu1 - (i.1 : R)) * h2
          · obtain rfl : i = Fin.last n := by ext; simp; omega
            have h1 := p.2.1 (Fin.last n)
            simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Fin.val_castSucc, Fin.val_succ,
              show n < n + 1 by omega, ↓reduceDIte, Nat.sub_self, Nat.cast_zero, sub_zero] at h1 ⊢
            rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n by ext; rfl]
            linear_combination h1⟩
      map_add' _ _ := Subtype.ext (funext fun _ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl)
      map_smul' _ _ := Subtype.ext (funext fun _ ↦ by
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Prod.smul_fst,
          Prod.smul_snd]; split_ifs <;> rfl)
      invFun x :=
        ⟨(fun i ↦ if h : i.1 < n then
            (((i.1 + 1 : ℕ) : R) / ((n - i.1 : ℕ) : R)) * x.1 ⟨i.1 + 1, by omega⟩
          else x.1 (Fin.last (n + 1)), fun i ↦ x.1 i.castSucc),
         ⟨fun i ↦ by
            by_cases hi : i.1 < n
            · have hx := x.2 i; simp only [α, β, hi, ↓reduceIte, ↓reduceDIte] at hx ⊢
              have hne : ((n - i.1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [show i.succ = ⟨i.1 + 1, by omega⟩ by ext; rfl] at hx
              apply mul_left_cancel₀ hne; rw [mul_zero]; field_simp [hne]; linear_combination hx
            · obtain rfl : i = Fin.last n := by ext; simp; omega
              have hx := x.2 (Fin.last n)
              simp only [α, β, Fin.val_last, lt_self_iff_false, ↓reduceIte, ↓reduceDIte,
                Nat.sub_self, Nat.cast_zero, sub_zero] at hx ⊢
              rw [show (Fin.last n).succ = Fin.last (n + 1) by ext; simp] at hx
              linear_combination hx,
          fun i ↦ by
            simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
            have hne : ((n - i.1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [show i.succ.castSucc = ⟨i.1 + 1, by omega⟩ by ext; simp]; field_simp [hne]⟩⟩
      left_inv p := Subtype.ext (Prod.ext (funext fun i ↦ by
        dsimp only; by_cases hi : i.1 < n
        · simp only [hi, show i.1 + 1 < n + 1 by omega, ↓reduceDIte]
          have h2 := p.2.2 ⟨i.1, hi⟩
          have hne : ((n - i.1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show (⟨i.1, hi⟩ : Fin n).castSucc = i by ext; rfl,
            show (⟨i.1, hi⟩ : Fin n).succ = ⟨i.1 + 1, by omega⟩ by ext; rfl] at h2
          field_simp [hne]; linear_combination -h2
        · obtain rfl : i = Fin.last n := by ext; simp; omega
          simp) (funext fun i ↦ by simp [Fin.val_castSucc, i.2]))
      right_inv x := Subtype.ext (funext fun k ↦ by
        dsimp only; by_cases hk : k.1 < n + 1
        · simp only [hk, ↓reduceDIte]; exact congrArg x.1 (by ext; rfl)
        · obtain rfl : k = Fin.last (n + 1) := by ext; simp; omega
          simp) }
  have hα_iff : ∀ i : Fin (n + 1), α i = 0 ↔ mu2 = ((n - i.1 : ℕ) : R) := fun i ↦ by
    dsimp only [α]; split_ifs with hi
    · rw [mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr (by omega)), sub_eq_zero]
    · simp [show i.1 = n by omega]
  have hβ_iff : ∀ i : Fin (n + 1), β i = 0 ↔ mu1 = (i.1 : R) := fun i ↦ by
    dsimp only [β]; split_ifs with hi
    · rw [mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr (by omega)), sub_eq_zero]
    · simp [show i.1 = n by omega, sub_eq_zero]
  rw [eqv.finrank_eq, finrank_bidiagKer
    (fun i j hi hj ↦ by
      rw [hα_iff] at hi hj; have := Nat.cast_injective (hi.symm.trans hj); ext; omega)
    (fun i j hi hj ↦ by
      rw [hβ_iff] at hi hj; exact Fin.ext (Nat.cast_injective (hi.symm.trans hj)))]
  exact if_congr
    ⟨fun ⟨i, j, hi, hj, hij⟩ ↦ ⟨j.1, n - i.1, by omega, by omega, by omega,
        (hβ_iff j).mp hj, (hα_iff i).mp hi⟩,
     fun ⟨a, b, han, hbn, hab, h1, h2⟩ ↦ ⟨⟨n - b, by omega⟩, ⟨a, by omega⟩,
        (hα_iff _).mpr (by simpa [Nat.sub_sub_self hbn] using h2),
        (hβ_iff _).mpr h1, by dsimp; omega⟩⟩
    rfl rfl

/-- Concrete `ℚ` dimension witnesses for `fullOddSingularSubmodule`. -/
theorem fullOddSingularSubmodule_witnesses :
    Module.finrank ℚ (fullOddSingularSubmodule ℚ 0 0 0) = 2 ∧
    Module.finrank ℚ (fullOddSingularSubmodule ℚ 1 0 0) = 1 ∧
    Module.finrank ℚ (fullOddSingularSubmodule ℚ 0 2 1) = 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;> rw [finrank_fullOddSingularSubmodule]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd
      ⟨0, 0, by omega, by omega, by omega, by norm_num, by norm_num⟩ h
  · refine ite_eq_right_iff.mpr fun ⟨a, _, ha, _, _, h, _⟩ ↦ ?_
    obtain rfl : a = 0 := by omega
    norm_num at h
  · refine ite_eq_right_iff.mpr fun ⟨_, b, _, hb, _, _, h⟩ ↦ ?_
    interval_cases b <;> norm_num at h

end FullOddSingularVectors

section OddSingularVectors

variable (R : Type*) [Field R] [CharZero R]

/-- Truncated degree-`(-(2n + 1))` candidate `v_{2n+1}` in `I(V^*_{μ_1}) ⊗ I(V^*_{μ_2})`:
`∑_{0 ≤ i ≤ n} a_i K_θ'(K_1')^i v ⊗ (K_1'')^{n-i} w +
 ∑_{0 ≤ i ≤ n-1} b_i (K_1')^i v ⊗ K_θ''(K_1'')^{n-i} w`. -/
noncomputable def oddSingularCandidate (n : ℕ) (a : Fin (n + 1) → R) (b : Fin n → R) :
    Osp12InducedModule R ⊗[R] Osp12InducedModule R :=
  (∑ i : Fin (n + 1), a i • (indOddBasis R i.1 ⊗ₜ[R] indEvenBasis R (n - i.1))) +
  (∑ i : Fin n, b i • (indEvenBasis R i.1 ⊗ₜ[R] indOddBasis R (n - i.1)))

/-- Truncated odd-level linear system for `∇_+(v_{2n+1}) = 0` (with `b` indexed by `Fin n`):
`(i - μ_1) a_i = (μ_2 - n + i) b_i` (`0 ≤ i ≤ n - 1`),
`a_i = ((i + 1) / (n - i)) b_{i+1}` (`0 ≤ i ≤ n - 2`),
`a_{n-1} = 0`, and `a_n (μ_1 - n) = 0`. -/
def IsOddSingularSystem (mu1 mu2 : R) (n : ℕ) (a : Fin (n + 1) → R) (b : Fin n → R) : Prop :=
  (∀ i : Fin n, ((i.1 : R) - mu1) * a i.castSucc = (mu2 - (n : R) + (i.1 : R)) * b i) ∧
  (∀ i : Fin (n - 1),
    a ⟨i.1, by omega⟩ =
      (((i.1 + 1 : ℕ) : R) *
        ((Units.mk0 ((n - i.1 : ℕ) : R) (Nat.cast_ne_zero.mpr (by omega)))⁻¹ : R)) *
        b ⟨i.1 + 1, by omega⟩) ∧
  (∀ h : 0 < n, a ⟨n - 1, by omega⟩ = 0) ∧
  (a (Fin.last n) * (mu1 - (n : R)) = 0)

/-- Solution submodule of `IsOddSingularSystem` in `(Fin (n + 1) → R) × (Fin n → R)`. -/
def oddSingularSubmodule (mu1 mu2 : R) (n : ℕ) :
    Submodule R ((Fin (n + 1) → R) × (Fin n → R)) where
  carrier := {p | IsOddSingularSystem R mu1 mu2 n p.1 p.2}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ rfl, by simp⟩
  add_mem' hp hq := by
    simp only [Set.mem_ofPred_eq, IsOddSingularSystem, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      mul_add, add_mul]
    exact ⟨fun i ↦ by linear_combination hp.1 i + hq.1 i, fun i ↦ by rw [hp.2.1 i, hq.2.1 i],
      fun h ↦ by simp [hp.2.2.1 h, hq.2.2.1 h], by linear_combination hp.2.2.2 + hq.2.2.2⟩
  smul_mem' s _ hp := by
    simp only [Set.mem_ofPred_eq, IsOddSingularSystem, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul]
    exact ⟨fun i ↦ by linear_combination s * hp.1 i, fun i ↦ by rw [hp.2.1 i]; ring,
      fun h ↦ by simp [hp.2.2.1 h], by linear_combination s * hp.2.2.2⟩

/-- Product factor `∏_{s = i}^{k - 1} ((s - μ_1)(s + 1)) / ((s - k)(n - s))` for odd-level
singular vectors when `μ_2 = n - k`. -/
noncomputable def oddCase2Prod (mu1 : R) (n k i : ℕ) : R :=
  ∏ s ∈ (Finset.Ico i k).attach, (((s.1 : R) - mu1) * ((s.1 + 1 : ℕ) : R)) *
    ((Units.mk0 ((s.1 : R) - (k : R)) (sub_ne_zero.mpr (Nat.cast_injective.ne
      (Nat.ne_of_lt (Finset.mem_Ico.mp s.2).2))))⁻¹ : R) / ((n - s.1 : ℕ) : R)

/-- Basis solution `(b_k = 1, a_n = 0)` of `IsOddSingularSystem` when `μ_2 = n - k`. -/
noncomputable def oddCase2BasisB (mu1 : R) (n : ℕ) (k : Fin n) :
    (Fin (n + 1) → R) × (Fin n → R) :=
  (fun i ↦ if h : i.1 < k.1 then (((i.1 + 1 : ℕ) : R) *
      ((Units.mk0 ((n - i.1 : ℕ) : R) (Nat.cast_ne_zero.mpr (by have := k.2; omega)))⁻¹ : R)) *
      oddCase2Prod R mu1 n k.1 (i.1 + 1) else 0,
   fun i ↦ if i.1 ≤ k.1 then oddCase2Prod R mu1 n k.1 i.1 else 0)

/-- Basis solution `(b = 0, a_n = 1)` of `IsOddSingularSystem` when `μ_1 = n`. -/
def oddCase2BasisAn (n : ℕ) : (Fin (n + 1) → R) × (Fin n → R) :=
  (fun i ↦ if i = Fin.last n then 1 else 0, fun _ ↦ 0)

/-- Truncated product basis solution `(b_k = 1)` of `IsOddSingularSystem` at `μ_1 = t < k`,
`μ_2 = n - k`. -/
noncomputable def oddCase3BasisB (n : ℕ) (k : Fin n) (t : Fin k.1) :
    (Fin (n + 1) → R) × (Fin n → R) :=
  (fun i ↦ if h : t.1 ≤ i.1 ∧ i.1 < k.1 then (((i.1 + 1 : ℕ) : R) *
      ((Units.mk0 ((n - i.1 : ℕ) : R) (Nat.cast_ne_zero.mpr (by have := k.2; omega)))⁻¹ : R)) *
      oddCase2Prod R (t.1 : R) n k.1 (i.1 + 1) else 0,
   fun i ↦ if t.1 < i.1 ∧ i.1 ≤ k.1 then oddCase2Prod R (t.1 : R) n k.1 i.1 else 0)

variable {R}

omit [CharZero R] in
/-- Truncated `oddSingularCandidate` equals `fullOddSingularCandidate` with `b_n = 0`. -/
theorem oddSingularCandidate_eq_fullOddSingularCandidate (n : ℕ)
    (a : Fin (n + 1) → R) (b : Fin n → R) :
    oddSingularCandidate R n a b =
      fullOddSingularCandidate R n a (fun i ↦ if h : i.1 < n then b ⟨i.1, h⟩ else 0) := by
  simp only [oddSingularCandidate, fullOddSingularCandidate]; congr 1; rw [Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc, Fin.val_last]

private theorem oddCase2Prod_eq (mu1 : R) (n k i : ℕ) :
    oddCase2Prod R mu1 n k i =
      ∏ s ∈ Finset.Ico i k,
        (((s : R) - mu1) * ((s + 1 : ℕ) : R)) / (((s : R) - (k : R)) * ((n - s : ℕ) : R)) := by
  unfold oddCase2Prod; rw [← Finset.prod_attach (Finset.Ico i k)]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    simp only [Units.val_mk0, div_eq_mul_inv, mul_inv, mul_assoc]

/-- For the truncated candidate `oddSingularCandidate`, `∇_+(v_{2n+1}) = 0` is equivalent to
`IsOddSingularSystem`. -/
theorem tensorNablaPlus_oddSingularCandidate_eq_zero_iff
    (mu1 mu2 : R) (n : ℕ) (a : Fin (n + 1) → R) (b : Fin n → R) :
    tensorNablaPlus R mu1 mu2 (oddSingularCandidate R n a b) = 0 ↔
      IsOddSingularSystem R mu1 mu2 n a b := by
  rw [oddSingularCandidate_eq_fullOddSingularCandidate,
    tensorNablaPlus_fullOddSingularCandidate_eq_zero_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun h ↦ ?_, ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have ha := h1 i.castSucc; simp only [Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta] at ha
    rw [Nat.cast_sub (by omega)] at ha; linear_combination -ha
  · have hb := h2 ⟨i.1, by omega⟩
    simp only [Fin.val_succ, show i.1 + 1 < n by omega, ↓reduceDIte, Units.val_mk0,
      ← div_eq_mul_inv] at hb ⊢
    rw [show (⟨i.1, by omega⟩ : Fin n).castSucc = ⟨i.1, by omega⟩ from rfl] at hb
    rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (by omega))]; linear_combination hb
  · have hb := h2 ⟨n - 1, by omega⟩
    simp only [Fin.val_succ, show ¬(n - 1 + 1 < n) by omega, ↓reduceDIte, mul_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · have ha := h1 (Fin.last n)
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero] at ha
    linear_combination ha
  · by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte]; have eq1 := h1 ⟨i.1, hi⟩
      rw [show (⟨i.1, hi⟩ : Fin n).castSucc = i by ext; rfl] at eq1
      rw [Nat.cast_sub (by omega)]; linear_combination -eq1
    · obtain rfl : i = Fin.last n := by ext; simp; omega
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
      linear_combination h4
  · by_cases hi : i.1 + 1 < n
    · simp only [Fin.val_succ, hi, ↓reduceDIte]; have eq2 := h2 ⟨i.1, by omega⟩
      simp only [Units.val_mk0, ← div_eq_mul_inv] at eq2
      rw [show (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc from rfl, div_mul_eq_mul_div,
        eq_div_iff (Nat.cast_ne_zero.mpr (by omega))] at eq2; linear_combination eq2
    · simp only [Fin.val_succ, hi, ↓reduceDIte, mul_zero]
      rw [show i = ⟨n - 1, by omega⟩ by ext; simp; omega,
        show (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ from rfl, h3 (by omega),
        mul_zero]

private theorem odd_vanish_above {mu1 mu2 : R} {n : ℕ} {a : Fin (n + 1) → R} {b : Fin n → R}
    (hsys : IsOddSingularSystem R mu1 mu2 n a b) (thr : ℕ)
    (hmu2 : ∀ i : Fin n, thr ≤ i.1 → mu2 - ((n - i.1 : ℕ) : R) ≠ 0) :
    ∀ i : Fin n, thr ≤ i.1 → a i.castSucc = 0 ∧ b i = 0 := by
  rcases hsys with ⟨h1, h2, h3, _⟩
  have hbi : ∀ i : Fin n, thr ≤ i.1 → a i.castSucc = 0 → b i = 0 := fun i hthr hai ↦ by
    have eq1 := h1 i
    rw [hai, mul_zero, show mu2 - (n : R) + (i.1 : R) = mu2 - ((n - i.1 : ℕ) : R) by
      rw [Nat.cast_sub (by omega)]; ring] at eq1
    exact (mul_eq_zero.mp eq1.symm).resolve_left (hmu2 i hthr)
  have hdown : ∀ m : ℕ, ∀ i : Fin n, i.1 + m = n - 1 → thr ≤ i.1 →
      a i.castSucc = 0 ∧ b i = 0 := by
    intro m; induction m with
    | zero =>
      intro i hi hthr; have hai : a i.castSucc = 0 := by
        rw [show i.castSucc = ⟨n - 1, by omega⟩ by ext; simp; omega]; exact h3 (by omega)
      exact ⟨hai, hbi i hthr hai⟩
    | succ m ih =>
      intro i hi hthr; have hai : a i.castSucc = 0 := by
        have eq2 := h2 ⟨i.1, by omega⟩
        rw [show (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc from rfl] at eq2
        rw [eq2, (ih ⟨i.1 + 1, by omega⟩ (by simp; omega) (by simp; omega)).2, mul_zero]
      exact ⟨hai, hbi i hthr hai⟩
  exact fun i hthr ↦ hdown (n - 1 - i.1) i (by omega) hthr

/-- When `μ_2 ∉ {1, ..., n}`, every solution of `IsOddSingularSystem` has
`a_0 = ... = a_{n-1} = 0`, `b_0 = ... = b_{n-1} = 0`, and `a_n (μ_1 - n) = 0`. -/
theorem isOddSingularSystem_case1_iff {mu1 mu2 : R} {n : ℕ}
    (hmu2 : ∀ i : Fin n, mu2 - ((n - i.1 : ℕ) : R) ≠ 0) (a : Fin (n + 1) → R) (b : Fin n → R) :
    IsOddSingularSystem R mu1 mu2 n a b ↔
      (∀ i : Fin n, a i.castSucc = 0) ∧ b = 0 ∧ a (Fin.last n) * (mu1 - (n : R)) = 0 := by
  refine ⟨fun hsys ↦ ?_, fun ⟨ha0, hb0, h4⟩ ↦ ?_⟩
  · have hv := odd_vanish_above hsys 0 fun i _ ↦ hmu2 i
    exact ⟨fun i ↦ (hv i (Nat.zero_le _)).1, funext fun i ↦ (hv i (Nat.zero_le _)).2, hsys.2.2.2⟩
  · subst hb0
    exact ⟨fun i ↦ by simp [ha0 i], fun i ↦ by
      rw [show (⟨i.1, by omega⟩ : Fin (n + 1)) = (⟨i.1, by omega⟩ : Fin n).castSucc from rfl,
        ha0 _]; simp, fun _ ↦ ha0 ⟨n - 1, by omega⟩, h4⟩

/-- When `μ_2 ∉ {1, ..., n}` and `μ_1 = n`, `finrank R (oddSingularSubmodule R n mu2 n) = 1`
(spanned by `a_n = 1`). -/
theorem finrank_oddSingularSubmodule_case1_eq_one {mu2 : R} {n : ℕ}
    (hmu2 : ∀ i : Fin n, mu2 - ((n - i.1 : ℕ) : R) ≠ 0) :
    Module.finrank R (oddSingularSubmodule R (n : R) mu2 n) = 1 := by
  have hspan : oddSingularSubmodule R (n : R) mu2 n = Submodule.span R {oddCase2BasisAn R n} := by
    ext ⟨a, b⟩; rw [Submodule.mem_span_singleton]
    change IsOddSingularSystem R (n : R) mu2 n a b ↔ _; rw [isOddSingularSystem_case1_iff hmu2]
    refine ⟨fun ⟨ha0, hb0, _⟩ ↦ ⟨a (Fin.last n), Prod.ext (funext fun i ↦ ?_) (by
        subst hb0; exact funext fun _ ↦ by simp [oddCase2BasisAn])⟩, fun ⟨u, h⟩ ↦ ?_⟩
    · by_cases hilast : i = Fin.last n
      · subst hilast; simp [oddCase2BasisAn]
      · have hilt : i.1 < n := by have := i.2; have : i.1 ≠ n := fun h ↦ hilast (Fin.ext h); omega
        dsimp only; rw [show i = (⟨i.1, hilt⟩ : Fin n).castSucc from rfl, ha0 _]
        simp [oddCase2BasisAn, hilast]
    · have ha : a = fun i ↦ u * (if i = Fin.last n then 1 else 0) := congrArg Prod.fst h.symm
      exact ⟨fun i ↦ by rw [ha]; simp [Fin.ext_iff, show i.1 ≠ n by omega],
        funext fun i ↦ by simpa [oddCase2BasisAn] using congrFun (congrArg Prod.snd h.symm) i,
        by simp⟩
  have hne : oddCase2BasisAn R n ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg Prod.fst h0) (Fin.last n); simp [oddCase2BasisAn] at this
  rw [hspan, (LinearEquiv.toSpanNonzeroSingleton R _ _ hne).symm.finrank_eq, Module.finrank_self]

/-- When `μ_2 ∉ {1, ..., n}` and `μ_1 ≠ n`, `finrank R (oddSingularSubmodule R mu1 mu2 n) = 0`
(only the zero singular vector). -/
theorem finrank_oddSingularSubmodule_case1_eq_zero {mu1 mu2 : R} {n : ℕ}
    (hmu2 : ∀ i : Fin n, mu2 - ((n - i.1 : ℕ) : R) ≠ 0) (hmu1 : mu1 ≠ (n : R)) :
    Module.finrank R (oddSingularSubmodule R mu1 mu2 n) = 0 := by
  have hbot : oddSingularSubmodule R mu1 mu2 n = ⊥ := by
    ext ⟨a, b⟩; rw [Submodule.mem_bot]
    change IsOddSingularSystem R mu1 mu2 n a b ↔ _; rw [isOddSingularSystem_case1_iff hmu2]
    refine ⟨fun ⟨ha0, hb0, h4⟩ ↦ Prod.ext (funext fun i ↦ ?_) hb0,
      fun h0 ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; simp⟩
    by_cases hilast : i = Fin.last n
    · subst hilast; exact (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr hmu1)
    · have hilt : i.1 < n := by have := i.2; have : i.1 ≠ n := fun h ↦ hilast (Fin.ext h); omega
      exact ha0 ⟨i.1, hilt⟩
  rw [hbot]; exact Module.finrank_eq_of_rank_eq (by rw [rank_bot]; simp)

private theorem oddCase2Prod_step (mu1 : R) {n k i : ℕ} (hik : i < k) :
    oddCase2Prod R mu1 n k i =
      ((((i : R) - mu1) * ((i + 1 : ℕ) : R)) / (((i : R) - (k : R)) * ((n - i : ℕ) : R))) *
        oddCase2Prod R mu1 n k (i + 1) := by
  rw [oddCase2Prod_eq, oddCase2Prod_eq, show Finset.Ico i k = insert i (Finset.Ico (i + 1) k) by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]

private theorem oddCase2BasisB_mem {mu1 : R} {n : ℕ} (k : Fin n) :
    IsOddSingularSystem R mu1 ((n - k.1 : ℕ) : R) n
      (oddCase2BasisB R mu1 n k).1 (oddCase2BasisB R mu1 n k).2 := by
  have hmu2_cast : ∀ i : Fin n, ((n - k.1 : ℕ) : R) - (n : R) + (i.1 : R) =
      (i.1 : R) - (k.1 : R) := fun i ↦ by rw [Nat.cast_sub (by omega)]; ring
  refine ⟨fun i ↦ ?_,
    fun i ↦ by simp only [oddCase2BasisB, Units.val_mk0]; split_ifs <;> simp_all; omega,
    fun _ ↦ by simp [oddCase2BasisB, show ¬(n - 1 < k.1) by omega],
    by simp [oddCase2BasisB, show ¬(n < k.1) by omega]⟩
  simp only [oddCase2BasisB, Fin.val_castSucc, hmu2_cast, Units.val_mk0, ← div_eq_mul_inv]
  split_ifs with hik hik' hik''
  · rw [oddCase2Prod_step mu1 hik]
    field_simp [sub_ne_zero.mpr (Nat.cast_injective.ne (show i.1 ≠ k.1 by omega)),
      Nat.cast_ne_zero.mpr (show n - i.1 ≠ 0 by omega)]
  · omega
  · simp [show i.1 = k.1 by omega]
  · simp

/-- When `μ_2 = n - k` (`k ∈ {0, ..., n - 1}`), every solution of `IsOddSingularSystem` has the
explicit product form `u • oddCase2BasisB + v • oddCase2BasisAn` with `v * (μ_1 - n) = 0`. -/
theorem isOddSingularSystem_case2_iff {mu1 : R} {n : ℕ} (k : Fin n)
    (a : Fin (n + 1) → R) (b : Fin n → R) :
    IsOddSingularSystem R mu1 ((n - k.1 : ℕ) : R) n a b ↔
      ∃ u v : R, (a, b) = u • oddCase2BasisB R mu1 n k + v • oddCase2BasisAn R n ∧
        v * (mu1 - (n : R)) = 0 := by
  have hmu2_cast : ∀ i : Fin n, ((n - k.1 : ℕ) : R) - (n : R) + (i.1 : R) =
      (i.1 : R) - (k.1 : R) := fun i ↦ by rw [Nat.cast_sub (by omega)]; ring
  refine ⟨fun hsys ↦ ?_, fun ⟨u, v, hab, hv⟩ ↦ ?_⟩
  · have habove := odd_vanish_above hsys (k.1 + 1) fun i hki ↦ by
      rw [show ((n - k.1 : ℕ) : R) - ((n - i.1 : ℕ) : R) = (i.1 : R) - (k.1 : R) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring]
      exact sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
    rcases hsys with ⟨h1, h2, h3, h4⟩
    have hak : a k.castSucc = 0 := by
      by_cases hkn1 : k.1 = n - 1
      · rw [show k.castSucc = ⟨n - 1, by omega⟩ by ext; simp; omega]; exact h3 (by omega)
      · have eq2 := h2 ⟨k.1, by omega⟩
        rw [show (⟨k.1, by omega⟩ : Fin (n + 1)) = k.castSucc from rfl] at eq2
        rw [eq2, (habove ⟨k.1 + 1, by omega⟩ (by simp)).2, mul_zero]
    have hbelow : ∀ m : ℕ, ∀ i : Fin n, i.1 + m = k.1 →
        b i = oddCase2Prod R mu1 n k.1 i.1 * b k ∧
        (i.1 < k.1 → a i.castSucc =
          ((((i.1 + 1 : ℕ) : R) / ((n - i.1 : ℕ) : R)) *
            oddCase2Prod R mu1 n k.1 (i.1 + 1)) * b k) := by
      intro m; induction m with
      | zero =>
        intro i hi; obtain rfl : i = k := by ext; omega
        simp [oddCase2Prod_eq]
      | succ m ih =>
        intro i hi; have hik : i.1 < k.1 := by omega
        have eq2 := h2 ⟨i.1, by omega⟩
        simp only [Units.val_mk0, ← div_eq_mul_inv] at eq2
        rw [show (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc from rfl] at eq2
        have hai : a i.castSucc =
            ((((i.1 + 1 : ℕ) : R) / ((n - i.1 : ℕ) : R)) *
              oddCase2Prod R mu1 n k.1 (i.1 + 1)) * b k := by
          rw [eq2, (ih ⟨i.1 + 1, by omega⟩ (by simp; omega)).1]; ring
        have hbi : b i = oddCase2Prod R mu1 n k.1 i.1 * b k := by
          have eq1 := h1 i; rw [hai, hmu2_cast] at eq1
          have hne1 : ((i.1 : R) - (k.1 : R)) ≠ 0 :=
            sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
          have hne2 : ((n - i.1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [oddCase2Prod_step mu1 hik]
          exact mul_left_cancel₀ hne1 (by field_simp [hne1, hne2] at eq1 ⊢; exact eq1.symm)
        exact ⟨hbi, fun _ ↦ hai⟩
    refine ⟨b k, a (Fin.last n), Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), h4⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        oddCase2BasisB, oddCase2BasisAn, Units.val_mk0, ← div_eq_mul_inv]
      by_cases hilast : i = Fin.last n
      · subst hilast; simp [show ¬(n < k.1) by omega]
      · have hilt : i.1 < n := by have := i.2; have : i.1 ≠ n := fun h ↦ hilast (Fin.ext h); omega
        have hcast : i = (⟨i.1, hilt⟩ : Fin n).castSucc := rfl
        split_ifs with hik
        · simp only [mul_zero, add_zero]
          have hrec := (hbelow (k.1 - i.1) ⟨i.1, hilt⟩ (by simp; omega)).2 hik
          rw [← hcast] at hrec; rw [hrec]; ring
        · simp only [mul_zero, add_zero]
          by_cases hiek : i.1 = k.1
          · rw [show i = k.castSucc by ext; exact hiek]; exact hak
          · rw [hcast]; exact (habove ⟨i.1, hilt⟩ (by simp; omega)).1
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        oddCase2BasisB, oddCase2BasisAn]
      split_ifs with hik
      · simp only [mul_zero, add_zero]; rw [(hbelow (k.1 - i.1) i (by omega)).1]; ring
      · simp only [mul_zero, add_zero]; exact (habove i (by omega)).2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    exact (oddSingularSubmodule R mu1 ((n - k.1 : ℕ) : R) n).add_mem
      ((oddSingularSubmodule R mu1 ((n - k.1 : ℕ) : R) n).smul_mem u (oddCase2BasisB_mem k))
      ⟨fun i ↦ by simp [oddCase2BasisAn, Fin.ext_iff, show i.1 ≠ n by omega],
       fun i ↦ by simp [oddCase2BasisAn, Fin.ext_iff, show i.1 ≠ n by omega],
       fun _ ↦ by simp [oddCase2BasisAn, Fin.ext_iff, show n - 1 ≠ n by omega],
       by simp [oddCase2BasisAn, hv]⟩

/-- When `μ_2 = n - k` and `μ_1 = n`, `finrank R (oddSingularSubmodule R n (n - k) n) = 2`
(spanned by `(b_k, a_n)`). -/
theorem finrank_oddSingularSubmodule_case2_eq_two {n : ℕ} (k : Fin n) :
    Module.finrank R (oddSingularSubmodule R (n : R) ((n - k.1 : ℕ) : R) n) = 2 := by
  have hli : LinearIndependent R ![oddCase2BasisB R (n : R) n k, oddCase2BasisAn R n] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hb := congrFun (congrArg Prod.snd hg) k
    have ha := congrFun (congrArg Prod.fst hg) (Fin.last n)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.snd_add,
      Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      oddCase2BasisB, oddCase2BasisAn, oddCase2Prod_eq, le_refl, ↓reduceIte, Finset.Ico_self,
      Finset.prod_empty, mul_one, mul_zero, add_zero, Fin.val_last, show ¬(n < k.1) by omega,
      zero_add, ↓reduceDIte] at hb ha
    intro idx; fin_cases idx <;> assumption
  have hspan : oddSingularSubmodule R (n : R) ((n - k.1 : ℕ) : R) n =
      Submodule.span R {oddCase2BasisB R (n : R) n k, oddCase2BasisAn R n} := by
    ext ⟨a, b⟩; rw [Submodule.mem_span_pair]
    change IsOddSingularSystem R (n : R) ((n - k.1 : ℕ) : R) n a b ↔ _
    rw [isOddSingularSystem_case2_iff k]
    exact ⟨fun ⟨u, v, h, _⟩ ↦ ⟨u, v, h.symm⟩, fun ⟨u, v, h⟩ ↦ ⟨u, v, h.symm, by simp⟩⟩
  rw [hspan, show {oddCase2BasisB R (n : R) n k, oddCase2BasisAn R n} =
      Set.range ![oddCase2BasisB R (n : R) n k, oddCase2BasisAn R n] by ext x; simp [or_comm],
    finrank_span_eq_card hli, Fintype.card_fin]

/-- When `μ_2 = n - k` and `μ_1 ≠ n`, `finrank R (oddSingularSubmodule R mu1 (n - k) n) = 1`
(spanned by `b_k`). -/
theorem finrank_oddSingularSubmodule_case2_eq_one {mu1 : R} {n : ℕ} (k : Fin n)
    (hmu1 : mu1 ≠ (n : R)) :
    Module.finrank R (oddSingularSubmodule R mu1 ((n - k.1 : ℕ) : R) n) = 1 := by
  have hspan : oddSingularSubmodule R mu1 ((n - k.1 : ℕ) : R) n =
      Submodule.span R {oddCase2BasisB R mu1 n k} := by
    ext ⟨a, b⟩; rw [Submodule.mem_span_singleton]
    change IsOddSingularSystem R mu1 ((n - k.1 : ℕ) : R) n a b ↔ _
    rw [isOddSingularSystem_case2_iff k]
    refine ⟨fun ⟨u, v, h, hv⟩ ↦ ?_, fun ⟨u, h⟩ ↦ ⟨u, 0, by simp [h.symm], by simp⟩⟩
    obtain rfl : v = 0 := (mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr hmu1)
    exact ⟨u, by simpa using h.symm⟩
  have hne : oddCase2BasisB R mu1 n k ≠ 0 := fun h0 ↦ by
    have hbk := congrFun (congrArg Prod.snd h0) k; simp [oddCase2BasisB, oddCase2Prod_eq] at hbk
  rw [hspan, (LinearEquiv.toSpanNonzeroSingleton R _ _ hne).symm.finrank_eq, Module.finrank_self]

/-- When `μ_2 = n - k` (`k ∈ {0, ..., n - 1}`) and `μ_1 = t ∈ {0, ..., k - 1}`,
`b_t = 0`, `a_0 = ... = a_{t-1} = 0`, `b_0 = ... = b_t = 0`, and the remaining coefficients
(including `a_t = ((t + 1) / (n - t)) b_{t+1}`) are uniquely determined by `b_k` via the product
formula. -/
theorem isOddSingularSystem_case3_iff {n : ℕ} (k : Fin n) (t : Fin k.1)
    (a : Fin (n + 1) → R) (b : Fin n → R) :
    IsOddSingularSystem R (t.1 : R) ((n - k.1 : ℕ) : R) n a b ↔
      ∃ u : R, (a, b) = u • oddCase3BasisB R n k t := by
  have hprod_zero : ∀ i : ℕ, i ≤ t.1 → oddCase2Prod R (t.1 : R) n k.1 i = 0 := fun i hit ↦ by
    rw [oddCase2Prod_eq]; exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hit, t.2⟩) (by simp)
  have hbasis_eq : oddCase3BasisB R n k t = oddCase2BasisB R (t.1 : R) n k := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      simp only [oddCase3BasisB, oddCase2BasisB] <;> split_ifs <;> simp_all
  rw [isOddSingularSystem_case2_iff k, hbasis_eq]
  have htne : (t.1 : R) ≠ (n : R) := Nat.cast_injective.ne (by have := t.2; have := k.2; omega)
  refine ⟨fun ⟨u, v, h, hv⟩ ↦ ?_, fun ⟨u, h⟩ ↦ ⟨u, 0, by simp [h], by simp⟩⟩
  obtain rfl : v = 0 := (mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr htne)
  exact ⟨u, by simpa using h⟩

/-- When `μ_2 = n - k` and `μ_1 = t < k`, `finrank R (oddSingularSubmodule R t (n - k) n) = 1`. -/
theorem finrank_oddSingularSubmodule_case3_eq_one {n : ℕ} (k : Fin n) (t : Fin k.1) :
    Module.finrank R (oddSingularSubmodule R (t.1 : R) ((n - k.1 : ℕ) : R) n) = 1 :=
  finrank_oddSingularSubmodule_case2_eq_one k
    (Nat.cast_injective.ne (by have := t.2; have := k.2; omega))

/-- At `n = 2`, `k = 1`, `t = 0` (`μ_1 = 0`, `μ_2 = 1`), the recurrence `a_0 = (1/2) b_1` of
`IsOddSingularSystem` couples `a_t` to `b_k`, so `(a_0 = 1, b_1 = 0)` is not a solution. -/
theorem case3_at_coupled_to_bk_example :
    ¬IsOddSingularSystem ℚ (0 : ℚ) (1 : ℚ) 2 ![1, 0, 0] ![0, 0] := fun hsys ↦ by
  have h0 := hsys.2.1 ⟨0, by omega⟩; norm_num at h0

/-- Counterexample showing that truncating `b_i` to `0 ≤ i ≤ n - 1` (`b_n = 0`) misses genuine
odd `osp(1|2)`-singular vectors with `b_n ≠ 0`: at `(n, μ_1, μ_2) = (1, 0, 2)` over `ℚ`,
`a = ![1, 2]` and `b = ![0, 1]` (`b_1 = 1 ≠ 0`, `a_0 = 1 ≠ 0`, `a_1 = 2 ≠ 0`) define a nonzero
vector annihilated by `tensorNablaPlus ℚ 0 2`, whereas `IsOddSingularSystem ℚ 0 2 1` forces
`a = 0` and `b = 0`. -/
theorem truncated_sect4_misses_bn_counterexample :
    fullOddSingularCandidate ℚ 1 ![1, 2] ![0, 1] ≠ 0 ∧
    tensorNablaPlus ℚ (0 : ℚ) (2 : ℚ) (fullOddSingularCandidate ℚ 1 ![1, 2] ![0, 1]) = 0 ∧
    ∀ (a : Fin 2 → ℚ) (b : Fin 1 → ℚ),
      IsOddSingularSystem ℚ (0 : ℚ) (2 : ℚ) 1 a b → a = 0 ∧ b = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_, fun a b hsys ↦ ?_⟩
  · have hev := congrArg (evalBasis (R := ℚ) false true 1 0) h0
    simp [fullOddSingularCandidate, Fin.sum_univ_two, evalBasis_tmul, indEvenBasis,
      indOddBasis] at hev
  · rw [tensorNablaPlus_fullOddSingularCandidate_eq_zero_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num
  · rw [isOddSingularSystem_case1_iff (fun i ↦ by fin_cases i; norm_num)] at hsys
    rcases hsys with ⟨ha0, rfl, halast⟩; norm_num at halast
    exact ⟨funext fun i ↦ by fin_cases i <;> [exact ha0 0; exact halast], rfl⟩

end OddSingularVectors

end
end Papers.arxiv_2603_08280
