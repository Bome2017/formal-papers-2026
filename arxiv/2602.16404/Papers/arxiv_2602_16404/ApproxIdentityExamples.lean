module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. Patel, "A Class of algebras admitting
   infinitely many norm topologies", arXiv:2602.16404, https://arxiv.org/abs/2602.16404v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2602_16404.ApproximateIdentity

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Counterexamples on Approximate Identities, Completeness, and DSAP

This module formalizes the sharpness counterexamples for Proposition 2.2 and Theorem 2.4 of
J. G. Patel, *A Class of algebras admitting infinitely many norm topologies*
(`arXiv:2602.16404v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_16404.C00L1Algebra`: the infinite-dimensional normed algebra
  $(c_{00}, \|\cdot\|_1)$ of finitely supported complex sequences under coordinatewise
  multiplication, satisfying $c_{00}^2 = c_{00}$ and `¬ HasDSAP` while admitting neither a
  one-sided identity nor a bounded one-sided approximate identity (though admitting an unbounded
  approximate identity).
* `Papers.arxiv_2602_16404.IncompleteBAIAlgebra`: an infinite-dimensional incomplete subalgebra
  of $\ell^\infty(\mathbb{N}, \mathbb{C})$ admitting a two-sided bounded approximate identity, yet
  having $\dim_{\mathbb{C}}(\mathcal{A} / \mathcal{A}^2) = 1$ (`squareSubmodule ≠ ⊤`) and
  satisfying `HasDSAP`.

## Source correspondence

* Section 2, Proposition 2.2 (converse counterexample $(c_{00}, \|\cdot\|_1)$): `C00L1Algebra`,
  `squareSubmodule_c00L1Algebra_eq_top`, `not_hasDSAP_c00L1Algebra`,
  `not_hasLeftIdentity_c00L1Algebra`, `not_hasRightIdentity_c00L1Algebra`,
  `not_hasBoundedLeftApproxIdentity_c00L1Algebra`,
  `not_hasBoundedRightApproxIdentity_c00L1Algebra`.
* Section 2, Proposition 2.2 & Theorem 2.4 (sharpness of completeness): `IncompleteBAIAlgebra`,
  `hasBoundedApproxIdentity_incompleteBAIAlgebra`,
  `squareSubmodule_incompleteBAIAlgebra_ne_top`, `not_completeSpace_incompleteBAIAlgebra`,
  `finrank_quotient_squareSubmodule_incompleteBAIAlgebra`, `hasDSAP_incompleteBAIAlgebra`.

## Formalization Notes

In `arXiv:2602.16404v1`, the statement of Proposition 2.2 is typographically truncated, and its
proof asserts $\mathcal{A} = \mathcal{A}^2$ for any normed algebra with a bounded approximate
identity without assuming completeness. Completeness is essential for both $\mathcal{A} =
\mathcal{A}^2$ and the exclusion of DSAP under a bounded approximate identity, as witnessed by
`IncompleteBAIAlgebra`, which simultaneously exhibits a normed algebra where
$\dim_{\mathbb{C}}(\mathcal{A} / \mathcal{A}^2) = 1$ is finite while `HasDSAP` holds (showing that
the converse direction of Theorem 2.4 also requires extra hypotheses when $\mathcal{A}^2$ is not
closed); see `README.md#formalization-notes`.
-/

public section

open Filter

namespace Papers.arxiv_2602_16404

/-! ### Converse counterexample: $(c_{00}, \|\cdot\|_1)$ -/

section C00L1Algebra

/-- The algebra $(c_{00}, \|\cdot\|_1)$ of finitely supported complex sequences `ℕ →₀ ℂ` equipped
with coordinatewise linear and multiplicative operations and the $\ell^1$-norm
$\|f\|_1 = \sum_{n \in \mathrm{supp}(f)} \|f(n)\|$. -/
@[ext]
structure C00L1Algebra where
  /-- Underlying finitely supported complex sequence. -/
  toFinsupp : ℕ →₀ ℂ

namespace C00L1Algebra

private theorem sum_norm_eq_of_subset (u : ℕ →₀ ℂ) {s : Finset ℕ} (hs : u.support ⊆ s) :
    ∑ n ∈ s, ‖u n‖ = ∑ n ∈ u.support, ‖u n‖ := by
  refine (Finset.sum_subset hs fun n _ hn ↦ ?_).symm
  rw [Finsupp.notMem_support_iff.mp hn, norm_zero]

private theorem sum_norm_le (u : ℕ →₀ ℂ) (s : Finset ℕ) :
    ∑ n ∈ s, ‖u n‖ ≤ ∑ n ∈ u.support, ‖u n‖ := by
  classical
  rw [← sum_norm_eq_of_subset u Finset.subset_union_right (s := s ∪ u.support)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ norm_nonneg _

private theorem sum_norm_add_le (u v : ℕ →₀ ℂ) :
    ∑ n ∈ (u + v).support, ‖(u + v) n‖ ≤
      (∑ n ∈ u.support, ‖u n‖) + ∑ n ∈ v.support, ‖v n‖ := by
  classical
  let s := u.support ∪ v.support
  have huv : (u + v).support ⊆ s := Finsupp.support_add
  rw [← sum_norm_eq_of_subset (u + v) huv,
    ← sum_norm_eq_of_subset u Finset.subset_union_left (s := s),
    ← sum_norm_eq_of_subset v Finset.subset_union_right (s := s), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ ↦ norm_add_le (u n) (v n)

private theorem sum_norm_neg (u : ℕ →₀ ℂ) :
    ∑ n ∈ (-u).support, ‖(-u) n‖ = ∑ n ∈ u.support, ‖u n‖ := by
  simp only [Finsupp.support_neg, Finsupp.coe_neg, Pi.neg_apply, norm_neg]

noncomputable instance instZero : Zero C00L1Algebra := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add C00L1Algebra := ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩
noncomputable instance instNeg : Neg C00L1Algebra := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩
noncomputable instance instSub : Sub C00L1Algebra := ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩
noncomputable instance instSMulNat : SMul ℕ C00L1Algebra := ⟨fun n f ↦ ⟨n • f.toFinsupp⟩⟩
noncomputable instance instSMulInt : SMul ℤ C00L1Algebra := ⟨fun z f ↦ ⟨z • f.toFinsupp⟩⟩
noncomputable instance instSMulComplex : SMul ℂ C00L1Algebra := ⟨fun c f ↦ ⟨c • f.toFinsupp⟩⟩
noncomputable instance instMul : Mul C00L1Algebra :=
  ⟨fun f g ↦ ⟨Finsupp.zipWith (· * ·) (mul_zero 0) f.toFinsupp g.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_zero : (0 : C00L1Algebra).toFinsupp = 0 := by rfl
@[simp, grind =] theorem toFinsupp_add (f g : C00L1Algebra) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := by rfl
@[simp, grind =] theorem toFinsupp_neg (f : C00L1Algebra) :
    (-f).toFinsupp = -f.toFinsupp := by rfl
@[simp, grind =] theorem toFinsupp_sub (f g : C00L1Algebra) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := by rfl
@[simp, grind =] theorem toFinsupp_smul (c : ℂ) (f : C00L1Algebra) :
    (c • f).toFinsupp = c • f.toFinsupp := by rfl
@[simp, grind =] theorem toFinsupp_mul_apply (f g : C00L1Algebra) (n : ℕ) :
    (f * g).toFinsupp n = f.toFinsupp n * g.toFinsupp n := by rfl

noncomputable instance instNonUnitalCommRing : NonUnitalCommRing C00L1Algebra where
  add_assoc f g h := C00L1Algebra.ext (add_assoc f.toFinsupp g.toFinsupp h.toFinsupp)
  zero_add f := C00L1Algebra.ext (zero_add f.toFinsupp)
  add_zero f := C00L1Algebra.ext (add_zero f.toFinsupp)
  nsmul := (· • ·)
  nsmul_zero f := C00L1Algebra.ext (zero_smul ℕ f.toFinsupp)
  nsmul_succ n f := C00L1Algebra.ext (succ_nsmul f.toFinsupp n)
  neg_add_cancel f := C00L1Algebra.ext (neg_add_cancel f.toFinsupp)
  zsmul := (· • ·)
  zsmul_zero' f := C00L1Algebra.ext (zero_smul ℤ f.toFinsupp)
  zsmul_succ' n f := C00L1Algebra.ext (SubNegMonoid.zsmul_succ' n f.toFinsupp)
  zsmul_neg' n f := C00L1Algebra.ext (SubNegMonoid.zsmul_neg' n f.toFinsupp)
  sub_eq_add_neg f g := C00L1Algebra.ext (sub_eq_add_neg f.toFinsupp g.toFinsupp)
  add_comm f g := C00L1Algebra.ext (add_comm f.toFinsupp g.toFinsupp)
  left_distrib f g h := C00L1Algebra.ext <| Finsupp.ext fun n ↦ by
    simp only [toFinsupp_mul_apply, toFinsupp_add, Finsupp.coe_add, Pi.add_apply, mul_add]
  right_distrib f g h := C00L1Algebra.ext <| Finsupp.ext fun n ↦ by
    simp only [toFinsupp_mul_apply, toFinsupp_add, Finsupp.coe_add, Pi.add_apply, add_mul]
  zero_mul f := C00L1Algebra.ext <| Finsupp.ext fun n ↦ by
    simp only [toFinsupp_mul_apply, toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul]
  mul_zero f := C00L1Algebra.ext <| Finsupp.ext fun n ↦ by
    simp only [toFinsupp_mul_apply, toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
  mul_assoc f g h := C00L1Algebra.ext <| Finsupp.ext fun n ↦ by
    simp only [toFinsupp_mul_apply, mul_assoc]
  mul_comm f g := C00L1Algebra.ext <| Finsupp.ext fun n ↦ by
    simp only [toFinsupp_mul_apply, mul_comm]

noncomputable instance instModule : Module ℂ C00L1Algebra where
  one_smul f := C00L1Algebra.ext (one_smul ℂ f.toFinsupp)
  mul_smul c d f := C00L1Algebra.ext (mul_smul c d f.toFinsupp)
  smul_zero c := C00L1Algebra.ext (smul_zero c)
  smul_add c f g := C00L1Algebra.ext (smul_add c f.toFinsupp g.toFinsupp)
  add_smul c d f := C00L1Algebra.ext (add_smul c d f.toFinsupp)
  zero_smul f := C00L1Algebra.ext (zero_smul ℂ f.toFinsupp)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup C00L1Algebra :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun f := ∑ n ∈ f.toFinsupp.support, ‖f.toFinsupp n‖
      map_zero' := by simp
      add_le' f g := by exact sum_norm_add_le f.toFinsupp g.toFinsupp
      neg' f := by exact sum_norm_neg f.toFinsupp
      eq_zero_of_map_eq_zero' f hf := by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ norm_nonneg _).mp hf
        refine C00L1Algebra.ext <| Finsupp.ext fun n ↦ ?_
        by_cases hn : n ∈ f.toFinsupp.support
        · exact norm_eq_zero.mp (hall n hn)
        · exact Finsupp.notMem_support_iff.mp hn }

/-- The $\ell^1$-norm on `C00L1Algebra`. -/
theorem norm_def (f : C00L1Algebra) :
    ‖f‖ = ∑ n ∈ f.toFinsupp.support, ‖f.toFinsupp n‖ := by rfl

private theorem sum_norm_le_norm (f : C00L1Algebra) (s : Finset ℕ) :
    ∑ n ∈ s, ‖f.toFinsupp n‖ ≤ ‖f‖ := by
  rw [norm_def]; exact sum_norm_le f.toFinsupp s

noncomputable instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing C00L1Algebra :=
  { C00L1Algebra.instNonUnitalCommRing, C00L1Algebra.instNormedAddCommGroup with
    norm_mul_le f g := by
      rw [norm_def, norm_def, norm_def]
      have hsupp : (f * g).toFinsupp.support ⊆ f.toFinsupp.support := fun n hn ↦ by
        rw [Finsupp.mem_support_iff] at hn ⊢
        intro hfn; apply hn; rw [toFinsupp_mul_apply, hfn, zero_mul]
      rw [← sum_norm_eq_of_subset (f * g).toFinsupp hsupp, Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [toFinsupp_mul_apply, norm_mul]
      have hgn : ‖g.toFinsupp n‖ ≤ ∑ m ∈ g.toFinsupp.support, ‖g.toFinsupp m‖ := by
        simpa only [Finset.sum_singleton] using sum_norm_le g.toFinsupp {n}
      exact mul_le_mul_of_nonneg_left hgn (norm_nonneg _) }

noncomputable instance instNormedSpace : NormedSpace ℂ C00L1Algebra where
  norm_smul_le c f := by
    classical
    rw [norm_def, norm_def, toFinsupp_smul]
    rw [← sum_norm_eq_of_subset (c • f.toFinsupp) Finsupp.support_smul, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ ↦ by simp

instance instIsScalarTower : IsScalarTower ℂ C00L1Algebra C00L1Algebra where
  smul_assoc c f g := C00L1Algebra.ext <| Finsupp.ext fun n ↦ by simp [mul_assoc]

instance instSMulCommClass : SMulCommClass ℂ C00L1Algebra C00L1Algebra where
  smul_comm c f g := C00L1Algebra.ext <| Finsupp.ext fun n ↦ by simp [mul_left_comm]

/-- Basis sequence element supported at a single index `k : ℕ`. -/
noncomputable def single (k : ℕ) (c : ℂ) : C00L1Algebra :=
  ⟨Finsupp.single k c⟩

/-- Underlying finitely supported sequence of `C00L1Algebra.single`. -/
@[simp, grind =]
theorem toFinsupp_single (k : ℕ) (c : ℂ) :
    (single k c).toFinsupp = Finsupp.single k c := by rfl

/-- Coordinatewise evaluation of a finite sum in `C00L1Algebra`. -/
@[simp, grind =]
theorem toFinsupp_sum_apply {ι : Type*} (s : Finset ι) (g : ι → C00L1Algebra) (n : ℕ) :
    (∑ i ∈ s, g i).toFinsupp n = ∑ i ∈ s, (g i).toFinsupp n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end C00L1Algebra

/-- `C00L1Algebra` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_c00L1Algebra : ¬ FiniteDimensional ℂ C00L1Algebra := by
  intro hfin
  let N : ℕ := Module.finrank ℂ C00L1Algebra + 1
  let incl : (Fin N → ℂ) →ₗ[ℂ] C00L1Algebra :=
    { toFun w := ∑ i : Fin N, w i • C00L1Algebra.single i.val 1
      map_add' w₁ w₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c w := by simp [Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective incl := by
    intro w₁ w₂ hw
    funext i
    have hi := congrArg (fun f : C00L1Algebra ↦ f.toFinsupp i.val) hw
    dsimp only [incl, LinearMap.coe_mk, AddHom.coe_mk] at hi
    rw [C00L1Algebra.toFinsupp_sum_apply, C00L1Algebra.toFinsupp_sum_apply,
      Finset.sum_eq_single i, Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Finsupp.single_eq_of_ne (Fin.val_ne_of_ne (Ne.symm hji))]
    · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
    · intro j _ hji; simp [Finsupp.single_eq_of_ne (Fin.val_ne_of_ne (Ne.symm hji))]
    · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
  have hle : Module.finrank ℂ (Fin N → ℂ) ≤ Module.finrank ℂ C00L1Algebra :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  omega

/-- Every finitely supported sequence is equal to its product with the indicator of its support,
so $(c_{00})^2 = c_{00}$. -/
theorem squareSubmodule_c00L1Algebra_eq_top : squareSubmodule ℂ C00L1Algebra = ⊤ := by
  rw [eq_top_iff]
  intro f _
  let p : C00L1Algebra := ∑ k ∈ f.toFinsupp.support, C00L1Algebra.single k 1
  have hfp : f * p = f := by
    apply C00L1Algebra.ext
    ext n
    rw [C00L1Algebra.toFinsupp_mul_apply, C00L1Algebra.toFinsupp_sum_apply]
    by_cases hn : n ∈ f.toFinsupp.support
    · have hp : (∑ k ∈ f.toFinsupp.support, (C00L1Algebra.single k 1).toFinsupp n) = 1 := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [Finsupp.single_eq_of_ne (Ne.symm hkn)]
        · intro hn'; exact (hn' hn).elim
      rw [hp, mul_one]
    · rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
  rw [← hfp]
  exact mul_mem_squareSubmodule f p

/-- `C00L1Algebra` does not have DSAP. -/
theorem not_hasDSAP_c00L1Algebra : ¬ HasDSAP C00L1Algebra :=
  not_hasDSAP_of_squareSubmodule_eq_top squareSubmodule_c00L1Algebra_eq_top

/-- `C00L1Algebra` has no left identity. -/
theorem not_hasLeftIdentity_c00L1Algebra : ¬ HasLeftIdentity C00L1Algebra := by
  rw [hasLeftIdentity_def]
  rintro ⟨e, he⟩
  let N : ℕ := e.toFinsupp.support.sup id + 1
  have hnotMem : N ∉ e.toFinsupp.support := by
    intro hmem
    have hle : N ≤ e.toFinsupp.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have heN : e.toFinsupp N = 0 := Finsupp.notMem_support_iff.mp hnotMem
  have h1 := congrArg (fun f : C00L1Algebra ↦ f.toFinsupp N) (he (C00L1Algebra.single N 1))
  simp [heN] at h1

/-- `C00L1Algebra` has no right identity. -/
theorem not_hasRightIdentity_c00L1Algebra : ¬ HasRightIdentity C00L1Algebra := by
  rw [hasRightIdentity_def]
  rintro ⟨e, he⟩
  exact not_hasLeftIdentity_c00L1Algebra
    ((hasLeftIdentity_def C00L1Algebra).mpr ⟨e, fun a ↦ (mul_comm e a).trans (he a)⟩)

/-- `C00L1Algebra` admits no bounded right approximate identity. -/
theorem not_hasBoundedRightApproxIdentity_c00L1Algebra :
    ¬ HasBoundedRightApproxIdentity C00L1Algebra := by
  rw [hasBoundedRightApproxIdentity_def]
  rintro ⟨ι, l, hl, e, M, he_bound, he_lim⟩
  let _ : l.NeBot := hl
  let N : ℕ := Nat.floor (max M 0) + 2
  let f : C00L1Algebra := ∑ k ∈ Finset.range N, C00L1Algebra.single k 1
  have hf_apply : ∀ k ∈ Finset.range N, f.toFinsupp k = 1 := by
    intro k hk
    rw [C00L1Algebra.toFinsupp_sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Finsupp.single_eq_of_ne (Ne.symm hjk)]
    · intro hk'; exact (hk' hk).elim
  have hlower : ∀ u : C00L1Algebra, ‖u‖ ≤ M → 1 ≤ ‖f * u - f‖ := by
    intro u hu
    have hsum_diff :
        (N : ℝ) - ∑ k ∈ Finset.range N, ‖u.toFinsupp k‖ ≤
          ∑ k ∈ Finset.range N, ‖(f * u - f).toFinsupp k‖ := by
      have hcard : (N : ℝ) = ∑ _k ∈ Finset.range N, (1 : ℝ) := by simp
      rw [hcard, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [C00L1Algebra.toFinsupp_sub, Finsupp.coe_sub, Pi.sub_apply,
        C00L1Algebra.toFinsupp_mul_apply, hf_apply k hk, one_mul]
      have htri := norm_sub_norm_le (1 : ℂ) (u.toFinsupp k)
      rw [norm_one, norm_sub_rev] at htri
      exact htri
    have hsum_u := C00L1Algebra.sum_norm_le_norm u (Finset.range N)
    have hsum_fu := C00L1Algebra.sum_norm_le_norm (f * u - f) (Finset.range N)
    have hM_lt : max M 0 < (Nat.floor (max M 0) : ℝ) + 1 := Nat.lt_floor_add_one (max M 0)
    have hM_le : M ≤ max M 0 := le_max_left M 0
    have hN_cast : (N : ℝ) = (Nat.floor (max M 0) : ℝ) + 2 := by
      dsimp only [N]; push_cast; ring
    linarith
  have hev := (tendsto_iff_norm_sub_tendsto_zero.mp (he_lim f)).eventually (gt_mem_nhds zero_lt_one)
  rcases hev.exists with ⟨i, hi⟩
  have hge := hlower (e i) (he_bound i)
  linarith

/-- `C00L1Algebra` admits no bounded left approximate identity. -/
theorem not_hasBoundedLeftApproxIdentity_c00L1Algebra :
    ¬ HasBoundedLeftApproxIdentity C00L1Algebra := by
  rw [hasBoundedLeftApproxIdentity_def]
  rintro ⟨ι, l, hl, e, M, he_bound, he_lim⟩
  refine not_hasBoundedRightApproxIdentity_c00L1Algebra
    ((hasBoundedRightApproxIdentity_def C00L1Algebra).mpr
      ⟨ι, l, hl, e, M, he_bound, fun a ↦ ?_⟩)
  exact (he_lim a).congr fun i ↦ mul_comm (e i) a

/-- `C00L1Algebra` admits no two-sided bounded approximate identity. -/
theorem not_hasBoundedApproxIdentity_c00L1Algebra :
    ¬ HasBoundedApproxIdentity C00L1Algebra :=
  fun h ↦ not_hasBoundedRightApproxIdentity_c00L1Algebra h.hasBoundedRightApproxIdentity

/-- `C00L1Algebra` does admit an (unbounded) left approximate identity given by finite-prefix
indicators. -/
theorem hasLeftApproxIdentity_c00L1Algebra : HasLeftApproxIdentity C00L1Algebra := by
  rw [hasLeftApproxIdentity_def]
  refine ⟨ℕ, atTop, Filter.atTop_neBot,
    fun N ↦ ∑ k ∈ Finset.range N, C00L1Algebra.single k 1, fun f ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (f.toFinsupp.support.sup id + 1)] with N hN
  symm
  apply C00L1Algebra.ext
  ext n
  rw [C00L1Algebra.toFinsupp_mul_apply, C00L1Algebra.toFinsupp_sum_apply]
  by_cases hn : n ∈ f.toFinsupp.support
  · have hn_lt : n < N := by
      have hle : n ≤ f.toFinsupp.support.sup id := Finset.le_sup (f := id) hn
      omega
    have hp : (∑ k ∈ Finset.range N, (C00L1Algebra.single k 1).toFinsupp n) = 1 := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [Finsupp.single_eq_of_ne (Ne.symm hkn)]
      · intro hn_mem; exact (hn_mem (Finset.mem_range.mpr hn_lt)).elim
    rw [hp, one_mul]
  · rw [Finsupp.notMem_support_iff.mp hn, mul_zero]

/-- `C00L1Algebra` does admit an (unbounded) right approximate identity given by finite-prefix
indicators. -/
theorem hasRightApproxIdentity_c00L1Algebra : HasRightApproxIdentity C00L1Algebra := by
  rcases (hasLeftApproxIdentity_def C00L1Algebra).mp hasLeftApproxIdentity_c00L1Algebra with
    ⟨ι, l, hl, e, he⟩
  exact (hasRightApproxIdentity_def C00L1Algebra).mpr
    ⟨ι, l, hl, e, fun a ↦ (he a).congr fun i ↦ mul_comm (e i) a⟩

end C00L1Algebra

/-! ### Incomplete normed algebra counterexample with BAI and codimension-1 DSAP -/

section IncompleteBAIAlgebra

private noncomputable abbrev LInftySeq := lp (fun _ : ℕ ↦ ℂ) ⊤

private noncomputable def invSeqLp : LInftySeq :=
  ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    dsimp only
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hn⟩

@[simp]
private theorem invSeqLp_apply (n : ℕ) :
    invSeqLp n = ((n + 1 : ℕ) : ℂ)⁻¹ :=
  rfl

private def finSuppSetLp : Set LInftySeq :=
  {f | Set.Finite {n : ℕ | f n ≠ 0}}

private noncomputable def invPowSetLp : Set LInftySeq :=
  Set.range (fun k : ℕ ↦ invSeqLp ^ (k + 1))

private noncomputable def incompleteBAISubmodule : Submodule ℂ LInftySeq :=
  Submodule.span ℂ (finSuppSetLp ∪ invPowSetLp)

private theorem mul_mem_finSuppSetLp_left {f : LInftySeq} (hf : f ∈ finSuppSetLp)
    (g : LInftySeq) : f * g ∈ finSuppSetLp := by
  refine hf.subset fun n hn hfn ↦ hn ?_
  change f n * g n = 0
  rw [hfn, zero_mul]

private theorem mul_mem_incompleteBAISubmodule {x y : LInftySeq}
    (hx : x ∈ incompleteBAISubmodule) (hy : y ∈ incompleteBAISubmodule) :
    x * y ∈ incompleteBAISubmodule := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with hu_fin | ⟨j, rfl⟩
    · exact Submodule.subset_span (Or.inl (mul_mem_finSuppSetLp_left hu_fin y))
    · induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hv with hv_fin | ⟨k, rfl⟩
        · rw [mul_comm]
          exact Submodule.subset_span (Or.inl (mul_mem_finSuppSetLp_left hv_fin _))
        · rw [← pow_add]
          refine Submodule.subset_span (Or.inr ⟨j + k + 1, ?_⟩)
          have hexp : j + 1 + (k + 1) = j + k + 1 + 1 := by omega
          exact congrArg (invSeqLp ^ ·) hexp.symm
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ =>
        rw [mul_add]; exact incompleteBAISubmodule.add_mem ih₁ ih₂
      | smul c v _ ih =>
        rw [mul_smul_comm]; exact incompleteBAISubmodule.smul_mem c ih
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rw [add_mul]; exact incompleteBAISubmodule.add_mem ih₁ ih₂
  | smul c u _ ih =>
    rw [smul_mul_assoc]; exact incompleteBAISubmodule.smul_mem c ih

/-- The non-unital subalgebra of $\ell^\infty(\mathbb{N}, \mathbb{C})$ spanned by all finitely
supported sequences and all positive powers of $n \mapsto (n + 1)^{-1}$. -/
noncomputable def incompleteBAISubalgebra :
    NonUnitalSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) ⊤) where
  carrier := incompleteBAISubmodule
  add_mem' hx hy := incompleteBAISubmodule.add_mem hx hy
  zero_mem' := incompleteBAISubmodule.zero_mem
  mul_mem' hx hy := mul_mem_incompleteBAISubmodule hx hy
  smul_mem' c _ hx := incompleteBAISubmodule.smul_mem c hx

private theorem mem_incompleteBAISubalgebra_iff (f : LInftySeq) :
    f ∈ incompleteBAISubalgebra ↔ f ∈ incompleteBAISubmodule := by
  rfl

/-- The incomplete complex normed algebra $\mathcal{A} \subseteq \ell^\infty(\mathbb{N},
\mathbb{C})$ spanned by finitely supported sequences together with positive powers of
$(n + 1)^{-1}$, carrying the restricted coordinatewise operations and $\ell^\infty$ supremum
norm. -/
abbrev IncompleteBAIAlgebra : Type := incompleteBAISubalgebra

namespace IncompleteBAIAlgebra

/-- Coordinate unit sequence `lp.single ⊤ k c` inside `IncompleteBAIAlgebra`. -/
noncomputable def single (k : ℕ) (c : ℂ) : IncompleteBAIAlgebra :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℂ) ⊤ k c,
    (mem_incompleteBAISubalgebra_iff _).mpr <| Submodule.subset_span <| Or.inl <|
      (Set.finite_singleton k).subset fun n (hn : lp.single (E := fun _ : ℕ ↦ ℂ) ⊤ k c n ≠ 0) ↦ by
        rw [Set.mem_singleton_iff]
        by_contra hnk
        exact hn (lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) ⊤ k c hnk)⟩

/-- Coercion of `IncompleteBAIAlgebra.single` to $\ell^\infty(\mathbb{N}, \mathbb{C})$. -/
@[simp, grind =]
theorem coe_single (k : ℕ) (c : ℂ) :
    ((single k c : IncompleteBAIAlgebra) : lp (fun _ : ℕ ↦ ℂ) ⊤) =
      lp.single (E := fun _ : ℕ ↦ ℂ) ⊤ k c := by
  rfl

/-- The harmonic generator `n ↦ (n + 1)⁻¹` inside `IncompleteBAIAlgebra`. -/
noncomputable def invSeq : IncompleteBAIAlgebra :=
  ⟨invSeqLp, (mem_incompleteBAISubalgebra_iff _).mpr <|
    Submodule.subset_span <| Or.inr ⟨0, pow_one invSeqLp⟩⟩

private theorem coe_invSeq : ((invSeq : IncompleteBAIAlgebra) : LInftySeq) = invSeqLp := by
  rfl

/-- Finite-prefix indicator sequence `∑ k ∈ range N, single k 1` inside `IncompleteBAIAlgebra`. -/
noncomputable def prefixId (N : ℕ) : IncompleteBAIAlgebra :=
  ∑ k ∈ Finset.range N, single k 1

private theorem prefixId_eq (N : ℕ) : prefixId N = ∑ k ∈ Finset.range N, single k 1 := by
  rfl

private theorem coe_sum_apply {ι : Type*} (s : Finset ι) (g : ι → IncompleteBAIAlgebra) (n : ℕ) :
    ((∑ i ∈ s, g i : IncompleteBAIAlgebra) : LInftySeq) n =
      ∑ i ∈ s, ((g i : IncompleteBAIAlgebra) : LInftySeq) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, NonUnitalSubalgebra.coe_add, lp.coeFn_add,
      Pi.add_apply, ih]

/-- Below index `N`, `IncompleteBAIAlgebra.prefixId N` evaluates to `1`. -/
theorem prefixId_apply_of_lt {N n : ℕ} (hn : n < N) :
    ((prefixId N : IncompleteBAIAlgebra) : lp (fun _ : ℕ ↦ ℂ) ⊤) n = 1 := by
  rw [prefixId_eq, coe_sum_apply, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    rw [coe_single]
    exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) ⊤ k 1 (Ne.symm hkn)
  · intro hn_mem
    exact (hn_mem (Finset.mem_range.mpr hn)).elim

/-- From index `N` onward, `IncompleteBAIAlgebra.prefixId N` evaluates to `0`. -/
theorem prefixId_apply_of_ge {N n : ℕ} (hn : N ≤ n) :
    ((prefixId N : IncompleteBAIAlgebra) : lp (fun _ : ℕ ↦ ℂ) ⊤) n = 0 := by
  rw [prefixId_eq, coe_sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : n ≠ k := by
    have hk_lt : k < N := Finset.mem_range.mp hk
    omega
  rw [coe_single]
  exact lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) ⊤ k 1 hkn

/-- Every finite-prefix indicator in `IncompleteBAIAlgebra` has $\ell^\infty$ norm at most `1`. -/
theorem norm_prefixId_le_one (N : ℕ) : ‖prefixId N‖ ≤ 1 := by
  change ‖((prefixId N : IncompleteBAIAlgebra) : LInftySeq)‖ ≤ 1
  refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
  by_cases hn : n < N
  · rw [prefixId_apply_of_lt hn, norm_one]
  · rw [prefixId_apply_of_ge (Nat.le_of_not_lt hn), norm_zero]
    exact zero_le_one

private theorem eventually_eq_zero_of_finSupp {f : LInftySeq} (hf : f ∈ finSuppSetLp) :
    ∀ᶠ n : ℕ in atTop, f n = 0 := by
  let s : Finset ℕ := hf.toFinset
  filter_upwards [eventually_ge_atTop (s.sup id + 1)] with n hn
  by_contra hfn
  have hmem : n ∈ s := hf.mem_toFinset.mpr hfn
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hmem
  omega

private theorem tendsto_invSeqLp_zero :
    Tendsto (fun n : ℕ ↦ invSeqLp n) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine hreal.congr fun n ↦ ?_
  rw [invSeqLp_apply, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, one_div]

private theorem tendsto_zero_of_mem (x : IncompleteBAIAlgebra) :
    Tendsto (fun n : ℕ ↦ (x : LInftySeq) n) atTop (nhds 0) := by
  let c0Sub : Submodule ℂ LInftySeq :=
    { carrier := {f | Tendsto (fun n : ℕ ↦ f n) atTop (nhds 0)}
      zero_mem' := tendsto_const_nhds
      add_mem' {f g} hf hg := by
        simpa only [Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply, add_zero] using hf.add hg
      smul_mem' c {f} hf := by
        simpa only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_zero]
          using hf.const_mul c }
  have hle : incompleteBAISubmodule ≤ c0Sub := by
    rw [incompleteBAISubmodule, Submodule.span_le]
    rintro f (hf | ⟨k, rfl⟩)
    · exact tendsto_const_nhds.congr' ((eventually_eq_zero_of_finSupp hf).mono fun _ h ↦ h.symm)
    · have hpow := tendsto_invSeqLp_zero.pow (k + 1)
      rw [zero_pow (Nat.succ_ne_zero k)] at hpow
      exact hpow
  exact hle ((mem_incompleteBAISubalgebra_iff x.1).mp x.2)

private theorem exists_scaled_tendsto (x : IncompleteBAIAlgebra) :
    ∃ c : ℂ, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x : LInftySeq) n) atTop (nhds c) := by
  let asympSub : Submodule ℂ LInftySeq :=
    { carrier := {f | ∃ c : ℂ, Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * f n) atTop (nhds c)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro f g ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
        refine ⟨c₁ + c₂, (hc₁.add hc₂).congr fun n ↦ ?_⟩
        simp [mul_add]
      smul_mem' := by
        rintro a f ⟨c, hc⟩
        refine ⟨a * c, (hc.const_mul a).congr fun n ↦ ?_⟩
        simp [mul_left_comm] }
  have hle : incompleteBAISubmodule ≤ asympSub := by
    rw [incompleteBAISubmodule, Submodule.span_le]
    rintro f (hf | ⟨k, rfl⟩)
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_eq_zero_of_finSupp hf] with n hn
      rw [hn, mul_zero]
    · cases k with
      | zero =>
        refine ⟨1, tendsto_const_nhds.congr fun n ↦ ?_⟩
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        dsimp only [zero_add]
        rw [pow_one, invSeqLp_apply, mul_inv_cancel₀ hne]
      | succ m =>
        refine ⟨0, ?_⟩
        have hpow := tendsto_invSeqLp_zero.pow (m + 1)
        rw [zero_pow (Nat.succ_ne_zero m)] at hpow
        refine hpow.congr fun n ↦ ?_
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        change (invSeqLp n) ^ (m + 1) = ((n + 1 : ℕ) : ℂ) * (invSeqLp n) ^ (m + 2)
        rw [pow_succ' (invSeqLp n) (m + 1), ← mul_assoc, invSeqLp_apply, mul_inv_cancel₀ hne,
          one_mul]
  exact hle ((mem_incompleteBAISubalgebra_iff x.1).mp x.2)

/-- The explicit asymptotic linear functional
$\varphi(x) = \lim_{n \to \infty} (n + 1) x(n)$ on `IncompleteBAIAlgebra`. -/
noncomputable def asympFunctional : IncompleteBAIAlgebra →ₗ[ℂ] ℂ where
  toFun x := (exists_scaled_tendsto x).choose
  map_add' x y := by
    have hx := (exists_scaled_tendsto x).choose_spec
    have hy := (exists_scaled_tendsto y).choose_spec
    have hxy := (exists_scaled_tendsto (x + y)).choose_spec
    have hsum :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * ((x + y : IncompleteBAIAlgebra) : LInftySeq) n)
          atTop (nhds ((exists_scaled_tendsto x).choose + (exists_scaled_tendsto y).choose)) :=
      (hx.add hy).congr fun n ↦ by
        rw [NonUnitalSubalgebra.coe_add, lp.coeFn_add, Pi.add_apply, mul_add]
    exact tendsto_nhds_unique hxy hsum
  map_smul' c x := by
    have hx := (exists_scaled_tendsto x).choose_spec
    have hcx := (exists_scaled_tendsto (c • x)).choose_spec
    have hsmul :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * ((c • x : IncompleteBAIAlgebra) : LInftySeq) n)
          atTop (nhds (c * (exists_scaled_tendsto x).choose)) :=
      (hx.const_mul c).congr fun n ↦ by
        rw [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    simpa only [RingHom.id_apply, smul_eq_mul] using tendsto_nhds_unique hcx hsmul

/-- Every element `x : IncompleteBAIAlgebra` satisfies `(n + 1) * x n → asympFunctional x`. -/
theorem tendsto_asympFunctional (x : IncompleteBAIAlgebra) :
    Tendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * ((x : IncompleteBAIAlgebra) : lp (fun _ : ℕ ↦ ℂ) ⊤) n)
      atTop (nhds (asympFunctional x)) :=
  (exists_scaled_tendsto x).choose_spec

/-- On the harmonic generator `invSeq`, `asympFunctional` evaluates to `1`. -/
@[simp, grind =]
theorem asympFunctional_invSeq : asympFunctional invSeq = 1 := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (invSeq : LInftySeq) n) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [coe_invSeq, invSeqLp_apply, mul_inv_cancel₀ hne]
  exact tendsto_nhds_unique (tendsto_asympFunctional invSeq) h1

/-- `asympFunctional` vanishes on every product in `IncompleteBAIAlgebra`. -/
@[simp, grind =]
theorem asympFunctional_mul (x y : IncompleteBAIAlgebra) :
    asympFunctional (x * y) = 0 := by
  have hxy := tendsto_asympFunctional (x * y)
  have h0 :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * ((x * y : IncompleteBAIAlgebra) : LInftySeq) n)
        atTop (nhds 0) := by
    have hprod := (tendsto_asympFunctional x).mul (tendsto_zero_of_mem y)
    rw [mul_zero] at hprod
    refine hprod.congr fun n ↦ ?_
    change (((n + 1 : ℕ) : ℂ) * (x : LInftySeq) n) * (y : LInftySeq) n =
      ((n + 1 : ℕ) : ℂ) * ((x : LInftySeq) n * (y : LInftySeq) n)
    ring
  exact tendsto_nhds_unique hxy h0

/-- The kernel of `asympFunctional` is equal to `squareSubmodule ℂ IncompleteBAIAlgebra`. -/
theorem ker_asympFunctional_eq_squareSubmodule :
    LinearMap.ker asympFunctional = squareSubmodule ℂ IncompleteBAIAlgebra := by
  apply le_antisymm
  · intro x hx
    have hdecomp : ∀ f ∈ incompleteBAISubmodule,
        ∃ (y : IncompleteBAIAlgebra) (c : ℂ),
          y ∈ squareSubmodule ℂ IncompleteBAIAlgebra ∧ f = (y : LInftySeq) + c • invSeqLp := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem u hu =>
        rcases hu with hu_fin | ⟨k, rfl⟩
        · let s : Finset ℕ := hu_fin.toFinset
          let N : ℕ := s.sup id + 1
          let uAlg : IncompleteBAIAlgebra :=
            ⟨u, (mem_incompleteBAISubalgebra_iff u).mpr (Submodule.subset_span (Or.inl hu_fin))⟩
          refine ⟨uAlg * prefixId N, 0, mul_mem_squareSubmodule uAlg (prefixId N), ?_⟩
          rw [zero_smul, add_zero]
          ext n
          change u n = u n * ((prefixId N : IncompleteBAIAlgebra) : LInftySeq) n
          by_cases hn : u n = 0
          · rw [hn, zero_mul]
          · have hn_mem : n ∈ s := hu_fin.mem_toFinset.mpr hn
            have hn_lt : n < N := by
              have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn_mem
              omega
            rw [prefixId_apply_of_lt hn_lt, mul_one]
        · cases k with
          | zero =>
            exact ⟨0, 1, (squareSubmodule ℂ IncompleteBAIAlgebra).zero_mem, by simp⟩
          | succ m =>
            let vAlg : IncompleteBAIAlgebra :=
              ⟨invSeqLp ^ (m + 1), (mem_incompleteBAISubalgebra_iff _).mpr
                (Submodule.subset_span (Or.inr ⟨m, rfl⟩))⟩
            refine ⟨invSeq * vAlg, 0, mul_mem_squareSubmodule invSeq vAlg, ?_⟩
            rw [zero_smul, add_zero]
            ext n
            change (invSeqLp ^ (m + 2)) n = ((invSeq : IncompleteBAIAlgebra) : LInftySeq) n *
              (invSeqLp ^ (m + 1)) n
            rw [coe_invSeq]
            simp [pow_succ']
      | zero =>
        exact ⟨0, 0, (squareSubmodule ℂ IncompleteBAIAlgebra).zero_mem, by simp⟩
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨y₁, c₁, hy₁, rfl⟩
        rcases ih₂ with ⟨y₂, c₂, hy₂, rfl⟩
        refine ⟨y₁ + y₂, c₁ + c₂, (squareSubmodule ℂ IncompleteBAIAlgebra).add_mem hy₁ hy₂, ?_⟩
        push_cast
        rw [add_smul]
        abel
      | smul a u _ ih =>
        rcases ih with ⟨y, c, hy, rfl⟩
        refine ⟨a • y, a * c, (squareSubmodule ℂ IncompleteBAIAlgebra).smul_mem a hy, ?_⟩
        push_cast
        rw [smul_add, smul_smul]
    rcases hdecomp x.1 ((mem_incompleteBAISubalgebra_iff x.1).mp x.2) with ⟨y, c, hy, hxeq⟩
    have hx_eq : x = y + c • invSeq := by
      apply Subtype.ext
      simpa only [NonUnitalSubalgebra.coe_add, Submodule.coe_toSubalgebra, SetLike.val_smul,
        coe_invSeq] using hxeq
    have hy_zero : asympFunctional y = 0 :=
      (squareSubmodule_le_ker_iff.mpr asympFunctional_mul) hy
    have hc_zero : c = 0 := by
      have h0 : asympFunctional x = 0 := hx
      rw [hx_eq, map_add, map_smul, hy_zero, asympFunctional_invSeq, smul_eq_mul, mul_one,
        zero_add] at h0
      exact h0
    rw [hx_eq, hc_zero, zero_smul, add_zero]
    exact hy
  · exact squareSubmodule_le_ker_iff.mpr asympFunctional_mul

end IncompleteBAIAlgebra

/-- `IncompleteBAIAlgebra` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_incompleteBAIAlgebra :
    ¬ FiniteDimensional ℂ IncompleteBAIAlgebra := by
  intro hfin
  let N : ℕ := Module.finrank ℂ IncompleteBAIAlgebra + 1
  let incl : (Fin N → ℂ) →ₗ[ℂ] IncompleteBAIAlgebra :=
    { toFun w := ∑ i : Fin N, w i • IncompleteBAIAlgebra.single i.val 1
      map_add' w₁ w₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c w := by simp [Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective incl := by
    intro w₁ w₂ hw
    funext i
    have hi := congrArg (fun x : IncompleteBAIAlgebra ↦ (x : LInftySeq) i.val) hw
    dsimp only [incl, LinearMap.coe_mk, AddHom.coe_mk] at hi
    rw [IncompleteBAIAlgebra.coe_sum_apply, IncompleteBAIAlgebra.coe_sum_apply,
      Finset.sum_eq_single i, Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji
      simp [lp.single_apply, Pi.single_eq_of_ne (Fin.val_ne_of_ne (Ne.symm hji))]
    · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
    · intro j _ hji
      simp [lp.single_apply, Pi.single_eq_of_ne (Fin.val_ne_of_ne (Ne.symm hji))]
    · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
  have hle : Module.finrank ℂ (Fin N → ℂ) ≤ Module.finrank ℂ IncompleteBAIAlgebra :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  omega

/-- `IncompleteBAIAlgebra` admits a two-sided bounded approximate identity of norm at most `1`. -/
theorem hasBoundedApproxIdentity_incompleteBAIAlgebra :
    HasBoundedApproxIdentity IncompleteBAIAlgebra := by
  rw [hasBoundedApproxIdentity_def]
  refine ⟨ℕ, atTop, Filter.atTop_neBot, IncompleteBAIAlgebra.prefixId, 1,
    IncompleteBAIAlgebra.norm_prefixId_le_one, fun x ↦ ?_⟩
  have hleft : Tendsto (fun N : ℕ ↦ IncompleteBAIAlgebra.prefixId N * x) atTop (nhds x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have hx0 := Metric.tendsto_nhds.mp (IncompleteBAIAlgebra.tendsto_zero_of_mem x) (ε / 2)
      (half_pos hε)
    rw [Filter.eventually_atTop] at hx0 ⊢
    rcases hx0 with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hle : ‖IncompleteBAIAlgebra.prefixId N * x - x‖ ≤ ε / 2 := by
      change ‖((IncompleteBAIAlgebra.prefixId N * x - x : IncompleteBAIAlgebra) : LInftySeq)‖ ≤
        ε / 2
      refine lp.norm_le_of_forall_le (half_pos hε).le fun n ↦ ?_
      change ‖((IncompleteBAIAlgebra.prefixId N : IncompleteBAIAlgebra) : LInftySeq) n *
          (x : LInftySeq) n - (x : LInftySeq) n‖ ≤ ε / 2
      by_cases hn : n < N
      · rw [IncompleteBAIAlgebra.prefixId_apply_of_lt hn, one_mul, sub_self, norm_zero]
        exact (half_pos hε).le
      · rw [IncompleteBAIAlgebra.prefixId_apply_of_ge (Nat.le_of_not_lt hn), zero_mul, zero_sub,
          norm_neg]
        have hdist := hN₀ n (hN.trans (Nat.le_of_not_lt hn))
        rw [dist_zero_right] at hdist
        exact hdist.le
    exact hle.trans_lt (half_lt_self hε)
  exact ⟨hleft, hleft.congr fun N ↦ mul_comm (IncompleteBAIAlgebra.prefixId N) x⟩

/-- `IncompleteBAIAlgebra` admits a bounded left approximate identity. -/
theorem hasBoundedLeftApproxIdentity_incompleteBAIAlgebra :
    HasBoundedLeftApproxIdentity IncompleteBAIAlgebra :=
  hasBoundedApproxIdentity_incompleteBAIAlgebra.hasBoundedLeftApproxIdentity

/-- `IncompleteBAIAlgebra` admits a bounded right approximate identity. -/
theorem hasBoundedRightApproxIdentity_incompleteBAIAlgebra :
    HasBoundedRightApproxIdentity IncompleteBAIAlgebra :=
  hasBoundedApproxIdentity_incompleteBAIAlgebra.hasBoundedRightApproxIdentity

/-- In `IncompleteBAIAlgebra`, the harmonic element `invSeq` does not belong to the square
submodule, so $\mathcal{A}^2 \neq \mathcal{A}$ despite the bounded approximate identity. -/
theorem squareSubmodule_incompleteBAIAlgebra_ne_top :
    squareSubmodule ℂ IncompleteBAIAlgebra ≠ ⊤ := by
  intro htop
  have hmem : IncompleteBAIAlgebra.invSeq ∈ LinearMap.ker IncompleteBAIAlgebra.asympFunctional := by
    rw [IncompleteBAIAlgebra.ker_asympFunctional_eq_squareSubmodule, htop]
    trivial
  have hzero : IncompleteBAIAlgebra.asympFunctional IncompleteBAIAlgebra.invSeq = 0 := hmem
  rw [IncompleteBAIAlgebra.asympFunctional_invSeq] at hzero
  exact one_ne_zero hzero

/-- `IncompleteBAIAlgebra` is not complete under its $\ell^\infty$ norm. -/
theorem not_completeSpace_incompleteBAIAlgebra : ¬ CompleteSpace IncompleteBAIAlgebra := by
  intro hcomp
  exact squareSubmodule_incompleteBAIAlgebra_ne_top
    (squareSubmodule_eq_top_of_hasBoundedApproxIdentity
      hasBoundedApproxIdentity_incompleteBAIAlgebra)

/-- Explicit `ℂ`-linear equivalence between $\mathcal{A} / \mathcal{A}^2$ and `ℂ` for
`IncompleteBAIAlgebra`. -/
noncomputable def quotientSquareEquivComplexIncompleteBAIAlgebra :
    (IncompleteBAIAlgebra ⧸ squareSubmodule ℂ IncompleteBAIAlgebra) ≃ₗ[ℂ] ℂ := by
  have hsurj : Function.Surjective IncompleteBAIAlgebra.asympFunctional := fun c ↦
    ⟨c • IncompleteBAIAlgebra.invSeq, by simp⟩
  exact IncompleteBAIAlgebra.ker_asympFunctional_eq_squareSubmodule ▸
    IncompleteBAIAlgebra.asympFunctional.quotKerEquivOfSurjective hsurj

/-- The quotient `IncompleteBAIAlgebra ⧸ squareSubmodule ℂ IncompleteBAIAlgebra` is a finitely
generated `ℂ`-module. -/
theorem module_finite_quotient_squareSubmodule_incompleteBAIAlgebra :
    Module.Finite ℂ (IncompleteBAIAlgebra ⧸ squareSubmodule ℂ IncompleteBAIAlgebra) :=
  Module.Finite.equiv quotientSquareEquivComplexIncompleteBAIAlgebra.symm

/-- The square submodule of `IncompleteBAIAlgebra` has codimension `1` in
`IncompleteBAIAlgebra`. -/
theorem finrank_quotient_squareSubmodule_incompleteBAIAlgebra :
    Module.finrank ℂ (IncompleteBAIAlgebra ⧸ squareSubmodule ℂ IncompleteBAIAlgebra) = 1 :=
  quotientSquareEquivComplexIncompleteBAIAlgebra.finrank_eq.trans (CommSemiring.finrank_self ℂ)

/-- Despite having a bounded approximate identity and $\dim_{\mathbb{C}}(\mathcal{A}/\mathcal{A}^2)
= 1$, `IncompleteBAIAlgebra` satisfies DSAP. -/
theorem hasDSAP_incompleteBAIAlgebra : HasDSAP IncompleteBAIAlgebra := by
  rw [hasDSAP_def]
  refine ⟨IncompleteBAIAlgebra.asympFunctional, ?_,
    IncompleteBAIAlgebra.ker_asympFunctional_eq_squareSubmodule.ge⟩
  intro hcont
  have hzero := eq_zero_of_continuous_of_hasLeftApproxIdentity
    hasBoundedLeftApproxIdentity_incompleteBAIAlgebra.hasLeftApproxIdentity hcont
    IncompleteBAIAlgebra.ker_asympFunctional_eq_squareSubmodule.ge
  have h1 := IncompleteBAIAlgebra.asympFunctional_invSeq
  rw [hzero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

end IncompleteBAIAlgebra

end Papers.arxiv_2602_16404
