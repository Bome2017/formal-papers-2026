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

public import Papers.arxiv_2602_16404.AlgebraNorms

import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One-Sided Identities, Approximate Identities, and Cohen Factorization

This module formalizes one-sided identities, net-based (bounded) approximate identities,
approximate-identity density of the square submodule, and Cohen's factorization theorem for
complete complex normed algebras from Section 2 of J. G. Patel, *A Class of algebras admitting
infinitely many norm topologies* (`arXiv:2602.16404v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_16404.HasLeftIdentity`, `Papers.arxiv_2602_16404.HasRightIdentity`,
  `Papers.arxiv_2602_16404.HasLeftApproxIdentity`,
  `Papers.arxiv_2602_16404.HasRightApproxIdentity`,
  `Papers.arxiv_2602_16404.HasBoundedLeftApproxIdentity`,
  `Papers.arxiv_2602_16404.HasBoundedRightApproxIdentity`, and
  `Papers.arxiv_2602_16404.HasBoundedApproxIdentity`: one-sided identities and net-based
  approximate identities on normed rings.
* `Papers.arxiv_2602_16404.squareSubmodule_eq_top_of_hasLeftIdentity`,
  `Papers.arxiv_2602_16404.squareSubmodule_eq_top_of_hasRightIdentity`,
  `Papers.arxiv_2602_16404.not_hasDSAP_of_hasLeftIdentity`, and
  `Papers.arxiv_2602_16404.not_hasDSAP_of_hasRightIdentity`: one-sided unital normed algebras
  satisfy $\mathcal{A}^2 = \mathcal{A}$ and never have DSAP.
* `Papers.arxiv_2602_16404.dense_squareSubmodule_of_hasLeftApproxIdentity` and
  `Papers.arxiv_2602_16404.dense_squareSubmodule_of_hasRightApproxIdentity`: any normed algebra
  with a one-sided approximate identity has dense square subalgebra, so every continuous linear
  functional annihilating $\mathcal{A}^2$ vanishes identically.
* `Papers.arxiv_2602_16404.exists_mul_eq_of_hasBoundedRightApproxIdentity` and
  `Papers.arxiv_2602_16404.exists_mul_eq_of_hasBoundedLeftApproxIdentity`: Cohen's factorization
  theorem for complete complex normed algebras with a bounded one-sided approximate identity,
  yielding $\mathcal{A}^2 = \mathcal{A}$ and `¬ HasDSAP A`.

## Source correspondence

* Section 2, Proposition 2.2 (positive direction): `not_hasDSAP_of_hasLeftIdentity`,
  `not_hasDSAP_of_hasRightIdentity`, `not_hasDSAP_of_hasBoundedLeftApproxIdentity`,
  `not_hasDSAP_of_hasBoundedRightApproxIdentity`, `not_hasDSAP_of_hasBoundedApproxIdentity`.

## Formalization Notes

In `arXiv:2602.16404v1`, the statement of Proposition 2.2 is typographically truncated, and its
proof asserts $\mathcal{A} = \mathcal{A}^2$ for any normed algebra with a bounded approximate
identity without assuming completeness. Here the bounded-approximate-identity factorization and
non-DSAP theorems carry the required `[CompleteSpace A]` hypothesis; sharpness counterexamples are
formalized in `Papers/arxiv_2602_16404/ApproxIdentityExamples.lean` and documented in
`README.md#formalization-notes`.
-/

public section

open Filter

namespace Papers.arxiv_2602_16404

universe u

/-! ### One-sided identities and approximate identities -/

section Definitions

/-- A multiplication type `A` has a left identity if there exists `e : A` such that `e * a = a`
for every `a : A`. -/
def HasLeftIdentity (A : Type*) [Mul A] : Prop :=
  ∃ e : A, ∀ a : A, e * a = a

/-- Unfolding theorem for `HasLeftIdentity`. -/
theorem hasLeftIdentity_def (A : Type*) [Mul A] :
    HasLeftIdentity A ↔ ∃ e : A, ∀ a : A, e * a = a := by
  rfl

/-- Characterization of `HasLeftIdentity`. -/
@[simp, grind =]
theorem hasLeftIdentity_iff (A : Type*) [Mul A] :
    HasLeftIdentity A ↔ ∃ e : A, ∀ a : A, e * a = a := by
  rfl

/-- A multiplication type `A` has a right identity if there exists `e : A` such that `a * e = a`
for every `a : A`. -/
def HasRightIdentity (A : Type*) [Mul A] : Prop :=
  ∃ e : A, ∀ a : A, a * e = a

/-- Unfolding theorem for `HasRightIdentity`. -/
theorem hasRightIdentity_def (A : Type*) [Mul A] :
    HasRightIdentity A ↔ ∃ e : A, ∀ a : A, a * e = a := by
  rfl

/-- Characterization of `HasRightIdentity`. -/
@[simp, grind =]
theorem hasRightIdentity_iff (A : Type*) [Mul A] :
    HasRightIdentity A ↔ ∃ e : A, ∀ a : A, a * e = a := by
  rfl

/-- A non-unital seminormed ring `A` has a left approximate identity if there exists a net
`e : ι → A` along a nontrivial filter `l` such that `e i * a → a` for every `a : A`. -/
def HasLeftApproxIdentity (A : Type u) [NonUnitalSeminormedRing A] : Prop :=
  ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ e : ι → A,
    ∀ a : A, Filter.Tendsto (fun i ↦ e i * a) l (nhds a)

/-- Unfolding theorem for `HasLeftApproxIdentity`. -/
theorem hasLeftApproxIdentity_def (A : Type u) [NonUnitalSeminormedRing A] :
    HasLeftApproxIdentity A ↔
      ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ e : ι → A,
        ∀ a : A, Filter.Tendsto (fun i ↦ e i * a) l (nhds a) := by
  rfl

/-- A non-unital seminormed ring `A` has a right approximate identity if there exists a net
`e : ι → A` along a nontrivial filter `l` such that `a * e i → a` for every `a : A`. -/
def HasRightApproxIdentity (A : Type u) [NonUnitalSeminormedRing A] : Prop :=
  ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ e : ι → A,
    ∀ a : A, Filter.Tendsto (fun i ↦ a * e i) l (nhds a)

/-- Unfolding theorem for `HasRightApproxIdentity`. -/
theorem hasRightApproxIdentity_def (A : Type u) [NonUnitalSeminormedRing A] :
    HasRightApproxIdentity A ↔
      ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ e : ι → A,
        ∀ a : A, Filter.Tendsto (fun i ↦ a * e i) l (nhds a) := by
  rfl

/-- A non-unital seminormed ring `A` has a bounded left approximate identity if there exists a
uniformly norm-bounded net `e : ι → A` along a nontrivial filter `l` such that `e i * a → a` for
every `a : A`. -/
def HasBoundedLeftApproxIdentity (A : Type u) [NonUnitalSeminormedRing A] : Prop :=
  ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (e : ι → A) (M : ℝ),
    (∀ i, ‖e i‖ ≤ M) ∧ ∀ a : A, Filter.Tendsto (fun i ↦ e i * a) l (nhds a)

/-- Unfolding theorem for `HasBoundedLeftApproxIdentity`. -/
theorem hasBoundedLeftApproxIdentity_def (A : Type u) [NonUnitalSeminormedRing A] :
    HasBoundedLeftApproxIdentity A ↔
      ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (e : ι → A) (M : ℝ),
        (∀ i, ‖e i‖ ≤ M) ∧ ∀ a : A, Filter.Tendsto (fun i ↦ e i * a) l (nhds a) := by
  rfl

/-- A non-unital seminormed ring `A` has a bounded right approximate identity if there exists a
uniformly norm-bounded net `e : ι → A` along a nontrivial filter `l` such that `a * e i → a` for
every `a : A`. -/
def HasBoundedRightApproxIdentity (A : Type u) [NonUnitalSeminormedRing A] : Prop :=
  ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (e : ι → A) (M : ℝ),
    (∀ i, ‖e i‖ ≤ M) ∧ ∀ a : A, Filter.Tendsto (fun i ↦ a * e i) l (nhds a)

/-- Unfolding theorem for `HasBoundedRightApproxIdentity`. -/
theorem hasBoundedRightApproxIdentity_def (A : Type u) [NonUnitalSeminormedRing A] :
    HasBoundedRightApproxIdentity A ↔
      ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (e : ι → A) (M : ℝ),
        (∀ i, ‖e i‖ ≤ M) ∧ ∀ a : A, Filter.Tendsto (fun i ↦ a * e i) l (nhds a) := by
  rfl

/-- A non-unital seminormed ring `A` has a two-sided bounded approximate identity if there exists
a uniformly norm-bounded net `e : ι → A` along a nontrivial filter `l` such that both
`e i * a → a` and `a * e i → a` for every `a : A`. -/
def HasBoundedApproxIdentity (A : Type u) [NonUnitalSeminormedRing A] : Prop :=
  ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (e : ι → A) (M : ℝ),
    (∀ i, ‖e i‖ ≤ M) ∧
    ∀ a : A, Filter.Tendsto (fun i ↦ e i * a) l (nhds a) ∧
      Filter.Tendsto (fun i ↦ a * e i) l (nhds a)

/-- Unfolding theorem for `HasBoundedApproxIdentity`. -/
theorem hasBoundedApproxIdentity_def (A : Type u) [NonUnitalSeminormedRing A] :
    HasBoundedApproxIdentity A ↔
      ∃ (ι : Type u) (l : Filter ι), l.NeBot ∧ ∃ (e : ι → A) (M : ℝ),
        (∀ i, ‖e i‖ ≤ M) ∧
        ∀ a : A, Filter.Tendsto (fun i ↦ e i * a) l (nhds a) ∧
          Filter.Tendsto (fun i ↦ a * e i) l (nhds a) := by
  rfl

/-- Every two-sided bounded approximate identity is a bounded left approximate identity. -/
theorem HasBoundedApproxIdentity.hasBoundedLeftApproxIdentity {A : Type u}
    [NonUnitalSeminormedRing A] (h : HasBoundedApproxIdentity A) :
    HasBoundedLeftApproxIdentity A := by
  rcases h with ⟨ι, l, hl, e, M, hM, hlim⟩
  exact ⟨ι, l, hl, e, M, hM, fun a ↦ (hlim a).1⟩

/-- Every two-sided bounded approximate identity is a bounded right approximate identity. -/
theorem HasBoundedApproxIdentity.hasBoundedRightApproxIdentity {A : Type u}
    [NonUnitalSeminormedRing A] (h : HasBoundedApproxIdentity A) :
    HasBoundedRightApproxIdentity A := by
  rcases h with ⟨ι, l, hl, e, M, hM, hlim⟩
  exact ⟨ι, l, hl, e, M, hM, fun a ↦ (hlim a).2⟩

/-- Every bounded left approximate identity is a left approximate identity. -/
theorem HasBoundedLeftApproxIdentity.hasLeftApproxIdentity {A : Type u}
    [NonUnitalSeminormedRing A] (h : HasBoundedLeftApproxIdentity A) :
    HasLeftApproxIdentity A := by
  rcases h with ⟨ι, l, hl, e, _, _, hlim⟩
  exact ⟨ι, l, hl, e, hlim⟩

/-- Every bounded right approximate identity is a right approximate identity. -/
theorem HasBoundedRightApproxIdentity.hasRightApproxIdentity {A : Type u}
    [NonUnitalSeminormedRing A] (h : HasBoundedRightApproxIdentity A) :
    HasRightApproxIdentity A := by
  rcases h with ⟨ι, l, hl, e, _, _, hlim⟩
  exact ⟨ι, l, hl, e, hlim⟩

/-- Every left identity yields a constant bounded left approximate identity. -/
theorem HasLeftIdentity.hasBoundedLeftApproxIdentity {A : Type u} [NonUnitalSeminormedRing A]
    (h : HasLeftIdentity A) : HasBoundedLeftApproxIdentity A := by
  rcases h with ⟨e, he⟩
  refine ⟨PUnit.{u + 1}, pure PUnit.unit, Filter.pure_neBot, fun _ ↦ e, ‖e‖, fun _ ↦ le_rfl,
    fun a ↦ ?_⟩
  simp only [he a]
  exact tendsto_const_nhds

/-- Every right identity yields a constant bounded right approximate identity. -/
theorem HasRightIdentity.hasBoundedRightApproxIdentity {A : Type u} [NonUnitalSeminormedRing A]
    (h : HasRightIdentity A) : HasBoundedRightApproxIdentity A := by
  rcases h with ⟨e, he⟩
  refine ⟨PUnit.{u + 1}, pure PUnit.unit, Filter.pure_neBot, fun _ ↦ e, ‖e‖, fun _ ↦ le_rfl,
    fun a ↦ ?_⟩
  simp only [he a]
  exact tendsto_const_nhds

end Definitions

/-! ### One-sided identities and approximate identity density -/

section PositiveElementary

/-- If `A` has a left identity, then $\mathcal{A}^2 = \mathcal{A}$. -/
theorem squareSubmodule_eq_top_of_hasLeftIdentity (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (h : HasLeftIdentity A) :
    squareSubmodule R A = ⊤ := by
  rcases h with ⟨e, he⟩
  rw [eq_top_iff]
  intro a _
  rw [← he a]
  exact mul_mem_squareSubmodule e a

/-- If `A` has a right identity, then $\mathcal{A}^2 = \mathcal{A}$. -/
theorem squareSubmodule_eq_top_of_hasRightIdentity (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (h : HasRightIdentity A) :
    squareSubmodule R A = ⊤ := by
  rcases h with ⟨e, he⟩
  rw [eq_top_iff]
  intro a _
  rw [← he a]
  exact mul_mem_squareSubmodule a e

/-- A complex normed algebra with a left identity does not have DSAP. -/
theorem not_hasDSAP_of_hasLeftIdentity {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (h : HasLeftIdentity A) : ¬ HasDSAP A :=
  not_hasDSAP_of_squareSubmodule_eq_top (squareSubmodule_eq_top_of_hasLeftIdentity ℂ h)

/-- A complex normed algebra with a right identity does not have DSAP. -/
theorem not_hasDSAP_of_hasRightIdentity {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (h : HasRightIdentity A) : ¬ HasDSAP A :=
  not_hasDSAP_of_squareSubmodule_eq_top (squareSubmodule_eq_top_of_hasRightIdentity ℂ h)

/-- In any complex seminormed algebra with a left approximate identity (without assuming
completeness), the square submodule $\mathcal{A}^2$ is dense in `A`. -/
theorem dense_squareSubmodule_of_hasLeftApproxIdentity {A : Type u} [NonUnitalSeminormedRing A]
    [Module ℂ A] (h : HasLeftApproxIdentity A) :
    Dense (squareSubmodule ℂ A : Set A) := by
  rcases h with ⟨ι, l, hl, e, he⟩
  intro a
  rw [mem_closure_iff_nhds]
  intro U hU
  rcases hl.nonempty_of_mem (he a hU) with ⟨i, hi⟩
  exact ⟨e i * a, hi, mul_mem_squareSubmodule (e i) a⟩

/-- In any complex seminormed algebra with a right approximate identity (without assuming
completeness), the square submodule $\mathcal{A}^2$ is dense in `A`. -/
theorem dense_squareSubmodule_of_hasRightApproxIdentity {A : Type u} [NonUnitalSeminormedRing A]
    [Module ℂ A] (h : HasRightApproxIdentity A) :
    Dense (squareSubmodule ℂ A : Set A) := by
  rcases h with ⟨ι, l, hl, e, he⟩
  intro a
  rw [mem_closure_iff_nhds]
  intro U hU
  rcases hl.nonempty_of_mem (he a hU) with ⟨i, hi⟩
  exact ⟨a * e i, hi, mul_mem_squareSubmodule a (e i)⟩

/-- Every continuous linear functional vanishing on $\mathcal{A}^2$ is identically zero whenever
`A` admits a left approximate identity. -/
theorem eq_zero_of_continuous_of_hasLeftApproxIdentity {A : Type u} [NonUnitalSeminormedRing A]
    [Module ℂ A] (h : HasLeftApproxIdentity A) {φ : A →ₗ[ℂ] ℂ} (hcont : Continuous φ)
    (hker : squareSubmodule ℂ A ≤ LinearMap.ker φ) : φ = 0 := by
  have hclosed : IsClosed {x : A | φ x = 0} := isClosed_eq hcont continuous_const
  have hsub : (squareSubmodule ℂ A : Set A) ⊆ {x : A | φ x = 0} := fun x hx ↦ hker hx
  have hclosure := closure_minimal hsub hclosed
  ext a
  exact hclosure (dense_squareSubmodule_of_hasLeftApproxIdentity h a)

/-- Every continuous linear functional vanishing on $\mathcal{A}^2$ is identically zero whenever
`A` admits a right approximate identity. -/
theorem eq_zero_of_continuous_of_hasRightApproxIdentity {A : Type u} [NonUnitalSeminormedRing A]
    [Module ℂ A] (h : HasRightApproxIdentity A) {φ : A →ₗ[ℂ] ℂ} (hcont : Continuous φ)
    (hker : squareSubmodule ℂ A ≤ LinearMap.ker φ) : φ = 0 := by
  have hclosed : IsClosed {x : A | φ x = 0} := isClosed_eq hcont continuous_const
  have hsub : (squareSubmodule ℂ A : Set A) ⊆ {x : A | φ x = 0} := fun x hx ↦ hker hx
  have hclosure := closure_minimal hsub hclosed
  ext a
  exact hclosure (dense_squareSubmodule_of_hasRightApproxIdentity h a)

end PositiveElementary

/-! ### Cohen's factorization theorem for complete normed algebras -/

section CohenFactorization

section UnitizationHelpers

variable {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- Embedding of `A` into its $L^1$-normed unitization `WithLp 1 (Unitization ℂ A)`. -/
private noncomputable abbrev inrU (x : A) : WithLp 1 (Unitization ℂ A) :=
  WithLp.toLp 1 (x : Unitization ℂ A)

omit [NormedSpace ℂ A] in
private theorem inrU_sub (x y : A) : inrU (x - y) = inrU x - inrU y := by
  apply (WithLp.equiv 1 (Unitization ℂ A)).injective
  simp

private theorem norm_inrU (x : A) : ‖inrU x‖ = ‖x‖ :=
  WithLp.unitization_norm_inr x

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

private theorem inrU_mul (x y : A) : inrU (x * y) = inrU x * inrU y := by
  apply (WithLp.equiv 1 (Unitization ℂ A)).injective
  simp

private theorem inrU_mul_any (x : A) (z : WithLp 1 (Unitization ℂ A)) :
    inrU x * z = inrU ((WithLp.ofLp z).fst • x + x * (WithLp.ofLp z).snd) := by
  apply (WithLp.equiv 1 (Unitization ℂ A)).injective
  ext <;> simp

variable [CompleteSpace A]

/-- Auxiliary Cohen unit `w(v) = (1 - δ) • 1 + δ • inrU v` in `WithLp 1 (Unitization ℂ A)`,
where `M' ≥ 1`, `δ = 1 / (M' + 2)`, and `‖v‖ ≤ M'`. -/
private noncomputable def cohenStepUnit {M' : ℝ} (hM' : 1 ≤ M') (v : A) (hv : ‖v‖ ≤ M') :
    (WithLp 1 (Unitization ℂ A))ˣ :=
  let δ : ℝ := 1 / (M' + 2)
  let t : WithLp 1 (Unitization ℂ A) := (-((δ / (1 - δ) : ℝ) : ℂ)) • inrU v
  have hM1 : 0 < M' + 1 := by linarith
  have h1sub : 1 - δ = (M' + 1) / (M' + 2) := by
    dsimp only [δ]; field_simp; ring
  have h1sub_ne : ((1 - δ : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero, h1sub]; positivity
  have hratio : δ / (1 - δ) = 1 / (M' + 1) := by
    rw [h1sub]; dsimp only [δ]; field_simp
  have ht_norm : ‖t‖ < 1 := by
    have hle : ‖t‖ ≤ M' / (M' + 1) := by
      dsimp only [t]
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by rw [hratio]; positivity),
        hratio, norm_inrU, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hv hM1.le
    exact hle.trans_lt ((div_lt_one hM1).mpr (by linarith))
  Units.map (algebraMap ℂ (WithLp 1 (Unitization ℂ A))).toMonoidHom
      (Units.mk0 ((1 - δ : ℝ) : ℂ) h1sub_ne) *
    Units.oneSub t ht_norm

private theorem cohenStepUnit_val {M' : ℝ} (hM' : 1 ≤ M') (v : A) (hv : ‖v‖ ≤ M') :
    (cohenStepUnit hM' v hv).val =
      (((1 - 1 / (M' + 2) : ℝ) : ℂ)) • (1 : WithLp 1 (Unitization ℂ A)) +
        (((1 / (M' + 2) : ℝ) : ℂ)) • inrU v := by
  let δ : ℝ := 1 / (M' + 2)
  have hM2 : 0 < M' + 2 := by linarith
  have h1sub : 0 < 1 - δ := by
    dsimp only [δ]; rw [sub_pos, div_lt_one hM2]; linarith
  change algebraMap ℂ (WithLp 1 (Unitization ℂ A)) ((1 - δ : ℝ) : ℂ) *
      (1 - (-((δ / (1 - δ) : ℝ) : ℂ)) • inrU v) =
    ((1 - δ : ℝ) : ℂ) • (1 : WithLp 1 (Unitization ℂ A)) + ((δ : ℝ) : ℂ) • inrU v
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, neg_smul, sub_neg_eq_add, smul_add,
    smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ δ h1sub.ne']

private theorem cohenStepUnit_inv_norm_le {M' : ℝ} (hM' : 1 ≤ M') (v : A) (hv : ‖v‖ ≤ M') :
    ‖(cohenStepUnit hM' v hv)⁻¹.val‖ ≤ M' + 2 := by
  let U := WithLp 1 (Unitization ℂ A)
  let δ : ℝ := 1 / (M' + 2)
  let t : U := (-((δ / (1 - δ) : ℝ) : ℂ)) • inrU v
  have hM1 : 0 < M' + 1 := by linarith
  have h1sub : 1 - δ = (M' + 1) / (M' + 2) := by
    dsimp only [δ]; field_simp; ring
  have h1sub_pos : 0 < 1 - δ := by rw [h1sub]; positivity
  have hratio : δ / (1 - δ) = 1 / (M' + 1) := by
    rw [h1sub]; dsimp only [δ]; field_simp
  have ht_le : ‖t‖ ≤ M' / (M' + 1) := by
    dsimp only [t]
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by rw [hratio]; positivity),
      hratio, norm_inrU, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hv hM1.le
  have ht_lt : ‖t‖ < 1 := ht_le.trans_lt ((div_lt_one hM1).mpr (by linarith))
  have hinv_eq :
      (cohenStepUnit hM' v hv)⁻¹.val =
        (∑' k : ℕ, t ^ k) * algebraMap ℂ U (((1 - δ : ℝ) : ℂ)⁻¹) := by
    simp only [cohenStepUnit, mul_inv_rev, Units.val_mul]
    rfl
  rw [hinv_eq]
  have hgeom : ‖∑' k : ℕ, t ^ k‖ ≤ M' + 1 := by
    have h1 := tsum_geometric_le_of_norm_lt_one t ht_lt
    rw [norm_one, sub_self, zero_add] at h1
    have hsub : 1 / (M' + 1) ≤ 1 - ‖t‖ := by
      have hid : 1 - M' / (M' + 1) = 1 / (M' + 1) := by field_simp; ring
      linarith
    have hinv_le : (1 - ‖t‖)⁻¹ ≤ M' + 1 := by
      simpa only [one_div, inv_inv] using inv_anti₀ (by positivity : 0 < 1 / (M' + 1)) hsub
    exact h1.trans hinv_le
  have hscalar : ‖algebraMap ℂ U (((1 - δ : ℝ) : ℂ)⁻¹)‖ = (M' + 2) / (M' + 1) := by
    rw [norm_algebraMap', norm_inv, Complex.norm_real, Real.norm_of_nonneg h1sub_pos.le, h1sub,
      inv_div]
  calc
    ‖(∑' k : ℕ, t ^ k) * algebraMap ℂ U (((1 - δ : ℝ) : ℂ)⁻¹)‖
        ≤ ‖∑' k : ℕ, t ^ k‖ * ‖algebraMap ℂ U (((1 - δ : ℝ) : ℂ)⁻¹)‖ := norm_mul_le _ _
    _ ≤ (M' + 1) * ((M' + 2) / (M' + 1)) := by
      rw [hscalar]; exact mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ = M' + 2 := mul_div_cancel₀ (M' + 2) hM1.ne'

private theorem inrU_mul_cohenStepUnit_inv_sub_norm_le {M' : ℝ} (hM' : 1 ≤ M') (x v : A)
    (hv : ‖v‖ ≤ M') :
    ‖inrU x * (cohenStepUnit hM' v hv)⁻¹.val - inrU x‖ ≤ ‖x * v - x‖ := by
  let U := WithLp 1 (Unitization ℂ A)
  let w : Uˣ := cohenStepUnit hM' v hv
  let δ : ℝ := 1 / (M' + 2)
  have hM2 : 0 < M' + 2 := by linarith
  have hδ_nonneg : 0 ≤ δ := by dsimp only [δ]; positivity
  have hid : inrU x * w⁻¹.val - inrU x = (-((δ : ℝ) : ℂ) • inrU (x * v - x)) * w⁻¹.val := by
    apply (Units.mul_left_inj w).mp
    simp only [sub_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [cohenStepUnit_val hM' v hv]
    dsimp only [δ]
    rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, ← inrU_mul, inrU_sub, neg_smul, smul_sub]
    have h1 : ((1 - 1 / (M' + 2) : ℝ) : ℂ) • inrU x =
        inrU x - ((1 / (M' + 2) : ℝ) : ℂ) • inrU x := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [h1]
    abel
  rw [hid]
  calc
    ‖(-((δ : ℝ) : ℂ) • inrU (x * v - x)) * w⁻¹.val‖
        ≤ ‖-((δ : ℝ) : ℂ) • inrU (x * v - x)‖ * ‖w⁻¹.val‖ := norm_mul_le _ _
    _ = δ * ‖x * v - x‖ * ‖w⁻¹.val‖ := by
      rw [neg_smul, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_nonneg,
        norm_inrU]
    _ ≤ δ * ‖x * v - x‖ * (M' + 2) :=
      mul_le_mul_of_nonneg_left (cohenStepUnit_inv_norm_le hM' v hv) (by positivity)
    _ = ‖x * v - x‖ := by dsimp only [δ]; field_simp

end UnitizationHelpers

/-- **Cohen's Factorization Theorem (right bounded approximate identity)**: in a complete complex
normed algebra `A` admitting a bounded right approximate identity, every element `a : A` factors
as a product `b * u = a` for some `b u : A`. -/
theorem exists_mul_eq_of_hasBoundedRightApproxIdentity {A : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    (h : HasBoundedRightApproxIdentity A) (a : A) :
    ∃ b u : A, b * u = a := by
  classical
  rcases h with ⟨ι, l, hl, e, M, he_bound, he_lim⟩
  let _ : l.NeBot := hl
  let U := WithLp 1 (Unitization ℂ A)
  let M' : ℝ := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  have he_bound' : ∀ i : ι, ‖e i‖ ≤ M' := fun i ↦ (he_bound i).trans (le_max_left M 1)
  let δ : ℝ := 1 / (M' + 2)
  have hM2 : 0 < M' + 2 := by linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_one : δ < 1 := by dsimp only [δ]; rw [div_lt_one hM2]; linarith
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have h1sub_lt_one : 1 - δ < 1 := sub_lt_self 1 hδ_pos
  have hexists_idx : ∀ (W : Uˣ) (n : ℕ),
      ∃ i : ι,
        ‖a * e i - a‖ < (1 - δ) ^ n / (‖W⁻¹.val‖ + 1) ∧
        ‖(WithLp.ofLp W.val).snd * e i - (WithLp.ofLp W.val).snd‖ < (1 - δ) ^ n := by
    intro W n
    have hε₂ : 0 < (1 - δ) ^ n := pow_pos h1sub_pos n
    have hε₁ : 0 < (1 - δ) ^ n / (‖W⁻¹.val‖ + 1) := div_pos hε₂ (by positivity)
    have hev₁ := (tendsto_iff_norm_sub_tendsto_zero.mp (he_lim a)).eventually (gt_mem_nhds hε₁)
    have hev₂ :=
      (tendsto_iff_norm_sub_tendsto_zero.mp (he_lim (WithLp.ofLp W.val).snd)).eventually
        (gt_mem_nhds hε₂)
    exact (hev₁.and hev₂).exists
  let nextIdx (W : Uˣ) (n : ℕ) : ι := (hexists_idx W n).choose
  let Useq : ℕ → Uˣ := fun n ↦
    Nat.rec 1 (fun k W ↦ W * cohenStepUnit hM' (e (nextIdx W k)) (he_bound' (nextIdx W k))) n
  have hUseq_zero : Useq 0 = 1 := rfl
  have hUseq_succ (n : ℕ) :
      Useq (n + 1) =
        Useq n * cohenStepUnit hM' (e (nextIdx (Useq n) n)) (he_bound' (nextIdx (Useq n) n)) :=
    rfl
  have hUseq_fst (n : ℕ) : (WithLp.ofLp (Useq n).val).fst = (((1 - δ : ℝ) ^ n : ℝ) : ℂ) := by
    induction n with
    | zero => simp [hUseq_zero]
    | succ n ih =>
      rw [hUseq_succ, Units.val_mul, WithLp.unitization_mul, Unitization.fst_mul, ih,
        cohenStepUnit_val]
      simp [δ, pow_succ]
  let c : ℕ → A := fun n ↦ (WithLp.ofLp (Useq n).val).snd
  let b : ℕ → A := fun n ↦ (WithLp.ofLp (inrU a * (Useq n)⁻¹.val)).snd
  have hinr_b (n : ℕ) : inrU (b n) = inrU a * (Useq n)⁻¹.val := by
    dsimp only [b]
    rw [inrU_mul_any]
    simp
  have habc (n : ℕ) : a = (((1 - δ : ℝ) ^ n : ℝ) : ℂ) • b n + b n * c n := by
    have hmul : inrU a = inrU (b n) * (Useq n).val := by
      rw [hinr_b, mul_assoc, Units.inv_mul, mul_one]
    have hsnd := congrArg (fun z : U ↦ (WithLp.ofLp z).snd) hmul
    rw [inrU_mul_any, hUseq_fst] at hsnd
    simpa only [WithLp.ofLp_toLp, Unitization.snd_inr] using hsnd
  have hc_cauchy : CauchySeq c := by
    refine cauchySeq_of_le_geometric (1 - δ) (δ * (M' + 1)) h1sub_lt_one fun n ↦ ?_
    let idx := nextIdx (Useq n) n
    have hspec := (hexists_idx (Useq n) n).choose_spec
    have hc_succ :
        c (n + 1) - c n =
          (((1 - δ) ^ n * δ : ℝ) : ℂ) • e idx + ((δ : ℝ) : ℂ) • (c n * e idx - c n) := by
      dsimp only [c]
      rw [hUseq_succ, Units.val_mul, WithLp.unitization_mul, Unitization.snd_mul, hUseq_fst,
        cohenStepUnit_val]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.unitization_ofLp_one,
        Unitization.fst_add, Unitization.fst_smul, Unitization.fst_one, Unitization.fst_inr,
        Unitization.snd_add, Unitization.snd_smul, Unitization.snd_one,
        Unitization.snd_inr, smul_eq_mul, δ]
      simp only [smul_zero, zero_add, mul_one, mul_zero, add_zero]
      rw [smul_smul, ← Complex.ofReal_mul, mul_smul_comm, smul_sub]
      have h1 : ((1 - 1 / (M' + 2) : ℝ) : ℂ) • (WithLp.ofLp (Useq n).val).snd =
          (WithLp.ofLp (Useq n).val).snd -
            ((1 / (M' + 2) : ℝ) : ℂ) • (WithLp.ofLp (Useq n).val).snd := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [h1]
      abel
    rw [dist_eq_norm', hc_succ]
    have hnonneg1 : 0 ≤ (1 - δ) ^ n * δ := mul_nonneg (pow_nonneg h1sub_pos.le n) hδ_pos.le
    calc
      ‖(((1 - δ) ^ n * δ : ℝ) : ℂ) • e idx + ((δ : ℝ) : ℂ) • (c n * e idx - c n)‖
          ≤ ‖(((1 - δ) ^ n * δ : ℝ) : ℂ) • e idx‖ + ‖((δ : ℝ) : ℂ) • (c n * e idx - c n)‖ :=
        norm_add_le _ _
      _ = (1 - δ) ^ n * δ * ‖e idx‖ + δ * ‖c n * e idx - c n‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnonneg1, norm_smul,
          Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      _ ≤ (1 - δ) ^ n * δ * M' + δ * (1 - δ) ^ n :=
        add_le_add (mul_le_mul_of_nonneg_left (he_bound' idx) hnonneg1)
          (mul_le_mul_of_nonneg_left hspec.2.le hδ_pos.le)
      _ = δ * (M' + 1) * (1 - δ) ^ n := by ring
  have hb_cauchy : CauchySeq b := by
    refine cauchySeq_of_le_geometric (1 - δ) 1 h1sub_lt_one fun n ↦ ?_
    let idx := nextIdx (Useq n) n
    let wn : Uˣ := cohenStepUnit hM' (e idx) (he_bound' idx)
    have hspec := (hexists_idx (Useq n) n).choose_spec
    rw [dist_eq_norm', ← norm_inrU, inrU_sub, hinr_b (n + 1), hinr_b n, hUseq_succ, mul_inv_rev,
      Units.val_mul, ← mul_assoc, ← sub_mul]
    calc
      ‖(inrU a * wn⁻¹.val - inrU a) * (Useq n)⁻¹.val‖
          ≤ ‖inrU a * wn⁻¹.val - inrU a‖ * ‖(Useq n)⁻¹.val‖ := norm_mul_le _ _
      _ ≤ ‖a * e idx - a‖ * ‖(Useq n)⁻¹.val‖ :=
        mul_le_mul_of_nonneg_right
          (inrU_mul_cohenStepUnit_inv_sub_norm_le hM' a (e idx) (he_bound' idx)) (norm_nonneg _)
      _ ≤ ((1 - δ) ^ n / (‖(Useq n)⁻¹.val‖ + 1)) * ‖(Useq n)⁻¹.val‖ :=
        mul_le_mul_of_nonneg_right hspec.1.le (norm_nonneg _)
      _ ≤ 1 * (1 - δ) ^ n := by
        rw [one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hpow : 0 ≤ (1 - δ) ^ n := pow_nonneg h1sub_pos.le n
        nlinarith [norm_nonneg (Useq n)⁻¹.val]
  rcases cauchySeq_tendsto_of_complete hb_cauchy with ⟨bLim, hbLim⟩
  rcases cauchySeq_tendsto_of_complete hc_cauchy with ⟨uLim, huLim⟩
  have hpow_zero : Tendsto (fun n : ℕ ↦ (((1 - δ : ℝ) ^ n : ℝ) : ℂ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1sub_pos.le h1sub_lt_one)
  have hsmul_zero : Tendsto (fun n : ℕ ↦ (((1 - δ : ℝ) ^ n : ℝ) : ℂ) • b n) atTop (nhds 0) := by
    simpa only [zero_smul] using hpow_zero.smul hbLim
  have hrhs :
      Tendsto (fun n : ℕ ↦ (((1 - δ : ℝ) ^ n : ℝ) : ℂ) • b n + b n * c n) atTop
        (nhds (bLim * uLim)) := by
    simpa only [zero_add] using hsmul_zero.add (hbLim.mul huLim)
  have hconst :
      Tendsto (fun n : ℕ ↦ (((1 - δ : ℝ) ^ n : ℝ) : ℂ) • b n + b n * c n) atTop (nhds a) := by
    simpa only [← habc] using (tendsto_const_nhds (x := a))
  exact ⟨bLim, uLim, tendsto_nhds_unique hrhs hconst⟩

private theorem completeSpace_mulOpposite {A : Type u} [NonUnitalNormedRing A]
    [CompleteSpace A] : CompleteSpace Aᵐᵒᵖ := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_unop : CauchySeq (fun n ↦ (u n).unop) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  rcases cauchySeq_tendsto_of_complete hu_unop with ⟨x, hx⟩
  refine ⟨MulOpposite.op x, ?_⟩
  rw [Metric.tendsto_nhds] at hx ⊢; exact hx

/-- **Cohen's Factorization Theorem (left bounded approximate identity)**: in a complete complex
normed algebra `A` admitting a bounded left approximate identity, every element `a : A` factors as
a product `u * b = a` for some `u b : A`. -/
theorem exists_mul_eq_of_hasBoundedLeftApproxIdentity {A : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    (h : HasBoundedLeftApproxIdentity A) (a : A) :
    ∃ u b : A, u * b = a := by
  let _ : IsScalarTower ℂ Aᵐᵒᵖ Aᵐᵒᵖ :=
    ⟨fun c x y ↦ MulOpposite.unop_injective (mul_smul_comm c y.unop x.unop)⟩
  let _ : SMulCommClass ℂ Aᵐᵒᵖ Aᵐᵒᵖ :=
    ⟨fun c x y ↦ MulOpposite.unop_injective (smul_mul_assoc c y.unop x.unop).symm⟩
  let _ : CompleteSpace Aᵐᵒᵖ := completeSpace_mulOpposite
  have h_op : HasBoundedRightApproxIdentity Aᵐᵒᵖ := by
    rcases h with ⟨ι, l, hl, e, M, he_bound, he_lim⟩
    refine ⟨ι, l, hl, fun i ↦ MulOpposite.op (e i), M, fun i ↦ he_bound i, fun x ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (he_lim x.unop)).congr fun i ↦ by
      rw [← MulOpposite.norm_unop]
      rfl
  rcases exists_mul_eq_of_hasBoundedRightApproxIdentity h_op (MulOpposite.op a) with ⟨b, u, hbu⟩
  exact ⟨u.unop, b.unop, congrArg MulOpposite.unop hbu⟩

/-- In a complete complex normed algebra admitting a bounded right approximate identity,
$\mathcal{A}^2 = \mathcal{A}$. -/
theorem squareSubmodule_eq_top_of_hasBoundedRightApproxIdentity {A : Type u}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [CompleteSpace A] (h : HasBoundedRightApproxIdentity A) :
    squareSubmodule ℂ A = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rcases exists_mul_eq_of_hasBoundedRightApproxIdentity h a with ⟨b, u, rfl⟩
  exact mul_mem_squareSubmodule b u

/-- In a complete complex normed algebra admitting a bounded left approximate identity,
$\mathcal{A}^2 = \mathcal{A}$. -/
theorem squareSubmodule_eq_top_of_hasBoundedLeftApproxIdentity {A : Type u}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [CompleteSpace A] (h : HasBoundedLeftApproxIdentity A) :
    squareSubmodule ℂ A = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rcases exists_mul_eq_of_hasBoundedLeftApproxIdentity h a with ⟨u, b, rfl⟩
  exact mul_mem_squareSubmodule u b

/-- In a complete complex normed algebra admitting a two-sided bounded approximate identity,
$\mathcal{A}^2 = \mathcal{A}$. -/
theorem squareSubmodule_eq_top_of_hasBoundedApproxIdentity {A : Type u}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [CompleteSpace A] (h : HasBoundedApproxIdentity A) :
    squareSubmodule ℂ A = ⊤ :=
  squareSubmodule_eq_top_of_hasBoundedRightApproxIdentity h.hasBoundedRightApproxIdentity

/-- A complete complex normed algebra admitting a bounded right approximate identity does not have
DSAP. -/
theorem not_hasDSAP_of_hasBoundedRightApproxIdentity {A : Type u}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [CompleteSpace A] (h : HasBoundedRightApproxIdentity A) :
    ¬ HasDSAP A :=
  not_hasDSAP_of_squareSubmodule_eq_top (squareSubmodule_eq_top_of_hasBoundedRightApproxIdentity h)

/-- A complete complex normed algebra admitting a bounded left approximate identity does not have
DSAP. -/
theorem not_hasDSAP_of_hasBoundedLeftApproxIdentity {A : Type u}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [CompleteSpace A] (h : HasBoundedLeftApproxIdentity A) :
    ¬ HasDSAP A :=
  not_hasDSAP_of_squareSubmodule_eq_top (squareSubmodule_eq_top_of_hasBoundedLeftApproxIdentity h)

/-- A complete complex normed algebra admitting a two-sided bounded approximate identity does not
have DSAP. -/
theorem not_hasDSAP_of_hasBoundedApproxIdentity {A : Type u}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [CompleteSpace A] (h : HasBoundedApproxIdentity A) :
    ¬ HasDSAP A :=
  not_hasDSAP_of_hasBoundedRightApproxIdentity h.hasBoundedRightApproxIdentity

end CohenFactorization

end Papers.arxiv_2602_16404
