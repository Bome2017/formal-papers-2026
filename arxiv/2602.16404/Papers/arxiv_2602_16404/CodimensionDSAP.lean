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
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2602_16404.AlgebraNorms

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Codimension of the Square Subalgebra, Infinitely Many Norms, and Extremal Norms

This module formalizes the main structural theorems relating the codimension and topological
closure of the square subalgebra $\mathcal{A}^2$ to the discontinuous square annihilation property
(DSAP), the existence of infinitely many pairwise inequivalent (and pairwise incomparable) algebra
norms, Banach's two-norm theorem for non-unital algebra norms, and algebras admitting only finitely
many equivalence classes of algebra norms from J. G. Patel, *A Class of algebras admitting
infinitely many norm topologies* (`arXiv:2602.16404v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_16404.hasDSAP_of_infinite_codim`,
  `Papers.arxiv_2602_16404.hasDSAP_of_not_isClosed_squareSubmodule`,
  `Papers.arxiv_2602_16404.not_hasDSAP_of_finite_codim_of_isClosed`,
  `Papers.arxiv_2602_16404.hasDSAP_iff_infinite_codim_or_not_isClosed`, and
  `Papers.arxiv_2602_16404.hasDSAP_iff_infinite_codim_of_isClosed`: complete characterization of
  DSAP in terms of infinite codimension or non-closedness of $\mathcal{A}^2$, together with the
  characterization under closedness of $\mathcal{A}^2$.
* `Papers.arxiv_2602_16404.exists_pairwise_incomparable_algebraNorms_of_infinite_codim`,
  `Papers.arxiv_2602_16404.exists_pairwise_not_sameTopology_of_infinite_codim`,
  `Papers.arxiv_2602_16404.infinite_algebraNormClass_of_infinite_codim`, and
  `Papers.arxiv_2602_16404.banach_exists_pairwise_not_sameTopology_of_infinite_codim`:
  construction of countably infinitely many pairwise mutually incomparable algebra norms none of
  which is topologically equivalent to the ambient norm, infinitude of `AlgebraNormClass ℂ A`, and
  the Banach-algebra specialization showing that the perturbed norms are necessarily incomplete.
* `Papers.arxiv_2602_16404.sameTopology_of_isComplete_of_dominates` and
  `Papers.arxiv_2602_16404.sameTopology_of_isComplete_of_comparable`: Banach's two-norm theorem
  for complete non-unital algebra norms.
* `Papers.arxiv_2602_16404.IsMaximumAlgebraNorm`,
  `Papers.arxiv_2602_16404.IsMinimumAlgebraNorm`,
  `Papers.arxiv_2602_16404.exists_isMaximumAlgebraNorm_of_finite`,
  `Papers.arxiv_2602_16404.exists_isMinimumAlgebraNorm_of_finite_of_total`, and
  `Papers.arxiv_2602_16404.module_finite_quotient_squareSubmodule_of_finite`: extremal algebra
  norms and consequences of having only finitely many equivalence classes of algebra norms.
* `Papers.arxiv_2602_16404.exists_incomparable_algebraNorms_of_infinite_codim`,
  `Papers.arxiv_2602_16404.ZeroMulHilbert`, and
  `Papers.arxiv_2602_16404.exists_incomparable_isComplete_zeroMulHilbert`: witnesses that norm
  dominance is not total, including two complete incomparable algebra norms on the
  infinite-dimensional zero-multiplication algebra over $\ell^2(\mathbb{N}, \mathbb{C})$.

## Source correspondence

* Section 2, Theorem 2.4: `hasDSAP_of_infinite_codim`,
  `hasDSAP_of_not_isClosed_squareSubmodule`, `not_hasDSAP_of_finite_codim_of_isClosed`,
  `hasDSAP_iff_infinite_codim_or_not_isClosed`, `hasDSAP_iff_infinite_codim_of_isClosed`.
* Section 2, Corollary 2.5:
  `exists_pairwise_incomparable_algebraNorms_of_infinite_codim`,
  `exists_pairwise_not_sameTopology_of_infinite_codim`,
  `infinite_algebraNormClass_of_infinite_codim`.
* Section 2, Corollary 2.6: `banach_exists_pairwise_not_sameTopology_of_infinite_codim`.
* Section 2, Theorem 2.7(1): `IsMaximumAlgebraNorm`, `IsMinimumAlgebraNorm`,
  `exists_isMaximumAlgebraNorm_of_finite`, `exists_isMinimumAlgebraNorm_of_finite_of_total`.
* Section 2, Theorem 2.7(2): `sameTopology_of_isComplete_of_dominates`,
  `sameTopology_of_isComplete_of_comparable`.
* Section 2, Theorem 2.7(3): `module_finite_quotient_squareSubmodule_of_finite`.

## Formalization Notes

* In Section 2, Theorem 2.4, the converse argument deduces continuity of the quotient map
  $\mathcal{A} \to \mathcal{A}/\mathcal{A}^2$ (as a Hausdorff normed quotient) when
  $\dim(\mathcal{A}/\mathcal{A}^2) < \infty$; if $\mathcal{A}^2$ is not closed in $\mathcal{A}$, a
  functional vanishing on $\mathcal{A}^2$ but nonzero on $\overline{\mathcal{A}^2}$ has non-closed
  kernel and is discontinuous (`hasDSAP_of_not_isClosed_squareSubmodule`). Both the sharp
  unconditional equivalence (`hasDSAP_iff_infinite_codim_or_not_isClosed`) and the equivalence under
  closedness of $\mathcal{A}^2$ (`hasDSAP_iff_infinite_codim_of_isClosed`) are formalized here.
* In Section 2, Theorem 2.7, the proof of (i) arranges finitely many norms in a linearly ordered
  dominance chain and deduces (ii) via Banach's two-norm theorem. While existence of a maximum norm
  (`exists_isMaximumAlgebraNorm_of_finite`), Banach's two-norm theorem under dominance
  (`sameTopology_of_isComplete_of_dominates`), and finite codimension of $\mathcal{A}^2$
  (`module_finite_quotient_squareSubmodule_of_finite`) hold unconditionally, algebra-norm dominance
  is not a total preorder in general (`exists_incomparable_algebraNorms_of_infinite_codim`,
  `exists_incomparable_isComplete_zeroMulHilbert`). See `README.md#formalization-notes`.
-/

public section

open Filter Function Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2602_16404

/-! ### Codimension and closure of $\mathcal{A}^2$ versus DSAP -/

section CodimensionAndDSAP

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- Private helper extracting `Infinite` on the canonical vector-space basis index when a complex
vector space is not finite-dimensional. -/
private theorem infinite_ofVectorSpaceIndex_of_not_finite {V : Type*} [AddCommGroup V]
    [Module ℂ V] (hinf : ¬ Module.Finite ℂ V) :
    Infinite (Module.Basis.ofVectorSpaceIndex ℂ V) :=
  not_finite_iff_infinite.mp fun _ ↦
    hinf (Module.Finite.of_basis (Module.Basis.ofVectorSpace ℂ V))

/-- If the square submodule $\mathcal{A}^2$ has infinite codimension in a complex normed algebra
`A`, then `A` has the discontinuous square annihilation property (DSAP). -/
theorem hasDSAP_of_infinite_codim
    (hinf : ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A)) : HasDSAP A := by
  classical
  let S := squareSubmodule ℂ A
  let b := Module.Basis.ofVectorSpace ℂ (A ⧸ S)
  have hι : Infinite (Module.Basis.ofVectorSpaceIndex ℂ (A ⧸ S)) :=
    infinite_ofVectorSpaceIndex_of_not_finite hinf
  let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℂ (A ⧸ S) := Infinite.natEmbedding _
  choose x hx using fun k : ℕ ↦ Submodule.mkQ_surjective S (b (emb k))
  have hx_ne : ∀ k : ℕ, x k ≠ 0 := by
    intro k h0
    apply b.ne_zero (emb k)
    rw [← hx k, h0, map_zero]
  have hx_pos : ∀ k : ℕ, 0 < ‖x k‖ := fun k ↦ norm_pos_iff.mpr (hx_ne k)
  let g : Module.Basis.ofVectorSpaceIndex ℂ (A ⧸ S) → ℂ := fun i ↦
    if h : ∃ k : ℕ, emb k = i then (((h.choose : ℝ) * ‖x h.choose‖ : ℝ) : ℂ) else 0
  have hg_emb : ∀ k : ℕ, g (emb k) = (((k : ℝ) * ‖x k‖ : ℝ) : ℂ) := by
    intro k
    have hex : ∃ m : ℕ, emb m = emb k := ⟨k, rfl⟩
    have hch : hex.choose = k := emb.injective hex.choose_spec
    simp only [g, dite_eq_left hex, hch]
  let ψ : (A ⧸ S) →ₗ[ℂ] ℂ := b.constr ℂ g
  let φ : A →ₗ[ℂ] ℂ := ψ.comp S.mkQ
  have hker : S ≤ LinearMap.ker φ := by
    intro a ha
    rw [LinearMap.mem_ker]
    have hmk : S.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ha
    simp [φ, hmk]
  have hnotcont : ¬ Continuous φ := by
    intro hcont
    let Φ : A →L[ℂ] ℂ := { toLinearMap := φ, cont := hcont }
    rcases exists_nat_gt ‖Φ‖ with ⟨k, hk⟩
    have hval : φ (x k) = (((k : ℝ) * ‖x k‖ : ℝ) : ℂ) := by
      simp [φ, ψ, hx k, hg_emb k]
    have hnorm_eq : ‖φ (x k)‖ = (k : ℝ) * ‖x k‖ := by
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbound : ‖φ (x k)‖ ≤ ‖Φ‖ * ‖x k‖ := Φ.le_opNorm (x k)
    have hlt : ‖Φ‖ * ‖x k‖ < (k : ℝ) * ‖x k‖ := mul_lt_mul_of_pos_right hk (hx_pos k)
    linarith
  exact (hasDSAP_def A).mpr ⟨φ, hnotcont, hker⟩

/-- If the square submodule $\mathcal{A}^2$ is not closed in a complex normed algebra `A`, then `A`
has the discontinuous square annihilation property (DSAP). -/
theorem hasDSAP_of_not_isClosed_squareSubmodule
    (hnc : ¬ IsClosed (squareSubmodule ℂ A : Set A)) : HasDSAP A := by
  let S := squareSubmodule ℂ A
  have hex : ∃ x₀ : A, x₀ ∈ closure (S : Set A) ∧ x₀ ∉ S := by
    by_contra! hall
    exact hnc (isClosed_of_closure_subset fun x hx ↦ hall x hx)
  rcases hex with ⟨x₀, hx_cl, hx_not⟩
  have hmk_ne : S.mkQ x₀ ≠ 0 := by
    intro h0
    exact hx_not ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let b := Module.Basis.ofVectorSpace ℂ (A ⧸ S)
  have hrepr_ne : b.repr (S.mkQ x₀) ≠ 0 :=
    (map_ne_zero_iff b.repr b.repr.injective).mpr hmk_ne
  rcases Finsupp.ne_iff.mp hrepr_ne with ⟨i, hi⟩
  let φ : A →ₗ[ℂ] ℂ := (b.coord i).comp S.mkQ
  have hker : S ≤ LinearMap.ker φ := by
    intro a ha
    rw [LinearMap.mem_ker]
    have hmk : S.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ha
    simp [φ, hmk]
  have hφ_x₀ : φ x₀ ≠ 0 := by
    simpa [φ, Module.Basis.coord_apply] using hi
  have hnotcont : ¬ Continuous φ := by
    intro hcont
    have hcl_ker : IsClosed (LinearMap.ker φ : Set A) := isClosed_singleton.preimage hcont
    have hsub : closure (S : Set A) ⊆ (LinearMap.ker φ : Set A) :=
      closure_minimal hker hcl_ker
    exact hφ_x₀ (hsub hx_cl)
  exact (hasDSAP_def A).mpr ⟨φ, hnotcont, hker⟩

/-- If the square submodule $\mathcal{A}^2$ is closed and has finite codimension in `A`, then every
linear functional vanishing on $\mathcal{A}^2$ factors continuously through the finite-dimensional
Hausdorff quotient `A ⧸ squareSubmodule ℂ A`, so `A` does not have DSAP. -/
theorem not_hasDSAP_of_finite_codim_of_isClosed
    (hfin : Module.Finite ℂ (A ⧸ squareSubmodule ℂ A))
    (hcl : IsClosed (squareSubmodule ℂ A : Set A)) : ¬ HasDSAP A := by
  rw [hasDSAP_def]
  rintro ⟨φ, hnotcont, hker⟩
  let S := squareSubmodule ℂ A
  let _ : IsClosed (S : Set A) := hcl
  let _ : FiniteDimensional ℂ (A ⧸ S) := hfin
  let π : A →L[ℂ] A ⧸ S :=
    S.mkQ.mkContinuous 1 fun a ↦ by
      rw [one_mul, Submodule.mkQ_apply]
      exact Submodule.Quotient.norm_mk_le S a
  let ψ : (A ⧸ S) →ₗ[ℂ] ℂ := S.liftQ φ hker
  have hψ_cont : Continuous ψ := ψ.continuous_of_finiteDimensional
  have hφ_eq : (φ : A → ℂ) = ψ ∘ π := by
    ext a
    simp [ψ, π]
  have hcont : Continuous φ := by
    rw [hφ_eq]
    exact hψ_cont.comp π.continuous
  exact hnotcont hcont

/-- Sharp characterization of DSAP on arbitrary complex normed algebras: `A` has DSAP if and only if
$\mathcal{A}^2$ either has infinite codimension in `A` or fails to be closed in `A`. -/
theorem hasDSAP_iff_infinite_codim_or_not_isClosed :
    HasDSAP A ↔
      ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A) ∨ ¬ IsClosed (squareSubmodule ℂ A : Set A) := by
  constructor
  · intro hdsap
    by_contra! h
    exact not_hasDSAP_of_finite_codim_of_isClosed h.1 h.2 hdsap
  · rintro (hinf | hnc)
    · exact hasDSAP_of_infinite_codim hinf
    · exact hasDSAP_of_not_isClosed_squareSubmodule hnc

/-- When the square submodule $\mathcal{A}^2$ is closed in `A`, `A` has DSAP if and only if
$\mathcal{A}^2$ has infinite codimension in `A`. -/
theorem hasDSAP_iff_infinite_codim_of_isClosed
    (hcl : IsClosed (squareSubmodule ℂ A : Set A)) :
    HasDSAP A ↔ ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A) := by
  rw [hasDSAP_iff_infinite_codim_or_not_isClosed]
  simp [hcl]

end CodimensionAndDSAP

/-! ### Private normed-algebra wrapper and Banach's two-norm theorem -/

section TwoNormTheorem

/-- Private type wrapper equipping an unnormed complex algebra `A` with a chosen
`NonUnitalAlgebraNorm` as a `NonUnitalNormedRing` and `NormedSpace ℂ`. -/
private structure WithAlgebraNorm {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (p : NonUnitalAlgebraNorm ℂ A) where
  val : A

namespace WithAlgebraNorm

variable {A : Type*} [NonUnitalRing A] [Module ℂ A] (p : NonUnitalAlgebraNorm ℂ A)

private abbrev addCommGroup : AddCommGroup (WithAlgebraNorm p) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg mk (zero_add x.val)
  add_zero x := congrArg mk (add_zero x.val)
  nsmul_zero x := congrArg mk (zero_smul ℕ x.val)
  nsmul_succ n x := congrArg mk (succ_nsmul x.val n)
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := congrArg mk (zero_smul ℤ x.val)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg mk (neg_add_cancel x.val)
  add_comm x y := congrArg mk (add_comm x.val y.val)

private noncomputable abbrev normedAddCommGroup : NormedAddCommGroup (WithAlgebraNorm p) :=
  let _ : AddCommGroup (WithAlgebraNorm p) := addCommGroup p
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ p x.val
      map_zero' := p.map_zero
      add_le' := fun x y ↦ p.map_add_le_add x.val y.val
      neg' := fun x ↦ p.map_neg_eq_map x.val
      eq_zero_of_map_eq_zero' := fun _ hx ↦ congrArg mk (p.eq_zero_of_map_eq_zero hx) }

private noncomputable instance instNonUnitalNormedRing :
    NonUnitalNormedRing (WithAlgebraNorm p) where
  __ := normedAddCommGroup p
  mul x y := ⟨x.val * y.val⟩
  left_distrib x y z := congrArg mk (left_distrib x.val y.val z.val)
  right_distrib x y z := congrArg mk (right_distrib x.val y.val z.val)
  zero_mul x := congrArg mk (zero_mul x.val)
  mul_zero x := congrArg mk (mul_zero x.val)
  mul_assoc x y z := congrArg mk (mul_assoc x.val y.val z.val)
  norm_mul_le x y := p.map_mul_le_mul x.val y.val

@[simp]
private theorem norm_mk (a : A) : ‖(⟨a⟩ : WithAlgebraNorm p)‖ = p a :=
  rfl

private instance instModule : Module ℂ (WithAlgebraNorm p) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg mk (one_smul ℂ x.val)
  mul_smul c d x := congrArg mk (mul_smul c d x.val)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c x y := congrArg mk (smul_add c x.val y.val)
  add_smul c d x := congrArg mk (add_smul c d x.val)
  zero_smul x := congrArg mk (zero_smul ℂ x.val)

private instance instNormedSpace : NormedSpace ℂ (WithAlgebraNorm p) where
  norm_smul_le c x := (p.map_smul_eq_mul c x.val).le

private theorem completeSpace_of_isComplete {p : NonUnitalAlgebraNorm ℂ A} (hp : p.IsComplete) :
    CompleteSpace (WithAlgebraNorm p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hu_seq : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, p ((u m).val - (u n).val) < ε := by
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rwa [dist_eq_norm] at hmn
  rcases (p.isComplete_iff_seq.mp hp) (fun n ↦ (u n).val) hu_seq with ⟨x, hx⟩
  exact ⟨⟨x⟩, tendsto_iff_norm_sub_tendsto_zero.mpr hx⟩

/-- Transfer an algebra norm from `WithAlgebraNorm p` back to `A`. -/
private noncomputable def toBaseNorm (q : NonUnitalAlgebraNorm ℂ (WithAlgebraNorm p)) :
    NonUnitalAlgebraNorm ℂ A where
  toFun a := q ⟨a⟩
  map_zero' := q.map_zero
  add_le' a b := q.map_add_le_add ⟨a⟩ ⟨b⟩
  neg' a := q.map_neg_eq_map ⟨a⟩
  mul_le' a b := q.map_mul_le_mul ⟨a⟩ ⟨b⟩
  eq_zero_of_map_eq_zero' _ ha := congrArg WithAlgebraNorm.val (q.eq_zero_of_map_eq_zero ha)
  smul' c a := q.map_smul_eq_mul c ⟨a⟩

private theorem sameTopology_toBaseNorm_iff {q₁ q₂ : NonUnitalAlgebraNorm ℂ (WithAlgebraNorm p)} :
    (toBaseNorm p q₁).SameTopology (toBaseNorm p q₂) ↔ q₁.SameTopology q₂ := by
  simp only [NonUnitalAlgebraNorm.sameTopology_iff_dominates, NonUnitalAlgebraNorm.dominates_def]
  constructor
  · rintro ⟨⟨C₁, hC₁, h₁⟩, ⟨C₂, hC₂, h₂⟩⟩
    exact ⟨⟨C₁, hC₁, fun x ↦ h₁ x.val⟩, ⟨C₂, hC₂, fun x ↦ h₂ x.val⟩⟩
  · rintro ⟨⟨C₁, hC₁, h₁⟩, ⟨C₂, hC₂, h₂⟩⟩
    exact ⟨⟨C₁, hC₁, fun a ↦ h₁ ⟨a⟩⟩, ⟨C₂, hC₂, fun a ↦ h₂ ⟨a⟩⟩⟩

private noncomputable def quotientEquiv :
    (WithAlgebraNorm p ⧸ squareSubmodule ℂ (WithAlgebraNorm p)) ≃ₗ[ℂ]
      (A ⧸ squareSubmodule ℂ A) := by
  let f : WithAlgebraNorm p →ₗ[ℂ] A :=
    { toFun := fun x ↦ x.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g : A →ₗ[ℂ] WithAlgebraNorm p :=
    { toFun := fun a ↦ ⟨a⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf_sq : squareSubmodule ℂ (WithAlgebraNorm p) ≤
      Submodule.comap f (squareSubmodule ℂ A) := by
    rw [squareSubmodule_le_iff]
    intro x y
    exact mul_mem_squareSubmodule x.val y.val
  have hg_sq : squareSubmodule ℂ A ≤
      Submodule.comap g (squareSubmodule ℂ (WithAlgebraNorm p)) := by
    rw [squareSubmodule_le_iff]
    intro a b
    exact mul_mem_squareSubmodule (⟨a⟩ : WithAlgebraNorm p) ⟨b⟩
  exact LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ f hf_sq)
    (Submodule.mapQ _ _ g hg_sq)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by cases x; rfl)

end WithAlgebraNorm

/-- Banach's two-norm theorem for non-unital complex algebra norms: if `p` and `q` are both complete
and `p` is dominated by `q` (`p.Dominates q`), then `p` and `q` induce the same topology. -/
theorem sameTopology_of_isComplete_of_dominates {A : Type*} [NonUnitalRing A] [Module ℂ A]
    {p q : NonUnitalAlgebraNorm ℂ A} (hp : p.IsComplete) (hq : q.IsComplete)
    (hdom : p.Dominates q) : p.SameTopology q := by
  let _ : CompleteSpace (WithAlgebraNorm p) := WithAlgebraNorm.completeSpace_of_isComplete hp
  let _ : CompleteSpace (WithAlgebraNorm q) := WithAlgebraNorm.completeSpace_of_isComplete hq
  rcases (NonUnitalAlgebraNorm.dominates_def p q).mp hdom with ⟨C, _, hle⟩
  let T₀ : WithAlgebraNorm q →ₗ[ℂ] WithAlgebraNorm p :=
    { toFun := fun x ↦ ⟨x.val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T : WithAlgebraNorm q →L[ℂ] WithAlgebraNorm p :=
    T₀.mkContinuous C fun x ↦ hle x.val
  have hker : LinearMap.ker (T : WithAlgebraNorm q →ₗ[ℂ] WithAlgebraNorm p) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have hval : (T x).val = (T y).val := congrArg WithAlgebraNorm.val hxy
    cases x
    cases y
    exact congrArg WithAlgebraNorm.mk hval
  have hrange : LinearMap.range (T : WithAlgebraNorm q →ₗ[ℂ] WithAlgebraNorm p) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    exact ⟨⟨y.val⟩, rfl⟩
  let E : WithAlgebraNorm q ≃L[ℂ] WithAlgebraNorm p :=
    ContinuousLinearEquiv.ofBijective T hker hrange
  have hqp : q.Dominates p := by
    rw [NonUnitalAlgebraNorm.dominates_def]
    refine ⟨max ‖(E.symm : WithAlgebraNorm p →L[ℂ] WithAlgebraNorm q)‖ 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun a ↦ ?_⟩
    have hbound :
        ‖E.symm (⟨a⟩ : WithAlgebraNorm p)‖ ≤
          ‖(E.symm : WithAlgebraNorm p →L[ℂ] WithAlgebraNorm q)‖ *
            ‖(⟨a⟩ : WithAlgebraNorm p)‖ :=
      (E.symm : WithAlgebraNorm p →L[ℂ] WithAlgebraNorm q).le_opNorm ⟨a⟩
    have hsymm : E.symm (⟨a⟩ : WithAlgebraNorm p) = (⟨a⟩ : WithAlgebraNorm q) :=
      E.symm_apply_apply (⟨a⟩ : WithAlgebraNorm q)
    rw [hsymm, WithAlgebraNorm.norm_mk, WithAlgebraNorm.norm_mk] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (p.apply_nonneg a))
  exact NonUnitalAlgebraNorm.sameTopology_iff_dominates.mpr ⟨hdom, hqp⟩

/-- Symmetric corollary of Banach's two-norm theorem: any two comparable complete algebra norms on a
complex algebra induce the same topology. -/
theorem sameTopology_of_isComplete_of_comparable {A : Type*} [NonUnitalRing A] [Module ℂ A]
    {p q : NonUnitalAlgebraNorm ℂ A} (hp : p.IsComplete) (hq : q.IsComplete)
    (hcomp : p.Dominates q ∨ q.Dominates p) : p.SameTopology q := by
  rcases hcomp with hpq | hqp
  · exact sameTopology_of_isComplete_of_dominates hp hq hpq
  · exact (sameTopology_of_isComplete_of_dominates hq hp hqp).symm

end TwoNormTheorem

/-! ### Infinitely many incomparable and inequivalent algebra norms -/

section InfinitelyManyNorms

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- Private core construction producing a countable family of perturbed algebra norms that are
pairwise mutually incomparable, topologically inequivalent to the ambient norm, and each finer than
the ambient norm. -/
private theorem exists_perturbed_family_of_infinite_codim
    (hinf : ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A)) :
    ∃ p : ℕ → NonUnitalAlgebraNorm ℂ A,
      Pairwise (fun m n ↦ ¬ (p m).Dominates (p n) ∧ ¬ (p n).Dominates (p m)) ∧
      (∀ n, ¬ (p n).SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ A)) ∧
      (∀ n, (NonUnitalAlgebraNorm.ofNormedSpace ℂ A).Dominates (p n)) := by
  classical
  let S := squareSubmodule ℂ A
  let b := Module.Basis.ofVectorSpace ℂ (A ⧸ S)
  have hι : Infinite (Module.Basis.ofVectorSpaceIndex ℂ (A ⧸ S)) :=
    infinite_ofVectorSpaceIndex_of_not_finite hinf
  let emb : ℕ × ℕ ↪ Module.Basis.ofVectorSpaceIndex ℂ (A ⧸ S) :=
    Nat.pairEquiv.toEmbedding.trans (Infinite.natEmbedding _)
  choose x hx using fun mk : ℕ × ℕ ↦ Submodule.mkQ_surjective S (b (emb mk))
  have hx_pos : ∀ mk : ℕ × ℕ, 0 < ‖x mk‖ := by
    intro mk
    refine norm_pos_iff.mpr fun h0 ↦ b.ne_zero (emb mk) ?_
    rw [← hx mk, h0, map_zero]
  let g : ℕ → Module.Basis.ofVectorSpaceIndex ℂ (A ⧸ S) → ℂ := fun n i ↦
    if h : ∃ k : ℕ, emb (n, k) = i then (((h.choose : ℝ) * ‖x (n, h.choose)‖ : ℝ) : ℂ) else 0
  have hg_diag : ∀ n k : ℕ, g n (emb (n, k)) = (((k : ℝ) * ‖x (n, k)‖ : ℝ) : ℂ) := by
    intro n k
    have hex : ∃ m : ℕ, emb (n, m) = emb (n, k) := ⟨k, rfl⟩
    have hpair : (n, hex.choose) = (n, k) := emb.injective hex.choose_spec
    have hch : hex.choose = k := (Prod.mk.inj hpair).2
    simp only [g, dite_eq_left hex, hch]
  have hg_off : ∀ {m n : ℕ}, m ≠ n → ∀ k : ℕ, g n (emb (m, k)) = 0 := by
    intro m n hmn k
    have hnot : ¬ ∃ l : ℕ, emb (n, l) = emb (m, k) := by
      rintro ⟨l, hl⟩
      exact hmn (Prod.mk.inj (emb.injective hl)).1.symm
    simp only [g, dite_eq_right hnot]
  let ψ : ℕ → (A ⧸ S) →ₗ[ℂ] ℂ := fun n ↦ b.constr ℂ (g n)
  let φ : ℕ → A →ₗ[ℂ] ℂ := fun n ↦ (ψ n).comp S.mkQ
  have hker : ∀ n : ℕ, S ≤ LinearMap.ker (φ n) := by
    intro n a ha
    rw [LinearMap.mem_ker]
    have hmk : S.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ha
    simp [φ, hmk]
  let p : ℕ → NonUnitalAlgebraNorm ℂ A := fun n ↦ perturbedAlgebraNorm (φ n) (hker n)
  have hp_diag : ∀ n k : ℕ, p n (x (n, k)) = (1 + (k : ℝ)) * ‖x (n, k)‖ := by
    intro n k
    have hφ : φ n (x (n, k)) = (((k : ℝ) * ‖x (n, k)‖ : ℝ) : ℂ) := by
      simp [φ, ψ, hx (n, k), hg_diag n k]
    rw [perturbedAlgebraNorm_apply, hφ, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    ring
  have hp_off : ∀ {m n : ℕ}, m ≠ n → ∀ k : ℕ, p n (x (m, k)) = ‖x (m, k)‖ := by
    intro m n hmn k
    have hφ : φ n (x (m, k)) = 0 := by
      simp [φ, ψ, hx (m, k), hg_off hmn k]
    rw [perturbedAlgebraNorm_apply, hφ, norm_zero, add_zero]
  have hnot_dom : ∀ {m n : ℕ}, m ≠ n → ¬ (p m).Dominates (p n) := by
    intro m n hmn
    refine NonUnitalAlgebraNorm.not_dominates_of_forall_exists_lt fun C _ ↦ ?_
    rcases exists_nat_gt C with ⟨k, hk⟩
    refine ⟨x (m, k), ?_⟩
    rw [hp_off hmn k, hp_diag m k]
    have hlt : C < 1 + (k : ℝ) := by linarith
    exact mul_lt_mul_of_pos_right hlt (hx_pos (m, k))
  have hne_amb : ∀ n, ¬ (p n).SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ A) := by
    intro n hsame
    rcases NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame with ⟨hdom, _⟩
    refine NonUnitalAlgebraNorm.not_dominates_of_forall_exists_lt (fun C _ ↦ ?_) hdom
    rcases exists_nat_gt C with ⟨k, hk⟩
    refine ⟨x (n, k), ?_⟩
    rw [NonUnitalAlgebraNorm.ofNormedSpace_apply, hp_diag n k]
    have hlt : C < 1 + (k : ℝ) := by linarith
    exact mul_lt_mul_of_pos_right hlt (hx_pos (n, k))
  have hdom_amb : ∀ n, (NonUnitalAlgebraNorm.ofNormedSpace ℂ A).Dominates (p n) := by
    intro n
    rw [NonUnitalAlgebraNorm.dominates_def]
    refine ⟨1, one_pos, fun a ↦ ?_⟩
    rw [NonUnitalAlgebraNorm.ofNormedSpace_apply, perturbedAlgebraNorm_apply, one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨p, fun m n hmn ↦ ⟨hnot_dom hmn, hnot_dom hmn.symm⟩, hne_amb, hdom_amb⟩

/-- If the square submodule $\mathcal{A}^2$ has infinite codimension in `A`, there exists a sequence
of algebra norms `p : ℕ → NonUnitalAlgebraNorm ℂ A` that are pairwise mutually incomparable with
respect to dominance and each topologically inequivalent to the ambient norm on `A`. -/
theorem exists_pairwise_incomparable_algebraNorms_of_infinite_codim
    (hinf : ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A)) :
    ∃ p : ℕ → NonUnitalAlgebraNorm ℂ A,
      Pairwise (fun m n ↦ ¬ (p m).Dominates (p n) ∧ ¬ (p n).Dominates (p m)) ∧
      ∀ n, ¬ (p n).SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ A) := by
  rcases exists_perturbed_family_of_infinite_codim hinf with ⟨p, hinc, hne, _⟩
  exact ⟨p, hinc, hne⟩

/-- If the square submodule $\mathcal{A}^2$ has infinite codimension in `A`, there exists a sequence
of pairwise topologically inequivalent algebra norms on `A`, none of which is equivalent to the
ambient norm. -/
theorem exists_pairwise_not_sameTopology_of_infinite_codim
    (hinf : ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A)) :
    ∃ p : ℕ → NonUnitalAlgebraNorm ℂ A,
      Pairwise (fun m n ↦ ¬ (p m).SameTopology (p n)) ∧
      ∀ n, ¬ (p n).SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ A) := by
  rcases exists_pairwise_incomparable_algebraNorms_of_infinite_codim hinf with ⟨p, hinc, hne⟩
  refine ⟨p, fun m n hmn hsame ↦ ?_, hne⟩
  exact (hinc hmn).1 (NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame).1

/-- If the square submodule $\mathcal{A}^2$ has infinite codimension in `A`, the set of topological
equivalence classes of algebra norms on `A` is infinite. -/
theorem infinite_algebraNormClass_of_infinite_codim
    (hinf : ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A)) :
    Infinite (AlgebraNormClass ℂ A) := by
  rcases exists_pairwise_not_sameTopology_of_infinite_codim hinf with ⟨p, hpair, _⟩
  refine Infinite.of_injective (fun n : ℕ ↦ (p n).toClass) fun m n hmn ↦ ?_
  by_contra hne
  exact hpair hne (NonUnitalAlgebraNorm.toClass_eq_iff.mp hmn)

/-- Even when `A` is a Banach algebra (`[CompleteSpace A]`), infinite codimension of
$\mathcal{A}^2$ yields a sequence of pairwise topologically inequivalent algebra norms, each
strictly finer than and inequivalent to the complete ambient norm and necessarily incomplete. -/
theorem banach_exists_pairwise_not_sameTopology_of_infinite_codim [CompleteSpace A]
    (hinf : ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A)) :
    ∃ p : ℕ → NonUnitalAlgebraNorm ℂ A,
      Pairwise (fun m n ↦ ¬ (p m).SameTopology (p n)) ∧
      ∀ n, ¬ (p n).SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ A) ∧ ¬ (p n).IsComplete := by
  rcases exists_perturbed_family_of_infinite_codim hinf with ⟨p, hinc, hne, hdom⟩
  have hamb_comp : (NonUnitalAlgebraNorm.ofNormedSpace ℂ A).IsComplete :=
    NonUnitalAlgebraNorm.isComplete_ofNormedSpace_iff.mpr inferInstance
  refine ⟨p, fun m n hmn hsame ↦ ?_, fun n ↦ ⟨hne n, fun hp_comp ↦ ?_⟩⟩
  · exact (hinc hmn).1 (NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame).1
  · exact hne n (sameTopology_of_isComplete_of_dominates hamb_comp hp_comp (hdom n)).symm

end InfinitelyManyNorms

/-! ### Algebras admitting only finitely many equivalence classes of algebra norms -/

section FinitelyManyNorms

section ExtremalPredicates

variable {A : Type*} [NonUnitalRing A] [Module ℂ A]

/-- An algebra norm `p` on `A` is a maximum algebra norm if every algebra norm `q` on `A` is
dominated by `p` (`q.Dominates p`), so `p` induces the finest algebra-norm topology on `A`. -/
def IsMaximumAlgebraNorm (p : NonUnitalAlgebraNorm ℂ A) : Prop :=
  ∀ q : NonUnitalAlgebraNorm ℂ A, q.Dominates p

theorem isMaximumAlgebraNorm_def (p : NonUnitalAlgebraNorm ℂ A) :
    IsMaximumAlgebraNorm p ↔ ∀ q : NonUnitalAlgebraNorm ℂ A, q.Dominates p := by
  rfl

/-- An algebra norm `p` on `A` is a minimum algebra norm if `p` is dominated by every algebra norm
`q` on `A` (`p.Dominates q`), so `p` induces the coarsest algebra-norm topology on `A`. -/
def IsMinimumAlgebraNorm (p : NonUnitalAlgebraNorm ℂ A) : Prop :=
  ∀ q : NonUnitalAlgebraNorm ℂ A, p.Dominates q

theorem isMinimumAlgebraNorm_def (p : NonUnitalAlgebraNorm ℂ A) :
    IsMinimumAlgebraNorm p ↔ ∀ q : NonUnitalAlgebraNorm ℂ A, p.Dominates q := by
  rfl

/-- Any two maximum algebra norms on `A` induce the same topology. -/
theorem IsMaximumAlgebraNorm.sameTopology {p q : NonUnitalAlgebraNorm ℂ A}
    (hp : IsMaximumAlgebraNorm p) (hq : IsMaximumAlgebraNorm q) : p.SameTopology q :=
  NonUnitalAlgebraNorm.sameTopology_iff_dominates.mpr ⟨hq p, hp q⟩

/-- Any two minimum algebra norms on `A` induce the same topology. -/
theorem IsMinimumAlgebraNorm.sameTopology {p q : NonUnitalAlgebraNorm ℂ A}
    (hp : IsMinimumAlgebraNorm p) (hq : IsMinimumAlgebraNorm q) : p.SameTopology q :=
  NonUnitalAlgebraNorm.sameTopology_iff_dominates.mpr ⟨hp q, hq p⟩

/-- Being a maximum algebra norm is invariant under topological equivalence. -/
theorem IsMaximumAlgebraNorm.of_sameTopology {p q : NonUnitalAlgebraNorm ℂ A}
    (hp : IsMaximumAlgebraNorm p) (hpq : p.SameTopology q) : IsMaximumAlgebraNorm q := by
  rw [isMaximumAlgebraNorm_def] at hp ⊢
  intro r
  exact (hp r).trans (NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hpq).1

/-- Being a minimum algebra norm is invariant under topological equivalence. -/
theorem IsMinimumAlgebraNorm.of_sameTopology {p q : NonUnitalAlgebraNorm ℂ A}
    (hp : IsMinimumAlgebraNorm p) (hpq : p.SameTopology q) : IsMinimumAlgebraNorm q := by
  rw [isMinimumAlgebraNorm_def] at hp ⊢
  intro r
  exact (NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hpq).2.trans (hp r)

end ExtremalPredicates

section FiniteAlgebraNormClass

variable {A : Type*} [NonUnitalRing A] [Module ℂ A]

/-- If `A` admits at least one algebra norm and only finitely many topological equivalence classes
of algebra norms, then `A` admits a maximum algebra norm (constructed unconditionally as the
pointwise supremum of one representative from each equivalence class). -/
theorem exists_isMaximumAlgebraNorm_of_finite [Finite (AlgebraNormClass ℂ A)]
    (hne : Nonempty (NonUnitalAlgebraNorm ℂ A)) :
    ∃ p : NonUnitalAlgebraNorm ℂ A, IsMaximumAlgebraNorm p := by
  classical
  rcases hne with ⟨p₀⟩
  let R := Set.range (NonUnitalAlgebraNorm.toClass (𝕜 := ℂ) (A := A))
  let _ : Fintype R := Fintype.ofFinite R
  have hs : (Finset.univ : Finset R).Nonempty := ⟨⟨p₀.toClass, ⟨p₀, rfl⟩⟩, Finset.mem_univ _⟩
  let rep : R → NonUnitalAlgebraNorm ℂ A := fun c ↦ c.2.choose
  have hrep : ∀ c : R, (rep c).toClass = c.1 := fun c ↦ c.2.choose_spec
  let p : NonUnitalAlgebraNorm ℂ A := NonUnitalAlgebraNorm.finsetSup Finset.univ hs rep
  refine ⟨p, ?_⟩
  rw [isMaximumAlgebraNorm_def]
  intro q
  let cq : R := ⟨q.toClass, ⟨q, rfl⟩⟩
  have hsame : (rep cq).SameTopology q :=
    NonUnitalAlgebraNorm.toClass_eq_iff.mp (hrep cq)
  have hq_rep : q.Dominates (rep cq) :=
    (NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame).2
  have hrep_p : (rep cq).Dominates p := by
    rw [NonUnitalAlgebraNorm.dominates_def]
    refine ⟨1, one_pos, fun a ↦ ?_⟩
    rw [one_mul]
    exact NonUnitalAlgebraNorm.le_finsetSup_apply hs rep (Finset.mem_univ cq) a
  exact hq_rep.trans hrep_p

/-- Private induction lemma finding a minimum element in any nonempty `Finset` under a total
transitive relation. -/
private theorem exists_min_of_finset_nonempty {ι : Type*} {r : ι → ι → Prop}
    (hrefl : ∀ x, r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htot : ∀ x y, r x y ∨ r y x) :
    ∀ (s : Finset ι), s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, r m x := by
  classical
  refine Finset.cons_induction (fun hs ↦ absurd hs Finset.not_nonempty_empty) ?_
  intro a t _ ih _
  rcases t.eq_empty_or_nonempty with rfl | hne_t
  · refine ⟨a, Finset.mem_cons_self a ∅, fun x hx ↦ ?_⟩
    rcases Finset.mem_singleton.mp hx with rfl
    exact hrefl x
  · rcases ih hne_t with ⟨m, hm_mem, hm_min⟩
    rcases htot a m with ham | hma
    · refine ⟨a, Finset.mem_cons_self a t, fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hxt
      · exact hrefl x
      · exact htrans ham (hm_min x hxt)
    · refine ⟨m, Finset.mem_cons.mpr (Or.inr hm_mem), fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hxt
      · exact hma
      · exact hm_min x hxt

/-- If `A` admits at least one algebra norm, has only finitely many topological equivalence classes
of algebra norms, and norm dominance is total on `A`, then `A` admits a minimum algebra norm. -/
theorem exists_isMinimumAlgebraNorm_of_finite_of_total [Finite (AlgebraNormClass ℂ A)]
    (hne : Nonempty (NonUnitalAlgebraNorm ℂ A))
    (htot : ∀ p q : NonUnitalAlgebraNorm ℂ A, p.Dominates q ∨ q.Dominates p) :
    ∃ p : NonUnitalAlgebraNorm ℂ A, IsMinimumAlgebraNorm p := by
  classical
  rcases hne with ⟨p₀⟩
  let R := Set.range (NonUnitalAlgebraNorm.toClass (𝕜 := ℂ) (A := A))
  let _ : Fintype R := Fintype.ofFinite R
  have hs : (Finset.univ : Finset R).Nonempty := ⟨⟨p₀.toClass, ⟨p₀, rfl⟩⟩, Finset.mem_univ _⟩
  let rep : R → NonUnitalAlgebraNorm ℂ A := fun c ↦ c.2.choose
  have hrep : ∀ c : R, (rep c).toClass = c.1 := fun c ↦ c.2.choose_spec
  rcases exists_min_of_finset_nonempty
      (r := fun c d : R ↦ (rep c).Dominates (rep d))
      (fun c ↦ NonUnitalAlgebraNorm.Dominates.refl (rep c))
      (fun h₁ h₂ ↦ h₁.trans h₂)
      (fun c d ↦ htot (rep c) (rep d))
      Finset.univ hs with ⟨c₀, _, hc₀⟩
  refine ⟨rep c₀, ?_⟩
  rw [isMinimumAlgebraNorm_def]
  intro q
  let cq : R := ⟨q.toClass, ⟨q, rfl⟩⟩
  have hsame : (rep cq).SameTopology q :=
    NonUnitalAlgebraNorm.toClass_eq_iff.mp (hrep cq)
  exact (hc₀ cq (Finset.mem_univ cq)).trans
    (NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame).1

/-- If `A` admits at least one algebra norm and has only finitely many topological equivalence
classes of algebra norms, then $\mathcal{A}^2$ has finite codimension in `A`. -/
theorem module_finite_quotient_squareSubmodule_of_finite [Finite (AlgebraNormClass ℂ A)]
    (hne : Nonempty (NonUnitalAlgebraNorm ℂ A)) :
    Module.Finite ℂ (A ⧸ squareSubmodule ℂ A) := by
  by_contra hinf
  rcases hne with ⟨p₀⟩
  have hinfW :
      ¬ Module.Finite ℂ (WithAlgebraNorm p₀ ⧸ squareSubmodule ℂ (WithAlgebraNorm p₀)) := by
    intro _
    exact hinf (Module.Finite.equiv (WithAlgebraNorm.quotientEquiv p₀))
  rcases exists_pairwise_not_sameTopology_of_infinite_codim hinfW with ⟨q, hpair, _⟩
  have hinj : Injective (fun n : ℕ ↦ (WithAlgebraNorm.toBaseNorm p₀ (q n)).toClass) := by
    intro m n hmn
    by_contra hne_mn
    have hsame : (q m).SameTopology (q n) :=
      (WithAlgebraNorm.sameTopology_toBaseNorm_iff p₀).mp
        (NonUnitalAlgebraNorm.toClass_eq_iff.mp hmn)
    exact hpair hne_mn hsame
  have hfin_nat : Finite ℕ := Finite.of_injective _ hinj
  exact Infinite.not_finite hfin_nat

end FiniteAlgebraNormClass

end FinitelyManyNorms

/-! ### Incomparability counterexamples for algebra norms -/

section Counterexamples

/-- On any complex normed algebra whose square submodule $\mathcal{A}^2$ has infinite codimension,
there exist two algebra norms neither of which dominates the other. -/
theorem exists_incomparable_algebraNorms_of_infinite_codim
    {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (hinf : ¬ Module.Finite ℂ (A ⧸ squareSubmodule ℂ A)) :
    ∃ p q : NonUnitalAlgebraNorm ℂ A, ¬ p.Dominates q ∧ ¬ q.Dominates p := by
  rcases exists_pairwise_incomparable_algebraNorms_of_infinite_codim hinf with ⟨p, hpair, _⟩
  exact ⟨p 0, p 1, hpair zero_ne_one⟩

/-- The Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ equipped with identically zero
multiplication, serving as an infinite-dimensional commutative Banach algebra on which every vector
space norm is submultiplicative. -/
@[ext]
structure ZeroMulHilbert where
  /-- The underlying square-summable complex sequence in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
  val : lp (fun _ : ℕ ↦ ℂ) 2

namespace ZeroMulHilbert

/-- Auxiliary `AddCommGroup` structure on `ZeroMulHilbert` transferred from `ℓ²(ℕ, ℂ)` (defined as
a non-instance `abbrev` so `instNonUnitalNormedCommRing` provides the unique instance path). -/
noncomputable abbrev addCommGroupAux : AddCommGroup ZeroMulHilbert where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := by exact ZeroMulHilbert.ext (add_assoc x.val y.val z.val)
  zero_add x := by exact ZeroMulHilbert.ext (zero_add x.val)
  add_zero x := by exact ZeroMulHilbert.ext (add_zero x.val)
  nsmul_zero x := by exact ZeroMulHilbert.ext (zero_smul ℕ x.val)
  nsmul_succ n x := by exact ZeroMulHilbert.ext (succ_nsmul x.val n)
  sub_eq_add_neg x y := by exact ZeroMulHilbert.ext (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := by exact ZeroMulHilbert.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := by exact ZeroMulHilbert.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := by exact ZeroMulHilbert.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := by exact ZeroMulHilbert.ext (neg_add_cancel x.val)
  add_comm x y := by exact ZeroMulHilbert.ext (add_comm x.val y.val)

/-- Auxiliary `NormedAddCommGroup` structure on `ZeroMulHilbert` transferred from `ℓ²(ℕ, ℂ)`. -/
noncomputable abbrev normedAddCommGroupAux : NormedAddCommGroup ZeroMulHilbert :=
  let _ : AddCommGroup ZeroMulHilbert := addCommGroupAux
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖x.val‖
      map_zero' := by exact norm_zero
      add_le' := fun x y ↦ by exact norm_add_le x.val y.val
      neg' := fun x ↦ by exact norm_neg x.val
      eq_zero_of_map_eq_zero' := fun _ hx ↦ by exact ZeroMulHilbert.ext (norm_eq_zero.mp hx) }

noncomputable instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing ZeroMulHilbert where
  __ := normedAddCommGroupAux
  mul _ _ := ⟨0⟩
  left_distrib _ _ _ := by exact ZeroMulHilbert.ext (add_zero 0).symm
  right_distrib _ _ _ := by exact ZeroMulHilbert.ext (add_zero 0).symm
  zero_mul _ := by rfl
  mul_zero _ := by rfl
  mul_assoc _ _ _ := by rfl
  mul_comm _ _ := by rfl
  norm_mul_le x y := by
    change ‖(0 : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ ‖x.val‖ * ‖y.val‖
    rw [norm_zero]
    positivity

@[simp] theorem val_zero : (0 : ZeroMulHilbert).val = 0 := rfl
@[simp] theorem val_add (x y : ZeroMulHilbert) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_sub (x y : ZeroMulHilbert) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_neg (x : ZeroMulHilbert) : (-x).val = -x.val := rfl
@[simp] theorem mul_eq_zero (x y : ZeroMulHilbert) : x * y = 0 := rfl
@[simp] theorem norm_def (x : ZeroMulHilbert) : ‖x‖ = ‖x.val‖ := rfl

noncomputable instance instModule : Module ℂ ZeroMulHilbert where
  smul c x := ⟨c • x.val⟩
  one_smul x := by exact ZeroMulHilbert.ext (one_smul ℂ x.val)
  mul_smul c d x := by exact ZeroMulHilbert.ext (mul_smul c d x.val)
  smul_zero c := by exact ZeroMulHilbert.ext (smul_zero c)
  smul_add c x y := by exact ZeroMulHilbert.ext (smul_add c x.val y.val)
  add_smul c d x := by exact ZeroMulHilbert.ext (add_smul c d x.val)
  zero_smul x := by exact ZeroMulHilbert.ext (zero_smul ℂ x.val)

@[simp] theorem val_smul (c : ℂ) (x : ZeroMulHilbert) : (c • x).val = c • x.val := rfl

noncomputable instance instNormedSpace : NormedSpace ℂ ZeroMulHilbert where
  norm_smul_le c x := by exact norm_smul_le c x.val

noncomputable instance instIsScalarTower : IsScalarTower ℂ ZeroMulHilbert ZeroMulHilbert where
  smul_assoc c _ _ := by exact ZeroMulHilbert.ext (smul_zero c).symm

noncomputable instance instSMulCommClass : SMulCommClass ℂ ZeroMulHilbert ZeroMulHilbert where
  smul_comm c _ _ := by exact ZeroMulHilbert.ext (smul_zero c)

instance instCompleteSpace : CompleteSpace ZeroMulHilbert := by
  have hiso : Isometry (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (⟨x⟩ : ZeroMulHilbert)) :=
    Isometry.of_dist_eq fun x y ↦ by
      change ‖-x + y‖ = dist x y
      rw [dist_eq_norm_neg_add]
  let e : lp (fun _ : ℕ ↦ ℂ) 2 ≃ᵢ ZeroMulHilbert :=
    { toFun := fun x ↦ ⟨x⟩
      invFun := fun x ↦ x.val
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by cases x; rfl
      isometry_toFun := hiso }
  exact (e.completeSpace_iff).mp inferInstance

/-- The standard unit coordinate vectors in `ZeroMulHilbert`. -/
@[expose]
noncomputable def basisVec (n : ℕ) : ZeroMulHilbert :=
  ⟨lp.single 2 n (1 : ℂ)⟩

@[simp]
theorem basisVec_val_apply (n m : ℕ) :
    (basisVec n).val m = Pi.single (M := fun _ : ℕ ↦ ℂ) n (1 : ℂ) m :=
  rfl

theorem linearIndependent_basisVec : LinearIndependent ℂ basisVec := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have heval : (∑ j ∈ s, c j • basisVec j).val i = 0 := by
    rw [hc, val_zero]
    rfl
  have hsum : ∀ t : Finset ℕ, (∑ j ∈ t, c j • basisVec j).val i =
      ∑ j ∈ t, c j * Pi.single (M := fun _ : ℕ ↦ ℂ) j (1 : ℂ) i := by
    refine Finset.cons_induction (by simp) ?_
    intro a t _ ih
    rw [Finset.sum_cons, Finset.sum_cons, val_add, val_smul]
    change c a * (basisVec a).val i + (∑ j ∈ t, c j • basisVec j).val i = _
    rw [basisVec_val_apply, ih]
  rw [hsum s, Finset.sum_eq_single i] at heval
  · simpa using heval
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji.symm, mul_zero]
  · intro hi_not
    exact absurd hi hi_not

/-- `ZeroMulHilbert` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℂ ZeroMulHilbert := by
  intro _
  let b := Module.Basis.sumExtend linearIndependent_basisVec
  let _ : Fintype (ℕ ⊕ Module.Basis.sumExtendIndex linearIndependent_basisVec) :=
    FiniteDimensional.fintypeBasisIndex b
  have hfin : Finite ℕ :=
    Finite.of_injective
      (Sum.inl : ℕ → ℕ ⊕ Module.Basis.sumExtendIndex linearIndependent_basisVec)
      Sum.inl_injective
  exact Infinite.not_finite hfin

/-- The square submodule of `ZeroMulHilbert` is the zero submodule. -/
@[simp]
theorem squareSubmodule_eq_bot : squareSubmodule ℂ ZeroMulHilbert = ⊥ := by
  rw [eq_bot_iff, squareSubmodule_le_iff]
  intro a b
  simp

/-- Pullback of the ambient Hilbert norm along any `ℂ`-linear automorphism of `ZeroMulHilbert`,
yielding a complete submultiplicative algebra norm. -/
private noncomputable def pullbackAlgebraNorm (T : ZeroMulHilbert ≃ₗ[ℂ] ZeroMulHilbert) :
    NonUnitalAlgebraNorm ℂ ZeroMulHilbert where
  toFun x := ‖T x‖
  map_zero' := by simp
  add_le' x y := by
    rw [map_add]
    exact norm_add_le (T x) (T y)
  neg' x := by simp
  mul_le' x y := by
    rw [mul_eq_zero, map_zero, norm_zero]
    positivity
  eq_zero_of_map_eq_zero' _ hx := T.injective (by rw [norm_eq_zero.mp hx, map_zero])
  smul' c x := by
    rw [map_smul, norm_smul]

@[simp]
private theorem pullbackAlgebraNorm_apply (T : ZeroMulHilbert ≃ₗ[ℂ] ZeroMulHilbert)
    (x : ZeroMulHilbert) : pullbackAlgebraNorm T x = ‖T x‖ :=
  rfl

private theorem isComplete_pullbackAlgebraNorm (T : ZeroMulHilbert ≃ₗ[ℂ] ZeroMulHilbert) :
    (pullbackAlgebraNorm T).IsComplete := by
  rw [NonUnitalAlgebraNorm.isComplete_iff_seq]
  intro u hu
  have hcauchy : CauchySeq (fun n ↦ T (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact hN m hm n hn
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨y, hy⟩
  refine ⟨T.symm y, ?_⟩
  have hy' := tendsto_iff_norm_sub_tendsto_zero.mp hy
  have hfun : (fun n ↦ ‖T (u n) - y‖) = (fun n ↦ pullbackAlgebraNorm T (u n - T.symm y)) := by
    ext n
    rw [pullbackAlgebraNorm_apply, map_sub, T.apply_symm_apply]
  rwa [← hfun]

end ZeroMulHilbert

/-- On the infinite-dimensional complete algebra `ZeroMulHilbert`, there exist two complete algebra
norms `p` and `q` neither of which dominates the other, demonstrating that norm dominance is not a
total preorder even among complete algebra norms. -/
theorem exists_incomparable_isComplete_zeroMulHilbert :
    ∃ p q : NonUnitalAlgebraNorm ℂ ZeroMulHilbert,
      p.IsComplete ∧ q.IsComplete ∧ ¬ p.Dominates q ∧ ¬ q.Dominates p := by
  have hinf_quot : ¬ Module.Finite ℂ (ZeroMulHilbert ⧸ squareSubmodule ℂ ZeroMulHilbert) := by
    intro hfin
    let _ : Module.Finite ℂ (ZeroMulHilbert ⧸ squareSubmodule ℂ ZeroMulHilbert) := hfin
    have hker : LinearMap.ker (squareSubmodule ℂ ZeroMulHilbert).mkQ = ⊥ := by
      rw [Submodule.ker_mkQ, ZeroMulHilbert.squareSubmodule_eq_bot]
    exact ZeroMulHilbert.not_finiteDimensional
      (Module.Finite.of_injective (squareSubmodule ℂ ZeroMulHilbert).mkQ
        (LinearMap.ker_eq_bot.mp hker))
  rcases (hasDSAP_def ZeroMulHilbert).mp (hasDSAP_of_infinite_codim hinf_quot) with
    ⟨φ, hnotcont, _⟩
  let e₀ := ZeroMulHilbert.basisVec 0
  let e₁ := ZeroMulHilbert.basisVec 1
  let v₀ : ZeroMulHilbert :=
    if φ e₀ = 0 then e₀ else φ e₁ • e₀ - φ e₀ • e₁
  have hv₀_ker : φ v₀ = 0 := by
    by_cases h0 : φ e₀ = 0
    · simp [v₀, h0]
    · simp only [v₀, ite_eq_right h0, map_sub, map_smul, smul_eq_mul]
      ring
  have hv₀_ne : v₀ ≠ 0 := by
    by_cases h0 : φ e₀ = 0
    · simp only [v₀, ite_eq_left h0]
      intro he0
      have h1 : (e₀.val 0 : ℂ) = 0 := by
        rw [he0, ZeroMulHilbert.val_zero]
        rfl
      simp [e₀] at h1
    · simp only [v₀, ite_eq_right h0]
      intro hdiff
      have h1 : ((φ e₁ • e₀ - φ e₀ • e₁).val 1 : ℂ) = 0 := by
        rw [hdiff, ZeroMulHilbert.val_zero]
        rfl
      have heval : ((φ e₁ • e₀ - φ e₀ • e₁).val 1 : ℂ) = -φ e₀ := by
        simp only [ZeroMulHilbert.val_sub, ZeroMulHilbert.val_smul, lp.coeFn_sub, lp.coeFn_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e₀, e₁, ZeroMulHilbert.basisVec_val_apply]
        have h01 : Pi.single (M := fun _ : ℕ ↦ ℂ) 0 (1 : ℂ) 1 = 0 :=
          Pi.single_eq_of_ne (by decide) _
        have h11 : Pi.single (M := fun _ : ℕ ↦ ℂ) 1 (1 : ℂ) 1 = 1 :=
          Pi.single_eq_same _ _
        rw [h01, h11]
        ring
      rw [heval, neg_eq_zero] at h1
      exact h0 h1
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let T : ZeroMulHilbert ≃ₗ[ℂ] ZeroMulHilbert :=
    { toFun := fun x ↦ x + φ x • v₀
      invFun := fun x ↦ x - φ x • v₀
      map_add' := fun x y ↦ by
        rw [map_add, add_smul]
        abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul, smul_add]
      left_inv := fun x ↦ by
        dsimp only
        rw [map_add, map_smul, hv₀_ker, smul_zero, add_zero, add_sub_cancel_right]
      right_inv := fun x ↦ by
        dsimp only
        rw [map_sub, map_smul, hv₀_ker, smul_zero, sub_zero, sub_add_cancel] }
  have hT_apply : ∀ x : ZeroMulHilbert, T x = x + φ x • v₀ := fun _ ↦ rfl
  let p : NonUnitalAlgebraNorm ℂ ZeroMulHilbert :=
    NonUnitalAlgebraNorm.ofNormedSpace ℂ ZeroMulHilbert
  let q : NonUnitalAlgebraNorm ℂ ZeroMulHilbert :=
    ZeroMulHilbert.pullbackAlgebraNorm T
  have hp_comp : p.IsComplete :=
    NonUnitalAlgebraNorm.isComplete_ofNormedSpace_iff.mpr inferInstance
  have hq_comp : q.IsComplete :=
    ZeroMulHilbert.isComplete_pullbackAlgebraNorm T
  have hq_not_dom : ¬ q.Dominates p := by
    rw [NonUnitalAlgebraNorm.dominates_def]
    rintro ⟨C, _, hle⟩
    have hcont : Continuous φ :=
      (φ.mkContinuous ((C + 1) / ‖v₀‖) fun x ↦ by
        have hx : ‖x + φ x • v₀‖ ≤ C * ‖x‖ := by
          have hx' := hle x
          simpa only [q, p, ZeroMulHilbert.pullbackAlgebraNorm_apply,
            NonUnitalAlgebraNorm.ofNormedSpace_apply, hT_apply] using hx'
        have hsmul : ‖φ x‖ * ‖v₀‖ ≤ (C + 1) * ‖x‖ := by
          calc
            ‖φ x‖ * ‖v₀‖ = ‖φ x • v₀‖ := (norm_smul (φ x) v₀).symm
            _ = ‖(x + φ x • v₀) - x‖ := by rw [add_sub_cancel_left]
            _ ≤ ‖x + φ x • v₀‖ + ‖x‖ := norm_sub_le _ _
            _ ≤ C * ‖x‖ + ‖x‖ := add_le_add_left hx ‖x‖
            _ = (C + 1) * ‖x‖ := by ring
        rw [div_mul_eq_mul_div, le_div_iff₀ hv₀_pos]
        exact hsmul).continuous
    exact hnotcont hcont
  have hp_not_dom : ¬ p.Dominates q := by
    intro hp_dom
    have hsame : p.SameTopology q :=
      sameTopology_of_isComplete_of_dominates hp_comp hq_comp hp_dom
    exact hq_not_dom (NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame).2
  exact ⟨p, q, hp_comp, hq_comp, hp_not_dom, hq_not_dom⟩

end Counterexamples

end Papers.arxiv_2602_16404
