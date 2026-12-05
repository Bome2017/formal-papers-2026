module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2609_35213.CoveringAndSpectral

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Moment Matching, Weighted Schur Contraction, and Chebyshev Approximation

This module formalizes the polynomial moment-matching identity below the girth
(`\label{eq:momentmatch}`), the weighted Schur $\ell^2$ contraction on the $D$-regular tree
$\mathbb{T}_D$ bounding $\|P_{\mathbb{T}}\| \le \rho$, the truncated Rademacher--Chebyshev
polynomial approximation (`\label{eq:cheberror}`, `\label{eq:chebtrace}`), and the uniform
logarithmic-time return approximation (Lemma `lem:approx`, `\label{eq:uniformerror}`) from Itai
Benjamini, *Very sharp distance and range transitions for random walk bridges on Ramanujan graphs*
(`arXiv:2609.35213`), proved under standard Lean axioms.

## Main declarations

- **Tree polynomial moment functional and moment matching**:
  `treePolyEval`, `sum_eval_normAdjEigenvalue_div_eq_treePolyEval`.
- **Tree transition operator and weighted Schur bound**:
  `treeInner`, `treeWalkOp`, `treeInner_root_treeWalkOp_pow`, `treePolyEval_eq_treeInner_aeval`,
  `treeInner_treeWalkOp_right`, `treeInner_treeWalkOp_self_le`, `treeReturnProb_le_rho_pow`,
  `abs_treePolyEval_chebyshev_T_comp_le_one`, `abs_treePolyEval_chebyshev_T_natCast_comp_le_one`.
- **Chebyshev approximation and Lemma `lem:approx`**:
  `signSum`, `chebTruncPoly`, `natDegree_chebTruncPoly_le`, `abs_pow_sub_eval_chebTruncPoly_le`,
  `abs_eval_chebTruncPoly_le_exp_arcosh`,
  `abs_returnProb_sub_trivialSpectralTerm_sub_treeReturnProb_le`, `lemma_approx`.

## Source correspondence

Corresponds to Section 3 (`\label{eq:momentmatch}`, the weighted Schur bound on lines 369--373,
`\label{lem:approx}`, `\label{eq:uniformerror}`, `\label{eq:cheberror}`, and
`\label{eq:chebtrace}`, lines 361--450) of `R-bridges.tex`
(`arXiv:2609.35213`).

-/

public section

open Filter Finset Polynomial SimpleGraph
open scoped Polynomial Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Tree Polynomial Moment Functional and Moment Matching (`\label{eq:momentmatch}`) -/

section MomentMatching

/-- Polynomial moment functional $\int Q \, d\mu_{\mathbb{T}_D} = \sum_{d} [X^d]Q \cdot t_d$
associated with root return probabilities on `regularTreeGraph D`. -/
noncomputable def treePolyEval (D : ℕ) (P : ℝ[X]) : ℝ :=
  ∑ d ∈ P.support, P.coeff d * treeReturnProb D d

/-- Definitional expansion of `treePolyEval`. -/
theorem treePolyEval_def (D : ℕ) (P : ℝ[X]) :
    treePolyEval D P = ∑ d ∈ P.support, P.coeff d * treeReturnProb D d := by rfl

private lemma treePolyEval_eq_polynomial_sum (D : ℕ) (P : ℝ[X]) :
    treePolyEval D P = P.sum fun d c ↦ c * treeReturnProb D d := by rfl

@[simp, grind =]
theorem treePolyEval_zero (D : ℕ) : treePolyEval D 0 = 0 := by
  simp [treePolyEval_def]

theorem treePolyEval_add (D : ℕ) (P Q : ℝ[X]) :
    treePolyEval D (P + Q) = treePolyEval D P + treePolyEval D Q := by
  rw [treePolyEval_eq_polynomial_sum, treePolyEval_eq_polynomial_sum,
    treePolyEval_eq_polynomial_sum]
  exact Polynomial.sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem treePolyEval_smul (D : ℕ) (a : ℝ) (P : ℝ[X]) :
    treePolyEval D (a • P) = a * treePolyEval D P := by
  rw [treePolyEval_def, treePolyEval_def, Finset.mul_sum]
  refine (Finset.sum_subset (Polynomial.support_smul a P) fun d _ hd ↦ ?_).trans
    (Finset.sum_congr rfl fun d _ ↦ ?_)
  · rw [Polynomial.notMem_support_iff.mp hd, zero_mul]
  · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

theorem treePolyEval_neg (D : ℕ) (P : ℝ[X]) :
    treePolyEval D (-P) = -treePolyEval D P := by
  have h : (-P : ℝ[X]) = (-1 : ℝ) • P := by simp
  rw [h, treePolyEval_smul, neg_one_mul]

theorem treePolyEval_sub (D : ℕ) (P Q : ℝ[X]) :
    treePolyEval D (P - Q) = treePolyEval D P - treePolyEval D Q := by
  rw [sub_eq_add_neg, treePolyEval_add, treePolyEval_neg, sub_eq_add_neg]

theorem treePolyEval_sum {ι : Type*} (D : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    treePolyEval D (∑ i ∈ s, f i) = ∑ i ∈ s, treePolyEval D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, treePolyEval_add, ih, Finset.sum_insert ha]

@[simp, grind =]
theorem treePolyEval_C (D : ℕ) (c : ℝ) : treePolyEval D (Polynomial.C c) = c := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [treePolyEval_def, Polynomial.support_C hc, Finset.sum_singleton, Polynomial.coeff_C_zero,
      treeReturnProb_zero, mul_one]

@[simp, grind =]
theorem treePolyEval_one (D : ℕ) : treePolyEval D 1 = 1 := by
  simpa using treePolyEval_C D 1

@[simp, grind =]
theorem treePolyEval_X_pow (D d : ℕ) : treePolyEval D (X ^ d) = treeReturnProb D d := by
  have h : (X ^ d : ℝ[X]) = Polynomial.monomial d 1 :=
    (Polynomial.monomial_one_right_eq_X_pow d).symm
  rw [h, treePolyEval_def, Polynomial.support_monomial d one_ne_zero, Finset.sum_singleton,
    Polynomial.coeff_monomial_same, one_mul]

/-- Equation `\eqref{eq:momentmatch}`: on any finite non-acyclic vertex-transitive $D$-regular
graph $G$ ($1 \le D$), every polynomial $P \in \mathbb{R}[X]$ of degree strictly below `G.girth`
has the same empirical spectral average on $G$ as on $\mathbb{T}_D$. -/
theorem sum_eval_normAdjEigenvalue_div_eq_treePolyEval {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hacyc : ¬ G.IsAcyclic)
    (hvt : G.IsVertexTransitive) (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    {P : ℝ[X]} (hdegP : P.natDegree < G.girth) :
    (∑ i : Fin (Fintype.card V), P.eval (G.normAdjEigenvalue i)) / (Fintype.card V : ℝ) =
      treePolyEval D P := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hacyc fun v _ _ ↦ hemp.elim v
  obtain ⟨o⟩ := hne
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg v]; omega
  have heval : ∀ x : ℝ, P.eval x = ∑ d ∈ P.support, P.coeff d * x ^ d := fun x ↦ by
    rw [Polynomial.eval_eq_sum]; rfl
  simp_rw [heval]
  rw [Finset.sum_comm, Finset.sum_div, treePolyEval_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_lt : d < G.girth := (Polynomial.le_natDegree_of_mem_supp d hd).trans_lt hdegP
  rw [← Finset.mul_sum, mul_div_assoc, ← returnProb_eq_sum_normAdjEigenvalues_div hvt hdeg o d,
    returnProb_eq_treeReturnProb_of_lt_girth hreg hD o hacyc hd_lt]

end MomentMatching

/-! ### 2. Weighted Schur Contraction on $\mathbb{T}_D$ and Chebyshev Evaluation Bound -/

section TreeSchurContraction

/-- Standard $\ell^2$ inner product on finitely supported real functions on
`RegularTreeVertex D`. -/
noncomputable def treeInner {D : ℕ} (f g : RegularTreeVertex D →₀ ℝ) : ℝ :=
  f.sum fun x a ↦ a * g x

/-- Definitional expansion of `treeInner`. -/
theorem treeInner_def {D : ℕ} (f g : RegularTreeVertex D →₀ ℝ) :
    treeInner f g = f.sum fun x a ↦ a * g x := by rfl

private lemma treeInner_eq_sum_of_subset {D : ℕ} (f g : RegularTreeVertex D →₀ ℝ)
    {s : Finset (RegularTreeVertex D)} (hs : f.support ⊆ s) :
    treeInner f g = ∑ x ∈ s, f x * g x := by
  rw [treeInner_def, Finsupp.sum]
  refine Finset.sum_subset hs fun x _ hx ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

/-- Symmetry of `treeInner`. -/
theorem treeInner_comm {D : ℕ} (f g : RegularTreeVertex D →₀ ℝ) :
    treeInner f g = treeInner g f := by
  rw [treeInner_eq_sum_of_subset f g Finset.subset_union_left,
    treeInner_eq_sum_of_subset g f Finset.subset_union_right]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm (f x) (g x)

@[simp, grind =]
theorem treeInner_zero_left {D : ℕ} (g : RegularTreeVertex D →₀ ℝ) : treeInner 0 g = 0 := by
  simp [treeInner_def]

@[simp, grind =]
theorem treeInner_zero_right {D : ℕ} (f : RegularTreeVertex D →₀ ℝ) : treeInner f 0 = 0 := by
  rw [treeInner_comm, treeInner_zero_left]

theorem treeInner_add_left {D : ℕ} (f₁ f₂ g : RegularTreeVertex D →₀ ℝ) :
    treeInner (f₁ + f₂) g = treeInner f₁ g + treeInner f₂ g :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem treeInner_add_right {D : ℕ} (f g₁ g₂ : RegularTreeVertex D →₀ ℝ) :
    treeInner f (g₁ + g₂) = treeInner f g₁ + treeInner f g₂ := by
  rw [treeInner_comm, treeInner_add_left, treeInner_comm g₁, treeInner_comm g₂]

theorem treeInner_smul_left {D : ℕ} (c : ℝ) (f g : RegularTreeVertex D →₀ ℝ) :
    treeInner (c • f) g = c * treeInner f g := by
  rw [treeInner_def, treeInner_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum,
    Finset.sum_subset Finsupp.support_smul]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

theorem treeInner_smul_right {D : ℕ} (c : ℝ) (f g : RegularTreeVertex D →₀ ℝ) :
    treeInner f (c • g) = c * treeInner f g := by
  rw [treeInner_comm, treeInner_smul_left, treeInner_comm]

theorem treeInner_sub_left {D : ℕ} (f₁ f₂ g : RegularTreeVertex D →₀ ℝ) :
    treeInner (f₁ - f₂) g = treeInner f₁ g - treeInner f₂ g := by
  rw [sub_eq_add_neg, show -f₂ = (-1 : ℝ) • f₂ by simp, treeInner_add_left, treeInner_smul_left]
  ring

theorem treeInner_sub_right {D : ℕ} (f g₁ g₂ : RegularTreeVertex D →₀ ℝ) :
    treeInner f (g₁ - g₂) = treeInner f g₁ - treeInner f g₂ := by
  rw [treeInner_comm, treeInner_sub_left, treeInner_comm g₁, treeInner_comm g₂]

@[simp, grind =]
theorem treeInner_single_left {D : ℕ} (x : RegularTreeVertex D) (a : ℝ)
    (g : RegularTreeVertex D →₀ ℝ) :
    treeInner (Finsupp.single x a) g = a * g x :=
  Finsupp.sum_single_index (zero_mul _)

/-- Nonnegativity of `treeInner f f`. -/
theorem treeInner_self_nonneg {D : ℕ} (f : RegularTreeVertex D →₀ ℝ) :
    0 ≤ treeInner f f :=
  Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (f x)

/-- Cauchy--Schwarz inequality for `treeInner`. -/
theorem sq_treeInner_le {D : ℕ} (f g : RegularTreeVertex D →₀ ℝ) :
    treeInner f g ^ 2 ≤ treeInner f f * treeInner g g := by
  let s := f.support ∪ g.support
  rw [treeInner_eq_sum_of_subset f g (s := s) Finset.subset_union_left,
    treeInner_eq_sum_of_subset f f (s := s) Finset.subset_union_left,
    treeInner_eq_sum_of_subset g g (s := s) Finset.subset_union_right]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq s (fun x ↦ f x) (fun x ↦ g x)

/-- Simple random walk transition operator $P_{\mathbb{T}_D}$ acting on finitely supported real
functions on `RegularTreeVertex D`. -/
noncomputable def treeWalkOp (D : ℕ) : Module.End ℝ (RegularTreeVertex D →₀ ℝ) :=
  Finsupp.lsum ℝ fun y ↦
    LinearMap.toSpanSingleton ℝ (RegularTreeVertex D →₀ ℝ)
      (∑ x ∈ (regularTreeGraph D).neighborFinset y, Finsupp.single x ((D : ℝ)⁻¹))

/-- Definitional expansion of `treeWalkOp`. -/
theorem treeWalkOp_def (D : ℕ) :
    treeWalkOp D =
      Finsupp.lsum ℝ fun y ↦
        LinearMap.toSpanSingleton ℝ (RegularTreeVertex D →₀ ℝ)
          (∑ x ∈ (regularTreeGraph D).neighborFinset y, Finsupp.single x ((D : ℝ)⁻¹)) := by rfl

/-- Pointwise evaluation formula `(treeWalkOp D g) x = D⁻¹ * ∑_{y ~ x} g y`. -/
@[simp, grind =]
theorem treeWalkOp_apply (D : ℕ) (g : RegularTreeVertex D →₀ ℝ) (x : RegularTreeVertex D) :
    treeWalkOp D g x = (D : ℝ)⁻¹ * ∑ y ∈ (regularTreeGraph D).neighborFinset x, g y := by
  classical
  rw [treeWalkOp_def, Finsupp.lsum_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [LinearMap.toSpanSingleton_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply']
  have hlhs :
      (∑ y ∈ g.support, g y * ∑ z ∈ (regularTreeGraph D).neighborFinset y,
        (Finsupp.single z (D : ℝ)⁻¹) x) =
      ∑ y ∈ g.support, if (regularTreeGraph D).Adj x y then (D : ℝ)⁻¹ * g y else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hmem : x ∈ (regularTreeGraph D).neighborFinset y
    · have hadj : (regularTreeGraph D).Adj x y :=
        ((regularTreeGraph D).mem_neighborFinset y x).mp hmem |>.symm
      simp [hmem, hadj, mul_comm]
    · have hnadj : ¬ (regularTreeGraph D).Adj x y := fun hadj ↦
        hmem (((regularTreeGraph D).mem_neighborFinset y x).mpr hadj.symm)
      simp [hmem, hnadj]
  rw [hlhs, Finset.mul_sum]
  let s := g.support ∪ (regularTreeGraph D).neighborFinset x
  have h1 :
      (∑ y ∈ g.support, if (regularTreeGraph D).Adj x y then (D : ℝ)⁻¹ * g y else 0) =
        ∑ y ∈ s, if (regularTreeGraph D).Adj x y then (D : ℝ)⁻¹ * g y else 0 := by
    refine Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hy, mul_zero, ite_self]
  have h2 :
      (∑ y ∈ (regularTreeGraph D).neighborFinset x, (D : ℝ)⁻¹ * g y) =
        ∑ y ∈ s, if (regularTreeGraph D).Adj x y then (D : ℝ)⁻¹ * g y else 0 := by
    rw [← Finset.sum_subset Finset.subset_union_right]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hadj : (regularTreeGraph D).Adj x y :=
        ((regularTreeGraph D).mem_neighborFinset x y).mp hy
      simp [hadj]
    · intro y _ hy
      have hnadj : ¬ (regularTreeGraph D).Adj x y := fun h ↦
        hy (((regularTreeGraph D).mem_neighborFinset x y).mpr h)
      simp [hnadj]
  exact h1.trans h2.symm

private lemma card_finsetWalkLength_zero_apply {D : ℕ} (u x : RegularTreeVertex D) :
    (((regularTreeGraph D).finsetWalkLength 0 u x).card : ℝ) = if x = u then 1 else 0 := by
  by_cases hux : u = x
  · subst hux
    have hcard : ((regularTreeGraph D).finsetWalkLength 0 u u).card = 1 :=
      Finset.card_eq_one.mpr ⟨.nil, by
        ext p; rw [Finset.mem_singleton, mem_finsetWalkLength_iff]
        cases p <;> simp⟩
    simp [hcard]
  · have hxu : x ≠ u := fun h ↦ hux h.symm
    have hcard : ((regularTreeGraph D).finsetWalkLength 0 u x).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        rw [mem_finsetWalkLength_iff] at hp
        cases p with
        | nil => exact hux rfl
        | cons _ _ => simp at hp)
    simp [hcard, hxu]

private lemma card_finsetWalkLength_succ {D : ℕ} (d : ℕ) (u x : RegularTreeVertex D) :
    ((regularTreeGraph D).finsetWalkLength (d + 1) u x).card =
      ∑ y ∈ (regularTreeGraph D).neighborFinset u,
        ((regularTreeGraph D).finsetWalkLength d y x).card := by
  let e : {p : (regularTreeGraph D).Walk u x // p.length = d + 1} ≃
      Σ y : (regularTreeGraph D).neighborFinset u,
        {q : (regularTreeGraph D).Walk y.1 x // q.length = d} :=
    { toFun := fun ⟨p, hp⟩ ↦ match p, hp with
        | .nil, hp => False.elim (by simp at hp)
        | @Walk.cons _ _ _ y _ hadj q, hp =>
          ⟨⟨y, ((regularTreeGraph D).mem_neighborFinset u y).mpr hadj⟩,
            ⟨q, Nat.succ.inj hp⟩⟩
      invFun := fun ⟨⟨y, hy⟩, ⟨q, hq⟩⟩ ↦
        ⟨Walk.cons (((regularTreeGraph D).mem_neighborFinset u y).mp hy) q,
          congrArg Nat.succ hq⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        cases p with
        | nil => simp at hp
        | cons _ _ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have h1 :
      ((regularTreeGraph D).finsetWalkLength (d + 1) u x).card =
        Fintype.card {p : (regularTreeGraph D).Walk u x // p.length = d + 1} := by
    rw [← card_set_walk_length_eq]
    exact Fintype.card_congr (Equiv.refl _)
  rw [h1, Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach]
  have hattach :
      (∑ y ∈ ((regularTreeGraph D).neighborFinset u).attach,
        Fintype.card {q : (regularTreeGraph D).Walk y.1 x // q.length = d}) =
      ∑ y ∈ (regularTreeGraph D).neighborFinset u,
        Fintype.card {q : (regularTreeGraph D).Walk y x // q.length = d} :=
    Finset.sum_attach ((regularTreeGraph D).neighborFinset u)
      (fun y ↦ Fintype.card {q : (regularTreeGraph D).Walk y x // q.length = d})
  rw [hattach]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← card_set_walk_length_eq]
  exact Fintype.card_congr (Equiv.refl _)

private lemma treeWalkOp_pow_single_apply (D d : ℕ) (u x : RegularTreeVertex D) :
    ((treeWalkOp D ^ d) (Finsupp.single x 1)) u =
      (((regularTreeGraph D).finsetWalkLength d u x).card : ℝ) / (D : ℝ) ^ d := by
  induction d generalizing u with
  | zero =>
    simp [Finsupp.single_apply, card_finsetWalkLength_zero_apply]
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp, treeWalkOp_apply, card_finsetWalkLength_succ,
      Nat.cast_sum]
    simp_rw [ih]
    rw [← Finset.sum_div, pow_succ', inv_mul_eq_div, div_div, mul_comm ((D : ℝ) ^ d) (D : ℝ)]

/-- Matrix element identity $\langle \delta_o, P_{\mathbb{T}_D}^d \delta_o \rangle = t_d$ for all
`D, d : ℕ`. -/
theorem treeInner_root_treeWalkOp_pow (D d : ℕ) :
    treeInner (Finsupp.single (regularTreeRoot D) 1)
        ((treeWalkOp D ^ d) (Finsupp.single (regularTreeRoot D) 1)) =
      treeReturnProb D d := by
  rw [treeInner_single_left, one_mul, treeWalkOp_pow_single_apply, treeReturnProb_def,
    treeReturnCount_def, treeReturnWalks_def]

/-- Operator-moment representation $\int P \, d\mu_{\mathbb{T}_D} = \langle \delta_o,
P(P_{\mathbb{T}_D}) \delta_o \rangle$. -/
theorem treePolyEval_eq_treeInner_aeval (D : ℕ) (P : ℝ[X]) :
    treePolyEval D P =
      treeInner (Finsupp.single (regularTreeRoot D) 1)
        ((Polynomial.aeval (treeWalkOp D) P) (Finsupp.single (regularTreeRoot D) 1)) := by
  let δ : RegularTreeVertex D →₀ ℝ := Finsupp.single (regularTreeRoot D) 1
  rw [treeInner_single_left, one_mul, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
    Polynomial.sum, LinearMap.sum_apply, Finset.sum_apply', treePolyEval_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← treeInner_root_treeWalkOp_pow D d,
    treeInner_single_left, one_mul]

/-- Symmetry of `treeWalkOp D` with respect to `treeInner`. -/
theorem treeInner_treeWalkOp_right (D : ℕ) (f g : RegularTreeVertex D →₀ ℝ) :
    treeInner f (treeWalkOp D g) = treeInner (treeWalkOp D f) g := by
  classical
  have hexpand : ∀ a b : RegularTreeVertex D →₀ ℝ,
      treeInner a (treeWalkOp D b) =
        (D : ℝ)⁻¹ * ∑ x ∈ a.support, ∑ y ∈ b.support,
          if (regularTreeGraph D).Adj x y then a x * b y else 0 := by
    intro a b
    rw [treeInner_def, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [treeWalkOp_apply, mul_left_comm (a x) (D : ℝ)⁻¹, Finset.mul_sum]
    congr 1
    let s := (regularTreeGraph D).neighborFinset x ∪ b.support
    have h1 :
        (∑ y ∈ (regularTreeGraph D).neighborFinset x, a x * b y) =
          ∑ y ∈ s, if (regularTreeGraph D).Adj x y then a x * b y else 0 := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hadj : (regularTreeGraph D).Adj x y :=
          ((regularTreeGraph D).mem_neighborFinset x y).mp hy
        simp [hadj]
      · intro y _ hy
        have hnadj : ¬ (regularTreeGraph D).Adj x y := fun h ↦
          hy (((regularTreeGraph D).mem_neighborFinset x y).mpr h)
        simp [hnadj]
    have h2 :
        (∑ y ∈ b.support, if (regularTreeGraph D).Adj x y then a x * b y else 0) =
          ∑ y ∈ s, if (regularTreeGraph D).Adj x y then a x * b y else 0 := by
      refine Finset.sum_subset Finset.subset_union_right fun y _ hy ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hy, mul_zero, ite_self]
    exact h1.trans h2.symm
  rw [hexpand f g, treeInner_comm (treeWalkOp D f) g, hexpand g f, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hadj : (regularTreeGraph D).Adj x y
  · simp [hadj, hadj.symm, mul_comm]
  · have hnadj' : ¬ (regularTreeGraph D).Adj y x := fun h ↦ hadj h.symm
    simp [hadj, hnadj']

private noncomputable def treeSchurWeight (D : ℕ) (x : RegularTreeVertex D) : ℝ :=
  (Real.sqrt ((D : ℝ) - 1) ^ vertexDepth x)⁻¹

private lemma treeSchurWeight_pos {D : ℕ} (hD : 3 ≤ D) (x : RegularTreeVertex D) :
    0 < treeSchurWeight D x := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hs : 0 < Real.sqrt ((D : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  exact inv_pos.mpr (pow_pos hs _)

private lemma sum_regularTreeGraph_succ_eq {k : ℕ} (f : RegularTreeBranch k → ℝ)
    (x : RegularTreeVertex (k + 1)) :
    (∑ y ∈ (regularTreeGraph (k + 1)).neighborFinset x, f y) =
      ∑ y ∈ (regularTreeBranchGraph k).neighborFinset (id x : RegularTreeBranch k), f y := by
  classical
  let x' : RegularTreeBranch k := x
  refine Finset.sum_bij (fun y _ ↦ (y : RegularTreeBranch k)) ?_ (fun _ _ _ _ h ↦ h) ?_
    (fun _ _ ↦ rfl)
  · intro y hy
    change y ∈ (regularTreeGraph (k + 1)).neighborFinset x at hy
    rw [mem_neighborFinset] at hy
    have hadj : (regularTreeBranchGraph k).Adj x' y := by
      change (regularTreeGraph (k + 1)).Adj x y at hy
      rwa [regularTreeGraph_succ] at hy
    exact (mem_neighborFinset (regularTreeBranchGraph k) x' y).mpr hadj
  · intro y hy
    refine ⟨y, ?_, rfl⟩
    have hy' : (regularTreeBranchGraph k).Adj x' y :=
      (mem_neighborFinset (regularTreeBranchGraph k) x' y).mp hy
    have hadj : (regularTreeGraph (k + 1)).Adj x y := by
      rwa [regularTreeGraph_succ]
    exact (mem_neighborFinset (regularTreeGraph (k + 1)) x y).mpr hadj

private lemma sum_neighborFinset_treeSchurWeight_le {D : ℕ} (hD : 3 ≤ D)
    (x : RegularTreeVertex D) :
    (∑ y ∈ (regularTreeGraph D).neighborFinset x, treeSchurWeight D y) ≤
      2 * Real.sqrt ((D : ℝ) - 1) * treeSchurWeight D x := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, D = k + 1 := ⟨D - 1, by omega⟩
  have hk2 : 2 ≤ k := by omega
  let s := Real.sqrt (((k + 1 : ℕ) : ℝ) - 1)
  have hs_sq : s ^ 2 = (k : ℝ) := by
    dsimp only [s]
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact Real.sq_sqrt (Nat.cast_nonneg k)
  have hs_pos : 0 < s := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    nlinarith [Real.sqrt_nonneg (((k + 1 : ℕ) : ℝ) - 1)]
  have hdeg_branch : ∀ u : RegularTreeBranch k, (regularTreeBranchGraph k).degree u = k + 1 := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    have hnb : (regularTreeBranchGraph k).neighborFinset u = regularTreeBranchNeighbors u := by
      ext v; rw [mem_neighborFinset, mem_regularTreeBranchNeighbors]
    rw [hnb, card_regularTreeBranchNeighbors]
  change (∑ y ∈ (regularTreeGraph (k + 1)).neighborFinset x, (s ^ vertexDepth (D := k + 1) y)⁻¹) ≤
    2 * s * (s ^ vertexDepth (D := k + 1) x)⁻¹
  have hrew :
      (∑ y ∈ (regularTreeGraph (k + 1)).neighborFinset x, (s ^ vertexDepth (D := k + 1) y)⁻¹) =
        ∑ y ∈ (regularTreeGraph (k + 1)).neighborFinset x,
          (s ^ (y : RegularTreeBranch k).depth)⁻¹ := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    let y' : RegularTreeBranch k := y
    have hvd : vertexDepth (D := k + 1) y = y'.depth := vertexDepth_succ y'
    rw [hvd]
  let x' : RegularTreeBranch k := x
  have hvd_x : vertexDepth (D := k + 1) x = x'.depth := vertexDepth_succ x'
  rw [hrew, hvd_x, sum_regularTreeGraph_succ_eq (fun y : RegularTreeBranch k ↦ (s ^ y.depth)⁻¹) x]
  change (∑ y ∈ (regularTreeBranchGraph k).neighborFinset x', (s ^ y.depth)⁻¹) ≤
    2 * s * (s ^ x'.depth)⁻¹
  cases x' with
  | base =>
    have hnb : ∀ y ∈ (regularTreeBranchGraph k).neighborFinset RegularTreeBranch.base,
        (s ^ y.depth)⁻¹ = s⁻¹ := by
      intro y hy
      rw [mem_neighborFinset] at hy
      rcases RegularTreeBranch.depth_adj_cases hy with ⟨_, hd⟩ | ⟨hpar, _⟩
      · rw [hd, RegularTreeBranch.depth_base, zero_add, pow_one]
      · simp at hpar
    rw [Finset.sum_congr rfl hnb, Finset.sum_const, card_neighborFinset_eq_degree,
      hdeg_branch, RegularTreeBranch.depth_base, pow_zero, inv_one,
      mul_one, nsmul_eq_mul, ← mul_le_mul_iff_right₀ hs_pos]
    have hcancel : ((k + 1 : ℕ) : ℝ) * s⁻¹ * s = (k : ℝ) + 1 := by
      field_simp [hs_pos.ne']
      push_cast; ring
    have hrhs : 2 * s * s = 2 * (k : ℝ) := by nlinarith [hs_sq]
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  | branch j l =>
    let p : RegularTreeBranch k := match l with | [] => .base | _ :: l' => .branch j l'
    have hxp : (RegularTreeBranch.branch j l).parent = some p := by cases l <;> rfl
    have hp_mem : p ∈ (regularTreeBranchGraph k).neighborFinset (.branch j l) := by
      rw [mem_neighborFinset, regularTreeBranchGraph_adj]
      exact Or.inr hxp
    have hdepth_x : (RegularTreeBranch.branch j l).depth = p.depth + 1 :=
      RegularTreeBranch.depth_of_parent_eq_some hxp
    rw [← Finset.add_sum_erase _ _ hp_mem]
    have hchild : ∀ y ∈ ((regularTreeBranchGraph k).neighborFinset (.branch j l)).erase p,
        (s ^ y.depth)⁻¹ = s⁻¹ * (s ^ (RegularTreeBranch.branch j l).depth)⁻¹ := by
      intro y hy
      obtain ⟨hne, hy_nb⟩ := Finset.mem_erase.mp hy
      rw [mem_neighborFinset] at hy_nb
      rcases RegularTreeBranch.depth_adj_cases hy_nb with ⟨_, hd⟩ | ⟨hpar, _⟩
      · rw [hd, pow_succ', mul_inv]
      · exfalso; exact hne (Option.some.inj (hpar.symm.trans hxp))
    have hcard_erase :
        (((regularTreeBranchGraph k).neighborFinset (.branch j l)).erase p).card = k := by
      rw [Finset.card_erase_of_mem hp_mem, card_neighborFinset_eq_degree, hdeg_branch,
        Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hchild, Finset.sum_const, hcard_erase, nsmul_eq_mul]
    simp only [hdepth_x, pow_succ', mul_inv]
    have h_eq :
        (s ^ p.depth)⁻¹ + (k : ℝ) * (s⁻¹ * (s⁻¹ * (s ^ p.depth)⁻¹)) =
          2 * s * (s⁻¹ * (s ^ p.depth)⁻¹) := by
      rw [← hs_sq]
      field_simp [hs_pos.ne']
      ring
    exact h_eq.le

/-- Weighted Schur $\ell^2$ contraction (`R-bridges.tex`, lines 370--373): for $3 \le D$,
$\|P_{\mathbb{T}_D} g\|_2^2 \le \rho^2 \|g\|_2^2$. -/
theorem treeInner_treeWalkOp_self_le {D : ℕ} (hD : 3 ≤ D)
    (g : RegularTreeVertex D →₀ ℝ) :
    treeInner (treeWalkOp D g) (treeWalkOp D g) ≤ rho D ^ 2 * treeInner g g := by
  classical
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < D := by linarith
  let s := Real.sqrt ((D : ℝ) - 1)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  let h := treeSchurWeight D
  have h_pos : ∀ z, 0 < h z := treeSchurWeight_pos hD
  let A := (treeWalkOp D g).support
  let B := g.support
  have hpoint : ∀ x : RegularTreeVertex D,
      (treeWalkOp D g x) ^ 2 ≤
        ((D : ℝ)⁻¹ ^ 2 * (2 * s * h x)) *
          ∑ y ∈ B, if (regularTreeGraph D).Adj x y then g y ^ 2 / h y else 0 := by
    intro x
    rw [treeWalkOp_apply, mul_pow]
    have hcs :
        (∑ y ∈ (regularTreeGraph D).neighborFinset x, g y) ^ 2 ≤
          (∑ y ∈ (regularTreeGraph D).neighborFinset x, h y) *
            ∑ y ∈ (regularTreeGraph D).neighborFinset x, g y ^ 2 / h y := by
      have hrewrite :
          (∑ y ∈ (regularTreeGraph D).neighborFinset x, g y) =
            ∑ y ∈ (regularTreeGraph D).neighborFinset x,
              Real.sqrt (h y) * (g y / Real.sqrt (h y)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsq_pos : 0 < Real.sqrt (h y) := Real.sqrt_pos.mpr (h_pos y)
        exact (mul_div_cancel₀ (g y) hsq_pos.ne').symm
      rw [hrewrite]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (h_pos y).le
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [div_pow, Real.sq_sqrt (h_pos y).le]
    have hsum_B :
        (∑ y ∈ (regularTreeGraph D).neighborFinset x, g y ^ 2 / h y) =
          ∑ y ∈ B, if (regularTreeGraph D).Adj x y then g y ^ 2 / h y else 0 := by
      let U := (regularTreeGraph D).neighborFinset x ∪ B
      have h1 :
          (∑ y ∈ (regularTreeGraph D).neighborFinset x, g y ^ 2 / h y) =
            ∑ y ∈ U, if (regularTreeGraph D).Adj x y then g y ^ 2 / h y else 0 := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hadj : (regularTreeGraph D).Adj x y :=
            ((regularTreeGraph D).mem_neighborFinset x y).mp hy
          simp [hadj]
        · intro y _ hy
          have hnadj : ¬ (regularTreeGraph D).Adj x y := fun hadj ↦
            hy (((regularTreeGraph D).mem_neighborFinset x y).mpr hadj)
          simp [hnadj]
      have h2 :
          (∑ y ∈ B, if (regularTreeGraph D).Adj x y then g y ^ 2 / h y else 0) =
            ∑ y ∈ U, if (regularTreeGraph D).Adj x y then g y ^ 2 / h y else 0 := by
        refine Finset.sum_subset Finset.subset_union_right fun y _ hy ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hy]; simp
      exact h1.trans h2.symm
    have hnonneg_B : 0 ≤ ∑ y ∈ (regularTreeGraph D).neighborFinset x, g y ^ 2 / h y :=
      Finset.sum_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (h_pos y).le
    have hstep := mul_le_mul_of_nonneg_right (sum_neighborFinset_treeSchurWeight_le hD x) hnonneg_B
    rw [hsum_B] at hcs hstep
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcs.trans hstep) (sq_nonneg _)
  have hinner_lhs :
      treeInner (treeWalkOp D g) (treeWalkOp D g) = ∑ x ∈ A, (treeWalkOp D g x) ^ 2 := by
    rw [treeInner_def, Finsupp.sum]
    exact Finset.sum_congr rfl fun x _ ↦ (sq _).symm
  rw [hinner_lhs]
  calc
    (∑ x ∈ A, (treeWalkOp D g x) ^ 2)
        ≤ ∑ x ∈ A, ((D : ℝ)⁻¹ ^ 2 * (2 * s * h x)) *
            ∑ y ∈ B, if (regularTreeGraph D).Adj x y then g y ^ 2 / h y else 0 :=
          Finset.sum_le_sum fun x _ ↦ hpoint x
    _ = (D : ℝ)⁻¹ ^ 2 * (2 * s) *
          ∑ y ∈ B, (g y ^ 2 / h y) *
            ∑ x ∈ A, if (regularTreeGraph D).Adj x y then h x else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> ring
    _ ≤ (D : ℝ)⁻¹ ^ 2 * (2 * s) * ∑ y ∈ B, (g y ^ 2 / h y) * (2 * s * h y) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (h_pos y).le)
          have hsub :
              (∑ x ∈ A, if (regularTreeGraph D).Adj x y then h x else 0) ≤
                ∑ x ∈ (regularTreeGraph D).neighborFinset y, h x := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ (h_pos x).le
            exact ((regularTreeGraph D).mem_neighborFinset y x).mpr (Finset.mem_filter.mp hx).2.symm
          exact hsub.trans (sum_neighborFinset_treeSchurWeight_le hD y)
    _ = rho D ^ 2 * treeInner g g := by
          have hinner_rhs : treeInner g g = ∑ y ∈ B, g y ^ 2 := by
            rw [treeInner_def, Finsupp.sum]
            exact Finset.sum_congr rfl fun y _ ↦ (sq _).symm
          have hsimp : ∀ y ∈ B, (g y ^ 2 / h y) * (2 * s * h y) = 2 * s * g y ^ 2 := fun y _ ↦ by
            have hy_ne : h y ≠ 0 := (h_pos y).ne'
            field_simp [hy_ne]
          rw [Finset.sum_congr rfl hsimp, ← Finset.mul_sum, hinner_rhs, rho_def]
          field_simp [hD_pos.ne']
          ring

private lemma treeInner_smul_treeWalkOp_self_le {D : ℕ} (hD : 3 ≤ D)
    (g : RegularTreeVertex D →₀ ℝ) :
    treeInner (((rho D)⁻¹ • treeWalkOp D) g) (((rho D)⁻¹ • treeWalkOp D) g) ≤ treeInner g g := by
  have hρ : 0 < rho D := rho_pos hD
  rw [LinearMap.smul_apply, treeInner_smul_left, treeInner_smul_right]
  have hbound := treeInner_treeWalkOp_self_le hD g
  calc
    (rho D)⁻¹ * ((rho D)⁻¹ * treeInner (treeWalkOp D g) (treeWalkOp D g))
        ≤ (rho D)⁻¹ * ((rho D)⁻¹ * (rho D ^ 2 * treeInner g g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hρ.le))
            (inv_nonneg.mpr hρ.le)
    _ = treeInner g g := by field_simp [hρ.ne']

private lemma treeInner_aeval_comm {D : ℕ} (c : ℝ) (P : ℝ[X])
    (f g : RegularTreeVertex D →₀ ℝ) :
    treeInner f ((Polynomial.aeval (c • treeWalkOp D) P) g) =
      treeInner ((Polynomial.aeval (c • treeWalkOp D) P) f) g := by
  let A : Module.End ℝ (RegularTreeVertex D →₀ ℝ) := c • treeWalkOp D
  have hA_symm : ∀ a b : RegularTreeVertex D →₀ ℝ, treeInner a (A b) = treeInner (A a) b := by
    intro a b
    dsimp only [A]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, treeInner_smul_right, treeInner_smul_left,
      treeInner_treeWalkOp_right]
  have hpow : ∀ k : ℕ, ∀ a b : RegularTreeVertex D →₀ ℝ,
      treeInner a ((A ^ k) b) = treeInner ((A ^ k) a) b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b
      rw [pow_succ', mul_apply_eq_comp, hA_symm, ih, ← mul_apply_eq_comp, ← pow_succ']
      rw [← pow_succ, pow_succ']
  change treeInner f ((Polynomial.aeval A P) g) = treeInner ((Polynomial.aeval A P) f) g
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  induction P.support using Finset.induction_on with
  | empty => simp
  | insert d s hd ih =>
    rw [Finset.sum_insert hd, Finset.sum_insert hd, treeInner_add_right, treeInner_add_left, ih]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self,
      treeInner_smul_right, treeInner_smul_left, hpow d f g]

private lemma chebyshev_pell_identity (j : ℤ) :
    Chebyshev.T ℝ j * Chebyshev.T ℝ j +
      Chebyshev.U ℝ (j - 1) * Chebyshev.U ℝ (j - 1) -
      (X * Chebyshev.U ℝ (j - 1)) * (X * Chebyshev.U ℝ (j - 1)) = 1 := by
  have hS := congrArg (fun Q : ℝ[X] ↦ Q.comp (2 * X)) (Chebyshev.S_sq_add_S_sq (R := ℝ) (j - 1))
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp, Chebyshev.S_comp_two_mul_X, sub_add_cancel] at hS
  have hT : Chebyshev.T ℝ j = Chebyshev.U ℝ j - X * Chebyshev.U ℝ (j - 1) :=
    Chebyshev.T_eq_U_sub_X_mul_U (R := ℝ) j
  rw [hT]
  linear_combination hS

/-- Spectral norm bound $t_r \le \rho^r$ for all `r : ℕ` on `regularTreeGraph D` ($3 \le D$). -/
theorem treeReturnProb_le_rho_pow {D : ℕ} (hD : 3 ≤ D) (r : ℕ) :
    treeReturnProb D r ≤ rho D ^ r := by
  have hρ : 0 < rho D := rho_pos hD
  let B_op := (rho D)⁻¹ • treeWalkOp D
  let δ : RegularTreeVertex D →₀ ℝ := Finsupp.single (regularTreeRoot D) 1
  have hcontr : ∀ k : ℕ, treeInner ((B_op ^ k) δ) ((B_op ^ k) δ) ≤ treeInner δ δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (treeInner_smul_treeWalkOp_self_le hD _).trans ih
  have hδ1 : treeInner δ δ = 1 := by simp [δ]
  have hcs := sq_treeInner_le δ ((B_op ^ r) δ)
  have hsq_le : treeInner δ ((B_op ^ r) δ) ^ 2 ≤ 1 := by
    nlinarith [hcontr r, hδ1]
  have hle1 : treeInner δ ((B_op ^ r) δ) ≤ 1 := by
    nlinarith [sq_nonneg (treeInner δ ((B_op ^ r) δ) - 1)]
  have heval : treeInner δ ((B_op ^ r) δ) = (rho D)⁻¹ ^ r * treeReturnProb D r := by
    dsimp only [B_op]
    rw [smul_pow, LinearMap.smul_apply, treeInner_smul_right, treeInner_root_treeWalkOp_pow]
  rw [heval, inv_pow, inv_mul_le_iff₀ (pow_pos hρ r), mul_one] at hle1
  exact hle1

/-- Chebyshev evaluation bound on $\mathbb{T}_D$: for $3 \le D$ and every $j \in \mathbb{Z}$,
$|\int T_j(\lambda / \rho) \, d\mu_{\mathbb{T}_D}(\lambda)| \le 1$. -/
theorem abs_treePolyEval_chebyshev_T_comp_le_one {D : ℕ} (hD : 3 ≤ D) (j : ℤ) :
    |treePolyEval D ((Chebyshev.T ℝ j).comp (Polynomial.C (rho D)⁻¹ * X))| ≤ 1 := by
  let B_op : Module.End ℝ (RegularTreeVertex D →₀ ℝ) := (rho D)⁻¹ • treeWalkOp D
  let δ : RegularTreeVertex D →₀ ℝ := Finsupp.single (regularTreeRoot D) 1
  have hB_eq : Polynomial.aeval (treeWalkOp D) (Polynomial.C (rho D)⁻¹ * X) = B_op := by
    simp [B_op, Algebra.algebraMap_eq_smul_one]
  let u := (Polynomial.aeval B_op (Chebyshev.T ℝ j)) δ
  let v := (Polynomial.aeval B_op (Chebyshev.U ℝ (j - 1))) δ
  have hpell := congrArg (fun Q : ℝ[X] ↦ treeInner δ ((Polynomial.aeval B_op Q) δ))
    (chebyshev_pell_identity j)
  simp only [map_sub, map_add, map_mul, map_one, Polynomial.aeval_X, LinearMap.sub_apply,
    LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self, treeInner_sub_right,
    treeInner_add_right] at hpell
  have hu :
      treeInner δ ((Polynomial.aeval B_op (Chebyshev.T ℝ j))
        ((Polynomial.aeval B_op (Chebyshev.T ℝ j)) δ)) = treeInner u u :=
    treeInner_aeval_comm (rho D)⁻¹ (Chebyshev.T ℝ j) δ u
  have hv :
      treeInner δ ((Polynomial.aeval B_op (Chebyshev.U ℝ (j - 1)))
        ((Polynomial.aeval B_op (Chebyshev.U ℝ (j - 1))) δ)) = treeInner v v :=
    treeInner_aeval_comm (rho D)⁻¹ (Chebyshev.U ℝ (j - 1)) δ v
  have hBv :
      treeInner δ (B_op ((Polynomial.aeval B_op (Chebyshev.U ℝ (j - 1)))
        (B_op ((Polynomial.aeval B_op (Chebyshev.U ℝ (j - 1))) δ)))) =
        treeInner (B_op v) (B_op v) := by
    have hcomm :
        B_op ((Polynomial.aeval B_op (Chebyshev.U ℝ (j - 1))) (B_op v)) =
          (Polynomial.aeval B_op (X * Chebyshev.U ℝ (j - 1))) (B_op v) := by
      simp
    change treeInner δ (B_op ((Polynomial.aeval B_op (Chebyshev.U ℝ (j - 1))) (B_op v))) =
      treeInner (B_op v) (B_op v)
    rw [hcomm, treeInner_aeval_comm (rho D)⁻¹ (X * Chebyshev.U ℝ (j - 1)) δ (B_op v)]
    dsimp only [B_op, v]
    simp
  have hδ1 : treeInner δ δ = 1 := by simp [δ]
  rw [hu, hv, hBv, hδ1] at hpell
  have hBv_le : treeInner (B_op v) (B_op v) ≤ treeInner v v :=
    treeInner_smul_treeWalkOp_self_le hD v
  have hu_le : treeInner u u ≤ 1 := by linarith
  have hcs : treeInner δ u ^ 2 ≤ 1 := by
    have h1 := sq_treeInner_le δ u
    rw [hδ1, one_mul] at h1
    exact h1.trans hu_le
  have habs : |treeInner δ u| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact hcs
  have heval :
      treePolyEval D ((Chebyshev.T ℝ j).comp (Polynomial.C (rho D)⁻¹ * X)) = treeInner δ u := by
    rw [treePolyEval_eq_treeInner_aeval, Polynomial.aeval_comp, hB_eq]
  rwa [heval]

/-- Natural-index specialization of `abs_treePolyEval_chebyshev_T_comp_le_one`. -/
theorem abs_treePolyEval_chebyshev_T_natCast_comp_le_one {D : ℕ} (hD : 3 ≤ D) (j : ℕ) :
    |treePolyEval D ((Chebyshev.T ℝ j).comp (Polynomial.C (rho D)⁻¹ * X))| ≤ 1 :=
  abs_treePolyEval_chebyshev_T_comp_le_one hD j

end TreeSchurContraction

/-! ### 3. Truncated Rademacher--Chebyshev Approximation and Lemma `lem:approx` -/

section ChebyshevApproximation

/-- Signed Rademacher sum $S_r(\varepsilon) = \sum_{i=0}^{r-1} (\pm 1) \in \mathbb{Z}$ of a Boolean
sign vector `ε : Fin r → Bool`. -/
def signSum {r : ℕ} (ε : Fin r → Bool) : ℤ :=
  ∑ i : Fin r, if ε i then 1 else -1

/-- Definitional expansion of `signSum`. -/
theorem signSum_def {r : ℕ} (ε : Fin r → Bool) :
    signSum ε = ∑ i : Fin r, if ε i then 1 else -1 := by rfl

private lemma signSum_cons {r : ℕ} (b : Bool) (ε : Fin r → Bool) :
    signSum (Fin.cons b ε) = (if b then 1 else -1) + signSum ε := by
  rw [signSum_def, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rfl

private lemma signSum_negVec {r : ℕ} (ε : Fin r → Bool) :
    signSum (fun i ↦ !ε i) = -signSum ε := by
  rw [signSum_def, signSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases ε i <;> simp

/-- Truncated Rademacher--Chebyshev polynomial
$Q_{r,K}(X) = 2^{-r} \sum_{\varepsilon \in \{0,1\}^r} \mathbf{1}_{|S_r(\varepsilon)| \le K}
T_{|S_r(\varepsilon)|}(X)$ (`R-bridges.tex`, line 417). -/
noncomputable def chebTruncPoly (r K : ℕ) : ℝ[X] :=
  (2 : ℝ)⁻¹ ^ r • ∑ ε : Fin r → Bool,
    if (signSum ε).natAbs ≤ K then Chebyshev.T ℝ (signSum ε).natAbs else 0

/-- Definitional expansion of `chebTruncPoly`. -/
theorem chebTruncPoly_def (r K : ℕ) :
    chebTruncPoly r K =
      (2 : ℝ)⁻¹ ^ r • ∑ ε : Fin r → Bool,
        if (signSum ε).natAbs ≤ K then Chebyshev.T ℝ (signSum ε).natAbs else 0 := by rfl

/-- The polynomial `chebTruncPoly r K` has degree at most `K`. -/
theorem natDegree_chebTruncPoly_le (r K : ℕ) : (chebTruncPoly r K).natDegree ≤ K := by
  rw [chebTruncPoly_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le K, fun ε _ ↦ ?_⟩
  dsimp only [Function.comp_def]
  split_ifs with hle
  · rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact hle
  · simp

private lemma sum_pi_fin_succ {M : Type*} [AddCommMonoid M] (r : ℕ)
    (f : (Fin (r + 1) → Bool) → M) :
    (∑ ε : Fin (r + 1) → Bool, f ε) =
      ∑ ε : Fin r → Bool, (f (Fin.cons true ε) + f (Fin.cons false ε)) := by
  let e : Bool × (Fin r → Bool) ≃ (Fin (r + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun g ↦ (g 0, Fin.tail g)
      left_inv := fun ⟨b, ε⟩ ↦ by ext <;> simp
      right_inv := fun g ↦ Fin.cons_self_tail g }
  rw [← e.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Fintype.sum_bool]
  rfl

private lemma X_pow_eq_avg_chebyshev_T (r : ℕ) :
    (X ^ r : ℝ[X]) = (2 : ℝ)⁻¹ ^ r • ∑ ε : Fin r → Bool, Chebyshev.T ℝ (signSum ε) := by
  induction r with
  | zero =>
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)).card = 1 := by simp
    simp [signSum_def, Chebyshev.T_zero]
  | succ r ih =>
    rw [sum_pi_fin_succ]
    have hstep : ∀ ε : Fin r → Bool,
        Chebyshev.T ℝ (signSum (Fin.cons true ε)) + Chebyshev.T ℝ (signSum (Fin.cons false ε)) =
          2 * Chebyshev.T ℝ (signSum ε) * X := fun ε ↦ by
      rw [signSum_cons, signSum_cons]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [show (1 : ℤ) + signSum ε = signSum ε + 1 by ring,
        show (-1 : ℤ) + signSum ε = signSum ε - 1 by ring,
        ← Chebyshev.T_mul_T (R := ℝ) (signSum ε) 1, Chebyshev.T_one]
    simp_rw [hstep, ← Finset.sum_mul]
    have h2 :
        (2 : ℝ)⁻¹ ^ (r + 1) • ((∑ ε : Fin r → Bool, 2 * Chebyshev.T ℝ (signSum ε)) * X) =
          ((2 : ℝ)⁻¹ ^ r • ∑ ε : Fin r → Bool, Chebyshev.T ℝ (signSum ε)) * X := by
      simp_rw [show ∀ ε : Fin r → Bool,
        (2 : ℝ[X]) * Chebyshev.T ℝ (signSum ε) = (2 : ℝ) • Chebyshev.T ℝ (signSum ε)
        from fun _ ↦ by ext; simp [two_mul], ← Finset.smul_sum, smul_mul_assoc, smul_smul]
      congr 2
      rw [pow_succ]
      ring
    rw [h2, ← ih, pow_succ]

private lemma X_pow_sub_chebTruncPoly_eq (r K : ℕ) :
    (X ^ r : ℝ[X]) - chebTruncPoly r K =
      (2 : ℝ)⁻¹ ^ r • ∑ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs),
        Chebyshev.T ℝ (signSum ε) := by
  rw [X_pow_eq_avg_chebyshev_T r, chebTruncPoly_def, ← smul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  by_cases hle : (signSum ε).natAbs ≤ K
  · have hnlt : ¬ (K < (signSum ε).natAbs) := not_lt_of_ge hle
    simp only [hle, ↓reduceIte, hnlt, Int.natCast_natAbs]
    rcases le_or_gt 0 (signSum ε) with hs | hs
    · simp [abs_of_nonneg hs]
    · simp [abs_of_neg hs, Chebyshev.T_neg]
  · have hlt : K < (signSum ε).natAbs := lt_of_not_ge hle
    simp [hle, hlt]

private lemma avg_exp_signSum_eq_cosh_pow (r : ℕ) (t : ℝ) :
    (2 : ℝ)⁻¹ ^ r * (∑ ε : Fin r → Bool, Real.exp (t * (signSum ε : ℝ))) = Real.cosh t ^ r := by
  induction r with
  | zero => simp [signSum_def]
  | succ r ih =>
    rw [sum_pi_fin_succ]
    have hstep : ∀ ε : Fin r → Bool,
        Real.exp (t * (signSum (Fin.cons true ε) : ℝ)) +
            Real.exp (t * (signSum (Fin.cons false ε) : ℝ)) =
          2 * Real.cosh t * Real.exp (t * (signSum ε : ℝ)) := fun ε ↦ by
      rw [signSum_cons, signSum_cons]
      simp only [↓reduceIte, Bool.false_eq_true, Int.cast_add, Int.cast_one, Int.cast_neg]
      rw [mul_add, mul_add, Real.exp_add, Real.exp_add, mul_one, mul_neg_one, Real.cosh_eq]
      ring
    simp_rw [hstep, ← Finset.mul_sum]
    calc
      (2 : ℝ)⁻¹ ^ (r + 1) * (2 * Real.cosh t * ∑ ε : Fin r → Bool, Real.exp (t * (signSum ε : ℝ)))
          = Real.cosh t *
              ((2 : ℝ)⁻¹ ^ r * ∑ ε : Fin r → Bool, Real.exp (t * (signSum ε : ℝ))) := by
            rw [pow_succ]; ring
      _ = Real.cosh t ^ (r + 1) := by rw [ih, pow_succ']

private lemma rademacher_tail_prob_le {r K : ℕ} (hr : 1 ≤ r) :
    (2 : ℝ)⁻¹ ^ r *
        ((Finset.univ.filter fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs).card : ℝ) ≤
      2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let posSet := Finset.univ.filter fun ε : Fin r → Bool ↦ (K : ℤ) < signSum ε
  let negSet := Finset.univ.filter fun ε : Fin r → Bool ↦ signSum ε < -(K : ℤ)
  have hpos_bound :
      (2 : ℝ)⁻¹ ^ r * (posSet.card : ℝ) ≤ Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) := by
    let t : ℝ := (K : ℝ) / (r : ℝ)
    have ht_nonneg : 0 ≤ t := div_nonneg (Nat.cast_nonneg K) hr_pos.le
    have hmarkov :
        (posSet.card : ℝ) * Real.exp (t * (K : ℝ)) ≤
          ∑ ε : Fin r → Bool, Real.exp (t * (signSum ε : ℝ)) := by
      calc
        (posSet.card : ℝ) * Real.exp (t * (K : ℝ))
            = ∑ _ε ∈ posSet, Real.exp (t * (K : ℝ)) := by simp
        _ ≤ ∑ ε ∈ posSet, Real.exp (t * (signSum ε : ℝ)) := by
              refine Finset.sum_le_sum fun ε hε ↦ Real.exp_le_exp.mpr ?_
              have hlt : (K : ℝ) ≤ (signSum ε : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp hε).2.le
              exact mul_le_mul_of_nonneg_left hlt ht_nonneg
        _ ≤ ∑ ε : Fin r → Bool, Real.exp (t * (signSum ε : ℝ)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hcosh :
        Real.cosh t ^ r ≤ Real.exp ((r : ℝ) * (t ^ 2 / 2)) := by
      calc
        Real.cosh t ^ r ≤ Real.exp (t ^ 2 / 2) ^ r :=
          pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) r
        _ = Real.exp ((r : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul (t ^ 2 / 2) r).symm
    have hcomb :
        (2 : ℝ)⁻¹ ^ r * (posSet.card : ℝ) * Real.exp (t * (K : ℝ)) ≤
          Real.exp ((r : ℝ) * (t ^ 2 / 2)) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hmarkov (by positivity)).trans
        ((avg_exp_signSum_eq_cosh_pow r t).trans_le hcosh)
    rw [le_iff_lt_or_eq] at hcomb
    have hdiv :
        (2 : ℝ)⁻¹ ^ r * (posSet.card : ℝ) ≤
          Real.exp ((r : ℝ) * (t ^ 2 / 2) - t * (K : ℝ)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      exact hcomb.elim le_of_lt le_of_eq
    refine hdiv.trans_eq ?_
    congr 1
    dsimp only [t]
    field_simp [hr_pos.ne']
    ring
  have hneg_card : negSet.card = posSet.card := by
    refine Finset.card_bij (fun ε _ ↦ fun i ↦ !ε i)
      (fun ε hε ↦ by
        simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
        rw [signSum_negVec]; omega)
      (fun ε₁ _ ε₂ _ h ↦ by
        funext i
        simpa using congrArg Bool.not (congrFun h i))
      (fun ε hε ↦ ⟨fun i ↦ !ε i, by
        simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
        rw [signSum_negVec]; omega, by funext i; simp⟩)
  have hsub :
      (Finset.univ.filter fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs) ⊆ posSet ∪ negSet := by
    intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, posSet, negSet,
      Finset.mem_union] at hε ⊢
    omega
  have hcard_le :
      ((Finset.univ.filter fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs).card : ℝ) ≤
        2 * (posSet.card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le posSet negSet)
    rw [hneg_card, ← two_mul] at h1
    exact_mod_cast h1
  calc
    (2 : ℝ)⁻¹ ^ r * ((Finset.univ.filter fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs).card : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ r * (2 * (posSet.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ = 2 * ((2 : ℝ)⁻¹ ^ r * (posSet.card : ℝ)) := by ring
    _ ≤ 2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hpos_bound two_pos.le

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

/-- Equation `\eqref{eq:cheberror}`: uniform Chebyshev truncation error bound on $[-1, 1]$,
$|x^r - Q_{r,K}(x)| \le 2 e^{-K^2 / (2r)}$ for every $1 \le r$ and $|x| \le 1$. -/
theorem abs_pow_sub_eval_chebTruncPoly_le {r K : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : |x| ≤ 1) :
    |x ^ r - (chebTruncPoly r K).eval x| ≤ 2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) := by
  have heval :
      x ^ r - (chebTruncPoly r K).eval x = ((X ^ r : ℝ[X]) - chebTruncPoly r K).eval x := by
    simp
  rw [heval, X_pow_sub_chebTruncPoly_eq, Polynomial.eval_smul, eval_finset_sum_poly,
    smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ r)]
  calc
    (2 : ℝ)⁻¹ ^ r *
        |∑ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs),
          (Chebyshev.T ℝ (signSum ε)).eval x|
        ≤ (2 : ℝ)⁻¹ ^ r *
            ∑ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs),
              |(Chebyshev.T ℝ (signSum ε)).eval x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ r *
          ∑ _ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs), (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
          exact Chebyshev.abs_eval_T_real_le_one (signSum ε) hx
    _ = (2 : ℝ)⁻¹ ^ r *
          ((Finset.univ.filter fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs).card : ℝ) := by simp
    _ ≤ 2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) := rademacher_tail_prob_le hr

/-- Hyperbolic Chebyshev growth bound (`R-bridges.tex`, lines 425--429): for any $|y| \ge 1$,
$|Q_{r,K}(y)| \le \exp(\mathrm{arcosh}(|y|) K)$. -/
theorem abs_eval_chebTruncPoly_le_exp_arcosh {y : ℝ} (hy : 1 ≤ |y|) (r K : ℕ) :
    |(chebTruncPoly r K).eval y| ≤ Real.exp (Real.arcosh |y| * (K : ℝ)) := by
  let κ := Real.arcosh |y|
  have hκ_nonneg : 0 ≤ κ := Real.arcosh_nonneg hy
  have hcosh_κ : Real.cosh κ = |y| := Real.cosh_arcosh hy
  have hT_le : ∀ j : ℕ, j ≤ K → |(Chebyshev.T ℝ j).eval y| ≤ Real.exp (κ * (K : ℝ)) := by
    intro j hj
    have habs_eq : |(Chebyshev.T ℝ j).eval y| = |(Chebyshev.T ℝ j).eval (|y|)| := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0]
      · rw [abs_of_neg hy0, Chebyshev.T_eval_neg, abs_mul]
        have hpow : |((j : ℤ).negOnePow : ℝ)| = 1 := by
          rw [Int.coe_negOnePow ℝ, abs_pow, abs_neg, abs_one, one_pow]
        rw [hpow, one_mul]
    rw [habs_eq, ← hcosh_κ, Chebyshev.T_real_cosh, Int.cast_natCast,
      abs_of_pos (Real.cosh_pos ((j : ℝ) * κ)), Real.cosh_eq]
    have hneg_le : Real.exp (-((j : ℝ) * κ)) ≤ Real.exp ((j : ℝ) * κ) := by
      refine Real.exp_le_exp.mpr ?_
      have hjκ : 0 ≤ (j : ℝ) * κ := mul_nonneg (Nat.cast_nonneg j) hκ_nonneg
      linarith
    have hjK : (j : ℝ) * κ ≤ κ * (K : ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hκ_nonneg
    calc
      (Real.exp ((j : ℝ) * κ) + Real.exp (-((j : ℝ) * κ))) / 2
          ≤ Real.exp ((j : ℝ) * κ) := by linarith
      _ ≤ Real.exp (κ * (K : ℝ)) := Real.exp_le_exp.mpr hjK
  rw [chebTruncPoly_def, Polynomial.eval_smul, eval_finset_sum_poly, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ r)]
  calc
    (2 : ℝ)⁻¹ ^ r *
        |∑ ε : Fin r → Bool,
          (if (signSum ε).natAbs ≤ K then Chebyshev.T ℝ (signSum ε).natAbs else 0).eval y|
        ≤ (2 : ℝ)⁻¹ ^ r *
            ∑ ε : Fin r → Bool,
              |(if (signSum ε).natAbs ≤ K then Chebyshev.T ℝ (signSum ε).natAbs else 0).eval y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ r * ∑ _ε : Fin r → Bool, Real.exp (κ * (K : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
          split_ifs with hle
          · exact hT_le _ hle
          · simp [(Real.exp_pos _).le]
    _ = Real.exp (κ * (K : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero r two_ne_zero), one_mul]

/-- Equation `\eqref{eq:chebtrace}`: quantitative polynomial-approximation trace bound on
$u_N(r) - \sigma_N(r) - t_r$ for any $K < g_N$ and $1 \le r$ on a vertex-transitive $D$-regular
Ramanujan graph ($3 \le D$). -/
theorem abs_returnProb_sub_trivialSpectralTerm_sub_treeReturnProb_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : ℕ} (hR : IsRamanujan G D) (hvt : G.IsVertexTransitive)
    (hD : 3 ≤ D) (o : V) {r K : ℕ} (hr : 1 ≤ r) (hK : K < G.girth) :
    |returnProb G o r - trivialSpectralTerm G r - treeReturnProb D r| ≤
      rho D ^ r *
        (4 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) +
          2 * Real.exp (Real.arcosh (rho D)⁻¹ * (K : ℝ)) / (Fintype.card V : ℝ)) := by
  classical
  have : Nonempty V := ⟨o⟩
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_pos : 0 < rho D := rho_pos hD
  have hρ_lt_one : rho D < 1 := rho_lt_one hD
  let ρ := rho D
  let Q := chebTruncPoly r K
  let Llin : ℝ[X] := Polynomial.C ρ⁻¹ * X
  let P := Q.comp Llin
  have hdeg_Llin : Llin.natDegree ≤ 1 := by
    dsimp only [Llin]
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  have hdeg_P : P.natDegree < G.girth := by
    calc
      P.natDegree ≤ Q.natDegree * Llin.natDegree := Polynomial.natDegree_comp_le
      _ ≤ K * 1 := Nat.mul_le_mul (natDegree_chebTruncPoly_le r K) hdeg_Llin
      _ = K := Nat.mul_one K
      _ < G.girth := hK
  have hmatch := sum_eval_normAdjEigenvalue_div_eq_treePolyEval (hR.not_isAcyclic hD) hvt
    hR.isRegularOfDegree (by omega) hdeg_P
  have hP_eval : ∀ μ : ℝ, P.eval μ = Q.eval (ρ⁻¹ * μ) := fun μ ↦ by
    simp [P, Llin, Polynomial.eval_comp]
  simp_rw [hP_eval] at hmatch
  rw [sum_split_eigIndices G, add_div] at hmatch
  have hX_comp : ((X ^ r : ℝ[X]).comp Llin) = ρ⁻¹ ^ r • (X ^ r : ℝ[X]) := by
    simp only [Llin, Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow]
    ext d; simp [Polynomial.coeff_C_mul]
  have ht_eq : treeReturnProb D r = ρ ^ r * treePolyEval D ((X ^ r : ℝ[X]).comp Llin) := by
    rw [hX_comp, treePolyEval_smul, treePolyEval_X_pow, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hρ_pos.ne', one_pow, one_mul]
  have hu_eq :
      returnProb G o r - trivialSpectralTerm G r =
        ρ ^ r *
          ((∑ i ∈ nontrivialEigIndices G, (ρ⁻¹ * G.normAdjEigenvalue i) ^ r) /
            (Fintype.card V : ℝ)) := by
    rw [returnProb_sub_trivialSpectralTerm_eq hR hvt hD o r, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow, one_mul]
  let E₁ :=
    (∑ i ∈ nontrivialEigIndices G,
      ((ρ⁻¹ * G.normAdjEigenvalue i) ^ r - Q.eval (ρ⁻¹ * G.normAdjEigenvalue i))) /
      (Fintype.card V : ℝ)
  let E₂ :=
    -(∑ i ∈ trivialEigIndices G, Q.eval (ρ⁻¹ * G.normAdjEigenvalue i)) / (Fintype.card V : ℝ)
  let E₃ := treePolyEval D P - treePolyEval D ((X ^ r : ℝ[X]).comp Llin)
  have hdecomp :
      returnProb G o r - trivialSpectralTerm G r - treeReturnProb D r =
        ρ ^ r * (E₁ + E₂ + E₃) := by
    rw [hu_eq, ht_eq, ← mul_sub]
    congr 1
    have hsplit_sum :
        (∑ i ∈ nontrivialEigIndices G, (ρ⁻¹ * G.normAdjEigenvalue i) ^ r) / (Fintype.card V : ℝ) =
          E₁ + (∑ i ∈ nontrivialEigIndices G, Q.eval (ρ⁻¹ * G.normAdjEigenvalue i)) /
            (Fintype.card V : ℝ) := by
      dsimp only [E₁]
      rw [← add_div, ← Finset.sum_add_distrib]
      simp
    rw [hsplit_sum]
    dsimp only [E₂, E₃]
    rw [neg_div]
    linarith [hmatch]
  have hE₁ : |E₁| ≤ 2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) := by
    dsimp only [E₁]
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    calc
      |∑ i ∈ nontrivialEigIndices G,
          ((ρ⁻¹ * G.normAdjEigenvalue i) ^ r - Q.eval (ρ⁻¹ * G.normAdjEigenvalue i))|
          ≤ ∑ i ∈ nontrivialEigIndices G,
              |(ρ⁻¹ * G.normAdjEigenvalue i) ^ r - Q.eval (ρ⁻¹ * G.normAdjEigenvalue i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ nontrivialEigIndices G, 2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) := by
            refine Finset.sum_le_sum fun i hi ↦ abs_pow_sub_eval_chebTruncPoly_le hr ?_
            rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
            exact inv_mul_le_one_of_le₀ (abs_normAdjEigenvalue_le_of_mem_nontrivial hR hi) hρ_pos.le
      _ = ((nontrivialEigIndices G).card : ℝ) *
            (2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ)))) := by simp
      _ ≤ 2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) * (Fintype.card V : ℝ) := by
            rw [mul_comm _ (Fintype.card V : ℝ)]
            have hle : (nontrivialEigIndices G).card ≤ Fintype.card V := by
              simpa using Finset.card_le_univ (nontrivialEigIndices G)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have hE₂ : |E₂| ≤ 2 * Real.exp (Real.arcosh ρ⁻¹ * (K : ℝ)) / (Fintype.card V : ℝ) := by
    obtain ⟨hcard_triv, habs_triv⟩ := card_trivialEigIndices_le_two_and_abs_eq_one hR hD
    dsimp only [E₂]
    rw [abs_div, abs_neg, abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    calc
      |∑ i ∈ trivialEigIndices G, Q.eval (ρ⁻¹ * G.normAdjEigenvalue i)|
          ≤ ∑ i ∈ trivialEigIndices G, |Q.eval (ρ⁻¹ * G.normAdjEigenvalue i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ trivialEigIndices G, Real.exp (Real.arcosh ρ⁻¹ * (K : ℝ)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have h_abs : |ρ⁻¹ * G.normAdjEigenvalue i| = ρ⁻¹ := by
              rw [abs_mul, habs_triv i hi, mul_one, abs_of_pos (inv_pos.mpr hρ_pos)]
            have h1_le : 1 ≤ |ρ⁻¹ * G.normAdjEigenvalue i| := by
              rw [h_abs]
              exact one_le_inv₀ hρ_pos |>.mpr hρ_lt_one.le
            simpa only [h_abs] using abs_eval_chebTruncPoly_le_exp_arcosh h1_le r K
      _ = ((trivialEigIndices G).card : ℝ) * Real.exp (Real.arcosh ρ⁻¹ * (K : ℝ)) := by simp
      _ ≤ 2 * Real.exp (Real.arcosh ρ⁻¹ * (K : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_triv) (Real.exp_pos _).le
  have hE₃ : |E₃| ≤ 2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) := by
    have hdiff_comp :
        ((X ^ r : ℝ[X]).comp Llin) - P =
          (2 : ℝ)⁻¹ ^ r •
            ∑ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs),
              (Chebyshev.T ℝ (signSum ε)).comp Llin := by
      have hsub := congrArg (fun R : ℝ[X] ↦ R.comp Llin) (X_pow_sub_chebTruncPoly_eq r K)
      simpa only [P, Q, Polynomial.sub_comp, Polynomial.smul_comp, Polynomial.sum_comp] using hsub
    have hE₃_eq :
        -E₃ =
          (2 : ℝ)⁻¹ ^ r *
            ∑ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs),
              treePolyEval D ((Chebyshev.T ℝ (signSum ε)).comp Llin) := by
      dsimp only [E₃]
      rw [neg_sub, ← treePolyEval_sub, hdiff_comp, treePolyEval_smul, treePolyEval_sum]
    rw [← abs_neg, hE₃_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ r)]
    calc
      (2 : ℝ)⁻¹ ^ r *
          |∑ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs),
            treePolyEval D ((Chebyshev.T ℝ (signSum ε)).comp Llin)|
          ≤ (2 : ℝ)⁻¹ ^ r *
              ∑ ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs),
                |treePolyEval D ((Chebyshev.T ℝ (signSum ε)).comp Llin)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ r *
            ∑ _ε ∈ Finset.univ.filter (fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
            exact abs_treePolyEval_chebyshev_T_comp_le_one hD (signSum ε)
      _ = (2 : ℝ)⁻¹ ^ r *
            ((Finset.univ.filter fun ε : Fin r → Bool ↦ K < (signSum ε).natAbs).card : ℝ) := by simp
      _ ≤ 2 * Real.exp (-(K : ℝ) ^ 2 / (2 * (r : ℝ))) := rademacher_tail_prob_le hr
  rw [hdecomp, abs_mul, abs_of_pos (pow_pos hρ_pos r)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_pos.le r)
  have htri : |E₁ + E₂ + E₃| ≤ |E₁| + |E₂| + |E₃| :=
    (abs_add_le (E₁ + E₂) E₃).trans (add_le_add (abs_add_le E₁ E₂) le_rfl)
  linarith

private lemma tendsto_pow_six_mul_exp_neg_const_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ ↦ u ^ 6 * Real.exp (-a * u)) atTop (𝓝 0) := by
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
    (Filter.tendsto_id.const_mul_atTop ha)
  have hmul := hbase.const_mul (a⁻¹ ^ 6)
  rw [mul_zero] at hmul
  refine hmul.congr fun u ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul,
    neg_mul]

/-- Lemma `lem:approx` (`\label{lem:approx}`, `\label{eq:uniformerror}`): for any family of
vertex-transitive $D$-regular Ramanujan graphs ($3 \le D$) with logarithmic girth
$g_N \ge c \log N$ ($c > 0$) and $|V_i| \to \infty$, and any $B > 0$, there exists a nonnegative
error sequence $\varepsilon_i$ satisfying $\varepsilon_i (\log |V_i|)^{3/2} \to 0$ and
$|u_N(r) - \sigma_N(r) - t_r| \le \varepsilon_i \rho^r$ uniformly for every $i$ and every integer
$1 \le r \le B \log |V_i|$. -/
theorem lemma_approx {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {c B : ℝ} (hc : 0 < c)
    (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)}
    (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    ∃ ε : ι → ℝ,
      (∀ i, 0 ≤ ε i) ∧
      Tendsto (fun i ↦ ε i * (Real.log (Fintype.card (V i) : ℝ)) ^ ((3 : ℝ) / 2)) l (𝓝 0) ∧
      ∀ i : ι, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ) →
        |returnProb (G i) (o i) r - trivialSpectralTerm (G i) r - treeReturnProb D r| ≤
          ε i * rho D ^ r := by
  classical
  let N : ι → ℕ := fun i ↦ Fintype.card (V i)
  let L : ι → ℝ := fun i ↦ Real.log (N i : ℝ)
  let K : ι → ℕ := fun i ↦ ⌊L i ^ ((2 : ℝ) / 3)⌋₊
  let κ : ℝ := Real.arcosh (rho D)⁻¹
  let mainErr : ι → ℝ := fun i ↦
    4 * Real.exp (-(K i : ℝ) ^ 2 / (2 * B * L i)) +
      2 * Real.exp (κ * (K i : ℝ)) / (N i : ℝ)
  let ε : ι → ℝ := fun i ↦ if K i < (G i).girth then mainErr i else 2
  refine ⟨ε, ?_, ?_, ?_⟩
  · intro i
    dsimp only [ε, mainErr]
    split_ifs
    · positivity
    · norm_num
  · have hN_real : Tendsto (fun i ↦ (N i : ℝ)) l atTop :=
      tendsto_natCast_atTop_atTop.comp hcard
    have hL_atTop : Tendsto L l atTop := Real.tendsto_log_atTop.comp hN_real
    let u : ι → ℝ := fun i ↦ L i ^ ((1 : ℝ) / 3)
    have hu_atTop : Tendsto u l atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hL_atTop
    have hρ_pos : 0 < rho D := rho_pos hD
    have hκ_nonneg : 0 ≤ κ :=
      Real.arcosh_nonneg (one_le_inv₀ hρ_pos |>.mpr (rho_lt_one hD).le)
    have hu_rel : ∀ i, 0 < L i → u i ^ 3 = L i ∧ L i ^ ((2 : ℝ) / 3) = u i ^ 2 := by
      intro i hLi
      refine ⟨?_, ?_⟩
      · rw [← Real.rpow_natCast (u i) 3, ← Real.rpow_mul hLi.le]
        norm_num
      · rw [← Real.rpow_natCast (u i) 2, ← Real.rpow_mul hLi.le]
        norm_num
    have hK_lt_ev : ∀ᶠ i in l, K i < (G i).girth := by
      filter_upwards [hu_atTop.eventually_gt_atTop (max 1 (1 / c)),
        hL_atTop.eventually_gt_atTop 1] with i hui hLi
      have hLi_pos : 0 < L i := zero_lt_one.trans hLi
      obtain ⟨hu3, hu2⟩ := hu_rel i hLi_pos
      have hu_gt_inv : 1 / c < u i := (le_max_right 1 (1 / c)).trans_lt hui
      have hu_pos : 0 < u i := (le_max_left 1 (1 / c)).trans_lt hui |> zero_lt_one.trans
      have hcu : 1 < u i * c := (div_lt_iff₀ hc).mp hu_gt_inv
      have hK_le : (K i : ℝ) ≤ u i ^ 2 := by
        rw [← hu2]
        exact Nat.floor_le (Real.rpow_nonneg hLi_pos.le _)
      have hlt_cL : u i ^ 2 < c * L i := by
        rw [← hu3]
        nlinarith [sq_pos_of_pos hu_pos]
      exact Nat.cast_lt.mp (hK_le.trans_lt (hlt_cL.trans_le (hgirth i)))
    have hterm1 : Tendsto (fun i ↦ 4 * Real.exp (-(K i : ℝ) ^ 2 / (2 * B * L i)) *
        L i ^ ((3 : ℝ) / 2)) l (𝓝 0) := by
      have ha : 0 < 1 / (8 * B) := by positivity
      have hlim := ((tendsto_pow_six_mul_exp_neg_const_mul ha).const_mul 4).comp hu_atTop
      rw [mul_zero] at hlim
      refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ ?_) ?_ hlim
      · have hN4 : 4 ≤ N i := (hR i).four_le_card hD
        have hLi_pos : 0 < L i := Real.log_pos (by exact_mod_cast (by omega : 1 < N i))
        exact mul_nonneg (by positivity) (Real.rpow_nonneg hLi_pos.le _)
      · filter_upwards [hu_atTop.eventually_ge_atTop 2,
            hL_atTop.eventually_ge_atTop 1] with i hui hLi
        have hLi_pos : 0 < L i := zero_lt_one.trans_le hLi
        obtain ⟨hu3, hu2⟩ := hu_rel i hLi_pos
        have hK_low : u i ^ 2 / 2 ≤ (K i : ℝ) := by
          have hsub : L i ^ ((2 : ℝ) / 3) - 1 < (K i : ℝ) := Nat.sub_one_lt_floor _
          rw [hu2] at hsub
          nlinarith
        have hK_sq : u i ^ 4 / 4 ≤ (K i : ℝ) ^ 2 := by nlinarith
        have hexp_le :
            -(K i : ℝ) ^ 2 / (2 * B * L i) ≤ -(1 / (8 * B)) * u i := by
          have hdiv : u i / (8 * B) ≤ (K i : ℝ) ^ 2 / (2 * B * L i) := by
            have h1 : u i / (8 * B) = (u i ^ 4 / 4) / (2 * B * u i ^ 3) := by
              field_simp [hB.ne']; ring
            rw [h1, ← hu3]
            exact div_le_div_of_nonneg_right hK_sq (by positivity)
          rw [neg_div, neg_mul, one_div_mul_eq_div]
          exact neg_le_neg hdiv
        have hL_pow : L i ^ ((3 : ℝ) / 2) ≤ u i ^ 6 := by
          have hle2 : L i ^ ((3 : ℝ) / 2) ≤ L i ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hLi (by norm_num)
          have h2 : L i ^ (2 : ℝ) = u i ^ 6 := by
            rw [Real.rpow_ofNat, ← hu3]; ring
          exact hle2.trans_eq h2
        dsimp only [Function.comp_def]
        calc
          4 * Real.exp (-(K i : ℝ) ^ 2 / (2 * B * L i)) * L i ^ ((3 : ℝ) / 2)
              ≤ 4 * Real.exp (-(1 / (8 * B)) * u i) * u i ^ 6 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
                  (by norm_num)) hL_pow (Real.rpow_nonneg hLi_pos.le _) (by positivity)
          _ = 4 * (u i ^ 6 * Real.exp (-(1 / (8 * B)) * u i)) := by ring
    have hterm2 : Tendsto (fun i ↦ (2 * Real.exp (κ * (K i : ℝ)) / (N i : ℝ)) *
        L i ^ ((3 : ℝ) / 2)) l (𝓝 0) := by
      have ha : (0 : ℝ) < 1 / 2 := by norm_num
      have hlim := ((tendsto_pow_six_mul_exp_neg_const_mul ha).const_mul 2).comp hu_atTop
      rw [mul_zero] at hlim
      refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ ?_) ?_ hlim
      · have hN4 : 4 ≤ N i := (hR i).four_le_card hD
        have hLi_pos : 0 < L i := Real.log_pos (by exact_mod_cast (by omega : 1 < N i))
        exact mul_nonneg (by positivity) (Real.rpow_nonneg hLi_pos.le _)
      · filter_upwards [hu_atTop.eventually_ge_atTop (max 1 (2 * κ)),
          hL_atTop.eventually_ge_atTop 1] with i hui hLi
        have hLi_pos : 0 < L i := zero_lt_one.trans_le hLi
        have hN_pos : (0 : ℝ) < N i := by
          have hN4 : 4 ≤ N i := (hR i).four_le_card hD
          exact_mod_cast (by omega : 0 < N i)
        obtain ⟨hu3, hu2⟩ := hu_rel i hLi_pos
        have hu1 : 1 ≤ u i := (le_max_left 1 (2 * κ)).trans hui
        have hu2κ : 2 * κ ≤ u i := (le_max_right 1 (2 * κ)).trans hui
        have hK_le : (K i : ℝ) ≤ u i ^ 2 := by
          rw [← hu2]
          exact Nat.floor_le (Real.rpow_nonneg hLi_pos.le _)
        have hexp_le : κ * (K i : ℝ) - L i ≤ -(1 / 2 : ℝ) * u i := by
          have h1 : κ * (K i : ℝ) ≤ κ * u i ^ 2 :=
            mul_le_mul_of_nonneg_left hK_le hκ_nonneg
          have h2 : u i ≤ u i ^ 3 := by nlinarith
          rw [← hu3]
          nlinarith
        have hL_pow : L i ^ ((3 : ℝ) / 2) ≤ u i ^ 6 := by
          have hle2 : L i ^ ((3 : ℝ) / 2) ≤ L i ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hLi (by norm_num)
          have h2 : L i ^ (2 : ℝ) = u i ^ 6 := by
            rw [Real.rpow_ofNat, ← hu3]; ring
          exact hle2.trans_eq h2
        have hN_exp : (N i : ℝ) = Real.exp (L i) := (Real.exp_log hN_pos).symm
        dsimp only [Function.comp_def]
        calc
          (2 * Real.exp (κ * (K i : ℝ)) / (N i : ℝ)) * L i ^ ((3 : ℝ) / 2)
              = 2 * Real.exp (κ * (K i : ℝ) - L i) * L i ^ ((3 : ℝ) / 2) := by
                rw [hN_exp, mul_div_assoc, ← Real.exp_sub]
          _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u i) * u i ^ 6 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
                  (by norm_num)) hL_pow (Real.rpow_nonneg hLi_pos.le _) (by positivity)
          _ = 2 * (u i ^ 6 * Real.exp (-(1 / 2 : ℝ) * u i)) := by ring
    have hmain_lim : Tendsto (fun i ↦ mainErr i * L i ^ ((3 : ℝ) / 2)) l (𝓝 0) := by
      simpa only [mainErr, add_mul, zero_add] using hterm1.add hterm2
    refine hmain_lim.congr' ?_
    filter_upwards [hK_lt_ev] with i hi
    dsimp only [ε, L, N]
    simp [hi]
  · intro i r hr hr_le
    dsimp only [ε]
    split_ifs with hK_lt
    · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hBL_pos : 0 < B * L i := lt_of_lt_of_le hr_pos hr_le
      have hexp_mono :
          Real.exp (-(K i : ℝ) ^ 2 / (2 * (r : ℝ))) ≤
            Real.exp (-(K i : ℝ) ^ 2 / (2 * B * L i)) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv :
            (K i : ℝ) ^ 2 / (2 * B * L i) ≤ (K i : ℝ) ^ 2 / (2 * (r : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        rw [neg_div, neg_div]
        exact neg_le_neg hdiv
      calc
        |returnProb (G i) (o i) r - trivialSpectralTerm (G i) r - treeReturnProb D r|
            ≤ rho D ^ r *
                (4 * Real.exp (-(K i : ℝ) ^ 2 / (2 * (r : ℝ))) +
                  2 * Real.exp (κ * (K i : ℝ)) / (N i : ℝ)) :=
              abs_returnProb_sub_trivialSpectralTerm_sub_treeReturnProb_le (hR i) (hvt i) hD
                (o i) hr hK_lt
        _ ≤ rho D ^ r * mainErr i := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (rho_pos hD).le r)
              dsimp only [mainErr]
              linarith
        _ = mainErr i * rho D ^ r := mul_comm _ _
    · have h1 := abs_returnProb_sub_trivialSpectralTerm_le_pow (hR i) (hvt i) hD (o i) r
      have h2 := treeReturnProb_le_rho_pow hD r
      have h3 : |treeReturnProb D r| ≤ rho D ^ r := by
        rwa [abs_of_nonneg (treeReturnProb_nonneg D r)]
      calc
        |returnProb (G i) (o i) r - trivialSpectralTerm (G i) r - treeReturnProb D r|
            ≤ |returnProb (G i) (o i) r - trivialSpectralTerm (G i) r| + |treeReturnProb D r| :=
              abs_sub _ _
        _ ≤ rho D ^ r + rho D ^ r := add_le_add h1 h3
        _ = 2 * rho D ^ r := (two_mul _).symm

end ChebyshevApproximation

end Papers.arxiv_2609_35213
