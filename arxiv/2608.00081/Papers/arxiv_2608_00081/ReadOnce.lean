module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2608_00081.SharpFamily

/-!
# Read-Once Value-Distribution Laws and Spread-Inequality Obstruction (`arXiv:2608.00081v1`)

This module establishes the fiber-counting and disjoint-variable convolution laws for output value
distributions under uniform inputs, proves the general invariant-region transfer theorem for
read-once multivariate polynomials and read-once algebraic formulas, and formalizes the explicit
five-element field counterexample showing that the extremal-atom spread region is not closed under
multiplicative convolution, for Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for
read-once polynomials on finite fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* `valueDist_const`, `valueDist_const_mem_body`, `valueDist_comp_equiv`, `valueDist_proj`, and
  `valueDist_proj_mem_body`: exact uniform-input output distributions of constant maps and
  coordinate projections, together with their membership in `body Q`.
* `DependsOnlyOn`, `dependsOnlyOn_eval_mvPolynomial`, `dependsOnlyOn_eval_readOnceFormula`,
  `valueDist_op_of_disjoint`, `valueDist_add_of_disjoint`, `valueDist_mul_of_disjoint`, and
  `valueDist_eval_mem_of_closed`: disjoint-variable independence and convolution laws for
  arbitrary binary operations, addition, and multiplication, yielding closure of read-once value
  distributions in any convolution-invariant region containing the uniform law and point masses.
* `naiveSpreadRegion`, `body_subset_naiveSpreadRegion`, `obstructionLaw₁`, `obstructionLaw₂`,
  `obstructionLaw₁_mem_naiveSpreadRegion`, `obstructionLaw₂_mem_naiveSpreadRegion`,
  `mulConv_obstructionLaws_not_mem_naiveSpreadRegion`, and
  `naiveSpreadRegion_not_mulConv_closed_zmod5`: the extremal-atom spread region containing
  `body Q` fails to be closed under multiplicative convolution over `ZMod 5`.

## Source Correspondence

* `cor:readonce` (`all_q_standalone.tex:160-173`): `valueDist_const`, `valueDist_proj`,
  `valueDist_op_of_disjoint`, `valueDist_add_of_disjoint`, `valueDist_mul_of_disjoint`,
  `IsReadOncePoly.valueDist_eval_mem_of_closed`, `ReadOnceFormula.valueDist_eval_mem_of_closed`,
  `valueDist_eval_mem_of_closed`.
* `rem:obstruction` (`all_q_standalone.tex:1675-1688`): `naiveSpreadRegion`,
  `body_subset_naiveSpreadRegion`, `obstructionLaw₁`, `obstructionLaw₂`,
  `obstructionLaw₁_mem_naiveSpreadRegion`, `obstructionLaw₂_mem_naiveSpreadRegion`,
  `mulConv_obstructionLaws_not_mem_naiveSpreadRegion`,
  `naiveSpreadRegion_not_mulConv_closed_zmod5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Fiber-counting and disjoint-variable convolution laws for `valueDist` -/

/-- The output value distribution of a constant map on a nonempty finite sample space is the
corresponding point mass. -/
@[simp]
theorem valueDist_const {Ω Q : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Q] (c : Q) :
    valueDist (fun _ : Ω ↦ c) = Pi.single c (1 : ℝ) := by
  ext z
  rw [valueDist_apply]
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hcz : c = z
  · subst hcz
    simp [hcard]
  · simp [hcz]

/-- Every constant map on a nonempty finite sample space has output distribution in `body Q`
whenever `2 ≤ Fintype.card Q`. -/
theorem valueDist_const_mem_body {Ω Q : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Q]
    (hk : 2 ≤ Fintype.card Q) (c : Q) :
    valueDist (fun _ : Ω ↦ c) ∈ body Q := by
  classical
  rw [valueDist_const]
  exact single_mem_body hk c

/-- Precomposing with a bijection of finite sample spaces preserves `valueDist`. -/
theorem valueDist_comp_equiv {Ω₁ Ω₂ Q : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (f : Ω₂ → Q) (e : Ω₁ ≃ Ω₂) :
    valueDist (f ∘ e) = valueDist f := by
  classical
  ext z
  simp only [valueDist_apply, Function.comp_apply, Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun ω _ ↦ e ω) (by simp) (fun _ _ _ _ h ↦ e.injective h)
    (fun ω₂ hω₂ ↦ ⟨e.symm ω₂, by simpa using hω₂, e.apply_symm_apply ω₂⟩)

private lemma valueDist_id {Q : Type*} [Fintype Q] :
    valueDist (id : Q → Q) = uniformLaw Q := by
  classical
  ext z
  rw [valueDist_apply, uniformLaw_apply]
  have hfilt : Finset.univ.filter (fun x : Q ↦ id x = z) = {z} := by
    ext x
    simp
  rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]

private lemma valueDist_fst_comp {Ω₁ Ω₂ Q : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (f : Ω₁ → Q) :
    valueDist (fun p : Ω₁ × Ω₂ ↦ f p.1) = valueDist f := by
  classical
  ext z
  rw [valueDist_apply, valueDist_apply, Fintype.card_prod]
  have hfilt :
      Finset.univ.filter (fun p : Ω₁ × Ω₂ ↦ f p.1 = z) =
        (Finset.univ.filter (fun ω₁ : Ω₁ ↦ f ω₁ = z)) ×ˢ (Finset.univ : Finset Ω₂) := by
    ext ⟨ω₁, ω₂⟩
    simp
  have hcard₂ : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hfilt, Finset.card_product, Finset.card_univ]
  push_cast
  exact mul_div_mul_right _ _ hcard₂

private lemma valueDist_snd_comp {Ω₁ Ω₂ Q : Type*} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂]
    (g : Ω₂ → Q) :
    valueDist (fun p : Ω₁ × Ω₂ ↦ g p.2) = valueDist g := by
  have hcomp : (fun p : Ω₁ × Ω₂ ↦ g p.2) = (fun q : Ω₂ × Ω₁ ↦ g q.1) ∘ Equiv.prodComm Ω₁ Ω₂ :=
    rfl
  rw [hcomp, valueDist_comp_equiv, valueDist_fst_comp]

/-- Every coordinate projection `(fun x : σ → Q ↦ x i)` on a finite product space has uniform
output distribution `uniformLaw Q`. -/
@[simp]
theorem valueDist_proj {σ Q : Type*} [Fintype σ] [DecidableEq σ] [Fintype Q] [Nonempty Q]
    (i : σ) :
    valueDist (fun x : σ → Q ↦ x i) = uniformLaw Q := by
  let e : (σ → Q) ≃ Q × ({j : σ // j ≠ i} → Q) := Equiv.piSplitAt i (fun _ ↦ Q)
  have hcomp :
      (fun x : σ → Q ↦ x i) = (fun p : Q × ({j : σ // j ≠ i} → Q) ↦ id p.1) ∘ e := by
    ext x
    rfl
  rw [hcomp, valueDist_comp_equiv, valueDist_fst_comp, valueDist_id]

/-- Every coordinate projection on `σ → Q` has output distribution in `body Q` whenever
`2 ≤ Fintype.card Q`. -/
theorem valueDist_proj_mem_body {σ Q : Type*} [Fintype σ] [DecidableEq σ] [Fintype Q]
    (hk : 2 ≤ Fintype.card Q) (i : σ) :
    valueDist (fun x : σ → Q ↦ x i) ∈ body Q := by
  have _ : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  rw [valueDist_proj]
  exact uniformLaw_mem_body hk

/-- Predicate asserting that `f : (σ → α) → β` depends only on coordinates belonging to `S`. -/
def DependsOnlyOn {σ α β : Type*} (S : Set σ) (f : (σ → α) → β) : Prop :=
  ∀ x y : σ → α, (∀ i ∈ S, x i = y i) → f x = f y

theorem dependsOnlyOn_def {σ α β : Type*} (S : Set σ) (f : (σ → α) → β) :
    DependsOnlyOn S f = ∀ x y : σ → α, (∀ i ∈ S, x i = y i) → f x = f y := by rfl

@[simp, grind =]
theorem dependsOnlyOn_iff {σ α β : Type*} {S : Set σ} {f : (σ → α) → β} :
    DependsOnlyOn S f ↔ ∀ x y : σ → α, (∀ i ∈ S, x i = y i) → f x = f y := Iff.rfl

/-- Evaluation of a multivariate polynomial `p` depends only on the variables in `p.vars`. -/
theorem dependsOnlyOn_eval_mvPolynomial {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) :
    DependsOnlyOn (↑p.vars : Set σ) (fun x : σ → R ↦ MvPolynomial.eval x p) := by
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_coe_vars_eq p
  intro x y hxy
  dsimp only
  rw [← hq, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  have hsub : (x ∘ Subtype.val : p.vars → R) = y ∘ Subtype.val :=
    funext fun ⟨i, hi⟩ ↦ hxy i hi
  rw [hsub]

/-- Evaluation of an algebraic formula tree `φ` depends only on the variables in `φ.vars`. -/
theorem dependsOnlyOn_eval_readOnceFormula {σ R : Type*} [Semiring R]
    (φ : ReadOnceFormula σ R) :
    DependsOnlyOn φ.vars (fun x : σ → R ↦ φ.eval x) := by
  induction φ with
  | const c =>
    intro _ _ _
    simp
  | var i =>
    intro x y hxy
    simpa using hxy i (by simp)
  | add f g ihf ihg =>
    intro x y hxy
    rw [ReadOnceFormula.vars_add] at hxy
    simp only [ReadOnceFormula.eval_add]
    exact congrArg₂ (· + ·)
      (ihf x y fun i hi ↦ hxy i (Set.mem_union_left _ hi))
      (ihg x y fun i hi ↦ hxy i (Set.mem_union_right _ hi))
  | mul f g ihf ihg =>
    intro x y hxy
    rw [ReadOnceFormula.vars_mul] at hxy
    simp only [ReadOnceFormula.eval_mul]
    exact congrArg₂ (· * ·)
      (ihf x y fun i hi ↦ hxy i (Set.mem_union_left _ hi))
      (ihg x y fun i hi ↦ hxy i (Set.mem_union_right _ hi))

private lemma valueDist_op_prod {Ω₁ Ω₂ Q : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Q]
    (op : Q → Q → Q) (f₁ : Ω₁ → Q) (g₂ : Ω₂ → Q) :
    valueDist (fun p : Ω₁ × Ω₂ ↦ op (f₁ p.1) (g₂ p.2)) =
      opConv op (valueDist f₁) (valueDist g₂) := by
  classical
  ext z
  let S : Finset (Ω₁ × Ω₂) := Finset.univ.filter (fun p : Ω₁ × Ω₂ ↦ op (f₁ p.1) (g₂ p.2) = z)
  have hfiber (u v : Q) :
      (S.filter (fun p : Ω₁ × Ω₂ ↦ (f₁ p.1, g₂ p.2) = (u, v))).card =
        if op u v = z then
          (Finset.univ.filter (fun ω₁ : Ω₁ ↦ f₁ ω₁ = u)).card *
            (Finset.univ.filter (fun ω₂ : Ω₂ ↦ g₂ ω₂ = v)).card
        else 0 := by
    split_ifs with huv
    · have hset :
          S.filter (fun p : Ω₁ × Ω₂ ↦ (f₁ p.1, g₂ p.2) = (u, v)) =
            (Finset.univ.filter (fun ω₁ : Ω₁ ↦ f₁ ω₁ = u)) ×ˢ
              (Finset.univ.filter (fun ω₂ : Ω₂ ↦ g₂ ω₂ = v)) := by
        ext ⟨ω₁, ω₂⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Finset.mem_product]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [h.1, h.2, huv]
      rw [hset, Finset.card_product]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨ω₁, ω₂⟩ hp hpair
      rw [Finset.mem_filter] at hp
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact huv hp.2
  have hsum_nat :
      S.card =
        ∑ u : Q, ∑ v : Q,
          if op u v = z then
            (Finset.univ.filter (fun ω₁ : Ω₁ ↦ f₁ ω₁ = u)).card *
              (Finset.univ.filter (fun ω₂ : Ω₂ ↦ g₂ ω₂ = v)).card
          else 0 := by
    calc
      S.card = ∑ uv : Q × Q, (S.filter (fun p ↦ (f₁ p.1, g₂ p.2) = uv)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      _ = ∑ u : Q, ∑ v : Q, (S.filter (fun p ↦ (f₁ p.1, g₂ p.2) = (u, v))).card :=
        Fintype.sum_prod_type _
      _ = _ := Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hfiber u v
  rw [valueDist_apply, opConv_apply]
  change (S.card : ℝ) / (Fintype.card (Ω₁ × Ω₂) : ℝ) = _
  rw [hsum_nat, Fintype.card_prod]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · simp only [valueDist_apply, div_mul_div_comm]
  · simp

private noncomputable def splitDisjointSetsEquiv {σ Q : Type*} {S₁ S₂ : Set σ}
    (hdisj : Disjoint S₁ S₂) :
    (σ → Q) ≃
      (({i : σ // i ∈ S₁} → Q) × ({i : σ // i ∈ S₂} → Q)) ×
        ({i : σ // i ∉ S₁ ∧ i ∉ S₂} → Q) := by
  classical
  exact
    { toFun := fun x ↦ ((fun i ↦ x i.1, fun i ↦ x i.1), fun i ↦ x i.1)
      invFun := fun p i ↦
        if h₁ : i ∈ S₁ then p.1.1 ⟨i, h₁⟩
        else if h₂ : i ∈ S₂ then p.1.2 ⟨i, h₂⟩
        else p.2 ⟨i, ⟨h₁, h₂⟩⟩
      left_inv := fun x ↦ by
        ext i
        dsimp
        split_ifs <;> rfl
      right_inv := fun ⟨⟨x₁, x₂⟩, x₃⟩ ↦ by
        ext ⟨i, hi⟩
        · dsimp
          simp [hi]
        · have hnot₁ : i ∉ S₁ := Set.disjoint_right.mp hdisj hi
          dsimp
          simp [hnot₁, hi]
        · dsimp
          simp [hi.1, hi.2] }

/-- Combining two functions on `σ → Q` that depend on disjoint coordinate sets under a binary
operation `op` produces the fiber convolution `opConv op` of their output distributions. -/
theorem valueDist_op_of_disjoint {σ Q : Type*} [Fintype σ] [DecidableEq σ] [Fintype Q]
    [Nonempty Q] (op : Q → Q → Q) {S₁ S₂ : Set σ} (hdisj : Disjoint S₁ S₂)
    {f g : (σ → Q) → Q} (hf : DependsOnlyOn S₁ f) (hg : DependsOnlyOn S₂ g) :
    valueDist (fun x ↦ op (f x) (g x)) = opConv op (valueDist f) (valueDist g) := by
  classical
  let e := splitDisjointSetsEquiv (Q := Q) hdisj
  let q₀ : Q := Classical.arbitrary Q
  let f₁ : ({i : σ // i ∈ S₁} → Q) → Q :=
    fun x₁ ↦ f (e.symm ((x₁, fun _ ↦ q₀), fun _ ↦ q₀))
  let g₂ : ({i : σ // i ∈ S₂} → Q) → Q :=
    fun x₂ ↦ g (e.symm ((fun _ ↦ q₀, x₂), fun _ ↦ q₀))
  have hf_eq : ∀ p, f (e.symm p) = f₁ p.1.1 := by
    intro p
    refine hf _ _ fun i hi ↦ ?_
    simp [e, splitDisjointSetsEquiv, hi]
  have hg_eq : ∀ p, g (e.symm p) = g₂ p.1.2 := by
    intro p
    refine hg _ _ fun i hi ↦ ?_
    have hnot₁ : i ∉ S₁ := Set.disjoint_right.mp hdisj hi
    simp [e, splitDisjointSetsEquiv, hnot₁, hi]
  have hvf : valueDist f = valueDist f₁ := by
    rw [← valueDist_comp_equiv f e.symm]
    have hfun : f ∘ e.symm = fun p ↦ f₁ p.1.1 := funext hf_eq
    rw [hfun, valueDist_fst_comp (fun q : ({i : σ // i ∈ S₁} → Q) × ({i : σ // i ∈ S₂} → Q) ↦
      f₁ q.1), valueDist_fst_comp]
  have hvg : valueDist g = valueDist g₂ := by
    rw [← valueDist_comp_equiv g e.symm]
    have hfun : g ∘ e.symm = fun p ↦ g₂ p.1.2 := funext hg_eq
    rw [hfun, valueDist_fst_comp (fun q : ({i : σ // i ∈ S₁} → Q) × ({i : σ // i ∈ S₂} → Q) ↦
      g₂ q.2), valueDist_snd_comp]
  rw [← valueDist_comp_equiv (fun x ↦ op (f x) (g x)) e.symm]
  have hop_fun :
      (fun x ↦ op (f x) (g x)) ∘ e.symm = fun p ↦ op (f₁ p.1.1) (g₂ p.1.2) := by
    ext p
    simp [Function.comp_apply, hf_eq, hg_eq]
  rw [hop_fun, valueDist_fst_comp (fun q : ({i : σ // i ∈ S₁} → Q) × ({i : σ // i ∈ S₂} → Q) ↦
    op (f₁ q.1) (g₂ q.2)), valueDist_op_prod, hvf, hvg]

/-- Disjoint-variable addition law: if `f` and `g` depend on disjoint coordinate sets, the output
distribution of `f + g` is `addConv (valueDist f) (valueDist g)`. -/
theorem valueDist_add_of_disjoint {σ Q : Type*} [Fintype σ] [DecidableEq σ] [Fintype Q]
    [Nonempty Q] [Add Q] {S₁ S₂ : Set σ} (hdisj : Disjoint S₁ S₂) {f g : (σ → Q) → Q}
    (hf : DependsOnlyOn S₁ f) (hg : DependsOnlyOn S₂ g) :
    valueDist (fun x ↦ f x + g x) = addConv (valueDist f) (valueDist g) := by
  rw [addConv_def]
  exact valueDist_op_of_disjoint (· + ·) hdisj hf hg

/-- Disjoint-variable multiplication law: if `f` and `g` depend on disjoint coordinate sets, the
output distribution of `f * g` is `mulConv (valueDist f) (valueDist g)`. -/
theorem valueDist_mul_of_disjoint {σ Q : Type*} [Fintype σ] [DecidableEq σ] [Fintype Q]
    [Nonempty Q] [Mul Q] {S₁ S₂ : Set σ} (hdisj : Disjoint S₁ S₂) {f g : (σ → Q) → Q}
    (hf : DependsOnlyOn S₁ f) (hg : DependsOnlyOn S₂ g) :
    valueDist (fun x ↦ f x * g x) = mulConv (valueDist f) (valueDist g) := by
  rw [mulConv_def]
  exact valueDist_op_of_disjoint (· * ·) hdisj hf hg

/-- For any set `S` of laws on `F` containing the uniform law and all point masses and closed
under additive and multiplicative convolution, every read-once multivariate polynomial over `F`
has uniform-input output distribution in `S`. -/
theorem IsReadOncePoly.valueDist_eval_mem_of_closed {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring F] [Fintype F] [Nonempty F] [DecidableEq F] {S : Set (F → ℝ)}
    (hunif : uniformLaw F ∈ S) (hsingle : ∀ c : F, Pi.single c (1 : ℝ) ∈ S)
    (hadd : ∀ {μ ν}, μ ∈ S → ν ∈ S → addConv μ ν ∈ S)
    (hmul : ∀ {μ ν}, μ ∈ S → ν ∈ S → mulConv μ ν ∈ S)
    {p : MvPolynomial σ F} (hp : IsReadOncePoly p) :
    valueDist (fun x : σ → F ↦ MvPolynomial.eval x p) ∈ S := by
  induction hp with
  | const c =>
    have hc : (fun x : σ → F ↦ MvPolynomial.eval x (MvPolynomial.C c)) = fun _ ↦ c := by
      ext x
      simp
    rw [hc, valueDist_const]
    exact hsingle c
  | var i =>
    have hv : (fun x : σ → F ↦ MvPolynomial.eval x (MvPolynomial.X i)) = fun x ↦ x i := by
      ext x
      simp
    rw [hv, valueDist_proj]
    exact hunif
  | @add p q _ _ hdisj ihp ihq =>
    have ha :
        (fun x : σ → F ↦ MvPolynomial.eval x (p + q)) =
          fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q := by
      ext x
      simp
    rw [ha, valueDist_add_of_disjoint (Finset.disjoint_coe.mpr hdisj)
      (dependsOnlyOn_eval_mvPolynomial p) (dependsOnlyOn_eval_mvPolynomial q)]
    exact hadd ihp ihq
  | @mul p q _ _ hdisj ihp ihq =>
    have hm :
        (fun x : σ → F ↦ MvPolynomial.eval x (p * q)) =
          fun x ↦ MvPolynomial.eval x p * MvPolynomial.eval x q := by
      ext x
      simp
    rw [hm, valueDist_mul_of_disjoint (Finset.disjoint_coe.mpr hdisj)
      (dependsOnlyOn_eval_mvPolynomial p) (dependsOnlyOn_eval_mvPolynomial q)]
    exact hmul ihp ihq

/-- For any set `S` of laws on `F` containing the uniform law and all point masses and closed
under additive and multiplicative convolution, every read-once algebraic formula tree over `F`
has uniform-input output distribution in `S`. -/
theorem ReadOnceFormula.valueDist_eval_mem_of_closed {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Semiring F] [Fintype F] [Nonempty F] [DecidableEq F] {S : Set (F → ℝ)}
    (hunif : uniformLaw F ∈ S) (hsingle : ∀ c : F, Pi.single c (1 : ℝ) ∈ S)
    (hadd : ∀ {μ ν}, μ ∈ S → ν ∈ S → addConv μ ν ∈ S)
    (hmul : ∀ {μ ν}, μ ∈ S → ν ∈ S → mulConv μ ν ∈ S)
    {φ : ReadOnceFormula σ F} (hφ : φ.IsReadOnce) :
    valueDist (fun x : σ → F ↦ φ.eval x) ∈ S := by
  induction φ with
  | const c =>
    have hc : (fun x : σ → F ↦ (ReadOnceFormula.const c).eval x) = fun _ ↦ c := by
      ext x
      simp
    rw [hc, valueDist_const]
    exact hsingle c
  | var i =>
    have hv : (fun x : σ → F ↦ (ReadOnceFormula.var i).eval x) = fun x ↦ x i := by
      ext x
      simp
    rw [hv, valueDist_proj]
    exact hunif
  | add f g ihf ihg =>
    rw [ReadOnceFormula.isReadOnce_add] at hφ
    rcases hφ with ⟨hf, hg, hdisj⟩
    have ha :
        (fun x : σ → F ↦ (ReadOnceFormula.add f g).eval x) =
          fun x ↦ f.eval x + g.eval x := by
      ext x
      simp
    rw [ha, valueDist_add_of_disjoint hdisj
      (dependsOnlyOn_eval_readOnceFormula f) (dependsOnlyOn_eval_readOnceFormula g)]
    exact hadd (ihf hf) (ihg hg)
  | mul f g ihf ihg =>
    rw [ReadOnceFormula.isReadOnce_mul] at hφ
    rcases hφ with ⟨hf, hg, hdisj⟩
    have hm :
        (fun x : σ → F ↦ (ReadOnceFormula.mul f g).eval x) =
          fun x ↦ f.eval x * g.eval x := by
      ext x
      simp
    rw [hm, valueDist_mul_of_disjoint hdisj
      (dependsOnlyOn_eval_readOnceFormula f) (dependsOnlyOn_eval_readOnceFormula g)]
    exact hmul (ihf hf) (ihg hg)

/-- Invariant-region transfer theorem for both read-once multivariate polynomials and read-once
algebraic formulas: any set `S` of laws on `F` containing `uniformLaw F` and all point masses and
closed under `addConv` and `mulConv` contains the uniform-input value distribution of every
read-once polynomial and every read-once formula over `F`. -/
theorem valueDist_eval_mem_of_closed {σ F : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring F]
    [Fintype F] [Nonempty F] [DecidableEq F] {S : Set (F → ℝ)}
    (hunif : uniformLaw F ∈ S) (hsingle : ∀ c : F, Pi.single c (1 : ℝ) ∈ S)
    (hadd : ∀ {μ ν}, μ ∈ S → ν ∈ S → addConv μ ν ∈ S)
    (hmul : ∀ {μ ν}, μ ∈ S → ν ∈ S → mulConv μ ν ∈ S) :
    (∀ {p : MvPolynomial σ F}, IsReadOncePoly p →
      valueDist (fun x : σ → F ↦ MvPolynomial.eval x p) ∈ S) ∧
    (∀ {φ : ReadOnceFormula σ F}, φ.IsReadOnce →
      valueDist (fun x : σ → F ↦ φ.eval x) ∈ S) :=
  ⟨fun hp ↦ hp.valueDist_eval_mem_of_closed hunif hsingle hadd hmul,
    fun hφ ↦ ReadOnceFormula.valueDist_eval_mem_of_closed hunif hsingle hadd hmul hφ⟩

/-! ## Spread-inequality region and the five-element multiplicative obstruction -/

/-- The subset of `probSimplex Q` cut out by the extremal-atom spread inequality
`largestAtom μ - smallestAtom μ ≤ (1 - secondLargestAtom μ) ^ card Q`. -/
noncomputable def naiveSpreadRegion (Q : Type*) [Fintype Q] : Set (Q → ℝ) :=
  {μ ∈ probSimplex Q |
    largestAtom μ - smallestAtom μ ≤ (1 - secondLargestAtom μ) ^ Fintype.card Q}

theorem naiveSpreadRegion_def (Q : Type*) [Fintype Q] :
    naiveSpreadRegion Q =
      {μ ∈ probSimplex Q |
        largestAtom μ - smallestAtom μ ≤ (1 - secondLargestAtom μ) ^ Fintype.card Q} := by
  rfl

@[simp, grind =]
theorem mem_naiveSpreadRegion_iff {Q : Type*} [Fintype Q] {μ : Q → ℝ} :
    μ ∈ naiveSpreadRegion Q ↔
      μ ∈ probSimplex Q ∧
        largestAtom μ - smallestAtom μ ≤ (1 - secondLargestAtom μ) ^ Fintype.card Q :=
  Iff.rfl

/-- Every law in `body Q` belongs to `naiveSpreadRegion Q` whenever `2 ≤ Fintype.card Q`. -/
theorem body_subset_naiveSpreadRegion {Q : Type*} [Fintype Q]
    (hk : 2 ≤ Fintype.card Q) :
    body Q ⊆ naiveSpreadRegion Q := by
  intro μ hμ
  exact ⟨mem_probSimplex_of_mem_body hμ, spread_le_pow_of_mem_body hk hμ⟩

/-- Membership in `naiveSpreadRegion` is invariant under relabeling the carrier by an
equivalence. -/
theorem comp_equiv_mem_naiveSpreadRegion_iff {Q Q' : Type*} [Fintype Q] [Fintype Q']
    {μ : Q → ℝ} (e : Q' ≃ Q) :
    μ ∘ e ∈ naiveSpreadRegion Q' ↔ μ ∈ naiveSpreadRegion Q := by
  have hcard : Fintype.card Q' = Fintype.card Q := Fintype.card_congr e
  have hstd : μ ∘ e ∈ probSimplex Q' ↔ μ ∈ probSimplex Q := by
    simp only [mem_probSimplex_iff]
    refine ⟨fun h ↦ ⟨fun x ↦ ?_, ?_⟩, fun h ↦ ⟨fun y ↦ h.1 (e y), ?_⟩⟩
    · simpa using h.1 (e.symm x)
    · simpa [e.sum_comp μ] using h.2
    · simp [e.sum_comp μ, h.2]
  simp [mem_naiveSpreadRegion_iff, hstd, hcard]

/-- Multiplicative convolution commutes with precomposition by a multiplicative equivalence. -/
theorem mulConv_comp_mulEquiv {Q' Q : Type*} [Fintype Q'] [Fintype Q] [Mul Q'] [Mul Q]
    (e : Q' ≃* Q) (μ ν : Q → ℝ) :
    mulConv μ ν ∘ e = mulConv (μ ∘ e) (ν ∘ e) := by
  classical
  ext z
  simp only [Function.comp_apply, mulConv_apply]
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul_eq : (e i * e j = e z) ↔ i * j = z := by
    rw [← map_mul, e.injective.eq_iff]
  simp [hmul_eq]

/-- First explicit rational distribution on `ZMod 5`, with atom numerators
`(10910, 63824, 9750, 7809, 7707)` divided by `100000` at `(0, 1, 2, 3, 4)`. -/
noncomputable def obstructionLaw₁ : ZMod 5 → ℝ :=
  ![10910 / 100000, 63824 / 100000, 9750 / 100000, 7809 / 100000, 7707 / 100000] ∘
    (ZMod.finEquiv 5).symm

/-- Second explicit rational distribution on `ZMod 5`, with atom numerators
`(10329, 9177, 64827, 6853, 8814)` divided by `100000` at `(0, 1, 2, 3, 4)`. -/
noncomputable def obstructionLaw₂ : ZMod 5 → ℝ :=
  ![10329 / 100000, 9177 / 100000, 64827 / 100000, 6853 / 100000, 8814 / 100000] ∘
    (ZMod.finEquiv 5).symm

private noncomputable def obstructionVec₁ : Fin 5 → ℝ :=
  ![10910 / 100000, 63824 / 100000, 9750 / 100000, 7809 / 100000, 7707 / 100000]

private noncomputable def obstructionVec₂ : Fin 5 → ℝ :=
  ![10329 / 100000, 9177 / 100000, 64827 / 100000, 6853 / 100000, 8814 / 100000]

private lemma obstructionLaw₁_eq : obstructionLaw₁ = obstructionVec₁ ∘ (ZMod.finEquiv 5).symm :=
  rfl

private lemma obstructionLaw₂_eq : obstructionLaw₂ = obstructionVec₂ ∘ (ZMod.finEquiv 5).symm :=
  rfl

@[simp] theorem obstructionLaw₁_zero : obstructionLaw₁ 0 = 10910 / 100000 := by
  simp [obstructionLaw₁_eq, obstructionVec₁]

@[simp] theorem obstructionLaw₁_one : obstructionLaw₁ 1 = 63824 / 100000 := by
  simp [obstructionLaw₁_eq, obstructionVec₁]

@[simp] theorem obstructionLaw₁_two : obstructionLaw₁ 2 = 9750 / 100000 := by
  rw [obstructionLaw₁_eq, Function.comp_apply, show (ZMod.finEquiv 5).symm 2 = 2 by decide]
  simp [obstructionVec₁]

@[simp] theorem obstructionLaw₁_three : obstructionLaw₁ 3 = 7809 / 100000 := by
  rw [obstructionLaw₁_eq, Function.comp_apply, show (ZMod.finEquiv 5).symm 3 = 3 by decide]
  simp [obstructionVec₁]

@[simp] theorem obstructionLaw₁_four : obstructionLaw₁ 4 = 7707 / 100000 := by
  rw [obstructionLaw₁_eq, Function.comp_apply, show (ZMod.finEquiv 5).symm 4 = 4 by decide]
  simp [obstructionVec₁]

@[simp] theorem obstructionLaw₂_zero : obstructionLaw₂ 0 = 10329 / 100000 := by
  simp [obstructionLaw₂_eq, obstructionVec₂]

@[simp] theorem obstructionLaw₂_one : obstructionLaw₂ 1 = 9177 / 100000 := by
  simp [obstructionLaw₂_eq, obstructionVec₂]

@[simp] theorem obstructionLaw₂_two : obstructionLaw₂ 2 = 64827 / 100000 := by
  rw [obstructionLaw₂_eq, Function.comp_apply, show (ZMod.finEquiv 5).symm 2 = 2 by decide]
  simp [obstructionVec₂]

@[simp] theorem obstructionLaw₂_three : obstructionLaw₂ 3 = 6853 / 100000 := by
  rw [obstructionLaw₂_eq, Function.comp_apply, show (ZMod.finEquiv 5).symm 3 = 3 by decide]
  simp [obstructionVec₂]

@[simp] theorem obstructionLaw₂_four : obstructionLaw₂ 4 = 8814 / 100000 := by
  rw [obstructionLaw₂_eq, Function.comp_apply, show (ZMod.finEquiv 5).symm 4 = 4 by decide]
  simp [obstructionVec₂]

private lemma mem_naiveSpreadRegion_fin5_iff {f : Fin 5 → ℝ}
    (π : Equiv.Perm (Fin 5)) (hπ : Antitone (f ∘ π)) :
    f ∈ naiveSpreadRegion (Fin 5) ↔
      ((∀ i : Fin 5, 0 ≤ f i) ∧ ∑ i : Fin 5, f i = 1) ∧
        f (π 0) - f (π 4) ≤ (1 - f (π 1)) ^ 5 := by
  let σ : Fin (Fintype.card (Fin 5)) ≃ Fin 5 := (finCongr (Fintype.card_fin 5)).trans π
  have hσ : Antitone (f ∘ σ) := fun i j hij ↦ hπ (Fin.le_iff_val_le_val.mpr hij)
  have hsort := sortedAtoms_eq_of_equiv_antitone (μ := f) σ hσ
  have hk1 : 1 ≤ Fintype.card (Fin 5) := by rw [Fintype.card_fin]; decide
  have hk2 : 2 ≤ Fintype.card (Fin 5) := by rw [Fintype.card_fin]; decide
  have hmax : largestAtom f = f (π 0) := by
    rw [largestAtom_eq_sortedAtoms f hk1, hsort]
    simp [σ]
  have hsec : secondLargestAtom f = f (π 1) := by
    rw [secondLargestAtom_eq_sortedAtoms f hk2, hsort]
    simp [σ]
  have hmin : smallestAtom f = f (π 4) := by
    rw [smallestAtom_eq_sortedAtoms f hk1, hsort]
    simp [σ, Fintype.card_fin]
  rw [mem_naiveSpreadRegion_iff, mem_probSimplex_iff, Fintype.card_fin, hmax, hsec, hmin]

private def sortPerm₁ : Equiv.Perm (Fin 5) where
  toFun := ![1, 0, 2, 3, 4]
  invFun := ![1, 0, 2, 3, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def sortPerm₂ : Equiv.Perm (Fin 5) where
  toFun := ![2, 0, 1, 4, 3]
  invFun := ![1, 2, 0, 4, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def sortPermProd : Equiv.Perm (Fin 5) where
  toFun := ![2, 0, 4, 1, 3]
  invFun := ![1, 3, 0, 4, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private noncomputable def obstructionProdVec : Fin 5 → ℝ :=
  ![2011210610 / 10000000000, 1226693139 / 10000000000, 4348638795 / 10000000000,
    1094607254 / 10000000000, 1318850202 / 10000000000]

private lemma mulConv_obstructionVec_eq :
    mulConv obstructionVec₁ obstructionVec₂ = obstructionProdVec := by
  ext k
  rw [mulConv_apply]
  simp only [Fin.sum_univ_five]
  fin_cases k <;> simp (config := { decide := true }) [obstructionVec₁, obstructionVec₂,
    obstructionProdVec] <;> norm_num

/-- The first five-element rational law `obstructionLaw₁` belongs to
`naiveSpreadRegion (ZMod 5)`. -/
theorem obstructionLaw₁_mem_naiveSpreadRegion :
    obstructionLaw₁ ∈ naiveSpreadRegion (ZMod 5) := by
  rw [← comp_equiv_mem_naiveSpreadRegion_iff (ZMod.finEquiv 5).toEquiv]
  have hcomp : obstructionLaw₁ ∘ (ZMod.finEquiv 5).toEquiv = obstructionVec₁ := by
    ext i
    simp [obstructionLaw₁_eq]
  rw [hcomp]
  have hanti : Antitone (obstructionVec₁ ∘ sortPerm₁) :=
    Fin.antitone_iff_succ_le.mpr fun i ↦ by
      fin_cases i <;> simp [obstructionVec₁, sortPerm₁] <;> norm_num
  rw [mem_naiveSpreadRegion_fin5_iff sortPerm₁ hanti, Fin.sum_univ_five]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp [obstructionVec₁] <;> norm_num
  · simp [obstructionVec₁]
    norm_num
  · simp [obstructionVec₁, sortPerm₁]
    norm_num

/-- The second five-element rational law `obstructionLaw₂` belongs to
`naiveSpreadRegion (ZMod 5)`. -/
theorem obstructionLaw₂_mem_naiveSpreadRegion :
    obstructionLaw₂ ∈ naiveSpreadRegion (ZMod 5) := by
  rw [← comp_equiv_mem_naiveSpreadRegion_iff (ZMod.finEquiv 5).toEquiv]
  have hcomp : obstructionLaw₂ ∘ (ZMod.finEquiv 5).toEquiv = obstructionVec₂ := by
    ext i
    simp [obstructionLaw₂_eq]
  rw [hcomp]
  have hanti : Antitone (obstructionVec₂ ∘ sortPerm₂) :=
    Fin.antitone_iff_succ_le.mpr fun i ↦ by
      fin_cases i <;> simp [obstructionVec₂, sortPerm₂] <;> norm_num
  rw [mem_naiveSpreadRegion_fin5_iff sortPerm₂ hanti, Fin.sum_univ_five]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp [obstructionVec₂] <;> norm_num
  · simp [obstructionVec₂]
    norm_num
  · simp [obstructionVec₂, sortPerm₂]
    norm_num

/-- The multiplicative convolution `mulConv obstructionLaw₁ obstructionLaw₂` over `ZMod 5` does
not belong to `naiveSpreadRegion (ZMod 5)`. -/
theorem mulConv_obstructionLaws_not_mem_naiveSpreadRegion :
    mulConv obstructionLaw₁ obstructionLaw₂ ∉ naiveSpreadRegion (ZMod 5) := by
  rw [← comp_equiv_mem_naiveSpreadRegion_iff (ZMod.finEquiv 5).toEquiv]
  have hcomp₁ : obstructionLaw₁ ∘ (ZMod.finEquiv 5).toMulEquiv = obstructionVec₁ := by
    ext i
    simp [obstructionLaw₁_eq]
  have hcomp₂ : obstructionLaw₂ ∘ (ZMod.finEquiv 5).toMulEquiv = obstructionVec₂ := by
    ext i
    simp [obstructionLaw₂_eq]
  have hprod :
      mulConv obstructionLaw₁ obstructionLaw₂ ∘ (ZMod.finEquiv 5).toEquiv =
        obstructionProdVec := by
    change mulConv obstructionLaw₁ obstructionLaw₂ ∘ (ZMod.finEquiv 5).toMulEquiv = _
    rw [mulConv_comp_mulEquiv, hcomp₁, hcomp₂, mulConv_obstructionVec_eq]
  rw [hprod]
  have hanti : Antitone (obstructionProdVec ∘ sortPermProd) :=
    Fin.antitone_iff_succ_le.mpr fun i ↦ by
      fin_cases i <;> simp [obstructionProdVec, sortPermProd] <;> norm_num
  rw [mem_naiveSpreadRegion_fin5_iff sortPermProd hanti]
  intro hmem
  have hineq := hmem.2
  simp only [obstructionProdVec, sortPermProd] at hineq
  norm_num at hineq

/-- Over `ZMod 5`, both `obstructionLaw₁` and `obstructionLaw₂` satisfy the extremal-atom spread
inequality defining `naiveSpreadRegion (ZMod 5)`, whereas their multiplicative convolution does
not. -/
theorem naiveSpreadRegion_not_mulConv_closed_zmod5 :
    obstructionLaw₁ ∈ naiveSpreadRegion (ZMod 5) ∧
      obstructionLaw₂ ∈ naiveSpreadRegion (ZMod 5) ∧
      mulConv obstructionLaw₁ obstructionLaw₂ ∉ naiveSpreadRegion (ZMod 5) :=
  ⟨obstructionLaw₁_mem_naiveSpreadRegion,
    obstructionLaw₂_mem_naiveSpreadRegion,
    mulConv_obstructionLaws_not_mem_naiveSpreadRegion⟩

end Papers.arxiv_2608_00081

end
