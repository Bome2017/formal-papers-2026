module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Papers.arxiv_2605_06854.SymmetricTensors

/-!
# Affine, Irreducible, and Non-Degenerate Conic Varieties, Polynomial Maps, and Generic Properties

Coordinate-free polynomial maps, affine, irreducible, and conic varieties, order-`d`
non-degeneracy, the symmetric rank-one variety $\mathcal{X}_{\mathrm{sep}}^\vee$, and Zariski
generic properties of Kang and Yang (`arXiv:2605.06854v1`, Sections 3 and 4) under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».IsPolynomialMap`, `Papers.«arxiv-2605.06854».IsAffineVariety`,
  `Papers.«arxiv-2605.06854».closure_zariski_subtype_eq`,
  `Papers.«arxiv-2605.06854».image_closure_zariski_subtype_eq`,
  `Papers.«arxiv-2605.06854».closure_subset_zariskiClosure`,
  `Papers.«arxiv-2605.06854».IsIrreducibleVariety`: polynomial maps, affine and irreducible
  varieties, and subspace vs. ambient Zariski closure.
- `Papers.«arxiv-2605.06854».IsConicVariety`,
  `Papers.«arxiv-2605.06854».IsNonDegenerateConicVariety`,
  `Papers.«arxiv-2605.06854».isNonDegenerateConicVariety_one_iff_span_eq_top`,
  `Papers.«arxiv-2605.06854».symmRankOneVariety`,
  `Papers.«arxiv-2605.06854».isNonDegenerateConicVariety_one_symmRankOneVariety`: conic varieties,
  order-`d` non-degeneracy, and order-1 non-degeneracy of $\mathcal{X}_{\mathrm{sep}}^\vee$.
- `Papers.«arxiv-2605.06854».HoldsGenericallyOn`,
  `Papers.«arxiv-2605.06854».HoldsGenericallyOn.dense_euclidean_univ`,
  `Papers.«arxiv-2605.06854».HoldsGenericallyOn.comp_isPolynomialMap`,
  `Papers.«arxiv-2605.06854».HoldsGenericallyOn.and`,
  `Papers.«arxiv-2605.06854».HoldsGenericallyOn.forall_finset`: Zariski genericity, polynomial
  pullback, and finite conjunction.

## Source correspondence

- `sections/preliminary.tex` (`\label{sec:pre}`,
  `\eqref{eq:pre:sym-prod-tensor}`).
- `sections/simplex.tex` (`\label{lem:sim:generic-polymap}`,
  `\label{lem:sim:generic-conjuction}`).

-/
@[expose] public section
namespace Papers.arxiv_2605_06854
open AlgebraicGeometry MvPolynomial Set
/-! ### Coordinate-free polynomial maps and Zariski / Euclidean continuity -/
section PolynomialMaps
private lemma eval_aeval_eq {σ τ : Type*} (x : σ → ℝ) (g : τ → MvPolynomial σ ℝ)
    (q : MvPolynomial τ ℝ) : eval x (aeval g q) = eval (fun j ↦ eval x (g j)) q := by
  induction q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X _ _ ih => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ih]
private noncomputable def linCoordPolys {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)) : τ → MvPolynomial σ ℝ :=
  fun j ↦ ∑ i : σ, C (L (Pi.single i 1) j) * MvPolynomial.X i
private lemma eval_linCoordPolys {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)) (x : σ → ℝ) (j : τ) : eval x (linCoordPolys L j) = L x j := by
  have hx : x = ∑ i : σ, x i • Pi.single (M := fun _ : σ ↦ ℝ) i 1 := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hx]; simp [map_sum, map_smul, smul_eq_mul]
  rw [linCoordPolys, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
private lemma eval_linCoordPolys_basis {V σ τ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype σ] [DecidableEq σ] [Finite τ] (b₁ : Module.Basis σ ℝ V) (b₂ : Module.Basis τ ℝ V)
    (v : V) : (fun j : τ ↦ eval (b₁.repr v)
      (linCoordPolys (b₂.equivFun.toLinearMap ∘ₗ b₁.equivFun.symm.toLinearMap) j)) = b₂.repr v := by
  ext j; simpa [Module.Basis.equivFun_apply] using
    eval_linCoordPolys (b₂.equivFun.toLinearMap ∘ₗ b₁.equivFun.symm.toLinearMap) (b₁.equivFun v) j
private lemma isHomogeneous_linCoordPolys {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)) (j : τ) : (linCoordPolys L j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun _ _ ↦ isHomogeneous_C_mul_X _ _
private lemma continuous_eval_mvPoly {σ : Type*} (p : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (continuous_const : Continuous fun _ : σ → ℝ ↦ a)
  | add _ _ h₁ h₂ =>
    simpa only [map_add, Function.comp_def] using continuous_add.comp (h₁.prodMk h₂)
  | mul_X _ i ih => simpa only [map_mul, eval_X, Function.comp_def] using
      continuous_mul.comp (ih.prodMk (continuous_apply i))
private lemma continuous_sum_finset {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : M))
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).prodMk
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha, Function.comp_def] using continuous_add.comp h
private lemma prod_finset_mem_homogeneous {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (s : Finset (Fin r)) (v : Fin r → V) (f : Fin r → ℕ) :
    (∏ j ∈ s, SymmetricAlgebra.ι ℝ V (v j) ^ f j) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ V (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]; refine SetLike.mul_mem_graded ?_ ih
    simpa only [smul_eq_mul, mul_one] using
      SetLike.pow_mem_graded (f a) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℝ V (v a))
private lemma exists_poly_repr_transfer {W V σ₁ σ₂ τ₁ τ₂ : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V] [Finite σ₁] [Finite σ₂] [Finite τ₁] [Finite τ₂]
    (bW₁ : Module.Basis σ₁ ℝ W) (bW₂ : Module.Basis σ₂ ℝ W) (bV₁ : Module.Basis τ₁ ℝ V)
    (bV₂ : Module.Basis τ₂ ℝ V) {f : W → V}
    (h : ∃ p : τ₁ → MvPolynomial σ₁ ℝ, ∀ w : W, ∀ k, bV₁.repr (f w) k = eval (bW₁.repr w) (p k)) :
    ∃ q : τ₂ → MvPolynomial σ₂ ℝ, ∀ w : W, ∀ i, bV₂.repr (f w) i = eval (bW₂.repr w) (q i) := by
  cases nonempty_fintype σ₂; cases nonempty_fintype τ₁; classical
  obtain ⟨p, hp⟩ := h; let LW := bW₁.equivFun.toLinearMap ∘ₗ bW₂.equivFun.symm.toLinearMap
  let LV := bV₂.equivFun.toLinearMap ∘ₗ bV₁.equivFun.symm.toLinearMap
  refine ⟨fun i ↦ aeval (fun k ↦ aeval (linCoordPolys LW) (p k)) (linCoordPolys LV i), fun w i ↦ ?_⟩
  have hmid (k : τ₁) : eval (bW₂.repr w) (aeval (linCoordPolys LW) (p k)) = bV₁.repr (f w) k := by
    rw [eval_aeval_eq, eval_linCoordPolys_basis bW₂ bW₁ w, ← hp w k]
  rw [eval_aeval_eq, funext hmid]; exact (congrFun (eval_linCoordPolys_basis bV₁ bV₂ (f w)) i).symm
variable {U W V V₁ V₂ : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
/-- Coordinate-free polynomial map $f : W \to V$ between finite-dimensional $\mathbb{R}$-spaces. -/
def IsPolynomialMap (f : W → V) : Prop :=
  ∃ p : Fin (Module.finrank ℝ V) → MvPolynomial (Fin (Module.finrank ℝ W)) ℝ,
    ∀ w i, (Module.finBasis ℝ V).repr (f w) i = eval ((Module.finBasis ℝ W).repr w) (p i)
/-- Definitional formula for `IsPolynomialMap`. -/
theorem isPolynomialMap_def (f : W → V) : IsPolynomialMap f =
    ∃ p : Fin (Module.finrank ℝ V) → MvPolynomial (Fin (Module.finrank ℝ W)) ℝ,
      ∀ w i, (Module.finBasis ℝ V).repr (f w) i = eval ((Module.finBasis ℝ W).repr w) (p i) := rfl
@[simp] theorem isPolynomialMap_iff {f : W → V} : IsPolynomialMap f ↔
    ∃ p : Fin (Module.finrank ℝ V) → MvPolynomial (Fin (Module.finrank ℝ W)) ℝ,
      ∀ w i, (Module.finBasis ℝ V).repr (f w) i =
        eval ((Module.finBasis ℝ W).repr w) (p i) := Iff.rfl
/-- Basis-independence of `IsPolynomialMap`. -/
theorem isPolynomialMap_iff_basis {σ τ : Type*} [Finite σ] [Finite τ] (bW : Module.Basis σ ℝ W)
    (bV : Module.Basis τ ℝ V) {f : W → V} : IsPolynomialMap f ↔
      ∃ p : τ → MvPolynomial σ ℝ, ∀ w : W, ∀ i : τ, bV.repr (f w) i = eval (bW.repr w) (p i) :=
  ⟨exists_poly_repr_transfer (Module.finBasis ℝ W) bW (Module.finBasis ℝ V) bV,
    exists_poly_repr_transfer bW (Module.finBasis ℝ W) bV (Module.finBasis ℝ V)⟩
/-- The identity map is a polynomial map. -/
theorem isPolynomialMap_id : IsPolynomialMap (id : W → W) := ⟨fun i ↦ X i, fun _ _ ↦ by simp⟩
/-- Every constant map is a polynomial map. -/
theorem isPolynomialMap_const (v₀ : V) : IsPolynomialMap (fun _ : W ↦ v₀) :=
  ⟨fun i ↦ C ((Module.finBasis ℝ V).repr v₀ i), fun _ _ ↦ by simp⟩
/-- Every $\mathbb{R}$-linear map between finite-dimensional spaces is a polynomial map. -/
theorem LinearMap.isPolynomialMap (L : W →ₗ[ℝ] V) : IsPolynomialMap L := by
  let bW := Module.finBasis ℝ W; let bV := Module.finBasis ℝ V
  let M := bV.equivFun.toLinearMap ∘ₗ L ∘ₗ bW.equivFun.symm.toLinearMap
  exact ⟨linCoordPolys M, fun w i ↦ by
    simpa [M, Module.Basis.equivFun_apply] using (eval_linCoordPolys M (bW.equivFun w) i).symm⟩
/-- Polynomial maps are closed under composition. -/
theorem IsPolynomialMap.comp {g : W → V} {f : U → W} (hg : IsPolynomialMap g)
    (hf : IsPolynomialMap f) : IsPolynomialMap (g ∘ f) := by
  obtain ⟨pg, hpg⟩ := hg; obtain ⟨pf, hpf⟩ := hf; exact ⟨fun i ↦ aeval pf (pg i), fun u i ↦ by
    rw [Function.comp_apply, hpg (f u) i, eval_aeval_eq, funext (hpf u)]⟩
/-- Sum of two polynomial maps is a polynomial map. -/
theorem IsPolynomialMap.add {f g : W → V} (hf : IsPolynomialMap f) (hg : IsPolynomialMap g) :
    IsPolynomialMap (fun w ↦ f w + g w) := by
  obtain ⟨pf, hpf⟩ := hf; obtain ⟨pg, hpg⟩ := hg
  exact ⟨fun i ↦ pf i + pg i, fun w i ↦ by simp [hpf w i, hpg w i]⟩
/-- Negation of a polynomial map is a polynomial map. -/
theorem IsPolynomialMap.neg {f : W → V} (hf : IsPolynomialMap f) :
    IsPolynomialMap (fun w ↦ -f w) := by obtain ⟨p, hp⟩ := hf; exact ⟨-p, fun w i ↦ by simp [hp]⟩
/-- Difference of two polynomial maps is a polynomial map. -/
theorem IsPolynomialMap.sub {f g : W → V} (hf : IsPolynomialMap f) (hg : IsPolynomialMap g) :
    IsPolynomialMap (fun w ↦ f w - g w) := by simpa only [sub_eq_add_neg] using hf.add hg.neg
/-- Finite sum of polynomial maps is a polynomial map. -/
theorem IsPolynomialMap.sum {α : Type*} (s : Finset α) {f : α → W → V}
    (hf : ∀ a ∈ s, IsPolynomialMap (f a)) : IsPolynomialMap (fun w ↦ ∑ a ∈ s, f a w) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using isPolynomialMap_const (W := W) (0 : V)
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
/-- Scalar multiplication of a polynomial map by a scalar polynomial map is a polynomial map. -/
theorem IsPolynomialMap.smul {g : W → ℝ} {f : W → V} (hg : IsPolynomialMap g)
    (hf : IsPolynomialMap f) : IsPolynomialMap (fun w ↦ g w • f w) := by
  obtain ⟨pg, hpg⟩ := (isPolynomialMap_iff_basis (Module.finBasis ℝ W)
    (Module.Basis.singleton Unit ℝ)).mp hg
  obtain ⟨pf, hpf⟩ := hf; refine ⟨fun i ↦ pg () * pf i, fun w i ↦ ?_⟩
  have hg_val : g w = eval ((Module.finBasis ℝ W).repr w) (pg ()) := by simpa using hpg w ()
  simp [hg_val, hpf w i]
/-- Product of two scalar-valued polynomial maps is a polynomial map. -/
theorem IsPolynomialMap.mul {f g : W → ℝ} (hf : IsPolynomialMap f) (hg : IsPolynomialMap g) :
    IsPolynomialMap (fun w ↦ f w * g w) := by simpa only [smul_eq_mul] using hf.smul hg
/-- Pairing of two polynomial maps into a Cartesian product is a polynomial map. -/
theorem IsPolynomialMap.prodMk {f : W → V₁} {g : W → V₂} (hf : IsPolynomialMap f)
    (hg : IsPolynomialMap g) : IsPolynomialMap (fun w ↦ (f w, g w)) := by
  convert ((LinearMap.isPolynomialMap (LinearMap.inl ℝ V₁ V₂)).comp hf).add
    ((LinearMap.isPolynomialMap (LinearMap.inr ℝ V₁ V₂)).comp hg) using 1; ext w <;> simp
/-- First projection of a product is a polynomial map. -/
theorem isPolynomialMap_fst : IsPolynomialMap (Prod.fst : V₁ × V₂ → V₁) :=
  LinearMap.isPolynomialMap (LinearMap.fst ℝ V₁ V₂)
/-- Second projection of a product is a polynomial map. -/
theorem isPolynomialMap_snd : IsPolynomialMap (Prod.snd : V₁ × V₂ → V₂) :=
  LinearMap.isPolynomialMap (LinearMap.snd ℝ V₁ V₂)
/-- Finite family of polynomial maps into a dependent Pi space is a polynomial map. -/
theorem IsPolynomialMap.pi {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {f : (i : ι) → W → E i} (hf : ∀ i, IsPolynomialMap (f i)) :
    IsPolynomialMap (fun w i ↦ f i w) := by
  cases nonempty_fintype ι; classical
  have heq : (fun w i ↦ f i w) = fun w ↦ ∑ i : ι, LinearMap.single ℝ E i (f i w) := by
    funext w i; simp [Finset.sum_apply]
  rw [heq]; exact IsPolynomialMap.sum Finset.univ fun i _ ↦
    (LinearMap.isPolynomialMap (LinearMap.single ℝ E i)).comp (hf i)
/-- Pure symmetric power $u \mapsto u^{\otimes d}$ is a polynomial map. -/
theorem isPolynomialMap_pureSymmTensor (d : ℕ) : IsPolynomialMap (pureSymmTensor (V := V) d) := by
  let b := Module.finBasis ℝ V; rw [isPolynomialMap_iff_basis b (symmScaledBasisOfBasis b d)]
  exact ⟨fun α ↦ monomial (Finsupp.equivFunOnFinite.symm α.1) 1, fun v α ↦ by
    rw [symmScaledBasisOfBasis_repr_pureSymmTensor, eval_monomial_eq_multiPower]⟩
/-- Graded symmetric multiplication $(z_1, z_2) \mapsto z_1 \vee z_2$ is a polynomial map. -/
theorem isPolynomialMap_symmMul {d₁ d₂ : ℕ} :
    IsPolynomialMap (fun p : SymmTensor V d₁ × SymmTensor V d₂ ↦ symmMul p.1 p.2) := by
  let b := Module.finBasis ℝ V; let b₁ := symmBasisOfBasis b d₁; let b₂ := symmBasisOfBasis b d₂
  have heq : (fun p : SymmTensor V d₁ × SymmTensor V d₂ ↦ symmMul p.1 p.2) =
      fun p ↦ ∑ α, ∑ β, ((b₁.coord α p.1 * b₂.coord β p.2) • symmMul (b₁ α) (b₂ β)) := by
    funext p; conv_lhs => rw [← b₁.sum_repr p.1, ← b₂.sum_repr p.2]
    rw [LinearMap.map_sum₂]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [LinearMap.map_smul₂, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, smul_smul]; rfl
  rw [heq]; refine IsPolynomialMap.sum Finset.univ fun α _ ↦
    IsPolynomialMap.sum Finset.univ fun β _ ↦ (((LinearMap.isPolynomialMap (b₁.coord α)).comp
      isPolynomialMap_fst).mul ((LinearMap.isPolynomialMap (b₂.coord β)).comp
      isPolynomialMap_snd)).smul (isPolynomialMap_const (symmMul (b₁ α) (b₂ β)))
/-- Multi-index symmetric tuple product $v \mapsto v^{\vee \alpha}$ is a polynomial map. -/
theorem isPolynomialMap_symmTupleProd {r κ : ℕ} (α : HomogeneousIndex r κ) :
    IsPolynomialMap (fun v : Fin r → V ↦ symmTupleProd v α) := by
  suffices ∀ s : Finset (Fin r), IsPolynomialMap (fun v : Fin r → V ↦
      (symmToAlgebra (V := V) (∑ j ∈ s, α.1 j)).symm ⟨∏ j ∈ s, SymmetricAlgebra.ι ℝ V (v j) ^ α.1 j,
        prod_finset_mem_homogeneous s v α.1⟩) by
    have hS := (LinearMap.isPolynomialMap (symmTensorCast α.2).toLinearMap).comp (this Finset.univ)
    convert hS using 1; funext v; rw [Function.comp_apply, LinearEquiv.coe_coe]
    apply ext_symmToAlgebra; rw [symmToAlgLinear_symmTupleProd, symmToAlgLinear_symmTensorCast,
      ← coe_symmToAlgebra_apply, LinearEquiv.apply_symm_apply]
  intro s; induction s using Finset.induction_on with
  | empty =>
    convert isPolynomialMap_const (W := Fin r → V)
      ((symmToAlgebra (V := V) (∑ j ∈ (∅ : Finset (Fin r)), α.1 j)).symm
        ⟨∏ j ∈ (∅ : Finset (Fin r)), SymmetricAlgebra.ι ℝ V (0 : V) ^ α.1 j,
          prod_finset_mem_homogeneous ∅ (fun _ ↦ 0) α.1⟩) using 1; funext v; congr 1
  | insert a s ha ih =>
    have hcast : ∑ j ∈ insert a s, α.1 j = α.1 a + ∑ j ∈ s, α.1 j := Finset.sum_insert ha
    have hstep := (LinearMap.isPolynomialMap (symmTensorCast hcast.symm).toLinearMap).comp
      (isPolynomialMap_symmMul.comp (((isPolynomialMap_pureSymmTensor (V := V) (α.1 a)).comp
        (LinearMap.isPolynomialMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ V) a))).prodMk
        ih))
    convert hstep using 1; funext v; dsimp only [Function.comp_apply]; rw [LinearEquiv.coe_coe]
    apply ext_symmToAlgebra; rw [← coe_symmToAlgebra_apply, LinearEquiv.apply_symm_apply,
      symmToAlgLinear_symmTensorCast, symmToAlgLinear_symmMul, symmToAlgLinear_pureSymmTensor,
      ← coe_symmToAlgebra_apply, LinearEquiv.apply_symm_apply]; exact Finset.prod_insert ha
/-- Every polynomial map is continuous with respect to `Module.zariskiTopology`. -/
theorem IsPolynomialMap.continuous_zariski {f : W → V} (hf : IsPolynomialMap f) :
    @Continuous W V (Module.zariskiTopology ℝ W) (Module.zariskiTopology ℝ V) f := by
  obtain ⟨p, hp⟩ := hf; let _ : TopologicalSpace W := Module.zariskiTopology ℝ W
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  let _ : TopologicalSpace (Fin (Module.finrank ℝ W) → ℝ) :=
    affineZariskiTopology ℝ (Fin (Module.finrank ℝ W))
  let _ : TopologicalSpace (Fin (Module.finrank ℝ V) → ℝ) :=
    affineZariskiTopology ℝ (Fin (Module.finrank ℝ V))
  let bW := Module.finBasis ℝ W; let bV := Module.finBasis ℝ V
  rw [Module.zariskiTopology_def ℝ V, continuous_induced_rng]
  have hcomp : bV.equivFun ∘ f = (fun x i ↦ aeval x (p i)) ∘ bW.equivFun := by
    funext w i; simpa [Module.Basis.equivFun_apply] using hp w i
  rw [hcomp]; have hpoly_cont : Continuous (fun x i ↦ aeval x (p i) :
      (Fin (Module.finrank ℝ W) → ℝ) → (Fin (Module.finrank ℝ V) → ℝ)) := by
    rw [continuous_iff_image_closure_subset_closure_image]; intro S
    rw [closure_affineZariski_eq_zariskiClosure, closure_affineZariski_eq_zariskiClosure]
    exact MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image p S
  exact hpoly_cont.comp (Module.isHomeomorph_zariski_of_linearEquiv bW.equivFun).continuous
private lemma IsPolynomialMap.continuous_of_equivFun [TopologicalSpace W] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {f : W → V} (hf : IsPolynomialMap f)
    (hbW : Continuous (Module.finBasis ℝ W).equivFun) : Continuous f := by
  obtain ⟨p, hp⟩ := hf; let bW := Module.finBasis ℝ W; let bV := Module.finBasis ℝ V
  have hsum : f = fun w ↦ ∑ i, eval (bW.equivFun w) (p i) • bV i := by
    funext w; conv_lhs => rw [← bV.sum_repr (f w)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp w i]; rfl
  rw [hsum]; exact continuous_sum_finset _ fun i _ ↦
    ((continuous_eval_mvPoly (p i)).comp hbW).smul continuous_const
/-- Continuity of polynomial maps when the source carries the module topology. -/
theorem IsPolynomialMap.continuous_moduleTopology [TopologicalSpace W] [IsModuleTopology ℝ W]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {f : W → V}
    (hf : IsPolynomialMap f) : Continuous f := hf.continuous_of_equivFun
  (IsModuleTopology.continuous_of_linearMap (Module.finBasis ℝ W).equivFun.toLinearMap)
/-- Continuity of polynomial maps between finite-dimensional normed $\mathbb{R}$-vector spaces. -/
theorem IsPolynomialMap.continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : IsPolynomialMap f) : Continuous f := hf.continuous_of_equivFun
  (Module.finBasis ℝ E).equivFun.toLinearMap.continuous_of_finiteDimensional
end PolynomialMaps
/-! ### Affine varieties, closures, irreducibility, and finite products -/
section AffineAndIrreducibleVarieties
variable {V W V₁ V₂ : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
/-- Subset $X \subseteq V$ closed in `Module.zariskiTopology ℝ V`. -/
def IsAffineVariety (X : Set V) : Prop := @IsClosed V (Module.zariskiTopology ℝ V) X
/-- Definitional formula for `IsAffineVariety`. -/
theorem isAffineVariety_def (X : Set V) :
    IsAffineVariety X = @IsClosed V (Module.zariskiTopology ℝ V) X := rfl
@[simp] theorem isAffineVariety_iff {X : Set V} :
    IsAffineVariety X ↔ @IsClosed V (Module.zariskiTopology ℝ V) X := Iff.rfl
/-- Hilbert's basis theorem: $X \subseteq V$ is cut out by finitely many coordinate polynomials. -/
theorem isAffineVariety_iff_exists_finset_zeroLocus {X : Set V} :
    IsAffineVariety X ↔ ∃ S : Finset (MvPolynomial (Fin (Module.finrank ℝ V)) ℝ),
      X = {v : V | ∀ p ∈ S, eval ((Module.finBasis ℝ V).repr v) p = 0} := by
  let _ : TopologicalSpace (Fin (Module.finrank ℝ V) → ℝ) :=
    affineZariskiTopology ℝ (Fin (Module.finrank ℝ V))
  rw [IsAffineVariety, Module.zariskiTopology_def, isClosed_induced_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, hclosed, rfl⟩; obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.mp hclosed
    obtain ⟨S, hS⟩ := Ideal.fg_of_isNoetherianRing I
    exact ⟨S, by ext v; rw [← hS]; simp [MvPolynomial.zeroLocus_span, aeval_def, eval_eq]⟩
  · rintro ⟨S, rfl⟩; exact ⟨MvPolynomial.zeroLocus ℝ (Ideal.span (S : Set _)),
      isClosed_affineZariski_zeroLocus _,
      by ext v; simp [MvPolynomial.zeroLocus_span, aeval_def, eval_eq]⟩
/-- Any polynomial zero locus in coordinates with respect to a finite basis is an affine variety. -/
theorem isAffineVariety_of_zeroLocus_basis {σ : Type*} [Finite σ] (b : Module.Basis σ ℝ V)
    (S : Set (MvPolynomial σ ℝ)) : IsAffineVariety {v : V | ∀ p ∈ S, eval (b.repr v) p = 0} := by
  let _ : TopologicalSpace (σ → ℝ) := affineZariskiTopology ℝ σ
  rw [IsAffineVariety, Module.zariskiTopology_eq_induced b.equivFun, isClosed_induced_iff]
  exact ⟨MvPolynomial.zeroLocus ℝ (Ideal.span S), isClosed_affineZariski_zeroLocus _,
    by ext v; simp [MvPolynomial.zeroLocus_span, aeval_def, eval_eq]⟩
/-- The ambient vector space `Set.univ` is an affine variety. -/
theorem isAffineVariety_univ : IsAffineVariety (Set.univ : Set V) :=
  @isClosed_univ V (Module.zariskiTopology ℝ V)
/-- Intersection of two affine varieties is an affine variety. -/
theorem IsAffineVariety.inter {X₁ X₂ : Set V} (h₁ : IsAffineVariety X₁)
    (h₂ : IsAffineVariety X₂) : IsAffineVariety (X₁ ∩ X₂) :=
  @IsClosed.inter V X₁ X₂ (Module.zariskiTopology ℝ V) h₁ h₂
/-- Preimage of an affine variety under a polynomial map is an affine variety. -/
theorem IsAffineVariety.preimage_isPolynomialMap {X : Set V} (hX : IsAffineVariety X) {f : W → V}
    (hf : IsPolynomialMap f) : IsAffineVariety (f ⁻¹' X) :=
  @IsClosed.preimage W V (Module.zariskiTopology ℝ W) (Module.zariskiTopology ℝ V) f
    hf.continuous_zariski X hX
/-- Every linear subspace $K \le V$ is an affine variety. -/
theorem isAffineVariety_submodule (K : Submodule ℝ V) : IsAffineVariety (K : Set V) := by
  let _ : TopologicalSpace (Fin (Module.finrank ℝ V) → ℝ) :=
    affineZariskiTopology ℝ (Fin (Module.finrank ℝ V))
  rw [IsAffineVariety, Module.zariskiTopology_def, isClosed_induced_iff]
  exact ⟨(K.map (Module.finBasis ℝ V).equivFun.toLinearMap : Set _),
    isClosed_affineZariski_submodule _, by ext v; simp⟩
/-- Product of two affine varieties is an affine variety. -/
theorem IsAffineVariety.prod {X₁ : Set V₁} {X₂ : Set V₂} (h₁ : IsAffineVariety X₁)
    (h₂ : IsAffineVariety X₂) : IsAffineVariety (X₁ ×ˢ X₂) :=
  (h₁.preimage_isPolynomialMap isPolynomialMap_fst).inter
    (h₂.preimage_isPolynomialMap isPolynomialMap_snd)
/-- Finite Cartesian product of affine varieties in $\prod_i E_i$ is an affine variety. -/
theorem IsAffineVariety.pi {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : (i : ι) → Set (E i)} (hX : ∀ i, IsAffineVariety (X i)) :
    IsAffineVariety (Set.univ.pi X) := by
  let _ : TopologicalSpace (∀ i, E i) := Module.zariskiTopology ℝ (∀ i, E i)
  have heq : Set.univ.pi X = ⋂ i, (LinearMap.proj (R := ℝ) (φ := E) i) ⁻¹' X i := by ext x; simp
  rw [IsAffineVariety, heq]; exact isClosed_iInter fun i ↦
    (hX i).preimage_isPolynomialMap (LinearMap.isPolynomialMap (LinearMap.proj (R := ℝ) (φ := E) i))
/-- Subspace Zariski closure on $X$ equals `Subtype.val ⁻¹' closure_Z(A)` when $A \subseteq X$. -/
theorem closure_zariski_subtype_eq {X A : Set V} (hAX : A ⊆ X) :
    @closure X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V))
        (Subtype.val ⁻¹' A) = Subtype.val ⁻¹' (@closure V (Module.zariskiTopology ℝ V) A) := by
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Set.image_preimage_eq_of_subset (by simpa [Subtype.range_val] using hAX)]

/-- When $X \subseteq V$ is an affine variety and $A \subseteq X$, the ambient image of the subspace
Zariski closure of $A$ in $X$ equals the ambient Zariski closure of $A$ in $V$. -/
theorem image_closure_zariski_subtype_eq {X A : Set V} (hX : IsAffineVariety X) (hAX : A ⊆ X) :
    Subtype.val '' (@closure X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V))
      (Subtype.val ⁻¹' A)) = @closure V (Module.zariskiTopology ℝ V) A := by
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  rw [closure_zariski_subtype_eq hAX]
  exact Set.image_preimage_eq_of_subset (by simpa [Subtype.range_val] using closure_minimal hAX hX)
/-- Every affine variety in a finite-dimensional normed $\mathbb{R}$-space is Euclidean-closed. -/
theorem IsAffineVariety.isClosed_euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hX : IsAffineVariety X) : IsClosed X := by
  obtain ⟨S, rfl⟩ := isAffineVariety_iff_exists_finset_zeroLocus.mp hX
  have heq : {v : E | ∀ p ∈ S, eval ((Module.finBasis ℝ E).repr v) p = 0} =
      ⋂ p ∈ S, {v : E | eval ((Module.finBasis ℝ E).equivFun v) p = 0} := by ext v; simp
  rw [heq]; have hb := (Module.finBasis ℝ E).equivFun.toLinearMap.continuous_of_finiteDimensional
  exact isClosed_biInter fun p _ ↦ isClosed_eq ((continuous_eval_mvPoly p).comp hb) continuous_const
/-- Euclidean closure is contained in the Zariski closure on any finite-dimensional normed space. -/
theorem closure_subset_zariskiClosure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Set E) : closure A ⊆ @closure E (Module.zariskiTopology ℝ E) A :=
  closure_minimal (@subset_closure E (Module.zariskiTopology ℝ E) A)
    (IsAffineVariety.isClosed_euclidean (@isClosed_closure E (Module.zariskiTopology ℝ E) A))
/-- Irreducible affine variety $X \subseteq V$: Zariski-closed and Zariski-irreducible. -/
def IsIrreducibleVariety (X : Set V) : Prop :=
  IsAffineVariety X ∧ @IsIrreducible V (Module.zariskiTopology ℝ V) X
/-- Definitional formula for `IsIrreducibleVariety`. -/
theorem isIrreducibleVariety_def (X : Set V) : IsIrreducibleVariety X =
    (IsAffineVariety X ∧ @IsIrreducible V (Module.zariskiTopology ℝ V) X) := rfl
@[simp] theorem isIrreducibleVariety_iff {X : Set V} : IsIrreducibleVariety X ↔
    IsAffineVariety X ∧ @IsIrreducible V (Module.zariskiTopology ℝ V) X := Iff.rfl
/-- The ambient vector space `Set.univ` is an irreducible variety. -/
theorem isIrreducibleVariety_univ : IsIrreducibleVariety (Set.univ : Set V) := by
  refine ⟨isAffineVariety_univ, ⟨⟨0, trivial⟩, ?_⟩⟩
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  have : IrreducibleSpace V := Module.irreducibleSpace_zariski
  exact PreirreducibleSpace.isPreirreducible_univ
private lemma isIrreducible_zariski_prod {X₁ : Set V₁} {X₂ : Set V₂}
    (h₁ : @IsIrreducible V₁ (Module.zariskiTopology ℝ V₁) X₁)
    (h₂ : @IsIrreducible V₂ (Module.zariskiTopology ℝ V₂) X₂) :
    @IsIrreducible (V₁ × V₂) (Module.zariskiTopology ℝ (V₁ × V₂)) (X₁ ×ˢ X₂) := by
  let _ : TopologicalSpace V₁ := Module.zariskiTopology ℝ V₁
  let _ : TopologicalSpace V₂ := Module.zariskiTopology ℝ V₂
  let _ : TopologicalSpace (V₁ × V₂) := Module.zariskiTopology ℝ (V₁ × V₂)
  refine ⟨h₁.1.prod h₂.1, fun U₁ U₂ hU₁ hU₂ hne₁ hne₂ ↦ ?_⟩
  have hL (x₂ : V₂) : Continuous (fun x₁ : V₁ ↦ (x₁, x₂)) :=
    (isPolynomialMap_id.prodMk (isPolynomialMap_const x₂)).continuous_zariski
  have hR (x₁ : V₁) : Continuous (fun x₂ : V₂ ↦ (x₁, x₂)) :=
    ((isPolynomialMap_const x₁).prodMk isPolynomialMap_id).continuous_zariski
  obtain ⟨⟨a₁, a₂⟩, ⟨ha₁X, ha₂X⟩, haU₁⟩ := hne₁; obtain ⟨⟨b₁, b₂⟩, ⟨hb₁X, hb₂X⟩, hbU₂⟩ := hne₂
  obtain ⟨x₁, hx₁X, hx₁A₁, hx₁A₂⟩ := h₁.2
    (⋃ x₂ ∈ X₂, (fun x₁ ↦ (x₁, x₂)) ⁻¹' U₁) (⋃ x₂ ∈ X₂, (fun x₁ ↦ (x₁, x₂)) ⁻¹' U₂)
    (isOpen_biUnion fun x₂ _ ↦ hU₁.preimage (hL x₂))
    (isOpen_biUnion fun x₂ _ ↦ hU₂.preimage (hL x₂))
    ⟨a₁, ha₁X, Set.mem_biUnion ha₂X haU₁⟩ ⟨b₁, hb₁X, Set.mem_biUnion hb₂X hbU₂⟩
  obtain ⟨y₁, hy₁X, hy₁U₁⟩ := Set.mem_iUnion₂.mp hx₁A₁
  obtain ⟨y₂, hy₂X, hy₂U₂⟩ := Set.mem_iUnion₂.mp hx₁A₂
  obtain ⟨x₂, hx₂X, hx₂U₁, hx₂U₂⟩ := h₂.2 ((fun z ↦ (x₁, z)) ⁻¹' U₁) ((fun z ↦ (x₁, z)) ⁻¹' U₂)
    (hU₁.preimage (hR x₁)) (hU₂.preimage (hR x₁)) ⟨y₁, hy₁X, hy₁U₁⟩ ⟨y₂, hy₂X, hy₂U₂⟩
  exact ⟨(x₁, x₂), ⟨hx₁X, hx₂X⟩, hx₂U₁, hx₂U₂⟩
/-- Product of two irreducible varieties is an irreducible variety. -/
theorem IsIrreducibleVariety.prod {X₁ : Set V₁} {X₂ : Set V₂} (h₁ : IsIrreducibleVariety X₁)
    (h₂ : IsIrreducibleVariety X₂) : IsIrreducibleVariety (X₁ ×ˢ X₂) :=
  ⟨h₁.1.prod h₂.1, isIrreducible_zariski_prod h₁.2 h₂.2⟩
/-- Finite Cartesian product of irreducible varieties in $\prod_i E_i$ is an irreducible variety. -/
theorem IsIrreducibleVariety.pi {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {X : (i : ι) → Set (E i)} (hX : ∀ i, IsIrreducibleVariety (X i)) :
    IsIrreducibleVariety (Set.univ.pi X) := by
  refine ⟨IsAffineVariety.pi fun i ↦ (hX i).1, ?_⟩; cases nonempty_fintype ι; classical
  suffices ∀ s : Finset ι, @IsIrreducible (∀ i, E i) (Module.zariskiTopology ℝ (∀ i, E i))
      {x | ∀ i ∈ s, x i ∈ X i} by
    have heq : Set.univ.pi X = {x | ∀ i ∈ (Finset.univ : Finset ι), x i ∈ X i} := by ext x; simp
    rw [heq]; exact this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using (isIrreducibleVariety_univ (V := ∀ i, E i)).2
  | insert a s ha ih =>
    let splitLin : E a × (∀ i, E i) →ₗ[ℝ] (∀ i, E i) :=
      { toFun := fun p i ↦ if h : i = a then h ▸ p.1 else p.2 i
        map_add' := fun p q ↦ by ext i; by_cases h : i = a <;> [subst h; skip] <;> simp [*]
        map_smul' := fun c p ↦ by ext i; by_cases h : i = a <;> [subst h; skip] <;> simp [*] }
    have himg : {x : ∀ i, E i | ∀ i ∈ insert a s, x i ∈ X i} =
        splitLin '' (X a ×ˢ {g | ∀ i ∈ s, g i ∈ X i}) := by
      ext x; refine ⟨fun hx ↦ ⟨(x a, x), ⟨hx a (Finset.mem_insert_self a s),
        fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)⟩, ?_⟩, ?_⟩
      · ext i; by_cases h : i = a <;> [subst h; skip] <;> simp [splitLin, *]
      · rintro ⟨⟨xa, g⟩, ⟨hxa, hg⟩, rfl⟩ i hi; rcases Finset.mem_insert.mp hi with rfl | his
        · simp [splitLin, hxa]
        · simpa [splitLin, show i ≠ a from fun hia ↦ ha (hia ▸ his)] using hg i his
    let _ : TopologicalSpace (E a × (∀ i, E i)) := Module.zariskiTopology ℝ (E a × (∀ i, E i))
    let _ : TopologicalSpace (∀ i, E i) := Module.zariskiTopology ℝ (∀ i, E i)
    rw [himg]; exact (isIrreducible_zariski_prod (hX a).2 ih).image splitLin
      splitLin.continuous_zariski.continuousOn
end AffineAndIrreducibleVarieties
/-! ### Conic varieties, order-`d` non-degeneracy, and the symmetric rank-one variety -/
section ConicVarietiesAndRankOne
private lemma eval_smul_of_isHomogeneous {σ : Type*} {p : MvPolynomial σ ℝ} {m : ℕ}
    (hp : p.IsHomogeneous m) (c : ℝ) (x : σ → ℝ) : eval (c • x) p = c ^ m * eval x p := by
  have heq : (c • x) = fun i ↦ eval x (C c * MvPolynomial.X i) := by ext i; simp
  rw [heq, ← eval_aeval_eq]
  have hhom : aeval (fun i : σ ↦ C c * (MvPolynomial.X i : MvPolynomial σ ℝ)) p =
      C (c ^ m) * p := by
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, mul_add]
    | monomial d r hd =>
      have hsum : ∑ i ∈ d.support, d i = m := by
        change d.degree = m; rwa [Finsupp.degree_eq_weight_one]
      rw [aeval_monomial, algebraMap_eq]
      have hprod : (d.prod fun i k ↦ (C c * (MvPolynomial.X i : MvPolynomial σ ℝ)) ^ k) =
          C (c ^ m) * d.prod (fun n e ↦ (MvPolynomial.X n : MvPolynomial σ ℝ) ^ e) := by
        simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
          Finset.prod_pow_eq_pow_sum, hsum]
      rw [hprod, ← mul_assoc, mul_comm (C r) (C (c ^ m)), mul_assoc, ← monomial_eq]
  rw [hhom, map_mul, eval_C]
private lemma eval_add_of_isHomogeneous_one {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous 1) (x y : σ → ℝ) : eval (x + y) p = eval x p + eval y p := by
  have hp' : p ∈ Submodule.span ℝ (Set.range (MvPolynomial.X : σ → MvPolynomial σ ℝ)) := by
    rwa [← homogeneousSubmodule_one_eq_span_X]
  refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, map_add, ih₁, ih₂, add_add_add_comm])
    (fun _ _ _ ih ↦ by simp [Algebra.smul_def, ih, mul_add]) hp'
  rcases h with ⟨i, rfl⟩; simp
private lemma exists_dual_ne_zero_of_span_ne_top {M : Type*} [AddCommGroup M] [Module ℝ M]
    {S : Set M} (hS : Submodule.span ℝ S ≠ ⊤) :
    ∃ ℓ : Module.Dual ℝ M, ℓ ≠ 0 ∧ ∀ x ∈ S, ℓ x = 0 := by
  let K := Submodule.span ℝ S; obtain ⟨z₀, hz₀⟩ : ∃ z₀ : M, z₀ ∉ K := by
    by_contra! hall; exact hS (eq_top_iff.mpr fun z _ ↦ hall z)
  have hq_ne : K.mkQ z₀ ≠ 0 := fun h0 ↦ hz₀ ((Submodule.Quotient.mk_eq_zero K).mp h0)
  let bQ := Module.Basis.ofVectorSpace ℝ (M ⧸ K)
  obtain ⟨j, hj⟩ : ∃ j, bQ.repr (K.mkQ z₀) j ≠ 0 := by
    by_contra! hall
    exact hq_ne (bQ.repr.injective (Finsupp.ext fun k ↦ by rw [hall k, map_zero]; rfl))
  refine ⟨(bQ.coord j).comp K.mkQ, fun h0 ↦ hj (LinearMap.congr_fun h0 z₀), fun x hx ↦ ?_⟩
  have hxK : K.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.subset_span hx)
  rw [LinearMap.comp_apply, hxK, map_zero]
section GeneralV
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
/-- Conic variety $X \subseteq V$: cut out in coordinates by homogeneous polynomials. -/
def IsConicVariety (X : Set V) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (Module.finrank ℝ V)) ℝ),
    (∀ p ∈ S, ∃ m : ℕ, p.IsHomogeneous m) ∧
      X = {v : V | ∀ p ∈ S, eval ((Module.finBasis ℝ V).repr v) p = 0}
/-- Definitional formula for `IsConicVariety`. -/
theorem isConicVariety_def (X : Set V) : IsConicVariety X =
    ∃ S : Set (MvPolynomial (Fin (Module.finrank ℝ V)) ℝ),
      (∀ p ∈ S, ∃ m : ℕ, p.IsHomogeneous m) ∧
        X = {v : V | ∀ p ∈ S, eval ((Module.finBasis ℝ V).repr v) p = 0} := rfl
omit [FiniteDimensional ℝ V] in
private lemma conic_zeroLocus_transfer {σ₁ σ₂ : Type*} [Finite σ₁] [Finite σ₂]
    (b₁ : Module.Basis σ₁ ℝ V) (b₂ : Module.Basis σ₂ ℝ V) {X : Set V}
    (h : ∃ S : Set (MvPolynomial σ₁ ℝ), (∀ p ∈ S, ∃ m : ℕ, p.IsHomogeneous m) ∧
      X = {v : V | ∀ p ∈ S, eval (b₁.repr v) p = 0}) :
    ∃ S : Set (MvPolynomial σ₂ ℝ), (∀ p ∈ S, ∃ m : ℕ, p.IsHomogeneous m) ∧
      X = {v : V | ∀ p ∈ S, eval (b₂.repr v) p = 0} := by
  cases nonempty_fintype σ₂; classical
  obtain ⟨S₁, hhom₁, rfl⟩ := h; let L := b₁.equivFun.toLinearMap ∘ₗ b₂.equivFun.symm.toLinearMap
  refine ⟨aeval (linCoordPolys L) '' S₁, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; obtain ⟨m, hm⟩ := hhom₁ p hp
    exact ⟨m, by simpa only [one_mul] using hm.aeval _ (isHomogeneous_linCoordPolys L)⟩
  · ext v; simp only [Set.mem_ofPred_eq, Set.forall_mem_image]
    exact forall_congr' fun p ↦ by rw [eval_aeval_eq, eval_linCoordPolys_basis b₂ b₁ v]
/-- Basis-independence of `IsConicVariety`. -/
theorem isConicVariety_iff_basis {σ : Type*} [Finite σ] (b : Module.Basis σ ℝ V) {X : Set V} :
    IsConicVariety X ↔ ∃ S : Set (MvPolynomial σ ℝ),
      (∀ p ∈ S, ∃ m : ℕ, p.IsHomogeneous m) ∧ X = {v : V | ∀ p ∈ S, eval (b.repr v) p = 0} :=
  ⟨conic_zeroLocus_transfer (Module.finBasis ℝ V) b,
    conic_zeroLocus_transfer b (Module.finBasis ℝ V)⟩
/-- Every conic variety is an affine variety. -/
theorem IsConicVariety.isAffineVariety {X : Set V} (hX : IsConicVariety X) : IsAffineVariety X := by
  obtain ⟨S, _, rfl⟩ := hX; exact isAffineVariety_of_zeroLocus_basis (Module.finBasis ℝ V) S
/-- Every conic variety is closed under all scalar multiplications $x \mapsto c \cdot x$. -/
theorem IsConicVariety.smul_mem {X : Set V} (hX : IsConicVariety X) {x : V} (hx : x ∈ X)
    (c : ℝ) : c • x ∈ X := by
  obtain ⟨S, hhom, rfl⟩ := hX; intro p hp; obtain ⟨m, hm⟩ := hhom p hp
  have hrepr : ((Module.finBasis ℝ V).repr (c • x) : Fin _ → ℝ) =
      c • ((Module.finBasis ℝ V).repr x : Fin _ → ℝ) := by ext i; simp
  rw [hrepr, eval_smul_of_isHomogeneous hm, hx p hp, mul_zero]
/-- Every nonempty conic variety contains the origin $0 \in V$. -/
theorem IsConicVariety.zero_mem_of_nonempty {X : Set V} (hX : IsConicVariety X)
    (hne : X.Nonempty) : (0 : V) ∈ X := by obtain ⟨x, hx⟩ := hne; simpa using hX.smul_mem hx 0
/-- Irreducible conic variety $X \subseteq V$ non-degenerate of order `d`. -/
def IsNonDegenerateConicVariety (d : ℕ) (X : Set V) : Prop :=
  IsIrreducibleVariety X ∧ IsConicVariety X ∧ ∀ p : MvPolynomial (Fin (Module.finrank ℝ V)) ℝ,
    p.IsHomogeneous d → (∀ x ∈ X, eval ((Module.finBasis ℝ V).repr x) p = 0) → p = 0
/-- Definitional formula for `IsNonDegenerateConicVariety`. -/
theorem isNonDegenerateConicVariety_def (d : ℕ) (X : Set V) :
    IsNonDegenerateConicVariety d X = (IsIrreducibleVariety X ∧ IsConicVariety X ∧
      ∀ p : MvPolynomial (Fin (Module.finrank ℝ V)) ℝ,
        p.IsHomogeneous d → (∀ x ∈ X, eval ((Module.finBasis ℝ V).repr x) p = 0) → p = 0) := rfl
omit [FiniteDimensional ℝ V] in
private lemma nondeg_transfer {σ₁ σ₂ : Type*} [Finite σ₁] [Finite σ₂]
    (b₁ : Module.Basis σ₁ ℝ V) (b₂ : Module.Basis σ₂ ℝ V) (d : ℕ) {X : Set V}
    (h : ∀ q : MvPolynomial σ₁ ℝ, q.IsHomogeneous d → (∀ x ∈ X, eval (b₁.repr x) q = 0) → q = 0) :
    ∀ p : MvPolynomial σ₂ ℝ, p.IsHomogeneous d → (∀ x ∈ X, eval (b₂.repr x) p = 0) → p = 0 := by
  cases nonempty_fintype σ₁; classical
  intro p hp hvan; let L := b₂.equivFun.toLinearMap ∘ₗ b₁.equivFun.symm.toLinearMap
  have hq_hom : (aeval (linCoordPolys L) p).IsHomogeneous d := by
    simpa only [one_mul] using hp.aeval _ (isHomogeneous_linCoordPolys L)
  have hq_zero := h (aeval (linCoordPolys L) p) hq_hom fun x hx ↦ by
    rw [eval_aeval_eq, eval_linCoordPolys_basis b₁ b₂ x, hvan x hx]
  refine MvPolynomial.funext fun y ↦ ?_
  have hy := congrArg (eval (b₁.repr (b₂.equivFun.symm y))) hq_zero
  rw [map_zero, eval_aeval_eq, eval_linCoordPolys_basis b₁ b₂ (b₂.equivFun.symm y)] at hy
  rwa [show (b₂.repr (b₂.equivFun.symm y) : σ₂ → ℝ) = y from b₂.equivFun.apply_symm_apply y] at hy
/-- Basis-independence of `IsNonDegenerateConicVariety d X`. -/
theorem isNonDegenerateConicVariety_iff_basis {σ : Type*} [Finite σ] (b : Module.Basis σ ℝ V)
    (d : ℕ) {X : Set V} : IsNonDegenerateConicVariety d X ↔ IsIrreducibleVariety X ∧
      IsConicVariety X ∧
      ∀ p : MvPolynomial σ ℝ, p.IsHomogeneous d → (∀ x ∈ X, eval (b.repr x) p = 0) → p = 0 :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨nondeg_transfer (Module.finBasis ℝ V) b d, nondeg_transfer b (Module.finBasis ℝ V) d⟩
/-- Downward degree monotonicity of `IsNonDegenerateConicVariety` on positive-dimensional spaces. -/
theorem IsNonDegenerateConicVariety.mono (hV : 1 ≤ Module.finrank ℝ V) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) {X : Set V} (hX : IsNonDegenerateConicVariety d₂ X) :
    IsNonDegenerateConicVariety d₁ X := by
  refine ⟨hX.1, hX.2.1, fun p hp hvan ↦ ?_⟩
  let x₀ : MvPolynomial (Fin (Module.finrank ℝ V)) ℝ := MvPolynomial.X ⟨0, hV⟩
  have hmul_hom : (p * x₀ ^ (d₂ - d₁)).IsHomogeneous d₂ := by
    have := hp.mul (isHomogeneous_X_pow (R := ℝ) (⟨0, hV⟩ : Fin _) (d₂ - d₁))
    rwa [Nat.add_sub_of_le hd] at this
  have hmul_zero : p * x₀ ^ (d₂ - d₁) = 0 :=
    hX.2.2 _ hmul_hom fun x hx ↦ by rw [map_mul, hvan x hx, zero_mul]
  refine (mul_eq_zero.mp hmul_zero).resolve_right fun h0 ↦ ?_
  have hev := congrArg (eval (fun _ ↦ (1 : ℝ))) h0; simp [x₀] at hev
/-- Order-1 non-degeneracy of an irreducible conic variety $X$ iff $\mathrm{span}(X) = V$. -/
theorem isNonDegenerateConicVariety_one_iff_span_eq_top {X : Set V}
    (hIrr : IsIrreducibleVariety X) (hConic : IsConicVariety X) :
    IsNonDegenerateConicVariety 1 X ↔ Submodule.span ℝ X = ⊤ := by
  let b := Module.finBasis ℝ V
  refine ⟨fun hnd ↦ ?_, fun hspan ↦ ⟨hIrr, hConic, fun p hp hvan ↦ ?_⟩⟩
  · by_contra hne; obtain ⟨ℓ, hℓ_ne, hℓ_van⟩ := exists_dual_ne_zero_of_span_ne_top hne
    let p : MvPolynomial (Fin (Module.finrank ℝ V)) ℝ := ∑ i, C (ℓ (b i)) * MvPolynomial.X i
    have hp_hom : p.IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X _ i
    have hp_eval (v : V) : eval (b.repr v) p = ℓ v := by
      conv_rhs => rw [← b.sum_repr v]
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hp0 : p = 0 := hnd.2.2 p hp_hom fun x hx ↦ by rw [hp_eval, hℓ_van x hx]
    exact hℓ_ne (LinearMap.ext fun v ↦ by rw [← hp_eval v, hp0, map_zero]; rfl)
  · let φ : V →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ eval (b.repr v) p
        map_add' := fun u v ↦ by
          rw [show (b.repr (u + v) : Fin _ → ℝ) = b.equivFun (u + v) from rfl, map_add,
            eval_add_of_isHomogeneous_one hp]; rfl
        map_smul' := fun c v ↦ by
          simpa [show (b.repr (c • v) : Fin _ → ℝ) = c • b.equivFun v from map_smul b.equivFun c v]
            using eval_smul_of_isHomogeneous hp c (b.repr v) }
    have hker : Submodule.span ℝ X ≤ LinearMap.ker φ := Submodule.span_le.mpr hvan
    rw [hspan, top_le_iff] at hker; refine MvPolynomial.funext fun y ↦ ?_
    have hy : φ (b.equivFun.symm y) = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
    dsimp [φ] at hy
    rwa [show (b.repr (b.equivFun.symm y) : Fin _ → ℝ) = y from b.equivFun.apply_symm_apply y] at hy
/-- If $X$ is order-$d$ non-degenerate and $X \subseteq \mathrm{cl}_{\mathrm{Z}}(U)$, then
$\{u^{\otimes d} \mid u \in U\}$ spans $\mathcal{S}^d(V)$. -/
theorem span_pureSymmTensor_eq_top_of_subset_zariskiClosure {d : ℕ} {X U : Set V}
    (hX : IsNonDegenerateConicVariety d X)
    (hUX : X ⊆ @closure V (Module.zariskiTopology ℝ V) U) :
    Submodule.span ℝ (pureSymmTensor d '' U) = ⊤ := by
  by_contra hne; obtain ⟨ℓ, hℓ_ne, hℓ_van⟩ := exists_dual_ne_zero_of_span_ne_top hne
  let b := Module.finBasis ℝ V; let sb := symmScaledBasisOfBasis b d
  let p : MvPolynomial (Fin (Module.finrank ℝ V)) ℝ := ∑ α : HomogeneousIndex _ d,
    monomial (Finsupp.equivFunOnFinite.symm α.1) (ℓ (sb α))
  have hp_hom : p.IsHomogeneous d := IsHomogeneous.sum _ _ d fun α _ ↦
    isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum]; simpa using α.2)
  have hp_eval (v : V) : eval (b.repr v) p = ℓ (pureSymmTensor d v) := by
    conv_rhs => rw [← sb.sum_repr (pureSymmTensor d v)]
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmon : monomial (Finsupp.equivFunOnFinite.symm α.1) (ℓ (sb α)) =
        C (ℓ (sb α)) * monomial (Finsupp.equivFunOnFinite.symm α.1) 1 := by
      rw [C_mul_monomial, mul_one]
    rw [symmScaledBasisOfBasis_repr_pureSymmTensor, map_smul, smul_eq_mul, hmon, map_mul, eval_C,
      eval_monomial_eq_multiPower, mul_comm]
  have hclosed : IsAffineVariety {v : V | ℓ (pureSymmTensor d v) = 0} := by
    have h0 : IsAffineVariety ({(0 : ℝ)} : Set ℝ) := by
      simpa using isAffineVariety_submodule (⊥ : Submodule ℝ ℝ)
    exact h0.preimage_isPolynomialMap
      ((LinearMap.isPolynomialMap ℓ).comp (isPolynomialMap_pureSymmTensor d))
  have hU_sub : U ⊆ {v : V | ℓ (pureSymmTensor d v) = 0} := fun u hu ↦ hℓ_van _ ⟨u, hu, rfl⟩
  have hX_sub : X ⊆ {v : V | ℓ (pureSymmTensor d v) = 0} :=
    hUX.trans (@closure_minimal V (Module.zariskiTopology ℝ V) _ _ hU_sub hclosed)
  have hp0 : p = 0 := hX.2.2 p hp_hom fun x hx ↦ by rw [hp_eval, hX_sub hx]
  exact hℓ_ne (ext_pureSymmTensor fun v ↦ by rw [← hp_eval v, hp0, map_zero]; rfl)
/-- Pure symmetric powers over an order-`d` non-degenerate conic variety span $\mathcal{S}^d(V)$. -/
theorem span_pureSymmTensor_eq_top_of_isNonDegenerateConicVariety {d : ℕ} {X : Set V}
    (hX : IsNonDegenerateConicVariety d X) : Submodule.span ℝ (pureSymmTensor d '' X) = ⊤ :=
  span_pureSymmTensor_eq_top_of_subset_zariskiClosure hX
    (@subset_closure V (Module.zariskiTopology ℝ V) X)
/-- Pure symmetric powers over any Zariski-dense subset of an order-`d` non-degenerate conic
variety $X$ span $\mathcal{S}^d(V)$. -/
theorem span_pureSymmTensor_inter_eq_top_of_dense {d : ℕ} {X O : Set V}
    (hX : IsNonDegenerateConicVariety d X)
    (hO : @Dense X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V))
      (Subtype.val ⁻¹' O)) : Submodule.span ℝ (pureSymmTensor d '' (X ∩ O)) = ⊤ := by
  refine span_pureSymmTensor_eq_top_of_subset_zariskiClosure hX fun x hx ↦ ?_
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  have hmem : (⟨x, hx⟩ : X) ∈ closure (Subtype.val ⁻¹' O : Set X) := hO ⟨x, hx⟩
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hmem
  have himg : Subtype.val '' (Subtype.val ⁻¹' O : Set X) = X ∩ O := by
    ext y; refine ⟨?_, fun ⟨hyX, hyO⟩ ↦ ⟨⟨y, hyX⟩, hyO, rfl⟩⟩
    rintro ⟨⟨_, hzX⟩, hzO, rfl⟩; exact ⟨hzX, hzO⟩
  rwa [himg] at hmem
end GeneralV
/-- Symmetric rank-one variety $\mathcal{X}_{\mathrm{sep}}^\vee =
\{c v^{\otimes d} \mid c \in \mathbb{R}, v \in V\} \subseteq \mathcal{S}^d(V)$. -/
def symmRankOneVariety (V : Type*) [AddCommGroup V] [Module ℝ V] (d : ℕ) : Set (SymmTensor V d) :=
  {t | ∃ (c : ℝ) (v : V), t = c • pureSymmTensor d v}
/-- Definitional formula for `symmRankOneVariety`. -/
theorem symmRankOneVariety_def (V : Type*) [AddCommGroup V] [Module ℝ V] (d : ℕ) :
    symmRankOneVariety V d = {t | ∃ (c : ℝ) (v : V), t = c • pureSymmTensor d v} := rfl
@[simp] theorem mem_symmRankOneVariety_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    {t : SymmTensor V d} :
    t ∈ symmRankOneVariety V d ↔ ∃ (c : ℝ) (v : V), t = c • pureSymmTensor d v := Iff.rfl
/-- `symmRankOneVariety V d` is the range of $(c, v) \mapsto c v^{\otimes d}$. -/
theorem symmRankOneVariety_eq_range (V : Type*) [AddCommGroup V] [Module ℝ V] (d : ℕ) :
    symmRankOneVariety V d = Set.range (fun p : ℝ × V ↦ p.1 • pureSymmTensor d p.2) := by
  ext t; simp [Prod.exists, eq_comm]
/-- For finite-dimensional $V$ and $1 \le d$, $\mathcal{X}_{\mathrm{sep}}^\vee$ is cut out by
degree-2 binomial Hankel equations and hence is a conic variety. -/
theorem isConicVariety_symmRankOneVariety (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (hd : 1 ≤ d) : IsConicVariety (symmRankOneVariety V d) := by
  let n := Module.finrank ℝ V; let b := Module.finBasis ℝ V; let sb := symmScaledBasisOfBasis b d
  rw [isConicVariety_iff_basis sb]
  refine ⟨{p | ∃ α β α' β' : HomogeneousIndex n d, α.1 + β.1 = α'.1 + β'.1 ∧
    p = MvPolynomial.X α * MvPolynomial.X β - MvPolynomial.X α' * MvPolynomial.X β'}, ?_, ?_⟩
  · rintro _ ⟨α, β, α', β', _, rfl⟩; exact ⟨2, ((isHomogeneous_X ℝ α).mul
      (isHomogeneous_X ℝ β)).sub ((isHomogeneous_X ℝ α').mul (isHomogeneous_X ℝ β'))⟩
  · ext t; constructor
    · rintro ⟨c, v, rfl⟩ _ ⟨α, β, α', β', hsum, rfl⟩
      simp only [map_sub, map_mul, eval_X, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, sb, symmScaledBasisOfBasis_repr_pureSymmTensor]
      have hmul : multiPower (b.repr v) α.1 * multiPower (b.repr v) β.1 =
          multiPower (b.repr v) α'.1 * multiPower (b.repr v) β'.1 := by
        rw [← multiPower_add, hsum, multiPower_add]
      linear_combination c ^ 2 * hmul
    · intro hvan; by_cases ht : t = 0
      · exact ⟨0, 0, by simp [ht]⟩
      · have hu_ne : (sb.equivFun t : HomogeneousIndex n d → ℝ) ≠ 0 :=
          fun h0 ↦ ht (sb.equivFun.injective (by simpa using h0))
        obtain ⟨a, z, _, hu_eq⟩ := eq_smul_homogMonomialVec_of_hankel_mul hd hu_ne fun α β α' β' h ↦
          sub_eq_zero.mp <| by
            simpa [Module.Basis.equivFun_apply] using hvan _ ⟨α, β, α', β', h, rfl⟩
        refine ⟨a, b.equivFun.symm z, sb.equivFun.injective ?_⟩
        rw [hu_eq, map_smul, equivFun_symmScaledBasisOfBasis_pureSymmTensor,
          show (b.repr (b.equivFun.symm z) : Fin n → ℝ) = z from b.equivFun.apply_symm_apply z]
/-- For finite-dimensional $V$ and $1 \le d$, $\mathcal{X}_{\mathrm{sep}}^\vee$ is irreducible. -/
theorem isIrreducibleVariety_symmRankOneVariety (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (hd : 1 ≤ d) :
    IsIrreducibleVariety (symmRankOneVariety V d) := by
  refine ⟨(isConicVariety_symmRankOneVariety V hd).isAffineVariety, ?_⟩
  let f : ℝ × V → SymmTensor V d := fun p ↦ p.1 • pureSymmTensor d p.2
  have hf : IsPolynomialMap f :=
    isPolynomialMap_fst.smul ((isPolynomialMap_pureSymmTensor d).comp isPolynomialMap_snd)
  have himg : symmRankOneVariety V d = f '' Set.univ := by
    rw [Set.image_univ, symmRankOneVariety_eq_range]
  let _ : TopologicalSpace (ℝ × V) := Module.zariskiTopology ℝ (ℝ × V)
  let _ : TopologicalSpace (SymmTensor V d) := Module.zariskiTopology ℝ (SymmTensor V d)
  rw [himg]; exact (isIrreducibleVariety_univ (V := ℝ × V)).2.image f
    hf.continuous_zariski.continuousOn
/-- For finite-dimensional $V$ and $1 \le d$, $\mathcal{X}_{\mathrm{sep}}^\vee \subseteq
\mathcal{S}^d(V)$ is an irreducible conic variety non-degenerate of order $1$. -/
theorem isNonDegenerateConicVariety_one_symmRankOneVariety (V : Type*) [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {d : ℕ} (hd : 1 ≤ d) :
    IsNonDegenerateConicVariety 1 (symmRankOneVariety V d) := by
  rw [isNonDegenerateConicVariety_one_iff_span_eq_top
    (isIrreducibleVariety_symmRankOneVariety V hd) (isConicVariety_symmRankOneVariety V hd),
    eq_top_iff, ← span_range_pureSymmTensor_eq_top V d]
  refine Submodule.span_mono ?_; rintro _ ⟨v, rfl⟩; exact ⟨1, v, (one_smul ℝ _).symm⟩
end ConicVarietiesAndRankOne
/-! ### Generic properties, Euclidean density, Lemma 1, and Lemma 2 -/
section GenericProperties
private lemma irreducibleSpace_zariski_subtype {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {X : Set V} (hX : @IsIrreducible V (Module.zariskiTopology ℝ V) X) :
    @IrreducibleSpace X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V)) := by
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  refine { isPreirreducible_univ := fun u v hu hv hnu hnv ↦ ?_, toNonempty := hX.1.to_subtype }
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hu; obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨⟨a, haX⟩, _, haU⟩ := hnu; obtain ⟨⟨b, hbX⟩, _, hbW⟩ := hnv
  obtain ⟨x, hxX, hxU, hxW⟩ := hX.2 U W hU hW ⟨a, haX, haU⟩ ⟨b, hbX, hbW⟩
  exact ⟨⟨x, hxX⟩, trivial, hxU, hxW⟩

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
/-- Property $P : V \to \mathrm{Prop}$ holds generically on $X \subseteq V$ if $P$ holds on the
intersection of $X$ with a Zariski-open $O \subseteq V$ whose trace on $X$ is Zariski-dense. -/
def HoldsGenericallyOn (X : Set V) (P : V → Prop) : Prop :=
  ∃ O : Set V, @IsOpen V (Module.zariskiTopology ℝ V) O ∧
    @Dense X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V))
      (Subtype.val ⁻¹' O) ∧ ∀ x ∈ X ∩ O, P x
/-- Definitional formula for `HoldsGenericallyOn`. -/
theorem holdsGenericallyOn_def (X : Set V) (P : V → Prop) : HoldsGenericallyOn X P =
    ∃ O : Set V, @IsOpen V (Module.zariskiTopology ℝ V) O ∧
      @Dense X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V))
        (Subtype.val ⁻¹' O) ∧ ∀ x ∈ X ∩ O, P x := rfl
@[simp] theorem holdsGenericallyOn_iff {X : Set V} {P : V → Prop} : HoldsGenericallyOn X P ↔
    ∃ O : Set V, @IsOpen V (Module.zariskiTopology ℝ V) O ∧
      @Dense X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V))
        (Subtype.val ⁻¹' O) ∧ ∀ x ∈ X ∩ O, P x := Iff.rfl
/-- Subspace-topology equivalence for `HoldsGenericallyOn X P`. -/
theorem holdsGenericallyOn_iff_subtype {X : Set V} {P : V → Prop} :
    HoldsGenericallyOn X P ↔ ∃ A : Set X,
      @IsOpen X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V)) A ∧
      @Dense X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V)) A ∧
      ∀ a ∈ A, P a.1 := by
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  refine ⟨fun ⟨O, hO, hd, hP⟩ ↦ ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hd,
    fun a ha ↦ hP a.1 ⟨a.2, ha⟩⟩, fun ⟨A, hA, hd, hP⟩ ↦ ?_⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hA
  exact ⟨O, hO, hd, fun x ⟨hxX, hxO⟩ ↦ hP ⟨x, hxX⟩ hxO⟩
/-- Monotonicity of `HoldsGenericallyOn` with respect to pointwise implication on $X$. -/
theorem HoldsGenericallyOn.mono {X : Set V} {P Q : V → Prop} (hPQ : ∀ x ∈ X, P x → Q x)
    (hP : HoldsGenericallyOn X P) : HoldsGenericallyOn X Q := by
  obtain ⟨O, hO, hd, hPO⟩ := hP; exact ⟨O, hO, hd, fun x hx ↦ hPQ x hx.1 (hPO x hx)⟩
/-- If $X$ is nonempty and $P$ holds generically on $X$, then $P$ holds at some point of $X$. -/
theorem HoldsGenericallyOn.exists_mem {X : Set V} (hne : X.Nonempty) {P : V → Prop}
    (hP : HoldsGenericallyOn X P) : ∃ x ∈ X, P x := by
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V; have : Nonempty X := hne.to_subtype
  obtain ⟨O, _, hd, hPO⟩ := hP; obtain ⟨⟨x, hxX⟩, hxO⟩ := hd.nonempty
  exact ⟨x, hxX, hPO x ⟨hxX, hxO⟩⟩
/-- On any finite-dimensional normed $\mathbb{R}$-space $E$, if $P$ holds generically on `Set.univ`,
then $\{x \in E \mid P(x)\}$ is dense in the Euclidean / norm topology. -/
theorem HoldsGenericallyOn.dense_euclidean_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : E → Prop}
    (hP : HoldsGenericallyOn (Set.univ : Set E) P) : Dense {x : E | P x} := by
  obtain ⟨O, hO, hd, hPO⟩ := hP; obtain ⟨x₁, hx₁O⟩ : O.Nonempty := by
    let _ : TopologicalSpace E := Module.zariskiTopology ℝ E
    obtain ⟨⟨x, _⟩, hxO⟩ := hd.nonempty; exact ⟨x, hxO⟩
  refine Dense.mono (fun x hx ↦ hPO x ⟨trivial, hx⟩) ?_; let b := Module.finBasis ℝ E
  obtain ⟨W, ⟨I, hI⟩, rfl⟩ : ∃ W : Set (Fin (Module.finrank ℝ E) → ℝ),
      (∃ I : Ideal (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ),
        MvPolynomial.zeroLocus ℝ I = Wᶜ) ∧ b.equivFun ⁻¹' W = O := by
    let _ : TopologicalSpace (Fin (Module.finrank ℝ E) → ℝ) :=
      affineZariskiTopology ℝ (Fin (Module.finrank ℝ E))
    rw [Module.zariskiTopology_def, isOpen_induced_iff] at hO
    obtain ⟨W, hW, rfl⟩ := hO; exact ⟨W, isOpen_affineZariski_iff.mp hW, rfl⟩
  have hx₁_not : b.equivFun x₁ ∉ MvPolynomial.zeroLocus ℝ I := fun hz ↦ (hI ▸ hz) hx₁O
  rw [MvPolynomial.mem_zeroLocus_iff] at hx₁_not; push Not at hx₁_not
  obtain ⟨p, hpI, hp_ne⟩ := hx₁_not; by_contra hnot; rw [dense_iff_closure_eq] at hnot
  obtain ⟨x₀, hx₀⟩ : ((closure (b.equivFun ⁻¹' W))ᶜ : Set E).Nonempty := Set.nonempty_compl.mpr hnot
  have hb_cont : Continuous b.equivFun.symm :=
    b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have hint : (interior (b.equivFun.symm ⁻¹' (closure (b.equivFun ⁻¹' W))ᶜ)).Nonempty :=
    ⟨b.equivFun x₀, (isClosed_closure.isOpen_compl.preimage hb_cont).interior_eq.symm ▸ by
      change b.equivFun.symm (b.equivFun x₀) ∈ (closure (b.equivFun ⁻¹' W))ᶜ
      rwa [b.equivFun.symm_apply_apply]⟩
  have hp0 : p = 0 := MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hint fun y hy ↦ by
    have hyW : y ∈ Wᶜ := fun hy_mem ↦ hy (subset_closure <| by
      change b.equivFun (b.equivFun.symm y) ∈ W; rwa [b.equivFun.apply_symm_apply])
    rw [← hI] at hyW; simpa [aeval_def, eval_eq] using hyW p hpI
  exact hp_ne (by simp [hp0])
/-- **Generic property under polynomial mapping**: if $P$ holds generically on $X \subseteq V$ and
$f : W \to V$ is a polynomial map with $\mathrm{range}(f) \subseteq X$ and
$X \subseteq \mathrm{cl}_{\mathrm{Z}}(\mathrm{range}(f))$, then $P \circ f$ holds generically on
`Set.univ`. -/
theorem HoldsGenericallyOn.comp_isPolynomialMap {X : Set V}
    {P : V → Prop} (hP : HoldsGenericallyOn X P) {f : W → V} (hf : IsPolynomialMap f)
    (hrange : Set.range f ⊆ X)
    (hdense : X ⊆ @closure V (Module.zariskiTopology ℝ V) (Set.range f)) :
    HoldsGenericallyOn (Set.univ : Set W) (P ∘ f) := by
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  let _ : TopologicalSpace W := Module.zariskiTopology ℝ W
  obtain ⟨O, hO, hdO, hPO⟩ := hP; have _ : Nonempty X := ⟨⟨f 0, hrange ⟨0, rfl⟩⟩⟩
  obtain ⟨⟨x₀, hx₀X⟩, hx₀O⟩ := hdO.nonempty
  obtain ⟨_, ⟨hmemO, w₀, rfl⟩⟩ := mem_closure_iff.mp (hdense hx₀X) O hO hx₀O
  have hfO_open : IsOpen (f ⁻¹' O) := hO.preimage hf.continuous_zariski
  have hfO_dense : Dense (f ⁻¹' O) := Module.dense_of_isOpen_zariski hfO_open ⟨w₀, hmemO⟩
  refine ⟨f ⁻¹' O, hfO_open, fun ⟨w, _⟩ ↦ ?_, fun w ⟨_, hwO⟩ ↦ hPO (f w) ⟨hrange ⟨w, rfl⟩, hwO⟩⟩
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have himg : Subtype.val '' (Subtype.val ⁻¹' (f ⁻¹' O) : Set (Set.univ : Set W)) = f ⁻¹' O := by
    ext u; simp
  rw [himg]; exact hfO_dense w

/-- Subspace-density phrasing of `HoldsGenericallyOn.comp_isPolynomialMap`. -/
theorem HoldsGenericallyOn.comp_isPolynomialMap_of_dense {X : Set V}
    {P : V → Prop} (hP : HoldsGenericallyOn X P) {f : W → V} (hf : IsPolynomialMap f)
    (hrange : Set.range f ⊆ X)
    (hdense : @Dense X (@instTopologicalSpaceSubtype V (· ∈ X) (Module.zariskiTopology ℝ V))
      (Subtype.val ⁻¹' Set.range f)) : HoldsGenericallyOn (Set.univ : Set W) (P ∘ f) := by
  refine hP.comp_isPolynomialMap hf hrange fun x hx ↦ ?_
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  have hmem : (⟨x, hx⟩ : X) ∈ closure (Subtype.val ⁻¹' Set.range f : Set X) := hdense ⟨x, hx⟩
  rwa [closure_zariski_subtype_eq hrange] at hmem
/-- **Generic property under finite conjunction**: on an irreducible variety $X \subseteq V$, if
$P_1$ and $P_2$ both hold generically on $X$, then $P_1 \wedge P_2$ holds generically on $X$. -/
theorem HoldsGenericallyOn.and {X : Set V} (hX : IsIrreducibleVariety X) {P₁ P₂ : V → Prop}
    (h₁ : HoldsGenericallyOn X P₁) (h₂ : HoldsGenericallyOn X P₂) :
    HoldsGenericallyOn X (fun x ↦ P₁ x ∧ P₂ x) := by
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  have : IrreducibleSpace X := irreducibleSpace_zariski_subtype hX.2
  obtain ⟨O₁, hO₁, hd₁, hP₁⟩ := h₁; obtain ⟨O₂, hO₂, hd₂, hP₂⟩ := h₂
  have hA₁_open : IsOpen (Subtype.val ⁻¹' O₁ : Set X) := hO₁.preimage continuous_subtype_val
  have hA₂_open : IsOpen (Subtype.val ⁻¹' O₂ : Set X) := hO₂.preimage continuous_subtype_val
  have hne : ((Subtype.val ⁻¹' O₁ : Set X) ∩ (Subtype.val ⁻¹' O₂ : Set X)).Nonempty := by
    obtain ⟨a, _, ha₁, ha₂⟩ := PreirreducibleSpace.isPreirreducible_univ _ _ hA₁_open hA₂_open
      (by simpa using hd₁.nonempty) (by simpa using hd₂.nonempty)
    exact ⟨a, ha₁, ha₂⟩
  exact ⟨O₁ ∩ O₂, hO₁.inter hO₂, (hA₁_open.inter hA₂_open).dense hne,
    fun x ⟨hxX, hx₁, hx₂⟩ ↦ ⟨hP₁ x ⟨hxX, hx₁⟩, hP₂ x ⟨hxX, hx₂⟩⟩⟩
/-- Finite-family conjunction of generic properties on an irreducible variety $X \subseteq V$. -/
theorem HoldsGenericallyOn.forall_finset {α : Type*} (s : Finset α) {X : Set V}
    (hX : IsIrreducibleVariety X) {P : α → V → Prop} (hP : ∀ a ∈ s, HoldsGenericallyOn X (P a)) :
    HoldsGenericallyOn X (fun x ↦ ∀ a ∈ s, P a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
    exact ⟨Set.univ, isOpen_univ, dense_univ, by simp⟩
  | insert a s _ ih => exact ((hP a (Finset.mem_insert_self a s)).and hX
      (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))).mono fun _ _ ⟨h₁, h₂⟩ b hb ↦
      (Finset.mem_insert.mp hb).elim (fun hba ↦ hba ▸ h₁) (h₂ b)
end GenericProperties

end Papers.arxiv_2605_06854
