module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Contested Cluster
   Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint
   Satisfaction", arXiv:2606.16063, https://arxiv.org/abs/2606.16063. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.TwoSAT
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.TwoCNF
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2606_16063.Defs
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Controls (XORSAT, 2-SAT), Safe Coordinate Exposers, UCSC, and Polymorphisms

Formalization of Sections 7 and 8 (`main.tex:352-412`) of Karthik Sheshadri, *Contested Cluster
Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction*
(`arXiv:2606.16063`).

## Main definitions

* `Papers.arxiv_2606_16063.XorSystem`, `XorSystem.solSet`, `XorSystem.solAffineSubspace`:
  linear systems over `ZMod 2` and their affine solution subspaces (`main.tex:356-360`).
* `Papers.arxiv_2606_16063.xorUnitProp`: local unit propagation for parity equations
  (`main.tex:366-368`).
* `Papers.arxiv_2606_16063.equalityChain`: the 2-SAT equality chain `F_n` (`main.tex:375-378`).
* `Papers.arxiv_2606_16063.SearchSCE`, `ParametricSCE`: search and parametric safe coordinate
  exposers (Definitions 8.1 and 8.2, `main.tex:385-393`).
* `Papers.arxiv_2606_16063.ucsc`, `expectedUCSC`: unavoidable contested selector cost
  (Definition 8.3, `main.tex:395-403`).
* `Papers.arxiv_2606_16063.threeSATSem`: the full 3-SAT Boolean constraint language.

## Main results

* `Papers.arxiv_2606_16063.XorSystem.solSet_eq_affine` and
  `Papers.arxiv_2606_16063.exists_xorsat_freeCoordinates`: affine normal form and free-variable
  bijective parameterization of satisfiable XORSAT systems (`main.tex:356-360,392`).
* `Papers.arxiv_2606_16063.xorsat_freeVar_locallySilent_witness`: Observation 7.1
  (`main.tex:366-368`), demonstrating that XORSAT free variables are non-backbone,
  cluster-addressing, `(1, 0)` cluster-frozen, yet locally silent for unit propagation.
* `Papers.arxiv_2606_16063.twoSAT_forcedFalse_iff`, `twoSAT_forcedTrue_iff`,
  `twoSAT_isNonBackbone_iff`: exact implication-graph characterization of 2-SAT backbone and
  non-backbone variables (`main.tex:372`).
* `Papers.arxiv_2606_16063.equalityChain_eval_iff`, `equalityChain_solSet_card`,
  `equalityChain_isNonBackbone`, `equalityChain_tv_zero`: exact properties of the 2-SAT chain
  `F_n` (`main.tex:375-379`).
* `Papers.arxiv_2606_16063.searchFromSCE_sound_complete`,
  `Papers.arxiv_2606_16063.trivialSearchSCE_of_search`,
  `Papers.arxiv_2606_16063.twoSAT_searchSCE`,
  `Papers.arxiv_2606_16063.xorsat_parametricSCE`: SCE equivalence, 2-SAT zero-selector SCE, and
  XORSAT parametric SCE (`main.tex:385-393`).
* `Papers.arxiv_2606_16063.ucsc_antitone`, `ucsc_eq_zero_iff`, `exists_ucsc_attained`: basic
  order and attainment properties of `UCSC` (`main.tex:395-403`).
* `Papers.arxiv_2606_16063.xorsat_hasSchaeferPolymorphism` and
  `Papers.arxiv_2606_16063.threeSAT_not_hasSchaeferPolymorphism`: algebraic polymorphism
  separation between 3-XORSAT and full 3-SAT (`main.tex:407-412`).
-/

public section

namespace Papers.arxiv_2606_16063

open Cslib.Logic.PL
open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal

section XORSATControl

/-- Convert between `ZMod 2` and `Bool` (`0 ↔ false`, `1 ↔ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

/-- Convert between `Bool` and `ZMod 2` (`false ↔ 0`, `true ↔ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

@[simp]
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

@[simp]
theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

/-- Equivalence between `ZMod 2` and `Bool`. -/
def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun := zmod2ToBool
  invFun := boolToZMod2
  left_inv := boolToZMod2_zmod2ToBool
  right_inv := zmod2ToBool_boolToZMod2

/-- A linear XORSAT system `A *ᵥ x = rhs` over `𝔽₂ = ZMod 2` (`main.tex:356`). -/
@[ext]
structure XorSystem (m n : ℕ) where
  /-- Parity constraint matrix over `ZMod 2`. -/
  A : Matrix (Fin m) (Fin n) (ZMod 2)
  /-- Right-hand side parity vector. -/
  rhs : Fin m → ZMod 2

/-- Solution set `{x | A *ᵥ x = rhs}` of an XORSAT linear system. -/
def XorSystem.solSet {m n : ℕ} (sys : XorSystem m n) : Set (Fin n → ZMod 2) :=
  {x | sys.A.mulVec x = sys.rhs}

/-- Satisfiability of an XORSAT linear system. -/
def XorSystem.Satisfiable {m n : ℕ} (sys : XorSystem m n) : Prop :=
  sys.solSet.Nonempty

/-- The solution set of a satisfiable XORSAT system with particular solution `x₀` is the affine
subspace `x₀ + ker A` (`main.tex:356-359`). -/
theorem XorSystem.solSet_eq_affine {m n : ℕ} (sys : XorSystem m n)
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ sys.solSet) :
    sys.solSet =
      (AffineSubspace.mk' x₀ (LinearMap.ker sys.A.mulVecLin) : Set (Fin n → ZMod 2)) := by
  ext x
  simp only [XorSystem.solSet, Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub]
  constructor
  · intro hx
    rw [hx, hx₀, sub_self]
  · intro hsub
    rw [hx₀] at hsub
    exact sub_eq_zero.mp hsub

/-- **Affine normal form and free-coordinate parameterization (`main.tex:360,392`)**: For any
satisfiable XORSAT system `A x = b` over `𝔽₂`, there exists a set `S ⊆ Fin n` of free coordinates
of size `dim(ker A)` and an affine decoder `decode : (S → ZMod 2) → (Fin n → ZMod 2)` that:
1. maps every assignment `τ : S → ZMod 2` to a solution extending `τ`;
2. recovers every solution `x ∈ solSet` uniquely from its restriction to `S`. -/
theorem exists_xorsat_freeCoordinates {m n : ℕ} (sys : XorSystem m n)
    (hsat : sys.Satisfiable) :
    ∃ (S : Finset (Fin n)) (decode : (S → ZMod 2) → (Fin n → ZMod 2)),
      S.card = Module.finrank (ZMod 2) (LinearMap.ker sys.A.mulVecLin) ∧
      (∀ τ, decode τ ∈ sys.solSet) ∧
      (∀ τ (i : S), decode τ i.1 = τ i) ∧
      (∀ x ∈ sys.solSet, decode (fun i ↦ x i.1) = x) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x₀, hx₀⟩ := hsat
  set W : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker sys.A.mulVecLin
  let ev : Fin n → Module.Dual (ZMod 2) W := fun i ↦ (LinearMap.proj i).comp W.subtype
  have hspan : Submodule.span (ZMod 2) (Set.range ev) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let p : (Fin n → ZMod 2) →ₗ[ZMod 2] W := W.projectionOnto W' hW'
    have hφ : φ = ∑ i : Fin n, φ (p (Pi.single i 1)) • ev i := by
      ext w
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ev, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.proj_apply]
      have hdecomp : w.1 = ∑ i : Fin n, w.1 i • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hpw : p w.1 = w := Submodule.projectionOnto_apply_left hW' w
      calc
        φ w = φ (p w.1) := by rw [hpw]
        _ = φ (p (∑ i : Fin n, w.1 i • Pi.single i 1)) := by rw [← hdecomp]
        _ = ∑ i : Fin n, φ (p (Pi.single i 1)) * w.1 i := by
              simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hspan_s, hind_s⟩ := exists_linearIndependent (ZMod 2) (Set.range ev)
  have hspan_top : Submodule.span (ZMod 2) s = ⊤ := hspan_s.trans hspan
  have hidx : ∀ f : s, ∃ i : Fin n, ev i = f.1 := fun f ↦ hs_sub f.2
  choose idx hidx_eq using hidx
  have hfin_s : s.Finite := (Set.finite_range ev).subset hs_sub
  let sFin : Finset (Module.Dual (ZMod 2) W) := hfin_s.toFinset
  have hidx_inj : Function.Injective idx := by
    intro f₁ f₂ h
    apply Subtype.ext
    rw [← hidx_eq f₁, ← hidx_eq f₂, h]
  let S : Finset (Fin n) := Finset.univ.image (fun f : sFin ↦ idx ⟨f.1, hfin_s.mem_toFinset.mp f.2⟩)
  have hScard_s : S.card = sFin.card := by
    have hinj : Function.Injective (fun f : sFin ↦ idx ⟨f.1, hfin_s.mem_toFinset.mp f.2⟩) := by
      intro f₁ f₂ h
      have hsub := hidx_inj h
      exact Subtype.ext (congrArg (Subtype.val : s → Module.Dual (ZMod 2) W) hsub)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  let bDual : Module.Basis s (ZMod 2) (Module.Dual (ZMod 2) W) :=
    Module.Basis.mk hind_s (by simpa only [Subtype.range_coe] using hspan_top.ge)
  have hfinrank_dual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) = S.card := by
    rw [hScard_s]
    have hcard_eq : Fintype.card sFin = sFin.card := Fintype.card_coe sFin
    let eS : s ≃ sFin := Equiv.subtypeEquivRight fun _ ↦ hfin_s.mem_toFinset.symm
    let bFin : Module.Basis sFin (ZMod 2) (Module.Dual (ZMod 2) W) := bDual.reindex eS
    rw [Module.finrank_eq_card_basis bFin, hcard_eq]
  have hfinrank_W : Module.finrank (ZMod 2) W = S.card := by
    rw [← Subspace.dual_finrank_eq (K := ZMod 2) (V := W), hfinrank_dual]
  let res : W →ₗ[ZMod 2] (S → ZMod 2) := LinearMap.pi fun i : S ↦ ev i.1
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hS0 : ∀ i ∈ S, ev i w = 0 := fun i hi ↦ congr_fun hw ⟨i, hi⟩
    have hs0 : ∀ f ∈ s, f w = 0 := by
      intro f hf
      have hfFin : f ∈ sFin := hfin_s.mem_toFinset.mpr hf
      have hiS : idx ⟨f, hf⟩ ∈ S :=
        Finset.mem_image.mpr ⟨⟨f, hfFin⟩, Finset.mem_univ _, rfl⟩
      have hfeq : ev (idx ⟨f, hf⟩) = f := hidx_eq ⟨f, hf⟩
      rw [← hfeq]
      exact hS0 _ hiS
    have hall : ∀ φ : Module.Dual (ZMod 2) W, φ w = 0 := by
      intro φ
      have hmem : φ ∈ Submodule.span (ZMod 2) s := hspan_top ▸ Submodule.mem_top
      induction hmem using Submodule.span_induction with
      | mem x hx => exact hs0 x hx
      | zero => simp
      | add x y _ _ ihx ihy => simp [ihx, ihy]
      | smul a x _ ihx => simp [ihx]
    apply Subtype.ext
    funext j
    exact hall (ev j)
  have hres_surj : Function.Surjective res := by
    have hdim : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (S → ZMod 2) := by
      rw [hfinrank_W, Module.finrank_pi, Fintype.card_coe]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hres_inj
  let e : W ≃ₗ[ZMod 2] (S → ZMod 2) := LinearEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  let decode : (S → ZMod 2) → (Fin n → ZMod 2) :=
    fun τ ↦ x₀ + (e.symm (τ - fun i : S ↦ x₀ i.1)).1
  refine ⟨S, decode, hfinrank_W.symm, ?_, ?_, ?_⟩
  · intro τ
    rw [XorSystem.solSet, Set.mem_ofPred_eq, Matrix.mulVec_add]
    have hker : sys.A.mulVec (e.symm (τ - fun i : S ↦ x₀ i.1)).1 = 0 :=
      (e.symm (τ - fun i : S ↦ x₀ i.1)).2
    rw [hx₀, hker, add_zero]
  · intro τ i
    simp only [decode, Pi.add_apply]
    have happly : res (e.symm (τ - fun j : S ↦ x₀ j.1)) i = τ i - x₀ i.1 := by
      have heq := e.apply_symm_apply (τ - fun j : S ↦ x₀ j.1)
      exact congr_fun heq i
    change x₀ i.1 + res (e.symm (τ - fun j : S ↦ x₀ j.1)) i = τ i
    rw [happly, add_sub_cancel]
  · intro x hx
    have hsubW : x - x₀ ∈ W := by
      change sys.A.mulVec (x - x₀) = 0
      rw [Matrix.mulVec_sub, hx, hx₀, sub_self]
    have hres_eq : e ⟨x - x₀, hsubW⟩ = (fun i : S ↦ x i.1) - (fun i : S ↦ x₀ i.1) := by
      funext i
      rfl
    dsimp only [decode]
    rw [← hres_eq, e.symm_apply_apply]
    exact add_sub_cancel x₀ x

/-- Local unit propagation on an XORSAT linear system under a partial assignment `ρ`:
equation `r` forces variable `v` iff `A r v = 1` and every other variable `w ≠ v` occurring in
equation `r` (`A r w = 1`) is already assigned by `ρ` (`main.tex:366-368`). -/
def xorEqForces {m n : ℕ} (sys : XorSystem m n) (ρ : Fin n → Option (ZMod 2))
    (r : Fin m) (v : Fin n) : Bool :=
  decide (sys.A r v = 1 ∧ ∀ w : Fin n, w ≠ v → sys.A r w = 1 → (ρ w).isSome)

/-- Output of parity unit propagation on variable `v` under partial assignment `ρ`: emits `none`
(`⊥`) if no equation forces `v`, and the unique parity-implied value if some equation does. -/
def xorUnitProp {m n : ℕ} (sys : XorSystem m n) (ρ : Fin n → Option (ZMod 2))
    (v : Fin n) : Option Bool :=
  match (List.finRange m).find? (fun r ↦ xorEqForces sys ρ r v) with
  | none => none
  | some r =>
      let knownSum : ZMod 2 :=
        ∑ w ∈ Finset.univ.erase v, sys.A r w * (ρ w).getD 0
      some (zmod2ToBool (sys.rhs r - knownSum))

/-- Whenever every equation mentioning `v` has another unassigned variable, parity unit
propagation is locally silent (`xorUnitProp = none`). -/
theorem xorUnitProp_eq_none_of_unassigned {m n : ℕ} (sys : XorSystem m n)
    (ρ : Fin n → Option (ZMod 2)) (v : Fin n)
    (h : ∀ r : Fin m, sys.A r v = 1 → ∃ w : Fin n, w ≠ v ∧ sys.A r w = 1 ∧ ρ w = none) :
    xorUnitProp sys ρ v = none := by
  unfold xorUnitProp
  have hnone : (List.finRange m).find? (fun r ↦ xorEqForces sys ρ r v) = none := by
    rw [List.find?_eq_none]
    intro r _
    simp only [xorEqForces, decide_eq_true_eq, not_and, not_forall]
    intro hAv
    obtain ⟨w, hne, hAw, hρw⟩ := h r hAv
    exact ⟨w, hne, hAw, by simp [hρw]⟩
  rw [hnone]

/-- **Observation 7.1 (`main.tex:366-368`, local silence versus local contestation)**:
On the 3-XORSAT equation `x₀ + x₁ + x₂ = 0` over `𝔽₂` (with free variables `{x₀, x₁}` addressing
all `4` solutions), under uniform solution sampling with the empty local prefix, `x₀` is
non-backbone, `(1, 0)` cluster-frozen (carrying `1` bit of cluster identity), yet locally silent
under parity unit propagation (`xorUnitProp = none`), and hence NOT `(ρ, ε)` locally contested for
any `ρ, ε`. -/
theorem xorsat_freeVar_locallySilent_witness :
    let sys : XorSystem 1 3 := ⟨Matrix.of fun _ _ ↦ (1 : ZMod 2), fun _ ↦ 0⟩
    let sols : (Fin 2 → Bool) → (Fin 3 → Bool) := fun c i ↦
      if i = 0 then c 0 else if i = 1 then c 1 else xor (c 0) (c 1)
    let μ : PMF (Fin 2 → Bool) := uniformOfFintype (Fin 2 → Bool)
    let msg : (Fin 2 → Bool) → Option Bool := fun _ ↦ xorUnitProp sys (fun _ ↦ none) 0
    (∀ c, (fun i ↦ boolToZMod2 (sols c i)) ∈ sys.solSet) ∧
    Function.Injective sols ∧
    IsClusterFrozenSelector μ id sols 0 1 0 ∧
    (∀ ρ ε, ¬ IsLocallyContested μ (fun c ↦ sols c 0) msg ρ ε) := by
  intro sys sols μ msg
  have hsol : ∀ c : Fin 2 → Bool, (fun i ↦ boolToZMod2 (sols c i)) ∈ sys.solSet := by
    intro c
    rw [XorSystem.solSet, Set.mem_ofPred_eq]
    funext r
    fin_cases r
    simp only [sys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, one_mul, sols,
      boolToZMod2, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    cases c 0 <;> cases c 1 <;> rfl
  have hinj : Function.Injective sols := by
    intro c₁ c₂ h
    funext j
    fin_cases j
    · simpa [sols] using congr_fun h 0
    · simpa [sols] using congr_fun h 1
  have hmap0 : (μ.map fun c ↦ sols c 0) = uniformOfFintype Bool := by
    ext b
    simp only [μ, sols, ↓reduceIte, PMF.map_apply, uniformOfFintype_apply, tsum_fintype,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcount : (∑ a : Fin 2 → Bool,
        if b = a 0 then ((2 ^ 2 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        2 * ((4 : ℝ≥0∞)⁻¹) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun a : Fin 2 → Bool ↦ b = a 0).card = 2 := by
        cases b <;> decide
      rw [hc]
      norm_num
    rw [hcount]
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    simp
  have hcf : IsClusterFrozenSelector μ id sols 0 1 0 := by
    rw [isClusterFrozenSelector_iff]
    constructor
    · rw [hmap0, entropy_uniform]
      norm_num
    · have hce : conditionalEntropy (μ.map fun c ↦ (id c, sols c 0)) = 0 := by
        rw [conditionalEntropy]
        have h1 : entropy (μ.map fun c ↦ (id c, sols c 0)) = entropy μ :=
          entropy_map_of_injective μ fun a b h ↦ by simpa using congrArg Prod.fst h
        have h2 : (μ.map fun c ↦ (id c, sols c 0)).map Prod.fst = μ := by
          rw [PMF.map_comp]
          change PMF.map id μ = μ
          exact PMF.map_id μ
        rw [h1, h2, sub_self]
      linarith
  have hsilent : ∀ c ∈ μ.support, msg c = none := by
    intro c _
    exact xorUnitProp_eq_none_of_unassigned sys (fun _ ↦ none) 0 fun r _ ↦
      ⟨1, by decide, by simp [sys], rfl⟩
  exact ⟨hsol, hinj, hcf, fun ρ ε ↦ not_isLocallyContested_of_silent hsilent ρ ε⟩

end XORSATControl

section TwoSATControl

variable {V : Type*}

private theorem implies_cons_unit_iff {φ : CNF V} {ℓ a b : Literal V} :
    CNF.Implies ([ℓ] :: φ) a b ↔ φ.Implies a b ∨ (a = ℓ.negate ∧ b = ℓ) := by
  simp only [CNF.Implies, List.mem_cons, exists_eq_or_imp]
  constructor
  · rintro (⟨h1, h2, _⟩ | h)
    · right
      simp only [List.not_mem_nil, or_false] at h1 h2
      exact ⟨by rw [← negate_negate a, h1], h2⟩
    · exact Or.inl h
  · rintro (h | ⟨rfl, rfl⟩)
    · exact Or.inr h
    · left
      refine ⟨by simp [negate_negate], by simp, fun m hm ↦ Or.inr (by simpa using hm)⟩

private theorem reach_cons_unit_cases {φ : CNF V} {ℓ a b : Literal V}
    (h : Relation.ReflTransGen (CNF.Implies ([ℓ] :: φ)) a b) :
    Relation.ReflTransGen φ.Implies a b ∨
      (Relation.ReflTransGen φ.Implies a ℓ.negate ∧ Relation.ReflTransGen φ.Implies ℓ b) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail c d _ hcd ih =>
    rcases implies_cons_unit_iff.mp hcd with hφ | ⟨rfl, rfl⟩
    · rcases ih with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.tail hφ)
      · exact Or.inr ⟨h1, h2.tail hφ⟩
    · rcases ih with h1 | ⟨h1, _⟩
      · exact Or.inr ⟨h1, .refl⟩
      · exact Or.inr ⟨h1, .refl⟩

/-- **2-SAT forced-literal characterization (`main.tex:372`)**: For any satisfiable 2-CNF formula
`φ`, a literal `ℓ` is falsified by every satisfying assignment iff `ℓ ⇝ ¬ℓ` in the implication
graph `φ.Implies`. -/
theorem twoSAT_forcedLiteral_iff {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 2)
    (hsat : φ.Satisfiable) (ℓ : Literal V) :
    (∀ σ ∈ solSet φ, σ ℓ.1 = !ℓ.2) ↔ Relation.ReflTransGen φ.Implies ℓ ℓ.negate := by
  constructor
  · intro hforced
    by_contra hnoreach
    have hnil : [] ∉ ([ℓ] :: φ) := by
      rw [List.mem_cons]
      rintro (h | h)
      · cases h
      · exact CNF.not_satisfiable_of_nil_mem h hsat
    have hw' : ∀ c ∈ ([ℓ] :: φ), c.length ≤ 2 := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp
      · exact hw c hc'
    have hsat' : CNF.Satisfiable ([ℓ] :: φ) := by
      refine CNF.satisfiable_of_width_le_two hw' hnil fun w hwcycle ↦ ?_
      rcases reach_cons_unit_cases hwcycle.1 with h1 | ⟨h1a, h1b⟩
      · rcases reach_cons_unit_cases hwcycle.2 with h2 | ⟨h2a, h2b⟩
        · exact CNF.not_satisfiable_of_reach h1 h2 hsat
        · exact hnoreach ((h2b.trans h1).trans h2a)
      · rcases reach_cons_unit_cases hwcycle.2 with h2 | ⟨h2a, h2b⟩
        · exact hnoreach ((h1b.trans h2).trans h1a)
        · exact hnoreach (h1b.trans h2a)
    obtain ⟨σ, hσ⟩ := hsat'
    rw [CNF.eval_cons, Bool.and_eq_true] at hσ
    have hσℓ : σ ℓ.1 = ℓ.2 := by
      simpa [Clause.eval_eq_true_iff] using hσ.1
    have hcontra := hforced σ (mem_solSet_iff.mpr hσ.2)
    rw [hσℓ] at hcontra
    cases h : ℓ.2 <;> simp [h] at hcontra
  · intro hreach σ hσ
    by_cases hval : σ ℓ.1 = ℓ.2
    · exfalso
      exact (holds_negate σ ℓ).mp (CNF.eval_of_reach (mem_solSet_iff.mp hσ) hreach hval) hval
    · cases h1 : σ ℓ.1 <;> cases h2 : ℓ.2 <;> simp_all

/-- **Section 7.2 (`main.tex:372`)**: A variable `v` in a satisfiable 2-SAT formula is forced
`false` iff `(v, true) ⇝ (v, false)` in the implication graph. -/
theorem twoSAT_forcedFalse_iff {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 2)
    (hsat : φ.Satisfiable) (v : V) :
    (∀ σ ∈ solSet φ, σ v = false) ↔
      Relation.ReflTransGen φ.Implies (v, true) (v, false) :=
  twoSAT_forcedLiteral_iff hw hsat (v, true)

/-- **Section 7.2 (`main.tex:372`)**: A variable `v` in a satisfiable 2-SAT formula is forced
`true` iff `(v, false) ⇝ (v, true)` in the implication graph. -/
theorem twoSAT_forcedTrue_iff {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 2)
    (hsat : φ.Satisfiable) (v : V) :
    (∀ σ ∈ solSet φ, σ v = true) ↔
      Relation.ReflTransGen φ.Implies (v, false) (v, true) :=
  twoSAT_forcedLiteral_iff hw hsat (v, false)

/-- **Section 7.2 (`main.tex:372`)**: A variable `v` in a satisfiable 2-SAT formula is
non-backbone iff neither `(v, true) ⇝ (v, false)` nor `(v, false) ⇝ (v, true)` holds in the
implication graph. -/
theorem twoSAT_isNonBackbone_iff {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 2)
    (hsat : φ.Satisfiable) (v : V) :
    IsNonBackbone φ v ↔
      ¬ Relation.ReflTransGen φ.Implies (v, true) (v, false) ∧
      ¬ Relation.ReflTransGen φ.Implies (v, false) (v, true) := by
  rw [← not_isBackbone_iff_isNonBackbone, isBackbone_iff_exists_const hsat,
    ← twoSAT_forcedFalse_iff hw hsat v, ← twoSAT_forcedTrue_iff hw hsat v]
  simp only [Bool.exists_bool, not_or]

/-- **2-SAT equality chain `F_n` (`main.tex:375-378`)**:
`F_n = ⋀_{i=0}^{n-2} (¬x_i ∨ x_{i+1}) ∧ (x_i ∨ ¬x_{i+1})`. -/
def equalityChain (n : ℕ) : CNF (Fin n) :=
  (List.finRange (n - 1)).flatMap fun i ↦
    let v₁ : Fin n := ⟨i.1, by omega⟩
    let v₂ : Fin n := ⟨i.1 + 1, by omega⟩
    [[(v₁, false), (v₂, true)], [(v₁, true), (v₂, false)]]

/-- Every clause of `equalityChain n` has width exactly `2` (hence `≤ 2`). -/
theorem equalityChain_width (n : ℕ) : ∀ c ∈ equalityChain n, c.length ≤ 2 := by
  intro c hc
  simp only [equalityChain, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨_, _, rfl | rfl⟩ := hc <;> simp

/-- **Exact solution set of `F_n` (`main.tex:379`)**: For `n ≥ 1`, an assignment satisfies
`equalityChain n` iff it is identically `false` (`0^n`) or identically `true` (`1^n`). -/
theorem equalityChain_eval_iff {n : ℕ} (hn : 1 ≤ n) (σ : Fin n → Bool) :
    σ ∈ solSet (equalityChain n) ↔ σ = (fun _ ↦ false) ∨ σ = (fun _ ↦ true) := by
  constructor
  · intro hσ
    have hadj : ∀ (k : ℕ) (hk : k + 1 < n), σ ⟨k, by omega⟩ = σ ⟨k + 1, hk⟩ := by
      intro k hk
      have h1 : [(⟨k, by omega⟩, false), (⟨k + 1, hk⟩, true)] ∈ equalityChain n := by
        simp only [equalityChain, List.mem_flatMap]
        exact ⟨⟨k, by omega⟩, List.mem_finRange _, by simp⟩
      have h2 : [(⟨k, by omega⟩, true), (⟨k + 1, hk⟩, false)] ∈ equalityChain n := by
        simp only [equalityChain, List.mem_flatMap]
        exact ⟨⟨k, by omega⟩, List.mem_finRange _, by simp⟩
      have hc1 := (Clause.eval_eq_true_iff σ _).mp
        ((CNF.eval_eq_true_iff σ _).mp (mem_solSet_iff.mp hσ) _ h1)
      have hc2 := (Clause.eval_eq_true_iff σ _).mp
        ((CNF.eval_eq_true_iff σ _).mp (mem_solSet_iff.mp hσ) _ h2)
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at hc1 hc2
      cases hL : σ ⟨k, by omega⟩ <;> cases hR : σ ⟨k + 1, hk⟩ <;> simp_all
    have hconst : ∀ i : Fin n, σ i = σ ⟨0, hn⟩ := by
      intro ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← hadj k hk, ih (by omega)]
    cases h0 : σ ⟨0, hn⟩
    · left; funext i; exact (hconst i).trans h0
    · right; funext i; exact (hconst i).trans h0
  · rintro (rfl | rfl)
    · rw [mem_solSet_iff, CNF.eval_eq_true_iff]
      intro c hc
      simp only [equalityChain, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨i, _, rfl | rfl⟩ := hc
      · rw [Clause.eval_eq_true_iff]; exact ⟨(⟨i.1, by omega⟩, false), by simp, rfl⟩
      · rw [Clause.eval_eq_true_iff]; exact ⟨(⟨i.1 + 1, by omega⟩, false), by simp, rfl⟩
    · rw [mem_solSet_iff, CNF.eval_eq_true_iff]
      intro c hc
      simp only [equalityChain, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨i, _, rfl | rfl⟩ := hc
      · rw [Clause.eval_eq_true_iff]; exact ⟨(⟨i.1 + 1, by omega⟩, true), by simp, rfl⟩
      · rw [Clause.eval_eq_true_iff]; exact ⟨(⟨i.1, by omega⟩, true), by simp, rfl⟩

/-- For `n ≥ 1`, `equalityChain n` has exactly two satisfying assignments: `0^n` and `1^n`
(`main.tex:379`). -/
theorem equalityChain_solSet_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun σ : Fin n → Bool ↦ σ ∈ solSet (equalityChain n)).card = 2 := by
  have heq : (Finset.univ.filter fun σ : Fin n → Bool ↦ σ ∈ solSet (equalityChain n)) =
      {fun _ ↦ false, fun _ ↦ true} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact equalityChain_eval_iff hn σ
  rw [heq, Finset.card_pair]
  intro h
  have h0 := congr_fun h ⟨0, hn⟩
  exact Bool.false_ne_true h0

/-- For `n ≥ 1`, every variable `i : Fin n` in `equalityChain n` is non-backbone
(`main.tex:374`). -/
theorem equalityChain_isNonBackbone {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    IsNonBackbone (equalityChain n) i :=
  (isNonBackbone_iff _ i).mpr
    ⟨fun _ ↦ false, (equalityChain_eval_iff hn _).mpr (Or.inl rfl),
      fun _ ↦ true, (equalityChain_eval_iff hn _).mpr (Or.inr rfl), Bool.false_ne_true⟩

/-- **Local ambiguity of `F_n` (`main.tex:379`)**: Under uniform sampling over the two solutions
`0^n` and `1^n`, any flip-invariant local neighborhood view `localView` (`localView (0^n) =
localView (1^n)`) has total variation distance `0`, while every variable `i` is a `(1, 0)`
cluster-frozen selector. -/
theorem equalityChain_tv_zero {n : ℕ} {L : Type*} [Fintype L]
    (i : Fin n) (localView : (Fin n → Bool) → L)
    (hsym : localView (fun _ ↦ false) = localView (fun _ ↦ true)) :
    let μ : PMF Bool := uniformOfFintype Bool
    let assign : Bool → Fin n → Bool := fun c _ ↦ c
    IsClusterFrozenSelector μ id assign i 1 0 ∧
    IsLocallyUnreconstructableTV μ (fun c ↦ localView (assign c)) (fun c ↦ assign c i) 0 := by
  classical
  intro μ assign
  constructor
  · rw [isClusterFrozenSelector_iff]
    constructor
    · have hmap : (μ.map fun c ↦ assign c i) = uniformOfFintype Bool := by
        change PMF.map id (uniformOfFintype Bool) = uniformOfFintype Bool
        exact PMF.map_id _
      rw [hmap, entropy_uniform]
      norm_num
    · have hce : conditionalEntropy (μ.map fun c ↦ (id c, assign c i)) = 0 := by
        rw [conditionalEntropy]
        have h1 : entropy (μ.map fun c ↦ (id c, assign c i)) = entropy μ :=
          entropy_map_of_injective μ fun a b h ↦ by simpa using congrArg Prod.fst h
        have h2 : (μ.map fun c ↦ (id c, assign c i)).map Prod.fst = μ := by
          rw [PMF.map_comp]
          change PMF.map id μ = μ
          exact PMF.map_id μ
        rw [h1, h2, sub_self]
      linarith
  · rw [isLocallyUnreconstructableTV_iff]
    have hconst : ∀ c : Bool, localView (assign c) = localView (fun _ ↦ false) := by
      intro c
      cases c
      · rfl
      · exact hsym.symm
    have hcond : ∀ b : Bool,
        conditionalSnd (μ.map fun c ↦ (assign c i, localView (assign c))) b =
          PMF.pure (localView (fun _ ↦ false)) := by
      intro b
      ext l
      have hfst : ((μ.map fun c ↦ (assign c i, localView (assign c))).map Prod.fst) = μ := by
        rw [PMF.map_comp]
        change PMF.map id μ = μ
        exact PMF.map_id μ
      have hb : b ∈ ((μ.map fun c ↦ (assign c i, localView (assign c))).map Prod.fst).support := by
        rw [hfst]
        simp [μ]
      rw [conditionalSnd_apply _ b hb l, hfst]
      have hnum : (μ.map fun c ↦ (assign c i, localView (assign c))) (b, l) =
          if l = localView (fun _ ↦ false) then μ b else 0 := by
        rw [PMF.map_apply, tsum_eq_single b]
        · simp [assign, hconst b]
        · intro c hc
          simp [assign, Prod.mk.injEq, Ne.symm hc]
      rw [hnum]
      by_cases hl : l = localView (fun _ ↦ false)
      · subst hl
        rw [ite_eq_left rfl, PMF.pure_apply_self,
          ENNReal.div_self (by simp [μ]) (PMF.apply_ne_top _ _)]
      · rw [ite_eq_right hl, ENNReal.zero_div, PMF.pure_apply, ite_eq_right hl]
    rw [hcond false, hcond true, dist_self]

end TwoSATControl

section SafeCoordinateExposersAndUCSC

/-- **Definition 8.1 (`main.tex:385-387`)**: A search *safe coordinate exposer* (SCE) for a class
`C` of instances with satisfaction relation `Sat` outputs a selector set `selectorSet I` and a
decoder `decoder I` that, for every selector assignment `τ : selectorSet I → Bool`, either returns
a satisfying assignment extending `τ` or certifies that no satisfying assignment extends `τ`. -/
structure SearchSCE (Inst V : Type*) (C : Set Inst) (Sat : Inst → (V → Bool) → Prop) where
  /-- Preprocessing map outputting the selector coordinate set `S(I)`. -/
  selectorSet : Inst → Finset V
  /-- Decoder `D_I(τ)` returning either `some σ` extending `τ` or `none` (UNSAT). -/
  decoder : (I : Inst) → (selectorSet I → Bool) → Option (V → Bool)
  /-- Soundness: any returned assignment satisfies `I` and agrees with `τ` on `S(I)`. -/
  decoder_some : ∀ I ∈ C, ∀ τ σ, decoder I τ = some σ →
    Sat I σ ∧ ∀ v : selectorSet I, σ v.1 = τ v
  /-- Completeness: returning `none` certifies no satisfying assignment extends `τ`. -/
  decoder_none : ∀ I ∈ C, ∀ τ, decoder I τ = none →
    ¬ ∃ σ, Sat I σ ∧ ∀ v : selectorSet I, σ v.1 = τ v

/-- Search procedure induced by enumerating all `2 ^ |S(I)|` selector assignments of a
`SearchSCE` (`main.tex:389`). -/
noncomputable def searchFromSCE {Inst V : Type*} {C : Set Inst}
    {Sat : Inst → (V → Bool) → Prop} (sce : SearchSCE Inst V C Sat) (I : Inst) :
    Option (V → Bool) := by
  classical
  exact (Finset.univ : Finset (sce.selectorSet I → Bool)).toList.findSome? (sce.decoder I)

/-- **Enumeration soundness & completeness (`main.tex:389`)**: Enumerating all `2 ^ |S(I)|`
assignments to a `SearchSCE`'s selector set yields a sound and complete search algorithm for `C`. -/
theorem searchFromSCE_sound_complete {Inst V : Type*} {C : Set Inst}
    {Sat : Inst → (V → Bool) → Prop} (sce : SearchSCE Inst V C Sat)
    {I : Inst} (hI : I ∈ C) :
    (∀ σ, searchFromSCE sce I = some σ → Sat I σ) ∧
    ((searchFromSCE sce I).isSome ↔ ∃ σ, Sat I σ) := by
  classical
  constructor
  · intro σ hσ
    unfold searchFromSCE at hσ
    obtain ⟨τ, _, hdec⟩ := List.exists_of_findSome?_eq_some hσ
    exact (sce.decoder_some I hI τ σ hdec).1
  · constructor
    · intro hsome
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hsome
      unfold searchFromSCE at hσ
      obtain ⟨τ, _, hdec⟩ := List.exists_of_findSome?_eq_some hσ
      exact ⟨σ, (sce.decoder_some I hI τ σ hdec).1⟩
    · rintro ⟨σ, hσ⟩
      let τ : sce.selectorSet I → Bool := fun v ↦ σ v.1
      have hne : sce.decoder I τ ≠ none := fun hnone ↦
        sce.decoder_none I hI τ hnone ⟨σ, hσ, fun _ ↦ rfl⟩
      obtain ⟨σ', hσ'⟩ := Option.ne_none_iff_exists'.mp hne
      have hmem : τ ∈ (Finset.univ : Finset (sce.selectorSet I → Bool)).toList := by simp
      have hfind : (Finset.univ : Finset (sce.selectorSet I → Bool)).toList.findSome?
          (sce.decoder I) ≠ none := by
        intro hnone
        have := List.findSome?_eq_none_iff.mp hnone τ hmem
        exact hne this
      exact Option.isSome_iff_ne_none.mpr hfind

/-- **Trivial zero-selector SCE (`main.tex:389`)**: Any sound and complete search procedure for a
class `C` immediately yields a `SearchSCE` with empty selector set `S(I) = ∅`. -/
def trivialSearchSCE_of_search {Inst V : Type*} {C : Set Inst}
    {Sat : Inst → (V → Bool) → Prop}
    (search : Inst → Option (V → Bool))
    (hsound : ∀ I ∈ C, ∀ σ, search I = some σ → Sat I σ)
    (hcomp : ∀ I ∈ C, search I = none → ¬ ∃ σ, Sat I σ) :
    SearchSCE Inst V C Sat where
  selectorSet _ := ∅
  decoder I _ := search I
  decoder_some I hI _ σ hσ := ⟨hsound I hI σ hσ, fun v ↦ absurd v.2 (Finset.notMem_empty v.1)⟩
  decoder_none I hI _ hnone := fun ⟨σ, hσ, _⟩ ↦ hcomp I hI hnone ⟨σ, hσ⟩

/-- **2-SAT zero-selector SCE (`main.tex:379,389`)**: SCC condensation via
`Cslib.Algorithms.Lean.TwoSAT.solveFin` yields a `SearchSCE` for 2-SAT on `Fin n` with
`S(I) = ∅`. -/
def twoSAT_searchSCE (n : ℕ) :
    SearchSCE (CNF (Fin n)) (Fin n) {φ | ∀ c ∈ φ, c.length ≤ 2}
      (fun φ σ ↦ φ.eval σ = true) :=
  trivialSearchSCE_of_search
    (Cslib.Algorithms.Lean.TwoSAT.solveFin n)
    (fun _ _ _ h ↦ (Cslib.Algorithms.Lean.TwoSAT.solveFin_eq_some h).2)
    (fun φ hφ hnone hsat ↦ by
      have hsome := (Cslib.Algorithms.Lean.TwoSAT.isSome_solveFin_iff n φ).mpr ⟨hφ, hsat⟩
      simp [hnone] at hsome)

/-- **Definition 8.2 (`main.tex:391-393`)**: A *parametric safe coordinate exposer* extends a
`SearchSCE` with an equivalence relation `rel I` on assignments (equality for all solutions, or
cluster equivalence for all clusters) so that selector assignments address all equivalence classes
without duplication. -/
structure ParametricSCE (Inst V : Type*) (C : Set Inst) (Sat : Inst → (V → Bool) → Prop)
    extends SearchSCE Inst V C Sat where
  /-- Allowed equivalence relation on solutions (e.g. equality or cluster identity). -/
  rel : Inst → Setoid (V → Bool)
  /-- Surjectivity: every satisfying assignment is equivalent to some decoded selector choice. -/
  addresses_all : ∀ I ∈ C, ∀ σ, Sat I σ →
    ∃ τ σ', decoder I τ = some σ' ∧ (rel I).r σ' σ
  /-- No duplication beyond `rel`: distinct selector assignments map to inequivalent solutions. -/
  no_duplication : ∀ I ∈ C, ∀ τ₁ τ₂ σ₁ σ₂,
    decoder I τ₁ = some σ₁ → decoder I τ₂ = some σ₂ → (rel I).r σ₁ σ₂ → τ₁ = τ₂

/-- **XORSAT Parametric SCE (`main.tex:392`)**: Free-coordinate parameterization yields a
`ParametricSCE` (with equality as equivalence relation) for the class of satisfiable `XorSystem`s,
with `|S(sys)| = dim(ker A)`. -/
noncomputable def xorsat_parametricSCE (m n : ℕ) :
    ParametricSCE (XorSystem m n) (Fin n) {sys | sys.Satisfiable}
      (fun sys σ ↦ (fun i ↦ boolToZMod2 (σ i)) ∈ sys.solSet) := by
  classical
  have hchoice : ∀ sys : XorSystem m n,
      ∃ (S : Finset (Fin n)) (dec : (S → ZMod 2) → (Fin n → ZMod 2)),
        sys.Satisfiable →
          S.card = Module.finrank (ZMod 2) (LinearMap.ker sys.A.mulVecLin) ∧
          (∀ τ, dec τ ∈ sys.solSet) ∧
          (∀ τ (i : S), dec τ i.1 = τ i) ∧
          (∀ x ∈ sys.solSet, dec (fun i ↦ x i.1) = x) := by
    intro sys
    by_cases hsat : sys.Satisfiable
    · obtain ⟨S, dec, h⟩ := exists_xorsat_freeCoordinates sys hsat
      exact ⟨S, dec, fun _ ↦ h⟩
    · exact ⟨∅, fun _ _ ↦ 0, fun h ↦ absurd h hsat⟩
  choose S dec hspec using hchoice
  refine
    { selectorSet := S
      decoder := fun sys τ ↦
        some fun i ↦ zmod2ToBool (dec sys (fun j ↦ boolToZMod2 (τ j)) i)
      decoder_some := fun sys hsat τ σ hσ ↦ by
        obtain rfl := Option.some.inj hσ
        obtain ⟨_, hsol, hext, _⟩ := hspec sys hsat
        refine ⟨?_, fun v ↦ ?_⟩
        · simpa only [boolToZMod2_zmod2ToBool] using hsol (fun j ↦ boolToZMod2 (τ j))
        · dsimp only
          rw [hext _ v, zmod2ToBool_boolToZMod2]
      decoder_none := fun _ _ _ h ↦ by cases h
      rel := fun _ ↦ ⟨Eq, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
      addresses_all := fun sys hsat σ hσ ↦ by
        obtain ⟨_, _, _, hrec⟩ := hspec sys hsat
        refine ⟨fun i ↦ σ i.1, fun i ↦ zmod2ToBool (dec sys (fun j ↦ boolToZMod2 (σ j.1)) i),
          rfl, ?_⟩
        funext i
        have hrec' := congr_fun (hrec (fun j ↦ boolToZMod2 (σ j)) hσ) i
        rw [hrec', zmod2ToBool_boolToZMod2]
      no_duplication := fun sys hsat τ₁ τ₂ σ₁ σ₂ h₁ h₂ heq ↦ by
        obtain rfl := Option.some.inj h₁
        obtain rfl := Option.some.inj h₂
        obtain ⟨_, _, hext, _⟩ := hspec sys hsat
        funext v
        have hv := congr_fun heq v.1
        rw [hext _ v, hext _ v, zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at hv
        exact hv }

/-- **Definition 8.3 (`main.tex:395-401`)**: Unavoidable contested selector cost `UCSC_A(F)` as the
minimum number of locally contested selector decisions remaining across procedures `P ∈ A`
(valued in `ℕ∞` to guard against the empty-class totalization `sInf ∅ = 0`). -/
noncomputable def ucsc {Proc : Type*} (A : Set Proc) (contestedCount : Proc → ℕ) : ℕ∞ :=
  ⨅ P ∈ A, (contestedCount P : ℕ∞)

/-- Distributional expected UCSC over a finite instance distribution `D` (`main.tex:402`). -/
noncomputable def expectedUCSC {Inst : Type*} [Fintype Inst]
    (D : PMF Inst) (ucscVal : Inst → ℕ) : ℝ :=
  ∑ F : Inst, (D F).toReal * (ucscVal F : ℝ)

/-- Expanding the allowed preprocessing class `A₁ ⊆ A₂` can only decrease `UCSC`. -/
theorem ucsc_antitone {Proc : Type*} {A₁ A₂ : Set Proc} (h : A₁ ⊆ A₂)
    (contestedCount : Proc → ℕ) :
    ucsc A₂ contestedCount ≤ ucsc A₁ contestedCount :=
  biInf_mono h

/-- `UCSC_A(F) = 0` holds iff some allowed procedure `P ∈ A` eliminates all residual contested
selectors (`main.tex:405`). -/
theorem ucsc_eq_zero_iff {Proc : Type*} (A : Set Proc) (contestedCount : Proc → ℕ) :
    ucsc A contestedCount = 0 ↔ ∃ P ∈ A, contestedCount P = 0 := by
  constructor
  · intro h0
    by_contra hnone
    push Not at hnone
    have hge : (1 : ℕ∞) ≤ ucsc A contestedCount := by
      refine le_iInf₂ fun P hP ↦ ?_
      have hpos : 1 ≤ contestedCount P := Nat.pos_of_ne_zero (hnone P hP)
      exact_mod_cast hpos
    rw [h0] at hge
    exact absurd hge (by decide)
  · rintro ⟨P, hP, h0⟩
    refine le_antisymm ?_ bot_le
    calc
      ucsc A contestedCount ≤ (contestedCount P : ℕ∞) := iInf₂_le P hP
      _ = 0 := by simp [h0]

/-- Whenever `A` is nonempty, `UCSC_A(F)` is attained by some procedure `P ∈ A`. -/
theorem exists_ucsc_attained {Proc : Type*} {A : Set Proc} (hA : A.Nonempty)
    (contestedCount : Proc → ℕ) :
    ∃ P ∈ A, (contestedCount P : ℕ∞) = ucsc A contestedCount := by
  have : Nonempty A := hA.to_subtype
  obtain ⟨⟨P, hP⟩, hmin⟩ :=
    ENat.exists_eq_iInf (f := fun x : A ↦ (contestedCount x.1 : ℕ∞))
  refine ⟨P, hP, ?_⟩
  rw [hmin, ucsc, iInf_subtype]

/-- **3-XORSAT polymorphism (`main.tex:409-411`)**: The 3-XORSAT constraint language
(`Cslib.Logic.PL.CSP.paritySem` at arity `3`) admits the ternary affine/parity polymorphism and
therefore satisfies `Cslib.Logic.PL.CSP.HasSchaeferPolymorphism`. -/
theorem xorsat_hasSchaeferPolymorphism :
    Cslib.Logic.PL.CSP.HasSchaeferPolymorphism (fun _ : Bool ↦ 3)
      Cslib.Logic.PL.CSP.paritySem := by
  right; right; right; right; right
  intro b a ha
  simp only [Cslib.Logic.PL.CSP.booleanRelation, Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Cslib.Logic.PL.CSP.paritySem_three,
    beq_iff_eq] at ha ⊢
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have hpar : ∀ x y z : Bool, Cslib.parity 3 ![x, y, z] = (x ^^ y ^^ z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  have hvec : ∀ i : Fin 3, (fun j : Fin 3 ↦ a j i) = ![a 0 i, a 1 i, a 2 i] := by
    intro i; funext j; fin_cases j <;> rfl
  rw [hvec 0, hvec 1, hvec 2, hpar, hpar, hpar]
  have hrearr :
      ((a 0 0 ^^ a 1 0 ^^ a 2 0) ^^ (a 0 1 ^^ a 1 1 ^^ a 2 1) ^^ (a 0 2 ^^ a 1 2 ^^ a 2 2)) =
      ((a 0 0 ^^ a 0 1 ^^ a 0 2) ^^ (a 1 0 ^^ a 1 1 ^^ a 1 2) ^^ (a 2 0 ^^ a 2 1 ^^ a 2 2)) := by
    have hxor : ∀ x y : Bool, boolToZMod2 (x ^^ y) = boolToZMod2 x + boolToZMod2 y := by
      intro x y; cases x <;> cases y <;> rfl
    apply zmod2EquivBool.symm.injective
    change boolToZMod2 _ = boolToZMod2 _
    simp only [hxor]
    ring
  rw [hrearr, h0, h1, h2]
  cases b <;> rfl

/-- The full 3-SAT Boolean constraint language indexed by all `8` clause sign patterns
`p : Fin 3 → Bool`: a tuple `bits` satisfies clause `p` iff at least one coordinate matches `p`. -/
def threeSATSem (p : Fin 3 → Bool) (bits : List Bool) : Bool :=
  match bits with
  | [b₀, b₁, b₂] => (b₀ == p 0) || (b₁ == p 1) || (b₂ == p 2)
  | _ => false

/-- **Full 3-SAT lacks all six Schaefer polymorphisms (`main.tex:411`)**: the algebraic signature
of the normal-form barrier separating 3-SAT from tractable Schaefer languages. -/
theorem threeSAT_not_hasSchaeferPolymorphism :
    ¬ Cslib.Logic.PL.CSP.HasSchaeferPolymorphism (fun _ : Fin 3 → Bool ↦ 3) threeSATSem := by
  rintro (h0 | h1 | hand | hor | hmaj | hpar)
  · have h := h0 (fun _ ↦ true) (fun _ _ ↦ true) (fun _ ↦ by
      simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem])
    simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · have h := h1 (fun _ ↦ false) (fun _ _ ↦ false) (fun _ ↦ by
      simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem])
    simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · let a : Fin 2 → Fin 3 → Bool := ![![true, false, false], ![false, true, false]]
    have ha : ∀ j, a j ∈ Cslib.Logic.PL.CSP.booleanRelation
        (fun _ ↦ 3) threeSATSem (fun _ ↦ true) :=
      fun j ↦ by fin_cases j <;> simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem]
    have h := hand (fun _ ↦ true) a ha
    simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · let a : Fin 2 → Fin 3 → Bool := ![![false, true, true], ![true, false, true]]
    have ha : ∀ j, a j ∈ Cslib.Logic.PL.CSP.booleanRelation
        (fun _ ↦ 3) threeSATSem (fun _ ↦ false) :=
      fun j ↦ by fin_cases j <;> simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem]
    have h := hor (fun _ ↦ false) a ha
    simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · let a : Fin 3 → Fin 3 → Bool :=
      ![![true, false, false], ![false, true, false], ![false, false, true]]
    have ha : ∀ j, a j ∈ Cslib.Logic.PL.CSP.booleanRelation
        (fun _ ↦ 3) threeSATSem (fun _ ↦ true) :=
      fun j ↦ by fin_cases j <;> simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem]
    have h := hmaj (fun _ ↦ true) a ha
    have hval : (fun i : Fin 3 ↦ Cslib.majority 3 (fun j ↦ a j i)) = fun _ ↦ false := by
      funext i; fin_cases i <;> decide
    rw [hval] at h
    simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · let a : Fin 3 → Fin 3 → Bool :=
      ![![true, false, false], ![false, true, false], ![true, true, false]]
    have ha : ∀ j, a j ∈ Cslib.Logic.PL.CSP.booleanRelation
        (fun _ ↦ 3) threeSATSem (fun _ ↦ true) :=
      fun j ↦ by fin_cases j <;> simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem]
    have h := hpar (fun _ ↦ true) a ha
    have hval : (fun i : Fin 3 ↦ Cslib.parity 3 (fun j ↦ a j i)) = fun _ ↦ false := by
      funext i; fin_cases i <;> decide
    rw [hval] at h
    simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h

end SafeCoordinateExposersAndUCSC

end Papers.arxiv_2606_16063
