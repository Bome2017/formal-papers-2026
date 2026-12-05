module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Guodong Zhou, "A Symmetric
   Counterexample to the Snashall--Solberg Conjecture", arXiv:2608.17706,
   https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HochschildCohomology.Cohomology
public import Papers.arxiv_2608_17706.KoszulHomotopy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Bar-to-Koszul Comparison Map and Koszul Cochain Pullback

This module constructs the bar-to-Koszul chain comparison map `barToKoszul`, proves its chain-map
identities with `koszulAug` and `koszulDiff`, defines the Koszul cochain complex
`KoszulCochain K n` with differential `koszulCoboundary`, defines the cochain map
`koszulToHochschild` into `HochschildCochain K (XuSnashallAlgebra K)`, and establishes radical
containment for pullbacks of radical-valued Koszul cochains.

## Main definitions

* `Papers.arxiv_2608_17706.barToKoszul`: bar-to-Koszul comparison multilinear map `Bₙ → Pₙ`.
* `Papers.arxiv_2608_17706.IdempCorner`, `Papers.arxiv_2608_17706.KoszulCochain`:
  idempotent corners `eᵢ A eⱼ` and Koszul `n`-cochains `Hom_{A-A}(Pₙ, A)`.
* `Papers.arxiv_2608_17706.koszulCochainEval`, `Papers.arxiv_2608_17706.koszulCoboundary`:
  evaluation of Koszul cochains as bimodule maps `Pₙ → A` and the Koszul coboundary `d^*`.
* `Papers.arxiv_2608_17706.koszulToHochschild`: cochain map from `KoszulCochain K n` to
  `HochschildCochain K (XuSnashallAlgebra K) n`.
* `Papers.arxiv_2608_17706.KoszulCochainInRad`: predicate asserting that all generator values
  of a Koszul cochain lie in `xuSnashallRad K`.

## Main results

* `Papers.arxiv_2608_17706.koszulAug_comp_barToKoszul_zero`,
  `Papers.arxiv_2608_17706.koszulDiff_comp_barToKoszul`: chain-map compatibility of
  `barToKoszul`.
* `Papers.arxiv_2608_17706.koszulCochainEval_koszulCoboundary`,
  `Papers.arxiv_2608_17706.hochschildCoboundaryDeg_koszulToHochschild`: chain-map property of
  `koszulToHochschild`.
* `Papers.arxiv_2608_17706.koszulToHochschild_mem_xuSnashallRad`: radical-valued Koszul
  cochains pull back to radical-valued Hochschild cochains.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by transporting cochains along the Koszul-to-bar comparison map.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite RingTheory

/-! ### 1. Bar-to-Koszul chain comparison map `barToKoszul` -/

private theorem smul_K_comm_left_chain {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (a : XuSnashallAlgebra K) (x : KoszulChain K n) : a • (c • x) = c • (a • x) := by
  rw [← algebraMap_smul (XuSnashallAlgebra K) c x,
    ← algebraMap_smul (XuSnashallAlgebra K) c (a • x), ← smul_assoc, ← smul_assoc,
    smul_eq_mul, smul_eq_mul, Algebra.commutes]

private theorem tail_update_zero {α : Type*} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (t : Fin (n + 1) → α) (z : α) :
    Fin.tail (Function.update t 0 z) = Fin.tail t := by
  funext j
  simp [Fin.tail]

private theorem tail_update_succ {α : Type*} {n : ℕ} [DecidableEq (Fin (n + 1))]
    (t : Fin (n + 1) → α) (j : Fin n) (z : α) :
    Fin.tail (Function.update t j.succ z) = Function.update (Fin.tail t) j z := by
  funext k
  by_cases h : k = j
  · subst h; simp [Fin.tail]
  · simp [Fin.tail, Function.update_of_ne (Fin.succ_inj.ne.mpr h), Function.update_of_ne h]

/-- Bar-to-Koszul comparison multilinear map `φₙ : Aⁿ → Pₙ` defined inductively via
`φ₀() = e₁ ⊗ e₁ + e₂ ⊗ e₂` and `φ_{n+1}(a₀, …, aₙ) = sₙ(a₀ • φₙ(a₁, …, aₙ))`. -/
noncomputable def barToKoszul (K : Type*) [CommRing K] :
    (n : ℕ) → ((Fin n → XuSnashallAlgebra K) →ₘₗ[K] KoszulChain K n)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id K)
      (fun _ : Fin 0 ↦ XuSnashallAlgebra K) (koszulSec K 1)
  | n + 1 =>
    { toFun := fun t ↦ koszulHomotopy K n (t 0 • barToKoszul K n (Fin.tail t))
      map_update_add' := fun t i x y ↦ by
        cases i using Fin.cases with
        | zero =>
          simp only [Function.update_self, tail_update_zero, add_smul, map_add]
        | succ j =>
          have h0 : Function.update t j.succ (x + y) 0 = t 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have h1 : Function.update t j.succ x 0 = t 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have h2 : Function.update t j.succ y 0 = t 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          simp only [h0, h1, h2, tail_update_succ, MultilinearMap.map_update_add, smul_add, map_add]
      map_update_smul' := fun t i c x ↦ by
        cases i using Fin.cases with
        | zero =>
          simp only [Function.update_self, tail_update_zero, smul_assoc, map_smul,
            RingHom.id_apply]
        | succ j =>
          have h0 : Function.update t j.succ (c • x) 0 = t 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have h1 : Function.update t j.succ x 0 = t 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          simp only [h0, h1, tail_update_succ, MultilinearMap.map_update_smul,
            smul_K_comm_left_chain, map_smul, RingHom.id_apply] }

/-- Evaluation formula for `barToKoszul` in degree `0`. -/
theorem barToKoszul_zero (K : Type*) [CommRing K] (t : Fin 0 → XuSnashallAlgebra K) :
    barToKoszul K 0 t = koszulSec K 1 := by rfl

/-- Generator sum formula for `barToKoszul K 0`. -/
theorem barToKoszul_zero_eq (K : Type*) [CommRing K] (t : Fin 0 → XuSnashallAlgebra K) :
    barToKoszul K 0 t = koszulGen0₁ K + koszulGen0₂ K := by
  rw [barToKoszul_zero, koszulSec_apply, op_one, one_smul]

/-- Inductive evaluation formula for `barToKoszul` in positive degree. -/
theorem barToKoszul_succ (K : Type*) [CommRing K] (n : ℕ)
    (t : Fin (n + 1) → XuSnashallAlgebra K) :
    barToKoszul K (n + 1) t = koszulHomotopy K n (t 0 • barToKoszul K n (Fin.tail t)) := by rfl

/-- Cons evaluation formula for `barToKoszul`. -/
theorem barToKoszul_cons (K : Type*) [CommRing K] (n : ℕ) (x : XuSnashallAlgebra K)
    (t : Fin n → XuSnashallAlgebra K) :
    barToKoszul K (n + 1) (Fin.cons x t) = koszulHomotopy K n (x • barToKoszul K n t) := by
  rw [barToKoszul_succ, Fin.cons_zero, Fin.tail_cons]

/-- Augmentation on `barToKoszul K 0 t` equals `1`. -/
@[simp] theorem koszulAug_barToKoszul_zero (K : Type*) [CommRing K]
    (t : Fin 0 → XuSnashallAlgebra K) :
    koszulAug K (barToKoszul K 0 t) = 1 := by
  rw [barToKoszul_zero, koszulAug_koszulSec]

/-- `ε ∘ d₀ ∘ barToKoszul K 1 = 0`. -/
theorem koszulAug_comp_barToKoszul_zero (K : Type*) [CommRing K]
    (t : Fin 1 → XuSnashallAlgebra K) :
    koszulAug K (koszulDiff K 0 (barToKoszul K 1 t)) = 0 :=
  LinearMap.congr_fun (koszulAug_comp_koszulDiff_zero K) (barToKoszul K 1 t)

private theorem init_eq_cons_init_tail {α : Type*} {n : ℕ} (t : Fin (n + 2) → α) :
    Fin.init t = Fin.cons (t 0) (Fin.init (Fin.tail t)) := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem negOnePow_succ_eq_neg {M : Type*} [AddCommGroup M] (k : ℕ) (x : M) :
    (-1 : ℤ) ^ (k + 1) • x = -((-1 : ℤ) ^ k • x) := by
  rw [pow_succ, mul_comm, mul_smul, neg_one_zsmul]

/-- Chain-map identity relating `koszulDiff K n ∘ barToKoszul K (n + 1)` to the bar boundary. -/
theorem koszulDiff_comp_barToKoszul (K : Type*) [CommRing K] (n : ℕ)
    (t : Fin (n + 1) → XuSnashallAlgebra K) :
    koszulDiff K n (barToKoszul K (n + 1) t) =
      t 0 • barToKoszul K n (Fin.tail t) +
        (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          barToKoszul K n (Fin.contractNth j.castSucc (· * ·) t)) +
        (-1 : ℤ) ^ (n + 1) • (op (t (Fin.last n)) • barToKoszul K n (Fin.init t)) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero, add_zero, barToKoszul_succ,
      eq_sub_of_add_eq (koszulDiff_koszulHomotopy_zero K _), sub_eq_add_neg]
    have ha : koszulAug K (t 0 • barToKoszul K 0 (Fin.tail t)) = t 0 := by
      rw [koszulAug_smul_left, koszulAug_barToKoszul_zero, smul_eq_mul, mul_one]
    have hs : koszulSec K (t 0) = op (t 0) • barToKoszul K 0 (Fin.init t) := by
      rw [barToKoszul_zero_eq, koszulSec_apply]
    have hneg : (-1 : ℤ) ^ (0 + 1) • (op (t (Fin.last 0)) • barToKoszul K 0 (Fin.init t)) =
        -(op (t 0) • barToKoszul K 0 (Fin.init t)) := by
      rw [pow_one, neg_one_smul]; rfl
    rw [ha, hs, hneg]
  | succ m ih =>
    rw [barToKoszul_succ, eq_sub_of_add_eq (koszulDiff_koszulHomotopy_succ K m _),
      koszulDiff_smul_left, ih (Fin.tail t)]
    simp only [smul_add, left_smul_zsmul, Finset.smul_sum, ← op_smul_left_smul, map_add, map_sum,
      map_zsmul, koszulHomotopy_smul_right]
    have h0 :
        koszulHomotopy K m (t 0 • (Fin.tail t) 0 • barToKoszul K m (Fin.tail (Fin.tail t))) =
          barToKoszul K (m + 1) (Fin.contractNth (0 : Fin (m + 1)).castSucc (· * ·) t) := by
      have ht : Fin.cons (t 0) (Fin.tail t) = t := Fin.cons_self_tail t
      conv_rhs => rw [← ht]
      rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, Fin.contractNth_zero_cons,
        barToKoszul_cons, ← mul_smul]
    have hj : ∀ j : Fin m,
        koszulHomotopy K m
          (t 0 • barToKoszul K m (Fin.contractNth j.castSucc (· * ·) (Fin.tail t))) =
          barToKoszul K (m + 1) (Fin.contractNth j.succ.castSucc (· * ·) t) := by
      intro j
      have ht : Fin.cons (t 0) (Fin.tail t) = t := Fin.cons_self_tail t
      conv_rhs => rw [← ht]
      rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, barToKoszul_cons]
    have hlast :
        koszulHomotopy K m (t 0 • barToKoszul K m (Fin.init (Fin.tail t))) =
          barToKoszul K (m + 1) (Fin.init t) := by
      rw [init_eq_cons_init_tail t, barToKoszul_cons]
    have hlast_eq : (Fin.tail t) (Fin.last m) = t (Fin.last (m + 1)) := by rfl
    rw [h0, hlast, hlast_eq]
    have hsum :
        (∑ j : Fin (m + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
            barToKoszul K (m + 1) (Fin.contractNth j.castSucc (· * ·) t)) =
          (-1 : ℤ) ^ (0 + 1) •
              barToKoszul K (m + 1) (Fin.contractNth (0 : Fin (m + 1)).castSucc (· * ·) t) +
            ∑ j : Fin m, (-1 : ℤ) ^ ((j : ℕ) + 1 + 1) •
              barToKoszul K (m + 1) (Fin.contractNth j.succ.castSucc (· * ·) t) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
    rw [hsum]
    simp_rw [hj, negOnePow_succ_eq_neg]
    simp only [pow_zero, one_zsmul, Finset.sum_neg_distrib, neg_neg]
    abel

/-! ### 2. Idempotent corners, Koszul cochains, and pullback to Hochschild cochains -/

/-- The corner `K`-submodule `eᵢ A eⱼ = { x ∈ A | eᵢ * x = x ∧ x * eⱼ = x }`. -/
noncomputable def IdempCorner (K : Type*) [CommRing K] (i j : XuSnashallVertex) :
    Submodule K (XuSnashallAlgebra K) where
  carrier := {x | vertexIdemp K i * x = x ∧ x * vertexIdemp K j = x}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' hx hy := ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩

@[simp] theorem mem_idempCorner {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    {x : XuSnashallAlgebra K} :
    x ∈ IdempCorner K i j ↔ vertexIdemp K i * x = x ∧ x * vertexIdemp K j = x := by rfl

/-- The off-diagonal corner `e₁ A e₂` lies inside `xuSnashallRad K`. -/
theorem idempCorner_one_two_mem_rad {K : Type*} [CommRing K] (x : IdempCorner K .one .two) :
    x.1 ∈ xuSnashallRad K := by
  obtain ⟨hx1, hx2⟩ := mem_idempCorner.mp x.2
  rw [vertexIdemp_one] at hx1; rw [vertexIdemp_two] at hx2
  rw [mem_xuSnashallRad_iff]
  have he1 : (xuSnashallModelEquiv K x.1).e1 = 0 := by
    have h := congrArg (fun z ↦ (xuSnashallModelEquiv K z).e1) hx2
    simpa using h.symm
  have he2 : (xuSnashallModelEquiv K x.1).e2 = 0 := by
    have h := congrArg (fun z ↦ (xuSnashallModelEquiv K z).e2) hx1
    simpa using h.symm
  exact ⟨he1, he2⟩

/-- Underlying representation of a Koszul `n`-cochain `Hom_{A-A}(Pₙ, A)`. -/
abbrev KoszulCochainRep (K : Type*) [CommRing K] : ℕ → Type _
  | 0 => IdempCorner K .one .one × IdempCorner K .two .two
  | n + 1 => (Fin (n + 2) → IdempCorner K .one .one) × IdempCorner K .one .two

/-- A Koszul `n`-cochain in `Hom_{A-A}(Pₙ, A)`. -/
@[ext]
structure KoszulCochain (K : Type*) [CommRing K] (n : ℕ) where
  /-- Generator values in the corresponding idempotent corners `eᵢ A eⱼ`. -/
  rep : KoszulCochainRep K n

namespace KoszulCochain

/-- Injectivity of `KoszulCochain.rep`. -/
theorem rep_injective {K : Type*} [CommRing K] {n : ℕ} :
    Function.Injective (KoszulCochain.rep (K := K) (n := n)) :=
  fun x y h ↦ by cases x; cases y; congr

/-- Equivalence between `KoszulCochain K n` and `KoszulCochainRep K n`. -/
@[expose] def repEquiv (K : Type*) [CommRing K] (n : ℕ) :
    KoszulCochain K n ≃ KoszulCochainRep K n where
  toFun := rep
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instAddCommGroup (K : Type*) [CommRing K] (n : ℕ) :
    AddCommGroup (KoszulCochain K n) :=
  match n with
  | 0 => (repEquiv K 0).addCommGroup
  | _ + 1 => (repEquiv K _).addCommGroup

noncomputable instance instModuleK (K : Type*) [CommRing K] (n : ℕ) :
    Module K (KoszulCochain K n) :=
  match n with
  | 0 => ({ repEquiv K 0 with map_add' := fun _ _ ↦ rfl } :
      KoszulCochain K 0 ≃+ KoszulCochainRep K 0).module K
  | _ + 1 => ({ repEquiv K _ with map_add' := fun _ _ ↦ rfl } :
      KoszulCochain K (_ + 1) ≃+ KoszulCochainRep K (_ + 1)).module K

@[simp] theorem rep_zero_zero {K : Type*} [CommRing K] : (0 : KoszulCochain K 0).rep = 0 := by rfl

@[simp] theorem rep_succ_zero {K : Type*} [CommRing K] (n : ℕ) :
    (0 : KoszulCochain K (n + 1)).rep = 0 := by rfl

@[simp] theorem rep_zero_add {K : Type*} [CommRing K] (f g : KoszulCochain K 0) :
    (f + g).rep = f.rep + g.rep := by rfl

@[simp] theorem rep_succ_add {K : Type*} [CommRing K] {n : ℕ} (f g : KoszulCochain K (n + 1)) :
    (f + g).rep = f.rep + g.rep := by rfl

@[simp] theorem rep_zero_neg {K : Type*} [CommRing K] (f : KoszulCochain K 0) :
    (-f).rep = -f.rep := by rfl

@[simp] theorem rep_succ_neg {K : Type*} [CommRing K] {n : ℕ} (f : KoszulCochain K (n + 1)) :
    (-f).rep = -f.rep := by rfl

@[simp] theorem rep_zero_sub {K : Type*} [CommRing K] (f g : KoszulCochain K 0) :
    (f - g).rep = f.rep - g.rep := by rfl

@[simp] theorem rep_succ_sub {K : Type*} [CommRing K] {n : ℕ} (f g : KoszulCochain K (n + 1)) :
    (f - g).rep = f.rep - g.rep := by rfl

@[simp] theorem rep_zero_zsmul {K : Type*} [CommRing K] (k : ℤ) (f : KoszulCochain K 0) :
    (k • f).rep = k • f.rep := by rfl

@[simp] theorem rep_succ_zsmul {K : Type*} [CommRing K] {n : ℕ} (k : ℤ)
    (f : KoszulCochain K (n + 1)) : (k • f).rep = k • f.rep := by rfl

@[simp] theorem rep_zero_smul_K {K : Type*} [CommRing K] (c : K) (f : KoszulCochain K 0) :
    (c • f).rep = c • f.rep := by rfl

@[simp] theorem rep_succ_smul_K {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (f : KoszulCochain K (n + 1)) : (c • f).rep = c • f.rep := by rfl

end KoszulCochain

/-- Evaluate a Koszul `n`-cochain as an `A`-`A`-bimodule `K`-linear map `Pₙ →ₗ[K] A`. -/
noncomputable def koszulCochainEval (K : Type*) [CommRing K] :
    (n : ℕ) → KoszulCochain K n →ₗ[K] (KoszulChain K n →ₗ[K] XuSnashallAlgebra K)
  | 0 =>
    { toFun := fun f ↦
        { toFun := fun x ↦
            liftBimod K .one .one f.rep.1.1 x.rep.1 + liftBimod K .two .two f.rep.2.1 x.rep.2
          map_add' := fun x y ↦ by
            simp only [KoszulChain.rep_zero_add, Prod.fst_add, Prod.snd_add, map_add]; abel
          map_smul' := fun c x ↦ by simp [smul_add] }
      map_add' := fun f g ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, KoszulCochain.rep_zero_add, Prod.fst_add,
          Prod.snd_add, Submodule.coe_add, liftBimod_add_left, LinearMap.add_apply]
        abel
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ by
        simp [liftBimod_smul_K_left, smul_add] }
  | n + 1 =>
    { toFun := fun f ↦
        { toFun := fun x ↦
            (∑ q : Fin (n + 2), liftBimod K .one .one (f.rep.1 q).1 (x.rep.1 q)) +
              liftBimod K .one .two f.rep.2.1 x.rep.2
          map_add' := fun x y ↦ by
            simp only [KoszulChain.rep_succ_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
              Finset.sum_add_distrib]
            abel
          map_smul' := fun c x ↦ by simp [Finset.smul_sum, smul_add] }
      map_add' := fun f g ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, KoszulCochain.rep_succ_add, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, Submodule.coe_add, liftBimod_add_left,
          Finset.sum_add_distrib, LinearMap.add_apply]
        abel
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ by
        simp [liftBimod_smul_K_left, Finset.smul_sum, smul_add] }

private theorem koszulCochainEval_zero_apply {K : Type*} [CommRing K]
    (f : KoszulCochain K 0) (x : KoszulChain K 0) :
    koszulCochainEval K 0 f x =
      liftBimod K .one .one f.rep.1.1 x.rep.1 + liftBimod K .two .two f.rep.2.1 x.rep.2 := by
  rfl

private theorem koszulCochainEval_succ_apply {K : Type*} [CommRing K] {n : ℕ}
    (f : KoszulCochain K (n + 1)) (x : KoszulChain K (n + 1)) :
    koszulCochainEval K (n + 1) f x =
      (∑ q : Fin (n + 2), liftBimod K .one .one (f.rep.1 q).1 (x.rep.1 q)) +
        liftBimod K .one .two f.rep.2.1 x.rep.2 := by
  rfl

/-- Left `A`-linearity of `koszulCochainEval`. -/
theorem koszulCochainEval_smul_left (K : Type*) [CommRing K] (n : ℕ) (f : KoszulCochain K n)
    (a : XuSnashallAlgebra K) (x : KoszulChain K n) :
    koszulCochainEval K n f (a • x) = a * koszulCochainEval K n f x := by
  cases n with
  | zero =>
    simp [koszulCochainEval_zero_apply, liftBimod_smul_left, smul_eq_mul, mul_add]
  | succ m =>
    simp [koszulCochainEval_succ_apply, liftBimod_smul_left, smul_eq_mul, mul_add,
      Finset.mul_sum]

/-- Right `A`-linearity of `koszulCochainEval`. -/
theorem koszulCochainEval_smul_right (K : Type*) [CommRing K] (n : ℕ) (f : KoszulCochain K n)
    (b : XuSnashallAlgebra K) (x : KoszulChain K n) :
    koszulCochainEval K n f (op b • x) = koszulCochainEval K n f x * b := by
  cases n with
  | zero =>
    simp [koszulCochainEval_zero_apply, liftBimod_smul_right, add_mul]
  | succ m =>
    simp [koszulCochainEval_succ_apply, liftBimod_smul_right, add_mul, Finset.sum_mul]

@[simp] theorem koszulCochainEval_koszulGen0₁ (K : Type*) [CommRing K]
    (f : KoszulCochain K 0) : koszulCochainEval K 0 f (koszulGen0₁ K) = f.rep.1.1 := by
  rw [koszulCochainEval_zero_apply, koszulGen0₁_rep, map_zero, add_zero]
  obtain ⟨h1, h2⟩ := mem_idempCorner.mp f.rep.1.2
  exact liftBimod_bimodGen K .one .one f.rep.1.1 h1 h2

@[simp] theorem koszulCochainEval_koszulGen0₂ (K : Type*) [CommRing K]
    (f : KoszulCochain K 0) : koszulCochainEval K 0 f (koszulGen0₂ K) = f.rep.2.1 := by
  rw [koszulCochainEval_zero_apply, koszulGen0₂_rep, map_zero, zero_add]
  obtain ⟨h1, h2⟩ := mem_idempCorner.mp f.rep.2.2
  exact liftBimod_bimodGen K .two .two f.rep.2.1 h1 h2

@[simp] theorem koszulCochainEval_koszulGenG (K : Type*) [CommRing K] {n : ℕ}
    (f : KoszulCochain K (n + 1)) (q : Fin (n + 2)) :
    koszulCochainEval K (n + 1) f (koszulGenG K (n + 1) q) = (f.rep.1 q).1 := by
  rw [koszulCochainEval_succ_apply, Finset.sum_eq_single q]
  · simp only [koszulGenG_succ_rep, map_zero, add_zero, ↓reduceIte]
    obtain ⟨h1, h2⟩ := mem_idempCorner.mp (f.rep.1 q).2
    exact liftBimod_bimodGen K .one .one (f.rep.1 q).1 h1 h2
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem koszulCochainEval_koszulGenK (K : Type*) [CommRing K] {n : ℕ}
    (f : KoszulCochain K (n + 1)) :
    koszulCochainEval K (n + 1) f (koszulGenK K (n + 1)) = f.rep.2.1 := by
  rw [koszulCochainEval_succ_apply]
  simp only [koszulGenK_succ_rep, Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add]
  obtain ⟨h1, h2⟩ := mem_idempCorner.mp f.rep.2.2
  exact liftBimod_bimodGen K .one .two f.rep.2.1 h1 h2

private theorem koszulCochainEval_diff_genG_mem_corner (K : Type*) [CommRing K] (n : ℕ)
    (f : KoszulCochain K n) (q : Fin (n + 2)) :
    (-1 : ℤ) ^ (n + 1) • koszulCochainEval K n f (koszulDiff K n (koszulGenG K (n + 1) q)) ∈
      IdempCorner K .one .one := by
  rw [mem_idempCorner]
  constructor
  · rw [mul_smul_comm, ← koszulCochainEval_smul_left, ← koszulDiff_smul_left,
      vertexIdemp_one K, e₁_smul_koszulGenG]
  · rw [smul_mul_assoc, ← koszulCochainEval_smul_right, ← koszulDiff_smul_right,
      vertexIdemp_one K, op_e₁_smul_koszulGenG]

private theorem koszulCochainEval_diff_genK_mem_corner (K : Type*) [CommRing K] (n : ℕ)
    (f : KoszulCochain K n) :
    (-1 : ℤ) ^ (n + 1) • koszulCochainEval K n f (koszulDiff K n (koszulGenK K (n + 1))) ∈
      IdempCorner K .one .two := by
  rw [mem_idempCorner]
  constructor
  · rw [mul_smul_comm, ← koszulCochainEval_smul_left, ← koszulDiff_smul_left,
      vertexIdemp_one K, e₁_smul_koszulGenK]
  · rw [smul_mul_assoc, ← koszulCochainEval_smul_right, ← koszulDiff_smul_right,
      vertexIdemp_two K, op_e₂_smul_koszulGenK]

/-- Koszul coboundary `δ_K^n : KoszulCochain K n →ₗ[K] KoszulCochain K (n + 1)` scaled by
`(-1) ^ (n + 1)` to match `hochschildCoboundaryDeg`. -/
noncomputable def koszulCoboundary (K : Type*) [CommRing K] (n : ℕ) :
    KoszulCochain K n →ₗ[K] KoszulCochain K (n + 1) where
  toFun f :=
    ⟨(fun q ↦ ⟨(-1 : ℤ) ^ (n + 1) •
        koszulCochainEval K n f (koszulDiff K n (koszulGenG K (n + 1) q)),
        koszulCochainEval_diff_genG_mem_corner K n f q⟩,
      ⟨(-1 : ℤ) ^ (n + 1) • koszulCochainEval K n f (koszulDiff K n (koszulGenK K (n + 1))),
        koszulCochainEval_diff_genK_mem_corner K n f⟩)⟩
  map_add' f g := by
    apply KoszulCochain.ext; apply Prod.ext
    · funext q; apply Subtype.ext; simp [smul_add]
    · apply Subtype.ext; simp [smul_add]
  map_smul' c f := by
    apply KoszulCochain.ext; apply Prod.ext
    · funext q; apply Subtype.ext; simp
    · apply Subtype.ext; simp

/-- Evaluation of `koszulCoboundary K n f` agrees with `(-1) ^ (n + 1) • (f ∘ dₙ)` on all
Koszul chains. -/
theorem koszulCochainEval_koszulCoboundary (K : Type*) [CommRing K] (n : ℕ)
    (f : KoszulCochain K n) (x : KoszulChain K (n + 1)) :
    koszulCochainEval K (n + 1) (koszulCoboundary K n f) x =
      (-1 : ℤ) ^ (n + 1) • koszulCochainEval K n f (koszulDiff K n x) := by
  let ψ₁ : KoszulChain K (n + 1) →ₗ[K] XuSnashallAlgebra K :=
    koszulCochainEval K (n + 1) (koszulCoboundary K n f)
  let ψ₂ : KoszulChain K (n + 1) →ₗ[K] XuSnashallAlgebra K :=
    ((-1 : ℤ) ^ (n + 1)) • (koszulCochainEval K n f ∘ₗ koszulDiff K n)
  suffices h : ψ₁ = ψ₂ from LinearMap.congr_fun h x
  refine koszulChain_succ_bimodHom_ext
    (fun a z ↦ by dsimp [ψ₁]; rw [koszulCochainEval_smul_left])
    (fun b z ↦ by dsimp [ψ₁]; rw [koszulCochainEval_smul_right])
    (fun a z ↦ by
      dsimp [ψ₂]
      rw [koszulDiff_smul_left, koszulCochainEval_smul_left, mul_smul_comm])
    (fun b z ↦ by
      dsimp [ψ₂]
      rw [koszulDiff_smul_right, koszulCochainEval_smul_right, smul_mul_assoc])
    (fun q ↦ ?_) ?_
  · simp [ψ₁, ψ₂, koszulCoboundary]
  · simp [ψ₁, ψ₂, koszulCoboundary]

/-- Pullback cochain map from `KoszulCochain K n` to `HochschildCochain K (XuSnashallAlgebra K) n`
along `barToKoszul K n`. -/
noncomputable def koszulToHochschild (K : Type*) [CommRing K] (n : ℕ) :
    KoszulCochain K n →ₗ[K] HochschildCochain K (XuSnashallAlgebra K) n where
  toFun f :=
    { toMultilinearMap :=
        { toFun := fun t ↦ koszulCochainEval K n f (barToKoszul K n t)
          map_update_add' := fun t i x y ↦ by
            classical simp only [MultilinearMap.map_update_add, map_add]
          map_update_smul' := fun t i c x ↦ by
            classical simp only [MultilinearMap.map_update_smul, map_smul] } }
  map_add' f g := by ext t; simp
  map_smul' c f := by ext t; simp

/-- Application formula for `koszulToHochschild`. -/
@[simp] theorem koszulToHochschild_apply {K : Type*} [CommRing K] (n : ℕ)
    (f : KoszulCochain K n) (t : Fin n → XuSnashallAlgebra K) :
    koszulToHochschild K n f t = koszulCochainEval K n f (barToKoszul K n t) := by rfl

private theorem negOnePow_add_negOnePow_mul {M : Type*} [AddCommGroup M]
    (a b : ℕ) (x : M) : (-1 : ℤ) ^ a • (-1 : ℤ) ^ b • x = (-1 : ℤ) ^ (a + b) • x := by
  rw [smul_smul, ← pow_add]

private theorem negOnePow_eq_of_even_diff {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  obtain ⟨k, hk⟩ := h
  calc (-1 : ℤ) ^ a = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : ℤ) ^ b := by rw [hk, ← two_mul, pow_mul]; norm_num

/-- `koszulToHochschild` intertwines `koszulCoboundary` and `hochschildCoboundaryDeg`. -/
theorem hochschildCoboundaryDeg_koszulToHochschild (K : Type*) [CommRing K] (n : ℕ)
    (f : KoszulCochain K n) :
    hochschildCoboundaryDeg K (XuSnashallAlgebra K) n (koszulToHochschild K n f) =
      koszulToHochschild K (n + 1) (koszulCoboundary K n f) := by
  apply HochschildCochain.ext_apply; intro t
  rw [koszulToHochschild_apply, koszulCochainEval_koszulCoboundary, koszulDiff_comp_barToKoszul,
    hochschildCoboundaryDeg_apply]
  simp only [map_add, map_sum, map_zsmul, koszulCochainEval_smul_left,
    koszulCochainEval_smul_right, koszulToHochschild_apply, smul_add, Finset.smul_sum,
    negOnePow_add_negOnePow_mul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine negOnePow_eq_of_even_diff ⟨n + 1, ?_⟩
    have := j.isLt; omega
  · rw [← two_mul, pow_mul]; norm_num

/-- Predicate asserting that all corner values of a Koszul `n`-cochain lie in
`xuSnashallRad K`. -/
def KoszulCochainInRad (K : Type*) [CommRing K] : (n : ℕ) → KoszulCochain K n → Prop
  | 0, f => f.rep.1.1 ∈ xuSnashallRad K ∧ f.rep.2.1 ∈ xuSnashallRad K
  | n + 1, f =>
      (∀ q : Fin (n + 2), (f.rep.1 q).1 ∈ xuSnashallRad K) ∧ f.rep.2.1 ∈ xuSnashallRad K

private theorem liftBimod_mem_rad {K : Type*} [CommRing K] {i j : XuSnashallVertex}
    {m : XuSnashallAlgebra K} (hm : m ∈ xuSnashallRad K) (x : BimodSummand K i j) :
    liftBimod K i j m x ∈ xuSnashallRad K := by
  rw [liftBimod_apply]
  classical
  have hterm : ∀ idx : KoszulLeftBasis i,
      leftBasisVal K i idx • (op (x.toFun idx).1 • m) ∈ xuSnashallRad K := fun idx ↦ by
    rw [smul_eq_mul, op_smul_eq_mul]
    exact (xuSnashallRad K).mul_mem_left _ _ ((xuSnashallRad K).mul_mem_right _ _ hm)
  induction (Finset.univ : Finset (KoszulLeftBasis i)) using Finset.induction with
  | empty => simp [(xuSnashallRad K).zero_mem]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (xuSnashallRad K).add_mem (hterm a) ih

/-- Every Koszul cochain in `KoszulCochainInRad` evaluates into `xuSnashallRad K` on all chains. -/
theorem koszulCochainEval_mem_xuSnashallRad {K : Type*} [CommRing K] {n : ℕ}
    {f : KoszulCochain K n} (hf : KoszulCochainInRad K n f) (x : KoszulChain K n) :
    koszulCochainEval K n f x ∈ xuSnashallRad K := by
  cases n with
  | zero =>
    rw [koszulCochainEval_zero_apply]
    exact (xuSnashallRad K).add_mem (liftBimod_mem_rad hf.1 _) (liftBimod_mem_rad hf.2 _)
  | succ m =>
    rw [koszulCochainEval_succ_apply]
    refine (xuSnashallRad K).add_mem ?_ (liftBimod_mem_rad hf.2 _)
    classical
    induction (Finset.univ : Finset (Fin (m + 2))) using Finset.induction with
    | empty => simp [(xuSnashallRad K).zero_mem]
    | @insert q s hq ih =>
      rw [Finset.sum_insert hq]
      exact (xuSnashallRad K).add_mem (liftBimod_mem_rad (hf.1 q) _) ih

/-- Pullback of any radical-valued Koszul cochain takes values in `xuSnashallRad K`. -/
theorem koszulToHochschild_mem_xuSnashallRad {K : Type*} [CommRing K] {n : ℕ}
    {f : KoszulCochain K n} (hf : KoszulCochainInRad K n f)
    (t : Fin n → XuSnashallAlgebra K) :
    koszulToHochschild K n f t ∈ xuSnashallRad K := by
  rw [koszulToHochschild_apply]
  exact koszulCochainEval_mem_xuSnashallRad hf _

end Papers.arxiv_2608_17706
