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

public import Papers.arxiv_2608_17706.KoszulBimodule

import Mathlib.Tactic.FinCases

/-!
# Koszul Projective Bimodule Complex of the Xu--Snashall Algebra

This module constructs the Koszul projective `A`-`A`-bimodule chain complex
`(KoszulChain K n, koszulDiff K n, koszulAug K)` for `A = XuSnashallAlgebra K` over an arbitrary
commutative ring `K`, establishes its generator decomposition and bimodule-homomorphism
extensionality principles, and proves the chain-complex identities `koszulAug ∘ koszulDiff 0 = 0`
and `koszulDiff n ∘ koszulDiff (n + 1) = 0`.

## Main definitions

* `Papers.arxiv_2608_17706.KoszulChainRep`, `Papers.arxiv_2608_17706.KoszulChain`:
  degree-`n` projective `A`-`A`-bimodule `Pₙ`.
* `Papers.arxiv_2608_17706.koszulGen0₁`, `Papers.arxiv_2608_17706.koszulGen0₂`,
  `Papers.arxiv_2608_17706.koszulGenG`, `Papers.arxiv_2608_17706.koszulGen0orG`,
  `Papers.arxiv_2608_17706.koszulGenK`: canonical generators `e₁ ⊗ e₁`, `e₂ ⊗ e₂`,
  `g_{n-q, q}`, and `kₙ`.
* `Papers.arxiv_2608_17706.koszulAug`: augmentation `ε : P₀ → A`.
* `Papers.arxiv_2608_17706.koszulDiff`: Koszul bimodule differential `dₙ : P_{n+1} → Pₙ`.

## Main results

* `Papers.arxiv_2608_17706.koszulChain_zero_eq_sum`,
  `Papers.arxiv_2608_17706.koszulChain_succ_eq_sum`: generator expansions of `P₀` and `P_{n+1}`.
* `Papers.arxiv_2608_17706.koszulChain_zero_bimodHom_ext`,
  `Papers.arxiv_2608_17706.koszulChain_succ_bimodHom_ext`: bimodule-morphism extensionality on
  generators.
* `Papers.arxiv_2608_17706.koszulAug_comp_koszulDiff_zero`,
  `Papers.arxiv_2608_17706.koszulDiff_comp_koszulDiff`: complex identities `ε ∘ d₀ = 0` and
  `dₙ ∘ d_{n+1} = 0`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by constructing the augmented Koszul projective bimodule complex `P_• → A → 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite

/-! ### 1. Koszul projective bimodules `Pₙ` and canonical generators -/

/-- Underlying product representation of `KoszulChain K n`. -/
abbrev KoszulChainRep (K : Type*) [CommRing K] : ℕ → Type _
  | 0 => BimodSummand K .one .one × BimodSummand K .two .two
  | n + 1 => (Fin (n + 2) → BimodSummand K .one .one) × BimodSummand K .one .two

/-- Degree-`n` projective `A`-`A`-bimodule `Pₙ` in the Koszul resolution of `A`. -/
@[ext]
structure KoszulChain (K : Type*) [CommRing K] (n : ℕ) where
  /-- Underlying tuple of bimodule summands. -/
  rep : KoszulChainRep K n

namespace KoszulChain

/-- Injectivity of `KoszulChain.rep`. -/
theorem rep_injective {K : Type*} [CommRing K] {n : ℕ} :
    Function.Injective (KoszulChain.rep (K := K) (n := n)) :=
  fun x y h ↦ by cases x; cases y; congr

/-- Equivalence between `KoszulChain K n` and `KoszulChainRep K n`. -/
@[expose] def repEquiv (K : Type*) [CommRing K] (n : ℕ) :
    KoszulChain K n ≃ KoszulChainRep K n where
  toFun := rep
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instAddCommGroup (K : Type*) [CommRing K] (n : ℕ) :
    AddCommGroup (KoszulChain K n) :=
  match n with
  | 0 => (repEquiv K 0).addCommGroup
  | _ + 1 => (repEquiv K _).addCommGroup

noncomputable instance instModuleK (K : Type*) [CommRing K] (n : ℕ) :
    Module K (KoszulChain K n) :=
  match n with
  | 0 => ({ repEquiv K 0 with map_add' := fun _ _ ↦ rfl } :
      KoszulChain K 0 ≃+ KoszulChainRep K 0).module K
  | _ + 1 => ({ repEquiv K _ with map_add' := fun _ _ ↦ rfl } :
      KoszulChain K (_ + 1) ≃+ KoszulChainRep K (_ + 1)).module K

noncomputable instance instModuleLeft (K : Type*) [CommRing K] (n : ℕ) :
    Module (XuSnashallAlgebra K) (KoszulChain K n) :=
  match n with
  | 0 => ({ repEquiv K 0 with map_add' := fun _ _ ↦ rfl } :
      KoszulChain K 0 ≃+ KoszulChainRep K 0).module (XuSnashallAlgebra K)
  | _ + 1 => ({ repEquiv K _ with map_add' := fun _ _ ↦ rfl } :
      KoszulChain K (_ + 1) ≃+ KoszulChainRep K (_ + 1)).module (XuSnashallAlgebra K)

noncomputable instance instModuleOp (K : Type*) [CommRing K] (n : ℕ) :
    Module (XuSnashallAlgebra K)ᵐᵒᵖ (KoszulChain K n) :=
  match n with
  | 0 => ({ repEquiv K 0 with map_add' := fun _ _ ↦ rfl } :
      KoszulChain K 0 ≃+ KoszulChainRep K 0).module (XuSnashallAlgebra K)ᵐᵒᵖ
  | _ + 1 => ({ repEquiv K _ with map_add' := fun _ _ ↦ rfl } :
      KoszulChain K (_ + 1) ≃+ KoszulChainRep K (_ + 1)).module (XuSnashallAlgebra K)ᵐᵒᵖ

instance instIsScalarTowerLeft (K : Type*) [CommRing K] (n : ℕ) :
    IsScalarTower K (XuSnashallAlgebra K) (KoszulChain K n) :=
  match n with
  | 0 => ⟨fun c a x ↦ KoszulChain.ext (smul_assoc c a x.rep)⟩
  | _ + 1 => ⟨fun c a x ↦ KoszulChain.ext (smul_assoc c a x.rep)⟩

instance instIsScalarTowerOp (K : Type*) [CommRing K] (n : ℕ) :
    IsScalarTower K (XuSnashallAlgebra K)ᵐᵒᵖ (KoszulChain K n) :=
  match n with
  | 0 => ⟨fun c b x ↦ KoszulChain.ext (smul_assoc c b x.rep)⟩
  | _ + 1 => ⟨fun c b x ↦ KoszulChain.ext (smul_assoc c b x.rep)⟩

instance instSMulCommClass (K : Type*) [CommRing K] (n : ℕ) :
    SMulCommClass (XuSnashallAlgebra K) (XuSnashallAlgebra K)ᵐᵒᵖ (KoszulChain K n) :=
  match n with
  | 0 => ⟨fun a b x ↦ KoszulChain.ext (smul_comm a b x.rep)⟩
  | _ + 1 => ⟨fun a b x ↦ KoszulChain.ext (smul_comm a b x.rep)⟩

@[simp] theorem rep_zero_zero {K : Type*} [CommRing K] : (0 : KoszulChain K 0).rep = 0 := by rfl

@[simp] theorem rep_succ_zero {K : Type*} [CommRing K] (n : ℕ) :
    (0 : KoszulChain K (n + 1)).rep = 0 := by rfl

@[simp] theorem rep_zero_add {K : Type*} [CommRing K] (x y : KoszulChain K 0) :
    (x + y).rep = x.rep + y.rep := by rfl

@[simp] theorem rep_succ_add {K : Type*} [CommRing K] {n : ℕ} (x y : KoszulChain K (n + 1)) :
    (x + y).rep = x.rep + y.rep := by rfl

@[simp] theorem rep_zero_neg {K : Type*} [CommRing K] (x : KoszulChain K 0) :
    (-x).rep = -x.rep := by rfl

@[simp] theorem rep_succ_neg {K : Type*} [CommRing K] {n : ℕ} (x : KoszulChain K (n + 1)) :
    (-x).rep = -x.rep := by rfl

@[simp] theorem rep_zero_sub {K : Type*} [CommRing K] (x y : KoszulChain K 0) :
    (x - y).rep = x.rep - y.rep := by rfl

@[simp] theorem rep_succ_sub {K : Type*} [CommRing K] {n : ℕ} (x y : KoszulChain K (n + 1)) :
    (x - y).rep = x.rep - y.rep := by rfl

@[simp] theorem rep_zero_zsmul {K : Type*} [CommRing K] (k : ℤ) (x : KoszulChain K 0) :
    (k • x).rep = k • x.rep := by rfl

@[simp] theorem rep_succ_zsmul {K : Type*} [CommRing K] {n : ℕ} (k : ℤ)
    (x : KoszulChain K (n + 1)) : (k • x).rep = k • x.rep := by rfl

@[simp] theorem rep_zero_smul_K {K : Type*} [CommRing K] (c : K) (x : KoszulChain K 0) :
    (c • x).rep = c • x.rep := by rfl

@[simp] theorem rep_succ_smul_K {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (x : KoszulChain K (n + 1)) : (c • x).rep = c • x.rep := by rfl

@[simp] theorem rep_zero_smul {K : Type*} [CommRing K] (a : XuSnashallAlgebra K)
    (x : KoszulChain K 0) : (a • x).rep = a • x.rep := by rfl

@[simp] theorem rep_succ_smul {K : Type*} [CommRing K] {n : ℕ} (a : XuSnashallAlgebra K)
    (x : KoszulChain K (n + 1)) : (a • x).rep = a • x.rep := by rfl

@[simp] theorem rep_zero_op_smul {K : Type*} [CommRing K] (b : XuSnashallAlgebra K)
    (x : KoszulChain K 0) : (op b • x).rep = op b • x.rep := by rfl

@[simp] theorem rep_succ_op_smul {K : Type*} [CommRing K] {n : ℕ} (b : XuSnashallAlgebra K)
    (x : KoszulChain K (n + 1)) : (op b • x).rep = op b • x.rep := by rfl

@[simp] theorem rep_zero_sum {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → KoszulChain K 0) : (∑ i ∈ s, f i).rep = ∑ i ∈ s, (f i).rep :=
  map_sum ({ toFun := rep, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    KoszulChain K 0 →+ KoszulChainRep K 0) f s

@[simp] theorem rep_succ_sum {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → KoszulChain K (n + 1)) : (∑ i ∈ s, f i).rep = ∑ i ∈ s, (f i).rep :=
  map_sum ({ toFun := rep, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    KoszulChain K (n + 1) →+ KoszulChainRep K (n + 1)) f s

end KoszulChain

/-- First degree-`0` bimodule generator `e₁ ⊗ e₁`. -/
noncomputable def koszulGen0₁ (K : Type*) [CommRing K] : KoszulChain K 0 :=
  ⟨(bimodGen K .one .one, 0)⟩

/-- Second degree-`0` bimodule generator `e₂ ⊗ e₂`. -/
noncomputable def koszulGen0₂ (K : Type*) [CommRing K] : KoszulChain K 0 :=
  ⟨(0, bimodGen K .two .two)⟩

/-- Degree-`m` bimodule generator `g_{m - q, q}` (`g_{0,0} = koszulGen0₁` for `m = 0`). -/
noncomputable def koszulGenG (K : Type*) [CommRing K] :
    (m : ℕ) → Fin (m + 1) → KoszulChain K m
  | 0, _ => koszulGen0₁ K
  | _ + 1, q => ⟨(fun r ↦ if r = q then bimodGen K .one .one else 0, 0)⟩

/-- Alias unifying `koszulGen0₁` (`m = 0`) and `koszulGenG` (`m = n + 1`). -/
noncomputable abbrev koszulGen0orG (K : Type*) [CommRing K] (m : ℕ) (q : Fin (m + 1)) :
    KoszulChain K m :=
  koszulGenG K m q

/-- Degree-`m` bimodule generator `k_m` (`0` in degree `0`, `e₁ ⊗ e₂` in degree `m ≥ 1`). -/
noncomputable def koszulGenK (K : Type*) [CommRing K] : (m : ℕ) → KoszulChain K m
  | 0 => 0
  | _ + 1 => ⟨(0, bimodGen K .one .two)⟩

@[simp] theorem koszulGen0₁_rep (K : Type*) [CommRing K] :
    (koszulGen0₁ K).rep = (bimodGen K .one .one, 0) := by rfl

@[simp] theorem koszulGen0₂_rep (K : Type*) [CommRing K] :
    (koszulGen0₂ K).rep = (0, bimodGen K .two .two) := by rfl

@[simp] theorem koszulGenG_zero (K : Type*) [CommRing K] (q : Fin 1) :
    koszulGenG K 0 q = koszulGen0₁ K := by rfl

/-- Unfolding of `koszulGen0orG` to `koszulGenG`. -/
theorem koszulGen0orG_def (K : Type*) [CommRing K] (m : ℕ) (q : Fin (m + 1)) :
    koszulGen0orG K m q = koszulGenG K m q := by rfl

@[simp] theorem koszulGenG_succ_rep (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2)) :
    (koszulGenG K (n + 1) q).rep =
      (fun r ↦ if r = q then bimodGen K .one .one else 0, 0) := by rfl

@[simp] theorem koszulGenK_zero (K : Type*) [CommRing K] : koszulGenK K 0 = 0 := by rfl

@[simp] theorem koszulGenK_succ_rep (K : Type*) [CommRing K] (n : ℕ) :
    (koszulGenK K (n + 1)).rep = (0, bimodGen K .one .two) := by rfl

@[simp] theorem e₁_smul_koszulGen0₁ (K : Type*) [CommRing K] :
    (XuSnashallAlgebra.e₁ : XuSnashallAlgebra K) • koszulGen0₁ K = koszulGen0₁ K := by
  apply KoszulChain.ext; apply Prod.ext <;> simp

@[simp] theorem op_e₁_smul_koszulGen0₁ (K : Type*) [CommRing K] :
    op (XuSnashallAlgebra.e₁ : XuSnashallAlgebra K) • koszulGen0₁ K = koszulGen0₁ K := by
  apply KoszulChain.ext; apply Prod.ext <;> simp

@[simp] theorem e₂_smul_koszulGen0₂ (K : Type*) [CommRing K] :
    (XuSnashallAlgebra.e₂ : XuSnashallAlgebra K) • koszulGen0₂ K = koszulGen0₂ K := by
  apply KoszulChain.ext; apply Prod.ext <;> simp

@[simp] theorem op_e₂_smul_koszulGen0₂ (K : Type*) [CommRing K] :
    op (XuSnashallAlgebra.e₂ : XuSnashallAlgebra K) • koszulGen0₂ K = koszulGen0₂ K := by
  apply KoszulChain.ext; apply Prod.ext <;> simp

@[simp] theorem e₁_smul_koszulGenG (K : Type*) [CommRing K] (m : ℕ) (q : Fin (m + 1)) :
    (XuSnashallAlgebra.e₁ : XuSnashallAlgebra K) • koszulGenG K m q = koszulGenG K m q := by
  cases m with
  | zero => simp
  | succ _ =>
    apply KoszulChain.ext; apply Prod.ext
    · funext r
      simp only [KoszulChain.rep_succ_smul, koszulGenG_succ_rep, Prod.smul_fst, Pi.smul_apply]
      split_ifs <;> simp
    · simp

@[simp] theorem op_e₁_smul_koszulGenG (K : Type*) [CommRing K] (m : ℕ) (q : Fin (m + 1)) :
    op (XuSnashallAlgebra.e₁ : XuSnashallAlgebra K) • koszulGenG K m q = koszulGenG K m q := by
  cases m with
  | zero => simp
  | succ _ =>
    apply KoszulChain.ext; apply Prod.ext
    · funext r
      simp only [KoszulChain.rep_succ_op_smul, koszulGenG_succ_rep, Prod.smul_fst, Pi.smul_apply]
      split_ifs <;> simp
    · simp

@[simp] theorem e₁_smul_koszulGenK (K : Type*) [CommRing K] (m : ℕ) :
    (XuSnashallAlgebra.e₁ : XuSnashallAlgebra K) • koszulGenK K m = koszulGenK K m := by
  cases m with | zero => simp | succ _ => apply KoszulChain.ext; apply Prod.ext <;> simp

@[simp] theorem op_e₂_smul_koszulGenK (K : Type*) [CommRing K] (m : ℕ) :
    op (XuSnashallAlgebra.e₂ : XuSnashallAlgebra K) • koszulGenK K m = koszulGenK K m := by
  cases m with | zero => simp | succ _ => apply KoszulChain.ext; apply Prod.ext <;> simp

/-- Canonical generator expansion for elements of `KoszulChain K 0`. -/
theorem koszulChain_zero_eq_sum {K : Type*} [CommRing K] (x : KoszulChain K 0) :
    x = (∑ idx : KoszulLeftBasis .one,
          leftBasisVal K .one idx • (op (x.rep.1.toFun idx).1 • koszulGen0₁ K)) +
        (∑ idx : KoszulLeftBasis .two,
          leftBasisVal K .two idx • (op (x.rep.2.toFun idx).1 • koszulGen0₂ K)) := by
  apply KoszulChain.ext; apply Prod.ext
  · simp [Prod.fst_sum, (eq_sum_leftBasisVal_smul_op_bimodGen x.rep.1).symm]
  · simp [Prod.snd_sum, (eq_sum_leftBasisVal_smul_op_bimodGen x.rep.2).symm]

/-- Canonical generator expansion for elements of `KoszulChain K (n + 1)`. -/
theorem koszulChain_succ_eq_sum {K : Type*} [CommRing K] (n : ℕ) (x : KoszulChain K (n + 1)) :
    x = (∑ q : Fin (n + 2), ∑ idx : KoszulLeftBasis .one,
          leftBasisVal K .one idx • (op ((x.rep.1 q).toFun idx).1 • koszulGenG K (n + 1) q)) +
        (∑ idx : KoszulLeftBasis .one,
          leftBasisVal K .one idx • (op (x.rep.2.toFun idx).1 • koszulGenK K (n + 1))) := by
  apply KoszulChain.ext; apply Prod.ext
  · funext r
    simp only [KoszulChain.rep_succ_add, KoszulChain.rep_succ_sum, Prod.fst_add, Prod.fst_sum,
      KoszulChain.rep_succ_smul, KoszulChain.rep_succ_op_smul, Prod.smul_fst, Finset.sum_apply,
      Pi.smul_apply, koszulGenG_succ_rep, koszulGenK_succ_rep, smul_zero, Finset.sum_const_zero,
      add_zero]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]; exact eq_sum_leftBasisVal_smul_op_bimodGen (x.rep.1 r)
    · intro q _ hqr; simp [hqr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [Prod.snd_sum, (eq_sum_leftBasisVal_smul_op_bimodGen x.rep.2).symm]

/-- Bimodule-morphism extensionality on degree-`0` Koszul chains. -/
theorem koszulChain_zero_bimodHom_ext {K : Type*} [CommRing K]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (XuSnashallAlgebra K) M]
    [Module (XuSnashallAlgebra K)ᵐᵒᵖ M]
    {φ ψ : KoszulChain K 0 →ₗ[K] M}
    (hφL : ∀ (x : XuSnashallAlgebra K) z, φ (x • z) = x • φ z)
    (hφR : ∀ (y : XuSnashallAlgebra K) z, φ (op y • z) = op y • φ z)
    (hψL : ∀ (x : XuSnashallAlgebra K) z, ψ (x • z) = x • ψ z)
    (hψR : ∀ (y : XuSnashallAlgebra K) z, ψ (op y • z) = op y • ψ z)
    (h1 : φ (koszulGen0₁ K) = ψ (koszulGen0₁ K))
    (h2 : φ (koszulGen0₂ K) = ψ (koszulGen0₂ K)) : φ = ψ := by
  ext z; rw [koszulChain_zero_eq_sum z]; simp only [map_add, map_sum, hφL, hφR, hψL, hψR, h1, h2]

/-- Bimodule-morphism extensionality on positive-degree Koszul chains. -/
theorem koszulChain_succ_bimodHom_ext {K : Type*} [CommRing K]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (XuSnashallAlgebra K) M]
    [Module (XuSnashallAlgebra K)ᵐᵒᵖ M]
    {n : ℕ} {φ ψ : KoszulChain K (n + 1) →ₗ[K] M}
    (hφL : ∀ (x : XuSnashallAlgebra K) z, φ (x • z) = x • φ z)
    (hφR : ∀ (y : XuSnashallAlgebra K) z, φ (op y • z) = op y • φ z)
    (hψL : ∀ (x : XuSnashallAlgebra K) z, ψ (x • z) = x • ψ z)
    (hψR : ∀ (y : XuSnashallAlgebra K) z, ψ (op y • z) = op y • ψ z)
    (hG : ∀ q : Fin (n + 2), φ (koszulGenG K (n + 1) q) = ψ (koszulGenG K (n + 1) q))
    (hK : φ (koszulGenK K (n + 1)) = ψ (koszulGenK K (n + 1))) : φ = ψ := by
  ext z; rw [koszulChain_succ_eq_sum n z]; simp only [map_add, map_sum, hφL, hφR, hψL, hψR, hG, hK]

/-! ### 2. Augmentation and Koszul differential -/

/-- Augmentation `ε : P₀ → A` sending `e₁ ⊗ e₁ ↦ e₁` and `e₂ ⊗ e₂ ↦ e₂`. -/
noncomputable def koszulAug (K : Type*) [CommRing K] :
    KoszulChain K 0 →ₗ[K] XuSnashallAlgebra K where
  toFun x :=
    liftBimod K .one .one XuSnashallAlgebra.e₁ x.rep.1 +
      liftBimod K .two .two XuSnashallAlgebra.e₂ x.rep.2
  map_add' x y := by
    simp only [KoszulChain.rep_zero_add, Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c x := by simp [smul_add]

/-- Application formula for `koszulAug`. -/
theorem koszulAug_apply {K : Type*} [CommRing K] (x : KoszulChain K 0) :
    koszulAug K x =
      liftBimod K .one .one XuSnashallAlgebra.e₁ x.rep.1 +
        liftBimod K .two .two XuSnashallAlgebra.e₂ x.rep.2 := by rfl

@[simp] theorem koszulAug_koszulGen0₁ (K : Type*) [CommRing K] :
    koszulAug K (koszulGen0₁ K) = XuSnashallAlgebra.e₁ := by
  rw [koszulAug_apply, koszulGen0₁_rep,
    liftBimod_bimodGen K .one .one XuSnashallAlgebra.e₁ (by simp) (by simp)]
  simp

@[simp] theorem koszulAug_koszulGen0₂ (K : Type*) [CommRing K] :
    koszulAug K (koszulGen0₂ K) = XuSnashallAlgebra.e₂ := by
  rw [koszulAug_apply, koszulGen0₂_rep,
    liftBimod_bimodGen K .two .two XuSnashallAlgebra.e₂ (by simp) (by simp)]
  simp

/-- Left `A`-linearity of `koszulAug`. -/
theorem koszulAug_smul_left (K : Type*) [CommRing K] (x : XuSnashallAlgebra K)
    (z : KoszulChain K 0) : koszulAug K (x • z) = x • koszulAug K z := by
  simp [koszulAug_apply, liftBimod_smul_left, mul_add]

/-- Right `A`-linearity of `koszulAug`. -/
theorem koszulAug_smul_right (K : Type*) [CommRing K] (y : XuSnashallAlgebra K)
    (z : KoszulChain K 0) : koszulAug K (op y • z) = op y • koszulAug K z := by
  simp [koszulAug_apply, liftBimod_smul_right]

/-- Commutativity of right and left scalar actions on `KoszulChain K n`. -/
theorem op_smul_left_smul {K : Type*} [CommRing K] {n : ℕ}
    (r l : XuSnashallAlgebra K) (x : KoszulChain K n) : op r • l • x = l • op r • x :=
  (smul_comm l (op r) x).symm

/-- Commutativity of left `A`-action and integer scaling on `KoszulChain K n`. -/
theorem left_smul_zsmul {K : Type*} [CommRing K] {n : ℕ}
    (l : XuSnashallAlgebra K) (z : ℤ) (x : KoszulChain K n) : l • z • x = z • l • x :=
  smul_comm l z x

/-- Commutativity of right `A`-action and integer scaling on `KoszulChain K n`. -/
theorem op_smul_zsmul {K : Type*} [CommRing K] {n : ℕ}
    (r : XuSnashallAlgebra K) (z : ℤ) (x : KoszulChain K n) : op r • z • x = z • op r • x :=
  smul_comm (op r) z x

private noncomputable def koszulDiffG (K : Type*) [CommRing K] (n : ℕ)
    (q : Fin (n + 2)) : KoszulChain K n :=
  (if h : (q : ℕ) < n + 1 then
    XuSnashallAlgebra.a (K := K) • koszulGen0orG K n ⟨q, h⟩ +
      (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
        (op (XuSnashallAlgebra.a (K := K)) • koszulGen0orG K n ⟨q, h⟩) else 0) +
  (if _ : 0 < (q : ℕ) then
    (-1 : ℤ) ^ (n + 1 - (q : ℕ)) •
      (XuSnashallAlgebra.b (K := K) • koszulGen0orG K n ⟨q - 1, by omega⟩) +
      (-1 : ℤ) ^ (n + 1) •
        (op (XuSnashallAlgebra.b (K := K)) • koszulGen0orG K n ⟨q - 1, by omega⟩) else 0)

private noncomputable def koszulDiffK (K : Type*) [CommRing K] : (n : ℕ) → KoszulChain K n
  | 0 => XuSnashallAlgebra.c (K := K) • koszulGen0₂ K -
      op (XuSnashallAlgebra.c (K := K)) • koszulGen0₁ K
  | n + 1 => XuSnashallAlgebra.a (K := K) • koszulGenK K (n + 1) +
      (-1 : ℤ) ^ (n + 2) • (op (XuSnashallAlgebra.c (K := K)) • koszulGenG K (n + 1) 0)

private theorem vertexIdemp_smul_koszulDiffG (K : Type*) [CommRing K] (n : ℕ)
    (q : Fin (n + 2)) : vertexIdemp K .one • koszulDiffG K n q = koszulDiffG K n q := by
  simp only [koszulDiffG, smul_add]
  congr 1 <;> split_ifs <;> simp [left_smul_zsmul, ← op_smul_left_smul, ← mul_smul]

private theorem op_vertexIdemp_smul_koszulDiffG (K : Type*) [CommRing K] (n : ℕ)
    (q : Fin (n + 2)) :
    op (vertexIdemp K .one) • koszulDiffG K n q = koszulDiffG K n q := by
  simp only [koszulDiffG, smul_add]
  congr 1 <;> split_ifs <;> simp [op_smul_zsmul, op_smul_left_smul, ← mul_smul, ← op_mul]

private theorem vertexIdemp_smul_koszulDiffK (K : Type*) [CommRing K] (n : ℕ) :
    vertexIdemp K .one • koszulDiffK K n = koszulDiffK K n := by
  cases n with
  | zero => simp [koszulDiffK, smul_sub, ← mul_smul, ← op_smul_left_smul]
  | succ m =>
    simp [koszulDiffK, smul_add, left_smul_zsmul, ← op_smul_left_smul, ← mul_smul]

private theorem op_vertexIdemp_smul_koszulDiffK (K : Type*) [CommRing K] (n : ℕ) :
    op (vertexIdemp K .two) • koszulDiffK K n = koszulDiffK K n := by
  cases n with
  | zero => simp [koszulDiffK, smul_sub, op_smul_left_smul, ← mul_smul, ← op_mul]
  | succ m =>
    simp [koszulDiffK, smul_add, op_smul_zsmul, op_smul_left_smul, ← mul_smul, ← op_mul]

/-- Koszul projective bimodule differential `dₙ : P_{n+1} → Pₙ`. -/
noncomputable def koszulDiff (K : Type*) [CommRing K] (n : ℕ) :
    KoszulChain K (n + 1) →ₗ[K] KoszulChain K n where
  toFun x :=
    (∑ q : Fin (n + 2), liftBimod K .one .one (koszulDiffG K n q) (x.rep.1 q)) +
      liftBimod K .one .two (koszulDiffK K n) x.rep.2
  map_add' x y := by
    simp only [KoszulChain.rep_succ_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
      Finset.sum_add_distrib]
    abel
  map_smul' c x := by simp [Finset.smul_sum, smul_add]

/-- Application formula for `koszulDiff`. -/
private theorem koszulDiff_apply {K : Type*} [CommRing K] (n : ℕ) (x : KoszulChain K (n + 1)) :
    koszulDiff K n x =
      (∑ q : Fin (n + 2), liftBimod K .one .one (koszulDiffG K n q) (x.rep.1 q)) +
        liftBimod K .one .two (koszulDiffK K n) x.rep.2 := by rfl

/-- Left `A`-linearity of `koszulDiff`. -/
theorem koszulDiff_smul_left (K : Type*) [CommRing K] (n : ℕ) (a : XuSnashallAlgebra K)
    (x : KoszulChain K (n + 1)) : koszulDiff K n (a • x) = a • koszulDiff K n x := by
  simp [koszulDiff_apply, liftBimod_smul_left, smul_add, Finset.smul_sum]

/-- Right `A`-linearity of `koszulDiff`. -/
theorem koszulDiff_smul_right (K : Type*) [CommRing K] (n : ℕ) (b : XuSnashallAlgebra K)
    (x : KoszulChain K (n + 1)) : koszulDiff K n (op b • x) = op b • koszulDiff K n x := by
  simp [koszulDiff_apply, liftBimod_smul_right, smul_add, Finset.smul_sum]

@[simp] theorem koszulDiff_koszulGenG (K : Type*) [CommRing K] (n : ℕ) (q : Fin (n + 2)) :
    koszulDiff K n (koszulGenG K (n + 1) q) =
      (if h : (q : ℕ) < n + 1 then
        XuSnashallAlgebra.a (K := K) • koszulGen0orG K n ⟨q, h⟩ +
          (-1 : ℤ) ^ (n + 1 + (q : ℕ)) •
            (op (XuSnashallAlgebra.a (K := K)) • koszulGen0orG K n ⟨q, h⟩) else 0) +
      (if _ : 0 < (q : ℕ) then
        (-1 : ℤ) ^ (n + 1 - (q : ℕ)) •
          (XuSnashallAlgebra.b (K := K) • koszulGen0orG K n ⟨q - 1, by omega⟩) +
          (-1 : ℤ) ^ (n + 1) •
            (op (XuSnashallAlgebra.b (K := K)) • koszulGen0orG K n ⟨q - 1, by omega⟩) else 0) := by
  rw [koszulDiff_apply, Finset.sum_eq_single q]
  · simp only [koszulGenG_succ_rep, ↓reduceIte, map_zero, add_zero]
    rw [liftBimod_bimodGen K .one .one (koszulDiffG K n q)
      (vertexIdemp_smul_koszulDiffG K n q) (op_vertexIdemp_smul_koszulDiffG K n q), koszulDiffG]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp] theorem koszulDiff_koszulGenK_zero (K : Type*) [CommRing K] :
    koszulDiff K 0 (koszulGenK K 1) =
      XuSnashallAlgebra.c (K := K) • koszulGen0₂ K -
        op (XuSnashallAlgebra.c (K := K)) • koszulGen0₁ K := by
  rw [koszulDiff_apply]
  simp only [koszulGenK_succ_rep, Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add]
  rw [liftBimod_bimodGen K .one .two (koszulDiffK K 0)
    (vertexIdemp_smul_koszulDiffK K 0) (op_vertexIdemp_smul_koszulDiffK K 0), koszulDiffK]

@[simp] theorem koszulDiff_koszulGenK_succ (K : Type*) [CommRing K] (n : ℕ) :
    koszulDiff K (n + 1) (koszulGenK K (n + 2)) =
      XuSnashallAlgebra.a (K := K) • koszulGenK K (n + 1) +
        (-1 : ℤ) ^ (n + 2) • (op (XuSnashallAlgebra.c (K := K)) • koszulGenG K (n + 1) 0) := by
  rw [koszulDiff_apply]
  simp only [koszulGenK_succ_rep, Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add]
  rw [liftBimod_bimodGen K .one .two (koszulDiffK K (n + 1))
    (vertexIdemp_smul_koszulDiffK K (n + 1)) (op_vertexIdemp_smul_koszulDiffK K (n + 1)),
    koszulDiffK]

/-- Augmentation chain identity `ε ∘ d₀ = 0`. -/
theorem koszulAug_comp_koszulDiff_zero (K : Type*) [CommRing K] :
    koszulAug K ∘ₗ koszulDiff K 0 = 0 := by
  refine koszulChain_succ_bimodHom_ext
    (fun x z ↦ by simp [koszulAug_smul_left, koszulDiff_smul_left])
    (fun y z ↦ by simp [koszulAug_smul_right, koszulDiff_smul_right])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun q ↦ ?_) ?_
  · fin_cases q <;> simp [koszulAug_smul_left, koszulAug_smul_right, smul_eq_mul]
  · simp [koszulAug_smul_left, koszulAug_smul_right, smul_eq_mul]

/-- Pairwise sign cancellation `(-1)^i • x + (-1)^j • x = 0` when `i + j` is odd. -/
private theorem negOnePow_add_negOnePow {M : Type*} [AddCommGroup M]
    {i j : ℕ} (h : (i + j) % 2 = 1) (x : M) :
    (-1 : ℤ) ^ i • x + (-1 : ℤ) ^ j • x = 0 := by
  rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
  simp only [Nat.even_iff]
  split_ifs <;> simp <;> omega

private noncomputable def koszulGenNat (K : Type*) [CommRing K] (m k : ℕ) : KoszulChain K m :=
  if h : k < m + 1 then koszulGen0orG K m ⟨k, h⟩ else 0

private theorem koszulDiff_koszulGenNat (K : Type*) [CommRing K] (n k : ℕ) (hk : k < n + 2) :
    koszulDiff K n (koszulGenNat K (n + 1) k) =
      (if k < n + 1 then
        XuSnashallAlgebra.a (K := K) • koszulGenNat K n k +
          (-1 : ℤ) ^ (n + 1 + k) • (op (XuSnashallAlgebra.a (K := K)) • koszulGenNat K n k)
      else 0) +
      (if 0 < k then
        (-1 : ℤ) ^ (n + 1 - k) • (XuSnashallAlgebra.b (K := K) • koszulGenNat K n (k - 1)) +
          (-1 : ℤ) ^ (n + 1) • (op (XuSnashallAlgebra.b (K := K)) • koszulGenNat K n (k - 1))
      else 0) := by
  simp only [koszulGenNat, hk, ↓reduceDIte, koszulDiff_koszulGenG]
  congr 1
  · by_cases h1 : k < n + 1 <;> simp [h1]
  · by_cases h2 : 0 < k
    · have hk1 : k - 1 < n + 1 := by omega
      simp [h2, hk1]
    · simp [h2]

private theorem eq_of_add_eq_zero_add {M : Type*} [AddCommGroup M] {lhs rhs z : M}
    (hz : z = 0) (h : lhs = rhs + z) : lhs = rhs := by
  rw [h, hz, add_zero]

private theorem add_eq_zero_of_four_pairs {M : Type*} [AddCommGroup M]
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : M} (h₁ : a₁ + b₁ = 0) (h₂ : a₂ + b₂ = 0)
    (h₃ : a₃ + b₃ = 0) (h₄ : a₄ + b₄ = 0) :
    ((a₁ + a₂) + (a₃ + a₄)) + ((b₁ + b₂) + (b₃ + b₄)) = 0 := by
  rw [add_add_add_comm, add_add_add_comm a₁, h₁, h₂, add_zero, add_add_add_comm, h₃, h₄, add_zero,
    add_zero]

private theorem koszulDiff_comp_koszulDiff_nat (K : Type*) [CommRing K] (n k : ℕ)
    (hk : k < n + 3) :
    koszulDiff K n (koszulDiff K (n + 1) (koszulGenNat K (n + 2) k)) = 0 := by
  let aA : XuSnashallAlgebra K := XuSnashallAlgebra.a
  let bA : XuSnashallAlgebra K := XuSnashallAlgebra.b
  let abA : XuSnashallAlgebra K := XuSnashallAlgebra.ab
  rw [koszulDiff_koszulGenNat K (n + 1) k hk, map_add]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false, map_zero, add_zero, map_add,
      map_zsmul, koszulDiff_smul_left, koszulDiff_smul_right, koszulDiff_koszulGenNat K n 0
        (by omega), smul_add, left_smul_zsmul, op_smul_zsmul, op_smul_left_smul, smul_smul,
      ← op_mul, XuSnashallAlgebra.a_mul_a, zero_smul, op_zero, smul_zero, zero_add]
    exact negOnePow_add_negOnePow (i := n + 1) (j := n + 1 + 1) (by omega)
      (XuSnashallAlgebra.a (K := K) • op (XuSnashallAlgebra.a (K := K)) • koszulGenNat K n 0)
  · have hk0' : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hk2 : k < n + 2
    · have h1 :
          koszulDiff K n (aA • koszulGenNat K (n + 1) k +
            (-1 : ℤ) ^ (n + 2 + k) • (op aA • koszulGenNat K (n + 1) k)) =
          ((-1 : ℤ) ^ (n + 1 - k) • (abA • koszulGenNat K n (k - 1)) +
            (-1 : ℤ) ^ (n + 1) • (aA • (op bA • koszulGenNat K n (k - 1)))) +
          ((-1 : ℤ) ^ (n + 2 + k + (n + 1 - k)) • (bA • (op aA • koszulGenNat K n (k - 1))) +
            (-1 : ℤ) ^ (n + 2 + k + (n + 1)) • (op abA • koszulGenNat K n (k - 1))) := by
        simp only [aA, bA, abA, map_add, map_zsmul, koszulDiff_smul_left, koszulDiff_smul_right,
          koszulDiff_koszulGenNat K n k hk2, hk0', ↓reduceIte, smul_add, left_smul_zsmul,
          op_smul_zsmul, op_smul_left_smul, smul_smul, ← op_mul, XuSnashallAlgebra.a_mul_b,
          XuSnashallAlgebra.b_mul_a, ← pow_add]
        by_cases hk1 : k < n + 1
        · simp only [hk1, ↓reduceIte, smul_add, left_smul_zsmul, op_smul_zsmul, op_smul_left_smul,
            smul_smul, ← op_mul, XuSnashallAlgebra.a_mul_a, zero_smul, op_zero, smul_zero,
            add_zero, zero_add]
          exact eq_of_add_eq_zero_add
            (negOnePow_add_negOnePow (i := n + 1 + k) (j := n + 2 + k) (by omega)
              (XuSnashallAlgebra.a (K := K) • op (XuSnashallAlgebra.a (K := K)) •
                koszulGenNat K n k)) (by abel)
        · simp only [hk1, ↓reduceIte, smul_zero, zero_add]
      have h2 :
          koszulDiff K n ((-1 : ℤ) ^ (n + 2 - k) • (bA • koszulGenNat K (n + 1) (k - 1)) +
            (-1 : ℤ) ^ (n + 2) • (op bA • koszulGenNat K (n + 1) (k - 1))) =
          ((-1 : ℤ) ^ (n + 2 - k) • (abA • koszulGenNat K n (k - 1)) +
            (-1 : ℤ) ^ (n + 2) • (aA • (op bA • koszulGenNat K n (k - 1)))) +
          ((-1 : ℤ) ^ (n + 2 - k + (n + 1 + (k - 1))) •
              (bA • (op aA • koszulGenNat K n (k - 1))) +
            (-1 : ℤ) ^ (n + 2 + (n + 1 + (k - 1))) • (op abA • koszulGenNat K n (k - 1))) := by
        simp only [aA, bA, abA, map_add, map_zsmul, koszulDiff_smul_left, koszulDiff_smul_right,
          koszulDiff_koszulGenNat K n (k - 1) (by omega), show k - 1 < n + 1 by omega, ↓reduceIte,
          smul_add, left_smul_zsmul, op_smul_zsmul, op_smul_left_smul, smul_smul, ← op_mul,
          XuSnashallAlgebra.b_mul_a, XuSnashallAlgebra.a_mul_b, ← pow_add]
        by_cases hk1 : 0 < k - 1
        · simp only [hk1, ↓reduceIte, smul_add, left_smul_zsmul, op_smul_zsmul, op_smul_left_smul,
            smul_smul, ← op_mul, XuSnashallAlgebra.b_mul_b, zero_smul, op_zero, smul_zero,
            add_zero, zero_add, ← pow_add]
          exact eq_of_add_eq_zero_add
            (negOnePow_add_negOnePow (i := n + 2 - k + (n + 1)) (j := n + 2 + (n + 1 - (k - 1)))
              (by omega) (XuSnashallAlgebra.b (K := K) • op (XuSnashallAlgebra.b (K := K)) •
                koszulGenNat K n (k - 1 - 1))) (by abel)
        · simp only [hk1, ↓reduceIte, smul_zero]; abel
      simp only [hk2, hk0', ↓reduceIte]
      rw [h1, h2]
      exact add_eq_zero_of_four_pairs
        (negOnePow_add_negOnePow (i := n + 1 - k) (j := n + 2 - k) (by omega) _)
        (negOnePow_add_negOnePow (i := n + 1) (j := n + 2) (by omega) _)
        (negOnePow_add_negOnePow (i := n + 2 + k + (n + 1 - k))
          (j := n + 2 - k + (n + 1 + (k - 1))) (by omega) _)
        (negOnePow_add_negOnePow (i := n + 2 + k + (n + 1))
          (j := n + 2 + (n + 1 + (k - 1))) (by omega) _)
    · have hk_eq : k = n + 2 := by omega
      subst hk_eq
      simp only [lt_self_iff_false, ↓reduceIte, Nat.zero_lt_succ, map_zero, zero_add,
        show n + 2 - 1 = n + 1 from rfl, Nat.sub_self, pow_zero, one_zsmul, map_add, map_zsmul,
        koszulDiff_smul_left, koszulDiff_smul_right, koszulDiff_koszulGenNat K n (n + 1) (by omega),
        smul_add, left_smul_zsmul, op_smul_zsmul, op_smul_left_smul, smul_smul, ← op_mul,
        XuSnashallAlgebra.b_mul_b, zero_smul, op_zero, smul_zero, add_zero]
      exact negOnePow_add_negOnePow (i := n + 1) (j := n + 1 + 1) (by omega)
        (XuSnashallAlgebra.b (K := K) • op (XuSnashallAlgebra.b (K := K)) •
          koszulGenNat K n (n + 1 - 1))

/-- Differential square-zero identity `dₙ ∘ d_{n+1} = 0` on Koszul chains. -/
theorem koszulDiff_comp_koszulDiff (K : Type*) [CommRing K] (n : ℕ) :
    koszulDiff K n ∘ₗ koszulDiff K (n + 1) = 0 := by
  refine koszulChain_succ_bimodHom_ext
    (fun x z ↦ by simp [koszulDiff_smul_left])
    (fun y z ↦ by simp [koszulDiff_smul_right])
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun q ↦ ?_) ?_
  · have hq : koszulGenG K (n + 2) q = koszulGenNat K (n + 2) q := by
      simp [koszulGenNat, q.isLt, koszulGen0orG]
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hq]
    exact koszulDiff_comp_koszulDiff_nat K n q q.isLt
  · cases n with
    | zero =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulDiff_koszulGenK_succ,
        map_add, map_zsmul, koszulDiff_smul_left, koszulDiff_smul_right, koszulDiff_koszulGenG,
        Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false, add_zero, smul_add,
        op_smul_zsmul, op_smul_left_smul, smul_smul, ← op_mul, XuSnashallAlgebra.a_mul_c,
        zero_smul, op_zero]
      simp [koszulDiff_koszulGenK_zero, smul_sub, ← mul_smul, ← op_smul_left_smul]
    | succ m =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulDiff_koszulGenK_succ,
        map_add, map_zsmul, koszulDiff_smul_left, koszulDiff_smul_right, koszulDiff_koszulGenG,
        Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false, add_zero, smul_add,
        left_smul_zsmul, op_smul_zsmul, op_smul_left_smul, smul_smul, ← op_mul,
        XuSnashallAlgebra.a_mul_a, XuSnashallAlgebra.a_mul_c, zero_smul, op_zero, zero_add]
      have h0 : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
      rw [h0, koszulGen0orG, smul_zero, add_zero]
      refine negOnePow_add_negOnePow ?_ _; omega

end Papers.arxiv_2608_17706
