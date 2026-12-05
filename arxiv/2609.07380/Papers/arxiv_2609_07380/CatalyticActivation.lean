module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Ulu, Mirjam Weilenmann, Nicolas
   Brunner, "Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality",
   arXiv:2609.07380 (v1), https://arxiv.org/abs/2609.07380v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07380.CausalMultiWirings

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic Superactivation of Genuine Multipartite Nonlocality

Formalization of `Section 5` (`Proposition 2`) and
`Appendix D` in Bora Ulu, Mirjam Weilenmann,
and Nicolas Brunner, *Multi-copy and Catalytic Superactivation of Genuine Multipartite
Nonlocality* (`arXiv:2609.07380v1`):

1. **Biseparable catalyst box (`catalystComponent`, `catalystBox`, Eq. `\label{catalyst}`)**:
   Uniform `n`-branch mixture `P_c = (1/n) ∑_{i=0}^{n-1} C_i`, preserving `𝒩𝒮_K`, `𝒩²_K`, `𝒬_K`.
2. **General catalytic protocol (`catalyticTotal`, `proposition2_catalytic_superactivation`)**:
   Flag-conditioned branches `catalyticBranch` (`Appendix D`, Eqs. `\label{B1}`),
   proving `P'_cat = P_c`, `P'_tar = (1/n) P' + ((n - 1)/n) P_*`, and `IsGMNL P'_tar`.

## Main declarations

- `Papers.arxiv_2609_07380.CatalystInput`, `Papers.arxiv_2609_07380.CatalystOutput`,
  `Papers.arxiv_2609_07380.catalystComponent`, `Papers.arxiv_2609_07380.catalystBox`,
  `Papers.arxiv_2609_07380.isNonSignalling_catalystBox`,
  `Papers.arxiv_2609_07380.isBiseparableNS_catalystBox`,
  `Papers.arxiv_2609_07380.isBiseparableNS_catalystBox_of_not_isGMNL`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_catalystBox`.
- `Papers.arxiv_2609_07380.CatalyticTotalInput`,
  `Papers.arxiv_2609_07380.CatalyticTotalOutput`,
  `Papers.arxiv_2609_07380.catalyticInitBoxes`, `Papers.arxiv_2609_07380.catalyticBranch`,
  `Papers.arxiv_2609_07380.catalyticTotal`,
  `Papers.arxiv_2609_07380.isNonSignalling_catalyticTotal`,
  `Papers.arxiv_2609_07380.catalyticTargetMarginal`,
  `Papers.arxiv_2609_07380.catalyticCatalystMarginal`,
  `Papers.arxiv_2609_07380.catalyticCatalystMarginal_eq`,
  `Papers.arxiv_2609_07380.catalyticTargetMarginal_eq`,
  `Papers.arxiv_2609_07380.proposition2_catalytic_superactivation`.

## Source correspondence

- `paper__.tex`, Section 5 (lines 373–429) and Appendix D (lines
  716–827).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07380

private def piProdEquiv {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ (∀ i, α i) × (∀ i, β i) :=
  ⟨fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2), fun p i ↦ (p.1 i, p.2 i),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma univ_sum_eq_single {α : Type*} [Fintype α] (a : α) (g : α → ℝ)
    (hz : ∀ x, x ≠ a → g x = 0) : (∑ x : α, g x) = g a :=
  Finset.sum_eq_single a (fun x _ hx ↦ hz x hx) (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma univ_sum_ite_eq {α : Type*} [Fintype α] (a : α) (f : α → ℝ)
    {P : α → Prop} [DecidablePred P] (ha : P a) (hz : ∀ x, P x → x = a) :
    (∑ x : α, if P x then f x else 0) = f a := by
  rw [univ_sum_eq_single a _ fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hz x h) hx,
    ite_eq_left_iff.mpr fun h ↦ absurd ha h]

private lemma ite_iff_ite_val {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (x : ℝ) :
    (if P then x else 0) = (if Q then x else 0) := by
  by_cases hP : P <;> simp [hP, h.mp, mt h.mpr]

private lemma ite_and_mul {P Q : Prop} [Decidable P] [Decidable Q] (x y : ℝ) :
    (if P ∧ Q then x * y else 0) = (if P then x else 0) * (if Q then y else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private def prodBehaviour {ι : Type*} {Y₁ Y₂ B₁ B₂ : ι → Type*}
    (Q₁ : Behaviour Y₁ B₁) (Q₂ : Behaviour Y₂ B₂) :
    Behaviour (fun k ↦ Y₁ k × Y₂ k) (fun k ↦ B₁ k × B₂ k) :=
  fun b y ↦ Q₁ (fun k ↦ (b k).1) (fun k ↦ (y k).1) * Q₂ (fun k ↦ (b k).2) (fun k ↦ (y k).2)

private lemma isNonSignalling_prodBehaviour {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y₁ Y₂ B₁ B₂ : ι → Type*} [∀ k, Fintype (B₁ k)] [∀ k, DecidableEq (B₁ k)]
    [∀ k, Fintype (B₂ k)] [∀ k, DecidableEq (B₂ k)] {Q₁ : Behaviour Y₁ B₁} {Q₂ : Behaviour Y₂ B₂}
    (hQ₁ : IsNonSignalling Q₁) (hQ₂ : IsNonSignalling Q₂) :
    IsNonSignalling (prodBehaviour Q₁ Q₂) := by
  rw [isNonSignalling_iff, isBehaviour_iff]
  refine ⟨⟨fun _ _ ↦ mul_nonneg (hQ₁.isBehaviour.nonneg _ _) (hQ₂.isBehaviour.nonneg _ _),
      fun y ↦ ?_⟩, fun S b₀ x' x'' hx ↦ ?_⟩
  · rw [← Equiv.sum_comp (piProdEquiv B₁ B₂).symm, Fintype.sum_prod_type]
    simp only [prodBehaviour, piProdEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [← Finset.mul_sum, hQ₂.isBehaviour.sum_eq_one, mul_one]
    exact hQ₁.isBehaviour.sum_eq_one _
  · have hmarg : ∀ y : ∀ k, Y₁ k × Y₂ k, marginalSum S b₀ (prodBehaviour Q₁ Q₂) y =
        marginalSum S (fun k ↦ (b₀ k).1) Q₁ (fun k ↦ (y k).1) *
        marginalSum S (fun k ↦ (b₀ k).2) Q₂ (fun k ↦ (y k).2) := fun y ↦ by
      rw [marginalSum_def, ← Equiv.sum_comp (piProdEquiv B₁ B₂).symm, Fintype.sum_prod_type]
      have hterm : ∀ b₁ b₂,
          (if ∀ k ∉ S, (piProdEquiv B₁ B₂).symm (b₁, b₂) k = b₀ k then
            prodBehaviour Q₁ Q₂ ((piProdEquiv B₁ B₂).symm (b₁, b₂)) y else 0) =
          (if ∀ k ∉ S, b₁ k = (b₀ k).1 then Q₁ b₁ (fun k ↦ (y k).1) else 0) *
          (if ∀ k ∉ S, b₂ k = (b₀ k).2 then Q₂ b₂ (fun k ↦ (y k).2) else 0) := fun b₁ b₂ ↦ by
        dsimp only [prodBehaviour, piProdEquiv, Equiv.coe_fn_symm_mk]
        exact (ite_iff_ite_val ⟨fun h ↦ ⟨fun k hk ↦ congrArg Prod.fst (h k hk),
          fun k hk ↦ congrArg Prod.snd (h k hk)⟩,
          fun ⟨h1, h2⟩ k hk ↦ Prod.ext (h1 k hk) (h2 k hk)⟩ _).trans (ite_and_mul _ _)
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, marginalSum_def]
    rw [hmarg x', hmarg x'']; congr 1
    · exact hQ₁.marginal_eq S _ fun k hk ↦ congrArg Prod.fst (hx k hk)
    · exact hQ₂.marginal_eq S _ fun k hk ↦ congrArg Prod.snd (hx k hk)

private lemma prodBehaviour_eq_parallelOrderedWiring {K : ℕ} {Y₁ Y₂ B₁ B₂ : Fin K → Type*}
    [∀ k, Fintype (B₁ k)] [∀ k, DecidableEq (B₁ k)]
    [∀ k, Fintype (B₂ k)] [∀ k, DecidableEq (B₂ k)]
    (Q₁ : Behaviour Y₁ B₁) (Q₂ : Behaviour Y₂ B₂) : prodBehaviour Q₁ Q₂ =
      (parallelOrderedWiring (fun _ (y : Y₁ _ × Y₂ _) ↦ y.1) (fun _ y ↦ y.2)
        (fun _ _ b₁ b₂ ↦ (b₁, b₂))).apply Q₁ Q₂ := by
  ext b y; rw [OrderedWiring.apply_def]
  simp_rw [parallelOrderedWiring_box1Input, parallelOrderedWiring_box2Input,
    parallelOrderedWiring_finalOutput]
  rw [univ_sum_eq_single (fun k ↦ (b k).1) _ (fun _ ha ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (funext fun k ↦ congrArg Prod.fst (congrFun h k).symm)
        ha)]
  have hcond : ∀ a₂ : ∀ i, B₂ i,
      (if b = fun i ↦ ((b i).1, a₂ i) then
        Q₁ (fun k ↦ (b k).1) (fun i ↦ (y i).1) * Q₂ a₂ (fun i ↦ (y i).2) else 0) =
      if a₂ = fun i ↦ (b i).2 then
        Q₁ (fun k ↦ (b k).1) (fun i ↦ (y i).1) * Q₂ a₂ (fun i ↦ (y i).2) else 0 := by
    intro a₂
    by_cases ha : a₂ = fun i ↦ (b i).2
    · have h1 : b = fun i ↦ ((b i).1, a₂ i) := by rw [ha]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd ha hn)]
    · have hne : b ≠ fun i ↦ ((b i).1, a₂ i) :=
        fun h ↦ ha (funext fun i ↦ (congrArg Prod.snd (congrFun h i)).symm)
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp ha)]
  simp_rw [hcond]
  exact (univ_sum_ite_eq (P := fun a₂ : ∀ i, B₂ i ↦ a₂ = fun i ↦ (b i).2)
    (fun k ↦ (b k).2) (fun a₂ ↦ Q₁ (fun k ↦ (b k).1) (fun i ↦ (y i).1) * Q₂ a₂ (fun i ↦ (y i).2))
    rfl fun _ h ↦ h).symm

private lemma isNonSignalling_comp_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y Y' B B' : ι → Type*} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    [∀ k, Fintype (B' k)] [∀ k, DecidableEq (B' k)]
    (eY : ∀ k, Y' k ≃ Y k) (eB : ∀ k, B' k ≃ B k) {Q : Behaviour Y B} (hQ : IsNonSignalling Q) :
    IsNonSignalling (fun (a' : ∀ k, B' k) (x' : ∀ k, Y' k) ↦
      Q (fun k ↦ eB k (a' k)) (fun k ↦ eY k (x' k))) := by
  let ePi : (∀ k, B' k) ≃ (∀ k, B k) := Equiv.piCongrRight eB
  rw [isNonSignalling_iff, isBehaviour_iff]
  refine ⟨⟨fun _ _ ↦ hQ.isBehaviour.nonneg _ _, fun x' ↦ ?_⟩, fun S a₀' x' x'' hx ↦ ?_⟩
  · exact (Equiv.sum_comp ePi fun b ↦ Q b (fun k ↦ eY k (x' k))).trans
      (hQ.isBehaviour.sum_eq_one _)
  · have hmarg : ∀ y' : ∀ k, Y' k, marginalSum S a₀'
        (fun a' x' ↦ Q (fun k ↦ eB k (a' k)) (fun k ↦ eY k (x' k))) y' =
        marginalSum S (fun k ↦ eB k (a₀' k)) Q (fun k ↦ eY k (y' k)) := fun y' ↦ by
      rw [marginalSum_def, marginalSum_def, ← Equiv.sum_comp ePi]
      refine Finset.sum_congr rfl fun b' _ ↦ ite_iff_ite_val ?_ _
      exact forall_congr' fun k ↦ imp_congr_right fun _ ↦ (eB k).injective.eq_iff.symm
    rw [hmarg x', hmarg x'']
    exact hQ.marginal_eq S _ fun k hk ↦ congrArg (eY k) (hx k hk)

private lemma isBiseparableNS_comp_equiv {K : ℕ} {X X' A A' : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, Fintype (A' k)] [∀ k, DecidableEq (A' k)]
    (eX : ∀ k, X' k ≃ X k) (eA : ∀ k, A' k ≃ A k) {Q : Behaviour X A} (hQ : IsBiseparableNS Q) :
    IsBiseparableNS (fun a' x' ↦ Q (fun k ↦ eA k (a' k)) (fun k ↦ eX k (x' k))) := by
  obtain ⟨m, q, α, P₁, P₂, hq, hsum, hα, hNS, hQeq⟩ := (isBiseparableNS_iff Q).mp hQ
  refine (isBiseparableNS_iff _).mpr ⟨m, q, α,
    fun l a' x' ↦ P₁ l (fun k ↦ eA k.1 (a' k)) (fun k ↦ eX k.1 (x' k)),
    fun l a' x' ↦ P₂ l (fun k ↦ eA k.1 (a' k)) (fun k ↦ eX k.1 (x' k)), hq, hsum, hα,
    fun l ↦ ⟨isNonSignalling_comp_equiv (fun (k : α l) ↦ eX k.1) (fun (k : α l) ↦ eA k.1)
        (hNS l).1,
      isNonSignalling_comp_equiv (fun (k : {k // k ∉ α l}) ↦ eX k.1)
        (fun (k : {k // k ∉ α l}) ↦ eA k.1) (hNS l).2⟩, by ext a' x'; simp [hQeq,
          bipartitionProd_def]⟩

private lemma isQuantumBehaviour_comp_equiv.{u} {K : ℕ} {X X' A A' : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (A' k)]
    (eX : ∀ k, X' k ≃ X k) (eA : ∀ k, A' k ≃ A k) {Q : Behaviour X A}
    (hQ : IsQuantumBehaviour.{u} Q) :
    IsQuantumBehaviour.{u} (fun a' x' ↦ Q (fun k ↦ eA k (a' k)) (fun k ↦ eX k (x' k))) := by
  classical
  have heq : (fun a' x' ↦ Q (fun k ↦ eA k (a' k)) (fun k ↦ eX k (x' k))) =
      (parallelOrderedWiring (fun k x ↦ eX k x) (fun _ _ ↦ ())
        (fun k _ a _ ↦ (eA k).symm a)).apply Q (detBehaviour (fun _ (_ : Unit) ↦ ())) := by
    ext a' x'; rw [OrderedWiring.apply_def]
    simp_rw [parallelOrderedWiring_box1Input, parallelOrderedWiring_box2Input,
      parallelOrderedWiring_finalOutput]
    rw [univ_sum_eq_single (fun k ↦ eA k (a' k)) _ (fun _ ha ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (funext fun k ↦
          (eA k).symm_apply_eq.mp (congrFun h k).symm) ha),
      univ_sum_eq_single (fun _ ↦ ()) _ fun u hu ↦ absurd (Subsingleton.elim u _) hu]
    simp [detBehaviour_def]
  rw [heq]; exact isQuantumBehaviour_parallelOrderedWiring.{u} _ _ _ hQ
    (isQuantumBehaviour_detBehaviour.{u} _)

/-! ### 1. Biseparable catalyst box (`catalystComponent`, `catalystBox`) -/

section CatalystBox

/-- Catalyst input alphabet at party `k` (`x^{[1]}, ..., x^{[n-1]}`). -/
abbrev CatalystInput {K : ℕ} (n : ℕ) (X : Fin K → Type*) (k : Fin K) : Type _ :=
  Fin (n - 1) → X k

/-- Catalyst output alphabet at party `k` (`(a^{[1]}, ..., a^{[n-1]}), ã_k`). -/
abbrev CatalystOutput {K : ℕ} (n : ℕ) (A : Fin K → Type*) (k : Fin K) : Type _ :=
  (Fin (n - 1) → A k) × Fin n

/-- Branch `C_i` (`i : Fin n`) of the catalyst box (`Appendix D`, lines 730–738):
`(P^{\otimes i} × P_*^{\otimes (n - 1 - i)}) × ∏_k δ_{i, ã_k}`. -/
def catalystComponent {K : ℕ} {X A : Fin K → Type*} (n : ℕ)
    (P PStar : Behaviour X A) (i : Fin n) :
    Behaviour (CatalystInput n X) (CatalystOutput n A) :=
  fun a x ↦ (∏ ℓ : Fin (n - 1), (if ℓ.1 < i.1 then P else PStar)
      (fun k ↦ (a k).1 ℓ) (fun k ↦ x k ℓ)) * (if ∀ k, (a k).2 = i then 1 else 0)

/-- Definitional unfolding of `catalystComponent`. -/
theorem catalystComponent_def {K : ℕ} {X A : Fin K → Type*} (n : ℕ)
    (P PStar : Behaviour X A) (i : Fin n) (a : ∀ k, CatalystOutput n A k)
    (x : ∀ k, CatalystInput n X k) : catalystComponent n P PStar i a x =
      (∏ ℓ : Fin (n - 1), (if ℓ.1 < i.1 then P else PStar)
        (fun k ↦ (a k).1 ℓ) (fun k ↦ x k ℓ)) * (if ∀ k, (a k).2 = i then 1 else 0) := by rfl

/-- Catalyst box `P_c` (`Eq. \label{catalyst}`, line 387): uniform mixture of
`catalystComponent n P PStar i` over `i : Fin n`. -/
def catalystBox {K : ℕ} {X A : Fin K → Type*} (n : ℕ) (P PStar : Behaviour X A) :
    Behaviour (CatalystInput n X) (CatalystOutput n A) :=
  fun a x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, catalystComponent n P PStar i a x

/-- Definitional unfolding of `catalystBox`. -/
theorem catalystBox_def {K : ℕ} {X A : Fin K → Type*} (n : ℕ) (P PStar : Behaviour X A)
    (a : ∀ k, CatalystOutput n A k) (x : ∀ k, CatalystInput n X k) :
    catalystBox n P PStar a x =
      (1 / (n : ℝ)) * ∑ i : Fin n, catalystComponent n P PStar i a x := by rfl

private lemma catalystBox_eq_sum {K : ℕ} {X A : Fin K → Type*} (n : ℕ)
    (P PStar : Behaviour X A) : catalystBox n P PStar =
      fun a x ↦ ∑ i : Fin n, (1 / (n : ℝ)) * catalystComponent n P PStar i a x := by
  ext a x; rw [catalystBox_def, Finset.mul_sum]

private def catalystIdxEquiv {n : ℕ} (i : Fin n) : Fin i.1 ⊕ Fin (n - 1 - i.1) ≃ Fin (n - 1) :=
  finSumFinEquiv.trans (finCongr (by have := i.2; omega))

private def catalystSplitFun {n : ℕ} {α : Type*} (i : Fin n) :
    (Fin (n - 1) → α) ≃ (Fin i.1 → α) × (Fin (n - 1 - i.1) → α) where
  toFun f := (fun u ↦ f (catalystIdxEquiv i (.inl u)), fun v ↦ f (catalystIdxEquiv i (.inr v)))
  invFun p ℓ := Sum.elim p.1 p.2 ((catalystIdxEquiv i).symm ℓ)
  left_inv f := funext fun ℓ ↦ by
    have hs : ∀ s, Sum.elim (fun u ↦ f (catalystIdxEquiv i (.inl u)))
        (fun v ↦ f (catalystIdxEquiv i (.inr v))) s = f (catalystIdxEquiv i s) :=
      fun s ↦ by rcases s with u | v <;> rfl
    dsimp only; rw [hs, (catalystIdxEquiv i).apply_symm_apply]
  right_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

private def catalystInputSplitEquiv {n : ℕ} (X : Type*) (i : Fin n) :
    (Fin (n - 1) → X) ≃ (Fin i.1 → X) × ((Fin (n - 1 - i.1) → X) × Unit) :=
  (catalystSplitFun i).trans ⟨fun p ↦ (p.1, (p.2, ())), fun q ↦ (q.1, q.2.1),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def catalystOutputSplitEquiv {n : ℕ} (A : Type*) (i : Fin n) :
    ((Fin (n - 1) → A) × Fin n) ≃ (Fin i.1 → A) × ((Fin (n - 1 - i.1) → A) × Fin n) :=
  ⟨fun a ↦ ((catalystSplitFun i a.1).1, ((catalystSplitFun i a.1).2, a.2)),
   fun p ↦ ((catalystSplitFun i).symm (p.1, p.2.1), p.2.2),
   fun a ↦ Prod.ext ((catalystSplitFun i).left_inv a.1) rfl,
   fun _ ↦ Prod.ext (by simp [catalystSplitFun]) (Prod.ext (by simp [catalystSplitFun]) rfl)⟩

private lemma catalystComponent_eq_prodBehaviour {K n : ℕ} {X A : Fin K → Type*}
    (P PStar : Behaviour X A) (i : Fin n) (a : ∀ k, CatalystOutput n A k)
    (x : ∀ k, CatalystInput n X k) : catalystComponent n P PStar i a x =
      prodBehaviour (tensorPower i.1 P)
        (prodBehaviour (tensorPower (n - 1 - i.1) PStar) (detBehaviour (fun _ (_ : Unit) ↦ i)))
        (fun k ↦ catalystOutputSplitEquiv (A k) i (a k))
        (fun k ↦ catalystInputSplitEquiv (X k) i (x k)) := by
  classical
  rw [catalystComponent_def, ← Equiv.prod_comp (catalystIdxEquiv i), Fintype.prod_sum_type]
  have hL : (∏ u : Fin i.1, (if (catalystIdxEquiv i (.inl u)).1 < i.1 then P else PStar)
      (fun k ↦ (a k).1 (catalystIdxEquiv i (.inl u)))
      (fun k ↦ x k (catalystIdxEquiv i (.inl u)))) =
      tensorPower i.1 P (fun k ↦ (catalystOutputSplitEquiv (A k) i (a k)).1)
        (fun k ↦ (catalystInputSplitEquiv (X k) i (x k)).1) := by
    rw [tensorPower_def]; exact Finset.prod_congr rfl fun u _ ↦ by
      simp [show (catalystIdxEquiv i (.inl u)).1 < i.1 by simp [catalystIdxEquiv],
        catalystOutputSplitEquiv, catalystInputSplitEquiv, catalystSplitFun]
  have hM : (∏ v : Fin (n - 1 - i.1),
      (if (catalystIdxEquiv i (.inr v)).1 < i.1 then P else PStar)
        (fun k ↦ (a k).1 (catalystIdxEquiv i (.inr v)))
        (fun k ↦ x k (catalystIdxEquiv i (.inr v)))) =
      tensorPower (n - 1 - i.1) PStar (fun k ↦ (catalystOutputSplitEquiv (A k) i (a k)).2.1)
        (fun k ↦ (catalystInputSplitEquiv (X k) i (x k)).2.1) := by
    rw [tensorPower_def]; exact Finset.prod_congr rfl fun v _ ↦ by
      simp [show ¬ (catalystIdxEquiv i (.inr v)).1 < i.1 by simp [catalystIdxEquiv],
        catalystOutputSplitEquiv, catalystInputSplitEquiv, catalystSplitFun]
  have hR : (if ∀ k, (a k).2 = i then (1 : ℝ) else 0) = detBehaviour (fun _ (_ : Unit) ↦ i)
        (fun k ↦ (catalystOutputSplitEquiv (A k) i (a k)).2.2)
        (fun k ↦ (catalystInputSplitEquiv (X k) i (x k)).2.2) := by
    rw [detBehaviour_def]; exact ite_iff_ite_val ⟨funext, fun h k ↦ congrFun h k⟩ _
  rw [hL, hM, hR, mul_assoc]; rfl

/-- Each catalyst branch `catalystComponent n P PStar i` is non-signalling. -/
theorem isNonSignalling_catalystComponent {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (n : ℕ) {P PStar : Behaviour X A}
    (hP : IsNonSignalling P) (hPStar : IsNonSignalling PStar) (i : Fin n) :
    IsNonSignalling (catalystComponent n P PStar i) := by
  rw [show catalystComponent n P PStar i = fun a x ↦ prodBehaviour (tensorPower i.1 P)
        (prodBehaviour (tensorPower (n - 1 - i.1) PStar) (detBehaviour (fun _ (_ : Unit) ↦ i)))
        (fun k ↦ catalystOutputSplitEquiv (A k) i (a k))
        (fun k ↦ catalystInputSplitEquiv (X k) i (x k)) from
      funext fun a ↦ funext fun x ↦ catalystComponent_eq_prodBehaviour P PStar i a x]
  exact isNonSignalling_comp_equiv _ _ (isNonSignalling_prodBehaviour
    (isNonSignalling_tensorPower _ hP) (isNonSignalling_prodBehaviour
      (isNonSignalling_tensorPower _ hPStar) (isNonSignalling_detBehaviour _)))

/-- The catalyst box `catalystBox n P PStar` is non-signalling whenever `0 < n` and both `P` and
`PStar` are non-signalling. -/
theorem isNonSignalling_catalystBox {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] {n : ℕ} (hn : 0 < n)
    {P PStar : Behaviour X A} (hP : IsNonSignalling P) (hPStar : IsNonSignalling PStar) :
    IsNonSignalling (catalystBox n P PStar) := by
  rw [catalystBox_eq_sum]
  exact isNonSignalling_convexComb (fun _ ↦ 1 / (n : ℝ)) (catalystComponent n P PStar)
    (fun _ ↦ by positivity) (by simp [hn.ne'])
    (fun i ↦ isNonSignalling_catalystComponent n hP hPStar i)

/-- Each catalyst branch `catalystComponent n P PStar i` is biseparable when `PStar` is local and
`tensorPower i.1 P` is biseparable. -/
theorem isBiseparableNS_catalystComponent {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] {n : ℕ} {P PStar : Behaviour X A}
    (hPStar : IsLocal PStar) (i : Fin n) (hTP : IsBiseparableNS (tensorPower i.1 P)) :
    IsBiseparableNS (catalystComponent n P PStar i) := by
  classical
  let R := prodBehaviour (tensorPower (n - 1 - i.1) PStar) (detBehaviour (fun _ (_ : Unit) ↦ i))
  have hR_loc : IsLocal R := by
    rw [show R = _ from prodBehaviour_eq_parallelOrderedWiring _ _]
    exact OrderedWiring.isLocal _ (isLocal_tensorPower _ hPStar) (isLocal_detBehaviour _)
  obtain ⟨m, q, α, P₁, P₂, hq, hsum, hα, hNS, hTPeq⟩ := (isBiseparableNS_iff _).mp hTP
  obtain ⟨r, w, f, hw, hwsum, hReq⟩ := (isLocal_iff R).mp hR_loc
  let pe := finProdFinEquiv (m := m) (n := r)
  have hBisep : IsBiseparableNS (prodBehaviour (tensorPower i.1 P) R) := by
    refine (isBiseparableNS_iff _).mpr ⟨m * r,
      fun idx ↦ q (pe.symm idx).1 * w (pe.symm idx).2, fun idx ↦ α (pe.symm idx).1,
      fun idx ↦ prodBehaviour (P₁ (pe.symm idx).1)
        (detBehaviour (fun k : α (pe.symm idx).1 ↦ f (pe.symm idx).2 k.1)),
      fun idx ↦ prodBehaviour (P₂ (pe.symm idx).1)
        (detBehaviour (fun k : {k // k ∉ α (pe.symm idx).1} ↦ f (pe.symm idx).2 k.1)),
      fun idx ↦ mul_nonneg (hq _) (hw _), ?_, fun idx ↦ hα _, fun idx ↦
        ⟨isNonSignalling_prodBehaviour (hNS _).1 (isNonSignalling_detBehaviour _),
         isNonSignalling_prodBehaviour (hNS _).2 (isNonSignalling_detBehaviour _)⟩, ?_⟩
    · change (∑ idx : Fin (m * r), q (pe.symm idx).1 * w (pe.symm idx).2) = 1
      rw [Equiv.sum_comp pe.symm (fun p ↦ q p.1 * w p.2), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hwsum, mul_one, hsum]
    · ext b y; dsimp only [prodBehaviour]
      rw [congrFun (congrFun hTPeq _) _, congrFun (congrFun hReq _) _, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Equiv.sum_comp pe.symm (fun p ↦ (q p.1 * w p.2) * bipartitionProd (α p.1)
          (prodBehaviour (P₁ p.1) (detBehaviour fun (k : α p.1) ↦ f p.2 k.1))
          (prodBehaviour (P₂ p.1) (detBehaviour fun (k : {k // k ∉ α p.1}) ↦ f p.2 k.1)) b y),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [bipartitionProd_def, prodBehaviour, detBehaviour_def]
      have hdet : (if (fun k ↦ (b k).2) = fun k ↦ f s k (y k).2 then (1 : ℝ) else 0) =
          (if (fun k : α l ↦ (b k.1).2) = (fun (k : α l) ↦ f s k.1 (y k.1).2) then 1 else 0) *
          (if (fun k : {k // k ∉ α l} ↦ (b k.1).2) =
              (fun (k : {k // k ∉ α l}) ↦ f s k.1 (y k.1).2) then 1 else 0) := by
        rw [← ite_and_mul 1 1, mul_one]
        refine ite_iff_ite_val ⟨fun h ↦ ⟨funext fun (k : α l) ↦ congrFun h k.1,
          funext fun (k : {k // k ∉ α l}) ↦ congrFun h k.1⟩, fun ⟨h1, h2⟩ ↦ funext fun k ↦ ?_⟩ _
        by_cases hk : k ∈ α l <;> [exact congrFun h1 ⟨k, hk⟩; exact congrFun h2 ⟨k, hk⟩]
      rw [hdet]; ring
  rw [show catalystComponent n P PStar i = fun a x ↦ prodBehaviour (tensorPower i.1 P) R
      (fun k ↦ catalystOutputSplitEquiv (A k) i (a k))
      (fun k ↦ catalystInputSplitEquiv (X k) i (x k))
    from funext fun a ↦ funext fun x ↦ catalystComponent_eq_prodBehaviour P PStar i a x]
  exact isBiseparableNS_comp_equiv _ _ hBisep

/-- The catalyst box `catalystBox n P PStar` is biseparable (`𝒩²_K`) when `0 < n`, `PStar` is
local, and every intermediate tensor power `tensorPower i.1 P` (`i : Fin n`) is biseparable. -/
theorem isBiseparableNS_catalystBox {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] {n : ℕ} (hn : 0 < n)
    {P PStar : Behaviour X A} (hPStar : IsLocal PStar)
    (hP : ∀ i : Fin n, IsBiseparableNS (tensorPower i.1 P)) :
    IsBiseparableNS (catalystBox n P PStar) := by
  rw [catalystBox_eq_sum]
  exact isBiseparableNS_convexComb (fun _ ↦ 1 / (n : ℝ)) (catalystComponent n P PStar)
    (fun _ ↦ by positivity) (by simp [hn.ne'])
    fun i ↦ isBiseparableNS_catalystComponent hPStar i (hP i)

/-- Variant of `isBiseparableNS_catalystBox` deriving `IsBiseparableNS (tensorPower i.1 P)` from
`2 ≤ K`, `IsNonSignalling P`, and non-GMNL of strictly fewer than `n` copies. -/
theorem isBiseparableNS_catalystBox_of_not_isGMNL {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (hK : 2 ≤ K) {n : ℕ} (hn : 0 < n)
    {P PStar : Behaviour X A} (hP_ns : IsNonSignalling P) (hPStar : IsLocal PStar)
    (hNoGMNL : ∀ i : Fin n, i.1 ≠ 0 → ¬ IsGMNL (tensorPower i.1 P)) :
    IsBiseparableNS (catalystBox n P PStar) := by
  refine isBiseparableNS_catalystBox hn hPStar fun i ↦ ?_
  by_cases hi0 : i.1 = 0
  · rw [hi0]; exact isBiseparableNS_tensorPower_zero hK P
  · by_contra hnb
    exact hNoGMNL i hi0 ((isGMNL_iff _).mpr ⟨isNonSignalling_tensorPower _ hP_ns, hnb⟩)

/-- Each catalyst branch `catalystComponent n P PStar i` is quantum-realizable when `P` and
`PStar` are. -/
theorem isQuantumBehaviour_catalystComponent.{u} {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] (n : ℕ) {P PStar : Behaviour X A}
    (hP : IsQuantumBehaviour.{u} P) (hPStar : IsQuantumBehaviour.{u} PStar) (i : Fin n) :
    IsQuantumBehaviour.{u} (catalystComponent n P PStar i) := by
  classical
  have hR_q : IsQuantumBehaviour.{u} (prodBehaviour (tensorPower (n - 1 - i.1) PStar)
      (detBehaviour (fun _ (_ : Unit) ↦ i))) := by
    rw [prodBehaviour_eq_parallelOrderedWiring]
    exact isQuantumBehaviour_parallelOrderedWiring.{u} _ _ _
      (isQuantumBehaviour_tensorPower.{u} _ hPStar) (isQuantumBehaviour_detBehaviour.{u} _)
  have hProd_q : IsQuantumBehaviour.{u} (prodBehaviour (tensorPower i.1 P) (prodBehaviour
      (tensorPower (n - 1 - i.1) PStar) (detBehaviour (fun _ (_ : Unit) ↦ i)))) := by
    rw [prodBehaviour_eq_parallelOrderedWiring]
    exact isQuantumBehaviour_parallelOrderedWiring.{u} _ _ _
      (isQuantumBehaviour_tensorPower.{u} _ hP) hR_q
  rw [show catalystComponent n P PStar i = fun a x ↦ prodBehaviour (tensorPower i.1 P)
      (prodBehaviour (tensorPower (n - 1 - i.1) PStar) (detBehaviour (fun _ (_ : Unit) ↦ i)))
      (fun k ↦ catalystOutputSplitEquiv (A k) i (a k))
      (fun k ↦ catalystInputSplitEquiv (X k) i (x k))
    from funext fun a ↦ funext fun x ↦ catalystComponent_eq_prodBehaviour P PStar i a x]
  exact isQuantumBehaviour_comp_equiv.{u} _ _ hProd_q

/-- The catalyst box `catalystBox n P PStar` is quantum-realizable when `0 < n` and both `P`
and `PStar` are quantum-realizable. -/
theorem isQuantumBehaviour_catalystBox.{u} {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] {n : ℕ} (hn : 0 < n) {P PStar : Behaviour X A}
    (hP : IsQuantumBehaviour.{u} P) (hPStar : IsQuantumBehaviour.{u} PStar) :
    IsQuantumBehaviour.{u} (catalystBox n P PStar) := by
  rw [catalystBox_eq_sum]
  exact isQuantumBehaviour_convexComb.{u} (fun _ ↦ 1 / (n : ℝ)) (catalystComponent n P PStar)
    (fun _ ↦ by positivity) (by simp [hn.ne'])
    (fun i ↦ isQuantumBehaviour_catalystComponent.{u} n hP hPStar i)

end CatalystBox

/-! ### 2. General catalytic protocol (`catalyticTotal`, `proposition2_catalytic_superactivation`)
-/

section CatalyticProtocol

/-- Total input alphabet of the catalytic protocol at party `k`: target input and `(n - 1)`
catalyst inputs. -/
abbrev CatalyticTotalInput {K : ℕ} (n : ℕ) (X : Fin K → Type*) (k : Fin K) : Type _ :=
  X k × CatalystInput n X k

/-- Total output alphabet of the catalytic protocol at party `k`: target output, `(n - 1)`
catalyst outputs, and register `Fin n`. -/
abbrev CatalyticTotalOutput {K : ℕ} (n : ℕ) (A : Fin K → Type*) (k : Fin K) : Type _ :=
  A k × CatalystOutput n A k

/-- Initial `n`-box tuple `[0] = P` and `[1..n-1] = C_i` when the catalyst register reads `i`. -/
def catalyticInitBoxes {K : ℕ} {X A : Fin K → Type*} {n : ℕ}
    (P PStar : Behaviour X A) (i : Fin n) : Fin n → Behaviour X A
  | ⟨0, _⟩ => P
  | ⟨s + 1, _⟩ => if s < i.1 then P else PStar

private def catalyticBranchLt {K : ℕ} {X A : Fin K → Type*} {n : ℕ} (hn : 0 < n)
    (fStar : ∀ k, X k → A k) (i : Fin n) (hi : i.1 < n - 1) :
    CausalMultiWiring n X A (CatalyticTotalInput n X) (CatalyticTotalOutput n A) where
  party k :=
    { order := Equiv.refl (Fin n)
      stepInput := fun s xOut _ ↦ match s with
        | ⟨0, _⟩ => xOut.2 ⟨i.1, hi⟩
        | ⟨r + 1, _⟩ => if r = i.1 then xOut.1 else xOut.2 ⟨r, by omega⟩
      finalOutput := fun xOut a ↦ (fStar k xOut.1,
        (fun ℓ : Fin (n - 1) ↦ if ℓ = ⟨i.1, hi⟩ then a ⟨0, hn⟩ else a ⟨ℓ.1 + 1, by omega⟩,
          ⟨i.1 + 1, by omega⟩)) }

private def catalyticBranchLast {K : ℕ} {X A : Fin K → Type*} {n : ℕ} (hn : 0 < n)
    (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A) :
    CausalMultiWiring n X A (CatalyticTotalInput n X) (CatalyticTotalOutput n A) where
  party k :=
    { order := (W.party k).order
      stepInput := fun t xOut hist ↦ (W.party k).stepInput t xOut.1 hist
      finalOutput := fun xOut a ↦
        ((W.party k).finalOutput xOut.1 a, (fun ℓ ↦ fStar k (xOut.2 ℓ), ⟨0, hn⟩)) }

/-- Flag-conditioned `n`-box local causal wiring for branch `i : Fin n` of Proposition 2
(`Appendix D`, Eqs. `\label{B1}` and `\label{B3}`). -/
def catalyticBranch {K : ℕ} {X A : Fin K → Type*} {n : ℕ} (hn : 0 < n)
    (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A) (i : Fin n) :
    CausalMultiWiring n X A (CatalyticTotalInput n X) (CatalyticTotalOutput n A) :=
  if hi : i.1 < n - 1 then catalyticBranchLt hn fStar i hi else catalyticBranchLast hn fStar W

private def branchSlotEquiv {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i.1 < n - 1) :
    Option (Fin (n - 1)) ≃ Fin n where
  toFun
    | none => ⟨i.1 + 1, by omega⟩
    | some ℓ => if ℓ = ⟨i.1, hi⟩ then ⟨0, hn⟩ else ⟨ℓ.1 + 1, by omega⟩
  invFun s := match s with
    | ⟨0, _⟩ => some ⟨i.1, hi⟩
    | ⟨r + 1, _⟩ => if r = i.1 then none else some ⟨r, by omega⟩
  left_inv o := by
    rcases o with _ | ℓ
    · simp
    · dsimp only
      by_cases h : ℓ = ⟨i.1, hi⟩
      · simp [h]
      · have hne : ℓ.1 ≠ i.1 := fun heq ↦ h (Fin.ext heq)
        simp [h, hne]
  right_inv s := by
    rcases s with ⟨_ | r, hs⟩
    · simp
    · dsimp only
      by_cases h : r = i.1
      · simp [h]
      · have hne : (⟨r, by omega⟩ : Fin (n - 1)) ≠ ⟨i.1, hi⟩ :=
          fun heq ↦ h (congrArg Fin.val heq)
        simp [h, hne]

/-- Output distribution of `catalyticBranch` on `catalyticInitBoxes` for `i < n - 1`
(`Eq. \label{B1}` and line 778): `P_* (a_tar | x_tar) * C_{i + 1} (a_cat, ã' | x_cat)`. -/
theorem catalyticBranch_apply_lt {K n : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (hn : 0 < n) (P : Behaviour X A)
    (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A) {i : Fin n} (hi : i.1 < n - 1)
    (aOut : ∀ k, CatalyticTotalOutput n A k) (xOut : ∀ k, CatalyticTotalInput n X k) :
    (catalyticBranch hn fStar W i).apply (catalyticInitBoxes P (detBehaviour fStar) i) aOut xOut =
      detBehaviour fStar (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        catalystComponent n P (detBehaviour fStar) ⟨i.1 + 1, by omega⟩
          (fun k ↦ (aOut k).2) (fun k ↦ (xOut k).2) := by
  classical
  simp only [catalyticBranch, hi, ↓reduceDIte]
  let iSlot : Fin (n - 1) := ⟨i.1, hi⟩
  let iSucc : Fin n := ⟨i.1 + 1, by omega⟩
  let eSlot := branchSlotEquiv hn hi
  let eVec : (Fin n → ∀ k, A k) ≃ (∀ k, A k) × (Fin (n - 1) → ∀ k, A k) :=
    ⟨fun a ↦ (a (eSlot none), fun ℓ ↦ a (eSlot (some ℓ))),
      fun p s ↦ match eSlot.symm s with | none => p.1 | some ℓ => p.2 ℓ,
      fun a ↦ funext fun s ↦ by
        rcases h : eSlot.symm s with _ | ℓ <;>
          (have hs := (Equiv.symm_apply_eq eSlot).mp h; dsimp only; rw [h, hs]),
      fun _ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp)⟩
  have hWi_box : ∀ (a : Fin n → ∀ k, A k) (s : Fin n),
      (catalyticBranchLt hn fStar i hi).boxInput xOut a s = match s with
        | ⟨0, _⟩ => fun k ↦ (xOut k).2 iSlot
        | ⟨r + 1, _⟩ =>
          if r = i.1 then fun k ↦ (xOut k).1 else fun k ↦ (xOut k).2 ⟨r, by omega⟩ :=
    fun a s ↦ funext fun k ↦ by
      simp only [CausalMultiWiring.boxInput_apply, PartyCausalWiring.boxInput_def,
        catalyticBranchLt, Equiv.refl_symm, Equiv.refl_apply]
      rcases s with ⟨_ | r, hs⟩ <;> [rfl; (dsimp only; split_ifs <;> rfl)]
  have hval0 : ∀ b aCat, eVec.symm (b, aCat) ⟨0, hn⟩ = aCat iSlot := fun _ _ ↦ by
    have hsym : eSlot.symm ⟨0, hn⟩ = some iSlot := by
      rw [Equiv.symm_apply_eq]; simp [eSlot, branchSlotEquiv, iSlot]
    simp [eVec, hsym]
  have hvalS : ∀ b aCat (ℓ : Fin (n - 1)), eVec.symm (b, aCat) ⟨ℓ.1 + 1, by omega⟩ =
      if ℓ = iSlot then b else aCat ℓ := fun b aCat ℓ ↦ by
    by_cases hℓ : ℓ = iSlot
    · subst hℓ
      have hsym : eSlot.symm ⟨iSlot.1 + 1, by omega⟩ = none := by
        rw [Equiv.symm_apply_eq]; rfl
      simp [eVec, hsym]
    · have hsym : eSlot.symm ⟨ℓ.1 + 1, by omega⟩ = some ℓ := by
        rw [Equiv.symm_apply_eq]; simp [eSlot, branchSlotEquiv, iSlot, hℓ]
      simp [eVec, hsym, hℓ]
  have hfin_k : ∀ b aCat (k : Fin K),
      (catalyticBranchLt hn fStar i hi).finalOutput xOut (eVec.symm (b, aCat)) k =
        (fStar k (xOut k).1,
          (fun ℓ : Fin (n - 1) ↦ if ℓ = iSlot then aCat iSlot k else aCat ℓ k, iSucc)) := by
    intro b aCat k
    rw [CausalMultiWiring.finalOutput_apply]
    dsimp only [catalyticBranchLt]
    refine Prod.ext rfl (Prod.ext (funext fun ℓ ↦ ?_) rfl)
    by_cases hℓ : ℓ = iSlot
    · subst hℓ
      have hid : iSlot = ⟨i.1, hi⟩ := rfl
      simp only [hid, ↓reduceIte]
      rw [hval0]
    · have hne : ℓ ≠ ⟨i.1, hi⟩ := hℓ
      have hne' : ℓ ≠ iSlot := hℓ
      simp only [hne, hne', ↓reduceIte]
      rw [hvalS]
      simp [hℓ]
  have hfin_iff : ∀ b aCat,
      (aOut = (catalyticBranchLt hn fStar i hi).finalOutput xOut (eVec.symm (b, aCat))) ↔
        ((fun k ↦ (aOut k).1) = (fun k ↦ fStar k (xOut k).1)) ∧
        (∀ k, (aOut k).2.2 = iSucc) ∧ aCat = (fun ℓ k ↦ (aOut k).2.1 ℓ) := fun b aCat ↦
    ⟨fun h ↦ ⟨funext fun k ↦ by
        have hk := congrFun h k; rw [hfin_k] at hk; exact congrArg Prod.fst hk,
      fun k ↦ by have hk := congrFun h k; rw [hfin_k] at hk; exact congrArg (fun u ↦ u.2.2) hk,
      funext fun ℓ ↦ funext fun k ↦ by
        have hk := congrFun h k; rw [hfin_k] at hk
        have hℓk := congrFun (congrArg (fun u ↦ u.2.1) hk) ℓ
        by_cases hℓ : ℓ = iSlot
        · simp only [hℓ, ↓reduceIte] at hℓk; subst hℓ; exact hℓk.symm
        · simp only [hℓ, ↓reduceIte] at hℓk; exact hℓk.symm⟩,
     fun ⟨htar, hreg, haCat⟩ ↦ funext fun k ↦ by
      subst haCat; rw [hfin_k]
      refine Prod.ext (congrFun htar k) (Prod.ext (funext fun ℓ ↦ ?_) (hreg k))
      by_cases hℓ : ℓ = iSlot
      · subst hℓ; simp
      · simp [hℓ]⟩
  rw [CausalMultiWiring.apply_def, ← Equiv.sum_comp eVec.symm, Fintype.sum_prod_type]
  by_cases hcond : (fun k ↦ (aOut k).1) = (fun k ↦ fStar k (xOut k).1) ∧ ∀ k, (aOut k).2.2 = iSucc
  · obtain ⟨htar, hreg⟩ := hcond
    have hsum_b : ∀ b : ∀ k, A k, (∑ aCat : Fin (n - 1) → ∀ k, A k,
          if aOut = (catalyticBranchLt hn fStar i hi).finalOutput xOut (eVec.symm (b, aCat)) then
            ∏ s : Fin n, catalyticInitBoxes P (detBehaviour fStar) i s (eVec.symm (b, aCat) s)
              ((catalyticBranchLt hn fStar i hi).boxInput xOut (eVec.symm (b, aCat)) s) else 0) =
        detBehaviour fStar b (fun k ↦ (xOut k).1) * catalystComponent n P (detBehaviour fStar)
          iSucc (fun k ↦ (aOut k).2) (fun k ↦ (xOut k).2) := fun b ↦ by
      rw [univ_sum_ite_eq (fun ℓ k ↦ (aOut k).2.1 ℓ) _ ((hfin_iff b _).mpr ⟨htar, hreg, rfl⟩)
          fun _ h ↦ ((hfin_iff b _).mp h).2.2, ← Equiv.prod_comp eSlot, Fintype.prod_option]
      congr 1
      · have hs0 : eSlot none = iSucc := rfl
        have ha0 : eVec.symm (b, fun ℓ k ↦ (aOut k).2.1 ℓ) iSucc = b :=
          hs0 ▸ congrArg Prod.fst (eVec.right_inv (b, fun ℓ k ↦ (aOut k).2.1 ℓ))
        rw [hs0, ha0, show (catalyticBranchLt hn fStar i hi).boxInput xOut
            (eVec.symm (b, fun ℓ k ↦ (aOut k).2.1 ℓ)) iSucc = fun k ↦ (xOut k).1 by
          rw [hWi_box]; simp [iSucc]]
        change (if i.1 < i.1 then P else detBehaviour fStar) b (fun k ↦ (xOut k).1) = _; simp
      · rw [catalystComponent_def, ite_eq_left_iff.mpr (fun h ↦ absurd hreg h), mul_one]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        have ha_ℓ : eVec.symm (b, fun ℓ k ↦ (aOut k).2.1 ℓ) (eSlot (some ℓ)) =
            fun k ↦ (aOut k).2.1 ℓ :=
          congrFun (congrArg Prod.snd (eVec.right_inv (b, fun ℓ k ↦ (aOut k).2.1 ℓ))) ℓ
        by_cases hℓ : ℓ = iSlot
        · subst hℓ
          rw [ha_ℓ, show eSlot (some iSlot) = ⟨0, hn⟩ by simp [eSlot, branchSlotEquiv, iSlot],
            hWi_box]
          change P _ _ = (if iSlot.1 < i.1 + 1 then P else detBehaviour fStar) _ _; simp [iSlot]
        · have hne : ℓ.1 ≠ i.1 := fun heq ↦ hℓ (Fin.ext heq)
          rw [ha_ℓ, show eSlot (some ℓ) = ⟨ℓ.1 + 1, by omega⟩ by
              simp [eSlot, branchSlotEquiv, iSlot, hℓ], hWi_box]
          simp only [hne, ↓reduceIte]
          change (if ℓ.1 < i.1 then P else detBehaviour fStar) _ _ =
            (if ℓ.1 < i.1 + 1 then P else detBehaviour fStar) _ _
          simp [(by omega : (ℓ.1 < i.1) ↔ (ℓ.1 < i.1 + 1))]
    simp_rw [hsum_b, ← Finset.sum_mul, (detBehaviour_isBehaviour fStar).sum_eq_one, one_mul]
    rw [detBehaviour_def, ite_eq_left_iff.mpr (fun h ↦ absurd htar h), one_mul]
  · rw [Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun aCat _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd ⟨((hfin_iff b aCat).mp h).1, ((hfin_iff b aCat).mp h).2.1⟩ hcond,
      detBehaviour_def, catalystComponent_def]
    by_cases htar : (fun k ↦ (aOut k).1) = (fun k ↦ fStar k (xOut k).1)
    · simp [htar, show ¬ ∀ k, (aOut k).2.2 = iSucc from fun hr ↦ hcond ⟨htar, hr⟩, iSucc]
    · simp [htar]

/-- Output distribution of `catalyticBranch` on `catalyticInitBoxes` for `i = n - 1`
(`Eq. \label{B3}` and line 801): `W[P,...,P](a_tar | x_tar) * C_0(a_cat, ã' | x_cat)`. -/
theorem catalyticBranch_apply_last {K n : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (hn : 0 < n) (P : Behaviour X A)
    (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A) {i : Fin n} (hi : ¬ i.1 < n - 1)
    (aOut : ∀ k, CatalyticTotalOutput n A k) (xOut : ∀ k, CatalyticTotalInput n X k) :
    (catalyticBranch hn fStar W i).apply (catalyticInitBoxes P (detBehaviour fStar) i) aOut xOut =
      W.apply (fun _ ↦ P) (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        catalystComponent n P (detBehaviour fStar) ⟨0, hn⟩
          (fun k ↦ (aOut k).2) (fun k ↦ (xOut k).2) := by
  classical
  simp only [catalyticBranch, hi, ↓reduceDIte]
  have hilast : i.1 = n - 1 := by have := i.2; omega
  have hinit : ∀ s : Fin n, catalyticInitBoxes P (detBehaviour fStar) i s = P := fun s ↦ by
    rcases s with ⟨_ | r, hs⟩ <;> [rfl; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have hbox_last : ∀ a s,
      (catalyticBranchLast hn fStar W).boxInput xOut a s =
        W.boxInput (fun k ↦ (xOut k).1) a s := fun a s ↦ by
    ext k
    rw [CausalMultiWiring.boxInput_apply, CausalMultiWiring.boxInput_apply,
      PartyCausalWiring.boxInput_def, PartyCausalWiring.boxInput_def]
    rfl
  have hfin_k : ∀ a (k : Fin K),
      (catalyticBranchLast hn fStar W).finalOutput xOut a k =
        (W.finalOutput (fun j ↦ (xOut j).1) a k,
          (fun ℓ : Fin (n - 1) ↦ fStar k ((xOut k).2 ℓ), ⟨0, hn⟩)) := by
    intro a k
    rw [CausalMultiWiring.finalOutput_apply, CausalMultiWiring.finalOutput_apply]
    rfl
  have hfin_iff : ∀ a : Fin n → ∀ k, A k,
      (aOut = (catalyticBranchLast hn fStar W).finalOutput xOut a) ↔
        ((fun k ↦ (aOut k).1) = W.finalOutput (fun k ↦ (xOut k).1) a) ∧
        (∀ k (ℓ : Fin (n - 1)), (aOut k).2.1 ℓ = fStar k ((xOut k).2 ℓ)) ∧
        (∀ k, (aOut k).2.2 = ⟨0, hn⟩) := fun a ↦
    ⟨fun h ↦ ⟨funext fun k ↦ by
        have hk := congrFun h k; rw [hfin_k] at hk; exact congrArg Prod.fst hk,
      fun k ℓ ↦ by have hk := congrFun h k; rw [hfin_k] at hk
                   exact congrFun (congrArg (fun u ↦ u.2.1) hk) ℓ,
      fun k ↦ by have hk := congrFun h k; rw [hfin_k] at hk; exact congrArg (fun u ↦ u.2.2) hk⟩,
     fun ⟨htar, hcat, hreg⟩ ↦ funext fun k ↦ by
       rw [hfin_k]
       exact Prod.ext (congrFun htar k) (Prod.ext (funext fun ℓ ↦ hcat k ℓ) (hreg k))⟩
  have hC0 : catalystComponent n P (detBehaviour fStar) ⟨0, hn⟩
      (fun k ↦ (aOut k).2) (fun k ↦ (xOut k).2) =
      if (∀ k (ℓ : Fin (n - 1)), (aOut k).2.1 ℓ = fStar k ((xOut k).2 ℓ)) ∧
          (∀ k, (aOut k).2.2 = ⟨0, hn⟩) then 1 else 0 := by
    rw [catalystComponent_def]
    simp only [Nat.not_lt_zero, ↓reduceIte, detBehaviour_def]
    by_cases hreg : ∀ k, (aOut k).2.2 = ⟨0, hn⟩
    · by_cases hc : ∀ k (ℓ : Fin (n - 1)), (aOut k).2.1 ℓ = fStar k ((xOut k).2 ℓ)
      · have hprod : (∏ ℓ : Fin (n - 1), if (fun k ↦ (aOut k).2.1 ℓ) =
            (fun i ↦ fStar i ((xOut i).2 ℓ)) then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun ℓ _ ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (funext fun k ↦ hc k ℓ) h
        simp [hreg, hc]
      · push Not at hc; obtain ⟨k₀, ℓ₀, hne⟩ := hc
        have hprod : (∏ ℓ : Fin (n - 1), if (fun k ↦ (aOut k).2.1 ℓ) =
            (fun i ↦ fStar i ((xOut i).2 ℓ)) then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ℓ₀)
            (ite_eq_right_iff.mpr fun h ↦ absurd (congrFun h k₀) hne)
        have hnot : ¬ ∀ k (ℓ : Fin (n - 1)), (aOut k).2.1 ℓ = fStar k ((xOut k).2 ℓ) :=
          fun h ↦ hne (h k₀ ℓ₀)
        simp [hreg, hnot, hprod]
    · simp [hreg]
  rw [CausalMultiWiring.apply_def, CausalMultiWiring.apply_def, hC0]
  by_cases hc : (∀ k (ℓ : Fin (n - 1)), (aOut k).2.1 ℓ = fStar k ((xOut k).2 ℓ)) ∧
      (∀ k, (aOut k).2.2 = ⟨0, hn⟩)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn), mul_one]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ite_iff_ite_val ⟨fun h ↦ ((hfin_iff a).mp h).1, fun h ↦ (hfin_iff a).mpr ⟨h, hc.1, hc.2⟩⟩]
    simp_rw [hinit, hbox_last]
  · simp only [hc, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd ⟨((hfin_iff a).mp h).2.1, ((hfin_iff a).mp h).2.2⟩ hc

/-- Total joint distribution `P_tot` (`Appendix D`, Eq. `\label{B3}`–line 810). -/
def catalyticTotal {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (n : ℕ) (hn : 0 < n)
    (P : Behaviour X A) (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A) :
    Behaviour (CatalyticTotalInput n X) (CatalyticTotalOutput n A) :=
  fun aOut xOut ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
    (catalyticBranch hn fStar W i).apply (catalyticInitBoxes P (detBehaviour fStar) i) aOut xOut

/-- Explicit convex decomposition of `catalyticTotal` (`Appendix D`, lines 806–810). -/
theorem catalyticTotal_eq {K n : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (hn : 0 < n) (P : Behaviour X A)
    (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A)
    (aOut : ∀ k, CatalyticTotalOutput n A k) (xOut : ∀ k, CatalyticTotalInput n X k) :
    catalyticTotal n hn P fStar W aOut xOut = (1 / (n : ℝ)) *
      (W.apply (fun _ ↦ P) (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        catalystComponent n P (detBehaviour fStar) ⟨0, hn⟩
          (fun k ↦ (aOut k).2) (fun k ↦ (xOut k).2) +
        ∑ j : Fin n, if j.1 = 0 then 0 else
          detBehaviour fStar (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
            catalystComponent n P (detBehaviour fStar) j
              (fun k ↦ (aOut k).2) (fun k ↦ (xOut k).2)) := by
  rw [catalyticTotal]; congr 1
  let σ : Fin n ≃ Fin n :=
    ⟨fun i ↦ if h : i.1 < n - 1 then ⟨i.1 + 1, by omega⟩ else ⟨0, hn⟩,
      fun j ↦ if h : j.1 = 0 then ⟨n - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩,
      fun i ↦ Fin.ext (by
        dsimp only
        by_cases h : i.1 < n - 1
        · simp [h]
        · have hi := i.2
          have hin : i.1 = n - 1 := by omega
          by_cases hn1 : n - 1 = 0
          · simp [hin, hn1]
          · simp [hin]),
      fun j ↦ Fin.ext (by
        dsimp only
        by_cases h : j.1 = 0
        · simp [h]
        · have hj := j.2
          have h1 : j.1 - 1 < n - 1 := by omega
          simp [h, h1]; omega)⟩
  rw [← Equiv.sum_comp σ.symm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩),
    show σ.symm ⟨0, hn⟩ = ⟨n - 1, by omega⟩ by simp [σ],
    catalyticBranch_apply_last hn P fStar W (by simp) aOut xOut]
  congr 1; symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
  simp only [↓reduceIte, zero_add]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
  have hlt : (σ.symm j).1 < n - 1 := by simp [σ, hj0]; omega
  rw [catalyticBranch_apply_lt hn P fStar W hlt aOut xOut,
    show (⟨(σ.symm j).1 + 1, by omega⟩ : Fin n) = j from Fin.ext (by simp [σ, hj0]; omega)]
  simp [hj0]

/-- The total joint distribution `catalyticTotal` is non-signalling (`𝒩𝒮_K`) whenever `P` is. -/
theorem isNonSignalling_catalyticTotal {K n : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (hn : 0 < n) {P : Behaviour X A}
    (hP : IsNonSignalling P) (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A) :
    IsNonSignalling (catalyticTotal n hn P fStar W) := by
  rw [show catalyticTotal n hn P fStar W = fun aOut xOut ↦ ∑ i : Fin n,
      (1 / (n : ℝ)) * (catalyticBranch hn fStar W i).apply
        (catalyticInitBoxes P (detBehaviour fStar) i) aOut xOut from by
    ext aOut xOut; rw [catalyticTotal, Finset.mul_sum]]
  refine isNonSignalling_convexComb (fun _ ↦ 1 / (n : ℝ)) _ (fun _ ↦ by positivity)
    (by simp [hn.ne']) fun i ↦ CausalMultiWiring.isNonSignalling _ fun s ↦ ?_
  rcases s with ⟨_ | r, hs⟩
  · exact hP
  · change IsNonSignalling (if r < i.1 then P else detBehaviour fStar)
    split_ifs <;> [exact hP; exact isNonSignalling_detBehaviour fStar]

/-- Target marginal `P'_tar` (`Section 5`, line 379) at fixed catalyst input `xCat`. -/
def catalyticTargetMarginal {K n : ℕ} {X A : Fin K → Type*} [∀ k, Fintype (A k)]
    (P_tot : Behaviour (CatalyticTotalInput n X) (CatalyticTotalOutput n A))
    (xCat : ∀ k, CatalystInput n X k) : Behaviour X A :=
  fun aTar xTar ↦ ∑ aCat : ∀ k, CatalystOutput n A k,
    P_tot (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k))

/-- Definitional unfolding of `catalyticTargetMarginal`. -/
theorem catalyticTargetMarginal_def {K n : ℕ} {X A : Fin K → Type*} [∀ k, Fintype (A k)]
    (P_tot : Behaviour (CatalyticTotalInput n X) (CatalyticTotalOutput n A))
    (xCat : ∀ k, CatalystInput n X k) (aTar : ∀ k, A k) (xTar : ∀ k, X k) :
    catalyticTargetMarginal P_tot xCat aTar xTar =
      ∑ aCat : ∀ k, CatalystOutput n A k,
        P_tot (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k)) := by rfl

/-- Catalyst marginal `P'_c` (`Section 5`, line 380) at fixed target input `xTar`. -/
def catalyticCatalystMarginal {K n : ℕ} {X A : Fin K → Type*} [∀ k, Fintype (A k)]
    (P_tot : Behaviour (CatalyticTotalInput n X) (CatalyticTotalOutput n A))
    (xTar : ∀ k, X k) : Behaviour (CatalystInput n X) (CatalystOutput n A) :=
  fun aCat xCat ↦ ∑ aTar : ∀ k, A k, P_tot (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k))

/-- Definitional unfolding of `catalyticCatalystMarginal`. -/
theorem catalyticCatalystMarginal_def {K n : ℕ} {X A : Fin K → Type*} [∀ k, Fintype (A k)]
    (P_tot : Behaviour (CatalyticTotalInput n X) (CatalyticTotalOutput n A))
    (xTar : ∀ k, X k) (aCat : ∀ k, CatalystOutput n A k) (xCat : ∀ k, CatalystInput n X k) :
    catalyticCatalystMarginal P_tot xTar aCat xCat =
      ∑ aTar : ∀ k, A k, P_tot (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k)) := by rfl

private lemma isBehaviour_catalystComponent {K : ℕ} {X A : Fin K → Type*} [∀ k, Fintype (A k)]
    (n : ℕ) {P PStar : Behaviour X A} (hP : IsBehaviour P) (hPStar : IsBehaviour PStar)
    (i : Fin n) : IsBehaviour (catalystComponent n P PStar i) := by
  classical
  rw [isBehaviour_iff]
  refine ⟨fun a x ↦ mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦ by
      split_ifs <;> [exact hP.nonneg _ _; exact hPStar.nonneg _ _])
      (by split_ifs <;> norm_num), fun x ↦ ?_⟩
  rw [← Equiv.sum_comp (piProdEquiv _ _).symm, Fintype.sum_prod_type]
  have hrew : ∀ a₁ a₂,
      catalystComponent n P PStar i ((piProdEquiv _ _).symm (a₁, a₂)) x =
      (∏ ℓ : Fin (n - 1), (if ℓ.1 < i.1 then P else PStar) (fun k ↦ a₁ k ℓ) (fun k ↦ x k ℓ)) *
        (if a₂ = fun _ ↦ i then (1 : ℝ) else 0) := fun a₁ a₂ ↦ by
    rw [catalystComponent_def]; congr 1; exact ite_iff_ite_val ⟨funext, fun h k ↦ congrFun h k⟩ _
  simp_rw [hrew, ← Finset.mul_sum]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_one]
  let flip : (∀ k, Fin (n - 1) → A k) ≃ (Fin (n - 1) → ∀ k, A k) :=
    ⟨fun a ℓ k ↦ a k ℓ, fun b k ℓ ↦ b ℓ k, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp flip.symm]; dsimp only [flip, Equiv.coe_fn_symm_mk]
  rw [← Fintype.prod_sum (fun ℓ (b : ∀ k, A k) ↦
    (if ℓ.1 < i.1 then P else PStar) b (fun k ↦ x k ℓ))]
  exact Finset.prod_eq_one fun ℓ _ ↦ by
    split_ifs <;> [exact hP.sum_eq_one _; exact hPStar.sum_eq_one _]

/-- The catalyst marginal of `catalyticTotal` exactly recovers
`catalystBox n P (detBehaviour fStar)` (`P'_c = P_c`, `Appendix D` line 816). -/
theorem catalyticCatalystMarginal_eq {K n : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (hn : 0 < n) {P : Behaviour X A}
    (hP : IsNonSignalling P) (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A)
    (xTar : ∀ k, X k) :
    catalyticCatalystMarginal (catalyticTotal n hn P fStar W) xTar =
      catalystBox n P (detBehaviour fStar) := by
  ext aCat xCat; rw [catalyticCatalystMarginal_def, catalystBox_def]
  simp_rw [catalyticTotal_eq hn P fStar W]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp_rw [← Finset.sum_mul]
  have htail : (∑ aTar : ∀ k, A k, ∑ j : Fin n, if j.1 = 0 then 0 else
      detBehaviour fStar aTar xTar *
        catalystComponent n P (detBehaviour fStar) j aCat xCat) =
      ∑ j : Fin n, if j.1 = 0 then 0 else
        catalystComponent n P (detBehaviour fStar) j aCat xCat := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;>
      [simp; rw [← Finset.sum_mul, (detBehaviour_isBehaviour fStar).sum_eq_one, one_mul]]
  rw [(W.isBehaviour fun _ ↦ hP).sum_eq_one xTar, one_mul, htail]; congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ catalystComponent n P (detBehaviour fStar) j aCat xCat)
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  simp only [↓reduceIte, zero_add]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [show j.1 ≠ 0 from fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)]

/-- The target marginal of `catalyticTotal` is `(1/n) W[P,...,P] + ((n-1)/n) P_*`
(`Appendix D`, line 819). -/
theorem catalyticTargetMarginal_eq {K n : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (hn : 0 < n) {P : Behaviour X A}
    (hP : IsBehaviour P) (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A)
    (xCat : ∀ k, CatalystInput n X k) :
    catalyticTargetMarginal (catalyticTotal n hn P fStar W) xCat = fun aTar xTar ↦
      (1 / (n : ℝ)) * W.apply (fun _ ↦ P) aTar xTar +
      (((n : ℝ) - 1) / (n : ℝ)) * detBehaviour fStar aTar xTar := by
  ext aTar xTar; rw [catalyticTargetMarginal_def]
  simp_rw [catalyticTotal_eq hn P fStar W]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hCsum : ∀ j : Fin n, (∑ aCat : ∀ k, CatalystOutput n A k,
        catalystComponent n P (detBehaviour fStar) j aCat xCat) = 1 := fun j ↦
    (isBehaviour_catalystComponent n hP (detBehaviour_isBehaviour fStar) j).sum_eq_one xCat
  rw [hCsum ⟨0, hn⟩, mul_one]
  have htail : (∑ aCat : ∀ k, CatalystOutput n A k, ∑ j : Fin n, if j.1 = 0 then 0 else
      detBehaviour fStar aTar xTar *
        catalystComponent n P (detBehaviour fStar) j aCat xCat) =
      ((n : ℝ) - 1) * detBehaviour fStar aTar xTar := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ j : Fin n, (∑ aCat, if j.1 = 0 then (0 : ℝ) else
        detBehaviour fStar aTar xTar *
          catalystComponent n P (detBehaviour fStar) j aCat xCat) =
        if j.1 = 0 then 0 else detBehaviour fStar aTar xTar from fun j ↦ by
      split_ifs <;> [simp; rw [← Finset.mul_sum, hCsum j, mul_one]],
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext h) (Finset.ne_of_mem_erase hj)),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [htail]; ring

/-- **Proposition 2 (Catalytic superactivation of GMNL, `Section 5` & `Appendix D`)**:
Under `2 ≤ K`, `1 ≤ n`, biseparable `P`, `∀ i < n, i ≠ 0 → ¬ IsGMNL (P^{\otimes i})`,
`W[P,...,P] = P'`, `P_* = detBehaviour fStar`, and convex-affine witness `IStar` with
`IStar ≤ 0` on `𝒩²_K`, `IStar P' > 0`, `IStar P_* = 0`: `catalystBox` is biseparable,
`P'_c = P_c`, `P'_tar = (1/n) P' + ((n-1)/n) P_*`, `IStar P'_tar = (1/n) IStar P' > 0`, and
`IsGMNL P'_tar`. -/
theorem proposition2_catalytic_superactivation {K n : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (hK : 2 ≤ K) (hn : 1 ≤ n)
    {P P' : Behaviour X A} (hP_bisep : IsBiseparableNS P)
    (hNoGMNL : ∀ i : Fin n, i.1 ≠ 0 → ¬ IsGMNL (tensorPower i.1 P))
    (fStar : ∀ k, X k → A k) (W : CausalMultiWiring n X A X A)
    (hW : W.apply (fun _ ↦ P) = P') (IStar : Behaviour X A → ℝ)
    (hI_aff : ∀ (m : ℕ) (q : Fin m → ℝ) (Q : Fin m → Behaviour X A),
      (∀ l, 0 ≤ q l) → ∑ l, q l = 1 →
      IStar (fun a x ↦ ∑ l, q l * Q l a x) = ∑ l, q l * IStar (Q l))
    (hI_bisep : ∀ Q : Behaviour X A, IsBiseparableNS Q → IStar Q ≤ 0)
    (hI_pos : 0 < IStar P') (hI_zero : IStar (detBehaviour fStar) = 0) :
    let P_c := catalystBox n P (detBehaviour fStar)
    let P_tot := catalyticTotal n hn P fStar W
    IsBiseparableNS P_c ∧
    (∀ xTar : ∀ k, X k, catalyticCatalystMarginal P_tot xTar = P_c) ∧
    (∀ xCat : ∀ k, CatalystInput n X k,
      catalyticTargetMarginal P_tot xCat = fun a x ↦
        (1 / (n : ℝ)) * P' a x + (((n : ℝ) - 1) / (n : ℝ)) * detBehaviour fStar a x) ∧
    (∀ xCat : ∀ k, CatalystInput n X k,
      IStar (catalyticTargetMarginal P_tot xCat) = (1 / (n : ℝ)) * IStar P') ∧
    (∀ xCat : ∀ k, CatalystInput n X k, 0 < IStar (catalyticTargetMarginal P_tot xCat)) ∧
    (∀ xCat : ∀ k, CatalystInput n X k, IsGMNL (catalyticTargetMarginal P_tot xCat)) := by
  have hP_ns := isNonSignalling_of_isBiseparableNS hP_bisep
  have htar : ∀ xCat, catalyticTargetMarginal (catalyticTotal n hn P fStar W) xCat =
      fun a x ↦ (1 / (n : ℝ)) * P' a x + (((n : ℝ) - 1) / (n : ℝ)) * detBehaviour fStar a x :=
    fun xCat ↦ by rw [catalyticTargetMarginal_eq hn hP_ns.isBehaviour fStar W xCat, hW]
  have hq0 : ∀ l : Fin 2, 0 ≤ ![1 / (n : ℝ), ((n : ℝ) - 1) / (n : ℝ)] l := fun l ↦ by
    fin_cases l
    · simp
    · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) (Nat.cast_nonneg n)
  have hqsum : ∑ l : Fin 2, ![1 / (n : ℝ), ((n : ℝ) - 1) / (n : ℝ)] l = 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring
  have hconv : (fun a x ↦ (1 / (n : ℝ)) * P' a x +
        (((n : ℝ) - 1) / (n : ℝ)) * detBehaviour fStar a x) =
      fun a x ↦ ∑ l : Fin 2, ![1 / (n : ℝ), ((n : ℝ) - 1) / (n : ℝ)] l *
        ![P', detBehaviour fStar] l a x := by ext a x; simp [Fin.sum_univ_two]
  have hIval : ∀ xCat, IStar (catalyticTargetMarginal (catalyticTotal n hn P fStar W) xCat) =
      (1 / (n : ℝ)) * IStar P' := fun xCat ↦ by
    rw [htar xCat, hconv, hI_aff 2 _ _ hq0 hqsum]; simp [Fin.sum_univ_two, hI_zero]
  have hIpos : ∀ xCat, 0 < IStar (catalyticTargetMarginal (catalyticTotal n hn P fStar W) xCat) :=
    fun xCat ↦ by rw [hIval xCat]; positivity
  refine ⟨isBiseparableNS_catalystBox_of_not_isGMNL hK hn hP_ns
      (isLocal_detBehaviour fStar) hNoGMNL,
    fun xTar ↦ catalyticCatalystMarginal_eq hn hP_ns fStar W xTar, htar, hIval, hIpos,
    fun xCat ↦ (isGMNL_iff _).mpr ⟨?_, fun hBisep ↦
      absurd (hI_bisep _ hBisep) (not_le_of_gt (hIpos xCat))⟩⟩
  rw [htar xCat, hconv]
  exact isNonSignalling_convexComb _ _ hq0 hqsum fun l ↦ by
    fin_cases l <;>
      [exact hW ▸ W.isNonSignalling fun _ ↦ hP_ns; exact isNonSignalling_detBehaviour fStar]

end CatalyticProtocol

end Papers.arxiv_2609_07380
