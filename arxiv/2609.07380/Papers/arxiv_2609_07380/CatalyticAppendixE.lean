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

public import Papers.arxiv_2609_07380.CatalyticActivation

import Mathlib.Tactic.Ring

/-!
# Appendix E Explicit 2-Box Boolean-Register Catalytic Wiring

Formalization of `Appendix E` (`\label{app:new_wiring}`, lines 828–903) in Bora Ulu, Mirjam
Weilenmann, and Nicolas Brunner, *Multi-copy and Catalytic Superactivation of Genuine Multipartite
Nonlocality* (`arXiv:2609.07380v1`):

1. **2-copy catalyst box (`appECatalystBox`, lines 833–836)**:
   `P_c = (1/2) P · δ_{1, ã} + (1/2) P_0 · δ_{0, ã}`, preserving `𝒩𝒮_K`, `𝒩²_K`, and `𝒬_K`.
2. **Explicit 2-box `OrderedWiring` (`appECatalyticIteWiring`, `appECatalyticWiring`, lines
   858–889)**:
   Uses `PartyWiring.secondThenFirst` (querying the catalyst box first to read the classical bit
   `ã_k : Fin 2` and then querying the target box with adaptive input), preserving `𝒩𝒮_K`.
3. **Catalyst recovery and target marginal activation (`appECatalyticWiring_catalystMarginal_eq`,
   `appECatalyticWiring_targetMarginal_eq`, lines 894–901)**:
   Recovers `P'_c = P_c` and yields `P'_tar = (1/2) (mulOrderedWiring.apply P P) + (1/2) P_0`.

## Main declarations

- `Papers.arxiv_2609_07380.appECatalystBox`,
  `Papers.arxiv_2609_07380.isNonSignalling_appECatalystBox`,
  `Papers.arxiv_2609_07380.isBiseparableNS_appECatalystBox`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_appECatalystBox`.
- `Papers.arxiv_2609_07380.appECatalyticIteWiring`,
  `Papers.arxiv_2609_07380.appECatalyticWiring`,
  `Papers.arxiv_2609_07380.appECatalyticWiring_eq_ite`,
  `Papers.arxiv_2609_07380.isNonSignalling_appECatalyticWiring`,
  `Papers.arxiv_2609_07380.appECatalyticWiring_apply_appECatalystBox`,
  `Papers.arxiv_2609_07380.appECatalyticWiring_catalystMarginal_eq`,
  `Papers.arxiv_2609_07380.appECatalyticWiring_targetMarginal_eq`.

## Source correspondence

- `paper__.tex`, Appendix E (`\label{app:new_wiring}`, lines
  828–903).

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

private def finOneEquiv (α : Type*) : (Fin 1 → α) ≃ α :=
  ⟨fun f ↦ f 0, fun x _ ↦ x, fun f ↦ funext fun s ↦ by fin_cases s; rfl, fun _ ↦ rfl⟩

private def finTwoEquiv (α : Type*) : α × α ≃ (Fin 2 → α) :=
  ⟨fun p ↦ ![p.1, p.2], fun a ↦ (a 0, a 1), fun ⟨_, _⟩ ↦ rfl,
    fun a ↦ funext fun s ↦ by fin_cases s <;> rfl⟩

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
        (fun (k : {k // k ∉ α l}) ↦ eA k.1) (hNS l).2⟩,
    by ext a' x'; simp [hQeq, bipartitionProd_def]⟩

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

/-! ### 1. Appendix E explicit 2-box `OrderedWiring` (`appECatalyticWiring`, lines 828–903) -/

section AppendixE

/-- 2-copy (`n = 2`) catalyst box `P_c` (`Appendix E`, lines 833–836) with local catalyst input
`X k`, catalyst output `A k × Fin 2` (`(a^c_k, ã_k)`), and deterministic `P_0` outputting `1`. -/
def appECatalystBox {K : ℕ} {X A : Fin K → Type*}
    [∀ k, DecidableEq (A k)] [∀ k, One (A k)] (P : Behaviour X A) :
    Behaviour X (fun k ↦ A k × Fin 2) :=
  fun ac x ↦
    (1 / 2 : ℝ) * (P (fun k ↦ (ac k).1) x * (if ∀ k, (ac k).2 = 1 then 1 else 0)) +
    (1 / 2 : ℝ) * (detBehaviour (fun _ _ ↦ (1 : A _)) (fun k ↦ (ac k).1) x *
      (if ∀ k, (ac k).2 = 0 then 1 else 0))

/-- Definitional unfolding of `appECatalystBox`. -/
theorem appECatalystBox_def {K : ℕ} {X A : Fin K → Type*}
    [∀ k, DecidableEq (A k)] [∀ k, One (A k)] (P : Behaviour X A)
    (ac : ∀ k, A k × Fin 2) (x : ∀ k, X k) :
    appECatalystBox P ac x =
      (1 / 2 : ℝ) * (P (fun k ↦ (ac k).1) x * (if ∀ k, (ac k).2 = 1 then 1 else 0)) +
      (1 / 2 : ℝ) * (detBehaviour (fun _ _ ↦ (1 : A _)) (fun k ↦ (ac k).1) x *
        (if ∀ k, (ac k).2 = 0 then 1 else 0)) := by rfl

private def appEInputEquiv (X : Type*) : X ≃ (Fin (2 - 1) → X) :=
  (finOneEquiv X).symm

private def appEOutputEquiv (A : Type*) : A × Fin 2 ≃ (Fin (2 - 1) → A) × Fin 2 :=
  Equiv.prodCongr (finOneEquiv A).symm (Equiv.refl (Fin 2))

/-- `appECatalystBox P` agrees with `catalystBox 2 P (detBehaviour (fun _ _ ↦ 1))`. -/
theorem appECatalystBox_eq_catalystBox {K : ℕ} {X A : Fin K → Type*}
    [∀ k, DecidableEq (A k)] [∀ k, One (A k)] (P : Behaviour X A)
    (ac : ∀ k, A k × Fin 2) (x : ∀ k, X k) :
    appECatalystBox P ac x = catalystBox 2 P (detBehaviour (fun _ _ ↦ (1 : A _)))
      (fun k ↦ (fun _ ↦ (ac k).1, (ac k).2)) (fun k _ ↦ x k) := by
  rw [appECatalystBox_def, catalystBox_def]
  simp only [Nat.cast_ofNat, Fin.sum_univ_two, catalystComponent_def, Fin.val_zero, Fin.val_one]
  change _ = (1 / 2 : ℝ) *
      ((∏ ℓ : Fin 1, (if ℓ.1 < 0 then P else detBehaviour fun _ _ ↦ (1 : A _))
        (fun k ↦ (ac k).1) fun k ↦ x k) * (if ∀ k, (ac k).2 = 0 then 1 else 0) +
       (∏ ℓ : Fin 1, (if ℓ.1 < 1 then P else detBehaviour fun _ _ ↦ (1 : A _))
        (fun k ↦ (ac k).1) fun k ↦ x k) * (if ∀ k, (ac k).2 = 1 then 1 else 0))
  simp only [Fin.prod_univ_one, Fin.val_zero, Nat.lt_irrefl, zero_lt_one, ↓reduceIte]; ring

private lemma appECatalystBox_comp_equiv {K : ℕ} {X A : Fin K → Type*}
    [∀ k, DecidableEq (A k)] [∀ k, One (A k)] (P : Behaviour X A) :
    appECatalystBox P = fun ac x ↦ catalystBox 2 P (detBehaviour (fun _ _ ↦ (1 : A _)))
      (fun k ↦ appEOutputEquiv (A k) (ac k)) (fun k ↦ appEInputEquiv (X k) (x k)) :=
  funext fun ac ↦ funext fun x ↦ appECatalystBox_eq_catalystBox P ac x

/-- `appECatalystBox P` is non-signalling (`𝒩𝒮_K`) whenever `P` is. -/
theorem isNonSignalling_appECatalystBox {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, One (A k)]
    {P : Behaviour X A} (hP : IsNonSignalling P) : IsNonSignalling (appECatalystBox P) := by
  rw [appECatalystBox_comp_equiv]
  exact isNonSignalling_comp_equiv (fun k ↦ appEInputEquiv (X k))
    (fun k ↦ appEOutputEquiv (A k))
    (isNonSignalling_catalystBox (by decide) hP (isNonSignalling_detBehaviour _))

/-- `appECatalystBox P` is biseparable (`𝒩²_K`) when `2 ≤ K` and `P` is biseparable. -/
theorem isBiseparableNS_appECatalystBox {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, One (A k)]
    (hK : 2 ≤ K) {P : Behaviour X A} (hP : IsBiseparableNS P) :
    IsBiseparableNS (appECatalystBox P) := by
  rw [appECatalystBox_comp_equiv]
  refine isBiseparableNS_comp_equiv (fun k ↦ appEInputEquiv (X k))
    (fun k ↦ appEOutputEquiv (A k))
    (isBiseparableNS_catalystBox (by decide) (isLocal_detBehaviour _) fun i ↦ ?_)
  fin_cases i
  · exact isBiseparableNS_tensorPower_zero hK P
  · exact isBiseparableNS_tensorPower_one hP

/-- `appECatalystBox P` is quantum-realizable (`𝒬_K`) whenever `P` is. -/
theorem isQuantumBehaviour_appECatalystBox.{u} {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, One (A k)]
    {P : Behaviour X A} (hP : IsQuantumBehaviour.{u} P) :
    IsQuantumBehaviour.{u} (appECatalystBox P) := by
  rw [appECatalystBox_comp_equiv]
  exact isQuantumBehaviour_comp_equiv.{u} (fun k ↦ appEInputEquiv (X k))
    (fun k ↦ appEOutputEquiv (A k))
    (isQuantumBehaviour_catalystBox.{u} (by decide) hP (isQuantumBehaviour_detBehaviour.{u} _))

/-- Explicit `OrderedWiring` for Appendix E (`lines 858–889`) using `PartyWiring.secondThenFirst`
on arbitrary commutative-monoid output alphabets `[∀ k, CommMonoid (A k)]`. -/
def appECatalyticIteWiring {K : ℕ} (X A : Fin K → Type*) [∀ k, CommMonoid (A k)] :
    OrderedWiring X A X (fun k ↦ A k × Fin 2) (fun k ↦ X k × X k)
      (fun k ↦ A k × (A k × Fin 2)) where
  party _ := .secondThenFirst (fun x ↦ x.1) (fun x ac ↦ if ac.2 = 0 then x.2 else x.1)
    (fun _ ac a ↦ (if ac.2 = 0 then ac.1 else a * ac.1, (if ac.2 = 0 then a else 1, ac.2 + 1)))

/-- Literal Appendix E `OrderedWiring` (`lines 858–889`) using `PartyWiring.secondThenFirst` and
the `Fin 2`-algebraic table formulas. -/
def appECatalyticWiring {K : ℕ} (X A : Fin K → Type*)
    [∀ k, AddCommMonoid (X k)] [∀ k, SMul (Fin 2) (X k)]
    [∀ k, CommMonoid (A k)] [∀ k, AddCommMonoid (A k)] [∀ k, SMul (Fin 2) (A k)] :
    OrderedWiring X A X (fun k ↦ A k × Fin 2) (fun k ↦ X k × X k)
      (fun k ↦ A k × (A k × Fin 2)) where
  party _ := .secondThenFirst (fun x ↦ x.1) (fun x ac ↦ (ac.2 + 1) • x.2 + ac.2 • x.1)
    (fun _ ac a ↦ ((ac.2 + 1) • ac.1 + ac.2 • (a * ac.1), ((ac.2 + 1) • a + ac.2 • 1, ac.2 + 1)))

/-- `appECatalyticWiring` equals `appECatalyticIteWiring` whenever `0 • u = 0` and `1 • u = u`. -/
theorem appECatalyticWiring_eq_ite {K : ℕ} (X A : Fin K → Type*)
    [∀ k, AddCommMonoid (X k)] [∀ k, SMul (Fin 2) (X k)]
    [∀ k, CommMonoid (A k)] [∀ k, AddCommMonoid (A k)] [∀ k, SMul (Fin 2) (A k)]
    (hx0 : ∀ k (u : X k), (0 : Fin 2) • u = 0) (hx1 : ∀ k (u : X k), (1 : Fin 2) • u = u)
    (ha0 : ∀ k (u : A k), (0 : Fin 2) • u = 0) (ha1 : ∀ k (u : A k), (1 : Fin 2) • u = u) :
    appECatalyticWiring X A = appECatalyticIteWiring X A := by
  refine congrArg OrderedWiring.mk (funext fun k ↦ ?_)
  change PartyWiring.secondThenFirst _ _ _ = PartyWiring.secondThenFirst _ _ _; congr 1
  · funext x ac
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) ac.2 with hb | hb <;> simp [hb, hx0, hx1]
  · funext x ac a
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) ac.2 with hb | hb <;> simp [hb, ha0, ha1]

/-- `appECatalyticIteWiring` preserves `IsNonSignalling` when applied to `P` and
`appECatalystBox P`. -/
theorem isNonSignalling_appECatalyticIteWiring {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, CommMonoid (A k)]
    {P : Behaviour X A} (hP : IsNonSignalling P) :
    IsNonSignalling ((appECatalyticIteWiring X A).apply P (appECatalystBox P)) := by
  let _ : ∀ k, Nonempty (A k) := fun _ ↦ ⟨1⟩
  exact (appECatalyticIteWiring X A).isNonSignalling hP (isNonSignalling_appECatalystBox hP)

/-- `appECatalyticWiring` preserves `IsNonSignalling` when applied to `P` and
`appECatalystBox P`. -/
theorem isNonSignalling_appECatalyticWiring {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, AddCommMonoid (X k)] [∀ k, SMul (Fin 2) (X k)]
    [∀ k, CommMonoid (A k)] [∀ k, AddCommMonoid (A k)] [∀ k, SMul (Fin 2) (A k)]
    (hx0 : ∀ k (u : X k), (0 : Fin 2) • u = 0) (hx1 : ∀ k (u : X k), (1 : Fin 2) • u = u)
    (ha0 : ∀ k (u : A k), (0 : Fin 2) • u = 0) (ha1 : ∀ k (u : A k), (1 : Fin 2) • u = u)
    {P : Behaviour X A} (hP : IsNonSignalling P) :
    IsNonSignalling ((appECatalyticWiring X A).apply P (appECatalystBox P)) := by
  rw [appECatalyticWiring_eq_ite X A hx0 hx1 ha0 ha1]
  exact isNonSignalling_appECatalyticIteWiring hP

private lemma mulOrderedWiring_apply_eq {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, CommMonoid (A k)]
    (P : Behaviour X A) (a : ∀ k, A k) (x : ∀ k, X k) :
    (mulOrderedWiring X A).apply P P a x = ∑ a₁ : ∀ k, A k, ∑ a₂ : ∀ k, A k,
      if a = fun k ↦ a₁ k * a₂ k then P a₁ x * P a₂ x else 0 := by
  have h1 : multiCopyAndWiring 1 (fun _ : Fin 1 ↦ P) = P := by
    ext b y; rw [multiCopyAndWiring_def, ← Equiv.sum_comp (finOneEquiv _).symm]; simp [finOneEquiv]
  have h2 : (mulOrderedWiring X A).apply P P = multiCopyAndWiring 2 (fun _ : Fin 2 ↦ P) := by
    simpa [h1] using (multiCopyAndWiring_succ 1 (fun _ : Fin 2 ↦ P)).symm
  rw [h2, multiCopyAndWiring_def, ← Equiv.sum_comp (finTwoEquiv _), Fintype.sum_prod_type]
  simp [finTwoEquiv, Fin.prod_univ_two]

/-- Exact output distribution of `appECatalyticIteWiring.apply P (appECatalystBox P)`
(`Appendix E`, lines 893–897). -/
theorem appECatalyticIteWiring_apply_appECatalystBox {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, CommMonoid (A k)]
    (P : Behaviour X A) (aOut : ∀ k, A k × (A k × Fin 2)) (xOut : ∀ k, X k × X k) :
    (appECatalyticIteWiring X A).apply P (appECatalystBox P) aOut xOut =
      (1 / 2 : ℝ) * ((mulOrderedWiring X A).apply P P (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        detBehaviour (fun _ _ ↦ (1 : A _)) (fun k ↦ (aOut k).2.1) (fun k ↦ (xOut k).2) *
        (if ∀ k, (aOut k).2.2 = 0 then 1 else 0)) +
      (1 / 2 : ℝ) * (detBehaviour (fun _ _ ↦ (1 : A _))
          (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        P (fun k ↦ (aOut k).2.1) (fun k ↦ (xOut k).2) *
        (if ∀ k, (aOut k).2.2 = 1 then 1 else 0)) := by
  classical
  let C₁ : Behaviour X (fun k ↦ A k × Fin 2) :=
    fun ac x ↦ P (fun k ↦ (ac k).1) x * (if ∀ k, (ac k).2 = 1 then 1 else 0)
  let C₀ : Behaviour X (fun k ↦ A k × Fin 2) :=
    fun ac x ↦ detBehaviour (fun _ _ ↦ (1 : A _)) (fun k ↦ (ac k).1) x *
      (if ∀ k, (ac k).2 = 0 then 1 else 0)
  rw [show appECatalystBox P = fun ac x ↦ ∑ l : Fin 2, (1 / 2 : ℝ) * (![C₁, C₀] l) ac x from by
      ext ac x; rw [appECatalystBox_def, Fin.sum_univ_two]; rfl,
    OrderedWiring.apply_linear_right]; dsimp only; rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hbox2 : ∀ a₁ : ∀ k, A k, (appECatalyticIteWiring X A).box2Input xOut a₁ =
      fun k ↦ (xOut k).1 := fun _ ↦ funext fun k ↦ by simp [appECatalyticIteWiring]
  have hterm1 : (appECatalyticIteWiring X A).apply P C₁ aOut xOut =
      (mulOrderedWiring X A).apply P P (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        detBehaviour (fun _ _ ↦ (1 : A _)) (fun k ↦ (aOut k).2.1) (fun k ↦ (xOut k).2) *
        (if ∀ k, (aOut k).2.2 = 0 then 1 else 0) := by
    rw [OrderedWiring.apply_def, mulOrderedWiring_apply_eq]; simp_rw [hbox2]
    have hsplit : ∀ a₁ : ∀ k, A k, (∑ ac : ∀ k, A k × Fin 2,
          if aOut = (appECatalyticIteWiring X A).finalOutput xOut a₁ ac then
            P a₁ ((appECatalyticIteWiring X A).box1Input xOut ac) * C₁ ac (fun k ↦ (xOut k).1)
          else 0) =
        ∑ ac₁ : ∀ k, A k, if aOut = (fun k ↦ (a₁ k * ac₁ k, (1, 0))) then
          P a₁ (fun k ↦ (xOut k).1) * P ac₁ (fun k ↦ (xOut k).1) else 0 := fun a₁ ↦ by
      rw [← Equiv.sum_comp (piProdEquiv _ _).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ac₁ _ ↦ ?_; dsimp only [piProdEquiv, Equiv.coe_fn_symm_mk]
      rw [univ_sum_eq_single (fun _ ↦ (1 : Fin 2)) _ fun ac₂ hne ↦ by
        simp only [C₁, ite_eq_right_iff.mpr (fun h ↦ absurd (funext h) hne), mul_zero, ite_self]]
      simp [C₁, show (appECatalyticIteWiring X A).box1Input xOut (fun k ↦ (ac₁ k, (1 : Fin 2))) =
          fun k ↦ (xOut k).1 from funext fun k ↦ by simp [appECatalyticIteWiring],
        show (appECatalyticIteWiring X A).finalOutput xOut a₁ (fun k ↦ (ac₁ k, (1 : Fin 2))) =
          fun k ↦ (a₁ k * ac₁ k, ((1 : A k), (0 : Fin 2))) from
          funext fun k ↦ by simp [appECatalyticIteWiring]]
    simp_rw [hsplit]
    by_cases hrest : (fun k ↦ (aOut k).2.1) = (fun _ ↦ 1) ∧ ∀ k, (aOut k).2.2 = 0
    · obtain ⟨h21, h22⟩ := hrest
      simp only [detBehaviour_def, h21, h22, implies_true, ↓reduceIte, mul_one]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun ac₁ _ ↦ ?_
      exact ite_iff_ite_val ⟨fun h ↦ funext fun k ↦ congrArg Prod.fst (congrFun h k),
        fun h ↦ funext fun k ↦ Prod.ext (congrFun h k) (Prod.ext (congrFun h21 k) (h22 k))⟩ _
    · rw [Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun ac₁ _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨funext fun k ↦ congrArg (fun u ↦ u.2.1)
            (congrFun h k), fun k ↦ congrArg (fun u ↦ u.2.2) (congrFun h k)⟩ hrest,
          detBehaviour_def]
      by_cases h21 : (fun k ↦ (aOut k).2.1) = (fun _ ↦ 1)
      · simp [h21, show ¬ ∀ k, (aOut k).2.2 = 0 from fun h ↦ hrest ⟨h21, h⟩]
      · simp [h21]
  have hterm0 : (appECatalyticIteWiring X A).apply P C₀ aOut xOut =
      detBehaviour (fun _ _ ↦ (1 : A _)) (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        P (fun k ↦ (aOut k).2.1) (fun k ↦ (xOut k).2) *
        (if ∀ k, (aOut k).2.2 = 1 then 1 else 0) := by
    rw [OrderedWiring.apply_def]; simp_rw [hbox2]
    have hsplit : ∀ a₁ : ∀ k, A k, (∑ ac : ∀ k, A k × Fin 2,
          if aOut = (appECatalyticIteWiring X A).finalOutput xOut a₁ ac then
            P a₁ ((appECatalyticIteWiring X A).box1Input xOut ac) * C₀ ac (fun k ↦ (xOut k).1)
          else 0) =
        if aOut = (fun k ↦ (1, (a₁ k, 1))) then P a₁ (fun k ↦ (xOut k).2) else 0 := fun a₁ ↦ by
      rw [univ_sum_eq_single (fun _ ↦ ((1 : A _), (0 : Fin 2))) _ fun ac hne ↦ by
        have hnot : ¬ ((fun k ↦ (ac k).1) = (fun _ ↦ 1) ∧ ∀ k, (ac k).2 = 0) :=
          fun ⟨h1, h2⟩ ↦ hne (funext fun k ↦ Prod.ext (congrFun h1 k) (h2 k))
        simp only [C₀, detBehaviour_def, ← ite_and_mul]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero, ite_self]]
      simp [C₀, detBehaviour_def,
        show (appECatalyticIteWiring X A).box1Input xOut (fun _ ↦ ((1 : A _), (0 : Fin 2))) =
          fun k ↦ (xOut k).2 from funext fun k ↦ by simp [appECatalyticIteWiring],
        show (appECatalyticIteWiring X A).finalOutput xOut a₁ (fun _ ↦ ((1 : A _), (0 : Fin 2))) =
          fun k ↦ ((1 : A k), (a₁ k, (1 : Fin 2))) from
          funext fun k ↦ by simp [appECatalyticIteWiring]]
    simp_rw [hsplit]
    by_cases hrest : (fun k ↦ (aOut k).1) = (fun _ ↦ 1) ∧ ∀ k, (aOut k).2.2 = 1
    · obtain ⟨h1, h22⟩ := hrest
      simp only [detBehaviour_def, h1, h22, implies_true, ↓reduceIte, one_mul, mul_one]
      exact univ_sum_ite_eq (fun k ↦ (aOut k).2.1) _
        (funext fun k ↦ Prod.ext (congrFun h1 k) (Prod.ext rfl (h22 k)))
        fun _ h ↦ funext fun k ↦ (congrArg (fun u ↦ u.2.1) (congrFun h k)).symm
    · rw [Finset.sum_eq_zero fun a₁ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd
          ⟨funext fun k ↦ congrArg Prod.fst (congrFun h k),
           fun k ↦ congrArg (fun u ↦ u.2.2) (congrFun h k)⟩ hrest, detBehaviour_def]
      by_cases h1 : (fun k ↦ (aOut k).1) = (fun _ ↦ 1)
      · simp [h1, show ¬ ∀ k, (aOut k).2.2 = 1 from fun h ↦ hrest ⟨h1, h⟩]
      · simp [h1]
  rw [hterm1, hterm0]

/-- Exact output distribution of `appECatalyticWiring.apply P (appECatalystBox P)`. -/
theorem appECatalyticWiring_apply_appECatalystBox {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, AddCommMonoid (X k)] [∀ k, SMul (Fin 2) (X k)]
    [∀ k, CommMonoid (A k)] [∀ k, AddCommMonoid (A k)] [∀ k, SMul (Fin 2) (A k)]
    (hx0 : ∀ k (u : X k), (0 : Fin 2) • u = 0) (hx1 : ∀ k (u : X k), (1 : Fin 2) • u = u)
    (ha0 : ∀ k (u : A k), (0 : Fin 2) • u = 0) (ha1 : ∀ k (u : A k), (1 : Fin 2) • u = u)
    (P : Behaviour X A) (aOut : ∀ k, A k × (A k × Fin 2)) (xOut : ∀ k, X k × X k) :
    (appECatalyticWiring X A).apply P (appECatalystBox P) aOut xOut =
      (1 / 2 : ℝ) * ((mulOrderedWiring X A).apply P P (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        detBehaviour (fun _ _ ↦ (1 : A _)) (fun k ↦ (aOut k).2.1) (fun k ↦ (xOut k).2) *
        (if ∀ k, (aOut k).2.2 = 0 then 1 else 0)) +
      (1 / 2 : ℝ) * (detBehaviour (fun _ _ ↦ (1 : A _))
          (fun k ↦ (aOut k).1) (fun k ↦ (xOut k).1) *
        P (fun k ↦ (aOut k).2.1) (fun k ↦ (xOut k).2) *
        (if ∀ k, (aOut k).2.2 = 1 then 1 else 0)) := by
  rw [appECatalyticWiring_eq_ite X A hx0 hx1 ha0 ha1]
  exact appECatalyticIteWiring_apply_appECatalystBox P aOut xOut

/-- Catalyst marginal recovery `P'_c = P_c` for `appECatalyticIteWiring` (`Appendix E`,
lines 894–898). -/
theorem appECatalyticIteWiring_catalystMarginal_eq {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, CommMonoid (A k)]
    {P : Behaviour X A} (hP : IsNonSignalling P) (xTar : ∀ k, X k) :
    (fun (aCat : ∀ k, A k × Fin 2) (xCat : ∀ k, X k) ↦ ∑ aTar : ∀ k, A k,
      (appECatalyticIteWiring X A).apply P (appECatalystBox P)
        (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k))) = appECatalystBox P := by
  ext aCat xCat; simp_rw [appECatalyticIteWiring_apply_appECatalystBox]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  let _ : ∀ k, Nonempty (A k) := fun _ ↦ ⟨1⟩
  rw [← Finset.sum_mul Finset.univ _ (if ∀ k, (aCat k).2 = 0 then 1 else 0),
    ← Finset.sum_mul Finset.univ _ (detBehaviour (fun _ _ ↦ (1 : A _)) _ _),
    ((mulOrderedWiring X A).isBehaviour hP hP).sum_eq_one xTar, one_mul,
    ← Finset.sum_mul Finset.univ _ (if ∀ k, (aCat k).2 = 1 then 1 else 0),
    ← Finset.sum_mul Finset.univ _ (P _ _),
    (detBehaviour_isBehaviour _).sum_eq_one xTar, one_mul, appECatalystBox_def]; ring

/-- Catalyst marginal recovery `P'_c = P_c` for `appECatalyticWiring` (`Appendix E`,
lines 894–898). -/
theorem appECatalyticWiring_catalystMarginal_eq {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, AddCommMonoid (X k)] [∀ k, SMul (Fin 2) (X k)]
    [∀ k, CommMonoid (A k)] [∀ k, AddCommMonoid (A k)] [∀ k, SMul (Fin 2) (A k)]
    (hx0 : ∀ k (u : X k), (0 : Fin 2) • u = 0) (hx1 : ∀ k (u : X k), (1 : Fin 2) • u = u)
    (ha0 : ∀ k (u : A k), (0 : Fin 2) • u = 0) (ha1 : ∀ k (u : A k), (1 : Fin 2) • u = u)
    {P : Behaviour X A} (hP : IsNonSignalling P) (xTar : ∀ k, X k) :
    (fun (aCat : ∀ k, A k × Fin 2) (xCat : ∀ k, X k) ↦ ∑ aTar : ∀ k, A k,
      (appECatalyticWiring X A).apply P (appECatalystBox P)
        (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k))) = appECatalystBox P := by
  rw [appECatalyticWiring_eq_ite X A hx0 hx1 ha0 ha1]
  exact appECatalyticIteWiring_catalystMarginal_eq hP xTar

private lemma appECatalytic_regSum {K : ℕ} {A : Fin K → Type*} [∀ k, Fintype (A k)]
    (r : Fin 2) (f : (∀ k, A k) → ℝ) :
    (∑ aCat : ∀ k, A k × Fin 2, f (fun k ↦ (aCat k).1) *
      if ∀ k, (aCat k).2 = r then (1 : ℝ) else 0) = ∑ x : ∀ k, A k, f x := by
  rw [← Equiv.sum_comp (piProdEquiv _ _).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [univ_sum_eq_single (fun _ ↦ r) _ fun y hy ↦ by
    have hnot : ¬ ∀ k, ((piProdEquiv A (fun _ ↦ Fin 2)).symm (x, y) k).2 = r :=
      fun h ↦ hy (funext h)
    simp [hnot]]
  simp [piProdEquiv]

/-- Target marginal formula `P'_tar = (1/2) (mulOrderedWiring.apply P P) + (1/2) P_0` for
`appECatalyticIteWiring` (`Appendix E`, lines 899–901). -/
theorem appECatalyticIteWiring_targetMarginal_eq {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, CommMonoid (A k)]
    {P : Behaviour X A} (hP : IsBehaviour P) (xCat : ∀ k, X k) :
    (fun (aTar : ∀ k, A k) (xTar : ∀ k, X k) ↦ ∑ aCat : ∀ k, A k × Fin 2,
      (appECatalyticIteWiring X A).apply P (appECatalystBox P)
        (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k))) =
      fun aTar xTar ↦
        (1 / 2 : ℝ) * (mulOrderedWiring X A).apply P P aTar xTar +
        (1 / 2 : ℝ) * detBehaviour (fun _ _ ↦ (1 : A _)) aTar xTar := by
  ext aTar xTar; simp_rw [appECatalyticIteWiring_apply_appECatalystBox]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    appECatalytic_regSum 0 fun x ↦ (mulOrderedWiring X A).apply P P aTar xTar *
      detBehaviour (fun _ _ ↦ (1 : A _)) x xCat,
    appECatalytic_regSum 1 fun x ↦ detBehaviour (fun _ _ ↦ (1 : A _)) aTar xTar * P x xCat,
    ← Finset.mul_sum, (detBehaviour_isBehaviour _).sum_eq_one, mul_one,
    ← Finset.mul_sum, hP.sum_eq_one, mul_one]

/-- Target marginal formula `P'_tar = (1/2) (mulOrderedWiring.apply P P) + (1/2) P_0` for
`appECatalyticWiring` (`Appendix E`, lines 899–901). -/
theorem appECatalyticWiring_targetMarginal_eq {K : ℕ} {X A : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, AddCommMonoid (X k)] [∀ k, SMul (Fin 2) (X k)]
    [∀ k, CommMonoid (A k)] [∀ k, AddCommMonoid (A k)] [∀ k, SMul (Fin 2) (A k)]
    (hx0 : ∀ k (u : X k), (0 : Fin 2) • u = 0) (hx1 : ∀ k (u : X k), (1 : Fin 2) • u = u)
    (ha0 : ∀ k (u : A k), (0 : Fin 2) • u = 0) (ha1 : ∀ k (u : A k), (1 : Fin 2) • u = u)
    {P : Behaviour X A} (hP : IsBehaviour P) (xCat : ∀ k, X k) :
    (fun (aTar : ∀ k, A k) (xTar : ∀ k, X k) ↦ ∑ aCat : ∀ k, A k × Fin 2,
      (appECatalyticWiring X A).apply P (appECatalystBox P)
        (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k))) =
      fun aTar xTar ↦
        (1 / 2 : ℝ) * (mulOrderedWiring X A).apply P P aTar xTar +
        (1 / 2 : ℝ) * detBehaviour (fun _ _ ↦ (1 : A _)) aTar xTar := by
  rw [appECatalyticWiring_eq_ite X A hx0 hx1 ha0 ha1]
  exact appECatalyticIteWiring_targetMarginal_eq hP xCat

end AppendixE

end Papers.arxiv_2609_07380
