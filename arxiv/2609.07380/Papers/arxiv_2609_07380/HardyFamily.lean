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

public import Papers.arxiv_2609_07380.LiftedInequality
public import Papers.arxiv_2609_07380.MultiCopyWirings

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# `(K - 1)`-Separable Quantum Hardy Family and Intermediate Tensor-Power Biseparability

Formalization of the `(K - 1)`-separable quantum box family `hardyFamilyBox`
(`Section 4`, Eq. `\label{hardy_fam}`; `Appendix C`, lines 673–681) and the proof that every
tensor power with fewer than `K - 1` copies remains biseparable (`𝒩²_K`) in Bora Ulu, Mirjam
Weilenmann, and Nicolas Brunner, *Multi-copy and Catalytic Superactivation of Genuine Multipartite
Nonlocality* (`arXiv:2609.07380v1`).

## Main declarations

- `Papers.arxiv_2609_07380.hardyFamilyComponent`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_hardyFamilyComponent`,
  `Papers.arxiv_2609_07380.isNonSignalling_hardyFamilyComponent`,
  `Papers.arxiv_2609_07380.isKMinusOneSeparableNS_hardyFamilyComponent`.
- `Papers.arxiv_2609_07380.hardyFamilyBox`,
  `Papers.arxiv_2609_07380.hardyFamilyBox_eq_convexComb`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_hardyFamilyBox`,
  `Papers.arxiv_2609_07380.isKMinusOneSeparableNS_hardyFamilyBox`,
  `Papers.arxiv_2609_07380.isBiseparableNS_hardyFamilyBox`,
  `Papers.arxiv_2609_07380.isNonSignalling_hardyFamilyBox`.
- `Papers.arxiv_2609_07380.isBiseparableNS_tensorPower_hardyFamilyBox`.

## Source correspondence

- `paper__.tex`, Section 4 (`\label{hardy_fam}`, lines 322–341),
  Appendix C (lines 672–681), and Section 5 / Appendix D (`P^{\otimes i}` biseparability for
  `i < K - 1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2609_07380

/-! ### 1. `LiftedAlphabet` algebraic instances and reindexing helpers -/

instance instAddCommMonoidLiftedAlphabet (K : ℕ) (i : Fin K) :
    AddCommMonoid (LiftedAlphabet K i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (AddCommMonoid (Fin (K - 1) → Fin 2))
  | ⟨_ + 1, _⟩ => inferInstanceAs (AddCommMonoid (Fin 2))

instance instSMulFin2LiftedAlphabet (K : ℕ) (i : Fin K) :
    SMul (Fin 2) (LiftedAlphabet K i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (SMul (Fin 2) (Fin (K - 1) → Fin 2))
  | ⟨_ + 1, _⟩ => inferInstanceAs (SMul (Fin 2) (Fin 2))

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

private lemma obs_heq {ι : Type*} {X A d : ι → Type*}
    [∀ j, Fintype (A j)] [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (M : ∀ j, X j → QuantumInformation.QuantumObservable (d j) (A j))
    {j₁ j₂ : ι} (hj : j₁ = j₂) {x₁ : X j₁} {x₂ : X j₂} (hx : HEq x₁ x₂)
    {a₁ : A j₁} {a₂ : A j₂} (ha : HEq a₁ a₂) {u₁ : d j₁} {u₂ : d j₂} (hu : HEq u₁ u₂)
    {v₁ : d j₁} {v₂ : d j₂} (hv : HEq v₁ v₂) :
    M j₁ x₁ a₁ u₁ v₁ = M j₂ x₂ a₂ u₂ v₂ := by
  subst hj; subst hx; subst ha; subst hu; subst hv; rfl

private lemma isQuantumBehaviour_reindex.{u} {ι₁ ι₂ : Type*} {X₁ A₁ : ι₁ → Type*}
    {X₂ A₂ : ι₂ → Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [∀ i, Fintype (A₁ i)] [∀ j, Fintype (A₂ j)]
    (e : ι₁ ≃ ι₂) (eX : ∀ j, X₁ (e.symm j) ≃ X₂ j) (eA : ∀ j, A₁ (e.symm j) ≃ A₂ j)
    {Q : Behaviour X₂ A₂} (hQ : IsQuantumBehaviour.{u} Q) :
    IsQuantumBehaviour.{u} (fun a x ↦
      Q (fun j ↦ eA j (a (e.symm j))) (fun j ↦ eX j (x (e.symm j)))) := by
  obtain ⟨d₂, _, _, ρ₂, M₂, hρ₂, hQeq⟩ := (isQuantumBehaviour_iff.{u} Q).mp hQ
  let d₁ : ι₁ → Type u := fun i ↦ d₂ (e i)
  let eD : (∀ i, d₁ i) ≃ (∀ j, d₂ j) :=
    { toFun := fun u j ↦ (e.apply_symm_apply j) ▸ u (e.symm j)
      invFun := fun v i ↦ v (e i)
      left_inv := fun u ↦ funext fun i ↦ eq_of_heq
        ((eqRec_heq _ _).trans ((by rintro i' rfl; rfl : ∀ i' : ι₁, i' = i →
          (u i' : d₁ i') ≍ u i) _ (e.symm_apply_apply i)))
      right_inv := fun v ↦ funext fun j ↦ eq_of_heq
        ((eqRec_heq _ _).trans ((by rintro j' rfl; rfl : ∀ j' : ι₂, j' = j →
          (v j' : d₂ j') ≍ v j) _ (e.apply_symm_apply j))) }
  let ρ₁ : CStarMatrix (∀ i, d₁ i) (∀ i, d₁ i) ℂ :=
    CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm ρ₂).submatrix eD eD)
  have hρ₁_nonneg : 0 ≤ ρ₁ := CStarMatrix.nonneg_iff_posSemidef.mpr
    ((CStarMatrix.nonneg_iff_posSemidef.mp hρ₂.nonneg).submatrix eD)
  have hρ₁_tr : CStarMatrix.trace ρ₁ = 1 :=
    (Equiv.sum_comp eD (fun w ↦ CStarMatrix.ofMatrix.symm ρ₂ w w)).trans hρ₂.trace_eq_one
  let eXi (i : ι₁) : X₁ i ≃ X₂ (e i) :=
    (Equiv.cast (congrArg X₁ (e.symm_apply_apply i).symm)).trans (eX (e i))
  let eAi (i : ι₁) : A₁ i ≃ A₂ (e i) :=
    (Equiv.cast (congrArg A₁ (e.symm_apply_apply i).symm)).trans (eA (e i))
  let M₁ : ∀ i, X₁ i → QuantumInformation.QuantumObservable (d₁ i) (A₁ i) := fun i x ↦
    ⟨fun a ↦ M₂ (e i) (eXi i x) (eAi i a), fun a ↦ (M₂ (e i) (eXi i x)).nonneg (eAi i a),
      (Equiv.sum_comp (eAi i) (fun b ↦ M₂ (e i) (eXi i x) b)).trans
        (M₂ (e i) (eXi i x)).sum_eq_one⟩
  refine (isQuantumBehaviour_iff.{u} _).mpr ⟨d₁, inferInstance, inferInstance, ρ₁, M₁,
    (CStarMatrix.isDensityMatrix_iff ρ₁).mpr ⟨hρ₁_nonneg, hρ₁_tr⟩, ?_⟩
  ext a x; rw [hQeq, quantumBehaviour_def, quantumBehaviour_def]; congr 1
  have hpovm : ∀ u v : ∀ i, d₁ i, piPOVMElement M₁ a x u v = piPOVMElement M₂
      (fun j ↦ eA j (a (e.symm j))) (fun j ↦ eX j (x (e.symm j))) (eD u) (eD v) := by
    intro u v; rw [piPOVMElement_apply, piPOVMElement_apply]
    refine Fintype.prod_equiv e _ _ fun i ↦ obs_heq M₂ rfl ?_ ?_ ?_ ?_
    · change HEq (eX (e i) (cast _ (x i))) (eX (e i) (x (e.symm (e i))))
      congr 1
      exact eq_of_heq ((cast_heq _ _).trans ((by rintro i' rfl; rfl :
        ∀ i' : ι₁, i' = i → x i ≍ x i') _ (e.symm_apply_apply i)))
    · change HEq (eA (e i) (cast _ (a i))) (eA (e i) (a (e.symm (e i))))
      congr 1
      exact eq_of_heq ((cast_heq _ _).trans ((by rintro i' rfl; rfl :
        ∀ i' : ι₁, i' = i → a i ≍ a i') _ (e.symm_apply_apply i)))
    · exact ((eqRec_heq _ _).trans (by rw [e.symm_apply_apply])).symm
    · exact ((eqRec_heq _ _).trans (by rw [e.symm_apply_apply])).symm
  change (∑ u, ∑ v, CStarMatrix.ofMatrix.symm ρ₂ u v * piPOVMElement M₂
      (fun j ↦ eA j (a (e.symm j))) (fun j ↦ eX j (x (e.symm j))) v u) =
    ∑ u, ∑ v, CStarMatrix.ofMatrix.symm ρ₂ (eD u) (eD v) * piPOVMElement M₁ a x v u
  rw [← Equiv.sum_comp eD]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Equiv.sum_comp eD]; refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [hpovm v u]

/-! ### 2. Component boxes `P^{(k)}` and `(K - 1)`-separable Hardy family -/

section HardyFamily

/-- Elementary `(K - 1)`-separable component `P^{(k)}` (`Appendix C`, lines 677–680): party `0`
and party `k + 1` share `hardyBox t` on bit `k`, while all other bits `a_1^m` and outputs `a_m`
(`m ≠ k`) are deterministically `1`. -/
def hardyFamilyComponent (K : ℕ) (hK : 2 ≤ K) (t : ℝ) (k : Fin (K - 1)) :
    Behaviour (LiftedAlphabet K) (LiftedAlphabet K) :=
  fun a x ↦
    hardyBox t ![a ⟨0, by omega⟩ k, a ⟨k.1 + 1, by omega⟩]
               ![x ⟨0, by omega⟩ k, x ⟨k.1 + 1, by omega⟩] *
      ∏ m : Fin (K - 1), if m = k then (1 : ℝ) else
        (if a ⟨0, by omega⟩ m = 1 then (1 : ℝ) else 0) *
          (if a ⟨m.1 + 1, by omega⟩ = 1 then (1 : ℝ) else 0)

/-- Definitional unfolding of `hardyFamilyComponent`. -/
theorem hardyFamilyComponent_def (K : ℕ) (hK : 2 ≤ K) (t : ℝ) (k : Fin (K - 1)) :
    hardyFamilyComponent K hK t k = fun a x ↦
      hardyBox t ![a ⟨0, by omega⟩ k, a ⟨k.1 + 1, by omega⟩]
                 ![x ⟨0, by omega⟩ k, x ⟨k.1 + 1, by omega⟩] *
        ∏ m : Fin (K - 1), if m = k then (1 : ℝ) else
          (if a ⟨0, by omega⟩ m = 1 then (1 : ℝ) else 0) *
            (if a ⟨m.1 + 1, by omega⟩ = 1 then (1 : ℝ) else 0) := by rfl

/-- Closed-form conditional evaluation of `hardyFamilyComponent`. -/
@[simp] theorem hardyFamilyComponent_apply (K : ℕ) (hK : 2 ≤ K) (t : ℝ) (k : Fin (K - 1))
    (a x : ∀ i : Fin K, LiftedAlphabet K i) :
    hardyFamilyComponent K hK t k a x =
      if ∀ m : Fin (K - 1), m ≠ k →
          a ⟨0, by omega⟩ m = 1 ∧ a ⟨m.1 + 1, by omega⟩ = 1 then
        hardyBox t ![a ⟨0, by omega⟩ k, a ⟨k.1 + 1, by omega⟩]
                   ![x ⟨0, by omega⟩ k, x ⟨k.1 + 1, by omega⟩]
      else 0 := by
  rw [hardyFamilyComponent_def]; dsimp only
  split_ifs with h
  · rw [Finset.prod_eq_one (fun m _ ↦ by
      by_cases hm : m = k <;> [simp [hm]; simp [hm, (h m hm).1, (h m hm).2]]), mul_one]
  · push Not at h; obtain ⟨m₀, hm₀, hneq⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ m₀) (by
      by_cases h1 : a ⟨0, by omega⟩ m₀ = 1 <;> [simp [hm₀, h1, hneq h1]; simp [hm₀, h1]]), mul_zero]

private def pairFinset (K : ℕ) (hK : 2 ≤ K) (k : Fin (K - 1)) : Finset (Fin K) :=
  {⟨0, by omega⟩, ⟨k.1 + 1, by omega⟩}

private lemma pairFinset_card {K : ℕ} (hK : 2 ≤ K) (k : Fin (K - 1)) :
    (pairFinset K hK k).card = 2 :=
  Finset.card_pair (by simp [Fin.ext_iff])

private def pairEquiv {K : ℕ} (hK : 2 ≤ K) (k : Fin (K - 1)) :
    pairFinset K hK k ≃ Fin 2 where
  toFun i := match i.1 with | ⟨0, _⟩ => 0 | ⟨_ + 1, _⟩ => 1
  invFun j := if j = 0 then ⟨⟨0, by omega⟩, by simp [pairFinset]⟩
    else ⟨⟨k.1 + 1, by omega⟩, by simp [pairFinset]⟩
  left_inv i := by
    rcases i with ⟨⟨_ | m, hm⟩, hi⟩
    · rfl
    · have hm' : m = k.1 := by
        simp only [pairFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
        omega
      subst hm'; rfl
  right_inv j := by fin_cases j <;> rfl

private abbrev liftedPairTwo (K : ℕ) (j : Fin 2) : Type :=
  match j with | ⟨0, _⟩ => Fin (K - 1) → Fin 2 | ⟨1, _⟩ => Fin 2

@[instance_reducible]
private def instFintypeLiftedPairTwo (K : ℕ) (j : Fin 2) : Fintype (liftedPairTwo K j) :=
  match j with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin (K - 1) → Fin 2))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 2))

@[instance_reducible]
private def instDecidableEqLiftedPairTwo (K : ℕ) (j : Fin 2) : DecidableEq (liftedPairTwo K j) :=
  match j with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin (K - 1) → Fin 2))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 2))

private def pairAlphabetEquiv {K : ℕ} (hK : 2 ≤ K) (k : Fin (K - 1)) (j : Fin 2) :
    LiftedAlphabet K ((pairEquiv hK k).symm j).1 ≃ liftedPairTwo K j :=
  match j with | ⟨0, _⟩ => Equiv.refl _ | ⟨1, _⟩ => Equiv.refl _

private def hardyPairTwoBox (K : ℕ) (t : ℝ) (k : Fin (K - 1)) :
    Behaviour (liftedPairTwo K) (liftedPairTwo K) :=
  let _ := instFintypeLiftedPairTwo K
  let _ := instDecidableEqLiftedPairTwo K
  (parallelOrderedWiring
    (fun j ↦ match j with
      | ⟨0, _⟩ => fun (x : Fin (K - 1) → Fin 2) ↦ x k | ⟨1, _⟩ => fun (x : Fin 2) ↦ x)
    (fun _ _ ↦ ())
    (fun j ↦ match j with
      | ⟨0, _⟩ => fun _ b _ m ↦ if m = k then b else 1 | ⟨1, _⟩ => fun _ b _ ↦ b)).apply
    (hardyBox t) (detBehaviour (fun _ (_ : Unit) ↦ ()))

private lemma hardyPairTwoBox_apply (K : ℕ) (t : ℝ) (k : Fin (K - 1))
    (a x : ∀ j : Fin 2, liftedPairTwo K j) :
    hardyPairTwoBox K t k a x =
      if ∀ m : Fin (K - 1), m ≠ k → a 0 m = 1 then
        hardyBox t ![a 0 k, a 1] ![x 0 k, x 1]
      else 0 := by
  classical
  let _ := instFintypeLiftedPairTwo K
  let _ := instDecidableEqLiftedPairTwo K
  rw [hardyPairTwoBox, OrderedWiring.apply_def]
  simp_rw [parallelOrderedWiring_box1Input, parallelOrderedWiring_box2Input,
    parallelOrderedWiring_finalOutput]
  rw [univ_sum_eq_single ![a 0 k, a 1] _ fun b hb ↦ Finset.sum_eq_zero fun u _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (by
        funext j; fin_cases j
        · have h0 := congrFun (congrFun h 0) k; simp at h0; exact h0.symm
        · have h1 := congrFun h 1; simp at h1; exact h1.symm) hb,
    univ_sum_eq_single (fun _ ↦ ()) _ fun u hu ↦ absurd (Subsingleton.elim u _) hu]
  simp only [detBehaviour_def, ↓reduceIte, mul_one]
  have hcond : (a = fun i : Fin 2 ↦
      (match (motive := (j : Fin 2) →
          liftedPairTwo K j → Fin 2 → Unit → liftedPairTwo K j) i with
      | ⟨0, _⟩ => fun _ b _ m ↦ if m = k then b else 1
      | ⟨1, _⟩ => fun _ b _ ↦ b) (x i) (![a 0 k, a 1] i) ()) ↔
      (∀ m : Fin (K - 1), m ≠ k → a 0 m = 1) := by
    refine ⟨fun h m hm ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
    · simpa [hm] using congrFun (congrFun h 0) m
    · fin_cases j
      · exact funext fun m ↦ by by_cases hm : m = k <;> simp [hm, h]
      · rfl
  split_ifs
  · congr 1; funext j; fin_cases j <;> rfl
  · rename_i hL hR; exact absurd (hcond.mp hL) hR
  · rename_i hL hR; exact absurd (hcond.mpr hR) hL
  · rfl

private def hardyPairSubBox (K : ℕ) (hK : 2 ≤ K) (t : ℝ) (k : Fin (K - 1)) :
    Behaviour (fun i : pairFinset K hK k ↦ LiftedAlphabet K i.1)
              (fun i : pairFinset K hK k ↦ LiftedAlphabet K i.1) :=
  fun a x ↦ hardyPairTwoBox K t k
    (fun j ↦ pairAlphabetEquiv hK k j (a ((pairEquiv hK k).symm j)))
    (fun j ↦ pairAlphabetEquiv hK k j (x ((pairEquiv hK k).symm j)))

private lemma hardyFamilyComponent_eq_bipartitionProd {K : ℕ} (hK : 2 ≤ K) (t : ℝ)
    (k : Fin (K - 1)) :
    hardyFamilyComponent K hK t k =
      bipartitionProd (pairFinset K hK k) (hardyPairSubBox K hK t k)
        (detBehaviour (fun _ _ ↦ (1 : LiftedAlphabet K _))) := by
  ext a x
  rw [bipartitionProd_def, hardyPairSubBox, hardyPairTwoBox_apply, detBehaviour_def,
    hardyFamilyComponent_apply]
  have hdet : ((fun i : {i // i ∉ pairFinset K hK k} ↦ a i.1) = fun _ ↦ 1) ↔
      (∀ m : Fin (K - 1), m ≠ k → a ⟨m.1 + 1, by omega⟩ = 1) := by
    refine ⟨fun h m hm ↦ ?_, fun h ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩
    · exact congrFun h ⟨⟨m.1 + 1, by omega⟩, by
        simp only [pairFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        push Not; exact ⟨Nat.succ_ne_zero _, fun h' ↦ hm (Fin.ext (Nat.succ.inj h'))⟩⟩
    · rcases i with ⟨_ | m, hm⟩
      · exact absurd (by simp [pairFinset] : (⟨0, hm⟩ : Fin K) ∈ pairFinset K hK k) hi
      · exact h ⟨m, by omega⟩ fun h' ↦ hi (by
          simp only [pairFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          exact Or.inr (congrArg (fun u : Fin (K - 1) ↦ u.1 + 1) h'))
  have hP01 : (∀ m : Fin (K - 1), m ≠ k →
        a ⟨0, by omega⟩ m = 1 ∧ a ⟨m.1 + 1, by omega⟩ = 1) ↔
      ((∀ m : Fin (K - 1), m ≠ k →
          pairAlphabetEquiv hK k 0 (a ((pairEquiv hK k).symm 0).1) m = 1) ∧
       (∀ m : Fin (K - 1), m ≠ k → a ⟨m.1 + 1, by omega⟩ = 1)) :=
    ⟨fun h ↦ ⟨fun m hm ↦ (h m hm).1, fun m hm ↦ (h m hm).2⟩,
     fun ⟨h0, h1⟩ m hm ↦ ⟨h0 m hm, h1 m hm⟩⟩
  simp only [hdet]
  split_ifs
  · rw [mul_one]; rfl
  · rename_i hQ hP0 hP1; exact absurd (hP01.mp hQ).2 hP1
  · rename_i hQ hP0 hP1; exact absurd (hP01.mp hQ).1 hP0
  · rename_i hQ hP0 hP1; exact absurd (hP01.mp hQ).1 hP0
  · rename_i hQ hP0 hP1; exact absurd (hP01.mpr ⟨hP0, hP1⟩) hQ
  · simp
  · simp
  · simp

private lemma isQuantumBehaviour_hardyPairSubBox.{u} {K : ℕ} (hK : 2 ≤ K) (t : ℝ)
    (k : Fin (K - 1)) :
    IsQuantumBehaviour.{u} (hardyPairSubBox K hK t k) := by
  let _ := instFintypeLiftedPairTwo K
  let _ := instDecidableEqLiftedPairTwo K
  have htwo : IsQuantumBehaviour.{u} (hardyPairTwoBox K t k) := by
    change IsQuantumBehaviour.{u} ((parallelOrderedWiring _ _ _).apply
      (hardyBox t) (detBehaviour (fun _ (_ : Unit) ↦ ())))
    exact isQuantumBehaviour_parallelOrderedWiring.{u} _ _ _
      (isQuantumBehaviour_hardyBox.{u} t) (isQuantumBehaviour_detBehaviour.{u} _)
  rw [show hardyPairSubBox K hK t k = fun
      (a x : ∀ i : pairFinset K hK k, LiftedAlphabet K i.1) ↦
      hardyPairTwoBox K t k
        (fun j ↦ pairAlphabetEquiv hK k j (a ((pairEquiv hK k).symm j)))
        (fun j ↦ pairAlphabetEquiv hK k j (x ((pairEquiv hK k).symm j))) from rfl]
  exact isQuantumBehaviour_reindex.{u}
    (X₁ := fun i : pairFinset K hK k ↦ LiftedAlphabet K i.1)
    (A₁ := fun i : pairFinset K hK k ↦ LiftedAlphabet K i.1)
    (pairEquiv hK k) (pairAlphabetEquiv hK k) (pairAlphabetEquiv hK k) htwo

/-- Each component `hardyFamilyComponent K hK t k` is quantum-realizable (`𝒬_K`). -/
theorem isQuantumBehaviour_hardyFamilyComponent.{u} {K : ℕ} (hK : 2 ≤ K) (t : ℝ)
    (k : Fin (K - 1)) :
    IsQuantumBehaviour.{u} (hardyFamilyComponent K hK t k) := by
  rw [hardyFamilyComponent_eq_bipartitionProd]
  exact isQuantumBehaviour_bipartitionProd.{u, u} (pairFinset K hK k)
    (isQuantumBehaviour_hardyPairSubBox.{u} hK t k) (isQuantumBehaviour_detBehaviour.{u} _)

/-- Each component `hardyFamilyComponent K hK t k` is non-signalling (`𝒩𝒮_K`). -/
theorem isNonSignalling_hardyFamilyComponent {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (k : Fin (K - 1)) :
    IsNonSignalling (hardyFamilyComponent K hK t k) :=
  isNonSignalling_of_isQuantumBehaviour.{0} (isQuantumBehaviour_hardyFamilyComponent.{0} hK t k)

/-- Each component `hardyFamilyComponent K hK t k` is `(K - 1)`-separable (`𝒩^{K-1}_K`). -/
theorem isKMinusOneSeparableNS_hardyFamilyComponent {K : ℕ} (hK : 2 ≤ K) (t : ℝ)
    (k : Fin (K - 1)) :
    IsKMinusOneSeparableNS (hardyFamilyComponent K hK t k) := by
  refine (isKMinusOneSeparableNS_iff _).mpr ⟨1, fun _ ↦ 1, fun _ ↦ pairFinset K hK k,
    fun _ ↦ hardyPairSubBox K hK t k, fun _ _ _ ↦ 1,
    fun _ ↦ zero_le_one, by simp, fun _ ↦ pairFinset_card hK k,
    fun _ ↦ isNonSignalling_of_isQuantumBehaviour.{0}
      (isQuantumBehaviour_hardyPairSubBox.{0} hK t k), ?_⟩
  ext a x; rw [Fin.sum_univ_one, one_mul, hardyFamilyComponent_eq_bipartitionProd]

/-- Uniform mixture `P = (1 / (K - 1)) ∑_k P^{(k)}` (`Section 4`, Eq. `\label{hardy_fam}`). -/
def hardyFamilyBox (K : ℕ) (hK : 2 ≤ K) (t : ℝ) :
    Behaviour (LiftedAlphabet K) (LiftedAlphabet K) :=
  fun a x ↦ (1 / ((K - 1 : ℕ) : ℝ)) * ∑ k : Fin (K - 1), hardyFamilyComponent K hK t k a x

/-- Definitional unfolding of `hardyFamilyBox`. -/
theorem hardyFamilyBox_def (K : ℕ) (hK : 2 ≤ K) (t : ℝ) :
    hardyFamilyBox K hK t = fun a x ↦
      (1 / ((K - 1 : ℕ) : ℝ)) * ∑ k : Fin (K - 1), hardyFamilyComponent K hK t k a x := by rfl

/-- Convex-combination expansion of `hardyFamilyBox`. -/
theorem hardyFamilyBox_eq_convexComb (K : ℕ) (hK : 2 ≤ K) (t : ℝ) :
    hardyFamilyBox K hK t = fun a x ↦
      ∑ k : Fin (K - 1), (1 / ((K - 1 : ℕ) : ℝ)) * hardyFamilyComponent K hK t k a x := by
  ext a x; rw [hardyFamilyBox_def]; dsimp only; rw [Finset.mul_sum]

private lemma sum_inv_sub_one {K : ℕ} (hK : 2 ≤ K) :
    ∑ _ : Fin (K - 1), (1 / ((K - 1 : ℕ) : ℝ)) = 1 := by
  have hne : ((K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hne]

/-- `hardyFamilyBox K hK t` is quantum-realizable (`𝒬_K`). -/
theorem isQuantumBehaviour_hardyFamilyBox.{u} {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    IsQuantumBehaviour.{u} (hardyFamilyBox K hK t) := by
  rw [hardyFamilyBox_eq_convexComb]
  exact isQuantumBehaviour_convexComb.{u} _ _ (fun _ ↦ by positivity) (sum_inv_sub_one hK)
    (fun k ↦ isQuantumBehaviour_hardyFamilyComponent.{u} hK t k)

/-- `hardyFamilyBox K hK t` is `(K - 1)`-separable (`𝒩^{K-1}_K`, Proposition 1). -/
theorem isKMinusOneSeparableNS_hardyFamilyBox {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    IsKMinusOneSeparableNS (hardyFamilyBox K hK t) := by
  rw [hardyFamilyBox_eq_convexComb]
  exact isKMinusOneSeparableNS_convexComb _ _ (fun _ ↦ by positivity) (sum_inv_sub_one hK)
    (fun k ↦ isKMinusOneSeparableNS_hardyFamilyComponent hK t k)

/-- For `3 ≤ K`, `hardyFamilyBox` is biseparable (`𝒩²_K`). -/
theorem isBiseparableNS_hardyFamilyBox {K : ℕ} (hK : 3 ≤ K) (t : ℝ) :
    IsBiseparableNS (hardyFamilyBox K (by omega) t) :=
  isBiseparableNS_of_isKMinusOneSeparableNS hK (isKMinusOneSeparableNS_hardyFamilyBox (by omega) t)

/-- `hardyFamilyBox K hK t` is non-signalling (`𝒩𝒮_K`). -/
theorem isNonSignalling_hardyFamilyBox {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    IsNonSignalling (hardyFamilyBox K hK t) :=
  isNonSignalling_of_isQuantumBehaviour.{0} (isQuantumBehaviour_hardyFamilyBox.{0} hK t)

end HardyFamily

/-! ### 3. Tensor-power biseparability of `hardyFamilyBox` for `< K - 1` copies -/

section TensorPowerBiseparable

private def eraseExt {K : ℕ} {A : Fin K → Type*} (p₀ : Fin K) (v₀ : A p₀)
    (a : ∀ p : {p // p ∈ Finset.univ.erase p₀}, A p.1) (p : Fin K) : A p :=
  if hp : p = p₀ then hp ▸ v₀ else a ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩⟩

private lemma eraseExt_self {K : ℕ} {A : Fin K → Type*} (p₀ : Fin K) (v₀ : A p₀)
    (a : ∀ p : {p // p ∈ Finset.univ.erase p₀}, A p.1) : eraseExt p₀ v₀ a p₀ = v₀ := by
  simp [eraseExt]

private lemma eraseExt_ne {K : ℕ} {A : Fin K → Type*} (p₀ : Fin K) (v₀ : A p₀)
    (a : ∀ p : {p // p ∈ Finset.univ.erase p₀}, A p.1) {p : Fin K} (hp : p ≠ p₀) :
    eraseExt p₀ v₀ a p = a ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩⟩ := by
  simp [eraseExt, hp]

private lemma sum_erase_split {K : ℕ} {A : Fin K → Type*} [∀ p, Fintype (A p)]
    (p₀ : Fin K) (v₀ : A p₀) (f : (∀ p, A p) → ℝ)
    (hf : ∀ b, b p₀ ≠ v₀ → f b = 0) :
    (∑ b : ∀ p, A p, f b) =
      ∑ a : ∀ p : {p // p ∈ Finset.univ.erase p₀}, A p.1, f (eraseExt (A := A) p₀ v₀ a) := by
  let α : Finset (Fin K) := Finset.univ.erase p₀
  rw [← Equiv.sum_comp (splitPiEquiv α A).symm, Fintype.sum_prod_type, Finset.sum_comm]
  have hnot : p₀ ∉ α := Finset.notMem_erase p₀ Finset.univ
  have heq : ∀ b₁ (b₂ : ∀ p : {p // p ∉ α}, A p.1), b₂ ⟨p₀, hnot⟩ = v₀ →
      (splitPiEquiv α A).symm (b₁, b₂) = eraseExt (A := A) p₀ v₀ b₁ := fun b₁ b₂ hb2 ↦ by
    ext p; rw [splitPiEquiv_symm_apply]
    by_cases hp : p = p₀
    · subst hp; simp [hnot, hb2, eraseExt_self]
    · have hmem : p ∈ α := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
      simp [hmem, eraseExt_ne _ _ _ hp]
  let v₀Vec : ∀ p : {p // p ∉ α}, A p.1 := fun ⟨p, hp⟩ ↦
    (by by_contra h'; exact hp (Finset.mem_erase.mpr ⟨h', Finset.mem_univ p⟩) : p = p₀) ▸ v₀
  trans ∑ b₁ : ∀ p : {p // p ∈ α}, A p.1,
      f ((splitPiEquiv α A).symm (b₁, v₀Vec))
  · refine univ_sum_eq_single v₀Vec
        (fun b₂ ↦ ∑ b₁ : ∀ p : {p // p ∈ α}, A p.1, f ((splitPiEquiv α A).symm (b₁, b₂)))
        fun b₂ hb2 ↦ Finset.sum_eq_zero fun b₁ _ ↦ hf _ (by
      have hne : b₂ ⟨p₀, hnot⟩ ≠ v₀ := fun h ↦ hb2 (funext fun ⟨p, hp⟩ ↦ by
        have hp0 : p = p₀ := by
          by_contra h'; exact hp (Finset.mem_erase.mpr ⟨h', Finset.mem_univ p⟩)
        subst hp0; exact h)
      simpa [splitPiEquiv_symm_apply, hnot] using hne)
  · exact Finset.sum_congr rfl fun b₁ _ ↦ congrArg f (heq b₁ v₀Vec rfl)

private lemma isNonSignalling_restrict_det {K : ℕ} {X A : Fin K → Type*}
    [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)]
    (p₀ : Fin K) (v₀ : A p₀) (y₀ : X p₀) {H : Behaviour X A} (hH : IsNonSignalling H)
    (hSupp : ∀ b y, b p₀ ≠ v₀ → H b y = 0) :
    IsNonSignalling (fun (a : ∀ p : {p // p ∈ Finset.univ.erase p₀}, A p.1)
                         (x : ∀ p : {p // p ∈ Finset.univ.erase p₀}, X p.1) ↦
      H (eraseExt (A := A) p₀ v₀ a) (eraseExt (A := X) p₀ y₀ x)) := by
  classical
  let α : Finset (Fin K) := Finset.univ.erase p₀
  rw [isNonSignalling_iff, isBehaviour_iff]
  refine ⟨⟨fun _ _ ↦ hH.isBehaviour.nonneg _ _, fun x ↦ ?_⟩, fun S a₀ x x' hx ↦ ?_⟩
  · rw [← hH.isBehaviour.sum_eq_one (eraseExt (A := X) p₀ y₀ x),
      sum_erase_split p₀ v₀ _ fun b hb ↦ hSupp b _ hb]
  · let S' : Finset (Fin K) := Finset.univ.filter fun p ↦ ∃ hp : p ∈ α, ⟨p, hp⟩ ∈ S
    let b₀ : ∀ p : Fin K, A p := eraseExt (A := A) p₀ v₀ a₀
    have hmarg : ∀ y : ∀ p : {p // p ∈ α}, X p.1,
        marginalSum S a₀ (fun a z ↦ H (eraseExt (A := A) p₀ v₀ a) (eraseExt (A := X) p₀ y₀ z)) y =
          marginalSum S' b₀ H (eraseExt (A := X) p₀ y₀ y) := by
      intro y; rw [marginalSum_def, marginalSum_def, sum_erase_split p₀ v₀ _ fun b hb ↦ by
        split_ifs <;> [exact hSupp b _ hb; rfl]]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      have hiff : (∀ p : {p // p ∈ α}, p ∉ S → b₁ p = a₀ p) ↔
          ∀ p ∉ S', eraseExt (A := A) p₀ v₀ b₁ p = b₀ p := by
        refine ⟨fun h p hpS' ↦ ?_, fun h ⟨p, hp⟩ hpS ↦ ?_⟩
        · by_cases hp : p = p₀
          · subst hp; simp [b₀, eraseExt_self]
          · have hpS : (⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩⟩ : {p // p ∈ α}) ∉ S :=
              fun hm ↦ hpS' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hm⟩)
            simpa [b₀, eraseExt_ne _ _ _ hp] using h _ hpS
        · have hpS' : p ∉ S' := fun hm ↦ hpS (Finset.mem_filter.mp hm).2.2
          have hpne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
          simpa [b₀, eraseExt_ne _ _ _ hpne] using h p hpS'
      split_ifs <;> first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›
    rw [hmarg x, hmarg x']
    refine hH.marginal_eq S' b₀ fun p hpS' ↦ ?_
    by_cases hp : p = p₀
    · subst hp; simp [eraseExt_self]
    · have hpS : (⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩⟩ : {p // p ∈ α}) ∉ S :=
        fun hm ↦ hpS' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hm⟩)
      simp [eraseExt_ne _ _ _ hp, hx _ hpS]

private lemma isNonSignalling_piProd {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Y B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (Q : Fin m → Behaviour Y B) (hQ : ∀ ℓ, IsNonSignalling (Q ℓ)) :
    IsNonSignalling (fun (a : ∀ i, Fin m → B i) (x : ∀ i, Fin m → Y i) ↦
      ∏ ℓ : Fin m, Q ℓ (fun i ↦ a i ℓ) (fun i ↦ x i ℓ)) := by
  let flip : (∀ i, Fin m → B i) ≃ (Fin m → ∀ i, B i) :=
    ⟨fun a ℓ i ↦ a i ℓ, fun b i ℓ ↦ b ℓ i, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [isNonSignalling_iff, isBehaviour_iff]
  refine ⟨⟨fun _ _ ↦ Finset.prod_nonneg fun ℓ _ ↦ (hQ ℓ).isBehaviour.nonneg _ _, fun x ↦ ?_⟩,
    fun S a₀ x x' hx ↦ ?_⟩
  · rw [← Equiv.sum_comp flip.symm]; simp only [flip, Equiv.coe_fn_symm_mk]
    rw [← Fintype.prod_sum (fun ℓ (b : ∀ i, B i) ↦ Q ℓ b (fun i ↦ x i ℓ))]
    exact Finset.prod_eq_one fun ℓ _ ↦ (hQ ℓ).isBehaviour.sum_eq_one _
  · have hmarg : ∀ y : ∀ i, Fin m → Y i,
        marginalSum S a₀ (fun (a : ∀ i, Fin m → B i) (z : ∀ i, Fin m → Y i) ↦
          ∏ ℓ, Q ℓ (fun i ↦ a i ℓ) (fun i ↦ z i ℓ)) y =
          ∏ ℓ : Fin m, marginalSum S (fun i ↦ a₀ i ℓ) (Q ℓ) (fun i ↦ y i ℓ) := fun y ↦ by
      rw [marginalSum_def, ← Equiv.sum_comp flip.symm]; simp only [flip, Equiv.coe_fn_symm_mk]
      simp_rw [marginalSum_def]; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hR
      · refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        have hℓ : ∀ i ∉ S, b ℓ i = a₀ i ℓ := fun i hi ↦ congrFun (hR i hi) ℓ
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hℓ hn]
      · have nhall : ¬ ∀ ℓ : Fin m, ∀ i ∉ S, b ℓ i = a₀ i ℓ :=
          fun hall ↦ hR fun i hi ↦ funext fun ℓ ↦ hall ℓ i hi
        push Not at nhall; obtain ⟨ℓ₀, i₀, hi₀, hne⟩ := nhall
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
        have hℓ₀ : ¬ ∀ i ∉ S, b ℓ₀ i = a₀ i ℓ₀ := fun h ↦ hne (h i₀ hi₀)
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hℓ₀), zero_mul]
    rw [hmarg x, hmarg x']
    exact Finset.prod_congr rfl fun ℓ _ ↦
      (hQ ℓ).marginal_eq S (fun i ↦ a₀ i ℓ) fun i hi ↦ congrFun (hx i hi) ℓ

private lemma isBiseparableNS_sum_fintype {K : ℕ} {ι : Type*} [Fintype ι] {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (q : ι → ℝ) (P : ι → Behaviour X A)
    (hq : ∀ k, 0 ≤ q k) (hsum : ∑ k, q k = 1) (hP : ∀ k, IsBiseparableNS (P k)) :
    IsBiseparableNS (fun a x ↦ ∑ k, q k * P k a x) := by
  classical
  let e := Fintype.equivFin ι
  have heq : (fun a x ↦ ∑ k, q k * P k a x) =
      fun a x ↦ ∑ l : Fin (Fintype.card ι), q (e.symm l) * P (e.symm l) a x :=
    funext fun a ↦ funext fun x ↦ (Equiv.sum_comp e.symm _).symm
  rw [heq]
  exact isBiseparableNS_convexComb _ _ (fun l ↦ hq (e.symm l))
    ((Equiv.sum_comp e.symm q).trans hsum) (fun l ↦ hP (e.symm l))

/-- Every intermediate tensor power `tensorPower i.1 (hardyFamilyBox K hK t)` with fewer than
`K - 1` copies (`i : Fin (K - 1)`) is biseparable (`𝒩²_K`). -/
theorem isBiseparableNS_tensorPower_hardyFamilyBox {K : ℕ} (hK : 3 ≤ K) (t : ℝ)
    (i : Fin (K - 1)) :
    IsBiseparableNS (tensorPower i.1 (hardyFamilyBox K (by omega) t)) := by
  by_cases hi0 : i.1 = 0
  · rw [hi0]; exact isBiseparableNS_tensorPower_zero (by omega) _
  · have hconv : tensorPower i.1 (hardyFamilyBox K (by omega) t) = fun a x ↦
        ∑ ks : Fin i.1 → Fin (K - 1), (1 / ((K - 1 : ℕ) ^ i.1 : ℝ)) *
          ∏ ℓ : Fin i.1, hardyFamilyComponent K (by omega) t (ks ℓ)
            (fun p ↦ a p ℓ) (fun p ↦ x p ℓ) := by
      ext a x; rw [tensorPower_def]; simp_rw [hardyFamilyBox_eq_convexComb]; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ks _ ↦ ?_; rw [Finset.prod_mul_distrib]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconv]
    refine isBiseparableNS_sum_fintype _ _ (fun _ ↦ by positivity) (by
      have hne : ((K - 1 : ℕ) ^ i.1 : ℝ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      simp [hne]) fun ks ↦ ?_
    have hlt : (Finset.univ.image ks).card < (Finset.univ : Finset (Fin (K - 1))).card := by
      calc (Finset.univ.image ks).card ≤ (Finset.univ : Finset (Fin i.1)).card :=
        Finset.card_image_le
        _ = i.1 := Finset.card_fin i.1
        _ < K - 1 := i.2
        _ = (Finset.univ : Finset (Fin (K - 1))).card := (Finset.card_fin _).symm
    obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hj : ∀ ℓ : Fin i.1, ks ℓ ≠ j :=
      fun ℓ h ↦ hj_not (Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, h⟩)
    let p₀ : Fin K := ⟨j.1 + 1, by omega⟩
    let α : Finset (Fin K) := Finset.univ.erase p₀
    let Qℓ (ℓ : Fin i.1) : Behaviour (fun p : {p // p ∈ α} ↦ LiftedAlphabet K p.1)
        (fun p : {p // p ∈ α} ↦ LiftedAlphabet K p.1) := fun a₁ x₁ ↦
      hardyFamilyComponent K (by omega) t (ks ℓ)
        (eraseExt (A := LiftedAlphabet K) p₀ 1 a₁) (eraseExt (A := LiftedAlphabet K) p₀ 1 x₁)
    have hQℓ_ns : ∀ ℓ : Fin i.1, IsNonSignalling (Qℓ ℓ) := fun ℓ ↦
      isNonSignalling_restrict_det p₀ (1 : LiftedAlphabet K p₀) 1
        (isNonSignalling_hardyFamilyComponent (by omega) t (ks ℓ)) fun b y hb ↦ by
        rw [hardyFamilyComponent_apply]
        split_ifs with hall
        · exact absurd (hall j (hj ℓ).symm).2 hb
        · rfl
    let P₁ : Behaviour (fun p : {p // p ∈ α} ↦ Fin i.1 → LiftedAlphabet K p.1)
        (fun p : {p // p ∈ α} ↦ Fin i.1 → LiftedAlphabet K p.1) :=
      fun a₁ x₁ ↦ ∏ ℓ : Fin i.1, Qℓ ℓ (fun p ↦ a₁ p ℓ) (fun p ↦ x₁ p ℓ)
    refine (isBiseparableNS_iff _).mpr ⟨1, fun _ ↦ 1, fun _ ↦ α, fun _ ↦ P₁,
      fun _ ↦ detBehaviour (fun _ _ _ ↦ (1 : LiftedAlphabet K _)),
      fun _ ↦ zero_le_one, by simp,
      fun _ ↦ ⟨⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨by simp [p₀, Fin.ext_iff], Finset.mem_univ _⟩⟩,
        fun h ↦ by
          have h' : α = Finset.univ := h
          exact Finset.notMem_erase p₀ Finset.univ
            (Eq.mp (congrArg (p₀ ∈ ·) h'.symm) (Finset.mem_univ p₀))⟩,
      fun _ ↦ ⟨isNonSignalling_piProd Qℓ hQℓ_ns, isNonSignalling_detBehaviour _⟩, ?_⟩
    ext a x; simp only [Fin.sum_univ_one, one_mul, bipartitionProd_def, detBehaviour_def]
    by_cases hp0_out : a p₀ = fun _ ↦ (1 : LiftedAlphabet K p₀)
    · have hdet : (fun p : {p // p ∉ α} ↦ a p.1) = fun _ _ ↦ (1 : LiftedAlphabet K _) := by
        ext ⟨p, hp⟩ ℓ
        have hp_eq : p = p₀ := by
          by_contra hne; exact hp (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩)
        subst hp_eq; exact congrFun hp0_out ℓ
      simp only [hdet, ↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_; dsimp only [Qℓ]
      rw [hardyFamilyComponent_apply, hardyFamilyComponent_apply]
      have hp0_ne0 : (⟨0, by omega⟩ : Fin K) ≠ p₀ := by simp [p₀, Fin.ext_iff]
      have hp0_nek : (⟨(ks ℓ).1 + 1, by omega⟩ : Fin K) ≠ p₀ :=
        fun h ↦ hj ℓ (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
      simp only [eraseExt_ne _ _ _ hp0_ne0, eraseExt_ne _ _ _ hp0_nek]
      have hcond : (∀ m : Fin (K - 1), m ≠ ks ℓ →
            a ⟨0, by omega⟩ ℓ m = 1 ∧ a ⟨m.1 + 1, by omega⟩ ℓ = 1) ↔
          (∀ m : Fin (K - 1), m ≠ ks ℓ →
            eraseExt (A := LiftedAlphabet K) p₀ 1 (fun p ↦ a p.1 ℓ) ⟨0, by omega⟩ m = 1 ∧
            eraseExt (A := LiftedAlphabet K) p₀ 1 (fun p ↦ a p.1 ℓ) ⟨m.1 + 1, by omega⟩ = 1) := by
        refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
        · by_cases hmj : m = j
          · rw [hmj]; exact ⟨by simpa [eraseExt_ne _ _ _ hp0_ne0] using (h j (hmj ▸ hm)).1,
              by rw [eraseExt_self]⟩
          · have hm_ne : (⟨m.1 + 1, by omega⟩ : Fin K) ≠ p₀ :=
              fun h' ↦ hmj (Fin.ext (Nat.succ.inj (congrArg Fin.val h')))
            simpa [eraseExt_ne _ _ _ hp0_ne0, eraseExt_ne _ _ _ hm_ne] using h m hm
        · by_cases hmj : m = j
          · rw [hmj]; exact ⟨by simpa [eraseExt_ne _ _ _ hp0_ne0] using (h j (hmj ▸ hm)).1,
              congrFun hp0_out ℓ⟩
          · have hm_ne : (⟨m.1 + 1, by omega⟩ : Fin K) ≠ p₀ :=
              fun h' ↦ hmj (Fin.ext (Nat.succ.inj (congrArg Fin.val h')))
            simpa [eraseExt_ne _ _ _ hp0_ne0, eraseExt_ne _ _ _ hm_ne] using h m hm
      split_ifs <;> first | rfl | exact absurd (hcond.mp ‹_›) ‹_› | exact absurd (hcond.mpr ‹_›) ‹_›
    · have hndet : (fun p : {p // p ∉ α} ↦ a p.1) ≠ fun _ _ ↦ (1 : LiftedAlphabet K _) :=
        fun h ↦ hp0_out (congrFun h ⟨p₀, Finset.notMem_erase p₀ Finset.univ⟩)
      simp only [hndet, ↓reduceIte, mul_zero]
      have hex_ℓ : ∃ ℓ₀ : Fin i.1, a p₀ ℓ₀ ≠ 1 := by
        by_contra hall; push Not at hall; exact hp0_out (funext hall)
      obtain ⟨ℓ₀, hℓ₀⟩ := hex_ℓ
      refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
      rw [hardyFamilyComponent_apply]
      split_ifs with hall
      · exact absurd (hall j (hj ℓ₀).symm).2 hℓ₀
      · rfl

end TensorPowerBiseparable

end Papers.arxiv_2609_07380
