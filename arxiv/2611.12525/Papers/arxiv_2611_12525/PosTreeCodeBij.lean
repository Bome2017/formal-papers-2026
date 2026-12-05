module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.PosTreeProfile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Node-Weight PMF and Bijectivity of `posTreeToCode`

This module defines the `PMF` structure `nodeWeightPMF` on node child-list codes, computes the
convolution-power joint profile distribution `iidPMF_nodeWeightPMF_profile_prob`, and proves that
`posTreeToCode` induces an equivalence `posTreeToCodeEquiv'` between `PosTree` and
`ValidDegTree (List PosChildVal) posNodeDeg` (`arXiv:2611.12525v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `nodeWeightPMF`, `nodeWeightPMF_apply`: PMF structure on `nodeWeight`.
- `iidPMF_nodeWeightPMF_profile_prob`: joint law of node edge-profiles under `iidPMF nodeWeightPMF`.
- `posTreeToCodeEquiv'`, `posTreeToCodeEquiv'_apply`: bijection `PosTree ≃ ValidDegTree`.
- `tsum_iidPMF_subtype_posExcLaw`, `sum_prod3_eq`, `sum_prod4_eq`: summation helpers.
-/

public section

namespace Papers.arxiv_2611_12525

open scoped BigOperators ENNReal

/-! ### 0. Compact Projection & Sum Helpers -/

theorem sum_prod3_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ × ℕ × ℕ) :
    (∑ i ∈ s, f i) =
      (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2.1, ∑ i ∈ s, (f i).2.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih => simp [hi, ih]; rfl

theorem sum_prod4_eq {ι : Type*} (s : Finset ι)
    (f : ι → ℕ × ℕ × ℕ × ℕ) :
    (∑ i ∈ s, f i) =
      (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2.1,
       ∑ i ∈ s, (f i).2.2.1, ∑ i ∈ s, (f i).2.2.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih => simp [hi, ih]; rfl

private theorem list_sum_eq_fin_sum' {α : Type*} (f : α → ℕ) (l : List α) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change f a + ∑ i : Fin as.length, f as[i] = ∑ i : Fin (as.length + 1), f (a :: as)[i]
    rw [Fin.sum_univ_succ]; rfl

private theorem list_countP_eq_fin_sum' {α : Type*} (p : α → Bool) (l : List α) :
    l.countP (fun x ↦ p x) = ∑ i : Fin l.length, if p l[i] then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.length_cons, Fin.sum_univ_succ]
    cases h : p a <;> simp [h, ih, add_comm]

private theorem list_attach_map_eq {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x : {x // x ∈ l} ↦ f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as _ => simp

/-! ### 1. `nodeWeightPMF` and Bijectivity of `posTreeToCode` -/

private def piFinSuccEquiv {k : ℕ} (A : Fin (k + 1) → Type*) :
    (∀ i : Fin (k + 1), A i) ≃ A 0 × (∀ j : Fin k, A j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv _ := rfl

private theorem tsum_pi_prod_ennreal {k : ℕ} {A : Fin k → Type*}
    (f : ∀ i : Fin k, A i → ℝ≥0∞) :
    (∑' c : (∀ i : Fin k, A i), ∏ i : Fin k, f i (c i)) =
      ∏ i : Fin k, ∑' a : A i, f i a := by
  induction k with
  | zero => have : Subsingleton (∀ i : Fin 0, A i) := inferInstance; simp
  | succ k ih =>
    let e := piFinSuccEquiv A
    have h1 : (∑' c : (∀ i : Fin (k + 1), A i), ∏ i : Fin (k + 1), f i (c i)) =
        ∑' p : A 0 × (∀ j : Fin k, A j.succ), f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) :=
      (Equiv.tsum_eq e.symm _).symm.trans (tsum_congr fun p ↦ by rw [Fin.prod_univ_succ]; rfl)
    rw [h1, tsum_prod']
    have h2 :
        (∑' a : A 0, ∑' g : (∀ j : Fin k, A j.succ), f 0 a * ∏ j : Fin k, f j.succ (g j)) =
          (∑' a : A 0, f 0 a) *
            ∑' g : (∀ j : Fin k, A j.succ), ∏ j : Fin k, f j.succ (g j) := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [h2, ih (fun j ↦ f j.succ), Fin.prod_univ_succ]

theorem tsum_iidPMF_subtype_posExcLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {p : ℕ} (f : (Fin p → OrderedTree ℤ) → ℝ≥0∞) :
    (∑' x : Fin p → PosTree, (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (x i).1) *
        f (fun i ↦ (x i).1)) =
      ∑' x : Fin p → OrderedTree ℤ, iidPMF (posExcLaw ξ η hξ₁ hξm) p x * f x := by
  classical
  let P : (Fin p → OrderedTree ℤ) → Prop := fun x ↦ ∀ i : Fin p, IsPosExcursion (x i)
  let e : (Fin p → PosTree) ≃ {x : Fin p → OrderedTree ℤ // P x} :=
    { toFun := fun x ↦ ⟨fun i ↦ (x i).1, fun i ↦ (x i).2⟩
      invFun := fun y i ↦ ⟨y.1 i, y.2 i⟩
      left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [← Equiv.tsum_eq e.symm]
  have heq : (∑' y : {x : Fin p → OrderedTree ℤ // P x},
      (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (e.symm y i).1) * f (fun i ↦ (e.symm y i).1)) =
      ∑' y : {x : Fin p → OrderedTree ℤ // P x},
        iidPMF (posExcLaw ξ η hξ₁ hξm) p y.1 * f y.1 :=
    tsum_congr fun ⟨y, _⟩ ↦ by simp only [e, iidPMF_apply]; rfl
  rw [heq]
  have hsub := tsum_subtype {x : Fin p → OrderedTree ℤ | P x}
    (fun x ↦ iidPMF (posExcLaw ξ η hξ₁ hξm) p x * f x)
  change (∑' y : {x : Fin p → OrderedTree ℤ // P x}, _) = _ at hsub
  rw [hsub]; refine tsum_congr fun x ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hp : P x
  · simp [hp]
  · simp only [hp, ↓reduceIte]; symm
    have hzero : iidPMF (posExcLaw ξ η hξ₁ hξm) p x = 0 := by
      rw [iidPMF_apply]; obtain ⟨i, hi⟩ := not_forall.mp hp
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_contra hne
      exact hi (mem_support_posExcLaw ξ η hξ₁ hξm (by rw [PMF.mem_support_iff]; exact hne))
    simp [hzero]

private theorem tsum_posTree_posExcLaw_eq_one
    (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    (∑' τ : PosTree, posExcLaw ξ η hξ₁ hξm τ.1) = 1 := by
  have h := tsum_iidPMF_subtype_posExcLaw ξ η hξ₁ hξm (p := 1) (fun _ ↦ 1)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, mul_one] at h
  let e1 : (Fin 1 → PosTree) ≃ PosTree :=
    { toFun := fun f ↦ f 0, invFun := fun τ _ ↦ τ
      left_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i], right_inv := fun _ ↦ rfl }
  exact (Equiv.tsum_eq e1 fun τ ↦ posExcLaw ξ η hξ₁ hξm τ.1).symm.trans
    (h.trans (PMF.tsum_coe _))

private theorem sigma_heq_of_eq {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (w₁ : Fin k₁ → Step) (f₁ : ∀ i : Fin k₁, {v : PosChildVal // v.step = w₁ i})
    (w₂ : Fin k₂ → Step) (f₂ : ∀ i : Fin k₂, {v : PosChildVal // v.step = w₂ i})
    (hw : ∀ i : Fin k₁, w₁ i = w₂ (finCongr hk i))
    (hf : ∀ i : Fin k₁, (f₁ i).1 = (f₂ (finCongr hk i)).1) :
    (⟨k₁, w₁, f₁⟩ :
        Σ k : ℕ, Σ w : Fin k → Step, ∀ i : Fin k, {v : PosChildVal // v.step = w i}) =
      ⟨k₂, w₂, f₂⟩ := by
  subst hk; have hweq : w₁ = w₂ := funext hw; subst hweq
  have hfeq : f₁ = f₂ := funext fun i ↦ Subtype.ext (hf i); subst hfeq; rfl

private def listPosChildValEquiv :
    List PosChildVal ≃
      Σ k : ℕ, Σ w : Fin k → Step, ∀ i : Fin k, {v : PosChildVal // v.step = w i} where
  toFun u := ⟨u.length, fun i ↦ u[i].step, fun i ↦ ⟨u[i], rfl⟩⟩
  invFun p := List.ofFn fun i : Fin p.1 ↦ (p.2.2 i).1
  left_inv u := List.ext_getElem (by simp) fun i _ _ ↦ by simp
  right_inv := fun ⟨k, w, f⟩ ↦
    sigma_heq_of_eq List.length_ofFn _ _ w f
      (fun i ↦ by
        have hi : i.1 < k := by simpa using i.2
        simp only [Fin.getElem_fin, List.getElem_ofFn]; exact (f ⟨i.1, hi⟩).2)
      (fun i ↦ by simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl)

private theorem nodeWeight_ofFn (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {k : ℕ} (w : Fin k → Step) (f : ∀ i : Fin k, {v : PosChildVal // v.step = w i}) :
    nodeWeight ξ η hξ₁ hξm (List.ofFn fun i : Fin k ↦ (f i).1) =
      (ξ k * η k w) * ∏ i : Fin k,
        (match (f i).1 with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1) := by
  rw [nodeWeight_def]
  have hlen : (List.ofFn fun i : Fin k ↦ (f i).1).length = k := List.length_ofFn
  have hη : η (List.ofFn fun i : Fin k ↦ (f i).1).length
      (fun i ↦ ((List.ofFn fun j : Fin k ↦ (f j).1)[i]).step) = η k w :=
    eta_congr_len η hlen _ _ fun i ↦ by
      have hi : i.1 < k := by simpa using i.2
      simp only [Fin.getElem_fin, List.getElem_ofFn]; exact (f ⟨i.1, hi⟩).2
  have hprod : ((List.ofFn fun i : Fin k ↦ (f i).1).map fun v ↦
        match v with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1).prod =
      ∏ i : Fin k, match (f i).1 with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1 := by
    rw [list_prod_eq_fin_prod]
    exact Fintype.prod_equiv (finCongr (by simp)) _ _ fun i ↦ by
      simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg ξ hlen) hη) hprod

private theorem step_fiber_tsum_one (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (s : Step) :
    (∑' v : {v : PosChildVal // v.step = s},
      (match v.1 with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1)) = 1 := by
  rcases s.2 with h1 | h0 | h2
  · have hs : s = stepNegOne := Subtype.ext (by simp [stepNegOne_val, h1]); subst hs
    rw [tsum_eq_single
      (⟨.neg, PosChildVal.step_neg⟩ : {v : PosChildVal // v.step = stepNegOne})]
    rintro ⟨v, hv⟩ hne; exfalso; apply hne; apply Subtype.ext
    have hval := congrArg Subtype.val hv
    cases v with
    | neg => rfl
    | zero => rw [PosChildVal.step_zero] at hval; simp [stepNegOne_val] at hval
    | pos _ => rw [PosChildVal.step_pos] at hval; simp [stepNegOne_val] at hval
  · have hs : s = stepZero := Subtype.ext (by simp [stepZero_val, h0]); subst hs
    rw [tsum_eq_single
      (⟨.zero, PosChildVal.step_zero⟩ : {v : PosChildVal // v.step = stepZero})]
    rintro ⟨v, hv⟩ hne; exfalso; apply hne; apply Subtype.ext
    have hval := congrArg Subtype.val hv
    cases v with
    | zero => rfl
    | neg => rw [PosChildVal.step_neg] at hval; simp [stepZero_val] at hval
    | pos _ => rw [PosChildVal.step_pos] at hval; simp [stepZero_val] at hval
  · have hs : s = stepPosOne := Subtype.ext (by simp [stepPosOne_val, h2]); subst hs
    let e : PosTree ≃ {v : PosChildVal // v.step = stepPosOne} :=
      { toFun := fun τ ↦ ⟨.pos τ, PosChildVal.step_pos τ⟩
        invFun := fun v ↦ match hv : v.1 with
          | .pos τ => τ
          | .neg | .zero => False.elim (by
            have h := congrArg Subtype.val v.2
            rw [hv] at h; simp [PosChildVal.step_neg, PosChildVal.step_zero, stepPosOne_val] at h)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨v, hv⟩ ↦ by
          cases v with
          | pos _ => rfl
          | neg | zero =>
            have h := congrArg Subtype.val hv
            simp [PosChildVal.step_neg, PosChildVal.step_zero, stepPosOne_val] at h }
    exact (Equiv.tsum_eq e _).symm.trans (tsum_posTree_posExcLaw_eq_one ξ η hξ₁ hξm)

/-- The total `nodeWeight` over all `u : List PosChildVal` equals `1`. -/
theorem tsum_nodeWeight_eq_one (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    ∑' u : List PosChildVal, nodeWeight ξ η hξ₁ hξm u = 1 := by
  rw [← Equiv.tsum_eq listPosChildValEquiv.symm, tsum_sigma']
  refine (tsum_congr fun k ↦ ?_).trans (PMF.tsum_coe ξ)
  rw [tsum_sigma']
  have hinner : ∀ w : Fin k → Step,
      (∑' f : (∀ i : Fin k, {v : PosChildVal // v.step = w i}),
        nodeWeight ξ η hξ₁ hξm (listPosChildValEquiv.symm ⟨k, w, f⟩)) =
        ξ k * η k w := by
    intro w
    change (∑' f : (∀ i : Fin k, {v : PosChildVal // v.step = w i}),
      nodeWeight ξ η hξ₁ hξm (List.ofFn fun i ↦ (f i).1)) = ξ k * η k w
    simp_rw [nodeWeight_ofFn, ENNReal.tsum_mul_left]
    rw [tsum_pi_prod_ennreal (f := fun (i : Fin k) (v : {v : PosChildVal // v.step = w i}) ↦
      match v.1 with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1),
      Finset.prod_eq_one (fun i _ ↦ step_fiber_tsum_one ξ η hξ₁ hξm (w i)), mul_one]
  simp_rw [hinner, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- Probability mass function on `List PosChildVal` induced by `nodeWeight`. -/
noncomputable def nodeWeightPMF (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    PMF (List PosChildVal) :=
  ⟨nodeWeight ξ η hξ₁ hξm, by
    have hs := (CompleteLattice.summable (f := nodeWeight ξ η hξ₁ hξm)).hasSum
    rwa [tsum_nodeWeight_eq_one ξ η hξ₁ hξm] at hs⟩

@[simp]
theorem nodeWeightPMF_apply (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (u : List PosChildVal) :
    nodeWeightPMF ξ η hξ₁ hξm u = nodeWeight ξ η hξ₁ hξm u := by
  rw [nodeWeightPMF]; rfl

private theorem countP_ofFn_eq_card {k : ℕ} (w : Fin k → Step)
    (f : ∀ i : Fin k, {v : PosChildVal // v.step = w i})
    (p : PosChildVal → Bool) (s : Step)
    (hp : ∀ i : Fin k, p (f i).1 = true ↔ w i = s) :
    (List.ofFn fun i : Fin k ↦ (f i).1).countP (fun v ↦ p v) =
      (Finset.univ.filter fun i : Fin k ↦ w i = s).card := by
  rw [list_countP_eq_fin_sum', Finset.card_filter]
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i ↦ ?_
  have hi : i.1 < k := by simpa using i.2
  simp only [Fin.getElem_fin, List.getElem_ofFn, finCongr_apply]
  change (if p (f ⟨i.1, hi⟩).1 then 1 else 0) = if w ⟨i.1, hi⟩ = s then 1 else 0
  by_cases h : w ⟨i.1, hi⟩ = s
  · simp [h, (hp ⟨i.1, hi⟩).mpr h]
  · have hf : p (f ⟨i.1, hi⟩).1 = false :=
      Bool.eq_false_iff.mpr fun h1 ↦ h ((hp ⟨i.1, hi⟩).mp h1)
    simp [h, hf]

private theorem nodeEdgeProfile_ofFn {k : ℕ} (w : Fin k → Step)
    (f : ∀ i : Fin k, {v : PosChildVal // v.step = w i}) :
    nodeEdgeProfile (List.ofFn fun i : Fin k ↦ (f i).1) =
      ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
       (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
       (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card,
       ∑ i : Fin k, match (f i).1 with | .pos τ => zeroLabelCount τ.1 | _ => 0) := by
  rw [nodeEdgeProfile_def]
  have h1 := countP_ofFn_eq_card w f (fun v ↦ decide (v = .neg)) stepNegOne fun i ↦ by
    have hs := congrArg Subtype.val (f i).2
    cases hf : (f i).1 <;> rw [hf] at hs <;>
      simp_all [PosChildVal.step_neg, PosChildVal.step_zero, PosChildVal.step_pos,
        Subtype.ext_iff, stepNegOne_val] <;> omega
  have h2 := countP_ofFn_eq_card w f (fun v ↦ decide (v = .zero)) stepZero fun i ↦ by
    have hs := congrArg Subtype.val (f i).2
    cases hf : (f i).1 <;> rw [hf] at hs <;>
      simp_all [PosChildVal.step_neg, PosChildVal.step_zero, PosChildVal.step_pos,
        Subtype.ext_iff, stepZero_val] <;> omega
  have h3 := countP_ofFn_eq_card w f
      (fun v ↦ match v with | .pos _ => true | _ => false) stepPosOne fun i ↦ by
    have hs := congrArg Subtype.val (f i).2
    cases hf : (f i).1 <;> rw [hf] at hs <;>
      simp_all [PosChildVal.step_neg, PosChildVal.step_zero, PosChildVal.step_pos,
        Subtype.ext_iff, stepPosOne_val] <;> omega
  have h4 : ((List.ofFn fun i : Fin k ↦ (f i).1).map
      fun v ↦ match v with | .pos τ => zeroLabelCount τ.1 | _ => 0).sum =
      ∑ i : Fin k, match (f i).1 with | .pos τ => zeroLabelCount τ.1 | _ => 0 := by
    rw [list_sum_eq_fin_sum']
    exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i ↦ by
      simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private theorem tsum_step_fiber_zeroSum (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {k : ℕ} (w : Fin k → Step) (c₀ : ℕ) :
    (∑' f : (∀ i : Fin k, {v : PosChildVal // v.step = w i}),
      (∏ i : Fin k, match (f i).1 with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1) *
        if (∑ i : Fin k, match (f i).1 with | .pos τ => zeroLabelCount τ.1 | _ => 0) = c₀
        then 1 else 0) =
      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm)
        (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card c₀ := by
  classical
  let S := Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have hne_pos : ∀ i : {i : Fin k // i ∉ S},
      Subsingleton {v : PosChildVal // v.step = w i.1} ∧
      Nonempty {v : PosChildVal // v.step = w i.1} := by
    intro ⟨i, hi⟩
    have hw : w i ≠ stepPosOne := by simpa [S] using hi
    rcases (w i).2 with h1 | h0 | h2
    · have hwi : w i = stepNegOne := Subtype.ext (by simp [stepNegOne_val, h1])
      refine ⟨⟨fun ⟨va, hva⟩ ⟨vb, hvb⟩ ↦ Subtype.ext ?_⟩,
        ⟨⟨.neg, by simp [hwi]⟩⟩⟩
      have ha : (va.step : ℤ) = -1 :=
        (congrArg Subtype.val (hva.trans hwi)).trans (by simp [stepNegOne_val])
      have hb : (vb.step : ℤ) = -1 :=
        (congrArg Subtype.val (hvb.trans hwi)).trans (by simp [stepNegOne_val])
      cases va <;> cases vb <;>
        simp [PosChildVal.step_neg, PosChildVal.step_zero, PosChildVal.step_pos,
          stepNegOne_val, stepZero_val, stepPosOne_val] at ha hb; rfl
    · have hwi : w i = stepZero := Subtype.ext (by simp [stepZero_val, h0])
      refine ⟨⟨fun ⟨va, hva⟩ ⟨vb, hvb⟩ ↦ Subtype.ext ?_⟩,
        ⟨⟨.zero, by simp [hwi]⟩⟩⟩
      have ha : (va.step : ℤ) = 0 :=
        (congrArg Subtype.val (hva.trans hwi)).trans (by simp [stepZero_val])
      have hb : (vb.step : ℤ) = 0 :=
        (congrArg Subtype.val (hvb.trans hwi)).trans (by simp [stepZero_val])
      cases va <;> cases vb <;>
        simp [PosChildVal.step_neg, PosChildVal.step_zero, PosChildVal.step_pos,
          stepNegOne_val, stepZero_val, stepPosOne_val] at ha hb; rfl
    · exact False.elim (hw (Subtype.ext (by simp [stepPosOne_val, h2])))
  let ePos : ∀ i : S, {v : PosChildVal // v.step = w i.1} ≃ PosTree := fun ⟨i, hi⟩ ↦
    have hw : w i = stepPosOne := (Finset.mem_filter.mp hi).2
    { toFun := fun ⟨v, hv⟩ ↦ match hv' : v with
        | .pos τ => τ
        | .neg => False.elim (by
          have h : (PosChildVal.neg.step : ℤ) = (stepPosOne : ℤ) :=
            (congrArg Subtype.val (hv' ▸ hv)).trans (congrArg Subtype.val hw)
          simp [PosChildVal.step_neg, stepPosOne_val] at h)
        | .zero => False.elim (by
          have h : (PosChildVal.zero.step : ℤ) = (stepPosOne : ℤ) :=
            (congrArg Subtype.val (hv' ▸ hv)).trans (congrArg Subtype.val hw)
          simp [PosChildVal.step_zero, stepPosOne_val] at h)
      invFun := fun τ ↦ ⟨.pos τ, by simp [hw]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        cases v with
        | pos _ => rfl
        | neg =>
          have h : (PosChildVal.neg.step : ℤ) = (stepPosOne : ℤ) :=
            (congrArg Subtype.val hv).trans (congrArg Subtype.val hw)
          simp [PosChildVal.step_neg, stepPosOne_val] at h
        | zero =>
          have h : (PosChildVal.zero.step : ℤ) = (stepPosOne : ℤ) :=
            (congrArg Subtype.val hv).trans (congrArg Subtype.val hw)
          simp [PosChildVal.step_zero, stepPosOne_val] at h
      right_inv := fun _ ↦ rfl }
  let eSplit :
      (∀ i : Fin k, {v : PosChildVal // v.step = w i}) ≃
        (Fin S.card → PosTree) ×
          (∀ i : {i : Fin k // i ∉ S}, {v : PosChildVal // v.step = w i.1}) :=
    { toFun := fun f ↦ (fun j ↦ ePos (eS.symm j) (f (eS.symm j).1), fun i ↦ f i.1)
      invFun := fun p i ↦
        if hi : i ∈ S then (ePos ⟨i, hi⟩).symm (p.1 (eS ⟨i, hi⟩)) else p.2 ⟨i, hi⟩
      left_inv := fun f ↦ funext fun i ↦ by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]
          rw [congrArg (fun j : S ↦ ePos j (f j.1)) (eS.symm_apply_apply ⟨i, hi⟩)]
          exact (ePos ⟨i, hi⟩).symm_apply_apply _
        · simp [hi]
      right_inv := fun ⟨p, q⟩ ↦ Prod.ext
        (funext fun j ↦ by
          have hj : (eS.symm j).1 ∈ S := (eS.symm j).2
          simp only [hj, ↓reduceDIte, eS.apply_symm_apply]
          exact (ePos (eS.symm j)).apply_symm_apply _)
        (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
  rw [← Equiv.tsum_eq eSplit.symm, tsum_prod']
  let q₀ : ∀ i : {i : Fin k // i ∉ S}, {v : PosChildVal // v.step = w i.1} :=
    fun i ↦ Classical.choice (hne_pos i).2
  have hsum_q : ∀ p : Fin S.card → PosTree,
      (∑' q : (∀ i : {i : Fin k // i ∉ S}, {v : PosChildVal // v.step = w i.1}),
        (∏ i : Fin k, match (eSplit.symm (p, q) i).1 with
          | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1) *
          if (∑ i : Fin k, match (eSplit.symm (p, q) i).1 with
            | .pos τ => zeroLabelCount τ.1 | _ => 0) = c₀ then 1 else 0) =
        (∏ j : Fin S.card, posExcLaw ξ η hξ₁ hξm (p j).1) *
          if (∑ j : Fin S.card, zeroLabelCount (p j).1) = c₀ then 1 else 0 := by
    intro p
    rw [tsum_eq_single q₀
      (fun q hq ↦ False.elim (hq (funext fun i ↦ (hne_pos i).1.elim _ _)))]
    have hnotS : ∀ i ∈ Finset.univ.filter (· ∉ S),
        (match (eSplit.symm (p, q₀) i).1 with
          | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1) = 1 ∧
        (match (eSplit.symm (p, q₀) i).1 with
          | .pos τ => zeroLabelCount τ.1 | _ => 0) = 0 := by
      intro i hi
      have hw : w i ≠ stepPosOne := by simpa [S] using (Finset.mem_filter.mp hi).2
      have hstep := (eSplit.symm (p, q₀) i).2
      cases hval : (eSplit.symm (p, q₀) i).1 with
      | neg | zero => exact ⟨rfl, rfl⟩
      | pos τ => exfalso; apply hw; rw [← hstep, hval, PosChildVal.step_pos]
    have hmem_S : Finset.univ.filter (· ∈ S) = S := by ext x; simp
    have hprod_eq : (∏ i : Fin k, match (eSplit.symm (p, q₀) i).1 with
        | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1) =
        ∏ j : Fin S.card, posExcLaw ξ η hξ₁ hξm (p j).1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
        Finset.prod_eq_one (fun i hi ↦ (hnotS i hi).1), mul_one, hmem_S,
        ← Finset.prod_coe_sort S]
      exact Fintype.prod_equiv eS _ _ fun ⟨i, hi⟩ ↦ by simp [eSplit, ePos, hi]
    have hsum_eq : (∑ i : Fin k, match (eSplit.symm (p, q₀) i).1 with
        | .pos τ => zeroLabelCount τ.1 | _ => 0) =
        ∑ j : Fin S.card, zeroLabelCount (p j).1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
        Finset.sum_eq_zero (fun i hi ↦ (hnotS i hi).2), add_zero, hmem_S,
        ← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv eS _ _ fun ⟨i, hi⟩ ↦ by simp [eSplit, ePos, hi]
    rw [hprod_eq, hsum_eq]
  simp_rw [hsum_q]
  rw [tsum_iidPMF_subtype_posExcLaw ξ η hξ₁ hξm
    (f := fun x : Fin S.card → OrderedTree ℤ ↦
      if (∑ j : Fin S.card, zeroLabelCount (x j)) = c₀ then 1 else 0)]
  rw [pmfConvPower_nuPlusPMF_eq_iidPMF, PMF.toOuterMeasure_apply]
  refine tsum_congr fun p ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp; rfl

private def nodeTripleZero (u : List PosChildVal) : (ℕ × ℕ × ℕ) × ℕ :=
  let e := nodeEdgeProfile u
  ((e.1, e.2.1, e.2.2.1), e.2.2.2)

private theorem nodeWeightPMF_map_nodeTripleZero
    (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) :
    (nodeWeightPMF ξ η hξ₁ hξm).map nodeTripleZero =
      (etaStarPMF ξ η).bind fun t ↦
        (pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) t.2.2).map fun c ↦ (t, c) := by
  classical
  ext ⟨⟨r₀, b₀, a₀⟩, c₀⟩
  rw [PMF.map_apply, PMF.bind_apply]
  have hrhs :
      (∑' t : ℕ × ℕ × ℕ, etaStarPMF ξ η t *
          ((pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) t.2.2).map fun c ↦ (t, c))
            ((r₀, b₀, a₀), c₀)) =
        etaStarPMF ξ η (r₀, b₀, a₀) *
          pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) a₀ c₀ := by
    rw [tsum_eq_single (r₀, b₀, a₀) (fun t ht ↦ ?_)]
    · rw [PMF.map_apply, tsum_eq_single c₀ (fun c hc ↦ by simp [Ne.symm hc])]; simp
    · rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun c ↦ by
        have hne : ((r₀, b₀, a₀), c₀) ≠ (t, c) := fun h ↦ ht (congrArg Prod.fst h).symm
        simp [hne], mul_zero]
  rw [hrhs, etaStarPMF_apply, ← Equiv.tsum_eq listPosChildValEquiv.symm, tsum_sigma']
  have hlhs_k : ∀ k : ℕ,
      (∑' p : (Σ w : Fin k → Step, ∀ i : Fin k, {v : PosChildVal // v.step = w i}),
        if ((r₀, b₀, a₀), c₀) =
            nodeTripleZero (listPosChildValEquiv.symm ⟨k, p⟩) then
          nodeWeightPMF ξ η hξ₁ hξm (listPosChildValEquiv.symm ⟨k, p⟩) else 0) =
        ξ k * ∑' w : Fin k → Step,
          (if ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
              (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
              (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card) = (r₀, b₀, a₀)
            then η k w else 0) *
            pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) a₀ c₀ := by
    intro k; rw [tsum_sigma', ← ENNReal.tsum_mul_left]; refine tsum_congr fun w ↦ ?_
    have htriple : ∀ f : (∀ i : Fin k, {v : PosChildVal // v.step = w i}),
        nodeTripleZero (listPosChildValEquiv.symm ⟨k, w, f⟩) =
          (((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
            (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
            (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card),
           ∑ i : Fin k, match (f i).1 with | .pos τ => zeroLabelCount τ.1 | _ => 0) := by
      intro f; dsimp only [nodeTripleZero, listPosChildValEquiv, Equiv.coe_fn_symm_mk]
      rw [nodeEdgeProfile_ofFn]
    change (∑' f : (∀ i : Fin k, {v : PosChildVal // v.step = w i}),
      if ((r₀, b₀, a₀), c₀) = nodeTripleZero (listPosChildValEquiv.symm ⟨k, w, f⟩) then
        nodeWeightPMF ξ η hξ₁ hξm (List.ofFn fun i ↦ (f i).1) else 0) = _
    simp_rw [htriple, nodeWeightPMF_apply, nodeWeight_ofFn]
    by_cases hw : ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
        (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
        (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card) = (r₀, b₀, a₀)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn)]
      have ha₀ : (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card = a₀ := by
        simpa using congrArg (·.2.2) hw
      have hcongr :
          (∑' f : (∀ i : Fin k, {v : PosChildVal // v.step = w i}),
            if ((r₀, b₀, a₀), c₀) = ((r₀, b₀, a₀),
                ∑ i : Fin k, match (f i).1 with | .pos τ => zeroLabelCount τ.1 | _ => 0)
            then (ξ k * η k w) * ∏ i : Fin k,
              (match (f i).1 with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1) else 0) =
          (ξ k * η k w) * ∑' f : (∀ i : Fin k, {v : PosChildVal // v.step = w i}),
            (∏ i : Fin k,
              match (f i).1 with | .pos τ => posExcLaw ξ η hξ₁ hξm τ.1 | _ => 1) *
              if (∑ i : Fin k, match (f i).1 with
                | .pos τ => zeroLabelCount τ.1 | _ => 0) = c₀ then 1 else 0 := by
        rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun f ↦ ?_
        by_cases hc : (∑ i : Fin k, match (f i).1 with
            | .pos τ => zeroLabelCount τ.1 | _ => 0) = c₀
        · have hc1 : ((r₀, b₀, a₀), c₀) = ((r₀, b₀, a₀),
              ∑ i : Fin k, match (f i).1 with | .pos τ => zeroLabelCount τ.1 | _ => 0) :=
            Prod.ext rfl hc.symm
          simp only [hc1, hc, ↓reduceIte, mul_one]
        · have hc2 : ((r₀, b₀, a₀), c₀) ≠ ((r₀, b₀, a₀),
              ∑ i : Fin k, match (f i).1 with | .pos τ => zeroLabelCount τ.1 | _ => 0) :=
            fun h ↦ hc (congrArg Prod.snd h).symm
          simp only [hc2, hc, ↓reduceIte, mul_zero]
      rw [hw, hcongr, tsum_step_fiber_zeroSum ξ η hξ₁ hξm w c₀, ha₀]; ring
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw), zero_mul, mul_zero]
      refine tsum_eq_zero_iff.mpr fun f ↦ ?_
      have hne : ((r₀, b₀, a₀), c₀) ≠
          (((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
            (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
            (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card),
           ∑ i : Fin k, match (f i).1 with | .pos τ => zeroLabelCount τ.1 | _ => 0) :=
        fun h ↦ hw (congrArg Prod.fst h).symm
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne)]
  have hgoal :
      (∑' k : ℕ,
        ∑' p : (Σ w : Fin k → Step, ∀ i : Fin k, {v : PosChildVal // v.step = w i}),
        if ((r₀, b₀, a₀), c₀) = nodeTripleZero (listPosChildValEquiv.symm ⟨k, p⟩) then
          nodeWeightPMF ξ η hξ₁ hξm (listPosChildValEquiv.symm ⟨k, p⟩) else 0) =
      (∑' k : ℕ, ξ k * ∑' w : Fin k → Step,
        if ((Finset.univ.filter fun i : Fin k ↦ w i = stepNegOne).card,
            (Finset.univ.filter fun i : Fin k ↦ w i = stepZero).card,
            (Finset.univ.filter fun i : Fin k ↦ w i = stepPosOne).card) = (r₀, b₀, a₀)
        then η k w else 0) * pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) a₀ c₀ := by
    refine (tsum_congr hlhs_k).trans ?_
    simp_rw [ENNReal.tsum_mul_right, ← mul_assoc, ENNReal.tsum_mul_right]
  convert hgoal

private theorem pmfConvPower_add {α : Type*} [AddCommMonoid α] (p : PMF α) (m n : ℕ) :
    pmfConvPower p (m + n) =
      (pmfConvPower p m).bind fun s ↦ (pmfConvPower p n).map fun x ↦ s + x := by
  classical
  induction n with
  | zero =>
    have hpm : ∀ s : α, (PMF.pure (0 : α)).map (fun x ↦ s + x) = PMF.pure s := fun s ↦ by
      ext y; rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single (0 : α) (fun b hb ↦ by
        simp [PMF.pure_apply, hb])]
      simp [PMF.pure_apply, eq_comm]
    simp_rw [add_zero, pmfConvPower_zero, hpm]; exact (PMF.bind_pure _).symm
  | succ n ih =>
    rw [← add_assoc, pmfConvPower_succ, ih, pmfConvPower_succ, PMF.bind_bind]
    congr 1; funext s; rw [PMF.bind_map, PMF.map_bind]
    congr 1; funext x; rw [PMF.map_comp]; simp only [Function.comp_def, add_assoc]

private theorem pmfConvPower_nodeTriple_bind
    (α : PMF (ℕ × ℕ × ℕ)) (β : PMF ℕ) (n : ℕ) :
    pmfConvPower (α.bind fun t ↦ (pmfConvPower β t.2.2).map fun c ↦ (t, c)) n =
      (pmfConvPower α n).bind fun t ↦ (pmfConvPower β t.2.2).map fun c ↦ (t, c) := by
  induction n with
  | zero =>
    ext ⟨t, c⟩; simp only [pmfConvPower_zero, PMF.pure_bind, PMF.map_apply, PMF.pure_apply]
    rw [tsum_eq_single (0 : ℕ) (fun x hx ↦ by simp [pmfConvPower_zero, PMF.pure_apply, hx])]
    by_cases ht : t = 0 <;> by_cases hc : c = 0 <;> simp [ht, hc, Prod.zero_eq_mk]
  | succ n ih =>
    rw [pmfConvPower_succ, ih, pmfConvPower_succ, PMF.bind_bind, PMF.bind_bind]
    congr 1; funext t₁; rw [PMF.bind_map]; dsimp only [Function.comp_def]
    have hcomm :
        (pmfConvPower β t₁.2.2).bind (fun c₁ ↦
          (α.bind fun t₂ ↦ (pmfConvPower β t₂.2.2).map fun c₂ ↦ (t₂, c₂)).map
            fun x ↦ (t₁, c₁) + x) =
          α.bind fun t₂ ↦ (pmfConvPower β t₁.2.2).bind fun c₁ ↦
            (pmfConvPower β t₂.2.2).map fun c₂ ↦ (t₁ + t₂, c₁ + c₂) := by
      rw [PMF.bind_comm]; congr 1; funext c₁; rw [PMF.map_bind]
      congr 1; funext t₂; rw [PMF.map_comp]; rfl
    rw [hcomm, PMF.bind_map]; congr 1; funext t₂
    dsimp only [Function.comp_def]
    have hadd : (pmfConvPower β t₁.2.2).bind (fun c₁ ↦
        (pmfConvPower β t₂.2.2).map fun c₂ ↦ (t₁ + t₂, c₁ + c₂)) =
        (pmfConvPower β (t₁.2.2 + t₂.2.2)).map fun c ↦ (t₁ + t₂, c) := by
      rw [pmfConvPower_add, PMF.map_bind]; congr 1; funext c₁; rw [PMF.map_comp]; rfl
    have hsnd : (t₁ + t₂).2.2 = t₁.2.2 + t₂.2.2 := rfl
    rw [hsnd]; exact hadd

/-- Joint law of `(neg, zero, pos)` and `zeroLabelCount` sum across `N` i.i.d. draws from
`nodeWeightPMF`. -/
theorem iidPMF_nodeWeightPMF_profile_prob (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (N r b a c : ℕ) :
    (iidPMF (nodeWeightPMF ξ η hξ₁ hξm) N).toOuterMeasure
        {y : Fin N → List PosChildVal | (∑ j : Fin N, nodeEdgeProfile (y j)) = (r, b, a, c)} =
      pmfConvPower (etaStarPMF ξ η) N (r, b, a) *
        pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) a c := by
  classical
  have hev :
      {y : Fin N → List PosChildVal | (∑ j : Fin N, nodeEdgeProfile (y j)) = (r, b, a, c)} =
      {y : Fin N → List PosChildVal |
        (∑ j : Fin N, nodeTripleZero (y j)) = ((r, b, a), c)} := by
    ext y; simp only [Set.mem_ofPred_eq]
    have hsum : (∑ j : Fin N, nodeTripleZero (y j)) =
        (((∑ j : Fin N, nodeEdgeProfile (y j)).1,
          (∑ j : Fin N, nodeEdgeProfile (y j)).2.1,
          (∑ j : Fin N, nodeEdgeProfile (y j)).2.2.1),
         (∑ j : Fin N, nodeEdgeProfile (y j)).2.2.2) := by
      simp_rw [sum_prod4_eq]
      have hgen : ∀ s : Finset (Fin N),
          (∑ j ∈ s, nodeTripleZero (y j)) =
            (((∑ j ∈ s, (nodeEdgeProfile (y j)).1), (∑ j ∈ s, (nodeEdgeProfile (y j)).2.1),
              (∑ j ∈ s, (nodeEdgeProfile (y j)).2.2.1)),
             (∑ j ∈ s, (nodeEdgeProfile (y j)).2.2.2)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp; rfl
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, ih]
          simp only [Finset.sum_insert hj, nodeTripleZero, Prod.mk_add_mk]
      exact hgen Finset.univ
    rw [hsum]
    constructor <;> intro h
    · rw [h]
    · rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      rcases Prod.ext_iff.mp h1 with ⟨h11, h12⟩
      rcases Prod.ext_iff.mp h12 with ⟨h121, h122⟩
      exact Prod.ext h11 (Prod.ext h121 (Prod.ext h122 h2))
  rw [hev, ← pmfConvPower_map_eq_iidPMF, nodeWeightPMF_map_nodeTripleZero,
    pmfConvPower_nodeTriple_bind, PMF.bind_apply]
  rw [tsum_eq_single (r, b, a) (fun t ht ↦ ?_)]
  · rw [PMF.map_apply, tsum_eq_single c (fun x hx ↦ by simp [Ne.symm hx])]; simp
  · rw [PMF.map_apply]
    have h0 : (∑' x : ℕ, if ((r, b, a), c) = (t, x)
        then pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) t.2.2 x else 0) = 0 :=
      tsum_eq_zero_iff.mpr fun x ↦ by
        have hne : ((r, b, a), c) ≠ (t, x) := fun h ↦ ht (congrArg Prod.fst h).symm
        simp [hne]
    convert mul_eq_zero_of_right _ h0

private def splitBySlot {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | n :: ns, xs => xs.take n :: splitBySlot ns (xs.drop n)

private theorem splitBySlot_map_flatMap {α : Type*} (ls : List (List α)) :
    splitBySlot (ls.map List.length) ls.flatten = ls := by
  induction ls with
  | nil => simp [splitBySlot]
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, splitBySlot]
    rw [List.take_left' (by simp), List.drop_left' (by simp), ih]

private theorem graftAtLabel_one_posTree' (τ : PosTree) (subs : List PosTree)
    (hlen : subs.length = zeroLabelCount τ.1) :
    let res := (graftAtLabel 1 (shiftTree 1 τ.1) (subs.map Subtype.val)).1
    IsWellIncrement res ∧ res.label = 2 ∧ AllLabels (0 ≤ ·) res ∧ LeavesAtLabel 0 res := by
  have hneg := (isPosExcursion_def τ.1).mp τ.2
  have hwl := (isWellLabelled_iff 1 τ.1).mp hneg.1
  have hinc_t0 := isWellIncrement_shiftTree 1 hwl.2
  have hlbl_t0 : (shiftTree 1 τ.1).label = 2 := by simp [hwl.1]
  have hge_t0 : AllLabels (1 ≤ ·) (shiftTree 1 τ.1) :=
    allLabels_mono (fun _ h ↦ by omega) (allLabels_shiftTree_add 1 _ hneg.2.1)
  have hleaves_t0 : LeavesAtLabel 1 (shiftTree 1 τ.1) := by
    simpa using leavesAtLabel_shiftTree_add 1 0 τ.1 hneg.2.2
  have hlen' : (subs.map Subtype.val).length = vertexLabelCount 1 (shiftTree 1 τ.1) := by
    have hv := vertexLabelCount_shiftTree 1 0 τ.1; rw [zero_add] at hv
    rw [List.length_map, hlen, zeroLabelCount_def, hv]
  have hsubs_wl : ∀ s ∈ subs.map Subtype.val, IsWellLabelled 1 s := fun s hs ↦ by
    rcases List.mem_map.mp hs with ⟨⟨s, hs'⟩, _, rfl⟩
    exact ((isPosExcursion_def s).mp hs').1
  have gp := graftAtLabel_props 1 (shiftTree 1 τ.1) hleaves_t0 (subs.map Subtype.val)
    hlen' hsubs_wl
  have hlbl_res : (graftAtLabel 1 (shiftTree 1 τ.1) (subs.map Subtype.val)).1.label = 2 := by
    rw [← truncateTree_label 1, gp.1, hlbl_t0]
  have hall_1_0 : ∀ res : OrderedTree ℤ,
      AllLabels (1 ≤ ·) (truncateTree 1 res) →
      (∀ s ∈ collectAtLabel 1 res, IsPosExcursion s) →
      AllLabels (0 ≤ ·) res ∧ LeavesAtLabel 0 res := by
    intro res htr_ge hcol_pos; induction res using OrderedTree.ind with
    | node l cs ih =>
      by_cases hl1 : l = 1
      · have hpos := (isPosExcursion_def _).mp (hcol_pos (.node l cs) (by
          simp [collectAtLabel_node, hl1]))
        exact ⟨hpos.2.1, hpos.2.2⟩
      · rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl1), allLabels_node_iff]
          at htr_ge
        rw [collectAtLabel_node, ite_eq_right_iff.mpr (fun h ↦ absurd h hl1)] at hcol_pos
        have hsubs : ∀ c ∈ cs, AllLabels (0 ≤ ·) c ∧ LeavesAtLabel 0 c := fun c hc ↦
          ih c hc (htr_ge.2 _ (List.mem_map_of_mem hc))
            (fun s hs ↦ hcol_pos s (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hc, hs⟩))
        rw [allLabels_node_iff, leavesAtLabel_node_iff]
        exact ⟨⟨by omega, fun c hc ↦ (hsubs c hc).1⟩,
          ⟨fun h ↦ absurd h (by omega), fun c hc ↦ (hsubs c hc).2⟩⟩
  have hge_col := hall_1_0 _ (by rw [gp.1]; exact hge_t0) (by
    rw [gp.2.1]; intro s hs; rcases List.mem_map.mp hs with ⟨⟨s, hs'⟩, _, rfl⟩; exact hs')
  exact ⟨gp.2.2.1 hinc_t0, hlbl_res, hge_col.1, hge_col.2⟩

private theorem posTreeChildrenData_slot_info {cs : List (OrderedTree ℤ)}
    (ht : IsPosExcursion (.node 1 cs)) {i : ℕ} (hi : i < cs.length) :
    let p := (posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])
    p.2.1.length = p.1.slotLen ∧
      ((cs[i].label = 0 ∧ p.1 = .neg ∧ p.2.1 = []) ∨
       (cs[i].label = 1 ∧ p.1 = .zero ∧ p.2.1.map Subtype.val = [cs[i]]) ∨
       (cs[i].label = 2 ∧ ∃ (τ : PosTree),
         τ.1 = shiftTree (-1) (truncateTree 1 cs[i]) ∧ p.1 = .pos τ ∧
         p.2.1.map Subtype.val = collectAtLabel 1 cs[i])) := by
  have hwl := (isWellLabelled_iff 1 _).mp ((isPosExcursion_def _).mp ht).1
  have hc_mem := List.getElem_mem hi
  have hc_inc := ((isWellIncrement_node_iff 1 cs).mp hwl.2 _ hc_mem).2
  have hc_ge := allLabels_ge_child ((isPosExcursion_def _).mp ht).2.1 hc_mem
  have hc_lv := (((leavesAtLabel_node_iff 0 1 cs).mp ((isPosExcursion_def _).mp ht).2.2).2 _
    hc_mem)
  have hstep := ((isWellIncrement_node_iff 1 cs).mp hwl.2 _ hc_mem).1
  by_cases h0 : cs[i].label = 0
  · have hd := posTreeChildrenData_getElem_neg ht hi h0
    refine ⟨by simp [hd.1, hd.2, PosChildVal.slotLen_neg], Or.inl ⟨h0, hd.1, hd.2⟩⟩
  · by_cases h1 : cs[i].label = 1
    · have hd := posTreeChildrenData_getElem_zero ht hi h1 hc_inc hc_ge hc_lv
      refine ⟨by simp [hd.1, hd.2, PosChildVal.slotLen_zero],
        Or.inr (Or.inl ⟨h1, hd.1, ?_⟩)⟩
      simp [hd.2]
    · have h2 : cs[i].label = 2 := by omega
      have hd := posTreeChildrenData_getElem_pos ht hi h2 hc_inc hc_ge hc_lv
      have hlen : ((posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])).2.1.length =
          ((posTreeChildrenData ⟨.node 1 cs, ht⟩)[i]'(by simp [hi])).1.slotLen := by
        rw [hd.1, hd.2]
        simp [PosChildVal.slotLen_pos, length_collectAtLabel_one_eq_zeroLabelCount]
      refine ⟨hlen, Or.inr (Or.inr ⟨h2, ⟨shiftTree (-1) (truncateTree 1 cs[i]),
        isPosExcursion_shift_truncateTree_one hc_inc hc_ge h2⟩, rfl, hd.1, ?_⟩)⟩
      rw [hd.2, List.map_map]; simp

private theorem posTreeToCode_injective : Function.Injective posTreeToCode := by
  have haux : ∀ n (t₁ t₂ : PosTree), numVertices t₁.1 = n →
      posTreeToCode t₁ = posTreeToCode t₂ → t₁ = t₂ := by
    intro n; refine Nat.strongRecOn n fun n ih t₁ t₂ hn heq ↦ ?_
    subst hn; rcases t₁ with ⟨t₁v, h₁⟩; rcases t₂ with ⟨t₂v, h₂⟩
    cases t₁v with | node l₁ cs₁ => cases t₂v with | node l₂ cs₂ =>
    have hl₁ : l₁ = 1 := ((isWellLabelled_iff 1 _).mp ((isPosExcursion_def _).mp h₁).1).1
    have hl₂ : l₂ = 1 := ((isWellLabelled_iff 1 _).mp ((isPosExcursion_def _).mp h₂).1).1
    subst hl₁ hl₂
    have hce := congrArg Subtype.val heq
    rw [posTreeToCode_eq, posTreeToCode_eq] at hce
    let d₁ := posTreeChildrenData ⟨.node 1 cs₁, h₁⟩
    let d₂ := posTreeChildrenData ⟨.node 1 cs₂, h₂⟩
    have hfst : d₁.map Prod.fst = d₂.map Prod.fst :=
      (OrderedTree.node.injEq _ _ _ _).mp hce |>.1
    have hflat : (d₁.flatMap fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1) =
        (d₂.flatMap fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1) := by
      have h := (OrderedTree.node.injEq _ _ _ _).mp hce |>.2
      change (d₁.flatMap fun p ↦ p.2.1.attach.map fun x ↦ (posTreeToCode x.1).1) =
        (d₂.flatMap fun p ↦ p.2.1.attach.map fun x ↦ (posTreeToCode x.1).1) at h
      have h1 : (fun p : PosChildVal × {subs : List PosTree //
            ∀ s ∈ subs, numVertices s.1 < numVertices (OrderedTree.node 1 cs₁)} ↦
            p.2.1.attach.map fun x ↦ (posTreeToCode x.1).1) =
          (fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1) :=
        funext fun p ↦ list_attach_map_eq p.2.1 (fun s ↦ (posTreeToCode s).1)
      have h2 : (fun p : PosChildVal × {subs : List PosTree //
            ∀ s ∈ subs, numVertices s.1 < numVertices (OrderedTree.node 1 cs₂)} ↦
            p.2.1.attach.map fun x ↦ (posTreeToCode x.1).1) =
          (fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1) :=
        funext fun p ↦ list_attach_map_eq p.2.1 (fun s ↦ (posTreeToCode s).1)
      change List.flatMap _ d₁ = List.flatMap _ d₂ at h; rwa [h1, h2] at h
    have hlen12 : cs₁.length = cs₂.length := by
      simpa [d₁, d₂] using congrArg List.length hfst
    have hls_eq :
        (d₁.map fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1) =
        (d₂.map fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1) := by
      let ls₁ := d₁.map fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1
      let ls₂ := d₂.map fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1
      have hlens : ls₁.map List.length = ls₂.map List.length := by
        have h1 : ls₁.map List.length = (d₁.map Prod.fst).map PosChildVal.slotLen :=
          List.ext_getElem (by simp [ls₁]) fun i hi _ ↦ by
            simpa [ls₁, d₁] using
              (posTreeChildrenData_slot_info h₁ (by simpa [ls₁, d₁] using hi)).1
        have h2 : ls₂.map List.length = (d₂.map Prod.fst).map PosChildVal.slotLen :=
          List.ext_getElem (by simp [ls₂]) fun i hi _ ↦ by
            simpa [ls₂, d₂] using
              (posTreeChildrenData_slot_info h₂ (by simpa [ls₂, d₂] using hi)).1
        rw [h1, h2, hfst]
      have hflat' : ls₁.flatten = ls₂.flatten := by
        simpa [ls₁, ls₂, list_flatMap_eq_flatten_map] using hflat
      calc ls₁ = splitBySlot (ls₁.map List.length) ls₁.flatten :=
            (splitBySlot_map_flatMap ls₁).symm
        _ = splitBySlot (ls₂.map List.length) ls₂.flatten := by rw [hlens, hflat']
        _ = ls₂ := splitBySlot_map_flatMap ls₂
    have hcs_eq : cs₁ = cs₂ := by
      refine List.ext_getElem hlen12 fun i hi1 hi2 ↦ ?_
      have hs1 := posTreeChildrenData_slot_info h₁ hi1
      have hs2 := posTreeChildrenData_slot_info h₂ hi2
      have hfst_i :
          (d₁[i]'(by simpa [d₁] using hi1)).1 = (d₂[i]'(by simpa [d₂] using hi2)).1 := by
        have h := congrArg (fun l ↦ l[i]?) hfst
        rwa [List.getElem?_eq_getElem (by simpa [d₁] using hi1),
          List.getElem?_eq_getElem (by simpa [d₂] using hi2),
          List.getElem_map, List.getElem_map, Option.some.injEq] at h
      have hls_i :
          ((d₁[i]'(by simpa [d₁] using hi1)).2.1.map fun s ↦ (posTreeToCode s).1) =
          ((d₂[i]'(by simpa [d₂] using hi2)).2.1.map fun s ↦ (posTreeToCode s).1) := by
        have h := congrArg (fun l ↦ l[i]?) hls_eq
        rwa [List.getElem?_eq_getElem (by simpa [d₁] using hi1),
          List.getElem?_eq_getElem (by simpa [d₂] using hi2),
          List.getElem_map, List.getElem_map, Option.some.injEq] at h
      rcases hs1.2 with
          ⟨h01, hf1, hb1⟩ | ⟨h11, hf1, hb1⟩ | ⟨h21, τ₁, hτ1, hf1, hb1⟩ <;>
        rcases hs2.2 with
          ⟨h02, hf2, hb2⟩ | ⟨h12, hf2, hb2⟩ | ⟨h22, τ₂, hτ2, hf2, hb2⟩
      all_goals try (exfalso; rw [hf1, hf2] at hfst_i; cases hfst_i; done)
      · have hlv1 :=
          (((leavesAtLabel_node_iff 0 1 cs₁).mp ((isPosExcursion_def _).mp h₁).2.2).2 _
            (List.getElem_mem hi1))
        have hlv2 :=
          (((leavesAtLabel_node_iff 0 1 cs₂).mp ((isPosExcursion_def _).mp h₂).2.2).2 _
            (List.getElem_mem hi2))
        cases hc1 : cs₁[i] with | node a1 b1 => cases hc2 : cs₂[i] with | node a2 b2 =>
        have ha1 : a1 = 0 := by simpa [hc1] using h01
        have ha2 : a2 = 0 := by simpa [hc2] using h02
        have hb1' : b1 = [] := (leavesAtLabel_node_iff 0 a1 b1).mp (hc1 ▸ hlv1) |>.1 ha1
        have hb2' : b2 = [] := (leavesAtLabel_node_iff 0 a2 b2).mp (hc2 ▸ hlv2) |>.1 ha2
        subst ha1 ha2 hb1' hb2'; rfl
      · have hd1_sub : (d₁[i]'(by simpa [d₁] using hi1)).2.1.length = 1 := by
          simpa using congrArg List.length hb1
        have hd2_sub : (d₂[i]'(by simpa [d₂] using hi2)).2.1.length = 1 := by
          simpa using congrArg List.length hb2
        rcases List.length_eq_one_iff.mp hd1_sub with ⟨s₁, hs₁_eq⟩
        rcases List.length_eq_one_iff.mp hd2_sub with ⟨s₂, hs₂_eq⟩
        have hs₁_eq' : ((posTreeChildrenData ⟨.node 1 cs₁, h₁⟩)[i]'(by
            simpa using hi1)).2.1 = [s₁] := hs₁_eq
        have hs₂_eq' : ((posTreeChildrenData ⟨.node 1 cs₂, h₂⟩)[i]'(by
            simpa using hi2)).2.1 = [s₂] := hs₂_eq
        rw [hs₁_eq'] at hb1; rw [hs₂_eq'] at hb2
        dsimp only [d₁, d₂] at hls_i; rw [hs₁_eq', hs₂_eq'] at hls_i
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hls_i hb1 hb2
        have hlt := numVertices_mem_lt (l := 1) (List.getElem_mem hi1)
        have hseq := ih _ (by simpa [hb1] using hlt) s₁ s₂ rfl (Subtype.ext hls_i)
        rw [← hb1, ← hb2, congrArg Subtype.val hseq]
      · rw [hf1, hf2] at hfst_i
        have hτeq : τ₁.1 = τ₂.1 := congrArg Subtype.val (PosChildVal.pos.inj hfst_i)
        have htr : truncateTree 1 cs₁[i] = truncateTree 1 cs₂[i] := by
          have h := congrArg (shiftTree 1) (hτ1.symm.trans (hτeq.trans hτ2))
          simpa [shiftTree_shiftTree] using h
        have hcol_len :
            (collectAtLabel 1 cs₁[i]).length = (collectAtLabel 1 cs₂[i]).length := by
          have := congrArg List.length hls_i
          simpa [← hb1, ← hb2] using this
        have hcol : collectAtLabel 1 cs₁[i] = collectAtLabel 1 cs₂[i] := by
          refine List.ext_getElem hcol_len fun j hj1 hj2 ↦ ?_
          have hlb1 := congrArg List.length hb1; simp only [List.length_map] at hlb1
          have hlb2 := congrArg List.length hb2; simp only [List.length_map] at hlb2
          have hj1' : j < ((posTreeChildrenData ⟨.node 1 cs₁, h₁⟩)[i]'(by
              simpa using hi1)).2.1.length := hlb1.symm ▸ hj1
          have hj2' : j < ((posTreeChildrenData ⟨.node 1 cs₂, h₂⟩)[i]'(by
              simpa using hi2)).2.1.length := hlb2.symm ▸ hj2
          have hjc := congrArg (fun l ↦ l[j]?) hls_i
          rw [List.getElem?_eq_getElem (by simpa [d₁] using hj1'),
            List.getElem?_eq_getElem (by simpa [d₂] using hj2'),
            List.getElem_map, List.getElem_map, Option.some.injEq] at hjc
          have hv1 := congrArg (fun l ↦ l[j]?) hb1
          have hv2 := congrArg (fun l ↦ l[j]?) hb2
          rw [List.getElem?_eq_getElem (by simp [hj1']),
            List.getElem?_eq_getElem hj1, List.getElem_map, Option.some.injEq] at hv1
          rw [List.getElem?_eq_getElem (by simp [hj2']),
            List.getElem?_eq_getElem hj2, List.getElem_map, Option.some.injEq] at hv2
          have hlt := (numVertices_collectAtLabel_le 1 (t := cs₁[i])
              (List.getElem_mem hj1)).trans_lt (numVertices_mem_lt (l := 1) (List.getElem_mem hi1))
          have hseq := ih _ (by simpa [← hv1] using hlt) _ _ rfl (Subtype.ext hjc)
          rw [← hv1, ← hv2, congrArg Subtype.val hseq]
        have hr1 := graftAtLabel_roundtrip 1 cs₁[i]
        have hr2 := graftAtLabel_roundtrip 1 cs₂[i]
        rw [htr, hcol] at hr1; exact congrArg Prod.fst (hr1.symm.trans hr2)
    exact Subtype.ext (congrArg (OrderedTree.node 1) hcs_eq)
  exact fun t₁ t₂ h ↦ haux (numVertices t₁.1) t₁ t₂ rfl h

private theorem posTreeToCode_surjective : Function.Surjective posTreeToCode := by
  have haux : ∀ n (u : ValidDegTree (List PosChildVal) posNodeDeg),
      numVertices u.1 = n → ∃ t : PosTree, posTreeToCode t = u := by
    intro n; refine Nat.strongRecOn n fun n ih u hn ↦ ?_
    subst hn; rcases u with ⟨u_val, hu⟩; cases u_val with | node v cs =>
    have hvn := isValidDegTree_node.mp hu
    have hcs_pre : ∀ c ∈ cs, ∃ t : PosTree, (posTreeToCode t).1 = c := fun c hc ↦ by
      obtain ⟨t, ht⟩ := ih _ (numVertices_mem_lt hc) ⟨c, hvn.2 c hc⟩ rfl
      exact ⟨t, congrArg Subtype.val ht⟩
    have hbuild : ∀ (vs : List PosChildVal) (cs' : List (OrderedTree (List PosChildVal))),
        cs'.length = posNodeDeg vs →
        (∀ c ∈ cs', ∃ t : PosTree, (posTreeToCode t).1 = c) →
        ∃ ds : List (OrderedTree ℤ),
          ds.length = vs.length ∧
          (∀ d ∈ ds, IsWellIncrement d ∧ AllLabels (0 ≤ ·) d ∧ LeavesAtLabel 0 d ∧
            (d.label = 0 ∨ d.label = 1 ∨ d.label = 2)) ∧
          ∀ (ht_pos : IsPosExcursion (.node 1 ds)),
            (posTreeChildrenData ⟨.node 1 ds, ht_pos⟩).map Prod.fst = vs ∧
            ((posTreeChildrenData ⟨.node 1 ds, ht_pos⟩).flatMap fun p ↦
              p.2.1.map fun s ↦ (posTreeToCode s).1) = cs' := by
      intro vs; induction vs with
      | nil =>
        intro cs' hlen _
        have hnil : cs' = [] := List.length_eq_zero_iff.mp (by simpa [posNodeDeg_def] using hlen)
        subst hnil
        refine ⟨[], rfl, fun _ h ↦ by simp at h, fun ht_pos ↦ ⟨?_, ?_⟩⟩
        · exact List.length_eq_zero_iff.mp (by simp)
        · rw [list_flatMap_eq_flatten_map]
          have h0 : ((posTreeChildrenData ⟨.node 1 [], ht_pos⟩).map fun p ↦
              p.2.1.map fun s ↦ (posTreeToCode s).1) = [] :=
            List.length_eq_zero_iff.mp (by simp)
          rw [h0]; rfl
      | cons a vs' ihv =>
        intro cs' hlen hpre
        rw [posNodeDeg_def, List.map_cons, List.sum_cons, ← posNodeDeg_def] at hlen
        let cs₁ := cs'.take a.slotLen; let cs₂ := cs'.drop a.slotLen
        have hcs12 : cs₁ ++ cs₂ = cs' := List.take_append_drop _ _
        have hlen1 : cs₁.length = a.slotLen := by rw [List.length_take]; omega
        have hlen2 : cs₂.length = posNodeDeg vs' := by rw [List.length_drop]; omega
        obtain ⟨ds', hds'_len, hds'_prop, hds'_data⟩ := ihv cs₂ hlen2 fun c hc ↦
          hpre c (List.mem_of_mem_drop hc)
        have buildHead : ∃ d₀ : OrderedTree ℤ,
            (IsWellIncrement d₀ ∧ AllLabels (0 ≤ ·) d₀ ∧ LeavesAtLabel 0 d₀ ∧
              (d₀.label = 0 ∨ d₀.label = 1 ∨ d₀.label = 2)) ∧
            ∀ (ht_pos : IsPosExcursion (.node 1 (d₀ :: ds'))),
              ((posTreeChildrenData ⟨.node 1 (d₀ :: ds'), ht_pos⟩)[0]'(by simp)).1 = a ∧
              (((posTreeChildrenData ⟨.node 1 (d₀ :: ds'), ht_pos⟩)[0]'(by simp)).2.1.map
                fun s ↦ (posTreeToCode s).1) = cs₁ := by
          cases a with
          | neg =>
            have hcs1_nil : cs₁ = [] := List.length_eq_zero_iff.mp
              (by simpa [PosChildVal.slotLen_neg] using hlen1)
            refine ⟨.node 0 [],
              ⟨by simp [isWellIncrement_node_iff], by simp [allLabels_node_iff],
              by simp [leavesAtLabel_node_iff], Or.inl rfl⟩, fun ht_pos ↦ ?_⟩
            have hd := posTreeChildrenData_getElem_neg ht_pos (i := 0) (by simp) rfl
            exact ⟨hd.1, by simp [hd.2, hcs1_nil]⟩
          | zero =>
            have hcs1_len : cs₁.length = 1 := by simpa [PosChildVal.slotLen_zero] using hlen1
            rcases List.length_eq_one_iff.mp hcs1_len with ⟨c₀, hc₀⟩
            obtain ⟨t₀, ht₀⟩ := hpre c₀ (by rw [← hcs12, hc₀]; simp)
            have hneg₀ := (isPosExcursion_def t₀.1).mp t₀.2
            have hwl₀ := (isWellLabelled_iff 1 t₀.1).mp hneg₀.1
            refine ⟨t₀.1, ⟨hwl₀.2, hneg₀.2.1, hneg₀.2.2, Or.inr (Or.inl hwl₀.1)⟩,
              fun ht_pos ↦ ?_⟩
            have hd := posTreeChildrenData_getElem_zero ht_pos (i := 0) (by simp) hwl₀.1
              hwl₀.2 hneg₀.2.1 hneg₀.2.2
            refine ⟨hd.1, ?_⟩
            have hs_sub :
                (posTreeChildrenData ⟨.node 1 (t₀.1 :: ds'), ht_pos⟩)[0].2.1 = [t₀] := by
              rw [hd.2]; exact congrArg (· :: []) (Subtype.ext rfl)
            rw [hs_sub, hc₀]; simp [ht₀]
          | pos τ =>
            have hcs1_len : cs₁.length = zeroLabelCount τ.1 := by
              simpa [PosChildVal.slotLen_pos] using hlen1
            choose f hf using fun c : {c // c ∈ cs₁} ↦ hpre c.1 (List.mem_of_mem_take c.2)
            let subs : List PosTree := cs₁.attach.map f
            have hsubs_len : subs.length = zeroLabelCount τ.1 := by simpa [subs] using hcs1_len
            have hg := graftAtLabel_one_posTree' τ subs hsubs_len
            let d₀ := (graftAtLabel 1 (shiftTree 1 τ.1) (subs.map Subtype.val)).1
            refine ⟨d₀, ⟨hg.1, hg.2.2.1, hg.2.2.2, Or.inr (Or.inr hg.2.1)⟩,
              fun ht_pos ↦ ?_⟩
            have hd := posTreeChildrenData_getElem_pos ht_pos (i := 0) (by simp) hg.2.1
              hg.1 hg.2.2.1 hg.2.2.2
            have hneg_τ := (isPosExcursion_def τ.1).mp τ.2
            have hleaves_t0 : LeavesAtLabel 1 (shiftTree 1 τ.1) := by
              simpa using leavesAtLabel_shiftTree_add 1 0 τ.1 hneg_τ.2.2
            have hlen' : (subs.map Subtype.val).length = vertexLabelCount 1 (shiftTree 1 τ.1) := by
              have hv := vertexLabelCount_shiftTree 1 0 τ.1; rw [zero_add] at hv
              rw [List.length_map, hsubs_len, zeroLabelCount_def, hv]
            have hsubs_wl : ∀ s ∈ subs.map Subtype.val, IsWellLabelled 1 s := fun s hs ↦ by
              rcases List.mem_map.mp hs with ⟨⟨s, hs'⟩, _, rfl⟩
              exact ((isPosExcursion_def s).mp hs').1
            have gp := graftAtLabel_props 1 (shiftTree 1 τ.1) hleaves_t0 (subs.map Subtype.val)
              hlen' hsubs_wl
            have htr_d₀ : shiftTree (-1) (truncateTree 1 d₀) = τ.1 := by
              change shiftTree (-1) (truncateTree 1 (graftAtLabel 1 (shiftTree 1 τ.1) _).1) = τ.1
              rw [gp.1, shiftTree_shiftTree]; simp
            have hcol_d₀ : collectAtLabel 1 d₀ = subs.map Subtype.val := gp.2.1
            refine ⟨by rw [hd.1]; congr 1; exact Subtype.ext htr_d₀, ?_⟩
            have hsub_eq :
                (posTreeChildrenData ⟨.node 1 (d₀ :: ds'), ht_pos⟩)[0].2.1 = subs := by
              refine List.ext_getElem (by rw [hd.2]; simp [hcol_d₀, subs]) fun j hj1 hj2 ↦ ?_
              apply Subtype.ext
              have hval : ((posTreeChildrenData ⟨.node 1 (d₀ :: ds'), ht_pos⟩)[0].2.1.map
                  Subtype.val)[j]'(by simpa using hj1) = (subs.map Subtype.val)[j]'(by
                  simpa using hj2) := by
                have hd_val : (posTreeChildrenData ⟨.node 1 (d₀ :: ds'), ht_pos⟩)[0].2.1.map
                    Subtype.val = collectAtLabel 1 d₀ := by
                  rw [hd.2, List.map_map]; simp
                simp [hd_val, hcol_d₀]
              simpa [List.getElem_map] using hval
            rw [hsub_eq]
            refine List.ext_getElem (by simp [subs, hcs1_len]) fun j hj1 hj2 ↦ ?_
            simp only [List.getElem_map, subs, List.getElem_attach]
            exact hf ⟨cs₁[j], List.getElem_mem hj2⟩
        obtain ⟨d₀, hd₀_prop, hd₀_data⟩ := buildHead
        refine ⟨d₀ :: ds', by simp [hds'_len], fun d hd ↦ by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hd₀_prop
            · exact hds'_prop d hd', fun ht_pos ↦ ?_⟩
        have hpos_ds' : IsPosExcursion (.node 1 ds') := by
          rw [isPosExcursion_def, isWellLabelled_iff, isWellIncrement_node_iff,
            allLabels_node_iff, leavesAtLabel_node_iff]
          refine ⟨⟨rfl, fun d hd ↦
            ⟨by rcases (hds'_prop d hd).2.2.2 with h | h | h <;> omega,
            (hds'_prop d hd).1⟩⟩, ⟨by omega, fun d hd ↦ (hds'_prop d hd).2.1⟩,
            ⟨fun h ↦ absurd h (by omega), fun d hd ↦ (hds'_prop d hd).2.2.1⟩⟩
        have htail_eq :
            ∀ i : ℕ, (hi : i < ds'.length) →
              ((posTreeChildrenData ⟨.node 1 (d₀ :: ds'), ht_pos⟩)[i + 1]'(by simp [hi])).1 =
                ((posTreeChildrenData ⟨.node 1 ds', hpos_ds'⟩)[i]'(by simp [hi])).1 ∧
              ((posTreeChildrenData ⟨.node 1 (d₀ :: ds'), ht_pos⟩)[i + 1]'(by simp [hi])).2.1
                = ((posTreeChildrenData ⟨.node 1 ds', hpos_ds'⟩)[i]'(by simp [hi])).2.1 := by
          intro i hi
          have ha := posTreeChildrenData_slot_info ht_pos (i := i + 1) (by simp [hi])
          have hb := posTreeChildrenData_slot_info hpos_ds' (i := i) hi
          dsimp only [List.getElem_cons_succ] at ha
          rcases ha.2 with
              ⟨h0a, hfa, hba⟩ | ⟨h1a, hfa, hba⟩ | ⟨h2a, τa, hτa, hfa, hba⟩ <;>
            rcases hb.2 with
              ⟨h0b, hfb, hbb⟩ | ⟨h1b, hfb, hbb⟩ | ⟨h2b, τb, hτb, hfb, hbb⟩
          all_goals try (exfalso; omega)
          · exact ⟨by rw [hfa, hfb], by rw [hba, hbb]⟩
          · refine ⟨by rw [hfa, hfb], List.map_injective_iff.mpr Subtype.val_injective (by
              rw [hba, hbb])⟩
          · refine ⟨by rw [hfa, hfb]; congr 1; exact Subtype.ext (hτa.trans hτb.symm),
              List.map_injective_iff.mpr Subtype.val_injective (by rw [hba, hbb])⟩
        have ⟨hf_ds', hfl_ds'⟩ := hds'_data hpos_ds'
        have ⟨hf_0, hfl_0⟩ := hd₀_data ht_pos
        constructor
        · refine List.ext_getElem (by simp [hds'_len]) fun i hi1 _ ↦ ?_
          cases i with
          | zero => simp [hf_0]
          | succ i' =>
            have hi' : i' < ds'.length := by simp at hi1; omega
            have h1 := (htail_eq i' hi').1
            have h2 := congrArg (fun l ↦ l[i']?) hf_ds'
            rw [List.getElem?_eq_getElem (by simp [hi']),
              List.getElem?_eq_getElem (by simp [hds'_len] at hi1; omega),
              List.getElem_map, Option.some.injEq] at h2
            simpa [List.getElem_map] using h1.trans h2
        · have hsub_lists :
              ((posTreeChildrenData ⟨.node 1 (d₀ :: ds'), ht_pos⟩).map fun p ↦
                p.2.1.map fun s ↦ (posTreeToCode s).1) =
              cs₁ :: ((posTreeChildrenData ⟨.node 1 ds', hpos_ds'⟩).map fun p ↦
                p.2.1.map fun s ↦ (posTreeToCode s).1) := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
            cases i with
            | zero => simpa using hfl_0
            | succ i' =>
              have hi' : i' < ds'.length := by simp at hi1; omega
              simp only [List.getElem_map, List.getElem_cons_succ, (htail_eq i' hi').2]
          rw [list_flatMap_eq_flatten_map, hsub_lists, List.flatten_cons,
            ← list_flatMap_eq_flatten_map, hfl_ds', hcs12]
    obtain ⟨ds, _, hds_prop, hds_data⟩ := hbuild v cs hvn.1 hcs_pre
    have ht_pos : IsPosExcursion (.node 1 ds) := by
      rw [isPosExcursion_def, isWellLabelled_iff, isWellIncrement_node_iff,
        allLabels_node_iff, leavesAtLabel_node_iff]
      refine ⟨⟨rfl, fun d hd ↦ ⟨by rcases (hds_prop d hd).2.2.2 with h | h | h <;> omega,
        (hds_prop d hd).1⟩⟩, ⟨by omega, fun d hd ↦ (hds_prop d hd).2.1⟩,
        ⟨fun h ↦ absurd h (by omega), fun d hd ↦ (hds_prop d hd).2.2.1⟩⟩
    obtain ⟨hfst, hflat⟩ := hds_data ht_pos
    refine ⟨⟨.node 1 ds, ht_pos⟩, Subtype.ext ?_⟩
    rw [posTreeToCode_eq]
    have h1 : (fun p : PosChildVal × {subs : List PosTree //
          ∀ s ∈ subs, numVertices s.1 < numVertices (OrderedTree.node 1 ds)} ↦
          p.2.1.attach.map fun x ↦ (posTreeToCode x.1).1) =
        (fun p ↦ p.2.1.map fun s ↦ (posTreeToCode s).1) :=
      funext fun p ↦ list_attach_map_eq p.2.1 (fun s ↦ (posTreeToCode s).1)
    have hflat' : ((posTreeChildrenData ⟨.node 1 ds, ht_pos⟩).flatMap fun p ↦
        p.2.1.attach.map fun x ↦ (posTreeToCode x.1).1) = cs := by
      rw [h1]; exact hflat
    change OrderedTree.node ((posTreeChildrenData ⟨.node 1 ds, ht_pos⟩).map Prod.fst)
      ((posTreeChildrenData ⟨.node 1 ds, ht_pos⟩).flatMap fun p ↦
        p.2.1.attach.map fun x ↦ (posTreeToCode x.1).1) = OrderedTree.node v cs
    rw [hfst, hflat']
  exact fun u ↦ haux (numVertices u.1) u rfl

/-- Bijection between positive excursions `PosTree` and valid degree-constrained code trees
`ValidDegTree (List PosChildVal) posNodeDeg`. -/
noncomputable def posTreeToCodeEquiv' :
    PosTree ≃ ValidDegTree (List PosChildVal) posNodeDeg :=
  Equiv.ofBijective posTreeToCode ⟨posTreeToCode_injective, posTreeToCode_surjective⟩

theorem posTreeToCodeEquiv'_apply (t : PosTree) :
    posTreeToCodeEquiv' t = posTreeToCode t := by
  rw [posTreeToCodeEquiv']; rfl


end Papers.arxiv_2611_12525
