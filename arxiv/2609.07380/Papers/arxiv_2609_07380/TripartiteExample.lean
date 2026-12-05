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

public import Papers.arxiv_2609_07380.MultiCopyWirings

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Tripartite Example of GMNL Superactivation and Class-169 Witness

Formalization of Section 3 (`\label{PR}`, Figure 1b) and Appendix A in Bora Ulu,
Mirjam Weilenmann, and Nicolas Brunner, *Multi-copy and Catalytic Superactivation of Genuine
Multipartite Nonlocality* (`arXiv:2609.07380v1`), proved under standard Lean axioms.

Main declarations: `prBox`, `prExamplePart1`, `prExamplePart2`, `prExample` (with
`isKMinusOneSeparableNS_prExample`, `isBiseparableNS_prExample`, `not_isLocal_prExample`),
`corrBox`, `corrBox12Zero`, `corrBox13Zero`, `pGMNL`, `prExampleWired`, `prExampleWired_eq`,
`signBit`, `corr1`, `corr2`, `corr3`, `i169GMNL`, `i169GMNL_le_zero_of_isBiseparableNS`,
`i169GMNL_pGMNL`, `i169GMNL_prExampleWired`, `isGMNL_pGMNL`, `isGMNL_prExampleWired`.

Source correspondence: `paper__.tex`, Section 3 (lines 193–254;
Figure 1b `illus5_alt2.png`) and Appendix A (`\label{app:explicit_ineq}`, lines 456–465).
Source discrepancies: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_07380

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma sum_pi_fin2_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ a : Fin 2 → Fin 2, f a = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun a ↦ (a 0, a 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun a ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; dsimp [e]; abel

private lemma sum_pi_fin3_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 2) → M) :
    ∑ a : Fin 3 → Fin 2, f a =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  let e : Fin 2 × (Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun a ↦ (a 0, (a 1, a 2)),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun a ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Equiv.coe_fn_mk]; abel

private lemma isNonSignalling_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂)
    {P : Behaviour (fun _ : ι₂ ↦ Fin 2) (fun _ : ι₂ ↦ Fin 2)} (hP : IsNonSignalling P) :
    IsNonSignalling (fun (a : ι₁ → Fin 2) (x : ι₁ → Fin 2) ↦
      P (fun j ↦ a (e.symm j)) (fun j ↦ x (e.symm j))) := by
  let eA : (ι₁ → Fin 2) ≃ (ι₂ → Fin 2) := e.arrowCongr (Equiv.refl (Fin 2))
  rw [isNonSignalling_iff, isBehaviour_iff]
  refine ⟨⟨fun _ _ ↦ hP.isBehaviour.nonneg _ _, fun x ↦
    (Equiv.sum_comp eA _).trans (hP.isBehaviour.sum_eq_one _)⟩, fun S a₀ x x' hx ↦ ?_⟩
  let S' : Finset ι₂ := S.map e.toEmbedding
  have hcond : ∀ a : ι₁ → Fin 2,
      (∀ i ∉ S, a i = a₀ i) ↔ (∀ j ∉ S', a (e.symm j) = a₀ (e.symm j)) := fun a ↦
    ⟨fun h j hj ↦ h (e.symm j) fun hiS ↦ hj (Finset.mem_map.mpr ⟨_, hiS, e.apply_symm_apply j⟩),
     fun h i hi ↦ by
      have hj : e i ∉ S' := fun hm ↦ hi <| by
        rcases Finset.mem_map.mp hm with ⟨k, hk, hke⟩; simpa using e.injective hke ▸ hk
      simpa using h (e i) hj⟩
  have hm : ∀ y : ι₁ → Fin 2,
      marginalSum S a₀ (fun a x ↦ P (fun j ↦ a (e.symm j)) (fun j ↦ x (e.symm j))) y =
        marginalSum S' (fun j ↦ a₀ (e.symm j)) P (fun j ↦ y (e.symm j)) := fun y ↦ by
    simp only [marginalSum_def]; simp_rw [hcond]
    exact Equiv.sum_comp eA
      (fun b ↦ if ∀ j ∉ S', b j = a₀ (e.symm j) then P b (fun j ↦ y (e.symm j)) else 0)
  rw [hm x, hm x']
  exact hP.marginal_eq S' _ fun j hj ↦ hx (e.symm j) fun hiS ↦
    hj (Finset.mem_map.mpr ⟨e.symm j, hiS, e.apply_symm_apply j⟩)

/-! ### 1. Popescu–Rohrlich box `P_PR` (`\label{PR}`, lines 199–205) -/
section PRBox

/-- Popescu–Rohrlich (PR) non-signalling box (`\label{PR}`, line 200):
`P_PR(a₁, a₂ | x₁, x₂) = 1/2` if `a₁ + a₂ = x₁ * x₂` in `Fin 2`, and `0` otherwise. -/
def prBox : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) :=
  fun a x ↦ if a 0 + a 1 = x 0 * x 1 then (1 / 2 : ℝ) else 0
/-- Definitional unfolding of `prBox`. -/
theorem prBox_def :
    prBox = fun a x ↦ if a 0 + a 1 = x 0 * x 1 then (1 / 2 : ℝ) else 0 := by rfl
/-- Evaluation of `prBox`. -/
@[simp] theorem prBox_apply (a x : Fin 2 → Fin 2) :
    prBox a x = if a 0 + a 1 = x 0 * x 1 then (2 : ℝ)⁻¹ else 0 := by
  simp only [prBox_def, one_div]

/-- `prBox` is a valid conditional probability distribution. -/
theorem isBehaviour_prBox : IsBehaviour prBox := by
  rw [isBehaviour_iff]
  refine ⟨fun a x ↦ by rw [prBox_apply]; split_ifs <;> norm_num, fun x ↦ ?_⟩
  rw [sum_pi_fin2_fin2]; simp only [prBox_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases fin2_cases (x 0) with h0 | h0 <;> rcases fin2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1] <;> norm_num

/-- `prBox` is non-signalling (`P_PR ∈ 𝒩𝒮_2`). -/
theorem isNonSignalling_prBox : IsNonSignalling prBox := by
  rw [isNonSignalling_iff]
  refine ⟨isBehaviour_prBox, fun S a₀ x x' hx ↦ ?_⟩
  have hm : ∀ k : Fin 2, k ∉ S → (∀ i ∉ S, i = k) →
      marginalSum S a₀ prBox x = marginalSum S a₀ prBox x' := fun k hk hSk ↦ by
    have h1 (y : Fin 2 → Fin 2) : marginalSum S a₀ prBox y = (2 : ℝ)⁻¹ := by
      rw [marginalSum_def, sum_pi_fin2_fin2]
      simp_rw [show ∀ a : Fin 2 → Fin 2, (∀ i ∉ S, a i = a₀ i) ↔ a k = a₀ k from fun a ↦
        ⟨fun h ↦ h k hk, fun ha i hi ↦ hSk i hi ▸ ha⟩, prBox_apply]
      rcases fin2_cases (a₀ k) with ha | ha <;> rcases fin2_cases k with rfl | rfl <;>
        rcases fin2_cases (y 0) with hy0 | hy0 <;> rcases fin2_cases (y 1) with hy1 | hy1 <;>
        simp [ha, hy0, hy1]
    rw [h1 x, h1 x']
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · rw [show S = Finset.univ from by ext i; fin_cases i <;> simp [h0, h1]]
    simpa [marginalSum_def] using
      (isBehaviour_prBox.sum_eq_one x).trans (isBehaviour_prBox.sum_eq_one x').symm
  · exact hm 1 h1 fun i hi ↦ by fin_cases i <;> simp_all
  · exact hm 0 h0 fun i hi ↦ by fin_cases i <;> simp_all
  · rw [show x = x' from funext fun i ↦ by fin_cases i <;> exact hx _ (by assumption)]

end PRBox

/-! ### 2. Biseparable tripartite PR mixture `P` (`\label{simple_ex}`, lines 206–210) -/
section PRExample

/-- First component `P_1(a | x) = P_PR(a_1, a_2 | x_1, x_2) δ_{0, a_3}` (line 220). -/
def prExamplePart1 : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  fun a x ↦ prBox ![a 0, a 1] ![x 0, x 1] * if a 2 = 0 then (1 : ℝ) else 0
/-- Definitional unfolding of `prExamplePart1`. -/
theorem prExamplePart1_def : prExamplePart1 =
    fun a x ↦ prBox ![a 0, a 1] ![x 0, x 1] * if a 2 = 0 then (1 : ℝ) else 0 := by rfl
/-- Closed-form evaluation of `prExamplePart1`. -/
@[simp] theorem prExamplePart1_apply (a x : Fin 3 → Fin 2) :
    prExamplePart1 a x = if a 0 + a 1 = x 0 * x 1 ∧ a 2 = 0 then (2 : ℝ)⁻¹ else 0 := by
  rw [prExamplePart1_def]; dsimp only
  simp only [prBox_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs <;> simp_all

/-- Second component `P_2(a | x) = P_PR(a_1, a_3 | x_1, x_3) δ_{0, a_2}` (line 220). -/
def prExamplePart2 : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  fun a x ↦ prBox ![a 0, a 2] ![x 0, x 2] * if a 1 = 0 then (1 : ℝ) else 0
/-- Definitional unfolding of `prExamplePart2`. -/
theorem prExamplePart2_def : prExamplePart2 =
    fun a x ↦ prBox ![a 0, a 2] ![x 0, x 2] * if a 1 = 0 then (1 : ℝ) else 0 := by rfl
/-- Closed-form evaluation of `prExamplePart2`. -/
@[simp] theorem prExamplePart2_apply (a x : Fin 3 → Fin 2) :
    prExamplePart2 a x = if a 0 + a 2 = x 0 * x 2 ∧ a 1 = 0 then (2 : ℝ)⁻¹ else 0 := by
  rw [prExamplePart2_def]; dsimp only
  simp only [prBox_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs <;> simp_all

/-- Biseparable tripartite distribution
`P = (1/2) P_PR^{12} δ_{0, a_3} + (1/2) P_PR^{13} δ_{0, a_2}` (`\label{simple_ex}`, line 208). -/
def prExample : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  fun a x ↦ (1 / 2 : ℝ) * prExamplePart1 a x + (1 / 2 : ℝ) * prExamplePart2 a x
/-- Definitional unfolding of `prExample`. -/
theorem prExample_def : prExample =
    fun a x ↦ (1 / 2 : ℝ) * prExamplePart1 a x + (1 / 2 : ℝ) * prExamplePart2 a x := by rfl
/-- Evaluation of `prExample`. -/
theorem prExample_apply (a x : Fin 3 → Fin 2) : prExample a x =
    (1 / 2 : ℝ) * prExamplePart1 a x + (1 / 2 : ℝ) * prExamplePart2 a x := by rfl

private def equiv01 : ({0, 1} : Finset (Fin 3)) ≃ Fin 2 where
  toFun i := if i.1 = 0 then 0 else 1
  invFun j := if j = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  left_inv := fun ⟨k, hk⟩ ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  right_inv j := by fin_cases j <;> rfl

private def equiv02 : ({0, 2} : Finset (Fin 3)) ≃ Fin 2 where
  toFun i := if i.1 = 0 then 0 else 1
  invFun j := if j = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
  left_inv := fun ⟨k, hk⟩ ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  right_inv j := by fin_cases j <;> rfl

private lemma prExamplePart1_eq_bipartitionProd :
    prExamplePart1 = bipartitionProd ({0, 1} : Finset (Fin 3))
      (fun a x ↦ prBox (fun j ↦ a (equiv01.symm j)) (fun j ↦ x (equiv01.symm j)))
      (detBehaviour (fun _ _ ↦ (0 : Fin 2))) := by
  ext a x; rw [bipartitionProd_def, prExamplePart1_def, detBehaviour_def]
  have hdet : ((fun i : {i : Fin 3 // i ∉ ({0, 1} : Finset (Fin 3))} ↦ a i.1) =
      fun _ ↦ (0 : Fin 2)) ↔ a 2 = 0 := ⟨fun h ↦ congrFun h ⟨2, by decide⟩,
    fun h ↦ funext fun ⟨k, hk⟩ ↦ (by fin_cases k <;> simp_all : k = 2) ▸ h⟩
  by_cases ha2 : a 2 = 0 <;> simp [hdet, ha2]; rfl

private lemma prExamplePart2_eq_bipartitionProd :
    prExamplePart2 = bipartitionProd ({0, 2} : Finset (Fin 3))
      (fun a x ↦ prBox (fun j ↦ a (equiv02.symm j)) (fun j ↦ x (equiv02.symm j)))
      (detBehaviour (fun _ _ ↦ (0 : Fin 2))) := by
  ext a x; rw [bipartitionProd_def, prExamplePart2_def, detBehaviour_def]
  have hdet : ((fun i : {i : Fin 3 // i ∉ ({0, 2} : Finset (Fin 3))} ↦ a i.1) =
      fun _ ↦ (0 : Fin 2)) ↔ a 1 = 0 := ⟨fun h ↦ congrFun h ⟨1, by decide⟩,
    fun h ↦ funext fun ⟨k, hk⟩ ↦ (by fin_cases k <;> simp_all : k = 1) ▸ h⟩
  by_cases ha1 : a 1 = 0 <;> simp [hdet, ha1]; rfl

/-- `prExamplePart1` is non-signalling (`P_1 ∈ 𝒩𝒮_3`). -/
theorem isNonSignalling_prExamplePart1 : IsNonSignalling prExamplePart1 := by
  rw [prExamplePart1_eq_bipartitionProd]
  exact isNonSignalling_bipartitionProd {0, 1}
    (isNonSignalling_reindex equiv01 isNonSignalling_prBox) (isNonSignalling_detBehaviour _)

/-- `prExamplePart2` is non-signalling (`P_2 ∈ 𝒩𝒮_3`). -/
theorem isNonSignalling_prExamplePart2 : IsNonSignalling prExamplePart2 := by
  rw [prExamplePart2_eq_bipartitionProd]
  exact isNonSignalling_bipartitionProd {0, 2}
    (isNonSignalling_reindex equiv02 isNonSignalling_prBox) (isNonSignalling_detBehaviour _)

/-- `prExample` is `(K - 1)`-separable (`P ∈ 𝒩²_3 = 𝒩^{3-1}_3`). -/
theorem isKMinusOneSeparableNS_prExample : IsKMinusOneSeparableNS prExample := by
  let α : Fin 2 → Finset (Fin 3) := ![{0, 1}, {0, 2}]
  let P₁ : ∀ l : Fin 2, Behaviour (fun _ : α l ↦ Fin 2) (fun _ : α l ↦ Fin 2)
    | ⟨0, _⟩ => fun a x ↦ prBox (fun j ↦ a (equiv01.symm j)) (fun j ↦ x (equiv01.symm j))
    | ⟨1, _⟩ => fun a x ↦ prBox (fun j ↦ a (equiv02.symm j)) (fun j ↦ x (equiv02.symm j))
  refine (isKMinusOneSeparableNS_iff _).mpr ⟨2, ![1 / 2, 1 / 2], α, P₁, fun _ _ _ ↦ 0,
    fun l ↦ by fin_cases l <;> norm_num, by simp; norm_num, fun l ↦ by fin_cases l <;> decide,
    fun l ↦ by fin_cases l; exacts [isNonSignalling_reindex equiv01 isNonSignalling_prBox,
      isNonSignalling_reindex equiv02 isNonSignalling_prBox], ?_⟩
  ext a x; rw [Fin.sum_univ_two, prExample_apply, prExamplePart1_eq_bipartitionProd,
    prExamplePart2_eq_bipartitionProd]; rfl

/-- `prExample` is biseparable (`P ∈ 𝒩²_3`, Section 3, line 210). -/
theorem isBiseparableNS_prExample : IsBiseparableNS prExample :=
  isBiseparableNS_of_isKMinusOneSeparableNS (by decide) isKMinusOneSeparableNS_prExample

/-- `prExample` is non-signalling (`P ∈ 𝒩𝒮_3`). -/
theorem isNonSignalling_prExample : IsNonSignalling prExample :=
  isNonSignalling_of_isBiseparableNS isBiseparableNS_prExample

/-- `prExample` is Bell nonlocal (`¬ IsLocal prExample`), witnessed by CHSH value `3 > 2`. -/
theorem not_isLocal_prExample : ¬ IsLocal prExample := by
  intro hloc
  obtain ⟨m, q, f, hq, hsum, hP⟩ := (isLocal_iff prExample).mp hloc
  let c3 (P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) (x₀ x₁ : Fin 2) : ℝ :=
    ∑ a : Fin 3 → Fin 2, (if a 0 + a 1 + a 2 = 0 then (1 : ℝ) else -1) * P a ![x₀, x₁, 0]
  let W (P : _) : ℝ := c3 P 0 0 + c3 P 0 1 + c3 P 1 0 - c3 P 1 1
  have hdet (g : ∀ _ : Fin 3, Fin 2 → Fin 2) : W (detBehaviour g) ≤ 2 := by
    have hc3 (x₀ x₁ : Fin 2) :
        c3 (detBehaviour g) x₀ x₁ = if g 0 x₀ + g 1 x₁ + g 2 0 = 0 then 1 else -1 := by
      dsimp only [c3]
      rw [Fintype.sum_eq_single (fun i ↦ g i (![x₀, x₁, 0] i))
        (fun a ha ↦ by simp [detBehaviour_def, ha])]
      simp [detBehaviour_def]; congr
    simp only [W, hc3]
    rcases fin2_cases (g 0 0) with u0 | u0 <;> rcases fin2_cases (g 0 1) with u1 | u1 <;>
      rcases fin2_cases (g 1 0) with v0 | v0 <;> rcases fin2_cases (g 1 1) with v1 | v1 <;>
      rcases fin2_cases (g 2 0) with w0 | w0 <;> simp [u0, u1, v0, v1, w0] <;> norm_num
  have hpull (x₀ x₁ : Fin 2) :
      c3 prExample x₀ x₁ = ∑ l, q l * c3 (detBehaviour (f l)) x₀ x₁ := by
    simp only [c3, hP, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hle2 : W prExample ≤ 2 := by
    rw [show W prExample = ∑ l, q l * W (detBehaviour (f l)) by
      simp only [W, hpull, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← mul_add,
        ← mul_sub]]
    exact (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hdet _) (hq l)).trans_eq
      (by rw [← Finset.sum_mul, hsum, one_mul])
  have heval : W prExample = 3 := by
    simp only [W, c3, sum_pi_fin3_fin2, prExample_apply, prExamplePart1_apply,
      prExamplePart2_apply]; norm_num
  linarith

end PRExample

/-! ### 3. Tripartite XOR wiring and GMNL box `P_GMNL`
-/
section XORWiring

/-- Perfectly correlated bipartite box `P_C(a₁, a₂ | x₁, x₂) = δ_{a₁, a₂} / 2` (line 220). -/
def corrBox : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) :=
  fun a _ ↦ if a 0 = a 1 then (1 / 2 : ℝ) else 0
/-- Definitional unfolding of `corrBox`. -/
theorem corrBox_def : corrBox = fun a _ ↦ if a 0 = a 1 then (1 / 2 : ℝ) else 0 := by rfl
/-- Evaluation of `corrBox`. -/
@[simp] theorem corrBox_apply (a x : Fin 2 → Fin 2) :
    corrBox a x = if a 0 = a 1 then (2 : ℝ)⁻¹ else 0 := by simp only [corrBox_def, one_div]

/-- Tripartite distribution `P_C(a₁, a₂ | x₁, x₂) δ_{0, a₃}`. -/
def corrBox12Zero : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  fun a x ↦ corrBox ![a 0, a 1] ![x 0, x 1] * if a 2 = 0 then (1 : ℝ) else 0
/-- Definitional unfolding of `corrBox12Zero`. -/
theorem corrBox12Zero_def : corrBox12Zero =
    fun a x ↦ corrBox ![a 0, a 1] ![x 0, x 1] * if a 2 = 0 then (1 : ℝ) else 0 := by rfl
/-- Closed-form evaluation of `corrBox12Zero`. -/
@[simp] theorem corrBox12Zero_apply (a x : Fin 3 → Fin 2) :
    corrBox12Zero a x = if a 0 = a 1 ∧ a 2 = 0 then (2 : ℝ)⁻¹ else 0 := by
  rw [corrBox12Zero_def]; dsimp only
  simp only [corrBox_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs <;> simp_all

/-- Tripartite distribution `P_C(a₁, a₃ | x₁, x₃) δ_{0, a₂}`. -/
def corrBox13Zero : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  fun a x ↦ corrBox ![a 0, a 2] ![x 0, x 2] * if a 1 = 0 then (1 : ℝ) else 0
/-- Definitional unfolding of `corrBox13Zero`. -/
theorem corrBox13Zero_def : corrBox13Zero =
    fun a x ↦ corrBox ![a 0, a 2] ![x 0, x 2] * if a 1 = 0 then (1 : ℝ) else 0 := by rfl
/-- Closed-form evaluation of `corrBox13Zero`. -/
@[simp] theorem corrBox13Zero_apply (a x : Fin 3 → Fin 2) :
    corrBox13Zero a x = if a 0 = a 2 ∧ a 1 = 0 then (2 : ℝ)⁻¹ else 0 := by
  rw [corrBox13Zero_def]; dsimp only
  simp only [corrBox_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs <;> simp_all

/-- Extremal tripartite GMNL box `P_GMNL(a₁, a₂, a₃ | x₁, x₂, x₃)` (line 231):
`1/4` if `a₁ + a₂ + a₃ = x₁ * (x₂ + x₃)` in `Fin 2`, and `0` otherwise. -/
def pGMNL : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  fun a x ↦ if a 0 + a 1 + a 2 = x 0 * (x 1 + x 2) then (1 / 4 : ℝ) else 0
/-- Definitional unfolding of `pGMNL`. -/
theorem pGMNL_def :
    pGMNL = fun a x ↦ if a 0 + a 1 + a 2 = x 0 * (x 1 + x 2) then (1 / 4 : ℝ) else 0 := by rfl
/-- Evaluation of `pGMNL`. -/
@[simp] theorem pGMNL_apply (a x : Fin 3 → Fin 2) :
    pGMNL a x = if a 0 + a 1 + a 2 = x 0 * (x 1 + x 2) then (4 : ℝ)⁻¹ else 0 := by
  simp only [pGMNL_def, one_div]

private lemma tripartiteXorWiring_comm
    (P₁ P₂ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) :
    tripartiteXorWiring P₁ P₂ = tripartiteXorWiring P₂ P₁ := by
  ext a x; simp only [tripartiteXorWiring_apply]
  let inv : (Fin 3 → Fin 2) → (Fin 3 → Fin 2) := fun b k ↦ a k - b k
  have hinv (b : Fin 3 → Fin 2) : inv (inv b) = b := funext fun k ↦ sub_sub_cancel _ _
  let e : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) := ⟨inv, inv, hinv, hinv⟩
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [e, inv, sub_sub_cancel, mul_comm]

/-- `𝒱[P₁, P₁] = P_C^{12} δ_{0, a₃}` (Section 3, line 220). -/
theorem tripartiteXorWiring_part1_part1 :
    tripartiteXorWiring prExamplePart1 prExamplePart1 = corrBox12Zero := by
  ext a x; rw [tripartiteXorWiring_apply, sum_pi_fin3_fin2]
  simp only [prExamplePart1_apply, corrBox12Zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases fin2_cases (a 0) with ha0 | ha0 <;> rcases fin2_cases (a 1) with ha1 | ha1 <;>
    rcases fin2_cases (a 2) with ha2 | ha2 <;> rcases fin2_cases (x 0) with hx0 | hx0 <;>
    rcases fin2_cases (x 1) with hx1 | hx1 <;>
    simp [ha0, ha1, ha2, hx0, hx1, show (-1 : Fin 2) = 1 from rfl] <;> norm_num

/-- `𝒱[P₂, P₂] = P_C^{13} δ_{0, a₂}` (Section 3, line 220). -/
theorem tripartiteXorWiring_part2_part2 :
    tripartiteXorWiring prExamplePart2 prExamplePart2 = corrBox13Zero := by
  ext a x; rw [tripartiteXorWiring_apply, sum_pi_fin3_fin2]
  simp only [prExamplePart2_apply, corrBox13Zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases fin2_cases (a 0) with ha0 | ha0 <;> rcases fin2_cases (a 1) with ha1 | ha1 <;>
    rcases fin2_cases (a 2) with ha2 | ha2 <;> rcases fin2_cases (x 0) with hx0 | hx0 <;>
    rcases fin2_cases (x 2) with hx2 | hx2 <;>
    simp [ha0, ha1, ha2, hx0, hx2, show (-1 : Fin 2) = 1 from rfl] <;> norm_num

/-- `𝒱[P₁, P₂] = P_GMNL` (Section 3, line 229). -/
theorem tripartiteXorWiring_part1_part2 :
    tripartiteXorWiring prExamplePart1 prExamplePart2 = pGMNL := by
  ext a x; rw [tripartiteXorWiring_apply, sum_pi_fin3_fin2]
  simp only [prExamplePart1_apply, prExamplePart2_apply, pGMNL_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rcases fin2_cases (a 0) with ha0 | ha0 <;> rcases fin2_cases (a 1) with ha1 | ha1 <;>
    rcases fin2_cases (a 2) with ha2 | ha2 <;> rcases fin2_cases (x 0) with hx0 | hx0 <;>
    rcases fin2_cases (x 1) with hx1 | hx1 <;> rcases fin2_cases (x 2) with hx2 | hx2 <;>
    simp [ha0, ha1, ha2, hx0, hx1, hx2, show (-1 : Fin 2) = 1 from rfl] <;> norm_num

/-- `𝒱[P₂, P₁] = P_GMNL` (Section 3, line 229). -/
theorem tripartiteXorWiring_part2_part1 :
    tripartiteXorWiring prExamplePart2 prExamplePart1 = pGMNL := by
  rw [tripartiteXorWiring_comm, tripartiteXorWiring_part1_part2]

/-- `pGMNL` is non-signalling (`P_GMNL ∈ 𝒩𝒮_3`). -/
theorem isNonSignalling_pGMNL : IsNonSignalling pGMNL := by
  rw [← tripartiteXorWiring_part1_part2]
  exact isNonSignalling_tripartiteXorWiring
    isNonSignalling_prExamplePart1 isNonSignalling_prExamplePart2

/-- The wired distribution `P' = 𝒱[P, P]`. -/
def prExampleWired : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  tripartiteXorWiring prExample prExample
/-- Definitional unfolding of `prExampleWired`. -/
theorem prExampleWired_def : prExampleWired = tripartiteXorWiring prExample prExample := by rfl

/-- Closed-form decomposition of `prExampleWired` (`\label{Eq: finalbox}`, lines 239–242). -/
theorem prExampleWired_eq : prExampleWired = fun a x ↦
    (1 / 4 : ℝ) * corrBox12Zero a x + (1 / 4 : ℝ) * corrBox13Zero a x +
      (1 / 2 : ℝ) * pGMNL a x := by
  have hP : prExample = fun a x ↦
      ∑ l : Fin 2, ![(1 / 2 : ℝ), 1 / 2] l * ![prExamplePart1, prExamplePart2] l a x := by
    ext a x; rw [Fin.sum_univ_two, prExample_apply]; rfl
  rw [prExampleWired_def, hP, tripartiteXorWiring_linear_left]
  simp_rw [tripartiteXorWiring_linear_right, Fin.sum_univ_two]
  ext a x; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [tripartiteXorWiring_part1_part1, tripartiteXorWiring_part1_part2,
    tripartiteXorWiring_part2_part1, tripartiteXorWiring_part2_part2]; ring

/-- `prExampleWired` is non-signalling (`P' ∈ 𝒩𝒮_3`). -/
theorem isNonSignalling_prExampleWired : IsNonSignalling prExampleWired :=
  isNonSignalling_tripartiteXorWiring isNonSignalling_prExample isNonSignalling_prExample

end XORWiring

/-! ### 4. Correlators and class-169 GMNL witness `I^{169}_{GMNL}`
-/
section CorrelatorsAndWitness

/-- Dichotomic sign `(-1)^b : ℝ` of a binary outcome `b : Fin 2`. -/
def signBit (b : Fin 2) : ℝ := if b = 0 then 1 else -1
/-- Definitional unfolding of `signBit`. -/
theorem signBit_def : signBit = fun b : Fin 2 ↦ if b = 0 then (1 : ℝ) else -1 := by rfl
/-- Evaluation of `signBit` at `0`. -/
@[simp] theorem signBit_zero : signBit 0 = 1 := by rfl
/-- Evaluation of `signBit` at `1`. -/
@[simp] theorem signBit_one : signBit 1 = -1 := by rfl

/-- Single-party correlator `⟨A_i^{x_i}⟩` (`Appendix A`, line 461), with spectator inputs `0`. -/
def corr1 (P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2))
    (i : Fin 3) (xi : Fin 2) : ℝ :=
  ∑ a : Fin 3 → Fin 2, signBit (a i) * P a (fun k ↦ if k = i then xi else 0)
/-- Definitional unfolding of `corr1`. -/
theorem corr1_def : corr1 = fun P i xi ↦
    ∑ a : Fin 3 → Fin 2, signBit (a i) * P a (fun k ↦ if k = i then xi else 0) := by rfl

/-- Two-party correlator `⟨A_i^{x_i} A_j^{x_j}⟩` (`Appendix A`, line 461), spectator input `0`. -/
def corr2 (P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2))
    (i j : Fin 3) (xi xj : Fin 2) : ℝ :=
  ∑ a : Fin 3 → Fin 2,
    signBit (a i) * signBit (a j) * P a (fun k ↦ if k = i then xi else if k = j then xj else 0)
/-- Definitional unfolding of `corr2`. -/
theorem corr2_def : corr2 = fun P i j xi xj ↦ ∑ a : Fin 3 → Fin 2, signBit (a i) * signBit (a j) *
    P a (fun k ↦ if k = i then xi else if k = j then xj else 0) := by rfl

/-- Three-party correlator `⟨A_1^{x_1} A_2^{x_2} A_3^{x_3}⟩` (`Appendix A`, line 459). -/
def corr3 (P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2))
    (x₀ x₁ x₂ : Fin 2) : ℝ :=
  ∑ a : Fin 3 → Fin 2, signBit (a 0) * signBit (a 1) * signBit (a 2) * P a ![x₀, x₁, x₂]
/-- Definitional unfolding of `corr3`. -/
theorem corr3_def : corr3 = fun P x₀ x₁ x₂ ↦ ∑ a : Fin 3 → Fin 2,
    signBit (a 0) * signBit (a 1) * signBit (a 2) * P a ![x₀, x₁, x₂] := by rfl

/-- For any non-signalling box `P`, `corr1` is independent of spectator inputs. -/
theorem corr1_eq_marginal_of_isNonSignalling
    {P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)}
    (hP : IsNonSignalling P) (i : Fin 3) (x : Fin 3 → Fin 2) :
    (∑ a : Fin 3 → Fin 2, signBit (a i) * P a x) = corr1 P i (x i) := by
  let S : Finset (Fin 3) := Finset.univ.erase i
  have hm (k : Fin 3) : k ∉ S ↔ k = i := by simp [S]
  have hS (y : Fin 3 → Fin 2) : (∑ a : Fin 3 → Fin 2, signBit (a i) * P a y) =
      ∑ b : Fin 2, signBit b * marginalSum S (fun _ ↦ b) P y := by
    have hsplit (a : Fin 3 → Fin 2) : signBit (a i) * P a y =
        ∑ b : Fin 2, signBit b * if ∀ k ∉ S, a k = b then P a y else 0 := by
      simp_rw [hm, forall_eq]; rcases fin2_cases (a i) with ha | ha <;> simp [ha]
    simp_rw [hsplit]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [marginalSum_def, Finset.mul_sum]; convert rfl
  rw [hS x, corr1_def]; dsimp only; rw [hS (fun k ↦ if k = i then x i else 0)]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg (signBit b * ·) <|
    hP.marginal_eq S (fun _ ↦ b) fun k hk ↦ by simp [(hm k).mp hk]

/-- For any non-signalling box `P`, `corr2` is independent of spectator inputs. -/
theorem corr2_eq_marginal_of_isNonSignalling
    {P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)}
    (hP : IsNonSignalling P) (i j : Fin 3) (x : Fin 3 → Fin 2) :
    (∑ a : Fin 3 → Fin 2, signBit (a i) * signBit (a j) * P a x) = corr2 P i j (x i) (x j) := by
  by_cases hij : i = j
  · subst hij
    have hsq (a : Fin 3 → Fin 2) : signBit (a i) * signBit (a i) = 1 := by
      rcases fin2_cases (a i) with h | h <;> simp [h]
    simp only [hsq, one_mul, corr2_def]; rw [hP.isBehaviour.sum_eq_one, hP.isBehaviour.sum_eq_one]
  · let S : Finset (Fin 3) := Finset.univ \ {i, j}
    have hm (k : Fin 3) : k ∉ S ↔ k = i ∨ k = j := by simp [S, or_iff_not_imp_left]
    have hS (y : Fin 3 → Fin 2) :
        (∑ a : Fin 3 → Fin 2, signBit (a i) * signBit (a j) * P a y) =
          ∑ b₀ : Fin 2, ∑ b₁ : Fin 2, signBit b₀ * signBit b₁ *
            marginalSum S (fun k ↦ if k = i then b₀ else b₁) P y := by
      have hsplit (a : Fin 3 → Fin 2) : signBit (a i) * signBit (a j) * P a y =
          ∑ b₀ : Fin 2, ∑ b₁ : Fin 2, signBit b₀ * signBit b₁ *
            if ∀ k ∉ S, a k = (if k = i then b₀ else b₁) then P a y else 0 := by
        simp_rw [hm, or_imp, forall_and, forall_eq]
        rcases fin2_cases (a i) with hi | hi <;> rcases fin2_cases (a j) with hj | hj <;>
          simp [hi, hj, Ne.symm hij]
      simp_rw [hsplit]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₀ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b₁ _ ↦ by rw [marginalSum_def, Finset.mul_sum]; convert rfl
    rw [hS x, corr2_def]; dsimp only
    rw [hS (fun k ↦ if k = i then x i else if k = j then x j else 0)]
    refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
      congrArg (signBit b₀ * signBit b₁ * ·) <| hP.marginal_eq S _ fun k hk ↦ by
        rcases (hm k).mp hk with rfl | rfl <;> simp [Ne.symm hij]

/-- Tripartite GMNL functional `I^{169}_{GMNL}(P)` (Appendix A,
lines 462–465). -/
def i169GMNL (P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) : ℝ :=
  -16 - corr1 P 0 0 + corr1 P 0 1 - corr1 P 1 0 + corr1 P 1 1
    - corr2 P 0 1 0 1 - 3 * corr2 P 0 1 1 0 + 4 * corr1 P 2 0
    + corr2 P 0 2 0 0 + corr2 P 0 2 1 0 - 2 * corr2 P 1 2 0 0
    + 3 * corr3 P 0 0 0 + 5 * corr3 P 1 0 0 + 4 * corr3 P 0 1 0 - 4 * corr3 P 1 1 0
    - 2 * corr2 P 0 2 1 1 + corr2 P 1 2 0 1 + corr2 P 1 2 1 1
    + 3 * corr3 P 0 0 1 - 2 * corr3 P 1 0 1 + 3 * corr3 P 0 1 1 + 4 * corr3 P 1 1 1

/-- Definitional unfolding of `i169GMNL`. -/
theorem i169GMNL_def (P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) :
    i169GMNL P =
      -16 - corr1 P 0 0 + corr1 P 0 1 - corr1 P 1 0 + corr1 P 1 1
        - corr2 P 0 1 0 1 - 3 * corr2 P 0 1 1 0 + 4 * corr1 P 2 0
        + corr2 P 0 2 0 0 + corr2 P 0 2 1 0 - 2 * corr2 P 1 2 0 0
        + 3 * corr3 P 0 0 0 + 5 * corr3 P 1 0 0 + 4 * corr3 P 0 1 0 - 4 * corr3 P 1 1 0
        - 2 * corr2 P 0 2 1 1 + corr2 P 1 2 0 1 + corr2 P 1 2 1 1
        + 3 * corr3 P 0 0 1 - 2 * corr3 P 1 0 1 + 3 * corr3 P 0 1 1 + 4 * corr3 P 1 1 1 := by
  rfl

private lemma sum_sign_convexComb {m : ℕ} (w : (Fin 3 → Fin 2) → ℝ) (x : Fin 3 → Fin 2)
    (q : Fin m → ℝ) (Q : Fin m → Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) :
    (∑ a : Fin 3 → Fin 2, w a * ∑ l, q l * Q l a x) =
      ∑ l, q l * ∑ a : Fin 3 → Fin 2, w a * Q l a x := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `i169GMNL` is affine on finite convex combinations (`∑ l, q l = 1`). -/
theorem i169GMNL_convexComb {m : ℕ} (q : Fin m → ℝ)
    (Q : Fin m → Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2))
    (hsum : ∑ l, q l = 1) :
    i169GMNL (fun a x ↦ ∑ l, q l * Q l a x) = ∑ l, q l * i169GMNL (Q l) := by
  have hmul : ∀ (c : ℝ) (g : Fin m → ℝ), (∑ l, q l * (c * g l)) = c * ∑ l, q l * g l :=
    fun c g ↦ by simp_rw [mul_left_comm (q _), ← Finset.mul_sum]
  symm; simp only [i169GMNL_def, corr1_def, corr2_def, corr3_def, mul_add, mul_sub, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hmul]
  rw [← Finset.sum_mul, hsum, one_mul]; simp_rw [← sum_sign_convexComb]

end CorrelatorsAndWitness

/-! ### 5. Biseparable bound `I^{169}_{GMNL}(P) ≤ 0` for `P ∈ 𝒩²_3` -/
section BiseparableBound

private def otherPairEquiv (s : Fin 3) :
    Fin 2 ≃ {i : Fin 3 // i ∉ ({s} : Finset (Fin 3))} where
  toFun j := ⟨s.succAbove j, by simp [Fin.succAbove_ne]⟩
  invFun i :=
    if h : i.1.val < s.val then ⟨i.1.val, by have hs := s.isLt; omega⟩
    else ⟨i.1.val - 1, by have hi := i.1.isLt; omega⟩
  left_inv j := by fin_cases s <;> fin_cases j <;> rfl
  right_inv i := by
    rcases i with ⟨k, hk⟩; have hks : k ≠ s := by simpa using hk
    fin_cases s <;> fin_cases k <;> first | exact absurd rfl hks | rfl

private def box12Prod (s : Fin 3) (f : Fin 2 → Fin 2)
    (Q : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)) :
    Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  match s with
  | ⟨0, _⟩ => fun a x ↦ (if a 0 = f (x 0) then (1 : ℝ) else 0) * Q ![a 1, a 2] ![x 1, x 2]
  | ⟨1, _⟩ => fun a x ↦ (if a 1 = f (x 1) then (1 : ℝ) else 0) * Q ![a 0, a 2] ![x 0, x 2]
  | ⟨2, _⟩ => fun a x ↦ (if a 2 = f (x 2) then (1 : ℝ) else 0) * Q ![a 0, a 1] ![x 0, x 1]

private lemma sum_box12Prod_zero (f : Fin 2 → Fin 2)
    (Q : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2))
    (g : (Fin 3 → Fin 2) → ℝ) (x₀ x₁ x₂ : Fin 2) :
    (∑ a : Fin 3 → Fin 2, g a * box12Prod 0 f Q a ![x₀, x₁, x₂]) =
      g ![f x₀, 0, 0] * Q ![0, 0] ![x₁, x₂] + g ![f x₀, 0, 1] * Q ![0, 1] ![x₁, x₂] +
      g ![f x₀, 1, 0] * Q ![1, 0] ![x₁, x₂] + g ![f x₀, 1, 1] * Q ![1, 1] ![x₁, x₂] := by
  rw [sum_pi_fin3_fin2]; simp only [box12Prod, vec3_0, vec3_1, vec3_2]
  rcases fin2_cases (f x₀) with hf | hf <;> simp [hf]

private lemma sum_box12Prod_one (f : Fin 2 → Fin 2)
    (Q : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2))
    (g : (Fin 3 → Fin 2) → ℝ) (x₀ x₁ x₂ : Fin 2) :
    (∑ a : Fin 3 → Fin 2, g a * box12Prod 1 f Q a ![x₀, x₁, x₂]) =
      g ![0, f x₁, 0] * Q ![0, 0] ![x₀, x₂] + g ![0, f x₁, 1] * Q ![0, 1] ![x₀, x₂] +
      g ![1, f x₁, 0] * Q ![1, 0] ![x₀, x₂] + g ![1, f x₁, 1] * Q ![1, 1] ![x₀, x₂] := by
  rw [sum_pi_fin3_fin2]; simp only [box12Prod, vec3_0, vec3_1, vec3_2]
  rcases fin2_cases (f x₁) with hf | hf <;> simp [hf]

private lemma sum_box12Prod_two (f : Fin 2 → Fin 2)
    (Q : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2))
    (g : (Fin 3 → Fin 2) → ℝ) (x₀ x₁ x₂ : Fin 2) :
    (∑ a : Fin 3 → Fin 2, g a * box12Prod 2 f Q a ![x₀, x₁, x₂]) =
      g ![0, 0, f x₂] * Q ![0, 0] ![x₀, x₁] + g ![0, 1, f x₂] * Q ![0, 1] ![x₀, x₁] +
      g ![1, 0, f x₂] * Q ![1, 0] ![x₀, x₁] + g ![1, 1, f x₂] * Q ![1, 1] ![x₀, x₁] := by
  rw [sum_pi_fin3_fin2]; simp only [box12Prod, vec3_0, vec3_1, vec3_2]
  rcases fin2_cases (f x₂) with hf | hf <;> simp [hf]

private lemma input_vec_0 (x₀ : Fin 2) :
    (fun k : Fin 3 ↦ if k = 0 then x₀ else 0) = ![x₀, 0, 0] := by ext k; fin_cases k <;> rfl
private lemma input_vec_1 (x₁ : Fin 2) :
    (fun k : Fin 3 ↦ if k = 1 then x₁ else 0) = ![0, x₁, 0] := by ext k; fin_cases k <;> rfl
private lemma input_vec_2 (x₂ : Fin 2) :
    (fun k : Fin 3 ↦ if k = 2 then x₂ else 0) = ![0, 0, x₂] := by ext k; fin_cases k <;> rfl
private lemma input_vec_01 (x₀ x₁ : Fin 2) : (fun k : Fin 3 ↦
    if k = 0 then x₀ else if k = 1 then x₁ else 0) = ![x₀, x₁, 0] := by ext k; fin_cases k <;> rfl
private lemma input_vec_02 (x₀ x₂ : Fin 2) : (fun k : Fin 3 ↦
    if k = 0 then x₀ else if k = 2 then x₂ else 0) = ![x₀, 0, x₂] := by ext k; fin_cases k <;> rfl
private lemma input_vec_12 (x₁ x₂ : Fin 2) : (fun k : Fin 3 ↦
    if k = 1 then x₁ else if k = 2 then x₂ else 0) = ![0, x₁, x₂] := by ext k; fin_cases k <;> rfl

private lemma i169GMNL_box12Prod_le_zero (s : Fin 3) (f : Fin 2 → Fin 2)
    {Q : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)} (hQ : IsNonSignalling Q) :
    i169GMNL (box12Prod s f Q) ≤ 0 := by
  let q (b₀ b₁ y₀ y₁ : Fin 2) : ℝ := Q ![b₀, b₁] ![y₀, y₁]
  have h : ∀ b₀ b₁ y₀ y₁ : Fin 2, 0 ≤ q b₀ b₁ y₀ y₁ := fun _ _ _ _ ↦ hQ.isBehaviour.nonneg _ _
  have hq_eq : ∀ b₀ b₁ y₀ y₁ : Fin 2, Q ![b₀, b₁] ![y₀, y₁] = q b₀ b₁ y₀ y₁ := fun _ _ _ _ ↦ rfl
  let n (y₀ y₁ : Fin 2) : ℝ := q 0 0 y₀ y₁ + q 0 1 y₀ y₁ + q 1 0 y₀ y₁ + q 1 1 y₀ y₁
  let z₀ (y₀ b₀ : Fin 2) : ℝ := q b₀ 0 y₀ 0 + q b₀ 1 y₀ 0 - q b₀ 0 y₀ 1 - q b₀ 1 y₀ 1
  let z₁ (y₁ b₁ : Fin 2) : ℝ := q 0 b₁ 0 y₁ + q 1 b₁ 0 y₁ - q 0 b₁ 1 y₁ - q 1 b₁ 1 y₁
  have hn : ∀ y₀ y₁ : Fin 2, n y₀ y₁ = 1 := fun y₀ y₁ ↦ by
    have hs := hQ.isBehaviour.sum_eq_one ![y₀, y₁]; rwa [sum_pi_fin2_fin2] at hs
  have hz0 (y₀ b₀ : Fin 2) : z₀ y₀ b₀ = 0 := by
    have hm := hQ.marginal_eq {1} ![b₀, 0] (x := ![y₀, 0]) (x' := ![y₀, 1])
      fun i hi ↦ by fin_cases i <;> simp_all
    simp only [marginalSum_def, sum_pi_fin2_fin2, Fin.forall_fin_two] at hm
    rcases fin2_cases b₀ with rfl | rfl <;> (simp at hm; dsimp only [z₀, q]; linarith)
  have hz1 (y₁ b₁ : Fin 2) : z₁ y₁ b₁ = 0 := by
    have hm := hQ.marginal_eq {0} ![0, b₁] (x := ![0, y₁]) (x' := ![1, y₁])
      fun i hi ↦ by fin_cases i <;> simp_all
    simp only [marginalSum_def, sum_pi_fin2_fin2, Fin.forall_fin_two] at hm
    rcases fin2_cases b₁ with rfl | rfl <;> (simp at hm; dsimp only [z₁, q]; linarith)
  have farkas (dual rem : ℝ) {lhs : ℝ}
      (hd : dual = 16 := by simp [hn, hz0, hz1]; norm_num)
      (hr : 0 ≤ rem := by
        repeat' first | refine add_nonneg ?_ ?_ | exact mul_nonneg (by norm_num) (h _ _ _ _))
      (hid : dual - (lhs + 16) = rem := by dsimp only [n, z₀, z₁]; ring) : lhs ≤ 0 := by
    linarith
  have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  rcases hs3 with rfl | rfl | rfl
  · simp only [i169GMNL_def, corr1_def, corr2_def, corr3_def, input_vec_0, input_vec_1,
      input_vec_2, input_vec_01, input_vec_02, input_vec_12, sum_box12Prod_zero, hq_eq]
    rcases fin2_cases (f 0) with hf0 | hf0 <;> rcases fin2_cases (f 1) with hf1 | hf1 <;>
      simp only [hf0, hf1, vec3_0, vec3_1, vec3_2, signBit_zero, signBit_one]
    · exact farkas (8 * n 0 0 + 8 * n 1 1 - 4 * z₀ 0 1)
        (24 * q 0 1 0 0 + 8 * q 1 0 0 1 + 16 * q 0 1 1 1 + 16 * q 1 0 1 1)
    · exact farkas (4 * n 0 0 + 4 * n 0 1 + 8 * n 1 0 - 4 * z₀ 0 0)
        (16 * q 1 1 0 0 + 16 * q 0 1 0 1 + 8 * q 1 0 0 1 + 16 * q 0 1 1 0 + 16 * q 1 0 1 0)
    · exact farkas (8 * n 0 0 + 2 * n 1 0 + 6 * n 1 1 - 6 * z₀ 0 0 +
          2 * z₀ 0 1 + 4 * z₀ 1 1 - 8 * z₁ 0 1 + 4 * z₁ 1 0)
        (16 * q 0 0 0 1 + 8 * q 0 0 1 0 + 24 * q 1 1 1 0 + 8 * q 0 1 1 1)
    · exact farkas (10 * n 0 0 + 6 * n 1 1 + 2 * z₀ 1 0 - 2 * z₀ 1 1 +
          2 * z₁ 1 0 - 2 * z₁ 1 1)
        (16 * q 0 0 0 0 + 24 * q 1 1 0 0 + 8 * q 0 0 1 1 + 16 * q 1 1 1 1)
  · simp only [i169GMNL_def, corr1_def, corr2_def, corr3_def, input_vec_0, input_vec_1,
      input_vec_2, input_vec_01, input_vec_02, input_vec_12, sum_box12Prod_one, hq_eq]
    rcases fin2_cases (f 0) with hf0 | hf0 <;> rcases fin2_cases (f 1) with hf1 | hf1 <;>
      simp only [hf0, hf1, vec3_0, vec3_1, vec3_2, signBit_zero, signBit_one]
    · exact farkas (12 * n 0 0 + 4 * n 0 1 - 4 * z₀ 0 0 - 4 * z₁ 0 1)
        (16 * q 0 1 0 0 + 16 * q 1 0 0 0 + 16 * q 0 1 0 1 + 8 * q 1 0 0 1 + 8 * q 0 1 1 0)
    · exact farkas (8 * n 1 0 + 8 * n 1 1 - 4 * z₁ 0 1)
        (24 * q 0 1 1 0 + 16 * q 1 0 1 0 + 16 * q 0 0 1 1 + 16 * q 1 1 1 1)
    · exact farkas (8 * n 0 0 + 4 * n 1 0 + 4 * n 1 1 - 8 * z₁ 0 1)
        (8 * q 0 1 0 0 + 8 * q 0 0 1 0 + 24 * q 1 1 1 0 + 8 * q 0 1 1 1 + 8 * q 1 0 1 1)
    · exact farkas (8 * n 0 0 + 8 * n 1 1 - 8 * z₀ 0 0 + 4 * z₀ 0 1 +
          4 * z₀ 1 0 - 4 * z₀ 1 1 + 8 * z₁ 1 0)
        (24 * q 1 1 0 0 + 24 * q 0 0 0 1 + 16 * q 1 1 1 1)
  · simp only [i169GMNL_def, corr1_def, corr2_def, corr3_def, input_vec_0, input_vec_1,
      input_vec_2, input_vec_01, input_vec_02, input_vec_12, sum_box12Prod_two, hq_eq]
    rcases fin2_cases (f 0) with hf0 | hf0 <;> rcases fin2_cases (f 1) with hf1 | hf1 <;>
      simp only [hf0, hf1, vec3_0, vec3_1, vec3_2, signBit_zero, signBit_one]
    · exact farkas (12 * n 0 0 + 4 * n 0 1 - 4 * z₀ 0 0)
        (8 * q 0 1 0 0 + 16 * q 1 0 0 0 + 16 * q 0 1 0 1 + 8 * q 1 0 0 1)
    · exact farkas (8 * n 0 0 + 8 * n 1 1 - 8 * z₁ 0 0)
        (16 * q 1 0 1 0 + 16 * q 0 0 1 1 + 16 * q 1 1 1 1)
    · exact farkas (4 * n 1 0 + 12 * n 1 1 - 4 * z₀ 0 0 + 8 * z₀ 1 1 -
          4 * z₁ 0 1 + 4 * z₁ 1 0 - 4 * z₁ 1 1)
        (8 * q 0 0 0 1 + 16 * q 0 0 1 0 + 24 * q 1 1 1 0 + 24 * q 0 1 1 1 + 8 * q 1 0 1 1)
    · exact farkas (4 * n 0 0 + 8 * n 0 1 + 4 * n 1 0 - 4 * z₁ 0 1)
        (16 * q 0 0 0 0 + 8 * q 1 1 0 0 + 16 * q 0 0 0 1 + 16 * q 1 1 0 1 +
          8 * q 0 0 1 0 + 16 * q 1 1 1 0)

private lemma otherPair_eq (s : Fin 3) (a : Fin 3 → Fin 2) :
    (fun i : {i : Fin 3 // i ∉ ({s} : Finset (Fin 3))} ↦ a i.1) =
      (fun j ↦ match s with
        | ⟨0, _⟩ => ![a 1, a 2] j | ⟨1, _⟩ => ![a 0, a 2] j | ⟨2, _⟩ => ![a 0, a 1] j) ∘
      (otherPairEquiv s).symm := by
  ext ⟨k, hk⟩; have hks : k ≠ s := by simpa using hk
  fin_cases s <;> fin_cases k <;> first | exact absurd rfl hks | rfl

private lemma i169GMNL_singletonBipartition_le_zero (s : Fin 3)
    (P₁ : Behaviour (fun _ : ({s} : Finset (Fin 3)) ↦ Fin 2)
      (fun _ : ({s} : Finset (Fin 3)) ↦ Fin 2))
    (P₂ : Behaviour (fun _ : {i : Fin 3 // i ∉ ({s} : Finset (Fin 3))} ↦ Fin 2)
      (fun _ : {i : Fin 3 // i ∉ ({s} : Finset (Fin 3))} ↦ Fin 2))
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂) :
    i169GMNL (bipartitionProd {s} P₁ P₂) ≤ 0 := by
  let p₁ : Fin 2 → Fin 2 → ℝ := fun x a ↦ P₁ (fun _ ↦ a) (fun _ ↦ x)
  have hun (g : ({s} : Finset (Fin 3)) → Fin 2) : g = fun _ ↦ g ⟨s, by simp⟩ :=
    funext fun ⟨i, hi⟩ ↦ by simp only [Finset.mem_singleton] at hi; subst hi; rfl
  have hp₁_sum (x : Fin 2) : p₁ x 0 + p₁ x 1 = 1 := by
    have hs := hP₁.isBehaviour.sum_eq_one (fun _ ↦ x)
    let e : Fin 2 ≃ (({s} : Finset (Fin 3)) → Fin 2) :=
      { toFun := fun b _ ↦ b, invFun := fun f ↦ f ⟨s, by simp⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun f ↦ (hun f).symm }
    rwa [← Equiv.sum_comp e, Fin.sum_univ_two] at hs
  let Q : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) :=
    fun b y ↦ P₂ (fun i ↦ b ((otherPairEquiv s).symm i)) (fun i ↦ y ((otherPairEquiv s).symm i))
  have hQ : IsNonSignalling Q := isNonSignalling_reindex (otherPairEquiv s) hP₂
  let fList : Fin 4 → Fin 2 → Fin 2
    | 0 => fun _ ↦ 0 | 1 => fun x ↦ if x = 0 then 0 else 1
    | 2 => fun x ↦ if x = 0 then 1 else 0 | 3 => fun _ ↦ 1
  let w : Fin 4 → ℝ := fun l ↦ p₁ 0 (fList l 0) * p₁ 1 (fList l 1)
  have hw_sum : ∑ l : Fin 4, w l = 1 := by
    rw [Fin.sum_univ_four]
    rw [show w 0 + w 1 + w 2 + w 3 = (p₁ 0 0 + p₁ 0 1) * (p₁ 1 0 + p₁ 1 1) by
      simp [w, fList]; ring, hp₁_sum 0, hp₁_sum 1, mul_one]
  have hP₁_eq (a x : ({s} : Finset (Fin 3)) → Fin 2) : P₁ a x = ∑ l : Fin 4,
      w l * (if a ⟨s, by simp⟩ = fList l (x ⟨s, by simp⟩) then (1 : ℝ) else 0) := by
    have hs0 := hp₁_sum 0; have hs1 := hp₁_sum 1; dsimp only [p₁] at hs0 hs1
    rw [hun a, hun x, Fin.sum_univ_four]
    rcases fin2_cases (a ⟨s, by simp⟩) with ha0 | ha0 <;>
      rcases fin2_cases (x ⟨s, by simp⟩) with hx0 | hx0 <;>
      simp only [ha0, hx0, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one,
        mul_zero, add_zero, zero_add, w, fList, p₁] <;>
      first | rw [← mul_add, hs1, mul_one] | rw [← add_mul, hs0, one_mul]
  have hprod_eq : bipartitionProd {s} P₁ P₂ =
      fun a x ↦ ∑ l : Fin 4, w l * box12Prod s (fList l) Q a x := by
    ext a x; rw [bipartitionProd_def, hP₁_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc]; congr 1; rw [otherPair_eq s a, otherPair_eq s x]; fin_cases s <;> rfl
  rw [hprod_eq, i169GMNL_convexComb w _ hw_sum]
  exact Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hP₁.isBehaviour.nonneg _ _) (hP₁.isBehaviour.nonneg _ _))
    (i169GMNL_box12Prod_le_zero s (fList l) hQ)

private lemma i169GMNL_bipartition_card_one (S : Finset (Fin 3)) (hS : S.card = 1)
    (P₁ : Behaviour (fun _ : S ↦ Fin 2) (fun _ : S ↦ Fin 2))
    (P₂ : Behaviour (fun _ : {i // i ∉ S} ↦ Fin 2) (fun _ : {i // i ∉ S} ↦ Fin 2))
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂) :
    i169GMNL (bipartitionProd S P₁ P₂) ≤ 0 := by
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS
  exact i169GMNL_singletonBipartition_le_zero s P₁ P₂ hP₁ hP₂

/-- Every biseparable non-signalling tripartite box satisfies `I^{169}_{GMNL}(P) ≤ 0`
(Appendix A, line 465). -/
theorem i169GMNL_le_zero_of_isBiseparableNS
    {P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)}
    (hP : IsBiseparableNS P) : i169GMNL P ≤ 0 := by
  obtain ⟨m, q, α, P₁, P₂, hq, hsum, hα, hNS, rfl⟩ := (isBiseparableNS_iff P).mp hP
  rw [i169GMNL_convexComb q _ hsum]
  refine Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hq l) ?_
  have hcard_lt : (α l).card < 3 := lt_of_le_of_ne (by simpa using Finset.card_le_univ (α l))
    fun h ↦ (hα l).2 (Finset.eq_univ_of_card _ (by simpa using h))
  rcases (by have := Finset.Nonempty.card_pos (hα l).1; omega :
      (α l).card = 1 ∨ (α l).card = 2) with h1 | h2
  · exact i169GMNL_bipartition_card_one (α l) h1 (P₁ l) (P₂ l) (hNS l).1 (hNS l).2
  · rw [← @bipartitionProd_compl 3 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (α l) (P₁ l) (P₂ l)]
    refine i169GMNL_bipartition_card_one (Finset.univ \ α l) ?_ _ _
      (isNonSignalling_reindex (Equiv.subtypeEquivRight fun _ ↦ by simp) (hNS l).2)
      (isNonSignalling_reindex (Equiv.subtypeEquivRight fun _ ↦ by simp) (hNS l).1)
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]; omega

end BiseparableBound

/-! ### 6. Evaluations and GMNL superactivation (`\label{Eq: finalbox}`, lines 244–248) -/
section GMNLWitness

/-- `I^{169}_{GMNL}(P_C^{12} δ_{0, a₃}) = 0` (Section 3, line 244). -/
theorem i169GMNL_corrBox12Zero : i169GMNL corrBox12Zero = 0 := by
  simp only [i169GMNL_def, corr1_def, corr2_def, corr3_def, sum_pi_fin3_fin2, corrBox12Zero_apply]
  norm_num
/-- `I^{169}_{GMNL}(P_C^{13} δ_{0, a₂}) = 0` (Section 3, line 244). -/
theorem i169GMNL_corrBox13Zero : i169GMNL corrBox13Zero = 0 := by
  simp only [i169GMNL_def, corr1_def, corr2_def, corr3_def, sum_pi_fin3_fin2, corrBox13Zero_apply]
  norm_num
/-- `I^{169}_{GMNL}(P_GMNL) = 12` (Section 3, line 244). -/
theorem i169GMNL_pGMNL : i169GMNL pGMNL = 12 := by
  simp only [i169GMNL_def, corr1_def, corr2_def, corr3_def, sum_pi_fin3_fin2, pGMNL_apply]
  norm_num

/-- `I^{169}_{GMNL}(P') = 6` (Section 3, line 246). -/
theorem i169GMNL_prExampleWired : i169GMNL prExampleWired = 6 := by
  let q : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  let B : Fin 3 → Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
    ![corrBox12Zero, corrBox13Zero, pGMNL]
  have hrew : prExampleWired = fun a x ↦ ∑ l, q l * B l a x := by
    ext a x; rw [prExampleWired_eq, Fin.sum_univ_three]; rfl
  rw [hrew, i169GMNL_convexComb q B (by rw [Fin.sum_univ_three]; simp [q]; norm_num),
    Fin.sum_univ_three]
  simp only [one_div, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    q, B, i169GMNL_corrBox12Zero, i169GMNL_corrBox13Zero, i169GMNL_pGMNL]; norm_num

private lemma isGMNL_of_i169GMNL_pos
    {P : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)}
    (hNS : IsNonSignalling P) (hpos : 0 < i169GMNL P) : IsGMNL P :=
  isGMNL_of_bipartition_bound i169GMNL (fun _ q Q _ hsum ↦ i169GMNL_convexComb q Q hsum)
    (fun α hne huniv P₁ P₂ hP₁ hP₂ ↦ i169GMNL_le_zero_of_isBiseparableNS <|
      (isBiseparableNS_iff _).mpr ⟨1, fun _ ↦ 1, fun _ ↦ α, fun _ ↦ P₁, fun _ ↦ P₂,
        fun _ ↦ zero_le_one, by simp, fun _ ↦ ⟨hne, huniv⟩,
        fun _ ↦ ⟨hP₁, hP₂⟩, by ext a x; simp⟩)
    hNS hpos

/-- `pGMNL` is genuinely multipartite nonlocal (`IsGMNL pGMNL`, Section 3, line 236). -/
theorem isGMNL_pGMNL : IsGMNL pGMNL :=
  isGMNL_of_i169GMNL_pos isNonSignalling_pGMNL (by rw [i169GMNL_pGMNL]; norm_num)

/-- Superactivation of GMNL: wiring two copies of `prExample` via `tripartiteXorWiring`
produces a genuinely multipartite nonlocal box (`IsGMNL prExampleWired`, line 248). -/
theorem isGMNL_prExampleWired : IsGMNL prExampleWired :=
  isGMNL_of_i169GMNL_pos isNonSignalling_prExampleWired
    (by rw [i169GMNL_prExampleWired]; norm_num)

end GMNLWitness
end Papers.arxiv_2609_07380
