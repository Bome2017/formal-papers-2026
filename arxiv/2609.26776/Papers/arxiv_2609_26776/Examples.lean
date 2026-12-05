module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Enrique Lincovil Curivil, Alexandre
   Galvão Patriota, "Birnbaum's principles in Venn diagrams: Extended version with Lean
   verification", arXiv:2609.26776, https://arxiv.org/abs/2609.26776. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26776.Procedures

import Mathlib.Tactic.FinCases

/-!
# Worked Finite Examples, Separations, and Non-Vacuity Witnesses

Formalizes every worked example and numerical table of `arXiv:2609.26776`, together with explicit
non-vacuity witnesses for Theorem `BT1`, Corollary `BT2`, and Corollary `BT3`:

- Example 1.1 (`\label{inference_bases}`) and Example 2.1: models `E_0, E_1, E_2, E_T`, their
  MLEs, coincidence of induced MLE models, and concrete `L`-pairs.
- Example 2.2 (`\label{ex:pairs-in-S}`): minimal sufficient statistics `M` and `M_T`, Table 2
  induced probabilities, and all six `S`-pairs.
- Example 2.3 (`\label{Cond-example}`): ancillaries `U, V`, conditional models `E_{0|U=0}`,
  `E_{0|V=0}`, `E_{0|V=1}` (Tables 3–4), induced MLE law (Table 5), and non-transitivity of `C`.
- Example 2.4 (`\label{Hierarchical-Example}`): hierarchical mixture `E^\star` of `E_3` and
  `E_4` (Table 6), five `C`-pairs, shared MLE with differing induced laws (Table 7).
- Example 2.5 (`\label{ex:incomparability-S-C}`): `p_A ∈ S \ C` (also `SC_red \ C`) and
  `p_B ∈ C \ S`, proving `S ⊈ C` and `C ⊈ S`.
- Example 3.7 (`\label{preservs_S}`): explicit `E_5 / E_6` pair in `L \ (S ∪ C)` and `evPValue`
  witnessing `G_L^([0, 1]) ⊂ G_S^([0, 1])`, plus concrete `BT2`/`BT3` applications.

## Source correspondence

- Example 1.1 (`\label{inference_bases}`), Example 2.1: `exE0`, `exE1`, `exE2`, `exET`.
- Example 2.2 (`\label{ex:pairs-in-S}`): `exM`, `exMT`, `ex_pairs_in_S`.
- Example 2.3 (`\label{Cond-example}`): `exE0CondU0`, `exE0CondV0`, `exE0CondV1`,
  `exCond_not_transitive`.
- Example 2.4 (`\label{Hierarchical-Example}`): `exE3`, `exE4`, `exEStar`, `exHierarchical_relC`,
  `exHierarchical_mle_induced_ne`.
- Example 2.5 (`\label{ex:incomparability-S-C}`): `exPairA_mem_S_diff_C`, `exPairB_mem_C_diff_S`,
  `relS_not_subset_relC`, `relC_not_subset_relS`.
- Example 3.7 (`\label{preservs_S}`): `exE5`, `exE6`, `ex_E5_E6_mem_L_diff_SC`,
  `exPValue_mem_S_diff_L`.
- Non-vacuity of `BT2`, `BT3`: `witness_corollary_BT2`, `witness_corollary_BT3`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_26776

section JointMarginalSumModels

/-- Canonical injective code on `{0, 1}² = Fin 2 × Fin 2`. -/
def exPairCode (p : Fin 2 × Fin 2) : ℕ := 2 * p.1.val + p.2.val

/-- Injectivity of `exPairCode`. -/
lemma exPairCode_injective : Function.Injective exPairCode := by
  intro p₁ p₂ h
  rcases p₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
  rcases p₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
  simp only [exPairCode] at h
  ext <;> dsimp only <;> omega

/-- Probability mass values for `E_0` (Table 1 of `arXiv:2609.26776`). -/
noncomputable def exE0Fun (θ : Fin 2) (p : Fin 2 × Fin 2) : ℝ :=
  if θ = 0 then (if p.1 = p.2 then 1 / 10 else 4 / 10)
  else (if p.1 = p.2 then 3 / 10 else 2 / 10)

/-- Joint statistical model `E_0` on `{0, 1}²` with parameter space `Θ = Fin 2`. -/
noncomputable def exE0 : StatisticalModel.{0, 0} (Fin 2) where
  X := Fin 2 × Fin 2
  fintypeX := inferInstance
  nonemptyX := ⟨(0, 0)⟩
  pmf θ := pmfOfReal (exE0Fun θ)
    (fun p ↦ by fin_cases θ <;> fin_cases p <;> norm_num [exE0Fun])
    (by
      rw [Fintype.sum_prod_type]
      fin_cases θ <;> simp only [Fin.sum_univ_two, exE0Fun] <;> norm_num)
  effective p := ⟨0, by
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    fin_cases p <;> norm_num [exE0Fun]⟩
  code := exPairCode
  code_injective := exPairCode_injective

/-- Pointwise PMF evaluation for `exE0`. -/
lemma exE0_mass (θ : Fin 2) (p : Fin 2 × Fin 2) : exE0.mass θ p = exE0Fun θ p := by
  let p' : exE0.X := p
  change exE0.mass θ p' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exE0, p']
  exact pmfOfReal_toReal _ _ _ p

/-- Marginal statistical model `E_1` (and `E_2`) with uniform `{0, 1}` distribution. -/
noncomputable def exMarginalModel : StatisticalModel.{0, 0} (Fin 2) where
  X := Fin 2
  fintypeX := inferInstance
  nonemptyX := ⟨0⟩
  pmf _ := pmfOfReal (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ by norm_num) (by simp)
  effective _ := ⟨0, by rw [pmfOfReal_apply, ENNReal.ofReal_pos]; norm_num⟩
  code := Fin.val
  code_injective := Fin.val_injective

/-- First marginal model `E_1`. -/
noncomputable abbrev exE1 : StatisticalModel.{0, 0} (Fin 2) := exMarginalModel

/-- Second marginal model `E_2`. -/
noncomputable abbrev exE2 : StatisticalModel.{0, 0} (Fin 2) := exMarginalModel

/-- Pointwise PMF evaluation for `exMarginalModel` (`E_1` and `E_2`). -/
lemma exMarginalModel_mass (θ x : Fin 2) : exMarginalModel.mass θ x = 1 / 2 := by
  let x' : exMarginalModel.X := x
  change exMarginalModel.mass θ x' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exMarginalModel, x']
  exact pmfOfReal_toReal _ _ _ x

/-- Induced distribution of `X_1` under `E_0` equals `E_1`. -/
theorem inducedMass_X1_eq_exE1 (θ x : Fin 2) :
    inducedMass exE0 (fun p : exE0.X ↦ p.1) θ x = exE1.mass θ x := by
  classical
  rw [inducedMass_def]
  change (∑ p : Fin 2 × Fin 2, if p.1 = x then exE0.mass θ p else 0) = exE1.mass θ x
  rw [Fintype.sum_prod_type, exMarginalModel_mass]
  fin_cases θ <;> fin_cases x <;>
    simp [Fin.sum_univ_two, exE0_mass, exE0Fun] <;> norm_num

/-- Induced distribution of `X_2` under `E_0` equals `E_2`. -/
theorem inducedMass_X2_eq_exE2 (θ x : Fin 2) :
    inducedMass exE0 (fun p : exE0.X ↦ p.2) θ x = exE2.mass θ x := by
  classical
  rw [inducedMass_def]
  change (∑ p : Fin 2 × Fin 2, if p.2 = x then exE0.mass θ p else 0) = exE2.mass θ x
  rw [Fintype.sum_prod_type, exMarginalModel_mass]
  fin_cases θ <;> fin_cases x <;>
    simp [Fin.sum_univ_two, exE0_mass, exE0Fun] <;> norm_num

/-- Sum statistic `T(X_1, X_2) = X_1 + X_2 ∈ Fin 3`. -/
def exT (p : exE0.X) : Fin 3 := ⟨p.1.val + p.2.val, by omega⟩

/-- Probability mass values for `E_T` (Table 1 of `arXiv:2609.26776`). -/
noncomputable def exETFun (θ : Fin 2) (t : Fin 3) : ℝ :=
  if θ = 0 then (if t = 1 then 8 / 10 else 1 / 10)
  else (if t = 1 then 4 / 10 else 3 / 10)

/-- Statistical model `E_T` on `{0, 1, 2}` induced by `T(X_1, X_2) = X_1 + X_2`. -/
noncomputable def exET : StatisticalModel.{0, 0} (Fin 2) where
  X := Fin 3
  fintypeX := inferInstance
  nonemptyX := ⟨0⟩
  pmf θ := pmfOfReal (exETFun θ)
    (fun t ↦ by fin_cases θ <;> fin_cases t <;> norm_num [exETFun])
    (by fin_cases θ <;> simp only [Fin.sum_univ_three, exETFun] <;> norm_num)
  effective t := ⟨0, by
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    fin_cases t <;> norm_num [exETFun]⟩
  code := Fin.val
  code_injective := Fin.val_injective

/-- Pointwise PMF evaluation for `exET`. -/
lemma exET_mass (θ : Fin 2) (t : Fin 3) : exET.mass θ t = exETFun θ t := by
  let t' : exET.X := t
  change exET.mass θ t' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exET, t']
  exact pmfOfReal_toReal _ _ _ t

/-- Induced model of `exT` under `exE0` matches `exET`. -/
theorem inducedMass_exT_eq_exET (θ : Fin 2) (t : Fin 3) :
    inducedMass exE0 exT θ t = exET.mass θ t := by
  classical
  rw [inducedMass_def]
  change (∑ p : Fin 2 × Fin 2, if exT p = t then exE0.mass θ p else 0) = exET.mass θ t
  rw [Fintype.sum_prod_type, exET_mass]
  fin_cases θ <;> fin_cases t <;>
    simp [Fin.sum_univ_two, exT, exE0_mass, exE0Fun, exETFun] <;> norm_num

/-- Parameter-value map `Θ = {1, 2}` embedding `Fin 2` into `ℝ`. -/
noncomputable def exParamVal (θ : Fin 2) : ℝ := if θ = 0 then 1 else 2

/-- Explicit MLEs for `exE0` and `exET` (Example 1.1). -/
theorem ex_mle_values :
    mlEstimateSet ⟨exE0, (0, 0)⟩ = {1} ∧
    mlEstimateSet ⟨exE0, (0, 1)⟩ = {0} ∧
    mlEstimateSet ⟨exE0, (1, 0)⟩ = {0} ∧
    mlEstimateSet ⟨exE0, (1, 1)⟩ = {1} ∧
    mlEstimateSet ⟨exET, (0 : Fin 3)⟩ = {1} ∧
    mlEstimateSet ⟨exET, (1 : Fin 3)⟩ = {0} ∧
    mlEstimateSet ⟨exET, (2 : Fin 3)⟩ = {1} := by
  have solve : ∀ (I : InferenceBase (Fin 2)) (θ₀ : Fin 2),
      (∀ θ : Fin 2, I.model.mass θ I.obs ≤ I.model.mass θ₀ I.obs) →
      (∀ θ : Fin 2, θ ≠ θ₀ → I.model.mass θ I.obs < I.model.mass θ₀ I.obs) →
      mlEstimateSet I = {θ₀} := by
    intro I θ₀ hle hlt
    ext θ
    simp only [mem_mlEstimateSet_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      exact absurd (h θ₀) (not_le_of_gt (hlt θ hne))
    · rintro rfl
      exact hle
  have hE0 : ∀ (p : Fin 2 × Fin 2) (θ₀ : Fin 2),
      (∀ θ : Fin 2, θ ≠ θ₀ → exE0Fun θ p < exE0Fun θ₀ p) →
      mlEstimateSet ⟨exE0, p⟩ = {θ₀} := by
    intro p θ₀ hlt
    refine solve ⟨exE0, p⟩ θ₀ (fun θ ↦ ?_) (fun θ hne ↦ ?_)
    · by_cases h : θ = θ₀
      · subst h; exact le_rfl
      · change exE0.mass θ p ≤ exE0.mass θ₀ p
        rw [exE0_mass, exE0_mass]; exact (hlt θ h).le
    · change exE0.mass θ p < exE0.mass θ₀ p
      rw [exE0_mass, exE0_mass]; exact hlt θ hne
  have hET : ∀ (t : Fin 3) (θ₀ : Fin 2),
      (∀ θ : Fin 2, θ ≠ θ₀ → exETFun θ t < exETFun θ₀ t) →
      mlEstimateSet ⟨exET, t⟩ = {θ₀} := by
    intro t θ₀ hlt
    refine solve ⟨exET, t⟩ θ₀ (fun θ ↦ ?_) (fun θ hne ↦ ?_)
    · by_cases h : θ = θ₀
      · subst h; exact le_rfl
      · change exET.mass θ t ≤ exET.mass θ₀ t
        rw [exET_mass, exET_mass]; exact (hlt θ h).le
    · change exET.mass θ t < exET.mass θ₀ t
      rw [exET_mass, exET_mass]; exact hlt θ hne
  refine ⟨hE0 (0, 0) 1 ?_, hE0 (0, 1) 0 ?_, hE0 (1, 0) 0 ?_, hE0 (1, 1) 1 ?_,
    hET 0 1 ?_, hET 1 0 ?_, hET 2 1 ?_⟩
  · intro θ hne; fin_cases θ <;> first | exact absurd rfl hne | (dsimp only [exE0Fun]; norm_num)
  · intro θ hne; fin_cases θ <;> first | exact absurd rfl hne | (dsimp only [exE0Fun]; norm_num)
  · intro θ hne; fin_cases θ <;> first | exact absurd rfl hne | (dsimp only [exE0Fun]; norm_num)
  · intro θ hne; fin_cases θ <;> first | exact absurd rfl hne | (dsimp only [exE0Fun]; norm_num)
  · intro θ hne; fin_cases θ <;> first | exact absurd rfl hne | (dsimp only [exETFun]; norm_num)
  · intro θ hne; fin_cases θ <;> first | exact absurd rfl hne | (dsimp only [exETFun]; norm_num)
  · intro θ hne; fin_cases θ <;> first | exact absurd rfl hne | (dsimp only [exETFun]; norm_num)

/-- Procedure-level equality of `evMLSet` across `(E_0, (0,0))`, `(E_0, (1,1))`, `(E_T, 0)`,
and `(E_T, 2)` (Example 1.1). -/
theorem ex_evMLSet_eq_chain :
    outputSet evMLSet ⟨exE0, (0, 0)⟩ = outputSet evMLSet ⟨exE0, (1, 1)⟩ ∧
    outputSet evMLSet ⟨exE0, (1, 1)⟩ = outputSet evMLSet ⟨exET, (0 : Fin 3)⟩ ∧
    outputSet evMLSet ⟨exET, (0 : Fin 3)⟩ = outputSet evMLSet ⟨exET, (2 : Fin 3)⟩ := by
  rcases ex_mle_values with ⟨h1, _, _, h2, h3, _, h4⟩
  simp only [evMLSet_def, outputSet_graphProcedure, Set.singleton_eq_singleton_iff]
  exact ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm⟩

/-- Real-valued MLEs `{2}` and `{1}` under `exParamVal` (`Θ = {1, 2}`) for `exE0` and `exET`. -/
theorem ex_evMLReal_values :
    outputSet (evMLReal exParamVal) ⟨exE0, (0, 0)⟩ = {{(2 : ℝ)}} ∧
    outputSet (evMLReal exParamVal) ⟨exE0, (0, 1)⟩ = {{(1 : ℝ)}} ∧
    outputSet (evMLReal exParamVal) ⟨exET, (0 : Fin 3)⟩ = {{(2 : ℝ)}} := by
  rcases ex_mle_values with ⟨h1, h2, _, _, h3, _, _⟩
  simp only [evMLReal_def, outputSet_graphProcedure, Set.singleton_eq_singleton_iff]
  refine ⟨?_, ?_, ?_⟩ <;> [rw [h1]; rw [h2]; rw [h3]] <;>
    simp [exParamVal, Set.image_singleton]

/-- Point-valued MLE statistic for `exE0`. -/
def exMLE0 (p : exE0.X) : Fin 2 := if (p : Fin 2 × Fin 2).1 = p.2 then 1 else 0

/-- Point-valued MLE statistic for `exET`. -/
def exMLET (t : exET.X) : Fin 2 :=
  let t' : Fin 3 := t
  if t' = 1 then 0 else 1

/-- The induced distributions of the MLEs under `exE0` and `exET` coincide (Example 1.1). -/
theorem ex_mle_inducedMass_eq (θ j : Fin 2) :
    inducedMass exE0 exMLE0 θ j = inducedMass exET exMLET θ j := by
  classical
  rw [inducedMass_def, inducedMass_def]
  change (∑ p : Fin 2 × Fin 2, if exMLE0 p = j then exE0.mass θ p else 0) =
    ∑ t : Fin 3, if exMLET t = j then exET.mass θ t else 0
  rw [Fintype.sum_prod_type]
  fin_cases θ <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Fin.sum_univ_three, exMLE0, exMLET,
      exE0_mass, exE0Fun, exET_mass, exETFun] <;> norm_num

/-- Concrete inference pairs in `L` from Example 2.1. -/
theorem ex_pairs_in_L :
    relL ⟨exE0, (0, 0)⟩ ⟨exET, (0 : Fin 3)⟩ ∧
    relL ⟨exE0, (1, 1)⟩ ⟨exET, (2 : Fin 3)⟩ ∧
    ∀ i j : Fin 2, relL ⟨exE1, i⟩ ⟨exE2, j⟩ := by
  refine ⟨⟨1, zero_lt_one, fun θ ↦ ?_⟩, ⟨1, zero_lt_one, fun θ ↦ ?_⟩,
    fun i j ↦ ⟨1, zero_lt_one, fun θ ↦ ?_⟩⟩
  · change exE0.mass θ (0, 0) = 1 * exET.mass θ (0 : Fin 3)
    fin_cases θ <;> simp [exE0_mass, exE0Fun, exET_mass, exETFun]
  · change exE0.mass θ (1, 1) = 1 * exET.mass θ (2 : Fin 3)
    fin_cases θ <;> simp [exE0_mass, exE0Fun, exET_mass, exETFun]
  · change exE1.mass θ i = 1 * exE2.mass θ j
    simp [exMarginalModel_mass]

end JointMarginalSumModels

section SufficiencyExample

/-- Indicator statistic `M(X_1, X_2) = 1_{X_1 + X_2 = 1}` for `E_0` (Example 2.2). -/
def exM (p : exE0.X) : Fin 2 := if p.1.val + p.2.val = 1 then 1 else 0

/-- Indicator statistic `M_T(t) = 1_{t = 1}` for `E_T` (Example 2.2). -/
def exMT (t : exET.X) : Fin 2 := if t.val = 1 then 1 else 0

private lemma exM_surj : Function.Surjective exM := by
  intro y
  fin_cases y
  · exact ⟨(0, 0), rfl⟩
  · exact ⟨(0, 1), rfl⟩

private lemma exMT_surj : Function.Surjective exMT := by
  intro y
  fin_cases y
  · exact ⟨(0 : Fin 3), rfl⟩
  · exact ⟨(1 : Fin 3), rfl⟩

/-- `exM` is minimal sufficient for `exE0` (Example 2.2). -/
theorem isMinimalSufficient_exM : IsMinimalSufficient exE0 exM := by
  rw [isMinimalSufficient_iff_likProp]
  intro x y
  dsimp only [exE0] at x y
  constructor
  · intro h
    refine ⟨1, zero_lt_one, fun θ ↦ ?_⟩
    rw [one_mul, exE0_mass, exE0_mass]
    fin_cases x <;> fin_cases y <;> simp [exM] at h <;> fin_cases θ <;> simp [exE0Fun]
  · rintro ⟨k, hk, hlik⟩
    have h0 := hlik 0
    have h1 := hlik 1
    rw [exE0_mass, exE0_mass] at h0 h1
    fin_cases x <;> fin_cases y <;>
      simp [exE0Fun, exM] at h0 h1 ⊢ <;> linarith

/-- `exMT` is minimal sufficient for `exET` (Example 2.2). -/
theorem isMinimalSufficient_exMT : IsMinimalSufficient exET exMT := by
  rw [isMinimalSufficient_iff_likProp]
  intro x y
  dsimp only [exET] at x y
  constructor
  · intro h
    refine ⟨1, zero_lt_one, fun θ ↦ ?_⟩
    rw [one_mul, exET_mass, exET_mass]
    fin_cases x <;> fin_cases y <;> simp [exMT] at h <;> fin_cases θ <;> simp [exETFun]
  · rintro ⟨k, hk, hlik⟩
    have h0 := hlik 0
    have h1 := hlik 1
    rw [exET_mass, exET_mass] at h0 h1
    fin_cases x <;> fin_cases y <;>
      simp [exETFun, exMT] at h0 h1 ⊢ <;> linarith

/-- Induced probabilities of `E_M` and `E_{M_T}` coincide and match Table 2 of
`arXiv:2609.26776`. -/
theorem ex_inducedMass_exM_eq_exMT (θ m : Fin 2) :
    inducedMass exE0 exM θ m = inducedMass exET exMT θ m ∧
    inducedMass exE0 exM 0 0 = 2 / 10 ∧
    inducedMass exE0 exM 1 0 = 6 / 10 ∧
    inducedMass exE0 exM 0 1 = 8 / 10 ∧
    inducedMass exE0 exM 1 1 = 4 / 10 := by
  classical
  have htab : ∀ θ' m' : Fin 2, inducedMass exE0 exM θ' m' =
      (if θ' = 0 then (if m' = 0 then (2 : ℝ) / 10 else 8 / 10)
        else (if m' = 0 then 6 / 10 else 4 / 10)) := by
    intro θ' m'
    rw [inducedMass_def]
    change (∑ p : Fin 2 × Fin 2, if exM p = m' then exE0.mass θ' p else 0) = _
    rw [Fintype.sum_prod_type]
    fin_cases θ' <;> fin_cases m' <;>
      simp [Fin.sum_univ_two, exM, exE0_mass, exE0Fun] <;> norm_num
  have hmt : inducedMass exET exMT θ m =
      (if θ = 0 then (if m = 0 then (2 : ℝ) / 10 else 8 / 10)
        else (if m = 0 then 6 / 10 else 4 / 10)) := by
    rw [inducedMass_def]
    change (∑ t : Fin 3, if exMT t = m then exET.mass θ t else 0) = _
    fin_cases θ <;> fin_cases m <;>
      simp [Fin.sum_univ_three, exMT, exET_mass, exETFun] <;> norm_num
  refine ⟨(htab θ m).trans hmt.symm, ?_, ?_, ?_, ?_⟩ <;> simp [htab]

/-- All six inference-base pairs in Example 2.2 belong to `S`. -/
theorem ex_pairs_in_S :
    relS ⟨exE0, (0, 0)⟩ ⟨exET, (0 : Fin 3)⟩ ∧
    relS ⟨exE0, (1, 1)⟩ ⟨exET, (2 : Fin 3)⟩ ∧
    relS ⟨exE0, (0, 1)⟩ ⟨exET, (1 : Fin 3)⟩ ∧
    relS ⟨exE0, (1, 0)⟩ ⟨exET, (1 : Fin 3)⟩ ∧
    relS ⟨exE0, (0, 0)⟩ ⟨exE0, (1, 1)⟩ ∧
    relS ⟨exE0, (0, 1)⟩ ⟨exE0, (1, 0)⟩ := by
  have mk_E0_ET : ∀ (p : exE0.X) (t : exET.X), exM p = exMT t →
      relS ⟨exE0, p⟩ ⟨exET, t⟩ := by
    intro p t heq
    exact relS_of_any_universe exM exM_surj exMT exMT_surj
      isMinimalSufficient_exM isMinimalSufficient_exMT (Equiv.refl _)
      (fun θ m ↦ (ex_inducedMass_exM_eq_exMT θ m).1) heq
  have mk_E0_E0 : ∀ p₁ p₂ : exE0.X, exM p₁ = exM p₂ →
      relS ⟨exE0, p₁⟩ ⟨exE0, p₂⟩ := by
    intro p₁ p₂ heq
    exact relS_of_any_universe exM exM_surj exM exM_surj
      isMinimalSufficient_exM isMinimalSufficient_exM (Equiv.refl _)
      (fun _ _ ↦ rfl) heq
  refine ⟨mk_E0_ET (0, 0) (0 : Fin 3) rfl, mk_E0_ET (1, 1) (2 : Fin 3) rfl,
    mk_E0_ET (0, 1) (1 : Fin 3) rfl, mk_E0_ET (1, 0) (1 : Fin 3) rfl,
    mk_E0_E0 (0, 0) (1, 1) rfl, mk_E0_E0 (0, 1) (1, 0) rfl⟩

end SufficiencyExample

section ConditionalNonTransitivity

/-- Ancillary statistic `U(X_1, X_2) = X_1` for `E_0` (Example 2.3). -/
def exU (p : exE0.X) : Fin 2 := p.1

/-- Ancillary statistic `V(X_1, X_2) = X_2` for `E_0` (Example 2.3). -/
def exV (p : exE0.X) : Fin 2 := p.2

/-- `U` and `V` are ancillary for `exE0` with probability `1 / 2` on each fiber. -/
theorem exUV_ancillary : IsAncillary exE0 exU ∧ IsAncillary exE0 exV := by
  refine ⟨fun a θ₁ θ₂ ↦ ?_, fun a θ₁ θ₂ ↦ ?_⟩
  · change inducedMass exE0 (fun p : exE0.X ↦ p.1) θ₁ a =
      inducedMass exE0 (fun p : exE0.X ↦ p.1) θ₂ a
    rw [inducedMass_X1_eq_exE1, inducedMass_X1_eq_exE1, exMarginalModel_mass, exMarginalModel_mass]
  · change inducedMass exE0 (fun p : exE0.X ↦ p.2) θ₁ a =
      inducedMass exE0 (fun p : exE0.X ↦ p.2) θ₂ a
    rw [inducedMass_X2_eq_exE2, inducedMass_X2_eq_exE2, exMarginalModel_mass, exMarginalModel_mass]

private def equivU0 : {p : Fin 2 × Fin 2 // p.1 = 0} ≃ Fin 2 where
  toFun p := p.1.2
  invFun b := ⟨(0, b), rfl⟩
  left_inv := fun ⟨⟨_, _⟩, ha⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl)
  right_inv _ := rfl

private def equivV0 : {p : Fin 2 × Fin 2 // p.2 = 0} ≃ Fin 2 where
  toFun p := p.1.1
  invFun a := ⟨(a, 0), rfl⟩
  left_inv := fun ⟨⟨_, _⟩, hb⟩ ↦ Subtype.ext (Prod.ext rfl hb.symm)
  right_inv _ := rfl

private def equivV1 : {p : Fin 2 × Fin 2 // p.2 = 1} ≃ Fin 2 where
  toFun p := p.1.1
  invFun a := ⟨(a, 1), rfl⟩
  left_inv := fun ⟨⟨_, _⟩, hb⟩ ↦ Subtype.ext (Prod.ext rfl hb.symm)
  right_inv _ := rfl

/-- Conditional PMF values for `E_{0|U=0}` on its effective support `{(0, 0), (0, 1)}`. -/
noncomputable def exCondU0Fun (θ : Fin 2) (p : {p : Fin 2 × Fin 2 // p.1 = 0}) : ℝ :=
  if θ = 0 then (if p.1.2 = 0 then 2 / 10 else 8 / 10)
  else (if p.1.2 = 0 then 6 / 10 else 4 / 10)

/-- Conditional PMF values for `E_{0|V=0}` on its effective support `{(0, 0), (1, 0)}`. -/
noncomputable def exCondV0Fun (θ : Fin 2) (p : {p : Fin 2 × Fin 2 // p.2 = 0}) : ℝ :=
  if θ = 0 then (if p.1.1 = 0 then 2 / 10 else 8 / 10)
  else (if p.1.1 = 0 then 6 / 10 else 4 / 10)

/-- Conditional PMF values for `E_{0|V=1}` on its effective support `{(0, 1), (1, 1)}`. -/
noncomputable def exCondV1Fun (θ : Fin 2) (p : {p : Fin 2 × Fin 2 // p.2 = 1}) : ℝ :=
  if θ = 0 then (if p.1.1 = 0 then 8 / 10 else 2 / 10)
  else (if p.1.1 = 0 then 4 / 10 else 6 / 10)

/-- Conditional model `E_{0|U=0}` inheriting `exPairCode`. -/
noncomputable def exE0CondU0 : StatisticalModel.{0, 0} (Fin 2) where
  X := {p : Fin 2 × Fin 2 // p.1 = 0}
  fintypeX := inferInstance
  nonemptyX := ⟨⟨(0, 0), rfl⟩⟩
  pmf θ := pmfOfReal (exCondU0Fun θ)
    (fun ⟨⟨_, b⟩, _⟩ ↦ by fin_cases θ <;> fin_cases b <;> norm_num [exCondU0Fun])
    (by
      rw [← Fintype.sum_equiv equivU0.symm (fun b ↦ exCondU0Fun θ (equivU0.symm b))
        (exCondU0Fun θ) (fun _ ↦ rfl)]
      fin_cases θ <;> simp [Fin.sum_univ_two, equivU0, exCondU0Fun] <;> norm_num)
  effective := fun ⟨⟨_, b⟩, _⟩ ↦ ⟨0, by
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    fin_cases b <;> norm_num [exCondU0Fun]⟩
  code p := exPairCode p.1
  code_injective := fun _ _ h ↦ Subtype.ext (exPairCode_injective h)

/-- Conditional model `E_{0|V=0}` inheriting `exPairCode`. -/
noncomputable def exE0CondV0 : StatisticalModel.{0, 0} (Fin 2) where
  X := {p : Fin 2 × Fin 2 // p.2 = 0}
  fintypeX := inferInstance
  nonemptyX := ⟨⟨(0, 0), rfl⟩⟩
  pmf θ := pmfOfReal (exCondV0Fun θ)
    (fun ⟨⟨a, _⟩, _⟩ ↦ by fin_cases θ <;> fin_cases a <;> norm_num [exCondV0Fun])
    (by
      rw [← Fintype.sum_equiv equivV0.symm (fun a ↦ exCondV0Fun θ (equivV0.symm a))
        (exCondV0Fun θ) (fun _ ↦ rfl)]
      fin_cases θ <;> simp [Fin.sum_univ_two, equivV0, exCondV0Fun] <;> norm_num)
  effective := fun ⟨⟨a, _⟩, _⟩ ↦ ⟨0, by
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    fin_cases a <;> norm_num [exCondV0Fun]⟩
  code p := exPairCode p.1
  code_injective := fun _ _ h ↦ Subtype.ext (exPairCode_injective h)

/-- Conditional model `E_{0|V=1}` inheriting `exPairCode`. -/
noncomputable def exE0CondV1 : StatisticalModel.{0, 0} (Fin 2) where
  X := {p : Fin 2 × Fin 2 // p.2 = 1}
  fintypeX := inferInstance
  nonemptyX := ⟨⟨(0, 1), rfl⟩⟩
  pmf θ := pmfOfReal (exCondV1Fun θ)
    (fun ⟨⟨a, _⟩, _⟩ ↦ by fin_cases θ <;> fin_cases a <;> norm_num [exCondV1Fun])
    (by
      rw [← Fintype.sum_equiv equivV1.symm (fun a ↦ exCondV1Fun θ (equivV1.symm a))
        (exCondV1Fun θ) (fun _ ↦ rfl)]
      fin_cases θ <;> simp [Fin.sum_univ_two, equivV1, exCondV1Fun] <;> norm_num)
  effective := fun ⟨⟨a, _⟩, _⟩ ↦ ⟨0, by
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    fin_cases a <;> norm_num [exCondV1Fun]⟩
  code p := exPairCode p.1
  code_injective := fun _ _ h ↦ Subtype.ext (exPairCode_injective h)

/-- Pointwise PMF evaluation for `exE0CondU0`. -/
lemma exE0CondU0_mass (θ : Fin 2) (p : {p : Fin 2 × Fin 2 // p.1 = 0}) :
    exE0CondU0.mass θ p = exCondU0Fun θ p := by
  let p' : exE0CondU0.X := p
  change exE0CondU0.mass θ p' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exE0CondU0, p']
  exact pmfOfReal_toReal _ _ _ p

/-- Pointwise PMF evaluation for `exE0CondV0`. -/
lemma exE0CondV0_mass (θ : Fin 2) (p : {p : Fin 2 × Fin 2 // p.2 = 0}) :
    exE0CondV0.mass θ p = exCondV0Fun θ p := by
  let p' : exE0CondV0.X := p
  change exE0CondV0.mass θ p' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exE0CondV0, p']
  exact pmfOfReal_toReal _ _ _ p

/-- Pointwise PMF evaluation for `exE0CondV1`. -/
lemma exE0CondV1_mass (θ : Fin 2) (p : {p : Fin 2 × Fin 2 // p.2 = 1}) :
    exE0CondV1.mass θ p = exCondV1Fun θ p := by
  let p' : exE0CondV1.X := p
  change exE0CondV1.mass θ p' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exE0CondV1, p']
  exact pmfOfReal_toReal _ _ _ p

/-- Conditioning steps `((E_{0|U=0}, (0,0)), (E_0, (0,0))) ∈ C` and
`((E_0, (0,0)), (E_{0|V=0}, (0,0))) ∈ C` (Example 2.3). -/
theorem ex_condSteps_U0_V0 :
    relC ⟨exE0CondU0, ⟨(0, 0), rfl⟩⟩ ⟨exE0, (0, 0)⟩ ∧
    relC ⟨exE0, (0, 0)⟩ ⟨exE0CondV0, ⟨(0, 0), rfl⟩⟩ := by
  constructor
  · refine relC_symm (Or.inl (condStep_of_any_universe exU exUV_ancillary.1 (fun θ ↦ ?_)
      Subtype.val Subtype.val_injective ?_ rfl (fun θ y ↦ ?_) (Or.inl fun _ ↦ rfl)))
    · change 0 < inducedMass exE0 (fun p : exE0.X ↦ p.1) θ 0
      rw [inducedMass_X1_eq_exE1, exMarginalModel_mass]
      norm_num
    · ext p
      constructor
      · rintro ⟨⟨q, hq⟩, rfl⟩
        exact hq
      · intro hp
        exact ⟨⟨p, hp⟩, rfl⟩
    · have hind : inducedMass exE0 exU θ (exU (0, 0)) = 1 / 2 := by
        change inducedMass exE0 (fun p : exE0.X ↦ p.1) θ 0 = 1 / 2
        rw [inducedMass_X1_eq_exE1, exMarginalModel_mass]
      rw [hind]
      dsimp only [exE0CondU0] at y
      change exE0CondU0.mass θ y = exE0.mass θ y.1 / (1 / 2)
      rw [exE0CondU0_mass]
      rcases y with ⟨⟨a, b⟩, ha⟩
      have ha' : a = 0 := ha
      subst ha'
      fin_cases θ <;> fin_cases b <;>
        simp [exE0_mass, exE0Fun, exCondU0Fun] <;> norm_num
  · refine Or.inl (condStep_of_any_universe exV exUV_ancillary.2 (fun θ ↦ ?_)
      Subtype.val Subtype.val_injective ?_ rfl (fun θ y ↦ ?_) (Or.inl fun _ ↦ rfl))
    · change 0 < inducedMass exE0 (fun p : exE0.X ↦ p.2) θ 0
      rw [inducedMass_X2_eq_exE2, exMarginalModel_mass]
      norm_num
    · ext p
      constructor
      · rintro ⟨⟨q, hq⟩, rfl⟩
        exact hq
      · intro hp
        exact ⟨⟨p, hp⟩, rfl⟩
    · have hind : inducedMass exE0 exV θ (exV (0, 0)) = 1 / 2 := by
        change inducedMass exE0 (fun p : exE0.X ↦ p.2) θ 0 = 1 / 2
        rw [inducedMass_X2_eq_exE2, exMarginalModel_mass]
      rw [hind]
      dsimp only [exE0CondV0] at y
      change exE0CondV0.mass θ y = exE0.mass θ y.1 / (1 / 2)
      rw [exE0CondV0_mass]
      rcases y with ⟨⟨a, b⟩, hb⟩
      have hb' : b = 0 := hb
      subst hb'
      fin_cases θ <;> fin_cases a <;>
        simp [exE0_mass, exE0Fun, exCondV0Fun] <;> norm_num

/-- Conditioning step `((E_0, (0, 1)), (E_{0|V=1}, (0, 1))) ∈ C` for Table 3 (`E_{0|V=1}`). -/
theorem ex_condStep_V1 :
    relC ⟨exE0, (0, 1)⟩ ⟨exE0CondV1, ⟨(0, 1), rfl⟩⟩ := by
  refine Or.inl (condStep_of_any_universe exV exUV_ancillary.2 (fun θ ↦ ?_)
    Subtype.val Subtype.val_injective ?_ rfl (fun θ y ↦ ?_) (Or.inl fun _ ↦ rfl))
  · change 0 < inducedMass exE0 (fun p : exE0.X ↦ p.2) θ 1
    rw [inducedMass_X2_eq_exE2, exMarginalModel_mass]
    norm_num
  · ext p
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩
  · have hind : inducedMass exE0 exV θ (exV (0, 1)) = 1 / 2 := by
      change inducedMass exE0 (fun p : exE0.X ↦ p.2) θ 1 = 1 / 2
      rw [inducedMass_X2_eq_exE2, exMarginalModel_mass]
    rw [hind]
    dsimp only [exE0CondV1] at y
    change exE0CondV1.mass θ y = exE0.mass θ y.1 / (1 / 2)
    rw [exE0CondV1_mass]
    rcases y with ⟨⟨a, b⟩, hb⟩
    have hb' : b = 1 := hb
    subst hb'
    fin_cases θ <;> fin_cases a <;>
      simp [exE0_mass, exE0Fun, exCondV1Fun] <;> norm_num

/-- Two-point models with disjoint outcome-code ranges cannot satisfy `CondStep`. -/
private lemma not_condStep_twoPt_code {E₁ E₂ : StatisticalModel.{0, 0} (Fin 2)}
    {x₁ : E₁.X} {x₂ : E₂.X} (hcard₁ : Fintype.card E₁.X = 2)
    (hcard₂ : Fintype.card E₂.X = 2)
    (hcode_not : ∃ y : E₂.X, ∀ z : E₁.X, E₁.code z ≠ E₂.code y) :
    ¬ CondStep ⟨E₁, x₁⟩ ⟨E₂, x₂⟩ := by
  classical
  rintro ⟨A₀, A, _, _, ι, hιinj, hιrange, hιobs, _, hbranch⟩
  rcases hbranch with hcode | ⟨hsurj, hnt⟩
  · obtain ⟨y, hy⟩ := hcode_not
    exact hy (ι y) (hcode y)
  · obtain ⟨a₁, a₂, hane⟩ := exists_pair_ne A₀
    obtain ⟨z₁, hz₁⟩ := hsurj a₁
    obtain ⟨z₂, hz₂⟩ := hsurj a₂
    have hdiff : ∃ z₀ : E₁.X, A z₀ ≠ A x₁ := by
      by_cases h1 : A z₁ = A x₁
      · exact ⟨z₂, fun h2 ↦ hane (hz₁.symm.trans (h1.trans (h2.symm.trans hz₂)))⟩
      · exact ⟨z₁, h1⟩
    obtain ⟨z₀, hz₀⟩ := hdiff
    have hsub : ∀ y : E₂.X, ι y ≠ z₀ := by
      intro y heq
      have hmem : A (ι y) = A x₁ := by
        have hr : ι y ∈ Set.range ι := ⟨y, rfl⟩
        rw [hιrange] at hr
        exact hr
      exact hz₀ (heq ▸ hmem)
    have himg_ss : Finset.univ.image ι ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      have hz0mem : z₀ ∈ Finset.univ.image ι := heq.symm ▸ Finset.mem_univ z₀
      rcases Finset.mem_image.mp hz0mem with ⟨y, _, hy⟩
      exact hsub y hy
    have hcard_lt : (Finset.univ.image ι).card < Fintype.card E₁.X :=
      Finset.card_lt_card himg_ss
    rw [Finset.card_image_of_injective Finset.univ hιinj, Finset.card_univ,
      hcard₁, hcard₂] at hcard_lt
    omega

/-- Non-transitivity of `C` and membership of the endpoint pair in `L` (Example 2.3). -/
theorem exCond_not_transitive :
    relC ⟨exE0CondU0, ⟨(0, 0), rfl⟩⟩ ⟨exE0, (0, 0)⟩ ∧
    relC ⟨exE0, (0, 0)⟩ ⟨exE0CondV0, ⟨(0, 0), rfl⟩⟩ ∧
    ¬ relC ⟨exE0CondU0, ⟨(0, 0), rfl⟩⟩ ⟨exE0CondV0, ⟨(0, 0), rfl⟩⟩ ∧
    relL ⟨exE0CondU0, ⟨(0, 0), rfl⟩⟩ ⟨exE0CondV0, ⟨(0, 0), rfl⟩⟩ := by
  have hcU0 : Fintype.card exE0CondU0.X = 2 := by
    change Fintype.card {p : Fin 2 × Fin 2 // p.1 = 0} = 2
    rw [Fintype.card_congr equivU0, Fintype.card_fin]
  have hcV0 : Fintype.card exE0CondV0.X = 2 := by
    change Fintype.card {p : Fin 2 × Fin 2 // p.2 = 0} = 2
    rw [Fintype.card_congr equivV0, Fintype.card_fin]
  refine ⟨ex_condSteps_U0_V0.1, ex_condSteps_U0_V0.2, ?_, ⟨1, zero_lt_one, fun θ ↦ ?_⟩⟩
  · rintro (h12 | h21)
    · refine not_condStep_twoPt_code hcU0 hcV0 ?_ h12
      refine ⟨⟨(1, 0), rfl⟩, fun p ↦ ?_⟩
      dsimp only [exE0CondU0] at p
      rcases p with ⟨⟨a, b⟩, ha⟩
      change exPairCode (a, b) ≠ exPairCode (1, 0)
      have ha' : a = 0 := ha
      subst ha'
      fin_cases b <;> decide
    · refine not_condStep_twoPt_code hcV0 hcU0 ?_ h21
      refine ⟨⟨(0, 1), rfl⟩, fun p ↦ ?_⟩
      dsimp only [exE0CondV0] at p
      rcases p with ⟨⟨a, b⟩, hb⟩
      change exPairCode (a, b) ≠ exPairCode (0, 1)
      have hb' : b = 0 := hb
      subst hb'
      fin_cases a <;> decide
  · change exE0CondU0.mass θ ⟨(0, 0), rfl⟩ = 1 * exE0CondV0.mass θ ⟨(0, 0), rfl⟩
    rw [exE0CondU0_mass, exE0CondV0_mass]
    fin_cases θ <;> simp [exCondU0Fun, exCondV0Fun]

/-- Point-valued MLE statistic for `exE0CondU0`. -/
def exMLECondU0 (p : exE0CondU0.X) : Fin 2 :=
  if (p : {p : Fin 2 × Fin 2 // p.1 = 0}).1.2 = 0 then 1 else 0

/-- Induced probabilities of the MLEs under `exE0` and `exE0CondU0` coincide and match
Table 5 of `arXiv:2609.26776`. -/
theorem ex_mle_E0_eq_condU0 (θ j : Fin 2) :
    inducedMass exE0 exMLE0 θ j = inducedMass exE0CondU0 exMLECondU0 θ j := by
  classical
  rw [inducedMass_def, inducedMass_def]
  change (∑ p : Fin 2 × Fin 2, if exMLE0 p = j then exE0.mass θ p else 0) =
    ∑ p : {p : Fin 2 × Fin 2 // p.1 = 0},
      if exMLECondU0 p = j then exE0CondU0.mass θ p else 0
  rw [Fintype.sum_prod_type]
  have heq : (∑ p : {p : Fin 2 × Fin 2 // p.1 = 0},
      if exMLECondU0 p = j then exE0CondU0.mass θ p else 0) =
      ∑ b : Fin 2, if exMLECondU0 (equivU0.symm b) = j
        then exE0CondU0.mass θ (equivU0.symm b) else 0 :=
    (Fintype.sum_equiv equivU0.symm
      (fun b ↦ if exMLECondU0 (equivU0.symm b) = j
        then exE0CondU0.mass θ (equivU0.symm b) else 0)
      (fun p ↦ if exMLECondU0 p = j then exE0CondU0.mass θ p else 0) (fun _ ↦ rfl)).symm
  rw [heq]
  fin_cases θ <;> fin_cases j <;>
    simp [Fin.sum_univ_two, equivU0, exMLE0, exMLECondU0, exE0_mass, exE0Fun,
      exE0CondU0_mass, exCondU0Fun] <;> norm_num

end ConditionalNonTransitivity

section HierarchicalExample

/-- Probability mass values for the 3-sided die `E_3` (Table 6). -/
noncomputable def exE3Fun (θ : Fin 2) (i : Fin 3) : ℝ :=
  if θ = 0 then 1 / 3 else (if i = 1 then 2 / 12 else 5 / 12)

/-- Nonnegativity of `exE3Fun`. -/
lemma exE3Fun_nonneg (θ : Fin 2) (i : Fin 3) : 0 ≤ exE3Fun θ i := by
  fin_cases θ <;> fin_cases i <;> norm_num [exE3Fun]

/-- Unit-sum property of `exE3Fun`. -/
lemma exE3Fun_sum_one (θ : Fin 2) : ∑ i : Fin 3, exE3Fun θ i = 1 := by
  fin_cases θ <;> simp [Fin.sum_univ_three, exE3Fun]; norm_num

/-- Three-sided die statistical model `E_3` (Example 2.4). -/
noncomputable def exE3 : StatisticalModel.{0, 0} (Fin 2) where
  X := Fin 3
  fintypeX := inferInstance
  nonemptyX := ⟨0⟩
  pmf θ := pmfOfReal (exE3Fun θ) (exE3Fun_nonneg θ) (exE3Fun_sum_one θ)
  effective i := ⟨0, by rw [pmfOfReal_apply, ENNReal.ofReal_pos]; norm_num [exE3Fun]⟩
  code := Fin.val
  code_injective := Fin.val_injective

/-- Pointwise PMF evaluation for `exE3`. -/
lemma exE3_mass (θ : Fin 2) (i : Fin 3) : exE3.mass θ i = exE3Fun θ i := by
  let i' : exE3.X := i
  change exE3.mass θ i' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exE3, i']
  exact pmfOfReal_toReal _ _ _ i

/-- Probability mass values for the coin `E_4` (Table 6). -/
noncomputable def exE4Fun (θ : Fin 2) (j : Fin 2) : ℝ :=
  if θ = 0 then 1 / 2 else (if j = 0 then 7 / 10 else 3 / 10)

/-- Nonnegativity of `exE4Fun`. -/
lemma exE4Fun_nonneg (θ : Fin 2) (j : Fin 2) : 0 ≤ exE4Fun θ j := by
  fin_cases θ <;> fin_cases j <;> norm_num [exE4Fun]

/-- Unit-sum property of `exE4Fun`. -/
lemma exE4Fun_sum_one (θ : Fin 2) : ∑ j : Fin 2, exE4Fun θ j = 1 := by
  fin_cases θ <;> simp [Fin.sum_univ_two, exE4Fun]; norm_num

/-- Second-component coin statistical model `E_4` (Example 2.4). -/
noncomputable def exE4 : StatisticalModel.{0, 0} (Fin 2) where
  X := Fin 2
  fintypeX := inferInstance
  nonemptyX := ⟨0⟩
  pmf θ := pmfOfReal (exE4Fun θ) (exE4Fun_nonneg θ) (exE4Fun_sum_one θ)
  effective j := ⟨0, by rw [pmfOfReal_apply, ENNReal.ofReal_pos]; norm_num [exE4Fun]⟩
  code := Fin.val
  code_injective := Fin.val_injective

/-- Pointwise PMF evaluation for `exE4`. -/
lemma exE4_mass (θ : Fin 2) (j : Fin 2) : exE4.mass θ j = exE4Fun θ j := by
  let j' : exE4.X := j
  change exE4.mass θ j' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exE4, j']
  exact pmfOfReal_toReal _ _ _ j

/-- Probability mass values for the hierarchical mixture `E^\star` (Table 6). -/
noncomputable def exEStarFun (θ : Fin 2) : Fin 3 ⊕ Fin 2 → ℝ
  | Sum.inl i => (1 / 2) * exE3Fun θ i
  | Sum.inr j => (1 / 2) * exE4Fun θ j

/-- Injective outcome code on `Fin 3 ⊕ Fin 2` for `exEStar`. -/
def exEStarCode : Fin 3 ⊕ Fin 2 → ℕ
  | Sum.inl i => i.val
  | Sum.inr j => 3 + j.val

/-- Injectivity of `exEStarCode`. -/
lemma exEStarCode_injective : Function.Injective exEStarCode := by
  rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [exEStarCode] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- Hierarchical 5-point mixture experiment `E^\star` (Example 2.4). -/
noncomputable def exEStar : StatisticalModel.{0, 0} (Fin 2) where
  X := Fin 3 ⊕ Fin 2
  fintypeX := inferInstance
  nonemptyX := ⟨Sum.inl 0⟩
  pmf θ := pmfOfReal (exEStarFun θ)
    (fun z ↦ by
      rcases z with i | j
      · exact mul_nonneg (by norm_num) (exE3Fun_nonneg θ i)
      · exact mul_nonneg (by norm_num) (exE4Fun_nonneg θ j))
    (by
      rw [Fintype.sum_sum_type]
      simp only [exEStarFun, ← Finset.mul_sum, exE3Fun_sum_one θ, exE4Fun_sum_one θ]
      norm_num)
  effective z := ⟨0, by
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    rcases z with i | j
    · simp [exEStarFun, exE3Fun]
    · simp [exEStarFun, exE4Fun]⟩
  code := exEStarCode
  code_injective := exEStarCode_injective

/-- Pointwise PMF evaluation for `exEStar`. -/
lemma exEStar_mass (θ : Fin 2) (z : Fin 3 ⊕ Fin 2) : exEStar.mass θ z = exEStarFun θ z := by
  let z' : exEStar.X := z
  change exEStar.mass θ z' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exEStar, z']
  exact pmfOfReal_toReal _ _ _ z

/-- Component selector `U : exEStar.X → Bool` (`false` for `E_3`, `true` for `E_4`). -/
def exStarSelector : exEStar.X → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

/-- The selector `exStarSelector` has constant probability `1 / 2` on both components and is
therefore ancillary for `exEStar`. -/
theorem exStarSelector_ancillary :
    IsAncillary exEStar exStarSelector ∧
    ∀ θ : Fin 2, (∀ b : Bool, inducedMass exEStar exStarSelector θ b = 1 / 2) := by
  have hmass : ∀ θ : Fin 2, ∀ b : Bool, inducedMass exEStar exStarSelector θ b = 1 / 2 := by
    classical
    intro θ b
    rw [inducedMass_def]
    change (∑ z : Fin 3 ⊕ Fin 2, if exStarSelector z = b then exEStar.mass θ z else 0) = 1 / 2
    rw [Fintype.sum_sum_type]
    cases b
    · have h1 : (∑ i : Fin 3, if exStarSelector (Sum.inl i) = false
          then exEStar.mass θ (Sum.inl i) else 0) = 1 / 2 := by
        simp [exStarSelector, exEStar_mass, exEStarFun, ← Finset.mul_sum, exE3Fun_sum_one θ]
      have h2 : (∑ j : Fin 2, if exStarSelector (Sum.inr j) = false
          then exEStar.mass θ (Sum.inr j) else 0) = 0 := by
        simp [exStarSelector]
      rw [h1, h2, add_zero]
    · have h1 : (∑ i : Fin 3, if exStarSelector (Sum.inl i) = true
          then exEStar.mass θ (Sum.inl i) else 0) = 0 := by
        simp [exStarSelector]
      have h2 : (∑ j : Fin 2, if exStarSelector (Sum.inr j) = true
          then exEStar.mass θ (Sum.inr j) else 0) = 1 / 2 := by
        simp [exStarSelector, exEStar_mass, exEStarFun, ← Finset.mul_sum, exE4Fun_sum_one θ]
      rw [h1, h2, zero_add]
  exact ⟨fun b θ₁ θ₂ ↦ (hmass θ₁ b).trans (hmass θ₂ b).symm, hmass⟩

/-- All five hierarchical mixture pairs belong to `C` (Example 2.4). -/
theorem exHierarchical_relC :
    (∀ i : Fin 3, relC ⟨exEStar, Sum.inl i⟩ ⟨exE3, i⟩) ∧
    (∀ j : Fin 2, relC ⟨exEStar, Sum.inr j⟩ ⟨exE4, j⟩) := by
  have hsurj : Function.Surjective exStarSelector := by
    rintro (_ | _)
    · exact ⟨Sum.inl 0, rfl⟩
    · exact ⟨Sum.inr 0, rfl⟩
  constructor
  · intro i
    refine Or.inl (condStep_of_any_universe exStarSelector exStarSelector_ancillary.1
      (fun θ ↦ by
        have hax : exStarSelector (Sum.inl i) = false := rfl
        rw [hax, exStarSelector_ancillary.2 θ false]; norm_num)
      Sum.inl Sum.inl_injective ?_ rfl (fun θ y ↦ ?_) (Or.inr ⟨hsurj, inferInstance⟩))
    · ext z
      dsimp only [exEStar] at z
      rcases z with i' | j'
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨i', rfl⟩⟩
      · refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
        · change (Sum.inl _ : Fin 3 ⊕ Fin 2) = Sum.inr j' at h
          exact absurd h (by simp)
        · change exStarSelector (Sum.inr j') = exStarSelector (Sum.inl i) at h
          exact absurd h (by simp [exStarSelector])
    · have hax : exStarSelector (Sum.inl i) = false := rfl
      rw [hax, exStarSelector_ancillary.2 θ false]
      let y' : Fin 3 := y
      change exE3.mass θ y' = exEStar.mass θ (Sum.inl y') / (1 / 2)
      rw [exEStar_mass, exE3_mass]
      dsimp only [exEStarFun]
      ring
  · intro j
    refine Or.inl (condStep_of_any_universe exStarSelector exStarSelector_ancillary.1
      (fun θ ↦ by
        have hax : exStarSelector (Sum.inr j) = true := rfl
        rw [hax, exStarSelector_ancillary.2 θ true]; norm_num)
      Sum.inr Sum.inr_injective ?_ rfl (fun θ y ↦ ?_) (Or.inr ⟨hsurj, inferInstance⟩))
    · ext z
      dsimp only [exEStar] at z
      rcases z with i' | j'
      · refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
        · change (Sum.inr _ : Fin 3 ⊕ Fin 2) = Sum.inl i' at h
          exact absurd h (by simp)
        · change exStarSelector (Sum.inl i') = exStarSelector (Sum.inr j) at h
          exact absurd h (by simp [exStarSelector])
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨j', rfl⟩⟩
    · have hax : exStarSelector (Sum.inr j) = true := rfl
      rw [hax, exStarSelector_ancillary.2 θ true]
      let y' : Fin 2 := y
      change exE4.mass θ y' = exEStar.mass θ (Sum.inr y') / (1 / 2)
      rw [exEStar_mass, exE4_mass]
      dsimp only [exEStarFun]
      ring

/-- Point-valued MLE statistic for `exEStar`. -/
def exMLEStar : exEStar.X → Fin 2
  | Sum.inl i => if i = 1 then 0 else 1
  | Sum.inr j => if j = 1 then 0 else 1

/-- Point-valued MLE statistic for `exE3`. -/
def exMLE3 (i : exE3.X) : Fin 2 :=
  let i' : Fin 3 := i
  if i' = 1 then 0 else 1

/-- `(E^\star, (0, 1))` and `(E_3, 1)` share the exact same MLE `{2}`, yet the induced
distributions of the MLE differ (`10/24 ≠ 1/3` and `7/30 ≠ 2/12`, Table 7). -/
theorem exHierarchical_mle_induced_ne :
    mlEstimateSet ⟨exEStar, Sum.inl 0⟩ = {1} ∧
    mlEstimateSet ⟨exE3, (0 : Fin 3)⟩ = {1} ∧
    inducedMass exEStar exMLEStar 0 0 = 10 / 24 ∧
    inducedMass exEStar exMLEStar 1 0 = 7 / 30 ∧
    inducedMass exE3 exMLE3 0 0 = 1 / 3 ∧
    inducedMass exE3 exMLE3 1 0 = 2 / 12 ∧
    inducedMass exEStar exMLEStar 0 0 ≠ inducedMass exE3 exMLE3 0 0 := by
  have hm1 : mlEstimateSet ⟨exEStar, Sum.inl 0⟩ = {1} := by
    ext θ
    simp only [mem_mlEstimateSet_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      fin_cases θ
      · have h1 := h 1
        change exEStar.mass 1 (Sum.inl 0) ≤ exEStar.mass 0 (Sum.inl 0) at h1
        rw [exEStar_mass, exEStar_mass] at h1
        simp only [exEStarFun, exE3Fun] at h1
        norm_num at h1
      · rfl
    · rintro rfl θ
      fin_cases θ
      · simp [exEStar_mass, exEStarFun, exE3Fun]
        norm_num
      · exact le_rfl
  have hm2 : mlEstimateSet ⟨exE3, (0 : Fin 3)⟩ = {1} := by
    ext θ
    simp only [mem_mlEstimateSet_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      fin_cases θ
      · have h1 := h 1
        change exE3.mass 1 (0 : Fin 3) ≤ exE3.mass 0 (0 : Fin 3) at h1
        rw [exE3_mass, exE3_mass] at h1
        simp only [exE3Fun] at h1
        norm_num at h1
      · rfl
    · rintro rfl θ
      fin_cases θ
      · simp [exE3_mass, exE3Fun]
        norm_num
      · exact le_rfl
  classical
  have hs0 : inducedMass exEStar exMLEStar 0 0 = 10 / 24 := by
    rw [inducedMass_def]
    change (∑ z : Fin 3 ⊕ Fin 2, if exMLEStar z = 0 then exEStar.mass 0 z else 0) = 10 / 24
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [exMLEStar, exEStar_mass, exEStarFun, exE3Fun, exE4Fun]
    norm_num
  have hs1 : inducedMass exEStar exMLEStar 1 0 = 7 / 30 := by
    rw [inducedMass_def]
    change (∑ z : Fin 3 ⊕ Fin 2, if exMLEStar z = 0 then exEStar.mass 1 z else 0) = 7 / 30
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [exMLEStar, exEStar_mass, exEStarFun, exE3Fun, exE4Fun]
    norm_num
  have h30 : inducedMass exE3 exMLE3 0 0 = 1 / 3 := by
    rw [inducedMass_def]
    change (∑ i : Fin 3, if exMLE3 i = 0 then exE3.mass 0 i else 0) = 1 / 3
    rw [Fin.sum_univ_three]
    simp [exMLE3, exE3_mass, exE3Fun]
  have h31 : inducedMass exE3 exMLE3 1 0 = 2 / 12 := by
    rw [inducedMass_def]
    change (∑ i : Fin 3, if exMLE3 i = 0 then exE3.mass 1 i else 0) = 2 / 12
    rw [Fin.sum_univ_three]
    simp [exMLE3, exE3_mass, exE3Fun]
  refine ⟨hm1, hm2, hs0, hs1, h30, h31, ?_⟩
  rw [hs0, h30]
  norm_num

end HierarchicalExample

section IncomparabilityWitnesses

/-- Pair `p_A = ((E_0, (0, 0)), (E_0, (1, 1)))` lies in `S \ C` and in `SC_red \ C`
(Example 2.5). -/
theorem exPairA_mem_S_diff_C :
    relS ⟨exE0, (0, 0)⟩ ⟨exE0, (1, 1)⟩ ∧
    relSCRed ⟨exE0, (0, 0)⟩ ⟨exE0, (1, 1)⟩ ∧
    ¬ relC ⟨exE0, (0, 0)⟩ ⟨exE0, (1, 1)⟩ := by
  have hS : relS ⟨exE0, (0, 0)⟩ ⟨exE0, (1, 1)⟩ := ex_pairs_in_S.2.2.2.2.1
  have hSC : relSCRed ⟨exE0, (0, 0)⟩ ⟨exE0, (1, 1)⟩ := relS_subset_relSCRed hS
  have hnotCond : ∀ x₁ x₂ : exE0.X, x₁ ≠ x₂ →
      ¬ CondStep ⟨exE0, x₁⟩ ⟨exE0, x₂⟩ := by
    rintro x₁ x₂ hne ⟨A₀, A, _, _, ι, hιinj, hιrange, hιobs, _, hbranch⟩
    rcases hbranch with hcode | ⟨hsurj, _⟩
    · have hid : ∀ y, ι y = y := fun y ↦ exE0.code_injective (hcode y)
      exact hne ((hid x₂).symm.trans hιobs).symm
    · obtain ⟨a₁, a₂, hane⟩ := exists_pair_ne A₀
      obtain ⟨z₁, hz₁⟩ := hsurj a₁
      obtain ⟨z₂, hz₂⟩ := hsurj a₂
      have hdiff : ∃ z₀ : exE0.X, A z₀ ≠ A x₁ := by
        by_cases h1 : A z₁ = A x₁
        · exact ⟨z₂, fun h2 ↦ hane (hz₁.symm.trans (h1.trans (h2.symm.trans hz₂)))⟩
        · exact ⟨z₁, h1⟩
      obtain ⟨z₀, hz₀⟩ := hdiff
      have hsurjι : Function.Surjective ι := Finite.injective_iff_surjective.mp hιinj
      obtain ⟨y₀, hy₀⟩ := hsurjι z₀
      have hmem : A (ι y₀) = A x₁ := by
        have hr : ι y₀ ∈ Set.range ι := ⟨y₀, rfl⟩
        rw [hιrange] at hr
        exact hr
      exact hz₀ (hy₀ ▸ hmem)
  refine ⟨hS, hSC, ?_⟩
  rintro (h12 | h21)
  · exact hnotCond (0, 0) (1, 1) (by change ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1); simp) h12
  · exact hnotCond (1, 1) (0, 0) (by change ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0); simp) h21

/-- Pair `p_B = ((E^\star, (0, 1)), (E_3, 1))` lies in `C \ S` (Example 2.5). -/
theorem exPairB_mem_C_diff_S :
    relC ⟨exEStar, Sum.inl 0⟩ ⟨exE3, (0 : Fin 3)⟩ ∧
    ¬ relS ⟨exEStar, Sum.inl 0⟩ ⟨exE3, (0 : Fin 3)⟩ := by
  refine ⟨exHierarchical_relC.1 0, fun hS ↦ ?_⟩
  rcases (relS_iff_likClass ⟨exEStar, Sum.inl 0⟩ ⟨exE3, (0 : Fin 3)⟩).mp hS with ⟨e, _, _⟩
  let x₀ : exEStar.X := Sum.inl (0 : Fin 3)
  let x₁ : exEStar.X := Sum.inl (1 : Fin 3)
  let x₂ : exEStar.X := Sum.inr (0 : Fin 2)
  let x₃ : exEStar.X := Sum.inr (1 : Fin 2)
  let q : Fin 4 → Quotient (likPropSetoid exEStar)
    | 0 => likClassStat exEStar x₀
    | 1 => likClassStat exEStar x₁
    | 2 => likClassStat exEStar x₂
    | 3 => likClassStat exEStar x₃
  have hqinj : Function.Injective q := by
    intro a b hab
    have hneq : ∀ u v : exEStar.X,
        (u = x₀ ∧ v = x₁) ∨ (u = x₀ ∧ v = x₂) ∨ (u = x₀ ∧ v = x₃) ∨
        (u = x₁ ∧ v = x₂) ∨ (u = x₁ ∧ v = x₃) ∨ (u = x₂ ∧ v = x₃) →
        ¬ likPropRel exEStar u v := by
      rintro u v hcases ⟨k, _, hk⟩
      have h0 := hk 0
      have h1 := hk 1
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change exEStar.mass 0 (Sum.inl 0) = k * exEStar.mass 0 (Sum.inl 1) at h0
        change exEStar.mass 1 (Sum.inl 0) = k * exEStar.mass 1 (Sum.inl 1) at h1
        rw [exEStar_mass, exEStar_mass] at h0 h1
        simp [exEStarFun, exE3Fun] at h0 h1; linarith
      · change exEStar.mass 0 (Sum.inl 0) = k * exEStar.mass 0 (Sum.inr 0) at h0
        change exEStar.mass 1 (Sum.inl 0) = k * exEStar.mass 1 (Sum.inr 0) at h1
        rw [exEStar_mass, exEStar_mass] at h0 h1
        simp [exEStarFun, exE3Fun, exE4Fun] at h0 h1; linarith
      · change exEStar.mass 0 (Sum.inl 0) = k * exEStar.mass 0 (Sum.inr 1) at h0
        change exEStar.mass 1 (Sum.inl 0) = k * exEStar.mass 1 (Sum.inr 1) at h1
        rw [exEStar_mass, exEStar_mass] at h0 h1
        simp [exEStarFun, exE3Fun, exE4Fun] at h0 h1; linarith
      · change exEStar.mass 0 (Sum.inl 1) = k * exEStar.mass 0 (Sum.inr 0) at h0
        change exEStar.mass 1 (Sum.inl 1) = k * exEStar.mass 1 (Sum.inr 0) at h1
        rw [exEStar_mass, exEStar_mass] at h0 h1
        simp [exEStarFun, exE3Fun, exE4Fun] at h0 h1; linarith
      · change exEStar.mass 0 (Sum.inl 1) = k * exEStar.mass 0 (Sum.inr 1) at h0
        change exEStar.mass 1 (Sum.inl 1) = k * exEStar.mass 1 (Sum.inr 1) at h1
        rw [exEStar_mass, exEStar_mass] at h0 h1
        simp [exEStarFun, exE3Fun, exE4Fun] at h0 h1; linarith
      · change exEStar.mass 0 (Sum.inr 0) = k * exEStar.mass 0 (Sum.inr 1) at h0
        change exEStar.mass 1 (Sum.inr 0) = k * exEStar.mass 1 (Sum.inr 1) at h1
        rw [exEStar_mass, exEStar_mass] at h0 h1
        simp [exEStarFun, exE4Fun] at h0 h1; linarith
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      dsimp only [q] at hab
      rw [likClassStat_eq_iff] at hab
    · exact absurd hab (hneq _ _ (Or.inl ⟨rfl, rfl⟩))
    · exact absurd hab (hneq _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact absurd hab (hneq _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact absurd ((equivalence_likPropRel _).symm hab) (hneq _ _ (Or.inl ⟨rfl, rfl⟩))
    · exact absurd hab (hneq _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact absurd hab (hneq _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · exact absurd ((equivalence_likPropRel _).symm hab)
        (hneq _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact absurd ((equivalence_likPropRel _).symm hab)
        (hneq _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact absurd hab (hneq _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
    · exact absurd ((equivalence_likPropRel _).symm hab)
        (hneq _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact absurd ((equivalence_likPropRel _).symm hab)
        (hneq _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · exact absurd ((equivalence_likPropRel _).symm hab)
        (hneq _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
  let y₀ : exE3.X := (0 : Fin 3)
  let y₁ : exE3.X := (1 : Fin 3)
  have hcl3 : ∀ c : Quotient (likPropSetoid exE3),
      c = likClassStat exE3 y₀ ∨ c = likClassStat exE3 y₁ := by
    intro c
    induction c using Quotient.inductionOn with
    | h i =>
      dsimp only [exE3] at i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl (Quotient.sound ⟨1, zero_lt_one, fun θ ↦ by
          change exE3.mass θ (2 : Fin 3) = 1 * exE3.mass θ (0 : Fin 3)
          fin_cases θ <;> simp [exE3_mass, exE3Fun]⟩)
  have h01 : likClassStat exE3 y₀ ≠ likClassStat exE3 y₁ := by
    rw [ne_eq, likClassStat_eq_iff]
    rintro ⟨k, _, hk⟩
    have ha := hk 0; have hb := hk 1
    change exE3.mass 0 (0 : Fin 3) = k * exE3.mass 0 (1 : Fin 3) at ha
    change exE3.mass 1 (0 : Fin 3) = k * exE3.mass 1 (1 : Fin 3) at hb
    rw [exE3_mass, exE3_mass] at ha hb
    simp [exE3Fun] at ha hb; linarith
  let r : Quotient (likPropSetoid exE3) → Fin 2 := fun c ↦
    by classical exact if c = likClassStat exE3 y₁ then 1 else 0
  have hrinj : Function.Injective r := by
    classical
    intro c₁ c₂ hc
    rcases hcl3 c₁ with rfl | rfl <;> rcases hcl3 c₂ with rfl | rfl
    · rfl
    · simp [r, h01] at hc
    · simp [r, h01] at hc
    · rfl
  let f : Fin 4 → Fin 2 := r ∘ e.symm ∘ q
  have hfinj : Function.Injective f := hrinj.comp (e.symm.injective.comp hqinj)
  have hle := Fintype.card_le_of_injective f hfinj
  simp at hle

/-- Sufficiency is not contained in conditionality: `S ⊈ C`. -/
theorem relS_not_subset_relC :
    ¬ (∀ I₁ I₂ : InferenceBase.{0, 0} (Fin 2), relS I₁ I₂ → relC I₁ I₂) :=
  fun h ↦ exPairA_mem_S_diff_C.2.2 (h _ _ exPairA_mem_S_diff_C.1)

/-- Conditionality is not contained in sufficiency: `C ⊈ S`. -/
theorem relC_not_subset_relS :
    ¬ (∀ I₁ I₂ : InferenceBase.{0, 0} (Fin 2), relC I₁ I₂ → relS I₁ I₂) :=
  fun h ↦ exPairB_mem_C_diff_S.2 (h _ _ exPairB_mem_C_diff_S.1)

end IncomparabilityWitnesses

section ExampleE5E6AndPValue

/-- Probability mass values for `E_5` (Example 3.7, Table `tabla_exemplo`). -/
noncomputable def exE5Fun (θ x : Fin 2) : ℝ :=
  if x = 0 then (if θ = 0 then 1 / 10 else 2 / 10)
  else (if θ = 0 then 9 / 10 else 8 / 10)

/-- Probability mass values for `E_6` (Example 3.7, Table `tabla_exemplo`). -/
noncomputable def exE6Fun (θ x : Fin 2) : ℝ :=
  if x = 0 then (if θ = 0 then 2 / 10 else 4 / 10)
  else (if θ = 0 then 8 / 10 else 6 / 10)

/-- Statistical model `E_5` from Table 8 of `arXiv:2609.26776`. -/
noncomputable def exE5 : StatisticalModel.{0, 0} (Fin 2) where
  X := Fin 2
  fintypeX := inferInstance
  nonemptyX := ⟨0⟩
  pmf θ := pmfOfReal (exE5Fun θ)
    (fun x ↦ by fin_cases θ <;> fin_cases x <;> norm_num [exE5Fun])
    (by fin_cases θ <;> (simp [Fin.sum_univ_two, exE5Fun]; norm_num))
  effective x := ⟨0, by
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    fin_cases x <;> norm_num [exE5Fun]⟩
  code := Fin.val
  code_injective := Fin.val_injective

/-- Statistical model `E_6` from Table 8 of `arXiv:2609.26776`. -/
noncomputable def exE6 : StatisticalModel.{0, 0} (Fin 2) where
  X := Fin 2
  fintypeX := inferInstance
  nonemptyX := ⟨0⟩
  pmf θ := pmfOfReal (exE6Fun θ)
    (fun x ↦ by fin_cases θ <;> fin_cases x <;> norm_num [exE6Fun])
    (by fin_cases θ <;> (simp [Fin.sum_univ_two, exE6Fun]; norm_num))
  effective x := ⟨0, by
    rw [pmfOfReal_apply, ENNReal.ofReal_pos]
    fin_cases x <;> norm_num [exE6Fun]⟩
  code := Fin.val
  code_injective := Fin.val_injective

/-- Pointwise PMF evaluation for `exE5`. -/
lemma exE5_mass (θ x : Fin 2) : exE5.mass θ x = exE5Fun θ x := by
  let x' : exE5.X := x
  change exE5.mass θ x' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exE5, x']
  exact pmfOfReal_toReal _ _ _ x

/-- Pointwise PMF evaluation for `exE6`. -/
lemma exE6_mass (θ x : Fin 2) : exE6.mass θ x = exE6Fun θ x := by
  let x' : exE6.X := x
  change exE6.mass θ x' = _
  rw [StatisticalModel.mass_def]
  dsimp only [exE6, x']
  exact pmfOfReal_toReal _ _ _ x

/-- `((E_5, x), (E_6, u)) ∈ L \ (S ∪ C)` (Example 3.7). -/
theorem ex_E5_E6_mem_L_diff_SC :
    relL ⟨exE5, (0 : Fin 2)⟩ ⟨exE6, (0 : Fin 2)⟩ ∧
    ¬ relS ⟨exE5, (0 : Fin 2)⟩ ⟨exE6, (0 : Fin 2)⟩ ∧
    ¬ relC ⟨exE5, (0 : Fin 2)⟩ ⟨exE6, (0 : Fin 2)⟩ := by
  have hL : relL ⟨exE5, (0 : Fin 2)⟩ ⟨exE6, (0 : Fin 2)⟩ := by
    refine ⟨1 / 2, by norm_num, fun θ ↦ ?_⟩
    change exE5.mass θ (0 : Fin 2) = (1 / 2) * exE6.mass θ (0 : Fin 2)
    rw [exE5_mass, exE6_mass]
    fin_cases θ <;> simp [exE5Fun, exE6Fun] <;> norm_num
  have hnotS : ¬ relS ⟨exE5, (0 : Fin 2)⟩ ⟨exE6, (0 : Fin 2)⟩ := by
    intro hS
    rcases (relS_iff_likClass ⟨exE5, (0 : Fin 2)⟩ ⟨exE6, (0 : Fin 2)⟩).mp hS with
      ⟨e, hmass, hobs⟩
    have hinj5 : Function.Injective (likClassStat exE5) := by
      intro a b h
      rw [likClassStat_eq_iff] at h
      rcases h with ⟨k, _, hk⟩
      have h0 := hk 0; have h1 := hk 1
      dsimp only [exE5] at a b
      rw [exE5_mass, exE5_mass] at h0 h1
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals simp [exE5Fun] at h0 h1; linarith
    have hinj6 : Function.Injective (likClassStat exE6) := by
      intro a b h
      rw [likClassStat_eq_iff] at h
      rcases h with ⟨k, _, hk⟩
      have h0 := hk 0; have h1 := hk 1
      dsimp only [exE6] at a b
      rw [exE6_mass, exE6_mass] at h0 h1
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals simp [exE6Fun] at h0 h1; linarith
    classical
    let z₅ : exE5.X := (0 : Fin 2)
    let z₆ : exE6.X := (0 : Fin 2)
    have hm5 : inducedMass exE5 (likClassStat exE5) 0 (likClassStat exE5 z₅) = 1 / 10 := by
      rw [inducedMass_def]
      have hsum : (∑ x : exE5.X,
          if likClassStat exE5 x = likClassStat exE5 z₅ then exE5.mass 0 x else 0) =
          ∑ x : exE5.X, if x = z₅ then exE5.mass 0 x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x = z₅ <;> simp [hx, hinj5.ne]
      rw [hsum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      change exE5.mass 0 (0 : Fin 2) = 1 / 10
      rw [exE5_mass]; norm_num [exE5Fun]
    have hm6 : inducedMass exE6 (likClassStat exE6) 0 (likClassStat exE6 z₆) = 2 / 10 := by
      rw [inducedMass_def]
      have hsum : (∑ x : exE6.X,
          if likClassStat exE6 x = likClassStat exE6 z₆ then exE6.mass 0 x else 0) =
          ∑ x : exE6.X, if x = z₆ then exE6.mass 0 x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x = z₆ <;> simp [hx, hinj6.ne]
      rw [hsum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      change exE6.mass 0 (0 : Fin 2) = 2 / 10
      rw [exE6_mass]; norm_num [exE6Fun]
    have hEq : inducedMass exE5 (likClassStat exE5) 0 (likClassStat exE5 z₅) =
        inducedMass exE6 (likClassStat exE6) 0 (likClassStat exE6 z₆) := by
      have hobs' : likClassStat exE5 z₅ = e (likClassStat exE6 z₆) := hobs
      rw [hobs']
      exact hmass 0 (likClassStat exE6 z₆)
    rw [hm5, hm6] at hEq
    norm_num at hEq
  have hnotCond : ∀ (E₁ E₂ : StatisticalModel.{0, 0} (Fin 2)) (x₁ : E₁.X) (x₂ : E₂.X),
      Fintype.card E₁.X = Fintype.card E₂.X →
      E₁.mass 0 x₁ ≠ E₂.mass 0 x₂ → ¬ CondStep ⟨E₁, x₁⟩ ⟨E₂, x₂⟩ := by
    classical
    intro E₁ E₂ x₁ x₂ hcard hne ⟨A₀, A, _, _, ι, hιinj, hιrange, hιobs, hmass, _⟩
    have himg : Finset.univ.image ι = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injective Finset.univ hιinj, Finset.card_univ]
      exact hcard.symm
    have hsurj : Function.Surjective ι := fun z ↦ by
      have hz : z ∈ Finset.univ.image ι := himg ▸ Finset.mem_univ z
      rcases Finset.mem_image.mp hz with ⟨y, _, hy⟩
      exact ⟨y, hy⟩
    have hconst : ∀ z : E₁.X, A z = A x₁ := by
      intro z
      obtain ⟨y, rfl⟩ := hsurj z
      have hr : ι y ∈ Set.range ι := ⟨y, rfl⟩
      rw [hιrange] at hr
      exact hr
    have hind : inducedMass E₁ A 0 (A x₁) = 1 := by
      rw [inducedMass_def, ← E₁.sum_mass_eq_one 0]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [hconst z]
    have hm := hmass 0 x₂
    rw [hιobs, hind, div_one] at hm
    exact hne hm.symm
  refine ⟨hL, hnotS, ?_⟩
  rintro (h12 | h21)
  · exact hnotCond exE5 exE6 (0 : Fin 2) (0 : Fin 2) rfl (by
      rw [exE5_mass, exE6_mass]; norm_num [exE5Fun, exE6Fun]) h12
  · exact hnotCond exE6 exE5 (0 : Fin 2) (0 : Fin 2) rfl (by
      rw [exE5_mass, exE6_mass]; norm_num [exE5Fun, exE6Fun]) h21

/-- Null hypothesis `H_0 : θ = θ_1` (`θ = 0 : Fin 2`) for Example 3.7. -/
def exH0 : Set (Fin 2) := {(0 : Fin 2)}

/-- Nonemptiness of `exH0`. -/
lemma exH0_nonempty : exH0.Nonempty := ⟨0, rfl⟩

private lemma exE5_pmf (θ x : Fin 2) : exE5.pmf θ x = ENNReal.ofReal (exE5Fun θ x) := by
  let x' : exE5.X := x
  change exE5.pmf θ x' = ENNReal.ofReal (exE5Fun θ x)
  rw [← ENNReal.ofReal_toReal ((exE5.pmf θ).apply_ne_top x'), ← StatisticalModel.mass_def]
  exact congrArg ENNReal.ofReal (exE5_mass θ x)

private lemma exE6_pmf (θ x : Fin 2) : exE6.pmf θ x = ENNReal.ofReal (exE6Fun θ x) := by
  let x' : exE6.X := x
  change exE6.pmf θ x' = ENNReal.ofReal (exE6Fun θ x)
  rw [← ENNReal.ofReal_toReal ((exE6.pmf θ).apply_ne_top x'), ← StatisticalModel.mass_def]
  exact congrArg ENNReal.ofReal (exE6_mass θ x)

private lemma iSup_exH0 (f : Fin 2 → ℝ≥0∞) : (⨆ θ ∈ exH0, f θ) = f 0 :=
  le_antisymm (iSup₂_le fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ])
    (le_iSup₂ (f := fun θ _ ↦ f θ) 0 rfl)

private lemma iSup_exH0_compl (f : Fin 2 → ℝ≥0∞) : (⨆ θ ∈ exH0ᶜ, f θ) = f 1 := by
  refine le_antisymm (iSup₂_le fun θ hθ ↦ ?_) (le_iSup₂ (f := fun θ _ ↦ f θ) 1 (by simp [exH0]))
  fin_cases θ
  · exact absurd rfl hθ
  · exact le_rfl

/-- Concrete `p`-values and separation `Ev_{p-value} ∈ G_S^([0, 1]) \ G_L^([0, 1])`
(Example 3.7). -/
theorem exPValue_mem_S_diff_L :
    pValueReal exH0 exH0_nonempty ⟨exE5, (0 : Fin 2)⟩ = 1 / 10 ∧
    pValueReal exH0 exH0_nonempty ⟨exE6, (0 : Fin 2)⟩ = 2 / 10 ∧
    evPValue.{0, 0} exH0 exH0_nonempty ∈
      preservesClass (relS.{0, 0} (Θ := Fin 2)) (Set.Icc (0 : ℝ) 1) ∧
    evPValue.{0, 0} exH0 exH0_nonempty ∉
      preservesClass (relL.{0, 0} (Θ := Fin 2)) (Set.Icc (0 : ℝ) 1) ∧
    evPValue.{0, 0} exH0 exH0_nonempty ∉
      preservesClass (relC.{0, 0} (Θ := Fin 2)) (Set.Icc (0 : ℝ) 1) := by
  let z₅₀ : exE5.X := (0 : Fin 2)
  let z₅₁ : exE5.X := (1 : Fin 2)
  let z₆₀ : exE6.X := (0 : Fin 2)
  let z₆₁ : exE6.X := (1 : Fin 2)
  have h500 : exE5Fun 0 0 = 1 / 10 := by norm_num [exE5Fun]
  have h510 : exE5Fun 1 0 = 2 / 10 := by norm_num [exE5Fun]
  have h501 : exE5Fun 0 1 = 9 / 10 := by norm_num [exE5Fun]
  have h511 : exE5Fun 1 1 = 8 / 10 := by norm_num [exE5Fun]
  have h600 : exE6Fun 0 0 = 2 / 10 := by norm_num [exE6Fun]
  have h610 : exE6Fun 1 0 = 4 / 10 := by norm_num [exE6Fun]
  have h601 : exE6Fun 0 1 = 8 / 10 := by norm_num [exE6Fun]
  have h611 : exE6Fun 1 1 = 6 / 10 := by norm_num [exE6Fun]
  have hLR5_0 : likelihoodRatio exE5 z₅₀ exH0 = ENNReal.ofReal (1 / 2) := by
    rw [likelihoodRatio_def, supPMF_def, supPMF_def, iSup_exH0, iSup_exH0_compl]
    change exE5.pmf 0 (0 : Fin 2) / exE5.pmf 1 (0 : Fin 2) = _
    rw [exE5_pmf, exE5_pmf, h500, h510, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hLR5_1 : likelihoodRatio exE5 z₅₁ exH0 = ENNReal.ofReal (9 / 8) := by
    rw [likelihoodRatio_def, supPMF_def, supPMF_def, iSup_exH0, iSup_exH0_compl]
    change exE5.pmf 0 (1 : Fin 2) / exE5.pmf 1 (1 : Fin 2) = _
    rw [exE5_pmf, exE5_pmf, h501, h511, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hLR6_0 : likelihoodRatio exE6 z₆₀ exH0 = ENNReal.ofReal (1 / 2) := by
    rw [likelihoodRatio_def, supPMF_def, supPMF_def, iSup_exH0, iSup_exH0_compl]
    change exE6.pmf 0 (0 : Fin 2) / exE6.pmf 1 (0 : Fin 2) = _
    rw [exE6_pmf, exE6_pmf, h600, h610, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hLR6_1 : likelihoodRatio exE6 z₆₁ exH0 = ENNReal.ofReal (4 / 3) := by
    rw [likelihoodRatio_def, supPMF_def, supPMF_def, iSup_exH0, iSup_exH0_compl]
    change exE6.pmf 0 (1 : Fin 2) / exE6.pmf 1 (1 : Fin 2) = _
    rw [exE6_pmf, exE6_pmf, h601, h611, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hA5 : lrRejectionSet exE5 z₅₀ exH0 = ({z₅₀} : Set exE5.X) := by
    ext z
    rw [lrRejectionSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    dsimp only [exE5] at z
    fin_cases z
    · change likelihoodRatio exE5 z₅₀ exH0 ≤ likelihoodRatio exE5 z₅₀ exH0 ↔ z₅₀ = z₅₀
      exact iff_of_true le_rfl rfl
    · constructor
      · intro hle
        exfalso
        change likelihoodRatio exE5 z₅₁ exH0 ≤ likelihoodRatio exE5 z₅₀ exH0 at hle
        rw [hLR5_1, hLR5_0, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
        norm_num at hle
      · intro heq
        exfalso
        change (1 : Fin 2) = (0 : Fin 2) at heq
        simp at heq
  have hA6 : lrRejectionSet exE6 z₆₀ exH0 = ({z₆₀} : Set exE6.X) := by
    ext z
    rw [lrRejectionSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    dsimp only [exE6] at z
    fin_cases z
    · change likelihoodRatio exE6 z₆₀ exH0 ≤ likelihoodRatio exE6 z₆₀ exH0 ↔ z₆₀ = z₆₀
      exact iff_of_true le_rfl rfl
    · constructor
      · intro hle
        exfalso
        change likelihoodRatio exE6 z₆₁ exH0 ≤ likelihoodRatio exE6 z₆₀ exH0 at hle
        rw [hLR6_1, hLR6_0, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
        norm_num at hle
      · intro heq
        exfalso
        change (1 : Fin 2) = (0 : Fin 2) at heq
        simp at heq
  have hp5 : pValueReal exH0 exH0_nonempty ⟨exE5, (0 : Fin 2)⟩ = 1 / 10 := by
    obtain ⟨_, θ₀, hθ₀, heq⟩ := pValueReal_eq_sup'_and_mem_Icc exH0_nonempty ⟨exE5, (0 : Fin 2)⟩
    have h0 : θ₀ = 0 := Set.mem_singleton_iff.mp hθ₀
    subst h0
    change pValueReal exH0 exH0_nonempty ⟨exE5, (0 : Fin 2)⟩ =
      exE5.eventProb 0 (lrRejectionSet exE5 z₅₀ exH0) at heq
    rw [heq, hA5, exE5.eventProb_singleton]
    change exE5.mass 0 (0 : Fin 2) = 1 / 10
    rw [exE5_mass, h500]
  have hp6 : pValueReal exH0 exH0_nonempty ⟨exE6, (0 : Fin 2)⟩ = 2 / 10 := by
    obtain ⟨_, θ₀, hθ₀, heq⟩ := pValueReal_eq_sup'_and_mem_Icc exH0_nonempty ⟨exE6, (0 : Fin 2)⟩
    have h0 : θ₀ = 0 := Set.mem_singleton_iff.mp hθ₀
    subst h0
    change pValueReal exH0 exH0_nonempty ⟨exE6, (0 : Fin 2)⟩ =
      exE6.eventProb 0 (lrRejectionSet exE6 z₆₀ exH0) at heq
    rw [heq, hA6, exE6.eventProb_singleton]
    change exE6.mass 0 (0 : Fin 2) = 2 / 10
    rw [exE6_mass, h600]
  have hS : evPValue.{0, 0} exH0 exH0_nonempty ∈
      preservesClass (relS.{0, 0} (Θ := Fin 2)) (Set.Icc (0 : ℝ) 1) :=
    evPValue_mem_preservesClass_relS exH0 exH0_nonempty
  have hnotL : evPValue.{0, 0} exH0 exH0_nonempty ∉
      preservesClass (relL.{0, 0} (Θ := Fin 2)) (Set.Icc (0 : ℝ) 1) := by
    intro hmem
    rw [mem_preservesClass_iff, evPValue_def, preservesRel_graphProcedure_iff] at hmem
    have heq := congrArg Subtype.val (hmem ex_E5_E6_mem_L_diff_SC.1)
    change pValueReal exH0 exH0_nonempty ⟨exE5, (0 : Fin 2)⟩ =
      pValueReal exH0 exH0_nonempty ⟨exE6, (0 : Fin 2)⟩ at heq
    rw [hp5, hp6] at heq
    norm_num at heq
  have hnotC : evPValue.{0, 0} exH0 exH0_nonempty ∉
      preservesClass (relC.{0, 0} (Θ := Fin 2)) (Set.Icc (0 : ℝ) 1) := by
    rwa [← bt1_preservesClass_relL_eq_relC]
  exact ⟨hp5, hp6, hS, hnotL, hnotC⟩

/-- Concrete non-vacuity witness for Corollary `BT2`: `evMLSet ∈ G_C` assigns equal output sets
across the `L \ C` pair `((E_{0|U=0}, (0, 0)), (E_{0|V=0}, (0, 0)))`. -/
theorem witness_corollary_BT2 :
    outputSet evMLSet ⟨exE0CondU0, ⟨(0, 0), rfl⟩⟩ =
      outputSet evMLSet ⟨exE0CondV0, ⟨(0, 0), rfl⟩⟩ :=
  corollary_BT2 evMLSet_mem_preservesClass_relC
    ⟨exCond_not_transitive.2.2.2, exCond_not_transitive.2.2.1⟩

/-- Uniform prior `π(θ) = 1 / 2` on `Fin 2`. -/
noncomputable def exUniformPrior : PMF (Fin 2) :=
  pmfOfReal (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ by norm_num) (by simp)

/-- Strict positivity of `exUniformPrior` across `Fin 2`. -/
lemma exUniformPrior_pos (θ : Fin 2) : 0 < exUniformPrior θ := by
  dsimp only [exUniformPrior]
  rw [pmfOfReal_apply, ENNReal.ofReal_pos]
  norm_num

/-- Concrete non-vacuity witness for Corollary `BT3`: the uniform-prior posterior procedure
`evPosterior` preserves both `S` and `C`, and therefore agrees on the `L \ (S ∪ C)` pair
`((E_5, 0), (E_6, 0))`. -/
theorem witness_corollary_BT3 :
    outputSet (evPosterior exUniformPrior exH0
        (fun I ↦ posteriorDenom_pos_of_pos exUniformPrior_pos I)) ⟨exE5, (0 : Fin 2)⟩ =
      outputSet (evPosterior exUniformPrior exH0
        (fun I ↦ posteriorDenom_pos_of_pos exUniformPrior_pos I)) ⟨exE6, (0 : Fin 2)⟩ := by
  let hpos : ∀ I : InferenceBase.{0, 0} (Fin 2), 0 < posteriorDenom exUniformPrior I :=
    fun I ↦ posteriorDenom_pos_of_pos exUniformPrior_pos I
  have hL : evPosterior.{0, 0} exUniformPrior exH0 hpos ∈
      preservesClass (relL.{0, 0} (Θ := Fin 2)) (Set.Icc (0 : ℝ) 1) :=
    evPosterior_mem_preservesClass_relL exUniformPrior exH0 hpos
  have hC : evPosterior.{0, 0} exUniformPrior exH0 hpos ∈
      preservesClass (relC.{0, 0} (Θ := Fin 2)) (Set.Icc (0 : ℝ) 1) := by
    rwa [← bt1_preservesClass_relL_eq_relC]
  exact corollary_BT3 ⟨bt1_preservesClass_relL_subset_relS _ hL, hC⟩
    ⟨ex_E5_E6_mem_L_diff_SC.1,
      not_or.mpr ⟨ex_E5_E6_mem_L_diff_SC.2.1, ex_E5_E6_mem_L_diff_SC.2.2⟩⟩

end ExampleE5E6AndPValue

end Papers.arxiv_2609_26776
