module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Skuratovskii, "On minimal involutive
   generic sets of Extended Special Linear group $ESL_n(\mathbb{F}_p)$", arXiv:2608.12643,
   https://arxiv.org/abs/2608.12643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_12643/README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.InvolutionPairClosure
public import Papers.arxiv_2608_12643.Defs
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Small-Dimensional Generation, Transvection Powers, `EUT_3(ℤ)`, and `ESL_3(𝔽_2)` / `ESL_3(𝔽_3)`
Formalizes dimension-2 and dimension-3 generation propositions, involution commutativity and
transvection-power lemmas, the $\mathrm{EUT}_3(\mathbb{Z})$ SGGI analysis, and Subsection 4.2
results for $\mathrm{ESL}_3(\mathbb{F}_2)$ and $\mathrm{ESL}_3(\mathbb{F}_3)$ of Ruslan
Skuratovskii, *"On minimal involutive generic sets of Extended Special Linear group
$ESL_n(\mathbb{F}_p)$"* (`arXiv:2608.12643`), inside `namespace Papers.arxiv_2608_12643`
under standard Lean axioms.
## Main declarations
* Dim 2 (`ℤ`, `𝔽₂`): `rho2`, `t12_2`, `closure_t12_rho2_eq_top`, `not_isCyclic_eslTwoInt`,
  `T4_2`, `I11_2`, `closure_T4_I11_rho2_eq_top`, `rho2_F2`, `t12_F2`,
  `closure_rho2_t12_F2_eq_top`, `eslTwoZModTwoEquivDihedralThree`.
* Dim 3 (`ℤ`, `𝔽₃`): `P_prop1`, `t12_3`, `closure_P_t12_eq_top`, `not_isCyclic_eslThreeInt`,
  `i12_ex`, `i23_ex`, `mul_i12_i23_ex_sq_eq_transvection`, `M6_3`, `closure_M6_t12_eq_top`,
  `extendedSpecialLinearGroup_zmod_three_eq_top`, `card_eslThreeZModThree`,
  `card_slThreeZModThree`, `closure_M6_t13_F3_eq_top`, `P3_3`, `closure_P3_t12_negOne_eq_top`.
* Involution commutativity & powers: `commute_iff_mul_isInvolution`, `i12_1091`,
  `i23_prime_1091`, `i23_comm_repair`, `exists_pow_transvection_eq_one_iff_isUnit`,
  `exists_pow_transvection_eq_one_iff_coprime`, `exists_pow_transvection_eq_one_of_ne_zero`,
  `exists_pow_eslTransvection_eq_one_of_ne_zero`.
* `EUT_3(ℤ)`: `rho0_eut`..`rho3_eut`, `diagMid_eut`, `eutThreeAbelianizationQuot`,
  `not_closure_four_eq_top_eutThreeInt`, `eutThreeMidOneSubgroup`,
  `closure_rho_eut_eq_midOneSubgroup`, `isSGGIGroup_eutThreeMidOne`,
  `closure_five_involutions_eutThreeInt_eq_top`.
* Subsection 4.2: `I11_F2`..`I33_F2`, `closure_triple1_F2_eq_top`..`closure_triple3_F2_eq_top`,
  `card_involutions_slThreeZModTwo`, `I31_F3`..`I33_F3`, `I12_F3`, `negD0_F3`, `FU_F3`,
  `closure_I12_negD0_FU_F3_eq_top`.
## Source correspondence (`ESLUMArxivA4fromAnat.tex`)
L255–271 (Prop. 1), L301–323 & L1982–2004, L850–868 ($M_6$, `ESL_3(𝔽₃)`),
L1043–1109 (`ESL_2(ℤ)`, `commute_iff_mul_isInvolution`, Ex. L1091), L1145–1162
(`\label{transvectionoverF_p}`, `ESL_2(𝔽₂) ≃* D_3`), L1795–1810 & L2089–2100 (`EUT_3(ℤ)`),
L1902–1935 ($T_4$, $P_3$), and L2108–2187 (Subsec. 4.2). Errata at L864, L1091, L1799/L2092,
L1907, L1934, L2169, and L2172–2186 are documented with counterexamples and repairs here and
in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_12643

open Matrix

/-! ### Private Matrix & Subgroup Generation Helpers -/

section Helpers
private lemma eslTransvection_eq_slToESL {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {i j : n} (hij : i ≠ j) (c : R) :
    eslTransvection hij c = slToESL (SpecialLinearGroup.transvection hij c) := by
  apply esl_ext
  simp [SpecialLinearGroup.transvection_coe, Matrix.transvection]
private lemma eslTransvection_zpow {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {i j : n} (hij : i ≠ j) (c : R) (m : ℤ) :
    (eslTransvection hij c) ^ m = eslTransvection hij (m • c) := by
  rw [eslTransvection_eq_slToESL, eslTransvection_eq_slToESL, ← map_zpow,
    SpecialLinearGroup.transvection_zpow]
private lemma eslTransvection_pow {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {i j : n} (hij : i ≠ j) (c : R) (m : ℕ) :
    (eslTransvection hij c) ^ m = eslTransvection hij (m • c) := by
  rw [eslTransvection_eq_slToESL, eslTransvection_eq_slToESL, ← map_pow,
    SpecialLinearGroup.transvection_pow]
private lemma eslTransvection_inv {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {i j : n} (hij : i ≠ j) (c : R) :
    (eslTransvection hij c)⁻¹ = eslTransvection hij (-c) := by
  simpa using eslTransvection_zpow hij c (-1)
private lemma eslTransvection_commutator {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {i j l : n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (c d : R) :
    eslTransvection hij c * eslTransvection hjl d * (eslTransvection hij c)⁻¹ *
      (eslTransvection hjl d)⁻¹ = eslTransvection hil (c * d) := by
  have h := congrArg (slToESL (n := n) (R := R))
    (SpecialLinearGroup.commutatorElement_transvection hij hjl hil c d)
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at h
  simpa only [← eslTransvection_eq_slToESL] using h
private lemma eslTransvection_commute {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {i j k l : n} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (c d : R) :
    Commute (eslTransvection hij c) (eslTransvection hkl d) := by
  rw [eslTransvection_eq_slToESL, eslTransvection_eq_slToESL]
  exact (SpecialLinearGroup.commute_transvection hij hkl hjk hli c d).map slToESL
private lemma slSubgroupESL_le_of_all_eslTransvection_int {n : Type*} [DecidableEq n] [Fintype n]
    {H : Subgroup (ESL n ℤ)} (hH : ∀ {i j : n} (hij : i ≠ j), eslTransvection hij (1 : ℤ) ∈ H) :
    slSubgroupESL (n := n) (R := ℤ) ≤ H := by
  intro x hx
  let s : SpecialLinearGroup n ℤ := ⟨eslVal x, mem_slSubgroupESL_iff.mp hx⟩
  rw [show x = slToESL s from esl_ext (by rw [eslVal_slToESL])]
  have hs : s ∈ Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct n ℤ → SpecialLinearGroup n ℤ)) := by
    rw [SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top]; trivial
  have hle : Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct n ℤ → SpecialLinearGroup n ℤ)) ≤ H.comap slToESL := by
    rw [Subgroup.closure_le]; rintro _ ⟨t, rfl⟩
    change slToESL t.toSpecialLinearGroup ∈ H
    rw [TransvectionStruct.toSpecialLinearGroup_def, ← eslTransvection_eq_slToESL]
    have hpow : eslTransvection t.hij t.c = (eslTransvection t.hij (1 : ℤ)) ^ t.c := by
      rw [eslTransvection_zpow, zsmul_eq_mul, mul_one]; rfl
    rw [hpow]; exact zpow_mem (hH t.hij) t.c
  exact hle hs
private lemma slSubgroupESL_le_of_all_eslTransvection_zmod {n : Type*} [DecidableEq n] [Fintype n]
    {p : ℕ} [Fact p.Prime] {H : Subgroup (ESL n (ZMod p))}
    (hH : ∀ {i j : n} (hij : i ≠ j), eslTransvection hij (1 : ZMod p) ∈ H) :
    slSubgroupESL (n := n) (R := ZMod p) ≤ H := by
  intro x hx
  let s : SpecialLinearGroup n (ZMod p) := ⟨eslVal x, mem_slSubgroupESL_iff.mp hx⟩
  rw [show x = slToESL s from esl_ext (by rw [eslVal_slToESL])]
  have hs : s ∈ Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct n (ZMod p) → SpecialLinearGroup n (ZMod p))) := by
    rw [SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field]; trivial
  have hle : Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct n (ZMod p) → SpecialLinearGroup n (ZMod p))) ≤ H.comap slToESL := by
    rw [Subgroup.closure_le]; rintro _ ⟨t, rfl⟩
    change slToESL t.toSpecialLinearGroup ∈ H
    rw [TransvectionStruct.toSpecialLinearGroup_def, ← eslTransvection_eq_slToESL]
    have hpow : eslTransvection t.hij t.c = (eslTransvection t.hij (1 : ZMod p)) ^ t.c.val := by
      rw [eslTransvection_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hpow]; exact pow_mem (hH t.hij) t.c.val
  exact hle hs
private lemma all_eslTransvection_fin2 {R : Type*} [CommRing R] {H : Subgroup (ESL (Fin 2) R)}
    (h01 : eslTransvection (by decide : (0 : Fin 2) ≠ 1) (1 : R) ∈ H)
    (h10 : eslTransvection (by decide : (1 : Fin 2) ≠ 0) (1 : R) ∈ H) :
    ∀ {i j : Fin 2} (hij : i ≠ j), eslTransvection hij (1 : R) ∈ H := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption
private lemma eslTransvection_step_fin3 {R : Type*} [CommRing R]
    {H : Subgroup (ESL (Fin 3) R)} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : eslTransvection hij (1 : R) ∈ H) (h2 : eslTransvection hjk (1 : R) ∈ H) :
    eslTransvection hik (1 : R) ∈ H := by
  have h := eslTransvection_commutator (R := R) hij hjk hik 1 1
  rw [mul_one] at h; rw [← h]
  exact mul_mem (mul_mem (mul_mem h1 h2) (inv_mem h1)) (inv_mem h2)
private lemma all_eslTransvection_fin3_of_cycle {R : Type*} [CommRing R]
    {H : Subgroup (ESL (Fin 3) R)}
    (h01 : eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : R) ∈ H)
    (h12 : eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : R) ∈ H)
    (h20 : eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : R) ∈ H) :
    ∀ {i j : Fin 3} (hij : i ≠ j), eslTransvection hij (1 : R) ∈ H := by
  have h02 := eslTransvection_step_fin3 (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)
    h01 h12
  have h10 := eslTransvection_step_fin3 (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide)
    h12 h20
  have h21 := eslTransvection_step_fin3 (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide)
    h20 h01
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption
private lemma not_isCyclic_of_not_commute {G : Type*} [Group G] {a b : G}
    (h : a * b ≠ b * a) : ¬ IsCyclic G := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  obtain ⟨m, hm⟩ := hg a
  obtain ⟨k, hk⟩ := hg b
  apply h
  rw [← hm, ← hk]
  change g ^ m * g ^ k = g ^ k * g ^ m
  rw [← _root_.zpow_add, ← _root_.zpow_add, add_comm]
private lemma zpowers_ne_top_of_not_isCyclic {G : Type*} [Group G] (h : ¬ IsCyclic G) (g : G) :
    Subgroup.zpowers g ≠ ⊤ := fun htop ↦
  h (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩)
private lemma isInvolution_of_eslVal {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {g : ESL n R} (hne : eslVal g ≠ 1) (hsq : eslVal g * eslVal g = 1) :
    Group.IsInvolution g :=
  Group.isInvolution_iff.mpr
    ⟨esl_ext (by rw [eslVal_pow, sq, eslVal_one]; exact hsq),
     fun h ↦ hne (by simpa using congrArg eslVal h)⟩

end Helpers

/-! ### 1. Dimension 2 over `ℤ` and `𝔽_2` -/

section Dim2

/-- The swap involution $\rho = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in
$\mathrm{ESL}_2(\mathbb{Z})$. -/
noncomputable def rho2 : ESL (Fin 2) ℤ :=
  mkESL (Matrix.of ![![0, 1], ![1, 0]]) (Or.inr (by decide))

/-- The elementary transvection $t_{12} = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{ESL}_2(\mathbb{Z})$. -/
def t12_2 : ESL (Fin 2) ℤ :=
  eslTransvection (by decide : (0 : Fin 2) ≠ 1) 1
@[simp] theorem eslVal_rho2 : eslVal rho2 = Matrix.of ![![0, 1], ![1, 0]] := by simp [rho2]
@[simp] theorem eslVal_t12_2 : eslVal t12_2 = Matrix.of ![![1, 1], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t12_2, Matrix.transvection]
theorem isInvolution_rho2 : Group.IsInvolution rho2 :=
  isInvolution_of_eslVal (by rw [eslVal_rho2]; decide) (by rw [eslVal_rho2]; decide)
theorem det_rho2 : (eslVal rho2).det = -1 := by rw [eslVal_rho2]; decide
theorem rho2_conj_t12_2 :
    rho2 * t12_2 * rho2 = eslTransvection (by decide : (1 : Fin 2) ≠ 0) 1 := by
  apply esl_ext
  rw [eslVal_mul, eslVal_mul, eslVal_rho2, eslVal_t12_2, eslVal_eslTransvection]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- **Proposition (Dimension 2 minimal generating set)**: $\langle t_{12}, \rho \rangle =
\mathrm{ESL}_2(\mathbb{Z})$. -/
theorem closure_t12_rho2_eq_top :
    Subgroup.closure ({t12_2, rho2} : Set (ESL (Fin 2) ℤ)) = ⊤ := by
  have ht12 : t12_2 ∈ Subgroup.closure ({t12_2, rho2} : Set (ESL (Fin 2) ℤ)) :=
    Subgroup.subset_closure (by simp)
  have hrho : rho2 ∈ Subgroup.closure ({t12_2, rho2} : Set (ESL (Fin 2) ℤ)) :=
    Subgroup.subset_closure (by simp)
  have ht21 : eslTransvection (by decide : (1 : Fin 2) ≠ 0) (1 : ℤ) ∈
      Subgroup.closure ({t12_2, rho2} : Set (ESL (Fin 2) ℤ)) := by
    rw [← rho2_conj_t12_2]; exact mul_mem (mul_mem hrho ht12) hrho
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_eslTransvection_int (all_eslTransvection_fin2 ht12 ht21))
    (by simp) det_rho2
theorem not_isCyclic_eslTwoInt : ¬ IsCyclic (ESL (Fin 2) ℤ) :=
  not_isCyclic_of_not_commute (a := t12_2) (b := rho2) fun h ↦ by
    have h00 := congrFun (congrFun (congrArg eslVal h) 0) 0
    simp [Matrix.mul_apply] at h00
theorem zpowers_ne_top_eslTwoInt (g : ESL (Fin 2) ℤ) : Subgroup.zpowers g ≠ ⊤ :=
  zpowers_ne_top_of_not_isCyclic not_isCyclic_eslTwoInt g

/-- The order-4 rotation matrix $T_4 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ in
$\mathrm{ESL}_2(\mathbb{Z})$. -/
noncomputable def T4_2 : ESL (Fin 2) ℤ :=
  mkESL (Matrix.of ![![0, -1], ![1, 0]]) (Or.inl (by decide))

/-- The involution $I_{11} = \begin{pmatrix} -1 & 1 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{ESL}_2(\mathbb{Z})$. -/
noncomputable def I11_2 : ESL (Fin 2) ℤ :=
  mkESL (Matrix.of ![![-1, 1], ![0, 1]]) (Or.inr (by decide))
@[simp] theorem eslVal_T4_2 : eslVal T4_2 = Matrix.of ![![0, -1], ![1, 0]] := by simp [T4_2]
@[simp] theorem eslVal_I11_2 : eslVal I11_2 = Matrix.of ![![-1, 1], ![0, 1]] := by simp [I11_2]
theorem T4_2_sq : T4_2 ^ 2 = negOneESL := by
  apply esl_ext; rw [eslVal_pow, sq, eslVal_T4_2, eslVal_negOneESL]; decide
theorem T4_2_pow_four : T4_2 ^ 4 = 1 := by
  calc
    T4_2 ^ 4 = (T4_2 ^ 2) ^ 2 := by rw [← pow_mul]
    _ = negOneESL ^ 2 := by rw [T4_2_sq]
    _ = 1 := negOneESL_sq
theorem isInvolution_I11_2 : Group.IsInvolution I11_2 :=
  isInvolution_of_eslVal (by rw [eslVal_I11_2]; decide) (by rw [eslVal_I11_2]; decide)

/-- Erratum counterexample for the intermediate formula $I_{11} T_4 = t_{12}$: in fact
$I_{11} T_4 = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} \ne t_{12}$, whereas
$I_{11} T_4 \rho = t_{12}$. -/
theorem I11_2_mul_T4_2_ne_t12_2 : I11_2 * T4_2 ≠ t12_2 := fun h ↦ by
  have h10 := congrFun (congrFun (congrArg eslVal h) 1) 0
  simp [Matrix.mul_apply] at h10
theorem I11_2_mul_T4_2_mul_rho2 : I11_2 * T4_2 * rho2 = t12_2 := by
  apply esl_ext
  rw [eslVal_mul, eslVal_mul, eslVal_I11_2, eslVal_T4_2, eslVal_rho2, eslVal_t12_2]
  decide

/-- **Proposition (Fourth-order generating set for $\mathrm{ESL}_2(\mathbb{Z})$)**:
$\langle T_4, I_{11}, \rho \rangle = \mathrm{ESL}_2(\mathbb{Z})$. -/
theorem closure_T4_I11_rho2_eq_top :
    Subgroup.closure ({T4_2, I11_2, rho2} : Set (ESL (Fin 2) ℤ)) = ⊤ := by
  let H := Subgroup.closure ({T4_2, I11_2, rho2} : Set (ESL (Fin 2) ℤ))
  have ht12 : t12_2 ∈ H := by
    rw [← I11_2_mul_T4_2_mul_rho2]
    exact mul_mem (mul_mem (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
  rw [eq_top_iff, ← closure_t12_rho2_eq_top, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact ht12
  · exact Subgroup.subset_closure (by simp)

/-- The swap involution $\rho \in \mathrm{ESL}_2(\mathbb{F}_2)$. -/
noncomputable def rho2_F2 : ESL (Fin 2) (ZMod 2) :=
  mkESL (Matrix.of ![![0, 1], ![1, 0]]) (Or.inl (by decide))

/-- The transvection involution $t_{12} \in \mathrm{ESL}_2(\mathbb{F}_2)$. -/
def t12_F2 : ESL (Fin 2) (ZMod 2) :=
  eslTransvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2)
@[simp] theorem eslVal_rho2_F2 : eslVal rho2_F2 = Matrix.of ![![0, 1], ![1, 0]] := by
  simp [rho2_F2]
@[simp] theorem eslVal_t12_F2 : eslVal t12_F2 = Matrix.of ![![1, 1], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t12_F2, Matrix.transvection]
theorem isInvolution_rho2_F2 : Group.IsInvolution rho2_F2 :=
  isInvolution_of_eslVal (by rw [eslVal_rho2_F2]; decide) (by rw [eslVal_rho2_F2]; decide)
theorem isInvolution_t12_F2 : Group.IsInvolution t12_F2 :=
  isInvolution_of_eslVal (by rw [eslVal_t12_F2]; decide) (by rw [eslVal_t12_F2]; decide)
theorem orderOf_rho2_F2_mul_t12_F2 : orderOf (rho2_F2 * t12_F2) = 3 := by
  have hpow3 : (rho2_F2 * t12_F2) ^ 3 = 1 := by
    apply esl_ext; rw [eslVal_pow, eslVal_mul, eslVal_rho2_F2, eslVal_t12_F2, eslVal_one]; decide
  have hne1 : rho2_F2 * t12_F2 ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun (congrArg eslVal h) 0) 0
    simp [Matrix.mul_apply] at h00
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hpow3) with h1 | h3
  · exact (hne1 (orderOf_eq_one_iff.mp h1)).elim
  · exact h3

theorem closure_rho2_t12_F2_eq_top :
    Subgroup.closure ({rho2_F2, t12_F2} : Set (ESL (Fin 2) (ZMod 2))) = ⊤ := by
  let H := Subgroup.closure ({rho2_F2, t12_F2} : Set (ESL (Fin 2) (ZMod 2)))
  have hrho : rho2_F2 ∈ H := Subgroup.subset_closure (by simp)
  have ht12 : t12_F2 ∈ H := Subgroup.subset_closure (by simp)
  have ht21 : eslTransvection (by decide : (1 : Fin 2) ≠ 0) (1 : ZMod 2) ∈ H := by
    have hconj : rho2_F2 * t12_F2 * rho2_F2 =
        eslTransvection (by decide : (1 : Fin 2) ≠ 0) (1 : ZMod 2) := by
      apply esl_ext
      rw [eslVal_mul, eslVal_mul, eslVal_rho2_F2, eslVal_t12_F2, eslVal_eslTransvection]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [← hconj]; exact mul_mem (mul_mem hrho ht12) hrho
  rw [eq_top_iff, ← slSubgroupESL_zmod_two_eq_top]
  exact slSubgroupESL_le_of_all_eslTransvection_zmod (all_eslTransvection_fin2 ht12 ht21)

/-- **Exceptional dimension-2 isomorphism**: $\mathrm{ESL}_2(\mathbb{F}_2) \simeq D_3$. -/
noncomputable def eslTwoZModTwoEquivDihedralThree :
    ESL (Fin 2) (ZMod 2) ≃* DihedralGroup 3 :=
  (TauCeti.dihedralGroupMulEquiv (s := rho2_F2) (t := t12_F2) (n := 3)
    isInvolution_rho2_F2.mul_self
    isInvolution_t12_F2.mul_self
    isInvolution_rho2_F2.ne_one
    isInvolution_t12_F2.ne_one
    orderOf_rho2_F2_mul_t12_F2
    closure_rho2_t12_F2_eq_top).symm

end Dim2

/-! ### 2. Dimension 3 over `ℤ` and `𝔽_3` -/

section Dim3

/-- Elementary transvection $t_{12}$ ($0 \ne 1$) in $\mathrm{ESL}_3(\mathbb{Z})$. -/
def t12_3 : ESL (Fin 3) ℤ := eslTransvection (by decide : (0 : Fin 3) ≠ 1) 1

/-- Elementary transvection $t_{13}$ ($0 \ne 2$) in $\mathrm{ESL}_3(\mathbb{Z})$. -/
def t13_3 : ESL (Fin 3) ℤ := eslTransvection (by decide : (0 : Fin 3) ≠ 2) 1

/-- Elementary transvection $t_{23}$ ($1 \ne 2$) in $\mathrm{ESL}_3(\mathbb{Z})$. -/
def t23_3 : ESL (Fin 3) ℤ := eslTransvection (by decide : (1 : Fin 3) ≠ 2) 1

/-- Elementary transvection $t_{31}$ ($2 \ne 0$) in $\mathrm{ESL}_3(\mathbb{Z})$. -/
def t31_3 : ESL (Fin 3) ℤ := eslTransvection (by decide : (2 : Fin 3) ≠ 0) 1

/-- Elementary transvection $t_{32}$ ($2 \ne 1$) in $\mathrm{ESL}_3(\mathbb{Z})$. -/
def t32_3 : ESL (Fin 3) ℤ := eslTransvection (by decide : (2 : Fin 3) ≠ 1) 1

/-- Signed cycle matrix $P = \begin{pmatrix} 0 & -1 & 0 \\ 0 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}$
from Proposition 1 in $\mathrm{ESL}_3(\mathbb{Z})$. -/
noncomputable def P_prop1 : ESL (Fin 3) ℤ :=
  mkESL (Matrix.of ![![0, -1, 0], ![0, 0, 1], ![1, 0, 0]]) (Or.inr (by decide))
@[simp] theorem eslVal_P_prop1 :
    eslVal P_prop1 = Matrix.of ![![0, -1, 0], ![0, 0, 1], ![1, 0, 0]] := by simp [P_prop1]
theorem det_P_prop1 : (eslVal P_prop1).det = -1 := by rw [eslVal_P_prop1]; decide
theorem P_prop1_cube : P_prop1 ^ 3 = negOneESL := by
  apply esl_ext; rw [eslVal_pow, eslVal_P_prop1, eslVal_negOneESL]; decide
theorem P_prop1_pow_six : P_prop1 ^ 6 = 1 := by
  calc
    P_prop1 ^ 6 = (P_prop1 ^ 3) ^ 2 := by rw [← pow_mul]
    _ = negOneESL ^ 2 := by rw [P_prop1_cube]
    _ = 1 := negOneESL_sq
private lemma eslVal_P_prop1_inv :
    eslVal P_prop1⁻¹ = Matrix.of ![![0, 0, 1], ![-1, 0, 0], ![0, 1, 0]] := by
  have hmul : P_prop1 * mkESL (Matrix.of ![![0, 0, 1], ![-1, 0, 0], ![0, 1, 0]])
      (Or.inr (by decide)) = 1 := by
    apply esl_ext; rw [eslVal_mul, eslVal_P_prop1, eslVal_mkESL, eslVal_one]; decide
  rw [inv_eq_of_mul_eq_one_right hmul, eslVal_mkESL]
theorem P_prop1_conj_t12 : P_prop1 * t12_3 * P_prop1⁻¹ = t31_3⁻¹ := by
  apply esl_ext
  rw [eslVal_mul, eslVal_mul, eslVal_P_prop1, eslVal_P_prop1_inv,
    t12_3, t31_3, eslTransvection_inv, eslVal_eslTransvection, eslVal_eslTransvection]
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem P_prop1_conj_t31 : P_prop1 * t31_3 * P_prop1⁻¹ = t23_3 := by
  apply esl_ext
  rw [eslVal_mul, eslVal_mul, eslVal_P_prop1, eslVal_P_prop1_inv,
    t31_3, t23_3, eslVal_eslTransvection, eslVal_eslTransvection]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- **Proposition 1**: $\langle P, t_{12} \rangle = \mathrm{ESL}_3(\mathbb{Z})$. -/
theorem closure_P_t12_eq_top :
    Subgroup.closure ({P_prop1, t12_3} : Set (ESL (Fin 3) ℤ)) = ⊤ := by
  let H := Subgroup.closure ({P_prop1, t12_3} : Set (ESL (Fin 3) ℤ))
  have hP : P_prop1 ∈ H := Subgroup.subset_closure (by simp)
  have ht12 : t12_3 ∈ H := Subgroup.subset_closure (by simp)
  have ht31 : t31_3 ∈ H := by
    have hinv : t31_3⁻¹ ∈ H := by
      rw [← P_prop1_conj_t12]; exact mul_mem (mul_mem hP ht12) (inv_mem hP)
    simpa using inv_mem hinv
  have ht23 : t23_3 ∈ H := by
    rw [← P_prop1_conj_t31]; exact mul_mem (mul_mem hP ht31) (inv_mem hP)
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_eslTransvection_int
      (all_eslTransvection_fin3_of_cycle ht12 ht23 ht31))
    (by simp) det_P_prop1
theorem not_isCyclic_eslThreeInt : ¬ IsCyclic (ESL (Fin 3) ℤ) :=
  not_isCyclic_of_not_commute (a := P_prop1) (b := t12_3) fun h ↦ by
    have h02 := congrFun (congrFun (congrArg eslVal h) 0) 2
    have ht : eslVal t12_3 = Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [t12_3, Matrix.transvection]
    rw [eslVal_mul, eslVal_mul, eslVal_P_prop1, ht] at h02
    revert h02; decide
theorem zpowers_ne_top_eslThreeInt (g : ESL (Fin 3) ℤ) : Subgroup.zpowers g ≠ ⊤ :=
  zpowers_ne_top_of_not_isCyclic not_isCyclic_eslThreeInt g

/-- First involution $i_{12} \in \mathrm{ESL}_3(\mathbb{Z})$ in the `\label{inv}` example. -/
noncomputable def i12_ex : ESL (Fin 3) ℤ :=
  mkESL (Matrix.of ![![1, 1, 0], ![0, -1, 0], ![0, 0, -1]]) (Or.inl (by decide))
/-- Second involution $i_{23} \in \mathrm{ESL}_3(\mathbb{Z})$ in the `\label{inv}` example. -/
noncomputable def i23_ex : ESL (Fin 3) ℤ :=
  mkESL (Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, -1]]) (Or.inr (by decide))
@[simp] theorem eslVal_i12_ex :
    eslVal i12_ex = Matrix.of ![![1, 1, 0], ![0, -1, 0], ![0, 0, -1]] := by simp [i12_ex]
@[simp] theorem eslVal_i23_ex :
    eslVal i23_ex = Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, -1]] := by simp [i23_ex]
theorem isInvolution_i12_ex : Group.IsInvolution i12_ex :=
  isInvolution_of_eslVal (by rw [eslVal_i12_ex]; decide) (by rw [eslVal_i12_ex]; decide)
theorem isInvolution_i23_ex : Group.IsInvolution i23_ex :=
  isInvolution_of_eslVal (by rw [eslVal_i23_ex]; decide) (by rw [eslVal_i23_ex]; decide)

/-- **Example**: $(i_{12} i_{23})^2 = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & 0 \\
0 & 0 & 1 \end{pmatrix} = t_{13}$. -/
theorem mul_i12_i23_ex_sq_eq_transvection : (i12_ex * i23_ex) ^ 2 = t13_3 := by
  apply esl_ext
  rw [eslVal_pow, sq, eslVal_mul, eslVal_i12_ex, eslVal_i23_ex, t13_3, eslVal_eslTransvection]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Monomial matrix $M_6 = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ -1 & 0 & 0 \end{pmatrix}$ in
$\mathrm{ESL}_3(\mathbb{Z})$. -/
noncomputable def M6_3 : ESL (Fin 3) ℤ :=
  mkESL (Matrix.of ![![0, 1, 0], ![0, 0, 1], ![-1, 0, 0]]) (Or.inr (by decide))
@[simp] theorem eslVal_M6_3 :
    eslVal M6_3 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![-1, 0, 0]] := by simp [M6_3]
theorem det_M6_3 : (eslVal M6_3).det = -1 := by rw [eslVal_M6_3]; decide
theorem M6_3_cube : M6_3 ^ 3 = negOneESL := by
  apply esl_ext; rw [eslVal_pow, eslVal_M6_3, eslVal_negOneESL]; decide
theorem M6_3_pow_six : M6_3 ^ 6 = 1 := by
  calc
    M6_3 ^ 6 = (M6_3 ^ 3) ^ 2 := by rw [← pow_mul]
    _ = negOneESL ^ 2 := by rw [M6_3_cube]
    _ = 1 := negOneESL_sq
private lemma eslVal_M6_3_inv :
    eslVal M6_3⁻¹ = Matrix.of ![![0, 0, -1], ![1, 0, 0], ![0, 1, 0]] := by
  have hmul : M6_3 * mkESL (Matrix.of ![![0, 0, -1], ![1, 0, 0], ![0, 1, 0]])
      (Or.inr (by decide)) = 1 := by
    apply esl_ext; rw [eslVal_mul, eslVal_M6_3, eslVal_mkESL, eslVal_one]; decide
  rw [inv_eq_of_mul_eq_one_right hmul, eslVal_mkESL]
theorem M6_3_conj_t12 : M6_3 * t12_3 * M6_3⁻¹ = t31_3⁻¹ := esl_ext (by
  rw [eslVal_mul, eslVal_mul, eslVal_M6_3, eslVal_M6_3_inv, t12_3, t31_3, eslTransvection_inv,
    eslVal_eslTransvection, eslVal_eslTransvection];
  ext i j; fin_cases i <;> fin_cases j <;> decide)
theorem M6_3_conj_t31 : M6_3 * t31_3 * M6_3⁻¹ = t23_3⁻¹ := esl_ext (by
  rw [eslVal_mul, eslVal_mul, eslVal_M6_3, eslVal_M6_3_inv, t31_3, t23_3, eslTransvection_inv,
    eslVal_eslTransvection, eslVal_eslTransvection];
  ext i j; fin_cases i <;> fin_cases j <;> decide)
theorem M6_3_conj_t23 : M6_3 * t23_3 * M6_3⁻¹ = t12_3 := esl_ext (by
  rw [eslVal_mul, eslVal_mul, eslVal_M6_3, eslVal_M6_3_inv, t23_3, t12_3,
    eslVal_eslTransvection, eslVal_eslTransvection];
  ext i j; fin_cases i <;> fin_cases j <;> decide)
theorem M6_3_conj_t13 : M6_3 * t13_3 * M6_3⁻¹ = t32_3⁻¹ := esl_ext (by
  rw [eslVal_mul, eslVal_mul, eslVal_M6_3, eslVal_M6_3_inv, t13_3, t32_3, eslTransvection_inv,
    eslVal_eslTransvection, eslVal_eslTransvection];
  ext i j; fin_cases i <;> fin_cases j <;> decide)
theorem M6_3_conj_t23_inv : M6_3 * t23_3⁻¹ * M6_3⁻¹ = t12_3⁻¹ := esl_ext (by
  rw [eslVal_mul, eslVal_mul, eslVal_M6_3, eslVal_M6_3_inv, t23_3, t12_3, eslTransvection_inv,
    eslTransvection_inv, eslVal_eslTransvection, eslVal_eslTransvection]
  ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Erratum counterexample: $M_6 t_{23} M_6^{-1} = t_{12} \ne t_{12}^{-1}$. -/
theorem M6_3_conj_t23_ne_inv : M6_3 * t23_3 * M6_3⁻¹ ≠ t12_3⁻¹ := by
  rw [M6_3_conj_t23]; intro h
  have h01 := congrFun (congrFun (congrArg eslVal h) 0) 1
  rw [t12_3, eslTransvection_inv, eslVal_eslTransvection, eslVal_eslTransvection] at h01
  simp [Matrix.transvection] at h01

/-- Erratum counterexample: $M_6 t_{23}^{-1} M_6^{-1} = t_{12}^{-1} \ne t_{31}^{-1}$. -/
theorem M6_3_conj_t23_inv_ne_t31_inv : M6_3 * t23_3⁻¹ * M6_3⁻¹ ≠ t31_3⁻¹ := by
  rw [M6_3_conj_t23_inv]; intro h
  have h01 := congrFun (congrFun (congrArg eslVal h) 0) 1
  rw [t12_3, t31_3, eslTransvection_inv, eslTransvection_inv,
    eslVal_eslTransvection, eslVal_eslTransvection] at h01
  simp [Matrix.transvection] at h01
theorem steinberg_commutator_esl {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {i j k : n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    eslTransvection hij (1 : R) * eslTransvection hjk (1 : R) *
      (eslTransvection hij (1 : R))⁻¹ * (eslTransvection hjk (1 : R))⁻¹ =
      eslTransvection hik 1 := by
  simpa using eslTransvection_commutator hij hjk hik (1 : R) 1
theorem steinberg_commute_esl {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] {i j k l : n} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) :
    Commute (eslTransvection hij (1 : R)) (eslTransvection hkl (1 : R)) :=
  eslTransvection_commute hij hkl hjk hli 1 1

/-- **Proposition ($M_6$ minimal generating set)**:
$\langle M_6, t_{12} \rangle = \mathrm{ESL}_3(\mathbb{Z})$. -/
theorem closure_M6_t12_eq_top :
    Subgroup.closure ({M6_3, t12_3} : Set (ESL (Fin 3) ℤ)) = ⊤ := by
  let H := Subgroup.closure ({M6_3, t12_3} : Set (ESL (Fin 3) ℤ))
  have hM6 : M6_3 ∈ H := Subgroup.subset_closure (by simp)
  have ht12 : t12_3 ∈ H := Subgroup.subset_closure (by simp)
  have ht31 : t31_3 ∈ H := by
    have hinv : t31_3⁻¹ ∈ H := by
      rw [← M6_3_conj_t12]; exact mul_mem (mul_mem hM6 ht12) (inv_mem hM6)
    simpa using inv_mem hinv
  have ht23 : t23_3 ∈ H := by
    have hinv : t23_3⁻¹ ∈ H := by
      rw [← M6_3_conj_t31]; exact mul_mem (mul_mem hM6 ht31) (inv_mem hM6)
    simpa using inv_mem hinv
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_eslTransvection_int
      (all_eslTransvection_fin3_of_cycle ht12 ht23 ht31))
    (by simp) det_M6_3

/-- Over $\mathbb{F}_3$, every nonzero scalar is $\pm 1$, so
$\mathrm{ESL}_n(\mathbb{F}_3) = \mathrm{GL}_n(\mathbb{F}_3)$. -/
theorem extendedSpecialLinearGroup_zmod_three_eq_top {n : Type*} [DecidableEq n] [Fintype n] :
    extendedSpecialLinearGroup n (ZMod 3) = ⊤ := by
  rw [eq_top_iff]; intro g _
  rw [mem_extendedSpecialLinearGroup_iff]
  have hne : ((g.det : (ZMod 3)ˣ) : ZMod 3) ≠ 0 := g.det.ne_zero
  generalize ((g.det : (ZMod 3)ˣ) : ZMod 3) = x at hne ⊢
  fin_cases x
  · exact (hne rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem card_slThreeZModThree :
    Nat.card (SpecialLinearGroup (Fin 3) (ZMod 3)) = 5616 := by
  rw [Matrix.card_SL_field (n := 3) (𝔽 := ZMod 3)]
  norm_num [ZMod.card, Fin.prod_univ_three]

theorem card_eslThreeZModThree :
    Nat.card (ESL (Fin 3) (ZMod 3)) = 11232 := by
  let e : ESL (Fin 3) (ZMod 3) ≃ GL (Fin 3) (ZMod 3) :=
    { toFun := Subtype.val
      invFun := fun g ↦ ⟨g, by rw [extendedSpecialLinearGroup_zmod_three_eq_top]; trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Matrix.card_GL_field (n := 3) (𝔽 := ZMod 3)]
  norm_num [ZMod.card, Fin.prod_univ_three]

/-- **Example ($\mathrm{ESL}_3(\mathbb{F}_3)$ generated by $M_6 \bmod 3$ and $t_{13}$)**:
$\langle M_6 \bmod 3, t_{13} \rangle = \mathrm{ESL}_3(\mathbb{F}_3)$. -/
theorem closure_M6_t13_F3_eq_top :
    Subgroup.closure
      ({mapESL (Int.castRingHom (ZMod 3)) M6_3,
        eslTransvection (by decide : (0 : Fin 3) ≠ 2) (1 : ZMod 3)} :
        Set (ESL (Fin 3) (ZMod 3))) = ⊤ := by
  let f := Int.castRingHom (ZMod 3)
  let M : ESL (Fin 3) (ZMod 3) := mapESL f M6_3
  let H := Subgroup.closure
    ({M, eslTransvection (by decide : (0 : Fin 3) ≠ 2) (1 : ZMod 3)} : Set (ESL (Fin 3) (ZMod 3)))
  have hM : M ∈ H := Subgroup.subset_closure (by simp)
  have ht02 : eslTransvection (by decide : (0 : Fin 3) ≠ 2) (1 : ZMod 3) ∈ H :=
    Subgroup.subset_closure (by simp)
  have hmap_t : ∀ {i j : Fin 3} (hij : i ≠ j),
      mapESL f (eslTransvection hij (1 : ℤ)) = eslTransvection hij (1 : ZMod 3) := fun hij ↦ by
    rw [eslTransvection_eq_slToESL, eslTransvection_eq_slToESL, mapESL_slToESL,
      SpecialLinearGroup.map_transvection, map_one]
  have hM_conj : ∀ {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l) (s : ℤ),
      M6_3 * eslTransvection hij (1 : ℤ) * M6_3⁻¹ = (eslTransvection hkl (1 : ℤ)) ^ s →
      M * eslTransvection hij (1 : ZMod 3) * M⁻¹ = (eslTransvection hkl (1 : ZMod 3)) ^ s :=
    fun hij hkl s hrel ↦ by
      simpa [M, map_mul, map_inv, map_zpow, hmap_t] using congrArg (mapESL f) hrel
  have ht21 : eslTransvection (by decide : (2 : Fin 3) ≠ 1) (1 : ZMod 3) ∈ H := by
    have hrel := hM_conj (by decide : (0 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 1) (-1)
      (by simpa [t13_3, t32_3] using M6_3_conj_t13)
    have hinv : (eslTransvection (by decide : (2 : Fin 3) ≠ 1) (1 : ZMod 3))⁻¹ ∈ H := by
      have h : M * eslTransvection (by decide : (0 : Fin 3) ≠ 2) (1 : ZMod 3) * M⁻¹ =
          (eslTransvection (by decide : (2 : Fin 3) ≠ 1) (1 : ZMod 3))⁻¹ := by simpa using hrel
      rw [← h]; exact mul_mem (mul_mem hM ht02) (inv_mem hM)
    simpa using inv_mem hinv
  have hM6_t32 : M6_3 * t32_3 * M6_3⁻¹ = eslTransvection (by decide : (1 : Fin 3) ≠ 0) 1 := by
    apply esl_ext; rw [eslVal_mul, eslVal_mul, eslVal_M6_3, eslVal_M6_3_inv, t32_3,
      eslVal_eslTransvection, eslVal_eslTransvection]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have ht10 : eslTransvection (by decide : (1 : Fin 3) ≠ 0) (1 : ZMod 3) ∈ H := by
    have hrel := hM_conj (by decide : (2 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 0) 1
      (by simpa [t32_3] using hM6_t32)
    have h : M * eslTransvection (by decide : (2 : Fin 3) ≠ 1) (1 : ZMod 3) * M⁻¹ =
        eslTransvection (by decide : (1 : Fin 3) ≠ 0) (1 : ZMod 3) := by simpa using hrel
    rw [← h]; exact mul_mem (mul_mem hM ht21) (inv_mem hM)
  have ht01 := eslTransvection_step_fin3 (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide)
    ht02 ht21
  have ht12 := eslTransvection_step_fin3 (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide)
    ht10 ht02
  have ht20 := eslTransvection_step_fin3 (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide)
    ht21 ht10
  have hdetM : (eslVal M).det = -1 := by
    have hv : eslVal M = (eslVal M6_3).map f := eslVal_mapESL f M6_3
    rw [hv]; change (f.mapMatrix (eslVal M6_3)).det = -1
    rw [← RingHom.map_det, det_M6_3]; simp
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_eslTransvection_zmod
      (all_eslTransvection_fin3_of_cycle ht01 ht12 ht20))
    (Set.mem_insert M _) hdetM

/-- Cyclic permutation matrix $P_3 = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 0 & 0
\end{pmatrix}$ in $\mathrm{ESL}_3(\mathbb{Z})$. -/
noncomputable def P3_3 : ESL (Fin 3) ℤ :=
  mkESL (Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]) (Or.inl (by decide))
@[simp] theorem eslVal_P3_3 :
    eslVal P3_3 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by simp [P3_3]
theorem P3_3_cube : P3_3 ^ 3 = 1 := by
  apply esl_ext; rw [eslVal_pow, eslVal_P3_3, eslVal_one]; decide
private lemma eslVal_P3_3_inv :
    eslVal P3_3⁻¹ = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
  have hmul : P3_3 * mkESL (Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]])
      (Or.inl (by decide)) = 1 := by
    apply esl_ext; rw [eslVal_mul, eslVal_P3_3, eslVal_mkESL, eslVal_one]; decide
  rw [inv_eq_of_mul_eq_one_right hmul, eslVal_mkESL]
theorem P3_3_conj_t12 : P3_3 * t12_3 * P3_3⁻¹ = t31_3 := by
  apply esl_ext
  rw [eslVal_mul, eslVal_mul, eslVal_P3_3, eslVal_P3_3_inv, t12_3, t31_3,
    eslVal_eslTransvection, eslVal_eslTransvection]
  ext i j; fin_cases i <;> fin_cases j <;> decide
theorem P3_3_conj_t31 : P3_3 * t31_3 * P3_3⁻¹ = t23_3 := by
  apply esl_ext
  rw [eslVal_mul, eslVal_mul, eslVal_P3_3, eslVal_P3_3_inv, t31_3, t23_3,
    eslVal_eslTransvection, eslVal_eslTransvection]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Erratum counterexample: $P_3 t_{31} P_3^{-1} = t_{23} \ne t_{23}^{-1}$. -/
theorem P3_3_conj_t31_ne_inv : P3_3 * t31_3 * P3_3⁻¹ ≠ t23_3⁻¹ := by
  rw [P3_3_conj_t31]; intro h
  have h12 := congrFun (congrFun (congrArg eslVal h) 1) 2
  rw [t23_3, eslTransvection_inv, eslVal_eslTransvection, eslVal_eslTransvection] at h12
  simp [Matrix.transvection] at h12

/-- Erratum counterexample: $P_3 t_{12} P_3^{-1} = t_{31} \ne t_{23}^{-1}$. -/
theorem P3_3_conj_t12_ne_t23_inv : P3_3 * t12_3 * P3_3⁻¹ ≠ t23_3⁻¹ := by
  rw [P3_3_conj_t12]; intro h
  have h20 := congrFun (congrFun (congrArg eslVal h) 2) 0
  rw [t31_3, t23_3, eslTransvection_inv, eslVal_eslTransvection, eslVal_eslTransvection] at h20
  simp [Matrix.transvection] at h20

/-- **Proposition ($P_3$ generating set)**:
$\langle P_3, t_{12}, -I \rangle = \mathrm{ESL}_3(\mathbb{Z})$. -/
theorem closure_P3_t12_negOne_eq_top :
    Subgroup.closure ({P3_3, t12_3, negOneESL} : Set (ESL (Fin 3) ℤ)) = ⊤ := by
  let H := Subgroup.closure ({P3_3, t12_3, negOneESL} : Set (ESL (Fin 3) ℤ))
  have hP3 : P3_3 ∈ H := Subgroup.subset_closure (by simp)
  have ht12 : t12_3 ∈ H := Subgroup.subset_closure (by simp)
  have ht31 : t31_3 ∈ H := by rw [← P3_3_conj_t12]; exact mul_mem (mul_mem hP3 ht12) (inv_mem hP3)
  have ht23 : t23_3 ∈ H := by rw [← P3_3_conj_t31]; exact mul_mem (mul_mem hP3 ht31) (inv_mem hP3)
  have hdet_neg : (eslVal (negOneESL (n := Fin 3) (R := ℤ))).det = -1 := by
    rw [eslVal_negOneESL, Matrix.det_neg, Matrix.det_one]; decide
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_eslTransvection_int
      (all_eslTransvection_fin3_of_cycle ht12 ht23 ht31))
    (by simp) hdet_neg

end Dim3

/-! ### 3. Involution Commutativity and Transvection Powers -/

section InvolutionAndPowers

/-- **Lemma (Involution commutativity)**: for involutions $a, b$, $a b = b a \iff (a b)^2 = 1$. -/
theorem commute_iff_mul_sq_eq_one {G : Type*} [Group G] {a b : G}
    (ha : Group.IsInvolution a) (hb : Group.IsInvolution b) :
    Commute a b ↔ (a * b) ^ 2 = 1 :=
  Group.commute_iff_mul_sq_eq_one_of_sq_eq_one ha.sq_eq_one hb.sq_eq_one

/-- For distinct involutions $a \ne b$, $a$ and $b$ commute iff $a b$ is an involution. -/
theorem commute_iff_mul_isInvolution {G : Type*} [Group G] {a b : G}
    (ha : Group.IsInvolution a) (hb : Group.IsInvolution b) (hne : a ≠ b) :
    Commute a b ↔ Group.IsInvolution (a * b) := by
  have hab_ne : a * b ≠ 1 := fun h ↦ by
    exact hne (by calc a = a⁻¹ * 1 := by rw [mul_one, ha.inv_eq]
      _ = a⁻¹ * (a * b) := by rw [h]
      _ = b := inv_mul_cancel_left a b)
  rw [Group.isInvolution_iff, and_iff_left hab_ne]
  exact commute_iff_mul_sq_eq_one ha hb

/-- Matrix $i_{12}$ printed in the commuting-involution example. -/
noncomputable def i12_1091 : ESL (Fin 3) ℤ :=
  mkESL (Matrix.of ![![-1, 1, 0], ![0, 1, 0], ![0, 0, 1]]) (Or.inr (by decide))
/-- Matrix $i'_{23}$ printed in the commuting-involution example (not an involution). -/
noncomputable def i23_prime_1091 : ESL (Fin 3) ℤ :=
  mkESL (Matrix.of ![![-1, 1, 0], ![0, 1, 1], ![0, 0, -1]]) (Or.inl (by decide))

/-- Repaired commuting involution $i''_{23} = \begin{pmatrix} -1 & 1 & 1 \\ 0 & 1 & 2 \\
0 & 0 & -1 \end{pmatrix}$ paired with $i_{12}$. -/
noncomputable def i23_comm_repair : ESL (Fin 3) ℤ :=
  mkESL (Matrix.of ![![-1, 1, 1], ![0, 1, 2], ![0, 0, -1]]) (Or.inl (by decide))
@[simp] theorem eslVal_i12_1091 :
    eslVal i12_1091 = Matrix.of ![![-1, 1, 0], ![0, 1, 0], ![0, 0, 1]] := by simp [i12_1091]
@[simp] theorem eslVal_i23_prime_1091 :
    eslVal i23_prime_1091 = Matrix.of ![![-1, 1, 0], ![0, 1, 1], ![0, 0, -1]] := by
  simp [i23_prime_1091]
@[simp] theorem eslVal_i23_comm_repair :
    eslVal i23_comm_repair = Matrix.of ![![-1, 1, 1], ![0, 1, 2], ![0, 0, -1]] := by
  simp [i23_comm_repair]
theorem isInvolution_i12_1091 : Group.IsInvolution i12_1091 :=
  isInvolution_of_eslVal (by rw [eslVal_i12_1091]; decide) (by rw [eslVal_i12_1091]; decide)
theorem eslVal_i12_1091_mul_i23_prime_1091 :
    eslVal (i12_1091 * i23_prime_1091) = Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, -1]] := by
  rw [eslVal_mul, eslVal_i12_1091, eslVal_i23_prime_1091]; decide
theorem isInvolution_i12_1091_mul_i23_prime_1091 :
    Group.IsInvolution (i12_1091 * i23_prime_1091) :=
  isInvolution_of_eslVal (by rw [eslVal_i12_1091_mul_i23_prime_1091]; decide)
    (by rw [eslVal_i12_1091_mul_i23_prime_1091]; decide)

/-- Erratum counterexample: the printed matrix $i'_{23}$ is not an involution (its square has
$(0, 2)$-entry $1 \ne 0$) and does not commute with $i_{12}$. -/
theorem not_isInvolution_i23_prime_1091 : ¬ Group.IsInvolution i23_prime_1091 := fun h ↦ by
  have h02 := congrFun (congrFun (congrArg eslVal h.sq_eq_one) 0) 2
  rw [eslVal_pow, sq, eslVal_i23_prime_1091, eslVal_one] at h02
  revert h02; decide
theorem not_commute_i12_1091_i23_prime_1091 : ¬ Commute i12_1091 i23_prime_1091 := fun h ↦ by
  have h02 := congrFun (congrFun (congrArg eslVal h.eq) 0) 2
  rw [eslVal_mul, eslVal_mul, eslVal_i12_1091, eslVal_i23_prime_1091] at h02
  revert h02; decide
theorem isInvolution_i23_comm_repair : Group.IsInvolution i23_comm_repair :=
  isInvolution_of_eslVal (by rw [eslVal_i23_comm_repair]; decide)
    (by rw [eslVal_i23_comm_repair]; decide)
theorem commute_i12_1091_i23_comm_repair : Commute i12_1091 i23_comm_repair := by
  change i12_1091 * i23_comm_repair = i23_comm_repair * i12_1091
  apply esl_ext; rw [eslVal_mul, eslVal_mul, eslVal_i12_1091, eslVal_i23_comm_repair]; decide
theorem isInvolution_i12_1091_mul_i23_comm_repair :
    Group.IsInvolution (i12_1091 * i23_comm_repair) :=
  (commute_iff_mul_isInvolution isInvolution_i12_1091 isInvolution_i23_comm_repair
    (fun h ↦ by
      have h22 := congrFun (congrFun (congrArg eslVal h) 2) 2
      simp at h22)).mp commute_i12_1091_i23_comm_repair

/-- **Lemma**: over $\mathbb{Z}/m\mathbb{Z}$ ($m \ge 1$), a
transvection $T_{ij}(a)$ has a natural-number power equal to $T_{ij}(1)$ iff $a$ is a unit. -/
theorem exists_pow_transvection_eq_one_iff_isUnit {n : Type*} [DecidableEq n] [Fintype n]
    {m : ℕ} [NeZero m] {i j : n} (hij : i ≠ j) (a : ZMod m) :
    (∃ k : ℕ, (SpecialLinearGroup.transvection hij a) ^ k =
      SpecialLinearGroup.transvection hij 1) ↔ IsUnit a := by
  constructor
  · rintro ⟨k, hk⟩
    rw [SpecialLinearGroup.transvection_pow] at hk
    have heq : (k : ZMod m) * a = 1 := by
      simpa [nsmul_eq_mul] using SpecialLinearGroup.transvection_injective hij hk
    exact ⟨⟨a, (k : ZMod m), by rwa [mul_comm], heq⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(u⁻¹ : (ZMod m)ˣ).val.val, ?_⟩
    rw [SpecialLinearGroup.transvection_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    have hmul : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hmul]

/-- **Lemma (`\label{transvectionoverF_p}`, coprimality form)**:
$(\exists k \in \mathbb{N},\ T_{ij}(a \bmod m)^k = T_{ij}(1)) \iff \gcd(a, m) = 1$. -/
theorem exists_pow_transvection_eq_one_iff_coprime {n : Type*} [DecidableEq n] [Fintype n]
    {m : ℕ} [NeZero m] {i j : n} (hij : i ≠ j) (a : ℕ) :
    (∃ k : ℕ, (SpecialLinearGroup.transvection hij (a : ZMod m)) ^ k =
      SpecialLinearGroup.transvection hij 1) ↔ Nat.Coprime a m := by
  rw [exists_pow_transvection_eq_one_iff_isUnit hij (a : ZMod m), ZMod.isUnit_iff_coprime]

/-- **Corollary (over $\mathbb{F}_p$)**: every $T_{ij}(a)$ ($a \ne 0$) over $\mathbb{F}_p$ has a
power equal to the elementary transvection $T_{ij}(1)$. -/
theorem exists_pow_transvection_eq_one_of_ne_zero {n : Type*} [DecidableEq n] [Fintype n]
    {p : ℕ} [Fact p.Prime] {i j : n} (hij : i ≠ j) {a : ZMod p} (ha : a ≠ 0) :
    ∃ k : ℕ, (SpecialLinearGroup.transvection hij a) ^ k =
      SpecialLinearGroup.transvection hij 1 :=
  (exists_pow_transvection_eq_one_iff_isUnit hij a).mpr (Ne.isUnit ha)

/-- Same power-to-elementary-transvection corollary inside `ESL n (ZMod p)`. -/
theorem exists_pow_eslTransvection_eq_one_of_ne_zero {n : Type*} [DecidableEq n] [Fintype n]
    {p : ℕ} [Fact p.Prime] {i j : n} (hij : i ≠ j) {a : ZMod p} (ha : a ≠ 0) :
    ∃ k : ℕ, (eslTransvection hij a) ^ k = eslTransvection hij 1 := by
  obtain ⟨k, hk⟩ := exists_pow_transvection_eq_one_of_ne_zero hij ha
  exact ⟨k, by rw [eslTransvection_eq_slToESL, eslTransvection_eq_slToESL, ← map_pow, hk]⟩

end InvolutionAndPowers

/-! ### 4. `EUT_3(ℤ)` and SGGI String Property -/

section EUTThree

/-- Matrix value of an element of `EUT (Fin 3) ℤ`. -/
def eutVal (g : EUT (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ := (g.1 : Matrix (Fin 3) (Fin 3) ℤ)
@[simp] theorem eutVal_one : eutVal (1 : EUT (Fin 3) ℤ) = 1 := by
  change (((1 : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)) = 1; simp
@[simp] theorem eutVal_mul (g h : EUT (Fin 3) ℤ) : eutVal (g * h) = eutVal g * eutVal h := by
  change (((g.1 * h.1 : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)) = _; simp [eutVal]
@[simp] theorem eutVal_pow (g : EUT (Fin 3) ℤ) (k : ℕ) : eutVal (g ^ k) = eutVal g ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, eutVal_mul, ih]
private lemma eut3_ext {g h : EUT (Fin 3) ℤ} (heq : eutVal g = eutVal h) : g = h :=
  Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j ↦ congrFun (congrFun heq i) j)
private lemma eutVal_upper (g : EUT (Fin 3) ℤ) : (eutVal g).IsUpperTriangular :=
  (mem_extendedUpperUnitriangularGroup_iff.mp g.2).1
private lemma eutVal_diag (g : EUT (Fin 3) ℤ) (i : Fin 3) :
    eutVal g i i = 1 ∨ eutVal g i i = -1 :=
  (mem_extendedUpperUnitriangularGroup_iff.mp g.2).2 i
private lemma isUpperTriangular_fin3 (M : Matrix (Fin 3) (Fin 3) ℤ)
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) : M.IsUpperTriangular := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
private noncomputable def mkEUT3 (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hU : M.IsUpperTriangular) (hD : ∀ i : Fin 3, M i i = 1 ∨ M i i = -1) : EUT (Fin 3) ℤ :=
  have hdet : IsUnit M.det := by
    rw [Matrix.det_of_isUpperTriangular hU, Fin.prod_univ_three]
    have hu : ∀ i : Fin 3, IsUnit (M i i) := fun i ↦ by
      rcases hD i with h | h <;> rw [h]
      · exact isUnit_one
      · exact isUnit_one.neg
    exact ((hu 0).mul (hu 1)).mul (hu 2)
  ⟨Matrix.GeneralLinearGroup.mk'' M hdet,
    mem_extendedUpperUnitriangularGroup_iff.mpr (by simpa using ⟨hU, hD⟩)⟩
private lemma eutVal_mkEUT3 (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hU : M.IsUpperTriangular) (hD : ∀ i : Fin 3, M i i = 1 ∨ M i i = -1) :
    eutVal (mkEUT3 M hU hD) = M := by
  simp [eutVal, mkEUT3]
private lemma isInvolution_of_eutVal {g : EUT (Fin 3) ℤ}
    (hne : eutVal g ≠ 1) (hsq : eutVal g * eutVal g = 1) : Group.IsInvolution g :=
  Group.isInvolution_iff.mpr
    ⟨eut3_ext (by rw [eutVal_pow, sq, eutVal_one]; exact hsq),
     fun h ↦ hne (by simpa using congrArg eutVal h)⟩

/-- First SGGI involution $\rho_0 = \mathrm{diag}(-1, 1, 1)$ in $\mathrm{EUT}_3(\mathbb{Z})$. -/
noncomputable def rho0_eut : EUT (Fin 3) ℤ :=
  mkEUT3 (Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]])
    (isUpperTriangular_fin3 _ rfl rfl rfl) (fun i ↦ by fin_cases i <;> decide)

/-- Second SGGI involution $\rho_1 = \begin{pmatrix} -1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1
\end{pmatrix}$ in $\mathrm{EUT}_3(\mathbb{Z})$. -/
noncomputable def rho1_eut : EUT (Fin 3) ℤ :=
  mkEUT3 (Matrix.of ![![-1, 1, 0], ![0, 1, 0], ![0, 0, 1]])
    (isUpperTriangular_fin3 _ rfl rfl rfl) (fun i ↦ by fin_cases i <;> decide)

/-- Third SGGI involution $\rho_2 = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & -1
\end{pmatrix}$ in $\mathrm{EUT}_3(\mathbb{Z})$. -/
noncomputable def rho2_eut : EUT (Fin 3) ℤ :=
  mkEUT3 (Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, -1]])
    (isUpperTriangular_fin3 _ rfl rfl rfl) (fun i ↦ by fin_cases i <;> decide)

/-- Fourth SGGI involution $\rho_3 = \mathrm{diag}(1, 1, -1)$ in $\mathrm{EUT}_3(\mathbb{Z})$. -/
noncomputable def rho3_eut : EUT (Fin 3) ℤ :=
  mkEUT3 (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]])
    (isUpperTriangular_fin3 _ rfl rfl rfl) (fun i ↦ by fin_cases i <;> decide)

/-- Middle diagonal reflection $\mathrm{diag}(1, -1, 1)$ in $\mathrm{EUT}_3(\mathbb{Z})$. -/
noncomputable def diagMid_eut : EUT (Fin 3) ℤ :=
  mkEUT3 (Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]])
    (isUpperTriangular_fin3 _ rfl rfl rfl) (fun i ↦ by fin_cases i <;> decide)
@[simp] theorem eutVal_rho0_eut :
    eutVal rho0_eut = Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := eutVal_mkEUT3 _ _ _
@[simp] theorem eutVal_rho1_eut :
    eutVal rho1_eut = Matrix.of ![![-1, 1, 0], ![0, 1, 0], ![0, 0, 1]] := eutVal_mkEUT3 _ _ _
@[simp] theorem eutVal_rho2_eut :
    eutVal rho2_eut = Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, -1]] := eutVal_mkEUT3 _ _ _
@[simp] theorem eutVal_rho3_eut :
    eutVal rho3_eut = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]] := eutVal_mkEUT3 _ _ _
@[simp] theorem eutVal_diagMid_eut :
    eutVal diagMid_eut = Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := eutVal_mkEUT3 _ _ _
theorem isInvolution_rho0_eut : Group.IsInvolution rho0_eut :=
  isInvolution_of_eutVal (by rw [eutVal_rho0_eut]; decide) (by rw [eutVal_rho0_eut]; decide)
theorem isInvolution_rho1_eut : Group.IsInvolution rho1_eut :=
  isInvolution_of_eutVal (by rw [eutVal_rho1_eut]; decide) (by rw [eutVal_rho1_eut]; decide)
theorem isInvolution_rho2_eut : Group.IsInvolution rho2_eut :=
  isInvolution_of_eutVal (by rw [eutVal_rho2_eut]; decide) (by rw [eutVal_rho2_eut]; decide)
theorem isInvolution_rho3_eut : Group.IsInvolution rho3_eut :=
  isInvolution_of_eutVal (by rw [eutVal_rho3_eut]; decide) (by rw [eutVal_rho3_eut]; decide)
theorem isInvolution_diagMid_eut : Group.IsInvolution diagMid_eut :=
  isInvolution_of_eutVal (by rw [eutVal_diagMid_eut]; decide) (by rw [eutVal_diagMid_eut]; decide)
theorem commute_rho0_rho2_eut : Commute rho0_eut rho2_eut :=
  eut3_ext (by rw [eutVal_mul, eutVal_mul, eutVal_rho0_eut, eutVal_rho2_eut]; decide)
theorem commute_rho0_rho3_eut : Commute rho0_eut rho3_eut :=
  eut3_ext (by rw [eutVal_mul, eutVal_mul, eutVal_rho0_eut, eutVal_rho3_eut]; decide)
theorem commute_rho1_rho3_eut : Commute rho1_eut rho3_eut :=
  eut3_ext (by rw [eutVal_mul, eutVal_mul, eutVal_rho1_eut, eutVal_rho3_eut]; decide)

/-- The index-2 subgroup of $\mathrm{EUT}_3(\mathbb{Z})$ consisting of matrices whose $(1, 1)$
diagonal entry equals $1$. -/
def eutThreeMidOneSubgroup : Subgroup (EUT (Fin 3) ℤ) where
  carrier := {g : EUT (Fin 3) ℤ | eutVal g 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change eutVal (a * b) 1 1 = 1
    rw [eutVal_mul, Matrix.mul_apply_diag_of_isUpperTriangular
      (eutVal_upper a) (eutVal_upper b) 1, ha, hb, mul_one]
  inv_mem' := by
    intro a ha
    change eutVal a⁻¹ 1 1 = 1
    have h1 : eutVal (a * a⁻¹) 1 1 = 1 := by simp
    rw [eutVal_mul, Matrix.mul_apply_diag_of_isUpperTriangular
      (eutVal_upper a) (eutVal_upper a⁻¹) 1, ha, one_mul] at h1
    exact h1
@[simp] theorem mem_eutThreeMidOneSubgroup_iff {g : EUT (Fin 3) ℤ} :
    g ∈ eutThreeMidOneSubgroup ↔ eutVal g 1 1 = 1 := Iff.rfl

/-- **Erratum Counterexample 1 for $\mathrm{EUT}_3(\mathbb{Z})$**: every matrix in
$\langle \rho_0, \rho_1, \rho_2, \rho_3 \rangle$ has $(1, 1)$-entry $1$,
so $\mathrm{diag}(1, -1, 1)$ lies outside the closure. -/
theorem mid_diag_eq_one_of_mem_closure_rho_eut {g : EUT (Fin 3) ℤ}
    (hg : g ∈ Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut} : Set (EUT (Fin 3) ℤ))) :
    eutVal g 1 1 = 1 :=
  (show Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut} : Set (EUT (Fin 3) ℤ)) ≤
      eutThreeMidOneSubgroup from
    (Subgroup.closure_le _).mpr (by rintro x (rfl | rfl | rfl | rfl) <;> simp)) hg
theorem diagMid_eut_notMem_closure_rho_eut :
    diagMid_eut ∉
      Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut} : Set (EUT (Fin 3) ℤ)) := by
  intro h
  have h1 := mid_diag_eq_one_of_mem_closure_rho_eut h
  simp at h1

theorem closure_rho_eut_ne_top :
    Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut} : Set (EUT (Fin 3) ℤ)) ≠ ⊤ :=
  fun htop ↦ diagMid_eut_notMem_closure_rho_eut (htop.symm ▸ Subgroup.mem_top diagMid_eut)
private def signToZMod2 (x : ℤ) : ZMod 2 := if x = 1 then 0 else 1
private lemma signToZMod2_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    signToZMod2 (x * y) = signToZMod2 x + signToZMod2 y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Explicit surjective homomorphism $\mathrm{EUT}_3(\mathbb{Z}) \twoheadrightarrow
(\mathbb{Z}/2\mathbb{Z})^5$ recording the diagonal signs and $(0, 1), (1, 2)$ entries mod $2$. -/
def eutThreeAbelianizationQuot : EUT (Fin 3) ℤ →* (Fin 5 → Multiplicative (ZMod 2)) where
  toFun g :=
    ![Multiplicative.ofAdd (signToZMod2 (eutVal g 0 0)),
      Multiplicative.ofAdd (signToZMod2 (eutVal g 1 1)),
      Multiplicative.ofAdd (signToZMod2 (eutVal g 2 2)),
      Multiplicative.ofAdd ((eutVal g 0 1 : ZMod 2)),
      Multiplicative.ofAdd ((eutVal g 1 2 : ZMod 2))]
  map_one' := by ext k; fin_cases k <;> simp [signToZMod2]
  map_mul' a b := by
    have hdiag : ∀ i : Fin 3, eutVal (a * b) i i = eutVal a i i * eutVal b i i := fun i ↦ by
      rw [eutVal_mul]
      exact Matrix.mul_apply_diag_of_isUpperTriangular (eutVal_upper a) (eutVal_upper b) i
    have h01 : eutVal (a * b) 0 1 =
        eutVal a 0 0 * eutVal b 0 1 + eutVal a 0 1 * eutVal b 1 1 := by
      have hb21 : eutVal b 2 1 = 0 := eutVal_upper b (by decide : (1 : Fin 3) < 2)
      rw [eutVal_mul, Matrix.mul_apply, Fin.sum_univ_three, hb21, mul_zero, add_zero]
    have h12 : eutVal (a * b) 1 2 =
        eutVal a 1 1 * eutVal b 1 2 + eutVal a 1 2 * eutVal b 2 2 := by
      have ha10 : eutVal a 1 0 = 0 := eutVal_upper a (by decide : (0 : Fin 3) < 1)
      rw [eutVal_mul, Matrix.mul_apply, Fin.sum_univ_three, ha10, zero_mul, zero_add]
    have hpm : ∀ x : ℤ, x = 1 ∨ x = -1 → (x : ZMod 2) = 1 := by rintro x (rfl | rfl) <;> decide
    ext k; fin_cases k
    · change Multiplicative.ofAdd (signToZMod2 (eutVal (a * b) 0 0)) =
        Multiplicative.ofAdd (signToZMod2 (eutVal a 0 0)) *
          Multiplicative.ofAdd (signToZMod2 (eutVal b 0 0))
      rw [← ofAdd_add, hdiag 0, signToZMod2_mul (eutVal_diag a 0) (eutVal_diag b 0)]
    · change Multiplicative.ofAdd (signToZMod2 (eutVal (a * b) 1 1)) =
        Multiplicative.ofAdd (signToZMod2 (eutVal a 1 1)) *
          Multiplicative.ofAdd (signToZMod2 (eutVal b 1 1))
      rw [← ofAdd_add, hdiag 1, signToZMod2_mul (eutVal_diag a 1) (eutVal_diag b 1)]
    · change Multiplicative.ofAdd (signToZMod2 (eutVal (a * b) 2 2)) =
        Multiplicative.ofAdd (signToZMod2 (eutVal a 2 2)) *
          Multiplicative.ofAdd (signToZMod2 (eutVal b 2 2))
      rw [← ofAdd_add, hdiag 2, signToZMod2_mul (eutVal_diag a 2) (eutVal_diag b 2)]
    · change Multiplicative.ofAdd ((eutVal (a * b) 0 1 : ZMod 2)) =
        Multiplicative.ofAdd ((eutVal a 0 1 : ZMod 2)) *
          Multiplicative.ofAdd ((eutVal b 0 1 : ZMod 2))
      rw [← ofAdd_add, h01]; push_cast
      rw [hpm _ (eutVal_diag a 0), hpm _ (eutVal_diag b 1), one_mul, mul_one, add_comm]
    · change Multiplicative.ofAdd ((eutVal (a * b) 1 2 : ZMod 2)) =
        Multiplicative.ofAdd ((eutVal a 1 2 : ZMod 2)) *
          Multiplicative.ofAdd ((eutVal b 1 2 : ZMod 2))
      rw [← ofAdd_add, h12]; push_cast
      rw [hpm _ (eutVal_diag a 1), hpm _ (eutVal_diag b 2), one_mul, mul_one, add_comm]
theorem eutThreeAbelianizationQuot_surjective :
    Function.Surjective eutThreeAbelianizationQuot := by
  intro v
  let d : Fin 3 → ℤ := fun i ↦ if Multiplicative.toAdd (v i.castSucc.castSucc) = 0 then 1 else -1
  let x : ℤ := if Multiplicative.toAdd (v 3) = 0 then 0 else 1
  let y : ℤ := if Multiplicative.toAdd (v 4) = 0 then 0 else 1
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![d 0, x, 0], ![0, d 1, y], ![0, 0, d 2]]
  have hU : M.IsUpperTriangular := isUpperTriangular_fin3 M rfl rfl rfl
  have hD : ∀ i : Fin 3, M i i = 1 ∨ M i i = -1 := fun i ↦ by
    fin_cases i <;> change d _ = 1 ∨ d _ = -1 <;> dsimp only [d] <;> split_ifs <;> simp
  refine ⟨mkEUT3 M hU hD, ?_⟩
  have hval := eutVal_mkEUT3 M hU hD
  have hbit : ∀ r : Multiplicative (ZMod 2),
      Multiplicative.ofAdd (signToZMod2 (if Multiplicative.toAdd r = 0 then 1 else -1)) = r := by
    intro r; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective r; fin_cases a <;> decide
  have hxy : ∀ r : Multiplicative (ZMod 2),
      Multiplicative.ofAdd (Int.cast (if Multiplicative.toAdd r = 0 then (0 : ℤ) else 1)) = r := by
    intro r; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective r; fin_cases a <;> decide
  ext k; fin_cases k
  · change Multiplicative.ofAdd (signToZMod2 (eutVal (mkEUT3 M hU hD) 0 0)) = v 0
    rw [hval]; exact hbit (v 0)
  · change Multiplicative.ofAdd (signToZMod2 (eutVal (mkEUT3 M hU hD) 1 1)) = v 1
    rw [hval]; exact hbit (v 1)
  · change Multiplicative.ofAdd (signToZMod2 (eutVal (mkEUT3 M hU hD) 2 2)) = v 2
    rw [hval]; exact hbit (v 2)
  · change Multiplicative.ofAdd ((eutVal (mkEUT3 M hU hD) 0 1 : ZMod 2)) = v 3
    rw [hval]; exact hxy (v 3)
  · change Multiplicative.ofAdd ((eutVal (mkEUT3 M hU hD) 1 2 : ZMod 2)) = v 4
    rw [hval]; exact hxy (v 4)

/-- **Erratum Counterexample 2 (stronger obstruction)**: no 4 elements of
$\mathrm{EUT}_3(\mathbb{Z})$ can generate $\mathrm{EUT}_3(\mathbb{Z})$, because it surjects onto
$(\mathbb{Z}/2\mathbb{Z})^5$ of order $32$. -/
theorem not_closure_four_eq_top_eutThreeInt (g₀ g₁ g₂ g₃ : EUT (Fin 3) ℤ) :
    Subgroup.closure ({g₀, g₁, g₂, g₃} : Set (EUT (Fin 3) ℤ)) ≠ ⊤ := by
  intro htop
  let q := eutThreeAbelianizationQuot
  have hrange : Subgroup.closure ({q g₀, q g₁, q g₂, q g₃} :
      Set (Fin 5 → Multiplicative (ZMod 2))) = ⊤ := by
    have hmap := MonoidHom.map_closure q ({g₀, g₁, g₂, g₃} : Set (EUT (Fin 3) ℤ))
    rw [htop, Subgroup.map_top, MonoidHom.range_eq_top.mpr eutThreeAbelianizationQuot_surjective]
      at hmap
    simpa [Set.image_insert_eq] using hmap.symm
  let f2 (x : Fin 5 → Multiplicative (ZMod 2)) (u : ZMod 2) : Fin 5 → Multiplicative (ZMod 2) :=
    if u = 0 then 1 else x
  let Φ (c : Fin 4 → ZMod 2) : Fin 5 → Multiplicative (ZMod 2) :=
    f2 (q g₀) (c 0) * f2 (q g₁) (c 1) * f2 (q g₂) (c 2) * f2 (q g₃) (c 3)
  have hsq : ∀ x : Fin 5 → Multiplicative (ZMod 2), x * x = 1 := fun x ↦ by
    ext k; obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (x k)
    rw [Pi.mul_apply, Pi.one_apply, ← ha, ← ofAdd_add]; fin_cases a <;> decide
  have hZ2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hpow2 : ∀ (x : Fin 5 → Multiplicative (ZMod 2)) (u v : ZMod 2),
      f2 x (u + v) = f2 x u * f2 x v := fun x u v ↦ by
    rcases hZ2 u with rfl | rfl <;> rcases hZ2 v with rfl | rfl <;> simp [f2, h11, hsq x]
  have hsurj : Function.Surjective Φ := by
    intro y
    have hy : y ∈ Subgroup.closure ({q g₀, q g₁, q g₂, q g₃} :
        Set (Fin 5 → Multiplicative (ZMod 2))) := by rw [hrange]; trivial
    refine Subgroup.closure_induction (p := fun z _ ↦ ∃ c : Fin 4 → ZMod 2, Φ c = z)
      ?_ ?_ ?_ ?_ hy
    · rintro z (rfl | rfl | rfl | rfl)
      · exact ⟨![1, 0, 0, 0], by simp [Φ, f2]⟩
      · exact ⟨![0, 1, 0, 0], by simp [Φ, f2]⟩
      · exact ⟨![0, 0, 1, 0], by simp [Φ, f2]⟩
      · exact ⟨![0, 0, 0, 1], by simp [Φ, f2]⟩
    · exact ⟨0, by simp [Φ, f2]⟩
    · rintro _ _ _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      refine ⟨c + d, ?_⟩
      simp only [Φ, Pi.add_apply, hpow2]; ac_rfl
    · rintro _ _ ⟨c, rfl⟩
      exact ⟨c, (inv_eq_of_mul_eq_one_right (hsq (Φ c))).symm⟩
  have hle := Fintype.card_le_of_surjective Φ hsurj
  have hcard5 : Fintype.card (Fin 5 → Multiplicative (ZMod 2)) = 32 := by simp [Fintype.card_pi]
  have hcard4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp [Fintype.card_pi]
  omega

/-- In particular, $\mathrm{EUT}_3(\mathbb{Z})$ is not an SGGI group of rank 4. -/
theorem not_isSGGIGroup_eutThreeInt_four : ¬ IsSGGIGroup (EUT (Fin 3) ℤ) 4 := by
  rw [isSGGIGroup_iff]; rintro ⟨ρ, hρ⟩
  have hrange : Set.range ρ = ({ρ 0, ρ 1, ρ 2, ρ 3} : Set (EUT (Fin 3) ℤ)) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  exact not_closure_four_eq_top_eutThreeInt (ρ 0) (ρ 1) (ρ 2) (ρ 3)
    (hrange ▸ (isSGGITuple_iff.mp hρ).2.1)
private noncomputable def eutUT (a b c : ℤ) : EUT (Fin 3) ℤ :=
  mkEUT3 (Matrix.of ![![1, a, c], ![0, 1, b], ![0, 0, 1]])
    (isUpperTriangular_fin3 _ rfl rfl rfl) (fun i ↦ by fin_cases i <;> exact Or.inl rfl)
private lemma eutVal_eutUT (a b c : ℤ) :
    eutVal (eutUT a b c) = Matrix.of ![![1, a, c], ![0, 1, b], ![0, 0, 1]] :=
  eutVal_mkEUT3 _ _ _
private lemma eutUT_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    eutUT a₁ b₁ c₁ * eutUT a₂ b₂ c₂ = eutUT (a₁ + a₂) (b₁ + b₂) (c₁ + a₁ * b₂ + c₂) := by
  apply eut3_ext
  rw [eutVal_mul, eutVal_eutUT, eutVal_eutUT, eutVal_eutUT]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
private lemma eutUT_zero : eutUT 0 0 0 = 1 := by
  apply eut3_ext; rw [eutVal_eutUT, eutVal_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma eutUT_zpow_add {f : ℤ → EUT (Fin 3) ℤ} (hf0 : f 0 = 1)
    (hadd : ∀ u v : ℤ, f u * f v = f (u + v)) (m : ℤ) : (f 1) ^ m = f m := by
  have hpow : ∀ n : ℕ, (f 1) ^ n = f n := fun n ↦ by
    induction n with
    | zero => simpa using hf0.symm
    | succ n ih => rw [pow_succ, ih, hadd, Nat.cast_succ]
  cases m with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    rw [zpow_negSucc, hpow (n + 1)]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hadd]; convert hf0 using 1; congr 1; omega
private lemma eutUT_a_zpow (m : ℤ) : (eutUT 1 0 0) ^ m = eutUT m 0 0 :=
  eutUT_zpow_add (f := fun a ↦ eutUT a 0 0) eutUT_zero (fun u v ↦ by rw [eutUT_mul]; simp) m
private lemma eutUT_b_zpow (m : ℤ) : (eutUT 0 1 0) ^ m = eutUT 0 m 0 :=
  eutUT_zpow_add (f := fun b ↦ eutUT 0 b 0) eutUT_zero (fun u v ↦ by rw [eutUT_mul]; simp) m
private lemma eutUT_c_zpow (m : ℤ) : (eutUT 0 0 1) ^ m = eutUT 0 0 m :=
  eutUT_zpow_add (f := fun c ↦ eutUT 0 0 c) eutUT_zero (fun u v ↦ by rw [eutUT_mul]; simp) m

/-- **Sharp Repair 1 for $\mathrm{EUT}_3(\mathbb{Z})$**: $\{\rho_0, \rho_1, \rho_2, \rho_3\}$
generates the exact index-2 subgroup `eutThreeMidOneSubgroup` ($g_{11} = 1$). -/
theorem closure_rho_eut_eq_midOneSubgroup :
    Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut} : Set (EUT (Fin 3) ℤ)) =
      eutThreeMidOneSubgroup := by
  let H := Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut} : Set (EUT (Fin 3) ℤ))
  refine le_antisymm (fun g hg ↦ mid_diag_eq_one_of_mem_closure_rho_eut hg) fun g hg ↦ ?_
  have h0 : rho0_eut ∈ H := Subgroup.subset_closure (by simp)
  have h1 : rho1_eut ∈ H := Subgroup.subset_closure (by simp)
  have h2 : rho2_eut ∈ H := Subgroup.subset_closure (by simp)
  have h3 : rho3_eut ∈ H := Subgroup.subset_closure (by simp)
  have ht01 : eutUT 1 0 0 ∈ H := by
    have heq : rho1_eut * rho0_eut = eutUT 1 0 0 :=
      eut3_ext (by rw [eutVal_mul, eutVal_rho1_eut, eutVal_rho0_eut, eutVal_eutUT]; decide)
    rw [← heq]; exact mul_mem h1 h0
  have ht12 : eutUT 0 1 0 ∈ H := by
    have heq : rho3_eut * rho2_eut = eutUT 0 1 0 :=
      eut3_ext (by rw [eutVal_mul, eutVal_rho3_eut, eutVal_rho2_eut, eutVal_eutUT]; decide)
    rw [← heq]; exact mul_mem h3 h2
  have ht02 : eutUT 0 0 1 ∈ H := by
    have hi1 : (eutUT 1 0 0)⁻¹ = eutUT (-1) 0 0 := by simpa using eutUT_a_zpow (-1)
    have hi2 : (eutUT 0 1 0)⁻¹ = eutUT 0 (-1) 0 := by simpa using eutUT_b_zpow (-1)
    have hcomm : eutUT 1 0 0 * eutUT 0 1 0 * (eutUT 1 0 0)⁻¹ * (eutUT 0 1 0)⁻¹ = eutUT 0 0 1 := by
      rw [hi1, hi2, eutUT_mul, eutUT_mul, eutUT_mul]; norm_num
    rw [← hcomm]
    exact mul_mem (mul_mem (mul_mem ht01 ht12) (inv_mem ht01)) (inv_mem ht12)
  let D0 : EUT (Fin 3) ℤ := if eutVal g 0 0 = 1 then 1 else rho0_eut
  let D2 : EUT (Fin 3) ℤ := if eutVal g 2 2 = 1 then 1 else rho3_eut
  have hD0 : D0 ∈ H := by dsimp only [D0]; split_ifs <;> [exact one_mem H; exact h0]
  have hD2 : D2 ∈ H := by dsimp only [D2]; split_ifs <;> [exact one_mem H; exact h3]
  let u : EUT (Fin 3) ℤ := D0 * g * D2
  have hD0_val : eutVal D0 = Matrix.diagonal ![eutVal g 0 0, 1, 1] := by
    rcases eutVal_diag g 0 with h00 | h00
    · simp only [D0, h00, ↓reduceIte, eutVal_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hD0_eq : D0 = rho0_eut := by
        dsimp only [D0]; rw [h00, ite_eq_right_iff]; intro h; cases h
      rw [hD0_eq, eutVal_rho0_eut, h00]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD2_val : eutVal D2 = Matrix.diagonal ![1, 1, eutVal g 2 2] := by
    rcases eutVal_diag g 2 with h22 | h22
    · simp only [D2, h22, ↓reduceIte, eutVal_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · have hD2_eq : D2 = rho3_eut := by
        dsimp only [D2]; rw [h22, ite_eq_right_iff]; intro h; cases h
      rw [hD2_eq, eutVal_rho3_eut, h22]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hu00 : eutVal u 0 0 = 1 := by
    simp only [u, eutVal_mul, hD0_val, hD2_val, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.cons_val_zero]
    rcases eutVal_diag g 0 with h00 | h00 <;> simp [h00]
  have hu11 : eutVal u 1 1 = 1 := by
    simpa [u, eutVal_mul, hD0_val, hD2_val, Matrix.diagonal_mul, Matrix.mul_diagonal] using hg
  have hu22 : eutVal u 2 2 = 1 := by
    simp only [u, eutVal_mul, hD0_val, hD2_val, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons]
    rcases eutVal_diag g 2 with h22 | h22 <;> simp [h22]
  have hu_eq :
      u = eutUT 0 0 (eutVal u 0 2) * eutUT 0 (eutVal u 1 2) 0 * eutUT (eutVal u 0 1) 0 0 := by
    rw [eutUT_mul, eutUT_mul]; apply eut3_ext; rw [eutVal_eutUT]
    have hu10 : eutVal u 1 0 = 0 := eutVal_upper u (by decide : (0 : Fin 3) < 1)
    have hu20 : eutVal u 2 0 = 0 := eutVal_upper u (by decide : (0 : Fin 3) < 2)
    have hu21 : eutVal u 2 1 = 0 := eutVal_upper u (by decide : (1 : Fin 3) < 2)
    ext i j; fin_cases i <;> fin_cases j <;> simp [hu00, hu11, hu22, hu10, hu20, hu21]
  have hu_mem : u ∈ H := by
    rw [hu_eq, ← eutUT_c_zpow, ← eutUT_b_zpow, ← eutUT_a_zpow]
    exact mul_mem (mul_mem (zpow_mem ht02 _) (zpow_mem ht12 _)) (zpow_mem ht01 _)
  rw [show g = D0⁻¹ * u * D2⁻¹ by simp [u, mul_assoc]]
  exact mul_mem (mul_mem (inv_mem hD0) hu_mem) (inv_mem hD2)

/-- The index-2 subgroup `eutThreeMidOneSubgroup` of $\mathrm{EUT}_3(\mathbb{Z})$ is an SGGI
group of rank 4 generated by $(\rho_0, \rho_1, \rho_2, \rho_3)$. -/
theorem isSGGIGroup_eutThreeMidOne : IsSGGIGroup eutThreeMidOneSubgroup 4 := by
  let ρ : Fin 4 → eutThreeMidOneSubgroup :=
    ![⟨rho0_eut, by simp⟩, ⟨rho1_eut, by simp⟩, ⟨rho2_eut, by simp⟩, ⟨rho3_eut, by simp⟩]
  have invSub : ∀ {g : eutThreeMidOneSubgroup},
      Group.IsInvolution (g : EUT (Fin 3) ℤ) → Group.IsInvolution g := fun hg ↦
    Group.isInvolution_iff.mpr
      ⟨Subtype.ext hg.sq_eq_one, fun h ↦ hg.ne_one (congrArg Subtype.val h)⟩
  rw [isSGGIGroup_iff]
  refine ⟨ρ, isSGGITuple_iff.mpr ⟨fun i ↦ by fin_cases i <;> exact invSub (by
      first | exact isInvolution_rho0_eut | exact isInvolution_rho1_eut |
        exact isInvolution_rho2_eut | exact isInvolution_rho3_eut), ?_, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact Subtype.ext commute_rho0_rho2_eut
      · exact Subtype.ext commute_rho0_rho3_eut
      · exact Subtype.ext commute_rho1_rho3_eut
      · exact Subtype.ext commute_rho0_rho2_eut.symm
      · exact Subtype.ext commute_rho0_rho3_eut.symm
      · exact Subtype.ext commute_rho1_rho3_eut.symm⟩⟩
  rw [eq_top_iff]; intro x _
  have hx : (x : EUT (Fin 3) ℤ) ∈
      Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut} : Set (EUT (Fin 3) ℤ)) := by
    rw [closure_rho_eut_eq_midOneSubgroup]; exact x.2
  have hsub : Subgroup.closure
      ({rho0_eut, rho1_eut, rho2_eut, rho3_eut} : Set (EUT (Fin 3) ℤ)) ≤
      (Subgroup.closure (Set.range ρ)).map eutThreeMidOneSubgroup.subtype :=
    (Subgroup.closure_le _).mpr (by
      rintro y (rfl | rfl | rfl | rfl)
      · exact ⟨ρ 0, Subgroup.subset_closure ⟨0, rfl⟩, rfl⟩
      · exact ⟨ρ 1, Subgroup.subset_closure ⟨1, rfl⟩, rfl⟩
      · exact ⟨ρ 2, Subgroup.subset_closure ⟨2, rfl⟩, rfl⟩
      · exact ⟨ρ 3, Subgroup.subset_closure ⟨3, rfl⟩, rfl⟩)
  rcases hsub hx with ⟨y, hy, hyx⟩
  rwa [← Subtype.ext hyx]

/-- **Sharp Repair 2 for $\mathrm{EUT}_3(\mathbb{Z})$**: adjoining $\mathrm{diag}(1, -1, 1)$ gives
a minimal 5-involution generating set of $\mathrm{EUT}_3(\mathbb{Z})$. -/
theorem closure_five_involutions_eutThreeInt_eq_top :
    Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut, diagMid_eut} :
      Set (EUT (Fin 3) ℤ)) = ⊤ := by
  let H := Subgroup.closure ({rho0_eut, rho1_eut, rho2_eut, rho3_eut, diagMid_eut} :
    Set (EUT (Fin 3) ℤ))
  have hmid_le : eutThreeMidOneSubgroup ≤ H := by
    rw [← closure_rho_eut_eq_midOneSubgroup]
    exact Subgroup.closure_mono (by rintro x (rfl | rfl | rfl | rfl) <;> simp)
  have hdm : diagMid_eut ∈ H := Subgroup.subset_closure (by simp)
  rw [eq_top_iff]; intro g _
  rcases eutVal_diag g 1 with h11 | h11
  · exact hmid_le h11
  · have hprod : diagMid_eut * g ∈ eutThreeMidOneSubgroup := by
      change eutVal (diagMid_eut * g) 1 1 = 1
      rw [eutVal_mul,
        Matrix.mul_apply_diag_of_isUpperTriangular (eutVal_upper diagMid_eut) (eutVal_upper g) 1,
        eutVal_diagMid_eut]
      simp [h11]
    simpa using mul_mem (inv_mem hdm) (hmid_le hprod)

end EUTThree

/-! ### 5. Subsection 4.2: `ESL_3(𝔽_2)` and `ESL_3(𝔽_3)` Triples & Involution Counts -/

section Subsec42

private lemma isInv_mk {p : ℕ} {M : Matrix (Fin 3) (Fin 3) (ZMod p)} {hdet}
    (h1 : M ≠ 1) (h2 : M * M = 1) : Group.IsInvolution (mkESL M hdet) :=
  isInvolution_of_eslVal (by rwa [eslVal_mkESL]) (by rwa [eslVal_mkESL])

/-- First involution $I_{11}$ of triple 1 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I11_F2 : ESL (Fin 3) (ZMod 2) :=
  mkESL (Matrix.of ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]]) (Or.inl (by decide))
/-- Second involution $I_{12}$ of triple 1 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I12_F2 : ESL (Fin 3) (ZMod 2) :=
  mkESL (Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]) (Or.inl (by decide))
/-- Third involution $I_{13}$ of triple 1 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I13_F2 : ESL (Fin 3) (ZMod 2) :=
  mkESL (Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 1, 1]]) (Or.inl (by decide))

/-- First involution $I_{21}$ of triple 2 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I21_F2 : ESL (Fin 3) (ZMod 2) :=
  mkESL (Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]) (Or.inl (by decide))
/-- Second involution $I_{22}$ of triple 2 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I22_F2 : ESL (Fin 3) (ZMod 2) :=
  mkESL (Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 1]]) (Or.inl (by decide))
/-- Third involution $I_{23}$ of triple 2 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I23_F2 : ESL (Fin 3) (ZMod 2) :=
  mkESL (Matrix.of ![![1, 1, 1], ![0, 0, 1], ![0, 1, 0]]) (Or.inl (by decide))

/-- First involution $I_{31}$ of triple 3 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I31_F2 : ESL (Fin 3) (ZMod 2) :=
  mkESL (Matrix.of ![![1, 0, 0], ![1, 1, 1], ![0, 0, 1]]) (Or.inl (by decide))
/-- Second involution $I_{32} = I_{22}$ of triple 3 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I32_F2 : ESL (Fin 3) (ZMod 2) := I22_F2
/-- Third involution $I_{33} = I_{23}$ of triple 3 for $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
noncomputable def I33_F2 : ESL (Fin 3) (ZMod 2) := I23_F2
theorem isInvolution_triple1_F2 :
    Group.IsInvolution I11_F2 ∧ Group.IsInvolution I12_F2 ∧ Group.IsInvolution I13_F2 :=
  ⟨isInv_mk (by decide) (by decide), isInv_mk (by decide) (by decide),
    isInv_mk (by decide) (by decide)⟩
theorem isInvolution_triple2_F2 :
    Group.IsInvolution I21_F2 ∧ Group.IsInvolution I22_F2 ∧ Group.IsInvolution I23_F2 :=
  ⟨isInv_mk (by decide) (by decide), isInv_mk (by decide) (by decide),
    isInv_mk (by decide) (by decide)⟩
theorem isInvolution_triple3_F2 :
    Group.IsInvolution I31_F2 ∧ Group.IsInvolution I32_F2 ∧ Group.IsInvolution I33_F2 :=
  ⟨isInv_mk (by decide) (by decide), isInvolution_triple2_F2.2.1, isInvolution_triple2_F2.2.2⟩

/-- First involutive triple generates $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
theorem closure_triple1_F2_eq_top :
    Subgroup.closure ({I11_F2, I12_F2, I13_F2} : Set (ESL (Fin 3) (ZMod 2))) = ⊤ := by
  let H := Subgroup.closure ({I11_F2, I12_F2, I13_F2} : Set (ESL (Fin 3) (ZMod 2)))
  have ha : I11_F2 ∈ H := Subgroup.subset_closure (by simp)
  have hb : I12_F2 ∈ H := Subgroup.subset_closure (by simp)
  have hc : I13_F2 ∈ H := Subgroup.subset_closure (by simp)
  have ht12 : eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) ∈ H := by
    have h : I11_F2 = eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) :=
      esl_ext (by
        rw [I11_F2, eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rwa [← h]
  have ht20 : eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : ZMod 2) ∈ H := by
    have h : I11_F2 * I12_F2 * I11_F2 =
        eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : ZMod 2) :=
      esl_ext (by
        simp only [eslVal_mul, I11_F2, I12_F2, eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rw [← h]; exact mul_mem (mul_mem ha hb) ha
  have ht01 : eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 2) ∈ H := by
    have h : I11_F2 * I12_F2 * I11_F2 * I13_F2 * I11_F2 * I12_F2 * I11_F2 =
        eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 2) :=
      esl_ext (by
        simp only [eslVal_mul, I11_F2, I12_F2, I13_F2, eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rw [← h]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem ha hb) ha) hc) ha) hb) ha
  rw [eq_top_iff, ← slSubgroupESL_zmod_two_eq_top]
  exact slSubgroupESL_le_of_all_eslTransvection_zmod
    (all_eslTransvection_fin3_of_cycle ht01 ht12 ht20)

/-- Second involutive triple generates $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
theorem closure_triple2_F2_eq_top :
    Subgroup.closure ({I21_F2, I22_F2, I23_F2} : Set (ESL (Fin 3) (ZMod 2))) = ⊤ := by
  let H := Subgroup.closure ({I21_F2, I22_F2, I23_F2} : Set (ESL (Fin 3) (ZMod 2)))
  have ha : I21_F2 ∈ H := Subgroup.subset_closure (by simp)
  have hb : I22_F2 ∈ H := Subgroup.subset_closure (by simp)
  have hc : I23_F2 ∈ H := Subgroup.subset_closure (by simp)
  have ht01 : eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 2) ∈ H := by
    have h : I23_F2 * I21_F2 * I22_F2 * I21_F2 * I23_F2 =
        eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 2) :=
      esl_ext (by
        simp only [eslVal_mul, I21_F2, I22_F2, I23_F2, eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rw [← h]; exact mul_mem (mul_mem (mul_mem (mul_mem hc ha) hb) ha) hc
  have ht12 : eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) ∈ H := by
    have h : I21_F2 * I22_F2 * I21_F2 * I22_F2 =
        eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) :=
      esl_ext (by
        simp only [eslVal_mul, I21_F2, I22_F2, eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rw [← h]; exact mul_mem (mul_mem (mul_mem ha hb) ha) hb
  have ht10 : eslTransvection (by decide : (1 : Fin 3) ≠ 0) (1 : ZMod 2) ∈ H := by
    have h : I21_F2 = eslTransvection (by decide : (1 : Fin 3) ≠ 0) (1 : ZMod 2) :=
      esl_ext (by
        rw [I21_F2, eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rwa [← h]
  have ht21 : eslTransvection (by decide : (2 : Fin 3) ≠ 1) (1 : ZMod 2) ∈ H := by
    have h : I22_F2 * I23_F2 * I22_F2 =
        eslTransvection (by decide : (2 : Fin 3) ≠ 1) (1 : ZMod 2) :=
      esl_ext (by
        simp only [eslVal_mul, I22_F2, I23_F2, eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rw [← h]; exact mul_mem (mul_mem hb hc) hb
  have ht20 := eslTransvection_step_fin3 (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide)
    ht21 ht10
  rw [eq_top_iff, ← slSubgroupESL_zmod_two_eq_top]
  exact slSubgroupESL_le_of_all_eslTransvection_zmod
    (all_eslTransvection_fin3_of_cycle ht01 ht12 ht20)

/-- Third involutive triple generates $\mathrm{ESL}_3(\mathbb{F}_2)$. -/
theorem closure_triple3_F2_eq_top :
    Subgroup.closure ({I31_F2, I32_F2, I33_F2} : Set (ESL (Fin 3) (ZMod 2))) = ⊤ := by
  let H := Subgroup.closure ({I31_F2, I32_F2, I33_F2} : Set (ESL (Fin 3) (ZMod 2)))
  have ha : I31_F2 ∈ H := Subgroup.subset_closure (by simp)
  have hb : I32_F2 ∈ H := Subgroup.subset_closure (by simp)
  have hc : I33_F2 ∈ H := Subgroup.subset_closure (by simp)
  have ht01 : eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 2) ∈ H := by
    have h : I33_F2 * I31_F2 * I32_F2 * I31_F2 * I33_F2 =
        eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 2) :=
      esl_ext (by
        simp only [eslVal_mul, I31_F2, I32_F2, I33_F2, I22_F2, I23_F2,
          eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rw [← h]; exact mul_mem (mul_mem (mul_mem (mul_mem hc ha) hb) ha) hc
  have ht12 : eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) ∈ H := by
    have h : I31_F2 * I32_F2 * I31_F2 * I32_F2 =
        eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 2) :=
      esl_ext (by
        simp only [eslVal_mul, I31_F2, I32_F2, I22_F2, eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rw [← h]; exact mul_mem (mul_mem (mul_mem ha hb) ha) hb
  have ht20 : eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : ZMod 2) ∈ H := by
    have h : I32_F2 * I31_F2 * I33_F2 * I31_F2 * I33_F2 * I32_F2 =
        eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : ZMod 2) :=
      esl_ext (by
        simp only [eslVal_mul, I31_F2, I32_F2, I33_F2, I22_F2, I23_F2,
          eslVal_mkESL, eslVal_eslTransvection]
        ext i j; fin_cases i <;> fin_cases j <;> decide)
    rw [← h]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hb ha) hc) ha) hc) hb
  rw [eq_top_iff, ← slSubgroupESL_zmod_two_eq_top]
  exact slSubgroupESL_le_of_all_eslTransvection_zmod
    (all_eslTransvection_fin3_of_cycle ht01 ht12 ht20)

/-- **Erratum Counterexample for $\mathrm{SL}_3(\mathbb{F}_2)$ involution count**: there are
exactly $21$ involutions in $\mathrm{SL}_3(\mathbb{F}_2)$ (and $\binom{21}{3} = 1330$ unordered
triples), refuting the paper's claim of $117$ involutions and $48{,}672$ triples. -/
theorem card_involutions_slThreeZModTwo :
    Nat.card {g : SpecialLinearGroup (Fin 3) (ZMod 2) // Group.IsInvolution g} = 21 := by
  let S : Finset (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
    Finset.univ.filter fun M ↦ M.det = 1 ∧ M ≠ 1 ∧ M * M = 1
  have hS : S.card = 21 := by decide
  let e : {g : SpecialLinearGroup (Fin 3) (ZMod 2) // Group.IsInvolution g} ≃ S :=
    { toFun := fun g ↦
        ⟨(g.1 : Matrix (Fin 3) (Fin 3) (ZMod 2)), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨g.1.2, fun h1 ↦ g.2.ne_one (Subtype.ext h1),
            by simpa [sq] using congrArg Subtype.val g.2.sq_eq_one⟩⟩
      invFun := fun M ↦
        let g : SpecialLinearGroup (Fin 3) (ZMod 2) := ⟨M.1, (Finset.mem_filter.mp M.2).2.1⟩
        ⟨g, Group.isInvolution_iff.mpr
          ⟨by rw [sq]; exact Subtype.ext (Finset.mem_filter.mp M.2).2.2.2,
           fun h ↦ (Finset.mem_filter.mp M.2).2.2.1 (congrArg Subtype.val h)⟩⟩
      left_inv := fun g ↦ by ext; rfl
      right_inv := fun M ↦ by ext; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hS]
theorem choose_involutions_slThreeZModTwo :
    Nat.choose (Nat.card {g : SpecialLinearGroup (Fin 3) (ZMod 2) // Group.IsInvolution g}) 3 =
      1330 := by
  rw [card_involutions_slThreeZModTwo]; decide

/-- First matrix $I_{31}$ printed in Subsection 4.2 for $\mathrm{ESL}_3(\mathbb{F}_3)$. -/
noncomputable def I31_F3 : ESL (Fin 3) (ZMod 3) :=
  mkESL (Matrix.of ![![2, 0, 0], ![0, 2, 0], ![2, 2, 2]]) (Or.inr (by decide))
/-- Second matrix $I_{32}$ printed in Subsection 4.2 for $\mathrm{ESL}_3(\mathbb{F}_3)$. -/
noncomputable def I32_F3 : ESL (Fin 3) (ZMod 3) :=
  mkESL (Matrix.of ![![2, 0, 2], ![0, 2, 0], ![0, 0, 2]]) (Or.inr (by decide))
/-- Third matrix $I_{33}$ printed in Subsection 4.2 for $\mathrm{ESL}_3(\mathbb{F}_3)$. -/
noncomputable def I33_F3 : ESL (Fin 3) (ZMod 3) :=
  mkESL (Matrix.of ![![2, 2, 2], ![0, 0, 2], ![0, 2, 0]]) (Or.inl (by decide))

/-- **Erratum Counterexample for $\mathrm{ESL}_3(\mathbb{F}_3)$**: none of the three matrices
printed in Subsection 4.2 for $\mathrm{ESL}_3(\mathbb{F}_3)$ is an involution. -/
private lemma not_isInvolution_of_sq_ne {g : ESL (Fin 3) (ZMod 3)}
    (h : eslVal g * eslVal g ≠ 1) : ¬ Group.IsInvolution g := fun hg ↦ h (by
  have := congrArg eslVal hg.sq_eq_one; rwa [eslVal_pow, sq, eslVal_one] at this)
theorem not_isInvolution_I31_F3 : ¬ Group.IsInvolution I31_F3 :=
  not_isInvolution_of_sq_ne (by rw [I31_F3, eslVal_mkESL]; decide)
theorem not_isInvolution_I32_F3 : ¬ Group.IsInvolution I32_F3 :=
  not_isInvolution_of_sq_ne (by rw [I32_F3, eslVal_mkESL]; decide)
theorem not_isInvolution_I33_F3 : ¬ Group.IsInvolution I33_F3 :=
  not_isInvolution_of_sq_ne (by rw [I33_F3, eslVal_mkESL]; decide)

/-- First involution $I_{12}$ of a genuine 3-involution generating set of
$\mathrm{ESL}_3(\mathbb{F}_3)$. -/
noncomputable def I12_F3 : ESL (Fin 3) (ZMod 3) :=
  mkESL (Matrix.of ![![-1, 1, 0], ![0, 1, 0], ![0, 0, 1]]) (Or.inr (by decide))
/-- Second involution $-D_0$ of a genuine 3-involution generating set of
$\mathrm{ESL}_3(\mathbb{F}_3)$. -/
noncomputable def negD0_F3 : ESL (Fin 3) (ZMod 3) :=
  mkESL (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]) (Or.inr (by decide))
/-- Third involution $F_U$ of a genuine 3-involution generating set of
$\mathrm{ESL}_3(\mathbb{F}_3)$. -/
noncomputable def FU_F3 : ESL (Fin 3) (ZMod 3) :=
  mkESL (Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]) (Or.inr (by decide))
theorem isInvolution_I12_negD0_FU_F3 :
    Group.IsInvolution I12_F3 ∧ Group.IsInvolution negD0_F3 ∧ Group.IsInvolution FU_F3 :=
  ⟨isInv_mk (by decide) (by decide), isInv_mk (by decide) (by decide),
    isInv_mk (by decide) (by decide)⟩

/-- **Sharp Repair for Subsection 4.2 ($\mathrm{ESL}_3(\mathbb{F}_3)$)**: the three involutions
$I_{12}, -D_0, F_U$ generate all of $\mathrm{ESL}_3(\mathbb{F}_3)$. -/
theorem closure_I12_negD0_FU_F3_eq_top :
    Subgroup.closure ({I12_F3, negD0_F3, FU_F3} : Set (ESL (Fin 3) (ZMod 3))) = ⊤ := by
  let H := Subgroup.closure ({I12_F3, negD0_F3, FU_F3} : Set (ESL (Fin 3) (ZMod 3)))
  have ha : I12_F3 ∈ H := Subgroup.subset_closure (by simp)
  have hb : negD0_F3 ∈ H := Subgroup.subset_closure (by simp)
  have hc : FU_F3 ∈ H := Subgroup.subset_closure (by simp)
  let p : ESL (Fin 3) (ZMod 3) := negD0_F3 * FU_F3
  let q : ESL (Fin 3) (ZMod 3) := FU_F3 * negD0_F3
  have hp : p ∈ H := mul_mem hb hc
  have hq : q ∈ H := mul_mem hc hb
  let w : ESL (Fin 3) (ZMod 3) :=
    I12_F3 * negD0_F3 * I12_F3 * negD0_F3 * FU_F3 * negD0_F3 * I12_F3 * negD0_F3 * FU_F3 * I12_F3
  have hw : w ∈ H :=
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem ha hb) ha)
      hb) hc) hb) ha) hb) hc) ha
  have ht20 : eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : ZMod 3) ∈ H := by
    have heq : w = eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : ZMod 3) := by
      apply esl_ext
      simp only [w, eslVal_mul, I12_F3, negD0_F3, FU_F3, eslVal_mkESL, eslVal_eslTransvection]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rwa [← heq]
  have ht01 : eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 3) ∈ H := by
    have heq : p * eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : ZMod 3) * q =
        eslTransvection (by decide : (0 : Fin 3) ≠ 1) (1 : ZMod 3) := by
      apply esl_ext
      simp only [p, q, eslVal_mul, negD0_F3, FU_F3, eslVal_mkESL, eslVal_eslTransvection]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [← heq]; exact mul_mem (mul_mem hp ht20) hq
  have ht12 : eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 3) ∈ H := by
    have heq : q * eslTransvection (by decide : (2 : Fin 3) ≠ 0) (1 : ZMod 3) * p =
        eslTransvection (by decide : (1 : Fin 3) ≠ 2) (1 : ZMod 3) := by
      apply esl_ext
      simp only [p, q, eslVal_mul, negD0_F3, FU_F3, eslVal_mkESL, eslVal_eslTransvection]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [← heq]; exact mul_mem (mul_mem hq ht20) hp
  have hdet : (eslVal I12_F3).det = -1 := by rw [I12_F3, eslVal_mkESL]; decide
  exact closure_eq_top_of_slSubgroupESL_le_of_det_eq_neg_one
    (slSubgroupESL_le_of_all_eslTransvection_zmod
      (all_eslTransvection_fin3_of_cycle ht01 ht12 ht20))
    (by simp) hdet

end Subsec42

end Papers.arxiv_2608_12643
