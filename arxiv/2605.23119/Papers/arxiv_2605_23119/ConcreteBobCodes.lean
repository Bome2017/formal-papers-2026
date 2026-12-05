module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.CombinationEAQECC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Distance-3 Bob Stabilizer Codes and Combination Helpers

Shared distance-`3` (and distance-`≥ 3` criterion) parity-check stabilizer constructions for Bob's
codes, binary `GF(4)` symplectic EA-subspace builders, and faithful combination helpers for
`arXiv:2605.23119v1`.

## Main declarations

- `Papers.arxiv_2605_23119.symplecticCheckRow`,
  `Papers.arxiv_2605_23119.exists_stabilizer_ge_three_of_parityCheck`,
  `Papers.arxiv_2605_23119.exists_stabilizer_eq_three_of_parityCheck`: distance-`≥ 3` and
  exact distance-`3` criteria.
- `Papers.arxiv_2605_23119.exists_bob_5_1_3_binary`,
  `Papers.arxiv_2605_23119.exists_bob_8_3_3_binary`,
  `Papers.arxiv_2605_23119.exists_bob_8_2_3_binary`,
  `Papers.arxiv_2605_23119.exists_bob_10_4_3_binary`,
  `Papers.arxiv_2605_23119.exists_bob_11_5_3_binary`,
  `Papers.arxiv_2605_23119.exists_bob_12_6_3_binary`,
  `Papers.arxiv_2605_23119.exists_bob_14_8_3_binary`,
  `Papers.arxiv_2605_23119.exists_bob_16_10_3_binary`: eight binary `[[m, c, 3]]_2` Bob codes.
- `Papers.arxiv_2605_23119.exists_bob_6_2_3_ternary`,
  `Papers.arxiv_2605_23119.exists_bob_8_4_3_ternary`,
  `Papers.arxiv_2605_23119.exists_bob_10_6_3_ternary`: three ternary `[[m, c, 3]]_3` Bob codes.
- `Papers.arxiv_2605_23119.combine_with_bob_witness`,
  `Papers.arxiv_2605_23119.combine_symplecticSubspace_with_bob`,
  `Papers.arxiv_2605_23119.binaryDualXOfGF4`, `Papers.arxiv_2605_23119.binaryDualZOfGF4`,
  `Papers.arxiv_2605_23119.exists_binary_ea_subspace_of_dualRows`: combination & EA helpers.
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 1. Symplectic Parity-Check Criteria for Distance `≥ 3` and `3` -/

section ParityCheckCriterion

/-- Symplectic check row `(HX i, HZ i)` in `SymplecticSpace F (Fin m)`. -/
@[expose]
def symplecticCheckRow {F : Type*} {r m : ℕ} (HX HZ : Fin r → Fin m → F) (i : Fin r) :
    SymplecticSpace F (Fin m) :=
  (HX i, HZ i)

private lemma symplecticInner_sum_right {F J ι : Type*} [CommRing F] [Fintype J]
    (s : Finset ι) (x : SymplecticSpace F J) (b : ι → F) (v : ι → SymplecticSpace F J) :
    symplecticInner x (∑ i ∈ s, b i • v i) = ∑ i ∈ s, b i * symplecticInner x (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, symplecticInner_add_right, symplecticInner_smul_right, ih,
      Finset.sum_insert hk]

private lemma col1_of_det2 {K : Type*} [Field K] {r m : ℕ} (HX HZ : Fin r → Fin m → K)
    {j : Fin m} {i₁ i₂ : Fin r} (hdet : HX i₁ j * HZ i₂ j - HZ i₁ j * HX i₂ j ≠ 0)
    {a b : K} (h : ∀ i : Fin r, a * HZ i j - b * HX i j = 0) : a = 0 ∧ b = 0 := by
  have ha : (HX i₁ j * HZ i₂ j - HZ i₁ j * HX i₂ j) * a = 0 := by
    linear_combination (-HX i₂ j) * h i₁ + HX i₁ j * h i₂
  have hb : (HX i₁ j * HZ i₂ j - HZ i₁ j * HX i₂ j) * b = 0 := by
    linear_combination (-HZ i₂ j) * h i₁ + HZ i₁ j * h i₂
  exact ⟨(mul_eq_zero.mp ha).resolve_left hdet, (mul_eq_zero.mp hb).resolve_left hdet⟩

private def det3 {K : Type*} [Ring K] (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : K) : K :=
  a₀ * (b₁ * c₂ - c₁ * b₂) - b₀ * (a₁ * c₂ - c₁ * a₂) + c₀ * (a₁ * b₂ - b₁ * a₂)

private def det4 {K : Type*} [Ring K]
    (a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : K) : K :=
  a₀ * det3 b₁ c₁ d₁ b₂ c₂ d₂ b₃ c₃ d₃ - a₁ * det3 b₀ c₀ d₀ b₂ c₂ d₂ b₃ c₃ d₃ +
    a₂ * det3 b₀ c₀ d₀ b₁ c₁ d₁ b₃ c₃ d₃ - a₃ * det3 b₀ c₀ d₀ b₁ c₁ d₁ b₂ c₂ d₂

private def col2Det4 {K : Type*} [Ring K] {r m : ℕ} (HX HZ : Fin r → Fin m → K)
    (i₀ i₁ i₂ i₃ : Fin r) (j₁ j₂ : Fin m) : K :=
  det4 (HZ i₀ j₁) (-HX i₀ j₁) (HZ i₀ j₂) (-HX i₀ j₂)
    (HZ i₁ j₁) (-HX i₁ j₁) (HZ i₁ j₂) (-HX i₁ j₂)
    (HZ i₂ j₁) (-HX i₂ j₁) (HZ i₂ j₂) (-HX i₂ j₂)
    (HZ i₃ j₁) (-HX i₃ j₁) (HZ i₃ j₂) (-HX i₃ j₂)

private lemma det4_fst_eq_zero {K : Type*} [Field K]
    {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : K} (x₀ x₁ x₂ x₃ : K)
    (hdet : det4 a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ ≠ 0)
    (e₀ : a₀ * x₀ + b₀ * x₁ + c₀ * x₂ + d₀ * x₃ = 0)
    (e₁ : a₁ * x₀ + b₁ * x₁ + c₁ * x₂ + d₁ * x₃ = 0)
    (e₂ : a₂ * x₀ + b₂ * x₁ + c₂ * x₂ + d₂ * x₃ = 0)
    (e₃ : a₃ * x₀ + b₃ * x₁ + c₃ * x₂ + d₃ * x₃ = 0) : x₀ = 0 := by
  have hlin : det4 a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ * x₀ =
      det3 b₁ c₁ d₁ b₂ c₂ d₂ b₃ c₃ d₃ * (a₀ * x₀ + b₀ * x₁ + c₀ * x₂ + d₀ * x₃) -
      det3 b₀ c₀ d₀ b₂ c₂ d₂ b₃ c₃ d₃ * (a₁ * x₀ + b₁ * x₁ + c₁ * x₂ + d₁ * x₃) +
      det3 b₀ c₀ d₀ b₁ c₁ d₁ b₃ c₃ d₃ * (a₂ * x₀ + b₂ * x₁ + c₂ * x₂ + d₂ * x₃) -
      det3 b₀ c₀ d₀ b₁ c₁ d₁ b₂ c₂ d₂ * (a₃ * x₀ + b₃ * x₁ + c₃ * x₂ + d₃ * x₃) := by
    dsimp only [det4, det3]; ring
  rw [e₀, e₁, e₂, e₃] at hlin
  simp only [mul_zero, sub_zero, add_zero] at hlin
  exact (mul_eq_zero.mp hlin).resolve_left hdet

private lemma det4_rot {K : Type*} [CommRing K]
    {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : K}
    (h : det4 a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ ≠ 0) :
    det4 b₀ c₀ d₀ a₀ b₁ c₁ d₁ a₁ b₂ c₂ d₂ a₂ b₃ c₃ d₃ a₃ ≠ 0 := fun h0 ↦ h <| by
  have heq : det4 a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ =
      -det4 b₀ c₀ d₀ a₀ b₁ c₁ d₁ a₁ b₂ c₂ d₂ a₂ b₃ c₃ d₃ a₃ := by dsimp only [det4, det3]; ring
  rw [heq, h0, neg_zero]

private lemma col2_of_det4 {K : Type*} [Field K] {r m : ℕ} (HX HZ : Fin r → Fin m → K)
    {j₁ j₂ : Fin m} (i₀ i₁ i₂ i₃ : Fin r) (hdet : col2Det4 HX HZ i₀ i₁ i₂ i₃ j₁ j₂ ≠ 0)
    {a₁ b₁ a₂ b₂ : K}
    (h : ∀ i : Fin r, (a₁ * HZ i j₁ - b₁ * HX i j₁) + (a₂ * HZ i j₂ - b₂ * HX i j₂) = 0) :
    a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0 := by
  have e : ∀ i : Fin r, HZ i j₁ * a₁ + (-HX i j₁) * b₁ + HZ i j₂ * a₂ + (-HX i j₂) * b₂ = 0 :=
    fun i ↦ by linear_combination h i
  have h1 := det4_rot hdet; have h2 := det4_rot h1; have h3 := det4_rot h2
  exact ⟨det4_fst_eq_zero a₁ b₁ a₂ b₂ hdet (e i₀) (e i₁) (e i₂) (e i₃),
    det4_fst_eq_zero b₁ a₂ b₂ a₁ h1 (by linear_combination e i₀) (by linear_combination e i₁)
      (by linear_combination e i₂) (by linear_combination e i₃),
    det4_fst_eq_zero a₂ b₂ a₁ b₁ h2 (by linear_combination e i₀) (by linear_combination e i₁)
      (by linear_combination e i₂) (by linear_combination e i₃),
    det4_fst_eq_zero b₂ a₁ b₁ a₂ h3 (by linear_combination e i₀) (by linear_combination e i₁)
      (by linear_combination e i₂) (by linear_combination e i₃)⟩

private lemma parityCheck_stabilizer_core
    {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) (ZMod p)} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {r m : ℕ} (hrm : r < m) (HX HZ : Fin r → Fin m → ZMod p)
    (hiso : ∀ i₁ i₂ : Fin r, ∑ j : Fin m, (HX i₁ j * HZ i₂ j - HZ i₁ j * HX i₂ j) = 0)
    (hrow_li : ∀ g : Fin r → ZMod p,
      (∀ j : Fin m, ∑ i : Fin r, g i * HX i j = 0) →
      (∀ j : Fin m, ∑ i : Fin r, g i * HZ i j = 0) → ∀ i : Fin r, g i = 0)
    (hcol1 : ∀ (j : Fin m) (a b : ZMod p),
      (∀ i : Fin r, a * HZ i j - b * HX i j = 0) → a = 0 ∧ b = 0)
    (hcol2 : ∀ (j₁ j₂ : Fin m), j₁ ≠ j₂ → ∀ (a₁ b₁ a₂ b₂ : ZMod p),
      (∀ i : Fin r, (a₁ * HZ i j₁ - b₁ * HX i j₁) + (a₂ * HZ i j₂ - b₂ * HX i j₂) = 0) →
      a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0) :
    ∃ 𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)),
      let Sb : Submodule (ZMod p) (SymplecticSpace (ZMod p) (Fin m)) :=
        Submodule.span (ZMod p) (Set.range (symplecticCheckRow HX HZ))
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod p) (Fin m))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod p) Sb = r ∧
      3 ≤ stabilizerDistance hαβ 𝒮b := by
  classical
  let rows : Fin r → SymplecticSpace (ZMod p) (Fin m) := symplecticCheckRow HX HZ
  let Sb : Submodule (ZMod p) (SymplecticSpace (ZMod p) (Fin m)) :=
    Submodule.span (ZMod p) (Set.range rows)
  have hrows_li : LinearIndependent (ZMod p) rows := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine hrow_li g (fun j ↦ ?_) (fun j ↦ ?_)
    · simpa [rows, symplecticCheckRow, Prod.fst_sum, Finset.sum_apply, mul_comm] using
        congrFun (congrArg Prod.fst hg) j
    · simpa [rows, symplecticCheckRow, Prod.snd_sum, Finset.sum_apply, mul_comm] using
        congrFun (congrArg Prod.snd hg) j
  have hdim : Module.finrank (ZMod p) Sb = r := by
    rw [finrank_span_eq_card hrows_li, Fintype.card_fin]
  have hSb_iso : IsSymplecticIsotropic Sb := by
    rw [isSymplecticIsotropic_iff]; intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod p) |>.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod p) |>.mp hy
    rw [symplecticInner_sum_right]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
    rw [symplecticInner_neg_swap, symplecticInner_sum_right]
    have hinner0 : ∀ i : Fin r, symplecticInner (rows i') (rows i) = 0 := fun i ↦ hiso i' i
    simp [hinner0]
  obtain ⟨𝒮b, hb_comm, hb_free, hSb_tau, _⟩ := exists_abelian_pauli_lift hαβ
    (Sb.restrictScalars (ZMod p)) fun x hx y hy ↦ by
      rw [traceSymplecticInner_def, isSymplecticIsotropic_iff.mp hSb_iso x hx y hy, map_zero]
  have hSb_tau' :
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod p) (Fin m))) :=
    hSb_tau
  refine ⟨𝒮b, hSb_tau', hb_comm, hb_free, hSb_iso, hdim, ?_⟩
  refine le_stabilizerDistance_of_forall hαβ 𝒮b
    (logicalErrorWeights_nonempty_of_finrank_lt hαβ 𝒮b Sb hSb_tau'
      (by rw [hdim, Fintype.card_fin]; exact hrm)) fun U _ hU_not ↦ ?_
  have hU_dual : pauliTau hαβ U ∈ symplecticDual Sb := by
    rwa [← pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮b Sb hSb_tau']
  have hU_ne : pauliTau hαβ U ≠ 0 := fun h0 ↦ hU_not (by rw [hSb_tau', h0]; exact Sb.zero_mem)
  let x := pauliTau hαβ U
  have hcheck : ∀ i : Fin r, ∑ j : Fin m, (x.1 j * HZ i j - x.2 j * HX i j) = 0 := fun i ↦ by
    simpa [rows, symplecticCheckRow, symplecticInner_def] using
      mem_symplecticDual_iff.mp hU_dual (rows i) (Submodule.subset_span ⟨i, rfl⟩)
  let supp : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ x.1 j ≠ 0 ∨ x.2 j ≠ 0
  have hwt_eq : pauliWeight hαβ U = supp.card := by
    simp [pauliWeight_def, symplecticWeight_def, supp, x]
  rw [hwt_eq]; by_contra! hlt
  have hpos : 0 < supp.card := by
    rw [← hwt_eq]; by_contra! h0
    exact hU_ne ((pauliTau_eq_zero_iff_mem_center hαβ U).mpr
      ((pauliWeight_eq_zero_iff hαβ U).mp (by omega)))
  have hout : ∀ j : Fin m, j ∉ supp → x.1 j = 0 ∧ x.2 j = 0 :=
    fun j hj ↦ by simpa [supp] using hj
  rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hlt2 | hcard2
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : supp.card = 1)
    have hj₀_mem : j₀ ∈ supp := hj₀ ▸ Finset.mem_singleton_self j₀
    obtain ⟨ha0, hb0⟩ := hcol1 j₀ (x.1 j₀) (x.2 j₀) fun i ↦ by
      have hi := hcheck i
      rw [Finset.sum_eq_single j₀] at hi
      · exact hi
      · intro j _ hne
        obtain ⟨h1, h2⟩ := hout j (by rw [hj₀, Finset.mem_singleton]; exact hne)
        simp [h1, h2]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    exact (Finset.mem_filter.mp hj₀_mem).2.elim (fun h ↦ h ha0) (fun h ↦ h hb0)
  · obtain ⟨j₁, j₂, hjne, hj12⟩ := Finset.card_eq_two.mp hcard2
    have hj₁_mem : j₁ ∈ supp := hj12 ▸ Finset.mem_insert_self j₁ {j₂}
    obtain ⟨ha1, hb1, _, _⟩ := hcol2 j₁ j₂ hjne (x.1 j₁) (x.2 j₁) (x.1 j₂) (x.2 j₂) fun i ↦ by
      have hi := hcheck i
      rw [← Finset.sum_subset (s₁ := {j₁, j₂}) (Finset.subset_univ _)] at hi
      · rwa [Finset.sum_pair hjne] at hi
      · intro j _ hj; obtain ⟨h1, h2⟩ := hout j (by rwa [hj12]); simp [h1, h2]
    exact (Finset.mem_filter.mp hj₁_mem).2.elim (fun h ↦ h ha1) (fun h ↦ h hb1)

/-- **Symplectic Parity-Check Criterion for Distance `≥ 3`**: an `r × m` isotropic check matrix
`(HX | HZ)` over `ZMod p` (`r < m`) with linearly independent rows and 1- and 2-column blocks
yields a scalar-free Abelian stabilizer code with `3 ≤ stabilizerDistance`. -/
theorem exists_stabilizer_ge_three_of_parityCheck
    {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) (ZMod p)} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {r m : ℕ} (hrm : r < m) (HX HZ : Fin r → Fin m → ZMod p)
    (hiso : ∀ i₁ i₂ : Fin r, ∑ j : Fin m, (HX i₁ j * HZ i₂ j - HZ i₁ j * HX i₂ j) = 0)
    (hrow_li : ∀ g : Fin r → ZMod p,
      (∀ j : Fin m, ∑ i : Fin r, g i * HX i j = 0) →
      (∀ j : Fin m, ∑ i : Fin r, g i * HZ i j = 0) → ∀ i : Fin r, g i = 0)
    (hcol1 : ∀ (j : Fin m) (a b : ZMod p),
      (∀ i : Fin r, a * HZ i j - b * HX i j = 0) → a = 0 ∧ b = 0)
    (hcol2 : ∀ (j₁ j₂ : Fin m), j₁ ≠ j₂ → ∀ (a₁ b₁ a₂ b₂ : ZMod p),
      (∀ i : Fin r, (a₁ * HZ i j₁ - b₁ * HX i j₁) + (a₂ * HZ i j₂ - b₂ * HX i j₂) = 0) →
      a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)))
      (Sb : Submodule (ZMod p) (SymplecticSpace (ZMod p) (Fin m))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod p) (Fin m))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod p) Sb = r ∧
      3 ≤ stabilizerDistance hαβ 𝒮b := by
  obtain ⟨𝒮b, hSb, hcomm, hfree, hiso', hdim, hdist⟩ :=
    parityCheck_stabilizer_core hαβ hrm HX HZ hiso hrow_li hcol1 hcol2
  exact ⟨𝒮b, Submodule.span (ZMod p) (Set.range (symplecticCheckRow HX HZ)),
    hSb, hcomm, hfree, hiso', hdim, hdist⟩

private lemma stabilizerDistance_le_three_of_witness
    {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) (ZMod p)} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {r m : ℕ} (HX HZ : Fin r → Fin m → ZMod p)
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)))
    (hSb_tau : pauliTau hαβ '' (𝒮b : Set _) =
      (Submodule.span (ZMod p) (Set.range (symplecticCheckRow HX HZ)) :
        Set (SymplecticSpace (ZMod p) (Fin m))))
    (wit : SymplecticSpace (ZMod p) (Fin m))
    (hwit_orth : ∀ i : Fin r, ∑ j : Fin m, (wit.1 j * HZ i j - wit.2 j * HX i j) = 0)
    (hwit_not : ∀ g : Fin r → ZMod p, ∑ i : Fin r, g i • symplecticCheckRow HX HZ i ≠ wit)
    (hwit_wt : symplecticWeight wit = 3) :
    stabilizerDistance hαβ 𝒮b ≤ 3 := by
  let Sb : Submodule (ZMod p) (SymplecticSpace (ZMod p) (Fin m)) :=
    Submodule.span (ZMod p) (Set.range (symplecticCheckRow HX HZ))
  let U : Matrix.quditPauliGroup α β (Fin m) := pauliLiftGroupElem (α := α) (β := β) wit
  have hU_tau : pauliTau hαβ U = wit := pauliTau_pauliLiftGroupElem hαβ wit
  have hU_cent : U ∈ pauliCentralizer 𝒮b := by
    rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮b Sb hSb_tau, hU_tau,
      mem_symplecticDual_iff]
    intro y hy
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hy
    rw [symplecticInner_sum_right]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : symplecticInner wit (symplecticCheckRow HX HZ i) = 0 := by
      simpa [symplecticInner_def, symplecticCheckRow] using hwit_orth i
    rw [hi, mul_zero]
  have hU_not : pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮b : Set _) := by
    rw [hSb_tau, hU_tau]
    intro hmem
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hmem
    exact hwit_not g hg
  have hle := stabilizerDistance_le_of_mem hαβ 𝒮b hU_cent hU_not
  rwa [pauliWeight_def, hU_tau, hwit_wt] at hle

/-- **Symplectic Parity-Check Criterion for Exact Distance `3`**: extends
`exists_stabilizer_ge_three_of_parityCheck` with a weight-`3` centralizer witness outside the row
span to obtain `stabilizerDistance hαβ 𝒮b = 3`. -/
theorem exists_stabilizer_eq_three_of_parityCheck
    {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) (ZMod p)} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {r m : ℕ} (hrm : r < m) (HX HZ : Fin r → Fin m → ZMod p)
    (hiso : ∀ i₁ i₂ : Fin r, ∑ j : Fin m, (HX i₁ j * HZ i₂ j - HZ i₁ j * HX i₂ j) = 0)
    (hrow_li : ∀ g : Fin r → ZMod p,
      (∀ j : Fin m, ∑ i : Fin r, g i * HX i j = 0) →
      (∀ j : Fin m, ∑ i : Fin r, g i * HZ i j = 0) → ∀ i : Fin r, g i = 0)
    (hcol1 : ∀ (j : Fin m) (a b : ZMod p),
      (∀ i : Fin r, a * HZ i j - b * HX i j = 0) → a = 0 ∧ b = 0)
    (hcol2 : ∀ (j₁ j₂ : Fin m), j₁ ≠ j₂ → ∀ (a₁ b₁ a₂ b₂ : ZMod p),
      (∀ i : Fin r, (a₁ * HZ i j₁ - b₁ * HX i j₁) + (a₂ * HZ i j₂ - b₂ * HX i j₂) = 0) →
      a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0)
    (wit : SymplecticSpace (ZMod p) (Fin m))
    (hwit_orth : ∀ i : Fin r, ∑ j : Fin m, (wit.1 j * HZ i j - wit.2 j * HX i j) = 0)
    (hwit_not : ∀ g : Fin r → ZMod p, ∑ i : Fin r, g i • symplecticCheckRow HX HZ i ≠ wit)
    (hwit_wt : symplecticWeight wit = 3) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)))
      (Sb : Submodule (ZMod p) (SymplecticSpace (ZMod p) (Fin m))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod p) (Fin m))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod p) Sb = r ∧
      stabilizerDistance hαβ 𝒮b = 3 := by
  obtain ⟨𝒮b, hSb, hcomm, hfree, hiso', hdim, hge⟩ :=
    parityCheck_stabilizer_core hαβ hrm HX HZ hiso hrow_li hcol1 hcol2
  have hle := stabilizerDistance_le_three_of_witness hαβ HX HZ 𝒮b hSb wit hwit_orth hwit_not hwit_wt
  exact ⟨𝒮b, Submodule.span (ZMod p) (Set.range (symplecticCheckRow HX HZ)),
    hSb, hcomm, hfree, hiso', hdim, le_antisymm hle hge⟩

private def witnessOnThree {p : ℕ} (m : ℕ) (a0 b0 a1 b1 a2 b2 : ZMod p) :
    SymplecticSpace (ZMod p) (Fin m) :=
  (fun j ↦ if j.1 = 0 then a0 else if j.1 = 1 then a1 else if j.1 = 2 then a2 else 0,
   fun j ↦ if j.1 = 0 then b0 else if j.1 = 1 then b1 else if j.1 = 2 then b2 else 0)

private lemma sum_fin_of_ge_three {K : Type*} [AddCommMonoid K] {m : ℕ} (hm : 2 < m)
    (f : Fin m → K) (hf : ∀ j : Fin m, 3 ≤ j.1 → f j = 0) :
    ∑ j : Fin m, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩})
    (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, ← add_assoc]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
    exact hf j (by omega)

private lemma witnessOnThree_fst_of_ge {p m : ℕ} {a0 b0 a1 b1 a2 b2 : ZMod p}
    {j : Fin m} (hj : 3 ≤ j.1) :
    (witnessOnThree m a0 b0 a1 b1 a2 b2).1 j = 0 := by
  dsimp only [witnessOnThree]
  split_ifs <;> first | rfl | omega

private lemma witnessOnThree_snd_of_ge {p m : ℕ} {a0 b0 a1 b1 a2 b2 : ZMod p}
    {j : Fin m} (hj : 3 ≤ j.1) :
    (witnessOnThree m a0 b0 a1 b1 a2 b2).2 j = 0 := by
  dsimp only [witnessOnThree]
  split_ifs <;> first | rfl | omega

private lemma symplecticWeight_witnessOnThree {p m : ℕ} [Fact p.Prime] (hm : 2 < m)
    {a0 b0 a1 b1 a2 b2 : ZMod p} (h0 : a0 ≠ 0 ∨ b0 ≠ 0) (h1 : a1 ≠ 0 ∨ b1 ≠ 0)
    (h2 : a2 ≠ 0 ∨ b2 ≠ 0) :
    symplecticWeight (witnessOnThree m a0 b0 a1 b1 a2 b2) = 3 := by
  rw [symplecticWeight_def]
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hfilt : (Finset.univ.filter fun j : Fin m ↦
      (witnessOnThree m a0 b0 a1 b1 a2 b2).1 j ≠ 0 ∨
        (witnessOnThree m a0 b0 a1 b1 a2 b2).2 j ≠ 0) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    rcases Nat.lt_trichotomy j.1 2 with hj2 | hj2 | hj2
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · simp [witnessOnThree, Fin.ext_iff, hj0, h0]
      · have hj1 : j.1 = 1 := by omega
        simp [witnessOnThree, Fin.ext_iff, hj1, h1]
    · simp [witnessOnThree, Fin.ext_iff, hj2, h2]
    · have hfst : (witnessOnThree m a0 b0 a1 b1 a2 b2).1 j = 0 :=
        witnessOnThree_fst_of_ge (by omega)
      have hsnd : (witnessOnThree m a0 b0 a1 b1 a2 b2).2 j = 0 :=
        witnessOnThree_snd_of_ge (by omega)
      simp [hfst, hsnd, Fin.ext_iff, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega,
        show j.1 ≠ 2 by omega]
  rw [hfilt, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

end ParityCheckCriterion

/-! ### 2. Concrete Binary `[[m, c, 3]]_2` Stabilizer Codes -/

section ConcreteBinaryCodes

/-- Decode an element of `GF(4) = {0, 1, ω, ω²}` (`0, 1, 2, 3`) to its binary pair `(a, b)`. -/
@[expose]
def gf4FromCode (c : ℕ) : Fin 2 × Fin 2 :=
  (⟨c % 2, Nat.mod_lt c (by omega)⟩, ⟨(c / 2) % 2, Nat.mod_lt _ (by omega)⟩)

/-- Multiplication by `ω` on `GF(4)` encoded as `{0, 1, 2, 3}`. -/
@[expose]
def gf4MulOmegaCode : ℕ → ℕ | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1

/-- X-part of the binary symplectic trace-expansion of a `GF(4)` matrix. -/
@[expose]
def binaryDualXOfGF4 {k m : ℕ} (cols : Fin m → Fin k → ℕ) (i : Fin (2 * k))
    (j : Fin m) : ZMod 2 :=
  let c := if i.1 % 2 = 0 then cols j ⟨i.1 / 2, by omega⟩
           else gf4MulOmegaCode (cols j ⟨i.1 / 2, by omega⟩)
  ((gf4FromCode c).1.1 : ZMod 2)

/-- Z-part of the binary symplectic trace-expansion of a `GF(4)` matrix. -/
@[expose]
def binaryDualZOfGF4 {k m : ℕ} (cols : Fin m → Fin k → ℕ) (i : Fin (2 * k))
    (j : Fin m) : ZMod 2 :=
  let c := if i.1 % 2 = 0 then cols j ⟨i.1 / 2, by omega⟩
           else gf4MulOmegaCode (cols j ⟨i.1 / 2, by omega⟩)
  ((gf4FromCode c).2.1 : ZMod 2)

private def cols8Binary : Fin 8 → Fin 3 → ℕ
  | 0 => ![0, 0, 1] | 1 => ![0, 1, 0] | 2 => ![0, 1, 1] | 3 => ![0, 1, 2]
  | 4 => ![1, 0, 0] | 5 => ![1, 1, 3] | 6 => ![1, 2, 1] | 7 => ![1, 3, 2]

private def cols10Binary : Fin 10 → Fin 3 → ℕ
  | 0 => ![0, 0, 1] | 1 => ![0, 1, 0] | 2 => ![0, 1, 1] | 3 => ![0, 1, 2] | 4 => ![1, 0, 0]
  | 5 => ![1, 0, 1] | 6 => ![1, 0, 2] | 7 => ![1, 1, 1] | 8 => ![1, 2, 1] | 9 => ![1, 3, 3]

private def cols11Binary : Fin 11 → Fin 3 → ℕ
  | 0 => ![0, 0, 1] | 1 => ![0, 1, 0] | 2 => ![0, 1, 1] | 3 => ![0, 1, 2] | 4 => ![0, 1, 3]
  | 5 => ![1, 0, 0] | 6 => ![1, 0, 1] | 7 => ![1, 1, 0] | 8 => ![1, 1, 2] | 9 => ![1, 2, 1]
  | 10 => ![1, 2, 2]

private def cols12Binary : Fin 12 → Fin 3 → ℕ
  | 0 => ![0, 0, 1] | 1 => ![0, 1, 0] | 2 => ![0, 1, 1] | 3 => ![0, 1, 2] | 4 => ![1, 0, 0]
  | 5 => ![1, 0, 1] | 6 => ![1, 0, 2] | 7 => ![1, 1, 0] | 8 => ![1, 2, 0] | 9 => ![1, 2, 1]
  | 10 => ![1, 2, 3] | 11 => ![1, 3, 1]

private def cols14Binary : Fin 14 → Fin 3 → ℕ
  | 0 => ![0, 0, 1] | 1 => ![0, 1, 0] | 2 => ![0, 1, 1] | 3 => ![0, 1, 2] | 4 => ![1, 0, 0]
  | 5 => ![1, 0, 1] | 6 => ![1, 0, 2] | 7 => ![1, 1, 0] | 8 => ![1, 1, 1] | 9 => ![1, 1, 2]
  | 10 => ![1, 2, 0] | 11 => ![1, 3, 1] | 12 => ![1, 3, 2] | 13 => ![1, 3, 3]

private def cols16Binary : Fin 16 → Fin 3 → ℕ
  | 0 => ![0, 0, 1] | 1 => ![0, 1, 0] | 2 => ![0, 1, 1] | 3 => ![0, 1, 2] | 4 => ![1, 0, 0]
  | 5 => ![1, 0, 1] | 6 => ![1, 0, 2] | 7 => ![1, 1, 1] | 8 => ![1, 1, 2] | 9 => ![1, 1, 3]
  | 10 => ![1, 2, 0] | 11 => ![1, 2, 1] | 12 => ![1, 2, 3] | 13 => ![1, 3, 0] | 14 => ![1, 3, 2]
  | _ => ![1, 3, 3]

private def hx5Binary : Fin 4 → Fin 5 → ZMod 2
  | 0 => ![1, 0, 0, 1, 0] | 1 => ![0, 1, 1, 0, 0] | 2 => ![0, 1, 0, 0, 1] | 3 => ![0, 0, 1, 1, 0]

private def hz5Binary : Fin 4 → Fin 5 → ZMod 2
  | 0 => ![0, 1, 1, 0, 0] | 1 => ![1, 1, 1, 1, 0] | 2 => ![0, 0, 1, 1, 0] | 3 => ![0, 1, 1, 1, 1]

private def hx833Binary : Fin 5 → Fin 8 → ZMod 2
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1] | 1 => ![0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 1, 0, 1, 1, 0, 1, 0] | 3 => ![0, 0, 1, 1, 0, 1, 1, 0]
  | 4 => ![0, 0, 0, 0, 1, 1, 1, 1]

private def hz833Binary : Fin 5 → Fin 8 → ZMod 2
  | 0 => ![0, 0, 0, 0, 0, 0, 0, 0] | 1 => ![1, 1, 1, 1, 1, 1, 1, 1]
  | 2 => ![0, 0, 0, 0, 1, 1, 1, 1] | 3 => ![0, 1, 0, 1, 0, 1, 0, 1]
  | 4 => ![0, 0, 1, 1, 0, 1, 1, 0]

private lemma gf4_hunit : ∀ i : Fin 6,
    (binaryDualXOfGF4 (fun _ : Fin 1 ↦ ![1, 0, 0]) i 0 = if i = 0 then 1 else 0) ∧
    (binaryDualZOfGF4 (fun _ : Fin 1 ↦ ![1, 0, 0]) i 0 = if i = 1 then 1 else 0) ∧
    (binaryDualXOfGF4 (fun _ : Fin 1 ↦ ![0, 1, 0]) i 0 = if i = 2 then 1 else 0) ∧
    (binaryDualZOfGF4 (fun _ : Fin 1 ↦ ![0, 1, 0]) i 0 = if i = 3 then 1 else 0) ∧
    (binaryDualXOfGF4 (fun _ : Fin 1 ↦ ![0, 0, 1]) i 0 = if i = 4 then 1 else 0) ∧
    (binaryDualZOfGF4 (fun _ : Fin 1 ↦ ![0, 0, 1]) i 0 = if i = 5 then 1 else 0) ∧
    (binaryDualXOfGF4 (fun _ : Fin 1 ↦ ![0, 1, 1]) i 0 =
      if i = 2 ∨ i = 4 then 1 else 0) ∧
    (binaryDualZOfGF4 (fun _ : Fin 1 ↦ ![0, 1, 1]) i 0 =
      if i = 3 ∨ i = 5 then 1 else 0) := by
  decide

private lemma gf4_hrow_li_of_basis {m : ℕ} (cols : Fin m → Fin 3 → ℕ) (j0 j1 j2 : Fin m)
    (h0 : cols j0 = ![1, 0, 0]) (h1 : cols j1 = ![0, 1, 0]) (h2 : cols j2 = ![0, 0, 1])
    (g : Fin 6 → ZMod 2)
    (hX : ∀ j : Fin m, ∑ i : Fin 6, g i * binaryDualXOfGF4 cols i j = 0)
    (hZ : ∀ j : Fin m, ∑ i : Fin 6, g i * binaryDualZOfGF4 cols i j = 0) :
    ∀ i : Fin 6, g i = 0 := by
  have hcol : ∀ {j : Fin m} {v : Fin 3 → ℕ}, cols j = v → ∀ i : Fin 6,
      binaryDualXOfGF4 cols i j = binaryDualXOfGF4 (fun _ : Fin 1 ↦ v) i 0 ∧
      binaryDualZOfGF4 cols i j = binaryDualZOfGF4 (fun _ : Fin 1 ↦ v) i 0 :=
    fun hv i ↦ ⟨by simp [binaryDualXOfGF4, hv], by simp [binaryDualZOfGF4, hv]⟩
  have hg0 : g 0 = 0 := by simpa [(hcol h0 _).1, (gf4_hunit _).1] using hX j0
  have hg1 : g 1 = 0 := by simpa [(hcol h0 _).2, (gf4_hunit _).2.1] using hZ j0
  have hg2 : g 2 = 0 := by simpa [(hcol h1 _).1, (gf4_hunit _).2.2.1] using hX j1
  have hg3 : g 3 = 0 := by simpa [(hcol h1 _).2, (gf4_hunit _).2.2.2.1] using hZ j1
  have hg4 : g 4 = 0 := by simpa [(hcol h2 _).1, (gf4_hunit _).2.2.2.2.1] using hX j2
  have hg5 : g 5 = 0 := by simpa [(hcol h2 _).2, (gf4_hunit _).2.2.2.2.2.1] using hZ j2
  intro i; fin_cases i <;> assumption

private lemma exists_bob_of_gf4Cols {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β)
    {m : ℕ} (hm : 6 < m) (cols : Fin m → Fin 3 → ℕ) (j0 j1 j2 : Fin m)
    (hb0 : cols j0 = ![1, 0, 0]) (hb1 : cols j1 = ![0, 1, 0]) (hb2 : cols j2 = ![0, 0, 1])
    (hj0 : 3 ≤ j0.1) (hj1 : j1 = ⟨1, by omega⟩) (hj2 : j2 = ⟨0, by omega⟩)
    (hcol2 : cols ⟨2, by omega⟩ = ![0, 1, 1])
    (hchk : (∀ i₁ i₂ : Fin 6,
        ∑ j : Fin m, (binaryDualXOfGF4 cols i₁ j * binaryDualZOfGF4 cols i₂ j -
          binaryDualZOfGF4 cols i₁ j * binaryDualXOfGF4 cols i₂ j) = 0) ∧
      (∀ j : Fin m,
        (binaryDualXOfGF4 cols 0 j * binaryDualZOfGF4 cols 1 j -
          binaryDualZOfGF4 cols 0 j * binaryDualXOfGF4 cols 1 j ≠ 0) ∨
        (binaryDualXOfGF4 cols 2 j * binaryDualZOfGF4 cols 3 j -
          binaryDualZOfGF4 cols 2 j * binaryDualXOfGF4 cols 3 j ≠ 0) ∨
        (binaryDualXOfGF4 cols 4 j * binaryDualZOfGF4 cols 5 j -
          binaryDualZOfGF4 cols 4 j * binaryDualXOfGF4 cols 5 j ≠ 0)) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        col2Det4 (binaryDualXOfGF4 cols) (binaryDualZOfGF4 cols) 0 1 2 3 j₁ j₂ ≠ 0 ∨
        col2Det4 (binaryDualXOfGF4 cols) (binaryDualZOfGF4 cols) 0 1 4 5 j₁ j₂ ≠ 0 ∨
        col2Det4 (binaryDualXOfGF4 cols) (binaryDualZOfGF4 cols) 2 3 4 5 j₁ j₂ ≠ 0)) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin m))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin m))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + (m - 6) = Fintype.card (Fin m) ∧
      stabilizerDistance hαβ 𝒮b = 3 := by
  let HX := binaryDualXOfGF4 cols; let HZ := binaryDualZOfGF4 cols
  let wit : SymplecticSpace (ZMod 2) (Fin m) := witnessOnThree m 0 1 0 1 0 1
  have hcol : ∀ {j : Fin m} {v : Fin 3 → ℕ}, cols j = v → ∀ i : Fin 6,
      HX i j = binaryDualXOfGF4 (fun _ : Fin 1 ↦ v) i 0 ∧
      HZ i j = binaryDualZOfGF4 (fun _ : Fin 1 ↦ v) i 0 :=
    fun hv i ↦ ⟨by simp [HX, binaryDualXOfGF4, hv], by simp [HZ, binaryDualZOfGF4, hv]⟩
  have hwit_orth : ∀ i : Fin 6, ∑ j : Fin m, (wit.1 j * HZ i j - wit.2 j * HX i j) = 0 := by
    intro i
    rw [sum_fin_of_ge_three (by omega) _ fun j hj ↦ by
      rw [witnessOnThree_fst_of_ge hj, witnessOnThree_snd_of_ge hj, zero_mul, zero_mul, sub_zero]]
    have hw0 : wit.1 ⟨0, by omega⟩ = 0 ∧ wit.2 ⟨0, by omega⟩ = 1 := by simp [wit, witnessOnThree]
    have hw1 : wit.1 ⟨1, by omega⟩ = 0 ∧ wit.2 ⟨1, by omega⟩ = 1 := by simp [wit, witnessOnThree]
    have hw2 : wit.1 ⟨2, by omega⟩ = 0 ∧ wit.2 ⟨2, by omega⟩ = 1 := by simp [wit, witnessOnThree]
    rw [hw0.1, hw0.2, hw1.1, hw1.2, hw2.1, hw2.2]
    have h0x : HX i ⟨0, by omega⟩ = if i = 4 then 1 else 0 :=
      (hcol (hj2 ▸ hb2) i).1.trans (gf4_hunit i).2.2.2.2.1
    have h1x : HX i ⟨1, by omega⟩ = if i = 2 then 1 else 0 :=
      (hcol (hj1 ▸ hb1) i).1.trans (gf4_hunit i).2.2.1
    have h2x : HX i ⟨2, by omega⟩ = if i = 2 ∨ i = 4 then 1 else 0 :=
      (hcol hcol2 i).1.trans (gf4_hunit i).2.2.2.2.2.2.1
    rw [h0x, h1x, h2x]
    simp only [zero_mul, zero_sub, one_mul]
    fin_cases i <;> decide
  have hwit_not : ∀ g : Fin 6 → ZMod 2,
      ∑ i : Fin 6, g i • symplecticCheckRow HX HZ i ≠ wit := by
    intro g hg
    have hX : ∀ j : Fin m, ∑ i : Fin 6, g i * HX i j = wit.1 j := fun j ↦ by
      simpa [symplecticCheckRow, Prod.fst_sum, Finset.sum_apply, smul_eq_mul] using
        congrFun (congrArg Prod.fst hg) j
    have hZ : ∀ j : Fin m, ∑ i : Fin 6, g i * HZ i j = wit.2 j := fun j ↦ by
      simpa [symplecticCheckRow, Prod.snd_sum, Finset.sum_apply, smul_eq_mul] using
        congrFun (congrArg Prod.snd hg) j
    have hg0 : g 0 = 0 := by
      have hw : wit.1 j0 = 0 := witnessOnThree_fst_of_ge hj0
      simpa [(hcol hb0 _).1, (gf4_hunit _).1, hw] using hX j0
    have hg1 : g 1 = 0 := by
      have hw : wit.2 j0 = 0 := witnessOnThree_snd_of_ge hj0
      simpa [(hcol hb0 _).2, (gf4_hunit _).2.1, hw] using hZ j0
    have hg2 : g 2 = 0 := by
      have hw : wit.1 j1 = 0 := by simp [wit, witnessOnThree, hj1]
      simpa [(hcol hb1 _).1, (gf4_hunit _).2.2.1, hw] using hX j1
    have hg3 : g 3 = 1 := by
      have hw : wit.2 j1 = 1 := by simp [wit, witnessOnThree, hj1]
      simpa [(hcol hb1 _).2, (gf4_hunit _).2.2.2.1, hw] using hZ j1
    have hg4 : g 4 = 0 := by
      have hw : wit.1 j2 = 0 := by simp [wit, witnessOnThree, hj2]
      simpa [(hcol hb2 _).1, (gf4_hunit _).2.2.2.2.1, hw] using hX j2
    have hg5 : g 5 = 1 := by
      have hw : wit.2 j2 = 1 := by simp [wit, witnessOnThree, hj2]
      simpa [(hcol hb2 _).2, (gf4_hunit _).2.2.2.2.2.1, hw] using hZ j2
    have hZ2 := hZ ⟨2, by omega⟩
    have hw2 : wit.2 ⟨2, by omega⟩ = 1 := by simp [wit, witnessOnThree]
    have h2z : ∀ i : Fin 6, HZ i ⟨2, by omega⟩ = if i = 3 ∨ i = 5 then 1 else 0 :=
      fun i ↦ (hcol hcol2 i).2.trans (gf4_hunit i).2.2.2.2.2.2.2
    simp only [Fin.sum_univ_six, h2z, hw2] at hZ2
    simp [hg3, hg5] at hZ2
  have hwit_wt : symplecticWeight wit = 3 :=
    symplecticWeight_witnessOnThree (by omega) (Or.inr one_ne_zero)
      (Or.inr one_ne_zero) (Or.inr one_ne_zero)
  obtain ⟨𝒮b, Sb, hSb, hcomm, hfree, hiso', hdim, hdist⟩ :=
    exists_stabilizer_eq_three_of_parityCheck hαβ hm HX HZ hchk.1
      (gf4_hrow_li_of_basis cols j0 j1 j2 hb0 hb1 hb2)
      (fun j _ _ h ↦ by
        rcases hchk.2.1 j with h01 | h23 | h45
        · exact col1_of_det2 HX HZ h01 h
        · exact col1_of_det2 HX HZ h23 h
        · exact col1_of_det2 HX HZ h45 h)
      (fun j₁ j₂ hne _ _ _ _ h ↦ by
        rcases hchk.2.2 j₁ j₂ hne with hm1 | hm2 | hm3
        · exact col2_of_det4 HX HZ 0 1 2 3 hm1 h
        · exact col2_of_det4 HX HZ 0 1 4 5 hm2 h
        · exact col2_of_det4 HX HZ 2 3 4 5 hm3 h)
      wit hwit_orth hwit_not hwit_wt
  exact ⟨𝒮b, Sb, hSb, hcomm, hfree, hiso', by rw [hdim, Fintype.card_fin]; omega, hdist⟩

/-- Constructive existence of the binary `[[5, 1, 3]]_2` stabilizer code (`d_b = 3`). -/
theorem exists_bob_5_1_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 5)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 5))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin 5))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + 1 = Fintype.card (Fin 5) ∧
      stabilizerDistance hαβ 𝒮b = 3 := by
  have hcol2_det : ∀ j₁ j₂ : Fin 5, j₁ ≠ j₂ →
      col2Det4 hx5Binary hz5Binary 0 1 2 3 j₁ j₂ ≠ 0 := by decide
  let wit : SymplecticSpace (ZMod 2) (Fin 5) := witnessOnThree 5 0 1 1 0 0 1
  have hwit_orth : ∀ i : Fin 4,
      ∑ j : Fin 5, (wit.1 j * hz5Binary i j - wit.2 j * hx5Binary i j) = 0 := by
    intro i; fin_cases i <;> decide
  have hwit_not : ∀ g : Fin 4 → ZMod 2,
      ∑ i : Fin 4, g i • symplecticCheckRow hx5Binary hz5Binary i ≠ wit := by
    intro g hg
    have hX : ∀ j : Fin 5, ∑ i : Fin 4, g i * hx5Binary i j = wit.1 j := fun j ↦ by
      simpa [symplecticCheckRow, Prod.fst_sum, Finset.sum_apply, smul_eq_mul] using
        congrFun (congrArg Prod.fst hg) j
    have hZ : ∀ j : Fin 5, ∑ i : Fin 4, g i * hz5Binary i j = wit.2 j := fun j ↦ by
      simpa [symplecticCheckRow, Prod.snd_sum, Finset.sum_apply, smul_eq_mul] using
        congrFun (congrArg Prod.snd hg) j
    have hg0 : g 0 = 0 := by
      simpa [Fin.sum_univ_four, hx5Binary, wit, witnessOnThree] using hX 0
    have hg1 : g 1 = 1 := by
      simpa [Fin.sum_univ_four, hz5Binary, wit, witnessOnThree] using hZ 0
    have hg2 : g 2 = 0 := by
      simpa [Fin.sum_univ_four, hx5Binary, wit, witnessOnThree] using hX 4
    have hg3 : g 3 = 0 := by
      simpa [Fin.sum_univ_four, hz5Binary, wit, witnessOnThree] using hZ 4
    have hZ1 := hZ 1
    simp [Fin.sum_univ_four, hz5Binary, hg0, hg1, hg2, hg3, wit, witnessOnThree] at hZ1
  have hwit_wt : symplecticWeight wit = 3 :=
    symplecticWeight_witnessOnThree (by omega) (Or.inr one_ne_zero)
      (Or.inl one_ne_zero) (Or.inr one_ne_zero)
  obtain ⟨𝒮b, Sb, hSb, hcomm, hfree, hiso', hdim, hdist⟩ :=
    exists_stabilizer_eq_three_of_parityCheck hαβ (by omega) hx5Binary hz5Binary (by decide)
      (fun g hX hZ i ↦ by
        have hg0 : g 0 = 0 := by simpa [Fin.sum_univ_four, hx5Binary] using hX 0
        have hg1 : g 1 = 0 := by simpa [Fin.sum_univ_four, hz5Binary] using hZ 0
        have hg2 : g 2 = 0 := by simpa [Fin.sum_univ_four, hx5Binary] using hX 4
        have hg3 : g 3 = 0 := by simpa [Fin.sum_univ_four, hz5Binary] using hZ 4
        fin_cases i <;> assumption)
      (fun j ↦ by fin_cases j <;> decide)
      (fun j₁ j₂ hne _ _ _ _ h ↦ col2_of_det4 hx5Binary hz5Binary 0 1 2 3 (hcol2_det j₁ j₂ hne) h)
      wit hwit_orth hwit_not hwit_wt
  exact ⟨𝒮b, Sb, hSb, hcomm, hfree, hiso', by rw [hdim, Fintype.card_fin], hdist⟩

/-- Constructive existence of the binary `[[8, 3, 3]]_2` stabilizer code (`d_b = 3`). -/
theorem exists_bob_8_3_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 8)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 8))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin 8))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + 3 = Fintype.card (Fin 8) ∧
      stabilizerDistance hαβ 𝒮b = 3 := by
  have hcol1_det : ∀ j : Fin 8,
      hx833Binary 0 j * hz833Binary 1 j - hz833Binary 0 j * hx833Binary 1 j ≠ 0 := by decide
  have hcol2_det : ∀ j₁ j₂ : Fin 8, j₁ ≠ j₂ →
      col2Det4 hx833Binary hz833Binary 0 1 2 3 j₁ j₂ ≠ 0 ∨
      col2Det4 hx833Binary hz833Binary 0 1 2 4 j₁ j₂ ≠ 0 ∨
      col2Det4 hx833Binary hz833Binary 0 1 3 4 j₁ j₂ ≠ 0 := by decide
  let wit : SymplecticSpace (ZMod 2) (Fin 8) := witnessOnThree 8 1 1 1 0 0 1
  have hwit_orth : ∀ i : Fin 5,
      ∑ j : Fin 8, (wit.1 j * hz833Binary i j - wit.2 j * hx833Binary i j) = 0 := by
    intro i
    rw [sum_fin_of_ge_three (by omega) _ fun j hj ↦ by
      rw [witnessOnThree_fst_of_ge hj, witnessOnThree_snd_of_ge hj, zero_mul, zero_mul, sub_zero]]
    fin_cases i <;> decide
  have hwit_not : ∀ g : Fin 5 → ZMod 2,
      ∑ i : Fin 5, g i • symplecticCheckRow hx833Binary hz833Binary i ≠ wit := by
    intro g hg
    have hX : ∀ j : Fin 8, ∑ i : Fin 5, g i * hx833Binary i j = wit.1 j := fun j ↦ by
      simpa [symplecticCheckRow, Prod.fst_sum, Finset.sum_apply, smul_eq_mul] using
        congrFun (congrArg Prod.fst hg) j
    have hZ : ∀ j : Fin 8, ∑ i : Fin 5, g i * hz833Binary i j = wit.2 j := fun j ↦ by
      simpa [symplecticCheckRow, Prod.snd_sum, Finset.sum_apply, smul_eq_mul] using
        congrFun (congrArg Prod.snd hg) j
    have hg0 : g 0 = 1 := by
      simpa [Fin.sum_univ_five, hx833Binary, wit, witnessOnThree] using hX 0
    have hg1 : g 1 = 1 := by
      simpa [Fin.sum_univ_five, hz833Binary, wit, witnessOnThree] using hZ 0
    have hz4 : g 1 + g 2 = 0 := by
      simpa [Fin.sum_univ_five, hz833Binary, wit, witnessOnThree] using hZ 4
    have hx1 : g 0 + g 2 = 1 := by
      simpa [Fin.sum_univ_five, hx833Binary, wit, witnessOnThree] using hX 1
    have hcontr : (1 : ZMod 2) = 0 := by linear_combination -hx1 + hg0 + hz4 - hg1
    exact absurd hcontr (by decide)
  have hwit_wt : symplecticWeight wit = 3 :=
    symplecticWeight_witnessOnThree (by omega) (Or.inl one_ne_zero)
      (Or.inl one_ne_zero) (Or.inr one_ne_zero)
  obtain ⟨𝒮b, Sb, hSb, hcomm, hfree, hiso', hdim, hdist⟩ :=
    exists_stabilizer_eq_three_of_parityCheck hαβ (by omega) hx833Binary hz833Binary (by decide)
      (fun g hX hZ i ↦ by
        have hg0 : g 0 = 0 := by simpa [Fin.sum_univ_five, hx833Binary] using hX 0
        have hg1 : g 1 = 0 := by simpa [Fin.sum_univ_five, hz833Binary] using hZ 0
        have hz4 : g 1 + g 2 = 0 := by simpa [Fin.sum_univ_five, hz833Binary] using hZ 4
        have hx4 : g 0 + g 2 + g 4 = 0 := by simpa [Fin.sum_univ_five, hx833Binary] using hX 4
        have hx2 : g 0 + g 3 = 0 := by simpa [Fin.sum_univ_five, hx833Binary] using hX 2
        have hg2 : g 2 = 0 := by linear_combination hz4 - hg1
        have hg3 : g 3 = 0 := by linear_combination hx2 - hg0
        have hg4 : g 4 = 0 := by linear_combination hx4 - hg0 - hg2
        fin_cases i <;> assumption)
      (fun j _ _ h ↦ col1_of_det2 hx833Binary hz833Binary (hcol1_det j) h)
      (fun j₁ j₂ hne _ _ _ _ h ↦ by
        rcases hcol2_det j₁ j₂ hne with hm1 | hm2 | hm3
        · exact col2_of_det4 hx833Binary hz833Binary 0 1 2 3 hm1 h
        · exact col2_of_det4 hx833Binary hz833Binary 0 1 2 4 hm2 h
        · exact col2_of_det4 hx833Binary hz833Binary 0 1 3 4 hm3 h)
      wit hwit_orth hwit_not hwit_wt
  exact ⟨𝒮b, Sb, hSb, hcomm, hfree, hiso', by rw [hdim, Fintype.card_fin], hdist⟩

/-- Constructive existence of the binary `[[8, 2, 3]]_2` stabilizer code (`d_b = 3`). -/
theorem exists_bob_8_2_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 8)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 8))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin 8))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + 2 = Fintype.card (Fin 8) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf4Cols hαβ (by omega) cols8Binary 4 1 0 rfl rfl rfl (by decide) rfl rfl rfl
    (by decide)

/-- Constructive existence of the binary `[[10, 4, 3]]_2` stabilizer code (`d_b = 3`). -/
theorem exists_bob_10_4_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 10)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 10))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin 10))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + 4 = Fintype.card (Fin 10) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf4Cols hαβ (by omega) cols10Binary 4 1 0 rfl rfl rfl (by decide) rfl rfl rfl
    (by decide)

/-- Constructive existence of the binary `[[11, 5, 3]]_2` stabilizer code (`d_b = 3`). -/
theorem exists_bob_11_5_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 11)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 11))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin 11))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + 5 = Fintype.card (Fin 11) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf4Cols hαβ (by omega) cols11Binary 5 1 0 rfl rfl rfl (by decide) rfl rfl rfl
    (by decide)

/-- Constructive existence of the binary `[[12, 6, 3]]_2` stabilizer code (`d_b = 3`). -/
theorem exists_bob_12_6_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 12)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 12))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin 12))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + 6 = Fintype.card (Fin 12) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf4Cols hαβ (by omega) cols12Binary 4 1 0 rfl rfl rfl (by decide) rfl rfl rfl
    (by decide)

/-- Constructive existence of the binary `[[14, 8, 3]]_2` stabilizer code (`d_b = 3`). -/
theorem exists_bob_14_8_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 14)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 14))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin 14))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + 8 = Fintype.card (Fin 14) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf4Cols hαβ (by omega) cols14Binary 4 1 0 rfl rfl rfl (by decide) rfl rfl rfl
    (by decide)

/-- Constructive existence of the binary `[[16, 10, 3]]_2` stabilizer code (`d_b = 3`). -/
theorem exists_bob_16_10_3_binary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 16)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin 16))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin 16))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + 10 = Fintype.card (Fin 16) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf4Cols hαβ (by omega) cols16Binary 4 1 0 rfl rfl rfl (by decide) rfl rfl rfl
    (by decide)

end ConcreteBinaryCodes

/-! ### 3. Concrete Ternary `[[m, c, 3]]_3` Stabilizer Codes -/

section ConcreteTernaryCodes

private def ternaryCheckXOfCols {m : ℕ} (cols : Fin m → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3)
    (i : Fin 4) (j : Fin m) : ZMod 3 :=
  match i with | 0 => (cols j).1 | 1 => -(cols j).2.1 | 2 => (cols j).2.2.1 | 3 => -(cols j).2.2.2

private def ternaryCheckZOfCols {m : ℕ} (cols : Fin m → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3)
    (i : Fin 4) (j : Fin m) : ZMod 3 :=
  match i with | 0 => (cols j).2.1 | 1 => (cols j).1 | 2 => (cols j).2.2.2 | 3 => (cols j).2.2.1

private def cols6Ternary : Fin 6 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
  | 0 => (0, 1, 0, 0) | 1 => (0, 0, 0, 1) | 2 => (1, 1, 2, 1)
  | 3 => (1, 1, 1, 2) | 4 => (1, 1, 1, 1) | 5 => (1, 1, 2, 2)

private def cols8Ternary : Fin 8 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
  | 0 => (0, 1, 0, 0) | 1 => (0, 0, 0, 1) | 2 => (0, 1, 2, 0) | 3 => (1, 1, 1, 2)
  | 4 => (0, 1, 0, 1) | 5 => (1, 1, 0, 2) | 6 => (0, 1, 1, 1) | 7 => (0, 1, 0, 2)

private def cols10Ternary : Fin 10 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
  | 0 => (0, 1, 0, 0) | 1 => (0, 0, 0, 1) | 2 => (0, 1, 2, 0) | 3 => (0, 1, 1, 0)
  | 4 => (0, 1, 0, 1) | 5 => (0, 1, 2, 1) | 6 => (0, 1, 1, 1) | 7 => (1, 1, 2, 2)
  | 8 => (1, 1, 1, 0) | 9 => (1, 1, 0, 1)

private lemma exists_bob_of_gf9Cols {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β)
    {m : ℕ} (hm : 4 < m) (cols : Fin m → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3)
    (hb0 : cols ⟨0, by omega⟩ = (0, 1, 0, 0)) (hb1 : cols ⟨1, by omega⟩ = (0, 0, 0, 1))
    (a2 b2 : ZMod 3) (ha2b2 : a2 ≠ 0 ∨ b2 ≠ 0)
    (horth : ∀ i : Fin 4, (-ternaryCheckXOfCols cols i ⟨0, by omega⟩) +
      ternaryCheckZOfCols cols i ⟨1, by omega⟩ +
      (a2 * ternaryCheckZOfCols cols i ⟨2, by omega⟩ -
        b2 * ternaryCheckXOfCols cols i ⟨2, by omega⟩) = 0)
    (h4a : (cols ⟨4, by omega⟩).1 ≠ 2) (h4d : (cols ⟨4, by omega⟩).2.2.2 = 1)
    (hchk : (∀ i₁ i₂ : Fin 4, ∑ j : Fin m,
        (ternaryCheckXOfCols cols i₁ j * ternaryCheckZOfCols cols i₂ j -
          ternaryCheckZOfCols cols i₁ j * ternaryCheckXOfCols cols i₂ j) = 0) ∧
      (∀ j : Fin m,
        (ternaryCheckXOfCols cols 0 j * ternaryCheckZOfCols cols 1 j -
          ternaryCheckZOfCols cols 0 j * ternaryCheckXOfCols cols 1 j ≠ 0) ∨
        (ternaryCheckXOfCols cols 2 j * ternaryCheckZOfCols cols 3 j -
          ternaryCheckZOfCols cols 2 j * ternaryCheckXOfCols cols 3 j ≠ 0)) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        col2Det4 (ternaryCheckXOfCols cols) (ternaryCheckZOfCols cols) 0 1 2 3 j₁ j₂ ≠ 0)) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)))
      (Sb : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin m))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 3) (Fin m))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 3) Sb + (m - 4) = Fintype.card (Fin m) ∧
      stabilizerDistance hαβ 𝒮b = 3 := by
  let HX := ternaryCheckXOfCols cols; let HZ := ternaryCheckZOfCols cols
  let wit : SymplecticSpace (ZMod 3) (Fin m) := witnessOnThree m 0 1 1 0 a2 b2
  have hwit_orth : ∀ i : Fin 4, ∑ j : Fin m, (wit.1 j * HZ i j - wit.2 j * HX i j) = 0 := by
    intro i
    rw [sum_fin_of_ge_three (by omega) _ fun j hj ↦ by
      rw [witnessOnThree_fst_of_ge hj, witnessOnThree_snd_of_ge hj, zero_mul, zero_mul, sub_zero]]
    have hw0 : wit.1 ⟨0, by omega⟩ = 0 ∧ wit.2 ⟨0, by omega⟩ = 1 := by simp [wit, witnessOnThree]
    have hw1 : wit.1 ⟨1, by omega⟩ = 1 ∧ wit.2 ⟨1, by omega⟩ = 0 := by simp [wit, witnessOnThree]
    have hw2 : wit.1 ⟨2, by omega⟩ = a2 ∧ wit.2 ⟨2, by omega⟩ = b2 := by
      simp [wit, witnessOnThree]
    rw [hw0.1, hw0.2, hw1.1, hw1.2, hw2.1, hw2.2]
    simpa [HX, HZ] using horth i
  have hwit_not : ∀ g : Fin 4 → ZMod 3,
      ∑ i : Fin 4, g i • symplecticCheckRow HX HZ i ≠ wit := by
    intro g hg
    have hX : ∀ j : Fin m, ∑ i : Fin 4, g i * HX i j = wit.1 j := fun j ↦ by
      simpa [symplecticCheckRow, Prod.fst_sum, Finset.sum_apply, smul_eq_mul] using
        congrFun (congrArg Prod.fst hg) j
    have hZ : ∀ j : Fin m, ∑ i : Fin 4, g i * HZ i j = wit.2 j := fun j ↦ by
      simpa [symplecticCheckRow, Prod.snd_sum, Finset.sum_apply, smul_eq_mul] using
        congrFun (congrArg Prod.snd hg) j
    have hg0 : g 0 = 1 := by
      have hw : wit.2 ⟨0, by omega⟩ = 1 := by simp [wit, witnessOnThree]
      simpa [Fin.sum_univ_four, HZ, ternaryCheckZOfCols, hb0, hw] using hZ ⟨0, by omega⟩
    have hg1 : g 1 = 0 := by
      have hw : wit.1 ⟨0, by omega⟩ = 0 := by simp [wit, witnessOnThree]
      simpa [Fin.sum_univ_four, HX, ternaryCheckXOfCols, hb0, hw] using hX ⟨0, by omega⟩
    have hg2 : g 2 = 0 := by
      have hw : wit.2 ⟨1, by omega⟩ = 0 := by simp [wit, witnessOnThree]
      simpa [Fin.sum_univ_four, HZ, ternaryCheckZOfCols, hb1, hw] using hZ ⟨1, by omega⟩
    have hg3 : g 3 = -1 := by
      have hw : wit.1 ⟨1, by omega⟩ = 1 := by simp [wit, witnessOnThree]
      have h' : -g 3 = 1 := by
        simpa [Fin.sum_univ_four, HX, ternaryCheckXOfCols, hb1, hw] using hX ⟨1, by omega⟩
      exact neg_eq_iff_eq_neg.mp h'
    have hX4 := hX ⟨4, by omega⟩
    have hw4 : wit.1 ⟨4, by omega⟩ = 0 := witnessOnThree_fst_of_ge (by simp)
    simp only [Fin.sum_univ_four, HX, ternaryCheckXOfCols, hg0, hg1, hg2, hg3, h4d, hw4,
      one_mul, zero_mul, add_zero, neg_mul, neg_neg] at hX4
    exact h4a (by linear_combination hX4 - (by decide : (3 : ZMod 3) = 0))
  have hwit_wt : symplecticWeight wit = 3 :=
    symplecticWeight_witnessOnThree (by omega) (Or.inr one_ne_zero)
      (Or.inl one_ne_zero) ha2b2
  obtain ⟨𝒮b, Sb, hSb, hcomm, hfree, hiso', hdim, hdist⟩ :=
    exists_stabilizer_eq_three_of_parityCheck hαβ hm HX HZ hchk.1
      (fun g hX hZ i ↦ by
        have hg0 : g 0 = 0 := by
          simpa [Fin.sum_univ_four, HZ, ternaryCheckZOfCols, hb0] using hZ ⟨0, by omega⟩
        have hg1 : g 1 = 0 := by
          simpa [Fin.sum_univ_four, HX, ternaryCheckXOfCols, hb0] using hX ⟨0, by omega⟩
        have hg2 : g 2 = 0 := by
          simpa [Fin.sum_univ_four, HZ, ternaryCheckZOfCols, hb1] using hZ ⟨1, by omega⟩
        have hg3 : g 3 = 0 := by
          simpa [Fin.sum_univ_four, HX, ternaryCheckXOfCols, hb1] using hX ⟨1, by omega⟩
        fin_cases i <;> assumption)
      (fun j _ _ h ↦ by
        rcases hchk.2.1 j with h01 | h23
        · exact col1_of_det2 HX HZ h01 h
        · exact col1_of_det2 HX HZ h23 h)
      (fun j₁ j₂ hne _ _ _ _ h ↦ col2_of_det4 HX HZ 0 1 2 3 (hchk.2.2 j₁ j₂ hne) h)
      wit hwit_orth hwit_not hwit_wt
  exact ⟨𝒮b, Sb, hSb, hcomm, hfree, hiso', by rw [hdim, Fintype.card_fin]; omega, hdist⟩

/-- Constructive existence of the ternary `[[6, 2, 3]]_3` stabilizer code (`d_b = 3`). -/
theorem exists_bob_6_2_3_ternary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 6)))
      (Sb : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin 6))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 3) (Fin 6))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 3) Sb + 2 = Fintype.card (Fin 6) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf9Cols hαβ (by omega) cols6Ternary rfl rfl 1 1 (Or.inl one_ne_zero)
    (fun i ↦ by fin_cases i <;> decide) (by decide) rfl (by decide)

/-- Constructive existence of the ternary `[[8, 4, 3]]_3` stabilizer code (`d_b = 3`). -/
theorem exists_bob_8_4_3_ternary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 8)))
      (Sb : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin 8))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 3) (Fin 8))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 3) Sb + 4 = Fintype.card (Fin 8) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf9Cols hαβ (by omega) cols8Ternary rfl rfl 0 2 (Or.inr (by decide))
    (fun i ↦ by fin_cases i <;> decide) (by decide) rfl (by decide)

/-- Constructive existence of the ternary `[[10, 6, 3]]_3` stabilizer code (`d_b = 3`). -/
theorem exists_bob_10_6_3_ternary {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β) :
    ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin 10)))
      (Sb : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin 10))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 3) (Fin 10))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 3) Sb + 6 = Fintype.card (Fin 10) ∧
      stabilizerDistance hαβ 𝒮b = 3 :=
  exists_bob_of_gf9Cols hαβ (by omega) cols10Ternary rfl rfl 0 2 (Or.inr (by decide))
    (fun i ↦ by fin_cases i <;> decide) (by decide) rfl (by decide)

end ConcreteTernaryCodes

/-! ### 4. Shared Combination & GF(4)-Symplectic EA Subspace Helpers -/

section CombinationHelpers

/-- Combine any Alice EA-stabilizer `(𝒮, S)` with an explicit Bob stabilizer witness `(𝒮b, Sb)`. -/
theorem combine_with_bob_witness
    {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (𝒮 : Subgroup (Matrix.quditPauliGroup α β JA)) (S : Submodule F (SymplecticSpace F JA))
    (hS : pauliTau hαβ '' (𝒮 : Set _) = (S : Set (SymplecticSpace F JA)))
    {l c : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (hbob : ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
      (Sb : Submodule F (SymplecticSpace F JB)),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace F JB)) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank F Sb + c = Fintype.card JB ∧
      stabilizerDistance hαβ 𝒮b = 3) :
    ∃ Q : EAQECCNe hαβ JA JB,
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.aliceStabilizer = 𝒮 ∧ Q.numEbits = c ∧ Q.bobLogicalDim = c ∧
      Q.codeDim = Fintype.card JA - c - l ∧ stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  obtain ⟨𝒮b, Sb, hSb, hb_comm, hb_free, _, hdimSb, hdist_b⟩ := hbob
  have hprop : IsProperlyMatchingSubgroup hαβ 𝒮 𝒮b :=
    isProperlyMatchingSubgroup_of_subspace hαβ S hS hl hdimS 𝒮b Sb hSb hb_comm hb_free hdimSb
  obtain ⟨Q, hQ1, hQ2, _, _, hQ6, hQ7, hQ8⟩ :=
    theorem_3_subspace_eaqeccNe hαβ 𝒮 S hS hl hdimS 𝒮b Sb hSb hb_comm hb_free hdimSb le_rfl
  exact ⟨Q, hQ1 ▸ hQ2 ▸ ⟨isMatchingSubgroup_of_properlyMatching hαβ hprop, hdist_b.ge⟩,
    hQ1 ▸ hQ2 ▸ hprop, hQ1, hQ6, hQ7, hQ8, hQ2 ▸ hdist_b⟩

/-- Combine any symplectic Alice subspace `S` with an explicit Bob stabilizer witness `(𝒮b, Sb)`. -/
theorem combine_symplecticSubspace_with_bob
    {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
    [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (S : Submodule F (SymplecticSpace F JA))
    {l c d : ℕ} (hl : Module.finrank F (symplecticRadical S) = l)
    (hdimS : Module.finrank F S = l + 2 * c)
    (hdist : ∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → d ≤ symplecticWeight w)
    (hwit : ∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = d)
    (hbob : ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
      (Sb : Submodule F (SymplecticSpace F JB)),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace F JB)) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank F Sb + c = Fintype.card JB ∧
      stabilizerDistance hαβ 𝒮b = 3) :
    ∃ Q : EAQECCNe hαβ JA JB,
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = c ∧ Q.bobLogicalDim = c ∧ Q.codeDim = Fintype.card JA - c - l ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) =
        Nat.card F ^ (Fintype.card JA - c - l) ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = d ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let 𝒮 : Subgroup (Matrix.quditPauliGroup α β JA) :=
    pauliTauComap hαβ (S.restrictScalars (ZMod p))
  have hS_tau : pauliTau hαβ '' (𝒮 : Set _) = (S : Set (SymplecticSpace F JA)) := by
    ext x; simp only [Set.mem_image, SetLike.mem_coe, 𝒮, mem_pauliTauComap_iff,
      Submodule.restrictScalars_mem]
    exact ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx, fun hx ↦ ⟨pauliLiftGroupElem x,
      by rwa [pauliTau_pauliLiftGroupElem], pauliTau_pauliLiftGroupElem hαβ x⟩⟩
  obtain ⟨Q, hfaith, hprop, hQ_alice, hQ_ebits, hQ_bobDim, hQ_codeDim, hQ_bobDist⟩ :=
    combine_with_bob_witness hαβ 𝒮 S hS_tau hl hdimS hbob
  refine ⟨Q, hfaith, hprop, hQ_ebits, hQ_bobDim, hQ_codeDim,
    by rw [Q.finrank_joint_stabilizerCodeSpace, hQ_codeDim], ?_, hQ_bobDist⟩
  rw [hQ_alice]
  obtain ⟨_, _, _, _, _, hAI_tau, _, _, _, _⟩ := pauli_subgroup_decomp hαβ 𝒮 S hS_tau
  obtain ⟨w₀, hw₀_dual, hw₀_notI, hw₀_wt⟩ := hwit
  let U₀ : Matrix.quditPauliGroup α β JA := pauliLiftGroupElem (α := α) (β := β) w₀
  have hU₀_tau : pauliTau hαβ U₀ = w₀ := pauliTau_pauliLiftGroupElem hαβ w₀
  have hU₀_cent : U₀ ∈ pauliCentralizer 𝒮 := by
    rwa [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS_tau, hU₀_tau]
  have hU₀_not : pauliTau hαβ U₀ ∉
      pauliTau hαβ '' ((𝒮 ⊓ pauliCentralizer 𝒮 : Subgroup _) : Set _) := by
    rwa [hAI_tau, hU₀_tau]
  refine le_antisymm
    ((by rw [pauliWeight_def, hU₀_tau, hw₀_wt] : pauliWeight hαβ U₀ = d) ▸
      eaStabilizerDistance_le_of_mem hαβ 𝒮 hU₀_cent hU₀_not)
    (le_eaStabilizerDistance_of_forall hαβ 𝒮
      ⟨pauliWeight hαβ U₀, U₀, hU₀_cent, hU₀_not, rfl⟩ fun U hU_cent hU_not ↦ by
        rw [pauliWeight_def]
        exact hdist (pauliTau hαβ U)
          ((pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S hS_tau U).mp hU_cent)
          (by rwa [← SetLike.mem_coe, ← hAI_tau]))

/-- Construct a binary symplectic EA subspace `S` of radical dimension `l`, total dimension
`l + 2c`, and exact minimum EA distance `d` from dual check rows `(dualX, dualZ)`. -/
theorem exists_binary_ea_subspace_of_dualRows
    {n r l c d : ℕ} (hdim : 2 * n - r = l + 2 * c) (dualX dualZ : Fin r → Fin n → ZMod 2)
    (hli : ∀ g : Fin r → ZMod 2, (∀ j : Fin n, ∑ i : Fin r, g i * dualX i j = 0) →
      (∀ j : Fin n, ∑ i : Fin r, g i * dualZ i j = 0) → ∀ i : Fin r, g i = 0)
    (radCoeffs : Fin l → Fin r → ZMod 2)
    (hrad_li : ∀ a : Fin l → ZMod 2,
      (∀ i : Fin r, ∑ k : Fin l, a k * radCoeffs k i = 0) → ∀ k : Fin l, a k = 0)
    (hrad_orth : ∀ (k : Fin l) (i₁ : Fin r), ∑ i₂ : Fin r, radCoeffs k i₂ *
      ∑ j : Fin n, (dualX i₁ j * dualZ i₂ j - dualZ i₁ j * dualX i₂ j) = 0)
    (compIdx : Fin (r - l) → Fin r)
    (hcomp_nondeg : ∀ g : Fin (r - l) → ZMod 2,
      (∀ u₁ : Fin (r - l), ∑ u₂ : Fin (r - l), g u₂ * ∑ j : Fin n,
        (dualX (compIdx u₁) j * dualZ (compIdx u₂) j -
          dualZ (compIdx u₁) j * dualX (compIdx u₂) j) = 0) → ∀ u : Fin (r - l), g u = 0)
    (hdist : ∀ g : Fin r → ZMod 2, (∃ i₁ : Fin r, ∑ i₂ : Fin r, g i₂ *
        ∑ j : Fin n, (dualX i₁ j * dualZ i₂ j - dualZ i₁ j * dualX i₂ j) ≠ 0) →
      d ≤ (Finset.univ.filter fun j : Fin n ↦
        (∑ i : Fin r, g i • dualX i j) ≠ 0 ∨ (∑ i : Fin r, g i • dualZ i j) ≠ 0).card)
    (wit : Fin r → ZMod 2)
    (hwit_nonrad : ∃ i₁ : Fin r, ∑ i₂ : Fin r, wit i₂ *
      ∑ j : Fin n, (dualX i₁ j * dualZ i₂ j - dualZ i₁ j * dualX i₂ j) ≠ 0)
    (hwit_wt : (Finset.univ.filter fun j : Fin n ↦
      (∑ i : Fin r, wit i • dualX i j) ≠ 0 ∨ (∑ i : Fin r, wit i • dualZ i j) ≠ 0).card = d) :
    ∃ S : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin n)),
      Module.finrank (ZMod 2) (symplecticRadical S) = l ∧
      Module.finrank (ZMod 2) S = l + 2 * c ∧
      (∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → d ≤ symplecticWeight w) ∧
      ∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = d := by
  classical
  let dualRows : Fin r → SymplecticSpace (ZMod 2) (Fin n) := symplecticCheckRow dualX dualZ
  let Sdual : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin n)) :=
    Submodule.span (ZMod 2) (Set.range dualRows)
  let S : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin n)) := symplecticDual Sdual
  have hdual_li : LinearIndependent (ZMod 2) dualRows := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine hli g (fun j ↦ ?_) (fun j ↦ ?_)
    · simpa [dualRows, symplecticCheckRow, Prod.fst_sum, Finset.sum_apply, mul_comm] using
        congrFun (congrArg Prod.fst hg) j
    · simpa [dualRows, symplecticCheckRow, Prod.snd_sum, Finset.sum_apply, mul_comm] using
        congrFun (congrArg Prod.snd hg) j
  have hdim_dual : Module.finrank (ZMod 2) Sdual = r := by
    rw [finrank_span_eq_card hdual_li, Fintype.card_fin]
  have hdim_S : Module.finrank (ZMod 2) S = l + 2 * c := by
    have hsum := finrank_add_finrank_symplecticDual Sdual
    rw [hdim_dual, Fintype.card_fin] at hsum; change r + Module.finrank (ZMod 2) S = 2 * n at hsum
    omega
  have hS_dual : symplecticDual S = Sdual := symplecticDual_symplecticDual Sdual
  have hrad_eq : symplecticRadical S = S ⊓ Sdual := by rw [symplecticRadical_def, hS_dual]
  have hmem_S_iff : ∀ w : SymplecticSpace (ZMod 2) (Fin n),
      w ∈ S ↔ ∀ i₁ : Fin r, symplecticInner (dualRows i₁) w = 0 := fun w ↦ by
    rw [show S = symplecticDual Sdual from rfl, mem_symplecticDual_iff]
    refine ⟨fun h i₁ ↦ ?_, fun h y hy ↦ ?_⟩
    · rw [symplecticInner_neg_swap, h (dualRows i₁) (Submodule.subset_span ⟨i₁, rfl⟩), neg_zero]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hy
      rw [symplecticInner_sum_right]; simp_rw [symplecticInner_neg_swap _ w]; simp [h]
  let radRows : Fin l → SymplecticSpace (ZMod 2) (Fin n) :=
    fun k ↦ ∑ i : Fin r, radCoeffs k i • dualRows i
  have hrad_rows_li : LinearIndependent (ZMod 2) radRows := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hswap : ∑ k : Fin l, a k • radRows k =
        ∑ i : Fin r, (∑ k : Fin l, a k * radCoeffs k i) • dualRows i := by
      simp_rw [radRows, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_smul]
    exact hrad_li a (Fintype.linearIndependent_iff.mp hdual_li _ (hswap ▸ ha))
  have hl_le_rad : l ≤ Module.finrank (ZMod 2) (symplecticRadical S) := by
    have h1 : Submodule.span (ZMod 2) (Set.range radRows) ≤ symplecticRadical S := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
      change radRows k ∈ symplecticRadical S; rw [hrad_eq, Submodule.mem_inf]
      exact ⟨(hmem_S_iff _).mpr fun i₁ ↦ by rw [symplecticInner_sum_right]; exact hrad_orth k i₁,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    have h2 := Submodule.finrank_mono h1
    rwa [finrank_span_eq_card hrad_rows_li, Fintype.card_fin] at h2
  have hrad_le_Sdual : symplecticRadical S ≤ Sdual := hrad_eq ▸ inf_le_right
  let compRows : Fin (r - l) → SymplecticSpace (ZMod 2) (Fin n) := fun u ↦ dualRows (compIdx u)
  let C_comp : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin n)) :=
    Submodule.span (ZMod 2) (Set.range compRows)
  have hcomp_li : LinearIndependent (ZMod 2) compRows := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine hcomp_nondeg g fun u₁ ↦ ?_
    have h0 := congrArg (symplecticInner (compRows u₁)) hg
    rwa [symplecticInner_zero_right, symplecticInner_sum_right] at h0
  have hdisj_comp : Disjoint (symplecticRadical S) C_comp := by
    rw [Submodule.disjoint_def]; intro x hx_rad hx_comp
    obtain ⟨g, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hx_comp
    have hg0 : ∀ u : Fin (r - l), g u = 0 := hcomp_nondeg g fun u₁ ↦ by
      have h0 := (hmem_S_iff _).mp (hrad_eq ▸ hx_rad).1 (compIdx u₁)
      rwa [symplecticInner_sum_right] at h0
    simp [hg0]
  have hCcomp_le : C_comp ≤ Sdual :=
    Submodule.span_le.mpr (by rintro _ ⟨u, rfl⟩; exact Submodule.subset_span ⟨compIdx u, rfl⟩)
  have hfin_rad : Module.finrank (ZMod 2) (symplecticRadical S) = l := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (symplecticRadical S) C_comp
    have hle := Submodule.finrank_mono (sup_le hrad_le_Sdual hCcomp_le)
    have hr := Submodule.finrank_mono hrad_le_Sdual
    rw [disjoint_iff.mp hdisj_comp, finrank_bot, add_zero,
      finrank_span_eq_card hcomp_li, Fintype.card_fin] at hadd
    omega
  have hwt_eq : ∀ g : Fin r → ZMod 2,
      symplecticWeight (∑ i : Fin r, g i • dualRows i) =
        (Finset.univ.filter fun j : Fin n ↦
          (∑ i : Fin r, g i • dualX i j) ≠ 0 ∨ (∑ i : Fin r, g i • dualZ i j) ≠ 0).card :=
    fun g ↦ by
      rw [symplecticWeight_def]; refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
      simp [Finset.mem_filter, dualRows, symplecticCheckRow, Prod.fst_sum, Prod.snd_sum,
        Finset.sum_apply]
  refine ⟨S, hfin_rad, hdim_S, fun w hw_dual hw_not ↦ ?_, ?_⟩
  · rw [hS_dual] at hw_dual
    obtain ⟨g, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hw_dual
    have hnot_S : (∑ i : Fin r, g i • dualRows i) ∉ S := fun hmem ↦
      hw_not (hrad_eq ▸ ⟨hmem, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩)
    rw [hmem_S_iff] at hnot_S; push Not at hnot_S; obtain ⟨i₁, hi₁⟩ := hnot_S
    rw [symplecticInner_sum_right] at hi₁; rw [hwt_eq g]; exact hdist g ⟨i₁, hi₁⟩
  · let w₀ : SymplecticSpace (ZMod 2) (Fin n) := ∑ i : Fin r, wit i • dualRows i
    refine ⟨w₀, hS_dual ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun hw₀_rad ↦ ?_, ?_⟩
    · obtain ⟨i₁, hi₁⟩ := hwit_nonrad
      have h0 := (hmem_S_iff w₀).mp (hrad_eq ▸ hw₀_rad).1 i₁
      rw [symplecticInner_sum_right] at h0; exact hi₁ h0
    · rw [hwt_eq wit, hwit_wt]

end CombinationHelpers

end Papers.arxiv_2605_23119
