module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deguang Han, Shankhadeep Mondal, Kai Liu,
   Omar Nour, "Vanishing Moment Dilations and Applications to Balanced and Graph Frames",
   arXiv:2610.11043, https://arxiv.org/abs/2610.11043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Order.Partition.Finpartition

/-!
# Linear Connectedness of Finite Vector Families

Formalization of linear connectedness for finite vector families and frames, pairwise linear
connectedness along minimal linear dependencies (circuits), and the equivalence between the two
notions for families of nonzero vectors.

## Main declarations

* `FiniteFrame.IsLinearlyConnected`, `FiniteFrame.isLinearlyConnected_def`,
  `FiniteFrame.isLinearlyConnected_iff`, `FiniteFrame.isLinearlyConnected_iff_compl`,
  `FiniteFrame.isLinearlyConnected_iff_set`, `FiniteFrame.isLinearlyConnected_subsingleton`,
  `FiniteFrame.isLinearlyConnected_comp_equiv`, `FiniteFrame.isLinearlyConnected_comp_of_injective`,
  `FiniteFrame.isLinearlyConnected_comp_linearEquiv`,
  `FiniteFrame.IsLinearlyConnected.ne_zero_of_nontrivial`: linear connectedness and invariances.
* `FiniteFrame.LinearlyConnectedRel`, `FiniteFrame.linearlyConnectedRel_def`,
  `FiniteFrame.linearlyConnectedRel_iff`, `FiniteFrame.linearlyConnectedRel_iff_insert`,
  `FiniteFrame.LinearlyConnectedRel.ne_zero_left`, `FiniteFrame.LinearlyConnectedRel.ne_zero_right`,
  `FiniteFrame.linearlyConnectedRel_refl`, `FiniteFrame.linearlyConnectedRel_symm`,
  `FiniteFrame.linearlyConnectedRel_comm`, `FiniteFrame.linearlyConnectedRel_trans`,
  `FiniteFrame.linearlyConnectedRel_comp_linearEquiv`,
  `FiniteFrame.isLinearlyConnected_iff_forall_linearlyConnectedRel`: pairwise `F`-connectedness
  and its equivalence to `IsLinearlyConnected` for families of nonzero vectors.

## Source correspondence

Corresponds to `main.tex`:
* Lines 1641--1643: `FiniteFrame.IsLinearlyConnected`.
* Lines 1645--1647: `FiniteFrame.LinearlyConnectedRel` and
  `FiniteFrame.isLinearlyConnected_iff_forall_linearlyConnectedRel`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2610_11043

open FiniteFrame
open scoped InnerProductSpace DirectSum

/-! ### Finset Linear-Independence and Circuit Helpers -/

section Helpers

variable {𝕜 E ι : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

private lemma linearIndependent_set_coe_iff_finset (F : ι → E) (T : Finset ι) :
    LinearIndependent 𝕜 (fun k : (T : Set ι) ↦ F k.1) ↔
      LinearIndependent 𝕜 (fun k : T ↦ F k.1) := by
  classical
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  let e : T ≃ (T : Set ι) := (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe).symm
  exact ⟨fun h g hg x ↦ h (g ∘ e.symm)
      (by rw [← hg]; exact e.symm.sum_comp (fun y ↦ g (e.symm y) • F y.1)) (e x),
    fun h g hg x ↦ h (g ∘ e)
      (by rw [← hg]; exact e.sum_comp (fun y ↦ g (e y) • F y.1)) (e.symm x)⟩

/-- Characterization of linear independence of `{F k | k ∈ T}` via `Finset` sums. -/
theorem linearIndependent_coe_finset_iff (F : ι → E) (T : Finset ι) :
    LinearIndependent 𝕜 (fun k : (T : Set ι) ↦ F k.1) ↔
      ∀ g : ι → 𝕜, ∑ k ∈ T, g k • F k = 0 → ∀ k ∈ T, g k = 0 := by
  classical
  rw [linearIndependent_set_coe_iff_finset, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg k hk
    rw [← Finset.sum_coe_sort T (fun x ↦ g x • F x)] at hg
    exact h (fun x ↦ g x.1) hg ⟨k, hk⟩
  · intro h g hg x
    let g' : ι → 𝕜 := fun k ↦ if hk : k ∈ T then g ⟨k, hk⟩ else 0
    have hg' : ∑ k ∈ T, g' k • F k = 0 := by
      rw [← Finset.sum_coe_sort T (fun k ↦ g' k • F k), ← hg]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [g']; split_ifs with hy
      · rfl
      · exact absurd y.2 hy
    simpa [g', x.2] using h g' hg' x.1 x.2

private lemma not_linearIndependent_coe_finset_iff (F : ι → E) (T : Finset ι) :
    ¬ LinearIndependent 𝕜 (fun k : (T : Set ι) ↦ F k.1) ↔
      ∃ g : ι → 𝕜, ∑ k ∈ T, g k • F k = 0 ∧ ∃ k ∈ T, g k ≠ 0 := by
  rw [linearIndependent_coe_finset_iff]; push Not; rfl

/-- A nonempty `Finset` `C` is a circuit of `F` if `{F k | k ∈ C}` is linearly dependent while
every proper subset `C.erase x` is linearly independent. -/
def IsCircuit [DecidableEq ι] (F : ι → E) (C : Finset ι) : Prop :=
  C.Nonempty ∧ ¬ LinearIndependent 𝕜 (fun k : (C : Set ι) ↦ F k.1) ∧
    ∀ x ∈ C, LinearIndependent 𝕜 (fun k : ((C.erase x : Finset ι) : Set ι) ↦ F k.1)

private lemma IsCircuit.subset_eq [DecidableEq ι] {F : ι → E} {C₁ C₂ : Finset ι}
    (h₁ : IsCircuit (𝕜 := 𝕜) F C₁) (h₂ : IsCircuit (𝕜 := 𝕜) F C₂) (hsub : C₁ ⊆ C₂) :
    C₁ = C₂ := by
  by_contra hne
  obtain ⟨x, hx2, hx1⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hsub' : C₁ ⊆ C₂.erase x := Finset.subset_erase.mpr ⟨hsub, hx1⟩
  have hli : LinearIndependent 𝕜 (fun k : (C₁ : Set ι) ↦ F k.1) := by
    rw [linearIndependent_coe_finset_iff]; intro g hg k hk
    let g' : ι → 𝕜 := fun y ↦ if y ∈ C₁ then g y else 0
    have hg' : ∑ y ∈ C₂.erase x, g' y • F y = 0 := by
      rw [← Finset.sum_subset hsub' (fun y _ hy1 ↦ by simp [g', hy1]), ← hg]
      exact Finset.sum_congr rfl fun y hy ↦ by simp [g', hy]
    simpa [g', hk] using
      (linearIndependent_coe_finset_iff F (C₂.erase x)).mp (h₂.2.2 x hx2) g' hg' k (hsub' hk)
  exact h₁.2.1 hli

private lemma IsCircuit.exists_coeffs [DecidableEq ι] {F : ι → E} {C : Finset ι}
    (hC : IsCircuit (𝕜 := 𝕜) F C) :
    ∃ α : ι → 𝕜, (∀ x ∈ C, α x ≠ 0) ∧ (∀ x, x ∉ C → α x = 0) ∧
      ∑ x ∈ C, α x • F x = 0 := by
  obtain ⟨g, hg0, k₀, hk₀, hgk₀⟩ := (not_linearIndependent_coe_finset_iff F C).mp hC.2.1
  let α : ι → 𝕜 := fun x ↦ if x ∈ C then g x else 0
  have hα0 : ∑ x ∈ C, α x • F x = 0 := by
    rw [← hg0]; exact Finset.sum_congr rfl fun x hx ↦ by simp [α, hx]
  refine ⟨α, fun x hx hαx ↦ ?_, fun x hx ↦ by simp [α, hx], hα0⟩
  have hgx0 : g x = 0 := by simpa [α, hx] using hαx
  have hkx : k₀ ≠ x := fun h ↦ hgk₀ (h ▸ hgx0)
  have hsum_er : ∑ z ∈ C.erase x, α z • F z = 0 := by
    have hadd := Finset.add_sum_erase C (fun z ↦ α z • F z) hx
    rw [hαx, zero_smul, zero_add] at hadd; exact hadd.trans hα0
  have hzero := (linearIndependent_coe_finset_iff F (C.erase x)).mp (hC.2.2 x hx) α hsum_er
    k₀ (Finset.mem_erase.mpr ⟨hkx, hk₀⟩)
  exact hgk₀ (by simpa [α, hk₀] using hzero)

private lemma cancel_coeff_sum [DecidableEq ι] {F : ι → E} {A : Finset ι} {α δ : ι → 𝕜} {y : ι}
    (hy : y ∈ A) (hδy : δ y ≠ 0) (hδsum : ∑ a ∈ A, δ a • F a = 0) :
    ∑ a ∈ A.erase y, (α a - (α y * (δ y)⁻¹) * δ a) • F a = ∑ a ∈ A, α a • F a := by
  have hadd := Finset.add_sum_erase A (fun a ↦ (α a - (α y * (δ y)⁻¹) * δ a) • F a) hy
  have hy0 : (α y - (α y * (δ y)⁻¹) * δ y) • F y = 0 := by
    simp only [mul_assoc, inv_mul_cancel₀ hδy, mul_one, sub_self, zero_smul]
  have hsub : ∑ x ∈ A, (α x - (α y * (δ y)⁻¹) * δ x) • F x =
      ∑ x ∈ A, α x • F x - (α y * (δ y)⁻¹) • ∑ x ∈ A, δ x • F x := by
    simp only [sub_smul, Finset.sum_sub_distrib, smul_smul, Finset.smul_sum]
  rw [hy0, zero_add] at hadd
  rw [hadd, hsub, hδsum, smul_zero, sub_zero]

private lemma sum_erase_eq_zero_of_sum_eq_zero [DecidableEq ι] {F : ι → E} {A : Finset ι}
    {δ : ι → 𝕜} {x : ι} (hx0 : δ x = 0) (her : ∑ a ∈ A.erase x, δ a • F a = 0) :
    ∑ a ∈ A, δ a • F a = 0 := by
  by_cases hxA : x ∈ A
  · have hadd := Finset.add_sum_erase A (fun a ↦ δ a • F a) hxA
    rw [hx0, zero_smul, zero_add] at hadd; exact hadd.symm.trans her
  · simpa [Finset.erase_eq_of_notMem hxA] using her

private lemma exists_circuit_subset_of_sum_eq_zero [DecidableEq ι] {F : ι → E} {i : ι} :
    ∀ n : ℕ, ∀ D : Finset ι, D.card ≤ n → ∀ α : ι → 𝕜,
      i ∈ D → α i ≠ 0 → ∑ x ∈ D, α x • F x = 0 →
      ∃ C ⊆ D, IsCircuit (𝕜 := 𝕜) F C ∧ i ∈ C := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hDcard α hiD hαi hsum
    let D' := D.filter (fun x ↦ α x ≠ 0)
    have hD'sub : D' ⊆ D := Finset.filter_subset _ D
    have hiD' : i ∈ D' := Finset.mem_filter.mpr ⟨hiD, hαi⟩
    have hD'card : D'.card ≤ n := (Finset.card_le_card hD'sub).trans hDcard
    have hD'sum : ∑ x ∈ D', α x • F x = 0 := by
      rw [← hsum]; exact Finset.sum_subset hD'sub fun x hx hx' ↦ by
        have hz : α x = 0 := by by_contra hne; exact hx' (Finset.mem_filter.mpr ⟨hx, hne⟩)
        simp [hz]
    by_cases hli : ∀ x ∈ D', LinearIndependent 𝕜 (fun k : ((D'.erase x : Finset ι) : Set ι) ↦ F k.1)
    · exact ⟨D', hD'sub, ⟨⟨i, hiD'⟩, (not_linearIndependent_coe_finset_iff F D').mpr
        ⟨α, hD'sum, i, hiD', hαi⟩, hli⟩, hiD'⟩
    · push Not at hli; obtain ⟨y, hyD', hnotli⟩ := hli
      obtain ⟨β, hβsum, z, hz_er, hβz⟩ :=
        (not_linearIndependent_coe_finset_iff F (D'.erase y)).mp hnotli
      let β' : ι → 𝕜 := fun x ↦ if x ∈ D'.erase y then β x else 0
      have hβ'sum : ∑ x ∈ D'.erase y, β' x • F x = 0 := by
        rw [← hβsum]; exact Finset.sum_congr rfl fun x hx ↦ by
          dsimp [β']; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
      have hβ'z : β' z ≠ 0 := by
        dsimp [β']; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hz_er hn]; exact hβz
      by_cases hβ'i : β' i ≠ 0
      · have hi_er : i ∈ D'.erase y := by
          by_contra hm; apply hβ'i; dsimp [β']; exact ite_eq_right_iff.mpr fun hn ↦ absurd hn hm
        obtain ⟨C, hCsub, hCcirc, hiC⟩ := ih (D'.erase y).card
          (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hyD') hD'card)
          (D'.erase y) le_rfl β' hi_er hβ'i hβ'sum
        exact ⟨C, hCsub.trans ((Finset.erase_subset y D').trans hD'sub), hCcirc, hiC⟩
      · rw [not_not] at hβ'i
        have hzD' : z ∈ D' := Finset.erase_subset y D' hz_er
        have hα'sum := (cancel_coeff_sum (α := α) hzD' hβ'z
          (sum_erase_eq_zero_of_sum_eq_zero (by simp [β']) hβ'sum)).trans hD'sum
        let α' : ι → 𝕜 := fun x ↦ α x - (α z * (β' z)⁻¹) * β' x
        have hα'z : α' z = 0 := by
          simp only [α', mul_assoc, inv_mul_cancel₀ hβ'z, mul_one, sub_self]
        have hα'i : α' i ≠ 0 := by simpa [α', hβ'i] using hαi
        obtain ⟨C, hCsub, hCcirc, hiC⟩ := ih (D'.erase z).card
          (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hzD') hD'card) (D'.erase z) le_rfl α'
          (Finset.mem_erase.mpr ⟨fun h ↦ hα'i (h ▸ hα'z), hiD'⟩) hα'i hα'sum
        exact ⟨C, hCsub.trans ((Finset.erase_subset z D').trans hD'sub), hCcirc, hiC⟩

private lemma exists_circuit_subset_sdiff_mem [DecidableEq ι] {F : ι → E} {C₁ C₂ : Finset ι}
    {i j : ι} (h₁ : IsCircuit (𝕜 := 𝕜) F C₁) (h₂ : IsCircuit (𝕜 := 𝕜) F C₂)
    (hi1 : i ∈ C₁) (hi2 : i ∉ C₂) (hj1 : j ∈ C₁) (hj2 : j ∈ C₂) :
    ∃ C₃ ⊆ (C₁ ∪ C₂).erase j, IsCircuit (𝕜 := 𝕜) F C₃ ∧ i ∈ C₃ := by
  obtain ⟨α, hα_ne, hα_out, hα_sum⟩ := h₁.exists_coeffs
  obtain ⟨β, hβ_ne, hβ_out, hβ_sum⟩ := h₂.exists_coeffs
  let γ : ι → 𝕜 := fun x ↦ (α j)⁻¹ * α x - (β j)⁻¹ * β x
  have hγj : γ j = 0 := by simp [γ, inv_mul_cancel₀ (hα_ne j hj1), inv_mul_cancel₀ (hβ_ne j hj2)]
  have hγi : γ i ≠ 0 := by simp [γ, hβ_out i hi2, hα_ne i hi1, hα_ne j hj1]
  have hsum_union : ∑ x ∈ C₁ ∪ C₂, γ x • F x = 0 := by
    have hα_u : ∑ x ∈ C₁ ∪ C₂, ((α j)⁻¹ * α x) • F x = 0 := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun x _ hx ↦ by simp [hα_out x hx])]
      simp only [← smul_smul, ← Finset.smul_sum, hα_sum, smul_zero]
    have hβ_u : ∑ x ∈ C₁ ∪ C₂, ((β j)⁻¹ * β x) • F x = 0 := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun x _ hx ↦ by simp [hβ_out x hx])]
      simp only [← smul_smul, ← Finset.smul_sum, hβ_sum, smul_zero]
    simp only [γ, sub_smul, Finset.sum_sub_distrib, hα_u, hβ_u, sub_zero]
  have hsum_er : ∑ x ∈ (C₁ ∪ C₂).erase j, γ x • F x = 0 := by
    have hadd := Finset.add_sum_erase (C₁ ∪ C₂) (fun x ↦ γ x • F x) (Finset.mem_union_left C₂ hj1)
    rw [hγj, zero_smul, zero_add] at hadd; exact hadd.trans hsum_union
  exact exists_circuit_subset_of_sum_eq_zero ((C₁ ∪ C₂).erase j).card ((C₁ ∪ C₂).erase j) le_rfl γ
    (Finset.mem_erase.mpr ⟨fun h ↦ hi2 (h ▸ hj2), Finset.mem_union_left C₂ hi1⟩) hγi hsum_er

private lemma exists_circuit_mem_of_circuits [DecidableEq ι] {F : ι → E} {i k : ι} :
    ∀ n : ℕ, ∀ C₁ C₂ : Finset ι, (C₁ ∪ C₂).card ≤ n →
      IsCircuit (𝕜 := 𝕜) F C₁ → IsCircuit (𝕜 := 𝕜) F C₂ →
      (C₁ ∩ C₂).Nonempty → i ∈ C₁ → k ∈ C₂ →
      ∃ C : Finset ι, IsCircuit (𝕜 := 𝕜) F C ∧ i ∈ C ∧ k ∈ C := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C₁ C₂ hcard h₁ h₂ hinter hi1 hk2
    by_cases hi2 : i ∈ C₂; · exact ⟨C₂, h₂, hi2, hk2⟩
    by_cases hk1 : k ∈ C₁; · exact ⟨C₁, h₁, hi1, hk1⟩
    obtain ⟨j, hj_inter⟩ := hinter
    obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj_inter
    obtain ⟨C₃, hC₃sub, hC₃circ, hi3⟩ := exists_circuit_subset_sdiff_mem h₁ h₂ hi1 hi2 hj1 hj2
    by_cases hk3 : k ∈ C₃; · exact ⟨C₃, hC₃circ, hi3, hk3⟩
    have hj3 : j ∉ C₃ := fun h ↦ Finset.notMem_erase j (C₁ ∪ C₂) (hC₃sub h)
    obtain ⟨e, he3, he1⟩ := Finset.not_subset.mp fun hsub ↦ hj3 (hC₃circ.subset_eq h₁ hsub ▸ hj1)
    have he2 : e ∈ C₂ :=
      (Finset.mem_union.mp (Finset.erase_subset j (C₁ ∪ C₂) (hC₃sub he3))).resolve_left he1
    obtain ⟨C₄, hC₄sub, hC₄circ, hk4⟩ :=
      exists_circuit_subset_sdiff_mem h₂ hC₃circ hk2 hk3 he2 he3
    by_cases hi4 : i ∈ C₄; · exact ⟨C₄, hC₄circ, hi4, hk4⟩
    have he4 : e ∉ C₄ := fun h ↦ Finset.notMem_erase e (C₂ ∪ C₃) (hC₄sub h)
    have hC₄_in_union : C₄ ⊆ C₁ ∪ C₂ := fun x hx ↦
      (Finset.mem_union.mp (Finset.erase_subset e (C₂ ∪ C₃) (hC₄sub hx))).elim
        (Finset.mem_union_right C₁) (fun hx3 ↦ Finset.erase_subset j (C₁ ∪ C₂) (hC₃sub hx3))
    obtain ⟨m, hm4, hm2⟩ := Finset.not_subset.mp fun hsub ↦ he4 (hC₄circ.subset_eq h₂ hsub ▸ he2)
    have hm1 : m ∈ C₁ := (Finset.mem_union.mp (hC₄_in_union hm4)).resolve_right hm2
    have hssub : C₁ ∪ C₄ ⊂ C₁ ∪ C₂ := by
      rw [Finset.ssubset_iff_of_subset (Finset.union_subset Finset.subset_union_left hC₄_in_union)]
      exact ⟨e, Finset.mem_union_right C₁ he2, fun hm ↦ (Finset.mem_union.mp hm).elim he1 he4⟩
    exact ih (C₁ ∪ C₄).card (lt_of_lt_of_le (Finset.card_lt_card hssub) hcard) C₁ C₄ le_rfl
      h₁ hC₄circ ⟨m, Finset.mem_inter.mpr ⟨hm1, hm4⟩⟩ hi1 hk4

/-- Any nonzero vector in the intersection of the spans of `Λ` and `Λᶜ` is witnessed by a
circuit meeting both `Λ` and `Λᶜ`. -/
theorem exists_circuit_of_disjoint_span_inter_ne_bot [Fintype ι] [DecidableEq ι]
    {F : ι → E} {Λ : Finset ι} {v : E} (hv0 : v ≠ 0)
    (hv : v ∈ Submodule.span 𝕜 (F '' (Λ : Set ι)) ⊓
      Submodule.span 𝕜 (F '' ((Λᶜ : Finset ι) : Set ι))) :
    ∃ C : Finset ι, IsCircuit (𝕜 := 𝕜) F C ∧ (C ∩ Λ).Nonempty ∧ (C ∩ Λᶜ).Nonempty := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ A B : Finset ι, A ⊆ Λ ∧ B ⊆ Λᶜ ∧ A.card + B.card = n ∧
    ∃ α β : ι → 𝕜, ∑ a ∈ A, α a • F a ≠ 0 ∧ ∑ a ∈ A, α a • F a = ∑ b ∈ B, β b • F b
  have hex : ∃ n, P n := by
    obtain ⟨α, hα⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R := 𝕜)).mp hv.1
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R := 𝕜)).mp hv.2
    exact ⟨Λ.card + Λᶜ.card, Λ, Λᶜ, Finset.Subset.rfl, Finset.Subset.rfl, rfl, α, β,
      hα.symm ▸ hv0, hα.trans hβ.symm⟩
  let n₀ := Nat.find hex
  obtain ⟨A, B, hAΛ, hBΛ, hABcard, α, β, hsum_ne, hsum_eq⟩ := Nat.find_spec hex
  have hAB_disj : Disjoint A B := disjoint_compl_right.mono hAΛ hBΛ
  have hA_ne : A.Nonempty := by by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h,
    Finset.sum_empty] at hsum_ne; exact hsum_ne rfl
  have hB_ne : B.Nonempty := by by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h,
    Finset.sum_empty] at hsum_eq; exact hsum_ne hsum_eq
  let C := A ∪ B
  let γ : ι → 𝕜 := fun x ↦ if x ∈ A then α x else if x ∈ B then -β x else 0
  have hγ_sum : ∑ x ∈ C, γ x • F x = 0 := by
    rw [Finset.sum_union hAB_disj]
    have h1 : ∑ a ∈ A, γ a • F a = ∑ a ∈ A, α a • F a :=
      Finset.sum_congr rfl fun a ha ↦ by simp [γ, ha]
    have h2 : ∑ b ∈ B, γ b • F b = - ∑ b ∈ B, β b • F b := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb ↦ by
        simp [γ, Finset.disjoint_right.mp hAB_disj hb, hb, neg_smul]
    rw [h1, h2, hsum_eq, add_neg_cancel]
  refine ⟨C, ⟨hA_ne.mono Finset.subset_union_left, ?_, ?_⟩,
      ⟨hA_ne.choose, Finset.mem_inter.mpr ⟨Finset.mem_union_left B hA_ne.choose_spec,
        hAΛ hA_ne.choose_spec⟩⟩,
      ⟨hB_ne.choose, Finset.mem_inter.mpr ⟨Finset.mem_union_right A hB_ne.choose_spec,
        hBΛ hB_ne.choose_spec⟩⟩⟩
  · rw [not_linearIndependent_coe_finset_iff]; obtain ⟨a₀, ha₀⟩ := hA_ne
    have hα_a₀ : α a₀ ≠ 0 := fun hzero ↦ by
      have hsum_er : ∑ x ∈ A.erase a₀, α x • F x = ∑ x ∈ A, α x • F x := by
        have hadd := Finset.add_sum_erase A (fun x ↦ α x • F x) ha₀
        rw [hzero, zero_smul, zero_add] at hadd; exact hadd
      exact Nat.find_min hex
        (hABcard ▸ Nat.add_lt_add_right (Finset.card_erase_lt_of_mem ha₀) B.card)
        ⟨A.erase a₀, B, (Finset.erase_subset a₀ A).trans hAΛ, hBΛ, rfl, α, β,
          hsum_er.symm ▸ hsum_ne, hsum_er.trans hsum_eq⟩
    exact ⟨γ, hγ_sum, a₀, Finset.mem_union_left B ha₀, by simpa [γ, ha₀] using hα_a₀⟩
  · intro x hxC; rw [linearIndependent_coe_finset_iff]; intro δ hδsum; by_contra hnot
    push Not at hnot; obtain ⟨y, hy_er, hδy⟩ := hnot
    let δ' : ι → 𝕜 := fun z ↦ if z ∈ C.erase x then δ z else 0
    have hδ'sum : ∑ z ∈ C.erase x, δ' z • F z = 0 := by
      rw [← hδsum]
      exact Finset.sum_congr rfl fun z hz ↦ by dsimp [δ']; split_ifs; rfl
    have hδ'y : δ' y ≠ 0 := by dsimp [δ']; split_ifs; exact hδy
    have hδ'x : δ' x = 0 := by simp [δ']
    have hsplit : ∑ a ∈ A.erase x, δ' a • F a = ∑ b ∈ B.erase x, (-δ' b) • F b := by
      rw [Finset.erase_union_distrib, Finset.sum_union
        (hAB_disj.mono (Finset.erase_subset x A) (Finset.erase_subset x B))] at hδ'sum
      rw [eq_neg_of_add_eq_zero_left hδ'sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [neg_smul]
    by_cases hu : ∑ a ∈ A.erase x, δ' a • F a ≠ 0
    · have hlt : (A.erase x).card + (B.erase x).card < n₀ := by
        dsimp only [n₀]; rw [← hABcard]
        rcases Finset.mem_union.mp hxC with hxA | hxB
        · exact Nat.add_lt_add_of_lt_of_le (Finset.card_erase_lt_of_mem hxA) Finset.card_erase_le
        · exact Nat.add_lt_add_of_le_of_lt Finset.card_erase_le (Finset.card_erase_lt_of_mem hxB)
      exact Nat.find_min hex hlt ⟨A.erase x, B.erase x, (Finset.erase_subset x A).trans hAΛ,
        (Finset.erase_subset x B).trans hBΛ, rfl, δ', fun b ↦ -δ' b, hu, hsplit⟩
    · rw [not_not] at hu
      have huB : ∑ b ∈ B.erase x, δ' b • F b = 0 := neg_eq_zero.mp <| by
        rw [← Finset.sum_neg_distrib]; simpa only [neg_smul] using hsplit.symm.trans hu
      rcases Finset.mem_union.mp
          (by simpa [C, Finset.erase_union_distrib] using hy_er : y ∈ A.erase x ∪ B.erase x) with
        hyA_er | hyB_er
      · have hyA : y ∈ A := Finset.erase_subset x A hyA_er
        have hsum_A := cancel_coeff_sum (α := α) hyA hδ'y (sum_erase_eq_zero_of_sum_eq_zero hδ'x hu)
        exact Nat.find_min hex
          (hABcard ▸ Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hyA) B.card)
          ⟨A.erase y, B, (Finset.erase_subset y A).trans hAΛ, hBΛ, rfl, _, β,
            hsum_A.symm ▸ hsum_ne, hsum_A.trans hsum_eq⟩
      · have hyB : y ∈ B := Finset.erase_subset x B hyB_er
        have hsum_B := cancel_coeff_sum (α := β) hyB hδ'y
          (sum_erase_eq_zero_of_sum_eq_zero hδ'x huB)
        exact Nat.find_min hex
          (hABcard ▸ Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hyB) A.card)
          ⟨A, B.erase y, hAΛ, (Finset.erase_subset y B).trans hBΛ, rfl, α, _,
            hsum_ne, hsum_eq.trans hsum_B.symm⟩

end Helpers

/-! ### Linear Connectedness of Finite Families -/

section IsLinearlyConnected

variable {𝕜 E ι : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

variable (𝕜) in
/-- A finite family `F : ι → E` is linearly connected over `𝕜` if for every nonempty proper
subset `Λ ⊂ Finset.univ`, the spans of `F '' Λ` and `F '' (Λ : Set ι)ᶜ` intersect nontrivially.
-/
def IsLinearlyConnected [Fintype ι] (F : ι → E) : Prop :=
  ∀ Λ : Finset ι, Λ.Nonempty → Λ ≠ Finset.univ →
    Submodule.span 𝕜 (F '' (Λ : Set ι)) ⊓ Submodule.span 𝕜 (F '' (Λ : Set ι)ᶜ) ≠ ⊥

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsLinearlyConnected`. -/
theorem isLinearlyConnected_def [Fintype ι] (F : ι → E) :
    IsLinearlyConnected 𝕜 F =
      (∀ Λ : Finset ι, Λ.Nonempty → Λ ≠ Finset.univ →
        Submodule.span 𝕜 (F '' (Λ : Set ι)) ⊓ Submodule.span 𝕜 (F '' (Λ : Set ι)ᶜ) ≠ ⊥) := rfl

/-- Characterization of `FiniteFrame.IsLinearlyConnected`. -/
@[simp, grind =]
theorem isLinearlyConnected_iff [Fintype ι] {F : ι → E} :
    IsLinearlyConnected 𝕜 F ↔
      ∀ Λ : Finset ι, Λ.Nonempty → Λ ≠ Finset.univ →
        Submodule.span 𝕜 (F '' (Λ : Set ι)) ⊓ Submodule.span 𝕜 (F '' (Λ : Set ι)ᶜ) ≠ ⊥ := Iff.rfl

/-- Linear connectedness expressed using `Finset.compl` when `ι` has decidable equality. -/
theorem isLinearlyConnected_iff_compl [Fintype ι] [DecidableEq ι] {F : ι → E} :
    IsLinearlyConnected 𝕜 F ↔
      ∀ Λ : Finset ι, Λ.Nonempty → Λ ≠ Finset.univ →
        Submodule.span 𝕜 (F '' (Λ : Set ι)) ⊓
          Submodule.span 𝕜 (F '' ((Λᶜ : Finset ι) : Set ι)) ≠ ⊥ := by
  simp only [isLinearlyConnected_iff, Finset.coe_compl]

/-- Linear connectedness expressed using arbitrary nonempty proper sets `s : Set ι`. -/
theorem isLinearlyConnected_iff_set [Fintype ι] {F : ι → E} :
    IsLinearlyConnected 𝕜 F ↔
      ∀ s : Set ι, s.Nonempty → s ≠ Set.univ →
        Submodule.span 𝕜 (F '' s) ⊓ Submodule.span 𝕜 (F '' sᶜ) ≠ ⊥ := by
  classical
  refine ⟨fun hF s hs_ne hs_univ ↦ ?_, fun hF Λ hΛ_ne hΛ_univ ↦ hF (Λ : Set ι) hΛ_ne
    (fun heq ↦ hΛ_univ (Finset.coe_injective (heq.trans Finset.coe_univ.symm)))⟩
  simpa only [Set.coe_toFinset] using hF s.toFinset (Set.toFinset_nonempty.mpr hs_ne)
    (fun heq ↦ hs_univ (by rw [← Set.coe_toFinset s, heq, Finset.coe_univ]))

/-- Any family indexed by a subsingleton type is linearly connected. -/
theorem isLinearlyConnected_subsingleton [Fintype ι] [Subsingleton ι] (F : ι → E) :
    IsLinearlyConnected 𝕜 F := fun Λ hΛ_ne hΛ_univ ↦ by
  exfalso; apply hΛ_univ; ext i; simp only [Finset.mem_univ, iff_true]
  obtain ⟨j, _⟩ := hΛ_ne; rwa [Subsingleton.elim i j]

private lemma isLinearlyConnected_comp_equiv_mpr [Fintype ι] {ι' : Type*} [Fintype ι']
    (e : ι' ≃ ι) (F : ι → E) (h : IsLinearlyConnected 𝕜 F) :
    IsLinearlyConnected 𝕜 (F ∘ e) := by
  rw [isLinearlyConnected_iff_set] at h ⊢; intro s hs_ne hs_univ
  have hs2 : e '' s ≠ Set.univ := fun heq ↦ hs_univ <| by
    ext x; simpa using Set.ext_iff.mp heq (e x)
  rw [Set.image_comp F e s, Set.image_comp F e sᶜ, Equiv.image_compl e s]
  exact h (e '' s) (hs_ne.image e) hs2

/-- Linear connectedness is invariant under reindexing by an equivalence. -/
theorem isLinearlyConnected_comp_equiv [Fintype ι] {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (F : ι → E) :
    IsLinearlyConnected 𝕜 (F ∘ e) ↔ IsLinearlyConnected 𝕜 F := by
  refine ⟨fun h ↦ ?_, isLinearlyConnected_comp_equiv_mpr e F⟩
  have heq : (F ∘ e) ∘ e.symm = F := by ext x; simp
  rw [← heq]; exact isLinearlyConnected_comp_equiv_mpr e.symm (F ∘ e) h

/-- Linear connectedness is preserved and reflected by any injective linear map. -/
theorem isLinearlyConnected_comp_of_injective [Fintype ι] {E' : Type*} [AddCommGroup E']
    [Module 𝕜 E'] {T : E →ₗ[𝕜] E'} (hT : Function.Injective T) (F : ι → E) :
    IsLinearlyConnected 𝕜 (T ∘ F) ↔ IsLinearlyConnected 𝕜 F := by
  simp only [isLinearlyConnected_iff]
  refine forall₃_congr fun Λ _ _ ↦ ?_
  rw [Set.image_comp T F Λ, Set.image_comp T F _, ← Submodule.map_span, ← Submodule.map_span,
    ← Submodule.map_inf _ hT, ne_eq, ne_eq, ← Submodule.map_bot T,
    (Submodule.map_injective_of_injective hT).eq_iff]

/-- Linear connectedness is invariant under linear equivalence. -/
theorem isLinearlyConnected_comp_linearEquiv [Fintype ι] {E' : Type*} [AddCommGroup E']
    [Module 𝕜 E'] (T : E ≃ₗ[𝕜] E') (F : ι → E) :
    IsLinearlyConnected 𝕜 (T ∘ F) ↔ IsLinearlyConnected 𝕜 F :=
  isLinearlyConnected_comp_of_injective T.injective F

/-- Every vector in a nontrivial linearly connected family is nonzero. -/
theorem IsLinearlyConnected.ne_zero_of_nontrivial [Fintype ι] [Nontrivial ι] {F : ι → E}
    (hF : IsLinearlyConnected 𝕜 F) (i : ι) : F i ≠ 0 := by
  classical
  intro hzero; obtain ⟨j, hij⟩ := exists_ne i
  have huniv : ({i} : Finset ι) ≠ Finset.univ :=
    fun heq ↦ hij (Finset.mem_singleton.mp (heq ▸ Finset.mem_univ j))
  apply hF {i} (Finset.singleton_nonempty i) huniv
  simp [Finset.coe_singleton, Set.image_singleton, hzero]

end IsLinearlyConnected

/-! ### Pairwise Linear Connectedness (`F`-Connectedness) -/

section LinearlyConnectedRel

variable {𝕜 E ι : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

variable (𝕜) in
/-- Two vectors `F i` and `F j` are linearly `F`-connected if both are nonzero and `F i` is a
linear combination of `F j` together with a linearly independent subfamily `{F k | k ∈ S}`
(`j ∉ S`) with all coefficients nonzero. -/
def LinearlyConnectedRel (F : ι → E) (i j : ι) : Prop :=
  F i ≠ 0 ∧ F j ≠ 0 ∧ ∃ S : Finset ι, j ∉ S ∧
    LinearIndependent 𝕜 (fun k : (insert j (S : Set ι) : Set ι) ↦ F k.1) ∧
    ∃ c : ι → 𝕜, c j ≠ 0 ∧ (∀ k ∈ S, c k ≠ 0) ∧
      F i = c j • F j + ∑ k ∈ S, c k • F k

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.LinearlyConnectedRel`. -/
theorem linearlyConnectedRel_def (F : ι → E) (i j : ι) :
    LinearlyConnectedRel 𝕜 F i j =
      (F i ≠ 0 ∧ F j ≠ 0 ∧ ∃ S : Finset ι, j ∉ S ∧
        LinearIndependent 𝕜 (fun k : (insert j (S : Set ι) : Set ι) ↦ F k.1) ∧
        ∃ c : ι → 𝕜, c j ≠ 0 ∧ (∀ k ∈ S, c k ≠ 0) ∧
          F i = c j • F j + ∑ k ∈ S, c k • F k) :=
  rfl

/-- Characterization of `FiniteFrame.LinearlyConnectedRel`. -/
@[simp, grind =]
theorem linearlyConnectedRel_iff {F : ι → E} {i j : ι} :
    LinearlyConnectedRel 𝕜 F i j ↔
      F i ≠ 0 ∧ F j ≠ 0 ∧ ∃ S : Finset ι, j ∉ S ∧
        LinearIndependent 𝕜 (fun k : (insert j (S : Set ι) : Set ι) ↦ F k.1) ∧
        ∃ c : ι → 𝕜, c j ≠ 0 ∧ (∀ k ∈ S, c k ≠ 0) ∧
          F i = c j • F j + ∑ k ∈ S, c k • F k :=
  Iff.rfl

/-- Formulation of `FiniteFrame.LinearlyConnectedRel` using `Finset.insert`. -/
theorem linearlyConnectedRel_iff_insert [DecidableEq ι] {F : ι → E} {i j : ι} :
    LinearlyConnectedRel 𝕜 F i j ↔
      F i ≠ 0 ∧ F j ≠ 0 ∧ ∃ S : Finset ι, j ∉ S ∧
        LinearIndependent 𝕜 (fun k : (insert j S : Finset ι) ↦ F k.1) ∧
        ∃ c : ι → 𝕜, c j ≠ 0 ∧ (∀ k ∈ S, c k ≠ 0) ∧
          F i = c j • F j + ∑ k ∈ S, c k • F k := by
  simp only [linearlyConnectedRel_iff]
  constructor
  · rintro ⟨h1, h2, S, hjS, hli, c, hcj, hcS, hsum⟩
    rw [← Finset.coe_insert] at hli
    exact ⟨h1, h2, S, hjS, (linearIndependent_set_coe_iff_finset F _).mp hli, c, hcj, hcS, hsum⟩
  · rintro ⟨h1, h2, S, hjS, hli, c, hcj, hcS, hsum⟩
    refine ⟨h1, h2, S, hjS, ?_, c, hcj, hcS, hsum⟩
    rw [← Finset.coe_insert]; exact (linearIndependent_set_coe_iff_finset F _).mpr hli

/-- The left index in `LinearlyConnectedRel 𝕜 F i j` has a nonzero vector. -/
theorem LinearlyConnectedRel.ne_zero_left {F : ι → E} {i j : ι}
    (h : LinearlyConnectedRel 𝕜 F i j) : F i ≠ 0 := h.1

/-- The right index in `LinearlyConnectedRel 𝕜 F i j` has a nonzero vector. -/
theorem LinearlyConnectedRel.ne_zero_right {F : ι → E} {i j : ι}
    (h : LinearlyConnectedRel 𝕜 F i j) : F j ≠ 0 := h.2.1

/-- In a `LinearlyConnectedRel` witness for distinct `i ≠ j`, `i` cannot lie in `S`. -/
theorem notMem_of_linearlyConnectedRel_witness [DecidableEq ι] {F : ι → E} {i j : ι}
    {S : Finset ι} (hij : i ≠ j) (hjS : j ∉ S)
    (hli : LinearIndependent 𝕜 (fun k : ((insert j S : Finset ι) : Set ι) ↦ F k.1))
    {c : ι → 𝕜} (hcj : c j ≠ 0) (hsum : F i = c j • F j + ∑ k ∈ S, c k • F k) :
    i ∉ S := by
  intro hiS
  let g : ι → 𝕜 := fun k ↦ if k = i then c i - 1 else c k
  have hg0 : ∑ k ∈ insert j S, g k • F k = 0 := by
    have hgj : g j = c j := by
      dsimp [g]; split_ifs with h
      · exact absurd h hij.symm
      · rfl
    rw [Finset.sum_insert hjS, hgj, ← Finset.sum_erase_add S (fun k ↦ g k • F k) hiS]
    have hgi : g i = c i - 1 := by simp [g]
    have hSer : ∑ k ∈ S.erase i, g k • F k = ∑ k ∈ S.erase i, c k • F k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [g, Finset.ne_of_mem_erase hk]
    rw [hgi, hSer, sub_smul, one_smul]
    have hSsplit : ∑ k ∈ S, c k • F k = ∑ k ∈ S.erase i, c k • F k + c i • F i :=
      (Finset.sum_erase_add S (fun k ↦ c k • F k) hiS).symm
    have hcalc : c j • F j + (∑ k ∈ S.erase i, c k • F k + (c i • F i - F i)) =
        c j • F j + ∑ k ∈ S, c k • F k - F i := by rw [hSsplit]; abel
    rw [hcalc, ← hsum, sub_self]
  have hgj0 := (linearIndependent_coe_finset_iff F (insert j S)).mp hli g hg0 j
    (Finset.mem_insert_self j S)
  exact hcj (by simpa [g, hij.symm] using hgj0)

private lemma linearlyConnectedRel_exists_circuit [DecidableEq ι] {F : ι → E} {i j : ι}
    (h : LinearlyConnectedRel 𝕜 F i j) (hij : i ≠ j) :
    ∃ C : Finset ι, IsCircuit (𝕜 := 𝕜) F C ∧ i ∈ C ∧ j ∈ C := by
  rcases h with ⟨_, _, S, hjS, hli, c, hcj, hcS, hsum⟩
  rw [← Finset.coe_insert] at hli
  have hiS : i ∉ S := notMem_of_linearlyConnectedRel_witness hij hjS hli hcj hsum
  have hi_ins : i ∉ insert j S := fun hm ↦ (Finset.mem_insert.mp hm).elim hij hiS
  let C := insert i (insert j S)
  have hnotli : ¬ LinearIndependent 𝕜 (fun k : (C : Set ι) ↦ F k.1) := by
    rw [not_linearIndependent_coe_finset_iff]
    let g : ι → 𝕜 := fun k ↦ if k = i then -1 else c k
    refine ⟨g, ?_, i, Finset.mem_insert_self i _, by simp [g]⟩
    rw [Finset.sum_insert hi_ins, Finset.sum_insert hjS]
    have hS : ∑ k ∈ S, g k • F k = ∑ k ∈ S, c k • F k := Finset.sum_congr rfl fun k hk ↦ by
      dsimp [g]; split_ifs with h
      · exact absurd (h ▸ hk) hiS
      · rfl
    simp only [g, ↓reduceIte, hij.symm, neg_smul, one_smul, hS]; rw [hsum]; abel
  have hli_er :
      ∀ x ∈ C, LinearIndependent 𝕜 (fun k : ((C.erase x : Finset ι) : Set ι) ↦ F k.1) := by
    intro x hxC
    rcases Finset.mem_insert.mp hxC with rfl | hx_ins
    · rw [Finset.erase_insert hi_ins]; exact hli
    · have hxi : x ≠ i := fun h ↦ hi_ins (h ▸ hx_ins)
      have hcx : c x ≠ 0 := (Finset.mem_insert.mp hx_ins).elim (fun h ↦ h ▸ hcj) (hcS x)
      have hCer : C.erase x = insert i ((insert j S).erase x) := by
        ext z; simp only [C, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h3 ↦ Or.inr ⟨h1, h3⟩),
          fun h ↦ h.elim (fun h2 ↦ ⟨h2.symm ▸ hxi.symm, Or.inl h2⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
      rw [hCer, linearIndependent_coe_finset_iff]; intro a hasum k hk_er
      rw [Finset.sum_insert fun hm ↦ hi_ins (Finset.erase_subset _ _ hm)] at hasum
      have hFi_split : F i = c x • F x + ∑ z ∈ (insert j S).erase x, c z • F z := by
        have hadd := Finset.add_sum_erase (insert j S) (fun z ↦ c z • F z) hx_ins
        rw [Finset.sum_insert hjS] at hadd; rw [hsum, hadd]
      rw [hFi_split, smul_add, smul_smul, Finset.smul_sum] at hasum
      let b : ι → 𝕜 := fun z ↦ if z = x then a i * c x else a i * c z + a z
      have hbsum : ∑ z ∈ insert j S, b z • F z = 0 := by
        rw [← Finset.add_sum_erase (insert j S) (fun z ↦ b z • F z) hx_ins]
        have hbx : b x = a i * c x := by simp [b]
        have hber : ∑ z ∈ (insert j S).erase x, b z • F z =
            ∑ z ∈ (insert j S).erase x, (a i • (c z • F z) + a z • F z) :=
          Finset.sum_congr rfl fun z hz ↦ by
            simp [b, Finset.ne_of_mem_erase hz, add_smul, smul_smul]
        rw [hbx, hber, Finset.sum_add_distrib, ← add_assoc]; exact hasum
      have hb_zero := (linearIndependent_coe_finset_iff F (insert j S)).mp hli b hbsum
      have hai0 : a i = 0 :=
        (mul_eq_zero.mp (by simpa [b] using hb_zero x hx_ins)).resolve_right hcx
      rcases Finset.mem_insert.mp hk_er with rfl | hk_ins_er
      · exact hai0
      · simpa [b, Finset.ne_of_mem_erase hk_ins_er, hai0] using
          hb_zero k (Finset.erase_subset x (insert j S) hk_ins_er)
  exact ⟨C, ⟨⟨i, Finset.mem_insert_self i _⟩, hnotli, hli_er⟩,
    Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j S)⟩

/-- Any two distinct elements `i ≠ j` in a circuit `C` are linearly `F`-connected. -/
theorem IsCircuit.linearlyConnectedRel [DecidableEq ι] {F : ι → E} {C : Finset ι}
    (hC : IsCircuit (𝕜 := 𝕜) F C) {i j : ι} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
    LinearlyConnectedRel 𝕜 F i j := by
  have hFi : F i ≠ 0 :=
    (hC.2.2 j hj).ne_zero ⟨i, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hij, hi⟩)⟩
  have hFj : F j ≠ 0 :=
    (hC.2.2 i hi).ne_zero ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)⟩
  obtain ⟨α, hα_ne, _, hα_sum⟩ := hC.exists_coeffs
  let S := (C.erase i).erase j
  have hj_er : j ∈ C.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hli : LinearIndependent 𝕜 (fun k : (insert j (S : Set ι) : Set ι) ↦ F k.1) := by
    rw [← Finset.coe_insert, Finset.insert_erase hj_er]; exact hC.2.2 i hi
  let c : ι → 𝕜 := fun k ↦ -((α i)⁻¹ * α k)
  refine ⟨hFi, hFj, S, Finset.notMem_erase j (C.erase i), hli, c,
    neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (hα_ne i hi)) (hα_ne j hj)),
    fun k hk ↦ neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (hα_ne i hi))
      (hα_ne k (Finset.erase_subset i C (Finset.erase_subset j (C.erase i) hk)))), ?_⟩
  have hsplit : α i • F i + (α j • F j + ∑ k ∈ S, α k • F k) = 0 := by
    have h1 := Finset.add_sum_erase C (fun k ↦ α k • F k) hi
    rw [← Finset.add_sum_erase (C.erase i) (fun k ↦ α k • F k) hj_er] at h1
    exact h1.trans hα_sum
  have hinv := congrArg (fun v : E ↦ (α i)⁻¹ • v) (eq_neg_of_add_eq_zero_left hsplit)
  simp only [smul_smul, inv_mul_cancel₀ (hα_ne i hi), one_smul, smul_add, Finset.smul_sum,
    neg_add, ← neg_smul, ← Finset.sum_neg_distrib] at hinv
  simpa only [c, mul_neg] using hinv

/-- Every nonzero vector in `F` is linearly `F`-connected to itself. -/
theorem linearlyConnectedRel_refl {F : ι → E} {i : ι} (hi : F i ≠ 0) :
    LinearlyConnectedRel 𝕜 F i i := by
  classical
  refine ⟨hi, hi, ∅, Finset.notMem_empty i, ?_, fun _ ↦ 1, one_ne_zero,
    fun k hk ↦ (Finset.notMem_empty k hk).elim, by simp⟩
  have hset : (insert i ((∅ : Finset ι) : Set ι) : Set ι) = (({i} : Finset ι) : Set ι) := by simp
  rw [hset, linearIndependent_coe_finset_iff]; intro g hg k hk
  rw [Finset.mem_singleton] at hk; subst hk; rw [Finset.sum_singleton] at hg
  exact (smul_eq_zero.mp hg).resolve_right hi

/-- Symmetry of `FiniteFrame.LinearlyConnectedRel`. -/
theorem linearlyConnectedRel_symm {F : ι → E} {i j : ι} (h : LinearlyConnectedRel 𝕜 F i j) :
    LinearlyConnectedRel 𝕜 F j i := by
  classical
  by_cases hij : i = j; · subst hij; exact linearlyConnectedRel_refl h.1
  obtain ⟨C, hC, hiC, hjC⟩ := linearlyConnectedRel_exists_circuit h hij
  exact hC.linearlyConnectedRel hjC hiC (Ne.symm hij)

/-- `LinearlyConnectedRel 𝕜 F` is symmetric as an equivalence. -/
theorem linearlyConnectedRel_comm {F : ι → E} {i j : ι} :
    LinearlyConnectedRel 𝕜 F i j ↔ LinearlyConnectedRel 𝕜 F j i :=
  ⟨linearlyConnectedRel_symm, linearlyConnectedRel_symm⟩

/-- Transitivity of `FiniteFrame.LinearlyConnectedRel`. -/
theorem linearlyConnectedRel_trans {F : ι → E} {i j k : ι}
    (h₁ : LinearlyConnectedRel 𝕜 F i j) (h₂ : LinearlyConnectedRel 𝕜 F j k) :
    LinearlyConnectedRel 𝕜 F i k := by
  classical
  by_cases hik : i = k; · subst hik; exact linearlyConnectedRel_refl h₁.1
  by_cases hij : i = j; · subst hij; exact h₂
  by_cases hjk : j = k; · subst hjk; exact h₁
  obtain ⟨C₁, hC₁, hi1, hj1⟩ := linearlyConnectedRel_exists_circuit h₁ hij
  obtain ⟨C₂, hC₂, hj2, hk2⟩ := linearlyConnectedRel_exists_circuit h₂ hjk
  obtain ⟨C, hC, hiC, hkC⟩ := exists_circuit_mem_of_circuits (C₁ ∪ C₂).card C₁ C₂ le_rfl hC₁ hC₂
    ⟨j, Finset.mem_inter.mpr ⟨hj1, hj2⟩⟩ hi1 hk2
  exact hC.linearlyConnectedRel hiC hkC hik

private lemma linearlyConnectedRel_comp_linearEquiv_mp {E' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    (T : E ≃ₗ[𝕜] E') {F : ι → E} {i j : ι} (h : LinearlyConnectedRel 𝕜 F i j) :
    LinearlyConnectedRel 𝕜 (T ∘ F) i j := by
  classical
  rcases h with ⟨hi, hj, S, hjS, hli, c, hcj, hcS, hsum⟩
  rw [← Finset.coe_insert] at hli
  refine ⟨T.map_ne_zero_iff.mpr hi, T.map_ne_zero_iff.mpr hj, S, hjS, ?_, c, hcj, hcS, ?_⟩
  · rw [← Finset.coe_insert, linearIndependent_coe_finset_iff]; intro g hg k hk
    have hsumT : T (∑ x ∈ insert j S, g x • F x) = 0 := by
      simpa only [map_sum, map_smul, Function.comp_apply] using hg
    exact (linearIndependent_coe_finset_iff F (insert j S)).mp hli g (T.injective (hsumT.trans
      (map_zero T).symm)) k hk
  · simpa only [Function.comp_apply, map_add, map_smul, map_sum] using congrArg T hsum

/-- Pairwise linear connectedness is invariant under linear equivalence. -/
theorem linearlyConnectedRel_comp_linearEquiv {E' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    (T : E ≃ₗ[𝕜] E') (F : ι → E) (i j : ι) :
    LinearlyConnectedRel 𝕜 (T ∘ F) i j ↔ LinearlyConnectedRel 𝕜 F i j := by
  refine ⟨fun h ↦ ?_, linearlyConnectedRel_comp_linearEquiv_mp T⟩
  have heq : T.symm ∘ (T ∘ F) = F := by ext x; simp
  rw [← heq]; exact linearlyConnectedRel_comp_linearEquiv_mp T.symm h

/-- For a finite family of nonzero vectors, linear connectedness is equivalent to pairwise
linear `F`-connectedness between all pairs of indices. -/
theorem isLinearlyConnected_iff_forall_linearlyConnectedRel [Fintype ι] {F : ι → E}
    (hF : ∀ i, F i ≠ 0) :
    IsLinearlyConnected 𝕜 F ↔ ∀ i j : ι, LinearlyConnectedRel 𝕜 F i j := by
  classical
  rw [isLinearlyConnected_iff_compl]
  constructor
  · intro hLC i j
    let Λ : Finset ι := Finset.univ.filter (fun k ↦ LinearlyConnectedRel 𝕜 F i k)
    have hiΛ : i ∈ Λ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, linearlyConnectedRel_refl (hF i)⟩
    by_cases huniv : Λ = Finset.univ
    · exact (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ j)).2
    · obtain ⟨v, hv_mem, hv0⟩ := (Submodule.ne_bot_iff _).mp (hLC Λ ⟨i, hiΛ⟩ huniv)
      obtain ⟨C, hC, ⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_circuit_of_disjoint_span_inter_ne_bot hv0 hv_mem
      obtain ⟨haC, haΛ⟩ := Finset.mem_inter.mp ha
      obtain ⟨hbC, hbΛc⟩ := Finset.mem_inter.mp hb
      have hrel_ib : LinearlyConnectedRel 𝕜 F i b := linearlyConnectedRel_trans
        (Finset.mem_filter.mp haΛ).2
        (hC.linearlyConnectedRel haC hbC (fun h ↦ (Finset.mem_compl.mp hbΛc) (h ▸ haΛ)))
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hrel_ib⟩) (Finset.mem_compl.mp hbΛc)
  · intro hrel Λ hΛ_ne hΛ_univ
    obtain ⟨i, hiΛ⟩ := hΛ_ne
    obtain ⟨j, _, hjΛ⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Λ, hΛ_univ⟩)
    obtain ⟨C, hC, hiC, hjC⟩ :=
      linearlyConnectedRel_exists_circuit (hrel i j) (fun h ↦ hjΛ (h ▸ hiΛ))
    obtain ⟨α, hα_ne, _, hα_sum⟩ := hC.exists_coeffs
    let v : E := ∑ x ∈ C ∩ Λ, α x • F x
    have hv1 : v ∈ Submodule.span 𝕜 (F '' (Λ : Set ι)) := Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, (Finset.mem_inter.mp hx).2, rfl⟩)
    have hv_eq : v = ∑ y ∈ C ∩ Λᶜ, (-α y) • F y := by
      have hpart : (C ∩ Λ) ∪ (C ∩ Λᶜ) = C := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hsum : v + ∑ y ∈ C ∩ Λᶜ, α y • F y = 0 := by
        rw [← Finset.sum_union
          (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right), hpart]
        exact hα_sum
      rw [eq_neg_of_add_eq_zero_left hsum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [neg_smul]
    have hv2 : v ∈ Submodule.span 𝕜 (F '' ((Λᶜ : Finset ι) : Set ι)) := by
      rw [hv_eq]; exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨y, Finset.mem_coe.mpr (Finset.mem_inter.mp hy).2, rfl⟩)
    have hv0 : v ≠ 0 := fun hz ↦ by
      have hsub : C ∩ Λ ⊆ C.erase j :=
        Finset.subset_erase.mpr ⟨Finset.inter_subset_left, fun hm ↦ hjΛ (Finset.mem_inter.mp hm).2⟩
      let g : ι → 𝕜 := fun x ↦ if x ∈ C ∩ Λ then α x else 0
      have hsum_er : ∑ x ∈ C.erase j, g x • F x = 0 := by
        rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
          dsimp [g]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hx, zero_smul]), ← hz]
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [g]; split_ifs; rfl
      have hgi := (linearIndependent_coe_finset_iff F (C.erase j)).mp (hC.2.2 j hjC) g hsum_er i
        (hsub (Finset.mem_inter.mpr ⟨hiC, hiΛ⟩))
      dsimp [g] at hgi
      rw [ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_inter.mpr ⟨hiC, hiΛ⟩) hm] at hgi
      exact hα_ne i hiC hgi
    exact (Submodule.ne_bot_iff _).mpr ⟨v, ⟨hv1, hv2⟩, hv0⟩

end LinearlyConnectedRel

end Papers.arxiv_2610_11043
