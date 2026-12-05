module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Soumya Nalli, Karthikeya Polisetty,
   Jayalal Sarma, "On Condensation of Block Sensitivity, Certificate Complexity and the
   $\mathsf{AND}$ (and $\mathsf{OR}$) Decision Tree Complexity", arXiv:2602.01042,
   https://arxiv.org/abs/2602.01042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.Monotone
public import CslibFrontier.Computability.QueryComplexity.SensitivityBounds
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import Mathlib.Tactic.Linarith

/-!
# General Condensation Results: Sensitivity, Monotone Functions, Separations, and Fourier Sparsity

This module formalizes the general condensation observations from Section 1 (weak condensation of
Fourier sparsity) and Section 5 (Discussion and Conclusion: lossless condensation transfer under
$\Theta$-equivalence, exact condensation of sensitivity and of `bs`/`C` for monotone functions,
the super-quadratic `bs`-vs-`s` separation criterion, and the $\Omega(\mathsf{bs}^{1/4})$
condensation lower bound via Huang's Sensitivity Theorem) of `arXiv:2602.01042`.

## Main definitions

* `Papers.arxiv_2602_01042.fourierSparsity`: number of nonzero Fourier coefficients of a Boolean
  function read as $\pm 1$ via `Cslib.BitString.signVal`.

## Main results

* `Papers.arxiv_2602_01042.exists_restrict_sensitivity_eq`: exact condensation of sensitivity to
  `s(f)` free variables.
* `Papers.arxiv_2602_01042.exists_restrict_blockSensitivity_eq_of_monotone`,
  `exists_restrict_certificateComplexity_eq_of_monotone`: exact condensation of `bs` and `C` for
  monotone Boolean functions (via `Cslib.QueryComplexity` and Nisan's theorem).
* `Papers.arxiv_2602_01042.lossless_condensation_of_theta_equiv`: transfer of lossless
  condensation between $\Theta$-equivalent complexity measures.
* `Papers.arxiv_2602_01042.superquadratic_gap_of_no_sqrt_condensation`: failure to condense `bs`
  to $\Omega(\sqrt{\mathsf{bs}})$ on $O(s(f))$ variables implies a super-quadratic gap between
  `bs(f)` and `s(f)`.
* `Papers.arxiv_2602_01042.exists_restrict_blockSensitivity_pow_four_ge`: Huang's Sensitivity
  Theorem yields a restriction to `s(f) ≤ bs(f)` variables with `bs(f) ≤ 2 bs(f_ρ) ^ 4`.
* `Papers.arxiv_2602_01042.exists_set_system_isomorphism_subset`,
  `exists_restrict_fourierSparsity_eq`: Hart's set-system lemma and weak condensation of Fourier
  sparsity to `k(k-1)/2` free variables.
-/

public section

namespace Papers.arxiv_2602_01042

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ## Sensitivity and Monotone Exact Condensation -/

private theorem isSensitiveCoord_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {i : Fin n} : IsSensitiveCoord f x i ↔ f (Function.update x i (!x i)) ≠ f x := Iff.rfl

/-- Any sensitive coordinate of `f ∘ ρ.fill` must be free in `ρ`. -/
theorem sensitiveCoords_comp_fill_subset_free {n : ℕ} (f : BooleanFunction n)
    (ρ : PartialAssignment (Fin n)) (x : BitString n) :
    sensitiveCoords (f ∘ ρ.fill) x ⊆ ρ.free := by
  intro i hi
  simp only [mem_sensitiveCoords, isSensitiveCoord_iff, Function.comp_apply] at hi
  rw [PartialAssignment.mem_free]
  by_contra hne
  exact hi (congrArg f (PartialAssignment.fill_update_of_ne_none hne x (!x i)))

/-- Sensitivity of `f ∘ ρ.fill` is at most the number of free variables of `ρ`. -/
theorem sensitivity_comp_fill_le_card_free {n : ℕ} (f : BooleanFunction n)
    (ρ : PartialAssignment (Fin n)) :
    sensitivity (f ∘ ρ.fill) ≤ ρ.free.card :=
  Finset.sup_le fun x _ ↦ Finset.card_le_card (sensitiveCoords_comp_fill_subset_free f ρ x)

/-- **Exact condensation of sensitivity** (Section 5 of `arXiv:2602.01042`): every Boolean function
admits a restriction leaving `s(f)` free variables whose sensitivity equals `s(f)`. -/
theorem exists_restrict_sensitivity_eq {n : ℕ} (f : BooleanFunction n) :
    ∃ ρ : PartialAssignment (Fin n),
      ρ.free.card = sensitivity f ∧ sensitivity (f ∘ ρ.fill) = sensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (BitString n))
    ⟨fun _ ↦ false, mem_univ _⟩ (sensitivityAt f)
  let S := sensitiveCoords f x
  let ρ := PartialAssignment.outside S x
  have hfree : ρ.free.card = sensitivity f := by
    rw [PartialAssignment.free_outside]
    exact hx.symm
  refine ⟨ρ, hfree, le_antisymm ((sensitivity_comp_fill_le_card_free f ρ).trans_eq hfree) ?_⟩
  have hsens : ∀ i ∈ S, IsSensitiveCoord (f ∘ ρ.fill) x i := by
    intro i hi
    have hfi : IsSensitiveCoord f x i := mem_sensitiveCoords.mp hi
    have hnone : ρ i = none := PartialAssignment.mem_free.mp
      (by rwa [PartialAssignment.free_outside])
    have hfill_x : ρ.fill x = x := by
      funext j
      by_cases hj : j ∈ S <;> simp [ρ, PartialAssignment.outside, PartialAssignment.fill, hj]
    rw [isSensitiveCoord_iff, Function.comp_apply, Function.comp_apply,
      PartialAssignment.fill_update_of_eq_none hnone, hfill_x]
    exact hfi
  exact hfree ▸ (PartialAssignment.free_outside S x ▸
    card_le_sensitivity_of_forall_isSensitiveCoord hsens)

/-- Restricting a monotone Boolean function yields a monotone Boolean function. -/
theorem monotone_comp_fill {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    (ρ : PartialAssignment (Fin n)) : Monotone (f ∘ ρ.fill) := by
  intro x y hxy
  refine hf fun i ↦ ?_
  cases hρ : ρ i with
  | none =>
    rw [PartialAssignment.fill_of_eq_none hρ, PartialAssignment.fill_of_eq_none hρ]
    exact hxy i
  | some b =>
    rw [PartialAssignment.fill_of_eq_some hρ, PartialAssignment.fill_of_eq_some hρ]

/-- **Exact condensation of block sensitivity for monotone functions** (Section 5 of
`arXiv:2602.01042`): for monotone `f`, there is a restriction leaving `bs(f)` free variables
preserving `bs(f)` exactly. -/
theorem exists_restrict_blockSensitivity_eq_of_monotone {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) :
    ∃ ρ : PartialAssignment (Fin n),
      ρ.free.card = blockSensitivity f ∧ blockSensitivity (f ∘ ρ.fill) = blockSensitivity f := by
  obtain ⟨ρ, hfree, hsens⟩ := exists_restrict_sensitivity_eq f
  refine ⟨ρ, ?_, ?_⟩
  · rwa [blockSensitivity_eq_sensitivity_of_monotone hf]
  · rw [blockSensitivity_eq_sensitivity_of_monotone (monotone_comp_fill hf ρ),
      blockSensitivity_eq_sensitivity_of_monotone hf, hsens]

/-- **Exact condensation of certificate complexity for monotone functions** (Section 5 of
`arXiv:2602.01042`): for monotone `f`, there is a restriction leaving `C(f)` free variables
preserving `C(f)` exactly. -/
theorem exists_restrict_certificateComplexity_eq_of_monotone {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) :
    ∃ ρ : PartialAssignment (Fin n),
      ρ.free.card = certificateComplexity f ∧
      certificateComplexity (f ∘ ρ.fill) = certificateComplexity f := by
  obtain ⟨ρ, hfree, hsens⟩ := exists_restrict_sensitivity_eq f
  refine ⟨ρ, ?_, ?_⟩
  · rwa [certificateComplexity_eq_sensitivity_of_monotone hf]
  · rw [certificateComplexity_eq_sensitivity_of_monotone (monotone_comp_fill hf ρ),
      certificateComplexity_eq_sensitivity_of_monotone hf, hsens]

/-! ## Connections Between Condensability and Complexity Separations (Section 5) -/

/-- **Transfer of lossless condensation under $\Theta$-equivalence** (Section 5 of
`arXiv:2602.01042`): if $M_1$ condenses losslessly and $M_2 = \Theta(M_1)$, then $M_2$ condenses
losslessly. -/
theorem lossless_condensation_of_theta_equiv
    (M₁ M₂ : ∀ {n : ℕ}, BooleanFunction n → ℕ)
    {c₁ c₂ a b : ℕ}
    (h12 : ∀ {n : ℕ} (f : BooleanFunction n), M₁ f ≤ c₁ * M₂ f)
    (h21 : ∀ {n : ℕ} (f : BooleanFunction n), M₂ f ≤ c₂ * M₁ f)
    (hcond : ∀ {n : ℕ} (f : BooleanFunction n),
      ∃ ρ : PartialAssignment (Fin n),
        ρ.free.card ≤ a * M₁ f ∧ M₁ f ≤ b * M₁ (f ∘ ρ.fill)) :
    ∀ {n : ℕ} (f : BooleanFunction n),
      ∃ ρ : PartialAssignment (Fin n),
        ρ.free.card ≤ (a * c₁) * M₂ f ∧ M₂ f ≤ (c₂ * b * c₁) * M₂ (f ∘ ρ.fill) := by
  intro n f
  obtain ⟨ρ, hfree, hlow⟩ := hcond f
  refine ⟨ρ, ?_, ?_⟩
  · calc ρ.free.card ≤ a * M₁ f := hfree
      _ ≤ a * (c₁ * M₂ f) := Nat.mul_le_mul_left a (h12 f)
      _ = (a * c₁) * M₂ f := (Nat.mul_assoc a c₁ (M₂ f)).symm
  · calc M₂ f ≤ c₂ * M₁ f := h21 f
      _ ≤ c₂ * (b * M₁ (f ∘ ρ.fill)) := Nat.mul_le_mul_left c₂ hlow
      _ ≤ c₂ * (b * (c₁ * M₂ (f ∘ ρ.fill))) :=
          Nat.mul_le_mul_left c₂ (Nat.mul_le_mul_left b (h12 (f ∘ ρ.fill)))
      _ = (c₂ * b * c₁) * M₂ (f ∘ ρ.fill) := by ring

/-- **Condensation vs. quadratic `bs`/`s` separation** (Section 5 of `arXiv:2602.01042`):
if no restriction of `f` to `s(f)` variables satisfies `C * bs(f_ρ)^2 ≥ bs(f)`, then
`bs(f) > C * s(f)^2`. -/
theorem superquadratic_gap_of_no_sqrt_condensation {n : ℕ} (f : BooleanFunction n) (C : ℕ)
    (hno : ∀ ρ : PartialAssignment (Fin n),
      ρ.free.card ≤ sensitivity f → C * blockSensitivity (f ∘ ρ.fill) ^ 2 < blockSensitivity f) :
    C * sensitivity f ^ 2 < blockSensitivity f := by
  obtain ⟨ρ, hfree, hsens⟩ := exists_restrict_sensitivity_eq f
  have hlt := hno ρ hfree.le
  have hle : sensitivity f ≤ blockSensitivity (f ∘ ρ.fill) :=
    hsens ▸ sensitivity_le_blockSensitivity (f ∘ ρ.fill)
  have hsq : C * sensitivity f ^ 2 ≤ C * blockSensitivity (f ∘ ρ.fill) ^ 2 :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle 2)
  exact lt_of_le_of_lt hsq hlt

/-- **Condensation lower bound via Huang's Sensitivity Theorem** (Section 5 of
`arXiv:2602.01042`): for every Boolean function `f`, there exists a restriction `ρ` leaving
`s(f) ≤ bs(f)` free variables such that `bs(f) ≤ 2 * bs(f_ρ)^4`, i.e.,
$\mathsf{bs}(f_\rho) = \Omega(\mathsf{bs}(f)^{1/4})$. -/
theorem exists_restrict_blockSensitivity_pow_four_ge {n : ℕ} (f : BooleanFunction n) :
    ∃ ρ : PartialAssignment (Fin n),
      ρ.free.card = sensitivity f ∧
      ρ.free.card ≤ blockSensitivity f ∧
      blockSensitivity f ≤ 2 * blockSensitivity (f ∘ ρ.fill) ^ 4 := by
  obtain ⟨ρ, hfree, hsens⟩ := exists_restrict_sensitivity_eq f
  refine ⟨ρ, hfree, hfree ▸ sensitivity_le_blockSensitivity f, ?_⟩
  have hhuang := blockSensitivity_le_two_mul_sensitivity_pow_four f
  have hle : sensitivity f ≤ blockSensitivity (f ∘ ρ.fill) :=
    hsens ▸ sensitivity_le_blockSensitivity (f ∘ ρ.fill)
  exact hhuang.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 4))

/-! ## Weak Condensation of Fourier Sparsity (Section 1, Hart 2025) -/

/-- The Fourier sparsity of a Boolean function `f`: the number of subsets `S ⊆ Fin n` with nonzero
Fourier coefficient `f̂(S)` (where `f` is read as $\pm 1$ via `Cslib.BitString.signVal`). -/
noncomputable def fourierSparsity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) ↦
    fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0).card

/-- Auxiliary witness picker on unordered pairs: for any family `ℱ` of `k` finite sets, there exists
a subset `A` of size at most `k * (k - 1) / 2` such that `S ↦ S ∩ A` is injective on `ℱ`. -/
theorem exists_subset_injOn_inter {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ∃ A : Finset α, A.card ≤ ℱ.card * (ℱ.card - 1) / 2 ∧
      Set.InjOn (fun S ↦ S ∩ A) (ℱ : Set (Finset α)) := by
  classical
  induction ℱ using Finset.induction with
  | empty =>
    exact ⟨∅, by simp, fun _ h ↦ by simp at h⟩
  | insert S ℱ hS ih =>
    obtain ⟨A, hAcard, hAinj⟩ := ih
    -- For each `T ∈ ℱ`, pick one element in the symmetric difference of `S` and `T`.
    have hdiff : ∀ T : Finset α, T ∈ ℱ → ∃ x : α, (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S) := by
      intro T hT
      have hne : S ≠ T := fun heq ↦ hS (heq ▸ hT)
      by_contra hall
      push Not at hall
      apply hne
      ext x
      constructor
      · intro hxS
        exact (hall x).1 hxS
      · intro hxT
        exact (hall x).2 hxT
    let W : Finset α := ℱ.attach.image fun ⟨T, hT⟩ ↦ (hdiff T hT).choose
    refine ⟨A ∪ W, ?_, ?_⟩
    · have hWcard : W.card ≤ ℱ.card := by
        calc W.card ≤ ℱ.attach.card := Finset.card_image_le
          _ = ℱ.card := Finset.card_attach
      have hcard : (A ∪ W).card ≤ A.card + W.card := Finset.card_union_le A W
      rw [Finset.card_insert_of_notMem hS, Nat.add_sub_cancel]
      have harith : ℱ.card * (ℱ.card - 1) / 2 + ℱ.card = (ℱ.card + 1) * ℱ.card / 2 := by
        cases h : ℱ.card with
        | zero => simp
        | succ m =>
          have heq : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [Nat.add_sub_cancel, heq, Nat.add_mul_div_left _ _ (by decide)]
      omega
    · intro U hU V hV heq
      dsimp only at heq
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hU hV
      rcases hU with rfl | hU' <;> rcases hV with rfl | hV'
      · rfl
      · exfalso
        let x := (hdiff V hV').choose
        have hxW : x ∈ W := mem_image.mpr ⟨⟨V, hV'⟩, mem_attach _ _, rfl⟩
        have hxAW : x ∈ A ∪ W := mem_union_right A hxW
        have hspec := (hdiff V hV').choose_spec
        rcases hspec with ⟨hxS, hxV⟩ | ⟨hxV, hxS⟩
        · have hx1 : x ∈ U ∩ (A ∪ W) := mem_inter.mpr ⟨hxS, hxAW⟩
          rw [heq] at hx1
          exact hxV (mem_inter.mp hx1).1
        · have hx2 : x ∈ V ∩ (A ∪ W) := mem_inter.mpr ⟨hxV, hxAW⟩
          rw [← heq] at hx2
          exact hxS (mem_inter.mp hx2).1
      · exfalso
        let x := (hdiff U hU').choose
        have hxW : x ∈ W := mem_image.mpr ⟨⟨U, hU'⟩, mem_attach _ _, rfl⟩
        have hxAW : x ∈ A ∪ W := mem_union_right A hxW
        have hspec := (hdiff U hU').choose_spec
        rcases hspec with ⟨hxS, hxU⟩ | ⟨hxU, hxS⟩
        · have hx1 : x ∈ V ∩ (A ∪ W) := mem_inter.mpr ⟨hxS, hxAW⟩
          rw [← heq] at hx1
          exact hxU (mem_inter.mp hx1).1
        · have hx2 : x ∈ U ∩ (A ∪ W) := mem_inter.mpr ⟨hxU, hxAW⟩
          rw [heq] at hx2
          exact hxS (mem_inter.mp hx2).1
      · have hAeq : U ∩ A = V ∩ A := by
          ext x
          constructor
          · intro hx
            have hx1 : x ∈ U ∩ (A ∪ W) := mem_inter.mpr ⟨(mem_inter.mp hx).1,
              mem_union_left W (mem_inter.mp hx).2⟩
            rw [heq] at hx1
            exact mem_inter.mpr ⟨(mem_inter.mp hx1).1, (mem_inter.mp hx).2⟩
          · intro hx
            have hx2 : x ∈ V ∩ (A ∪ W) := mem_inter.mpr ⟨(mem_inter.mp hx).1,
              mem_union_left W (mem_inter.mp hx).2⟩
            rw [← heq] at hx2
            exact mem_inter.mpr ⟨(mem_inter.mp hx2).1, (mem_inter.mp hx).2⟩
        exact hAinj hU' hV' hAeq

/-- **Hart's set-system isomorphism lemma** (cited in Section 1 of `arXiv:2602.01042`):
for any family `ℱ` of `k` finite sets, there exists `A` with `|A| ≤ 3 * k * (k - 1) / 2` such that
`S ↦ S ∩ A` preserves inclusion on `ℱ` and pairwise disjointness on distinct pairs in `ℱ`. -/
theorem exists_set_system_isomorphism_subset {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    ∃ A : Finset α, A.card ≤ 3 * ℱ.card * (ℱ.card - 1) / 2 ∧
      (∀ S ∈ ℱ, ∀ T ∈ ℱ, S ⊆ T ↔ S ∩ A ⊆ T ∩ A) ∧
      (∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → (Disjoint S T ↔ Disjoint (S ∩ A) (T ∩ A))) := by
  classical
  induction ℱ using Finset.induction with
  | empty =>
    exact ⟨∅, by simp, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | insert S ℱ hS ih =>
    obtain ⟨A, hAcard, hAsub, hAdisj⟩ := ih
    let pick (U : Finset α) : Finset α :=
      if h : U.Nonempty then {h.choose} else ∅
    have hpick_card (U : Finset α) : (pick U).card ≤ 1 := by
      simp only [pick]
      split_ifs <;> simp
    have hpick_mem {U : Finset α} (h : U.Nonempty) : ∃ x ∈ pick U, x ∈ U :=
      ⟨h.choose, by simp [pick, h], h.choose_spec⟩
    let W : Finset α := ℱ.biUnion fun T ↦ pick (S \ T) ∪ pick (T \ S) ∪ pick (S ∩ T)
    refine ⟨A ∪ W, ?_, ?_, ?_⟩
    · have hWcard : W.card ≤ 3 * ℱ.card := by
        calc W.card ≤ ∑ T ∈ ℱ, (pick (S \ T) ∪ pick (T \ S) ∪ pick (S ∩ T)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _T ∈ ℱ, 3 := Finset.sum_le_sum fun T _ ↦ by
              have h1 := Finset.card_union_le (pick (S \ T) ∪ pick (T \ S)) (pick (S ∩ T))
              have h2 := Finset.card_union_le (pick (S \ T)) (pick (T \ S))
              have := hpick_card (S \ T)
              have := hpick_card (T \ S)
              have := hpick_card (S ∩ T)
              omega
          _ = 3 * ℱ.card := by simp [mul_comm]
      have hcard : (A ∪ W).card ≤ A.card + W.card := Finset.card_union_le A W
      rw [Finset.card_insert_of_notMem hS, Nat.add_sub_cancel]
      have harith : 3 * ℱ.card * (ℱ.card - 1) / 2 + 3 * ℱ.card =
          3 * (ℱ.card + 1) * ℱ.card / 2 := by
        cases h : ℱ.card with
        | zero => simp
        | succ m =>
          have heq : 3 * (m + 2) * (m + 1) = 3 * (m + 1) * m + 2 * (3 * (m + 1)) := by ring
          rw [Nat.add_sub_cancel, heq, Nat.add_mul_div_left _ _ (by decide)]
      omega
    · intro U hU V hV
      constructor
      · intro hsub x hx
        exact mem_inter.mpr ⟨hsub (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
      · intro hsub
        simp only [mem_insert] at hU hV
        rcases hU with rfl | hU' <;> rcases hV with rfl | hV'
        · exact Subset.rfl
        · by_contra hnot
          have hne : (U \ V).Nonempty := Finset.sdiff_nonempty.mpr hnot
          obtain ⟨x, hxpick, hxmem⟩ := hpick_mem hne
          have hxW : x ∈ W := mem_biUnion.mpr ⟨V, hV',
            mem_union_left _ (mem_union_left _ hxpick)⟩
          have hx1 : x ∈ U ∩ (A ∪ W) := mem_inter.mpr
            ⟨(mem_sdiff.mp hxmem).1, mem_union_right A hxW⟩
          exact (mem_sdiff.mp hxmem).2 (mem_inter.mp (hsub hx1)).1
        · by_contra hnot
          have hne : (U \ V).Nonempty := Finset.sdiff_nonempty.mpr hnot
          obtain ⟨x, hxpick, hxmem⟩ := hpick_mem hne
          have hxW : x ∈ W := mem_biUnion.mpr ⟨U, hU',
            mem_union_left _ (mem_union_right _ hxpick)⟩
          have hx1 : x ∈ U ∩ (A ∪ W) := mem_inter.mpr
            ⟨(mem_sdiff.mp hxmem).1, mem_union_right A hxW⟩
          exact (mem_sdiff.mp hxmem).2 (mem_inter.mp (hsub hx1)).1
        · refine (hAsub U hU' V hV').mpr fun x hx ↦ ?_
          have hx1 : x ∈ U ∩ (A ∪ W) := mem_inter.mpr
            ⟨(mem_inter.mp hx).1, mem_union_left W (mem_inter.mp hx).2⟩
          exact mem_inter.mpr ⟨(mem_inter.mp (hsub hx1)).1, (mem_inter.mp hx).2⟩
    · intro U hU V hV hneUV
      constructor
      · intro hd
        exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
      · intro hd
        simp only [mem_insert] at hU hV
        rcases hU with rfl | hU' <;> rcases hV with rfl | hV'
        · exact absurd rfl hneUV
        · by_contra hnot
          have hne : (U ∩ V).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnot
          obtain ⟨x, hxpick, hxmem⟩ := hpick_mem hne
          have hxW : x ∈ W := mem_biUnion.mpr ⟨V, hV', mem_union_right _ hxpick⟩
          exact disjoint_left.mp hd
            (mem_inter.mpr ⟨(mem_inter.mp hxmem).1, mem_union_right A hxW⟩)
            (mem_inter.mpr ⟨(mem_inter.mp hxmem).2, mem_union_right A hxW⟩)
        · by_contra hnot
          have hne : (V ∩ U).Nonempty :=
            Finset.not_disjoint_iff_nonempty_inter.mp (fun hd ↦ hnot hd.symm)
          obtain ⟨x, hxpick, hxmem⟩ := hpick_mem hne
          have hxW : x ∈ W := mem_biUnion.mpr ⟨U, hU', mem_union_right _ hxpick⟩
          exact disjoint_left.mp hd
            (mem_inter.mpr ⟨(mem_inter.mp hxmem).2, mem_union_right A hxW⟩)
            (mem_inter.mpr ⟨(mem_inter.mp hxmem).1, mem_union_right A hxW⟩)
        · refine (hAdisj U hU' V hV' hneUV).mpr (disjoint_left.mpr fun x h1 h2 ↦ ?_)
          exact disjoint_left.mp hd
            (mem_inter.mpr ⟨(mem_inter.mp h1).1, mem_union_left W (mem_inter.mp h1).2⟩)
            (mem_inter.mpr ⟨(mem_inter.mp h2).1, mem_union_left W (mem_inter.mp h2).2⟩)

/-- **Weak condensation of Fourier sparsity** (Section 1 of `arXiv:2602.01042`): for every Boolean
function `f` with Fourier sparsity `k`, there exists a restriction `ρ` leaving at most
`k * (k - 1) / 2` free variables such that `fourierSparsity (f ∘ ρ.fill) = k`. -/
theorem exists_restrict_fourierSparsity_eq {n : ℕ} (f : BooleanFunction n) :
    ∃ ρ : PartialAssignment (Fin n),
      ρ.free.card ≤ fourierSparsity f * (fourierSparsity f - 1) / 2 ∧
      fourierSparsity (f ∘ ρ.fill) = fourierSparsity f := by
  classical
  let ℱ : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦ fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0
  obtain ⟨A, hAcard, hAinj⟩ := exists_subset_injOn_inter ℱ
  let ρ : PartialAssignment (Fin n) := PartialAssignment.outside A (fun _ ↦ false)
  have hfree : ρ.free = A := PartialAssignment.free_outside A _
  -- Evaluating `chi ℝ S` at `ρ.fill x` collapses `S` to `S ∩ A`.
  have hchi_fill (S : Finset (Fin n)) (x : BitString n) :
      chi ℝ S (ρ.fill x) = chi ℝ (S ∩ A) x := by
    simp only [chi]
    rw [← Finset.prod_inter_mul_prod_sdiff S A]
    have h1 : ∏ i ∈ S ∩ A, (-1 : ℝ) ^ (ρ.fill x i).toNat =
        ∏ i ∈ S ∩ A, (-1 : ℝ) ^ (x i).toNat :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hiA : i ∈ A := (mem_inter.mp hi).2
        simp [ρ, PartialAssignment.outside, PartialAssignment.fill, hiA]
    have h2 : ∏ i ∈ S \ A, (-1 : ℝ) ^ (ρ.fill x i).toNat = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hiA : i ∉ A := (mem_sdiff.mp hi).2
        simp [ρ, PartialAssignment.outside, PartialAssignment.fill, hiA]
    rw [h1, h2, mul_one]
  -- Expand `signVal (f (ρ.fill x))` as a linear combination of characters over `T ∈ Finset.univ`.
  let coeff (T : Finset (Fin n)) : ℝ :=
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S ∩ A = T),
      fourierCoeff (fun x ↦ signVal (f x)) S
  have hexpand : ∀ x : BitString n,
      signVal ((f ∘ ρ.fill) x) = ∑ T : Finset (Fin n), coeff T * chi ℝ T x := by
    intro x
    simp only [Function.comp_apply]
    rw [← sum_fourierCoeff_mul_chi (fun y ↦ signVal (f y)) (ρ.fill x)]
    simp_rw [hchi_fill]
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Finset (Fin n))))
      (g := fun S ↦ S ∩ A)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(mem_filter.mp hS).2]
  have hcoeff_eq : ∀ T : Finset (Fin n),
      fourierCoeff (fun x ↦ signVal ((f ∘ ρ.fill) x)) T = coeff T := by
    intro T
    have hfun : (fun x ↦ signVal ((f ∘ ρ.fill) x)) =
        fun x ↦ ∑ U : Finset (Fin n), coeff U * chi ℝ U x := funext hexpand
    rw [hfun, fourierCoeff_sum_mul_chi]
  -- The nonzero Fourier support of `f ∘ ρ.fill` is exactly `ℱ.image (· ∩ A)`.
  have hsupp : (Finset.univ.filter fun T : Finset (Fin n) ↦
      fourierCoeff (fun x ↦ signVal ((f ∘ ρ.fill) x)) T ≠ 0) = ℱ.image (fun S ↦ S ∩ A) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, hcoeff_eq, mem_image]
    constructor
    · intro hne
      have hex : ∃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S ∩ A = T),
          fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (Finset.sum_eq_zero hall)
      obtain ⟨S, hS, hScoeff⟩ := hex
      exact ⟨S, mem_filter.mpr ⟨mem_univ _, hScoeff⟩, (mem_filter.mp hS).2⟩
    · rintro ⟨S, hS, rfl⟩
      have hS_ne : fourierCoeff (fun x ↦ signVal (f x)) S ≠ 0 := (mem_filter.mp hS).2
      have hsum : coeff (S ∩ A) = fourierCoeff (fun x ↦ signVal (f x)) S := by
        simp only [coeff]
        rw [Finset.sum_eq_single S]
        · intro S' hS' hne
          by_contra hS'ne
          have hS'mem : S' ∈ ℱ := mem_filter.mpr ⟨mem_univ _, hS'ne⟩
          exact hne (hAinj hS'mem hS (mem_filter.mp hS').2)
        · intro hnot
          exact (hnot (mem_filter.mpr ⟨mem_univ S, rfl⟩)).elim
      rw [hsum]
      exact hS_ne
  refine ⟨ρ, hfree ▸ hAcard, ?_⟩
  rw [fourierSparsity, hsupp, Finset.card_image_of_injOn hAinj]
  rfl

end Papers.arxiv_2602_01042
