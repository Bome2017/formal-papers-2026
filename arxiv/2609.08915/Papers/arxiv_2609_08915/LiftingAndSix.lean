module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.FiveLetters
public import Papers.arxiv_2609_08915.SixFlatCerts
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Face-Lifting Recurrence, General Bounds, and Six Letters at Order Two

Proofs of the face-lifting recurrence `H_m(q) ≤ q ^ (m - 2) + H_{m - 1}(q)` (`M-thm:lifting`),
the general two-sided, geometric, iterated, and asymptotic bounds (`M-thmF`,
`M-thm:general-bounds`), the order-preserving Freiman `h`-isomorphic integer copy corollary
(`M-cor:label`), the sharp six-letter theorem at order two `H_6(2) = 24` (`M-thmC`,
`M-thm:six-two`), and the seven-letter bracket `48 ≤ H_7(2) ≤ 56` (`M-cor:seven-two`) from
Sections 7 and 8 (`M-sec:lifting`, `M-sec:six`) of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `exists_primitive_isOrderModel_lifting`, `universalModelDiam_lifting_le` (`M-thm:lifting`).
- `universalModelDiam_two_sided`, `universalModelDiam_le_sum_Ico_of_five_le`,
  `universalModelDiam_three_eq`, `universalModelDiam_six_bounds`, `universalModelDiam_asymptotic`,
  `general_bounds`, `theorem_F` (`M-thmF`, `M-thm:general-bounds`).
- `card_nsmul_eq_of_isAddFreimanIso`, `exists_orderPreserving_addFreimanIso_int` (`M-cor:label`).
- `sharp_six_two_model`, `universalModelDiam_six_two`, `theorem_C` (`M-thmC`, `M-thm:six-two`).
- `universalModelDiam_seven_two_bounds` (`M-cor:seven-two`).

## Source correspondence

- `M-thm:lifting` (lines 1076–1149): `exists_primitive_isOrderModel_lifting`,
  `universalModelDiam_lifting_le`.
- `M-thmF`, `M-thm:general-bounds` (lines 158–164, 1151–1187): `universalModelDiam_two_sided`,
  `universalModelDiam_le_sum_Ico_of_five_le`, `universalModelDiam_three_eq`,
  `universalModelDiam_six_bounds`, `universalModelDiam_asymptotic`, `general_bounds`, `theorem_F`.
- `M-cor:seven-two` (lines 1193–1199): `universalModelDiam_seven_two_bounds`.
- `M-cor:label` (lines 1201–1213): `card_nsmul_eq_of_isAddFreimanIso`,
  `exists_orderPreserving_addFreimanIso_int`.
- `M-thmC`, `M-thm:six-two` (lines 152–154, 1231–1235, 1399–1415): `sharp_six_two_model`,
  `universalModelDiam_six_two`, `theorem_C`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08915

open scoped Pointwise

section FaceLiftingRecurrence

private lemma isFaceChamber_bot {n : ℕ} (q : ℕ) :
    IsFaceChamber (⊥ : Submodule ℝ (Fin n → ℝ)) q {(0 : Fin n → ℝ)} := by
  refine (isFaceChamber_iff ⊥ q {(0 : Fin n → ℝ)}).mpr
    ⟨⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩, 0, rfl, ?_, ?_⟩
  · ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, mem_orderedCone_iff, Submodule.mem_bot]
    refine ⟨fun hx ↦ ⟨⟨hx, fun _ ↦ by simp [hx]⟩, fun _ _ ⟨y, hy, hyv⟩ ↦ ?_⟩, fun h ↦ h.1.1⟩
    simp [hy] at hyv
  · rintro k ⟨y, hy, hyk⟩; rw [Submodule.mem_bot] at hy; simp [hy] at hyk
  · rintro v _ ⟨y, hy, hyv⟩; rw [Submodule.mem_bot] at hy; simp [hy] at hyv

private lemma universalModelDiam_mono_le {m₁ m₂ : ℕ} (q : ℕ) (hle : m₁ ≤ m₂) :
    universalModelDiam m₁ q ≤ universalModelDiam m₂ q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih => exact ih.trans (universalModelDiam_mono (m₁ + d) q)

private def collapseRel {m k : ℕ} (β : Fin m → Fin k) (γ : Fin m → ℤ) : Fin k → ℤ :=
  fun a ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ β i = a), γ i

private lemma isBalanced_collapseRel {m k : ℕ} (β : Fin m → Fin k) {γ : Fin m → ℤ}
    (hbal : IsBalanced γ) : IsBalanced (collapseRel β γ) := by
  rw [isBalanced_iff]
  dsimp [collapseRel]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  exact (isBalanced_iff γ).mp hbal

private lemma balancedMass_collapseRel_le {m k : ℕ} (β : Fin m → Fin k) (γ : Fin m → ℤ) :
    balancedMass (collapseRel β γ) ≤ balancedMass γ := by
  rw [balancedMass_def, balancedMass_def]
  calc ∑ a : Fin k, (collapseRel β γ a).toNat
      ≤ ∑ a : Fin k, ∑ i ∈ Finset.univ.filter (fun i ↦ β i = a), (γ i).toNat :=
        Finset.sum_le_sum fun a _ ↦ by
          have hleZ : collapseRel β γ a ≤
              ∑ i ∈ Finset.univ.filter (fun i ↦ β i = a), ((γ i).toNat : ℤ) :=
            Finset.sum_le_sum fun i _ ↦ by omega
          rw [← Nat.cast_sum] at hleZ; omega
    _ = ∑ i : Fin m, (γ i).toNat :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma dotReal_collapseRel {m k : ℕ} (β : Fin m → Fin k) (π : Fin k → ℝ) (γ : Fin m → ℤ) :
    dotReal π (collapseRel β γ) = dotReal (π ∘ β) γ := by
  rw [dotReal_def, dotReal_def]
  have hterm : ∀ a : Fin k,
      (collapseRel β γ a : ℝ) * π a =
        ∑ i ∈ Finset.univ.filter (fun i ↦ β i = a), (γ i : ℝ) * π (β i) := fun a ↦ by
    dsimp [collapseRel]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a,
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  rfl

private lemma dotInt_collapseRel {m k : ℕ} (β : Fin m → Fin k) (π' : Fin k → ℤ) (γ : Fin m → ℤ) :
    dotInt π' (collapseRel β γ) = dotInt (π' ∘ β) γ := by
  rw [dotInt_def, dotInt_def]
  have hterm : ∀ a : Fin k,
      collapseRel β γ a * π' a =
        ∑ i ∈ Finset.univ.filter (fun i ↦ β i = a), γ i * π' (β i) := fun a ↦ by
    dsimp [collapseRel]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a,
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  rfl

/-- **`M-thm:lifting` (model construction)**: for `3 ≤ m` and `2 ≤ q`, every strictly increasing
`m`-letter real alphabet `T` admits a primitive order-preserving `q`-model of diameter at most
`q ^ (m - 2) + universalModelDiam (m - 1) q`. -/
theorem exists_primitive_isOrderModel_lifting {m q : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q)
    {T : Fin m → ℝ} (hT : StrictMono T) :
    ∃ S : Fin m → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
      alphabetDiam S ≤ q ^ (m - 2) + universalModelDiam (m - 1) q := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hn2 : 2 ≤ n := by omega
  have hd_ge1 : 1 ≤ kernelDim q T := one_le_kernelDim (by omega : 1 ≤ n) q hT
  by_cases hd1 : kernelDim q T = 1
  · have hlt := shortRelRank_lt (by omega : 1 ≤ n) q hT
    have hrank : shortRelRank q T = n - 1 := by rw [kernelDim_def] at hd1; omega
    obtain ⟨w, _, hw_prim, _, hw_mod, _, _, hdiam⟩ :=
      max_rank_primitive_model (by omega : 1 ≤ n) hT hrank
    exact ⟨w, hw_prim, hw_mod, hdiam.trans (Nat.le_add_right _ _)⟩
  · have hd2 : 2 ≤ kernelDim q T := by omega
    let L := realKernel q T
    have hdimL : Module.finrank ℝ L = kernelDim q T := finrank_realKernel q T
    obtain ⟨δ, hδ_mem, hδ_li, _⟩ := exists_zeroProfile_basis q T
    let B : Fin (shortRelRank q T) → (Fin n → ℤ) := fun j ↦ deleteZero (δ j)
    have hL_eq : L = realKernelOfRows B := by
      let uQ : Fin (shortRelRank q T) → (Fin n → ℚ) := fun j i ↦ (B j i : ℚ)
      have hsp : Submodule.span ℚ (Set.range uQ) = shortRelSubspace q T :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ deleteZero_mem_shortRelSubspace (hδ_mem j))
          (by rw [finrank_span_eq_card hδ_li, Fintype.card_fin, ← shortRelRank_def])
      ext x; rw [mem_realKernel_iff, mem_realKernelOfRows_iff]
      refine ⟨fun hx j ↦ by exact_mod_cast hx (uQ j) (deleteZero_mem_shortRelSubspace (hδ_mem j)),
        fun hx v hv ↦ ?_⟩
      rw [← hsp] at hv; induction hv using Submodule.span_induction with
      | mem _ hw => obtain ⟨j, rfl⟩ := hw; exact_mod_cast hx j
      | zero => simp
      | add _ _ _ _ hw₁ hw₂ => simp [add_mul, Finset.sum_add_distrib, hw₁, hw₂]
      | smul _ _ _ hw => simp [mul_assoc, ← Finset.mul_sum, hw]
    obtain ⟨k₀, hk₀_act, hfaceW₁, hdimW₁_eq, _⟩ :=
      exists_ordering_facet (isOrderingFace_self_realKernel q hT)
        (by rw [finrank_realKernel]; omega) hδ_li hL_eq
    let W₁ := L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀))
    have hdimW₁_ge1 : 1 ≤ Module.finrank ℝ W₁ := by
      change 1 ≤ Module.finrank ℝ ↥(L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀)))
      rw [hdimW₁_eq, hdimL]; omega
    obtain ⟨C_p, hC_p, _⟩ :=
      chamber_extension_of_le (bot_le : ⊥ ≤ W₁) hfaceW₁.hasOrderedRelint (isFaceChamber_bot q)
    obtain ⟨_, p, hpC_p, hp_ord, hp_hyp⟩ := (isFaceChamber_iff W₁ q C_p).mp hC_p
    have hp_cone : p ∈ orderedCone W₁ := hC_p.subset_orderedCone hpC_p
    have hpW₁ : p ∈ W₁ := (mem_orderedCone_iff.mp hp_cone).1
    obtain ⟨_, hp_nn, hp_mono⟩ := mem_orderedCone_iff_monotone.mp hp_cone
    have hp_ne : p ≠ 0 := fun hp0 ↦ by
      obtain ⟨y₀, hy₀W₁, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show W₁ ≠ ⊥ from fun hb ↦ by rw [hb, finrank_bot] at hdimW₁_ge1; omega)
      have hex_k : ∃ a : Fin n, rowDotReal (orderBoundaryRow a) y₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hy₀_ne (orderedCone_pointed (L := ⊤)
          (mem_orderedCone_iff.mpr
            ⟨Submodule.mem_top, fun a ↦ by rw [← rowDotReal_apply]; exact (hall a).ge⟩)
          (mem_orderedCone_iff.mpr
            ⟨Submodule.mem_top, fun a ↦ by rw [← rowDotReal_apply, map_neg, hall a, neg_zero]⟩))
      obtain ⟨a, ha⟩ := hex_k
      have hpos := hp_ord a ⟨y₀, hy₀W₁, by rw [← rowDotReal_apply]; exact ha⟩
      simp [hp0] at hpos
    have hp_last_pos : 0 < p ⟨n - 1, by omega⟩ :=
      height_pos_of_mem_orderedCone_ne_zero (by omega : 1 ≤ n) hp_cone hp_ne
    let P : Fin (n + 1) → ℝ := Fin.cons 0 p
    have hP_mono : Monotone P := fun i j hij ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact le_rfl
        · exact hp_nn j'
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (Fin.not_le.mpr (Fin.succ_pos i'))
        · exact hp_mono (Fin.succ_le_succ_iff.mp hij)
    have hP_col : P k₀.succ = P k₀.castSucc := by
      have hk0 : rowDotReal (orderBoundaryRow k₀) p = 0 := hpW₁.2
      rw [rowDotReal_apply] at hk0
      rcases n with _ | n'
      · omega
      · rcases Fin.eq_zero_or_eq_succ k₀ with rfl | ⟨j, rfl⟩
        · rw [sum_orderBoundaryRow_zero_mul] at hk0; simpa [P] using hk0
        · rw [sum_orderBoundaryRow_succ_mul] at hk0
          have : p j.succ = p j.castSucc := by linarith
          simpa [P, Fin.castSucc_succ] using this
    let V : Finset ℝ := Finset.univ.image P
    let k : ℕ := V.card
    have hk_le_n : k ≤ n := by
      have hV_sub : V ⊆ (Finset.univ.erase k₀.succ).image P := fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        by_cases hi : i = k₀.succ
        · subst hi
          exact Finset.mem_image.mpr ⟨k₀.castSucc,
            Finset.mem_erase.mpr ⟨k₀.castSucc_lt_succ.ne, Finset.mem_univ _⟩, hP_col.symm⟩
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
      calc k ≤ ((Finset.univ.erase k₀.succ).image P).card := Finset.card_le_card hV_sub
        _ ≤ (Finset.univ.erase k₀.succ).card := Finset.card_image_le
        _ = n := by simp
    have hk_ge2 : 2 ≤ k := by
      have h0V : (0 : ℝ) ∈ V := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
      have hlV : p ⟨n - 1, by omega⟩ ∈ V :=
        Finset.mem_image.mpr ⟨(⟨n - 1, by omega⟩ : Fin n).succ, Finset.mem_univ _, rfl⟩
      have hsub : ({0, p ⟨n - 1, by omega⟩} : Finset ℝ) ⊆ V := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0V
        · rw [Finset.mem_singleton.mp hx']; exact hlV
      calc 2 = ({0, p ⟨n - 1, by omega⟩} : Finset ℝ).card :=
            (Finset.card_pair hp_last_pos.ne).symm
        _ ≤ k := Finset.card_le_card hsub
    let iso := V.orderIsoOfFin rfl
    let π : Fin k → ℝ := fun a ↦ (iso a).1
    have hπ_sm : StrictMono π := fun a b hab ↦ iso.strictMono hab
    let β : Fin (n + 1) → Fin k := fun i ↦
      iso.symm ⟨P i, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
    have hπβ : ∀ i : Fin (n + 1), π (β i) = P i := fun i ↦ by
      simp [π, β]
    have hπ_comp : π ∘ β = P := funext hπβ
    have hβ_mono : Monotone β := fun i j hij ↦
      iso.symm.monotone (Subtype.mk_le_mk.mpr (hP_mono hij))
    have hβ_surj : Function.Surjective β := fun a ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (iso a).2
      refine ⟨i, ?_⟩
      apply hπ_sm.injective
      rw [hπβ i, hi]
    have hβ0 : β 0 = ⟨0, by omega⟩ := by
      apply le_antisymm _ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      obtain ⟨i, hi⟩ := hβ_surj ⟨0, by omega⟩
      rw [← hi]; exact hβ_mono (Fin.zero_le i)
    have hβ_last : β (Fin.last n) = ⟨k - 1, by omega⟩ := by
      apply le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (β (Fin.last n)).isLt))
      obtain ⟨i, hi⟩ := hβ_surj ⟨k - 1, by omega⟩
      rw [← hi]; exact hβ_mono (Fin.le_last i)
    obtain ⟨π', hπ'_mod, hπ'_prim, hπ'_diam⟩ :=
      exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam hk_ge2
        (exists_isOrderModel q hπ_sm)
    have hπ'_sm : StrictMono π' := hπ'_mod.strictMono_int
    have hπ'0 : π' ⟨0, by omega⟩ = 0 := by
      obtain ⟨hm_pos, h0, _⟩ := hπ'_prim; exact h0
    have hπ'_last : π' ⟨k - 1, by omega⟩ = (alphabetDiam π' : ℤ) := by
      have hc := intCast_alphabetDiam (by omega : 0 < k) hπ'_sm.monotone
      rw [hπ'0, sub_zero] at hc; exact hc.symm
    have hdiam_π' : alphabetDiam π' ≤ universalModelDiam n q :=
      hπ'_diam.le.trans ((minModelDiam_le_universalModelDiam hπ_sm).trans
        (universalModelDiam_mono_le q hk_le_n))
    let U : Fin (n + 1) → ℤ := π' ∘ β
    have hU0 : U 0 = 0 := by dsimp [U]; rw [hβ0, hπ'0]
    have hU_mono : Monotone U := hπ'_sm.monotone.comp hβ_mono
    let u : Fin n → ℤ := fun j ↦ U j.succ
    have hU_eq : U = Fin.cons 0 u := by
      ext i; exact Fin.cases hU0 (fun _ ↦ rfl) i
    let uR : Fin n → ℝ := fun j ↦ (u j : ℝ)
    have hdot_iff : ∀ γ : Fin (n + 1) → ℤ, IsBalanced γ → balancedMass γ ≤ q →
        (dotReal P γ = 0 ↔ dotInt U γ = 0) := fun γ hbal hmass ↦ by
      rw [← hπ_comp, ← dotReal_collapseRel, ← dotInt_collapseRel]
      exact (isOrderModel_iff_int.mp hπ'_mod).2.2 (collapseRel β γ)
        (isBalanced_collapseRel β hbal) ((balancedMass_collapseRel_le β γ).trans hmass)
    have hrow_P : ∀ r : Fin n → ℤ, dotReal P (restoreZero r) = rowDotReal r p := fun r ↦ by
      rw [dotReal_def, Fin.sum_univ_succ, rowDotReal_apply]; simp [P]
    have hrow_U : ∀ r : Fin n → ℤ, (dotInt U (restoreZero r) : ℝ) = rowDotReal r uR := fun r ↦ by
      rw [dotInt_def, Fin.sum_univ_succ, rowDotReal_apply]; simp [hU_eq, uR]
    have huL : uR ∈ L := by
      rw [hL_eq, mem_realKernelOfRows_iff]; intro j
      have hp0 : dotReal P (δ j) = 0 := by
        rw [← (hδ_mem j).1.restoreZero_deleteZero, hrow_P, rowDotReal_apply]
        exact (mem_realKernelOfRows_iff.mp (hL_eq ▸ hpW₁.1)) j
      have hu0 : dotInt U (δ j) = 0 :=
        (hdot_iff (δ j) (hδ_mem j).1 (hδ_mem j).2.1).mp hp0
      have hcast : (dotInt U (restoreZero (B j)) : ℝ) = 0 := by
        dsimp [B]; rw [(hδ_mem j).1.restoreZero_deleteZero, hu0, Int.cast_zero]
      rw [hrow_U, rowDotReal_apply] at hcast; exact hcast
    have hord_zero_iff : ∀ a : Fin n,
        rowDotReal (orderBoundaryRow a) uR = 0 ↔ rowDotReal (orderBoundaryRow a) p = 0 :=
      fun a ↦ by
        have hgap_P : rowDotReal (orderBoundaryRow a) p = P a.succ - P a.castSucc := by
          rw [rowDotReal_apply]
          rcases n with _ | n'
          · omega
          · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
            · rw [sum_orderBoundaryRow_zero_mul]; simp [P]
            · rw [sum_orderBoundaryRow_succ_mul]; simp [P, Fin.castSucc_succ]
        have hgap_U : rowDotReal (orderBoundaryRow a) uR = (U a.succ : ℝ) - (U a.castSucc : ℝ) := by
          rw [rowDotReal_apply]
          rcases n with _ | n'
          · omega
          · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
            · rw [sum_orderBoundaryRow_zero_mul]; simp [hU_eq, uR]
            · rw [sum_orderBoundaryRow_succ_mul]; simp [hU_eq, uR, Fin.castSucc_succ]
        rw [hgap_U, hgap_P, sub_eq_zero, sub_eq_zero, Int.cast_inj]
        dsimp [U]
        rw [hπ'_sm.injective.eq_iff, ← hπ_sm.injective.eq_iff, hπβ, hπβ]
    have huW₁ : uR ∈ W₁ := ⟨huL, (hord_zero_iff k₀).mpr hpW₁.2⟩
    have hu_ord_nn : ∀ a : Fin n, 0 ≤ rowDotReal (orderBoundaryRow a) uR := fun a ↦ by
      rw [rowDotReal_apply]
      rcases n with _ | n'
      · omega
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        · rw [sum_orderBoundaryRow_zero_mul]
          have : 0 ≤ U 1 := hU0 ▸ hU_mono (Fin.zero_le 1)
          dsimp only [uR, u]
          exact_mod_cast this
        · rw [sum_orderBoundaryRow_succ_mul]
          have : U j.succ.castSucc ≤ U j.succ.succ := hU_mono j.succ.castSucc_lt_succ.le
          rw [Fin.castSucc_succ] at this
          have hR : (u j.castSucc : ℝ) ≤ (u j.succ : ℝ) := by exact_mod_cast this
          dsimp only [uR]
          linarith
    have hu_cone : uR ∈ orderedCone W₁ :=
      mem_orderedCone_iff.mpr ⟨huW₁, fun a ↦ by rw [← rowDotReal_apply]; exact hu_ord_nn a⟩
    have hu_ord_pos : ∀ a : Fin n, (∃ y ∈ W₁, ∑ j, (orderBoundaryRow a j : ℝ) * y j ≠ 0) →
        0 < ∑ j, (orderBoundaryRow a j : ℝ) * uR j := fun a ha ↦ by
      refine lt_of_le_of_ne (by rw [← rowDotReal_apply]; exact hu_ord_nn a) fun heq ↦ ?_
      have hp0 := (hord_zero_iff a).mp (by rw [rowDotReal_apply]; exact heq.symm)
      rw [rowDotReal_apply] at hp0
      exact (hp_ord a ha).ne' hp0
    have hu_hyp_nz : ∀ v ∈ shortHyperplanes n q, (∃ y ∈ W₁, ∑ j, (v j : ℝ) * y j ≠ 0) →
        ∑ j, (v j : ℝ) * uR j ≠ 0 := fun v hv hv_act hu0 ↦ by
      have hp_nz := hp_hyp v hv hv_act
      have hbal_v : IsBalanced (restoreZero v) := isBalanced_restoreZero v
      have hmass_v : balancedMass (restoreZero v) ≤ q := mem_shortHyperplanes_iff.mp hv
      have hu_int0 : dotInt U (restoreZero v) = 0 := by
        apply (Int.cast_eq_zero (α := ℝ)).mp
        rw [hrow_U, rowDotReal_apply]; exact hu0
      have hp0 : dotReal P (restoreZero v) = 0 := (hdot_iff _ hbal_v hmass_v).mpr hu_int0
      rw [hrow_P, rowDotReal_apply] at hp0
      exact hp_nz hp0
    let σF : (Fin n → ℤ) → ℤ := fun v ↦ if 0 < rowDotReal v uR then 1 else -1
    let CF : Set (Fin n → ℝ) := {x ∈ orderedCone W₁ | ∀ v ∈ shortHyperplanes n q,
      (∃ y ∈ W₁, ∑ j, (v j : ℝ) * y j ≠ 0) → 0 ≤ (σF v : ℝ) * ∑ j, (v j : ℝ) * x j}
    have huCF : uR ∈ CF := by
      refine ⟨hu_cone, fun v hv hnv ↦ ?_⟩
      have hne := hu_hyp_nz v hv hnv
      dsimp [σF]; split_ifs with hp
      · rw [rowDotReal_apply] at hp; simpa using hp.le
      · rw [rowDotReal_apply] at hp
        have hlt : ∑ j, (v j : ℝ) * uR j < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
        simp [hlt.le]
    have hCF : IsFaceChamber W₁ q CF :=
      (isFaceChamber_iff W₁ q CF).mpr
        ⟨⟨σF, fun v ↦ by dsimp [σF]; split_ifs <;> simp, rfl⟩, uR, huCF, hu_ord_pos, hu_hyp_nz⟩
    obtain ⟨C, hC, hC_inter⟩ :=
      chamber_extension (isOrderingFace_self_realKernel q hT) k₀ hCF
    have hnot_L_le_W₁ : ¬ L ≤ W₁ := fun hle ↦ by
      obtain ⟨x, hxL, hxk⟩ := hk₀_act
      rw [← rowDotReal_apply] at hxk
      exact hxk (hle hxL).2
    obtain ⟨v_pt, hv_ptC, hv_pt_out⟩ := hC.exists_not_mem hnot_L_le_W₁
    obtain ⟨v, hvC, hv_out, _, hv_le⟩ :=
      exists_chamber_extreme_ray_outside (by omega : 1 ≤ n) (by omega : 1 ≤ q) hδ_li hL_eq hC
        hv_ptC hv_pt_out
    have hv_bound : v ⟨n - 1, by omega⟩ ≤ (q : ℤ) ^ (n - 1) := by
      have hprod_le : (∏ j : Fin (shortRelRank q T), (balancedMass (restoreZero (B j)) : ℤ)) ≤
          (q : ℤ) ^ shortRelRank q T := by
        have hN : ∏ j : Fin (shortRelRank q T), balancedMass (restoreZero (B j)) ≤
            q ^ shortRelRank q T := by
          refine (Finset.prod_le_prod (g := fun _ ↦ q) fun j _ ↦ ?_).trans_eq (by simp)
          dsimp [B]; rw [(hδ_mem j).1.restoreZero_deleteZero]; exact (hδ_mem j).2.1
        exact_mod_cast hN
      have hlt_r := shortRelRank_lt (by omega : 1 ≤ n) q hT
      have hexp : shortRelRank q T + (Module.finrank ℝ L - 1) = n - 1 := by
        rw [hdimL, kernelDim_def]; omega
      calc v ⟨n - 1, by omega⟩
          ≤ (∏ j : Fin (shortRelRank q T), (balancedMass (restoreZero (B j)) : ℤ)) *
              (q : ℤ) ^ (Module.finrank ℝ L - 1) := hv_le
        _ ≤ (q : ℤ) ^ shortRelRank q T * (q : ℤ) ^ (Module.finrank ℝ L - 1) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = (q : ℤ) ^ (n - 1) := by rw [← pow_add, hexp]
    have hlast_eq : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
    have hu_bound : u ⟨n - 1, by omega⟩ ≤ (universalModelDiam n q : ℤ) := by
      have hu_eq_diam : u ⟨n - 1, by omega⟩ = (alphabetDiam π' : ℤ) := by
        change π' (β (⟨n - 1, by omega⟩ : Fin n).succ) = (alphabetDiam π' : ℤ)
        rw [hlast_eq, hβ_last, hπ'_last]
      rw [hu_eq_diam]; exact_mod_cast hdiam_π'
    have huC : uR ∈ C := by
      have : uR ∈ C ∩ (W₁ : Set (Fin n → ℝ)) := by
        change _ ∈ C ∩
          ((L ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀)) : Submodule ℝ _) : Set _)
        rw [hC_inter]; exact huCF
      exact this.1
    have hsup_eq_L : W₁ ⊔ (ℝ ∙ fun j ↦ (v j : ℝ)) = L := by
      have hvL : (fun j ↦ (v j : ℝ)) ∈ L :=
        (mem_orderedCone_iff.mp (hC.subset_orderedCone hvC)).1
      have hsup_le : W₁ ⊔ (ℝ ∙ fun j ↦ (v j : ℝ)) ≤ L :=
        sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL))
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (le_sup_left : W₁ ≤ W₁ ⊔ (ℝ ∙ fun j ↦ (v j : ℝ)))
        fun heq ↦ hv_out (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      have hle := Submodule.finrank_mono hsup_le
      have h1 : Module.finrank ℝ W₁ = Module.finrank ℝ L - 1 := hdimW₁_eq
      exact Submodule.eq_of_le_of_finrank_eq hsup_le (by omega)
    let w_tot : Fin n → ℤ := u + v
    let w_totR : Fin n → ℝ := fun j ↦ (w_tot j : ℝ)
    have hw_totC : w_totR ∈ C := by
      have heq : w_totR = uR + fun j ↦ (v j : ℝ) := by ext j; simp [w_totR, w_tot, uR]
      rw [heq]; exact hC.add_mem huC hvC
    have hw_tot_ord : ∀ a : Fin n, 0 < ∑ j, (orderBoundaryRow a j : ℝ) * w_totR j := fun a ↦ by
      have h1 := (mem_orderedCone_iff.mp (hC.subset_orderedCone huC)).2 a
      have h2 := (mem_orderedCone_iff.mp (hC.subset_orderedCone hvC)).2 a
      have hw_nn := (mem_orderedCone_iff.mp (hC.subset_orderedCone hw_totC)).2 a
      refine lt_of_le_of_ne hw_nn fun heq ↦ ?_
      rw [← rowDotReal_apply] at h1 h2
      have hsum : rowDotReal (orderBoundaryRow a) uR +
          rowDotReal (orderBoundaryRow a) (fun j ↦ (v j : ℝ)) = 0 := by
        rw [← map_add]; simpa [w_totR, w_tot, uR, add_mul, Finset.sum_add_distrib] using heq.symm
      have hu0 : rowDotReal (orderBoundaryRow a) uR = 0 := by linarith
      have hv0 : rowDotReal (orderBoundaryRow a) (fun j ↦ (v j : ℝ)) = 0 := by linarith
      have hW_ker : W₁ ≤ LinearMap.ker (rowDotReal (orderBoundaryRow a)) := fun y hyW₁ ↦ by
        by_contra hne
        rw [rowDotReal_apply] at hu0
        exact (hu_ord_pos a ⟨y, hyW₁, by rw [← rowDotReal_apply]; exact hne⟩).ne' hu0
      have hL_ker : L ≤ LinearMap.ker (rowDotReal (orderBoundaryRow a)) := by
        rw [← hsup_eq_L]
        exact sup_le hW_ker (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0))
      have htz := hL_ker (translateZero_mem_realKernel q T)
      rw [LinearMap.mem_ker, rowDotReal_apply] at htz
      rcases n with _ | n'
      · omega
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        · rw [sum_orderBoundaryRow_zero_mul] at htz; linarith [translateZero_pos hT 0]
        · rw [sum_orderBoundaryRow_succ_mul] at htz
          linarith [translateZero_strictMono hT j.castSucc_lt_succ]
    let S₀ : Fin (n + 1) → ℤ := Fin.cons 0 w_tot
    have hS₀_sm : StrictMono S₀ := by
      rcases n with _ | n'
      · omega
      · refine Fin.strictMono_iff_lt_succ.mpr fun a ↦ Fin.cases (by
          have h0 := hw_tot_ord 0; rw [sum_orderBoundaryRow_zero_mul] at h0
          exact Int.cast_pos.mp h0) (fun j ↦ by
          have hj := hw_tot_ord j.succ; rw [sum_orderBoundaryRow_succ_mul] at hj
          rw [Fin.castSucc_succ j]; simp only [S₀, Fin.cons_succ]
          exact (Int.cast_lt (R := ℝ)).mp (by dsimp [w_totR] at hj; linarith)) a
    have hS₀_mod : IsOrderModel q T S₀ := by
      refine isOrderModel_iff_int.mpr ⟨hT, hS₀_sm, fun γ hbal hmass ↦ ?_⟩
      have hwL : w_totR ∈ L := (mem_orderedCone_iff.mp (hC.subset_orderedCone hw_totC)).1
      have hdot_eq : (dotInt S₀ γ : ℝ) = ∑ j : Fin n, (deleteZero γ j : ℝ) * w_totR j := by
        have h0 : γ 0 = -∑ j : Fin n, γ j.succ := by
          have hs : γ 0 + ∑ j : Fin n, γ j.succ = 0 := by
            rw [← Fin.sum_univ_succ]; exact (isBalanced_iff γ).mp hbal
          omega
        rw [dotInt_def, Fin.sum_univ_succ, h0]; simp [S₀, w_totR, deleteZero_apply]
      refine ⟨fun hdotT ↦ ?_, fun hdotS ↦ by_contra fun hdotT ↦ ?_⟩
      · have h0 : ∑ j : Fin n, (deleteZero γ j : ℝ) * w_totR j = 0 := by
          exact_mod_cast (mem_realKernel_iff.mp hwL) _
            (deleteZero_mem_shortRelSubspace ⟨hbal, hmass, hdotT⟩)
        rw [← hdot_eq, Int.cast_eq_zero] at h0; exact h0
      · obtain ⟨⟨σ, hσ, hC_eq⟩, _⟩ := (isFaceChamber_iff L q C).mp hC
        have hmem : deleteZero γ ∈ shortHyperplanes n q := by
          rw [mem_shortHyperplanes_iff, hbal.restoreZero_deleteZero]; exact hmass
        have hact : ∃ y ∈ L, ∑ j, (deleteZero γ j : ℝ) * y j ≠ 0 :=
          ⟨translateZero T, translateZero_mem_realKernel q T,
            by rw [← hbal.dotReal_eq_sum_translateZero T]; exact hdotT⟩
        have h1 : 0 ≤ (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) uR := by
          rw [hC_eq] at huC; rw [rowDotReal_apply]; exact huC.2 _ hmem hact
        have h2 :
            0 ≤ (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) (fun j ↦ (v j : ℝ)) := by
          rw [hC_eq] at hvC; rw [rowDotReal_apply]; exact hvC.2 _ hmem hact
        have hsum : (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) uR +
            (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) (fun j ↦ (v j : ℝ)) = 0 := by
          change dotInt S₀ γ = 0 at hdotS
          rw [← mul_add, ← map_add]
          have heq : uR + (fun j ↦ (v j : ℝ)) = w_totR := by ext j; simp [w_totR, w_tot, uR]
          rw [heq, rowDotReal_apply, ← hdot_eq, hdotS, Int.cast_zero, mul_zero]
        have hσ_ne : (σ (deleteZero γ) : ℝ) ≠ 0 := by
          rcases hσ (deleteZero γ) with hs | hs <;> simp [hs]
        have hu0 : rowDotReal (deleteZero γ) uR = 0 :=
          (mul_eq_zero.mp (by linarith :
            (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) uR = 0)).resolve_left hσ_ne
        have hv0 : rowDotReal (deleteZero γ) (fun j ↦ (v j : ℝ)) = 0 :=
          (mul_eq_zero.mp (by linarith :
            (σ (deleteZero γ) : ℝ) * rowDotReal (deleteZero γ) (fun j ↦ (v j : ℝ)) = 0))
            |>.resolve_left hσ_ne
        have hW_ker : W₁ ≤ LinearMap.ker (rowDotReal (deleteZero γ)) := fun y hyW₁ ↦ by
          by_contra hne
          rw [rowDotReal_apply] at hu0
          exact hu_hyp_nz (deleteZero γ) hmem ⟨y, hyW₁, by rw [← rowDotReal_apply]; exact hne⟩ hu0
        have hL_ker : L ≤ LinearMap.ker (rowDotReal (deleteZero γ)) := by
          rw [← hsup_eq_L]
          exact sup_le hW_ker (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0))
        have htz := hL_ker (translateZero_mem_realKernel q T)
        rw [LinearMap.mem_ker, rowDotReal_apply, ← hbal.dotReal_eq_sum_translateZero T] at htz
        exact hdotT htz
    have hS₀_diam : (alphabetDiam S₀ : ℤ) = w_tot ⟨n - 1, by omega⟩ := by
      rw [intCast_alphabetDiam_succ hS₀_sm.monotone, ← hlast_eq]
      exact sub_zero (w_tot ⟨n - 1, by omega⟩)
    have hw_tot_le :
        w_tot ⟨n - 1, by omega⟩ ≤ (q : ℤ) ^ (n - 1) + (universalModelDiam n q : ℤ) := by
      change u ⟨n - 1, by omega⟩ + v ⟨n - 1, by omega⟩ ≤ _
      linarith
    exact ⟨gcdReduce S₀, isPrimitiveAlphabet_gcdReduce (by omega) hS₀_sm (Nat.succ_pos n) rfl,
      isOrderModel_gcdReduce (by omega) hS₀_mod,
      Int.ofNat_le.mp (((Int.ofNat_le.mpr (alphabetDiam_gcdReduce_le hS₀_sm.monotone)).trans_eq
        hS₀_diam).trans hw_tot_le |>.trans_eq (by push_cast; rfl))⟩

/-- **Face-lifting recurrence (`M-thm:lifting`, `M-eq:recurrence`)**: for `3 ≤ m` and `2 ≤ q`,
`universalModelDiam m q ≤ q ^ (m - 2) + universalModelDiam (m - 1) q`. -/
theorem universalModelDiam_lifting_le {m q : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q) :
    universalModelDiam m q ≤ q ^ (m - 2) + universalModelDiam (m - 1) q := by
  refine universalModelDiam_le fun T hT ↦ ?_
  obtain ⟨S, _, hmod, hdiam⟩ := exists_primitive_isOrderModel_lifting hm hq hT
  exact (minModelDiam_le hmod).trans hdiam

end FaceLiftingRecurrence

section GeneralBoundsAndFreimanCopies

/-- **`M-eq:two-sided`**: for `3 ≤ m` and `2 ≤ q`, `q ^ (m - 2) + q ^ (m - 3) ≤ H_m(q)`,
`H_m(q) ≤ q ^ (m - 2) + H_{m - 1}(q)`, and `H_m(q) ≤ ∑_{j = 0}^{m - 2} q ^ j`. -/
theorem universalModelDiam_two_sided {m q : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q) :
    q ^ (m - 2) + q ^ (m - 3) ≤ universalModelDiam m q ∧
      universalModelDiam m q ≤ q ^ (m - 2) + universalModelDiam (m - 1) q ∧
      universalModelDiam m q ≤ ∑ j ∈ Finset.range (m - 1), q ^ j := by
  refine ⟨?_, universalModelDiam_lifting_le hm hq, universalModelDiam_le_geom_sum (by omega) hq⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨T, hT, _, hmin⟩ := corank_two_universal_sharp k hq
  have hpow : q ^ (k + 3 - 2) + q ^ (k + 3 - 3) = q ^ k * (q + 1) := by
    change q ^ (k + 1) + q ^ k = q ^ k * (q + 1); rw [pow_succ]; ring
  rw [hpow, ← hmin]
  exact minModelDiam_le_universalModelDiam hT

/-- **`M-eq:m-ge-5`**: for `5 ≤ m` and `2 ≤ q`,
`q ^ (m - 2) + q ^ (m - 3) ≤ H_m(q) ≤ ∑_{j = 2}^{m - 2} q ^ j`. -/
theorem universalModelDiam_le_sum_Ico_of_five_le {m q : ℕ} (hm : 5 ≤ m) (hq : 2 ≤ q) :
    q ^ (m - 2) + q ^ (m - 3) ≤ universalModelDiam m q ∧
      universalModelDiam m q ≤ ∑ j ∈ Finset.Ico 2 (m - 1), q ^ j := by
  refine ⟨(universalModelDiam_two_sided (by omega) hq).1, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    rw [universalModelDiam_five_eq hq]
    have hIco : Finset.Ico 2 (5 + 0 - 1) = {2, 3} := by decide
    rw [hIco, Finset.sum_pair (by decide)]; linarith
  | succ d ih =>
    have hrec := universalModelDiam_lifting_le (m := 5 + (d + 1)) (by omega) hq
    have htop : 5 + (d + 1) - 1 = (5 + d - 1) + 1 := by omega
    have hexp : 5 + (d + 1) - 2 = 5 + d - 1 := by omega
    have hprev : 5 + (d + 1) - 1 = 5 + d := by omega
    rw [htop, Finset.sum_Ico_succ_top (by omega : 2 ≤ 5 + d - 1)]
    calc universalModelDiam (5 + (d + 1)) q
        ≤ q ^ (5 + (d + 1) - 2) + universalModelDiam (5 + (d + 1) - 1) q := hrec
      _ = q ^ (5 + d - 1) + universalModelDiam (5 + d) q := by rw [hexp, hprev]
      _ ≤ q ^ (5 + d - 1) + ∑ j ∈ Finset.Ico 2 (5 + d - 1), q ^ j := Nat.add_le_add_left ih _
      _ = (∑ j ∈ Finset.Ico 2 (5 + d - 1), q ^ j) + q ^ (5 + d - 1) := add_comm _ _

/-- **Exact three-letter universal radius (`M-thm:general-bounds`)**: `H_3(q) = q + 1` for every
`q ≥ 2`. -/
theorem universalModelDiam_three_eq {q : ℕ} (hq : 2 ≤ q) :
    universalModelDiam 3 q = q + 1 := by
  obtain ⟨hlo, hup, _⟩ := universalModelDiam_two_sided (m := 3) (le_refl 3) hq
  rw [universalModelDiam_two] at hup
  change q ^ 1 + q ^ 0 ≤ universalModelDiam 3 q at hlo
  change universalModelDiam 3 q ≤ q ^ 1 + 1 at hup
  rw [pow_one, pow_zero] at hlo
  rw [pow_one] at hup
  omega

/-- **Six-letter universal bracket (`M-eq:six-bracket`)**: for `2 ≤ q`,
`q ^ 4 + q ^ 3 ≤ H_6(q) ≤ q ^ 4 + q ^ 3 + q ^ 2`. -/
theorem universalModelDiam_six_bounds {q : ℕ} (hq : 2 ≤ q) :
    q ^ 4 + q ^ 3 ≤ universalModelDiam 6 q ∧ universalModelDiam 6 q ≤ q ^ 4 + q ^ 3 + q ^ 2 := by
  obtain ⟨hlo, hup⟩ := universalModelDiam_le_sum_Ico_of_five_le (m := 6) (by decide) hq
  have hIco : Finset.Ico 2 (6 - 1) = {2, 3, 4} := by decide
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hup
  exact ⟨hlo, by linarith⟩

/-- **Fixed-`m` asymptotic (`M-eq:asymptotic`)**: for each fixed `m ≥ 4`,
`H_m(q) - (q ^ (m - 2) + q ^ (m - 3)) = O_m(q ^ (m - 4))` as `q → ∞`. -/
theorem universalModelDiam_asymptotic {m : ℕ} (hm : 4 ≤ m) :
    Asymptotics.IsBigO Filter.atTop
      (fun q : ℕ ↦ ((universalModelDiam m q : ℝ) - ((q : ℝ) ^ (m - 2) + (q : ℝ) ^ (m - 3))))
      (fun q : ℕ ↦ (q : ℝ) ^ (m - 4)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(m - 3 : ℕ), Filter.eventually_atTop.mpr ⟨2, fun q hq ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  obtain ⟨hlo, _, hgeom⟩ := universalModelDiam_two_sided (m := k + 4) (by omega) hq
  have hgeom_split : ∑ j ∈ Finset.range (k + 4 - 1), q ^ j =
      (∑ j ∈ Finset.range (k + 1), q ^ j) + (q ^ (k + 2) + q ^ (k + 1)) := by
    change ∑ j ∈ Finset.range (k + 3), q ^ j = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
  have hrem_le : ∑ j ∈ Finset.range (k + 1), q ^ j ≤ (k + 1) * q ^ k := by
    calc ∑ j ∈ Finset.range (k + 1), q ^ j
        ≤ ∑ _ ∈ Finset.range (k + 1), q ^ k :=
          Finset.sum_le_sum fun j hj ↦
            Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (k + 1) * q ^ k := by simp
  have hdiff_nat : universalModelDiam (k + 4) q ≤
      (k + 1) * q ^ k + (q ^ (k + 2) + q ^ (k + 1)) :=
    hgeom.trans (hgeom_split ▸ Nat.add_le_add_right hrem_le _)
  have hloR : ((q : ℝ) ^ (k + 2) + (q : ℝ) ^ (k + 1)) ≤ (universalModelDiam (k + 4) q : ℝ) := by
    exact_mod_cast (show q ^ (k + 2) + q ^ (k + 1) ≤ universalModelDiam (k + 4) q from hlo)
  have hhiR : (universalModelDiam (k + 4) q : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ k + ((q : ℝ) ^ (k + 2) + (q : ℝ) ^ (k + 1)) := by
    exact_mod_cast hdiff_nat
  change ‖(universalModelDiam (k + 4) q : ℝ) - ((q : ℝ) ^ (k + 2) + (q : ℝ) ^ (k + 1))‖ ≤
    ((k + 1 : ℕ) : ℝ) * ‖(q : ℝ) ^ k‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (by positivity)]
  linarith

/-- **Main Theorem F (`M-thmF`, `M-thm:general-bounds`, lines 158–164, 1151–1170)**: general
two-sided, geometric, iterated (`m ≥ 5`), asymptotic (`m ≥ 4`), exact (`m = 3, 4, 5`), and
six-letter universal bounds. -/
theorem theorem_F :
    (∀ m q : ℕ, 3 ≤ m → 2 ≤ q →
      q ^ (m - 2) + q ^ (m - 3) ≤ universalModelDiam m q ∧
      universalModelDiam m q ≤ q ^ (m - 2) + universalModelDiam (m - 1) q ∧
      universalModelDiam m q ≤ ∑ j ∈ Finset.range (m - 1), q ^ j) ∧
    (∀ m q : ℕ, 5 ≤ m → 2 ≤ q →
      q ^ (m - 2) + q ^ (m - 3) ≤ universalModelDiam m q ∧
      universalModelDiam m q ≤ ∑ j ∈ Finset.Ico 2 (m - 1), q ^ j) ∧
    (∀ m : ℕ, 4 ≤ m →
      Asymptotics.IsBigO Filter.atTop
        (fun q : ℕ ↦ ((universalModelDiam m q : ℝ) - ((q : ℝ) ^ (m - 2) + (q : ℝ) ^ (m - 3))))
        (fun q : ℕ ↦ (q : ℝ) ^ (m - 4))) ∧
    (∀ q : ℕ, 2 ≤ q →
      universalModelDiam 3 q = q + 1 ∧
      universalModelDiam 4 q = q * (q + 1) ∧
      universalModelDiam 5 q = q ^ 2 * (q + 1) ∧
      q ^ 4 + q ^ 3 ≤ universalModelDiam 6 q ∧
      universalModelDiam 6 q ≤ q ^ 4 + q ^ 3 + q ^ 2) :=
  ⟨fun _ _ hm hq ↦ universalModelDiam_two_sided hm hq,
   fun _ _ hm hq ↦ universalModelDiam_le_sum_Ico_of_five_le hm hq,
   fun _ hm ↦ universalModelDiam_asymptotic hm,
   fun _ hq ↦ ⟨universalModelDiam_three_eq hq, universalModelDiam_four_eq hq,
     universalModelDiam_five_eq hq, (universalModelDiam_six_bounds hq).1,
     (universalModelDiam_six_bounds hq).2⟩⟩

/-- Alias of `theorem_F` matching label `M-thm:general-bounds`. -/
theorem general_bounds :
    (∀ m q : ℕ, 3 ≤ m → 2 ≤ q →
      q ^ (m - 2) + q ^ (m - 3) ≤ universalModelDiam m q ∧
      universalModelDiam m q ≤ q ^ (m - 2) + universalModelDiam (m - 1) q ∧
      universalModelDiam m q ≤ ∑ j ∈ Finset.range (m - 1), q ^ j) ∧
    (∀ m q : ℕ, 5 ≤ m → 2 ≤ q →
      q ^ (m - 2) + q ^ (m - 3) ≤ universalModelDiam m q ∧
      universalModelDiam m q ≤ ∑ j ∈ Finset.Ico 2 (m - 1), q ^ j) ∧
    (∀ m : ℕ, 4 ≤ m →
      Asymptotics.IsBigO Filter.atTop
        (fun q : ℕ ↦ ((universalModelDiam m q : ℝ) - ((q : ℝ) ^ (m - 2) + (q : ℝ) ^ (m - 3))))
        (fun q : ℕ ↦ (q : ℝ) ^ (m - 4))) :=
  ⟨theorem_F.1, theorem_F.2.1, theorem_F.2.2.1⟩

private lemma mem_nsmul_finset_iff {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (n : ℕ) (S : Finset α) (x : α) :
    x ∈ n • S ↔ ∃ u : Multiset α, (∀ a ∈ u, a ∈ S) ∧ u.card = n ∧ u.sum = x := by
  induction n generalizing x with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]
    refine ⟨fun hx ↦ ⟨0, by simp, rfl, hx.symm⟩, fun ⟨u, _, hc, hs⟩ ↦ ?_⟩
    rw [Multiset.card_eq_zero.mp hc, Multiset.sum_zero] at hs; exact hs.symm
  | succ n ih =>
    rw [succ_nsmul, Finset.mem_add]
    refine ⟨fun ⟨y, hy, a, ha, hya⟩ ↦ ?_, fun ⟨u, huS, hc, hs⟩ ↦ ?_⟩
    · obtain ⟨u, huS, hcard, hsum⟩ := (ih y).mp hy
      refine ⟨a ::ₘ u, fun b hb ↦ ?_, by simp [hcard], by simp [hsum, ← hya, add_comm]⟩
      rcases Multiset.mem_cons.mp hb with rfl | hbu
      · exact ha
      · exact huS b hbu
    · obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < u.card)
      obtain ⟨u₀, rfl⟩ := Multiset.exists_cons_of_mem ha
      have haS : a ∈ S := huS a (Multiset.mem_cons_self a u₀)
      have hu₀S : ∀ b ∈ u₀, b ∈ S := fun b hb ↦ huS b (Multiset.mem_cons_of_mem hb)
      have hc₀ : u₀.card = n := by simpa using hc
      exact ⟨u₀.sum, (ih u₀.sum).mpr ⟨u₀, hu₀S, hc₀, rfl⟩, a, haS,
        by simpa [add_comm] using hs⟩

private lemma card_nsmul_le_of_isAddFreimanIso {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [DecidableEq α] [DecidableEq β] {h : ℕ} {A : Finset α} {B : Finset β} {f : α → β}
    (hf : IsAddFreimanIso h (A : Set α) (B : Set β) f) :
    (h • A).card ≤ (h • B).card := by
  classical
  have hex : ∀ x ∈ h • A, ∃ u : Multiset α, (∀ a ∈ u, a ∈ A) ∧ u.card = h ∧ u.sum = x :=
    fun x hx ↦ (mem_nsmul_finset_iff h A x).mp hx
  let g : α → β := fun x ↦ if hx : x ∈ h • A then ((hex x hx).choose.map f).sum else 0
  refine Finset.card_le_card_of_injOn g (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
  · have hx' : x ∈ h • A := Finset.mem_coe.mp hx
    dsimp only [g]
    simp only [hx', ↓reduceDIte, Finset.mem_coe]
    obtain ⟨huA, huc, _⟩ := (hex x hx').choose_spec
    exact (mem_nsmul_finset_iff h B _).mpr ⟨(hex x hx').choose.map f,
      fun b hb ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
        exact Finset.mem_coe.mp (hf.bijOn.mapsTo (Finset.mem_coe.mpr (huA a ha))),
      by simp [huc], rfl⟩
  · have hx' : x ∈ h • A := Finset.mem_coe.mp hx
    have hy' : y ∈ h • A := Finset.mem_coe.mp hy
    dsimp only [g] at hxy
    simp only [hx', hy', ↓reduceDIte] at hxy
    obtain ⟨huA, huc, hus⟩ := (hex x hx').choose_spec
    obtain ⟨hvA, hvc, hvs⟩ := (hex y hy').choose_spec
    have heq := (hf.map_sum_eq_map_sum
      (fun a ha ↦ Finset.mem_coe.mpr (huA a ha))
      (fun a ha ↦ Finset.mem_coe.mpr (hvA a ha)) huc hvc).mp hxy
    exact hus.symm.trans (heq.trans hvs)

/-- Any additive Freiman `h`-isomorphism between finite sets preserves the cardinality of their
`h`-fold sumsets `|h • B| = |h • A|`. -/
theorem card_nsmul_eq_of_isAddFreimanIso {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [DecidableEq α] [DecidableEq β] {h : ℕ} {A : Finset α} {B : Finset β} {f : α → β}
    (hf : IsAddFreimanIso h (A : Set α) (B : Set β) f) :
    (h • B).card = (h • A).card :=
  le_antisymm (card_nsmul_le_of_isAddFreimanIso hf.invFunOn) (card_nsmul_le_of_isAddFreimanIso hf)

/-- **Order-preserving Freiman copies (`M-cor:label`, lines 1201–1213)**: for `h ≥ 2` and `k ≥ 3`,
every `k`-element finite set `A : Finset ℝ` admits a `k`-element integer copy `B : Finset ℤ`
(`0 ∈ B`, `B.min' = 0`) and a strictly order-preserving additive Freiman `h`-isomorphism
`f : ℝ → ℤ` from `A` onto `B` with diameter `(B.max' - B.min').toNat ≤ H_k(h) ≤ ∑_{j=0}^{k-2} h^j`
(and `≤ ∑_{j=2}^{k-2} h^j` if `k ≥ 5`), satisfying `(h • B).card = (h • A).card`. -/
theorem exists_orderPreserving_addFreimanIso_int {h k : ℕ} (hh : 2 ≤ h) (hk : 3 ≤ k)
    (A : Finset ℝ) (hA : A.card = k) :
    ∃ (B : Finset ℤ) (hB_ne : B.Nonempty) (f : ℝ → ℤ),
      B.card = k ∧
      StrictMonoOn f (A : Set ℝ) ∧
      IsAddFreimanIso h (A : Set ℝ) (B : Set ℤ) f ∧
      (B.max' hB_ne - B.min' hB_ne).toNat ≤ universalModelDiam k h ∧
      universalModelDiam k h ≤ ∑ j ∈ Finset.range (k - 1), h ^ j ∧
      (5 ≤ k → universalModelDiam k h ≤ ∑ j ∈ Finset.Ico 2 (k - 1), h ^ j) ∧
      (h • B).card = (h • A).card := by
  classical
  let emb : Fin k ↪o ℝ := A.orderEmbOfFin hA
  let T : Fin k → ℝ := fun i ↦ emb i
  have hT_sm : StrictMono T := emb.strictMono
  have hT_range : Set.range T = (A : Set ℝ) := Finset.range_orderEmbOfFin A hA
  obtain ⟨S, hS_mod, hS_prim, hS_diam⟩ :=
    exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam (by omega : 2 ≤ k)
      (exists_isOrderModel h hT_sm)
  have hS_sm : StrictMono S := hS_mod.strictMono_int
  have hdiam_le_H : alphabetDiam S ≤ universalModelDiam k h :=
    hS_diam.le.trans (minModelDiam_le_universalModelDiam hT_sm)
  let B : Finset ℤ := Finset.univ.image S
  have hB_card : B.card = k := by
    rw [Finset.card_image_of_injective _ hS_sm.injective, Finset.card_fin]
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hB_coe : (B : Set ℤ) = Set.range S := by simp [B]
  let f : ℝ → ℤ := orderMap T S
  have hf_iso : IsAddFreimanIso h (A : Set ℝ) (B : Set ℤ) f := by
    rw [← hT_range, hB_coe]
    exact (isOrderModel_iff_isAddFreimanIso_orderMap.mp hS_mod).2.2
  have hf_mono : StrictMonoOn f (A : Set ℝ) := by
    rw [← hT_range]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    dsimp only [f]
    rw [orderMap_apply hT_sm.injective S i, orderMap_apply hT_sm.injective S j]
    exact hS_sm (hT_sm.lt_iff_lt.mp hij)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmin_eq : B.min' hB_ne = S 0 := by
    refine le_antisymm (Finset.min'_le B (S 0) (Finset.mem_image_of_mem S (Finset.mem_univ 0))) ?_
    refine Finset.le_min' B hB_ne (S 0) fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hS_sm.monotone (Fin.zero_le i)
  have hmax_eq : B.max' hB_ne = S (Fin.last k') := by
    refine le_antisymm ?_
      (Finset.le_max' B (S (Fin.last k')) (Finset.mem_image_of_mem S (Finset.mem_univ _)))
    refine Finset.max'_le B hB_ne (S (Fin.last k')) fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hS_sm.monotone (Fin.le_last i)
  have hdiam_B : (B.max' hB_ne - B.min' hB_ne).toNat = alphabetDiam S := by
    rw [hmax_eq, hmin_eq, alphabetDiam_succ]
  exact ⟨B, hB_ne, f, hB_card, hf_mono, hf_iso, hdiam_B ▸ hdiam_le_H,
    (universalModelDiam_two_sided hk hh).2.2,
    fun hk5 ↦ (universalModelDiam_le_sum_Ico_of_five_le hk5 hh).2,
    card_nsmul_eq_of_isAddFreimanIso hf_iso⟩

end GeneralBoundsAndFreimanCopies

section SixLettersOrderTwo

/-- **`M-thm:six-two` (model construction)**: every strictly increasing six-letter real alphabet
admits a primitive order-preserving `2`-model of diameter at most `24`. -/
theorem sharp_six_two_model {T : Fin 6 → ℝ} (hT : StrictMono T) :
    ∃ S : Fin 6 → ℤ,
      IsPrimitiveAlphabet S ∧ IsOrderModel 2 T S ∧ alphabetDiam S ≤ 24 := by
  have hlt : shortRelRank 2 T < 5 := shortRelRank_lt (n := 5) (by decide) 2 hT
  by_cases hr_le2 : shortRelRank 2 T ≤ 2
  · have hmf : zeroMask2 T ∈ feasibleFlats := zeroMask2_mem_feasibleFlats_of_rank_le_two hT hr_le2
    exact ⟨recordedModel (zeroMask2 T), recordedModel_isPrimitiveAlphabet hmf,
      isOrderModel_recordedModel_of_zeroMask2_eq hT hmf rfl,
      (alphabetDiam_recordedModel hmf).trans_le (recordedDiam_le_24 hmf)⟩
  · rcases (by omega : shortRelRank 2 T = 3 ∨ shortRelRank 2 T = 4) with hr3 | hr4
    · obtain ⟨S, hprim, hmod, hdiam⟩ :=
        corank_two_primitive_model (n := 5) (by decide) (by decide : 2 ≤ 2) hT hr3
      exact ⟨S, hprim, hmod, hdiam.trans (by decide)⟩
    · obtain ⟨S, _, hprim, _, hmod, _, _, hdiam⟩ :=
        max_rank_primitive_model (n := 5) (by decide) hT hr4
      exact ⟨S, hprim, hmod, hdiam.trans (by decide)⟩

/-- **`M-thmC` / `M-thm:six-two` (exact six-letter universal radius at order two)**:
`universalModelDiam 6 2 = 24`. -/
theorem universalModelDiam_six_two : universalModelDiam 6 2 = 24 := by
  refine le_antisymm (universalModelDiam_le fun T hT ↦ ?_) ?_
  · obtain ⟨S, _, hmod, hdiam⟩ := sharp_six_two_model hT
    exact (minModelDiam_le hmod).trans hdiam
  · obtain ⟨T, hT, _, hmin⟩ := corank_two_universal_sharp 3 (by decide : 2 ≤ 2)
    have hmin24 : 24 = minModelDiam 2 T := by simpa using hmin.symm
    exact hmin24.trans_le (minModelDiam_le_universalModelDiam hT)

/-- **Main Theorem C (`M-thmC`, `M-thm:six-two`, lines 152–154, 1231–1235)**: every ordered
six-element real alphabet admits a primitive order-preserving `2`-model of diameter at most `24`,
this bound is sharp, and `H_6(2) = 24`. -/
theorem theorem_C :
    (∀ T : Fin 6 → ℝ, StrictMono T →
      ∃ S : Fin 6 → ℤ, IsPrimitiveAlphabet S ∧ IsOrderModel 2 T S ∧ alphabetDiam S ≤ 24) ∧
    universalModelDiam 6 2 = 24 :=
  ⟨fun _ hT ↦ sharp_six_two_model hT, universalModelDiam_six_two⟩

/-- **`M-cor:seven-two` (`lines 1193–1199`)**: `48 ≤ H_7(2) ≤ 56`. -/
theorem universalModelDiam_seven_two_bounds :
    48 ≤ universalModelDiam 7 2 ∧ universalModelDiam 7 2 ≤ 56 := by
  obtain ⟨hlo, hup, _⟩ := universalModelDiam_two_sided (m := 7) (q := 2) (by decide) (by decide)
  rw [show 7 - 1 = 6 from rfl, universalModelDiam_six_two] at hup
  exact ⟨by omega, by omega⟩

end SixLettersOrderTwo

end Papers.arxiv_2609_08915
